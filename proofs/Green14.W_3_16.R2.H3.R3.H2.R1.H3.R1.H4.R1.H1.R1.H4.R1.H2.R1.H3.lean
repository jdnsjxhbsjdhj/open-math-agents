import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 99), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 133), rootC1.2) :=
(br 107
(br 84 (k 7 17 0x484a493d2be234ab8632524dc2044286926a4855303085b22a3192550c8989488d27426e358a98a650c4e8852264f87a97b2524dc9394e264214878a711e24e0feb99932a650cb28d22644eca9943109202478a11322146c8c60c62583285d0f226e51c3486322e3589927629c428d927c9b) (br 83 (k 7 14 0x4d4a089b2d61ec4588f10f22e334bfa7644449c9d91151c61cbf88f13e43c4549490f3dc3c8cd12121e4947b15d292454889b626d4313d11e1369090526a4ac484a585b4ec4c8469510b62043382e92113e2042d90f0741bc468824aca108d0fe282248410f22849a86110f4ac949ea0f24a46d921444c306d0c61d482850c8f21e0ba4587f19a5083789f25655caf86312913e43c169170de18d6309f30c9b9ea1122842849918618c9493744473) (br 92 (k 7 12 0x990c210c104a113a27c8982649d2222223f8ad1050d24f83587943c5309087320a1ac89a2a2648891e1122743587f1092224848986f2b21cc4b55c1ac3483f8732224f89d93a2641bc8790a3d8889350d22a24e929132284848398710ae1fc5091127cc3) (br 86 (k 8 19 0x15309622e51c9b96f066898ba8c11ee45c9b8b7a26234730732ea5442594718c3d4849050f74549092711118220449c69054318f61420063643d88618c3587711110a1b4a19132125d41ac6f0a12642524848baa650d5f06f07ba262583a2f612c938c647836c6312b0851ea2848b911256a99631cca1a1e0c62566c890a221dc45cb195706f50c33afe0c6478fe4587b92104645c3587322649c4a49292124e45d7f06b23c3c83c87f13aa188286b0850d618c828a62965bcaf9372864143c8e63d83484d0b61cc898ae9151ac1ac8aa22274db27c4ec509111ea2421428b90f24e1e4889431cc4e8938b895d4a488aca13a4d4849110f249d7b0530d615c3f83f9ea4445093e618a18829861cc3349392b0ae1cc94894a421ac8bade0f24848391724e22e49c9b9431cc3643c91125249c82aca478849251321869d84e8810d61e52922e8789d9070fe52c938a110a0f218cd927c9b) (k 6 14 0x4dca292124a2744853d20e22423c4688927c55c9092b0e61741fd150710e69288922c3e8f51490aa18cc281d06a4f4ae9152423d48293624e1b43090f0158e61bc1886d14c0e882a0e3d44d85d0fa27cc3)))))
(br 137
(br 143 (k 8 18 0x848668ad4f49393518629651cb693d28c598308790ce1ac618890ad16e45828846a76224a30468c316e2cc4fa7a20a938cf15da111e2021531932b2e6a126dc66a7a36426e54d3d2ce888808a322233223c5b94515249db74d46d0d93325bc1845f09e0f2364278ee214318b913e2023449a82784330c2b49e91e2e4b311216c668688cd11210a20459972518448b922e5648085f22c9902195a2dc318b919a27c2d8ab8a913a26e4d4a389d22e2a4678939451b48f13e5d851484925242289590ea28ab790117616f24a6193d1127a89d875132234448b73344dca393f26a514b928d8b) (br 103 (k 7 14 0x4297f0de2dc2348287923c6683990911a334a92222e42763b93f14522e5048524a2764d4928fa2e48893202628a59d6f29622a1e4479372461eaa18215152764ca7e4943d4428992028b9361522147b8f524a27a4dc4fa2e4844e9112ec5049b945242454668a92e61dc9a8f522e494db) (br 159 (k 8 20 0x7715723ca28889822e4504d286928a42888885142204348a318611c5c81e9452ae598458be668cc99528a434b6ade16618c5188513a36c479521524f89b96d26a27c4787527a828a08510c6414ac8608348ad504d9028c56899504d91729aa2a1ea0a9364689014d49e9572768b8568a10a1056142598a962c3b9712ea16f2aa335712962151109d14159cb68c689d2da504a8b26584714b69672c2b78a90c311a2042385c82e986478a909615a2ee2091710a5989f62d3b4844f4a29bb1122746888f2ea36c828a095b2aa5a4ac90903f1b4c59b23162a44f89b2ea36c519ea48527) (k 8 17 0x11721a5846085091711549c4293b5042ea1f4a5a6a809092a220a3d49d85093262c6d8b92121ca51c86a4e15256460927132274304939b22845ca2e928c095326a49ca58f72ea0569da424442e24d54120214630c93a424442e245cb98e630c2747d2762b24148691536428442937404849111b45c48a9251820b63645696d504504ab93d0fa808a11251ca848b92224c8549011823d44943191551c9b8c336d8f0a120a5448493b24624e514d386520a5c49d9174948a9111152a262ca1a4227645c8886d22a49cc31b610549ca19512124ec8a8a8893a1250d251512c25b48b927484888db1bd6f16f26a48c7b91724e1ee48c9b8809094f430cad1b46d89908b0fa2ec8906d1b62644046d93d24ab286920a4289a9271272a650c9b93d45c6d9ea26a4853b1214449f))))
(br 122
(br 81
(br 147 (k 6 11 0x304a48851752be575250850f294857d492523443344a5631b21e46090223c6d81e11e17c3d88d17627c0c4d919a5488b) (br 143 (k 7 14 0x18c17c5d15a334478c30cd186428a11091711861765c49a93f296949091c44d4d103d29660ab21632da60caf95951441caca7e52c4dc9d9294946889593f4456f10706e57c494ae96f4ec44408c408b758ccd11e1ca67c5b86d13e20e604afac616e468a11662f8ce1593343d89f182344a9) (br 149 (k 8 17 0x1671524f9a31b53365dcb39351523649e9412127b8a186894907a50c729455bc524a943c5fcea9870a973cb18e52ce9f86c8f70b71421e437843094468b790f20e5dcbfa862a42d09f11a3044488889eaa2524292a19634fca0829a6e1fabe13e2043797111a2fe57c091712f68a8b194910a2c633e2053b26a4f4a094927cf718727645454a6e1162045459d2fa2e2b69874fc234276c19a32c64f8468db0c359454840a9258d3f5152908916e1bc43ca481e23443c3dc4688917c608428c11162346f50c75) (k 8 18 0xbeaf8892fe2e2204a093e2925b4bb94123c2ec378f70a66ccbb95f11e26ce708f2928384699d10a514524b89415bc548b38468790ea2254927a2a4e72b641d3b0db26a61c8483d2b69b85395f28259d4b0b310a2245485095b073564234c3952444a714511aa08b89912825bc514b19a52e231ada9f8ce9452b62b69b8a488b50c22d4b15b29223c514a488d19ca18388a12f24dca181b6ec2842e45091623c429435b53f454878599a332662cbd9872b652c1cc2e48f2eeaf89b04298711a1b647a964a4ada0e1074a44d53b15d1bc5049493e0d9252504c589f326bdabe9b8cc9650ea3aa0fca8875524c38a28c152c9a93743d25))))
(br 109 (k 8 16 0x26e2dab08a123c408b18cf26e4f84f8aa0e623c3d8cf0532861e49f26c2146a48f0ea6192703983126a4948f0f61bc4589485527c4fc9b88d15328652cb1a4a4d4cf08b1021ec4682313e449275044dc6793f22a504aa84f8894ad1113f0a654c3989489286b2054913f42422e4a47f1651a43d9360761ec15a9591524a359371372861ee51ca18fe49c5327ca90278a93029487b20e51c0d4ce9452a24a413d4749420e56c5696111a2a57f1425ad272220c24fc9591109f2225682e89f0fa509864dca7) (br 123 (k 8 19 0x52c4688515a4fca493d14e2dc23c1f447952234458b09072ce538b71ec23c61ca28af8e641ca48b69490aa5056322e4f8a595229cbb08d1525149e96611212c378851292b4ab8b714e20e58cb891708d0be39811a3993e2dcbb9161dc539761fc17c5385328e14e878b71ec2928796f1291290e708d1dc53ad6d9a7e59a562924f4a388b1b22dc284b315a2fe50c678538a1514b095120e4fc54c9f8732cd2910f1292a60f62b47327d2b4d4284568a58e51ec5d83d8bb1528a90f07f07514d2b1820e60fc8486f0fe57cd98ad0f64ec5496f27e52c4fca48a945487a8629d37) (br 102 (k 7 14 0x339091162e427ea093d26a4448496610a618bf91f0852cc888691865687b16e21244443d2b22e4fc9397520e4d83d8410bb26a22c3f9421cc5689287327e448928790fa4f45c8a14241ec4549591a26d1129c1ac4d8d90e22dca9) (br 60 (k 7 16 0x252514a888918244411a9487128a3048895a1662345386928a3048890715a4d8598c11a24d4a903996d0f613c4296f15f30a6354b4a43a8d90a91c41c44f89b14ea883a8d915a2a4c11a2ac8938888811cc4249491107a1ccc30c10ce5994310a11e26cbd87313e1843884d9a20da23c1692b24a45cc12a53d) (k 8 17 0xce22e1a430c598c2124a70730e24f84f8b713f23c4288b12923e2e630dc70c34fc688ce14e2eca08c31a28b9421162cc309710ce5648f8b70ea284c10c10bb05e394319592a2a991211a4942848b89b20e948c1102a183d91724a1ca4456122a4d4db9751512ea1ec608d907322c4542b90f22e4fc9b9292ea4d9112b447c9493527e0ae43c949361fc47c8b2225085696f23e28424a8791f30cb709b1161363045087a13c4449f823d3f15a5952923e618284409863994e1821ec3397b0e6548619250fe26c22e4d9290de1dc3f83f88d27c45d5319e5b83a88b09a1cc9591f05d22e26a1748b9021dc4587f2845446048791109e4948a8ce424ac89b1164687b29c4243688511a1cca94f46b))))))
(br 102
(br 136 (k 7 15 0x4d8b195a2de2dc518a726426c4c8b70e22cc56a4611a1162643fa7a8f8bb85118319e4d8b906713628c2e5632346513b136264598b95d4509211430fe3661fd1f0ad1425452121a28647c9090d4ed3512b14328e1362852b2765c466c9594330a9eada5049093f45454ca393d2420fe51cd994358c9f93b12b0fe4f48794b2822a250ca087f58c9faca1a485) (br 128 (k 6 15 0x2ae4ac8794522e49c49c7708528a6c83794527a43ca314e47c908518d90d21dc5391f22433c909172aa36ca91511161bcc18a28ba1448b995242154a1) (br 132 (k 7 14 0xa88c31462652b2e214e33c8fa762e2176284519ce43d431431465d4af86355754cae92b2c29b8ac84d15a3120d4a11325441fc61c3f8e70d2468b0b022b4a88ca55447c754f433c8f9590751368295115723e23eaaa7e0ea1f4ac8a92762854327a908ae85526e1949e8a908b1762dc518a90a31326ca461462649d8a94ac4fc73a4228541) (br 108 (k 7 13 0x28c4ec8b2e65d4584679633025fca19272aa9a92b04088b51458cada7649d2508d146434368a909195522a9a90521ab889f96114630c5d8b3204136548b3505590991425542cc50a3e4ec958d6941256574204cf132928a287d1861bc9289941551) (k 8 19 0x471122a45b8bb12524e5948a94221410c5085515245cba8a29274544ac92a1a13222422493a2a4346f1eeb784dc514b2937284428e7276928b196735a57454a4e07b14650c8b0aa5449da56af84c9592c65b48b9270a939c4293b2569f88a93f29658c49446899214b985b0d245c2a4b688b1767385d4549634953b33c21422c8a8fe4149a8459724fc358db10522a4f49393b2cc61839d3f09e604469071762cc3a8890be1762144487511a4f51f28c27e6d89396647c348c304487547ca316e5685984115a224224519271a122d3b0b91462b428c8947c62c2b90714124a49c8b91f17419c4588928c82942538428750755bc45c9e844ab258c73a7e27a5049f8db0ee0f650ce733c22cc38a30ce58c27a764d826c284378690fa2345b886b18469051369f9529090f)))))
(br 132
(br 136 (k 6 13 0x518b312123e48c5183f9371ccad0b717628c9d1b62642841fc4a48d5745d91f2deb289e9215d418d14e2753f23e908db1215d4509291540ec4c89d0db3069191f172246ba9372de48465) (br 143 (k 7 20 0x3081d15a1644e999152304b48711023222a44789d2aab89792a20b327622ca12e25444fc599722b42b49587f1272ba9f9869489d8c12e2928408992a230c568690a924e3c8d15642b42ec4e89911aa285d94721e49c56a4a2e4549462ba27cac9251ca5449f9554842b4ae8bb13a1dc3c88103b1761ad9b24e2ca1d4c887911a1321b4688a3252938bb56451422c5d8c607615a49c5dab2619211a53d) (br 108 (k 7 15 0x102404938ad13e23411e9b9271252a25144f94330a48c9492b30c4d8505270569f94613651c938b32764fc618929451862044d9820c14dc5452528e5149907d2de4ea0a08f146514b30cf2521d4ad13f14243c3f88f1162744f8fa1a4f7) (br 115 (k 7 15 0x9b95933e28c1ee4ca7e2ba5c4cf1372c617ccf8db1ca28d4104d95a1362a95b27a1721f4598db39414c3b89b16e5749e8bb0db394754a44fc5c9232765f44f5752022462dc468b90b34fc9eaaa2a52117b13e33c146608cc9422b55d14324651ccc9212ec166908bb5bd250ac8f248ca0858d3d2b260cb09252522cc9d92327e9089e87717226ca309b36d27) (br 157 (k 8 14 0x50cb79412ae51c5053f2fe15a4ac5153d16f15b2b24ca7e2de4f4f7286948c7895a7e50c9e8cf4845fd25023d2108f20468ab64acaa94127a9389393f30623c4ac29cb095749451d454141cc4f839a564a44a50f24e9e85687508b13e959ee24a3dc4f89e8e527e3dd5f484a10c324e2424fd2b1ee4dc18c61a7a11618c518484b31f449ca3986ad87b8a71514fc4e8828a93264f5290cf495451dc26c3a93d0862dc414c313f1ca908624a92c22c64dd5928227a3952149c69) (k 8 18 0xa99412463dc6d9210db1ee28e4acb8945494a09215bc2643587b0e60f622cad152af8e398b1ee484cf16318648ca0882a429f84c8db1433265845d83fa821f4b78ea27e174a38b0a7a828b095b286505230a8aba5bc304ad9612a28794113d0fa7b8a293d2b62a47b9612ba304a8a0a948688bca0a5744f9632c227a404b095d4a47294149c50cad9511892864f4b09992c62a5472de0a92c69e96749d2510512b4f45741a9890c62643a8e514736d0f07f10527a50d2912b48cf724228251d275cc9b88293f13a404a888294328a3953d1522de2de57cdb3063dca087548c4149e89ea6e5bd252422422029ea4eab8af86b0a22646d826caeaa229c959271472c2544ad9532569e96f2ae48505604a1))))))
(br 92
(br 136 (k 4 7 0x50d292ea144aa89913522a26aa589a91f4853b) (br 144 (k 8 17 0x15b2ae45ca194b0a495547caba7e4d44a45191524a15a2cd5715f2c2524c097314e27ca584d3423482094913e5d45195f09a2fa2044296d4a4cf8429552969f9ce2a25d53504d2aa4949aa3eac83d827c53ab22844e88528ca983d84e94614647cb489d6844108922a5c4ad8c682187308528c8907b2da689572e22b5591050f72dead8e732a394b8925296b08ab9912c25c55157c5bc4e9a50c30e68a8690731467b84d8ac9934949a9ceba872894a0a2349285186893f22e3dc5b8b3142ad88611e1e4448a711a284348baa4a7623e31639caf96122e9f84289d22a28c2146199d1125848a96d4a5491054ac55c478a304d9631cc519121362244f88b0f628c9d4ed27) (br 104 (k 4 10 0x11727647c4c89d146544828ad9272a28a90d) (br 164 (k 8 16 0x731862dc23c4494626c6b46187910526c598a32144945193539c4d4691370a327629c8f88fa0a594b085190713622c58cb698120ab090a9482d882ac62c2b29994d42525645190a39c18482ae26652505527e3dc890469ad3dd152045849d93f2c627e2e84592b1362dc4c85d0e60ba4a48116124a4ac1290a5184f93f14e4dc8f8a313622e2ccc0935584b989593f0fa13e5cc4c88f136a29860626049493f14e4546c4c888b0fa1a49d4ed050b31161fc4f8a722a33e644594b1a566752926e2561322144794b22cb49174ecf72841124948fa8a4dc9a8a291526ac1873aea52c4ac9f99d16f2e241cb096510a9d89d93710a51cba96d35a625153dd51) (k 8 15 0x1ee41ca58ad92720e3dc394678f720e52d712045bcd09810811ca60cb3a4e52d611152de22a43c3c96f1ca5c4a1ab22867b94b54415f5149f9462e2544b08a895316628cb193b60d4b04f276514f724e738b287b9652b652d3b1ca6b44ed6113f2ce514ad97327620e54cbdb0220e4fd6105188f1741465b45d6044ed6150c8b90210239c9d8e515a2343949b1c48513b24e58c4ac829ca27e52c9a89fa5656483ae22da5644954b5451f16336e57c5140f4b090759ca58990a727e23c5d08b2742ec2a9ad2964fc4e90a5189588b2e208b27e5acb8a56675452c27b84e8458990ba30885414a1)))))
(br 97 (br 172 (k 8 17 0xab94720e0f23a8410ce21e5d93f11f0fe27a4a4bb27c388d90451a22ec948290aa28a2c8750f2104389462421d42088a86d4ec43c5b2a24a41b43c8c3a7e19c771292428f94e11e26cb31212520ea2dc3691e24a27c9185d0fe4d8710fa2cc23c3c8490d21d43f8410e21f45991a608729892824349493524a4544f45393524641c59891a7eab83e88f1661b43987918225243c49c7729d3b12932e28cc08479072ce6093f1a209e28d6f1490ee3449fa968f8598790fa5144f8a321424e3b89b0190fa10438a0a2da519410fe27cd926428e1ac7f08d1bc4f53f1271454a492848cb089b4855713e4288a8750da264538538ee21468835a8222e57c5986f14e27d214ec604608d112940407a264b784b2963c88111e296194b78d628c4293e2024152347cad) (br 162 (k 8 19 0x14247c9295127e27ebb92b06b2a247c92a765ac394308a122a4944ac8a9251421f4572ea14636c3b8a12ce52c45c9f8465d48d21ab88289612e64f44f4288e54ac8f8672861f56514b1b6214bcafa1b659c59c9f2ae47d3511713e4d45451f4144d48a88517d0db4acc28c127aa48959674ec52caf93f27a2924fc850f227a1e42d94b2929da1e302524b98771ca1e49e8c149c1b6a48711821e51709933a2b43b85687752c5392b06095a1dc598a714233229c8ba4a9e82849d0ee2ec9e92b14e51a3e9484ac9297d2e24d48f94622e47c9a89d41413e1ac51a3e4ac5c482a7e45d2913515727e26d050e6a89b21b249c2a84532a55c5097d05692b13287a6a2b650caf92711e1dd2903188f1329a8652ae8fa020812b4538478ee2144d49492752c6c93b06089d23c568251352464fc9d8ce1428088528d41) (br 147 (k 8 17 0x2ca56caa8a120a0e22045b89b176728469821462844d93a13627c5383f95a2aa5d49a90128c2b4538a136c4d50507f14e0fe36c9086da969484687f1365546d8a350480b2a2a8948598a7136404c10a70fe304809412b44ec6c93a2845f4304aa97d4548090d101504508ad93f3229483fa0a2a83294116e1741745b8fe2b42b49b0d9274454a11056d09f26a1fcad95527e2aa584958db50429c29cbaa7a1e49a8db142a48d90b713e29c3685d0f22b42be18c3ba422b43c8a71b6468828ad1b64549e8650e24282987915a15a14c428bb1cc31a2e1d84ec8b9363445087727e2b46d9055bc5849593f0bb1822854914415a1e460a4217450a023482d88d16629c50892982214208ba9551742149293505d13630442a423c8609b62964a49f8d909d2ca508994147d) (br 157 (k 8 15 0x608a11ca1dc4d8a72421cc4e84d8a71873644e90211723e1e472a4220e43d2912141445ca49420e23448884a48fa7a52c9090220ada21443c4d4928ce25245d4b0412ae1bcaf87723e908948688da1cc5d4afa964843bb0222a1744f9412da494605210f24090504e85d2aa4458729203b1662e89d56c8515458ca58b18b1a3e55ca5a22364a084e89f14932a5b44ea7e47d210a709d5246c8854146910f22e4948f9570c124a45c8f8712a24d4688f215711e4d442a7e13e29d1f48414248429c9d56c1e8694147d) (k 8 17 0xa591f2ae3645d8ab8bb1b23f882890abe36c568d591f1b6949112141fc4d8710ee20441d5507739448c9592930a444851290fe52c9aa0a22e2848383887714924229c8109d1fd1f0de1463045089b0e62050f1058113d21a5046c9292222841dc9f9571212b48b8ab8fe8289f8d12a251ca5961222524504a490d222aa9751ca27e1fd0515447c888879360fe26c3a8812746c86c94220ada1811845d88b89f2dc29cc108b91f52c4448f9232564f4b708f2ec9d117176444851212e245c8093512147c8895a13a19c0d48f1020634d44094b594a11b5256142a4a0a348bf9772e255cba98f2b64d41dc429052421748fa9614241c91957504a388f899142608db08d2ca296508a393f1dc52d1f29c4948b8e523e4d44284a45093a829472ec7d))))) (br 147 (k 8 18 0x909011b2282104ad14e105142548ad20227c6c8a73045d84149487d10a4046c8792a41ec3f8d91b6568738ad1b24f82085d2ec5dcab87b29c878509751ce41428456856afe2ec8f14e05720a5d8a915a1e45393e0752b22ed492564ec568795bc2a45d8a733a87ae63989089093d13241439d5528e36451d9f27c21a2b4db242b789494111e4846d8a74fd23082982514284408c10f623c7f0c10d909a1d47943c45d3f2cc404ca9290a6494664ba89913b2ead1a8a304264548808a951413840982344152a28270793045f4fc0a63055918b2de60cbaa8a2ea1d4e723ca3) (k 8 17 0xba93713522e838a08552ae22c5399e39c5fc9291720e26a49473892aea45c5684120ea98c604f15241d712ba30e5bda514915d27d250751828b8b098328a13e9291752c689111e49584548b94318c258b713731e2dc8f0a70d211643c6b0e721e45c9b8e64f88a91724a21e5254530e1a4cf1872a22b219ec38ea304b34f44a49287b22e17f4fc9a94722eb18a71632ea5246c8610f61d4539731cc61c9292b22e59a0a1b32868793f1452ee4dc8a8599a331e58cbb96d14ea484dd152da29c9910d2825fcd296114e41c564a2ac630e5fce74fc2343a94120e39c8f4a44d43d9112a24f45494327e958a4907494a30b30aa22c4489d15a29c5b8958cf4fc2785b8892b24145cca99431ce2dc690b18b34fcc152521)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1 (Nat.shiftLeft 1 130), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2) :=
(br 79
(br 78 (k 8 20 0x20e13c3586191f2265b8bb0d9212479150530f641c328c320c568938bb0672a42c9030870c636c5d8b715a22c4182d8b23281f5031ae3c89385322a41c338ad1a448c318471ae246418ad21440c618bb17123e1fc318532dc1f46b90923c14c848a30ca30c549062b4510eb2ee2bc379810ad11e348278691162144785211e47c2c8b493b26a1a47910a545950c52127a0e9226348938a94240ce41cbb09a2dc458fa20c6c85487d20e19ca72044e4818665492424e51514e1d6534c09552422c9291290830f6279031e45d83382787b0ca4788508f0fe1ecad0c329c6907b1d622c948328490a62e475859186418bb14e2a89d93d26e0841b4108114e45d8eb425110538d916e23c4c856906618348959b244c8b9ae16e49ceb06923e548758c340cc1) (br 103 (k 7 12 0x692225fc485070ce1ec1a4cc9611a245d4508310a23c8b91120647d1324a31e2428888124a47d091210ce3443d88b91f246a28918b89252524844092347d0909b10a23c40a2629ca908390323e45c9088891f07b1061c4ad4a47917622c44c4188b29214c399032045842c8d129220448c1f87b102135291f4b9) (br 93 (k 7 12 0x2e85504d99348c479033aca98a88b71161a244447aea1b51312b20e29659c359361a44792730c1a44594511e48448c3986891f19c7d42423c838670651021f44a49e942849031b25482688a8ca4945084911609a5241e883a52484818fa444b9) (br 137 (k 0 0 0x0) (br 108 (k 7 15 0x7b29c838418a30e623c88871264438af0990d7204a103f8671162a84584788b4f43f86742414c838872043d87907b2646d13620e3943380929217426c3d8711424c84087b2a235c4d94e3e88514524e2042e86b10a29ca9) (br 83 (k 7 12 0x47c478a10c12be285071491ae4445092b20eb98909111420d220464d110c12228f8a14244449b48c4444ec9491120e0846d165252084b905d11f172889321f449c41c2e91e1f4a130c4ac9396524654435c3689928a1fc304548a11b6a391710630d150c347d03) (br 123 (k 8 15 0x9b92322e23e5145085b91f28a19c8b2e418c39907106758909231232bc0ac5785b1168fa122564248a88335c41c9b8eb1721425fca388f27e4ed090a4a6e5449d93f4848b8848a92f622c298631728f83995f0c614c9b815ad483d4a44ed5148418c4182995e2e51f22eb184588f0af27623d2112b45c2991f0c6b9822c5c88f0f24848f87b2b4408a928c6b13d1ae41c4848aa9228c5b85b90a2de59c4ac1796748c8b95e3163125fc5c92b2a65790947c57) (k 8 15 0x574b795f4dc338a49731b6838b71711522e4608759452462dc5c94215e30c5c8c13a46885b9590d29089f85526e2e5110e9242544ac94540d950a91822a620d7f34e1d65ba8e1212a46888118620c5b8d7174344749030ce20648c7b05b9162a4149030f6a782392329e18c1d88b11515e40c832e42463444193f2a427a1210720cb990310351d271351a24ac9f8290ba1f4a484718d24a1541a24448495abf8a61321f43681b4ad0ca298790d6304b730d1f))))))))
(br 97
(br 93 (k 7 15 0x514939031de42428c4d88f10e1de4e4818a21bd510310d24d4918a4a7252c84a4221220c2092b13629d1108f22247c418650958874848894508f0de518779364948512923e29cb28511a23e9720d23ac2dc958673bc9e91712305128a1749eaa21a4364a295b24e44d1b212274518958752464f48547c4248d836877062124b713a21454c8b94926a4e47523c514688d92124549493d26a3bca89491bca1) (br 108 (k 8 19 0x1450e6334bc89f9792cc4d8a3084873394818cd1464d47114e0822f25146530a494615512124a43a86d3040a4544cd0f25e429c95909166368de9554d5110cd24e1346082e8611c42364a48392729c6d15b2360aa5386b11b13c2f91f18c1340e9352645242a94d2c25444ed0922e3a8669391322bc28849d3d0e64ecaea1253c2641cca7aa24244d28a0da2bc8d9852c24249293924e2e8b691f35a664a594d22a5c49c94926a45c7523c4542c8848aa0b21cc578ba0ce49c8491726a3a90e0a71b4418750de26c438fa5085790308f10e49c538a32843489d853a964d49c90344423c508750f628c47cb893f0d25148ba960de23c3f83a94228c8ba4e40cc127424a66c94915125544b091b5242295d1ca5640e649d6f04f0be0d83a9992ba1b44186347c114ac9451ca4c91111e26cb30d21fc85) (br 83 (k 8 18 0xa88630ea4851f2c20f25789e86308652c378090f28883c94622245c40c3b8ea4d89c9092520f616d5120613623cca88f8d24252112931e45c2b9512421d40c4908754ec819821061811849ca128893a0fe47c30883109444b08889491110ba28d1f1e4b916f0ce35c26c8d99a28a55c918c29392460891b4241ec3343696d1de3f91715135c81a220e66048d88f9252364fc39b3213a52caaa225148a95108a4a457c9d9450525e46d1ca6093215e47c47cb91d21744d8991f4236c29572de45c485612561dc8386097123624e958b7ac21dc30493a0e2e835cc190722a378ef19c47c990731ae5143b89923e3e8278370962bc3389d00f05a0a42e9391d446c6f14511b24e4e4690db2768485e0d24e4948c130e49d0723ca1) (br 63 (k 8 18 0x344a890a3041a51113522e4843693f11120d1f0e919a454428510e25787d14926a26a6892b1090ee215110d127e1c49a8cd2220a64793d25249caf0af03a52caa8b7aa25149a8712b2222689172b44d44d4a29593443087d2e445c958af3040a2668b926a2222bc2895916ea88568411724ac9a9a249c60a2a4c82e45b85310623c9aa9e11c5690913514f26a0c43c953292578854a42b46d8850ea8a89c90322a46c9f86516e2b55127a2de52cd48b720626a54420d3d654b089e9153027585788f1032725458f2eab188fa12888888b73049d0750d2132044278410a2184329272e4598c10690850d25c8752749b) (br 78 (br 143 (k 7 16 0x3e8850ea29e1d43e88310aa490914507d2c65149e87b0a20c5af1994a4418ad13d42551087106154478b894b10a5c89f9992e28484786d0d61e43d8af1a51107d16e2964ec9a9292a20ad1ec5c8a36bc290b916e23c4283d88311e14c790d2ca8ca9910c42185248f0d620c5188e908a28990750b24848989920cc1) (k 8 18 0x7d10660c4d90727e1822b43687d06b2be15c8d89d89e664630ad1d420ca485f2564fc2186b0ea4d8a30ccab61ac8708301510e1d4390d6479422fa494a898128a292cc92708a3949090a20e0fa394909452144fd3914549caf17b2ca4849c9232761729f90944417c378851061ec2149b05085f21c3d88205921420b2a23c5548893914914936c9c95e304690692aa20c428aa93527226d0305527219c44c8314921419c6928421c53c41a7e8897210e56c4793f27627e49d2927227e55489957246a88c15151507503909a4789b10e2124e44e4a486b23c3789b1a44285848b8e5514b895113b1ca8486918420c8b8af0ef136214359832de1ec478d227e4ec8991b425110a10ea0ea0ea49c1895a4187b3053d)) (k 6 13 0x4e41cc6091f15e168579393343341f8c115e144ac86692121c3d94626c1a46890a1a24c81069f95754447c9d9295244fc9094b1d20c6a493d15d0c24389b104478a48d24e4a1))))))
(br 169
(br 103 (k 7 16 0x3e8cd24a1ec8d9291590ee44c84902214689210948d12422a48523645c22a908d1212152344908d224a46ca28f65795a23629228e8b90a11b1a24848a8851ecaf2e4a68b893924a4848f81a466a3e8491310a109106515570f60d28f95a0852ea4d87d2e4a691e13729228e8b91b2141e4af0f647c3e91617641c568a89492de3084122e2a45bc4d49c9670ea578b7a122ed210e910a1ec6c88b2049d) (br 109 (k 7 12 0xd70ae1ec4588715a2bc252424579492a448d6f2229e89582de56a56304548a620c21c3d8c11064849da1241c284a292913a30456caa95129a51c5493f42490a467b8549452564fc4d9030a648c418388992922043dca92f26684e97115e204608a944d15) (br 61 (k 8 19 0x9a9612224849593705f0ae5446c89d1a2a282ae1555f0d26fcada6e53c88857468a6e5351f1b28487b89d18221445411eab87333a1043489d242214b29ee5688a83b9ee549d60a910a7b8549b2584cd0550ba22c3285710a2cc4388891523e4e97229e41c6c95726e4549b0eb0b941c56c831ae40c5785788f8c61ccf707710a27442456468932274ad1d4264608a936467ca79362122e49b8ef2cd3b0ac96f45417c5487d47c7b8d91572224548192923e13a444b911f13a548d921d47) (br 145 (k 8 18 0x23e1ee47d572364585b11b23e598898b320c5acab8a393a4d8bb08513220c5d89d1362be4d49e84d8d94fd1b0f704553f1a4a110919a26c3a96f1668885c8a91663dc0cdbb47c8f09b41c6303d1061d4ad8b91521a43987f1d62744d83f8570e61722a45795b20c348eb13604195e5946c9ee28a1a44e8831528fb2651c530570a627e5683487b95d10a2b4770ea578278751422a46c8af20c3986c936ab82788893f24a3654727a2bead8f715e8d88d8a91365d8b894507a2ec688710831721d44d89d1592ec6923c87) (br 67 (k 8 18 0x2e8692ae46c53c9f92b1363349c9591d440c5793d1115ec9c93a11e1ac4184593a8f89e86f02b4e49f9612b223c8d8569571d6525213dc44c4c88f0332225786913a226494a48cd2a4d908313623e198b30ae5d82c92912b2ca55c9c8f722c4189b92b2e235ca29352ca424b09112720ae22c3191f0d240c7f1ee5c84289490213a365711a223e3649c8d25484797b1ee4e42e97707f23e198572ed470d115a2cc398d706115222a18ceb1b2274691361b223c9e89587311e4dcf755d3b) (k 8 14 0x35c3045c8ad13a7587586c87f1145c9660a622a568c105315a1f46b8c16ec8d91616629e4e84f26c2a44e89b2365d8359071b21d4e189d08a0e244c6b8d915247844c3191e51c398993ac13246d151131ae16cad18236455caf22c1fc8d85791b226114d92cc1fc898b90b9274458cd2ec6f0eb0c644c398d718213247c4086914214cb905c8651824c87513927a7595e1722bc898750eb17244c9291f264419660fe5d8908c10d1242284ac8ea27a4e4a393a49451cbb26c57))))))
(br 61
(br 196 (k 8 19 0xa92aa5349c95e848cd1392425b4484669ee49d1522220e214549b21b2494959370823044dcae8a91a2535091d22e488a3e1d24e45649c8a91a234a7a2c248c888888472a23049d24a1111162e44d94e242ad86b0a30c620c9a9ae2b22144e8e949c83a2a53c35228c4593a14e58c4386b13a579270271a25ca3e21247c274af109272344579521820c647d0929c66817caf23e2ee3ac6691e0af1bc8360c4e49091f58c2bc9c95d0d70ea2a88528cf705929217430961222214549b29d88488f2a2304172214938af27451a3e0fe2a428c7592728a3049d45428c2a49ca12272484319d6334f72dc2744388f1362925149a93935c839590e949c4446b97315213a2645488222284a7a10641c669090c12429194b3dcdb12510911626c4e92558c4d45993d46c4190313715e214458b947ccf) (br 187 (k 8 16 0x13624613c632ce2144c8758ba86f24e40d6f03e87717c49caf09e2121bc938af28c30457a062b8518af1030c4238ef1ac9d14533e52cad95112712722c4d907102518888b92c25449088b10259857a0615128a579110cd0ee5145bd2713655d151451369ea4624649c5789b11e4f4db0ef0cd21226c2fa4636d4729c29c478d110a2a44e92115527a758af8af25651d0919a10e2dc4289915a1bc3449089d2921acaf58c15a21c4e95e214a310910a2dcb33dc35c889070d63dc5494f0f727a41c5149a89d1525794f48c1521f43788b53c4388f51cd909b25218ca29092ca49456ca88ada52594929664543dc2ca4453726a3dc6c9668d88da0e40ccf) (br 178 (k 8 22 0xb18889722a44d87510628c4e8f71b21d22b6545292b25349291f1ee2c223658c748eb4dcac92751c5ccae95f0be64446d711471ee8496119a544aca8a1090e23656122a1d63a551109445391610d93041369489d10e4e52722222275a7a3452306b8b34a4518ad1721d67491f09d172535090810812ba1c43a84094524617492952275090af3a452c779692c61b4938e525657457545212949824e42ae42435c228ad1729cb0a3956129228a4a4a491f182424aeaa21362e4849a29d85c8e50c61de204549ee2cc1848b0fa2143a83a94626c26c5c8948849672e25155109b10a2b4811721362e5111829182149b23e1dca3274b7109222212948af12926e4949189b24e2bc8194e2924a448c958c115ea295924e8a84a52321253cf736c58ca298320e13a2bc5489ea128f8584ae9092cd1b13940ccf) (br 81 (k 5 12 0x2b44286b16e274918870d12122742a8853dc9389e93727683835c5c92728a4249d0b336416e7b95ea7903) (br 103 (k 5 12 0x444ae9672ae494a4ac656c2b4418b312526e2ccb914e2bd1f13741c4845c95d19a15229cb59668d903) (k 8 17 0x2723dc8383f1b21ee1ee5785690747c4d8838ef1ee29ca791f60c831111b2454b383f29e21215e6c89b58c730a708729e73d371de5990316f14e40c49c7b8a72bc40cef11e15e2148a90347c59c4d8839576bc2bc838f70e62cc47ade1372ce7b95b3bc23c4c8b947c55cd792710325615e29c8f5bc4f49595b24e778aba3ed387e28a554ad93d1b22de7b8b320e29c29c889031ee778948c1222274538b93164251f15c1fc938ef2062bc6c873c3f92b04620d571b22ccf70a9082344848b947c8748c424349031ae21c40cb7a2a47c48c3490910a7b84d89d292304818871a25484d89d2e440c444b791b23e9194ea385792922240c5bc818570d61fd1515f29c48c59c1dc90ac657ca795e7b9b60fe14c3188b1664443b88522a276424938a287d17212991084a3e11e0cce184787d0956318c6093a15e454358ef26cb7))))))
(br 52 (br 178 (k 8 16 0x11f27e49c4193913f24e4e5131572d63648f927272818819612269d8758f727a47c4e8a713613a1b2454a78bb26d6b11627a3a46c90946c26c9ea0e1722b4418750c223c4e89b1b21363444e8d92a43444d9762c223c5d8af1a2ac90e918579111822a47490925612748cb9893a8e40ca729222222235cc08a71063052b24e8a82b4388ac95e2a5392aa4f48a9493dcdb0e916127a514ac8e9102344538408d126cad0458b917626d111024e8408510c2344a91092aa4545d93d2c644c81a365242e49f8d114e2bc418ad47ccf) (br 187 (k 7 17 0x29c3789f92b3dc6c84dac6176818568d92b23a44da2608b2742e9631b23dc5d90e1d2444a38c109e8c63bca70872bc484b78a91822e4458af0ae7589e86332e3bca293f1b23165d4ac8d951c364908af2223bca726c2a4508a711e63cbb48c2844452315e2262222bcac841136304bc8711d2524751168a89e8cd29235c5685690e26a2429192b13a5788b3dc26c458a120e40ca736c29c458af13646c8a9212e640ccf) (k 8 19 0x3dc5685c91e4546c87d10a22c53c9c91f18c1d43c8bb1d6304428ad15c53c319360f7272bc88f8bb2742a4d9136b185786b11629c508959ee3641bd635cc4dcad8a10af47c6ca061523645789b44c3ac8a91f29e1cc4e85391626c454758af1162746f0d92264548190e9d85388318244c568eb17632e60cc796b17653c9b11f1424f4398d9176274304508a793f46c8b0a91422ec6c91526c630b90a115e4f48a8851d42b87f1162744d8478a92061fc8f8d11365d8d921d230ad1521d24e91318215e5744289d2923a49c8579490c135c66a228a8a48d719a5841162844e95e9085493927a4ad090a113a15e8493d304f736c20c5389b172274574a4ac22a42a4848b911e47c459a210e22c4294f13a36a8489b484cf))) (br 178 (br 34 (k 8 17 0xaf15924e8a93927a2261728f9150af17247c3b9464e49d0a91463344197627246cf70cd0cd5447587d1722a229d991ca1d626cc10da1c440ca91a213629c3348f95a3ac5d89d0eb304750cd13619aa38b924e0ea4ec549251462751f13915e47d3d1151514e49e9ee11644c418cd14626cbb2dd230810ee3345148987319a3dcad0e22bc548a28ad1ae2744d92708f4549290330429c66a226d8248511022e42046c88526c3e88199103a194568590c215e20c3a89b4444249f88327a4a4569024e8818af19a444a712913a26c6c9392a4cf) (k 8 19 0x28e3361e44593a494939721dc6688394726c4545c8a117626c5188d92b08549c4548d91f316634a119b28d5f28e4185ac959ee5dc9387f1365989c8bb44c1fc668b91ee29c7588513a26c5d8428b90e63dc214458be13c3343aa3e518ae927252514a787f27a3ad1b15927a838a78ef24e44c444689162cc49c8987715e5085787519a5181dca3274454958ef15e574689360fe5d96e918ad859a3e1d41ca5c8af27415e47cc39612ae5352b2be5549c95b27a7b83dca115e2144e9b22ae64c3f9762924e47b9252221a23dc9c85c8751a2898832b46c85187f2ed4721c21c2148895e24e41d290fa0fe2bd15057a4641cf70d70814fc4d8af29cdb0bb0bb4244e4309722bc4f44e913272524a5856a361728393615a2bc4d85d29ccf)) (k 8 22 0x1f9cb0c63ac5549593d2f218ca79360e628a4fc909ee2b41f44588129c5d89b2cc2ed030a113a5e4b795b1362ed1312728a4249593d09914228c7b98f0ee214ab8b9222222b7a7e53c5149e8304d92e608b2843a8772225395713d25659cf74fc3f09e22a2147b8d913a1a24ac92935264a28872bc64cef48c1dc898cd23617ca784f1de1ee3bc2e5132923648190e2ec37a8e22a27a2bc93857a2a4d8bb10724649c888cd13614246c919272bca315724e455131665b8378af06f1821ae40c8993a8a83e94e2462462747d15a304f736c2bc5c8a713a40ccf)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).1 (Nat.shiftLeft 1 79), (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).2) :=
(br 93
(k 8 16 0xa789b22c328550550ca3d5610a910a194810811ca22d4111f344808c09531ce5648f9111292ee5d44446710239447c9d30c47c948730c67581f8671362146c85b0d1202364548e61860bc8f9271d63190ea590705b986092284448a95d4494508731867285a4428891ca524889ea0e63588722c0c6358532753d12926a48c4f43287d2c6ba88f9ca0c64e84285393a47c729861293948a84793a5c8a791627a22c1a5490a60cc4e8c32c628481a4e9088f9231ce284b089496128622aa4ab216e584689230e60bca988f3ac514af9632e25049e9612922929a8948a128260c1996332e958a723e43cf53dc3d49e89d1410aa26a808449592028f849d412728189e9ea1013329a93d10a3d5111b414ca091113a28e4e46796f40c928f515d13)
(br 117
(k 8 14 0x20e1745c9030e20a11f44c94720c458c31210908b7246ba8ce174548a994528253c918418c3174af15310645a2a584674c38690fe5cc57857a0613d1022650720c20c9188f0c64587a8b91d235c60845aa60c651c3f85708f1d245a460af24a3d50710a514834a41b45c83387f1723a43a48b10e918228630de26c2da0610715a1acaf2fe2e4459068a912276494b191f22619c4848fa0610e4a48f8358ad182838178c125247c8f20c282344409292924851514b40c4a4889212063c88730c3a44292710e3048b27416e318331532424fd1313a1fc2b8509750ae3d45782244e91e1425b85085f11e4ed530f544c631ac9585c49495252c5687f26a44c918572563985c8ad22660c918c120cf7)
(br 97 (k 8 18 0x204a488d27e484509111ca11a4acf5111159296bc8358bd8f228a3385b2869ea8e24a3a43c8c128a3942b4f54a423c909072061d24f49f94b2064e452d111b51f13d1593a49084f474849242468ad132ba8264670aa16c509828a8908e92921748182d8531d22b4438990d6578e48af0fa15a35272ca58d608c4196e326bf94727e8f8a59112424f4919931472524f492a86538fe44c454429490814a48186891147c608728538ad1a28a8478b72c64ed1f484164a49410da10a1144783294e304690c15153d0811ae304689811065148f90344c9d0c109d07e52c478a716e8f8938a724648460a0616e35c89a2215a47c3c85f106132274908830f23f86b2bc44c248a709a50a020c12741e42e9112345a4a69322bc388204468d6508468670aa1b44c84c8690aa1ac1d0521f4264af5645b47282f0d6234958a129e14d4b05713219cc194f0fe5648f90e214d9) (br 77 (k 8 19 0xd649d4307937e5bd2310628e4d4929870d63d4b70790fe444509253044947a94511a5c822cb70b710334e5ac1984f15caf1030ce22c328b711a18c6b14b2e443840c4090e3a44fc85123182a38818850e92642bc929522e8fe8a91301984f2bc3c8d588b2265b89093d25249c428419531169f8608af26e19d231fc0ae5145b8a90a920657a264546b8d6808c688522651cc396327a0d6888e71ea10a5147a90f1e43f89098128a222ae892a7228248529183246808908e90d68a89284d26e48c399791a24444449c8d14f4215012520fe234908e90d68aad61ea50490a0e57829839ad623c1ac89a8e296485291d200a48d152e45143e8a29432c648c11a76276899526788383f0ce10652cb183382f1cc504748a493d286908b69d835ca39015c4c592340c26a908a1a7a0aa6ba224a44f4819113d4a7) (br 69 (k 8 19 0x9d1475243c89083d27219c389232e20fd1f0b093b3dc539422924843c9294442222842852913a5c90e3042240d2358d90fe33c9f93b29e8a82a86f214938a293b1ad26e53ccf0b61fc2ba4614535ebb95f06d0ba1f4349b24042b94f19e194730448c12461cd3d10619e21d4f17258c2e48a9d249c7b8494ac9491822462148a8c15dc8099b5143a4908870fea79630748fe43d2750c530f71d249c378938791d267cc39372c63f83dcbd9065ccb18d65b95e0850e610a44453079304478a71272d21acb74f41cc8a8a19592e25a4564959494544553f28e9491f26a7b8454889412b43e88a9720a22043e8b923e27e4548f9ee4f55321cf503986929c9d88f2a614c3f8418311421ccaf0650a621447a421724545787308915a1cc8f1ac4ac808a702e1fc478f210a2223d4a3a2a2745c90e6b8569452822dc2842bc851ea52c51460a3e449270bd93f29635c5685b82f49c890d68085b92727513) (br 91 (k 6 11 0x90849cf51723691328e47c4f48992715e4287905b28a3d4a58b90b91eab18a5a2615e4e43c869224808d60f24048f8e91ee2a658ca591f2e48888f92729e58c839ea51c7f) (br 131 (k 6 10 0xba3648a88f90319e2b49fa4227a27ab88c12065853b09d13b454949721822749e8d90f215c1749e88f13a359ae23e14e28494a7a504f5) (br 71 (k 6 10 0x2a4538c10ad05e3d4b78a71829387a82d9012a48f8c144c1e40d86b0c114e9d85335c23e39cb19290f2678a724e274b9) (br 41 (k 8 16 0x438cf2c63a4939211ee24e47c958609590fe33c4ac8f9eea99032c67a94b11f0ae23e4e87a85d33c4d49c94124eb18f7296898d707f11549c868869492567b8572e4154328b911f2741c450855226204a38b917413a5c9d22a427416c2aa8e15c3990eb588985b0b91d251c7f17b17b65c65c6c941246cf9470e732e52c3996357cf70ae1b24948189d08922a40c4e8572e43d45c8f70d21cc928e92b4cf50c21ca391f19e1822e4f705b1ee49c51d1f44d7f) (k 8 17 0x4844486f1a23043e88514e35c5c89d8579ea29c2f8d70a715aa59211ac3644eca5b065fc2f93f10313a2e51f0a91ea1554721c0fe21d2714e2e4e90d91422147a84e8d716c1f450887112274898d61420b60b967d7b29644c6b60c2527a8bd96324239c9c85f13a5c8508851ea899ee0aa1e4609230a918253c19ac616d47125094afa44c92a8a6787b85f05f4ec21d4f1030851a2454a9159282568c13d4938748888f54a47b97235c2b07f29236411c398650d92143c9492067a88989d304738cf27619e40c344730d115260c6785f1d22746b2bc52c6793928e40c124508994542649d2e4171111421ad1e4d729d43))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).2 (Nat.shiftLeft 1 79)).1 (Nat.shiftLeft 1 160), ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).2 (Nat.shiftLeft 1 79)).2) :=
(br 103
(br 122 (k 6 14 0x551162dc9f88996622627a44c4196e4fc891b616606d0ea224cd2261a48f0451024dcae9352525d49b2b416e1244692926caf06711626c4ec9a95711e1a43598327a4183493d1023989a9750e62bd03166538f7) (k 8 19 0xb89251662a44294504f27e10629cb994336c50c459552e235a2a2ae9e8132548b7286274419ee10a7489089d27264cb1891a8640cdb0a71ee20c9093708b1323dc4189e8a915a5b4a1a424943eae20831ee26445a2a4dc92b3a24636c9f95d26e4855b16620e81a761663444e8339012066da8a579470732222642a87f0851121122143e9322e65bcbc88927a50c8d2bc10c3196e0b64443084915a5384548d93d202409522b655c359430ad1024d8248630991361ac31a7e5d416c319523dc8f0632861ac4d8ad11e539b613223c448530d218c50c8d88d0d6154328b710a404264379121a43e95e11e15ca288d29c8b0850492bc539031031b22bc4d95210a2048d8b70c61b2444ba91e569660ea234bb3344f44e4c9b1e5cc9f8ba89d15e3dc4da7607d11e599b22ec20c5683343489d23d9d10a888808db0d62cc5d94740d13))
(br 93
(k 8 19 0x4550328a23640c891ca16c4f47592115744c618669151ca4d9423b639cc688905b2dc9d1522262864d4b195b2564f49397f0d60ce75890a26418b195b0c660ca191b2be458438b32de16c509521a22143584288987d0d67592710e4188b27451481873143096274468ce538de29212caf88308329214c258660e649c4d4939ea394690a11d6524a90b31ea20ca706b0fa4e8668ba88b13a2424da260fa335231065b819c3ad491b25488893a4387a8e52ea524409110c21b20fc7a91129c5bc428750861ac8d95f31e44c1f8a28b71021d52528453cc792531a4e986478584a398f3942a8399ea49c0d24e54f1d612c3888511e6688d8871421d49b1861164846688917f24212cb78919861ac378ce23c4d94e2a47f)
(br 123
(k 8 21 0x2a64ec6313b13214c8b2465b83094525628a3f93f1452724ac992aa4d4b31732b22ccba84297f16e2cc7388f5541ac198b71669a95211a284a493b0a126a6d92b03e9ce2844d43e9d65489593f1891fc364a914e23c429662dccd14b19a554a28b485988927a274d94d51312b33e69c9f93d26a2fe4d47385f10e3395716f10a664408409732cc9e8a59832ba62435a6a29e1ac41a565b8db0a595719c4f529256538c12767a81c8692264ec468eb0e222c214b78211b24e43988d116a78198eb0d62cc4583f24655c3f9a70cd32e8d9ce0f550c59895b5e46c1b241889116a790e0fe3042e8850e648c469b61ea53c8d88da2a4ec759232dc1064686b1b25489596d0892ea4d43a8650e2458b326428a234832722646d93a28a3d4b18db1162645991b29c44c9d88508511a26a1cc8923c4c8898eb2ea4e8a73a4af)
(br 108
(k 8 19 0xd60d63d46085d1bc7387a81d13a1b427e35d152265490e0b7a463d48da7a1521bc9ca260a121c4e91367caf04ec6b28648d3d29c44c3386ba3628648c398f50fc1bc3a8870d70a6358831fc12c1b87323c1ac46ce70de0ba4e48987367caf10205d15e8989d30452c9f84685d1424f42f8ad11e6685715e5391627a0ca1749594313a2da3045088d2361ca35a7a0ce4444fc3e9420da4ac99334a710e2221b43a90113d284348830f52de5d42d9151064e4a28c0a2241cac91a3044e89c8871068988d8468650d2668750d627a264a790e27489b3e5798610a494214f5042a7a4fcbf8af11e0611944293210a5490e1021024ac5d15a0da4288f0650fa0d4378452a4538753343d49e9532fe11e2bc20c47a6a40c91ab60af60c5744cb3)
(br 128
(br 148 (k 3 5 0x15b34e26c9597f) (br 162 (k 5 11 0x508cd2aa30c5799b1572be3348d96f40c738bf95915956ca594f2269a8739134dc5fd2b) (k 8 22 0xd11ce23c4386f0d21b64f49d0438db664d89320af292939372ba5b86686b85d1d22745529c44cb306b1b65481646109215e14e52c9ea9215e2cc348b72e61f4a488f1326895d1132ba918b786929695ada1473444fd372465c46653d1693a4aeb2a0fa2dc5384395a5244cab210e26c4584d95d16e2b4892221f4cd07d2b2334448308a713a2cc5555454aea1b1306274a58d8a9e618a78b714e29ea58af2925e49ea4e35c2966b93d1ac445130a715235c23d1316e092748738739575d48194952c4fca78a78d752c124e96a47d15714e22655c5553d49c1f46d9b11d249c49d5740c1143a8d7574114a9654574938e71321f4409031271ce14e81b32aca6a27a27e4f4a5a6a392554458c315a6a45c48d9554f4bc8a48af0c640c6ba6e4d4a5a9e2d26545785506d33e30c408a91362b45799a9385b89915a39c40c630851322496956515)))
(br 148 (k 7 12 0x13f2ba644a58db05d1ce2bc48ca196f15450cdb6041f42743e899182538e710a728428a5b2a29635d771ce4f5252da11256c9589594f39c2f21fc959ce4954b51422c618479493265389b10e15a20c4d88118630252c93907107306418c329cdb0af4f4f5) (br 138 (br 78 (k 8 18 0x2e61b4409b112326a1b4a12e2624764724ecae252cad9573122253d0c15e46b50d14f27649c0fea79531822dc5393f2fe6249b8ab8af29657d2548457c50ca595b4ecbc92736c5513729e1824945b93748453c9393b13d312554be9690869082a460a9e2bd031a5a90690a123c3aca48a121410441a7a1ae40c6192736c4c835c5095e17c358411365fc3f95f0d723c9389929c26c4784783f88b48c8d2dc60b0217f10456c208db0d623c9296f52d45) (br 83 (k 7 17 0x14b28636c26c8898640c19ab799f1361546b90319f2061bc1ac478c336caf11618623cc1092ab65753f13f52d3b1430c1152224a1a9216c52c668b3186508a191b2bd2710d0c320e2869393552430c668a487f26c5b15b047a42305812bc554928c11432bd035642bc2d86310640c2bc9d9912b26694b142a289f97515a36c408491126641d42e9b12d2664478815246086697f32620c6da4e4dcf5) (br 68 (k 8 18 0x1230d64f4a98359830ce115a720624660d1b0450824f41e8310d6a18188868316d4668429391323358139c27a5cca191e64c818ab99b08616ccf92732640c4f1594e4db13d11e0ae6fc9184f2064d9d619a55c14c21b061ac264db1ce1b69b9161ce1d44690710a4f446c9b20c4844c8e70de1cc55c4790315724a5ccc990313cdb10605d2ea2a98128a3d4a1304a384c91b0870e636c4c86b0a1242265b506b19a36c4cb365788b08b1ce11a094a292310ada87588b0eb1161fc7310e3191e5681a43593619a2043f8ad132458c108b2963191b09e936514a583086d21c3584d9493d43d4ad8c10fe514a791b54c831532224ecab94f28e21c07c832b61fc6689d9112f25ec8b48cb7) (k 8 17 0x15a3d4264548e22144083044d91b2ea548549321161a2284af09b1ae3ad1b21c4dc4591b1ad3d1270a7a7a1ad1b15929e49d3f1824e54b07588327e53c468c3116d48608af11626d590aa6041045788513635ca115a9089c9230ad1669389b036841116264328710c20b4ad152ba83489c83f2cc468a94fc30ce786b1162724443899f15a4d95e6686b88524e21ca290313d28665c81973272578c31ea6d826c3899b0b221caf0d618c27e348af0aa3d423c8d9373320da53c4285515e22c39ad24e4870af1110da1244091e668578552b219a102e48529095a15a608cd97f27e57ca78cead2204d49992962f23043690d19d32a5e4ae86b2fa435a91a449ca58c126e7a9422922224d49d9030531270decd8c32bc11e4d8c30b617c2bcad2dccd26475)))) (k 8 14 0x2bc3295b2de3945d47288f0e52221ca20935186578c11492a42dc7586128426c458b708f1571ae1fc9b1165bca58ea1024448565453c55d551ca29655d136a46907f1b630cb796910a2dc1ae9094b02d2de184a59caba8a95b42bcbb9572222c29d8ae9215b45c4189493344ec938e9127276184cd2b2aa8a48af1492962846b91b49c55ca495556488a6a0c228430491ab29284e881142728af83f8730ea3045c4408ba5089394b1164684185d224f50c11861743349e86b16327a1ad252da51458c6b8ea394a10a5a6a555110b19065fcb989e925182174959867a90351ca7))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).2 (Nat.shiftLeft 1 79)).1, Nat.lor ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1 (Nat.shiftLeft 1 139), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2).2 (Nat.shiftLeft 1 79)).2 (Nat.shiftLeft 1 160)) :=
(br 115
(br 93
(k 7 25 0x14529255c9c86727a4d493840a420aa19cbfade46c3585c9210ce4d4a28f52364f44f18657c4851f13d23e3dcb32963341ea8f87d2be49c8b042a4249c484889953347f0830ce3d43d43f942548cf1290aa22c8d88096f27a2843e88531e52c691861d41c4888f51522e4cf10e4d86183790e1ac23e418c3214938cf11626c9d)
(br 92
(k 7 14 0x53ca586b2da2b49589b1d207213c9a9252564484292521a19a8889f93927610c3c92515e9089d13904d8534d54f2da3d4a284f4a42755b33c2b4748f510e13a53cb984311248ceb05693a618b347c23ca196129a5249f84489913a2b53921a13a15cac93b484264399232762249089d2922b42743595e7583686111e10a4c832a72434909552ccf7)
(br 89 (k 8 17 0x10622c8888715a1249082d10a26a4dc8f92514b4a4568e913f1d25d4a58ad2aa20c45ada2a8a48c12527a84c89b0ad13649cc314b195252554a593527e1f5271d4aca0227e1425488111e2b45144293210622c4299525223c5687d2aa4d47513915a584908ae11623c2644582b11ea783a8530f2132438ad1d62422b48b15caf0a587e2bc9f867152234479492b27a9ee08f15227e55c9286521d3d043855514549ee15a3c8b193f07910623c1c46086f08617454ab257a4e11e11e3c83687910a5d49290e24a1d4af13d284c3364514b88a91325ac2388f08a87323cabade2b25153d05d1d2404889210e925210a9091a578a49113d4cf) (br 84 (k 7 12 0x3347b87110e284524f524e26a3344387f28a49c808c22742368a8ac9210fe5143c86c90e5782343fa927a90627e2922045693a5642364787915a3f852c438c11fc9f8e675821440a4210a5089a86510a10e8a9292742869f94b29e23c3c84c8792bd0112117313948ca1a761324e4cd33c9b) (br 86 (k 8 15 0xf230c08e7a8f720449cd089d2e229e684c888952c9e82489a9ea184f72843d41c42295e30c4d92b5844541d43c9866083198d27a5a44e87925227647c9e96d2525089392906910a57959186b086188b304e90c310e08a1fc9b11a0ea4940543a91f4d4a116d2fa4a4ac88919eb0a720d63ac8f87596d29e22db509d22a6d8cf0a106b3ac618a7ada9e83693926a1fc3ac4e47f47c7a8a19231326799a888a796322232a48caf2b24ec6096107526a2da5653915945456460a4e4448336436c4589b2224f4b788502945433d0313520627a26c6d90366c45a8a10623ca58370d6296ac93d23e2969482a8a110e29653caca6a4ac9ea8a6185084f0de0ae4387494b1351429e943252514c30af13a21ca289a8f24d8578830fe5148b49d01) (br 64 (k 0 0 0x0) (br 96 (k 7 15 0x1ca5144585d13f19347c2748a94523c6c9863d44549e91b2b64046c89488da2a4eca19ee0d258ce920615712950cf71d21fc394469b63984193d202364c308d2023648b11506d08b1d47a9124a46c8790fa1b21d4a786c8ca2248d23c0fa1d4c387f28a6d87911528a3acf7264af) (br 76 (k 6 12 0x5d4728db22a3ac4581491b0db0523a48d9294549b0a48e91124a43aa2a30c4e43a8e52526c8a28469151d24a44294922cf72841d45550d1813120eaa48d927e4dd152521b21b2be94d10aa2a0222a0ea284cd10a3ad11) (br 78 (k 7 13 0x18620c30ca184f404948cf27210e2243584f1454e53d13d186404a29b61063ac4d843a0229e888438358d220c30c7d4844ec9194f2c626c2d94336c8f07920604c7288d0d6222284a287d30c4190a08d31a478359d636cf715b28640c9c81491b1b623c81a4e53ce9) (k 8 15 0x1d4928d698526a7a84a4e919a2924d46684a3d44284592311b0a61bc830e63f8c314f2da14cab8691111864e490a7a3d47545436cc387f2f610622daf0db0d658ca188357c3347a85f0fe1789596f07e46cc78a18530d2234171d222d971630439125149a95d20c2b88b53cf71570750e25ec831160ea215270d629e4f5451868084683a8e526a46c459ee2724943799a6c82e8690a626a3957324a53c3648a9251d47a88a8f50f53dc3f8710710fe2d89d8d60fe458eb224284398750e23dc20c4ec712c256488841911194d90f70864491a478b786507a2ba948b588f0eb24253d110e28a8a7a022421f466a060fe224809031bb2524542728421453d110ba104388be85704149c35a02236678e51010d63a43e9421e4690cd1421043348191b11e1c488929224454668850e65c41cc1491b1c4cf2349b))))))))))
(br 97
(br 78
(br 137 (k 7 16 0xa398d27a1f440c2795e2728f8b917908656c8085b8bb0ce1b25794713c2dd1f0ec364bd90d1ac6b88f87d2022f8888bb27a36455c2392310a4049c8b91760ad1f0be50c2143388d2bc830348b915a5b4a10af0562ec16e2bc5094b17634a7a9086514501a1946c91f2ae8085c8bb2ea5b442a224789a97327a2dcc693b28e4e42f85d9252724048f05f4fc9b) (br 109 (k 7 15 0x9b21e0ea4784189e97355c8390f27e22a444ca9010a1272214b09012225556d2525148f2b43f88893913249c2793b14241c5689d92322224a1d4839424794e2f616c359390889392423f8ad0f21aca70851f40ec3595714e508909391454a48091523caf) (br 144 (k 8 17 0x4794310316d2be54ca49294542dc4d88f4d47284189e90a47c1fc8f11524e4a43e9350591fc4d96e0fa154b4955304614aa935206454b9176ca85694331a35c2f8b911f16c3e8bb0570be2343a8851764d82f84391f0fa2ec4f23c6249494d16e2bc2dc4793d136ca8fe1485d9430e54a4b793f276b0a9e2ae454948adae62ec2bc819572b6a685daaa32e284538bb2b6a18889152ae9f83c8ad08220c538b688113620c439812841a51110a9e8ad83129a4d4b0a769185c87d0610fa2b92711527a49cb69290ae19c4316d10a1a45c98f58539) (k 8 18 0x808ad2d249c4d5492c226a444b49614a42b4d72762529f98d1112c2524309152764045da1a1d651c3ac939454a4ad9035ec4fca39251c50ae8f9611111725144291f4a5391b22924946c92b11127e35c87af647c604888692be5242b91f1b29c8d625247c47d111a214e808d91e435c22aa79355248888891518236442b2a4e426c284691ae1ae4ec9c8d6c08b08a49391ae444ca8bd9391ad1510a39494ada0d9404429793123449c8b08d11395c42852918246840450a52624bc8c11a2585955153d))))
(br 93 (k 7 12 0xb66343d4a48810c24448f0a292946c81a1e252454468491154948797211a25646d0f24a2044288323e0d626a45442a4222a46c38885334898a591b2424f4ba8731ea1d52523ca10e52365644092112123c9e86c8f52225fc334908fe338ba91b11e4f45fc672844847291b2e4a7) (br 108 (k 8 17 0x21c6689488647c6087f13b2725749a87910e44d110c12265641d5012222226683a8e518221c808fa4c84387d24a4e43886b20211a0d42c8710ba514928f54f43a8a284127a4947aa262261d43e88f304a110221417c878af23e3d418c3391b2145bc3e8851cc47c83111032b1253d150fa1024292507d0f217c878e623e4ac15867236419322222028a87d24a1d45143e9823d46688523c3f96605d0d25153d00c42e8d646c27a7a0d619cb88f24091118206532218412a925b49c88da02534929110169450ba534c1202444792643d43d4578d61ea1cc46a961543e9420e64942a92b0fa0e62bc3ea723d44ac3985d0aa1a432a225643c901334a7) (br 128 (k 8 23 0x4f0660c4ba8cd0da4a42893d28a23e3c8670c615e1e43a876204c681d86b21c818a787521e4549091111e4d88f8631366087d0732b6134218398fe3a419c4787d28a1fc7922621c52c6091347c26c3f8af29e2b48aa0610e1949aa224c8ca94d1494a4578a72362048f9272261661ac5792b0e610e5686d14e20447c538af10221c354d44788f8af1350a653c6b91e28a1849a8ad21c4c8814544ac5b4cc98f32a55cb9a7a0c21f44d8a711e29e14e2a8431cc20c188ca9432b4959732bc36a6a2ba5cc5689b25651cbc9691025b4a48868d24f5151d4a1) (br 83 (br 77 (k 5 8 0x1a43a92319c40888860a2a4a57f0c10c13d43343f9151068881fa769f89e9392224a50f) (k 8 18 0x4e490890a3e2c27a8af063012888909151210f2ac9252525147a8484691ea4098222a1b44843e9250f28385d2c20f21a42e9ea444b908d93f2464e53d21a4a44546648d98131a236514c0a2aa48ad87908e47d292042b48f96324e4ecb089c927286604a4a520f23353d484554338ad31a1e41843ca7a29a5c49d89eaaa5849a9ea0ba1e4669155dc51cbcac64a486a224687493d26a2420cc2d8ea1ac9484f0c624255ca5a3e2da20c368db19a1740b4608af1b617466872272174b68cd07458d0728a49429636c75222174f523c4d44e49e96341ca292b0823d4184a28412c24942a89ea0e4ac7a9060aa4ac208f51d48d11f11a3d47d10722a3d43a494a7a2c636c749490ba3688786b1d258c73204a118120622a5a4948752841cc3687f26a1e44d4468792c6668b9444444aa86d1ca1d4408399292064447930499)) (k 8 15 0x48456cab83e19c7a8ac9c92348d92908f0aa46c4090f0b710a469360da2dc4d8831212f24fc9284da5227e20cbaada2a8568d246c7a9420a11a29f91b2644842cc419422dca48992526085082a86710ca19031594e4948608852524e4a4841a7a3d413c218672344cb365782c9470d620cba99518219a2046892109e5d48d8c11d24784843a83a85d10a4446923c288d110e5786886895a2046088310a222564749724c87a9110670ca184609661326d4219032365c93610a1821820f529272344888cd0d64843181ad4715e6548d2b4564689451ca3043e8889060714f4668e92bc124344888cd51cad14b2e49947c7f))))))
(br 169
(br 43
(br 93 (k 6 10 0x14f22240c878850e23945c85988b0fe222484949032e422c4d92521e1fcf514f09e8994222612c4d90f10e3ac9d) (br 89 (k 6 13 0x8f91b1ea4445144f4a288d2361549299a0aa494b90af27a1cc5691119a7a9132841cc438f723610e1162991b53c23e49423aae4fd130a119e184b91d64c82f82e8fe0ba2e4458730fa2644a4f533c444898cf4049b) (k 8 17 0x1cc154158630de6690f0fe2c2494ac9ea272484949ae3ac8b1152ae242274aaa220ea679290cf3d49b08522222244c749712643a4669450de4ac8789d08d1fca11ea1ea55cad14525617d1f12b2422743594721e1fc5691f25213a4190e1212725653f145274275291491ea678e526cb909b1ea2024543f8749211ae4548b284c10f708d4543d4a795d23e4f5292c21ae334aba7225236435a22226608948d90fe35c3785087f1ae4c88d0cc48489889182748cf0f701d22640c6b2d616ceb03a88d4e4278430fe2725149e8958be1fc9f9830ad0d6114dd87a98765d6b1b52ae53c9f90f50c5cca79032468da2a0aa5846894911329e4fc8da426783596b14311a3952109e0863ac8d8533a52926caf)))
(br 34 (k 8 17 0x908cd11e0dc238e922c4d84e93d2523dc3f91f1ea364a90711d61ee2348f89915a3d48b06b26cb911f15a0ba3a4238371843f8d92cc13c5987f2ec206928752c26244dcd108113a2b49e9613a46549e8cd13d176274549021d42bc274a79160f5152aa9085694513226d0100f21e2e4b090124218c409254a4584409ea6783e87f1ea3ac578238af2024d88f8692c22bc3dc8f8ad13a15a26c4e93b4dc15a2748f8695c53d484a288a8690470fe514614e47a81044694b19a2651509b28e2e48f94b2264e8bb444334a29154048b0630d22bc67901139166514809321d2184408c119e5149090126c5d8808992a43d0cf1994f49b8aa89d91f4dca78b09594f4e91ea51ca290156cb70af91641c3f8d716628a3342d8d72523d434911202478888d7166578eb1761061a22b459ab63641ee1e95b23c8095227a23c4f48328a404948bb1453124a4b891115f3ac5685b1ae458d92746f) (br 52 (k 8 17 0x311ea18c408ba8d928a1b2578ac9452e47a9112724795a35c3942928a9031ca9d93928a28a18272a261ca484b91ae3d4a11152725148f8871b21b2898d707f1b27a9520c6214478a92362924e49d93f2364ac3f9ee10315a9096122227e2fa5ed37236ad93a22a1bc448ad1150de1fc871cceb11323e1fc47c2591b23c3d4454a28eb10c8d95227a52423d752724e9762224eca28a293d2721bc2fa2630422a444b9182758d70c12bc23c8d8eb149176304758c60ba14c871010aa3054512123e2bc9e8bb0e2304e51ea5091628e1544288b0611ac0b4468c11423188712115a17c508af1d453c7f0e51520b72924fc959555bca3a2a1fc23c608b721e1fc8b2743942a9032360b621c2591e2362e4ac93943c3f9761d246c5245d9551722de4e4a593f2ae4f4a4a2a908f533c554ba87519e2dc8a9454049b) (br 70 (br 91 (k 7 16 0x15e2244391f0831fc52c9c8851ee2047a86128a0af1066794528e184358bb21e4d8991820b61ac9d22c1ee454f50fa5649b8cd0a12c2748454b31d644c9b93d0fa9082a8bb2262267a85d99a88867a8aba84587d28a2520ca1b440a2a224b91ea0fe1746791f1ee59857a4644d5b) (br 103 (k 6 13 0x5688f1591645c8bb1d21e436838ac22a4252524b915a2ec548d913a4089e92923e40c564aaab62e216c8d92909b2748b0e927a2ec4e8a92062ae5688f5d5211130ca3d4d1) (k 8 16 0x7a8711b216c608ad1ae1ee16c569d60fe3041790f15a0fe3046c90f15a8d91f22c27413c479721d4358ad26c3342a4509ee1ea2b45092923e08c7f2cc43cb594310a1fc8f9762263643e8b913a35c7585691505d1fc2187b9b227413a3644328646c3f89085f3ddc31d6578758f50f522210c3f9723345782bc7b8d92b44e8564587b8b92b63948d9030fe1ee0ac4291b2a44587593a5d8b31bc26ca48d10da2745d8a915e23e166579870f5222184578cd1fca290355c2b46c8e513a2ec4d88a8d913a548af5ac47c878e515e1522ec9d8af50c2b23d47f13a3645d8af07f2468faae0b8548b09ea1ae6c85995e3a4ab90305c8d74a4928a7ac2a485c89d15e2ec36a2227e4a52146c2843a8ad1723ac4d8b31763444e83893f1b24ec4e8af25218d870598e2284568d156c0e2184a11a2a28d723c87))) (br 91 (k 7 12 0x3587910e335112261ee33c3c8c12bc19e4d9ea29219a8092324a5f49c90a22621c5c8990c22842bc2e8851523585785791110a4c9160af24621515202202484318f533c9b06f11621c5488f2263348f9761e84391311e2c25249b91324a564a295e3344ac9e8cd4442b4548a13d575) (k 8 21 0x3046684110626417c4c8b910635c8f11227439843cb788f4044489d26c4044489d1ae364398668531d616c2a8fe0dc2391f0a111e2142389d23e5c8c122c2a44e89b2365d85bca791b3dc46c898a913a6c86c91e1c45c86687f07f3d41fcd70449470fea790f2e4608358992bc8b09d1163044c8731527588d8530c21fcb308f26e3ac3f8398f53643888b152274bb1bc1ea47c6686d1ac3a8d710323e3647a9062ae3d49d93622a75810c359455d48189b9d61fc1183d10a2644595e15e21e2bcf724653c6b88794f26c8f8731065c8758f524a18c3886123617c378432ae2ea478b90d92024c89b05790a10c3085f0e22024d8fe5981b44e94510a2bd292aa22a929210f510a4547b901242be80a88f13a26c1b4f50b4a91390fe4447a92b0b640c8f9764385c8af13a3d42245d8f50bb23c364458bb274750d91130852cc4788334494901264cf))))))
(br 70
(br 187
(br 89 (k 6 11 0x2423445085f02f29e43c8d88f184194630f50565244c8af15c20438854b760850c64d857116c38898b91ea688a4a066782b88f0630e65486f11b0ae5097619a0ac4445791e3dc2e4669d205623c818496eca7) (k 8 17 0x1241f8cf08d8ca5c8f515a3043d45689e9ae49cdb0888cf29c608a126c274378872be2a4508a72ec29c5d82b4f533c1945d88f36421c6d9492522ecf758c35cad8cd0d61ae15e4ed5b32a3ac359292245249e92b2523045489d92b116578cd3dc3443499e364484484bb2226d413c358cf15e948568af364334f758c1ac678678c10c64d8bb15215e22252433c5da7a4d8d90612b4548d2345431cc2b4749110c6274948b90af13aad88b02f95e30417c509111d2222949121822e47588b274570752763a45091128a31256cb89452b24453d1454a4a70470a72762bc8b15b2866d9ee36423c6c9769187593d1822a4478db1363165d84d8b933c6c8ab8c11b22b51115714274a26242304568eb1b61bc54862c5083f26c524750de21c4e95e0d616cc797f29c46c8789d2b61bc5496f14e5d8408af0fa2b45d99e36503))
(br 205
(br 148 (k 7 14 0x21450887925292b8991182a285392b30660429ec0979322a28c08a749cf509a93d57c6456314e5345749c9912e258c8f84594d3d4b90870b32564c89d15275848c5983f0e650ca111e5782cceb2c623c319827b83dc678890fec08448fa06635e9a88b22a5c84793926e5349f93d3ac454a49431ca93a42139454b889b26a11e22c4d88909e274af23e0b34544382d0fa1543a92518247c15c4789b2bceb04d95e2ba3948549ce9) (br 136 (k 7 14 0x4d47a85389b2ec5c8b713713b524919430eb4e5150578a72cc91a3e3641a435cb99431ac3c88f86b09b1d65d8d915729ccd11b2e60f2604ab9872cca19ea9e82796f0ba26a668ab94f4ec554eb1552ae2ec4e8449870fe23c598bb60466a7a58c4ec8a8b315f29a5544e88f3ac5785799a8fa4215e1668f8d797615e2ecd944c454568a72c653cdb) (br 144 (k 8 14 0x2e49d2ba63449d4914927640cab94f0ad1125344eab66782086531a1822dc668b93222bc59a9a2fe5acd28bb2e24fc58d57554494be9555251f0ad142112104418551424e45793a272214cab1a2ae5743442a8ad554b89727b8408ad3224ecaf8eb13728626caf8eb5d426aa797f20e5cc53d3717d30aa1aba49464492a7224eaa84d85d2be5ad4945455422c4d86b4d411e3988308b1432e64da762765cc5d91f3ac2b42bd3508f2745d94349c47c5d8ad9816bd131a422a578cf16e15e284a91711422ec9b3353d) (k 8 18 0xaf14e4d48187310e3ac2a87d17258ca78cf09b11e6444c92517513b29eb8991454428c88669669e83a89d3a46d84d8b70b711e5484d97311f1422149d91b0f259a7a142274e914727a19e4544e9526d9020b30e64093b040ae2224508731ae2bd4509e935112538af36c7490d5845c4598a10ea3a440c9d23e1f46c9820cf3d4d15248988f8f71b223c454750f711e26c3a9661162bc9d9252b45d8b913d2be4d47292513636c89855c91a2a494cd1721f43a83e94514e4ac4d8410cd2921a86c9870fe5e44d90a1ee5cc9d9711d25f51527ac08ae8d90fa2e46045c8fe40d9128436cb78568bb0fa6c93d5842145c8a113b19e47c47d0344c2153d34539))))
(br 196
(br 136 (k 7 11 0x6687f31644c4d83089b19a48c6b94e2743347a88793611e58c7a8668de15ca713d24658ca7879275470cd17244c428a596322629d551132965c4b19ea8f8aa8aab022e4668909553022e4669d63d5150ad0552964e48313a2ecd9) (br 156 (k 6 13 0x2249e8b928a09a4f44e86a6046c90d10a0b709a125911b6704d885bb0229ce511f1d42269287526a2ae3ad152c627ac08c68fa19a454c6ab249d2117923e4f4ac84e8821362643c8b331a2a47d09d2e4d1) (br 108 (k 5 11 0x4f44285921a1d43342e87510a5843e8991842a47b8730fa284668bb2046083e8a9362454c88c11322b559) (k 8 16 0x33c459630328551ee3088f29c5489d1451451ee3098131a0d71843d43999a1ae3ca7a275710538831ae2ed3d1122742cc5d85d90e2a43e8549ae30ac24343dc5d4a59272c6bc8428754f4224668732566645c87d49419d0d28449c5c89b28e47c5141e44d8cf3d53d3442744089b0f2224868959ee1d48f98208513a53c66b02644508c10c127a1d4128cd10a0647292526aac89e8c11cab09d21422ec8f88192726ebf95d11f1ca2ec7bb1a33a494b89610411b65789293649c9d15919a40ca588515e6445749a93f19a8f9250eb2b647c578cd4dcc0826cc695919a614b98608811753b1cf30257d27525150af11f2e22853511f0fe2bc5099a29e55caf95d29217530253d232269a9850633023347584927e60cab9494543ac8f9cf30244ca68c093b30e57d7530a2b65ccaf94b23e8aae2348854f521))))
(br 136 (k 7 16 0x1130d64841065b87112923e0dc478712bc6b89916629d810a69212ba8f87907f2964ad2914e5c8bc89b3342bcbe93d12927a5d8d92145bc1752108735ca58a597d2f25c8b79212e24e46c99a252574a59470c384113a55cb98b36053d3ad1512b33226c538cc8a73022bc3454d2fa58c9aa3e26e8a89e8874a4f5) (br 104 (k 5 11 0x9193524e4f41ca44cac8851728f89a94240d3911f1ee4f54913d2ae4dc9398d0cf0f255c939364acf5) (br 96 (k 5 13 0x2424ac949431436043021fcaf1b2939b50c635d151d624e3648689b3944f4939491ae44d25) (br 56 (k 6 14 0x8191f2ba51c358ad1722ec728308ad24a1e4728bb4a45d4728f511e2ecd91d20b31765c442925334568b90a69352fa3dcf51ae949422de2bc7293d13d136224679594a42bc9c9590d21161a4ad36561) (k 8 18 0x3643a49e9391b2348eb10a26e33c6c94d13d4d46bca693d4a4f50478b715e4541a93d1351046c8850fa0d2614929712ba5344299a2c2214ae94d2e2494b94e42cc3dcb88312e44d8105810fa534eb27a0da534b88579872be5bc9fa7a3dcf512510e6ba522e65d4ab9073222de35c35d3525218c8388399a252574b945435c750b928e584be8cd2145846b8db19a1ac3a99110a5c44a52558d49284ac88f90319a084309813064e4928a10af23e728ad9811721362a4bb1ca1ca8f8109eec688191f1732061eeca91f1d46a49a9390827289c97d1ca4293a1a92ea50cbe94b26eae98524a30250cbf97d24aac8b7a722965ac349032ba5cd490632065ccc095d5c5150851ca22c3949aab65c48a88a9490ba0c4a684291556c29c8fab25c4b90b322a28441cad9731668f9d615e2745399f11226c56a4e948c089197315e758a594f2be55cc195b4d4429254f521))))))))
(br 187 (br 52 (br 77 (k 7 17 0x1ac2790f0db2863a43595e2a46094913f1a514214c6d96b50c4e9032461822b446c53d2320657b062ae53ca29550ba5647489f95715c15d035bc28660c818a190336c2595e1d2484ad15235a2a1422a45790328a21e0fa6085f1ae06614c398e90d12143e95e2b855cad2b251450caf1ad01088a461cc1cc568db13a2a4258792061f4af29c2747291b11e43cbb11517658c9e9131552b24044ed631751522ec80a26908b1a365cccf) (k 8 19 0x1f19e484444670f21d22ae4850126a8989d07335c7b8f508505e2844e88999e3dc918f52a42847b98220655cb18670f728a2147315528a484508ad0b6242ad9733062764f4b994909616cf72862c650c6b23caf08f0d61cc50840d1340448c909ee2462022427b9930ae58c358e62862748aa065787a86b1420d64e9524389a94524e4fc3a82312719e8183d4f704ec888612243e8a91023d48f19e3387913a3183e85d1aca71130732a44e85499e48c44c2790f11e0d63d4a921c50c919030c65397627a2b48a87311513a1ac6f12113a13c8891514913a548bb21c579d626a524b091111322248cbb27a30448c9086312122a21c898e914928a7b97213a609423642845c8e90ce2f66b8c119e58c224aa9592222225ca460aa3994e0ba1246087111e3644f46c8db11e12c2a87329cb18cf2bc8b)) (k 8 19 0x1131ea3789d21e2fe3ac2790f21c46c5b4b786b2ae4a53f21e33c7a93622228644c9189d2847a84e86b27e1cc8990f21c2141ac9d09d4a4484319111ea60c8999e4d9720ea204c112722a0ac6d85f0ce274224db9872f649c22c3a8672649b0de13f2ae33c1394f26c9388b0de264484748d70be1ac7ba8621c731112421d4a783a9b63ac2d89d14f2de19a4c936918398990de21c359271230a11369aa2a33d032bc1f44583a8e626a1f481a261ee5c8eb0f715e3448892521c22c9491308994f15e1f5351321023a8f53dc2644091319a809421021028088726cb30672261cc2987d09e26c4388521e33c1bc9d2ec26c888611123045987d1ea40c278a10d7274364ac88924e33c7a84f13a26c819021d22742e8c115a1e4448de1022cc6b8cd264a7)) (br 78 (k 7 16 0xe914e365271765145847b8e92e422c7b8bb3ac4549e8908db14e136438d949c1fc338a724e29e4d95e2ec11e5d89b2c2758b928a9182994f0c65149388d95724649ca38e92de4449d9452722ae8a9362760944d9d62ed03) (br 80 (k 7 15 0x5d8870db1162ec7d0f715e6546691f2b420c358610fe65444cf723e092224908ad334551491491ae9f97d24e6d4574808a70a7176308899953442c8539011d2524c14f4154609014448685d87314e09e3a45391f1543dc9d8d714e3085d8a715e3e8cc96923e29c5d8539010f5954d47528a29649c5d8e921a23e2ed3915d2424d4a28e91f4e50c10ba1245a466a6a2b4f5) (br 84 (k 7 12 0xb08cf17621451c204cd2c21f44285d5241944291506120c5d91f404454429590a26c9391491150c621c1ac854049d93911528a4e4cf0f50ce5642190f2ec9b12315e3d4358809212462b4938af20c398bb10315a20c318cf26ca7) (k 8 16 0x1145c86f10e2e248480911574608f51110f20f25d4aa9452724d5131ae3d4db0831ee2dc399153ac3343a84b1572763ac6b0fe16c1d45c859182418871571230fe9e9490494d4202919ee182222334a2a464051536c6c95e2ec44c3a86319e2927a90321e10a28a4e48d99e19c5250122a43cb70b495521444cba82aaaa2aa9c99e5145acab890a4620c81a2a394af1392ea3d4309451590aa9089c93f2222bc5749090a8a8338550c218c88915195215011025682b90128a083454a29132dc7a8e50c6204568790fa608a49591021134e4cf1d21d2565152e49b0552c64042066b8cd15e3a9450fa1065246b86f2060832064ec88a2aaa94517418c40873176478f509b1d21ae1cca288315c378f50418ba1cc3e9026087a88324e35c398af0d715e23c228f50f51b649c8322441c6d8570c6204878670fe4d95a22a4e4b89112e4a7)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1 (Nat.shiftLeft 1 115), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2) :=
(br 136
(br 122 (k 8 14 0x52cce93f2c60f60e4278731fc1cc58c569b652c9e8b74ac2dc5c93d15e52442a3627a20c5b89f93510e2e4a314b0f62344385b88728421c9f1fd1f1665041b6418578e630c59821caaa7e2e654c618b31d69ea3e11234eb693f29e0e2284b788b0ce4fd1f4e42dc579491b64fc5251b28e28d2928223621c8f88f8450da19cce8ea0530c6c2aa69ba2a2724dc9591b11f52c458458458514ac9b86f236668a693d2962e84288d282454949490de50c9b94626c28c959432ea4f97627a47c418cd22a2cccf) (br 132 (k 6 11 0x17627a21c519392744e4309712de5685b84f0e62ec551320e6334264508a31b413266ae208264450aba2864e48f93d195651b611a5c4a38d913233caa8c117259575) (br 117 (k 8 17 0x4545791b11f0fe1d4449391150a623c4195e13a5d90e11a2745d890a062fe57ca3a3647c1cc5d88094b17650ca3a0646d771ac21ca4846976304508ba10a3c84389d2be2b40925a4a097d454af9852842ec0948923e27a29e9a86510e4d8b303693907a224872b44cb022085b8af10647c47c9187927256807a438ea508194872524c8918bb13a1e4aa92923e2645685b8ad1361c44c85d454264650b442ada22a40c4548d9232bc4041aca4a2a214aa94f0b729e50d3527e47c94a9607b16e48cca93529630d1518247d211545fca793f13e47c818aa9511032369a9750ca908992e4594a59412724d45b89929229e4ac468991d422c9a8990991d51f17223e0aa428431361d4438b72eccd) (br 102 (k 7 14 0x154458b926a284328328b9142b684d9492424f45b8b293925656895899242524750af08fa7a4dca093926a56a9e8a8378870c626a47cb18ea5b4428a796d0430f21fc7b10a21c3193623618c8f94310e4789e9410ea434429320572c61fcaf0ee469b21322143584291b26a4549b09088726c4c9722ba4d43d91b17210a46c3d9324844395e22ccf0b90a61dc4d88b0550de1fc47c1862886f53d1512b07f59485284bb) (k 8 18 0x26a4a44d4595a910e8f83490a40c2144352920610e1451f1323f8274ad142265010b33644d42a8a32ec32a21c518ae584a38349474ac9f83c93535e21ca3a3e40c1bc418872061e423e4a4958b76046140428c4e9350f21544286911a6c84d42a885284bb0851322b45b42e9214544549092913e2dcc093d0d24485044f1b61e4b08852745049f93d0d21e4d903c88d0e623ca34dc36c9085129a50d0308aaae14226c4486915550c16c338850f6a0ade10121ca68992868193926a65c484598db14320626c3797b60c6ca560ce28d3f15c2ce5753d0aa40c9b83c85b11626c4544289b2752133caf09092b61c9a99d0a347c8189a8871464a48193a24650c9c9352064dcba84f8ef11e13620c4293a9099e08928c5744f8a321cbb2e54f)))))
(br 138
(br 122
(k 8 20 0x14206d2b41b4b28752857115262411223c6189f1ee608a952454c9591b28a23421c2993b26e15a30c2e8b325626c56ca991b26e4ac810610aa0c26544195a30c516144ac569950b2204acb321020ec2c8ad95329617c4d9651762bc892daa4aa22a41364087115e08f14656c3a8611b4208cc92b302544812b41365247f11a63cad8bb2a57109f89d88f2e659c9fa9e2a223d373dc2bc8d80888907a3dca28a94fca30f72365441fc479716dd4b2852914b1b64e4a48a919e2a252c9293d30246c9f91f18c60826d712b22d2524548db2b65652927211b4a4cd98b2a236c4d92519a4f4b79592724fc8faa6418a48bb13d19a508c130d470cf10a2245d5490cf1ee56cb38851125252906d967276519493069b95d1752aa5eca393f1750690e6204598a14f49f9825143f8eb49d41)
(br 102
(br 84 (k 7 15 0x13f1ee9589a93927a2b653c1f97311e2294715a195592361064d41b44688d8caa490215b28e8d8568874fc578408eb28a49c9a8fe27653c3b9ee06a1943d90333d410252925043183508d04a0d4a31361cc7b89a88d1410947f28426c4093f19e20d21) (br 93 (k 5 9 0x21c6787f0672f615151c9192147c4d86f28c46c1d9271d63065c4a087f2461f847ca39234e440921144a1) (br 91 (k 7 12 0x5685188d4d426c478995242242644495b2e29c87f1442b44d8a32de1443382788d13623c3dc1f959265492042043183f11e2764d85788b1d6094478c30af11e062094890ee4d8832642360555326a56a8208f27620caf11f2be0f4a30d21122bc3491a1fd21) (k 8 16 0x4ed391d21d44192b23623c33c1388f0da3a47b91b5449089d9490a64fc24e22c35a764d8690fe24647823c3aa4654c48c958292924853b544890551392fa6c9711ee256514d792713653c1ac46af22d2054908351b2caa6a10e276a892148ca112b1d2614c09592a240c23c36875082224508ca8a13642c90d48ca493211b242438338531d454c4592123c59cac9360ce4949399f2360ce604412641b4418550d20a61b44789b1061ac3f8ce50a8211b204a09692722ca26c40939234ac84d9322b61044c8ea0da1bc398410a220c3a8570fe1acaf30c59ca79c127a0549d92303d0da28449c752b2194810af0da1fc19ccf24a46d7106728a564a7a6a1122644d82253518421c4494f06a1fcb28152844f49594f28e5149b91f2de49ca9ad20da4d422c8f86527e40927564e91451275bc5055930a164d907b0a22825e42893223c508518db2f21d46d0752ca615354e4ad))))
(br 117
(br 144 (k 8 16 0xc315e5b8a91832a6724ce94924e40c40d375042bcb889baa653c53cba9535049c8468a9555231a709b2dc618af1529a83388b15e2742346186b16e1fc4d88908a19457826c4495e2525d91f275811044ec7b9250b5aa69b92b12b0f70fe9195f1865b8948429290c447c812021242c8572cc2fa9d93526e2a6ca89a94109b14230da92925b8d22a8509552a253c9c8d095f29e2be4dc93a924e5291032e2102208478771064e8a94ed6d14910a136578bb13b2aa4948d23e2a559) (k 8 17 0x2b45789b2fe4ac4ec0783f55c40c504918832bc10c9d94523e548f646c48ca993b15e24647cbb1662a5591572be4dca795924e26e49d4705d2de53d230531862a25d8b315e2a450a922461743589ba362465c4cc94f16f29e4ed812be208a88af27656c54ab2a08c495928e9ca7a14109b1424388d0ce2a57513b1022344788fab223e5b48727aa8851cbd98627c818a093b23e4393aa580a8ad11e2dc46c9586f11e4d45694716e358a91762364a4a78a91763185789f11f13e264891452de4784f88f15711e2ae554d49772e659d8f08e578b722c1dcbb48c4ac5495927251c8f8a39012b45d8a395715725651d392824a45da464189186125627cac8bb112398b683d2b65144d4548994acac91f2ccf7))
(br 97
(br 172 (k 5 12 0x9e8a88c12b4144429212bc4d85693523e3044389b0d6808b314613f10e26c429660fe2345195e6c8bb) (br 162 (k 6 13 0x236a497121a40c5253b27247c2045b85115e10a19c8d89b2ec6089a881404e913f3925549286525626c579010fe6d8939412f651c6086709b46c404e4851141304338a0a36daa96132274b89a11d2544919472724053d) (br 182 (k 7 14 0x8f9532922524ad472964f44f47496913f2ca918a12fa182524c18d90fe57c53cbfa8e56c524908af66d2949c5f40f4c89511d2949490a305521c418822725f4691b12d24e4ae95a11e5243b87b146204c1049169272544368490b4991572a253cb497d10d142485292aa05a54434a721824a4b2883302a493a13952cba93d3653b) (k 8 20 0x29257cbe9652d24849a89aa525041ec4d88309b106808409b22ed4f1410352842f8831361026ca761462529f94b08f93f1369086d15a2353512910e55c8093f504214b58671025cc2186b23e2ea7494b1292a256c958ad23440c8f88f95b1dc358b49bb23e304ad28c4d83185f25652c2bc9590610a4d4ad1364e8d94ec48c809470b491b0ec28a524944054149c51cab90d23e4049095525648c9a9411230a62044286f0ee2b44d90326a47c26c80a424ac74a9e10636c328ad1b226c74a76c08aa33621ca394927e5f49c82bd2115a9a8428bb13a4f49fa8232a57c808808ad2d2524a0a6a0ea36d4717928228243a461452707716e26c568e907628256c7493d0ad1d21d85165452421c3594226c5686da724e8d94ec69))))
(br 87 (br 147 (k 7 14 0x15d25656c4852913d0ea21ca7a822b64d49f85d21a4a455c5bca096b2daa79592aa9084d8712522b49e95b36d230e78ea3643f826c45a4256d235cc2844c88d08d08a15c53caa8572824d45509d93f15595091891a764a4c15640aa508510e24055b224404a09212744dc5a59b02b4c1144ad9010aa8a2405cf5b47528c0e21ec991522844049a93d1d4b3) (br 167 (k 8 17 0x56c274e90ea59c679871731525c4a99933dc3dcaba6a40c28c418730ea54c22977166112274398a32e67b84d953166574cf48455ca293d1932a25049e94512928a364570892b22144e93d173504504948ae90ade10e55d5b16b2ae22c9084713667a460d205e2dca9869116ad8f716b20654c4a4a895d2424f59b1d4224438f711e1d4378568f71ec2589b27422c4d99e9b8364b89013765193527a2e69082b93b0de484b98cf59d3f14530648c9082a55326a2ccf71b29585089d2e623c608a90a910aac84393f0ae33d4113f282304909711ee2b2398cf0cf30e076ce9932cc1ee1cca111e26dc915d2a62cc2995b4dd291572aa5149e82d88f11a2dc1d4b888d6bc234288694844fc9e9592da514d7828929484278aeb78564ba93d33e5192956c22c9089b33d230513360ec3d93b2469585225215c28d9f19e2464f49087b11640c15c9f96727a3a8f719eb98ac93714148c6792b3645d) (br 157 (br 46 (k 6 15 0x691822140e95b0b24340fc17ca98db3dc41b3e0da144388c48d2da8458a32a6b985083390616c4588f07b13e40c9f9462e654c4f495942214f71ac4f4608712826c81544d88f1322156d1d4548a88991061c4cf) (k 8 17 0x9f84794660c56d2308d1428184288b26c48ccf15b2cc19cd499b1d41cc3d8870ad2ba48409c198aa144411870a24842b43789925211e919822be81ab215a26c3294108a348568870de1b428c5084595a7b8d62a41944c8378870f6144550650a2a296d07b1a49d08b1062744684da426785088930648c9e8c11466c8608a128259c4187b8a336215a3049eade23c4c828c4cb3633ada3a88618511e919532061464a4b39690d25653504ea424a4504c5ab63649aa1a1032825fcab95b246d49851353025a4411a9282614b48d29b8869851675652516928a1a4ac9711b227e948478f748c4d459903246505370d90629295a13a2845484eada1b2485252a207b0551a52125233d3726c2a4448091162ea54cd39812ae495412a2514494a8941182aca7a0f74a46c84289d4841d8a94ad95)) (k 6 13 0x438f727e1466547b89b16633d371031b63dca9a562064944d9533065cc8d8f750428c7b8378870f61ccb98b32ee4fd2b4a49e95903f93d2844e8d926e3045647ba822b25bd512524fd23)))) (k 8 17 0xd92a25bc3589a88123c4f84295d26a1aca999e2de4fc6c89f15713a23c3999e5484288b0860869183a90628cb704789930653c208ea17c5c43d838aea544a4830838861174439322b45499e5985b9591662a41d43488913a4791b0a90be48459a7e176174a284d27e3649f11b1761d44a4ad1fc604cb91f2822ea22c4e901256c187f1291b63a4a09591b25ec3f89f27e918ad91f0fe4fc4fcb69592ea5195223626c3f89f2b248c4597627e47cac8bb1525990e30527))))))
(br 129
(k 8 21 0xb314d2aead89d0be3bc4f8a88c349428d390892aa5c46183b9423ac5989d0a913a5945f08726e3649f24a4e4bb1670f2334cf1652da58c67857887165132a795930c2ca5544f95928cd38e949c7583e8ad15e26c2f87f13e4dc17c4f87f34e2bd270bb564758cf4d501066a462ea50ca293726a4e54725619a1845087913a0861e42a94d48c9292b36426a6195725652ca194714928a51cc189909928aaca4e808a28cd246404598a91762e4cf4344d457cad94711a1bccd10e2a4518a092510a2349b8ad0f6264b394b1822a4af87f18628cd915e17251c5d99e8d8494a11465b4ac89b94925650c429722aa4948d9430b911257c2e49d2361acaf04f8f614c3986b1232e45dade2cc6699e304548348852b21865645541fc7549c678599595453540521)
(br 128
(br 132 (k 7 15 0x4ca8249c908a39431464fc36c868a32646086093f2ea435270a90fe33cad88729a56426486a4e304655948f9850991463049393d2ba1029084f92127e49c608aa2a48faaa2ba20454c9d0c32b4228a906728e28d3f26e36ca193d28243545) (k 8 20 0x14330e58c2a95527e2caa093515226a9492b28a15e26c6d95d13248cc30a10ea264b698325239226c6197928e60c94a9625228a11494932aca4e18909e0acaa8ea1145b89f0a22142145c54327e60c5710e1526792926a26e604b69591590fa2ec54aaa5c42dc57839912274aa8ea2b29484f8af28659ca785484e9762cca7a6e4fd353ac5dcb59b30fe58cab93f2aa0ea5cc598a909d3021945da7a9a95f13f27a9488549c65c3f8bb0292ba1844e87f2aa9e92907510e26c5188f15e1fd3515509e9429aa4e4acc34843044794b2b227c5485990a1325b4750a91665644f9734d4a383a85490e5343c92948c64c548b31d65cc296525451212b22cd3514b24275a5251d2708713a1ac3c847146166274450ea51c6049394f2ce0ad0ea1f44788758c939422a24ea6a554274479532924ad2130d1f))
(br 134 (br 144 (k 6 12 0x8d0f22745c8bb1660fe27c4782ba9e4ec28c3f88f13e1f4b909f2824acbb13b0b9246b89270412121447f1764ea522842bc50c28c0c88909e1cd3b0518730fa9d97246ce52aa7b8a9) (k 8 15 0x1ee2cac196d24a17250ca28a194d26a634bc925172ac92948c1322e492a5251d2b14528e3351b09d13524649c668b789b112519764ac5986688497d26a1bc468ca5485194b0d227c4940895b0c2124bb0bb25246ccf13b24a0ea0347b8cf4e4a689a9250ea9485189f2ec890cd1b21ee2569c8ca548e2b088491b27e4e41bd2524624a4ac08c9295719a515231252729a95e2464d4a592b2cc5489292b24e4249189299a5d88d8cd2127b8b88413322743f8ccb2a2c2b69090b935e4fc4dc9192b0723a93b4d4664bb8a329692a525086692523619a3a8618a793aad8a90a904587b28a49499176184478a93345999e1422862a4b295e2742645094516e2ec51a36424f70bb27e5b41fc5d93a2122746193252c448578612e21fc1847b9321c4e50aa296928a94a541)) (br 132 (br 148 (k 8 18 0xc12a250426d8313928653ca09ee1822a45687b8bb50cad9515645447b93b36c10646cae9461e43996f09d13e2465d95d3dc305591b62a93d13d13b2c24e4a39432821722b454a6e1161ec9b84586b2829dace08314615d6d2829f9ee11f27c4d93d15e6783e85c85d0faaf857087072a996d2825d8db3d42cea09391630ee6a49caa22a64fc810b3a824e59905d9463044c89f96d2c27b8a788136d712ba27651ca193727e28c398af0fe49c284bb1b67a8ea4845143f9232ce1f42dc9097636c26ca31271211f44789b2bc1863644d8730f65187a8792043f8611714848d07f0ba1e46d8a316e16e28c9d2642644d83d94629a1f5212e4e509b2ba2b4b08a11020870e46648d8f65196f16f34259cae9611829e85b88f23e0a3304c8b324ec36433d6f1d63dab236d25) (br 160 (k 8 21 0x13c3f88b10e2044e89908111e19c3e88b10e2745999e2ec2ec5b8b315e7b86689b10e28c28c7ba7e5756509919e19e3dc312c22ed75087146332608cd2ba2ba568b78a12ba3dd751546d87b95b2a26a4ab8db27e5741d57519427e574509ee5d42e8a329e36d4505d90e36ce509d27e574678bb08116e284b28a31ca5745487f13a2ed2346c28cae93d2ca2847287297636c4fc9d49c5cca799127a2ec0c23485509d27a60aaa1941764e94f3665c43e9ca2a521) (k 8 16 0x1b2394b088115d1523c8c115d2e24fca30468c1142ae8bb3dc6d8ae96f2ea2c2ac8c111f17628c4e8cf2baa28ac8bb50c15111620ccf23e66a7e36d2524e11f5cca189b18623e5652528a3945d81d4aa9ee26c614cf1761b64e8ad5445946d8a2925176389515842ec7b96101a08c92957285390750ca2eca789b95929a194cf48428c9f95b1b62b633c56d451ca9c94f0bb08f33c6d86c8bb2be33d3749428c5087a9251462a4cd1821631425358107529a60a7a8f86c8ad146152a294d05d2ca5345d8cf4f51b1811821523948f8ef2744f47298329a6c87a95524a534c08ef1ca5da4ea38a294d19e554ac8d90d92ca2d69e9020f72d65353d304509510b09b2154ac8e51b6274548cf27e13a56c3a8cf2aa2baa28a11ca9ca461613044e82bc568813343d8b32b215e2b4439452b62cd6133d2509e9421f4b08cf24a2045c8a930a47c4e89e96f3952113f12529a4fcd949d3b))) (br 122 (k 7 16 0xa910e52c61851cb92865dcb188729622c20cad1632be20caf0870f6234a90a928cf71672a64aca598312727e214a5b2268452c5093f27a4089a8871461464294b544890c33061bc4587f15221c5ccad86f3065189b2ec57c9f94d1763022345b8bb26c5fcaf8a317626ca915e30549) (br 117 (k 7 14 0x26a2a4a493f27a51c93a523344dc0ccab93710659cb08a0937484284a28852522924a58f5745495e292224ae8a49554845486526e15258444a6a2b55f0a90c111e2642186317220c54a5251d7f3dc30c5c9350c626a5cca39522b51f) (k 8 17 0x2f63a4ae84724623e52d650bb2be1e47491f2969a8a888f15e47d2113515e1b22ec8f8d219d3d08d11e10c779470b29412a24d88b33c224af88f0ad1ecf70530de26c5b8a32ec30c4592b1061424ad491528f8a18ab943544b0949083292595872e29e89e89e9370a22a44795f33c8fa426684689b146614408bb0a31b22bc5491f19a33c7ba9252c26c3c88b11e28c408af15a15e154478a33dc204458bb15e679d21863342a57315a14657c31a6e4ad411610d91465d47294b504a4a4a0438b75c4929512b42745d8b74ac3bc6787b13a4d85d8b71423a42ec479360fe3a4a595a61867874836942c2867aba578a94a44fc748509bb0ce50c214af4a44a5474f54514d2be60c4f5351472f25d44e8a326a15e2a42745d8fe3053d50426c9e8a313a7489a8a398118274a3e2862a4a289f9861825147914933650c3a93f28c9a8a48b933647c2b44ea8a50ce90509435153d4a527)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1 (Nat.shiftLeft 1 136), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2) :=
(br 122
(br 103 (k 6 12 0x1ec21c5d93d27c0ea4189f0f65c45994e454a189b0630fe1ec9d8b30572de50c53a9609b26a569632765ccdb27a94941) (br 83 (k 7 17 0x22a43c2f88f0ce4a466d1f11f11e29a4ed3d07b0f25188a91f2a25344789f91f0f251b0a23e524a688f5bc3388f9474a428cb91820a311a8f92b2525681555d26a23e5849491e23e23c8d8672520ce9a91a5098604d1e4418419122849f08325223c3393513555c09c8a88d27a22a318694dcdb) (k 8 18 0x2dc60c5696f36cb38ce96729a9c93d2962be3f85f49aaa20de27caf27a6b91b14b13e10e9ea8e2d6524af97727651d3f1530c659c568c38b91826147588b15e1163049f44c3aca988f1161ed4b18730a4f46096f0c61b314c6096e2340c14f48993e2353b28c23c2b44395e28418c618c10c316e2bcaface4f8fe8f8a98af1361cc54c39973286a586085d15e9e8298d718266c3d8632521722b446a760a65246096e5181692b27e57435a6549fa52579b61721ec9f89f1361cc578b716628e54c654468d61754b08f13610e214a14f42842851f292668db1fc5549e95315319a52c5991f43c9b92905128657cbf94f27e5bc54ccd8d147c94a7627a23cb99431822854712b13714623c4695e6d8ea8a94113d2de44c4ac9c93525209d1f0730ce2142892923c23619c9c93752c47d132dc2dcb78b79772d646ca393543c9b91326c52c9b92923e23618c8a91f30ca31660da54c9a92b252424ba91327cbb)))
(br 138
(br 117 (k 7 16 0x1acbf93926a0d24f8b715f09f1164d49c8d646d3d1721742824d49e9391fc5b85f0de2345c8958b710e5d99a1120f620c6193e206af93b52c274319210b9272a5847a762642eccd09ea8e4ec5789d8b91162bd832be418a393b05d1862eca889d4f4668b948c60c9d9668f92908f2422a24f8b915e46cd7) (br 107 (k 8 20 0x29e22c4793909b11e53c9e857cca8390d629ca388329e2a93928c890af0d621e2a8cd2341b46686b10623cc487111a5c8a388b0d24f48513527e4acb68831772765c8468c15d414c348a30d60d2194428ad1729da424f49f0a193e4fc518570519164a49fa8e13e1fc428a12e48712111e2e64d49098320650c570af1ac55c9f89f8c6538a181945d27e5388f14627c27c519412b41dc9591a2153b0a311e22c22ca70ae2144fada6d84ecc1851a5621c3f929234508b9242214c30b92ea4f48098310114e53c949862bd1b) (br 102 (br 182 (k 7 13 0x613426441886d2e25e451cbb9535446253904589b0755dc8faa262461b2a26e6a4c18cf2e250c5e4b8a72b28619471463462e8188450c21741506d1d49d97112b02a1d4b888787728e3d8c34e45dcd19712766153d0c306d186cc8af172a493215a264264c310e1065445788b0de21c3513b0de15ca4869154a1) (k 8 17 0x2e49a82c92134a654b29351d4438c30d698528248523186518b29351350ca28833d351c46193617618c618b315e21c9083a8b315e819870d21fc8d0569472a2505232920fe30cb714133c28c578ad0e22889f9492ee1ec9b93904d15e33a0a8fe5c93215a0b31952ca43a461bc7f028a465d94201d8b2538b716626c5248793d29e27a2dd47044524a193d1160443383a88b1b21c4af16ec385794f16628c1198f1b21c4a099140c27a5d4b894126a4e49194e2dc690d911e47cda8590ee30c164a88468110e60943a87b524a094e19e5b9322e22a25a49aaee6241dd531861a4a095a3224e4a39230de33ca997227a23c9188b2853b)) (br 167 (br 92 (k 7 13 0xe626c5986f27e136574a390333c26c1d9030f620c9d07b0fe1cc4d83d2244e4a49511762242929cb620fe57c6791b50d4b09ba525dc13c91abe33c5d4c09392ba5b45d8aa99933a4e49a95d7249d8cf0a4224ba8692bacaa420da0f48f85b85b8d107a4849f5dc544578b707ab28850f629246c919372de4ac9089a937143272a3a0647c9d0850e220c1e8a111214c3784792910e0f49f2eca3) (k 8 15 0x5b85d13e11a40c4390f0d227c43d3d51c48c078732865cccf1660ce4fc1fc5d91f6544ec9cada2ea4ec9c90f23e1bc9f89d88513e0b45d4f451ca18439951ec3789910a2341b4308368990ee0da2a8f68084388d2ec4d48093f364479461061ec3f8a31760fe2cc51a7e9098610332e1cc770cf206418468a12cc4d49d88b16654c1cc2dd6f1669b8caa7e15a0a4ae88b10a27c2e99e9084e43b0de2241fc46889174ae92108b09f2a630d1f0a98c347d3b0fe1061ec9f8ea0ba678d21b2654378752d654ca19235b53d0b70ea30c214448ae3068f84e8c31b24dc15c6c91f1558111f27a1dc47cb28ea3656d28caf)) (k 8 17 0x5a49a92928248427c5549d14e0f4608aa2d226aaf9672ae104ba94127aca84289913a17460d5313eb689a9491672828195510332ea993d1550aa918d229257ca18599532869e8a99b6878246b79514f4908469532cc27c469468f8b595733623e5199316654ca4a7e1b612cbf8ab8692dc2bc5b98d14610c8f0af2462dc5396d1b24f8cf0c12920b420869322252a5833a7a256a994343c21c8790313d11e5194b51c544d49552929f9362964f4478ad1b628c3d8651362aa23e1b6a89576048d020a7a55c9f94b1b64c821d1f2aa23cab93f14b0821a4abb2a50c5b49e94310e52d4727419ca388313627c6094b146264c8885364c309d29240c1e88196f28ea585b8cf10e30c4d4ae8d22a68183d1032bae48c88451032141e8c30d25759548450ca48328710da264428874dca383d28cb9)))))
(br 66
(br 170 (k 8 19 0xf2164c088d15a2765dcc08d71865b42b54111aae8d115326e4fc1e42893f26e47c27c3988716e26d1333c51a425241ec8185d09e47c959131061b644c289012764d88f14920247c9d11a202094a393b23e3ac4f88d09b1122266791f2924e96e36471446875061344d49850d91e44e8b098111a5f4b691f484ad0eb08f11244cb693e23e5249d2ec69132242274598af10e2642b444a262964843d93b226678a30cf22621c21cab92b2745197635cb9) (br 178 (k 8 19 0x2345d8a115e33c4c8a19372a6504958a113230c5d8918cf26e1ed8714c07c6c8cf11e30c5b8bb11a264578478b71862344c8508992bd1f0af0ea1ec6188d1322dc6c8bb4ac7f06d8d92be5694913233d031ae2361ecb492b1d627c9c91f11e13646c3591f1d627cb71ae2346c85793f09b1128d86ca5623421c668cf2262251f0d1256a08678d919a4ac3895d4e4ad08b10e27c6697615a26e4ac6d93d137272b6a924e8d24a4524438270eb0f648c2e89910e3f84c95d146544a491218660caf84d9832269197610e58c9c96d22629644d1b13f47ccf0b394630e33d4b2ba0ba614ae9492f6b18eb4a4b9) (k 8 19 0x36c9d8a323e3ac13c3d8cf23e4ec7591327c5b8bb07f0ba44d811ae2fa1e45f5211b32761ac4d87f4a4ad18613e1fc4391f0872027593b1ae2ec618404a31b64856d2843648d0ad11e06f2fa5686d1666c84d8469030fe54c2895f0de5097608a4dc2e86f0f6808c387f20623ccf1ae6688f9131062925a49c91b2024d88f0af06b4048f8eb13e5b88d1b21a2404b68c4895b324ec4511a4e444c9ca42584ad09f19a5d8d22a610e4a4508b306f10e519762a246c919290fe264c488f33cb9)))
(br 170
(br 58 (k 8 16 0x9d8d923e27648ceb1ae19e2748195e23e5bc5796e11233c50431903274bb16f29c1b4678871d644c6c8bb16e26c4f46789b1121365395a16e13c10e478772ec538af27e4e86c8cf16e2ec9f86c93b28e2dc5d94647c35c6d8cf296484a708724633c35ca723e5689d95115e48444d6f1d61d6a58bb0d24e8aaca89909c94e1cc5c4278b314e1fcbb0870da304d91a224227a484a70e60d25048989b0ce21ccf15d2821b4309b25688984189e36c5c4278591a223c539764e46c93a2650913928628c5d8eb1822263ac5d8a314f2bc8f12b2a22bc6c9012922265452126c4eca394b1b6538a39a223e59cc88cf29636c6897114129e44ca8867a3e9095a24644ca08a092b2763aca991f0b46b9092656d) (k 8 15 0x33c808a09672ba29e58c84a6e4fca316d0cf534a08bb44c40c348a7212404db14d14e33c59c518b7434a58d113f30659c75a468d9490a6985112274869b21865d8a6a9621c6da562a24fcc0937056644a696f1762564eca494d14727e7593752c4dcab93f44d1f09b15e40ca191309f0f65055116b2be4dc9fa3e9089e9652962dc8d8db19e4843ac4c8af2764e422d131468f9010b702d1061bcad202144468710d436c46c9d8af1b24048f8bb06b1b6484af94e4e8c091f29646c47d131b62be47d212b41ac8f8af14e484485a90791b221cad2021a8d21ae1a453852cb72061121a46d92129c758af02532247cbb274364438db22633c908308eb47cad0af2266442092123e10629c908ad0f23491a2a852c8d9512ec6787595d17628d1f07911215447c248cab725c427c31545212e535))
(br 154 (br 102 (k 7 13 0x51c4ec870de6c83506d0f22361e49b23e1c4cf12b23e51c9d86d0f22763494e09b2bc23c878139461a4bb1ae2cc3f8bc95128e5946d94e4682ca47c7933c5d9720e227a54467a7623e2882b87b2762dcb91d61d49909b21e23c5389910e36ca1) (br 92 (k 7 15 0x52c3c87b14b15428e58d9b2860ac9d8eb0fe4e87308d04e1fc2249089f35ca394e44c4847591314721e28cc306d21cbb047a362ce5849b89d09d4a52133c1143284499166c3f8eb0228f21a4328eb1129087597957433c4397628d1f) (br 52 (k 7 15 0x26e51c75a022ec35c75a3632a54c418613520c219ca994f30a9ea3e09b08d30c4e8bb09f15e2b4eb1ae9e87588b52c8d89c88d116274308758af4f51f1ac26c508ad2964dc3593f1de2bc30c8d9a91762845793f32a8fa2629621c8d8eb22647c5849e90123e4e8f226e4f49d8a71ae6d8568a115e2c246c9b94e1864dcbb0bb15e44ca98c347d21) (br 192 (k 8 17 0x1290e646c891321166c8af03f89a18609c458771849d05113a1c4448da2e22643f88d89b15e36ca71210d614e61a5216e4ec458af14644d1f234144388538af16e22cb88248a7276818758b71863f93a23e144b290119e46c990d393929c274758758c31fd1f2346505b89d9135cc6193a35c3788d0e21a840d3b06d81b13e539531b26b8c194144c5b847caf1ae3644844f94e3286c8a31122ec538da30c16e4ec9b08330c3f88095e4e8419131b621c51ca19361b66b8579032521fc21c6d9ae4491a0af29c4ec579011a2328b707b24227c5b87f1ae29c6d91a248ca99d35a27ca58a789f226808a087b2766787f09f1b236c40c438da33650433c8f9133224f95a2ec891c455) (k 7 16 0x10317635c6d8a395f27e624a08d923e2eca31031b615ca08cf29c35c8987527633c6d8a70e21046d08096315e35d2b23619e36c28c44a021e8b493f12b64c730db40c30d4b1d644c404618eb47cad0a78410e64eca5a524848991f1761761c4439865088d9131b64844a4539431863ad4b0c32ec9d))))) (br 58 (br 186 (k 7 19 0x10651c869510e6224818d90a2274758b310e4043343345d9472124eca30cd202418b32dc27458c66a02424db13f3222f253c84a823349e85191320214e9e8511763685389911a27420266aa219a54d4d21258571147212284448848d91422246d57486a4626e57440d13256246364538cf132848d71d63622dca489910e4ac288eb20233ccd46c26c6b88938e274758918692ec21c4d86927a2ec26c8988f27a4490933d21) (k 8 18 0x1032de55c48ca09492722965251f2527586791f1422e250ca59571b654d3d28289836c9591b23e9f9a71572822ec8d96d0af47c47d3944c27e9184e8491821e5953ac6b8d22821423982857919e9c8898508e61465d8b229a5445b44ca72b885189b14e36c2ec368a71b650aba0da26c578cf0af2461ecb392b274d1424544809a92da62c2c93d1c1272674a1aba2bada9372c21b42c2a89412ba8d85056914e1fc438d94ac184199232721a422ca710e28d1f0b30fe28e424b08db1ae538d92342b4578db0ad26e6791f1d628c5b85b90d0e22bc104d915a1b63652b29247d6f264cd)) (k 8 17 0xc113a13a438cf0af23e53c899232645bc6b89919e435411851d644c4ea72332132959230a722636475a722722729593752448c678995056d0ad13a246b88730ad13a438ae99e25629c9193d534274389791a24354109d4e433c8d92b23e2dc608d914e1b24688192b2741cca08d12b5a911f362164228d128203b30c47c4589b21a8993ab68d20a32364ac918db29c438959b234429c3652b0cf47c9c9322a22464ac9c8c1146cc8d12750914f08713f53c4ca9613a6751311328c51c518d721248ca711b29647c47ca5a9a26ea499e5c8625231160d28f92b10e3120f21c53723e14e2dd2b54447c5e4a74e42dc3786310e1a5411720c318c6d8a688b0ce57c578a316e8f8870d2abe60c21c61a364acd9234cd)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (Nat.lor (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 109), (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).2) :=
(br 148
(br 122 (k 7 16 0xa71862a41fc5485395b2c21fc549434fc3ca4e3dc54ca197b05a1544784188b15c0b46105315e1eca18830aa23c4d99e04d08220c8129c428299990f611e205711d41b43a8208730c2408df93f0aa524188712821049395e1025043d88329c890a70f62ca59c5395b1b4a945421c0ec3e94e11e28c27ca10f61f45395233d09) (br 66 (k 7 15 0x4f84e89f2a4519470ac9522243ea4e11229e15c0d9a1404508710f727c3dc9582a9612b25455324e298ad87513a0aa112a2a02584388a128c30e4f9ad484a08ac9652a60cc564569410e2938cf85515aa2a2a578a488f0fa11e14c3e9425844ec9287d41c2b4a282a8a315e3aa2a1fcc3) (br 80 (k 7 15 0x1f45392110114e1ae49c618a727c2b491921186405530532c610c1f8c10c628c10c1287d30c30c9d94f424a1a8a2a8a29092721ae538a29129288788086189d286578839271025448085715e1fca715d305090611823e89d87d4d46543990f1072761985749475) (k 8 17 0xa914e20c1bc9287d28aa08568a90d629c9f0e50ea848939492564348790921ca98054810f21d4418710fa13e539861362b4398a70fa42426c8488395f0de538ad10ea095310724e26c5394f30c494a09151364ec6182e87d1ca2746788929ca9a923b82b53b0a61322743aa922761321c4b6ade27443a562460e2b29ad2822b2cd9534fc304ad98709b11e5949d9410e66ba6e2ca5044f8adb6a52427ca086d152aea4e27e3044798614648ca193529e0da484ac87d27c4948a961594a08a087d18249c9918612722a9093a8684495d0891322a64ea2a26a224928754e42a46791506b13e33c7309913e4ecb2946388449272a62a4c10c10e22643e98687853c8690f27e2a49f18613543491aca2ca27c518c313a2a5454040faa29412721c44792514524a1f8c314e3949389092724a4049d2ba182494a9424af))))
(br 157 (br 103 (k 8 17 0xd619c4f8c9a8623c124b3873c8f5bc8190f1cc0cca189aa42494a083b89b90a2751513541c879362824548384393210a1e49b3344fc8994530e40cad9472c24d4f509caa26042094913a15a1322b48a96f1c428845a8619d2308a9652c2898512c654c9193720650c9ea4a14f1a49f9710f22740fc9f89f10e19ca184285926a1d5152b453c9f90d28648cab86722481a425784288720643c3583387928627c27c6b44c668274851352423c88726c61ca297110e0bc2d8909c728e13ab798744c838909814248f04794720e9290321e4dca49351f4a910d29a4d466883a8240c8a8f510327226c2287a90350525135206524bb84696f1525249b943206a088221216f1524d90348ca19022862bc8688f0d64fc84903484a7) (br 123 (k 7 17 0x4dc6b8cd29e1461d4aa94f42450cab8a74e441c2b46096f152424a32a6878a897d3121520e620ca1b025954915330a59ca48611ae50d352828a8538a91773122146089d1a45689f08d15250c2e25648d13e144609465783988f2e60ca1d44f9460ea6ba1a0a714650a12908b09550ee264608ae9552bc574a11551d45483488f2da4f4519432b227c6d4448515443896518228a4dca19392ce29cb88a913aa08a088115a66a2a2125944f94141d23) (br 138 (br 83 (k 7 12 0x33430c7720626c7a86190324622c434548992a22e8775040c45785513a50c448831162089f1ab1363d44953f2a227e514a08a1a4e4aca8a9227e749020561864783f2be2bc0d640c5188d2bc4d89f4dc57c348a911607e274da9431161d46195e27d270672e616c918af4fd21) (k 8 18 0x1d24e4a88929c11d2ca92126a15a1dc4388786f11e6184784327e4d94606923c4089088311e4384788726ca904688711e9095109f0de214512bc4d423466a422044dc938690e66089b06714621c4d8a48a32a231ea08c2aca54d6f0a324e11e63cc396b24e55cbf8d706c87ab635256c4f9031514d4958819ae43c6b04313623450c3381f83591327d6f08755d371830e248456d590a248cab83f09b146a1a4e182524ada1e1793f1692ba1c4a98868e929261c518992a66093959caf22454c469350d226a1a5392ba09aa6e5648f08f2e61ac959254fd21077121086234ad0e208f30cc10c327e3a4a4b9e182b394611a54c618a9a924e44e5672bc75)) (k 6 12 0x5044f9452a253ca385194711e53d0912324e27ca7a0e24e544b893521241c5488f0ce44d0f0752aa2c24e42c8c313e2852515b49c4e4264b894919a28c47942869030810d227ca388f30e2e249ca192312763d074f4a7)))) (br 145 (br 129 (k 5 10 0x4f95727214e0870f6808c798310edd95e27d370af33c83927) (k 8 18 0x4dcaf9071ee53c678a88752be58c565271ee41c6794e242554a090905191269ca18ad11e8a8218572ce4e89e9151fc1a4a69411522344c8c3212514a715122a50c898470ce2ae26c4594e678485012c24e4b695127a45428c6093951426c4780f13e21c4e8cf44d3708f0fe5745493505187b56d371933024e8a08a089d21248456aae24244d4333d4f16508f504ab85120211e14480ada18223cc29430a2a2921075151515093dc4fcaa8c09134f4a685393d10e4843f94d504b09392129395e1775544e9151ee5143882889f11e2423949b116898a890130a10e27c3348124a2722bcabb0a8983a95928233c7b8aa8f755d212b41932ca4949c9212751315b2729395224e83828e4e9414548387f30c851430fe2828689f11e10a13c4e4ad91e41c604a728a9e8ab95d21a534619092ca15244cae8c34d46683f93728e2a485404514c297528241c428e527a4d4809213dca1)) (k 8 20 0x31820889524578750a221e23c618a330257c3b88793f15f29c8910e2a50110f27e28c20644899152ca8770ca95e1dcd718627e54ca3aa21ee55c9fa82a288793f56433c74953272564a09732b650c21c234439a719ca19534fc21c5490f1862bc5a4a0a6e56d0344c2b4668668cf29e818af1572a613a284548a713e21d0315f4542b628c8195e26d4f19e20666a6e30c9f85451527a33c5647488f26ea79731011425353f44d210a8899152a493d1862920e62644e95e2a5010518992bc604a3a824e50d10128630c6b8cd0e28aa5610f20621eac91333d250a90a12ca8990f14e15e4dc89889a428a90349c2bc8393720649c548a12563dcf5))))
set_option maxHeartbeats 0 in
private theorem closedC1_9 : ClosedState 238 (Nat.lor ((((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 109)).1 (Nat.shiftLeft 1 145), ((((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 109)).2) :=
(br 129
(br 103 (k 6 16 0x12526a29cba89c93b4844eca085389d2822b50723e514af0448692e2564b087311a41c41d2129c504af2022e4cd0a717215e59c9d8792824c96628a334bb) (br 144 (k 7 15 0x14f02f13e654b68a7376578a79812aa1fcb699a15e57cb915f2de758ad88522a334759762b2504b787f13e214959370852e4ada0e49c2bcc889f18657cc18c98ad18656d612ba564aa8b794f0fe21c554a784360caf8584ae8a11351544d4b0aaec4853ab23487589b176a98af93e9b97129a808ef) (br 116 (k 8 15 0x3346193925650427d3707f14e2755b2de13228c5388906318627cddac617627c5188953c2eceb0510ea132b888d14e205590b91464dc2e5450bb11229c40ab2928a295909f0fe2b4539721862b4308a13ac4ea723051f13b2da0c45386d28aa38759b52a62e257d452da146376a78ab9452aa9d91b51c53c9d84c8a715a2843699a3ad3717114e20460853a8eac8568a128a2743acada8e4dd394541b4b885c5651765554f13e1325647593716317660caf83489f0fa3c84349d3510a26a13627c509553acac96d45501) (br 102 (k 7 11 0x468c32e22cc2a4929151664087914e1362cc5393714f0a28f95909b14629c9590726e92aa20fe22a2a91b15e27653c7b29a19d1154354f51c5148d95115526e9a9473bc93a8215e29cc4971152284ac85c430c5d85f28c508a953c21c508a92e257a8253501) (k 8 18 0x18326e51c7585d8d913b24e2143496d1722ec4d8ca13a5b4ae86d1d53909b1425c4548af272504a78b92768a893a1a2724ec5ca4a46c2e47788f8d11664049907b3264f86187716618620c9f0ea5783391515e54ab214e2344f89a88910e928b88991521d453a724346885789b29e1f43289f14e22467ca794d434428c128e8084e8a708913a29c308d932a9290d202b38f228259c9d90726a2564d45bd3b17ca295914e0fc514a790122a4ac9aa3e27c51c5045989e514af85d93e1b227cc349c10ea096d0ea514539390711425446196729e8f90724e15147c618aa8ac89913e21cd8a829396d404af0a08c32b28a8a8a022ec41c959350bb49c344a0a762f8af26c28e2a22ec618a71930e228461a8a8f84e8a72bc4545d89d27d392e4a3)))))
(br 143
(br 128 (k 7 19 0xca99b2ca5796f31654c66a7e3ac3ac3da6e15e564668cb9794dc61aaa13e1e4b28b289f1468a8a909d13213e20c9f95a18c55ca917613a0ae5743493f13e5686109d2ec454a921c2ece90f27595315933228c3c856959132749862b64dc309530fa18627cbb2c61a45485483f1469fa269a8758f71352b23aca9a7e94909) (br 132 (k 8 19 0x16515209e2a5131761325ecc294d2ca57c2b8632a613c9f85c4408ad2763046515315450aba26e57cbb3dc5c49b93f1522ed5907f0ea3945b4cb93b3224ad4515a08d30a89967171644184549852e6274274228ad514aa9ee28a644aa8e520e5d8cf0ad1d4d10b8ade5b4c287507f3227295554427c4387f1650ba5b4c88ea29c7b9429c85e539176204ae8b88a332657464c455144e49f94d2ba3064e4a894672a5217156c608a90813326145095121c4e49d94513b2ba51481019102272438bb14629d51182ac85494532a2a2678d9139142544bb27689a4a18d3825b4c89890ea554c2a7218655ca1302534cd) (br 148 (k 6 13 0xb383db7e66c4d4d38cf2de58d4f12526a10a5bc9c89d1823c8e930c06a1543c86114253cae8a32f6605350a7494b9) (br 156 (k 8 18 0x2bc348bb1662a44f93b2b66b4b289a9791d21743a885112334275912e227627656466a6a5c47114e185510668c35b4bc8a928a276515710afa8a27cb29511725e535284284548af15526a514759ad2e4619a20bb15228c2ecb95cc4945c9450b30fc6195a27e51ca6a7a16e18c2988b13e176634b291216e644758c30c35cc4f88965c6049293511a568a38c8a7e334c08a92f69e94215a28c28c568b91662b8870d9176618678891764f89e89f6442e41395b0b91ca5095726e1848d54428a1944e916112518448454a31de2cc679723ac3e8c987d14227451c5689d11a17ca31523ad8b59422a5196b08e2a45b8ad09617c3e8eb27c578bb13f13e1e4469570ea2ecac98668a260e2594689813225b4b885353d2be3a4574b887926a3455930c2e24f95b38664c2dc3d9ee11a28441869186d39634ec30c5d8af0a226a106619810d215ca133507) (k 8 19 0x11a3dc678d91866689f19d1062744697610a51c9f96f2e22ec54cab9b29286693b24a4d4b594d4f4b68468bb112274538c1044899594288a16143682ec538ad28a54ccd0a12e64acb918532a57cc30b92be21c618890ea23c4687117675a6a14e1644c8510fe2ec2848713a1c42644e9d6b88b899b0ce2dc5955731213a2d64f8aa30e30cad97254c54c224c48ad51427cc395d2a656cb93dc56d670a33129e9a28a89d89d9a254c2a6668af4f492a0e0ca69cce96b2ae4946089f8518c12bc27c538a330c66a2a3025c4578c12761d4a795729a555071672260871868a8bb5c49f8c08b897630c248e241c2b46788327630c4f8aba8e23c518268555c422c478a31570aab896f44c838838a31862ec7114ea88c13a42ec9e88534559)))))
(br 108
(br 137 (k 8 17 0x6e4c98bb2e24ec1598322a19cab85488d17c60c3490128215c9b8ab8a93dcaf0572b63dc368590f72bc214a915b2a63dcb33bc5dc778f70b21b44187b9521ee54cb315e9f8509352822ec2f9452a255c598a08b307d2ae2cc28c509155bc4687e20d3f0a31062d628d5b2bcc303b08e1dc598668f728ca18690572862f8c396f27e5aca19ab0e622c608b59667784f18c2344c91528213c3b88aa9e4fc1e42787710e5688113a2142744284f22a4fca914327e1dc2784690e1b42349f8870ba19c7b89d2bc8305f0ae21c5789b0ad0fc27a53da7376339662eccf) (br 132 (k 7 16 0x13f2b633cb31013260f4c297130249cad1760e2544808ad11a2ec40ab21662b42a23883d14e1045695d11a20493901564790bb1410ae16626c6087328a3d85f53c1ec9b95f29e60c8d8ad95549ca295e1250f2568e51764f8b89594fca3050932274aa8a30751662a98119d194948d39570af2a63d8b30b315a2bc32b0a1612822043e8b3182228a1575453dc29cc88ad13228420430c4c8810fe50a4a534cd) (br 134 (k 6 14 0x5d8a90a115529ac094633456cb88454b88aa51a5251428c4392719e1a4bb89f1762345983489f2a422a4c8b328a30c51947176b886789f27e29c6188705d454b794d07909e57427c8a93f286938a7176448cd40559) (br 131 (k 6 11 0xa08be27c238a719e53c14655d3b2724d84281554f15e27ca30690fa3c98627a5549c8a90750fa4e4aa88557472a4e1020c4208611425c4144aa8a930a285392ea19e4dc9e96113926eac93b494cd) (k 8 17 0x6795b2c63bc9a9270af30258ca329e0e553c4d4778cd49d3d08328a51c3e9ee0ca132928a12824d44289a9762b6504ab87b19e57c9294726e26e2145d9473223dc9ea8a30d630cf282a7aa20c317651cc18af2b626a51c9f946b3849c57a8a9e8f74a42b44486113213654c6790a1422a45193d24e58c61a82808598c320227e224af143252514ad95549c1dc9b89b17656ca388d93f49d670c32823262848d9552f24fd2711a4ec2bc9f97b28210250527564a293913928224a57c9d8a130c504608c349c5d4f44fcac89391b1bb27220d3f26c4f88082c95a2344c84699d0a6514a090e11a9b93f00f1321744193e5782f91b13e26a5ec4d85513e46d2727e6194615b0d25488107f0d29f8c4aa6142b893514527a4d419c5198111626481052224a09275644f4289812aa49cc4959404554ac98128a4dd3933515)))))
(br 157
(br 103 (br 89 (k 6 14 0x226424b190d15b22a1deb284196515eed89b10d1de2dd631372b6434898ef1151d2478e607e0ee2643096e4591a1522644d88f0663bcb193f1d22b226c5492128a4f4748ee2142349088513221c3395e44d41) (br 69 (k 7 13 0x9b10e274349211a227c33410c9b2dc3b84289913e5789e87715e2e44784d93a5384c88716e3443089d13e29c5c8790b913e29c5785d19a1e44495b4850d0771322424e9631ee0ce23c4e97227c2e44c84196e5789088f29d09) (k 8 15 0x56ca789f06707327e4e4690ee438234870ea19c3b8694242ba204e28d22644499a41c484408ad83b1143dca39152d653c138c3a0e4f89c96121a4846909d214b910d2422425c9091211de27ca390716c3b94e21222619c7b83650c838b593f18715a1750727c5044386713e41c234338871549d12129caf0692ea5044388d11221a454308b911a2ce428772645796e2125643350d24221a5d4b783344c50c118578b791a15e6a4aa8d221a6e3bc08c199432ba21a13e4695d2122d850434aae50c214230f54f05b84e1041e8770b71521e46904f0fa3342f95e13a4542650d10921a5b94308dc309f2425acdb94308f2a250d4f1de056514334749c723d3f1390990b6a08a293509e468811452a24e47916f0f24fc849514845bce955c7308719a4841a45c8a7242868af58c2c621a31223c2fb86c384e1d258c4f93d0f43494141c9b))) (br 123 (k 8 21 0x208550ee23c3495933620c0ca1a454a422649c94129c67cae96708257cac8651d45b4348689c94e49482aa824e83d85f14223c15a3d88f2244e88b2dc28c4198f1772caaf90e0ba61c3486094520c4e87327c5bc4189f08f0ee10657c8709d2ce4f95e18c5b4ac952116514aa8a12565b9d61651029595d15132a6881e95b0d29097214e23ccd1292aa1a49086319a9f819c419de2ee9f84788314611220cc11523189f86901909e22c42869274608a90e64f82385f28a5444789f0c62822b4578d590664cef2dd130992be4fc4e82dcaea8a2a8539411510c227e4ea8a328af8af2a24e4478d12ba2b21a45084ca82ba94d141392304b889d554754242649c85d11a2a43e89a9512c668cc297123c4e8830ee1060fc2389eb0e544bb96e1060fc5c89c93a1cc9f1091462146ccb88771466145489d14e578b91061722bc9f63c424b09552524f49a8cd57d07) (br 83 (k 7 15 0xe927a484938c695526a4dca391e26c5b4c093d2a24d49494115d2522865652126a9389494131e304cd93530caf1412b217c5c8cd0b919a928519862bc90a7e13622c5c93e0d2062ac92b0c3504b886193f30618c5c9211de5652915951d0d08691e4acb38ac8c12a29f83a9272b6154ac9834a44f921424544c195913515d57c95a7a55d07) (k 8 19 0xc39072a23a4a28b08c127e48410e6147287959c90a124f4748578a788f0c630c9e8e956d0728a18128cac8ada422e41ec9b98f0b911e1f420cb70c6ad89f41ca29129489f9870d23ac418419870561a45c8ad18226c7593e1823344d8eb1065b89092931e0f66348f2be2ce23c3187b1592ba674a2b366352727e30a4d4b388b31e21c2e4c695523c564a29652ba23ccf98f31a93b062184784705e0ee1eca2946146668b91291a211c74c8f49d5b13f2ca624ac9392ce304ae90d1a2a38c788f24e29e504b6869172104b39451d21363a4898eb4dcab9270a895f4fc93886b78238b92aa22c93ab61a22e4a29390e927e59d2951c9d18f1512ca4a4a08b29292821a43ac630bd6f0871655b4348cd56c22cc695513d28231a66cacaba13620cdface18660ca1955252c795e2525555f49c17cb684907e66c9297331e5742195f0a32ce494598c119a31a7e139284409590812baa88d115d305471d515))))
(br 87
(br 103
(br 89 (k 6 10 0x46c9e88daa6404a083393f2a62b51307910a44c05619d132364c8a71d422a4048495a29e8d8a09010e24590e15a33427e58c3f10e20c1e46691521aab91b1c446c8a85495921a425574848d) (br 65 (k 7 15 0x6688511444c3c85305320ea19151a41e47b96720e4f81b49f20e2143a8672740f22247513a5383884103641ca291521246821cb795753c668a99632023dd3504699a1a44389f13a214838f75044d4b195128256cc78f744c4544388688522ac79134fc53c3dd1321a4fc3ca8a2a8424751651126694109e0f229e41c848890f23887d10a4f84593d21a454438669094848d10129d5d) (k 8 16 0x710aa0d23a88511a272564839014f4a08a087d0521e48482514104e154448850b60c47517105b41c8491b2344248d8a921a4d48a83f93d22a22a5148d0452b4448a95044107506615c1d5091442b4428a9404cd16116e15a404868f222a2e91b13511b50c455592e408a2dc532e21fccd0cd1722a44e90125284a4230e43417c4f96f2e667cc99675acd38158772dca18b198f16313e0bca2ad62dea185487519331e61c5b87e11a2a8be16e3ba6e15a194c7a7e8982d87910a1741a4ab9154840ba198730572ce5b8692242dc288692e40fc688b91ee10ac488091543404d09129282404b18cd2128d9320da1f44288913715d0f24fd4f28aa193e29c8b)))
(br 83 (k 7 17 0x1072122122b48d93224a4f5291de29a3dc27450cb991b0ce9e9091ee3a89396331e50484a52908949410d25649e8a92be46ca68990f24344354512913217451927424c115f28660c9484e95f2523c8990992524d4a32820e62b44e8a9424554a6817c2083d2243e8ea66a0221a202554ac94348484945272504a689e9214a41e49093d0a34553f0692da264b298115924294a0e3bcc3) (br 123 (br 79 (k 7 16 0x5189d20244c1fc8096531e4248b0e62a661c8a8692f65945198f2d61cc424aeaee5bc2f20e05d1ec328692023121a42a96744c4048988091322d7320e2262e48488d05d212404899163ac570790551ec9d17c41cb387f13a594c782f82e8fe274c785a21c83) (br 91 (k 6 13 0x514848a910e234568b195b0861fc275651352da56d5723c2264f49c85b10a504849420fe478a920c4544041b4891724c8a089a94517233442b3e2644f4adaee3bc8f22c2844191b0870831ec50b025cca3) (k 8 17 0x13d29a63ca184c82a85d17c63c8311e1dd150a90a91a4d489911e1523e8ab95d1551b047ada1548d99a13a6244d4b892913a3b88f2ba25217c4787f13a5044c8a0aaeda99b26e1de57c9493746d4515d1522b428a0e11a484a089d14155cac8c79415d44c8a31892bab283a89d1322b4650ad13aa2a120e6274274830532565e4b69612cc2844689d05b2248f1092b25ec9098f2263b83b8752a223c669452425648489e92146c2347588b1664043d9090bca821ec849b929aab83facad784e88f2ae1dc459130e628c598cd0651a26150963d370b919a3ac8489a93d28a598259630a61124547303d0a656ca31092cc8f5dc2a44e88b08b1a4518b30aca2a4f4808eeaf8668a928a2842a52107531e949133bc87))) (br 128 (k 8 17 0x1593721d4b083a98f2caae95f17319530260c4395b5d5212522e66045cc9ea52434ab91509b0f628c9eb06674434c198b2c669cb09571575acae8b09212ca9e95556d351770fe554ad88aaca10a4352950c27ca787f2de19a44c3496f0fe4da820fe0cc21899090ade3349b1460a623c57c4c83f31e4485193a21263c2755f25215a26ca68a9334274c79462182244e94d13257c548f23762dc2894d3347f1ec23c2a8a330e22c1e43995906a4544c89d15721221810c848f623ca316622d5b0a11665644482f0d23f90e0d22743987f2124fa6e0d227426c570e604622c418fe21d3f) (k 8 15 0x264838b795b24e29a265071522156d12710a2a4c088709b0f621d41272348a891b5145749f87d1725644fd2128227a5144d4a293d49c9fa360fa2e44f856d272362b24ac9c96e27d3524a838869091ca214a291b0c310e1e43face0853945493926a908909074f49d4a444c5156f2b60fe334545132b62b69aa421521fca18eb157132514bb98131eb78b799931e4d42743fa8a44cb3b0627d4115b28a1523443ac8987eb29414e45bc1fceb12128cb29674a431e21cc0a7a1449a95928655428c6685d16f27a4dcb716f16e4dd9519d2aa4d49919b2ca4d4ae9591592bad590ea089093532259c549591212dea18b79672f2594aea825152949c0fe908cd10644c5189d07f27c20c4e9710feb38874fd15)))))
(br 80 (br 171 (k 7 18 0x514198430d216c418a92e21722246710151c404898751d6172424808ad2644487e2c65140cc399323f8548b30ea2242cc568b922a9f8cb8570d212c298731fd5f05b10a1cc4489f8cd26a514429252a45c91e11644c4c87310623c598a909d2e422c4c87310623c54a02a78908b92123ac7b87f04da6a5145d94d0bb13244d3753c51c7b8bb57cb714e1012ba57c688a393549c5390723c41c9a98d25651406c8f0bea78849134fcc3) (br 185 (k 8 16 0x4542188f0890ea4f4505215bca38bb1012e229c2b44da8e3dc4852716d1154d49294d1543dc838bb0bb1a48086a15a4299a1ee49411e28ca98f74a45b5212728a8a78a341c869722da5045393f20223c50c8092927e9081fc7511e7b8cd4241d44f49d1ee15a3345c88f0fc49c298a389d0d2478f713c2f8ef44c2142084f0b618caf8748fe0860cc8f09925220251c5f14d3162649491e4d8ef1722cc3943a8852de202938b928cb713d19a2ea404a88a8b0e30e5448a89e3acb1a9e2e257c9e94d1324a4748cd14e4784e91514e264429350732de23c4e947176a785b49c09c4d4a7ab60550ea908a71d294a0e1151462043987d11e5391307514e1f44083a8510961a48f2753f1de618428bb11229c1753d13f172908958a91320a65c93d3dc1862651540415a2dc7b9125c45d4369768989093f2521fd0d14f30e5949387494e1fc448f741c9f) (br 192 (k 8 16 0x20e2be478959411292022788f53c5dc669293bc4f859ca31a2504808808b92a629ca1941236908938ef44c668a193719a7b8898e921aa28aa20e3a48088099a1d25c87496d0fa21c758f7242404668b2a7a4e58514327a44c95a8a428a899d28a2ce3ac68a721d2764b89452365d480aca23610e7591333aa08a192b14659cb6a5212128246d4f2de2025449aabe2ce28c909414a44fa6e2ba50c758992ce5bc28ca394526a948b697514127a50c21929574ad95f4847490149c57c6888311e13e23cc788b0825696f16e17628a51c8f44c2244399a2e4f74543a49093d1d62e2898a38eb21228c898b92744385d8872362dc5c9073dce5) (k 8 18 0x7b9393062ec3a47ba3641c21c618e928a2e440475ae21725146886689b2562b46189d5b4c2a720ee21c2c8410d22041dc6d15a10e27e34b86a083ad4509d2e461a5213e4fc3acf70fe3a43496709227230ccd11310e3a4669721289c82787b8c6a28eb08b11e21c5149c8a74fc691ad0e9544cc9a13625e49c972634354543a48993d1123341f441c84932538b18871d244c9e86a17257cbb9952824a5154942824e4c194d44c18ca096d2725848d8324f4748808a917646c838e91f459c7b82b8c32ba3088aa72494898e92e43dc4c8871122268099a4284e461a2a27e664a0a1a20e4347585d89d44c7b8c11f42dca796f27e2265b4de94d10e3088693f4041f53918237a748d211e4fc4fc5990e2c260c2ecaea522c29c9ee20264ca19252a24e4b78f727e89a123a85c8839d227c5c49c86d44c50474a7a21c3bc5c8bb1d246c839413dce5)))) (br 171 (k 8 17 0x13512126a44c7596f2744348992126a4d89a9652b44dc2a9661669f8a90751122743d8368991522cd8f1352b65149b97153c3a4959352724849babe2022cca288913a2a53f08f26a4842085d1211664d8fe8a8a394504f04f11e4393a1fc598af84793a19ca92ec56ca385f1094fc8387b29c4242ec54b2e10242456869106274454a94fcaf84395f1ec5387f3dc2b42655913a2a43c9450a295a274549ee11a554565410e62a49fa426789c88f0b31722a45b9591128995f1272b653cb79374841b49f881242748598ad11e274548b70f63ac2dd4104c8b744c3da72484f720e10e24253c30c4391e4e8b30872824848994f0fe5497611e2dc8d87f08311e1a44495f13a2a44ca2a19a50c9f94d485011591454e4b09251152a69082ec3f92541c504b29252725689928a668a933c85) (k 8 18 0x27e28cad8f727a5152919a684928938e528a28656c9b94719eae93f50453c2e4b18fe3dca2aa229a6043e83ea4e28c5ecb089fa82544cd40419e53c9385c8cf4fd5915913f2b21c44088f2e4619460d20e2a89013a4504b99592da5142a24ac81272184758959391d6689727ba2a11e4fc5b8a313e24a4f48089f89d31a6884f8da19a13c75306568a91ca1a22dc599451ee2244e8a93bc274a689f30c50cc28532da19e4f48a94527e2865b4308e52ce4dc4f93f0a2a8a72146664598e528a204e91590a6514334810c2a085995327a4fc54a024c85b88b1d661c51d3716f146404a8ace49c4f4e512524e224ef62d130a19394a4928a329e49ca093d09e93a6184c8a315a3a49e88133507))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_10 : ClosedState 238 (((((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 109)).1, Nat.lor ((((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 133)).2 (Nat.shiftLeft 1 130)).2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 109)).2 (Nat.shiftLeft 1 145)) :=
(br 103
(br 122 (k 6 14 0xa485994321c22ca48b73dc59c4d94b0bb15e234d69412ce26ca5aa69b83dce091a2e45389e8bb13611e22c5b8bb1362e5634dd090b395a2dc578b3a122ce3c8a71364f5071120f24f45c45da0e52d1f) (br 132 (k 5 10 0x1ee53c8f89d8d908d5647b8aa0551025689b276584364a885511a205590491023644ea7a92921) (k 8 15 0x20e184548d90551065dd352ca1f44fca39070a7242214548b71532cd8709c50c4298716e2a43d0712a21d21c4a389d3025451528220ca1a8a23647c46c7d2a62a647cb39595944843e8e90aa9a86c8ad141326545372e64fc8da2a0f2144548992da1c43e8b18b72862cc271591321c43c87d047d51242418b309d8708b1252cc2a8851061d24d5512824855b05510e22ca1883856a2a215410f53b1150d62b4a791f23624a3e85528623e3dc8788309e1cc8a88a96f09e47c428e2a888d8570f647c5ac7310627ca1a021ee4ed41514af08f11a6944c8ef05513e514438791ec7b89297124258c8690621a4544c87b14e5983dc2b8452cea293b13b58423415d431072361147b95110e4c8ad204388a191b13a4ec8a99515a9090a21e4fca79452361eeb091512510a13cb689b94f2868a91b0568870d620c2a89b4549289d145511352364fc8693b085455212bc53c9085da0e242418b347cb9)))
(br 97
(br 128
(k 7 13 0x15d32a30428c9d0a30a3094749420e63a43c959146578508612b2a48408550fa1e41e49913a14e23c4e95e2281a9630a321e23caf16324224e268af27a52c9d21a0c228c52c86b223a449ca594348413a2051f0fa24e9089f0d4a11329a85694f2864349591b0fa2560d63e94f1d25087703b10e5cc519092b22b51f0af0e649c47c992924344e8a12961f45c4c887329650d214d475)
(br 116
(k 7 14 0x6a4a797128e52452442a0e1024fd2715b11e5bcb99656542344c927564524cd81da76544c2867286564b28ad9471590ee83860a4e0b257a2a28a27e5789387d47ca3a36538a288f28e4f4418c12562b45389b0a72ca2bd151fc4d490820a2a5b4a29271450750faa788f46c23e2044f88f2847285389f0b63e89b16520e4541543391b28453cb78ef26c852e4bb)
(br 144
(k 8 13 0x1195b27e3ac9c96317627e4f4af97707f17618a365649d89f85389f1721cd3b15e24e2e42bca486129a4ac9d1768688505d8a30fa2cc58ca747d1b39450c584758a149c4fca19534e42720f5273025dc5094329c284bb2364ed350a712b24e4fcb913f256b685649a94149c9f92b2bc5f49c9350a761c4689388d0fe4acaf6045749582d2da28618c215591d5490ad30a20c8689d1362bc66ccea924ac15a5389d21a2da67549286938ac8af13a20c5244e8af56d4f4ed15)
(br 60 (k 7 15 0xa58e52125743094e27415a4e8b60fe3b8730451ca2744c8b33645749592707741ca591b21e1466c8850d910a4e83a8e51ea52c8d8771070ea21e59c9e96d20e28c9d90a4e88487d364615845bc3b8f50fe21c6c86c91b52c428730b096d296428751391fcac8d90e62881d48493a46c4387f16521ea58c2a883e8a886d15e4d49288d13e28c990ad2363647f1c42bc5688112530a1f5072360ea5b49e881236154468a320e494a29b21fcc1) (br 67 (k 8 18 0x8d85689b49c504614b59434ac3393b09f2762e45da1aa78939450864ac4ac5694f10a23d6512b1651d5153022ed0f1851428f8274509b149ca194127e4ac5a4b29b51474ec3ad270ce8a84ed8328e0921d5151b22ed0f13f29257c9594715a8f8a08710f558443c8f8729495ac56c5daeea794746d4b08d13e30643cad909272434424ada76082184958519428f8505272bc544c0881136524a08ad3321fc7295b2149d13f2da514848f523e1dc4249b14f1061dc1dd0924a3d48f91b09943caf15b2121fc879666c8208a30850ce1f4b905b2b64e976b384c8a115a1d44e9390e62ec938028852f651c1eca0a9e8d89c9271b22ed0f4f4214468bb1721d4568468bb4248684ec7a8995444692745559) (br 81 (br 66 (k 6 11 0x9b11e2ec938af13a1b21360c94105113f28e4d83b15a2a88f88127e0c4f50a117647cb946c5641891b02b9495149d43c4ec879072b627c28a9593a0368d8a495e2925147a9b552c574c094956515) (br 61 (k 6 13 0x5694f1092b21b4a28369151dc204b926447c878412865bca282c8f550443c81075282204ad1824687109d0be43c9b) (br 59 (k 4 8 0x454848671152124c8c115a26c52c609590da2b48f) (br 71 (k 7 14 0x2827a91f0e510722a184d91761b4811990da5047104d1ca5148a8a70da608b687513f296454f51072da574c2a1250813c26847176409592e43d48a8a12b41440a8250ce1ac928752120ea8f88484d0a26c93a13f3d433909182144ac8710f50ce4546c84d18256439871234af) (k 8 17 0x13528a9594120e0d65054b27a60c47c3590926a7a8c094f0de4e4309272ca24a848a793d5149d14521250c338338765d83a86b15e16e838378751047a8208f5256a5a2a03124a1550913d5148a83382a8be7a87a83196f22a50c2c8451b43a8c22de454584a08451844548791f1ac3d48384f21e47c47c6b1d4212154309492822bd431ea37882539590410c217c2282184f17643c7126c1841645794e47c388c12b41d49e83985709a164a71b21ac4545d86b16e4688a8472124e89d92728e27651d6f09d25652c938d920e1c45c8f51b32be51c5c8f546d4f13c4f88a83d0e22e424a234d69351542125952526a3a8c196d24a524b2981454a143c2d25641494f03e14429abe2dca385c8a114e51c6b47c81))))) (k 7 14 0x1410f6136538d9256564644a09732565e4ad9492868a8a48c11a12beb18c187b22a2b53b09f0a623c5d9b228a42a1e0a72ca5684fa568f83895d0f524a584b597351c6b87b1de08f2ba514568b728460a3e23e23e3049f32260439a761025745d8b8a3e2762ec6c91f08d565250bb0811d40da19c84a724fc8d3d49a85d89d2150708d0b62dc5d91f0b7136234c10e22b4578209711822349a92528a5088543d3d)))))))
(br 91
(br 89 (k 7 14 0x1d63d447c4282b87b1160ce518a911e1424ac47a2a504f51532ca2d62a49ca3e43d0912b3acf71090ea2be3dc5723e808758f5087282b589baa610e10e425410759ee50490aa61989592109e3a4938ae10e47c3e9090870fa49cf52a41021b4872b47f) (br 81 (k 8 17 0xaa0dc2140f4c986e7b89a91b24222a9383a9214ac5715d2b21d41043a8f6b28c08672ca4948088aa8aa08908752b21b48d03aa824ec594ae8c186b0662a93b2144544e86f10a1d48491a5084691f20e0b42882a885109234751411423590610a1dcbb8a12822820848085107a1b4504770a6282104378770ea5083c86d08d1d4832bc284a29251763950921c2045487510a10e0942e883aee10e408af22419c549352de4ac47ca79072de04a5bd8324e2b9421671028a867504f513b11a5dc49c868990ae46c8090920e2ec4f09d2e62825ac431071ac1dcbb8ae5785d94711a214b190906b26e58c4695e28a4ac154308071ec15e3d9095953b43c9b1150d607c298ae9150943681ed012824843690a0da2148088d20c15c339ea2ec9f0a11212120cc61d6b4ac839271072be47cad94b24eb284486b22a1b43c81ad212142d8f508910a1748a971594408f61ee2243c88f8f72e24092127cb9) (br 65 (k 8 15 0x8f9271ca2925849e9ea4244548390924e11e404448f623e49c575942bc778f720e2567aa820d64248a92b2963dc9f15b23e29e4ad3d11f1322348aab224e4348aa963a44ac8f8810d61d21aca29095947a93e115242578e510a5247aa82b588d89b1824348f90912b27c5247a90121aa0a8e10247c2e86b067224b08448579362a47b11f1ee4f8869091151eab89452b61ac838a95053b07f3524acb890911649c608af09b2963dc438e951c21c4ad4b27656446cf71d211226c7b59446c849012ce4ec3d48d9ee52c749215041ac3dc2a8e54249f58c4ac1ac568a0a0e56c95a2a2ce4f4144428a951490a362424941ac6bd2b28e8a84854f46cb903e90a2a467c43a964f44eca495125629627cb795951ca0a2a26a4e49d94127a839ea0ea2bc7793606d2ba2b43a87d13215a284ae9474e4549ee485091631525649e8871360fe22c5491b23e8497640553) (k 8 22 0x1761d4908f717210e10e26c330ea758838ef11e2648090921e3b87b8a1136224458e92422ca52483a2a0751d28a9094dc3044e8a91362850f2bc5bca595f29e2a49b84593d2be26c9ba12564839ea10e27c578891452a27a8568f515e4581997652d1f05d93623c22cbb94713660cad98f0fe23caf8552421ee0943e9452e4850c29d652c809094dc26c8493741c3dd0f0f711608922ab78f72b63d8179091361ac9f4ec07a27c4ca125bca58a91762851f0f711e21c1ec4287d2a4568571161423aca496133e5cca094727a4f89b3d44848d85da1249c7a89b1161490ee9b9070f51762851f12528a4247aa821990f0849250ea4785f112214214b907d28a184a59d627623cad1ea11f24e3d42f91e548208f526c7b125142484608eb17128a4f4728792428487b89d43c9f58c63))))
(br 79
(br 169 (k 8 19 0x3ac7a84188b0453d4758ba2fe3a4a796733e52c75a8e116284118af28215e17cc388759ca78c14dc2245687b1ea23c9b95927e53c4acb69490e63ac5488f26e26c7a94f27e2ea762de5049c93d15251c5d95f29e2724f4b68bb2ca3721559529e372a3a8a4940f63f84d1b228e5647aa4a172728bb4dc4e4364f52c21829b94f27e9d92142450c7a9592760d62a4b98811822e97b27e11227440885142304e91361022e42a88f0ba1ec9c8af15a15a6ca122b25242e8eb13f2e63ad354842be4ecae95931e4fc4fdbf4f52541c2a4d38c10fe5ac2e42e55d07f2a47b0a122c18cbb0ad2ba4ec8497119d0fe484a917230458c3e8b91ed0747c17ca788b14226c2ec16d451ca848748f722a1ee5789d2e43dc5c8848d910a5d8e60c14245d8c68789a8d708a21501) (br 163 (k 7 17 0x1451ca29eaf92512534e53cb68e5264524a08a14341ca8492743c2ecc389b2de3acbd84d8d9176849271ca5c49a8508f7434524a09771d249cac8928e54242850d14c80a8629623c6c9392762764d50d20247c5fd09115256b58759671d21169d94124e24e8689d8f542480a8624e47c7aac64188a8d91522ec2ec72a12212684479491322a4408830ad1b227486a766b84e90f24a4348491f2e4a3) (br 157 (br 57 (k 6 15 0x4245496b28615ab085d15e0a45c8e516110738a138578a31152b43d67467c9f85d16b146505092924f487a8a22a6088391516f43c454ac9072123dcc1115514d90812122e45088397322a20e5cca13d4a7) (k 8 16 0x1712824845487a9ee274538c108913a7587a8d913a2244291620e2649b10915a61cb79271ae16c5c8a71821ee4348492710a3048b08b2c64249b8d729e41c9b050921182359d6a184797f27a53c8f87ba0e24e434448f720e2156310910d49c8394f50c3d4839090fa26c3c9210e53044288392509a13c448451ca2344295e1422bc359722e83dc5682227460c7b92117229cd712520e424c15848308a972172154a29152bc4844190a3d44549d1b24245483688327e15e4e8d92e23d47b86b86d102364478f51742e444a1a43d6f0868831540fc2e86092508a43c848792c25689d2bc52486856a1e10921a4543d86f0ba3889d24257972212584a09071527a8d61093644e8891512e215481152484608578711822241167b8871756547ca3)) (k 8 15 0x1724dc938f527e27e49c9b87b91f17490a1243449d0f0b92120fe1ecb18d73d43d4848d70f558c9fa0e1ea4048496f2721eab18e921a4ac3d48487b10a838a6a18838791ea20e9f83c90f53c3d52b0f52de4fc9583d9bb2e65ac3c8c13564fcc9a0ea18a28e510a2bc1ecf50f521a1ea8392b2964fdaf1075ed631cc1542b87f1b22147a88715e1ee23c305070c15ac214838f51751f0f521253d2b1071b23d4578d71d252c9f8a29271ae1021ac86972304578851742924aca7971182839275ed6308a9d66ac3d4a90e658c4287aa562bd4320c5ac358359251cab097b05121e4541893a22a43cf7125256454478f721a41cd91762c66b45792718224a4ad0920e8f83891509d2de47d271522ec8390a28a5c4a083c8ba0b941d6112523e174b0909152364813d4a3))))
(br 157 (br 67 (k 8 19 0x1451ea394908ad8a31162e454a1a0ce08c278a913a22c3586143c58cc19432fe242184aeae221e185451ae958908f708f24215a938f513635c5487b893b3641b0624e544ac8ad92729e90a868a82e55b0ad172879d21471de47cad0d61f4478991362a411a5689b0f52a561172172514ad8b1a1e47c8488a84d8f521250cad17238aa20b63bc4489290928a3d48a952308274418770d657835aee23c27454a1a47c84a423d87593721e4244d8878d913623e1acad1722e2584c396729e454908d72b6418731ec61c908812a215e545372b630e5147795b26e84a86a984dca78830ce50caf28a56ca98eb15b2a41f44c8210e2284a28ad1ea2a5091632b64fc54a1aa083ac7aab62040f649c87ab62128f90d364b3) (br 89 (k 5 13 0xac8851323644188f2121f45c8f51150ba5049090d0fa2421f5091723d4a70d92428f89b) (br 169 (k 6 14 0x288c12b635c57c878d722c3b86b1062de1acbb93647c41c3dc3785b20e70c23c83a2a214b190643c63cad96f22a08222c3885509a2f89b1ccaf0d90ee1850a2418732bc1ac7796f21e4d95215e48452cb3921274b9) (br 187 (k 7 17 0x1252de20e69cd596f1eeaf84da1e5ac4342385f10a41c8a94f15a2a43d4568b90d64848f136a18cd93713659ca58b91ea35c3594729e15a1c43594929e2241125794f35c7a9ee24e61ca8a0e1722bcc794729e3dc54a121362a44084090a60c5145c89d10a5785ca8e4242bc308a910a424f743ca30609374542250d0e941c4543a84c87d11e28c429455b4278578a315a848eb3dc73) (br 160 (k 7 13 0x322574728f515a514549210f71d650c49cb794318f1d65bd9515419c569ea5151524a14650c7596324e2c64f4568a91ae3ac93abe1ee478ada9e3a50714f32242450ca79652da1f4729093dc26c4e84e9ca1f454a4252d0d) (br 178 (k 8 16 0x12704d8824250f26e47c58c8f8b915a29c7788f18c10c478e641c434ae8e51ae2b6454dd91f5145c9091ea1ea424548b91511ee8f873296d188f90d322204849253025448393958c6dcb68b920e18c5853d2ceb98778f727a3d41f88111e41c3043dcaf29e3bc478ba5854357c5148f8b90a34548485789b11e2be52c47a1a53c778a292b0fa8791f07530284982272494869091821eea59272b6b0b4e0d63dc5385b15a3bc838f508f20e2bc5684ca7a3a48308b1720be578a71cc29c4c8852122745c8f528c6f) (k 8 17 0x8490d2422e48f90f06f1ea242868c096141c29c4348f1de11229c4c8ef11e41c6f08f51d8320c35c378410aa26c5c88519f11e4244253731e41c9388398f24e4195e0de51c428f50c6a78849270c622c429dea189b8848b91ea06d5b152182212174578c14f47494e2123d44247a88f50cf71cc1d46084f0aa5141f826cad35c2e4408552148487b9a515d292608712a24dc4dc388da5c44e43dc3a8e530456c7143c2342a92117227444a1a424455072bc61cc79830d721aa3826a3b88504e0ccaf28e1ccf7212a782748314e14e5c8731bc41c938b93d4a3))))))) (k 7 15 0x8a90121e4244549290f2126c8a994f24e28d1f01299b27256484aa6151454bd90927249caca867a84291510d22a6b89e91511a1ec418773ac54d1f2120da2c23ac8d07b9095847b3d4a90a30f64ac4d92522a09d26a20c468a34548790908314635c938a987d11a9a925524a111221224a224832b228d1f08110923620c9b08d284f52e449ca88a90a23ac3b8d90389527a8548a347cbb))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 133 closedC1_1 (br 130 closedC1_2 (br 139 (br 79 closedC1_3 (br 160 closedC1_4 closedC1_5)) (br 115 closedC1_6 (br 136 closedC1_7 (br 109 closedC1_8 (br 145 closedC1_9 closedC1_10)))))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h106 : c 106 = false := hFq (106, false) (by simp)
  have h100 : c 100 = true := hFq (100, true) (by simp)
  have h99 : c 99 = true := hFq (99, true) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h99)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106)
  exact closedC1 c hn f1 f2

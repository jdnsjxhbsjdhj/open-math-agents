import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 109), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 103)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 102), rootC1.2) :=
(br 120
(br 119 (k 6 12 0x2ae4ec24a5cd352f2594a0a6654425c2d8d30ea26622c624a39a62bd3b0b748d132560c32bca39331264ecad91343c1fc8788b11e24e1ecb188b12623ca708b2dd17) (br 135 (k 7 15 0x28e4048693d15aba92512b2224cc9791315a4953f13228c4ecb88990d224c8884521a494c113f2c63ccba9110f245c4cd3921a27232cba91115445d3514734a16c5984c87d2d2b19174948f05b0fe44c22e9a8793124349ca7622e888cb2dc4ac9d89d93514456c938cb5641144c89724c1648988927211453d172765748692b404af) (k 8 17 0x26a58cac87d14622c4850327249458c5188b08b32d0d05929a5c42287509c98553465d712829e83d52b444929212064344349089093f2de1fc518a71360fa1e444941155554045547a850845594a090349caf1021012ba5790d0b54cca095526a2b24052124a2764941d48893524227686a7251c1dc7a95a15e484519652ea80a5e0ea5bcac8ad24232c22c65a1a04a25d1315e9396e29e30c9381f9431a658c5bc4b8f6186478ad206538568f327234c22ca7a765b84c849a1a4841fc3b8590f6434a092112224ca70f52dc508ad42c578348892821e49c83b8590da4ec564aeaaa11e55c4d889484819751d49590d40517)))
(br 134
(br 136 (k 6 11 0x2b21e4909312024e44ac798d314625c9896a2724849598a4d44e49a8d315e30462a5e13225c58c5ba720d23a8af16a4d517) (br 76 (k 7 15 0x3dcd490b2762762bc5096a4e46e43e8f335266485a2a4944ec7b90b15e5443dca8b3a27616c818af10f1225457d2d440c9389b2168a89c9ad4955914f2a240c578ac8f721e53d3b2e64ac5cc5790327624c85979754544269429a8b18ef11653c454f315e4ac48a8226243c1b49b8934e4a08a884d2ca504958691262564c49c94121e8a8f31143dc959070bca6a5c445c9a943455391390ee125310d240c75344628919152664ac92892a62554c1) (k 8 17 0x25e4ec910ea5545788a9e61ee43c8b92f4049a8a892124e42c92825c5387d10622c752a221e9a9251353110108f28c368a892e204d112f2762bc7984bd21404689351a440c9d9511e64bc858d6a4a4549a89a95115e24caa9a259453cae90f22a5550119d24a6b46b45aae22e643c819b52e2695350971263cca89a245cb28c1202bc8f21ee504454624918f722a4189130422a41c92aa242c9789b92f50462a421172825f5370da1d47b90f26648497a024492b1570592dc798b50f60ea1ec2494116e45caf15921e22a8b83cc5793b1e47726c1e49788913725e4cc0c4458ee3a91e24e4bca382d83d95e1b4891e6518cb12628416e5053b2b24dc2dc579554bc939074844848b87b937242629150349152fa4ec5b98aa0a022965f4498b51de4944955912526e7992f4c539)))
(br 64
(br 84 (k 6 13 0x12f12249c918ef2063cc8784888d0da1f41f4be96a40c2dc8a9eab88798b708a4ac2dc4545b8f719642c9588a989035048b8454ef10b41c8ba422ca5844d90f20612e23c2d8692062dc1518a32d01) (k 8 18 0x25e4fc689012424c42a9551072a22dcf50913dc21e478ef1211571dc315110b73d4970779461dc258732b425c5a9229b87b90b21e0e6888ad11a18a2d4909112455309316e196494228b543ca98b08f51e649c77a2a40c49c9199d16a3d4d110f1e64cc9193725e45ca6a022c22d4a68f52a245d111e443c8087988316a5b8d31a219643c9315a16a488d220e1143a9151de2dc3bc8b0e62d43f9531ee22a48443c7b83f8c321634d571dc53c628d14449709b8b52a28895925e21e4449b96d1de0ba24d5516a9892724a3c9410859611424f52117125e43c7b97d08a4f4b294118a808859012ca4fc978c521e888d2b489b92f20642c7b917256494568858cb25e12e6541d54d41c778a094d15a8ba422d24bc8190b1ee41cac87791722aa09a225e43c7b854d5920643d150cb2063dc7540489))
(br 57 (br 139 (k 7 21 0x2e95545413c468ea3d44541d48a8a111a9e88895750458c3fa72138f720e16d2ea3dcad9551d47aa5e27a4e448ca794125e2721d4b894155c454cb126aa89e8ad3d5210d10f332c9c89c8cb0862644043a8cb1ea4ac298990fa5ac6b21e11a284548990992c687ab624c164458930750d614c22a02454658ae0ba15c4485513221e5bc9c91319615c2f1dcaf1660d2304276484754041ec5995b4549720e42d37) (k 8 16 0x13926650413624d2b4441dc55490a6e809030b315b4fc9d9751a21a453453c8993b4e44448a9392566650154c4c4ac92f07540424d4d2724cc0ee4cd2b2b62669784b95926e4ecad9a2a995e2224e49b9131752c25349b95919926e0ea2b268aea575114c44ec5c4754bc4f4979312664e53524a47a1e1265cc57c4989732e34ca8aa64dc4fd2b24a1d52e2989592829a8148992561544d8ad1ea2cd2312513226a9b95f29a4ac4dcb29593444aca989b9534bcb0a028784b8a7a564cc8792310f12e4bc6086f4dd0b3dc544858c11352aa26ca6840c54a464dd3d22a11e4dc9748507)) (br 71 (br 183 (br 122 (k 6 15 0x1372825d49795713d2ea4447f28e58c3c90312f2a22b2574a69412aa53c979e6579310ab96326e4bcaf2dc4bca19372ca534a393d246838b892320e45cf7) (k 8 19 0x3b8933bc2723053126e266664c2a223cd0f0b4a8256420257a467b8b88c11524ec909952da27a224a087ba465a55b1411392bc4ba6e8b8ac93941c484c49692fa4c4879612a24fc5cc9c9471124c45848393148499ab20d115e694ce8794c4a89012264f4189212462425a49ca2eb889f98718240cae9710fe25e2dc51a4644c5c50f22a0971464fc7b90f2fe50d5d0cb345390c125ea884c90f27258c3c94d2a245414c5794f48c45c9f8af20643cd112f2261e4a194f21eaea22b284f4919592ba4cc8a92f2a28887793f22a19625c8a8f715e68a62ba8ea2d224629ac095719616e4cc9f93712e28cf315a9095111729e4bc30c1c8a7614cc84492132c7b8932f21e46c4a692f20e43c49ab2575391694c455c90a8227e1749b96324622e24cac90119643cf32628a8989152420f24bd710f71e64bc4dd1713c45c9b9332624bc909a214b25e4dcb1a2e3b89c95d262344cb1d555)) (br 176 (k 7 17 0x5193313943c579031071225445b96320643c7b8c622641c7a8d11ee40c879311d4a684b94126a1d42d8af26e4048190f1ea3dc83a76272564404b1a765342d8ad1432262849d9de28c3d4319ee40c4e4509251ea83a462265043a8f5246454455211a2404f31152424d45788a86926a5e50f14e3d511) (k 8 18 0x3cc6594b27645c8993f14d1324eca585b1ea3cc2cc9f89b2765eca191345c5392e40c4848b91505396345ca692f1432b23aa7224c8185351726624c978a19332ea4c41e49c8d1266889132423a88ba2a8095e28c3cc9d95d0b325e44c998999012ba555311d458c999314544f4a796317915226497a625653513527292a1e2a2304a09352ae24c3cc458af45c9890f3bc2dc9090f1828384c4752024ec879592724bca69073dc3cc6589993928e3cd4b0f32664b92524644c4849a8f524a48c89a5e2a24448a8f32bc8189c89726e51c9a8f30f32222aa9d9354bca789aa264950f1352ae24c55ca3a2643cef0c115122a90a0e1264dc4888327e0ea9a8b320e48ca693325e26a4550f3dd53))) (k 8 19 0x41cb38838a75947b8898af22a40d351de43c2bc3e89b159122878a744424e44c5791521e1a4659034d456490a22ca83d46295526a51c48a264ac4c4ae93543c838ac87918543c9a8a74454d1830a11266984f0de2269f90f1ea2724ac9190308925c348689551124ac5918243c4bc1c44b8ea8089ca2a578cb20e1010f62f8498d32065794e1a65ecb294125e52c879de8b88a92722e704d68c12ba50492935242242256569472aa43c154a0a021a615a3bc7b90f196498b70750d634c9715528e458d212e1ac3b8a70fa22c8b8c1126404929311e56911116e484404ad24e3dc779472aa2222d49388195d4c4a993543c83ab29d85998b1362848989c89b1121e50f1ea12e26c4490122622c2f96e3bcf3))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 102)) :=
(br 122
(br 97 (k 8 21 0x564b79212224ac7288898525aa583a8e528ca9812c4c9574ac7295e40c2826044a98723c5392f0f61e44bcb48e52861e52b16f12629cb08792b64bcaa915484a38d112f11e585110b71152424f4688ea24a4b4b78d151c4446892f29e958e555c4b4b89592423448896d28245420c68a8e4a41e44d9210ba504b695739420c729290ba53a7e1111e29592907309712a29d3f04914e909ca578ae93f2ae1dc538e540c56a2e2425042652b28e242505572062b45b8c38a72b64bc2dc3ba5625c2b21e45395a4ac48d63484818d128c4ac2184b12626c4a8a324240cab8b72d507) (br 104 (k 8 16 0x22a114ae89992e164348791331464ec48c90959222aa93e0a627c498b712e28c938889175a499a5651c45c519e615226c4c8690b51324a8579114ac8b89592708e3dc4b9071963a88a8af24241c5aaa63cc7311722a2344553120620e5189710728e4c42424c491899454a89332bc7511524241c4841742aa0e5191127c7991e22e58c9591321651c9896522222e59488af22264bc859070f71f425c8b8af4ac419471e60ea1f41f51515e40d3113313745cb99314449917108f13e1451515e40c4cd211e6594a9274124a891108b9ee41ca8ab227481) (k 8 21 0xe63dc5b95907e23c23c7b8c65c441ca093322a5c52309d26e2dc4f9272269d84696f126274398bc88913a4893715a8b8ac96f24e4dca89333cc494b39610ee4dc568a71e627c3dcb70a912a2d44e98915a29c4f8b742c51c3793f12629c5185395a2a61a4bd96304624c1f4ce9710be5189385f1465493e8381d4f70e62b51716d332614ad93f15250c504a187b11629c8aa4e4cc4f8f72bd291473722743a9511221dc538a0a6e16a2749b96e1fc4f93315e3cc15b14e9fa5293828d152a2494938b50ee0ee23d5509d51c2744689528e3a8bc9222b44a4a713e24e4dc5a96e859034c419f4fcae9552bc5694b08f1171e65796e1fc998a34442b44f9152062525788327616622c898a90be2aa5782522a43b89513a4f95e9b8b52dcf1)))
(br 97
(br 119
(br 87 (k 7 12 0x12b24e1dca0951095a465042451127245ca716d2844d44689511722a22e4c49da723a8ab9171171e45383d2444ec8b8911a28791e27645c5b92711722a28c5ba5626a4ec26478a2e3a84f4f122e22e8a92743c4f43e8952449d15d1e24e4878919352625049c90f4550d17b2ca4543b84950d2424547509311e2546991543c4fc8a9874ad29) (k 8 18 0x9496714e22e1e24096b252434264c98a609145c948931ec45c4084889d27e54c9790d25259c4f49491526d110952561dc434948990ee51c83122498fe0ee56c3f8932524348a9671bc4f49482a8912ca3144085d4444ac948810ba24d1521a539a600e154789592c60f62b93109b07e4986f11524a4a44ec88a6222e494c11112624e4a392226224c7f23c58c9888b92b4ec1ec53d874444a49893b0ea494c116a15a254609591061ac3793b16cb743c2d4489751024ec8692913a285270291322de51c9292b26249d0f10f24c1549491518a122534a78ad1dc314b709b0f610d0f444a3))
(br 131
(br 83 (k 6 8 0xf624c4544a48a925584810e9147276818931424785092725e2524e5211228684087720643428481ac655cd3) (br 91 (k 7 15 0x13212a3449592e49c34cc796310223c4e8d143c28e4b9610fa344a08e909734cac89a1dc1f44c87713a5188689d21648497810c9d14634c68a1e102274274a308113a8788f58c25c4bcaf9631463450f49ca113916a2c643ca313924e5046892e9d8cb) (k 8 15 0x2a87724e2844aa522a25bc9393b4344e840c9d92f2b6348968491a63b8a10e90eeaa88193f1254bc2f90d51c751471211d25a89d15528e42c498a3893564d305090d13a9ca4e07eab90638649c8596f3024bd2b0a992f2044a90d24460c628950a313a254a10691064984989d34a4553b29a2d6594a692f2769395909393b106c09594e468a1e1224349091524a282244aa88592f53c9d92e4a44549289543c4348a8c12422449a815490a722447313925e0fa344978e62450f1032ca5044e4c09471a2484a109a0ae51c4d9411421353b1064b93a126284b185d0ee32a0aa27481ada564ad1392522844a49c935216749151d440c8a9551f44b44993b1823441c8aca2a8781a93b21e1d240d6f21a4549128c8f)))
(br 135
(br 87 (k 7 16 0x4a89113b2225348f06882f1fc5187b1290260f6d597b23c26244c5188d14249495a72ae84c8a32c22549e8cb1a22763448f4541ec3587f02f29e479e25b8478b71962c24ecab8f11044e44a9a20e69592f1594544fc9d89d4f41fc4793f08f4bc95a528b83889513d2628a83d8990fe4552949c1e44a9551a225244c8b91e4ec11c1e43d91e4ed970e61a225416cac90d11a2386f0e617c4325c4449a8ab89e93f22a57c9795727647a2e25c93) (br 71 (k 8 18 0x1631665688a92f25a1ca988c222e52c228e522a40458428915136114f12222c61e49d871142d4853c1c49296f22a94b2a2a84990304b0ae4d8659a23e88193b21658c9789a84755c4d4228e513b0ea5ec968cb434b74c49d12f25a4f49c90d10d12d51c171390f22b9222064e4ac85712213a4e481a2e13a15c4891109d25a24c608e52162524956345c9b12919630425a60891091206ac88184a57126d6345c2f12d2221e44c49496521a0c4c11ca5b8b48cb2624e42a9a23f84c8f11424e452cbd8a58f6948ac9312524444c4a691740c50859a762f640c3d89107f2063c49c9812b2245351291662a8819caa785e08a174728631351e23a95903f276134858f213a434969111661153912d222948928630ea3c4a126c6892e27658c5680e9392ea2a8d10831a21e47d11515a254729221e24a445cbb8489290f6a785e4ec6892e3989a92509b4a40e48a90311c2842e88d25ca3) (br 91 (br 120 (k 6 12 0x8a8790ea20c1ac4e8b628c4544d55522e2b20a4bc859166a796144425c26c4bb5220c2d45530228ca107f2c24e4ac8790b253c5988311a658ad) (k 8 19 0x1ec658b318a2b4378750b62544b46092e2c253c1187b0de6984b8fe09e4ac3786d0f61e45344a96a1361364f49530432c7f1a628c570b52a234c518a784f22a34cdd8a32c64ac59a7612e20c26ca312a34ca114d27a56456a5a4946583c8968cb142b886913b2564c4469821fd610c10b312a13625c6909712a34c6087f047046e397f6042d47d4a42543f89b5655320453c8096515520253c85a220aa1ec3f8950fa32c3084b88112a2a25bc4aa221fc5bc30996d482789b22a584958a30fa9d8b78b78c226a8aac622a32c3f8e507f1f44d50109aa76444658469889693d2764c5274a42d4a784725a16c6587f08112e1fc690a30fe1647d1e41a4569320fe25e664bd9114c53927412e45d4f1a222a4ac4c95927234c6907d14627453cd59472024e44e8a326c9583e9a227298a5a06213a4c55109d4b46985a9310ea0d6bfa7212e4c94214220c468d132d0d)) (br 104 (k 4 11 0x2843a90327628c969812b215434953) (br 77 (k 7 10 0x1753cb297b2744d4858c13c41d4388c15641a4858a11112f2494f10f12221c49d1e44343886927e4b41c44bc3da624e8a34e43041486d11509e49c978a328e9d864c5196b2a62d654d5924e3da5a16a28c3c4d48793024c47b28529) (k 8 15 0x4a4788c132e49c42c9482385f0ad6b159132ab860929142126418f605f284408f128c5c43a90312d6042a8518be2165fc9484514b1ec8307f10220c4898a2525985e25a0fc1a4a108a2cc728c5078849252275390d2208795843c49397727654c3c42a86926245c3c41e2b79730bca989ecc87892210253c898f113a52c275110590d240c4a41d254252988692847b0693123044e88ba72166304168c5142394990b30e24c44a8989324e41d55c2843d961272264789469e8a996f17f6aca58a32ae22e55c2185085f3565bd2f02e2725342b0550be244a34ec5749f9d1296544a68b305aade40420c7b274534a794b2ba25434a1a132296598a30d22557727225e205574c44b49c96549d2b))))))
(br 139 (br 83 (k 7 18 0x55c939430be4bc9f8a125a58c5789789c96d1a6958819364c8958992aa4544989392e51c7b08d2c65b8819272b41d4628e913f09a24c9d94112e17c3c9ca15a1e45b87b3c48107f25a2560f42489513d24c6595e0f62642bd2725d2909382d8f64ec9795e52c1745787b2c24b8d30d32963c4728912fe4ec938b725e9586996324e4a4728911324da1a12a2bc4693b15a3c48f) (br 91 (k 8 18 0x1021f44690d0fe1424ac2849da1a4a8a795f25e5644bc508ad3c4b687d2641fc4c92908e1ac979392563942c8ad12a4e89c8479ca1fc2d894b6e20c958b9a2208650834ab642cac89e92f11e51d3b0418d10f6478968feab88588589e25253d2f28e0be4444a8fe6992e09e12e0d6274690f11821242087d12a234408ee3fa4e0d21d4ac8cb1421e43d89702d92a2b2344169151fc3d8974342341d43587d22a3f8972741ac4a89703585e505150950771a2284b291512a80a720f62344b9ca16325a948971d48f06b2720f43a83a84e8550ee234c096d404a13c4af) (br 87 (k 8 17 0x2762549592f1852ae5549c83a93b4849791e0e62de4e4ab8ea2341d98d0d12d21f49d1ca3a5610990d21543a85b2b229a5643caba14253ca188d11e03aadac627429e9a96530a234594b69429c853c15d394d417d550ab92f2864e4750be2d23e89a9423da420530ee1242f9674d495965504f112b26a29e67c3330a5750d1551a6206ac81d43c88d23c659270cb1d24e42f882b08aa96326a5840d24ec4c922a0886a723b82a9812d22644e49d12a2aa9d9273444d49d8950ee55d2b4544bc908af93f4e41d42f8a12762e8498e9182468950ab9670a124e4b4b9983222a7a7204e4c93a0e62728184d0ba0e47488d03927472ac29e8b292516a1b43c8430ee33e4bca192729e60c3f81681d0aa32cb51d404e1dca18411a632d3516f11e44497963286564954044bca18dba4e1d4b19591411d21541cc3d97b12aac9812c6479ca286454ae92f4ad29) (br 71 (k 7 15 0x1d43989089a4945083484f092494888a10bc9d89d9111424d8489552b249475ca088109a9d8b79292c22444193927a17d1108328e50a962764849c8a110b28e0565fca3a7644450936ab87294703b55c770e929e1dc2747294f2fec194714125e51c929e2818d1) (k 8 16 0x2520b664c948435bc9585090356c5cd471260ee08c4d83b1e240cab87e222554788932765eca392707642d4307b3261d46285612d13a5e4858c11a649d0d15913642c6990324e78865453c808495649ca964ac564b28e521656d274a52f0910ea4944349486320c688a396f1221a2418b621a3c4899591a61e252c44c6892b34c494443c4c58571a20fc6285912a818ac92f24c1cc4c89489287952c4e4a589322217903256978ee3f81425b44d84910630495a529789788d1e21fc4d85750c564968d321630420c7290b24a9492b10b0922844445090d15c4a485a5ea1a962f849d4328e5fc26c9c94729e7896f25e25e1543493a07f50c978a79430825cc4a89b24e729474a53f))))) (k 8 14 0x13b2225ec898899e22724850d0728e63c5510f12ee32eab8962024352b12b4a421a4047707711124a4341b56c4992e0132fe34d0d206564b98411e24f44794e2b6634859312b22aa4ad1127630a4849896f09b1a29693b222ab84e9311732562845390b1a28685090d44c4ec8689ca52889a61ca51c6290b12b2528885390b2223c4d3202518ac97d2de4ec9489589925a2e64e4c292b4a42843d9a68685a8951012ae2d43592b4ec94a221a64f5132bcb70810992c23c44ea5a0f11d45a88332c4bcb79152161425982d9060b63f92e25e26c8592122a1fc1dc858b25188995926a09d2449a92b4541d4729154a4af14d26a4842bc65a2a38628d0b12321645457c8192522a7890227239457a521022447895f1460fe454aa95e1e258c248e512e1a49b1394ad0d29d27)))))
(br 137
(br 98 (k 6 11 0x4549e9252a23bc5b8878e913e49c5b8a789b0de43c4e49f24e2dc574dc3044f87913225a49c8885090f25cb712d1822648788913e12677922868748911321d225c9f24e3cc73) (br 101 (k 8 17 0x15e11e60c9e96f13e4dd2d26629a799252ce2762d4262274d11265945a93d4dc54a6a1822245489d9371e64885493b24a3049f51c3cc2422d4488752ba918afa6a2ca5643b85513a4c43a9354549995e42d2715f29a5c4ac83592a5944e5610692e2594b096927413a48a6e2a42b2534b29215bc86a028b8a69232822464f4ab9ab29a65cf12ba4d45491527622a3449b9310a113a22a55c134ec798f143c274a793722a43499a4e27a49d1708113e23ca990d07e2662ba23c9995929a2a479a1e434939172bc2a43cc8f21a54c7f1f4b7) (br 104 (k 8 15 0xb52724b44c93b13a2a41fc3b85b24e27454a5e24e2a4f30791121a4ac8a903f26612a49c989e64d47325c404154988950fa4f8a9139165404aba1a27a65c4e4ab8934049aa6e15313a4b82ba6e25a54c4e8a989d25c2fe4c4b5b069b9334ec434698b29352069ba5e878af93329e564a694325e58c264869374e44bd0f49caf09521a2d49a81bc97a0220c799471ec5687989f8f32ae808e610d4d44a89ba7a57a2e2020bc9387b1350f68784d44d53b2f687b2e4cc22c4b9a62a21364cc3487d24e9a84bd570f6075544af07615e0ec7d2d42644f93913126e1a49995743ca39274550d0a112a49c3086d136408a92dc2d42a8ad1424c48a8791262a412a4f90f2bc4c4939210c22a47d09d204ef) (br 105 (k 7 14 0x951e20fa9292121a4bc8891509f22a22c8888108e5a8b789f12211c2d87d2cc2544850121651c928b790114f25e28480a165989c93d1025bc868f13bd171472764bc4e4748470ae204599de878d395f3065bc9989a8ef2223b8908591ca224aca2e5784b9551152c627d352760971e24f49d1974dc86a5e2ba3c49b8970ee1ac9ea2e2ba4c49793b43c3a49a8950c22644e89d89a96143d151f4b7) (br 91 (k 7 14 0x8a8832463cc7722e49c3c52d2222b24cc9684a933444970798a925a184a6a1e5048b8ef24e25a54c7f2223e89394122a4941fc9e87511222c9508d1321124a87926c55c9392322a65c2548789b60c6accb95113b43c9391515d372662665748a8ef13314c8b8ae9212624bc4687d1522548aa020f64cc4d93b0668791e16a4948a927434af) (k 8 16 0x3a4b39570752ae1f4a68f30aa94129aab9874f44b5013c499899839877126494488e555c8f08890129a55d33434554ab92d1313949e89e90d26225a5a4c293d2068897d2b280a6e05e6d4a693713d2aa4dd151ca56c9990d49c564a093711126e8090324a276a389fa1624a1370ea489950aa24c4d9254fc42d272cc4344dcae93b4849784898511a564484e529a1cab0941081a22534909414dd3d24a3c4af45c4347888b92e4cc2447995116627c27c4890d0b645a7621a3c4918919e645caf0af2462de3c53f24258c55497923545113bc254809710b526c488aa97d26e2bd3107d1d24c4aca4a2aa2f24c4cc8f153444a1a2664045693d4b41d45a89d26e2bc4789892d11e27454a021ca2d4c28612e22a4e91e2306868869591594cca89374553b09f29a1a44e89d94d43451d3715e0952bc9d92721a454f13cd0f))))))
(br 87
(br 105
(br 167 (k 8 17 0x16a4e41dc9513a07a9d8f126a08d3c44e89f2664e52112e27256c969371261cc4b896a6640d2f1de4fc4cc399572ee06e1dc1a4ac95d4e5372063444349884a92b08e1dc98aba274b743c4dc1c49ca1a1e2484c196f26e1e2484cb9832de4dc5b0551ec4b96e1711ec4483d88613617c448950b6c184c89b12a33e574cb92b3cc9784d82e1362550d07b1364e49d0ee3f82f88924c07a574154728762bab78fe0aa0ea1dc952ba2d85a89d1ecb712e9483d81712a24c3cd590ee3022483d93a10413c4b84b93a5b8d110325e9b8914f517) (k 8 15 0x4e93712926e56c39a1a40c5fc40d2f1461dc544aeaae4e50f09ca56494ef0772224848a93921a8b84d90307124c4b88096321e55cad97f2a6399390b52721d4518208930fa4c93a2b24e45651725e869a20ae0ae0eca30d23c42589508d0b612c2a84305e2543942185356c770891461e44687d1551e24e4508b54452f02d84b1dd0f22e25cb71152522642843eac20e6274869112523b89a92f0771de25490a7a4cd570491de538a689d92f24240c8889b96f20625c9c9324e87312f434d110d1ca25c6893917f2224dc4d4688952e2434aca2a4a50f0950fe1f52f2dd31))
(br 104
(br 147 (k 6 12 0x58c8a85526240c43c3a93912eb085489d32a13a909612621d48192b21e9b8978752721cc989351212624d53322a5950d) (br 152 (k 7 15 0x17526a2548f1754cc3984e8ef26e2e2444a18ef2663a93f15b1332768893f4e413a9a96f1de2dd2b45424c4f9412ea5645a9351394ac9693326e27297a1a40c5f455d5913715f2721d49da2a4f511137169336a893d07f0aeb988693728cbc9594d45448193d4bd0f) (br 167 (k 7 14 0x9d92b2de2764d53727e4bc4e44b94d11e2a64dd2f27e3bcae8734444e45a880a425c491a061372c69a89512126a2ae08c4b9435547512d126584ac9350934dd3909ca022649ba568b8ab8ab89d12e4c83a93b13a54c4dd394ac4e4b09631ee8ba1e15529a1f488a425444bd3912f2765c48795112f2567b9172d44aca99332720d24cc1a4b5126274974d50d) (k 8 18 0x1414544bc77a2245c87887a0622245c8090f20628c4043a8818d20b624c7d2258915d20645c8795556432c8891705d1325fd2334613e43ca312640c4849c95b26e32caa90f206a98e618f16e4bc9695522245c8185483d1324a848569157564750b4a7a564a696525a484c2ade22e574484c48492d23aac28089095325e3bc8b9614e426e28d152c226e54d5743c8f1651ee1b40a83c9691d45a84c8a9104594a095321e5842646b2063bc3bc359523e81c8953022a93a2de1eec395b21e21e4453525e4043489b87913a43cde9012824c88095521e2ae60d35564454c292f16a22a2083684126a2d4248896042d5594e50d))))
(br 101 (br 147 (k 7 14 0x1331222623a8731852422749e8552ba4c4f31431e656d291392662724f49995d0732541d44e8a913e3d9154a43464cd5d4ec2c659c9e9154a49d9e68787893313927a58caf8f148d030b587b5bc9f8a728629e50d3921e56c43c7495512326a40c749b515443c6b2751714d1e24e49a89ca5245c55c4895526a3c48bb2e4c44ec455292862ba4c5395850d) (k 8 20 0xaa1bc1f875122135454969650ea809551352aa0822844e88f12a9c891434f70a92ae5649c90121a5cc435330a30e63a49b8a927a968b093d1631d29b8f74a50f27e2de4fc878869152de4fd2326e0863dd4345c11e9989a93b2c22661424e4548f32dc4cc3dace94a1e1e61d41d50112a0f61cc3a90320247840c9f9431e65bc399391d44eac20ee1ec4fc1784f0f615c8792d28215d2557b2d62d22a4c08570a257490880adeb98e60ee1ec45a4650d29155282484749392529ba2e04e9391522d47b2e6948c11332aa9094108f2aa2448796145cf753c5c48694d2064d4276454869394ccb713d29eab88893b1632524cc771332ee4d54f1112a656c9c96324627243c5495d24254c91a9e5ba6e29c4cc8a9290910731dd0f1392be49457c54977274478b0a1e20294ae60e64b490a9e7b8bd94f4fd31)) (br 147 (k 8 15 0x30256ca78b72b29194312e25a1eccb87f282254c183988b2822543b8ae97905759c9fa465ad3d14d2caa19e62c21e6988732b68a8c189f12a3a45184c4c7a664ec748924550f0570ea244504909631464ed0325631e5acbd96327640d0f4dc564cc8a930a584948c185714327a14c4a89b4fcf32562c65044d93b252534969252b64ad1713d2564dc8a9172762a492a1e27658d033c412e264e50da2543e851a1e1ca5343ea42554958910728952da5fc8a87d21e94a623c50d) (br 152 (k 7 15 0x40c878750772544b89b22a25e2aa8889512e2a42550311126e5051524a12e40ce512f22a26c5493b2c28791e3cc394498a92561e623c95a2a0ea4544c87791557436a2248d2905a84f1ee11a174a09373328a92512e4c8808f321e25643c4a87d2d412e1749521e2dc3686939425d250b193343c79a2a94a1a222254868e52064fc48d3d2525444ec23c349250fa2643ca1a2820b21a55926e4a5153dc73) (br 167 (k 8 20 0x4ec9789e92d0da948a91831d25745040d84f26c4a88b16e0ae1321fc369ca2a44487d073254f31654041f44a8ea4ac22cab8a92860ea2c655c690fe3989d9264783b84f0732c615c9fa4624d3712f2864aca092d3c5171851e254c9989709b12658c2243a8952024ad2912316e0fcc189330225d3709525678a2e2ae3c52f12b2ae25c8b92115d2f24849fa5277a222024845a96527a54cb88e51e248c50c9791112a1223944a8908951ca4bd374f478a2e818819171464cc26c3d893146478a90e912623c51a524ac4ec9e8a912a45c819e28789087d09692f3cc4bc9f21e948f107f1225744b84046929a484489127288f1952222de60ccaa524b4b68819291f4bc8912550d) (k 8 15 0x88951242504aa90f08892d22eb79571ee2064050f5642d4aa8e514345c928f710343d691153a44047293f1e63bc8784a90f1523949292324224a5227a5fcaa8aba6e16a94880a424945aca995713e564aa9013dc8b8e627a4a45b96322a3cc8090312b43c4a4879de0ea444b295d28256480a2e7888792915b202b29552c21ee1dca18f126e12c455552ca43c8d1012ca5a4aa92901697d404b09295c41dca193727a5d4b0969252908ea11a1643887d0ea1ee878912549291e1515945a8959112547288b92b2022024b4a8841254728b52640d2504b19122544787d2022862dc3ea6e0fa40472a5e24a7787989312e1a49992d2c287a522450d)))))))
(br 72
(br 147 (k 7 13 0x1fc599031392745183f96127a4e44589d8331e64e8a90dc45507059a1628c81842cb512a12aa69412044e45a9071468694e26a4dc869150fe2c216a868ad22a989ee0d24541e4908f716aa69410e927641c8a9211211967b89d9de9b87b94127426490a1a608ac8972823dc9c92109c92140c778f725a43c8a8f315c1d4a689194d4b43e8548490ea6652122a504be85389722a5044eca0a423cd372041d485872939112a68c1434c5) (k 8 15 0x9d14e43427c3b9663dc2d45347311e264554728b51012fa25c6911716a254a98e64544088f56441c1f48f13a3bce930454843c8895920e9b91714e2b245c90911182868298a920448c8a8a73a4c51370f61dc4c888881242434ef1ee29c2549d8ef21a444729661d251c8584a84a8e91664fa6e29e3944a89f23c4c84793a2768684b92f27611e2644a91521a4dd113bc2644e8732aa3941cc4d89355c91890953153454b08369324ac9190d4ecf7304548ac8a92764d43993908f26e4e45689d4545e44a9352728684e8e91392064d5472ae21640c9f95d2c24d48aa6e272584c493f11542c5693515253cf70e92722065187f0692729e8a927d0f32d31))
(br 147
(k 8 17 0x4cc274f307f1663a49992e22e53cb792f2dc8383996b25e564a089b92921a8390f10d31e3dcb785f08607e20c7993343c9796e3bc41c8a90f1e25a4c192e25e3c48691520e22a21a4552943c4bcb783721a43c9f1dd3b10f102434ac89f06d0f625cb096e50474887a622824f4a3a4a09e60c3891710f6143e96d2c23a49890d2d422c398972552d0e522e51c9989f40c28c714b728e15225d1710d26e4bca696142c58c4a8a910225c51a0e28e5350f1150e628c4b93f25e0ea28d0721e9d89695d146204a116d2c23cc8787d0821ca43d3b0f716e4548b87725aa098240c5349d82a9421f481a42206394878a91414b48591509714629a878609170ea394878d20ee51c9c8b721e39451a76949d2628798f71461ee28c7320612f21e5b85b92e26443c4c91528d0d0a321a4084a85521a40c9889a9652063c8a9274d1)
(br 152
(br 105 (k 7 16 0x5dc418f309925288879a2a51c1f4498791161ec15c94a662661e64a4999150f640d371dc3f84996f20615c9793951c4ec4955712b27e4ec9e9570fe888933bd0f13b0ee4dc5344a9022645744a9250fe1cc378a30f69483f9351794949592d12a0ee13a1c4c085d0f62549326a0e21dc59942949394344bcbc93929a4049aa422ba52caa9972ee50cd38970ee24c3da2a7b8a7) (br 83 (k 0 0 0x0) (br 104 (k 7 12 0x925649a86915222a0fa519591321a44d4a923c2a44785727c4d4418a32562ae968518a116a8583c89f0924d495939132868a092126e276435352168a9ee27613224d11246484ef10d26a4848a84f90f11125a5648a8972728696a1024dc79946264b7) (k 8 22 0x469592161e63a4a693a4445353721a2564543cc6928e4449ba52132534948b88a906c4949794d434a78e523c22c2cc459331e69b87727c454478a6a1a0d69588a90d2563487995911e2745996f29aab8868279e69690b1550da254ab84aa5688828c599572668785186112e4b4e51e622a5bc9993e9b8878830ee24a4044c9469796e24a43c9783d2160fa1e4b512a0a68a87287718c5545aa9a2642ba554ac86316e20c9b94312613e3ba2a134454318b712e0ac218231064cc2687731e28c978a794d4ad0f2460ee1b42e25b44f2d4d697d16345423c97a4a2542d4b69152a22a25345ab124ca1a9d88793716e58423d0d12b242554928b302d24ab9a5e48d573dc4349788792b2461a49095524a5653b09511525694a222a4ef))))
(br 98 (k 8 15 0x7b94124a4449091706f1ee27c3c90729c3a4158e50f2064b70a920240c8890716e1bc8792e15222c25d0724234d531112421521843cb1213e444879823cc5b85b9030de41c7b87b93e1013045a8d22ba6e0a34bca382b82b146454958458b727c28c418430c615c3591525d0f09f21e25c51a0e948484d32664a4838499032660d21e56f146378a71391a65b4958790d31a479a5e1122724a46943c5b453c0390f1ee3485b8699820dc6d0324fa1a16a16a9b88b1522645b4d58250a25643e8a91268393306e05725a4cc8194641c9796d2b2304972420c14349b90710d21e34c7285f13e4e44c8ee0ba304973dc73) (br 104 (k 8 16 0x1bc9f88686f0ae1cc9f89d0aca192f1392b42a48f151272454958a905a204564549462b44e83a8551462aa444519332a24e51523d0f13716a4344e92f13221a504a312f26620c9b9433162b41dca325c5049089715a1dc4e8a31570ea5089323cf708121a4bc1f4269522d44b41f8f325e4e4a389c96a2a44588f43c9f08111e4f4a389b93d43c9992f246132889de0f71164cc8796a0ae518879472de58c3c94b0925a415ca34dc454249650d21d44a90223cb7) (br 105 (k 7 13 0x11121a27212c609370c25ac4196a1664a4498de117242494ab84c9463b8931571465a9393dc51c9c90d15920651cc116611651cef10f25e2da254c4a1a05622c2a88aa425a9ee4f84042b11250c9788a96b0a31dc4a9ee2227788b83f0ee5992e252434a7) (br 119 (k 5 9 0xa98f32464cc8689e88b28e16a8693f26643c6915512a25c3c93d12b4a511) (br 123 (k 7 14 0x27c9292b2ca41c23c435a91128a90f1ca13e0a4b088916116e154728da2743e88f5045c49589597524a868e522e908c19212ae5b4ae9152c25550116b0d24bc4780f09d0da2043c9616141ccc296111e288478fa4044049490721e4948a9415645b48b95728241c92ad211e12423d472647708103e0f25848f13a25e404a089d29a4dd4b0de22a12a4f88095a3947304f8e61dc998a90dc2b49989910c93) (k 8 14 0x2fe28c44494a2a4bc4349694722aab835a562fe2cc2188313d0de0ad8328651d1715122a2a650d29306838b892b04d2cca98c995722a7987987751ccb8728b50a220c3c89925a21e8894609a2744687904d4b410c418b513a3492e2ae3cc809470de4cc3a4808f112a454ab91122e879165b81e9372522b24dc919212da50c9ea0220e4a4ae9212b41cc918998a308943d5515441d2523c2dc41c5ba960acb19470e921e8188a8b72da1152b25042ba0e4846922c3b874915092a7e15c8b1cc9f)))))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 102 closedC1_1 closedC1_2)
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 121), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 107), rootC2.2) :=
(br 141
(br 103 (k 6 15 0xb70f62d46185a87912e30c0ce4d43593210a22c989351e2314af20226a5a8b99312e4cd044972314578b744d0d08915a2e42e45aa6e12a2b45789b19a44d3f4845945948b29e364ef) (k 8 18 0xd90ee22c9e8cc8d911645c750f2554898989130a311245c808a7604114ca84b49489e3eade1847892a3d45a84a90d12208a22c4a87b6042b8b50a116a4d85197910e58cad87797514621cbf8fe17ca73145684ac868a715e26ec187b28c8997211626a8b845c9a92a26cad10221417cc512e668908d31ea2ca4849a8c226a6a4ca9652ee788a389b112594348949673bc4a5170a30da1fc4a87928456c5194127a4ccab94f3c45ca2a0cd1320851325050d28c3047f53c1a4434f10a32845c95e15e20c8984486d12a1844291528cef31434c51819d572524c4959de538215372824b4898b52ba4c46686694116a34c34c5aa528ba025b8244508b531428ca713f0be29cd90a74d4304808ad14e3641dd7514759d172261325045392d2264d498a1a484c3))
(br 153
(br 163 (k 6 12 0x10d504bb886941141292256c095d22a25c955d41b250c25c3f94f24c5b8788d927e4aa562624d4bc9492722d462a1a6689f84f29e1bc948af96eb38669412ca67959) (br 171 (k 7 16 0x4ac9914254c788d913724254c9593f1b21fc3c44a9420de264a73041fca792d2c24fca98f119e6283a9652a642c4c8b290b29c4d96a1e216c509610ca29c4988326e24215aa996122c54cbf96f1e26996e26240426cc111219c788d30c52ce2dc698cf1b65384d89519e2644096a868958db13129a484a489a8c55045e56527254c46a1a578278af18a2dc25c57931434679590b0a2a5d4868b50cd0de2dc508ad2be4ac2043792685953484b9) (br 159 (br 92 (k 6 13 0x67867893264334a685d0d622a434cf1323489495d12e4d45dc9892b2928a87915929230a20c4887915a5a85d26a9093e30e28c4c9630da564678949151b3336a79631515649f594a982b9710be2648d) (k 8 20 0x27a2445746ca823c453c9d9590975dc41b0a234a98ca941262564868af2ba54c5bcb19312b253ca98af2ba3aaea2823c4448d90db13e1a46c8ca435650db2fe484b18a11632ce53d3b15930e5c4959312fa53cae9675dc564bb967594468254a13c5151492ca54cf51150c1202454af1b22ca4542c879135364a995a66836c4a93e12a1fc6d97708127cad0568a127c3f95f21a364af32c2646c8cb07912a364908892bc868f133c6d4cf84a949132508d919f1b228c3649327a334af19e204c50a30812861e21e2c395f1a47a8608a327a23cd30fa2441fc5089112d22a60a0216114f4ac86a9209e4544aa5228cc527c4044882047312a0f44284296f26c5198a334990752f24a46590d132132458af0ae23c1741487103a8f20747a9492441063488b1ea2449927c20c458f11124556533cb5)) (br 155 (k 8 18 0x6797f29e27cb18ca9633026ccb796d306b384588f15a25cb68b754c988429014b429cb08b52722e427a6c8b92725455f1cb2da4f4c585b8b9584c18cd2be254b3ade0612925bd751512ca42c5c8d93342de10cbb8e66da9e9585bc67ace34c60c4089511a2d4b394616e2ca5bcb395f2a6504a68953045aa565d42d52d16512e204b9139282668a78cd17298a1a25a23c5b9752be4f41cc2f8a30d62b44988f15c3c4ac8d316e25c5189311232c5680c43294e2b25bcb392e608538a32e49f1591491492b64b9263346d86096e33c56a8254d21) (k 8 17 0x8088913233c4695d1b29c9490a995e204868f10e69a86089911e13286aea1322043a8951b210d2ea498d9132b289a8af9b3594434b7b7e5dc5449889903f262869492ba0ba47aea4f83c48a9822646c93515a469461770c52dc4c9530ea13c4087f12a3c52b19e2625e4a4a1a6693d2b229a2d4678c998a2e25643d49a971195a709e09e6fd3b13509f0fc33d5d18ab283c98710113622cc39820e657aa630a5d4668b516e07e2dc0943e85a9363989314662a5618221abc8851225644c8f14b4468669612522527a9534c4db)))))
(br 105
(br 133 (k 5 10 0x2b25fc9696f19a57c434539212765fc9696f55c47947) (br 139 (k 7 15 0x12b26e73c2b98727c5b84d92d2c24544489c9432523bc658c328e5389493f14e5c8b70609491125a8af172264568608b915a2dd371e55916b2e25cca3832c45aa630ca1a7e5ec2243993716a2dd3922a5744aca98b78930c2214489374fc57c9f9595748aaee252454408c315e2dc264ad5b53d1772ba51c9e89c8b52022dd3726a6684982d43e8c127c304ac8f116137e554931869fa2a2da4dd3d16e54d21) (k 8 19 0x949670c52c24b56f12616a4a42d4870f24c4ef13518a3bc9695f2ae1e498975434668538779262dc619574841747890d13b22a3c47a88915e2e46c86b0f55bca38a759cab86c84f8c115e3645baa63c43d4988ef28e94a7a12915e5443a93d16a1fc7a8c34fc5b95748415a51d152de2bc5b99a9585196328654c9a96714e4e43043a93d16118227cc526a778b7101182868a093f11a2dc1deb785b8b54e4ab8629851ea9fa7a1872765381b0ae57c9face958538d90c52c22b5591530a72de554cf88b27e9585a9de9ea5a1ea4d486a622626684f9390cb1262dc5c8f11823bd2948537)))
(br 171 (k 8 19 0x4c8a721a20436c7f5bc778498ad16a668779722ea4dc4484510250ca890b0f1454458991210e620286a5a2b64d42e9390da43477937262264b912117242cad33c2e4538f127a2844a97f0ee618b28b0a2a404a988091526c254c30b522a3c46288b10230ca10b52ca4ec8a8d918230c364f12a6568484b299e30cb94fc5b8608c52421354543c8992b24e4a893d25a364629e222a5c8458c11492da2551516a29c628b71724352b09911a594a89531e23645c92144caf) (br 177 (k 8 20 0x4848987892906a4e4489151ea5a86093d1de23c9b11a32c56856a8e10c2444c8cb12a2522648094712a9d8bc929132594669725044d99e2842649488122e18a4a87d22a13e13221c449014dc8a93619e478cb17530c26c4a48a8cb1166088f2846c83344d8cb33c8a8c32b47f06d87f2ee4f93911e332314c99391722353f15b2722dd3116513e29c28e868751652b26ed3f3045b9354b4504af93f1de9084786092916a3145c8948d930d3f09ca52584df84f12921ab78949492422047a93d15a57c6ca6e4fa762024c49a9211b2899460fe5046c9153562345389b0e61322dc4a92d14e3c86094327e4b4539b633427c9f96f17254c2195b16e29d210788ef22e4345b9011b219667a5a2a64f44689f1b23bd312428986c84cab6314218908670ee32ccf11618a77a765790b) (br 159 (br 87 (k 8 19 0x2025bca983988d1211492ba4053b15c988959311fc53c419972ce4f43f83fa564b4f121a54c6c8969211421c46c8ad11a1fccb08b106364899724f85a8952023647a8f119a2e4991bb12a3322b8970bb8954acbd87932a4f48992d3c4868f51172024548699a1de4c44f9550ef13e2f22888d4545644f96526a1745192b4a4b924c174518c48e60e613617ade252174958731463f84895921a8985943699a1b29e84ac3e94d254488a34b45643e8a32762e52924cc513119a56c9089084f92636c3aa2a2b62e4989225042e49089144ccf) (br 81 (k 7 16 0x1210c136c4c8868ef1b63d41262e49598a132564d90db15d37226b288a8ac8972de575a531e484958809134dc24c4489143424c9c935262664b08db8832b2948ba85d262564d91325c8b597727a1492726552925a2153b03f83f8e667c9ca56215372266293e2ee4b46c8a128e204418ad22aa084891519a4689c84f85d10a5d4309154ec3f88d10244c20453d3b0fe25447913364c3) (k 8 18 0x958db22622a9893e1324c49b1ea0e64a43c51511a2547a91622a22a788491ea254971862ea4ac45cdb11218a2650122a33467844867a9e7a84d89925a2fa50c9f1b61de2044a88f2b654c65a6eac8408a988f4048b8869170ca6288944c3d4ac8992565dc2643c461b3226e27c9689926a30c47881244cf0891ea19e30c4fa7623d1504ca524550125c4ac4ac730914e44c84c93632c4484495925223cb0a2a4042b244cf12564048a8f51372ea3d4668db3565649b1963f866a8e29e2449095122a2ee4844892d4dccf22cb51b222a44c6787888f13644c679b22424548b99a0da54c608488cd06a4a46092b22a54c7309911a244669e21de2348f25c4dcbe8f130e13ca99470898fe1cc4095328e13ccb13225625c499153348b2b42564f8732ca30c468ef05d1e21a48a8cd2626790d28e2b25945a8cf4a4564779b20d92b24c4b98908ad256194628d924c8993e12e2644c5432f65cccf22cb9))) (k 7 16 0x868b718a214ba8b511e2e42e5210b521a6ec9e9671de4e4c295118511e3c43894d17527a36d534b54f22a57c5dca98f10a334a3d43d5751264f84a9a54346d85193d2422544689916e3143045b87154c50c9c93b2e4ef4ac21a668db27a2a61bd0e6a98b94e44e4958db4552907915b5d49e85b94d54c958db4b490a2e22e264808db19e48513)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 107)) :=
(br 119
(br 137 (br 108 (k 6 14 0x23626a8b89c8872ae46cc50c52724c4a39352ec2e44c45d94119c5dc8712e45cb313123625c5988114627454cc526a23c568d126461c4b9470751365d8b313259ccf) (k 8 19 0x11645c9f87b2764c44b8b710227c5c8b30b32d24e8ac84e90d2621a49f1725d85689b2da104989592721f44e84b97213a54c8f8971724f8a98ac9a93321642b9792d24e4bb2dcd1055c9927e21c5b8852bca58a32c214651c5b86113f10221c478a328e3fa3e1023446095921a2625b4544ab9223453913513e5c976618b193f2ae5dc564228755441cc50981176b284f8b71572bc9f89954c1d44f8c31423044c8a35bc6142cd3f276091132a9a7a8f89693f04c93f1221ecb94e43089cade1cd2307d1265bc4889913f47d1b3142cc6296f2c61cc508ad11627c5b8af36c61c628b71661fc9c8a593f13b1a44789b16e27c9707f21a2e42283318651c3445845ba5a4d45ca9658c2dc9696526a2cd1b2d42b44889d0b917747c9711f2a2a38b72eccf)) (br 97 (br 157 (k 7 13 0x55caa8850994f4608a38b525647c55c5aa4206e2d49f90e4e82e8b79222964c4ac91f16a16a2744da425c99e0ce4b43b93d14e1749598a2de2d4ba91f10a1cc9c95713d122214ba8d32b2254508c129c2549c9292962e4c543c244484a89423048684a85111a5d45a8851325449e8912745d4ac93d314af) (br 149 (k 5 9 0x5ec9493f2ae1472c2a58955d45ed831532ae29cb0a7a29627e1dca328ea7921) (br 139 (k 7 14 0xa194127a4e48f8d10438992e25c87f1822444a8ad95e5383488112d15aa989092234423cb92ec2648f9291762545798a21a51c525752ce594b08a395b13921a5d8794b4554a09492c222a5f45cab65bd210951a61fc5796f2a68fac606929659c1f44891526a1a45b92a27a4a4c190e4e84898a26a22a2444c93a1226295e2964d4b189d2ea13a4a53d2ed4f) (k 8 16 0x29650c9e855d4b12a54c9ea9e27a5845189eac614eaca5a22a52c1465bb2e14659d6f11551c254284428a3887264a315e6285685710e16cc38fe29615c9e97617252421c9e8a72541f565565290570fe2ec4d9432ae5645388f14f296332acac229629cb0a8e4f44a8564cb86726a29ca3a964fd294c466c255532fa6141f4c29530ee9f96f14730a1dd3919b1a66145787f27e1e466cb6a9211e29d6f2729e8ae8cf2de11e14cc28771a29c82d4ab87315e1dc438c50b72ed534f42649c8c095d17651c9c9a52542e4c54a5591592a61dcd492915925243d3d4c51f)))) (br 92 (k 8 18 0x8fa7e30643ca3a9e2dc8d85989114e2044f96304f1222648f8732c627cc513714e4c44d8c50409125844d8d9122498b534c6881a4d91222766989f33c5b8c286d04b30a28881055654a984f8b71145bc9c995554ba94d0ba1662246796a3c8bb56456453cb0a622d49f91514f46c2b24ec5392e2764d48a91b262679a611b1b229c4b90e5989488919e4c4468d126a46cbb14f2ca234358629822ccb752c08656c919152dca38d91262ec2cc5784dc91b0e56c930c114e2bca59152dd590651124ac458459821e4408d11262524c4a792b126578b30972962448a9764f8448a709d2bc4989f1eca309d29627c3d97526a2ba4a4cd8ad951296574b534c688c109b9852a2679751432724ec5793e2464fc47c8145433c538bb11566d5556521) (k 8 18 0x10f0892ae6d93f1a2364598cf0d925233cd30cb9752ce28d0f12250c91833ade4ac2741543887313a14444a7a56451851922498b71152ba2ba4551725636c9f90f11525636cae9432c64fc87aa6091302455172ae11a1a4ad96e1b24a44554918a65c9face8d89f9172364b4ba87f1b68698221a1824552911a1224544e85089d2dc4988d43c2351b26a0a122a949352864344991b174bb1570ee0973645b99534a948b52aa29c868d30852ce5bc55c9c89110a498b73153b11e5789f97b3021cc4f8db14225428c4549d2b2344b719e13a364c184e88516e1fccf146284b31292362c24a4a99474f4508a32ec0ce4e94113e1fc5d8a11b609d2645388a91f27a5d89e9b634cc124455c4f8db13f1b61fd2916e29c5548a98312e2dd1b2ea43443c8d8a12ec4e8d32bd31))))
(br 103
(br 163
(k 7 16 0xb744c5389d29e4c47a8f10f613a1fc5d85aa36618408872261b446cbb95511b144b288b27430c43cb91b25684093118622c5c92d11e2b42043a93a5d88d8892ca23c7a96e2ee4fc9d89527a48c9a93325a46c12e46d3f2ce8996a688c5087272214458f12b22660f64d99a0a89414dc9a89713a44d1b17728248c4a93113a9996e22625cac9492ae50c9f93b2524b444c4a8d113ac48949865a89991b29c2e4668f1112564a08952ed0d)
(br 143
(br 104 (k 6 16 0x9f8b53023d4598c313f1b238a60c3d8d916655c5689959c24cab8971e44e84489713a9085d93b16e69cc5a265c8408bb0bb2dc4c825c6c90e2745d856a425c9134dc2ec3e8b731229e4c4b909730d1b) (br 144 (k 7 17 0xd22b4cd13715a2049d18631230ca48cd2da8d8598ae9592f658caa9572524fc5544083122c59aee09126e4a53f272554578bb13a4f85389f0762ecc30f52160f52aa42c9726a2ec8108127c8909107b24c4f9352b4b90cba7e34c2dc578b527a4e49a99a2e4f1) (br 154 (k 7 13 0xb922646c4589d11b21e22c5d9011e24f41f4478f13356513117244c66a162362443e8cd15a29c478b913a404c30b49131164ed3713d3c49485a8f62bc1b29489d2026192a26e0b9454bd90f1ea29c3d43d0ad0fa3d49b92ab389493114e30c7a9374f42e44897b2ce58c5d93744c9f) (k 8 16 0x4e49495d0ca2148a90118a2443984a9753221749e86c8910e64e9591321492ce4a9594ecf10972b2404488ae88312e7896a2ca30c7a9591595f48995a2b24c489a6e0a21743d4b18ad0ca9ea58c56a2a2443d45a83932a3146c85687a8ad0ca1e8ca8d28a891112ac90e2f23d425d4d2624e44893744cb91752261dc4c88a93b312594ae857893334f105d13256c7a8b9a1e2ca42cb98f502245972132364364879864c4564f50f53464ecad836478963255677152909e9861dcb28a68c32ca668b90669869884398744d1b16326216c8d8b92269b8788788992525786697646c46c6293b18620466b0a23630c5d8810f13353d524b3))))
(br 135
(k 8 17 0x12e5d49e8f105788e5cd9709d1b232c488f118a3b87aa6e09eab2654698d92c226c568b94a49c93759c26c4095732e2743b9370772ce4dc5ca5226e9691b16722a52c7889927a132578bb0cd2964dc94895132988b28c30c34c51b524b30a728627cc394b0a5a524b53b11b11b2ae50d3d0ad3122eca489923615a55cc352d3117259c15a2e49b126236144999152763c4952ca668b093d3d5350b715a26a10e5d972264408bb93727e2549d0d91029e8ac93126e4d52d16a1772e44f4b189730c5aa3668859856c5ba52578cd14913e4e4348af17716655c9b8cd2645ba62344db)
(br 167 (br 109 (k 6 10 0xb518a1fc5b89e92919a13a3349996e4582fa5dcab8cd2b4b793213a4a49c89926a4b4f11132624cc4c8ad244af) (br 104 (k 7 13 0x9989f0ba46c8983388b2643f89893b0fe236898872b44a87a8898ad12a8d93311623644c439724e8b713d1b230cbd8632de44c4f88d92d26230cac95a2261ea4493a26e55c3485d13618c4589f2da5c9762be19c5b88710623644c2b8872e421cab9133d4b5) (br 134 (k 7 17 0x6189b2622ec13e534a092925a264af0952ec98ab20ee2045a895282404ba8578b72ee6ec5c8f14cccf81c4598791722b94148c9c9350b910a184409014c4cd13a276112545411320f2254808b90ba2641946694112a45a7e4cc4fc99a52b382644d9872bc5b8bb1370e630cbb8b316e2ed2d0b529a5045b8bb0af2022d52d46d13) (k 8 17 0x19620c64cb4a7650cbd89693112a5ed750cb05e1fc61a965dc2bc6591308e30c4586586c89d0fa32c4d8af22c4ec2b83b18615e32c4d9169490eb384893d26617461899083274898404732b43f8ee12225a24d1331213a5c9311e23642e46c95a505370569651fc6688b15e4ec4f9230911723c50b11b2522bc46c9486a504282298ee27577066a822b25852d27a4e4988989691322e49ea36ab89e8334910b50fc129291e23f84a4b299b61ca089d27245a6e0b615c2e44c88130e2748b2c227622c5ca524e5670b92820fe59c9b88d95e2ed292724c5492cc3d45b9291e227c5a8669721321b24e8b509f2965ca7e2162747a8b71e250c4f8b50b315a50c6695713d16a9ba7e3f8948b928655c5b84f92925a9b976129186b38cd2ae4f4af0cb2162d4a58b92ae2dc9e8cd4cc13a2d46ca6e2bc5b89944d35)))) (br 159 (br 89 (k 7 14 0x3349e8671725844e92909d13210d0f43d49521d7f11e1dc2e498a6e13227c2647710e26c458178872ee59c238761ea4ec334a08f570cb19a748c13a1dc9a96159d132bc6ccd384722665c9188593155c57c438918fa26c44c3c92133427c4e89b2c6505312529b8fe2aa12a52c335871a22749e9862ee264dd8872963444ea824dc214b29412ba274578cd07f2823353744d1b) (br 92 (k 7 16 0x4d8aa8d21122b44da162ce23c5689b236618398890e22bc3388a90e23c4d8454398cd26c8109b2c64ecbf89111e2750b22c5e4408ae8f10729193926a2b248d332620d2564c38b08f52762c2b397713a3644d82989926a4c49095e4382986b1864d4909332764ba2a0a2264ce89b2449f1210cd242408bd8c52ca4584ed212364497319d0a618a6993512e5cc1cb3217361cad963262aba1a2364c49089891b55cd1) (k 8 18 0xf21a4454b0979112bb90b08712e4f4ba9671222ce25c9b9652ee6d9323325844e8812ae6884c88a92313246c692ca1222650b3341325643ab322b64884889c89127c4090b4841e46589511e4e4448990db13242c870ce1224dcbe84525a4d4b290b1022244c92e3f84b96546d1310d13213a2443f86713d2263d43e89125c9f0972548d98612e5544892104492e8982746c8910fe204afa2627c7a99626c34c9a95710e2de5849709726a4a9211b2668ab8cd11e1dc898909a66186892146cad13911210630d6f1672266c84496f26425ccb9a72ee2023656726a2024c4db27a485290668951866144489b2650d15932a334969492aa3649a9152a24a44f5233c44344b8912264f49097746caf))) (k 8 17 0x2e43c5291b21ea5253125a2522e4a49670b513e4b5210a4a624a45cafa13a11221cb514e11626cb914914e2b53109d26296aae4b8218972a22745684e84f95927a52cd144c408f115133427cb90f52ae3645c84fa624a5350b92ae254988cd43458cb79510f52da254a8a521a298a925d89c88919a2ec24c348812b4788b704096335652d5b2e43d486921139181484b794b2e52910d17227d3125a6984c89492e0aa5d8ad04084f99b0babe9750bb0d25d42b615c1ec4109f1a22eafabbab2909724343d45a84d8f512a6343a96d1ec3483b8db12a4e55f2822ca435233343d5314cc1649a84a9411322d50d0d248461c488951411762cc5ca1a12a908ad5b42e4278bb2ca4041fd512aa166a082cd4110d0fa2e466897595350770f22dc568b31725a52144c524488b91a26548994b10a55444cba98331252d354c51b))))))
(br 135
(br 109 (k 7 16 0x4a9154a44cc8a93a24caa82744cc8b2a65b8a331424cb797715a3048a93334c478d10991262443c496850a52658998932ee55caa92d30445c398969171222b49d095304ae89353caf09d1265dcab89126e2524d4499a615e454598b727a4a4cb1a29889e8b52721cc3f84d8975bcbe8911822c29a93122e4dc4dc4c98a3c4cd) (br 104 (k 8 18 0x6084b8872ea1cc275312ec8b8cb10b23e2ec9c9172cc15a34c60a6259c8b9362624d4a596d09d262599172e42744c4d59763645c8a30950f23645c8a311c2e46718709d2b4508a321c5985c8d945c47c4e82751f2ca17696aee13ab382749ca9e4fcb09552c64d4a5a2e4f8a984091f13e5949c9761666c84093a4b98604788512e4e90b30c6c88d85d13e42c42cf514621c4d8b92cc9915d26a4cc0c4a786512e2d49991e29e23c999635bc9c93108716a4e4658f54dc8d89892d19a2a652cbb96514f4d48f9331a14c44d454c9a9ea27cb291f2ee30c98892a48c096527a2d4408c10c116559137262335392ec3343287d26e5f4b79491861354dd310c30fe2ec9b9314b50b0bb26a34c518358a32ee8d88722e4e44d91226a1124dc99935182858cd2e4b7) (br 139 (k 8 18 0x5993e2dcc518311a56ccb1293044c86c85ba5a2643c8c15d45245b92d27226443ab2306b384e9772ca3026249caa61b22da968c127e27e438794a45b4d393f2ba11e408b31572ca96a362f69a81e44c92a2cc9aaea18a594ae88aa924fc3649493f4d42d53952c3649a86c87334e3c46291b2bca3ace12a51cb38b09b226a59ca38608a72ce5b5494a496ac616a2caa485a8ad2ecb69672c24f452ca70712c26c8a79752ca214aa96116a96ab2618b39832522ccaa84f8b70c12aa3c96715ea78a98c31763043045b8c3176a795b0b317627c6ca6eac972136594348991724e4304bb11a25c4784c9b20d92cc6289b0791725b8991a68d9150d91725e49b93d16e4542cc8aac69a99a0cd2dc4c89d0a716e6589f06593719a9ea6a454f5) (br 89 (br 169 (k 7 12 0x5d89d0fe26456c8fa762763643c89d2b22ecb90b727e4ecf50c526e2b44b93517246ccd18719a25c4a4b38c525a5dc4789a92d18a334b712952d830632ce10cab84884f3143087f07f3025744295910e3146696e13e1fc9a8612762749747cc3) (k 8 15 0x174cd1024dc4c8ae97230c544ae94b04aa9659c9e96d1422d46298630a2ec6186198a5ca521822ec5388fa6e16e26d291ea988b38b3aae0f22545189b2da4f45795b4a49b8f51294c51b05383f9611e2aba7a1b253d671572ce21c29c7a9312363e8d952c4f453cc39671b26184b8a72bc7a9960d94c43e89b1ea5d8a783e8a71eaa58bb2e45188d93727a57c479651b21ec55d0b0f12366189e8612c646c3a96e66a6a15e3d44dcad88f42c5d4cf86d1e24ec1dc8f0fe182578952343d4858f126e26c5c93231426c7884995e3d44f425c3f95e3d4cb10e1b259c1c89d1465c89d9373149f11f19a2649e89513a46c4a4ca9591fc9684b89d94b2ce3344a8c512e8587f21c4ec4e8c525a1fc6730d3f)) (k 8 18 0x498b19e246c5d8a112215e6c8a70f532c5d46c9630fe1f4364cd850a9e50c3e9a34549d89c969102364be93a4c49685b86f11e364538538cd1eac29550fa4b51b13d32a53c6c8992621363e92d4a4c30971b22445a87314e21c4d8f511531e47c5389709750cc31a64dc5a45a9492c218647d630b71e2284658d953c9b85d9152c22849ea62ba8b906fd4f15a61a9619723e2442542e8c332d4f0a71a67aace11e2a63c5751592ba1ac96aee52c216564651361466ac5c9591b213cbb90e13a2b47a9952b25744889e8ad58d1f59c47c4a8d90fe4b8228c12624ec628af1860fe4ec7a93115e439a612212e2ce5dc4e96127a9987f2bccb4fc9f)))))
(br 139
(br 83
(k 7 15 0x5c43498927259452cb31322ec4dcc49392dc2dc5993e2b64d4a491f1571b246c9496f23e27d67157172524ad88f2365bc8fa422524344a8b78bb1b24f88f236a585d8b09472724f4adade5fc5789e8bb2b62c656cb715e64d2d2ae17215e5bc4aa52908aba3eac9862ca2342e91b1322e44087f0b1941284af13e0918892bd3d0952745c8a089512652c4c89f4dcc119636cf5)
(br 75
(br 137 (k 8 16 0x3045c8572aa27c498cd0c116627c5a9960f52aa2844e53d2824e8b095323e32c9c8b9364c310126e334db0a119a15c3a8db112484808a997b47c4984f8f11722246d9011263656f2bc5b84f97723e25a2724f84996511a5553712d56d6f28e5d8c295513930a574b995b2f624c78a7e54c274b78734f41e21022e449a7e8f8db1411022bc39a7a908ca8379760ea3044a9b296aae13e4045a8808d930c5c84c8bba7a4044f9660fe2046188f08b0fecf9762dd4b) (k 8 18 0xd9172284598af0ad1722bcb711b0fe364c31b615e22a5b9411b630c6c932296304ba8951362d45b8479762ea6c8990b50d22bc568991392ca23c9b96e8f8ad91512636d210af11f2ae2bcb306527c47c578b32641149c8d113e13e52c932dcb925a16a27c5b9612024f45bcc197313e2dd1f25a34c2962f96719a09f264b08912bc5c9b21221e2608788812d45c97661ab22342bc6188d13726413a9e8b90c330252d3526e27cbb0911822e45dcaa8a4a7a52c6da568a86185b8af11e9e8bb05d9992e447a6a51c4fd3747c47c578b31725944f85c9761fc6d8cb4a4f5))
(br 79
(br 105 (k 5 11 0x808af1e23645d87915a4b42b52113f47c3144e8d92fe2fe5d96f0948ad1769096747d63) (br 165 (k 6 11 0x25a53c9e8d90a789d1828aa5227a9a8305010b7a723053d44c21c908c1226344b90c109115a2d46c97d17d32e5bc27448892a78cb849326122628d9564899869f8398872ca1f4404609962b45b8439132e48b) (br 159 (k 7 16 0x4889511312247c2885d3145bcb094323e58cae9151e26c8618650ea3047a8910c52745c8438c11ea30c5c91303310e1f4618b91ea44cd599b65c572cc1744e8c322623465cbd93908944caa86c93913a30caea528f8f532c2e49191324c1d42e87d10e58c6083a8711023445a879182898f51292b24344f47a96f5cc3151308723e5d4909131532ea4d44e49aa260eafa0fa364a795910e44c364a091318a244af124c31fc4e48b) (k 8 19 0x5a83a8f20cc4d893101112314615391494541064a93a6587302e8791229e8629015643f9862e432c919412ba7a84e98b2d648c5ca42196404b589e92123ea987324657d130791862725249692329e44c7f2860c3242225390b94d51f58c2447a88722a274b09132464842bc9e923226574a7a862d253d410f52429a8cc8b92422862e4c488f2ba3c4a9a2622661a721392b2304255792c22b24d4cca52a79234b4224ba8c12ba2844e99106cada1cc4e8914f4554ac9232a62b2584aa8a12a626eb2a5a574afa260d2364ae93919344cba91f0391b20d69491f54cc31723d44a45a93925a554ac8a4a3e272af8899592525ac5c89d0d64b5374856f11f29248ca093725a2464b4ac8f526eba88f88125223e50cc31a2908a997933e5fcaf9612da53cae95529a50c9a92d28289ac610e4dc9697561cbb))))
(br 91 (br 105 (k 5 8 0x5c89c93d15a8a8bb20215e21c4c9472960fe234cd58c4a4969371122e417c438af24d59) (br 141 (k 7 16 0x8f31e21ccf83b95e27a4b4688baa560991fc5db4e0fe2ec7890e1e4304b68870f218a5243caea59caf14726e5ca9e0b21a4498af0c12422bd630951a2b689b8b32f258c579233124d4790a092631499034a6e2bcae9232424d4b93342922aa5a4b294d11a182a4a6e15e9a9764ac2644988713a5a4b295d1422e4aa86b0992be2bc5c93d33491a2a15e2ec4c8b94a4f5) (k 8 18 0x18a26c154508c112626c951b61864e88b10119a4ac9c9354344548f9492a62341288918210c8695b26a5c88087f2522e4628508c11e2618669b626d630789262743c49b09d07a658608c513a6186089325267cae8c31963344d86d4343348a8f127a4a444844996274db5bc1fc688f10f113aba84e4bd8872ae9e8f153c2544e4869a23055909498221c434478671823c4ac88730caf13526e3445e4c496511e58c3e88fa4225a4049e94723eab9122c25749688f18654c8f92129a11e9e93756410d0eeab96328468a72898b48c111222c9b8cb1a27a89e90d0f14d49b939334bb0f12be3045088f0c788716a2744a87729e13c6891e3042d47f30c4d44e8c12527a85699a22615a5c88a9131ea4f4948a391527aaf8fe1724791617d4b))) (br 109 (k 5 11 0x9316a2244c8954a47891312125a454948ae96f2263d40d9150869f99622a668d3) (br 73 (k 7 13 0x3341a42361c53d15a6c8892544049493d28255c8d9af23e0b2244448b910a2b4224d785e47d8501e8170aea791f14c8b06c8bb23e8990d13a26a5c85644daca1ea469232821ea04c2dab611a50491a269f83a9492ea2643c8b919a4847aa36598d3) (k 8 20 0x3c49495b292304568669bb2262b4478d221c46c348872443043348d10a1747f09136446c9482893d244ac98a18a3345d8912b23042842449c98a3b9294342d4a49591421c42e8451b221a4d49491b0791064b4aa8874f43b8ad13507d0e65089115908546c2e98a2b58504f0ca32c6c8bb0e6236174a98911b2194868ee17d9f0cb0e620cb51a46084a47712927a608871293023347f0f22364d4479292de6c91a4a83c89111e1e23648719a28447c6c8951423145d0f11632523d49d234b31292022da8d89e92920246c530ad0a646c8f08f2aa5249592d2724a48091b10a3b8f121a26a4546688a8fa0ba68c9a84b0864a9b22744d47891b22a1e24549d1551e2608852cc3c43c96325236480875236274d317222499)))))))
(br 155
(br 161 (k 0 0 0x0) (br 143 (k 8 18 0x2247a933172272534a489891313cd126a18a3045c8ad1b24ec9886293933a254564c115a182988b94fcb30c112e14c4487d0aa1a44388b15a26a5a4689392ec2b5312664eccb0a10e654c568aca4213a24c909392d49a8908972ec989a62b25a459469a724f4858989771724ed4914d2922e4988458bb172998cb54c34c5c8cd16a59410e7a8792621124c49555ca8a6a15527a28c9c9a220425c9d95330428c5d88d9824e465a2626a5642d4f1272304cd06888d2249c9729083046993b484a993512e2a64d5132622e43153327c3444e4cd2764c45c89c95b2da4c45c8c155c8d9665b85a88d13e2ec599310b72726245a8bb13e1262dc4b9821729a8993d4a7) (br 92 (k 6 12 0x2cc8696324255c8d93309593b16658ca32262a2524959750be5bd1b31472c2f9a32422cc3586f0812925649c92b0a32ccc53344784595f15f434959a629e5d44588f13e19a28cb78d342cd1) (k 8 18 0x15326a2b24e5510b51673049a8db4044c4a79852ce4d50b0db3144d4689211662ae26aa58b314646c918db53c4790e2ae4d44b8a323623c434ca9552a64d42ec8f1131b64e49f4c4b7862a764d8304bb9394ac9095f34623c4ccb182c94634c8d89d91b2c65a4ac9231a7256ca90d16a408a993127a5242ca3c91a1a4c14049a848c5a91b1a42888d27226a28c5918f2a62424d4ad1ab2d4469022ea5943490d304bb13309910244cdb2a652459854ca08691fccc9394ac524a092b1668d98a266256a7899ade8599a2de27c23c3f89f4f4a390b07f13e4c8a599a32c5d88588b29e27c3625b4aa98d32a0b44ea7a565213044d49095f2725649194113e15ca98d694f2d25dc9893924615d4705756cb28ab96f1462ed0b344f5))))
(br 83 (k 8 16 0x1ccb39292760d24a49c93a2b42ecd916a32c7886c93913a32c5b8b917628cb313b2662e49f1292762769a88b11227c5c93152451c9e8991662b45c89f1824cc304ba91b17269828c9e84c98224d6b26657c69869afa18234d291729884a4b3987172698b34ed2b1295642dc4f8790d24e44889d08a88d1ea4cc85a562dc3c48a893122459722bc4a4ac8b313e2568a95516f2362dc9e9ea2bcc11962524f44f4c12722444e8b915a5bc4e49e89f1822e4f5057ac62e41f4d34ec2e49c95729a5255930d21) (br 79 (br 67 (k 7 14 0xf507f2b231453c279b20d21aca14a4478519721b2274488970fea98628b91ea3c41fc4b8f564c3645693110a1d44b8d15ec519660ce20c20c328fa4045649d93d22a44c619393141fca10a10fe25c6896622a144328812b4cb09d0a100662c9895961cbb83f9863145c88a8b31965747887303b1864545984e8e62456717213a4587f4fc3142698b0ea2243f8d128d631592ee4a49e9971a24e4b189e87f2623449aaa648cbb) (k 8 17 0x812725f4bb9132ba4a43d5630c11222745c9631ea578bd9352264845993b0f6658731161ea69856921176176598b594915d4f4908bb13f25234c3c86306e2ec9084a91509a1e462857b26dd86b54cc322616626a30434cc52021aca9986b38ee1222e43e8f505f0f228c9d9533444d460840aa65f45c87f13a61830c4889db2ea99960fe2846c8a309d2264848095e15a27e5943a87b2ce4e4ac92927657996b7856a6613a1d4618d92622447a899075304ac87a95a28cd30af1721023c45cb2e5bcc98a4953262999872ec970cb11624c4a87889d28c629330c153c9885d88f15e34c949ea182284628bb1023442742686b18a2ec2ec40942345630a30662ecd30d323cc31651a20a4ca93518a1a242c4e93318ab18af2e42624d56344cb7)) (br 87 (k 8 18 0x4b88f10e27421c9e8bb28466c2e9224042245d93311b30c6696e087364808751124a47893224c6543c89d942252609771ea3342449a8872721fc23c2889115a3d49d30c49a4227e55ca684314620cb792912e1bc5248d9290924e41bc949b2244c509919a3f8b68d92de40421c5093916a1cc3b0970862f843929122288452742ae3f8a10ea314448a787aade9484493a5b8f14ac3c4659291b21ea3345c8668f527649a4219a4c4948498c52e52b27e458438d918a25c4e8a99152362264e84b913252608f11724c8bb0b90ce3c45692b07525c3c4808c115a2ee4c45691b182174570f10b91824b88f234cd0572ae524c524cb3) (br 89 (k 6 13 0x7a88b0f21f4898b924211e3d43e92b1724849a93a3c44384acb29352e419c9515a66866c4ca721d44081b1490364c51b1964b82b96518a21c668b91351e22e44e8608cd23494ac642ca3) (k 8 16 0x25246c4c8cb1e212628c338b190b36a6849d9e2668668a313a2de9d88da664a444c4483495d22a30cf50bb2924e43b85a98232c952842d4898ad13a4a43c88914234cf113913b2664e49d1462b417c9d89999a3046446b11529255456912409729087a9810974ec0d64ccab8972e4568c50892522e42b43f88d2a61e4a6b162744b0371b71ea1fc949462754f0c51722745190e4ec8b16f12e1827a8670b781f5241f99a19a1fc6189c88925d5716f2da5dc9ca664aa561ea534a493525630c9895d0994cc0564d4518a99352aac496926228e4d4993d4a484b8771462b44c99a15a264698bb12e404c346c2425a4989352365681d46525432c8d0d32641a41c93912a22c328cd0d32644ec973d42648d9012160724e4b79766188723c23410a128c159425c390670f244c4c88710a1825191213228d0b2e4d1))))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 107 closedC2_1 closedC2_2)
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 109), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 121))
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 238 (Nat.lor rootC3.1 (Nat.shiftLeft 1 76), rootC3.2) :=
(br 99
(br 103 (k 8 15 0x12325a5dc30836a824d42044a92d39e5c49f8794c4564aa8348750f24a8a084f13f4e52309b45c9a84aa628984a91526a5445049ca4612e1e44aa626689f86721e20c9c86911645c1cc97029a6e48ca78971790ad2729193121c66a2613b29e9489693921627d232924c5092d453c4d83388a95a6690914f1064d44dcb394f44c8790959443d770d321e8596e0be4c426e26d232624fc419033348489d29c26c5387b0ca5044f85a86506507a1b4cc9352da3344512d2764557706922a48c8b8895044541889491512a2246927c45c668d321e3d95a1a640c29c7b0951364f84541795a405414c4af) (br 133 (k 8 15 0x16a30450c7f14629c284568538ad13aca84e9930be2b450a6261c29d5930c1e25652d26a2aa5bc56a628982243396a28c628c30a118623c5192e18453a122be29c29cad1464d4cd09a9bb2d45b8a31820e625caf8c9a7a4c425c60a7e8489a8569292564e9092b2618bd93f25630ca99353350f0ad25a16e2b5552fe2462845189516e1845fc5ba263053114e4ac878878a32462be959133353716f2562de50cc38851823152d14e15a30c628b514e21457c568a71869593555c21c298ad18219a5b46092b4dc318c343cd7) (br 63 (k 7 14 0x12913e274578a710630c3346299f2be405630c353c6543a8b522a57ca0a622c653cb988114229c314ac91528653c4199a16a14e62a12918478a995940434c4f9413151309704530225ca6982182948af14e30c8184f90115e2a6988771124d51335c2d4b68a716d256304618959291865a9ae2064ac29cc322a578305012b21ae304c544c14e4ac338d73145b8af0a24d427a959412924d51533517) (br 83 (k 7 12 0xa4861a524b53b13b18a524a1ab215e4e4a089b09b4ed310c50ca4f509056965564bb9431410d21e44b8834ac9a84193d4c4cd02f89713e64d2b28627640c62aae404d712314632e9889d86118a4d8508ad0c513e9492b2626b8919313353705693d1362b240cc096950c9586195910a20d3f35c3145693d4ec1d44289d8ad0f64ad150f258c4acc533517) (k 8 15 0x15e4348480fc568971a4a990d2d49d8a88830e619c698af1820ee448c34542bc518b71232ca1ae4f953226ba95516512e2dc269850c244c618ad19430d1540413e25c4798628c454989550ea30c4f8a30ee5793a12e44c418810971062044f96a19a4244f8972dcc50d715e4344d8869951024ec848ea25454cac93b040936449311868a8a98519ae2248984a9312bc43cb28ad22a61a021864e820c3d89b2d421e6690912e5b98a16a60428c450d22b2594b783f1e2578aca7616543d09098982284304329120f635c4089726254c75404204ac93b262404438cf89b22461a2a2564eca98818970871bc2398d4dc4ec89897212204890ad20c9d05f2121ae5045190957c424a9a1e11626c6906f1ecc560c43)))))
(br 134
(br 139 (k 6 14 0x12b26a4bc9c8b31862846b8c112326a4b45a8cd1ae26a4b45dcac92f2b65a86b99a3599e3bc5b4b287d2b29484993720230c94894a5a18231450c6697333d5725c23c3f880a9e344958a719a22d4b) (k 8 21 0x1292164cc7894b13a3449c88989731422c5799a15929e9490b2aa4ec42ca78cd2764b9570cd4cc4d4a79032de2725549a9864c44c4b295530425aa79352764e44d42c99a245330b526230c9ca5257a5e2fe1ac4589b11225c3386099519a978a987f2b22261fca7a160fe4daae40c61827c4a88d4cc24c44a6e4bc4bcb51011264a4979865186689b0fe40c6194e262334608668a089f11a51a6e2f2978f11130cd22c78aae5b8948772561044483492d2825b44a8ca55426c3592b12e2565393133419c4a9592d4af35c282534aa95927627c9c87526a4cc9712d2b6554ab8d626a9888993112f266614392a24e4cd02386927c449392624e819d332c640c1ec8984aaaabb8899330af35c419032aa9789693710644caaa1616356420c4aa624f96a15126c3289d1125389d92f2621e24bc9ca6625c419132dc2bcb333c28ca586ba5233cef))
(br 120
(br 103 (k 7 14 0x1a645c9184b88727427c9d9172061ea4548b9350223349187a84519abc90606b16e24cf51172466692a27212a52c9996313a0c4338813d49a9125a84483497109f2546b26a21e13650c918d64f4cd1224b44e84f90f1124e45383b9352d46692e5784888729e45c578ef21e26cb3) (k 8 17 0x27e1a49a8a30ad1069784393925e8789592f1422dca72b212e2dc2b48b87d29e9789d9de43c2563bd3f14652c87926272534b187f29628cac8ef29d290972ae4fc8b9551ea13a3d44895a1fc148b513f28645caa94129655c87af28a8a796d2b20d20f4a5a524bc28c4bd0f2461acb714e8589e93b2525648985647793b4a52f1152764d4899551428b90b04f9551a45695915e08926a4549d95e21caca6e2528b96e0fa45c488f514e599a609493a22a4a458c8a96e8582c88f24cc31152bc4cd133042bc608f515a1f4254c29752aa30c328851ea2b4930a32062dc998ad15e5389135c43c6092b16a12a3d418c4187f2c64dc5190326a6b89196e26e4ad3329c5bc9194f2c629a2d49a96343c9fa1645ccd))
(br 148
(br 107 (k 8 16 0xe630d3d58c9d8cc84952430d5914d3225c509067ac622d3112f07f27c4089708b0ee1fc13c9726a678ad88b13e1fc4096e9981c8951024ac3292f07f10220d6f10f09222c329594e44249706512e204890ad12a1ac459431061942049a92e67a7e2661cc9f87f16f2664248593e112524878771090ee4093125c6183683f88b13624c730c230c4b9420d64bc8586118612a1d5332dcc114e0732243f87b13e4044043b8ca13e4a8979092d443c328b2a024d43f8b530c5389f8b6a5e5c44a89f16a0fa4bc4a95916a56cc30f62c64fc9787b13e30cbc8592e23298a0b21b49a8a70b52666044f9025b94616f1de1d46513e0ef54cb189f2545a83a98116a4044f1011264b82787b26a0f43c8368770f20824a93519467c4f9310891ec1fce288b4cca196a6785190119e0da2545690119e28d392dcaf) (br 98 (k 7 15 0x398d314629c6785a8b713e13f2b2604b6946778518b512a27e5442283112a34c5a87a5250f30c14c144b714e28c698a789f35a654a19392fa27253ca1ada0f57130a09229c5b86219e1122cc778c1146c288a1de2dc438a725509) (br 96 (k 6 13 0x5649793b15e1dc8a8358892a65942543ea122bc618409651651844254b4bc4544e8c32b67796e2125649d93122a4046190f1152049706b26224c778808730ef25c8a95e9b8778971010ca4543f89d30d17) (k 8 16 0x1dc539010ea26cac8872123d44c44c49f10f262424b88810fe9796a2924e44788709f2bc4c484a1e2122d4a48224f52121fc9895e9796e45c2cc808771a664c238508b52b627c8092e27a19c569012565385a87f146214bf89715e40429c578460fe1e96e25e56c958f522a2b2524a18a758c564568834fca589f95925c2dca592f12e29cd345c2dc5395b0e229e4fd351424542748a89a87322a9f89d9a6569de2e220411535146284ca84e9172d41fc5192a0a116a4c44b9262623f87a8798607e4bc3d84e9354e44284290113e4b8a48a48a26fc0648aab21f44e4428b54bc9aa760ee1a64b87b14e4bc5ba6214e16e5cc59a7220c1dca788710625c5b89794f0872545b9714e49b9172d40934dc8b8971cc4389f94f11712ec997d07b25e4e8b72bcad3d41944ccb989f262204419ea11212e21c448f530a408c8ae24c4b542445c3d44a8ac86d194af26ccf))))
(br 169
(br 119 (k 6 15 0x56c6988513e1fc3b95712e2cc9b8d10b3304424a58972dc10e9591325e13e6b84089f25c34c35c3593e6089796612e44c9795b2dc9b92331448c3f95727e56425c438b709b13e245374c515) (k 8 17 0xab8cf9770d6166438664b890b13e6292e13a47a122561424056f12f24c3f84e89f11e4046990e619370a112e66823ccd13a4ec438f50cd13e6989722618125a4e4605352b2618a788f10228485830c9d2ea95a12062564ad94f09b26e56c9e91e66a1e20230ca58cd1590fe3350f2b610226c66a6634d2f2dc5449c90916a0ea2b44496e2443b8b68d32b63450f1811a62d45b86b4dc4247a8b526e2dc988698471a23044795724d330b518211e4cc3b87f33455c4fd3530cac8988ad93a13a30ccd8cd2b28796e8a95e2660748193f11e4bc9b87d0da2546193109884325eb79372dc0812b28588f2b422c3f88f2dccd01d0f627c43c9f98b29e5c52f2264b412c2e88b10e0e42f89f1334ac3d92a27e4dca692d1941884f89722626643d2f116408969352624dca793313726c22c8992d2dc4fa165a84b8ad0e255c9593113123c08a4a88f262608652bcd7))
(br 155 (br 78 (k 7 17 0x21e14c3490325e3bc6086710e29c6645a9352762864cc9713522a5253108915a2d47789a9972064bcba95516a5253134c454c087d2024c49988a9633021f49c90f0a627c4d48aa62679031de6895e3145543443295526a5689126212e45c449392d4598c518221645cb386d1024d4b744c3443a9350a62ae4c4bea5e10213e85840a7a0fa4548992333cb70ad2d4f5) (br 71 (k 7 14 0xea45c6b86b8971a65381ec3492f0ea4d4d306b09a12c3d8791152442d92e6783e8871132666144a8ad1ae1a650419a2a29ccd2465b8238879312724cc5948b926505152a24bc4546993329c48c9994103a94f34498a024bc6b96e578898911a222a24c9795e29c5b96627a27a245490d70d656c36aca5546885b89f1a229a4b468949594650610d64a8508b312a45c9314912a2dc898b312226d0b04f8914ec244cd454c1) (br 64 (k 7 17 0x7d2825649188788927621caa86120235ca313e44c404438cf34c44c45c959ae3d48a8898f51132566ba1620643c698a34bc1cc259870be3d86b9311a661c7a8b727c4ac328410ee4896a13609e19cd70d71de5181dc4a93e28c498b72d4c110f1ae61c5b88b1a626c6888a8772664fc8789f87722e4988710b2666b88b10f2665b99a568518778b74c44b85b8cf44cb30f514635ca7) (br 57 (k 8 20 0xbc8872b61ec348470ea2b64b88795f2ee1ec4ccad95715f2b68b9414549789a92328222a5049aa620ee4b99e668ef1424044546895512a4d42b634455c951a48a88a8753d49a8da2620944a95125e1ac9a8f212a3d49a83a97b12645cc29352262552f26248c1ec7a8d10ea998b587b2be55ca89410270ee21c3499e0d245c3a95b21e4ba2a21e26c338931ae22c6888742ccd2b41a42bcf527612e3d4cc8871166b89f11513e55c3d88b1264a84492f5249a83d8ad26625c4a87710e35c1a43888b2922544984a8f66792f10f42ccd0930f622c4389f13b1ea4c47789f19e8a90b34cb50971124bc4f93d01d0da254c29421ac5a8348255312ca4b5011312462b2255512b64b52f16a579151152c6284ad8b51ae8b8ef3044548586122e3bc9985a8910b5292345311de679661422064b9130d6256254a496a4bc27c4ba1e2cc25c5999e12e27c4992f3bcc5) (k 8 15 0x13316e27c778358f51123bc4b99e12e6b8a79351221d44a91504ba6a43cac89112a5a89e87516a15e5b93935c8188b0b50f22ca9a85a898a6a4d89134cad09319e3bc5a43a9751853025b43ca2a9d8454cf12698827e5fc9992e58c4299e34c85a2627234c5190b2567a9a207e4c4898911ae16e4a9850971030da224cc9aeb288984b9ae8584d9011bf2829d891454c117927610144c27d3b564b684284294e2441f4cc8b70d26085b8d70d6898b233e52c8a96d524c5))))) (br 78 (br 183 (k 8 15 0x9c8d111e2444f8ad16a1dc99901056a7a544808c52121a63d53b13b18628c3b9332025796e0a60ca3b91506722a4fd3111222a4e4aa94f1ea2aa53cab8d31dc9712329c204398450ce20c4485688325cb50a73143d43e8d32dccf0af276424688ba95513b2ae29c6730c5b89193b29e4248998a2622dc9199e2a22dc1dc48a6248d153bc4fc3388f1150e62d4a792e40c4b45d45aa764f41d45aa9e2464ec8a89733caf0aa8852ea0ec5a88f33c808c118a8982dccf1a27aa2e13e0aab2a2147d15a5b89714d27658d2d08f27a978568710ad2d5310b515a30cb391711e488338972e21c4418890330862243585318623cb74250f) (k 8 16 0x3bca793f2823d415a40c4b9315053519313555c8794910a5544888b8ad26229c4b8b729ea5a5e48c44c9c8a4893424a18aa9ea15e918a598110e9aaca15e2b49f8892da20691aa2276544898a895b1495c4a0a122e220481a46272664a48d889312e104d6a122c6604b493915128202420a12b2a566284ac778af45c5b90f117286554a08a89355a467a762ee29c5ba622aa4c4f545434c9c9091222d45249c85793b55c1ea4097329244cb38ee4c41ea5688916a23c6292e15b12258c98b3650ca733c53c679631264ec30462a120d229e424cb95e4b96743c4c419caf2dd331572aa544a58d11823142c66548a92f30c20c568c14c50f135292246b194f17b2465544d4d69491129d97529e5784d52f2465d51345d01)) (k 7 16 0x1264b44887f25e07f4bca7a0225e6990b21e07f22a2b4c326622a52c998af34cb71ae0d634c978951362248487507f2164bc9989535c4ec998950950ea4f46889b05b2243fa5e45c499152bc5b4bc834a925948589310321224c9522e509821ea504509030fe1dc6090f12a12a4e48b96326225e6b8b709512f1266b8914cca709ca2e8a99a2ca53c898978f52a24c47524645c8191512a12e34c3e85f1ae26cb713e344cf))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 238 (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 76)) :=
(br 64
(br 132
(br 103 (k 7 17 0x714c19132964ec9f95718e5545549794e48c31c5550f2744f8ab94b27643c5353107b2661f4428724b49184b8b586727c658ea1061f44589f05629c1ccb30c24e9220721d48989694b2764c49f15524c9188904187d4c41f427c298935bd2d2464bc43c4c57d2cc9d344478cd) (br 119 (k 5 11 0xb710f54c4fc4398628c5bc988572a63049789b1866886b89d29c1d44b8d716e2242dc4e8b330529) (br 99 (k 6 11 0x5089593f14327e1cc339595943d96a1461462249f2aa35c5b812e5aa924c4aa86092d4fd0f42c30c3a89b13b2620f632d3d2a242c970c20c29f9812743d45a8832aa4ec2795f13a184a7) (k 8 20 0x3049789b15325e598608a9a5a5349892f42c1fc3d90b146224978cd2a613b344b31829989d8b308926c348448a10962744a8732766589592f12a194c310a0f632c3f87518222442ace948978a30ce244658c10911824e84e8d11660be1cc6189d59c970a316630c2886b05a8c1275332a2bb8698a312d25230caeb0e274871124f8608a31264a4448a123c4f4a795113329653c60a5210e584ac95729a968a79b54c4aa85989b12a1961fc4b8950ea5086110a4e8b08d32a212e52c9d93d0ea2544389b4a4890d312a2ca4f44d8c31ea4e84f4a7a528585a89f1124f49988f13a53a5e5b83d95310f26648443d3d11628cc113e182574518612dc54c669132864ac9795711610a2546696e5844789b13e244618878752a613c419570fe1864a89f16e23c4d9828586088b10a244858cd24c4bc5b95729cd7))))
(br 148
(br 122 (k 8 19 0x4bc890f61fc61c9510e54c618b72c62662242b84522e2dcc487b25e538a3051ac6418930c31ae29c978b70d72429e87112311642c538934dc25c3d8390fea793e27e27c8596310b30c5189314e9584a83d112096564a194f4fc538b296d2b24eca985396d32c6189335c35cb725e16e5b4978c345cad1372c632c22453cb326e2dccf22e4ac9d0b506b2968589d08584b13a56a7e29c15a15d6545c1462dc9793a24627ca7126618a892127a5345390b1862dcd72660960ea1aca189d4dc53860d372c65b8b334ca1) (br 152 (k 7 16 0xa18ac8ef1d49b84b84b90622c6588f15a8583989b90f454a687912e1a4930c712e16627e3589d1265a86b95916343c3b8b71de8a9860cb9332764fcaca1e3bc499374549b09f16e25c4583c9b529c4cd9512613a53c8794d2ba16c498731461e41e81e49d1ae24cb530c4d94207327501) (br 107 (k 8 18 0x710ee20c3f8750490e219c9791211231c5b8be8cf1543e92a11620c8a85527c5182287b05252451832ab24aca71152c62243a8950453025b44489531c5b8b52b453c9e9890ba1d4398ac87b13e20c9d99d4541ec9792a18a4549982a94611628c9f12a5b81f8248450d2ac8979b90aa50cb78c707c5653d21a25e56414c7d28c4a96a22a1a44a95a0fa18a5b8ad1461363144f8ad0fa2548922a1484bc9e8355643e89587722a1549f12a2dc0f64544d8735644a87905251a926086187307a2dcb28ad01ec8915a2fa594538418731869f88b266d48d216e4fc39897216256538fa5a84b8448b48d25a98a508b296d09231501) (k 8 16 0xa989f12629c679010c72145087502b13e1cc34d01085284c505b88915a608cf45429cb292f10f19450cb190f2768a83489f1492c68a92f2742b45189d1265a88793d2b62a25a4b893d12627c43c9e9513154f0a72b6b1843c9d89524c5382498a1263144ab523482a95b2ba14e1ac3487906b614951262d234c908733156d10f0be1dc9793b16e1264f80a8a32547d2844f48b92f097614b289693b25e4ac5987329645cb18d33150104916e28c4f87718e2b23289516513e5ccb893b18e5b4779632568a85a8ad12a1f429304c3))))
(br 68 (k 8 21 0x344508c510f25e27c27d1513a4cc43c9e9372664bc47946608a71550c526e42d2f22e2de4cd150692ba5044dcb99672b6ca85543989312e2d4b29414dc7d2b21061cc3187d1162dc4989f3144bd0b62443c4549592f12a5a84992b29e4f4979a928d4904a8b742c8bad22424cc4dc9f93320632d772564bc4bc999810fa124228cb14e4549713d2a2654b492a0fa518958a332a4ccd496927a608ad3c4808b498921659440c2486d0e625cc5284d71011a23c4698a10951425f4b2897a1624c6796a19e4043a95a25e2545b89f1832be858930692b4688cf202ac85090b15a33c8b8a090b19e4052f5a51312110b19634cad2822aa594a893a2825749192f0b707a2745aa7a508d10cb2a61ec298a316e29655c8594f2c64548325622e4ac9d0b71164cc6989f14668a92564f5) (br 164 (br 122 (k 7 14 0x25d7108a256c293335a5744548b8cb106b28cc9654f44cc638979552564b84192b2544914f26e4bc1a4b722e4ac9d09b16624c9599a11620c4b8611661244546793745c42c9b8cf2dc519a20d25545c4959634f445c34afa19a34c3ca9a1a64bc9889789727a8b96628c91) (br 152 (k 6 13 0x248614cc498cf1a20f21a4618d121a4e8679571ae29c4d92b18619e6884d13714e24501182aa85b9011221744a8a713a2d44043a8d719a2d4c72a618227c48a6e16626e6b43f8ef2dc5a8cf34515) (br 97 (k 8 18 0x18a55c4044e93d1221f4b08f129a27e16e55c9f8d72c2b8869a2e60ca6b1e37a2454158c45c9f8d718e37aa88ef35214634c639172ba9e85b9174053b0d70b718e54cbf97712e52d710c50d612e49a761e25a54d0c52de52cef1653064f4ae94b45c6f4304439aeabada2ae35c8082449d2a662a9e18a16a254608c52dc8b88a98e668c19030d716a8b84ea7627e45c214508cd1653d21612e27c5b8d7315210c518218a404691661e44e8608c513a2d4510a716e4342dc81a022b2544c58f12065753d4ec4f4478a71a61a6868f145d2f) (k 8 17 0x13309113a678ac89f20210c278cf18e3c46896e16e31ca714219e404538911a2284690d11a628cc28a72b2244508c71823c825c4f8854848b87b07d14e1eca1a6e4bc6584a91725e5943f8a711529e45c538924acf109f12b1fc4d84b84d9531065ba1608f1e49330432cd48c71152dc26c459171263485912f2762064f8cb10622c2546914e26c2c922629010731e242c42c6298e25c4990107916eb687d284d70cb0ce4bc4cc4dd1523c454ab93f21e3c51710d2c23c49099e0cf22a4ac124c511634c688f112b0920bc3188321a08e8a982234970830c258c63825c8d1161d4608f24d96e097a7e544970b312a5443f9e2344b5093166508478751ae1668a8c728ccd)))) (br 180 (k 8 16 0xa322e8092d2623443149895515a6088b93f2b24c48a8329a62fa1860b422aaa22e4dd151964e8d70973343344b89f2162d4679a22ca21e4549d8712264e8cd3c42d4b294214e34c6391316527e5b4a094235c6691531442c5a85912e2b44989d242344989823484e84b99e13a2cccd89328633c13a98aaa2d5150c722e4bc988d11462764bc898c306a254334b695318e9892d2b4434688c3075254a894d1171368a93a808d70b325e4c49092d0d2274b68c282d0ea5943496d262809422b22545a93130479) (k 8 17 0x10b19e4541fc858a3334628454879862667a8908d31264cc6b87a14e2cc659222ca33ccd3c425a254af97129a859550750930fe25c7896718e518b34543bcb78c71ae6298216e2cc0642489115319e5999a8083a89319e404d10d32762548a8c30c74c4454455913c44889793122a10a24cae91a59433c4a92f22a4c4ad1e221e4c48b8ad244cd10119e594d10cf2a2454334d12d42d45444aa1655456c4d9552a650c78a2a608f21062545688f19629c6182d11a216234498a73c4334d118219e6043c8c1887126234f118229d651311865f4329532766b46688f0b22aa31c6b9e22dc25c4d8ad27624ca98591de45cc145434c968cd0521646098a1a216e1e4cd40469))))))
(br 70
(br 138 (k 8 14 0xd71e4302c4912404988692722824f49b9390e61a49109b1de43c418b30b318645ccb1ea16645c778791ea788b71751396047a89b2246393a2b257c3a8779171863c4b313d2ba30c9884c44ea565b88785698e54c43ca98f14cc7791709b1de91ab21de2745646389d4ed211a42b44d88787354c4ac598d730a5e448a6e2c64ec48d593c47912112a43c1e225cde8faa4887ab212a12c5544aa0220c878b18311211f5491af5644f93612b37aa495d30215e24c4f95d0c4544ab95d1e25e4a09332544fcaf95b564d7224c111707f2dc6b89b05711e5cc54c959516145cc4d985254790d21ae29ca992231ccd) (br 133 (k 7 13 0x5388495f19a53443a5655430c348f5262284ad12b4dc3d466844959292a68872565b8c189d11e424638618b318e4a8698c318eaa8a594918e9a8b194216e31c2549aa6257c54c4b8cd16e3045d4aa98e57d0915a95a1e13a53cc591321a3c44d8cd1131e226c7a90919a2885089d1e23350f2be978ba8988ad3028789719a4345389891331cd7) (br 128 (k 8 16 0x124d298119a0d63c9822cc4f4ad09f10e1cc8b8ad344304579131ae27245c318a70b215e349815bc8f0c111e40c4f8d70fe1cc4b81b54c1425990d2b21a43c8ad16e15a6890a11e32c25c1c87909b1266899a1a60e666a260cd4bcd721a12e4ac9789593d29a618d70690c13444d871334538ad19426c518979172cc3986915a166508d72156508f27e4c4878c31ae32ca989c95a345351491590c61d41886d0fa1e4349311855253712326235d530a30fa2244a98143443c8b8c316668aaa0cb2fe53c8789f25e618579661962dc6b448a725088988999629c4d91234427a1e4bc9863046886893718244aaa2149d) (k 8 17 0x9793712f0d245c878b315e215650618713d4599e2554488599311ea688b19651821961d4609223d54912f1de43c2bc2592f22e58c9a8830d243c659423446091218e10a304438890ef345651ea4bd0914d0ea25ecd9231262ca4ac6b93758c989170319862dc4eccd52431c9d9654243343353713a42491045cf52125745b8cb284ac89515a4494e19621225cc115a30a224c396514226c2ca6088f0d2569ae13b08f1d4c121a2446995e3444c4488cb16e26a4bc3c909112214b28972bc7a93a19a4dc7893f19635c3d4ad0b31961ae3345696e1686329d33))))
(br 46
(br 98 (k 7 15 0x27245cb789b1260d21ec4db2a25212a09e4849f8d327cc71de8486389f24226c9ba2622e1ec9c93325e24c9099a27234cda8970d710a25d2921a2126394e21a28cc306d0925242c86918e1264ec9b22627609e22c4990f29625d2918e848cd10924208220c518a1041062ca8931d4b51150821eca485902498e48c978b19694a5090c744c950950de3bc598931f4c103091320634825ca798e8484b92925e4cc8a9812121944d9461f489) (br 96 (k 8 18 0x3c9ae33414626c5992a334488fe212244998488751464a4a793321257913224508a793126e3347882442d86925cb18cb116284d71120ea28cc71668589793119a0e657c979171361bc3b995252434c296528459a021421ac858b513612a1fc35d812da53caf08915e898808858a120228d2926e4342843f93644c57a6229e44c5a8a12023481e4750751942889b8750f23bc7321a488b28878c742d0927c454168a482d5345e4a48b32022845aa2e11526c8488320245c6ba522ca0e48492912a1dc2444a92927e5189b0592120743e8d11361a43c95e2268b8e627a55c50d1725e16a4d93314927a5e49497109728cb68a135c898cd3c45d4aa8972ca869262a643c859151e231c454788f20aa1a43c8650790d285ad2424c3) (br 68 (k 6 15 0x53c2b9231a621c3483483f212538a320210643c808639172920f43c86d1d4b2913212658931a21ea13e194cf1264a891) (k 8 18 0xd70a724226c43c2b8732662cc2cc4986515e65a922464c4a492128635ca78b303492a484731a69ca6e2a24f49087526a0e4254aa96527a349390af1661d44389f15332c858c312b2e21969a9611632564d425465ae26b53d1a42e26b4b1955312534f51869c9227884551714e23c3d8538871265cc7899e22a2168792f10a618d706789a84912e0e4731ec978692161aea989a90b0e21a4f12d4848c715e6684289f1161d44fc9c9311ea4248f25e1a69b820c848d731c598ef25e94933027c87a1263827c66a1e4bc6b0f51ae1ec4392f29c21443878a1e5848688f12e28ca792f1ae618b342c27c9d8f12524244a88722e14e45cc31292cc7792609f1465b4c710a1d46689489f2cd01284334498f52164cc4c44e43c9ea0e68989333c4ec668f51162664990b54c1240e44995311e4f4692121de21e10c3088b1269b96a28c9521a1de30c598af284d1))))
(br 52
(br 96
(br 98 (k 7 19 0x12b2aa654188818b8883122bc9131d44e8419370949332a653c14c99ade4dc731166b92f1de43ca58a4a065084e89f0d72847b0832464cc25a4cd0f1163bc4cc458314a45249492d31d0908b1421843f90d13e6b9132dc1ec8190f0d62d48689d22e498cd) (br 170 (k 6 14 0x7886893618e4dcd709d13b2c62dc4f8491222747516d5954913b2621243e8ad1e2ac89b8b728230c5692313abc93d0912921b4248790fa43432a434898752749695d2dd01) (br 138 (k 8 16 0x3993712612e654989371263c47d11716e27c498ea20208f4ec18c9989f937082164971266b8831d4ad0818631332525b9362b44f899937282594ae8ae92b27ac484d8b70ea25c4989f2bea4aee29260ca091713f13e45c4fc9994950d2918e4f55913727a26e48c8b92b12e5794108335c1f45a90124c0363293e2b53b2241d44484495a24c4f8b50bc975524a08ad2629b92216e32c4788093722e4ac9d84ec949314acb526c568911124e8a98792922dccd) (br 90 (k 8 21 0x9e43c958958c710634c8794215e4b9090978ac93d43ca19ae424434849423d8ad07d2f65f49d8752f24c422909242434ca92d15a16e2126b4ba93b5253d04525e4fc9b8ad2269993a2444f8318830731966b8d31162121fcc72be12e2b43f8898ad0754dcc721e2749f0970fa20cab83110d35c639862924b49e98508a3442924ac7d0f21fc448830ea9791326e26622c4f9ae5ba1625655c9b8988c315e13a1884543c2bcc089d1225dc9d91345c93) (k 8 18 0x16e4bc4bcb989727e4ccd713e3345240e86d2ba1dcb992b2264dc5249b9221f53112f2ee574ca96d2c6334898d12e24c53d25a25e15e25c688cb54c2843e91723c7892622627c6ba162743c460c9487d32a4b4971de57423c4b83690f4a49695a2dc2dc3689f0f12924992d0fe206575010a4a021fc23c3f87d2924992d53caf13a0ee24c9f8ef1ae224398af18e26660ccaa7a56424c4e8b70931120c44fd7936aae8452e29492325a848cc99a25258c0783f9364243593316f18e15c3f93327c4b85bc3f8f135c4b96e1ae4a4ad19a30c3c8958ad13e4249d19565)))))
(br 104
(k 8 17 0x1864049690b1de0ca43c12c8a90f1c43a8c096f13e10e27d1532c668930792a64ec448850cf2468a84489f10a3289e8613348596e04227c9f83b1263d41944b8871263d47791211224d3310f19a44c4489512685838889ac65541ccb19131d44cd0f33cb50b4a2621e404594a09595a43c898a2a0e440448c99a2a2ca56c4a9152023989a9652020c4651d422a5a9592064f49985724caf1a612a4f4859010c212e1dc4392b1964999a568778b721e22c6589719a2bca14dc5943089b1861d49a8405692628a89793322a27c7792642c0ea568931170ea4dc4383a8c3454454932bc4f90b25430c499422246791e22650c9d92d26256c4190b1364cc508c322e4050d)
(br 120 (br 102 (k 5 12 0xee4cc3e895126184b28a10a142c6549a9b534232c508c71865389e9592ca29c958930f2578b7) (br 80 (k 7 17 0xd495e2562542c8752724e8d297109d594ae86382bc438b72ba5a9ae29c4a8c3615631432fa4e4b499525a5744a8934ecb683f89713a18e538d727e2ca5a9ea2ba24c1966392f16e53823c48887272618a71ea4ea7a18e2dc4ad4f14e5b4978f522685933) (k 8 18 0x2dc2dc258d72bc4ac459333d42bc879390fa32c42c8716e4b89089e9572563d93310e2dc1ec8193316ebb8419572564bc9f92326621cf529c0ce22d0f1de4bc539572ea2bc19c9d88792b2765788b1ea4fc1ed1514e6390b26c2ca20c8b9ea4ac4d92618e4cd130af2761d44b84f89d9235649a92912a8a88990f42c27e4cc7a8af4848683b8af1ea1f49f12932a21e9e92a6789488195e3d48988792a658e221e24c53c9e89e95e3d458ca4b121c4cc89d94f1ea9c95913b2b23d4a486b95908922a29c65865524750245249533c9110b15e4e4389652521f4c31290711f41dc9b90332c214498cb13d1544893913927a4a44e4a192ea799e11212653caf0af1de45c489860e25cc4b8750c312233d0f2266596a19e2aa4d4f511327c8789b1552662ca9c89f32a44c790ea5b88188b8b71a630cf529c9d))) (br 72 (k 8 22 0x44c9d91507727645d0f10126625c4a8a7284868d717712653c5784391514e3d49d2a64349990b0d712e24d0f2d42024544393314e24c9d2b442c438a722e3bcd307710a1cc4589313e29c1cccb0f610a4c43da9222a0549e92a2266ac9d89b0b64542188716a18c9990f1a61cc3295a29229c4489c8550ca224ca9132541364a8590ca12a26c5bc3d903224552bc694aa9151ea2263d4169121e4ad2744799e0cf24c1dc9710f126a990d16d202454ca93d26a0ce34c9c8870f61e49a91e54cad3344549e90f1421fc2b48799a34c858b093522e4e41683c8af1de43c5f453a622929da2a25655c8a96f246584d38918cb29c4acb08ad43c4eccaa5e8090b2744f49d823d1525a8792f20235d530d32962849795919a35c85a1a618678871962743d8310e609b15f03621ca4aa6554730cf274ca92a30a5d4b092d2b242c8ba1a1de1de45c8519610e27c678339a69b90910911621c9d29cc5) (br 68 (k 8 16 0x574b490f27216a32d3314e2c645d3d10f27211721e5a93a0e66a49c82d93a63a9e11e274858d326c2bc4b88f13f10b27cc71752c65b9ae2de2dc8b89309313acaa2627e27c3090b14e10644c8589495d242698d72dc5a9333d422635cb73142a66b92b2ea16e3bc6784988a9e8a795355434cc188712e2dc678930cf13d4a449a42c28a993b0a74ac499392664bd49097266554951792925d431c6b9ea1f431c6597527a1cc3d96a5089788521e5542dc6594e10a554af12b2425a89527426c3d87525e284458931de33c28222c4cc3f88b524aa89527420c6786322648cc72dcc5424252a788198e26c698d4897ad28983987b1232ba4bc9499e2064cc919962721548a8752b25a43688512a2522149e82d0ea67a7627a6d43a89d0aa2824f44e92a4d5132b42265d49a8ea1f4ca94225e4a49a86135d01) (br 98 (k 6 11 0x4f8c70c319a27a5c59525477877a1a1294f44e86689d1ec9594e0fe4ec8989b0f62545a90d06d09e5249d94b26e45c8987f31cb7) (br 128 (k 7 14 0x538ad1951790da4b4dea525d4a48f212429c36a7215e2262bcad16e1f43509b26243c4c4ad096ad24e421c9b93f44c6d49f9350fe4e5312bc5382993f1652b49e89fa266585b85726e31c5393535c4ecd31d466853c4793d0ee618d714e1ec2749883a9331846b8972dc0545387b33495) (k 8 18 0x6194904a2fa908478cb2c69c8cd8ea09e31c9c89714934a434be85788718e43d6330c54c978c34ec2dcbea625a9090c706d4246986a41b96f0c74ac3a8ad53cca9092d5650330772565784b92b16eca8b52544dc978731a618654ca79170fe1f4b7161256254b296a7a89b91711e11e618d727e31c6594e1a629c5a88499635c931232ca2bc9c8f50ea18627ccb0752522d47b16e09b1ea1ac8f0fe0ae4ac5687f21c4245a85ba1e26a5699616a654b287b12a42425c9793f0e631c578a70b25bd2b02d4e44e4ad30c9d0ad11e27c538cd1ae49a7a15e2124ec5393f2262b40845a87d136698f5274498cd4cc3344ac9b9092ae30c878cb31c31c288cb0f630c4f93335c34c668b50f6538a794b1360b21444386b30c4a4144c34bc4ac87a6e35cb71351ea1ac669210350ea35c7a8b51a92da0ea7a8c2485292b50b))))))))
(br 40
(br 68
(br 98 (k 5 10 0x28c3d93725e45c488ef19e24c5f44e84394131c44c31d09284b7) (br 86 (k 7 15 0x9e89ea9e35c898a989eaf2554c4915151126454d7226c08958d726e604a89412162164bc5b9154a49c9333d431c898d70c70b24d4bc90b2667a94225227632c679296046049c89d05a89a022fa21c4782d0ea1cc8aab210e504a990b1a63bc1bc4a93510a21c16c378952744999e23c91) (k 8 17 0x4e44899e31c43c848c725e34c6b04393721e6789c90f1ac379091150870ce2a99f13710e1bc9d2124a953344ae8848c183d0f64849c8250922448489d32c689423bc25e53c9f10e26c8784d89aa2680887a123bc19e7a8a31de688d71010ea2746243e94b37a4e53513521645c31c9d1ae7a9425b89310f0aa12c488d31094a48a88a8952066b83f83fa163d48b91510f2124a89d31c26e52c63863a1e34d5313329e28c3e9592122552f0c71131ea5087a8d725451a161ae3d4689594544dc958c721e4e96e29a1a64fc6b1de11435c7a9490fa5e42dc7790f344ac8914543d46990f3022b23d46589f9630e66baa6948898d712228d0b21c4bc3d90f2722c64ec4392f26e4cc918950e6489131a24242443d448ae63bc9d33c3bc4a44a90f212678cb24cb5)))
(br 148 (k 8 19 0xc727e4bc31c9f92f26e18469a624d4a785b8851161245a87f2122cca792f3d431c9f8d333a60cc30750e631c6188b35c21e2b4b50921cc16a30c4393f34c4c4b08a8ada4e4c73d42bc9ca6a4e842898b921ae1f4612da4e5010f51a62cc5a92614d0926b93b075092a8852c9f96113e4bc69a7a0b2a8a1210e4ec6b8978ef1632749692130c69ada6280c82d0ea0e414849a2a21635c8a89e84529a7a87d2d433c619172f22724d49e94d2f21c93a12a1863e8659ea1ea13a3d42d30a568f2788a793b15d0fa604808c23c442c4989d83952c788d76544bc879491421f4a783986135c45c93302274b50d70ea2b45b82913a1865757916d2e61d49589b2f62dc4f82987712a1d43e96a275494541f41484a883126092254a135cc508b0750c24a9851262741d45a87d0c21cca5863893574a1424c1) (br 132 (k 7 15 0x2bc988578d123c304ab8d327e32c59835c951a628c8f42c3bc4f88729a42c9089790b2e2484304ef0a12dd951532721849510a1465bc488c116f12a878478b316e85aaa1862dcf52744cc878ef0e22663bcc10ef2cc0a364cb78c10e20ae509de0fe0fe609550ce27cb7274c50b31061f44d8870872bc43c5a8871392bc9111e2dccf0a316e16e6283a8d713a43cc10f233cc7) (br 156 (k 8 17 0x6792b13634c34c3d89f0ca254578cb2623d4b313d13d1468a9861362548a8d72a630c658650cf26a3d41c93a434b510f1de35c678b52ba1949a89aafa5685a8951ae54c618a321a668668f512622a27cac8b32aa8084a88b1261ea5a99e1263bc4046510112639aa62fa5549a83a8808f20a4248a32546791e2aa27a5a8c31171661fc9b8cf29e44c9a8b227630c6bcbda2a2cc9b9135b42d49790f19e26621c54d154dd3106b37e6b4439533264d45a8b33d49d0b313645c5ba1a6882745ba663341645993d1221ea2dc5793a0cd1ea388612d4cf3c44dc5a94d0b726a3d5330b51ea498638598612145682d26a2dc3a931404a1) (br 60 (br 164 (k 7 13 0xc311505a5356d1ea19315e3c48b8ef2cc438c324433c4d8ef12f29a5d4988f530c3d430ca9b26598478a31363d430c8b8f5274953446386586184d8ef13e988871ea4e90d099af61dc3e855179564454ac90b13e4d8f53446396a22a3c4aa899b7a5b4665ad21a26e5a8518931224042d29a31a5b48a8c712b0aa248f11d4c1) (k 8 18 0x6789b1a6296598c30cb0cf2748696a16a6544c4a98f54d4ad09313654c6190d3344d48988a8955b48689d13711519e8789989f2744188189b11e4a85b8cf081a2a4ccae89ba6a54c9795e568569869886189516a54cf5073126434cd344638274aa8858ea4b4ad08a5342b4a699a7885a8450ea2b4b682cc4a9730e63a9221ae2b42d13f2665751514d22e5748689115a454cd30454c7893719a11e3c46096e18227c618f52623343f98e35c27c2b4428b52dc7a8d70d11e235c934cc23c6390d1e211e434638cd1ea5447885a6781d4ae9226641684899a4c4688ad10a8082b4999432625848f02d1824ccf145559)) (k 8 16 0xf10cf2aa16867afa334a68a68b32a6628898f119a30c638898f1186208ba8ca27c1261ac77a6e54c91061a2a27caa95a608428950ea334710651826882fa4d4af2623d4cf18643432c7a89b1311a63d4b31032bc9d06b95f27ca68cf0cf2ccc50b70852bc618398af1a623c21c858b31865349a95522a4ea6216e23c418cf3d4d11171de35c3987515e454254228b3136274168c31f42dc3e94d27a18c3783e87516e484d715e24261ab2608909350fa2662d49d8808af16e40d354c4a108a9862ce24c318c32cc2748792b16654c9b98a0ea10c4ac5b8fa314254618b315e45491115274c109d12a2cc5793510a1ae5f42082d5b43a84883d4c4a116549))))))
(br 96
(br 102 (k 6 16 0x11e0ae23c3d87f0f25990919624c398d71151265783d90b32a4546292b0e623ca30933c41ae2550b22e22a4c47912656891) (br 72 (k 7 13 0x12e2cc35c5783692122a3c84a86d2921941d849225370a10d622c8590f0924247791e04b8f20c43b8ef24620228c891211de224248b31cd370579151e4454908a12248491e3d83190b22e4ec9887f16a27c8492611e3bc43c3390b2661cd0922645c9d) (br 132 (k 7 13 0x16512b21e4845aa7a2522d425c5a93335c4f8419751162244a8cb1cc35c8798e8581461ecd721e2dc3ea520390923984f0f655c5b90f31cc515513e43ca584fcab82c95e27e519ae3992616e58c9694d12d29a5a93f2523bc3989f2aa31c9d) (br 137 (k 6 10 0x858b32f20a63bd4f2e61945685b8af1555746884f8b71512422545a9552bd591211423447d22415e4bc6b975254254b9aaa2624fc978b742c4dc5b8f14cc79) (br 87 (k 7 17 0x4bc688772664b45b8aa96f0a135c988a48950a115a5253127c25cb74dc1fc5b87b13f12a4dca492b1ae4498e0894cc1ecab93754c8b89f95125a11255c3da66479263c424c2b227d492242dc368930e625c4f8ad3325b45085084716e3e9ae0fa1e25b93b14225c4987f2d49885b8412da15c3e9831124aa5208f31c788952521f45a9491291291f44fc4f93d56410c5189315921e4fa764489492113e3c49b82c8f126e568d11e515) (k 8 17 0x9692f2624543e89493d2564bc891312564dc94847a1605a15447912568979492ba1843c9150fa4c44a41c92125cb50a310614c1e49b8a312a4a4858b54c4448410fa5086290b2ca3c454c1b8970fe4fc8787b32c454958d08590f2224959371e29787b28c54c2c8671290aa224f111e569262164cca99690795244543ba5227e4bc9989327a4ac628ad2aa18e314b51542d44188a8ef0723992d0be06440c638232a64dcba8192ca4046285f1655907718a2489989315a09eac92b1424493e11619c4c42796516a2247891543c3148a89511515c9b8f128cb7))))))
(br 72 (k 8 17 0xce1943c87b0fa0dc848a112e5784b8f1216424b51091122845790112628c5389f35c43c9695d1124545a89729621e59a2e1131ea4e90b21210a4cc9c95313a44c859092d4d306529e4c432c3986b935216c387b2241eca78f22629c83b89794353c9189f09713e32c3e84f43595e25c892b26b9e242429c159392260e43c9092421ea0ee19c1ca724243c8a72cc1e41bc5a8a74e41041c8aa424af274cf09c8a72a60c48689226c8583d8cb1e429c4b8958f225e9c86789312e29d612a62728696628ccd0818970e66b88695314e668898ef19a25c5a86694e21a54c668a114629c394e424c6588b136448878570f634c4b8cb424c5) (br 104 (k 8 21 0x42c7783089b11642c4f89306511615c790ac89b4ec2a90b22644a6e2724c44e498ab611240c3ea260fa998cd13642d0d0670ee12c398850f626c2a87d2926249887913126e5243c880a1e2928b9963bc25e3bcaf0aa26c50c3f89b4e41f41c8c219627c678ef1e4b510f13e29e434a992f2ee4e44f83989b0fa9ba6227a4044f90f22e1f4258731364b9664e82c87925e2cc4989f1de2245b88490f0e6226424b513a8594226654c438491962844484f8712621cc97897871274cf115112284a98679011944788a90b0c26696e4a8aa9950b713733c54c5a9394cd31095202ac8698b52162764e9362024d455c9093126a4e9532168985b94327e45c54c979372f25b44a95d4048599a13a27c5085526223c3084786784313e42c8710b334790e4286988ca9352ca2628a88f2a64cc7909712659499ab219e56cac96926a4c5130c388f2e254c9711642ccd164ad) (br 68 (k 8 18 0x4b88b92f26c499130c742c33c9789727653c498a313644c7d10b16e4bc698ef19e2a64ec29d2b2720c49992f525090d714e14e45c9795e2025a57510b2261aeb196a18e1b44bd492ea48431c594978a7524b51268488b8d301248486869897226434848a32dc7d1291ae45c2dc858a722e639333d4a113d2d24a42bc80a6a09f35234cbc93f2524bc9ca4232c998a996516e18e4a50b1264cca119e7a89c93d252455592b4454be9692725646792a14f31ca58852a61262dc678ef25e062a48a32d42dc5a50d13e18e2dd09284c5) (k 8 17 0xb75b44e4438b30824f45a90b44c2bc77a1233a13acd9371667a87d0ad10e1f4858404af2768793f13e29c274898550fa4ed1732c0ae5789f15a24c518278852164245388f2dcd710922654c9884f07232c428b193f32a26c9886b98f1e48995a2265b856856a522dc2123d4b72de44d0b0664e82dc25613d311a65b49f27258cb295e15a4e4b6a260aa13cd74045398e14e34c0e66bb2a1ae09e5245b89514e638a490f1de31c208e624d0931431c9190b2564cc4b4998a321e42c21c4d8d72dc1ea4a4bc90f42cc71952ca4e4cd2b429c6593a13a4a425c878872720952ba948ac9132422544da164e4c719a568658550fa4e46696a3884e9630ae5dca79132162722bcae99b1ae26e2dc5393922e639431267a87d284f1))))))))))
theorem closedC3 : ClosedState 238 rootC3 :=
  (br 76 closedC3_1 closedC3_2)
def rootC4 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 103), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 109))
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 238 (Nat.lor rootC4.1 (Nat.shiftLeft 1 76), rootC4.2) :=
(br 102
(br 134 (k 8 15 0x2ae0fca7862a720e217c9786929e1044bc639354e4858ea2660ee25c4591e254d710b186262a187325e25e564a1991246c29060ce31c2d86b0b220c60c63941236a784592f1064d8b29352825442789b23619cd72725b89d92f2662dc49897a720f624c1c8c51025449889984151c5249a93120c31c97a72a78428c72624d49b2e422c4a88992f1161cc998ee2621b24c4a8a6624c9b09531a26c428b50ea544a0a725783787912e4e430c6296326a46ca8b0a18a31ca38b71062c624c2e8c51062dcd726ca7) (br 129 (k 8 14 0x4882d8d30e635c7712a25e24c619e20e6204458b292f1d4298c516535c4aa360f666c8d87310e43c6198e2761e28788316326246c6288235c4888d93118a2621cc61957236638ee538a193f26253c53cb49e224cb793b26618e4cd0f2bc4ccbc96324622a988a788712a2464c4b2b3628e34c498c32be44c9894f246c0a3618d27a5f5312a226a8d88db6a66cb392331cad09883922a4bc35c578c71054f1b52662449782293324609497aa226a988692b4b9) (br 99 (k 8 16 0x4387129a29c5a8178a712aa38918919672e246d5127213d08759c1cd1747c8d92a05a4e4bc9650fe45cb8a2a4c45449ea6a5685684d4ad0be4397306715a5389743c2bc3f9670812e28a83093511727e238512543c8568a726a22a4dc8d93f2ce4d44fca49350cd410b8a462dcbb91315c858ea09e2e4578a722a216a191b0a710a61a1e4d8bc9491722b49d93d2ee53c9b89c97d29e4dd150a691529e2187728e29ea49394c41d4594a888653c61a363d88f95f27e4f43b8af13626e66c7b2820ab96a2e5230ee26d4722c55c8989e88127eb382ba922866448991f14e2c69e89c88a9511025c49fa8eb3a46172455351570d208c8a89d96324651d4f11513b28e8f9131dc53c2796d22a47c989352b40ac8a93515a1dc4d94e618919351352dca48a750426a505311ec83) (k 8 20 0x22c9b84d8932268d82b8b725e42c4196a12612643c3387b46cad06b8b708b0e624d1b1e2a090f27209b8f126c512729795e2d62b48996328e6182992f09b25e578b50579132b46c8b514e2b8c516e2925046cc2f89b0e62bca7a6e35c9a96346c29cb989b26e34c3a91f1261ae26cb716a7881143a85b46c4b88a81e8612445687b1265a8b723c4e48a9752c64fc3586916a1ec48c5718a2dc1cc24c619232bca78ad0932d45ba360fe1ec5b91e2b24e46c8b53c4951471e225c8d83f8f50f624c8d91f23c6b8478932365686b8d322666c9184da821a644c0789b2369796e4082b8670d23c44a8912ee0f66b8b288127235c4796e26c254428750d64ec9e8930f116e1ec2b9574e4af22c454b29472464e453c6b95b14c5dcac82522a7a89b1991ae4dc568a493523e48c5710f2c64ec8a88a8011229a8f64bc812e517))))
(br 137
(br 90 (br 134 (k 7 16 0x58caa8cc89f2aa30c3da72534a886382d08217ca888f1262bc4b45b8af64d2318309e48c9f830b5224caa9692864ec6649bab229e38aaa89f4b41c5315594e46909f0ce3bc6389311e2c65544f87b53c31c3d9125c89c8b70b329a3288d8f61864bc30d3f5cd31) (br 74 (k 6 13 0x9c88523e4b4195810c223e859372364bc4dcb998315a18e4fc2793b16e46d3d11b3aa308a39371ed3109f0e64dc3d8498af18e3bd1b1a42bcf5) (k 8 17 0x1cc9694d27a5e4338b4a364dc4f9950891552ee53cc794710445c59a6e4cd8111e1510ef27e30c2090619cc70ad2cc4fa1218e1ec1749f1660a62247791b2661045986553448c8d8c7544b913722e7a84887f0711224e88f26e13a4c4b78c312223cd311b1372143083285b0ce2454b2cc24c51c4393125e6989712f0ea2446ba367783989f0ba2b2c98b4a9659c1cc5c92306110a618753bcc70f62ca262b486392f5644bd551312e5031912062e4c08aca5a52cb4a2e40813c3298e35c5cc6b98642c35d370d302985d0ca6190b31c6b8569170ce5443285d27c20c9c966296224dc86e42d0cac09911656642e9025c8979170ef1665442ce45cb353c568812e41fc6b92f4dc1cc2cc5ca0625c77a364889b93f2be56c25caf981664aa8499811b112650d795a45e4b94c535))) (br 91 (k 7 15 0x1d90b29e50442c951720c26443a83a8f24041d4852164d89714722e184918852724d4314848970fe2148ba8226c8310d29e4bc4289993922e4995e0ea214869472661dca58b30a61fc8b8af18e4e8a388323e2bcb38850872cc9785987d0ee60ccd8af1370faa092f45cd3) (br 92 (k 8 18 0x2b45989b13916626caf1120ce5e4d302511212e4f88328e35c1b4c712419c418570b62cc2bc869b934410e568da0da448398820ce344592741ac6186d18e2cc6986389309d344a78b209d21a31d5126207b1a62256521a24d3951c4d82749787b28e58c989a2418911ae4282c9791ae134614d48811a612e1eca38d75e46d1221262444eca589728e59c104915c46a4418931732c642c73544296a39632e2bc89da624e8a68710da2046b8534491aee291207310225d510d74242bc399030021e8a69512b22bc6989220625c3bc7b1ae1f4228491023262b4a58368d32be5d4d294b5c53507a1359d07312e5c458c8314b29a56481a8e35d79594344449790da204be92d2622446b90a328408778ca21c4488316626c4e44284192e2cc4d97709b0ce4f90b31c24424486a7e1bc858499471220fe1ec9f18eb9889274c50911a22cc58cb889993e5544fc9a8c993b29e4f9554e45993a34cf5) (br 86 (k 8 16 0x31cac836afa18e53c9b9591590c26054159c0c234c9789713a7790119310252c2c9854fc81aa218e25c164b88c72bc4d88108b95e26c4085a1a61a21849b06c8972465a49ca7e224af1a41646c88b93f27a25c47cc734440ab235c750931061ec5984b0e62cebe834b6a0792cc4994113640c811aeaa83d8d128213c53c19b325a453c808732444f8a595b13e27e9d90312e9885988111231c3286b901112344389b212618e4d8d712e308e781d2769888a12e3aa6a2d60fc0fc3c93630c438338791a44049ea620f21a49889a90606521c8d9310c226c3684d8f2599b20d24c44cc9c89f25e9b86b8c71868d95e4a8664c0897504aa88b92f12a4cd370d35bcf5) (br 87 (k 7 14 0x504ac94d404b19352624e424c9993f09526a4e5314dc2149a88083f2ccb18731362729898e26e5045b57946c6048f92f22e46c19c638750f625e1dc4a8e645d6f13f2a24b8b791b0fa4fc4b831d0d27e25c9a8eaaa8b287727e31ca09710c71864a98526a9c89e87b0ee46cd71226c8428b318e4f4388f50851ea1dc3892e2246c93107d0ee4f49a8f509727a34c7aaaa1ec750c32620f64ccbf96334e1dcd11672625988927c4f43b8f52449d) (k 8 16 0x12f2724d4a7840875085244b187307323e0764890e8d93313327e9b96722e15505b46c2790b2ea488851ea1cc2049f0911023bc618f538e66d670413028b9372746044287304e13c9793918a27e1d4488871de4bc9b8c546c26e45d3d2747a9a626a1946ac2c8d15044f49f8d15dc29eb59932fe4fc6889a92d26e4249193f5940ea3383f16d07e4c49515c478e60c55648b8d1098a7e8093602b27e40c8512a4043298611f2a25c49188f9314fd0142cc7))))))
(br 74
(br 122 (k 6 12 0x9c8b6a52604b797d22a344428491e21ae1dc3291510619c478f10871165dc55c578873c41c9492cc9b84587315e15e5349f1ae25e878ad45cb5) (br 62 (k 6 18 0x286454619330bb92f0ea35c378e63c49c89304f27e61a1a18627c4048d8ee8b95e3bc8183a84110a1e4b98b389f10e4d8832cc56427c3984f0ee6c92f20224c1d49786746c5b88111e688c5) (br 152 (k 8 17 0x27c3a9591264e49786186746c4dcbe8652524549a95a4340ae53c5dd5706521a46c8710321a6196619c3f88a9011ae0ae9b89f2b25bc9792902185d2b24f5154fc9c83f8c30ea24c9ca1a578399350ca26a498999352cc8195a6c823c4194f1e43088518110a4e49b0ce0e64b44f8790ce538b793f272454af09183927c3b87f14330648c9b1162dca59a20310fe0953d2b4c70ef0fe4d458cc092d4049f89f90f2e62b46122a15a1fc3091508187917d6f23c1e44f49a9154fd2913f13e4b50d10f27e2b51b08527266cc087908312f106478b71845689aa7a302949ae2924fc8a85690f22a9485687f46c8683291514f15a2196625e30c931812064548b2bcb5) (br 32 (k 8 16 0x688830792b41e45390d26a11643cb325e6c93308b1662aa534c08492729b85110a2ea5551b21a22a4344f51b20608550cb791530640d01155181266ac96722a40cad5dc5549c9672b24cc2888d90a40d2f0c72524349f96f16f2724fc94a5e26e405411412522025bc9c9413659f0b322a4d426cc725256a765789d83b2b2194b683f0d21e46884910a0e61e45452d08525a1cd810d20d28691b2d409e2142485921c5380393f1fc47c7716346c1e52921a5789491b0794041943990f21a4184344b11b43caf08529cd930c46c4098126e116434219031265789a94113922c4e4a09291164d49f92630c81885364d7) (k 8 15 0x308792b458c3093f0f229c449b23c44042293f0e20f21b4428490d66883793f0f2568879372022d4818d115a4a4930750750d6175772524345a9390b24582486d0f21dc9f90113e0f21cc2488513e6882b8510861c42295a1032b4930590ea5dc8b53caf08d93d1365787b1262524bc13c97a2e4e4a089f364d70470ae1842287914e1244283088711729258d2927e3148687109346cb504711b21a4049b3641e4ac87109343c1cc3b90d06521a3593e25246c8a86d0f2568592bcc3)))))
(br 151
(br 104 (k 8 16 0x564aa93b0c32aaa084298526630d3926a2729884e4ad13928643c974dc40c4293904f09f1ac4b9125c89e97921e0ba0ed4f1128d88589987b27c4b8930854c44e53b0830b64e43687b12618625c4f8fe3321ec9c88343c214aaa06438878328e22141e43683b17217c3287124c3b8879031ec4495e10a4cca58572064ec2387a8ee46c9b84f9391863d4792cc4d42e49c8c34c49d95a4e88691b0ca4d44d43a93626e43459886aea59443c988ca46c9a95e1664dc8d89b2b4d9) (br 129 (k 7 14 0x21a3c44f45695e0da27c4b46515a5c86283b2e63c424c788b31651f4244788f2174af02492e2bc69cbe9752922442f27891b51c6515528e5a8850b52362bc54491174b953c25c598868b33646284890f272554448969952ea434aa9e214f2aa174599654b49c96a5c82145a8b32e46195eac88695510a46c1e4b793d21e51c4b96a2b40ca30c428b89552d51b0a75bc5544b95a4884e96f21a524ac95e0ca2b49a94f2e531) (br 119 (k 7 17 0x478750872ce4f5092621222b43389d29e424988d70ad1ae5cc3d8e61e24184497321229c3a9311ae14e2b4834fca592e26c6c847c544912aa26c569351572b24d5992625c89c85c8b517518aa38ad424634b391735a52ca489f4ec98a6e06530c448b313628e26c329722b498a520ea27cf134c174788c289714e2e45696518a2150909716e2e4d2a6235d1b) (br 134 (k 7 15 0x48ca184e9231721dc564a79a52622b24c5392cc6baae5783287509b2ce5243986b1865053b26235c30a618b92864c44c44993b5cc9705ca625047f4fc4c45a8b327e504aa9471722e62e4368d915e6ba3616a27c4e45c8852fe3145b8b553ca389a8b91062dc628b535d33) (br 89 (k 8 18 0x2e6314aa95143c43d2926e10e4c4a7a362364c4d49290871592147ab262524dd4b13126e9c9a604716e314989552e49485a8c516e998d327a4dc4f461a362ca30cba9551ea3c93a23640467c5c91b1552b2d29012142e44e8f507630d392bc42424cf515b4c430c7a87a90e5dc4289e88516a43d3926213e214409492763649898518a5387a93914e2b4d34a42742b8b508e1a6438488b50a626c4985b13a20c8515e1a626c43a724c44a49c9550d35cc4da965c8d294b1226145684e8b98ad136a5a628da7e1b21725784d93b27a6991b14f26e4ec7a8f28b8b987d1722d4858d31362b4808699ea53c52c998a5a9e1846190f26e46d930d34e535) (k 8 18 0x1364cc08c3b82f1ae28e1dc6b9c73164196a15a25c57889136314d314e3641f4aa88516a25c6289494e16a4ec2b45787d08a2d53134c1c43c96712e28621c8492d2765a85398a1f4832742d49991e03d524969392622442e87a9432621cc538871224e89b15e5c85c8b504896a26c6ca7a788438c31ae4dc698569331432e49b9ea27e2fa4054b4c5350411222745bcad93d2527a8d70d91361ac2e86518a538228d32b22443d4b51ae5684d8d72dc46c2b4cc9a62527a8712e44f4b397b17b2964b87f29e1225645a94b0f113ad987f2f63644b87b136b988793714b2746ca8607f2b47894f0f626caf06910a314bc8791e213a3c53b34c9f15b1222b45b8d709714e3645689695727253c9d95e46cc30d72363644e8a716e26d731dd17))))))
(br 158
(br 46 (k 8 21 0x1e222e7a8410f515e35c349b52521889102093910e4a46b90623c8097116656448b0a2861cc178c59661fc478911e222e7a9371ae4c446c46c9fa62594c0a1222e35d2920435c418b30af0d26391b0f509e94a921061c47889490b4c420a6a1150da2149a90931c4fca791f2e24ec1696d25a4d44b49a9e220243d1b0572024a5312cc19435c988914d4af3644d81cc9b91b2664a5092e230c31c4d97110e2044b8d7186538619666288a95536a0b48d88f26a4ec4593726222a4d43a9372622aa8d95e3d4d1) (br 53 (k 7 14 0x8489111e35c578d910f22a22a578971b2568a70d915e25c789371ea9a84e54d1ae3d4a58618d923c9d8578d928248c69a6e8b91b0d710627c788789863144d8d93bc20c6b8d30e61a4538d906516a51c969e22bc2bc98a363150313f1b223cd1) (br 67 (k 8 19 0x830ee27225cad1b22bc3d462b8a2866996b14e14e2bcf10d34dc478398a715e25c4891526e35c7aa6a2124c4b886997130e23cb5898a3655c8a8f10af0b29b8a61b23d4988c3236ad84d8c30c32448d834c5aa522bc8aa623d5351291ea25262939524b31290ad0ce5951b1294c49d8f10a715a2dcd7186778349152aa4d4204a481d15a4d44796a214164808ad21e2b2b896626a4fc8d94324622c1948a82c9665249a986578b88a58590da3495714715a58cef2924d53b0c313b136778365012861b21e45789761c3fa6a9882dc5693961c3149c91b1fd0931c2d49d90f14311257caf0a715e4b49a9e2186244c394726a3bcab93f15718698a361e227cd740c26c3484f91f2aa0b49193b4544549da6a26a2144d8f54dcd1) (br 104 (k 6 10 0x4ec15c5f2ca27c5944f8ee0ee568710b70da2146c89f1230da2149b89887b46caf05b2b49b04d13646c9a91505f0ee31c9a8712bc5698618627c9b8751362ccf5) (k 8 20 0x20243c3d92913e46c2069895e4dc55c5253713e4e4948c742456c9b9223d430cd716516e1d4398398c34c44c440a12292124269772721cc332b886510242c7524427c6b8b32727a91e0e62044247a8d714d1ae3d5174a4214348452620e68498e2448319515e194489591c415e6393b2924dc94a6a2e2524949351ea45c489031090ee3d48f16d2621dc7a90926e5984190922e3d434c8186527c4d49106184e40cb329c29c9d8970d22eab68408b3424c70730f627cb895b12218655448a3640c1d49a9034c40ee4d4788ce2ca25ca486d1d430c9129caf16e4e89b129102114bc9710d24242bc48a6a5541021149a8ca8a84a453947136424811ae4c48536426c35c5aaca2445943a90918e40c3f8d713a2d44890227225c8a8691224246d04889b2aa988c34d4ad)))))
(br 165 (br 53 (k 6 14 0x1ecbb87712e26e4585c8398c32b4489090ee4f91b0b89312765256f11646d031de2b223caf89891b51c29cef13609211f29258d2930c8da2e2dc7a9a61364ec448f513517222455c619ea5a9e20ee4a44189f1366c8d1) (br 60 (k 7 14 0xad2aa4544f88d9365941946b4ef292848f11291a64fca48d13d44d4818911031de2449d1ea08226c878b29352763288510329e46c9d1a23d4b3109122569862062b43d86913e42c4b48b8ac9170d253d2916646c569862365cc5684fd3125a5948113752494a122ee30c878a49667a96a0320b49897526a0d2534b396a0ee538ad10b2ca4d4328a70d227c4c43295a2149b31c594b7) (k 8 19 0x7888b0e60bc5982d88f93f2c6b290b20c9c8104d4a92564408930da4483988a841274004a896a10242c2286920c4995a0d209224c9c89f274d110b11b0ce24c2c88129234cb314e09a2148589315a5c9220ce4a49a92d10a13e1947793a46c858f109f11e27e47d5934e3c48587f23613e105031de5a84d4a88f125a9d92921647c2191b2cc20c598ef14e2c616c808c70b220d4f13e3b88a87323622a3687f10b14f26a4c4650414549d10327e47c8d887903236408c0a6a5a88d8590ee204ac8b3244ad03395525a4286d15a47c56c9691f17d23e4b4ad2746c9a26186991b0ca4b49a85c89f16e458688b721442c6c8d31fc9b0478b70f69b91b0229ad2d462a7e26226d494244a4689351e234cf5))) (br 67 (br 179 (br 129 (k 6 9 0x2b22d4638d72762ee504ac8670af16a9f85a99550d0d0c313a5d44493b2aa1dcf10a8aaa5d45a9470811e2435411551725c412ca78b5106ac94759523) (k 8 18 0x1090ce51c4fcab98e50c6b93b15518a2b63bca3a120e655c4ba7650c6ba6e116404ad98715e55c50d3721625d0d0c326e4ec4d8893c451d4f07327e34c2149f8b515a848f51ae1862dc599371a626e5dc6b8af1862ccad94921ab18338f14fd3b1633023c4a789713f1a6424c721a2cc808d742c2b6848d718687a5227619c5249b94f31c598ef09d89f1361f43d0fe9aa2a26e31c848b921e3022bc9cab613e58c4584e15e3c49b8b92e255c3d8578d956c9d88588b18e19cabac6398c189f0ad43c4b90b1724d44890606531c8098121e29e0bca389721e21eb59932b63d8b190b26a18e5c95b13aab9868f8a190b30a244a78d1166314ab89b2821862b44d8fe0b2554868d110251c4b4a3a9e42c21a348c99812821a4650fe2721dc4d8b313e4298628655ca0a760ad1123986516e3150931c0ac8a85928219c30cb30c33440ca1dcc32821fc3488b13e6390d2bd23)) (k 8 22 0x24625aaa90b2ca35c4d84b9432064b43bd2929227e35c87949214488ca20652461425c3295715e40c6d151204a4a9e1de5249b45430c5c8430fe1cc2b8d70d61230fe1cc4588f53c5b12610131c7890f1dc448698a88d72ca2b88913e7786989f1723c50309120655c8a9851121728fa922aa2ea5dc9683940c4490b24629a134f1434b508517f2525dcab92d23e43cc32124c44344f89b21e206434b31de5386390d2bcd91152020644296912235c47c948c73bc18e53c851222c8848915248698a05a1945a89ca1e25c2d48a8b28b54fcef2b426c9b8b715e28e134b926210a15a6193b23e4c45c8ca6884544285d2d4698988ad2cc2cc5ca92344f5)) (k 7 17 0x1dc6393729a3d4aa98d13f45c27d1523e1ae0b4578f510a1861fcb78af1ae174314a40c5711091ae4dc4782d88340c639021061ec35caf2165cd0d0751224dc8493121a20221a35c85131454a708b20243c35c9b8b322e13c4b8f11d41b5152bcd908a98626c6b85991726e43c479ea1a4404751de11e4dc9981d5171de5a8c72045548aae25686c8ad2ca1ac4c4c28ca07e1ac988752142bcb78ad1b24ccab96513b0a64c46c90a4d8479863d4d1))))))))
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 238 (Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 46), (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).2) :=
(br 98
(k 8 15 0x164538d72264a44a8c5929226554a896a25e2cc4b9730ee29e35c3b9210725a8cd1862524844386904f0ca1ec9f11512e6189319a12a59902789091032723348d88d95e3bc69846ca890231c778af25c10e35c6392112e4087796324235c3bc438971f415924c4396a31c81194a70f10a60bc439610f102f1e22a92e10314e188872265a8338970aa1ec818a714f0ca1ec3398e4fc8127c13c4bc668e619a4b8638cd43c13c8993e1660f44386918e18e13c31906429365c8a692f27647cc492909f254534ada1a27a154429951a44f49494d08213e4a90d6043e835d1b25e4a49f83591b31d0904b9a64243f884a1e18e578d704d8930c7424408ca19c1ac4bc5510e2aa12440c6b10e638f64f97218489)
(br 74
(k 8 17 0x4fcbe97915e1949a9150fa2d23d4949952ea4e49e8d20fa6443885503a27a32c410ca27e5448a8be99512455c8a93f2c6349ea408c29294048983911f34a20c8a88189f2362bd3d0c30863288a8b33d45645793136a3c4208c31ea9c85bcf508246c3917d2ea22c188f10e24c4bc88d8c308b08e56410a2a328d24889891b08b4e42a88d93d10a60c8a84f18e20c458d222415c478730ce0d22252d27c2142489b11260c1e88b0de1cc288878ca2ee1d44d8278890ca4541a47a9364f8238398490da2148323e43c3885130cc70891551d487a365788f94308b2bc184d093d44c5249e86115e5541850f4dc8d8b48bb04f44c4f8af27a404490614a687b3d4ac8729c96a6890d)
(br 104
(k 8 14 0x27e4d41148d9351ea5d93b0f204a5b41c88916d1024d4bb12f2666bc5d9b24f843833a725c42c8391b20d25d81c86244183f1269c86b176448d927caf0830a64e42286d21e1a44284f90f2bc1249792d2361b44d44f8aa214bb1af30655c1a43888109e5d89a4d87a8128791061ec1c9720ca1c44187d10a31a1f4390c724244c752020bb21e9b88f0bb31c0d2428390f20aa1f447a722ecf50bb2be4cd130650f615424c128f2204b96bc1f4638814549f0c72662e431c5cb5e2628a81c832a6e4991b2bcb5)
(br 90
(br 128 (k 6 11 0x3e90326235c4f8a727a27e2c28a9511262065389889314eb48989b11260b4c2a923347925225e09a1f43293d25cba88b0d703a4f80bc7d08b13e4c4a72362cc614b08a78818ca40ab229e1168191b166bc8f24e491) (br 120 (k 7 15 0x2cc668aa9892fa6354926a1ea454208618cb1060e9351243484b95515e3d46388f2420535544996108f1261884d1f41667a8ef29a12e3bcc689a4d4912e41348a86529a1047a9390c24f43a8b293927a0a4b4a6a4a4228e21960a43e89f1212360ee46d150773523087d0650fa4bc3d8911861dc338909691c41493e348b312f27e31c4fcb88c725c4789303d93e45cd74a481) (br 92 (k 8 16 0x3f8830b996f0c6042818ca2427ab5e13e31c128690625442681129c29cb790319a478531511065941cc8193e3bc3181fca4847236878631dead926151334c19131512721e42388752420d2111b2bc4e4438ef29c6384386b0f613c7786325c31c3191e428048312062cc319832ae12e16321e2cc818731ec9f14c2063bc9306314e1cc0850327c4b8ca3e8318a59492660f49f0ef1042783f87b1762ccf506710e23c4289f90326a3888307b1762ccf55e4c681b8bb12646c4b8818c30ae42c4b49a95f2864841f86702d97d40c3389761c8f93e3285d85396625cf510319a15b1860e897206a480e882c689a48831c909ea20c20caa84bcbb1ea2cd5753c22e4b89d8498d71764b89e23c1943582f12e2142cc9311e12e2145984b92623daf1ec2cc4f83995b25e214b894b28e25cf529c24c908bb0a669a5224481) (k 8 18 0x25e29c348731ae15c9f1de0721e47796613e18c978cb0e22cc4b8ef4840f4978af13129e3ca6a2122ec35c7a8655249084d4a494b4bc9f88b13335d3703282f08b525035844e49790b2121ae5dc9b85e0b34dcb78a48cd1ae24842a12328439ea5389723c29c9781b23e20c25c4188231a3bc7d0c294d31a0ca9aac21ae15c97a6e3c89b97130a34a242c2937454be8611a453c9e97d14935a20c2b8651860ca13c41ade4dc398a591f0ca3a8598c312629c29c41ade8a8f20be27c9b86b13126e61465065454692a2ac89891f25e4dc25c3294903a1052108f2625846b84f0d24f8978411de23c6587d1d509204454818ef0a70e219466a6a18635d2107d16658c7786314e14e3c88b13129e34a9225e2624f4ef0810d215c1d87b1864b8af4251b))))
(br 102 (k 7 14 0xa643cb0897881272b285d87d0721c4208354d47a8650531ea1ec8f2cc194368f521a18e1946c8211e43e94e10a0f47a8ba88531a2ec4d26c10e19c9b88153c328f512f1ea42c1947a9721a4364524348852ea3286d30ca71761391150ca1d47a8f25c45c96629c4593625c91) (br 122 (k 7 18 0x59425ca89552c64d48b95e0f612618c3592e4493f17612619c4b8630f62ec3f81b43d0fe1c84d2445383f88328644c3484d25218c3987b04d0e63c44185321e4d8af165252724c394e0f62bc61c51c7f0791063287b27c5391221e2bc8f84486182761ca7214c70a88a743c4183388f0b220c8512627c5d842c3f2a221c912cc224338591662c64fc25c9487f1120ae1cc7907a9091327c878b889b2422cc879a624481) (br 66 (k 8 16 0x1022b2434870ef1129789ca4218643c14cbb0ca1b24849c94e31cb30b327225e50c8694929e9491309a2244bc45cbb28625c63a1e0da4bc831224d8418472c22445389b06714e21c4884d91b1223d9662246395e1e227e022bc82b96f5846395e04e544a71132424bc4187921e0a609c3f9392f22686926c29c3788f12e1b48186312644aaa0bb11e14c329392cc8496328e35c584848d710e554b19391125388494f09a44cab88908925224c8326d65) (br 50 (k 7 13 0x16626c8784b83110220c4d82131c22411c972bc2bc4d90f0af12e3c8d70fa18ed48591242cc448af24430c4c52f18e34e18643c40926598af36426c998d31262bcdc9891b254455ca593b35a534b19a5524f10b1909136a38ef1662924dc9a84d07f0ce44881049912204970fa13f2c69487d07b12e4495e4f89a8d91de2043bc9735d65) (k 8 17 0xbb11e25c0c4578578810fa1b5af27c0fa4f8a629c22614c498d725e0af1e47b27e2ec9f11e15e044a592f1025391212e0641a65387b126448f10e20c44102690f25e3c8490af1021b494a2e24c9b0af2ae31c298a70c328621c2889322e43c1fc788af27c9b0d312e2ec2ec1104f2a240cb289707e34c498f2226584d92045844f8d92621344d89b97d0722bc3bc69936bc92212214c14d6509a4a47d0d424c6c8790c70da1cc4b87d0f20747b1760899612c652c3887f2ec3587b2247892225e4a435c819121e4112a784196305e1ad216bc2c23e91f05e364910530f61bc6d18e5784f8c31ae52c9794e1262043883d8930bb4bc2454f276448a78972721a6a58bb4a49b09b15e3c46984f11e2444989790227c11220641853825112a598e44c14c1789304a13e4487d2bc4bcb687d2ae2bc55c892ec48aa213e09f224910af11314c868891f43955455)))))))))
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 238 (Nat.lor ((rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1 (Nat.shiftLeft 1 58), ((rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2) :=
(br 108
(br 93 (k 7 14 0x11c2c8690810b268cb309722a15c9b10626e22446d132625641cc9f10e31c4d88111e688bc8952160c23456116621c454668951314d4564849de9b83990915e21c45c309352663bc6891e2243bc9b14b1124aa3611e4e48a89b26a18c4b8a594324646c8f93726a11e4ba2612e9890931cad09b12e21491) (br 86 (k 8 17 0x592a25754125a4c41a4438d723c2bc669511ae1bc50498ada4b51b14f1a240cb689f94b12e45c8196d1a2a08779132d25c4bc9314b4a893a1663bc8d979143276b088493f13f0aa3c92f544988978d740c44c2787b19635c5783d8598af27e2a29d9037046b95910440cb8a624a85991b1712ce2ce5bc9ba5e46caf2126889894b23e2c25bc8f25eaeaaa0da0a44d89c9171364bc439a25c4664969c92aa1e4d49391a41cc4dc4b8670e61e4499a223d5908f2666d4c8aba22e4fc4b84e816a821a4d12e25740e6689712baa795e2e25747790335c4dc4dc9c98e12e4dd171412ba31c91a0666aca26e26e9d84a8650f24c4af15935c8d88196d2822549c99a8a8658af1671e4978d708f18e1cc9b91b25e2021441cd1352d3111f04f4dc19c8b8b310e23c1b8511268d83189312e53d310270fe20c9d83ca0624d6133535) (k 7 12 0x712261949893518e19c44c8aa362724d4bb89311619cc49413344344f88322e0ee2541ec3893544c9710f22e27c7312f0c744c5c5652624d53908689b4fc9a9170f232a45c4f96126a9d9e24e84a89b2444241dc63819aaa13c5549a9314e51309b15e3c83d89b10a1164e9222724ec32829848a76a78869390f64d49b0af2e626c9d254b3)))
(br 104 (br 90 (k 8 15 0x1662787b0ca23c4589d12e2ca23cb09260d610e31c4589313e3c8ab9021244b8891cc4dc438c71061060e6194932b41e420c4b98e4f8d209312e584b290e2364e52f1f41cc50c9787b13c17c7905313b1542b5312126384bc7b2024cd0d09ca5e45c98899a6e4248d92e212224398791661661043e8ac8650e62153b262868424ad2028d9262422b44bc9c87d0aa124710ad2724bc5bc41a123c93a578578a3a3621c1ecbb869434398569020e221c40883042272594bb88a1cc4242488318e18e56873176348578690ca4248d8731ec97216073124408348f20bb21a4dc598811c43c8ad0e41a46392f10218e20443499881664396bc4bc348398f2328399391010790d299a1a3d93e0e253490877a622629c89c85f0834247927513) (br 78 (k 8 17 0x19610e4bca08fa2543910327231d4923627a5548da120b632c4187b07229a4f4909550ce848931350622a91b1c43d49885111712e388930fa21c3988993132c262659211261c48da122c83d89b25e15c12c2b87306a214338930f626c9710f2128d8f22123d415e4c4169362ce52c4d96518e4bd0909b0e656ca592f3d47913115e31c8191b272899212cc4543e89509225e51cb99711de2da4dc7d26a8981c9352427a88992f4c426c439392ca454b194b27a2727a9210c213e4e48592f0c21c88152427c8f89c8392628993d1de4845bc7797127a97a125d8b28ad9472e28993111512a4c4898724d44d83789b2262b65c4aa91513631a26c659135a441041a5e1ec4d51310b26d311e42bcb389b10e24c918ad84f90b31a5853d2464fd21424ad) (k 8 17 0x564a09150d622a4e53b2421660a51307216456421cd491e13c48c9f12e8482c8870ce4e41c8279210c2849760ee14c3d8b310926c10e298930fe126ad8e61941e48491346c2b253c7b2724c48484f49c90955ca096526a44c8a9366395e22e43c9191b2262261e43d83f10e4b82465249c98e2248d8309020d23893623c3389f2ec4cc878879633125045d9391123986513e2261944996e0ca0f47104b0824c4348792ee1c43989f0ce638498b71961961087113121e4bc809130e29f86f1128d95e25e4ec898bc9552d2485591131849c8988570970fe1bc3296313e20c9089b2bc792b495))) (br 120 (k 8 15 0x48c499952724d4b70930ce3d4af0818a61dc45893136388498bb204488850930d227c1ac668591264a8b493b23e62456d0d14f10a4344a9951a43e91211621c48c498d307b22c5247748432c4d92a488168410be154438d708121a51c6b89196318e349125b83b88b12a0921043289b35c164329692c64094e6289093912f27a3884f4bb91621c6391210625c6588910313e4884892f18e20a9e0fa1162bc4f88186b13e18c20b0e53c9108729e29c19c53a4219443425e4fad2388d222e624438833365943d92f08727a5949792e1065bcbc848a7a4bcaf224d710d08b2ca9c89110229c5799a5a8b483910e5242c8790cb13929651c4f83927a38838855122578810772dcf512f13e4f4438953125243c83c96e9d8439492d49d) (br 72 (br 98 (k 6 13 0x4d87b1de22c368951091de1c4b314e01d1ec778310da1ac4b8951cc658458b3292328818ef0690af16a3d8cb0d316ae289225e34c5796f12e2821b4a487b25e77a120692666b91321210e3bc4596a26c8946c33481) (br 102 (k 6 13 0x3192f0fe1cc5842b97b19c4287b0670f61f54f16126e11e0a44d94f26e9790b0731ec7916d2629c8a493724242c349031162361cc4586327240c8f1262044b96a10a40c4a8b5097a6e22d392161a4bb) (k 8 14 0x7789f1661cc658348ca1ae29c29c730ca908448cb0ca1c53507724245c4bd372c235c42c1545989f0c64e42f0d710e1a62cc43b0e47c650730c64494e25c8f04f87929e1dc438a481d0821ac1acada3e4284f1969b8a490909e25c23c9f584811090922248191f10a2bc4b82cc90a1235c8989e86311e3c88f9129783c9091123d8989090cb1120ec8706344c22c358651e46946c45c90887a2a40c27c4392125e26cbb13129e3d45d95e26253cb504aa62262578a727626c328b51a42541dcb993d1ea598a084125e484bb16a1665f44ed3516a2489084f10e124658770a72064844d95e3d45a8d29c87a93b2722bc6984a86e26c3d8338cb0cb1949c8a71132725244f91e5a86f1e424c6589091b0a7116158610a72961f43c87f1cc9c96611e21c409491965d8af4249d))) (k 8 16 0x59c9e92f19a19a0b43e98a1364a88b89f2364bc898cd12a14e27c4d8b28c72161a68989b564ad1e42144989f14e2c8978970970d62ca1ac8b2bc6382290b15e31c47a26102254564368691022548709526a29c9b91b2bcad136448cd8972164fca08358792822bc14c348421c55d13926e35c4793e1a64084dca393f2824e43698e2045d9ea2147781d8571ae23c408ad1761ec8592f0970ae23c40949121382979653bc0ce5387b0975244088f0a66396a1ae3bcb189f0af0b712e638ef13ea498a8489d)))))
set_option maxHeartbeats 0 in
private theorem closedC4_4 : ClosedState 238 (((rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1, Nat.lor ((rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2 (Nat.shiftLeft 1 58)) :=
(br 52
(br 178
(br 102 (k 6 12 0x9c85398a2d42d47716917225c5a8c51b23c48109e9372365a87913d11b3644b95a31446c8f923186538af31c2e4808d910223c23c1954118e454408b92b5030c52822050d) (br 98 (k 7 15 0xaf10626c6b85786513631c3593e8985b4ac89b4e42744929e978a39291de55c8f91b2725c4a490d21c2bcac89314e31c4d91b1022365244090f1de618d70b929e35c14e2e44d8d715eac89d13d2f1732c226c388978c31a631c81112359e21de22c5a89306d2922744393e84901) (br 78 (k 7 16 0x14909227c7790329e6043d57119909227e124f559c2b49c8450ce272a486d0672927a84f8ad21c790bb13e4a4968590da3d49c8ef4bc194a68568f508ab886d2aa8990d0c990f1e44545a85787927c4d8bb53c23c658538791728b8b717622cf53c42d42288511f266a4a121724344f88121216720618ea7ae22128790d194d9) (br 90 (k 7 14 0x9f15a22e26ea493909f52c568f20ad1ae4e4a58931148702294f3bc7a82b4bb94f1ea4cd672fa4fa5e06224d130870f217c9784286725e21ca7226224568972040e2638a70622bd0911325e2bc084b912f21244c4186b0f20422693d0f54549f0b90b74dc9304fa2624c40896972569a214e3bc8b8f518e22c1886b12f24c4544490a27c3884f90312f12e31c21c9f3d41acc3204f1) (k 8 17 0x899391124a440c458d111324c6395e29e44c448459064d84d92f112538439812964bc89821c9b1a2b18579ae25e6c49684d2521f4408891291c49f19418e214ab95d1de40ca394927247c45ca391f2065549c8f2ac8a495526651c9ca968a84a49b98e1123c4918d121c978d317613e898639291a6329ea27258cae91725e53c778aa9630521fc24cb1959104388ac92d0c48909f12e4dc2ec811375e43088f1726886393727e46cb095532659c3bc9494f1a25c89f9412ce6b90f3642dc4b4b494111246c9495e43d0111310a1e42c8b909f1261b2a088f34431ca093d2046511f25235c43c19cc58af31c778bc8772c2204808f2ac8c98c321e4046c96752d1509727e27258ca79594a461c9f97d27c5d9173d4ad)))))
(br 166
(br 90 (k 8 19 0xbb2926d455442a165e49c87b09c8bb485290922ee1ea1343589711221c7b0ce538438932bc12ea383897643c9d1330872422986512108b0f62bc870d6388a194f2d6338409ea4f8bc8973344f4948a49210d63824a43886293d27cd720421c9494b27a1aca49392164489c9851ae53c4ec9b9392364394b2b25c89c9232964cc8b9ea0c2669e2126274604b085729242c5389d0d64084b88b1061ec578a731c77a1225429c338770e21ac4a8a48a4a363c430c6292d1e25248d86113a40a0626e2543890f2ae12a6284d1e22244f48f89d186a48a489d1863c5392368b8788852ea194b09090e24e446ca48811864e8b08c212a2b2bb90b2252124417212418e279574f4bb0f620c0564dc8d9991373d4bb2aa20c9515e1060e44a8530e221412a109711376653d27cd1) (br 104 (k 7 14 0x23613e4b88b06620c4b48f95527a30c988328e219c4cc32c5d9b24c53702110a19c25cbb46caf0871ea22e52c9984f28e4dc4188b01ba2621c7a92e5d8670bb0ca1243c95e5b8899551ea564194578395e4248d90f2134b9) (k 8 18 0xa48b71364245d9131b213d3824088921a2e22dc57a2621231c898b7484550890f6524538c31361bc3c99508b9632aa31c869831224e4af3645b92a22648429c5d85d8af0ce4c54900e8790ee224878912bcd92545baea19426c48c9f88b15e43c9c8539b2246439335644484b8930d63c47796318e2ec9c89c8811de2ed294842ec9c83915e8983d96113628e86949085a425245249c959296459120e46c8811211160e45d4b889c89b29e9093a2046c879155552e424413c214650f61043b8c7033a366149b95e2045d8b7254cd11b16e31c5789b0c715e19c9f13952c4e44f94921a4386399a13a3bc4f8c314e35c42cb914b0e227c4088927635c6b0c70e2204cd3c44a8638cd40435c438d32762744a8670853341124e86510e3c42744a9865248d95e4898a1021e4948a5839102428cd122254f5)))
(br 190
(br 102 (k 6 12 0xa484d1ea314408408b914e789090c245425ca4a0218625c498c50f52425649c94e09a1848091b10240cad2444cc9788f0870ee5394f0871e2579152c25d404a638c30f60f630c4590a1228aa72434d9) (br 74 (br 104 (k 7 14 0x50cd894927e2b4484a48c2282524aa8bb2162aa42d2323e448618af2b22264ec8b90b504d917524247c2eca59b22dd1514f2aa455010932b2484a48ac92330652497a9e2929889788a8d915a98856a764d85d963282184568d92624051316321e27c1544493f014f54dc58c8f93325e15e0e43097522a9892113115a5c480a262425248793115a61a3610a184458971b22dc8f) (k 8 16 0x890ae1948a83d8c30ca4c48aa362044fc5791b057224ad13b26230c124b504d98665d550b22aa2d4c49391de4483d88b26240c4c4bb0ca30c4489b15ea493a09d2bc538c313662858c9f943246448819492748a9291492aa4a44a43bb2e4542d44888b20632c4ea9e26cb9a762924e43d8a4ab6292998d089110e3089d95910e1c4b194329e948aaa2a12f10640c8d95e2364cc4288b2dc5398a26cd708b9714a422c9f88121e5c448a921690aa5a89192921e5b93a7a9e218e5a49892920611e4a4618c72ba4ec81b0a3144590d4042bc8996727627663863a622864cca593f2764c52911f26223c9793714125e8daaa15913e3bd3711e3820442c8850aa18529236c284f8912063bc266b18ceaea2764c440dd55554116d26294939274d9)) (br 137 (k 8 16 0x2123445d89faf2184488479091224dc364ac97227d3909f06220427c4d9612e24245b8bb1b22049d0910662ba42cadb6a216244849412b621cb09712745c4d92b41a6448d90412b2484ad10227c4e4d8979112584848812748555424c988af13e27e664bc8bb2724e88113b2c23bc9c93f424308b09373125e48d9032b227cae88124424c4f8ad344b517911227e4f8811332764fc4ea12112488b195d2c26884f8bb22e31c68a827a85789f18e08c6989d21213a48901282204c5) (br 144 (br 104 (k 4 7 0x2248510912f2ec4f93b2c65a83684d2b24ecad) (k 8 19 0x13906b12e4e42c98e2ec2ec4d93910631c2c92f2bc14c4d8810aa09e154698bb13e5d4891b435cb88ca22a2144cc5d9432aa4e4891152524dc029710c35547a8bb2725c9090c32122bc9315514917242413c1987310e2143d9126b85ca72538b09a90ca52ca486b27e4545248a9e2214849a109a5e49f2d421c3b8c71631e224c479862bc4087aa122aa2aa4b8c313b19647c5385d8af224f12120a2194409612864387727c225392744ecb18d710e3bc40c612b245422e6587b4dc066848c346c408448af1362ec2bc8489321c9c9151864e92226647c5d95d2b6214102ac83d8c734a4a4a593f584b514127e204b089f10aaa8b098527610a7786d10227c204f509711229c498448970d62a8810da2685795d2b62ec18e27c438714ec1996a0c72145d82a89f12e52c5dac27aa522722864fd550ca71427621c9f2667a93a5c8498c30d616a25c8d8d31760d4328853bc81881244ad)) (br 67 (k 8 19 0x850ca4dc3989d1b211e32ca708f0e2224b907108a2e43396a10a2d4ad1552620b22744f86d186106624448ad13e9f95d4e4a48a49312ba248c19231361cc6985aab28484189f09a19446c33855212194ad15e2244e9b213e2246288511e26c48cb93c48098e13627c408d71a623e7890911213e6c8539220aa5649794b2362044489113a1945a95a7785a949102244365591592ea60cad93148c8d92f202818248919e256c6c901434454124b92821720e4c28b52b4d1) (k 8 16 0x818ef21227c408f11a22442244089cb6a654564c29773c44893109f4246896a2b209432a5c8912141849896a10a4eaaa09d13e4c48187121a5aaea20215e6b89d09f424c508912213e5045c9291ae1dc5689145c688d33d42bc848f1122344654488c29712ae4e4ae95aaa8269392624342bc688ad2244c4688c3276308bb93b26242486a525a832aea2ea1e24f9091a6344f50d71362bc8d8d3212628788831761ea20cbd8892ea3293913e02b2243987118109217278877272424a717627c6196a13e4e44d8c32126287a8890c33144d9222522449c89caaa3d4ad52c6b))))))
(br 34
(br 202 (br 92 (k 6 16 0x2ec6b96d26657c9d8892e257430a484b522a52c52c619331ea4ecb88d92ba2b4c08795852918a14e27453ca186317c9f89193722c5b835c2c89f0f51a22751f4dc9fb52aa83e84d2f22748696d22a6b531) (k 8 18 0x13e24c428ef25a2044b451c932d41cc1988708215a32c3d96a4e85a98a1766248a99927a14e5748b9150e25a52908927a0e25a43e84153c878d714e30cc512d2525a46193a788cd0f219a454aa8c525212a21c892f21e50116922a24c5a4bc8af25c2ec3d83309e448b784908656caa90114f11e4dc4091b2aa4ed691691024492a25a46c989612da25e23cd6961262bc969202254ad34413c9695512e2ec504b89672764a446c949334b40f6638bb0c44b95d12913f2ba19c8d929169614c72141696111b2e210416aaa56831caf18618696852c398971e24a89689e8c74fc77b8215e86aaa4e8248811e240c3d8bb0c72ba5c48b95a18e574c089714e124408f1214664c095d09220478a825848699a454d9)) (br 214 (k 8 18 0x11228e2243d1ae1e4949492723c423e448909394a46686127aae90d1612724a4448d91632ce45c2052f0d7252136b6a1a364b925a25a2e2584a48ad3449c92912913e4e4c08c33c4668790512e25c96a2725e4ab8a49392f2d4823c8327a2d4948f12729696d19a4ab0a292194a093123618e5b94b176334948a71e21e2204618cd2d453c6187913e2d42ae58c4d886a483c89b574615672621e22040c44096d029306bc9895754b139334b91471365cc9887927a2049d454302584388b52da6b8c319a13e4b5091992525c90131427659c9f83c89f524388812ba8a89d96f30e25c699152ce4bca5a5213e342569892241844492919a78909161262504449a213f292b89a1112584689094f4f5) (br 98 (k 6 11 0x25a4f44354f15525e4f4711810e225e5a96d35c5385a87130c5a4cd149424614b986b1362248988aaaa30a10d21c3584aa48cd2e433501) (br 122 (k 6 16 0xb795f12e34c418bb2ae5a46b8a4a725c4b38cd13f25e27c689092f21e431c52579312344b89722820e4268612d256aaa14913e0e4408d12e456ada19a29d3d) (br 138 (k 6 14 0xa094917630c9893d11e46c204cd2523c46047888129630c988cd2d45e4a495d2ee2de5dcaf9571494e43449189b5541e44d9a1575211a5352104c4a96334b90b912a4f49d) (k 8 18 0x9f94913d186788a711321a29c849b22d216e308810f2364d109d2f227c9e88516925e0b4409a2302424169b2568869473424ec979a53125244e4c494334252c9794928e448704d084f25e9089c8391c4688795e45e48f9b24c413a48c97b5253c4bcaea726246c9310f22a9722da1769e9131792725b4b48bb16e2049099a4a425a1848120618e688949693644a4c08812d25b4689212545a416889102254d48d95543295a27653c898cd092664409891b21163649496d29e3345cc411e29c8b68d15245dc859892926844e4b194f0723457928e3644e4c48288d1072bc88115a1e46c8aaaa8652e5851290a25c4208f11852de48c17cc98ad50ca597125e52425e4494f4e43c8b194f2724ec4bc4849d2e4c09e2276184d11492f22748992327e4ec9c94b425552622924c49c8791212924bcd294b4a41025552f0a74e48911b252204a48cd3c430aba25e344a3884aaa1e4cc98913a4c49c9714b4b5))))))
(br 22 (br 214 (k 8 22 0x3d14e4e4668908ef1a21ec6507b1ae334369021c43bc4d8d90621dc4790109893630c479a20af24c1ac9704d8d11acb3b36504668e218e0545d8cd2023441e4308cd20c999025688191b102334458ef0da3c4910551e217210e4f4a78aa908792740c43c8811223c425c408f14a44a49f9a12264ecc09471026644a539122da84899d654574a48792723c4574338ad272564914544e87891712218e58cd087913a90aea1122dcb18791ae244244b49592049ca5a2522bc538bc88914e5247b1e2868a48b92261849091513b15e498ad344b509b0fe25c788611124f44e85c8bb13617658cc48812746691626e5dcba95d2b25e418690a3e242564a49632969488f9752521b4538b54242d48a9290da3344d9e24c4c70b507913a22cb927a8b85d8b50fa4f4d13d42bc5a8a708111226cb90e24244bc8191321e4e84b4b512f06d2265650311621caf1361c4910cd2062049689b404c5) (k 8 18 0x5d43c8fa33417221c9b96711e688310688d63883588f27a34c1a902334ad1222822049d93127a1e44893a2f25d4b495d0872245d4bc9152ec46c4b8932bc21c2085515e1f43c8a71022452d04d21a988ac84d2b445c868848f10d62bcb1a4215a3ca521024c49693a5a8af8912061b24ecc09b13446c5312d2504344c496115e0c43caba1022446d0d91e24849d0410f22444084d13a25e2bc3d8d708b12e488791022122449d4849896aaa89f9552825749e93116d2aa5049ea2e0811ae3c4b514122e53cd98c327466a420412d49e9a27a8aa93d13d22ac299922633429c4e90131c224488b53bc1b45388113a45503141434c5)) (br 72 (k 7 15 0xc44a87103d454989372f21864c4388731e20521c498a2a5e42f09a1861020bca18a72d4698af3143144a88b0ee2425e4b5176668579361612044a8ef2b4047a36275032b44d8ef3644bc578618bb1b2274aa86b18a7795d0a71ae5e43891b30a5d49695912d2aa3d49d48509) (k 8 20 0x1551552045546d21a22a2aa56494a5e25a554ac8c544c3109207a1b45d92d2aa1545e4969292aa23c25ca196311e55494ac2428a188b1ea30c438969764a49d4846689d8d713d2d466835d5930a43435cc52824b4aa8cd2d21489695d704334590cb24235c619690952ba2bd2910d3144d84090d2c22d44f4d4a524e8e210e4b45d84121e454ac8c52e4f10988b52422e51512a21e44c9b85911e3d44dc47ac212e26c478329e9a22b259c948c308f12a5d8d30c73144b84b99a26e4b49d95d15d2aa4ec852b22760f4ac95a1549e915345010bb10a0d41d8810721344bcb09792365d4b542410b0229491b0621c44795a29c2bc4f823a9e1bc899731361962bcad27442ccd0a711306f11e5d8cd2b426c56913274614b92145c45388f0a70624e8c3176164c2881071102ac8478b90b222c4f88113a428cd2ea2a8948731ae23c8d8428d72ce564a58d628221ccc89733452c988d12ea334b9454d9)))))))
(br 40
(br 178
(br 102 (k 6 11 0x628b90d71664e4788d90ca1b44295e302214a891526a18445d371172b24e4b92b42141ec9a86131c3c8811151764e4268228710f23d43d48aa2e5689b883194b91e23149b) (br 98 (k 6 16 0x10616a498968af0e60f4a58b518e09d224b08c713c31c579611123585790e4f84087316e4d83d88910e24cd70711121ae4bc389590d65c9e20ef2744d8c70c71de18ea49128488989b18e24d01) (br 78 (br 137 (k 8 18 0x15128e1e42c8a78b71f44fc9794f2861b4b08b188713e51c3e8a3ac26d4c0a6a4b46516a1865545d88328e5f45baf22e613c118790fa0ae56d790ef55426c388ef0fa2b4351792aa5cc998af2d431cf54e445c9b89a8b51ea4cd4b16d51cad89c94b25a5c4b98891de51d7913727e2d4bc94f296124b18bb26a51cbe8a39991471ecc1a725c9a22044fc448b510a15e6fcc988718e17631d2d27a5f4d142450cc68b32824b43993d15e25a66431c818932da5059d36a4f4ad15518e2bc9c90d04488322e568671261641e45686a1a228ebc9b5194b94d4664568ef18e20486909214d9) (k 8 15 0x228ad10a2cc638b504516a19c1fcaa9152da4f89313f30d4f1171064e4618b09a218656cb91491025a8ad3d45b8a491b27e848578b32da2b4524429353c45b8d916123e4fca494716e84a7a1352526048a95a2ec9e86193f0d926ab393d5544f5472fe32a5c42196d22a1fc5248d881252364c30d105a9eac61721722d4a593d3447791b18e8484193512645431ca5a5215a4f45d95748cf521c4fc30cb310e1664fc878be95e688408b715e7883388312655c56856a362ec56c868d110a4a4408491b2618ab95e3d46543e96d21a2064d43e96d1e2b88f52fe1e23d4b6a8e3ca9e27e27ca38d910a2044485d9471495bcbe9a210e46cef4252f)) (br 90 (k 7 18 0x689090bb2e4328f10d11725788188122e194809592662bc618f510a344ad0790d318e16c358670ae2fa1ac810f2404998b71a25691e05f1491ac0e83d0ca22c8a8ac93f2c64bc5d94b0ca40c872264083303d092194358730fe13c7d15d2662bc8a91f33231c5243d8111025741284d0e615e574268452668a9ea0e240c6184f2a2568f225e1fc228398ad1c42782304a194424851021f48a9a20fa35c899510f2092524d1302808248853c49f) (k 8 16 0x4588318e15e22c8a93f2667a88f1a60f63c41591511623c22c5788a1343d48a86988622c3f9062dc9b0f51160d64d4899762dc1143388f0f21ec9a94b22609e1ac299b210e4d4279764f90215e4bc8988309e22c498d90731164d84f9023283286885304f4d43647b1121949f0b31a6478fa09a1e44d93d1764046992922a22a5740e8d111e6c8ac85a26a35c5c4978c33444089a859073344409262088905b91e544948d715e2266642693e0e227c2c8931126c84f8578c709aa788117624c6b86a2b220659c4d8bb1ae2bc26c498e21762dc8121c45c6894b20634c478f28a85789694b2ce0f61ac2b95e4f86388712619cd9194b903d13645c4988a9392fa5449f88703cace45c9a91331c9f3d4ad)))))
(br 154
(br 102 (k 7 15 0xda28e3c87d1151e21846c88115ac483197315a2047a91721a0da4dc5c8791026c8f14bca086393104245c419392a245430aa88f516e43c269022e245c9788793910e2cc3789326e4bcd91ae5687d26c23643c3c8f61849e9411b20351e42cc3ca6e5f4b088107b1020547a8350da20cb92725683649c87729e3d88b2421249b2443c43890d18e20495) (br 92 (br 151 (k 7 16 0x9f8c2aaa2ba47caab0e066124b590325a4e4aaa2e206a38aa96b28651d3713f2aa26651d391555756715d15e5b8a3891166364568b516706713e24d392fe2ce5ccaea8e2dc40d134cc1ccae9552a22ae24c5ba6640c7895e0b32d4cc88189d55c4884dd511b2574be8491224cd132ed4f0af09f15e8994f35c21cbc8d915b28e5e46ca9640c1245a87d23e55d5d15d2dd3113327e2cc21e9c93f15e194d11a6204f5) (k 8 19 0x27e42c878d30fe216ad9771ae20611e244aa9031165fc5b8935dc8a86c8c72ce5449b93327c8584546c9a226c56a6222e42c2b83e91727c45cc593115a819374ec5dc368ad2167a856d3721629240c5695d1812521947d4c49d8f51264385695d10324c3e85690326e9d95b1890fe56c4990b3d46b52c2cc5a8af07f26c23c488b32aa0665d8d72060930d357459ab614c2cd031ae3daee2c64dc7794b16751c988dfa663124cc6385b47c164278912ec9f0bb2ea4c464d3f26635ca791f42d13)) (br 108 (k 7 11 0x136899031511ae8d92910f25e488438d318e2bc31c4493e20635c411131de2cc2cd372161ac9160424c9790313e26e488bc95d18e4ec794c446c9888f26e27c46c498e2194d109109b1225989f04389f1792aa9c8f1604489312bc9d) (k 8 17 0x4e41ec9b9221393c421ca489512627c3c9392453b07b1021045b9331330fa4bca1903082a489e8611761f52927224222c5b95e2924cc8193927cd70af18e1841688f0fa1e49c8bc90b13e6649c9228984dc950bca9e455490e24a531043a623d440c5d93d15e2c8b08b515e46c12a26c59a623d5791e42d446c5d95e448ce93b16a524bca7227a4a49088b881242598878931665b8ab9171364847784d8792dd3b16a0e22444a93d2c246caf3c49d09b9034c47a815c8f12609535c7aaf2449390b52c20b49d87311e0f4309292722444d8812628095a2724542493129246c092a49393025989089ca264c4bb0af28e4047a87a8c215e4dcbe8419212c61843189d0f50bb0f4aa89d5e455224654a594913e4542087d1ea274791130823d43ea724a88a89d2aa404449492720f22744f8412621f49ca265a8989392b4d1))))
(br 190
(br 74 (k 7 15 0x9493916a1242745a8cd0924086114908216466a0230a6c49888f1021048091518a3c43d48185990313e2ec9d13613630c4e98a06a314595241ec4586f13e15a4542c8b323c4d88a89b27478a724883284589f274308851362ec1ed1b1512522aa4a5810b50f626c5d9220b27a9e218e2bc208910c727656a024484387b11e4dc2dc5d8ad29e4cc9b88222a9891316a16a15447ab20b716a615392022485d54113b5548085a9594e44dcf5224d1) (br 102 (k 5 8 0x1b20f62b48b90d2725c8428d922a4d8629211ea23640c408b51ea5686c92126c91) (br 144 (k 6 13 0x4243892927213b22631caf2242cc214650822bc4e82b8ee3c438939091272116274af1ae24c892d4554504aa91b176448baa9223e4ec599134e42249c96a688778a88af164328d12523d4ad) (br 137 (k 7 16 0x734bc6b8bb2464dc5753321a40c224ae8f510a2d49fa121722748f89192f2ccad85c93f1a62748f923276778aaa064890112f27e40c8683d95513a428af0ca6c8489550d91ea56884889102404c55042e44895d10211e644ac89d214ba88489d1021848096a988228890af5748689f96f0ae27c7790336a664ae8c72146889d10d13e1c44e8912d539) (br 53 (k 7 14 0x4c46886521208a344a583d8ca1b4b91b22de4dc3d8b913f10e7a8f1176364911120ca2245b85b98a1c4689360ee3445a8870cb18a22c3d83b87b4bc912bc17252cac9792ba3445d8e21b20c4ae922184448948651221224e43887218e4496a13e4bc8b8913d4ad) (br 67 (k 8 18 0xf53023443290906d0b6134b91962146c85c8c523e4888906289f1e21e281922578a48ef27e434688cb0d1504449261762149b0d11290324e4448912d4778b89315547a95a1a2364424a193e15a2cc5d88b42c3442b44787131c4d8d92ae16a2b50b0c727d712820ce32c3889318e2744d89c90f2ba5247a8ef4a43bd1b1fc1862b4ef1373455b0408712e45686ca3681a9621e3442e45990d2ec2b49d8b30ca2e45aa062b650c2b4ef13a1724e43888526e6890d05913a2045d8989752826885ca1a17b6a1722b424c4d8f518a2b4698d92cc26c569de18a8684e842af615a879a22625d45c8b540c630650c21c4848b91a22244e84e90a26c7a8929782d87718e34c428d909496343c6b8f518e5687a8c52244049191f08fa924548195e2b4910ad1ea2d456c9788322a43c3f9a234c4585b9de31c4e497a064e88a9231121249c8b310a2dc568d726d67) (k 7 14 0x30c5785f0ee2cc4dc409221c42146889127c4c4ca9292924e96a0931372444495a1a22044493a1312924e8d71022dc7890a0ee6544e5592625aaaa1123443889f0d11124e85aaaaba85a86715b2824a45b8ad15e8b8b31412624dc5c9a27a8408892aa12626cc309b2b22dcb69ae34c4e8428b709f1dea596f424c5)))))))
(br 34 (br 202 (k 8 18 0x8f11b2623d4479012542ccb19932ce4e84e9e21132ba2bc208f512623cb50fa29e46c5d8b716a4e88698a2b42dc5a85d8818af13e23c498bb35cf10d12aa7a8ad5e48915d332214409712a24542243e88116630cc50f225a224a893a0d72245753115a5b462a029485b8d71762d4ae83983c92623c2144d1121661fc438bb0aa1125a93a688cd42435c4f9611363d4584668791ea5b55d0cd14b19a3d4594543bc698b32da1ec6394b14f18a3d52f21a9481b43c8b3ae25b4e08825755508b0aa4544d88a95d644d6a625c8338c709d1a227cb91761721c4c28892b486831c5688710244c9d2ba428cd131454d9) (k 8 19 0x2246c8449811b244c7d0d9116204c48ef0d12cc5ba12176424898c316e3c46c8aa0f1082449010521649526213a5e4848f12d4568878d713e1ac3888915a2042a9720f222420894881082424a496a2b46c89c8811b26687d0408af1125a89b15a19466972c285a8812521f4788cd1b210352c578cd2e453ca592127a4ea2a16a4a44789f11215e1e4448b53448489193325e4a4b68c69292da408892e4569ea19a1c48487789f12131a6143e9e244819c3694b16a2044e84d8af21d492263349497262820244b021a24a96d15a1f4204cd17213a30c669092022d42bcb904f85a9e25248904f889136868af292584b9614c51b2574164988b717615e789013024a4628b519a136206a58cd2e46ca2a0890424e4948f12e2454ae96a26c668a592f19a204b095d1125c8ad3d5ad)) (br 22 (br 214 (k 8 17 0x3f88f0f614c578930ca19a21c3c9211ae24c1e4908d923cad12119a1e47785c9b22424d8f10f126e22c9095e4884888f262184568590e220478879252362664688150aa5c93a1e2334848bb14940422c5990f19a484978c30890d640c8d87d1722cc1eccb0ca19c912bc18e9c9290c72524cd9501e903244809391a28a95a2c2604908912a2654e2845821226ba9151022b49d2d43445b89b9096244088bb025844bc878551662eca38878af25251c9c8bb3c45bada1763c44087945452444aea0c7139524b09952ea4e881112194b908f13a204b519a22e569ea0cb20220258c1a8672062e4498b310e579221de2041723f8af206224910b510231c5ba8e43c9d0b71ae4344090126cc5) (k 8 17 0x5d8af1220e44993d1091b22e49d0388831760e4d113a56833445c6395e4c4b91a21362dc6188310e2bc3889313d2c246cc29223344a41a8792824095a2522965c93a8a88083d8f224440c4495922e4a4598c708a9724a444902344ad12921e2b411632c1c83521219c59a424895e2aa2962129896122a688a18c327e4bc42440a5a3448aa425d49d2d4544aa88f0af2d4484c495527e5e4848bc88916a2ec2ed2122a688b9274668ac96722e584ae9552b4f508910910917221caf092488578411123c49487110244c5c93a4342e4868b320235c274b726cc5)) (k 8 18 0x712bc868c715a344458f506b1221049895107125a564a889115a18e4096a3147a8ac8ac88152c6e4b09994c468a2a5c85791b1963144d85a8c508226c4393a2aa58498887102154428b5344204628912e50909d10235c2c90115a1ea1763bc398d30d31764795a2bc9785518a2d43e8369150824e97294844cb91161722086b10e24421c1cc438e2244ad0c310257448985214ba88d89117215a35a2a6c8919091b21f44285c9222d4cd1011222bc5d8f50e227c23cad21a102164249010722b52913a34495))))))
(br 92
(br 102 (k 8 16 0x2265249988307b2444548f9612ec7a83d90f31c4bcb28bb45c20c15cbb28e8683d97725e43c9096e12f10e10c3fa1e59419c5cd2f2ecb302f28e4bc154499172a223c45c9090b26a8a80884d214bb0c72623d48b8a493545462a1e04f134329351b20ca0a44782d09a3f88a87a489361ea34cde9230f62d48589f9712ba675ad26a26a638392062c2714c29311346549a8908ae1225650b454114c09431264545a89f88f2864d44550323e4cd51594ad) (br 60 (k 8 15 0x1362f62cc4d8ca41849897936878911150ef23c3996510a40c4895a434154328398870ae4346711e14c51c7a88b0a623c2590a2b4104568852ca089030d70862144389113521e22c9f12610e214458931041943383393e24c2988a8a96a16a23c2b88b12e21e428538568e615c4583d12e0a625c4d90a948b394b14e2ce4d4a5a5227c29c4d86d0ae27c3283982f4d4ad134c705389712243450cd2aaa25a2cd614d443c27c6722a0f44509113e14e478aa12e16653c4d90f1ec650670ca4bc29c978731165989b214d9) (br 53 (k 8 19 0xf510e2443295d2962be3f87b12f0f614c389611ea3444548743c3141a8450ca8184186d22a07c628419164240ca4546d0b21c42283d1163384188b23c3d98e1a2224bb1b204e40c908d72360d7106908ce2dc3d89089f25e31c6c8858c32ca4284f8f62dc6510f25e0e65dc619a604e214c73d4a71652b25548a88722629c4488f0f52aa0b4228892ca1e88515f2a240c6186f0b615c418a70e659c878429266983286714e34c3448192602a478878a711e2a259c5b0891cc832d457c909511a6134910912ee2142290318e43cbb2b44b46c8898d90c62ec2d93b4d434cf522a25e2444bc2286d0b64d4379762dd4909f3149b) (br 67 (k 8 19 0x26c568b70c530e8987f0ce23c4550309b19925a4246d16516e4b4568671943d09b21e1cc5988b12e4284d96321e2cc5388f0c720624c33897214d30ad13619c1a92909b13e25ca5a2a0fa43c5687a21e2cc4589b0b61bc4b90a5d89d90d1de344344f521e22c30c8181528e35c5d88b18a38819d490ae22c5d90a22a46c4bc7f20623c3188b17607a18c4486510a43c9724c1145d8c31060748193b21e23c3987121615cad14308a21222c2f82a1948182ec6711e2d8c527c35c398ad0fa18c4794e5a8428d30852d456820c9098642c4789f08f2162cc4591b2ed150d312e3d43289a0ca1664bcd30b319c4f98a488b28c310625e4b4499430852ec419361f41946192f0de26c4794e0fa19c2988f27cd9) (br 32 (k 8 16 0x2a225c2a86518a4d4cc8f52122ca31429c4baa25a8d90970e217c4889b2ec26c8a9630f61940f4ad18a0f626c569220ca4bc4481f8c321645421845915554831150ca488338b31ea2241946288910a9790b29c1864891510a14c931550ae42c619151225696a07a29c418b50ce22c4b98e09707a2cc850ce0e2214458b32d416a20c8a891544aa95a5da4207a1949a9650ad0ca418bb18a25e1ec9a8ad0ce488b5137136364238b30f635c4dc6b97d0f60e93b24c314639471764cc868ef25e18a0ce554499121cd3b0851221222153b18a4d92e13635c3f8932dd13) (k 8 15 0x1552ee448f50ca24447c3388a8674fca590327c27ca71512b42244d8650ce47c6182986720c5688531c5b85386189b2b4d305318627c3684995a5d84250f096242544831851865cc3d9ae0e21ec43cf51a24f83d83291726e4995a1ea2b49104b0551cc3185f21a15a1cc819065387a8ad0da2dc4847a89995a4987f18627643ca48c526620ca39362a251c9734c214b286526a29cd906713e2444989b15a5da5e10651c9990b0f64bc3d48f93726a4bc2edaf0c71761262edaf19c4887a8f64f81e873126214329830f62446995a1764bc778c513e1de51cc726c1cc19c498ad22419cc70b515a698911471226ca762dd13))))))
(br 108 (k 7 17 0x16329e14c1cc9b22618e27a24513136aa8f10c307b0f23c4a592f19616419c2c92a48a6a03a16c4d90a4242545553b08525e21c4a8b20794d4b2ac210a4d90929c1042a8831352264e8893446b89a91b18e25c428911732ce2364dc97849ae657d8713647c2364cc8f92f1e29e9371368794f0ca2024189a83728223c389a313620c4297608e454c293f1e24dc0e86512626c23cb0a6a48966594cd) (br 132 (k 8 20 0x978830f60aa21c4c49693325ecc93e10e0f42092610a0d48f93325eb287d07d0411268986381d0fa32c870931e44f4978712265543bc852ec18663c638571e45d9664e85d86b0f2184be98510f10631c5d8148e60b4be96a194ad1372ca1f42b90b18e1ae1cc3e88222631c7790e2164bc7796516e0b43e84910e32c6394e1ec4785d83e90f09f9964396a24231c3d88b0fa29c44c9096e27cf52743581ac478d7114388c702d1ae778b79293025641e8cb13a2dc4f8c73d4ad2241947a852d610aa27c24848c9dafa27ca4aaa242a68b084f0d60527792109f26216f58458563176555215353d2d429c3f92f0cb15a048654b087b0b4568f21f42ec4907796a1845d8aa0ae4bc4f8a58932cc2cc56b2a7a93a488cd) (br 72 (k 8 16 0x30c989b90ce0b43e81e92f23630d852c212a46c0741a94b54442898b1a3d57d13f2363d430a9a26253ca693d0b318626c9e9614d47a9151764e89e90f2023d44cc9e93522a4d84b8b3186584a697d31a404b509b10a5d99a27a13c4a8b516633413c14e4d92a16a254cd5f4c50652fa054428f518a24c4f8d30f512a4c42d93a0ee27c658651a64ec4e93129c5d8b226e5841a8d71855347a84a85739a12a4c42b96a3d49d06505a1062cc4996a668f21a62cc2ec9e99a23e4c4b510325e254c688f8cd0524ccc55f48a8908490cb35c9d8b329e44c668bb13f26634c5441697d31a554268654dcad1644dcb092f0d30aa3359507316619435a5556140ca88599612a26684d202a68f11e559) (br 104 (k 7 12 0x831ea19c4049e841912564bb11504512a4487a89b2d244cb32742749884f9152625355512a22e4c4978925644bc49883266624a69592241cc3e8f50f65644987a92e4cc2544e8f28996a22a5b40b498ab211e2ec4989d164ad) (br 120 (k 8 16 0x5944186b25e1ec154ac9652524843d92e0825f42287b0aa08a5f49e9553122a2c08be845302209124a8a487b1161549f0c71162cc9981ec4a8531660fe1c93e0520d63d92f51c5949784a8cb4cc439ae9489790f18e21c4846b90f18e5444592e1ac5f495224f50be8e20fa0fa3284f0872364b8521ea10e2787713e2484130c2545989f02d12a1544484107d12a154438411122520b24a94e4b9ae12e35ca48b308713e154208932d4c33143c858ca390f0fa21c8912a2dc2548796626cb485a8711762cc3e85d90e1210e2a793b2e63d4598b26184d4949ea22a2422525989f3d44d94e2dc7927426c7a93516611b4f41096307a4a8698b32ca30c458b225e6947a9591e4cd) (k 8 16 0x1a91b13126a4bc9f05a1145448d92a09e4b4a586510f34c4ec8791b25c5982783927a194954a40ee27c49a6213eac8f208a4d43e83f89717643c2ec1c87d27e4a92f07d0d68da5225e4344f8a492a3c9ae05a594aca262c64fc8a8564309692cc5911722a13729240cb4893236a69664347910d10631c9f8c292a2cc30a7148699527a4a88b1e4b53341f44289514d16616e58c9d8d327e4d99a16624c4f8a71862c88695909f12a6b8d313631d293144dc8792f12f20c48c4798b54426cacad24b421c5995f06a4544c429cb55a42d12a4d40d31769aa625b40a4428bb26d292b440c3585d9512b24a83d87312e21a4f5590fa8984a95a26c89)))))))))
theorem closedC4 : ClosedState 238 rootC4 :=
  (br 76 closedC4_1 (br 46 closedC4_2 (br 58 closedC4_3 closedC4_4)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = true := hFq (88, true) (by simp)
    have h103 : c 103 = false := hFq (103, false) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h109 : c 109 = true := hFq (109, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h88) h109)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h103) h115)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h121 : c 121 = true := hFq (121, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h136) h121)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h115)
    exact closedC2 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h109 : c 109 = true := hFq (109, true) (by simp)
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h136) h109)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h115) h121)
    exact closedC3 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h109 : c 109 = false := hFq (109, false) (by simp)
    have h103 : c 103 = true := hFq (103, true) (by simp)
    have f1 : Fact 238 c true 0 rootC4.1 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h136) h103)
    have f2 : Fact 238 c false 0 rootC4.2 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h115) h121) h109)
    exact closedC4 c hn f1 f2

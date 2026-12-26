import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 155), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 141)) (Nat.shiftLeft 1 148))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 78), rootC1.2) :=
(br 132
(br 136 (k 7 12 0x2da4aca08be94119e19e32c4f8cc96f13e5056d2faca8658cf27e272bea0a3695507310a154568584ad27a2ec3593e27e2bcb59433bc164458538aa16e2ec979de6285b8ad14e2bcce8c091f2b62ee9196b2a6aaa0a90833cad0f228c32c9e89d9de54c518bb2bcd1) (br 133 (k 5 10 0x604a08d913e4ec196539051452fa5048295228c95a7e28a5449791312f5042dca28a9414e510f13e33cd1) (br 115 (k 7 15 0x11f27a22c9d98515e2a4938549454fc4f46092f2da48d210ef2a625e28e5ec998912a621c979ca928a996d24a5552124e4fd7d13312f4846c9271531464ccab92f4f4b089393d0a91763043e86b8c11ac33c5548413e908ad9ca2a4015544fd4550461428c6c93306b16e8f9273954d) (k 8 17 0x1451de4945f52115f25e4ec5d8af1522a23dc578911423051f24e13e15ea889128a2f2284978eb44cd89a12c24e42dc7796b276939ca11f3bc728a914230493a7e3426c4c29890b24e45489d8f7266939454ac4ecd793f30a276b792513b0a71dec4ab616e5bc5d8499832865f4aba5e0b247cb0a7615ea9aa23525841e423d9566c28c579615dc2bc4f8bb2666e42b51f2b6a9aaa90a0a50456cc298725e544488a118a16e2ec9fa8a152928ce86529e54cc69830ea56d210cb16e2ecad89795714e1cc67aa22a42bc208592a6082e2977372aa8958a94e49289f8a91caa297941433c728b798315a4ad953121523945d8ca8a91ca664395073124ac597046549f875226b09010ad0a118328c3a9132ce658aab02b689f8e52daa2a8210525e41c6c91f059282364af13e728d153523))))
(br 117
(br 130 (k 7 15 0x1771772a6c092f11725e818591232a6658ad93f2862ec50ca995b67492881aaa9a82bd3b1552a6c09a90cb16e664d4ab6b08cc9152462dc25e4d4658d72962dc308731ec6f4c28ca3e81dc7794322a2ecaf11535c83922a8865877a8a2bc8985d8cb20644c579075448a9253a42762dc2dcbb544a998126628a2ec578a92068a8578d715254c4bca9a7a2dca3a2e50d49) (br 139 (k 8 15 0xaf1932d257ca98af90e9e8478e715a32cb10b11ce41ca38d72b65bd0328a44c9793f1932c620e19c4986f40c604aa961314302a79a92ce302ad8ca89b1225d456a4a2b662456d412d252d350b715235207d4109115456aaa2a6b6a2a2be3bc6f4ca9552da584afa4627622ac085795f505531ab1022b5134f440c6593b27e52cc493d2268fa4215310e24caf0f22a49a85da962dc35c578cb181296a994529a9e91f13d51d490c513d126494a4a96246234bea2a32c2423148aa0607740c219961de499132bce9) (k 8 16 0x9e9212022264bc9e8ad1761554549f8a94051f07d302514959511d225e26a32d5f0ea2822bc4788b4ed211ca5b854967256394749211451262ec9787b03487b21c5d893256548e52bcf71de16d276154629334844bc26c628a915e27628c28c8b152328bea56909454042dc51c959351ae4ec548871323788181705611a2a4b70e622c6b8be0fe35c5249095228c8f0358a119c0b8351321ec628ad1622924845d89b2a4af4544eca892b24a52c9783f96b2a62bea88a9a7a4cc5446053d4d497a428385190126648c9f8e547ce7)))
(br 107
(br 128 (k 8 16 0x6b13e21c8983989911e2a48984f2bc5b8a496930229ca2a7a2de40c4385788944c5b93d50436c43caf1ee28ca089f13528252d174bc998738f327e40d2713b13540c3c8a910e27624c4d87509b0ea2a8a92666d8a28e70f221c9e89f13d0f2578a114b0e64f44794e3045b94345d1515f1526044387d0751526d88188b1823dc50c9f2a628c524b088711627c4d8a329e54ca19ce9d83588110a0a90fa4794313e578c51553045ba2e276284428c10e67989a95130a554be8a34bd21) (br 144 (k 8 16 0x14e15e1543e8a3214278a1a4e15e2449393b10a2a69c92f63427ca496119b4ec9c92f1392925849799eb787786919e5dca99352722aeaaab612654c2bc4899ea88408358ad24ca189d8751261ac2bec095a2a53509319e21c5484387536a204a7a760e653c5493d1269a9ce0af1225199514224c2444985094954434a7633a312244abaa29a943415151511414ec4596f24e18233cf31ee8982096127644c4544f8934fcb18da87d30226c798fe18a1d49a913073454ad8799132a62be4f51515356d3f22d1706919658cc58a713b2c64d88b97d26a3688b8cb27c4ec6d8e714e284c10812a4504554a0b02568d695f15a6556d16138a27256d1703da761bc4d95312627654dbd09f45453a0a62a062063cd33) (k 8 17 0x2163bc8984bc93a162a6614ba87529a8b8c090314727a8b89124e4bd350c1126314538e715251c8191721616313e4f481aa22845b8a94d41d4a396d1425449aaca8a84884116e29c3486110228429c408b71429582847786d13e5795316e8b92f21682a9212228ca1892a7627649c679ce4cc3a89a91524e50c92a163cc9782bc7b93f49c9995325e898738af8754d4a79131b24cc9592740c50c7984d94740c314a396721c40d1327a4bd1750439c4bd171493124bd0529a30a2a47d0d215e5bc819132ca4cc5251524ec088b88b97d2ca6f4629252da514a11ceb083e93325645492aa225e44c9392b22aa08978f320a2c640c8791524e25e25e828da5794124539)))
(br 137
(br 91 (k 7 15 0x20a25e514a09692c6414938fa15e4bc2bd012a45194b21e26649c678bb0870aa19cf30cb27626a33cce975504b68f323e5f4154a58cf15a889331a460a421e642c74860889101272484a5a9e242c296115f28a4048f92f21c22c908c51024d97627247c26d632bd17) (br 103 (k 7 19 0x5349195117d2766b4c29954848a8d907d15261c6891758c454b792111761cbb1ee0e6485330f3272878d696122a534b19412660a24ec595112b4244589612c62148a93f152828d91210b116520a9fb921ec998e6204a589c88515253440975282484bb13f2167b90f1a45949f8f710f5442665e468a828a93d20a0bb37e52d174e44fca89d2a2845cad20a3645d93513b1b25149aa1e5052f) (k 8 21 0x1c329a242889272161ca4450514b0891829e8c525e40421cb789140c4846290110e4e51f45c2b42443eb662422a4588ad1a44e54518240c2c447c9e99d182514a08872ec57cba94b2de47d032168b99636c4ec4995f32e1ecab96f0552de404b127230a4e4569454f45049785693f4f51720a1365143996f1654152709b32e5bc82a2a4cc54c3496b28a2ce54c8893f1b21ed2327640c3a49099726a5048f9331b29384e54f2be534a285889f23e58490b5a1b61cca2a7e27281a2e65821c429531969188fa2e3a44d414c9f126cf8c093d2a647c27c3b86f306888a28a893d2c24383393e918d635640ca1987135136585111613a5052ecaf13b25e4f44cd011d24e50f0db1b2798478e51d221449840a42514858c11964ecf7)))
(br 147 (br 87 (k 7 16 0x484819612725685504fa0616e2a9760aa7b84d9de2c671c9d890a461452be4d5411d2da8c185315250c674b69452f25949f87548c2914527e4d49289a9814847495a43c4850336c6c8518ef15a0ac5d87b1b60fa26c6d9230f7052c49411de9092509b09f18a2849189b1549989f8a125656a2a364e715f1426f46d9451222dc59cbe8b712327c5884496f5dc48cbb93531249575276585211d236505) (k 8 18 0xb718f1a23950720628a40c204b393e23cbb1ee1ee47c9c9031b23a4728484ab8e911e9190323e5acbb11f2723a4b08bb1465ba0a11f404688d92827988185528a56c6283b8a34548f8cb1b22b4e721e13e13e3453928229c14c37a860d2628a48a71ce2843795240c879b63bc28a40c5f20e23c879051de13320a484ef2de2067390b36c4fc858770f32ec829230fe364a70e71e648c2782b48291e4590f08f21e5bc339ca5b9362160828f61cc3186d0ca4486f36c23ca11de26c484a190309f21e1bc5189b1de3a49c9b6588c50f313f20642c799824d440c3789f36ca710316704917c47a4626a1d468a163cc4ac4f90323e828ef2ec91)) (br 87 (br 162 (k 8 18 0x40c928c08cf15a2922649d8f7302808b38cf30654541149276959250a49512ce3dd3524a2ce33c7b925504e74545aca08ad9962dc738ad1de36460c549812825bc5a4a489119639cc49392828a8a099e6d8818a694f2be0d62a4bb126a096919e4e46ca5e3425853d45c4044bd032a258c51a3e4cc40c344678a126628c978f75047788b81f0f25844548ba829c8d948c36c5b8230f62a4be9753125949788b91503e9c8d91d21764e44f92f1b23a49192247c33c658a31264ec289151b65d46c9235444f4918f71b2624b28e908a3949a95158505) (br 157 (br 129 (k 7 13 0x1632de624594ad85343c588a30691225b4b29754bc544b294f0a88a3484625495d453c838a11362a5410492c4584a894d28248d0118a0564d48b92556c6149a95a738ad8e925639c48c958d11ca24cb113658c8796526a494ef) (k 8 23 0x50cc18931051d240460d87126ab8a311743c48c8090f3dc33caa9252924d4c990f1ee59428420a2a292454a91495b46aca48f73260824949eb2a6a4b683d953326278a49152a451b0eba87b8a92924048396322245c36c8a8551263ddb3504524959171de6c86d89314621e54c36c3d92322e65a2a4889086b2d258459d412ca32ca987b20e3949291f16e3bc6788a89091534436c399214d4a9a2215241ce71a72d650c499931968b90f56c45cba8f72de3a4284c7a922a45d49e96f16263ca98b7a923dd4114113d282e49b9306524405430cf2c257c9e95b1de4148088891733e1ac828e71de4054311f54c91ac620241456c505230a654ca19b6153414c194332c654933dd2118535224c748c2935404889050a10b7404738d920e414a915b24a778829caab8a48852023948f8b49852928a8a943c690731ce5d4a88a1ade36c314a99432a52f)) (k 8 18 0x9f20a1cc818e705336c688a30b6965202819534bc0d233c5ba221ee33d2f1631633068095b1ee33d3510330657c678a314119e9785220e40cc097531261444481a6a568b1903266778429492722a6999032a25bd054842dc3a8a0aa63647296529a4d4504aa93529a59499a0615240cde9812663649ea0a0cb1b640d0517633c3149e8cf8d93022ec6d6644cca093d1995b44bc658a32da2845893340c3bd81176908d14446043e89a9931a4ad8b71b24bd0148c176176284c6a46b78808bb2b6b18628b717654c365634e433c1cccb1b658c504908db2c6ad87f4fc534a09351633261cc498ad27e8093920a36d0345c2842c8d10bb136c185b5951774d52109f196518658871a2654a087526a142344199030e624c4d87b2c451b3e3a47b8838570f62dc518908e933c7b8748a093d0d23a4590a90a44d9ce5680d2658b116e4f8ca98140c548914151515327a36c2c4748cb1b62b68196345d0f))) (k 6 13 0x16f2561cca992f1e622e52c2191620e21ca320629c1ac47851a5e14622ca70be3bce716512654c738f314648cb70548b11cc45925246484cf)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1 (Nat.shiftLeft 1 71), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2) :=
(br 87
(br 109
(br 123 (k 7 20 0x5146893b16318910e48c7b31e27248d530c18854ed01484a08484ba989282524b79530a650c604ba9632aa2ea5b5a748c498d2152614a494316254c9119a0ae63cd71651ce58ca08aea465fcb7a8a3d51525e2924e47293528a09121c2ba2a4cd0f) (br 128 (k 8 16 0x56422445c930ae2294d11a126544909c502a5346688711a33e48cae8aca7a534888eaaa8ac8a313f12145c7319a27a334a6aba1a257448c5692f48465282ba8a89412ae48c9f95d59455c48c299872b629e8b93f21eae84fd1725e48c4fd130fa54a6a22e312554ab96f2ca5052328624c58c6bcad9331263996535c43d130b10ea444518b312644c9994114312628c899332242396524666a2a3020e62344997b0ae302cd9411ce8b8b787b16628ca1a5e4cd45) (k 8 25 0x8d28269c908f51ce574779592a65348790524a13221c4d87b19656c54cad85722e50c9193f22c614bb9652aa5448b8f528a4fc8990f32e62cad8adaa63983d88718226448cabab632ca1ac610e43c2b90527e5183d95d2a648c4c88d21e4153315b34644ca195711643c35c689132da3d41cd1732c19a3d4d393f5949195d2a6415331d44fc3987395d2a6415330ad10e35c0f1212668991724d1525e2ae244458a921e4e4b186885088915260446a6a4947ab1227243c749215741ea4d47529a4ec8990f2ba495510b1a2e43c444a88d49223a88d0a909b26a50c750730ea4699a33a61ca89ea24c89a2a22a3d4a092329a57487a6622e24c999de5889192f09914624c4ec4693506224cd74548283c8b191632c49a2e27a414b09332cca7)))
(br 115 (k 8 16 0x26648c8499b2021f4888cd1112a61ac6694160c4546ac3e8b187ea093520228d5f11511554c9e8a72c632e759271533dd3b1633064f4bd8a72023641987345c14454c871335240bc588d74d422a2c44c916514bda022462649da0e4241b24983f15f29e56c53ac613622c1f8ad3ad172a44049787d0b6a2a42445cad24c244da9332a62c621d17135444849b2312484a29011b22b4a49350992822443aa2a7b89c95124242445d612220ea234ac9094f4a72cc24a29c1f95d1b28392305d14e365171ee72850ca9a1244458c889624ccef) (br 139 (br 91 (k 7 15 0x1211811ea588a793b22243d5b2c621e484ae93929e24261ceb45456cc98f51de8f88a94520a334514469963bc0a42e86d2de10c3d45143d1ac828a284f32c7786614c4e45d9451211d311626c178a68a9d69188a91f20219a58854c8793928a5d92323e778d124c2c4c39393265145146ba0247d13) (k 8 18 0x358d92724947a8358911161b46892f43c778978f53ac8f8d71252de28a3d44320a0d629c5895b23e454cb29e14c7788a95323e2824848a88b0fe26c533ac9fa462f635c7a91527ea18609391b251451490959246b78a29530b11cab799647c6045888b1ea2468f9533ac9f8d744c3bc568c191314e4048a91a26447c899d64fcb31451a219a10c405451663455f19724644c5998d07356ca2a9e0d6604ae8cd1ea51427aa091136458ca2ab62224851f5ec50c68983166878358a19131cc1cc5395b1a247cc19435ecc399614c394548431622fa494ad97632c11a5d93b2cceb0b10e67790e2265ec878878c111a598891623444e4e295d1825243596d1052eca0841443454344b13ac7489199327210c469530e2444484669762763ac8f95b2f65882c56f2226c888a1e778a711511a54c9786d4359610f2c988d25eb78669de44c9f8eb35c93)) (br 136 (k 6 10 0x20a344438d912607624c469661762463d85721e2a65eca491326a5b99614e6b88796316255c39882921276849391b235cef) (br 130 (k 8 17 0x165162454455211a255c8491f19629c32c7589e91f16632cd39150dc1f9071ae29235ca715733e7ba7612148c848b127a494898d74bc152758b11764fc8a8a713f0a6688728d142463ca98d11522cc8a8758d232c53a421ee12122a2c46b3ac6887314523e658a316629d3b14528644c2ec549792ca4f489854962494eb4bc871211822c43e8890909522c4eb27e19a62ca28b11a24ec9290917627648d1f13b484ef1ae4988f87b22a484588430cb1211d663c535dc1ac6696507b1620cda313b27a47cef48c978584ab93b24ab28b113b63c9792644cb7) (k 7 15 0x22c4d4729212be24289b46212484728a925e2c4afaa615247c214218d64fc3947b946438a983f13d4fc2644393b2a4930249252a47286892f28a0f42c4468a91cc7708d22a07a8096615222a334278a90d29092508515249459833574290d62a62cc668c11622a4932ec4248988a98f1122c45390e3949f854c234b326a3943590e8f9962b24940863a8ad27606624cc69592a52105f0ae5643b92f2a62c4148cb07e2b4d110911647c589ca5b8ef))))))
(br 93
(br 117 (k 6 14 0x2fe3bc608a19094bc899271151de5dc979632265b8a494b2422cc338e5226454b1849ab632c24d1f45c3465ed21136394454af9391968b82185f16215c58c3b9462ea484933dd23) (br 132 (k 7 12 0x3dc8791123e27a43c9c92f12f54c889a209f57c27d530d22a22a25d4a10ea9192f1052aa1165b84587733c53a22908688a111a1f44387a91f0a64ccb714e72858c5b99f2ee2cd1f24e2be50d2f28219e47c4d8a1a5e889de2424bd07) (br 122 (k 7 16 0x9a89a9632c4728c1044c538ce33244cc115d05d19a6ad152b260d6309f3163cca2ade8b86c85b88713e305070b128a8b9ca26619e4cc3f8f328aae9a2a08344cf0a23cc8aaa228e54ca290b2de58c6894124e0d118250517455491411a23cc679152929c82c466a1e21ca591310f13e5453513d07d10c3388734429247c8b14e19c4f8c11ad11) (k 8 18 0x5bc658a5a8e42c8088094b2de305112c60ce21c1b4bb8908fa21d5f1054cd1f0310860ea26c43a421361364058745cb7048849886a899e162534448e50695949a8caa3e2844d4a38e542cf721e1623648f86d14216247c508730b21b4c109b10a47c5091619c538268b720e27a404524219631821fc810ce22c9b14216e53a423dc518459052ba1fc22c079022ca55c194398491dc8d081086364268b795723e1b23e84d0ba489622ba4990f0611824145889110a7b8a307511a5396625e524998b28a14942c42986516e2cd1f0891662c4284499368b90f3bccd0872262265b8ef16527a4d46c90129a50458d1321e7982e9131363cc5b8a28cd10a4156510755c65a461022846c8728e9654af8899e61363450542d27))))
(br 91 (k 8 18 0x22e29c8a8f2404848848d1162404a92a210a26c848b13943bc599821ae1624d8e714e1a43cc56927102214b313327226c919093bc33c9922e21e55c289212961844cc2e90919a3d4a704086329c7a85a0d229c4b0650f2174668a71ea3447d15727649c739131ea5889198733ca91490c64cc888f520a0cd0da1f43aa42738b31de6086086915212c3e8a711f1de39caf9332c4e522c0ca4d4569ce1e6658930e714524a348d74244bc589ea17c4548092726a4245888293929e48c538ad0f61ae49a4243c53c679330be5985985f0d68b99a1522644ccb29261ec1523d89339c2f8b33041421f42f9ea728fe18241c59492a0a44c1fcc093b20e49c899051071ca22c22d135444e4839131ce999621660be2c4a90a92722c44845489912c3489b22c2c47904c8cb28a458f55451513b24e4cc515150c12b25541fc49a6a33523404eb) (br 103 (k 8 20 0xda2b25e4310f22427795d15d2c4444ab9132cc538929211ae42c42ca98cb28239d09226548779b212635c658859054246882a50526a42c6b8ef2ca3d4888631b2344ad09110a2964085d15224c468730cd222365092cc45c918f32be1ac3982ba221a4344f5196588b29411e639c839151624444549f879212494a09232cc4548292327e1e4928d721624a505092a5331fc57cc68f3302584a09352022868b92312120245c9184527a8f88b9ce22a494858659612023649e8a1a9614c73a2e6b8c39574ec39ca093b21649426499a46848ab83fa220c46c9092761e4408e70ba19a5387b0cd0cd1ec379520ba3a4992cc4484f40fc348590baa7a220ba50c799b247c24255c7992515c6d91f52c454918e72229988b84f91526a6c8d13d40ee6d8f51b29d962458a98630e64cc9790b12f20a20a9190b42454c9d92144c42424c829664042cc604a889915a2c5354542149d8f544c7799a364f7) (br 107 (br 86 (k 7 12 0x39c5489310236c99a2a22e858879113640cd22c7988145c3d8548f348422ca08cd2226d94e15236493839ca924e214448a11b24585493525e2144590b1b27b93e2224fcae8f30a0a6a494978f736c1e60b54113e5648492f484a3) (k 8 19 0x69242624c09090ca4d46687d0849652142148488b2ae4ed0b1ac24242cf31323f8ba8ac9952ca404790f32669f90924c43cd909310e51c9a93b2024243dc4549290f24c979b626653c4d9e6518848790e64fc358d924e26c8b8858db22c9f13f0fe4cc7989e94b21e3cc9992722a614a78a336449c3c90942c44ca497b2a636cf732c4cc9390f2422428484d4a28811225e49c9472168a90f6144cc505252124fc1640e99326640484a4249c97833a2e9e94e26a6049e8b193f1d649ca38f72664bd491424e48a9093d445c889451ea3344687514720a5749286689f0911b627c49a8244c849012221ee8292f48436d3f28c4144092f0e710f32c49a2e2420661e4408730f60e47b8ca4f94e24e1b43e89d94139c978979b6424928a09952aa4952127e1962344990f1d68b9523bcc1)) (br 109 (k 7 18 0x3042c46094b22c2de484b19ce41ca30a98e6304298671e622c43c8a8b130e30445a6625e4049992513b34658c48d6f31e57c99899893444e720a1622145093b41ca30b111522e494589264cc778572cc4fc339172665385093b1265248090f25e41cf7334264928539611a255c3a8892822c49294b27e8389988b1ee54c9f89120e3449c8a92928a8ce94b0d629c3492f44439d173d44d49c91526645d13) (br 101 (k 8 17 0x1ca3a4ac8d111f1ce48d5f0c11ee9d8f30b31623043a8d94542c41f89f43c2c4448c122e24c60c588a92767b89ca1e8985387f1ee4cc258d90f627c42ca98730d22844f5211211f4c112313e484a986b12650447ce71234ec484538909531cc3ea0a54a1224a49c9186b1ee21245c688c113b24a4e48493322a48c608d621e8988598326a7b95213e2449a95f26639c549270fe3dc6896226a1b44285d1621d449c878b11a24447328cf50e723e27c338731ee1ca4686c88d0fa5890e2a6524498a11521823942448a8a91ca56c4f0ce8b9330b342416221d212725248494d08a88b24e28c58a76829133dceb) (k 8 19 0x9393b16224c54c488ad13e49cb1977276848d921e45c4bc4d8b144423e4bcd911f1b24bc3e9252a24450b1252c421e49cd927626c5891107f136499de7983a8851b22da485151ca0751623a4b0a6a524504aa8712f21b25b54f4549112f10e3dc1cc998933bc9089d946141364e5424654c192107a444808d92121e419c2b90921c588338a30aed98929015149789326ce703923e26c5693d2ae504a28a09211412a67b8b10b15b4a2a2a27647ca28e524a848978b1276829130731261263388709308e1ccef45ceb1392924448b84d4568bda0e5491733420ebe8a91ca3d456a1229a3dc4853d043a7a938cd2cca7))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1 (Nat.shiftLeft 1 43), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2) :=
(br 93
(br 80
(br 137 (k 7 17 0x5049093d32626a4e4908c14449789094740c658f50730b21dc4699b1ca2ca4049e88511a4f8af96920a5144e4469b248ca190112f22240490ade40d170cb2820b4299430de9395e3cc42c7990528a54c234454939a29a8798c1484b707515e7b90f) (br 122 (k 6 14 0x24e454818a70ea2bca688a9452069c84f8e542429c4583193e85846909116454e708b30614668851a6a888f316f1e640c3351528a27a52c8a94144517) (br 132 (k 7 15 0x1ca53c6099d10a1ca9394517f2de57d470a22a657c3a8e51a2858628738ea4e43dd4524a28a3dc53cd58772563dcb08eaa08cd48c4949193d12357c85a5e1663bc214998998c51d5211a2888428a1ade10a4f4b79451b23789193312f26c3f8a293d2bcb713915e4ccc09253bc6049c94527a24c858cb3dc4e4af8b721652d27414414a79451a2272154409811b22ccae9411ce938ef22243d4d) (k 8 17 0x40c3cc8b1ca42c5182f8812dc8789f14d2ca42c3fa0a1ce7784590f2061bc42c4585527c454598a32ea738ef0771ce1bca19051de7b92226648c48d1709f0a654c5b9330b748d8308d06917448a7a0bda6a5bcab8b726648d5d0b722e77a4215b20245c552ba3652f1d23dc364b793920a56c9e8739172828a85353928245c3dda727a9190f13d4954508195f48c4f94d1772861bc909572d62425ba0a43d272bc22c429651212c2154a896528a1e8af1663dc1dc978b314e49c8390f534778498f7256454a292724642d0513520a084b59250b120240c828d94bc918428ce27a14cb592f0c113622c77053204e71de29c83a2e2de4149090f1825444d4b290b24a49ce73cccd))))
(br 66 (k 8 16 0x8984590948450d1733c818e510321e4248892f3bc0ee3f893a0e1ac5b92f21e4248998a1de18c3450924419e388c50a22061547788d24c689051030fa0fa369051362ee50c2e83113622e0c44d8330762a81b41d90e0c55d3444144d95f2824443b8e73bc912bc21c8b8978e217441cca8f729a3d4a488994919e0e45d1d214d0baa88e96346c8fa24e43c8b96b20e1de292829171749b10b04a5348881b8af1164448787321c28240c9091115e89a2e18cc516512311743c5b8ee0af44c3384091333c0d86311324e4393624242ccb2349f0f51961ac4d8858f320a40c4d9222dc39479903314a3) (br 88 (br 72 (k 6 12 0x14f15e1fc2089f3041547a841174bc8ba9464d433c3bc79a4e4443047ba263acb312527239c798411ee312534a09110aa1b4c10ba3d47d) (k 8 19 0x1162345447a91511a2a88b9de51c3443e8611142343e9250d625e33c8b9de9089091320e234e518322e4bca68cf30e4086892124e3941f4ba8d222639cbaa5e61c414889131ca45c533cc534928f319e3bc879112263d444c298e720e3bc4304324e3ac544d10c6ba88191729e21c2788d0de3bce508b8511dc4687d1570de2795e3887a95921e39c888978378c23cc7291a0d233c778979211de1a43b95e0ee1a4611f44096e1de1bc839170e51161f4a695e414c115526a10214c9b1de43c7b88289b2dc32c8390522e3041bcf71de2dceb0f744c22e21d350e9414928d10d126caf10712526a43c6591640c689ea4989191524e36e5d4cd1ea3943d4758659ce49d0721e1ce2ccf716e518608a31ca22c5b90f1ee0da1232ca404908ef4d4998d91f41b43985b92f1542e87144caf0aa8fa1741b23dc7d1361550549c1b25d488895aa23dc7d3d49f)) (br 72 (br 81 (k 6 11 0x20a31443c8890527c4d8b30de3045d48392f2124447a90f29c7b815460a061b43184f12f21257cb78a72cce7) (k 8 19 0x8722e1fc1c4ef1e644c40c458f71820e2848e924e5246888b8552ba1b49a83e9491749e8c13d49f0e90ba19e44449aae0e20921d429126978b589325e2342f86d0ee1c445c9e95d0da4d4888f720a4bc3b8ea298888c11510de234524b08a79615549284d2a224cc14847487102d20a3687b8e94d47d03f927292828f516621c2b24bc8190f574778e2688749051571b4a1985292484c52bc1f45648b9332860548b09e2cc2184f8af19e2cc7786220a4f4778848551a4818f53442bc4f4679333bc27c848cf25e35a4230e33c33d512124084084f16661ca89111a21a27a8533cc45c828ab905206364889de0ba454a194d05d414af3041ac3a8778c13343bc3e8eb1131de2cc365750ee2a83595e9a82e90328a454848f5226688e24d87391715e61c7992f28a1162bc7a8da15e9088190242445418c4f9271e690893a060f33d4579451024851730427c818cd21e4bc738af3a4a7)) (k 8 20 0x39c5185b83b965242455490e241c499031b24d8879092be4bca70cb1091943693e1021a4ab8d92064443942a88b0cd19c0092f2962de3b9ce41c39c888729211de798879130de4bc3386b1d4b710f1ce4383888b2122ea544849ce134349131b23121ac6c9ea678898e516b16622c778671450e219d012862ba8aa2e226154668670e23a85bc711b26795e09e2dc318b30fe3dc1c44842a8d91363bd170ce579262964f4859032022dc7b90f19e1ca242278871510d922a808c15144cc8a95127244444460921624878590e28995e18c3643952f24a42c88a120d236436887032154889ea226484318f72ce17426c8b16e42d2727c24ea68f30ce32c7a8cd02f1362f639c178cb41c9390f1ee4384096e1961cc358b327c3f9460ce2cc4595f21e22243d091331461848186f2ee394af89f3d442caf92313e93890887111242658672025794e468c5)))))
(br 87
(br 139
(br 117 (k 6 13 0x1052ba39c978f509e2462cc24a49ab622cc50d11de64c928bd91324625e1f49315a2646b16622ca4a3e2b648c8f8ad1d24145884d9532fa59c3b82e9491362b44c8711a259ad624659cb58ce8a8cb) (br 159 (k 6 10 0x394e711536c6b8358e51a270c678db0fc24c2cc4996b36c6b8ce44c40cae8d715d2da3d55b1b24e45248893932a4847a8b145543) (k 8 20 0x4e45157b0ef19a3943987706639c514bd8d113e49a461a210c828cd2ee53c33c4d8e65984d86b0a6073234a29011212c4db12635d131452b61ce2cd831452f640488a26978898cd2ba56c284c195b3bc8a8a787339c14c8f8d11623347392f01918a214398669de56c8a9ae49b260732343b819c358b114c9f0158f510a35867086918a714f0ea44cb332c56cbd94f25e1ae3a4668b125ec988b14525e3bc4bcd750c4f49789b0f54555343c35c388771a22cc338db13528243c6b8d12da4e4a49452a632660cb782e96235ca293e3d463c4390f29ccb0f52ba5b48795328a57d431211622849c88515d2726b8e71111ce2c474ab6514898b3314978b78b7a26624ac92330656cae8c7a8653c64c4589f0e636c4d94335c53c0a650c931b45148b39c59a0227218aa28a747d03)))
(br 130
(br 109 (k 7 15 0xd227c438a706508a13c8988994327c5391229e674a4869244224454e92ba4e4a4a8a25654c8992535c608a10e91224844d4c196b455271de286564489510873449a8999230d227c4e491aa69089096b2ca5249c953454f7) (br 103 (k 7 13 0x1622441a43f87b15d242448b102794322a4d88b244659a22264842ca4cd232ee2ce635432a69f814c851d24592f07f08b212908c997b2921ad6f2264d4cb27c35ca703f16b3125dca985d1ee3d92f0ac8651fc4d95a29cb3) (k 8 18 0x494ce90329e16655c779033ac609430c52064946c8ef35c304bb95124a5fcc98b28958a13268aa061ee4d4928d92c2a191308193324235c58b0650c314ac8870fe2c42c53316650c4b32c2925451f0363dc5899b22218a3392b2867786594322a44c9faa64f8a70c084d96293945133206688d395918a49c7b96f2d619ca1a422ee8f89f94d1a2485111351a2266564c48c5484848b795d28a28a424e526a40d1f32c4ac728c58b113d1222c581286514604628a892626d213bceb48c1acb387b08622c778eb1360909d6458a28d72562c49f1a2498938bd99327c728d123e5188a8751621fc284c3959484728a48e53ac47c608b124277a6626a3acb5a265b89c89916622648c9289b1ee4f444909314394749392c45b8909431ee54c899351366b91f14e3452f)))
(br 136 (br 119 (k 5 10 0xb78e714221caf93d0a985340c9a9623644ac6c87316659c90a120ba16e909350f236cd7) (br 108 (k 5 10 0x1ae28c4d49993f0fa424678cd2cc6588792f12b2a64bc9a9ae4249f) (br 86 (k 7 13 0x2c22843a88914629c8083aa4232c44c9091526a1e46588713213532ccf27c62c8094f24610cb699522627e43c8992121c2141d49a8690e24d8a733cdb15325636cc091327e4d422c4999a424b30cf20236c978a31412724d51321224cd1) (k 8 19 0x26654cbd9571b61dc4f8cb0911366788f8a118240d130751b610a2444d88b33cd719a22a43c1dd574d457c8f8909130852aa4f93533cd112b14654c4986513240c4f8428992be314328cf13e4243d4af99913e5dc628bbaf24254d0d722627c84a7ac28818db08b0ea36c679ae33484a4222a2449e8f52269a8d62cc4d49095309e29e818b68f548c8988f87d202458b31a221e40c5989a9ce44c53d231a247c344b76540fc8f8cb2462dc5d48993d2d664ca990110332c8f93e1dc598d157c206a79351463d43d4db21e1dc4f8d11664bc8491323e32c870a78cb36c6882c8b6961112908d155c36c458cd2129f8b28b10f64bc488bda9e2ca62d3f26a898b333d89)))) (br 115 (k 8 14 0x4cc9395b28a9c93509119a5b4ac92512331499a4224e164a7893a6a6045bc9396b2b2554678a899719740ca1a6a1b62cd2f484a2a022b424aa98a086b10a28454c939552cc92a4225e4f4a092714e484e51de8482447594f28a598a98cd1ae51499a0624e6d8b295110110116475a824e4314508a716653d210a728229e818939b62cc7506d1b22a262585264514cf48c29c0f44886d242598938892d654cdb1452d254d0306932624248ceb20653ca9b4e29e2cc4ac8186b15a2ce598db654751b32d628ca7927326514ad895a06af8cf4d515) (br 145 (br 119 (k 5 11 0x14d1674cc534b298a47c5d4c49412f25149291f0ce4d5a70b3ab249ca285324a4d593) (k 8 19 0x61c8f8b11ee19ea98598eb4fc234488a1a7e2c4ab92736c6d46d9ca16636ca292707e1ac9f8e54f44fc4fd5123e9a8a889c9ee2aa4fc9a9511ee678c548454c658e524e24c9f88b36432c5b89f0872cc9f8db0aea8a54c668b326a44ca799e146154a295b14511328ac49574d4b696528619e5bcae93f505510a73063dc55c9a8eb2823a8b72be2821fca799e908c0921282594594508a993f504f50b1242334bc868acab68689d6515394544fca093512f2cc6688b0cd116a789093f30e22cbd9432ae30656cba93f2de44d4f12129e979331ee6d8688772de5b9770b729a57c9f93323e30e1a44543d94d47c9789b344eb24e808a087d0a22444c98103d1325148989f4fc2443148b1669084888b344344b72563945449093323e4fc9c8428752026888f9ca7584cc67a42142364e51a265a122424d4484c528240433621caf8a2af69c88a94d4051f12118a624438c18a116259d1f32c654c188736d03)) (k 7 16 0xa99932ae5bcae84f24250c424898f647cd11250e2244ae9411a247c4c8d920244cb30a32ae40ce98d1292226938ab9d724e6bc9095329e43cf714e3bc484454b088d22643cb29592ae808358ef256a48ea22613f44c589772a68a92533c49c89a9a27a514749012aa5645449a9012922450f286484ab8ab8cb96f4046788095b43c538f7534959254bcdb))))))
(br 96 (k 8 18 0x142364848918eb3dc819111261dc3bc2f91f14529a4944bc9912622c2424892f23e51a122b447c4c94d24e4948b9d67391312727c4148590f20e3bc4f87793615a4bc598ef1366691336c2b4518568e53d42b50914229211a28d210de3946d9ee2222b48491f27ccb07f1121ee1fc931092824cc979112421ee1fd1524a3d49f0db24a4bc82882a424d8878810fe1b236c45caca1e4589790b22e4f8799092223647792126cad11110536c978f30e71b6564799051ee4bc80a421b64cc3a8d924e4941d46c9112667390128e819466b8a19211463cc9393312104600c499272d60fc9784f27c43c4549310f13e4d9471461ed0313324257c938f321e42c45c8a9112461cc51887a067a90923e658b31331ea45c6688b0f317c4bcd712f0be454378d740ce729c2c4ab91f0be1a43e8a713623e24c3b8690fa26c5391628424c8989b29e54c739331d65990f09b20e4147590f23e7289f11f3bcb7) (br 91 (k 8 18 0x19e2cc779492ae0b32921a4429111326789361c898859531e63bc8f913126a585995f23e26453a4e14e52c408b31de33859835d212a64d43b84b1665688924e112144991fc878a796714b2cc2f8a59ea0852664454f26c26c7a9ce27c8784990f0e72824cc799114842f92f12120a3149393e6b94629219c8487918a48c4288d15a32c2349789920a334899092cc2424cce721254c898a891520251c3487f35661c9094d48c48434891891a562cc7f0deaf916246334b78b12ae424ef3ac42c798f50f52c46286292720a4c8628691360c648cf5214518589053ace5) (br 86 (k 8 21 0x24629ca58f71ea42c3984d8a712f216444f536c7989596f0e64fc829271ee20a4d47ba8e5ac4ccc194f1834144d50f36c36d2f1e66b8938f71b63cc4d966216444279830de4bc424b339c1cc4384fc8a9b619c4584f1de6b90114f0de4cc3b9051e64bc87839d1535ca303b1261d4378670f24bc35c9a90b2424149391f22c64ca5a2e43c3994e3dc40425e849573bc888a322e5982793f1025d4848ef1661dc48cb290b22a3d4739110b345c3cc859232ca2cc7a9114cc7f1112ea45d0f1321b43c88914e3dccf33452c8490b14e43c7b83c897899444438cb24627e2146599e4f84f9231ee264899331963cc2643689b1264bce72cc2ae3348b0e64cc7b92721e7789a91128219e668a08cf3d489a2e6c8458f715714128c8492f39c39c8b9ae1ee414398d71172345199648ceb) (br 88 (k 8 16 0xd91ca738f313e29c27c29c739ca3dc3e8f336c1c44bca31de43c7b82990522e4f48f8f71b61dcb312724660c3d92f22e25e534af87508b14622e40d59174249ce43c5994e668318f31ee27c6891111522e27e889271ee1fce71b27a9131330f32663d4878fe1ea14ca59161021ea3d90f2441ec2490f29c7b88b85326a3bc7a913364cf13d13348ca08f72a21fc7991324e14e3dc7387391113e7a90f0f744ca332c3dc4542f91f22e24c489ce10720a48ca332ceb) (k 8 19 0x40c3d88b10e3944f8cb0fa2646c85844f89b40c3992b21e4bc79927091282534a38f325e264a335c28c908e542440c6291f22a1b23148f8ce1b613c3391f3dc47c6d94e2924f87f0d93bc64c798ef0cb1de4148fa061b28a90121c3146c85f1223bc9b13311623e22ca59052224953f0fe49c504979de32c958858cb25e4143f89f1de7289f8f724a49c9087ba5e2965fc93a3e32c4f94684826ccf25e40c45a2629a1bc8f88727a45c3cc8b9b21d447c848db1b21dc859ee28c5384583da223642343d94e47c7b99e6683c88d2ce4f49089b11512f2428f9332447288f90128c4549093511a4bc2449088d24e454a3165196829ee1fc45c8f88b13640cef3acb3)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).1 (Nat.shiftLeft 1 57), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).2) :=
(br 93
(br 103 (k 8 15 0x15e11c3780324628a42c879e60a6838848d929222e39caf4bc204598d10550d6204458ba3ccb10ef0d11c4344898cd1de18c852243d43f8a196310c4590920e121174749624884389a9235144bd090550d61c440a260e27a83f94525e20e34509116488388e72261243688b10e1a4408911511a23642e8691227a9624f84f8af1e615119a424839363cc85196498438d120a2465049098920245c4852f196a7821ca18470d232c2995e3dd1311324a42c839411ce48c7792f424a9) (br 121 (k 6 13 0x888b78b188b10e5889b1174845199a40448491a4e1362beb387711643c1d43788711221e54843927394f525e5389096f24a4148788b93624243d2722277913) (br 139 (k 8 15 0x25e5ec5749c90f54c9188388396b4856306711a224658bd8531969e89313d2de36460a0a33643c499434bd4506710a22c438930810de19c458459621164d8af39c50c3655b16626c26c59a7a5bcef14329c21c3b8af41ccd09f14e1430ce21ca293e29c32ca19452bcb783390714e27cad96f58d4114b0c14f4a194126a42cb7a92292296458d10a7296ad89f10f29624c91a7a889ea1ca4e4a194b2ea58cb791125e3d44e49796920a51424cd9202126b79632bd131150fe4bc9c94b34664c919072b63bceb) (br 130 (k 7 15 0x850de12c5388711224c22453ade55c1964bd091221622a4598773ac85837893216669ee07f18c5946c868a862ca14c6cabe28c9f0f742d2708715e27a4e4b28d91a24d42f95f27c858eb1263350712b2a6494a28339262ee4444f84994b424a2a5e49cef) (br 133 (k 5 13 0x691821fc3dc539ca3444946c911152524689091ee14e48c838f749c9785999a44d5f) (br 136 (k 6 11 0x1821ac99a420c621ca19091464f8438911365984384387d27c73a5e29a6550f1a218a4ac9795309f2864ac4995e534ef) (k 8 18 0x334938ab9ee2cc50c468670d6578978af29c22c3b83b88725e0be408553dc931651464bc4850715e2ba2042a98f1464bc509011b229c4bcbd8f541c4248392b1ca22c688a2a688385988d2bc358d91ea0925390e4f82c4438538871a29386892b42490a0e2123d4499650f521c4254d07529a09c5f1d67b8c60ea594578a48d2394394a98fe5149583f89f15e1961fc518eb4849590724a9a9230af2a62cc29d090ee97832c6928a1fc19c909270fe3ad0109f15e27a3487296b13e3fa0e4245745787f0e515e3d474a0e2662bc458b30b348c92a123bc7565453cb1925163524838ef2a64ac809450853b25d4728658a31ee5ac43a4e3d4a2a1234664c758cd24250c9592514341ca98cb4d44246687524a2cc8392b4bd5f05188d1d65bc999ca49c608910af256838ef2924d480a9a7390f)))))))
(br 87
(br 119
(k 7 13 0xa98e7151282334c9a4635c87822499a4249c21c10e4f53b485110a110e40c9d93324e494e71112de21c4454348cc522e1264cc424a989f27a4d487923222c984f93312322e4449350c2124ed1119a43d57364514af9632b214ca898f1a229e5bc6b54313b312aba422be4ccd698f2ae62493a1243cf7)
(br 101
(k 7 15 0x344548a72de2cc4842994514e2cc5190e44428c9988720a2a41dcb10d628434e41454a2a54c5990f2667b9b6212494539451ae21c4489a959272584a892521e1c4484898d716222ca9266414db2226785087521e5bc2186b15220621c379623641a4a98430a62cc878d707e1bc459071126781bd032de3645993d29d17)
(br 115
(br 108 (k 6 12 0x13b24a48c4052b1632f25046694914649d350a913e454a489294624d0716326a39445a2e14e24c8b89f16688828c979ca44509) (br 174 (k 8 17 0x4949a8a796d2b23349289d8753144ac91a669089a97f29e19e18a9d9552fa1423a43384f4d52128a8084f953166164234a928a2aa51455c93ad25457d18120654c929515946d4938b112640c9989e93312640c2024d8aa54d95093604a284f8a11167aa8210e2a4a28b7a7633c604aa92729e8082249989b0fe9394f484bc8c996d29ea8a4630219c5194512629c6783689b08913d57cc78863a4338d254d354543144984d8a10d61fc6093e26a4549d94125e304a91ca838be975286564a095524a2f2544c997b24aa98939254fc72a1220e14254ce927e14e285490b0a8629cc988b0892b2514508a710306da109e808749411122c4cf1411825ec838a716f2cc979534f517) (br 196 (k 8 18 0x19e24c5886b0ca1f4124588a1314518588f710a28c9283e92611a6548b8a10fa1d89b09327cdb1632a64943592720624a3dc3f18a0d6284608a7126ab8538890ea234498f6458808a313622c6282989f33c539662223923043d8534840a4bfa0645c484a49030ca154458b119e1ac498888b10fe2647d27c51822c6b0851ee5087d36c3dc5092b0aa29c2093d2cc590a31421f44d8298a10920fc359161624f8508a72cca9a6a2021152cc3e92f28a6784d88b10e538838a122a628b102e91528a598848fa13e2843e8fe10a22c4398a0fa304b10fca9) (br 53 (k 7 14 0x838a31420e21e44c8a31264f8bf92509b2de8a858af613e5ec5888092f16227c3eade9193d11112f40cbd93f54c7b8455574ccdb0a718a3dce51151ee40c57c8b97713522248cdd95312b3dd7f14c4aca68959324d44d8cf14e2123dc67aa64cc2649355c8b) (k 8 19 0x1232c624245c7293d1524d8c516626a4449190120622445c808e51621ec3a93628c7f0db1162cc8184fa42594a48808a92920ea9092b504839252b22062845990118a91a660a31b62cd152667b8d696725e3d43147a94131a889450c5534534978cf27645c9294561457c589250934546791720e08b2841d8c10b227c5986510a20245c4592f2257d1432a6544b683a88b2a62a2998cf53c66a22908b78cf20245c5987d14222a9388aa763d453c6793b25e45c46afa5146d13b19e58c4446055128a8086b9b12d253ca094545493828c389691d229ea0a2a7ba6a22e3dce50b324636c729352a60f73343f8498a75141b62cc4fa2ad390e202202978b114629cb789f14127254481897959405211ee26a54c9592118a27c508b314e8a92557c16641c9294e11628cf72a69d88389319324658c1a87f12669d010ce8bb3e2a909)))))
(br 107 (k 8 19 0xa307b09217c4587f0ba1e43e8a22844c83e8a11b23150512128640c3d91313327c27c7b903415530ad11a15a15a5043889f11a284ad8d2af94d13254c0fc4c94d03f59454c751ea4049a8b282287b14658d5f13e235154442264989f0a313e54c959152d67ba0a6d88292507910a1fc8490518a2641c49aa4a2349f20213e29c26ca18a713e13e56a822865ec2b47b86d13e315534143021b4894d52133c5bc9e9011263648188b0ce2b65aca09b68b82787121e54ca494124255c30ab793514653c4da02272284519213dc28ca18c51ee2849f4bc0fc678991591b224c9e9132a61b664c5324250444c4686b27a3646709b22a3d54345c2a63dcdb141242424934bca9) (br 109 (br 123 (k 7 15 0x24e564a89451a230427c548a31821a52113b4041a259d45089414604588b38b1282aba762420a2404991522c42246086b15a48480afe2823da461122b43a96d0b12d25252710511aa28f528c4ac7a92615a4ecb68d11ea56d530cd24e59a2a2a63345449e8a336624ca9a7613233c668a482994528cad8932a69da2a5649c89da5e4cd0f) (br 103 (k 7 15 0xb30da0891264cd415145886891521e4cc548d2292494899212824444ed0f14c4f4448b322624a4c8b1856234298935ac4e4589114bc22c448990ba2b6264a28908995656316654c494bd8a292516654d575ac444878b32a621e21e44499162ab8a6272514a889caae48c40413691a22484a4ade5752f1dc3d8878d12f621e44c3b13e116ab8a28a095b4048291112543c5312520a09eb18f6438515132821a4589a724658d17) (k 8 17 0x12654c6895b03a8b35ac4986b0a6505172262be0ca675212f25a47489d97d26a5a468ab6414a486895b1d52716b21e4bc4845683b146264ae82f1a216444caa8850850cc519151dd6f12f1752262aa235172ca45417ade3a8d388893b2b2484ab92313d22e40c919215bcada5e43c6b17b29e0ce8886d24255c5ecab9152b68792b10e1214bc8a95d21e21c1f94f2b64fcb5a2e49a020a91f46889b0b79d21c40cc9b14627c770ea2425ac4bd3d2b648cb191545cb10b12725244c94129a2a669ca6a1e40533))) (k 8 21 0xaa4246287d11227a514a887f2821c42f88b1452124c8a29152265449f2cc498ae86b0ca2344c8808750721043888b16327c4c97b16309622cab8565989321c2145691331e28a688590da04c2783f84687e1530f2468870410f221c995acb311c44c9086911a2cc4d4a995907f4855713b24a55c4c88b226298ee29c54cce87f13e26a4da0e30a3449a8c51122a4334b1042aa2364668e92722c51509b1122cc4fc870ee898669351522c52509b0b12de2259d0cd2123484f8b11123fa428285990f07b2644489a92107614c771260fe14c4c8109662c44708916653a2221e44c494848829131c443d351622a5531512221acae90520e50454a925bc212524f72f644429c4d8a995222449aae90a5e2261a4468b311262c224a78b32d62980d89913e0ac219132222b6234b3a1e2c4d597b2a697824d2f29c07748cb592f0a6b797b27a27c498d141d17))))))
(br 103 (br 108 (k 6 12 0x1352a24544f9092923bc8887a9ab2868b89d89c9090994948a9112cc24c4f49a9493d46ba2e2164eca943c4949191315a2c477a661522c427c7a89348c998a9a263bcf7) (k 8 20 0x24a48454c8b8932863cd3f1172a655ca193512632c798fe22a485330852724549992543c978859ee37659cac93d2824bc929212ea9d92315505f2b6628e72764bc1fc598f710e29c4986295b22ca285f1790ca514e72769192521e8489f90526a48c9793b0b30a66746b8f732d1310733a484998db11614c4d440a5e2c2404408ae8811111bc3ba662221ec209012769084087f45c5949d9de5685887f292264484458350ca7387b2a45ec879533325d4ae93525e22a7b840a424243f8978f7246778daa2e0f2424978d71ee1b44cc9090925e6049d8979ee5684d90f1b613c2f8791ec3dcc090924a1dc489325488b24c1eca090b21e4bc9193522e0b10aa6dc7b1123a48b29c2c42a88727622c5390b20a15221c489051c4748ad0751224bc55c3b93b2b48505d0a60f64ccad25e0fe1948b95b25e4887710e29d112cccd)) (br 107 (br 98 (k 5 9 0x39c658458929012124d8cb42c798978a1a163cc6c8a320653889) (br 84 (k 7 16 0x3dc4c90125e2c253c958539214d4978a085183513e24c368852029092f2124389939c4249294124e404a192f14b22649c1c93e09e5387b9132a649c4594312532c53abe858c98cb2d64e4be9351a929e32c9f8db1d6a08bb89f11a504979132a69e8358a0a064bca19530a10fa1823f96f27c4d44d92f27a53a0219614e19c65a062c68787f36443c3f9132825bd0b45c4ac9789fa2e44cf3) (k 8 15 0x2224f91310e4bc444ef0a121e1fca0a2e29644d0310b1b609c188671163bc278d914e668909051ee364928af90513e4cc43cf736c36d2f0db3cca312f3ac3d42a9452025244f43691a4842e8a294d2ca494495211ea4149b0ea10522a13c449161fccb10b24e1fc7b83f9532168291725e1023cc909331b24d86d8db93f1ee204930fe6595a0f322c858358999ce42c9f04f1e61fd17065a7e24c2f94313e22e73a064bca70f320a4bc444978f720a1ee2845f36c4046c87b12629c2f90540c36c998f725e3649f28cc1))) (br 83 (k 7 15 0x15725e0366c89799f28c4584593f20e45c4948b949394519390912c21f49c9527a89d86f0ba5343a8491153048b87b0431823dc45d5d1b25488b3341d49e89f14222c808929234fca68991212a472a122164548184593f1825044fc4386f40d172221524eca193524240caf93f2ee21c82a4e27e4147389d90548488a12658ab87b25e27c3dccb21e0c64ed27256334b3) (k 8 19 0xa095926a53c9f9491211b25b44ed972568a90310e1bc514928e5153099554928e51d44cca98872de4bc7b9b28489f89f08640c9793622a22a424f726645c829d656c3f90f1112464bc48c8290925e3acc512124e43c849ee7788790105e22c2a4729230861ace71de1ce4fc4fcb321e1bc7788b0b320618a40c3e9624f88790b20e4cc7793613e22c5987786956c8749c17c548671de14242c918851de5988a8379622a456c85a0e17c879466688a8a327e42c9388707725e17c4589f1ca2a4e70ad0be15a4f9493dc8b9ea25e4fc9c8e544cdb03d48b8931dc439621fc728c50f30f545ca90c50ee3ac439092cc4ec1bcdb0fe0de4ec8a8a316649c6da0a1822a4738c516649d0908295f2cc8a86f1268589da267b83786d90e3dc909270fe0ee4549f92510e4ec8b8d10a91ee7a9264250711543ccb))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).2 (Nat.shiftLeft 1 57)).1 (Nat.shiftLeft 1 64), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).2 (Nat.shiftLeft 1 57)).2) :=
(br 132
(br 130 (k 7 14 0x508ad14e1ca2a45399616622c658a715a678b70cf16e35d132c210a28c488ad1ca29c6b93f1de93855c9f9275852b13f14e35c5b8759de19e3bc5d8cb166b085849d9de57559152928678ef13e534ca95f2264f4ac92f0a30a314e72aa2a281e93325e2662ec979461e44886111f1ee2ec3dc5d89a29c33c5d93b58551352125332978ea68521) (k 8 16 0x4845d8d10a95146c9251ea19627c518c116e2ec958f51523945445b8cf08a5b432cacaaa395210bb19633c53472872aa2308679b2a285d92b1d6334ac8a91ca92a46166484928909011b25196f24e3ac7b8238eb0931663ad1f1ee0cf494b68e52b2405214bc1c4c695528a1666c9011252a6584809a10822a490907625231511615145493d14b26647cef51c4fc2e8a928a4bc7a8a89551b2728cd0ef176394518f549c0042c8410a712272a42a09ce27e44ca991f11f3d4ae92f05d1a2195851133942b44c8cd1521ee344f511f12b55466b0ac483dc898a94fc958678b73d42565192f395411232fa43c8f8899ca4bc3dc6c8b31764ed2b5145a42ed592a22cc958cf4950b))
(br 144
(br 117 (k 8 15 0xcd16e234488cb0870fa32cb11012cc5489f9362de4f4d49031122d25b462a9e2a628ca8835d3d36a2cd15206af8729511155fc7b90e4fd411592d2574a49412fa5b44d48390323ed3a5e16f2dc4388b16647ca78f71969d8628a896b2965dcb102f8a10de32c628b18b33bcb10d21627ba7614210e278770be40ca493b27e2ed5315f2fa63cb39432762dc838d714f2767b95b4bd050b71531962cc499032ec32c39c588bb2cc6243c9871824949faa644d3d0a914210a284739660865d8499771ce2b4819ae8a86649f8c12c6598ef15a8fa2e2be17c2186b1de34257c50b021fc6293313b39c9788b84310e3946092f0e711a2a44d8932a23049796e1ce7b9760f644c8b8e732d23) (br 137 (k 6 15 0x8513557cd091518a4cc284819011991ca3055f18a1164fc9e8c532c4fd2326649c5193e36c2028b93516e3cc519ae3dc14c3489b1263dccf) (br 107 (k 7 16 0x4f4998cf18a4ec499350ce03f1ee19c5d1155f4ac88aa826d8cb08515a54cb19430cb0fe9f8a094907d404ad8cb40d171331967992f1010a10821fcb690127a4cc4d96e14e6d8f30f70f624453a0a4bca313306915a5b8911150ba116679012a4cd04148b9030cd15a6d9120fe40c518a7a82a4a2a1e6998278ad24e454549493dcc1) (k 8 17 0x2061ca738f31de33c2c4918f320241c7b8db1ce2dc40c798ef14e4144f89e91518a6d8b72a440c10c27c539163dd2311f16e29c54a0a27a799761e62c4e50a094f176a48c51412764d50319647c2ec7b87b9b6525070ef2764547b95723e105051e6488c198927a22a5549e8e729240d4126a2063bd3b1e61b655c8a8a12c25ac9a93b4149b49c1ce3cc3f8ad4cc3385687b49c4d83f93520e2027989b25e5182188b0fe304438ab91f2062344ccaf8871263cd610b24044496220a0563a8609365189a9251e620a3cc8b8b11124d4ef284bb0a10de5b44d88715a3bcdb07f1422ecb791723e4f4998239231263bc9996e36cb30e712610a24c568890d69f88f85d1221ec588850b72662c49b1124584bc3f93622422c4888924cbb33ccd))))
(br 128 (k 8 19 0x5d8db19a3ac344a292f1ae36c81a261b65449f867a2626636c9399a35d0b09f1b22cc6685b9132ec6286b9132069fa2e1362dc1485f15a10e45c5b84587f26c2ec3087116624c8d146284cd1ae2a435c3f87111a2dc44c9395a344690bb0d22646b8a915a22627e21c4592725635c518b7176668979275656519436c9989f8bb45c6c8d72260cd1ae85963226b2a8a08916e554588a33346b8ea3ad3d0a920652c3cc5889f1ee2467390f49c564c18bb206264878a592714643d3b2264d88184d81913e12450a4e2c43cc738b31361ac3292f1ee103585132a47d10b13629644c9ea2e4bc45c9796e564d71d69a844c68a4635c6d8898d71d653c688db2d2a09170414d427a3aca90326c4da824afa0c42ec93ad2614b28d220651c49c4da6a2cea08db1491768ba8a15a2fa504b710e35c6d8f72ca5446648185d0ea16e33c6caca19e4fc818db5452333515) (br 160 (br 138 (k 8 21 0x4fc669673125744995327a5a4e095526613660cb393320e4f5490f51ee60c499532764f92513b1d64cca493540c32e7b96727a5986089d8d119e44ca292216628c5d99a3d449c999ae8589d8a71ea3345b86287f16e29c7b91311327cbb11313d7049d8591ea344cf0b73ad2312521644c608cd11635c5982a8c10d23346b8b313640d6f0a70de22c8189b17c2441ae24449a76264a310e2a49f10b2664942466252520ecaa7e1ea42c89945276679b629e27c668b309b19e2dcbb27a24a52426c59ace2c6459d64fd17) (k 8 17 0x2cc658a31ee2ec2dc4c8f313e938d70b71ae26479a5627e1524fccf0d71e62dd272be1d697a2634e49c778992268189396927e54475a0e19e2ec394eb0668cb40c728eb1d2a385d8e542d170c51ea28c738cd1ae27628c9f1351ee3954f0a31ea24c4cd5f25e958cf1511ee4cc3d4cf48c4cc859572763dc5d8af93316f48c58c919b693a0e3ac2dc6b95f2a258c6d95726654d131532462ed174f429c5d8738db2762dc5d8eb24e4fd0719e3cc3641626c85f13e4bd0319e4fc9ea2e0f328a5bc6d9351ca938d742d25)) (br 116 (k 7 15 0x728f71766250b24621c73833c979663bccd22e1ca32c919d612327e3bc4fa4e42c2ec3945d90e4fc7591756444c6788595d23e44d59514a4a0a1071ee4388399a3ac49c85a2645c41c7390323e1221dc538ad0c449c3e8eb5a441c1f47ba4e42c40d13584b14d421c669651d6414292668a49d6b4935454284438b10911de29c4f8b156525) (br 164 (br 138 (k 7 15 0x2563ac448a92063dca38548b30a916629d2728e6d8d10f71b614e4ec7a869136938d742c6789e8631ce2cc6d8bb0eb10e58c514b7899166668db6042ecd145c47c538f728e59c104348f52ce51cdb26633c6885d8db0a93d4224539511426ba16b282dc758bb0b7335812a23450509f166364488cf1761662ce4146d3ac2dc5999a20a3ac4c88921633c538d73dc334514669ae16e2cc8291f3ad511a22a535) (k 8 18 0x931b628c598cd25651c7a93323e49c25e29c5da8a1d4a68c51ea7984d8f31662c2ac899aca33655c9395f1526146293f1762ba49c518bb266b2a5618255c6b8f71769791f42c27685933165216535270ea8384ed6137a7142e8eb0f32a619e26ca987f15261d4b1d67a8c530a30a9f8458c11ea3cc5d8eb10b1e69f9535644fd4d45c24e54cb095125e53cf32560b7146958b31761e62ec6c85d9ee9391f42c2ec678e741c8185994b1692b25acb09991769e8d11d68ba6a13f1764d4a28a719e42c6b8d945c6685b94547d05)) (k 8 20 0xd48891a11ca5956119935a2a42ed5330a176728ef16330a6f4b7a2e30aa287a8750fa1c44489916626c7789f176608779031526b4668f522e39458c608cd0eaae8659af0ee17466ad258a4a53449c5189b1761c4468779170cd1de45c938f51c43bc4f8a714644b021ae39cb38ef21e45c45ca2b9a3123bc8b945495614f46b4aa99d2be1ae4c88d09b0994f4e09850da1544114e2241b41dcb330229c4d96220643cab8ad91720655d5f24ab0a6a1ca44c6b84ec6696617672887a563bd3d0ef16620e3bd6316314228cac9ae5143ccf54943bc588b31ee33c488a310311628451a2627c4d89914e3d46ba6aa89150b0a6a3dc5896d10e13e454ab92226c3dc43c4992226ca32061ee4d4658f321e7287290322a3dc3e8914ec36c7b8e519633cf50ef3acd1)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).2 (Nat.shiftLeft 1 57)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 43)).2 (Nat.shiftLeft 1 57)).2 (Nat.shiftLeft 1 64)) :=
(br 84
(br 160
(br 180 (k 7 15 0x388ad27a3448187d20e4048987b8cf12720641c7b8f61f53510118a3dc44c7b99e24d2f1151b22dc8089f13919627cbdade20251c404af9b641c978d91661b265a060cb364809074fc48426c1f53510a8997609b19a214a2a2a264eb45c26c838a719e4ec518f70b7334454939ae8586791322e3bc2dc538930fe28cd7165334f3) (br 30 (k 7 15 0x631363cc8b9212022645d480b6a214104b689f0bb1de388d913221448a8a3025e4d88ba9456d4428d9394334ac9452ea0e52513d08a21453c93875a725d4859ca2c25646c8208692b22e975495ad10724a45c9791310327e0e2344da8d2268390d71592ba939572c69e839cab94f515010a307e32c3186924a24c2bc7f364575214d4304678929ae4fc4fccd0af1de4bc758cd40c4cc938b192713e3ad351ee2669f90344d65) (br 225 (k 8 20 0xe724a2dc6d8859ae2422350912f20e49440c578579ce939092262262bc8190924a6b8b71de16e3bc28cb28f7212738d713f25e85b4e4c86892b13e53c818ef10125e3143152720e20e7b8ef36c1320fc1788509a10c48b12404778d911524e52495aca738a792f1ae85a7628a1ae5144886b19a1ec58c9f923266459b639c5d8f70d726a4ec92a164bc9085d8d73263dc8587ba7e4bc99a262768390933c5bc928929350ba5d5151750c2304604ba8821d65d45d97b1754846b8ba5653d0a2966574279431269784699d2c6104c49812b25d458c674412429a8c527a89850c8089325e578b095928e819b6136136b785994915e9f83495340c24ceb335170a719e35c97867a261ae2ed17133484f3) (k 8 18 0x13d0c4b2659c58d3d1275745d4bc9bd31229e49c89b52348cd45448c8b8aea727288591715d1b29c87d13d1d649c3e8cd072185252264848083d87f2f2334c6a2a2288b8db12f25649d391ee25e36c6b90b14631493a021a241c668f710b28d1521224a45c838c4b426d44285931a344a4a42be8628cb0cb40c7593f14321639c3b8a71b6168f31a218a4847d0d71e63bc8b93b1c435c9d8a70d61ae14c519272123f84b0c61ec3e93e21450c1f8f30e20862863cc8b146538d10191f45992215e2144887114e1f4991744549094524a1323cd2713f20618c7b84899e3cc5ba2614640c578410f31a449c6f15b28e42c808a31c47b83593f2063dc518b71fcd707f07e26424c484a79472c68a89945ceb12f2923dc7d4d42dc678a31ee35cbd8bb2063ac2c64fccf27640d130d727624a6789384c8a30e2ce9230cf5e54507b12622ccd45565))))
(br 128 (k 8 18 0x8192113f2424d48ba2649c29c6c83f1652fa6784683f0a64bc5b84993f455172bc4f4b292f26a2ca4d43c89329cd71d60d757c5783888d4ec8b8388f72261b660c6b8af594679894f4908678ab90316e33c6f07639c29c738cf0fe49c9b0d107639c4d8a33ac1fc7b890936614d70cf1232bc758d70db22648c67a7ab2882315810d724e44cb18e71474548f8f31812c24ec938e713b19e1ce525173025848792b16544c594a4a5e5788b9851364bc899ae3ad350db04f1b659cc095e25e49cc09ae3ac39c8b9694557d51444c1ec5b8c226c4c840cba8d728a6d8f76a43cc3d89f21643c9589d90328e898f758421e4ac9395e47ca38eb52465c4f9bd31256c26c798d75741ec4d93f0de18c8189f0ad8d639caeac2ba8c53425a4a48854847d1491361eca99ad2ca48c11a1ec4599e6241691522e9e9211e666909) (br 108 (k 7 13 0x21e26c9189199d2ea5754f30a1a3674de93b1c4829c1117071276414691ad30a5148d3129e88b93d19a17482a922926d4c28f520a5e5390cf1ae19c858919ee28c32c8b84724628d2514520e28a234a9a2e9e89e85d24e3cc73a922be3cc6291724a22ebea7228a5948785787f21e28c499174d445c858a3494174169530de5f4799174e47113d22e22e9c8cf18561) (br 132 (k 7 14 0x24a5e485975302304a29391a225e5d49c92124a1a27a91a1ca1349196d2ea63442cc513d28a684c68f52ea394c08d124246ab22964bca28d13025647392118a4e57d0bb14e0e4308cb1a2314488978cf31a302164519533b26284d8512a6ac89f0726a492a424e505) (br 144 (k 8 16 0x41c269612725a4ba9a11231d64ec2294923e4e4ae98a0d21142dc5d11a11a5a4cd17735c2144888d1271d6ae9694ec3ac66a468a8b090310a5d4d082086922e344af9532728a8cd5f449c2bceb34224e26c610913146684984da761ee2dceb03d93b29c4d99a136455a113b1d61ecc5524604be98d22a9ca0a1461742295d07d12226c2447587b136a48594142688d2fa4955917527e3444f9d90b25a53515d32660c4d85d18235c89845c6b8d2b6848c8d13e1a42e922276668c51170ba428488b32a63344ecdb24e9287582707a26c6b8574a791f2265858930a5a429c6b9631eec08510223483dc6799655c8f8410c098944c51907584914d53d) (k 8 16 0xa291f22e24e47cb697535a3147ab121d6314668612168297d0cfa4e45c348b395f28ebca6a07224c8b8772564d4c684d1170f62763dc774549389a8f31b67a8eb3443d49395935a17443c9995328e0b48391718442c878cf14519e3dcba9030d6b294722e9aac205d11a8585395345c26c7a8cd1b642c3344d90b595152fa608a493d1ea6d4c28a98b306931430a0a5e449c9296521e44c3097d1e60e2634628818eb5f5175849783dc758af1b65655f0b726436caca5e5f444cac8e545c3bcf334539))))))
(br 86
(br 96
(k 6 13 0x4ec578db5749088091f0ee3d8388de18c50433480aba424908908cd15e47c7b29c0325791710915e4593e1a4364404451b61e4539362ea5f4929152821b23a4809512ca614889411144541a4750d63a4b09014848d)
(br 102
(k 8 16 0x13905a1d49e97d15922e4250113d2025944e5451012ca515c35044e428c9c961514585250d213d504518d933a5e4a89391d4c288a27a584a895d1de0823a4390aa1663cc0d8178e70ce1443f8a62725d4a2afa1692c2404410964e44042bc28b3235d45114454ba96d414710b7096308859010db07f1042a8e2184599461161fc3c88709228ca71b414e26d610856149e8e9202052544749010da8a92548410a1b5030ee36c184908b70f21b44394e2cc59)
(br 108 (k 7 13 0x1752fa594288a895919e8094111319e45c7788b0a719e44c9b0959174543bc73a4e578ae951352564a583191328a45d030af3bcd704995e2023c8d29a86781248b1de5789598121654488839d4540c779ae28a404a09854242bc4d90319629c691141d4b686910a10a5042bc3a87914622d35212888b29350a2a88b20fe116578308af24e538851324246d) (br 81 (k 7 16 0x1046587f13e2cc8f8f31ce1d48085392b1a28491313b111266455031662061fc4549f0de4ec7b99603f09e05c1d82f0ce9d88720a0f24448294e6d8752bc594908751ce3cc414a29412420c21c48289f2423f8754541fc4588d0ea0da24c610f320a36c4848725e3c94e26a4aca396525e36cf735c0b41f87f10a0f64388d0ea32c24c9c95f16673859915414eb0752020631e4a72162cc9b) (br 121 (k 0 0 0x0) (br 117 (k 7 13 0x10a1a4288829351c48084508710a45c3f9a21d44043d8750f21dc3593222e1d43f85987161c8091a1262647784509e4049b1210ea1ac3f92b2063bc2da1551528a4cc898ef2dc658848f725640ce70ef15e214b28712c22644da0a45c8b) (br 83 (k 6 11 0x7b10e10e444990ea13621c7908722e124808791321fc6d08d08d0ea1146b87b1ce818431264581e89d8cb28a8183a8cf0c477) (br 58 (k 5 12 0x494b0941202064848691365b44046893220226a4c86910e3c893) (br 103 (k 7 15 0x5e1ec514391dc10a1c97b05e4380cc3f25e0761e4cb0ee0e21a4079610664547b1fc3588786b1b60aa2cc4f8690d729e3fa2a5ec0c88709e11524a6d92122e0d20cc3f8b73441541c8710da3790a4983f87908a13c13c8490115120a45480a424293605e1541c4849251892a25f49e96130249484a421648509189f22e1dc692a251438a2a4684983c8430b21b446a2a42499) (k 8 19 0xd703213c1bc5516128a154390db0a222c3dc8722e2c9090db22a4141284b08245c439a30f608612c848da1010693dc8fa6a2a8671c44440e4368b70e222c8707e23ebe917151069484458d71361b45b8394148502d1b61161bc38a2e57c8d06f0ce13c164bd93921c424388da4c82892310a41426442a2a2d24ecb097d28245cac9810d22144549992f15b2de55d3b222739094046591f0850d21e46049c9327b8d624a24c5b86b1963445988d0b09030da24c711a24389b07922a1dcb086d0e24443488a8b724c4da0a45c7f))))))))))
(br 76
(br 91 (k 7 15 0x288e92264143b8ef0ef1332263e91524c4ac809332261dc9a83f13327c828ef26c26a404889363d4ad88789f26a404d71ce5186284914f1462cc611de0b31de30aa2404eb0d70b21b43b8a70fa13652457a2e3ac598ef30449c6085393923e7a8eb15e344e5) (br 98 (k 6 13 0x4543ad4124e44428c0c8410f23643e88a44c8481d15929a504e505110a4443e8b21ae2cc848e50f219e39c848d7244a7) (br 96 (k 7 13 0x22c778b30ee29c104d70a709e18c7d0f509f1163bc6da4e3689b1032a2444b69012125144451515914e1043b8b31091f4308b22065946d61422e41c8888a91724e2ccdb1113bcaf14726642c798ef03a4d8519ea3ad4912f24645c898f529a22ea08939692a23ac6da4a414e5) (br 89 (k 7 16 0x4f84689f26c859271ce27a13649d491d2ac8bc893a923dd391231464541c4818ef20a47c6790f2bc27c7ba2630a3dc67a12a889d9090f736c33c1495303a1142c86162426a1e639c938a71ca108110cf1857913d25645d49364424ef5043646783bc6795e40d3b0cf44c415094442664989a99e394519a206f1264151512f3dceb) (k 8 19 0x3dc538cf1b239c20a3689f4e47487b8d9246454224e713533c5e4c497d29a4ec829350e7524749221ca1ae489091c55110310307a2c86c92f5242287b9ca2060fc6c8818eb10449c538db22e214818f73943689999d24e1f45389a93340c97a924884d89f2663dc778cf1ca38a8227e4ac499171494e422c2c8912141b45387713e164678a48cf4ed1526a26635ca88e740c29c4ed1513e33c245b509f29229e4ed1526a5449eb3e1f9051b2139364819de8889f92b22e1d43786d90f22e35c1b48991750488a0614e544c0a2a0fa534850db292164a889f1573266048a8a3126224128850da17725e8194522a215871d63587e0190fa5044910a45589212365010432661ea5148793925e7b87b9173ac33c8087d03911214b124144d4829113bcd1)))))
(br 66
(br 89 (k 8 19 0x212534b28510fa1b22ec7287b0eb212518c22264bc7388b1b226c51a221360fc7591527a22c518ef4841fcc192328215e3397727611c8b88783f0fe11ca58bb22e32ccf0cf24a18c211de42c3ac7b9211d2738309152764446c8eb1963cc24c0d8611b2108a31ee2b61b20fc091ca73884949153212514d11caa6848468a5e8290e1ee45c198d10ce2062885303f0471446887d24c33c1992f1963f82691327a24c9087f1d21ee1dc0d8930fe978048e721645c532ec19642c7f39453425e288738f721e0d9760fca327c2ec578cf0fe19e22a43c5d94510f49c7f27c218ba488bc82695122aa48778124241265041aa7a3bc6d24a394504928eb1224243347589128c22c2f8871764d8e51844242a8cd2a240c8f8d0afa504ac89e9a161472845c9d8cf1ce22ebe941245154844948a8a08a0b3254428d6515d4546d1ca3881fc8493e24c759a24448d) (br 91 (k 7 15 0x1050790d619e45c4f08e4148b11320a1e4d10eb0110a22e8632160622386710f222779360a24bc3f83f22645c2589b1152421448b8d708c17c3390f09e44c9305d29e24615527097a2e4cc3692144c3186913d3d4bb27c26c2a83d90b4ac878ac819036524899451ea4f8a685d15e689460af22233c909163943bc9089b24c0669092f0899471de2e8632ec7293e0c2604979450f20647292128cc506795e3bc484771ca24c6589f1a228c8d) (br 93 (k 8 19 0x1852a224421c1995322e688f71ca18a9088a86590320e918ef22624221c68a0a42d271252f25149e89098a23482a121ce42caf8cf22645c344a887d21c344348910fa1dc5d3d422648c2388b1ce678ef1210fe8b82e9130621a40c8e92724850506f1164cc8983b0712028b98a22e01205d050ba07643845c678de0ba3f887344368739173bc3584392309a4847b9130a233c8281183b27c218ee488458d110e5f4484cf08718a8b8550513bc334908eb2262266881c8fa8292611645c1985d1ee4695e3cc1dc1889f20a27a1844594120219e3cd0f1050ee5448094110e8a927216a482e93d1125f433cd48871e6585250910ee27d150cf1090c633c911de4bc3ba0a0d662a421e645c389050c27293618a2349390510512306e8992721629a21cf50d109142ca694725e4150727c594469050de1a214482a167b90f0cb10e1dc4d9ce3cca3) (br 70 (k 4 6 0x1f88b26c3d81f8ef0e24987f) (br 98 (k 6 11 0x5649e87128a1448089e8a33028888b8a8a2a5242890914d2821ce33c6d2923bd115f427a9094910910e22c8b9de0c41f8149491161ac3b8e526c27c889462e888887a562721c48093b40c24c8190f3bd65) (br 72 (k 7 16 0x1f4758cf0fe1dc2e88713d22e36c7b81dc43a2ebe85d32c414108510e21741791f0d6518739330918ba1dc6d84f09617c8999e1de27c3f8d23949b0f729208c0f4331ce3bc2586904f11c3886d09f0e2484828470a21b46f01d1151de1347134439c278ef26c3bc688908d1224368511f493) (k 8 13 0x808d107f2760be35c551443443ea0a3bc49ca285147c4bc738391b63160745f0db35ccf0210d21743782a83308e1745301b8331547b22c1744848b92307b03a0e43885119d1f05d0f641ccf1232820ec748fe658a28909854443d4a2a5e39c47c47d8145c33c7b92f19a4f41c49e9ea5154d0eb1ae4cc8a81c8712222889999eb284597b05500904412839144389130a798d484a887134488a0a4981f8930a60cc2e85f0ce25e4144cc8a85d0fa4152111705f0ce4cc829b6a493e0cf1ce4f82b22c778e526c39c9d85908aafa5949f0db0663447592324c3445d14d25e22a444a68aa1ce668a21a236c499612b20e40c8cd414a3)))))))
(br 70
(br 87 (br 135 (k 7 15 0x2c2574818711823a46683b8871d24d5010958491223bcac96124e9a88a9492c656c6593d19e2cd1736c36a55d010e2244748d92ba9789e9592c236497a725448489e87507e00c1b89f13529240c66a7626aa68d910e3bd11) (br 195 (k 8 18 0x7ba421c428d010e526a4847bb0619629c7b9094ec424c09892c230427c5b9654054d1b223e7788093505d19a9084849f4bc6c99e19e4ac939250872020ce494a2afa1c44843a4488cf5743d8710ea9a96518230a404a29792ca9193945433c0a58933e1d443a263bcdb14513d5649c8a48d919e24c388db1d2b0854cc0985091524615352728a86593509e4e4669134f5210bb0bb2dc6c8db30444cb18bb0cd5142d627c9b0ee8aa028b89088912325e2dc9d9891661f84549091f4ec32d17135534551b23bd11) (br 103 (k 6 14 0x1071153a45bc499592ae2b2a78cd48447c8a83b96e3a43d943404848978871d24948f95120e33447c8aa024242449289f155b5115112115484b084526a2084496513e808908e907e13c2e922c48d9) (k 8 18 0x921644886587b1262dc3f1113bc24cd90db0ce2dc6586f1363bc5747787788a1bc4d87d24c32c88903256394a70d71963bc499b22024d426a504914548f88f9252ea454245890a4728ef09b1de24cd91d440c24c7b84f0ce4f87e9d88f8f707e364778538f72024d4779b62dc244539ce1ce27d2f10324247c6c8ef4443dc268a30fe4246c9011121f4538488118b348c979ce14e1a4db0a32064048f8ef1b288b4e02b36cb293519639436453a8a4bc3342a8751b21644587d14c2ca5388088b36c758ef40d3b21c4049e8e515d4d4778839ce2663dc9393d36c4d477a22a68758a71121d4929612b2082224450b24045649294514e27a26a90ab65e47489094947c14c368e916e28236cc10e28a86d9030cd24c1fcbca8680aba07f2cc3b8cb14e47c44c439612ec1f43f8892c62ec50460a8a0ee8a8a7404550a71362cc27c53a7a1f8a094316e2228f9de0ee1f45389336517)))) (br 96 (k 6 16 0x9108a1bc598668fe43c2f8758892dc574659ae0f31761dc8b9110ce1844496e41c518519031de6b8db1664d86594d2be45c9d86d9361b626c659ae276514369214249f) (br 91 (k 6 14 0x45c878670939e64ccbb14b2424cce50eb21e16453911092394b310f1de33c33c3490124239c19c771ca4bc779764d8d109b1ea394938d707e57c9d93e24221c43c9b0e71d65988908091f21c599a216617c9f0f5394a3) (k 8 18 0x6587d12212236933175266a590f14906621c2e8711ca2243387d117344f51031671169191321657d270f5216504978e742439468c7991728627c710d90d239c1384714c39c4bc2399e212174a48551164f89a9131dc9108b2064bc298471841ce424898532921dc8b8f51264f8819093bc6726c3cc424908cd1fc334ac92728a4848492224222c3b90313e0cc6710b2924548190f15f49ccb29c164448a724226a534394544631269198740c8788387f34441c9394d0d639c8595f27ca30e71de1544f8f70d106210c4988b1ee899090910e21ec7b8a705d0fe26c4989108b1ee45ccf8e23b8778f347c819113343cc859090bb2124f8f722621643c7789126ce510930a5643a8710c21ee36c4f81f8750e71ca438f70aa6244585f5649119a26ca30f722a24caf93b08745c3f9d6598d7))))
(br 72
(br 89
(br 79 (k 7 15 0x7711533c2981f8288f722a3a45313622a48c878ba0cc7f0d109e40c7387d24c49c5790910902224c74a8a066818be8711fc2e88983b9d20d44985d1ee29ca4a5e22e22e40caf90b2d632c3182e88e3f87d14cbb1151de22e47c6584f0c64bca48710da1dcbb05d29cc106d8e71ee40ca715e2063bc828fe728574318530da44c2f8770472be44c388738f70764390f06c089761e4a3) (k 8 19 0x1ca8483f22233412c799175049788f8cb1b27b89b0bb19a11c5399e25e1366d8672bc778678771b618219caf1091d60e2338af0c65185791729ce70f31de22e3bc5340787f0ea3cdc3504858ad92f1b22bce70db1ee24633c330f722245c2387b90f22245c238671de308af1053452f0cf1762bc3faa642c2bce71c436ca086722e1ee3bca98fe42c3dc6c8888f722a3648b95e738a61ee3645d8a98551ce5741f99e43c3f8a732c930c530a2563bc338da1d69a8749ca27a43d490cf23e3dc4ecac8772da4ac47c9a9596a4410cf1eea48e94843ac9c8f721e3cc308cf3441c477a222060da0ec4992722236c45c9785d29c7b80d8f73bc4d4ac8ef15932ca684933c210f719e1d649c5192f1e633c388f729a1e866a089192f07a14c628f713922a2ec750fe36c4ec3dc531b61763dccb24d5310322a514298930ce15d0be8a83f13b22e56c97a3e2827b9d629e614a286d1ca8487b9151d647d2739c87))
(br 87 (br 115 (k 7 18 0x12628c538710fa4bc728eb18a3bc5d8499170de21c3f83711710e50cbb29a4cc0fc519ee33c728678711b619c5d9361ee3e84d98a4f87b86c8751f46b89b1591ee1f46c8935fc438608710560fa24d1115d4255705d0f21d41d4a70de1c44d8d928c8b0712da146889591ca06e1bc6c8bb1ee10e75843aa633c5387d4d40fc4382783f10e9a8e50de29c629275f46d) (br 151 (k 6 10 0x9319e35c44cdb0771d619e688879b612633c6b8db13d5d0f71d63446da7229e44c45c7711f0ea514b685d30a524d12ec182828a49392428f84992310e34434490a3e7591114e36d03) (br 160 (k 7 17 0x32cac89318a364298ba94324a6a45b55b18a24d210934f44f51315922e40c499131ee174608908a70fe3146c8628d914e3b86288b08e3683f86b394584b698d09a5e4c183f2a2688a69511172ec49c7f2664f9961ee758ef48c40c27c1f9ae3bd1113510e19c21ca715f2764984991706929c77a7a12657d3309d8aa1acf736c5bc4f87510e4fc4d4a184584f1764f87508c0ea918864cc8984991722220e4ec8485521c7b9131c4cf) (br 79 (k 8 17 0x12727a44c928af93945419c4f48b136778898379430aa1fc6289357cbb20e07e41ccf1ad24e1749a8c1a2a1a21245649a9032263dc7118217441d052ec4988485d1431763887b926678a193d18a26cef48c484a496b12648c8388998a28a44c484bb1261767793947c6b84999e20a33c5bcb18cf24a3445da4224241539455170f518a1fc4f4a69171792428a8a6a666b8ef02e9494543889333d1109c93d0a25149a9ae2664f4338ef24c1b87710e121454a690f2767b82781788b0d68a89333cdb) (k 8 16 0x3446586b8f70ee26cdb0a63042586886c9761ca50c8983e43c6b8688cb33c9a89991136c6f0531ca24647c5da063a4871171b64983b9111a21c444c1dc238e51a291881a22116124829d20fc3303b1ca1ac4e4818711a2458a62264f4298d708918a1fc5383588b18a29d3b21c6f13506b21c4ec90a2254c68945272524224438711a24849c89b1d43b81a93d26624e4845d29c7b9b60ba3a46246588644c5144485d0e26899e1b611127226cdb1c4838d124c69))))) (br 83 (k 7 18 0x1210ba1d4a486f1e642c4943789f394819170f31461469d85f39c4d88295922e40c6c8848a31e65341d1170ba4ec7990520620a40c9f25e908378da6b89388b2163cc1a51712f27c52c81879a4e3dc8499622e40c6692f2163cc8292709f20a4bc799174845d0e70de414439465d89319e36c4246c8bb20636c8b8819ae48426c9090909325e6c8ce10b0ea26c889b640c498f325e25e6b8bb28cc5) (k 8 15 0x1548b90310509e0dc2a88b47c878f710b0ba415271150e714c5f4a691510b5449c8e2151272688ba7a82e92127a31482a1219e27c9e92f2164143bc8b92f19e41434843212908678739de7987712b22e40c8389f26a44c738e24d87b86b10e1542888985524e6592b25e3148482992f4843dc8592f23e25e4f9a21ce61c8f90f20a819460a61744f4f522e44c9789394d32c8482e86b0ee41418ca489f22e779361d436c9088b2063064eca693e06e454c194d1052265d8db0ea4484f8f70da6b89b28cc1))))
(br 83 (k 8 17 0x4948285525e1e4348cb04387b1e43484212645cc387514621c3487b4041a40887920a888889052020c4149030860ea444809460f64848b8cf0ea658349111b22e91625e1ce04c1884308a518cb09622c6d1273944cc43c751ea26c668af1050e715e9090f23e3d8659170c68186f1ca2423688182f84709e459450661ec17c6b9230da40c459ea19c4d93e608738cd20a4bc8591715e3cc3786d14d24a414e514d22e4149f0f30de18c3389f10e28d010f310e47caf8af19a9086588714619c458c25d8959271963d48b91f1360f228d0f19e11626c5d89327cb7) (br 81 (k 8 20 0x8891518a24e0a4db00935c0cc6ba820ce35c9d8871ec4d4a68e50e54e4e70d10c52826586b84f07a8289192f21e49c929b624a738d90d10fe03a0cc368c524c2ba688e721c3445d1011d4190f607e39c7b8db03b0a20cc628eb25e39c7b87b9b64384f8db24c36c1488b0db056288f62aab224e1147592f1ae58440c9d96525e5045043690e4141142e9969188a84320624c9985120a6d8a092f4054506d0aa5442be8a91f26a888978eb344f50470ea21c3d88292f35c21c3a93927a1b41887120e364e73342bc728f70ce1ee524888551ce6d8919150aa20a0bc7b9b64bc888e71112426b87b93b1ae17cf527c36c338af1ca3d4738cd1d4c10e70f744c798688e51ee47c608368550fe8584394139c799ea28241c57cc08e51ea1d4e73ac4d82a893334bb0578f63cca090b13b2b21eca090507b20a2a89b4843d48289a9151ae3d4e728a2ec9f04f8aa4543d81092f0f6438af344b7) (br 79 (br 91 (k 7 13 0x13318a0fc1789304f1a240412c6706422c8f82f0fe24c998c545424c49c6583220a405151e445ca693522a4144148883f22e1fc4cc9c9de4bcd10f44d48291507d20a888ac849a220f4311b40fa505131ea2269081987f0af1ea258930898d10c6808f50d6298aa25e0c4898da5d8898e724641444c3bd450ba1bc1ac178ef1a48b0f61de4149d91126c54c999ae3d4c1) (br 93 (k 7 18 0xa08e526a33c749511de302154b491710e4e4d10711a2094511612a24d50112f29a414c114d1d233c5641d90e62422e338932664ac8393921e454658c10a62a8ef53c20650c6594d20e9189c8e91a28290b49c2bc1c8cb0aa2fa534499650a24045648b93928297880a064846704db3e3886883d2422e87292f0ce6144d921305131032a224e41c8a9ee33e4f51310322e6085d1170a221c9aa9210e524a89150ba688a68d11ca2827385d4e4f5) (k 8 20 0x1171d223e5149992b20e504879a220a609250f723e45c3dc6091f0ce91883a661b63a4930cf0760dc378db0be0cc35c9b13332649ade2787294d1ce4bca095d25641c9290f22e47c1b47aa222264448f95f22e688458931ea36c44cf723e278a08b2a223447a8329c88993b24636c4d9011ce9386d921226414564998313026249c87129a59445c90a22514c518230e43c6b87b1ce28a348c1404514779232024bd1f40c24c6b86b9892fa8988b97d314174838cb13313617c3f06b0aa8b8168a219640c2790e1fc4cc8189313344da91a45248b9671d235c4989d8d71821444392320a8988b95120a5045d18aa282e9171ee144439133d515))) (br 77 (k 7 15 0xcd20624c8b8690f518a114389ce41c24c2e9131ea678870cf18c24c3d87f19e26611c6092f1151ac2f8e50ce2ec77897926278348e50a61d42883a85d0de388c122caf04f22e1bc828a48bb08a93d2268b9332bc7589d8af1bc691ea29e1e48291721e4d4798cf4443389186f1e619ce708293311618c7997633c739113bcb7) (k 8 17 0x3f14c9d96510e1148291106717621c6b8e71c43149e86930e3ac8f89da064142888b8671ce21c828e22724f46b903444ef0cf2666049c91510e39c2886d11529a4cc9d90510e1d41c85103f20a378ce1ce10c338f60da14440c828f50f21ec3488a19c378e26d8808470a201a4040f8790d633c1a42f08e2220890511706611c510cf1de28a44c7590f45c888e7084b70f70828f708e9a85114c738e220a1ce2a8310db226144908cd20233c0f20f5052dc2f06ba0a378f64589091325e4144143693b1ea3bc1091307e1e8278451de0fc7908b2224e48a9810453d4348e21b63bc9088703f4bc828ce19e4547b83f0be40c838671ecd1)))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 78 closedC1_1 (br 71 closedC1_2 (br 43 closedC1_3 (br 57 closedC1_4 (br 64 closedC1_5 closedC1_6)))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 162), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 141)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 155))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 71), rootC2.2) :=
(br 146
(br 190 (k 8 18 0xbc91f0d442c54a121c4749590bb2248a9390a913e4fc39d091122bc850490c24e89d90b1b62a4bc86ba9245c524548e51b69c9151171132167288112f1b63bc468e5525a128436c22c728db524ba90911728e42c44d091ca36c2ec308a90ee234388450ca1c8ad2b2bc8e908ba725d47488b9390c24890927445c6da2ab880e428af22f26449d1763648b86b8891b22746d84489d1b687917524454538bb28e7498222642c6d85686dba618c4c982092304711911b2684810cb2763642bc598a327e36d150db42ca915715e3ac9f96f25e2164e85186ba268aae215e2a45086111a26c4e92f1b66a449d0b39541) (br 202 (k 7 13 0x39c878a88c12f65c4db0db27a9f81c9513bc1643c84511a174e50850c121633c879b63bc49c878db394e91e622a42c424e50a12762a4798810e7544215616249f9b21121c4918db0e716666435c57a7e49d15216395410cf19665cce855c3bae266456a2a6847284888508a4e818885224224664538af30a12272ac230433227442853276b08cd112a08ad36517) (br 70 (k 8 19 0x518c22bc184bb1b63342bcbd9432e65449991f2162b82ec54902798b091719e2844ecb1897a169e850aa2ba8ba9911ca246176394578e2305790a327e36d5113a848999471170ba2bc738692849d80a8f506227c518e51c5390a91b618c979171760cd2a44c93b19445c8f8bb2164487d1172e206a4ec4987930449cb193b2b68a851912408b0a120f2454679614e4a8ab22925449c8ad8c88a72b65844489b23e6146d8e51cea482755f1324ed09149544a122a1526645d9a114623e4fc9da2a25ea889d9232a25c5092058909f22633c5992f1760623046593b1d62bc55c658f536a8aa2e1468584489d19e2042b22051724e8a92f0db42d9910b1ae0c45697314e33c58c858c119a1a4508c22bc4ec3b92f1b64fc6793a1535cc6d8ad454a91632e233c9f8c115e664d08893bc3d48595139541) (br 46 (br 160 (k 6 13 0xbb15e29c45c9d9531965cd150af19122a45cf32166c8538cf9551966d49d8a32265cd150a342d7112f2a65c42a45792f0911846da2e72889) (br 172 (k 8 18 0x5990f1e645c1cc54b7a2147793921227645cc38abb7a4e484ac21522e64e474b8a0d5710af1d2614549090d2728578a91ca1ca0fd1309f146859090a930a292b98d28af11633c5d9850e530a899094f59136442c6199f2e64e4748c497718618c4f8e70d92725c5176451508b9273945186313e4489993b17121ec389dac63a47290910921628c72844d3d6444f40d269517584a91326c80e9171d210b2a661c6311f4cc74ae28a88920426c0a877ac2424d8971112388598991b22144487796f21e204448bb39551) (k 8 20 0x13f30e5bc5797b0bb15e7a88592f27ab98890af10b57cb9aa613e2248f91518642cb9ac622aaa8778af93b2a5390af1528481c8611222a44d97921e5cc58cb79530ce8584f95f0f64ed3913f2f2365093423a4a11232f642c51ce50db29658c45d0b11727e36d0f5256113f16636c4fc5908a0a730618491ade2245d9ca25e43c6d8e722a4fd4954419e45cc28858721957923e0d742cb788f92f2764fd174f42ec548cd14614685a2a0bb1d63d445c4cb0a9e8a991f0a945c85a2a4089f93358442c42c9954427a32c859763bc6d8a72844ccb98f523e51c9181c99a27c898a30390c228c9e9521f433c4f913264728db0a72464ec6d9429c8668e514e19a4c87794236c579d21ca42cd08811b62642bc778db176a893b42571))) (k 6 13 0x9b1323a4388cd0c24241c87d15a27444c5d8a32162167494922a45c54cad93321e5e474915564c10f522613249c979a113a20444a1645541)))))
(br 145
(br 132 (k 8 14 0x19e1664c85d91a2f2136d094222636cce97b2b6575410db1eeb085b8a38af16e5d8f719e688a38b71ce28c6d8f7176608ab8e70c120a6945d8688cf64c490af0621444890517c2ec6096e0f74fcb08db05795b2a45b9a2b28721225042cc4d8439523ac519a21ee33cdb11325e3dc3dc6d8cf5e53f1412ea22c759551ce4fce51845fcb79912ae2bc2bd2f0c13dc6785784293e2a53f0e734226c4bd412e20e6489ca1ee33cad93b0bb1b6459a24e8a997127e2744f8eb1ca25e0c22a622c8547c2dd0b14e33d930598b728ea98e52ed51) (br 160 (k 7 14 0x598a315e33c5d8db1274d42bc678cd0ba44c55c578f74d49fa2e5449985487b8e22643089d18213628c7a8cd0c0a2e51c93b3214636c60aba1b63343b9524689f81da2e26c1fc9f9731ce29ca91122e87b9531b64d51306893b3dc3dcb78ac95e8b91356c5c49f95326a44c518d153d150cf0f72c68995b0e724e4d4a795b4550b) (br 168 (k 6 14 0x6d8b31762dc538cf0bb1de3ac9790b1ee39c9da7a089b922ccbb4d466861889a6a39c4d44c96636d1516f2ae2ae4d4f725e10e5d93b0bb1de6185d8555894f42b4ad96f0da4f42ec9e9d6554428912867ba2a33cd1) (k 8 16 0x22a51c7789a9ce45c17c578899152ca3d4a199a4ec8d0cf1862cc990cb0e53bc5cc9d95b25e49d351b618613e3bc93a8644c4d9330f728e49c6da7a82857c8f8e54f48994315a16e61453b4e2864f48945c39c7b8b18cd26a224578a945cada2a5088994323e3bcc491713d2e61b4aa8ef30aac8890a11a12a433d5d1815c5051712da54c6d95b53445c668891ea2e6898bca8632e1f4c288956d352442bc9393517655c6d8678ef2ba49c9aa0a39c4d46044691215239c44ab28bac21b627a57c9a8db29a448758f72ae4ec579535642bcad8852e228c54c619731469a87b97115b09565454d1026456a6a2a65ccad9352ccc08db45456c729355946043958925e9e89e96d30a5948a8415352444f48f91513d1b63bc4e9221423bc728e2b8a721ee49c5093913a2146d89393f2be36c67a161de33d05584e9))))
(br 143
(br 103 (k 6 13 0x4389113a1a221c5993316e2742042a49113a8290b424244f52ae3344544c91727e544598a72022ec4fc7393d2161b22ec911328489e8cd16e2ec689ea2748b) (br 139 (k 8 17 0x4149d8799714f4978bf8f51022245e48d2b633456a6a2f257cb688b2164ecd489f9e615e115711715645c43787711a3ac448d11892a652c6244894f6a4799574f42bc4393d1ee9fa2a5f453c4f8448cd29e5085d9a229c15c458488bb285b90ce2050512f142334344c30a913a4bc669813ad355242b45b8429a716e20caf0eb30c2644f4a11660ca2cc33112388578c4a2a4d462cbf985564298650de0ca44922152244618578331c42b8f33453906b2ba2a41f4b19831ee4fd1318615e30ca59712b24d43793f45501) (br 133 (k 6 12 0x43c2eca89ca14228c4c87f2ae9793b09f21e4ec3b89d9962653f0cb24e39cd90339764fc32c3393f14e43c5b927394e91511661f44e88b152425011351ce0ee16e4f89393520a364b330d49) (br 115 (k 5 15 0x6683b9355242924392f0be1f453c9399629d0116e54c7a9091861864cc7587f2a651ca89ca0fe4bcef) (k 8 18 0x21c978b713513249843a7e13f1463f8bb30c27c27cbb10a4d46689a8cb1124f427d3f5647b9b204bcbb102305992967b8978e5116ab9470bb0d219c564911021de2a4368e5276508778653055d1532ae3bc3bc4e9ee28c2b43b8d10d12dca98f74cd710a70ad2265cc598a70ee4ec688498a728c3f9863dca3a7e84855caf2964bc459132664ec9385d8610c35a4939ca13e454ac9692e253c5c4650fa2b5350e50ce1fc458a313e9f9d21ee32c5388725e15c67ca893b2be4bc9329e2a257c2e8a10ae5dc978772dc17645442861544508bb93f0fe55c5ba9e0fe24456cbb344c314f15266a9207d26a488a71023bc2ec5393519a44d510bb2a21525b85d88d1324fc519860bb25e17643c8aaee1fc60c8293d25e539225784f4acb0293a9215e3d4468991660ef1ec2749e8af8872c6599864bc914e42245d9511271229e983127414d10a325e33449c5b8a72cc448d1404f3)))))
(br 147 (br 130 (k 5 13 0x61913286584a397f1a92c2cc854a7e1826055d26a0a14d4b493f1de74851c9789a94328e8ba269c8d1) (br 115 (k 7 15 0x14f26a52cac8c127a4e40b253c548ac8e60ba1e49794f1ae1995e2b44f82d85725e10e57873296599b233416656c9e943196ac89f0de7b84f8b32023a4a084f9591d29a96f42c52c9e88097d2da6c94f0f72baa08608a91222844f8b28c111a1dc458f713e9d89d08d2b28ba921d21eea48a789d1d24055b4d515) (br 133 (k 8 15 0x978ad18626cba85d1164fc7495d14610f2b2b08c497318628ca11021464bcd92260f244c4e8c31b22ec30c53946808898a31ee2ea6bc5198b27e4cca39575843cc44d4f166394319615cd410c316e2ece94d43044f8cb1861e435cf70d73648989f9172ae554ae9735040baa496926a74a2a0fe694488891766047b8e50a22c26087a8bb16d2eac083090f1cab08a106134a264b69c51146089d6242cc4c95f08d6444e8a110f2b24fc79ac2b289f8304b2981524aeab2808e29953a53d) (k 8 20 0x1c44095d182654c0854a2a4d43046c8b0887274448f71870ce5bccd9a357c52c6189d5dc9789d89121e304689812f25dcc1ab22ba3347b96d14b57cbb8d1048b52aca2a27652cba8cd25e16652c979773dd352fa50d4905d88a1742cc87aee4bc26c4089915e1745697745426cc194f2ba52c5485d1eebe99b0bb2962a44e84ecad9862dc791ee66c978b09592b689a6a80829d592be554a78c09592c22be53cc360c5f4a695926a58513276336a1a721ae30c5982ccf75842cd5505d9574047a8a79b21ea2dc4c89d1b227c658b315e4fca59ee89a821813224e4b093d3643029e94f32c7a8a79a12da554a396127aa59430ef15929e26a395391026c85953927e2444ea7a1024f4c093f13f29e9aa028993314f28e0d92cc4e9865dc45c4e91360414e45c66977312a492229e2749f8a722e5754145408a605592ca4d430c469772ca2a5151a228e4f4688b322e9ca1e798e9)))) (br 139 (br 151 (k 7 16 0xc88f7226684b78508549763dc7385e505105684b6aae9e89e8f7554554a78cf2e24ecd10912725e49aab23048583585d8832ea4e881081364608cf0d94ec2ed0b2864d44e47b93513926a688c11f54905d949564ab83645d8ba21e1745db6a2de5dc7393b1b2aca7a808669393263cc6186c8891ea55cbc8d752c858b68eb27e8993b13b19a3dc9c96f55541) (k 8 16 0x5c4ad88295f102b088d15a15a39c508a71662ea15c468e72bc618ae8e711a584ad86b8c3116584d9176ac8a78d7276a58738b321e53c53db913b2b6c29ee1ee58c4f85da1630d13404758809471ee454a58db1ce3325e4c99015d4668b197519a6a4c8915202ab8c097528eaf86d94b1ee2bc30c758f7296d58cb87b91329ece9b236e1fc7b8af39c52c618db15e3346a461abaabab61b22bc438ac9763ac7b85495b21651d5717b2c664c9f9573d42bc55cf71ce3d46cabab0a823226144f94b27650c39c668b18e753c59b2e28652c4147b98118550ca59b2bc8d59872963344d95727635c61a8e1865ec669434553914b1863acaf94f1cf2fe57ca785e55c6598115f2d2a185650f1763dd0b0d913a284808430f519a5d89d95e11a0fa274b08f56244f90b3dc5845d8433ad830af1851de39cf71d6186234cd56c3bcbf8f510b10c3dcb18ad8d12c63bd8752c3ac66c6c90158d4f5e549)) (br 138 (k 7 17 0x1511ee1ee5a479a8633c615490db28628e414cf1d62bc7ba2628e29c5b87b9ae30d0b0a194b2c657cbc9e65945089f2a2302544469b60e251c44c4497936ca18a14e46890143c58c7b8758f7524a390b29e7389e8f315253c5d94714e2dc2dca18e942c344a091328653c5b93911351ccf0b29715249c8ada822b650d351652822b650c9c9492ca6d9e642cd7135332284b896d27a2a62cc4fa9e51c3d4a98ad1852f654d5b0e953d9339d33) (k 8 16 0x1a9404b2881142344394bb97926655c55cdb5c4af95110e3cc3cd390998e55942a5711bb3163dca39576a43349d909312395750ae16e60c4c93b1521826ba162ec4385d95110e29cb293928e79a7a1ee35d430b72e61ca4f45490b55c4f96f10116f27a4e44fc54a0a2cd5717118527a809351011b61243e9526b8b72bc518b28c297113a9e9732724d47989f1ca87855d3d1ae4e4eb04889a87b26d0f0c135e5d8cb03f20a678a32162760ce605412ca0851424593e15e658568cb33c4d50b35c5946b8cf13926a33ca09de43cb714b1ca7ba66898e7)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).1 (Nat.shiftLeft 1 57), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).2) :=
(br 139
(br 128
(br 158 (k 6 13 0x17b0f22145d813d812d65bcbb8692923448d09f1122ec26d8114eca85d0bb0ba3042f62bcb38e71b246b325252f10f0de1e6578cc89f21e2ec5495f0d9174b485482e8a915acd8d910f59c454bd71) (br 138 (k 7 13 0x1631ce3cc878bc84329258c599ee2862825689956456c9f9b62b250ca59361b62bcd70d92be43ca18bb29653c4e9861ce66c55cb194359c798b199b1ce6d8cd8e726ca585399a296274608db15e61a5616622c4f941089564a589d27e29652426c44ab23c86893b2922cca08e73dd27) (k 8 17 0x6b90b13e898f70bb19e35c4f856ada26c5ecb898b13a5d47b827c6194b152818bb1ee39d97216a78bf90b29eaaa5e56c3343dc49ce71364ed7f0f74bc49cf34ac32ca597127627cc08b58b38f72c65acbfa7627632c4ed7f2f69f95f58444c5d8c32c61ee44d6114b1ee2a46d84f19630d8109f2fa39d4153c6c4dc86c8c3152da8568c313e2642bc458f23dca70650d2226b08a71123443950c364a08618412ea265814ac32c738d725e36c27c7393a3645d86d8ad16655c9387f176d5a161523645689d17515a30c1acaf1ee27e52c7b89ed78b317d13a10366cba9af5843dc89ac61ee50d5d322cc839c819275849784fa9ea084d88b1ae30c3641849f93a2a56129253af22b257c9f9131262ee4fd3b0a253c2ec939133dc24c24d4122642ccf0511866bab69a8c1)))
(br 156 (br 158 (k 7 16 0x1d9592f230c599811b22642ec878eb0ba564a924a2b46583689906a1c432cad10a0a795f22c4d89910e8298910a2e857d230ce32c9298910a469421713dc6189d1961862743106914e53ccd83293e664a9244664829792f6604ab8368c32e2395595845c4368850852b232cb891a48cd1) (br 138 (k 7 16 0x334d70aa6444c8b68b30aa2652b13b1764ac56a4a1ee2b4c892324a2a4438b7a962a630c4394b0eb3dc5d04394b1eecf8c314b4946cafa0690aa19c659ce15e3dc9f1869a86b95309d15a61a0a50830c6c96613629c6189d2ec26cbd95713e2e253c3f9a12562ed632a49117110e1144d97f15a36caa86d1124d40dc668f753d410bb14159c6583c9d62444d94b1b630cd1) (k 8 16 0x5acaea4a4bc448274938e53024d4a10851ca2c630a8213a48a9e10e24e128cd26a568ab94f122c28d096b2e22e24d51320a52d610a915a2244c8e519624a5b458cb59611ca9594f1c45745092f50453c929590e211224c7796144ca089119a5d88996729a564978912825252729612f39a58541292614a78a69a2051082224af13a344bb33c7590f5bc3ac8998b2923342e88505d1056846107d10a4bc298cb22420c4388b0fa224a70912264f8a18aba264144893a1b64d44f8e5282194389611a22a62144c8d1123256a092f2c2448509411966c84c8428d149c6c941274af0db0891c4688cb24e12622ca989d13e8986d8cf3347595a1a213e4acd90c213e3643b10e2ae29c568899b22a9592ccf7))) (br 160 (k 8 15 0xad2ae5848185d4bb903584391131765f4b3897ade5e4ba89d8cb1ae8593a3264bc659c504114256856cbca2621c2bc5d2deb088592f4acd919508a1b25fc6b8ab8898bb204cf27ead8678f519a49d0b6642569782848715ebc89f94b56c858db3944bc33497a1621c6dae20cf42c578939ee1ee49cbf9672be40d611891d713e128cd0ad19e30c598bb22627d0b05dac666c579eea787b8af0a715a2bcb4b6a29e59cbf8a590b19e5647b99640d790bb2062feac9572ce2aea58f70af334d90d11132c23dcb48824eab64ad350ab95e40c3acf70af0a91022e8ad3342a4deab20db20657ab60a967ccea9e1ae32c618ad1661b62bc871a22767b87ba9e938564b497b19a52ccb96726c438ad0eb2b240c5e4bba4649c9fb3203895e35c29c6b8ba1945699a2ae5fc2a4408ad644b38f536d7149440c564658db1ae6747ba7e1ae3dd7f2be16632c568cf1ae27d4f4d515) (br 164 (br 154 (k 7 11 0x2bc5fd4f13215e798cb1672b257d8110513e3ad91091186274d11af3266145d8f70f724e53d811056450b0c322a2a4598cf0a915e15e3dccb0f736479ac22fe344a7b22ad8b18f71ea2745dcacb026443dc858c305156cb18bb8cd2b650cba92f614a10cf15e6bc2244885493a8a8a189108d2ccf734579) (br 130 (k 6 18 0x36c4f8a71667b85d9631b630c3c88b1122744c8a914e35c30ca18e799b29e6895e8a85787b8bb5acd3853aae30d3d2162ba5f4d489b27a5fcc49790430ba42c4d94f2f24f43dc91644364488811ee27a33ae2978cb) (k 8 19 0x2be5b4ba98108d43c428bb9863cc2ec2ee3bd4b2de584d2991336ab8f34acb58468a91a115e4289d0ca1152f08b1b62bc6087b9552ba55d9115352c6889d95f0b336c5b54b1a23dd274546689e93f05b20632c429525e46ac54cbaa7a5e4a108a9632de4fc410fa1e4309791422bc8d3421142bc5d94b0ba68485ac2928579631ab2de58c609ee1522bc609b63cc3ccc986352c35cb58c334e3cc3ccb09a75dd3d03d15e0af2359105d36c65860ace15236c5789d33cba8608bb1672be878eb0931e69fa7a42d25054a1e3342ec5793b09d1363045d8af2359b1a12d62de3ad8b15eb38a119b17559c2a45d8af33c85a4a97ae21524f4b09991850f2364b09752f24f44f44f5913625848d2445786d91509329642c5d91a3acc1087887a763cd3d11250d2708d0ba33cb889d95334a6453d4bc68ab20a936c3585c460b0abc84487a96715e6790b16752c95ade56d7d))) (k 7 16 0x6a43ccad96f454b18f70e514e714798452c22a4c086789f0cd5bcbb09113e29ca18e53dd3d2060e5276b09810c134260435c618af585050a9455270890a92262142a8ad15e16608113ca9175612ba32a27c488ad0625744097d305250e51671cab884f97d122175254bc1ea44cb8b0256c55cbc87b92244c4090b58535)))))
(br 145
(br 119 (k 6 12 0x2cc62826a669666c89a8e733c4f424c538b31d6244f71d2544688cf4144ecc29592a22a2af8b327e0d92cc6299e50456c7b94113f2cc6da4e3ad13) (br 115 (k 7 13 0x5d8c11224955919a364574428a98ba5c49293529ea087b8b32b236c36c7f19e24a2a56f4e427c5794f09313e274488a733c9984d52f13e33c2a459a9e49cd90b33a45e49291519e9ca062aa53c7b850cf74fc50c5d88729a2665e4a896f53c9f9ca1513dc3092536d0909f28619aa78a1ade1ea334748a209f29e314b306b29c990cd14e678a793d49d0b) (k 8 16 0xbb26627a4cd051e636c8188492b28240ca72261764146daae1b63449a8ad8db44c6293f2822b253c898d91428a85094140c56ca193d1763cca749c758518a71091ea18c50d4d20a26a50c84abe2e25757713549c9f03585f1a21f85389d21c3442f8171824995e216414728af0e55cc9a9574bc2145e49e94239424951087334629570a124e334c115a30a544128c12b22e2a08aa939256828bc92f0be594a897f424af36c0fc6896b1462a2bb92715110eaf95725e759ee0ee27436c849052b23a4a891625e344ac8aca2a15911236d652a64bd052bc5d84c9592a24e44989d40c33427c489350be57466966314574669852e228234449ad62724148a9351355acd3abe55ca1884a5e5789a8932ae2444489d2ecf71592824947493d2862064d52f29ccf)))
(br 146 (k 8 19 0x56cab8a495b2c2438999de49c2449f8c10af2b2304539890ba285490c136452422a7214657c9f867ade36c9ea120db4eca5927504e71711762bc2ec578c50e22b4a9979296565331422f233cd90912b21153d0cf1ea364ab9b92e219e46aa224e4f46b8ac8bb15e544819411ae67a2697849ca492b2a69f8e72a211628c5d9531ca276778659ae28293a267982ec489491ea334b30af40c4f4a90a12b2544db0ef14e30c518af27249c659e65850f0db0db19c3a5270f519658432c5d8f3524958958cb24e1664c8f343ca708d13230455d7112f24ec48b88c113abe86692f4aca08af863132504658ab8cb304618ad36cd713d32622c538f32a62ec668db0e51fca193306d8d749c5d97117b29649c6babe4f81e4748c50c517637966b79ce1892fa5c49793b1663d44e8bb52426ca08b319a2b4db33d0b) (br 138 (br 149 (k 7 16 0x264618cd1632ee1a2a98cd1227b8a89ae49c1763a5a72d252415e389490af14e3d83c8531761c4548a22fe31ae2738438668892a6244118f518a304f70f749c55c9f8c31b619a5246c89f27a5386d9ee49ce71d69d85688714e52c518c31b649c36d3b2a67989e8f71ea2ec618a314f27e29cbb8a318639c6310f14e30c9927627636c619d23cc6ca161b642c9d8579ae1b635d391d249d05) (k 8 21 0x5044189b11a27c9d9430f3216a794910115e414a794329252c27cafa2642cd70b315e27654d132ae1b630c4c95127685853881302544f343c3346b9052762bc688b18cd2161462cd4936cf71671d642c7b9792ae40ca79ce20a14e42cd3ae22bc6886d9d2504594bb8e9216a78669132762ce29c7a8af3cc4ecbb9431d23350b43c202524a79773cc4f8b894f42cd70579b6334808d91d215e54c798ac90b4fd491531d2a78a986db325249a8a130a0ce2ec598af07132254cf353d3927a73a6618a4fcc488d342594a593d2aa3dca099929e5ec10e3a42b93353c7ba6a2de3dca78b7aaa1225487b8a91969f93521e35d0b0911595241fc858e74fcf309113e1847b8c5059abe858f326a1822bc9a9d25a42bc5690b13e39c9d885a263dd4136c3dc3dc30c9d4d4a09953442bcb48d941527)) (br 137 (br 147 (k 5 10 0x6b9692be2824049f89a9672de778a31ae798a095f2c24149e95b0b3314db1ee1b64fd0b) (k 8 19 0xcb96f1e63642cca99763144ecbc84d46d95a0eeb9aca19aa890518515240436c675bc3348293908d1124e44e9052bd0316f13e214b9976678a31d627e21419d730cd3d4818b789a8811226795118a40cdb1e68788189f3264fc759de42c664798671520670d23588d14224d0927a2ec5989c90528236c599de42c81aae2722844249e9d113d24d3f18a4d4564508ad1524d50f21628c5b4a19b516f5649e8508ad152878a35947584988927a2a4a98c555c6c8ef35c32c4ecd913e2745d85049c9511821b66149a87b2a2678e520a978bb2bc4ec9a92f18a2cc678d90e93024d4a09767782066da5e32c77a1e27636c7a9352063645d83644f8bb4bc6d8ce32c19e13a33c9f4bc828cb0cf1123949f8cb4ecaf0594569031666da5e18c5d8cb43c518ee3361de27ca885094d15f2822822a44c97d7449c95919e578a88cd14214257aca6d8eb1069785693519e858a335c27c6b8e53dd33)) (br 147 (k 7 16 0x518f71122746c8b99ae14e7993b0d70bb14e30c978d7505012be0e71422cc619b9594c09590d71861aed096157c57c97a7625e2447392b3cc35caca0229e4fc979d29e89793f1b235d050af11218a79815ccb1763cc30cac8a71764ec9f1ae858578c31763ccaca5e3a44bc9e8f31a29c8778ad1523cc5395917627627c6ba169a89e8bb4050f) (k 8 16 0x182314568cd12f0a125e4f8a720a5d93b09f99a27e9d9ce3cc4145689d18a25e5397729e2de9995735c6183e8a110e57c798b28910af5e57104318642c678d71762a50110318654cdd8d71eaa88684629423ccb2a7220224c4e8c314619a544488ba94912242cbb186598f31912ca314489590cd13228c54c9daca8085989d186314408a15c4a89b62123a4a89ca27e2ec729529e8578a927a3a4a884e9012921fc678bb15235d0b1e6a185785486ba7259d3332e3022c6264b3a66594438c3152808568451caa889a95118a4f4548809510af0f4991395352f0af10e30a27c518932ea54427c498a32ea5682318a7ba7621236c6689d15230c6b8a796f1b65dc618539ae318668c31ae4c8aba7685a56878eb)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 57)).1 (Nat.shiftLeft 1 64), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 57)).2) :=
(br 132
(br 145 (k 7 15 0x16f1ca14e39c7297629a3dc3047b8ba2b45384296f0a73dc899052ba33c5d8b75841e4568a73b22c85685696e594679a2308ce9992aa6144bc549131ee36c410f2414b88898ad1ee414608c316e4ac5dac2196024728ad10a1e4619a24e87b8cf0c316f2cd3f256186564a08cb394d9) (k 8 17 0x2a62a642849ae636454ca38a91a92745ba3e1669287f15324a4f44e9511a21265da1e3dc3dc25e4cc7b9ae2cc518c317d0ba3647b88f8c64f4bb4ac14e53c3f91332c6793d2663dc9792b4fc584d09412ba5bc4f4a89252b244c5b9964cc458318a316e5d9ca858598a92a23043bc7b84e9011862a52f2a24cc304598a314e3dd0b4ac184598a118225e4fc4ecd0ab29e95149424c508b32ae4ec43c8b216899b604396f122184e55443457101128e0a159ca993d16621c6d9de1822a4b88d12dc6c8cf1ae899610db1662dc978d91ae2e28fa568283296d12242c5a4be8a88d92de2a5591ee4f53f1650521843c8d90e22849e89993f27621c9eaa27285693d28e54c9786789f2ecef0859475849f92f3622de234a390b544164389b12a2ac97d0612bab8a4a504e7))
(br 128
(br 158 (k 7 13 0xbb11a3dc66865a1e15aae88b8d94fc5842e8d9524688798d71ce50d330d91760621e4758a31b2468a48ba9787b85d8cd43c3651326619a39c9d8f74ac7587b8a48c319a2ed0f0d91764ed131134cc2a4739171b22ec668f710e958ca2d63dc798e727e4cd155c4334958cf1ae1461e41a89f10a344124a91761ee2a45da561ae334aea4e878548eb1766d4b892744d65) (br 138 (k 7 16 0x26ca895b27e53c1fc4f8618a713ea393b27e95828d3b296564a38c347c1362a53f13e4ac7b89d0aca9235d3528e30d27103276a085b8a494127e6b8e91329989592726a07635d7106b5045246b86b59c6146b8891762b5590cf1522b46b99a19a33cf745c44c9a8c3159282938ac94912647d170bb2664d45492b06253c2b459a9659ce70c32ce26ca712729214f2dc5389b4d42dd171866b83f99e798518f719a10f26c348cd4ccdb) (k 8 22 0xbb0b745c7988788b1d208b13e45c438cf27e1dc3d952275911f47b89f96b26645c43d3b26c1ce43ca315d29642c899b213e594594611d258c6c9766183592f1ee3645185b90f1ee30c6c8a3206899ae3ac3649d9572c643c518450bb16e1ec22c4f8b72663ac818a335c878cf44c44c739ee226224e958459443c8b92f26c4bc4bc9388a2dc2a8f71466b8eb047ca321e2c229c2293a4bcc319b25e4cc9b1d63c8509d2a482a84d8d7186cc9030991666c89786b1463dc3685189b1b2449763ad5918314e55c7b93325639c274eb206a888193b3325649f86b93f3347b8c30d71ee24e2ec7b93f2b2665554bcad8ad96717649c3295d2c2564584b38bb1ac978f74d43349da5613b29e33422c74a6a2cc9fa4e56c9989f8c325e45c6d8cd4ad0b1d629e3645086ba062e610e27c5d91713a818a31ae3ad2f0bb0de30c4d8d713e4d4818d103789f2165b8449ae4593f1ee9393344d41)))
(br 160
(br 166 (k 0 0 0x0) (br 138 (k 8 16 0x1ee334518334a92de5645d1a244c45cb799d2aa27e5191353c2ec548b32a65bca7ab62465ac65c7b8f5574b78669571b218a2ec711b6548ad16719a625731a219359c548d92ae5bc3cc61a7e5a43dca59233454f0d116e89a4e28e49cb988b99127c818798b313e29c91866a2e9f85d8aa9592fa3645db22678274538c114665ca8a7e2aa2ec819671d658d1728e1ce45c66b125a5711230db22e1b645c8189f09d29dbb26c49d7315a54a4a1b633c2b47a8cd39c334798798db35d5b16e44c9384ec939463643d4cd22656d7f4cc45c798deaae5c4a58f72fe44c39cde9a32062caab94f56cc489389f2462dc7b8738b31861ae44d7f16557d5b0f719e35c5b999009322de8b393e3654f67535) (k 8 17 0x13e49c7a9b71672c2a59710d719e3d4db19a13f2aa3ad2f2e23356f0eb27ead8669272e21845489d27e3646d8a599e27e3ad5b15725e36c75aa2898a315f2ae33c27c6c8a72e62a6678e72ec304b495f2c21743a46c9ca1ea39ccc87aa5e6d92b49c49c549472e236caf8939ce51a1619a3d4918cf2e222452c678cd1b65649f867a2648c44ab627e4bc778cf226a8a061862cc4f93f1e619e335230631ce35c798cd25e9595b13325e14635c458ef2963ac33d3f5cc35c679331ee544cb0870aa334a88bb2844bca893319e7a8468a119a2745186795230cd944c28c4f9511d24ac938a70f556c9987aa268181e89b08a27c2a8bb0a10ca3d5b514e19e2cc7a88714e3dc2c889142334da9b216e1a22a85915a3944bc7b86792f1ee1a85515f1ee29cab92b6043dd611049d45d35)))
(br 116
(k 8 22 0x9d24a174a68db12527e4d4979031ca24a3145190f1ee4fc9d88729640c8a93544c4f45d93f062594628e530c2849293d15a194cd1153ad7107792b23e828e730443c43c9b13e1f4438db1d630c7790510b1863bc818e520a8f89e90549d8109589924a8589391f4f46d92f18a28442c7b8cf23e4949e92f1144544e8eb0bb19e3345d1b63157109d18243c7b8cf23e28430d0b27a64497aca122314b88c321e47d7d0f719a19a154a11325953520aa4839c93a163dc919051132b69a8b483109254c9f89f91f20a39cc11236049f0c119e6d89d93f23e22487a0611f5245699d3524bc9aaca176334568c133221eca905082ade4cc678ef0cf28e21c66a1e47d814f440ca397116e3dc8f92f27a3bc728eb315591712ca33c24e57d0b19e51d0f0cb16e2e244cef19e828858cf0d21de1de5b8cf12b5a4668ad224508914d561)
(br 164
(br 130
(k 6 16 0x2de1ae9e8d113d13a3345b8db16629c6c8d74acad8ada6a13b2dc348911b65dc668a993b12236c5d9ee29c9f88b9ae29e22e35c6f19e3343349db0656ca99514d499a2a42c2cc5b87ba9e2251f)
(br 138 (br 178 (k 7 13 0x1363d44fc7aa6659c7b90323e4ac21e3dd2b1bb24e3d468a666d86190f2e63d46b8f71b61ae39c43d9b4ac35c9d8e70d233cb39bb1ea4fca1a668589594f2c63dcc482c85107a30e3dc35052508519732cea886194f24e35c7ba1634535) (br 154 (k 7 14 0xd724e42c4cca791f21e42c93849d4f1a243ace19e39c4ec758e714e2cc410e70aa30c468911122be60cc49696c459c60c999ae30c4564468a962ee2443ace714e33c858d73dc43c39c87ae63dc55c8f93b1ee4cd8509164444989332133614e2973604d8ab22e26e46045d94f1eed28a9132054cd) (br 172 (k 7 13 0x798a71ae42c9e97313b39c1048d18730a554e28b3aae4ed710e71ae714c104c8f3304928b193d1e67394317121659cbb8f319e50d3f4cc604cc86d8771b26093f0c885d30459c7995d336c0a7a1ce27c29d3b30e334758e2989332548f75cd2704511a4fc549170a91d627c3351709f2e233c8d6151f) (k 8 19 0x1d86f3ac6d8c319a35c22c7b8bb0c328d0b10b1ce1ce9f8f74ec28cf315717660c8193f2c64f42a4598a10a925629c609b64f59113e376b382389f10f3ccbd8db54c2ec51a163064f4b78739463ac40c9f93e9da4a21e28ca584e93b15228c619d68f864ce723e43c3347394f23ea98eb4cc4ac2a44f8f749c6792510317152c668f723414e3dc44a4e1ce929b61ee20c668eb15254c818b59710891662a4cd12736d9b09b0f754c54866867182738c610626cbb8a72ae19c428554afb222ec4f92b1b23dc8fae21b63dc938b8a3e6091a1ae4946c91f18237a1523045d8d7132668a7112714d08db66c45059a4e36c8f8b795b2ba5b53d19ac08d145c2a45398314627a1dc8bb221ea114608857144497b3cc2a46d8f717628c3dc6b8a95bc45c9f27e22e35c6c8e7176545251771464ec5ccbb9163dc9fa4e19e35c33c6b92766c2764f47bb4ac0835cf709b13a136c097349c9e9257144542d89)))) (br 158 (br 178 (k 6 13 0x2cc225911425844bd2b19e1668f828457d610999995dca99633124fd2b23e858cf0f51ae33461c679712e6b39894bd0f) (br 184 (k 7 12 0x35c618c51522ec2a4958cd4ec7a8778b714e4cc9d9e62564fcdb92f30252c5da1627e3ac7146c95213a1143396f3365d8f71a93342ec52c2356f2dc35c7b87bad23345da5e3cc2cc5dad6958c48eb3223129f8c893f0ba3ad85495170bb1b24fc518858d91762747391727e2283518a3ad1f) (k 8 16 0x9d95f2964fcb58bb5842dcd11821ee54ccc977604e28de8791821862cd7727e2d656c938f7142d096d1272da66c9d92b2ee2be5b49f97730cc1ac22a65ac6856d6045d12b2b62b65bd5f0f7176495530a70a3112938c519e9d91f11724a54ce29e6146114469510a31e633c5d9852e6cda5e87839c650f50a41a861093982614338f72a25d89d8f5166122289461226946b9521ee1fca596b3222a45d861142494428457144ea1630247c9384bc9f8ba334f31ab0911e4608f727e163332b08738d721e60a4a32236c22a5e1868fa1624e4ec979673022ce5ac2cc9293b2ce5acc1ac2d4849cb093f174f345d59))) (k 8 18 0xa30f753c978f30f71ce67c5d8c31ae55c97a5633c1e4b19570d61f497a3e40c30c548978cb1ee1326193a5445d87a8f71a25444e91f33c79a1e2e230c658bb1122a42a43c96123466856ca923e2b6344791764ea2e0cd25e57c519033648f88f8cd0c52a4d894256c4ec6d98312742d610a30f23346d88a2746848d0eb11a3342e8bb1ea0d628c8f85490b23e2e9b20f221cc55644fcb789d23e27e5cc959420ee39c5d8d9304314428f505118a36442942276234448d91223d48b982d0afa1163048591f0a317621636c7593b4cc8186b89f1b621ccf23e4e88590f1220d44e8c31763ac8f98ab888f90b1e61965546d91f206b88cd54525))))
(br 104 (k 6 16 0x7a9532ae3dc1147aa1e24626c438eb12236c95b2a12f1ee2843bc7b9225d87998143d3511316e55c2445b9ee4fc4eccf1b643d152062ca184b096d0a126c3288519e21c4884d9ca28c56872a763dd05) (k 8 19 0x14310510e3353d23e5547a87d26a22a35c7b90326a4c81889f23427c7a8c31663345184f9131ae3bc8b8f526a458551eec087a89b1ae608858e51de44c60867a0a35c8a81e8738a330c548519ae3353d14e206554738739054f4979131de4d8b888d1521f4929ea19a2aa1ce9991f454828c133a4947126a0883e8a90bb414c291527a18516641472a7a2e87b9131ae26c9e9150bb14622635c249161547b8e2c088222642c8b89109b1de27c538790ef19e29c8b8ca1c48d19a1763d408a54a4e1ee28d131ca4cd3d0fa1e632c7b8cf22635d0510b0cd69442d890a9614518538c330a3bc739ca07d19121454a2e3047987786918289b2a92ac22263bc668a313d22a22c66b020ba27c728a30aa44c3e89b1de2265d9823148911f1ea584959832261125d86199a14e3dc6ba0a05d3bc6b8e511f41495a7a226564778e514e0d744d9549551)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 57)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 57)).2 (Nat.shiftLeft 1 64)) :=
(br 78
(br 132
(br 104 (k 7 13 0x21c2b44f8872bc2344f8bb10e51cb893b0ad1769ea1e272126214299768f87b8958a91869794713d19e4cc7783395221c458c344cdb0770eb19670c9795b13f272518bb266578db1a71265cc5d93328e22ccf08b0ce28c508359732bc9d8ad3dd23) (k 8 18 0xa317123e5d82895130a2452320a0d628c6b88f8b71ae8292322c3ac5790514e47c878d72a44ac3391f1ce64c65897b0a0ca5bc808ad21445861089a16246738d70cf1ae39d2f20a54a7e246164a592510121e25e5190b182284539255f4144618a1246a686190b29643c898829510a24049595e3044acb786915e44c5924ab88628a090a114808c16642bc504a389b0a229d2f10e48c35cc49470c243c9285133c1a44389b1422bce720a549b60ce15e928a706112236c6ca5e0ad2565095107b1162b651cce91f284a8a2658448a0a25e30a2a4bb24a739de0ee3acab93b1b25a4438a71b62b64f4e712b3bc36c65a1e1b62e62ec578d92be9184da1616e5f42c9392f282b220e7184a69055843bc978db1ce43c338878a71843f82d9731ce4f439c538ce32c26c578b08631f4a10508ce28c328a25daa21b63bc738b98d923e3bc82a6632c3f96321e1842c24ac309862854b2444bc95961504e5))
(br 128
(br 158 (k 6 12 0x36c43c9da2e3cca38e71ee4fc45cb98a31e64fc5d95e3ac44c8592b4cc44c6c8bb15221e3cc858bb26644c1dc5d89b0c23448d1152f) (br 138 (k 8 15 0x1572064fc8f8cb1ae504524999272f22064d53b0cb2d2a394152c2764cca5a6a40ca313513522ca093f3dc22c5189f1ee4fc30ca48a49ce8194721e15e21c6ba2627657ca09550a226c5ccbe94135c4fccd95f21e54c539415fca1a660234eca989d9ce51c24cf74acdb12729639c43865a7e54c4d857a5628c4ecbb9b6798a08959e610c818568cb33e50d271ae1522b435c358bb10430c6b8f2a58618a08cb2bc87887a566d820cb8893282579ee8b8738f723e49ce9) (br 160 (k 8 21 0x2a42bcad94f10315e2b44d9526d86b97552c214364739571a236cd398635c27c448432764fd550fe978a58bb4ac32c95879a961861fcaaa5e938f716936a55421cab8da3062eca90bb2ae3dc6188d34411a24ccb35621c6c8358831265789b1ee30c5d8ad16e9a84f8851862b46c8d74bc9d8978bb0d64fcab9530a796e35d17276344f309314f2ce27d0328e0d740c309634d4459b612f1166b9474cd1309789f2964cc5195327e36d130a31b66189982dd2f18629d2735d0b) (k 8 16 0x10632c799572c62a42b456cbc8571ce234af14f0c2619b618657ca78ad06b2ed4b0c31ae59c30c578bb16ea48a592717b286b384f5e52f0b724e7b8618611524fc758bca4e28c5cc5b8c31464cc738eb4bc45cf747c1ae9787b1a22061761ee0dc3c88366c9f03495e76c568b72c21e46b9862ce5e49396b4bc35c584df8ad27c2dc2eddb1ae6189393f4bc4f45c30cad99b0ee23445cd70f651c22c4d89793e1ec43952184db44c4ac5799728e5e413c499432c6a49611ee13630c568872563dc53c6594925e1ec89811952579b6878518a917636c2ec5194b15a5aca89611b661899845cbb27c2ec9398636c4da261862dc9391335d0b))))
(br 160
(br 138 (k 8 15 0x59d172aa24622e579ee15e1544d99e2b6714ca9810bb10344ca787b8bb19e24cbe9a2ce9552449285cd2327656c81854a4a508bf9652161ee918eb0939b65a513177246a787392329e2b4b99332061ce2b4499171b43dc9d9175c444ca91a2aa8b98eb22635c518bb15a22e18a26c569b6b882b4cb2f6284a9494410550b266433c5792321639ca916f13624c1b41515a5942b4678c1664184428578535cc4d9526d87b89395f44c6781851314221c21c6b2a40740888927d351352be52c9989a99e26627e9a9ce53c33d2340c33c33d4f2b65545f4899732b66d8c334591) (k 8 18 0x24a3649d95b28e4cc9389994f27e49caf19e15e644658f326659c6192714f2ae49c629471166d8498ad15e554a68c327655c4f8d724e819530650c62ec5b9232b63644fc6c9030978d727240caf1762dd33246678f74d422c938db20692a261224bca38db0bb15e49cc09633dc33c438d71862b45b8a11471866c8578cb1b2584f744c1f439c6897d15e40c679796746c8298f72262245b8c98a12d25e4d10942bcc48eb226226365611ee5a44156c39d2b0978d924eb78bb15727639c6d8cf14e24448d890d636416e2095e7b8b897d3025fcd58db2da19e59c6d8f716e24e62ca9b5e5a54f51d3910317627c6d92f18919e31433c35c758db32d470a13649795209f52c9589b0af36c979ca5c427c7292f2e2b7a4a8b87986d88b1763dd1714648c4bc618d71b64fc6789f44c4bc7b8bb14695891ab609f36c4582c88b09f36d132563a427c72a965c4394748cf2ec49ca34950b))
(br 116
(k 7 18 0x2725a49285b9230f640cb08871654e49289222449c8f8f716e348ad98122a2ec5b8879251f4859271d6a483110a1391ca5b90f1963dc858e71b628c538ad12f0b744c6d9151ce578da22a584584958a32dc584a4a4e1ee33c5ba262c2614a48f73ac568c219e32c7394d15127e3bc6793d22624e36c8a8cf4144152f1ce57849877216256518cb12f216a494d2ec9112729214e4149b0bb1f449cb892327e4ac9291f3acc1)
(br 156 (br 104 (k 8 16 0x770522ec5689b0870ce3bc5683388723ec3a2610a2b5c31264ec5489d87710e4f4549471221364f52718619e54c9e9572762ae49c33c9b2b44bca910e30d130f728656c22d130af1ee9d8c3454db07725e4f49389f28e3bc2ec9d8a33dc4bca399e2ae22659445887276284518ad3dc6d94745433d0348c36c7b87b893624da8ef1861ee8f93d09f11a2fa428a998932cbb11f13630c47c7b9134d4ad08d2063062bc6d9231869a94d49d1713324e32c3bc3bca988d21e22c8bb1649cbb14630cf3) (br 72 (k 8 18 0x54c7988325e4143589b0cb2464bd030a114643c8b8f31611ee4547995b1c910f24e48c8ab2229ec09615e44ca6a0ee0ac8184f1ce4bc8b8c4ab649d4936c44c9290321e45c3dc9e905624739de2764bc9a9171960371b249d35181194890f719615c048fa4f88a8ad8ad99e265792be1ce66ca9893882c08651172b633d6107d14213e2848d1e6b89a112f23e45c644f324ebe86b9331de4bc678779e625e3dc9a90349d051b4284b08879c311ab89a12fa41445c828c61ae57c8791728e584418a112711a43cc4a7a6d88f87b0fa29c509053bc20a9e92b06b2565843297922a4f4af1464f98617933249c538c31b4a4851899256a698a22e1ac4d88b1232e651c9a9490d662445c458631eea989312326a4f8691ce65843d0328cbb) (br 176 (k 6 12 0x871ce35c619231171ee39c678d711330d351351e64f4678f728e24e3cc5d8b744c7387ba46b28729172928286183d86c90326628c9599139c61a6a04a48c428c51ca39d650e52ce5c4a492b0ef30ccd917414a1) (k 8 18 0x12b22645451c89845a2a3653531223e1ec8a94d226594c4ada0b745c6da920af454a691f61413630c5d9271b63dd17072a9a36cb289a8db246cea261286c8a928e44c2a55b22a30c3bc5d94714e2dc7b8d722a45c619655e414e8a9792b64cd494142a66958911a2a635ca38e725647d654f449c978e5226494a48938c313644c9584a28e1529190f6249e87392322ab289e8ad87792f44c8b9ca0fa4bca90d922a59499a92828ad985256a6b420f748c73881a4a4548783d8410ee0ee348979491861f41f45b91f0b7614568632262088987b1b612a6a0f618c5b85b8ee234578621860d714e82a063688f9231464944683688d0772ed1316e728ae27644c8f90f1de11a538bb22c234d95c45349a877a064541ec978a699b44c918c514e21c2bcf71864f4db09b1de49c66d432b61b63bcc305ba7a3646ba261868aa0a1231162a51510a1f49791f39d91)))) (br 168 (k 7 19 0x2ec5385b89f42c818978a12ca4f4a78c32a627a6793b2bc738eb0d72069589ea1e3042bc7394f0e747c9e87395710b4f4c1a568a86d8bda5e23ec4a4a0a70a2284978e7394958ef24a1ae4950309f15a429b21232ec32c51a1e27644d3d20631244cb29472ae4d451ccf15b29248ca193d1464acdb454d1) (br 130 (k 7 13 0x6b8548891ee34250c9790a25e30cb70c315e224cb45c998458a905d8af45c5b8f71162a5352668a81bc311b22a44f4a79868f88f9730fe19c518ef0618a740c27c47d031123dd1712b2661b64fc2306d2be4ecc49170a44ca2a578bb24419642c7b8af2564f45ba2e4fd61) (br 146 (k 7 14 0x8f8618b72de2bcaf8cf23e9d8458db1522ed0b0c116727a30c3c9961824fa2e22e58467915122c488592f1de2a4b08cf0a245c3c93d31236c4506318640c8b8878e70c32e22ed0b22e4885490f1763645c45d94b2b6365173057d) (k 8 16 0x15236c728631868588f8f70f72561a8db1831965e47bae28b8958d92b647c36c4f9462b649caf0f70d628cbb2444ec28c5d8f743c438cf2060c249c8587b8c316eada2eb087b91f18319649c3dc9789124e5789911f2a42ecc345cd112b0822a43c8468c51221364ac7bae21860ee60aca6d84f8f730259c548878e733e276d498925630abc8991790c21e4c30510ce0ee7b8cf24e2a443cc3344db4d41ee4ac6d8cf35c4d422a4e30c284538bb16e4d436c938a12a4410f2858c18a916e56c1ee608d16244d485b3e26a939a106d8c3152689a124e2347945d1503118232c4bc9d9362bc5489f91f22e30cb5a2a22a1658910f2be5c4859330309991528b88d09b11a08d71344451270ce4cc26454a5e33c8f84bc6092735c8f8938a130d0b5953d)))))))))
(br 128
(br 132 (k 6 13 0x8d2a434454a7e3644cc9784c93b116958d742c15e214b495315242d2b0932f230a5c46088d0d72a4af0af1ae9988b216898a736c2a4e7) (br 158 (k 8 15 0x28e64c2de57a2e4fc8586d8af1ee8785790f1361ee2bc8788ae286188d1b22a45d14f1ee2924ecb79b61765cc9f1131462ec8590f2a42a427c53d67226e288a2924fc7b9731761526c8ba9786d89b22639c7995322a4ad3310b0ad2ba1ee2ba43d812264685d0bb1362648786c95e3dc524cc9853565ec428bb27d2f45c304b78450a319a3053322a6dab219e30c6b8db16927e52421c7b95321629c5b8a91769588b24e878f31591d628c5d92744d65) (br 160 (k 8 20 0x13e53ca58a9039cd72a4db1ee19a3dc4ec7bac29386c84f8851861dc628d92bc7ba5e2ba264568bb10a24e3dd3b19a19a6ca562965d45d451d612b68184d89311733421468849952ab8b696719a3645482648b9792bc4189b13e6d866986818b71351263647991715f3065b4b3a0616e59c81aae5d8a31d69784289f1ae4fca386c9b12ea684cc97d2b2d59570af1351b28b8d127e79a4e11203b2a4669ae51d3344c22c364428cb1ce8b93b14619639c9d8d92da584ae87492f4d49fa4e22e36473a568586f4a395f16e53c7ba262b66647b95945c3349f8f72d227e8995d1a29393b17d2fe44ca39274cd15) (br 138 (k 8 17 0x8f87588714e26c61a562668186b8c351c4ac4d8630ee52c7b9670af1ee15e7493e5643dc0c47b93e40c8d4d435c518af2a45dc5397f28e2ee55cb284f9ee39ca3a561ae39cb38f727e2b25245687711a33c27e26c27893264539571ce3dc448f25782bd2b0a71cebc9492a53536c49c9d9472a639ca58a591328e23e33c5b8bb1362ca26c358cf16ebc84d94652453d4b4d4a99525642b45199b2665dca992b36cf30f715e4fc5d8c316b1b626c6194b10e0766685394b1b63dc4389f13230c5d0c10c2334cc8bb1a72a4dc8993022242a5695f52b0af1323646094b1125a4668a919735256c56ab2938c196312615a224db0c31ee1b63dc771e4264c1903296224569b21123dc5797624e2bca94d517) (k 8 17 0x21e3444f90309b1a227cb70b714e40c990388e730c43c739365688906911a2244c92f18356415abe88919666c4cc3d96535d131492864bc4c93329e44d0f06595945d1f25612f234c18991ee44c448c191f226798e749c12613636c388d28b8ac9991031b63688b87f19e43c818db1248d1030da49cac9612255d2bc28c4589b0a330c234958a32b249c9785907a44c4c95e224d910322e0710dc308308d64d89314634461ccc8f708791f21c898f756444d5127c21c4d83d0c228c6c8f70d949c154818f31b2579125d8eb0cb16e33c878bb30224e40c9f90f19eb08678678bb24e8993624e19e5e4468d945c53cab89b1260e25d8d195724e5248b9e639d2f19b0fe1ac498431ce4bca786592b43cb988b88b13624d1336caf13b15e53c4c89b21652c4f84590b44c32c85a6628c938c294329e04a5d441af2979ae3aca9)))))
(br 104
(br 132 (k 7 10 0x8d10e51c2cc0289f2ec5ec7aa9e10e2442343489110e5da3e10a28cce8611522444cc4cc4397612221c5d99e89a0a1512665d85d9332bc3089993f2ae2b4594af33c184044911d633c578ad3dd230911261fc518918af3dcdb) (br 130 (k 7 20 0x5e4a798109e40c618999031de5849f83d87710e4fc9a9871262dc2bc5b8b32eccf44c4d47b93b4544cc978cf126264265131862145da3e2de19cae89587b13b0bc7286726616ee295124c818a31521dc126a88a32444c85b8a31322443f89317937a684b89653dc9f84289326a244cf45450cc991f08926a2a64fc9db7a604b6a2a0ee27cd7af28b89a8bb2564bc778a30c222e4c986a4927) (k 8 19 0x12723e30c2bc5d8a959450c4989f1320e4618b30c22b254a2e2b64cc5945e4a927e52ccf1ee16e36a49caf1320e51750448c245592ea3cc8788f9731de53d811322b55108b9572964cc8192621e0d6196569412fa534af3dc5d8428ad09322e2b4250f22a4610af0eb1667b8bb20636c878779e6b28b29871964bc9390309336c47d171171e65d85d92725e54cb08ef0993cc9990f0bb36a8b96e44a7221e44c61827d1f186918758bb1528b8759891862ec5484f85f2ce45ca99890d210445c430ee49c28c4c9866da921ee45cb38db2ba2b653c5cc255e5410bb1d64fcaf98312b3dd510f72b62f22ec3acb988b1662ecf74e42dc048cf0f7176ce88954443ca38a928230c938518a926a22461a926daca21e44c6191715227c5b91f113266a09515f515)))
(br 160
(br 132 (k 6 13 0xaf0cf0c231451af6394a994f25e19f126264f714e4fc978a32760d92ca544f748c77a561de1de51c858db4bca59390f748d13) (br 138 (k 8 16 0x26c4589913e2bcaf9332f248cab89f89f216938f715f16e3dc4fc6da4e4ec99ace15e132c48b997f15a148250af04a4495f0e22962b4ac9735e42a4a99352de2a640c565172bd230f327e5fc9d95f4cd5b11327e0ba7391709f0f719a8b8b498329644ca949c9c84494b1ee226225bd0af27c1845b91315e3dc4c8095e53553c40c9f851af21c415e104389365cc5d1b515a4685ec81ab25a4ec8ad1672c64fc5191319a6087166421c4c8a913b22e5fca3899226d489136228c184389c90b2175b55c525) (br 133 (k 7 15 0x12f30627c728991b2146d793f1ee1ee6f4448bb1b66d5170cf48c594658d91ee33c33c199271d23dcbb0631e651a261461220dcf71653062648b93e4bd2b08924628d5b0a91751b628c458e50bb6846112b1ce394519b219e28c73aa222525) (k 8 17 0x1b2394278a31de36c74877ab64cc5392b24e4e45c4468a897933cada4a28e36c678f70d91322a4388af1790e2ac87b882ad8578d91369586689318a52c6d92f16315e54cf72de15e5845b96f13695a7229621c668438cd2ec978cf0358cd10a2a4bb2062e2678721742eda112f332164228cd0ba1042bc54ac26c86d91292a2e0fa224998cf1172061dc518b32ec33c4d87d16e548189033023d43d46789218445c27c9b1ee28c49c819171de584af2244cc679322a2568a91c440c6b8a31ea3dc32c578f530240d510a910e4bc458b30bb33c65c8b83f35c7b8919b522e07e67575584d913324e3647a81ee26d790fc518f52ec8924433c758a31ee1521a4ec9b2208b192317d16d5946d98a4bc2cc549c92ca2c66b90316315e224ef364ad93313516d2c28b8a33dd3918217610433cad95738a1746c9525442444586115228c4997b27e40d7149513))))
(br 96
(br 132 (k 6 13 0x24a18c998992764f44f505082a3e43cae92f12f1ee184a69595e4264d927a9f87b89f23e1c4c49692c24ec42cb08d74140e28f9611652e27ba46958898912c23b21c49e96139cef0d72564bc3590f1ee2bcdb) (br 116 (k 6 14 0x5d8af10b4153d24a15e2cc524314542ec7590511643c778b719a26c6d8bc9152c236ca69512bc8910b1ce2bc7b9151365687d) (br 166 (k 0 0 0x0) (br 164 (k 8 19 0x39c209810d622c878db2a22246c84c8c31521488b96b2a2bc8ab8bcb123dc8f8ef176132549811833024cd6156442c3945992f266bc847c8b8f752c6c9322a57104c93b42c47d810c639c8b9610c321619a4cc8319626c6c8578a947d710cd1061843593b6248d08d1de26c6d84c8890a716e4d91f18685aca12227c958d911a3dc2ce3dc8936c4cc7391f27a3644888d2562246d84f4ab94b4ac6daa67987b8b789da1e12236c61abe19b5658149c59cc09772de4fcb89434cd0b09f0de56427c599275e422c2c8f7264264149522b26048908fab21b63dc6689b5c48d45d152fa1ca3bcd89610a325e57c9d88d1322441293d362e289789f23e28c6d86b2161849d87a93d23ee2ae219645c6d88791a264209715f525) (k 6 15 0x8a9a103a264264a715a24a264568318e729c8b17615a244208310e2584b314314e56c999611ee24e584448f71462ec53a7a42c978e717d494e512511a77829c6590b0fe39c7b9ca6145d8ef25649551)))))
(br 168
(br 132 (k 6 12 0x15a2644889288990525e4953f2563bc264958ef36430848976b88738931d6314338a70fe58c3090f09b1462bc4f8a72ece5) (k 8 19 0xc242c0fc778b315e5dc912561ce2b49d8eb15e22489a06264314568b708b2ae2cca193f3dc27ccf0912e22b44c94f2ce56c8f853c959672ee5e4af09b18656a6a7384d93b25615a668c342d1508a9711ca28c598c328e4885916e1121c47288513218467af258505057ae21224544bcb4979312dea0a9e8678cd1766244c885112928429893022ec4497d2a630e53c510af126264518bb14e618cd0c98a31666a5052a6818eb1ce2764fc6196f0b347d0b0bb19e2bc8f8f306125617647c3090b3024ad714f50f0f720a53c9f9650891ce4f9031050f74ec8590f0cf21e3dc991d622446a6a26a4f4c1861a1630679a568a88f90b09123442c54c978c315e14466899206baae292a9225e47c8984bc40ccf1de898918a314e39c9590b5d4bb0cf14e1ee33c53ada44cb092314914447cb089919a214448e2828828898bb14e3dc739ca3bc95a7a14e524858bb15e0a2ac871494d9))
(br 176
(br 56 (k 7 17 0x6796733630c818a31ae3dc738938f742c2a45688911a0dc9d8f745c45c99a7a1125c50524a1ce1ce48c8b9792ec6c8628d91ee3bc6b8791862445d0a31366f4488891172e23648d33aac8348610c336445ccf9331e656c6c84f92324e3bc518f72ec894d456477848cbb11224c4f903266898f7256126314b8a1eb28b28c34153929a15d18a4f8899524cca690f1de39441435c8292359477a5649509) (br 72 (k 8 16 0x40c6b8f71ce2b62a47ba2e19e2ed0b0a3206a495d1590a340c40c598ef15289a722160d218c048412a422c5990b152a493949422648c6b9861468586941442cae9054244ec9593329232c6c8739791b29c98910314e5c4878f319e42c8b8209170a3524d94d444c848a753428c53877986828c224e06b3125d8cf45c2ed0b12322e0a945c87ab29c8a488713944c799b2424234728c32723a4858959392664ec6a48790b1ca15242c72b125d4b8a4aa48ac8e54245d05d1ca2924fd0b0e91b2939234153d06926643c7b91311727c4ac919352261a5050db1e64146c8e92722e94d0e90ba20a4d493a9202b1051e649c534d4691491b285976448c5) (k 7 21 0x9194b1464cc4cd0321e1ce48c8b8f70251ce6c8894d443c9d9813065fcbd95f10e5c48192b24639c43cb397b1ce5c49592361c7baca26a214728d917630d0513b1174946693312714621c669036249a86d92b1ee33c24e36d3519e3dd0b206b290552428cbc86b90f19e7a8bb0e536448d890a31163bc368a70a71de39c919522156520a8494d0851862cc1b4618cd2b4e9)))
(br 72 (br 192 (k 8 18 0x38a47c679172fe51c454ae97f28e45c2ce50d351eece97127a388578ef1ca6748593d2241764cc8f99d414e914b2064cc33c8fa160f52e653d272a647d7911f26642c564669331176157131218636c998991855642b233517176c48ba0e72bc2bc7b9b1565354546289592731224e565170f72e230d0b159067a164c9791753d13529e4ec679332163dc06c6794f1ee3084eca995d2968f9334f447c9a9332f653c338db13519a678bb89f19a4ecf74550552428c4f83897916635c739521592a45988b8ef48c29cdb11714649ce720a11229c5184146d93b1ea4f8a366c2246d9052464d58916622e5e4c28e939dab22c39c3385d13510eb391f1464145649d91720a388e92f21de49c8f8712465e4d909917120aa49591d25e53d17d30a4d4a69120da5245498a578b698534239c6d8e92465e44494d26a415990cd146314748a713b26647c3657d20aa486589922635c448d936a5e5353dd39) (br 132 (k 6 11 0x2fe5ec378f719621c2085988d10e30ca68bb1cabc9050618e515e3d4b78e261410e4ccb35e45d9b22165d4dc8d90e225e33c6d90f5e4c5) (br 116 (k 6 17 0x19a5247397613e618db0cf2be4ec7b9792ae264ae91327e47c4d4bc95924abe85d2bc47cae9b54144bc7290b176414a38f71469e8579152164f4c5) (br 156 (k 8 16 0x22a48c7b81a96647c53ca587b94b47d1714725e3647b99a0c2e488a9c95f48186d86d9174f4668a30b336419a3489e9362cca917453c3186922e72430a9a1b611a39cb318629e45c739891463ca6a26a226188c50d21846c8a919a22a724668611b225e2e9231171ee27d4d5b44d4818a93d41fc5486149445c899b91ea1ee364311791753d1c48284ed0f23e3dc625170a727643c7b99a066a4a8b91f1ee2e8998c31321963dc738829a845c57a2a28c7b8ef19a4d4819b22fa4d49291723e2ec611251e66840ce3dd1723e97866c878790ce22ca5a2e3dc1868b92b23e978ba9e8b388b3063dcd897d0c21863dd151464cc66a0a31549) (br 164 (k 8 20 0xf71b63d44c8928e726647ca30bb0d628c7b8db1365cc8587390b4cd59153276668d88bb1e61866a46592b13f3cc858a30c32c66a49d8cd1464ac9f9836152519f2964ac7994f1ee33d1f10b1e6998ba0e713319c2349967c53c73ae62aec487b8cb4ec61c578879bd1e4c34d44aca98cf2ce4d464d331ee30c5aca78f31464fcaf9335b414a0a2f647c658f712519a4ec6d8c326a414334f71968a892af23088f8a32ea4ac9990b1ee0a747c998f7216828998a919a1361323ca6a2162e905454d90db1e632c2568793f1ee52d170a730e45c9f94f1ee26636c958a327e624b58f76f51509b17630c7b97342c4945d9751ee4fc8794b25636c998a98bb1252ea5ac9593f2968b9e627e3dc5bc518db1ca2a47b8f543d2f0a31ca2a50b17426c859170a673430a0a9e8c5) (k 7 12 0x2064fc918e71ee45c8f88f97314e35c739172668a80745488b8c30c622c779050a472b5226644cb592f0bb22ad491f0e51865cdc511723e46af29e866d131ee4542a4a38f72663953d15347c55c7b8bc93d135176578e51ae618e76a585)))))) (k 8 19 0x1ee45c9f88d0a922640cb9a8647c5dca990b1ae39c8b93345447d0511f3d43344c8a925e44c9991f1bd2664bc8f8a31748a8568bb22a28c8d09313682a7a2be1bc81837a2e39c3bc418cb2464147393e1e6414bc8e724c4bc8994721e3cc6c8829173bc739361ce7a88b8779332cc5199a2262261749787919abc8f521e6b827c9e8ba66cbea4a26639c978d92fa50c8f89194322647cbe8f75b432c6192b22a47c739174f49295a15a2ec348cd1172cc1dc778610ce22c2bc8b8e70624d8ad14634e4ac9f4f440c9a8e53d4184728a30e516627cbb4948d0a90f23dc3689f1ca40c4d47a96d256494879ae1263143c8af30c3cc629664ca7204a21c7287915a4145cc3b89f15a174828790e435c5d8f519e27e39c7a8d72563085790b1ee28c958c326428c9589f15e46aca11a2ecb687913213226c5992f394d90bb15e19c658d714721e42c6baf2264c51de848e9)))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 71 closedC2_1 (br 57 closedC2_2 (br 64 closedC2_3 closedC2_4)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
    have h141 : c 141 = false := hFq (141, false) (by simp)
    have h148 : c 148 = false := hFq (148, false) (by simp)
    have h155 : c 155 = true := hFq (155, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h155)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92) h134) h141) h148)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = true := hFq (100, true) (by simp)
    have h99 : c 99 = false := hFq (99, false) (by simp)
    have h92 : c 92 = false := hFq (92, false) (by simp)
    have h134 : c 134 = false := hFq (134, false) (by simp)
    have h141 : c 141 = false := hFq (141, false) (by simp)
    have h148 : c 148 = false := hFq (148, false) (by simp)
    have h155 : c 155 = false := hFq (155, false) (by simp)
    have h162 : c 162 = true := hFq (162, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h162)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92) h134) h141) h148) h155)
    exact closedC2 c hn f1 f2

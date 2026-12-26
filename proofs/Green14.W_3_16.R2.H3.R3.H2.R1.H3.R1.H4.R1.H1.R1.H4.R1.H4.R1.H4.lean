import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 154))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).1 (Nat.shiftLeft 1 166), (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).2) :=
(br 115
(br 128 (br 139 (k 6 13 0x9d0f258c48cc727a2542742755714540cb194e18e4d94f13e16f0e548c9d2b224c86895a8a1d2086b98f72b20f66c89c93d2566194531c2549e84530a514cf2bc2745092f35c2964ed3725648cc1) (k 8 19 0xa12824ec9b8891363ac56c578958ae1f43f86913d18e47baa33c6284292d272194678c56143646289d5c429e2ccc127226c4f8a31423649b8c5394a981841dc989424a9850ca0ea2746c887146728b995508a51c989650ca9c854cd90ca3944e98614f2e62aaa9a62608cf10a8489f97311253c328b70d927230e4fd4710e638cf10916665ca79732561372cc4e88b12a284c518e758146a389d2e22cc498b7514a492b2a6272274a59651424ac4acba8e92b29198e6186386529e2a63a46c8ba9631d6b88b74aca4a628f88f8b72562b22dc5394b1662e253d231223949598212a678c542c5442550913a5642b29894327e6c89b8772824fcb316f13b2cc8488527e29c8199e0a713a2854729e4bcc309d1d61865994f142628ab92f2b2214d296e25e2546d94b0b32d61b22cd2321651cc71451b24bc6186196653c4f98a2a21863ac98a725ba56868d7)) (br 116 (k 7 17 0x30c45820cd909f2aa4b56728e638618a71722d42d45c95164c66a7e36c4c4478c314e2e4594b39512e24fc58c9f94b3bd4707317233c538b727c48a3e1ee274488618b913a778db27e9382e4629272cc2e52b1b68586692d28a4bca089521248c6da0e1712cca993713e4f45392d1424cc5a89d0cd0e22d44898a25a28c5aa0e2bd030b512636c4dc6cab21d4a08a089f15e4ac9386112b24e334a14f517) (br 92 (k 7 15 0x29e48c4d85a8cd0de1952b09312e30c2e83785d27c9105d29259c31c66a3e508544428e526e4bc938913dc67a1a4cca38438b71ae1c44f8af14630c678cd41c5546794924e10e6182cccf27c6b88d9de14228c624a392d16a7b98e1ea236539271ae42c5084485d31ce50a899e52c509271ee868a48851ea66a122b25e446cbc86112b0caa29555c41849591b12b2366844daaa0e5491750a7216bca1a23624630c6b8cf2368686554531) (br 108 (br 87 (k 7 15 0x638a32b225a49c9585d22e33cc28c127c458d708d92f3528490722e5945b5390c129e4ac8391719a22831c958f71168d92d2764bc8b90752435c208a112e30c25c938a1186b28912aa868ea28226246c93a1241c8689791720e43461a5611633c9e8bea364cc9889b21249c5190d35c3041d8491664349591714241c9f254122ac9390959232449382e8692b2638d743449c4f4c312e4cc6ba1241ce5) (k 8 18 0x25645cc32061f4498d70fe19c4589f07d13e35cca84125622ea49712ca3a8c51ca091b220fc9c9271d42e2544d725448c9c9411221d43186b92a8184891b2824f49c92d3944e89f98e0fa2849c89147c48c254228890ce3e88491f236394c312228e4fc979092b2274499ae6094633c2849888f21243451c8b84521a31883122126424a884289d052104913940cd1dc4f8411ca4884ed41292334611450ba5249b90d284c51452b22de564c32464ec23c4ea7a28a98909304a709510a0751cc20c3b85f27a21d551272b22748f9ca8492b02f0be4fc858f726c514aa89d30a5244289521a40c8b99e2465cc1d47b845184ac85108308a24c7d1552449590322e394c10729412924892b27a30442ca090310324e3789326cc513f2a258ca093d2624b47292b23e13f2a28689d27a1ca1ec3088713620c544389392ae4c442ab259c9e98e2b62749e8c749d2304ea1a45c45c9721223c9330cb3)) (br 96 (k 8 17 0x49c8b8e51ee174b486518a42c5544e8f7604315950c318e3bc628692162556d0b715e18440c48dd52e22dc45c62975524753344dc48d0b3d431c5189112e52c6d857a2e2568d9034b4224358ef29e09d5553d1595141ac4ba164bc58c9f94b19aa387a9451164885b87d1064fc618b31473bcbe87b91e0fe2746d8c498512e8598e1de50c998b34dd270db3125146194715511236c6396d3824a8209c119ab8a4623e31c48a36848a492712736c668d71454ac638488932aa63c31c539de5243dc5a94507312a18453cdb19a4bd5348c93a122ee4cc8f8c314e23e7788b24631d1b0a72e64dca98c72365245a92740d31) (k 8 17 0x23c448b306910e25c93875112858f711f2821ca47ca390d25a3889727a46c309272742cc59d2304f1662251f2844f4cc9310ea1ec39493292254488b31422363ac9c98527a5147a89515e20ca714714636c31c598db10624c2dcb191b5449c9474f48393a6189b89d18613a4c4a38939862bd1b25a434d715121a1748d93d0b31ee52c9e9514c427e0e4a48932cc8d9221863bc449490ee22c4f8c716a27a3dc711224e99e1864bca3835caf19e4bc5aa3649c42c2c8952924f49391f11f14246ca8971246a38618a311f33c7ba722462243a9411464198e0e2284618732162726392736ccd))))))
(br 109
(br 139
(br 116 (k 5 9 0x24e2e2284808af2566393704126e4043ea822925644893709116a275471e233d2d) (br 120 (k 7 13 0x12b26e8593b15e26e5144d99e1ea51442caa8c10eaac8c68c113a595414b43342289d0ea1ae3344496a59435c5a87b0d721a5391312230d474e42864dd4507d2aa1fcc314519e2244289b92e34cb70972aa34cb313a0fa508ac9752ca1f44e8a714231c5b8ea30501) (k 8 20 0xb783b0fa14912e9590327a28a48c9e8b6538a286b94e6384691324642c97848c7d25629cc31ae5b83991312b272514c32cc4344d8d326e2746b8c709718616cb709b2265998a1ae314698698c51743949b86390d1cad09472ca18631c4daf2a28a28fa5084b9852aa6043e8910765f4a29011412ca5ccaa957246868bc96925a564b593f24650d3709d07907aa284aa8208a1d50d1271269e986256668499812560b4489552820ea0ea4dd1315b126619730d32ae52c1795b1264ba022722b2a28a292f21a938f52027b90b10d2825144e49b9450fc488651453dc1cc9e82d3021f4ac9011ee24447ae63d44099e5980ea4796312b5149b88999e2020ccf72bc44c618f734c858cd2dc509a225a18a2bc4aca59ee16f2dc488b318e4fc4e8638a112262a5a4f466a82137514a584e98113f29644d3718e9ea02608b5)))
(br 133
(br 122 (k 5 15 0x16e23ca291324e12d44c59853a4e7892b1371a628c9192b13e54c52d310ca4b4478b318633cd1) (br 150 (k 7 16 0xa493f25628a4dc4a85ecca9455cca99275bd3115526e4ac4dd310b719e4fc5990f0d72445c5315e427c398b19a71361cc48977302b9953256a4a022ce65c4d8cb89b27e638b9aa651465c4d97b0c251499a6227e4bca18f70f72a633d3148c4bc4d93f44c0ea4fc4e8a731d274242444d9372264fc5643987d122978cf3c4838938b7186304d1) (k 8 22 0x136224879532461ac748f10f12a6204b88268d69890d16f24e4dc7890d13129249c609371d23c48696a3a89b8d11015048688386119a52d73097a121f498a924a88092b12b19a1ad7314e41d451492662dc9792328a29c808b31823a4e504d2021046698a21249cb490d2de5146894118a1f451c8996f29e11e43478a5e48c83ae62f64ac2e9852e23a4728d12022343e94128a3158112b2da544ca9811225ece39852b23a480878a825144cca990f27a31c53c9e98549d090cf20235d0d0b3345571850de2cc30d5f13e4bca78e91a24dc26e978c543ca992b21aa48ee13f31c53c919631025b8cf21e24449c4e8b516e33d0d06714634cb192b13e54c7b8b313a16e868cf34443c918c714e4ad011332461f44ccb314e16643c918890c224661aca246508cd16a52493a12428398c30a123c4d8518b53dc6b8a993729e19a7b90d14e41c6ba5644c93)))
(br 145
(br 131 (k 5 10 0x18e28c6692714230c49c488c31422d44e90919e748d1) (k 8 19 0x389011023944386124e14e504469422d42e61ccda89b0c29889693b0e64e94f1125542bc398a78612aa4aa02608284969391ca4bca9a024fcc313b18e26c5787aab6214a18638890b25399a2ae554a793b16e29c664c295e30a2048513b2ca29ca888f1023d44299a13113e63859c7b93a598892d4cf07716a4ec5b8c7182212654728b294126e56c988c32bc4fcb89673263c423cc34bc3046189d18e53ccb95b0fe51cc99632dc59a022022dc978ef24e3a4c51530ca1acb994513a4c48487f19a3145a94716e15e404989371d26399e898788a38a131c458851663444c47895913751cc9aa258c4245b92f29c3449b9311e229d330c715e3c4404a89311132624e9a213e4ec428f12d4cf1de2ca344aca4e2263049988712230c9398a8689b89d24e10a5147a8912023349b8e929c5a8c507f24e4dc9c8e913e26c5789d18231429c4d87d2ca21cac8a7a6e3150131c274224b512f344808c533d03))
(br 157
(br 147 (k 6 11 0x18e3bc8390f1d23447886b9391a2998608b196f2ce56c9e8af19a849ee13a4bc668910af1662dce929c56c87949322304c5) (br 149 (k 6 12 0x16929218234d011451d2304c513116a31cf70728c518658d01282514428ab9752c6514d11632ae34498a723c50d) (br 83 (k 0 0 0x0) (k 8 19 0x4e4509af2ae27a5bc3294514226cc31390fa514c50950ca3944e86297d2e24ccc495743424457957136404a893d4c4b4945304668cf1392024fcb48e517524423cd318d41c4e42450d2a641d5b1392ae54480a622024c4ac9512d2274d79574f4a2a122ca5bca89712b64f44f4b2b5e272434913c433ca289b142404629d21a23c41cc358770b6982338a29735bc9f8b7a062a240d370af13e2a6514869864e50f1591866b856c9710a272544a994543cb74046989c88489126e4e90f1ae3a44fcb31a63345b8b533c3a4c50b30ef344788b51412aa51421a5a8af33c698cd424514498cf16a315591413a5330af0e63bc6b8b316e344698c719e0cd33d7513a2724cd5513327a5aa628984f8d71862cc4d94f26e2dc688d313f2124e4599371ae31c5a9551a640c5b8e9202678809393144046b8f113f5153308098a3045a9310412b230484931254ea8a29912b64e4b79315c45a4a89712b2304e543d2d))))
(br 149 (k 5 9 0x419014f47b9494c4504a58a718a3c44c501272868f5) (br 147 (k 6 18 0xc126240c748d10911a27886091316643c868b52723a4788852062bc434d14cc2664c450a123a48190729c6682bc5b8e5272214594d14346694520e7b8c5) (br 83 (k 0 0 0x0) (br 134 (k 8 17 0x1ac3f8a11262d4245770b52bc15e254c4a1252cb4a8a40c78852d4512220212664d572ee2bcf74c41e228caf08515e15e215332dcd70b30b7166408610a28610ea5d5734c4564419453c444907136404cf0af12a2cc5089b30c26c60885206284c50af3164242dca38ca284aa8951ca0ee2242bcb713e24cd70b7272274c79865944dcab8c116e6883f96f18255d0316d2062cc5084b926274504cc9a23c49c8b50af12e284b74cc4e43a9330711393445990316e4e8b533c2066095931513) (k 8 18 0x5945a9552e2424728ef1ae1266088496e40c3bc6b8f10af2dc514778cd0ee5dca384e8a135c934cc2f63944b8112b79a5326ab896acea290314527a4c4b39e227a56498a6e6083e8b30ee09c4b88f0f128a16c3f8bd92e2e6554b28752e22ca1d57b1ca23c6755c1fcb789d0f625d0330c1ac498498f6244b6872889284619ae2622b69c810caf1424b88526654cb7404664c49692b24dc9889e90325a24cb987d1224c411498a123a49d19a2dc34c5b93f1ea5989896a678598c11a63a48198a2a62ca4e56d0e20cf186a993915e23cbe9655444f44a9754c4a28a10851466449c8a106528a3949e8a1136618a293931467a0214210244ccaaa65142bca2a624b45c42344a8af4f4a288913626e40c51953171514654044b43086b92e52c8193a314c105799e404628a13a424424c4d8a316e2bc8097156430c669714e4a28609030ca554679732026b5313c50f)))))))))
(br 103
(br 133
(k 8 19 0x5fc9989b29e55c9f9010c326263848c69aa64c4a49810850ea14c4a98e8f84dc4a93f10a3d5591e24bd0f0612823c4a290145c8689b91f07d4b45550d1e24044048986510a4c4c73445548f8c708110a55474a2629642432945244618a2a1e4e8c510929245c748c719a4c48690118a538b189121e35c848789a92d25d4ac9451025242443085929221509262328988b31a25244291721a21a45d6b10d2629188a14913e848d13d4629720e95243c4604989511e28798e2541367494945c868d72021364ec5c931344b710d2462446b94f16f0e25444b43396b2264fc524b8ab248cb30cd22648c4f93d0e25449898e84917165262434879173c4b5)
(br 139
(br 90 (k 5 11 0x1a41e89d15e64441ca49224344489795929e26ea3841c3a99a2290d3c44093d) (br 92 (k 6 12 0x10a5544e9630d98b71de27d2f3c4898a4a1a31413425c6119a2741ec2c84191210d44c9793a25e644ac9473c4668309452448514f20e19a3dc8389b10a4898a9c83e85918e1223285d3220f44e9692ca3c4e9) (br 98 (k 4 9 0x1365b8a718635c2449e84f12e29c504cd1867489d) (br 102 (k 5 12 0xc316e1143a9450755c4504789851ee47cb28a094e1d448949364524a08d72722453d) (br 108 (k 8 19 0x10d12f20e1e5451d25d44f4879072547a8b297527a1e4214a292a3a41ccb194112a514ac88b14152c52d3d206214789ea5986b89f1412727b923069202124c28411a25049192d13d2823455314128a1c468a6e28235ca292d0d75bd1b1751571c4b6a1a4a8910d70d1276398970d12f21e4f112f2daa08a08954b43dcb592d2ce63c91aca3a8ac9370453c49e9ea5786893d0612025389e9411a26144e47b94120220222a8a594788969411e24e4752bcc7) (k 8 14 0x4f5231265f44f5491452b2124c493d28224610a554aca7a4884ab02808c48c30ab94112280a5e7883c49111236a3e89daaa246504c7aca30c27640d2f27a26e54c78aca3a8918918931123dc9790a5654515328255430c3a87f0ce1bcc726e4aa722725148082143aa7248c39a1a2464049fa6e2aa58d1b0851223d4f107d0ca21423432a8a6396610126c4787f11318e4b91b1550764e47881e49790a2541e44291b1e23d47526caf2dc48c244ba93944c5541f42aa3e8ea24430c7b92f5153909f122555492bc2bcf10753a49d))))))
(br 145 (br 90 (k 7 15 0x29e44c9c8911024cc7b91f27e5c48d9071072f20a4e083d4712f24cd592a208a15c6395b10e4ec4f458d03276839374e431c4ccab89d2048da6228629e97a1a788c08f710a1229c81d8e20e43dcba8cd2722a2b398e2aa1fca79514fc25e64d7109f29e98a1a84895) (br 92 (k 6 13 0x10a236788c50813a45c4628af1ea1ac4985989d13e3149104595e114594a293a2a630cc741c77a720f527c668811392aa63a122265cc9c89110a344aa9754c44c4788849311062bc852aa3150d) (br 98 (k 4 10 0x9693b2b25144f8a713a244618cd) (br 91 (k 6 9 0x23628e28a14d3944c0ae9c90d13d25a46c9ca0219caf0b7a1a28e748af1e24e8a28850611e22156712a3bccd) (br 89 (k 8 18 0x9b92f27a19c988c320240c404a8880b4a21c81a1a2c64f49b90146c554ac8851594c458ca09592a2a298e28a272578c721a4dc8091b3c42bc818f71063a49c8408c72364044d9091314348507ba36404408d10aaa5e1dcc196518e868989092ca3dcd290a18e50486a064e4751012a64349c91b08e29c4988713e2144188d94f27a6049c95e276564184638ea5142598127227c9b2544e4539570f24c44bc4f891514849ea6c842840d3129e978f71310c30ac97a261222bc9e90d1ee6c8b98f710a382c2889a62434aaa123c458c9f93318e604898f13a49d) (k 8 18 0x4e4488751010ea44c638730f51c47d10a2064fc8389f22621c27c83aa65148d92a10d30e5bd2f23612a09426a0e244254a286521a388ee26e46c8188092254c55c83aaa28a40c41cf14e49310307e5649890d23627c7b8a28951ea5941d0951ea3891618e58c2d89e8e61d48089114546c788aa9730d646c989454349b03a95b09113e5152d3c49b90114546c46c9c8f14fc404b387510712ab78809314e47898e2ae1c468827c9b12612f2b25449528a39ade2ca514f1434d90731e21fc44c5545310e0bc2f926424194711121dc9d14512a21219c42aaa40ccd0cd08510210a2743988127c489b24044c48689d19a8d89b0a283a3a49f90d08e0e6214308f108a46c9e9071d24d909107262364a294112a1849c8e92126686193a639330f113a3641a463931082808912bca7)))))) (br 134 (k 8 15 0xb2a1226c5bc8496d2ca4e4229b216a364818b920428a4e9b513612a29c4b93910a6c84d97240d310538b756426d31172514f1049845424438c311213e1dc4a859926578c54042e45a93128a3648185a8f115e51426c578c328ad08344619756847889718a8095524c2cc6b8a710a2026889718a0d73c44498529e554b55f42e4aa85c9362cc6b96e18a2dc81949172404688d9136a3a36126594818850ba2dc9c89d9652e42e4d986890251c2ccb72744a8c513b1725e4a39032d513) (k 8 20 0x17113a9c8d33223a4a089f8c31a620499966254988cc9852123a4a09313bc808244328750f627cb39010ee1741753717d2ce9f95e4cca38b734451c80a062a630c5c8b713344c6c854c279a62bc4cd132cc808ab8b729668830ca39591026c8489551b251c9d2a6334628b540d1f1031b22cc53cd11711a29e92d2260853445053d25a062524818b51e24245148105aa12beae2488c49492064fc44cb716609b27a5d4989550ba5144a97d2cc688af36462a0235ca3a361912a25c9452022722d45c93b28a789531312de2dc204329724043dc5789346c2e4629362129e8f509ba76404898f532a27621c699371ee4094516f2024dc5248493720216c936cc3d44096f28a54480afa2dd531390812a2be9592969f9660cd13a224b515e40454cd940d0f)))))
(br 97
(br 139
(br 158 (k 8 16 0x688a12923043a4a39232b24e4a717123e5d45798527249cb2947081394d90b70a730457923404504a392315e2cc1d4a08c09411229188529222659947344608b71392468093a2924e4939411d25d41d49d8e93948f8d90ca282274748a72723648089c90127e918d22ae49ccc865272394aa8b51d240442c6c8a720234ab20af3647490b16a6698e21e4fcd093b1ea1b23a4c390f2024e52b24647d5312b106244a79271ae14e5c5471473445b835c729b213a68a82302504b689118d4bc6b92b4051b) (br 134 (k 8 19 0x1651b24aca0901272172202364a28b916a7888d9ae42c4ac9c93b52c1ca29cd927231418e2bcba8e536462a4652480ab24389c95529635c8d94f0e5366a2857ab22d259cd996f2f215e50d59165214c797d2ea21e2cc2685998f09e1dd651022147502e91e25653881394d916a2562cc28a3950f0b31422dd1b4045a8b9314364608b2a4e504a48d98e52925053f42d2f0a3949102508ac963372184408c74044d88094524e52c309792d2504c116a4a88094b27249d13) (br 128 (k 8 16 0x72afa685572065949d9472de13a51cb78950e6b384997318e2cc47a960af1a629c3a9b2315590be9652be53d451e254c2cc538e52deac85d0e513a29e5648f09d28a64487ada29cb74bc2dc4e8f11852fa2bcb995321e3c52f18e2c6a5a5630e554478f12ce1a22543f8c51422cd1348c594aa96f0ba6a49c9572962ae898e91230f1594408ca11b4bc4ad4b1d2728698b194f12e8d98a2544e44a8c51ca46c6c95b14b2726a45797d16e4ed2b51541) (k 8 18 0x958d115b1221d4ba96512b2b67a8ba94b24659d793644e84a89d3141ea254d114e31421e5d4b394712e7a92734a6146284088730a489b2a48244688af34a3942cc5398e16729620ca389147c69507514d918aac88f97218a5641e82d51f1ca54cd096f28e488c71b2284a09d213a41cad8912aa1d4a083a89f564958cc97920e56c1d5591d2a382e9791471ae4acf52ca2743a9b27884787328e564498a11665145f42592f2ce52ca393a0931222845384893a8f8d12e4a08f10b314e27427e31ca486725e274b321459c668d12b218420c6b8d1256a294734a4a8598ea1264ac9195914e729b23221a43383113a24c4885a89f2846c94131539))))
(br 133 (br 134 (k 6 15 0xa889fa8e57c809731b22c6838b713f2be18e60d0729e2dc4aa5635c44c6ba624bca59491551b25b43e84ec639631666c8e5172ac8c115916653d491494c527) (br 152 (k 7 13 0x10f3622cc63a3e3d44983d4f119a4b45c8e909f2a2514669271d2e09ad204554ba8b51ea28ed293d1d24bc66ae210a49c8090f0d910a334c7254246638cd16e4bc52c25aaaa3e2e47a94f25eb89a225a47c4e8d11ae0871d2598d12e42d457c8f90f10f3425e4808d95bcc5ab212a214b78d11025198e3d549) (k 8 16 0x9393f2924ac49caa91f14220e35d451752ca554a088fa8a032ac86931c2cc9593a6c86c90713a28c13e3947f13a639a223e2f231ce52923d4b90f528e1ea41d712aa4fc44caa87531c3d43f93f24e959e229235c52c5dc7d32a6047298e4ac43c254c507f16e638b99b24ad451e2505010a898514730a9da3e48ca08ac8b78b94b4879272829f85b8e91ca2749f84e98b2de2dc6b8e523e5ca9212e26c8998117328e6045253b1934fd1f11323e184a09591732ea3998148c6a4aa91327e1cac299749c6698e848ac95119a1fc4e893a82302394395851025641a440877142142d387128293a1240443c7a89590724e9f87a9232cc5b8b4973246594c090f22630a93959276638d13c53d))) (br 128 (k 7 13 0x2b228659cd92724a92b27a3a458c40c2c8be12a4f94625a53cb70a30f240c7488127a4e417cc28a710e23c4f92a508a88eb29e56446c3b88f10e3c4d10ab9671664e8733943c52b15b14e868989092724ac868f12dd2f1813225b429c3a9512121e432ab21465546290327440cac91e13a28c818a71811d244c688c091329e3447d1d52e28498e9682988113a5c4a78ab8871b23a44ea569889898113a184c990310e1fc978b754d1f) (br 98 (k 5 10 0x13d2a6434a088723627a21a9389e92d272274a32365050709b20e5c854c758ef172a89a12824f4e9) (br 108 (k 8 17 0x9c89f1511310fe1849510e394b394313b13e50ca2ab2868c08cd4248d8a190d25a4f4789394fc27e27ca32723943f8b316f1e24c48d8cd2124f4af1392364c48484f89b26228d0d17f272a289e92a53a4e1452fe5550d09b2543943b9672aa5c49f90909146c5395e4ac9ca5e27221ca293d13910e564a78f527a1dc508b327c3f8a72a610228c1d49889f31c3a4c29ca84a3e21a3447a88512a47c5144a87913a8182b89549c57c3388506887d25a8f86727cc709f24e1ec749391ea2844d95510a1dc4890e1a23225ecac97930a5144e95306731d3912f4ac604a084f1e25ec9393e244af08112f1025bcc28ce2441e29c9711ea4b4a089b27651497a5612a4bd0d29d07) (k 8 15 0x1451e29893921246c9f8b892f2122544d8cb92f4c4aca1a12a59c97878a1a958f50e92364ad070b513e2dc418810912cc3bcb394710e31c428a317125e3bc5194744c614728a346cd109313123649ca0862204689822ca33449d852e2204ac8f501713627469d410811ea789823a451cbc939122334ac89b1514ac7489541c4bc7893f28e8d94e9e85148993a5642d4488b92b27488195927e54c68a7a1ea69cab89e88f13a639530c713e29ce90af18e688e19ab3261fc518ef44d3109e85193f44c8396727428c8384127e1a43992f1263acb914e1fd390a11394b4838b19573263355316713a0650ee898e92b2334c74fc6145b8b993a3d4c08932cc5c4208931852745c8f50b70ee6a47a985514e54251f))))))
(br 133 (k 8 17 0xa59a221c9e8a995121e3049888f95321e2b96f28a668214274b31a2989172e4214f120210e2e42e4408873950913d0cd1474dc5c9a242498a262264f428a958692764353114b13644c938cd27a25e4ac98927434d113a2265244ad0d10f25a5d53118a5c85993d18a749093dc42421c5ca26214668215412764c449c530461724249d93124e4792b26c1f45c88f2126982d9312563c48488528c5987b88f19a0b63946689b28ca991716634d6f13124e5a4438b785a8a32de4b872a4e848849722125145c99a8f89d9812de5c4304698a14b4669270428d319a1d459a56988ac91727a4ac42a023c50f31c4348992b08149c668a5a622e45bc43d17226435010831724bc498d3424d7) (k 8 18 0x5d2e252435c898af292d48b99712a64ac6b9ea10219c3a86911a668899452925952d059a8a53c898e514b3150d11f25e44c35893191314b92b224e46c24e3d52b1ca9689da1a58c6340b89528a31c728750c71125144a87544c6352b0c70ea3950d14f22649d3d4e451c5788f18e564a793b24e15e27c4488f0ea31d390af2b213e7a9274b5491911912bc1acb919a27a34c198ef06525e63d6524c2e4b30aa9722b2498b35251f34426c578cd0184752aa668d313a408a109d0c52d2275532ca172509414b4e910d1165144287483f2e625c4dd3b28a46c5d4ac8d626c7b8a28d313a30493116578578951652c655c469a230a5944f89d48ca994121a4f45acbd9591829b92f44c5d4ac89317b44ca992f0d310a514c0a3658cd7404514ac84f9674e48688d959302276604ac92f515011ea2d4f1))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).2 (Nat.shiftLeft 1 166)).1 (Nat.shiftLeft 1 160), ((Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).2 (Nat.shiftLeft 1 166)).2) :=
(br 115
(br 132
(br 147 (k 8 19 0x5d41c86110e1744e98e52c97821c9d13d364c30c11462bc598c71863dcdb19a1661d228c5989f12a35d012663dc6d8a923607d15e6092f10130c304a193d0fe33430c639664bc8d8ea35d650668b728e4cc858a95ccd489d55418c419372362ea21c4e97d0ba36ca398e27a46c3b89b28e619ca2fa4ccaa93d21635c6d93719a7aa9232a394b290b1b61ea21631c6c89558ca39553046b8579651b62a47b99a30d3f07509b10e568af14228c4bc3282292a4dcaa98213620c5194910211442965334ef) (br 141 (k 6 12 0x8a35c4095a3022bc16ca730417c538c11ae5b84b99e12a24c678cd2a46182549e8452ca6689d12e2a40f65499e6385b93f15214e51c338d71524bc4399e8684589b10613a2b49198631ce5) (k 8 18 0x3d4f72662e64cce90d092a5ccaa8a929e608b71860ea4b4448d920229e5b47b8a199319e42cb693716d3347b8eaba89caaa0ca2544395b15242cac8f72725454503b16e1f45449c946174748518c114332628c969730ee4e57159428c6686c8f70da405715d42a45b8830de2cc5cc4d8f72bc4f8a396353c95173202202a795b0c115a604368a95d46559cc709528a2ce3f8a793a2245087b87d0d22bc4895530429c4e94530c7a8850f515e42c4293314e669b615e59c618951b61b65bca38d91526085499a2ae59c518b394521651c51b526386c8c71260ea3d4a299e0ba66a9e35228c748cd1822b433456b2a29e2b5450cf3d5374fc2721e89d15a10e1cc56a1632a5142e95515a21c519b21392bc758a32aa1cc1943b89b3649f9862a4999ca16e28c4a83295221cac84a8e528a2149f98610e1ac6399e0fa2a45399a1662dc638f70c7186a28328c70ba35c5b90712a654a94b50d)))
(br 116
(k 8 17 0x4313b0864049392d2a22cc9b13d14e5444588924a4cc498a33341b44a8a715a1b228c4aa0254cc303095320223ca914e12f26e494cf2565783a89524a3645f45998a9386393d12e2bcbe86c92f2564b56510a494aa8c530c2b4538f715e494cd45c29cba8f72aa1d49e88524a28c3344387d2e64ac7b89d0870fe51c4c49b13a224ad09d1ee5798e0751311ec4598e12a24caf33c45c2c8830950fe2bc2545794e5692b30c4f4668cf14529cc546c5b89f89b0c533c3e8a11b6274518a715a2dc54c8b8a712a2a4a287327e66a1615a5945b8c52762764dc8da7a42d07)
(br 128
(br 133 (k 6 13 0x2ea52d2716e274488970d636c1662dc9514611e5b42796314648c8708116e36c5189190e9898e29c48ccf11724e1065144e90d2dcd7) (br 139 (k 7 19 0x10313648c9596316313a59849cdc9ca254b295a28436c49c9193a43410e0b4a28a28761b449839394a485921a3289e9274544bc7507521a4a95e1ee27c1fca714225c5986b9232b228432a4e24e6198a28a6b44349f8f711e35c9310215e9189e92f4dccf08b1b65ec4a8f72565146a45693d05d564b692b28a618629452960ba9e96f0af27e1fc9549cc7) (k 8 19 0xa112a1fc75856836aea4b4aa93d2745f4ba89554cb289c8a924e1b230c3a9710fa6a46914f10e30c2193d24e24e1d4af1460ea96a623acac98e12a244548af2766783493d19e244ac89527654c6d8b718a14631c5555715353c4a9861ee7587b8af17520610cad88b1ee36ca993f296638578951b661a6215e5646289114712a618438a293729e62a7e93875a668a8d70a32a221c4a92b27e4e49b92d28a5644544d9450c2296184a94c42bc5b915246564eb1152964e4a894512a2964bc9c94522a4e92d30c2a4599372de4549189f84398e2dc598a38931422cd4b0b34b48a9232b27592f0eb2de4549196313a6198a15e16e29c57a76224819ae09353c0de578c726c6b8b389718e628c333d0d)))
(br 108 (br 131 (k 6 14 0xe514246c9790b22e26646c28cb391727e46c36ade4544b95e12f12a58c48a2e6789b11718229cc504e88710646ca71452724548d9462bcc3) (br 133 (k 6 14 0xcd10e6384f88f0de22c4fc4f92726c4fc3787b22e20ccf1261ac488d72b45184cc9f8c74c421c8a92d13a31d27146598728a327635cc1) (br 139 (k 8 15 0x4f43488f25e3dc5f4479374ec8d87ba8a2561d47b83a8cb88f21c7b0750fe4598e25e5144994f2c6254cf08911e2545988313a284628ad05715a1fc4f4af2de63a4e14e4aca4834a7a2849285386f0ce24cc515a27a4e49299e6b82368a93728a508890ea1424a88f07715259c3184911625cad07b0ba2045498e3143144b8f70e61eca73342e625ca194913a2b263479a7a12e9593f29c514638b28c50ee5149e90e1e64a9660ea0ea63891893072728be8e527a4ac952bcc3) (br 138 (k 7 18 0xca9712ca1dc3a86d01529c4a89b91b1af2a6564479490a4ca8a48ba1452364e4288e623ca906715a194cf1225789f0399065e44f9391230951464f89283f4e4af08305e26c48d3710e2ce4a95a638458732962624a90313127a2b42049b106639272cc27c338939662444f47989f1663bca7112284c50b30ea31c0bc6399527c488813044c4cb94f2f219c438830812e24fc4a89ea4649cb311b0a329e2cc9113151c5093940cc3) (k 8 16 0x17d10e4ec2195127a28c938cf02195233c498a114629ccd0e527e2041cc9d0911ca4e49f89d28c5395330c4bc9e93f2563943949130426c494e518e4fc27a7290327e27e6188918e09530c72942608cf18a27a28e8192b27e27a204a488927e4ac4c49112b27e619820fe4acaf8cd27e27a334918933bcc529c24c27a339733264acc72fa22c6795228a116928959551d40ea494ef27e608cf18631caf1450a74943a8489631ae26c5799e39433cbb9371ca4fc2bc288de1524b445a8e52cc72b51b))))) (br 138 (k 8 16 0x2ea52453cba94920e3e86915e14e5ec578bcae216ea48818892924099a3d446c23c690fa28c398a113f2065244494e12a3dc3384a8fa17cac9173d42743f8a72366184493d29e16e41c3587f14e5244e98627a45cf55548313127a1fc4791b1b62622d867127236b18638830ea40c9d0c52361f44a88f05718623c6727a26e54c8d8ea668f551c5ccad9672664c41745b8a92164ec7a9171862cd5308b9712a64fca2931152578a70af30d1b13a7987b91712e59c998670f712e1949d13f22e204a709d0725642e89514e4dc5b8be1a417406c59c339171d49513122e1ac5fccc8952622cd3728a3284a9450d20bc32875262284c72bc5493e1b6274c493107a024188cd0fa1d408e3d55b2ce41c9b9552b24085989309a1942048385a36c36c5984faa646c5d52491) (k 8 19 0x22c539451263ac618c715e274518958c715e334939ee1124ac8d94518e2b25983d8931235144ac3094b0610ccb33d44ad271b61ca578cd0eb19a35c334508691225152b11262a2e1263ac9789712f29c618af146838539370d627c518959370d628d271b624e6b8b89452de668c742c8183ad1b11712a54c3ad1b3143ac8d9431ea4ad3318e27e1ac478db0b39253d49392b51422495aa631d0b4b44947285b8931d4aa85d0e5292c0881b2a21612742c838be236348955b441c819175644cc7b92718e1ae8d95e0d63bc598e512a25e8d83486b1b628c5993a618958811163dc498a91231064ac9d95926654d030d723654c9ba2e2568599a2aa35c4e85d15713aa993709d26e54d072662464cc538cd1463dcab86b94b16e1a466aa6859ea9e86d92d29e49c494a998d5249f92b27a31c27a24cad93708aaa8651ee51492a3614e46c9392540d31))))))
(br 121
(br 104 (k 7 22 0xab93d29649c7a88f09d182618d303a89d12e598a927c6689b9491ca1fc479312fe544a996325a5bc8692b29634c23c6993d26e4351706910a09b0f4788c328c25a8991b126548d3404334b790d24646c80a665b84dca3a261ac4a88b0e61fc4b87896e4cccf1571a644c678c118645cef) (br 128 (k 8 17 0xba91b25e44c4f89891336c4bd4913122624cbea1a13f44c4a88711b246434979132bc5649b8a92964f4b39165983f8930fa44c5694726e26cb706521a24e46d1310e13e518db16711336c9397522e4e8a111325e2266c89f1b62365b90b33cd703325a4fc9d87f11625a4f91313f21a5ac4987f13e44ca31172e62663795f0fe27c4e94e36c29c8989b2cc48c4597d2ce4eccf0db22635c46ca7a1a2362cc9591724e4e96e6288d93325a4ec988db22a33c858c534c3c44e89716e2b4508369492bc4a8338f115a28a5789d4bc3c44b8d313a9c88d8971e22745789529233ca99661664bc524b28d328a2bd1712d1a685a560ba274538b722e284578cf434c3) (br 120 (k 7 17 0x9589d13f2aa2551b24e44c8b93d09d12712e8b9b622e6990b10d1464c46d8af0868a736c8b9ae34cb71b225608142c8a8af1b28b8978d72e64ec57915434c30b713a0d945c5b8a730cb30a31172dc578db3345e49d96510a554a29310ee4940e44391512a5489d1732ae6ac9293b15e53c918a913a5b8579862462468d821d2324a46d1518642d3f1152ce4949b90b29646c9e85dca99b21849e92a5984a93313a4b4928b309713651d1536ccf) (br 108 (br 133 (k 5 13 0x4784313a284c31522b4a38cd1a61164cc569171a6304619ae186678a3) (br 137 (k 6 13 0xd72b251c6284989199e54c629372cc30c5086d12e2044e86099727a598ad1524dc62a2e15212c3788112626c304b319e1662b626c3d8b32d6578c554cef) (k 8 17 0x26c9594e1de1743797d1025249599a2fa4ac9f98208a5f450893a4a2b63a8929ae4ac4f4959824bcaf0c124a4c49f94515a2bcd306692f2465799e30c26c5bcaf1652624f448945296608c517d2ea52cc32cc494a58ef14623c699ca13a1dc9e9592565144b49e95713a7a8b894913e2544f4b792f12a515592bc58c618a384e9ae9395928a1265498a2364f4a99452e224a3d4a290e25421c2d89f13a6288b2cc5bc4094524e46c514ac9494bc2ca3944aa362749ba7a608ad1530ea2544784791b35c618c53351714b27e34c6291b28a3349c9230af14227ca293f06d29223cb349c5485794913e30c5d4b396627648c4f8b32cea794733c1dc8b8a729634c6289893d1a631459aa623c678b592314222e46c3d89b54c478cf102314cd3bd15))) (br 138 (k 7 14 0x17b36c4e93f1132e229ca48b8898b7644cb711314252cb314f34c29c598b71134c4a485ba668683f9470cb975564508698b74c5332e6a99de2de624ab97928a16e55ca2a3629c9f8b31ea2aa4f46ec7a94f515272a627517) (k 8 16 0x24625c958958348b72564dd0d46c435171ea28a26ca988112a12a5249792728a8d93b14544c4bc4f89312d126244a314e1de48c5091736c17c3f9132ae28a4ec95a965b8488ef2cd0d314564938f50e629c9b86b9552621de4a8578d72aa25448b763322849588108b1de2052712a14624c5099a3945998a2751b0931425c46d8939712364e8af44d3d05496326250c9b1125242dd2319a15e33496a5615e4f44b4a48af4bc51c4d8d316e24c5799a8d8f524e9987a84f19a1fc9e92b26e22c6982696f2b230c348a126e93857c8ba4e4ccc094b14b4344b84d8329311a41143f926254a915328e5bca135c5249992b1a64dc5fcb792b29e4dd1716728a45c9597f1495bd272dd0b))))))
(br 109
(br 139
(br 116 (k 6 11 0x24a51c2bccf09692327a939133144ad0111319e24abe86390b19eb791e2fa42c568a71031662dc8095e33c224be8af15a8993a24a2cc5b9130cf2745692718678937) (br 128 (k 8 17 0x4b97309d27e5bc9c94b1363dcb312228a2cca18a28b32a4568b79452964fc9b10344ccf1ca2fa5b4a79750ba2de29c3889759452ca28b79452b4ac9ca254c313f1363dcc514516e6b8979430bfa721e2ce92f44c628678c527a2dcd71651224fcb791563ca48a197f07d2feb789112f2fea28c54ec515034dc6a47895920619e554ba88f1a29f8910449592722cc55c9f93933c7295e40d3b15b0a126e4347890a13aaa8b312a5d462a260912b28a8e512a4343c4538aa95b2b28a9392ae8184e8a131cc348c2443dcb19752fe5dcc985b8d32ee5fc7ba76a289794552d2b) (br 120 (k 7 16 0x3d8290c22244a84e8592464b45153921a618a90ad256638aa8d32dc4dc4fc9295529e68ca2a5e50c19ab2a7224448c2c8f51ae20cb705316e2a4c7166678688ad2264ac31c958c116686a1618250c9190d1ea56c29c5493b07d495550cf1a234c638c1152a38af1591ea344ad0ad9864dc2cccf24515) (k 8 20 0x12526e4344dca290d1ee2c68aa761ca20c5b1271a63b83e89510d08a31c8998a1ae30c9788f2752d0830ca5e4778f711e40c498458b726e2742dc4e89a24c819ae3325149ba2616e6695235a5949b8499ca4343949508324e334f70d712a0ec6698a5089113d24e4ac6189d09713a5b86f11e3bc7b96624a4f49391526e5546b95e2725548589e95520633d151392aa4541687d15a27a0b4468ad30c488578913d42b65988310e23c5492f29e44ca392b15a30461afa4e88992f12226c2ccf708328e3dc4892b4b433c598b724e56c569072ca59d1551451c9c8f513a2cc5b88912f2862cc5b99e4f485a6e0590ce20d6511333c85915434d1))))
(br 133
(br 116 (k 5 9 0x4b8c31a641c678838cf1075948512726e29c698cf186a48939071ca50893) (br 128 (k 6 15 0x4cc688a91464dcb18d30c50a30c2136548851e29185489b28a52498a565fc8995f1231422b42851310a9f93731c16e53d1326e4c4a499e0a64cc9e8b72de52c678a118629cd7) (br 120 (k 6 11 0x19a2547a8a91661ea4cc918868ad4b44d87a97b15a55d3716f2fe55453c4f8ad5ed272dc27e27c9390a4c4958b892b14e2b52d31c34c5b8cd18e67893) (k 8 19 0x24e20c4349298621a6b8594b78c72626b95218e5148684310d2924e8611363142742744595328a44cc52a4624c09653065c41143f8ba6544d13d146244898b69686b86926e514939651863343e8868cd09a62830c6b8614c41ac7d19a4a81f49696507a2549e9ae314e5284244839131ca13a1fc4094f13623c868c335c930d72c61fc5b93318626616e284728c31ae4cd6f15264c9fa8a2ce53c698a110228a608cd0c110e50c668932662dcd754c1a61cc378775bc3dc4f95f28616c51a8e14633454851a5a9f98e2de1cc548c10549552cc538b733c668c30612ae63c518a719a2a467c5087731e55cf727e33cc748c51cab9631a64fca985b87731d130629232dc598c11863d42ca508a393d1ae969550ee15218c5391316e48c5192d0eec5848ca95bcc749d0915a1574dc9384789b19a4343292709124e334509821150ca48885126434b33dc435071131522b4aa8b733cd1))))
(br 151 (br 134 (k 8 19 0x9d1ee1ee1ccbf93925626c4e9663945b85b87312e3dcd715e2261c44f8b316e51c9c85998a6785b8a308a2144a85b0e2668958b71663944b5472b62bcc30a10ee32aa389d8a116e2745992e1aeab85997929224c1949d4cc35c5794527650c314334c998f2e6dc93b4ac999ee40cc109b2564ec348a109b2dc898628a735c2064a8971ae1946289d89d14ea598633d0114726630c66895182404f108195e0c43f8a31e212b6546d11a2264cc7b94b20628c9c93a3046686687897f25655427c998f7256a295e1263dcb3095939202578a311a5549d186428618a79692da564bf92b09f0fa8993b18230d65194d1) (k 8 21 0x13d15129e514af19a4cc4784e8cd33c9b8c11251824c49385b98b1333a49886887f13a40c3b93328e55c6b86b9332dc25481986808c109d0a655ca789b16e2845998aa28818f52622449984d89709d30c8193327e808cd3c4404628d728e33d3744c958a289b13b28640d2724630c9b8d11d28389993f2721471867a8c544ca58cd8a929e51c7aa4e4ac4ec51d3d16650ccb90727218a4fcb3b2a29251ca19073947a8b39570c118a30d5b2a291ade2b64cc4cc5793a4fc898e523c2bc51d3129e12e3d4598c128e3145b85cc9728e1126ba7e2ca53ca885b1ea2cc60aae34d1351509)) (br 145 (br 103 (k 8 20 0x4d83e8694b4c71551ea18e3dc670cd1ea214832dc4fca70549310be21c4d9ee53cb30f72ca5146389f122434af13b26e4c4898314a91021b44f91310a2545393115a454c72062863dcab9150ad2c615a4fd152ae9b95e14e86a0227a50c329370ad13a5c49fa7651459cc996344c4dc8aa1a13721aab89b90d4cc7b96641c2a4898f52dc819a214518e4053716e3bca386393313a86857a067888395709d9072a4348a7424226628ad11629c59a7e4cce9) (br 128 (k 7 14 0x3948a8b889527228c146b3952848e297d2aa989130a1a2651c538ca9634c53708f33a55c9c95522a1361a459caf28e2b5134fc184548f122a6749c91310a55c2bc51862a764c5372665b8b306513a07f13e16c3087731c55c9696d274c522a344f7) (k 8 16 0xc70c744c838e9266434848a38c315a224127514ac8c72bc234a98b72ae51c7f122274c127227620ca393909f27655c2bd271133bcb713a68a2a24e4fc5c5152662cc5b8ef0952564cc4ea1a13a2843b92719a2147a8b7266849071091422b49b93f20e1466193313a2cc5b9d25389f92712725a898839223345949695712d2765bd3f09d2e61fc3990d1860e6394a789f31d072662da50cb38a91ca41ca783590729e4e8731864cd2742449c51c3b927274428650e62de2de639272ae838c992744ce931415e305450c514215e5b4a289d25a2159154c5fc518b31652a2244af56c4b44e96510a23c5956d33aa18548c131a335311ea15316e2da27cc78a931c514c1424938d11ea838578911522a69e8a313a4dc63cb32861361452a631caf27c5e4ac92251cc1454f7))) (k 8 21 0x40434c80aa6304c78c72ae40c5644896b19a2ccab86798e29c2ea7e14930427448833891126274be982b890118e7b8638ad26e30c31cab97f2b25549b9829293926618a1ac4e9552c61631223d49ea6e634418ad316554555453445bcb195527e4ccf149c514ca96519e3c4514d118e3bc608a59592be55c788912024cd150cd1de35c7893725a514ab9592729289b9672da54c62955085344af99329e4b4989011e21ae9ca56868ac8810fa5147b87ba1a26e18e6290d26c488c313d2be4fca298b18e93893937186245150c125a434568c3344538cf41c4dce909f2ce0ca1744a9955c4ac94f27231a50cce89f25a2a253c5792d594ca9451652a28395f4ac1bc4b8c3166152194c103298220461afa2bc2746745386927a6298e939314245dc2988f16624ab38478608ca224569ae18a33c9895125a638448c112625c568c319a31460cc755c31d4f06b89319e4e50d1e22bc699de4dd13)))))
(br 103
(br 133
(k 8 18 0x21222c454a29b212c788d31092044bc6c8f112a22c8b89792522e698898d121263aaa0732743dcac88126e44c4aa663c43c44891322e424d327c4c49b91710922c4888b9a68088b8cd21a2cc30c4f8b33a46390121253825c899234045250910910944c2d89b90e2123d88493125a2042f9570f645d010b219c6698e2344cc898f70ca5ac408379091168096654869811c3b89b122a98872cc4b88a8cd10269c9696b1152f25b4b290125a918ab93b24a9b90731c52ca28911ea35c8088125e30c358cd1d28b84548b93b08712a2a42289b4b444cac93730248c96a6263933344ad07889b16644c348953a4a48c70d31164cc9792d1065250911310e22cd115222658c69a0235cb7)
(br 139
(br 116 (k 6 14 0x2026288316e2b47884a88d9660ca1fc4a95a5546298631e5f45b95908a5d44a9551572765653d25a494af0a927649458ca9a964bc59456a5a898428c52aa2a444d2527e2bccd) (br 120 (k 7 15 0x7a8a924ca18d31392e24044e8428f5126579861ea34cb709b1a61223d4a28a924c29c6998620446c418d32dc6b09f0624044e8b71a22a54b18e2cc4bcba87513e5641f4a91a216e1b44288313e2a49b1452aa26c5b9ae1123445b9ea4a8869031de5c4638d71ea21a46cba8f51231ea24c14c9d8f512c2f8ce35cb70e213b2724bc639231d44dc8d99d3121a4be85128a48cba8f5254235712bccd) (br 128 (k 7 15 0xfe434af30c9e8f71931472862bc9f9552a63153944c63c5b95b2aa524b39431931369d8d717b2aa25c6989518a64c2bcb287b126a28698af4fc9da264f5370b31a26a4359452963dd1b11b26e0d92ea554a295e254548c50912cd7d13f1ee408a295521a4dc62ab21ae20c599132dd2f) (k 8 18 0x19cbe9592ce1fc4b8b689724c0ca24cad11a2365146bb2252434c499391f4448498b29150ea9c8498a92465688212622c912bc4084582895e20c8998e1ae24c9c9590d628a3d4cd18e2545244f8952bcc30a7a7231c4193d08f122c8856865102208b899713e5cc9e8af09327a5b4a787d2b25144f8af0cc208b994f4e4f70af0fa30c8994527a5f46453913e4a96626e4345147ba3644c978b18390651bc7b0ad26e4bc4a89d9432ae54ca792f21a4553906b2764bc4e90d5549307b03a89d44cab9031b21ecad04b1ee27c3d86f2265798e0652bc25c830af1064d8a92dc26c979372aa2dca38833d40ca2752f23648c8981947512646c950c72ea194aa86b1225148a8388690fe4a95a6183d93727e4bc5f503296106638b19813264bc8194b12321aad97527a20891859ca795b5949e8752ea898a588522a58cf53dcaa966688c5))))
(br 151 (br 146 (k 5 10 0x19a44cc6a0641ca49371de21a24c34c579863bc5b9e228e3bce9) (br 134 (k 8 19 0xc31062cc2cc898899095aca38931022dd012b215225a53c9da0251cd11593c435c5799a1a225c4e96f1864cc9c8cd2fa29e78aaa0b71268085b9a13225644f9233444194718616e2cc9d0b31a225c51c5b93a468cd5141b49c88d0af2723449d14e3c4668599391e25541261643395e1ec4189d13e2cc989a215e514cd214450b71660e2668ac9e2344808a78d12464049c9135547503a9265f48d8b695913e9184e8a730ca386b8831365b8b30d10fa1b43b88913a5c44f92309b1065b88098629c598688a916646a8a328be88d07a1f42345989b2faaa8469475143285b9e2246669b51864a88993309312e6b89f2722dc618a71662da6b4be96507b14e4b8b7404c5) (k 8 20 0x40c6895b152aa84b95b2b44fcb2949152848c50b31493444c503404594aa84e9011225544b9863346290219a30c778b30a91a22b4b68cd25453c688f73467044493727e2354506915a3bd651011221d4cc8cd0778d155d71292aa8aa98ab58808752ea10aa28ef2da42421c334618d118a4cd55525a10c335c4fc818d71a2a38a489b0ee334848849de2923453309d2cc6b8d32dc4c4a28b89e24e4808ad29e13a204b3898967344809662a4668564a7262514af0abade30c788a294f15a28a51c4393a3c45487899a2bd031312067793f46c24c344968f10f52b2514aa8730fe57a068390948c5946b9010d220c4695528e3349185993119a2557d23624651c998b710227248ca39331664e8be9751b24fca3a3668843827e3649d09e34d672cc4f84995927e334a912e2022a4ac9672bd0309716e3146b9de4dd13))) (br 134 (k 6 13 0x618358c340426cf109b42415e8194532a5542bca926242462ab20d626c628c32624a8b19932761262cd3f1372f6554989090d12129f95e898a789b18a20c638af18629c0fc5396313630c579e22a4cd) (br 129 (k 7 17 0x4895724a4c44594523631c778988f52b42b4a71520672aa454b1ace46c1fc5493d41c5386189d14e9f95e20e31c0da41c9f95e24c4f8a71661843f8850850fe2343a9b26189c8af28e2b4f52544fc338ad16f27e29c8093d2bc779471ac20c262b895a2a4408f11162bccd) (br 119 (k 6 15 0x2cc3a4b72d650ca7854a8e1ee23ca89472ca14c68a7e12d27e6c8d154c4fc3f8f716e334b796311e30d1526e3c4459330911e24c51b) (br 104 (k 7 15 0x1633025bc7b94333a5c49f84d93d0752f21f49d93d2554f0f127e2749b8b316e1a4999ea30ca28d397d2c645458c418a954c20c9d08aaa62a4498694dca283389b16528a63a9e15aa387a9450b183f2ce578c35fc5b45ccc70ee21c618832ce3dd934fd131450b712227c4e9572667a8ad16528a15a514c713a6184189d8c35c4a2a5a8385484596e4dca386b1ee4fd1b) (k 8 18 0xcf8d93022a41cc43ab646c9e8cb9b70b658c5ba264544cd3729e1e251c7b90119a15a58c4189b8ad29e59a2630c3a43b91326e56ca39390f72b651d650cd1011eecc9375d42b651d6533a3284dc3f28e62a1227a31653c7895e15e618e08a91ee84a0e2de50c1dc41a8e4dc4548091326e27ca91ee22c2127b91b2cc8384198623650c929151861d22a50755c5d48d89e8f70ea5ec9ca269685991326e454b396f2ae41c4e48d91520e3a89f0f714566454a123c4af54cc70a90c726eb38b794f3821662b422c59a9e4dca93a4204628a93342a4f706c9014ec338599ea2f24043c480a9eac8a29372f23c45649d98d2ea8092a3347ba2a11e594339a725a22a4f89c8cd15a27cb88c30ee6dcbf9670ce69caf1370f75fc4b48f10111e4988d0ce548cb94f22a2127a87b86728a2a57f37623cb344c1d48a8c328a28a314638c324a7488484598e254cd46d3f))))))))
(br 97
(br 133
(br 134 (k 6 15 0x25a494898cd14626c808f11a24c49f9631151e23049891329649421cbd94b2b2969490a11e23041d52d2924ed3f09d0ea49495a2e6387889d18257ca7860a7e494979152de25c48c4a98e838d7) (br 120 (k 6 10 0x1650ad12e839714fc26c4aca727e0ea5691531c1fc9688511541cd10c71ea53cb30cd25e3d4b89071a611e639152dc2143a8a39632967a8b8aea5149582447518e34d0115545517) (br 162 (k 7 17 0x35c748d9246276304968e91b2938b28d720e5accf94f0b71ca1fcba8ad1d228ca798119a41cd32c69583290110a4ac848e508f16724e5190719ab795f31c4b4958cd0958a336472a4e4bc7488aa0e9f8b291524a1424ec69a0212612a31cb89665647288d36517) (k 8 17 0x568b316e1743f8951074fc7494b1a627e094508e925c314608f52124ac4acb320e34435c5b8c11ac5193a05f1424544d8732544291319a10a5bc8a93113e1ca234b29150ea568fe28c2145993a07d5b429c51ab24c48989888d10226c3ea762da2542cc4b8fa12a41c9e88f29ca10a10ba29cb28e51a4c114913a0a216c3bb4e292b793113b4ac9186097515a5bc304954b444c9196f07313d29c952850908f22a5949289290712b13641c48cac9550fc40a7e25641c0e62f8472549f28c2964ad2722645cb336428c508ad12e21c9e9132961a22746c84a9420fe174a58771b2284898a369c2565257511e564aa8a32cab7a4e35c254aa8d92b239517404c7))))
(br 139
(br 98 (k 6 10 0x8689705b2744a88d9490ee5b8a116624a4f43f9072562b641c95a8a35a5f43293a202194a99492362544e9666c84fc3f8b346ce9) (br 128 (k 8 19 0x5246c92312f1471246c9235b42bc919222de31c8194916f4bc91ab21b23c44ac35ac60e612c499390f11268993d2bc6990d05d1b22bc698f146d6513d2c64e45985b86b17b24e40c59a264f49d1d2aa88199907896e31c4e9a22b4919711b21632b6ac9750baa28a284921a3c45147893912e5b96318e0da31c8d8812b430848cb891b28a5244995e6caca3282b45b0812062bc4993a1c427251c4f8b709111e35c9d0c215e6346b86d75453afa0d23445691a14e1856521c29c498d716e2b212b126a290d21c1c53d2bc698d618e2e8e905f28646c3b9672564eca297d09313a4ac9195e6c9ca296514aa8ba9994f44f45b8af28a8d85653d13a1f5232728a8aa97528a5642b2a298d2aa1043e8750320f42aa818a131c6990d22a9c8be88f2365145d48a87d11e24c8d849a8a5789593d236514b33641fc568b711a1a4208d318495) (br 138 (k 7 14 0x16e4f45789513a28e1fc5789d31ca285787f13a8d8930af15a3326053d48c31ca1a7224e21c8d88da7a33448c9527219a5649e89124a49c8d95e2462549c92511b4f4b336440cc997b24e564a48b8a362b20fe18457a4e46c9512711b10248c752762f2434913344342d8f511a20448a4a608a38868d12763597114b564f1) (br 108 (k 8 17 0x2c6958f513a12227c958f50d22746d14b23658c4e8f52b23a48116313a51cad843af23a4e508f1ca2544e8c712f1a63a44aa0e4ac25c3989d1e27aa5a2345d4818951471027289d12648c23c928410ca254af85b19a27c4e98e2ae16c4e92f46d3d1732862548392b4e43943297928a46c4e8a497528a3d45d13d1ea5f4950f5113494c093d284c109113e524344cf8a14e44a8bc94f12a4f44f4489630d641c9c92b24a3356f0911e23355b09529d230951a250c9e8a984918e4ecbeb1a1a256cc0892a4e24466ac63c4494194a186d11e514928e5595395642a63a44e88f3941d48d92b254932bc5c4958bc92a2567a95b28a256b28958e949425e9589f2b29e815c49997256b29254e4b3) (k 7 14 0x2364341f47a94520e59c8692b24e5f49513a24a1649c90d10d14359cac90e30424cc08f505a21446842a721d41490d334f109b20e2b4e91791262dc3bccd179254598408830d2638aa9251ca16c5989519a8d8698af2362e25088519a564e911311e48c244ad10a2cca384991b226344419811222ccc12753d)))))
(br 119 (k 6 14 0x2d90314625425424af22843f88121a3c49c8b29030b627e5ed131421d62dc9334456c56cb1a624e41ac2783498e2f2564429253c4568a892510274a7a0912bc568cd1428a88aa1a538c5) (br 131 (k 6 15 0x8f18e2062067889d09f2c62449390e46c6396f09d2a651c6398213a514489552a62544bc4a96327a9588d0672566389f2bcd915912a3a44f8d913d4bc234af16f25e31d2b29c868c5) (br 147 (k 7 19 0x6c92f13a3149e85185713e13e6c89d0fe0c107e65c4f88d0fe26c56a622f668c4e98131e4bd3d1931460e4508c106528a214509021b5b9276538518b7955254538652b2101564a7a7a578568d12b2304a29ca819151470ee594b98e91ca4ec57866975454689392062aa564b68c544c67cac92d18aa7a7e1e215a53cc70d104e5647894f2bc594808ad13a50d0918a44d67) (k 8 16 0x40cca8812ca5c44e4e51a228c53c8189f2725087591310e3451509f0fa1a25188311e2148993a2022b68196716f23650c4e8be4ac7288d96f0d117ca110658c50c8493e1fcd9179332204868cd0f655c4789f28627a0cc0b87b2ce4244f94321ac78a313a538788e92ae46c65c438b315e20caa87f1552ce334518a133a44d0923653cd91392a655ca787f0a12aea38aaaea15e1fc4d8a715a284929733345e4788c1565154fc5bca88ad8a746c39439aae2aa6e5391753c44ac4e99327e33456c9fa2627e8d9b22a253c478e522646d3d10d27a28c394428cd1e255c68a3625659ceb2dd2f))))))
(br 133 (k 8 18 0x1997509e2cc4f85992b1124e85952b1caa2953059aa6514548e51f424c959131524244e8d21ca1842042b88f1ca4c54526c12a27c418a326c7292b43420c4a87d13a20474851a126288a94f2de28c939131362262a44394f32a4bc95915262869a226222ea293d2ca25e4cc8a8c11524ed0d3341f45994f096184a59151370ce4acd11e22024dc7888b9373451309f0ee4b42cc98a9e58c438979491ea1fc408f715c89a1207f12e959452261d2305171131162b88b9e2669a614611e898b788f0b622c939231a40ce11629a2608c44c4588524e9185085b0c11161dc430662cc8f1464d85990e2961dc2d8439165bc7f07f334c70e522e24a4c44da1a514a78932121064048986b13e2a64dc4f9072564592f4cc5149796f13311e1fcb194920c8992b49c204304459134248088f34cd7) (br 128 (k 7 12 0x1572923945989311b11e5784a88f0ea2148a8671024d8958b313662852450936136218b32de1fc55c3f89d1ee0fe1f47b9428984283e8691424488b152274af31c1dc178870fe24c3592b14546c63cc993b44cd3097a3626c508af12629e46c9e9a6564d7) (k 8 24 0x25493937236434a28690ca226254a2ab60fab28348eb12e2e8664694f422c3a83b33449c7587598a2369e94e1451ea1f5132741a42d87d0da4ec498eb11212610c2d93612e2242cc9d8ca12626c3e902a2823c930d24e8938a128a8d84acb99422ccc715e2261a4d319a22618eac8b313a54c51c2cc3493a48ca985d3d426c4799a9e84e8c50fa276a28cd434f7127040a8a54c4e9ea13e26c7b8932bc16324649c7aa8e3a89b335150611062cc5489d0310fa44c7592d10224e524898810931f49d31431c96953102394898af27a6982bcc715a23c5397d3349b9d24e418e2a48718239454ca28853d444c918728c12042bc3a98e23c9b1131523d444c53c668f55148113910651c6692323c8d92618e598d307b92328a59c9e95e2760664d88d8af2726999a246514638b349c2bc939ea8a9a22ea58c608d70c620c46c4946f26e27cd313b1d649c4954b0eb604a28758d3276ac8f5454f1))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (((Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).2 (Nat.shiftLeft 1 166)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2).2 (Nat.shiftLeft 1 166)).2 (Nat.shiftLeft 1 160)) :=
(br 121
(br 120 (k 8 19 0x9d8291822e447d3116e4048594b2724dc9691312e16a12e4e49897220454caa9130d94c49692730c698d709b2624b45a8b912e30c609272cc47c1485dd154c44b8b325a304568b51ae54a7e0b92264ccb38752022469b9272dc9788f9392622cc2a4569b28783287512a5148093d1522dc9692333cd109516a5144f8a31522b4688c124e2462d448c4d98234d1520224e51c3589327627a2dd010b735c598d144c969b61863446d8d31660d12263f89f2022cc5aa3e23e5384a84b89521e2bcb311629c699b21861dc30c598a712e1dc568d11a68589f8af1a68f8a289f12a22c548ad14e35c578d33652d11f15a182254548b31b647d55455170a72264044046895745ca882e9513060e43289514e9186794514e9c85b8b3216344514b290a1144a8754b442c688952022153109f12e2dca99472161365c92318636c5a9174550d) (br 108 (br 155 (k 6 17 0x4325e26c4095b23e5148092322645c2a49e93124a2044599e29c49c8f88ba025448998a1ea4fca99311a2394778628e528a4f443c3ea2626cb33042448b91313633c4595a18a28ccd) (br 71 (k 7 14 0xba4e4439271364c4679130178e502658c8b9530868788f8430431452de52c7945c47ce725c1e44b87d08b8ca5d4ca97d23e454912020ca404408e722a47c69a8a5398624e54c49d1520243c1943889513d4051704b12e544879ca34caf13f23e4ec8791719e244618811a235ccd) (br 169 (k 7 19 0x1ea2b45483e943244be9390e709e122394b78472ca224af1a635cc1177326a89010cf3444cc968650ea0e42588f85d30250ccd2a24948786693d0530ca1dc449792c647c8a982605171a62a243ce519e0e243c8b8c513e33ca91a22a225c4893113633c688d32b4731171de2ae4ec9f92f2b64047391523e0de3bc60a264b84b91618a548d726634c81) (k 8 18 0x1ce47cc31ea23ee297d19e0f527a4046796635d3f22613d1a64045d2fa22a4f4089822246296309793d23e4fc044c125c459668b86795210123e4b9270d30f524e4083392a6089398a12a0fa144c31a61c44895e2b45248f93d296454919390b9a4e48cbe9651174b45c4299654f4c12cc5249c9172a4a88ca12656cd086923e25a47c388690fa6189e99a24a244244651252b65e53d1ea5945c49194330a58c7a8a191f25e59c4512f594be982538a919e28c568e610234c9c8e71431224e4ad9251a6578a915a1868592317911249c3988118a899ca1a60e63049193e33cd1)))) (br 128 (k 7 19 0xaf0af304518c31a227e2bc478d71a24dd170a327e2cc514898d1182b789f9134dd2726648c2dc678b311e30c114738c312a4ec99aa616e4dc9f8db28c1cc9b8b511e54c9d93334c57a7224e0d22bc5b9651ce2b46291f45c9c8b30ad28a33c6991e4cc6d92313b1864cd534544fca991f22a23e4dcad4c444c9793729225c6b91714b30c4e49792314630cc52623450d) (k 8 19 0x8b2266294521a4947a88a92521e5c4868c291524a43451544194c690d0da21aa8886a2a22a0b45a8656b44349284d0ca2d45d24415e8a9250b715e3bc7389f16630c9990b14634dbb06686d05a174ca97508a42d0d5cc3bc328851660853349794b0fa4cc2e8651a667a9e2b5311ca1de44c9c8b90fe22cab8a90ea17244c931171ea25e43cb913e4b45693134c2049892715a28cc316615a2e53321a1521ac8b9270d32a639447a7a5448988f9270ea988939172de668b31862e44c48ba1a8584a99e6883a93f2265446d8ef0af29253c7393b07f0e6554b98cd47c9b88fa16a98779551265c824c811ea19430ca30e62a4599330891ea53cb293d13d30a3948113127a4f873186858b9344c1))))
(br 115
(br 128
(br 98 (k 7 16 0x7243c8618b52e61e4b70f72ee5986188b12626c49cb345c538728c712e5cc488a49914ec978758c32dc26c25c9b94e8ba8a5449186b88b13627c6386196e10e1ccad843891136979372cc2d46186f0ba1361fc3487d0b2394c728a1ee2cc2e9672aa53d2f07f1169ba2e4cc3acb795327630d230b327e49c9d8c313e5148ba3e9c840c6193b48c9f858c8b93f4ec9186196a30448cb749c29c5b9274cd15) (br 96 (k 7 15 0x16a2bc9f861a4e35c40d370952ce10c978b32e631cb191715318e45cc348c45d0b0b309527e31d450b527a2cc9793b12f28e5bc9da7e938db2468489b95318e42c52c4894927e8fa6229e47c638a31b65148b85b86b49c49c9da4616625449c4a9492626388ba8a578a98a985d28ea480924515) (br 107 (k 5 10 0x12f27658d0d27e40c9b90b12f09b20661a2e21242cd9) (br 103 (k 7 14 0x8a92f26e42c8f93f0c710e1e41e50306b434599862244a89e93909545c255152bc4e49b8812468488491f26223e4c51512a11e1b4598952624dc8689b2124fca709b96327e60491a2e25c9c90914912a515152bcd911515e4dc9c9452fa13e2126391728a408ca97d254ad) (k 8 18 0xa789b0ca4bc4a8e50e529c57cb308712648c8a88a92a29c254b32bc4f45394f1362bc24c5989b14e8691e0ca1dc4d87f14651c0ce2bd171369790951445d1f11f54c1c44d8a88b71023f91f29e2cc64cb394f27a45ca894b12e27a4c51521247d5309b14606326c4d166254674a499922a48ca8931114caa1a5a8288912a2424a793128a15e27a424e51669394b1d622aa995a1990ba224b51b25544286d0b20f22b4e50b52a20da47cad8594e4b8a2a24e30c30d8927208653c3c8d92a281a7a4342ea2865a9632a28695323e9882f88f14927a4dc989363dc7589c9150f73ac8f91206947c255151ee224ad08a93123e5685f0fa6ca8e2122d44f93d15a2dc5191f16b48c26d3142c22c2e8b30862da2b4248892f610c408b326c3e84393f0be2541c86f0919b23dd4f0ad1ee36d452bc27248c599b24f4c345cc7)))))
(br 96 (k 8 17 0xbe85d22a18e554818e508309692525e4b907514a71466186385d12a1f4178a7095514479372e258c4944944b9171944784792227d0709516624447a2a5784589b94e11625d0728e28c859ae11e4dc618514a31522cc49c9690b15248c254a293d186a38ca18e28c328a71669282a45baa6494449493d48309724e18e0ca449231b2348a48939494ec9185392721648c929b2398918951665793e24e514d71490ca3646d8392450905989124a36c668d754c9b8b918e09f2163d5491de0c64fc7b8f52c613e2dcb18db19a8584f891186a3aa631d150d90ca5c43652516a14e31d1540d31) (br 132 (k 8 16 0xbd82d08228c3e88313e394568d714e12a3bca495326642ca38969691ae4cd251471ae30d274f413e598cd36412a434978e91ca6c82b44b84a98652c328cf15b2aa6946194b05a1952d3647124ab88618a594713325e9b96f3bc334498c315e514db0c31127286693d16f4dc9c8e931c31c9b86396f3941c53907310aa2a460c751cb893312f24a9e93f1854e45c54547c28e928b716a4e4538f74355113b0a348c9f94924e4b4568b50d910a5151f13924a47c214c8a7e524364929490ca29c5793e1b2778a933c91) (br 116 (k 8 17 0xef206494618db09b0fa29c678b719a30c8307f19e2cc518a716e4f88a92d2b45c8a79732ce56cb699523e5249982b48395518a9191723e9e92517216a4f49793324a42c8f86190627c5c8af1c57110b24a27e51c3bd1f24a27c57a2a22a2543145a8af27c30c831c55102d4be98ab888185a9162bd5528e15a2d4579530ad28e3dd4506d0ca6544695b0c3494578a28af4cc8fae223e495514544945a8d918a9692208630c538b32662d436c11e55c418c315a678f716a2dd530f713e18c3e98e19e30c818db0f754c13e6c8cf1ee63a8e8a8b90b919a2d45b8db42d31) (br 92 (k 7 13 0x19d2da43447c9290d27ebe89690d134a28f50f721a2d42066b5652764bc5a8e247d5110d2e224a3347b91f09a2d5510ca09a40c8698a4882e91f15a0ba6c48faf2544434a890a2ea194818a9af2524b889b23e6ec56a4a55531) (br 152 (k 7 16 0x8a8952064342ee50c859362147b88f1234e45544fc4d9274548f83920c3dc1893e2ccc71ae25e25e48c9112320c2148a8630cd27e6389528c1949788311e254a730c5cc4f8951223464fc4d8a98c727caa891454af13f10b28e3343353f454ad) (k 8 18 0xb310b22e30c6b8c54b4998838ad12a18a8b9954f45bcbf9072064cc979670ca4342ccc54e45149e90d05187329e4f90d2bc9c8578ad334998c54548f8228951ca41c8f87ba2e0a330c6688b49427c45a2a22a33c5987289690729245c8f8fa5f48a9861864cc9799a35d712044fc9292d0f225e1fcb195729251c9d93f25a7288f94f0ee0e55c48fa5e1e4b303e88d08d5c50d23e5189c8c8a1a02a8a9072bc25e47c9298635c4f8a915a24a4dcaf25a6788a8a315a5c45499a276524c087d0389396449b8a29393024543490a302524655f42048395322a2a435cbea1aca98a488638639372cc418a713e13e4fc72a0e4b44dcab93f2865c4a38b189f1ca56c4a9452e251c515234b430c818d726e33c4f8c71662bd254348f8968b342d51)))))))
(br 109
(br 139 (k 8 24 0x22a0f65c46185691e4093712216e26c678af0cf09a2cc21c6b8f51712f22a47aa16244ad4b410a25453c3a96a67a722ae4ec50d231a633d153c45241cc8688512a9c88996e29e44c978f511a598ad12311e194a790d0ea25a1cc93a927b8698ad1224349ea166883a92325a6446894927a3dc6292530415a2dc3f95512a2144d8a71ae2446794f3c47290d18a16e5e4488c52162cc2cc869553429ca8a304a48ad867a2635c9d8d49913322143047b91aa2a7a10f206a28b5a7e20614e24c598cf14f63c9783d8cf25e6895e18e26c5b9ae9c848939296314639494353722a0d10d161c3faca4ec29c628731221fc819862763c5150d13325cc6098122a14e818852769e90d48d01) (br 133 (k 8 23 0x9b8c72a619a43462923212a289193345418e5b8c518623c599451d229c56a4a2264cc9b8e52124046395310d212405450679d243d150a9494424a88cd1632462d45488721e44c598548b50a443cd6af23a433c61a2a434f11552c643c4f8cf34480aca429311451a21cc9b8850ee2d43a44c4c728a938b887328a2d4988749311dc42a4a24e24a5b4c145486a921525147893716516630cc58f71462d45393126e3a52520e4344cc698c515a514548cd14e494749074542b51324c5445bca8ae64f444c51ca993f4c4b88910a715a54863982788c519e0ea3149789b0a93065253d0b53b2304a488f0ca5149115528a4084f4c711e38a122265d4679310f10c31fc8389319e4a9a2968998b192322a1a258caa99e7892529224649447945424f5) (br 151 (br 134 (k 6 11 0x292634388910852aa514d12f25945384d8850fa1c45949199a10625c9196e2d4539e216e4dc599130a2a263dd394042e625a4e55b2cc334489391c4b284520240cc5) (k 8 20 0xa489caca394998c30f71ca2b50120604988920e16a9e9ee60883ae20e6a88d11091a62d45b9d21ae808ce9912aa4053954c5c4818e92f24b49c8b79732ca4e47490920e554a487a2aabaa8a27259c748c12021a234d312069b8538cf16a3144e4538c110251ca894320253d0912d2064f474a0e918479511025c4748d105ec3b9662dc7a8608d715a3a4a3926a2a6608a23c5b9371a22146b8e513112a4245d4bc93751424cb31372dcc14042dc204398268851022243fa7ea98d30d34dc8198a898408b316a394a38578d712e3d4d28b30388b7166a890252c3288f152678bf9511ca628629752e25454508f10251423d513a49b9314943052706d2625d42289528a28a4e4d10912b4998b515712e344a285b26e1a22144aa720ca9889e89710227c5497926e5a8579392625b99e14e334678b548c27a514c12e22144a8254a29824ccb709512225cad0a925a4e4778ad24c5aa2649cf1)) (br 157 (br 97 (k 6 18 0x4f48194931cab8772a64fc54c919713c448c5a92524e7489320e29c9c90913f1de49c2dca98ef3a4c51a21ae48d01) (br 169 (k 6 14 0x27a18e548999d21365549993d3446084d89108a2d462a1a2123a49f8cf15e40c9890f1128990104797118256cc70a63d4ab8cb9712027b89f9574ccb3a2a41c20e6093726245525) (k 8 20 0x8a8f121a614688a2a7a0e631c748f121a16a114549491eed08a72024f5310a749c30478a5a494514a492508930231c810e2544314a89d24dc8693910f126434449a222a59c869e229c4dd011852923444f48789322635a435153c49c8e913d404928d2b283989115235c688cf16724a594a49712a219e34c3148a9892fa644910a2544b89d24e44b4d1115405451231de614b394924e4953702f16e22456892ae25449889894e1025949e95124e22453a122464b42d8731a63dc2bd31304c712535a24444965102544808328f716e404d122a8689890d0ad1a248d010b325a2a49e8598af2668a90121e679e24f8748712124e4ba8669134c47a9652463445948a8d71ee2e24fd2324ea292513124a9b81c50915a3a45492714e6389892319e26648c4c4cf454939e24348d))) (k 8 16 0x5392728a4e49993720e3dc4c48388aa4e4cc7b93757c4cca293133ca7833cf11ca4e468884a0220231c7889c913212a2880a2a2be434728a92fe4e52555c8516f27a4fc3f8b71a24c454ca28651524c4cf16f18e5149f94319e1ee8084aa728a92514f22a4050d1250713dc3293311e4344894518229c80a12578a790920e434788a70ea2d4618c10711223a49c98a122494408d13dd2d0a719a19a9b8c50e918a305271a214e3146394519a678618c11a283a06206334518b326215e53ca39e22a453909186454f5)))))
(br 103
(br 139
(br 146 (k 7 13 0x1731363342688927a314334a90c526e6149e92208f245910af1223345f44898a50c9790f2f24f43aae207a41c489150da59444a722262a4108cd1ea35cbe8a288986d2cc9b8a915e1020e6599ad0ae2a43a8af6449121a2b4d9) (br 138 (k 7 14 0x1a628ab185789129625c639863d4668b91533a44ec6394b2fa3c4668b91d24053f0a29630f2578911525c4668b94e44ec669451d254caaa7a1d21d25545c90228a434619791571ee1c4e95c451cab96328629e5793f276435011433c523) (br 150 (k 7 18 0x102524868a4af22246893d12a1a20e444955292245750853522542cc408d71a91667889536444a8a3023c4b88970b78f12cca589714e6c9ea2d42cc638a921a2e44287a83916e2a45c98d10a7893d1221373645c81c9e23149c85a2d5ad0cb89726e1cd3d1025e4c883685784d344d68d71025e4549e243443cb19131862961e45496321a1cc4d8b68d127c578d73c4c093d19426c428b93145aaca12252444841166204b28c515a2d475) (br 134 (k 7 14 0x28e58cc89235941c85989f1ae6c88908d1b28088594316618e2dc5989b226166234d14dc3c457a463289793727626e839571362249518a30a254629452ae21e5156f1453dc6c8aa8c54dca3a7226e26c53c638b31026c8cd1522e549) (br 158 (k 7 16 0x16d11a634d68b89651ea2a4898cd1ae408c094708d214d692218621e4fd531ae3647b8af0538b315a664d392f21ea28b50b286cad659caf1ae43d391652725bc2cc6bad69fa6e2f65bccc9531ee30c40ce7a7e91a0215e25c2b96715727e43c730572342e84d9131222dc810c716e30c25c4093759c4fc25c349862449daaa3a8951372aa5143648796623c5b9ea688aa90121e55ce9) (k 8 19 0xae2bcc793b13728e1ac7bb0218e15cc79432cece89d99d2da1ee4b84a1eec69551852aa5144dcb916e448c283592f35a26c31c579a2b28393c44885993b12e2dc7888d1221750107325e3dc248f114e6c8a28d9122548234ad35a17459cd294326e2cc0943694511a11a7887d3025c468b0a6c83688d3826b42e8b72aa34489254664618cd2de724d085b89f04a1b4598854046b46c8590c313759c4787d3446682989b0e26b46c8d13c5652e23a897897a6e31c1dc54d2f6644dca79e22b4594b91852aa3c4951525a82b93b1ae30c214299812aa594209722a4c5))))))
(br 133
(br 104 (k 6 14 0xad1b258c878a9194ba8568c325427cf50638f110f23e244478b71e23aaea11a254568639231e22dc7555443cf54c480891854a262446047889130c7aa7a1064c50d) (br 134 (k 5 11 0x29e4fc4d8c71152d448ca295526e4bcab92d3c4548b19131063346b8c336448d01) (br 164 (k 7 18 0x598c312a3d45b8c516a22a3145a8ea2e447c4193324a30c448e918a454598d90d90d96b42d172c09650d318618a18a47ca2b224dd091252764dca285d1866c9222a647c8781698e45443c6395229c5b8b50491221ac7485d25e53c4d9729885a898a3e4f501) (k 8 15 0x21c8087716e2aa33e8f91534cb793306c88726e47c968b74244f49992525a2dcf5172878c388b33e5fc9b90927aa785a8a92fe28a4f498a264544550f3dc23c1c50912a27a8086195a514748a70e9102404c50e906522a9897236430c9888f92d1ea5c8c515a1e248ce915327a55c9d96f1e25150112f23e4b4b8a1209e3c49b8aa9095148095110a26e22c2b8790ce5c47ba622464c515364b30e92124f423cc69651d2254408d96441cc878cd16a988a292d27a29c338b513e789529f8aa95128a11f28a9d93711f54d2509ba4a1d52325a2764546055528a1711c4ad11325a549b22e447c6690f22a7886189b1ee27c27c879632a44b43b9e24f4a18b889b1025c88a9250812e444c6c93e1363c45a8eaa9a6223e5544d9232e64f4ab90f2ce30c84945404c7))))
(br 145
(br 129 (k 8 17 0x1064cca384aa7212a21c99a624340743a89521a4c47a84890d2d45799a26251c4f9522e231c5a89112f1222d4f119a3325c5311025c8aa8910ca4c47a8978571ea2541c86394f25e4c4753061945149121a5794708b2ae244978652623d4b9152688328f52e2514408412622543350d095131334c707518e0c43c88f94f0a64f8329250f24543a8312624889e93f2721a2a29ea22cb32a62a4d913d1e23145983c88127a53c979572ea164b521a0f22cc1e4b50ce28e4e4ab8d92453110d26231c31c4886521a688a72bd01) (br 134 (k 7 16 0xf128a2e4848d12621523c4669152e21e22a48d1a710a14c6c9431a261a8e1a22e4898b19714c48493e1a22a4539095542ccab9654042144a94516a1d48a9511471862e4a8875344849550d927680a7e27e58c8a883a8a4bc2a4929091c45141681507a2a4be9c532a6146c875344989551672c62d4b99752de544ab8b786911a544bd96310a988d1404af) (br 119 (k 6 10 0xa89711164cc5c9391e21723c46193924c2b44888136422a4b4c72a24c42d4989722ca194988a9172244d10689362a45fcb283325e5989336513) (br 104 (k 7 17 0x2e46382b84f0e62e53f2f6b295328a26e1cc665511124a81199d2a63a8a287910a4fcb69ea10a4e44e4f54b415e4896d28e2c653c8f8af0ea3d57113718e2cc5483a9225b53f4f4244bd87713e59c458a993728a22c22c9f1cc2144598e1b2244a295a2dc3d4449452e221c978912e4548b79550f110e4a89c8b71727a87a96f1862e4638652aab89454b50713b27e1372142bc97b0a54cbe89544c2dc5787530227e4aa7a80931) (br 159 (k 7 16 0x9e8f5122166408488a919a53cb393d2ae47ce90c71861d45996315251c4f4a38c3286a29e22e49c8788b9272a88639533225449c93709133a644b89721ee544428910fe594969d28986385931a3644092d04288f2459126e2ca515514242446c82c8950d25793b1e215e224368ad2760ea4aa720b30c766d654f501) (k 8 17 0x9b89c94544c8a8f51724c42449b95122a47c2992f2ae28a1949295723e53c969374245c9311e2578ab91f29e61c9b8f722a2dd331150ee214969391b22e28487491f1b21d24a9091130ca1d48a9091d22d45cae23888a87725a28a848851b2408418c317223e51c5ca2a4b4f109c9151666c8c32ae47c84a0228e47caba622122049889888d2cc789522ae4e451d0917225a1b2214a1a0e2e28491512a2e23a43b895125364848e2a88a38c331a58cab8abae222630c539b225a4dca8a124083a89514f1869e93b152454a193728e7887b8890da2b44dcab88925450d1529e4f50159cc7))))))
(br 146 (k 7 14 0xb321e2a4a288f0ad1451ee4346998ab888f8c388716e64ca59373bc57aa221e44cb390310330c778ad15e2fe3bc81881544869b221e44c5b8b8a924dc34c9b9133bce917228e55c478d32d252c9b95315e2b443ce917254531) (br 143 (k 6 13 0x27244cef08129e41c9e8cd524989011e211e4f4968f12ae30ca59a216a15e244428b88c52a29c8812625c9490850872a63d8950ca1221ea5797223c1d4b31866889c8d12ea544a98f11526c85a95340503) (br 137 (k 7 16 0x13b21a4f49892d152344748f51b22cc5dcb38b38d2aa69b86715a25c434689650932a65b95227e2728689f93921a848f525a2a4b5172878808730e92fe43c3993154c688748b30b30ba9c89ca625c8d709b2a62a48093130a24d3714f126614969452628686896e57836459a8a2e4204d11de9988695330e76c4889c90d2625c89f93d15e1854344888f4e45c92d2d4548879772ce11e514a92a66ca061b240c4c4ef26e424d3) (k 8 19 0xe92724245d4911395448186c89b1ae30c818ad4044fc6b8f534a1ee25cd119a40c548e902deb28d31ea6953d2cc5b8a9424244b78d116e2b45490916a3a52d20425c688811092ca4e46895234c66a8a4c42145795316a20c9986c93116a548b39712aa0c4408cd15e2544c44a8c315e5a9450b52a50313d10a1941e47b12a26c26ca9106688b73c4194ba8f516a16a2cca8a722922b4429554c4b913916f1b26a5491724c4548f10b91362dc2e4b3262689434dc2a45786512a18680889212103664d084294e14e6655b2de514b8a720c3136b79031092e2408178812d4669451522e4c8a9219a40c5b8b314e2de2cc818cd0ee2dc951722e62e4b51370af1524a8788d71862a45c96aca8854c454c1d4c309316e549031722048484f94710a4e4ca9553445aa5a868c5)))))))
(br 97
(br 133
(br 134 (k 7 13 0x6b8c713e57c9793f29e35258c5c8979310ea5453b126106969e23144c466995122614aa8e5344664519632761a449cb1a2e4c4a295118e808b89472c60e658c1781f22a5449f93e226544a491524a2624b49389f83f20213c651364552331c4fc48c938f12625c48091731cb30fe35cd9) (br 120 (k 7 14 0xad2e24ec8a8851ea1794bc9d8852ca878d91572622ca9693b1b26384996610a31cc79812e655c9d8b30ad2e22cc4f4d693b28e214b894531d2d202b38518b72262aa4fd2724610a554ba9711073d52d0d90ca1d47aa626887a8c695538a2686886b0b921440945594304751b24545a94f28640517) (k 8 17 0x304b88972766c89312a2dc8f852d2522a3a480a2e22a424989074fc698a88c12024fc969ca1ca5246c85b8d30d95c49fa62404d108a89b5245c43a83993f32648c51c9f9653021a5992de6083a8e25450909f2a247c9889895a23e544c59230952aa988ea28cd116f2ce1a49191f2628088390113e25a20eb79012623e84f9312026888a88126c4c4b394b09547c4c52518b10247c91aaa24a12c1c923332424e5202599b2638489151665449f88f92d0488a72cc63a92988134428c7182a4931344b90c72de52c4a8b315a314b89510c12a222a494b198e27e48c9792719c488e513f13e4bcb31ae6c8b90d92ca2cc4f45b9712a2729d245c3944d8ad2ae5ac1cc56a5e23e31d0940545)))
(br 139
(br 120 (k 7 13 0x1a6244b28c117220ed690d27250c5d49790715e35cb18b31631ae0ba41cada8a3521a4a28b313e2bd650ea968228b314e1a458cb28a730a2cca1a8a14e428754e4d90d938a1d4349432da554174ce9652d46985686520634ca19550b70af30a2285d2c686a8a808bc8af15a4ec50c5c89b1822b54535a48d15) (br 104 (k 8 17 0x15e58c2d90310a254478a59635145c8a293d11e194488ad0ea498969752aa5943aa921222866f44b89323e245452a634c174b29270e512a5f47531c1accc895102246a98a49031551ca06599246204c706b1223040a89511a11a2052f166a2a7a28a2dcb287512686a0224654c9789511312ab791f065286a287293b10f11e135530e512a5d4c706509a25448a8a9689c90108a1c46389528a1342ea7a15b2c621cd09832f25b52d31a25e23c3996f0cab28cd30a5d4335454344e44e41e5650732262bc4b87912232a8a4f443cb189f0f2428a589727a7a8752ccd9) (br 96 (k 8 17 0x2c643c194879151153d4950952923e8454752fa12a0f225481afe4f81784358c6389292d09724c17a1e598a591f14941c254328e528648ca4a7a4543d4839471ae39451c6b8e5714450811cab2843c8a8952ca12aa49254f48398e31a644bc91e22abe94e25a254e094927a1f48389290f22a524af1632cc2cc6baa6208639452fa18ec785b8af5e4b18b7a462cc2d95323e2762ae26c329652aa50d4524654c8f8f216663c31c2e8c394516e59a4e0b691a7a808b9) (br 92 (k 4 7 0x4892d0b518e34d150eb16a21a488e52ca45539) (br 116 (k 6 12 0x53c4d86525a29c2cc968e548c25c538e515a1f466902102388498ad11f204c092d3221c45c41ccaf36427c758b7315531250b319ac08408e24b4c715318e5546046c9551992468a95712316e2d42f9570ea639534f501) (br 108 (k 8 16 0xc28c528a0f24f88f03c89f43c4b49e8434bea92409391751c49710f27263ae20c72ea58c6760423c4f95721e40c638978c724647c792c65d50104a90d18e9687527e27a878cd13d4e4246594254b1b0a638c29154341dc4f8b312a5d4c291f18ea482289511a6653d12f07224d454040ca4e41d86d25e1ac389631252cc8a8874341dc368969252724547502a0fe12c9e8873948f244af10f12a31c9e8c522a0fa25c4521a5f44549d92f21a5f441c86b2208869b021026443524083118502272a8a434208bc99124a524209812e6be87299110a6049e91a488a593b0ee49ccb8a184883d2ca235914f44f48f2465cc50ca487919921e48c2fa7a638978972be43ca396d27652c919152865250d404a7) (k 7 14 0x3b82f181272729631362060fc9c8f22fa3949c92214f0ca729232ea58c8a91f1a6a988f89390328648ca493d0d326c7f31c61443c57a920ea0ea9d9152e62c6a4a4e48d0d1450321045a8912a6332698478950ea29c918538790ea8f98e0d21e4a28b510254c2dc538750f2638d31229e89c90f24e244638af454ad12f24e10e4e472963434c5)))))))
(br 98 (k 5 12 0x968431ca4e48681fd3f14639449c9787f2063949f8b3434a99b221a54c5b8b31ca84901) (br 128 (k 7 15 0x1392621ec5195114e22a4f4b193914e6c8ba9392be50d570d915f59ccc90311e614344819e23260712c63a8a795f59cc71991a2788e518544d3d0a785916a6386d1023c53122a2063648a96716e5946893b435270a71312267888116e4243650d2a69785bca897d40cb195522a12a51cb18d12aa2aad395f0598d9345030751a247a724ed1f) (br 138 (k 6 13 0x5c9031462dc498ad1990ef2c6c08851464085c9530b93bc5992249c4ec4ed3f24e2c65ecc28c724e50cb294727e779e212a124408b31e21d227c9fa8e1022451f24e6c939) (k 8 18 0x4d8cd172555312724345689f90d4247a88192f2ae27d0709113631ca89311ea27e51c9798241c9c8ad4f408644d250b54b46886393d12654c1f4e917234455d134c45bc9f9511652e43aa722a254c6689694519a9f89f9452a22444293919a538934251f0812c626c4887702f25a59cb292514f24a4c5551364fc9c89694520e58c9c89ca7e3388993f272424e531c3443e9af12215c58c68a8e3a449c8190920e6381f46893f31c48a3e4f87f13930a27c4881884f1311e2228654344e4e504bd270e6728751452ca1e255c1107549c21cc744c56c639552a624ca290d12227d0709147cd11071a22623a93f2ae4e4328639093944c4938651ca8692a5788687327a4c4789392124bc8f8609550f658c4193913d21a5ac849574fc20d1f31c4f96612a5c49c8a39393c49884f92723e638b791f24a24460a0e20c25a9fa1224a544328f11024c50d29cd9))))))
(br 133 (k 8 22 0x2e48795110e4ec898a8a621d4808a890f10e4b489a7a15a554195132ea514228952761d4a493d19a8b91524a424344b31092924f47492522e404e50792ca0b4988b5202214848d10d1212348d30be3043e8a309b33426ca485324654c6996f19a28aa88aa90d34447c91a024484b891a022e44098a2461a4478b922a1dc1dccd14922e4549e9252622e4439a63f98e07248c214b3aca6548789b2264f4668549171ca49cba93d5241a249c5c88a87f0ea63a922924b468aa61a22d454a1a989450c50d2748a993d15a31454c669525442d43a95118244c9198e849ee37223cb88c092f11e514b899129249ce511740498889a1a2e4d7) (k 8 17 0x15728a47ca393724e152112a285d2ea47d2d0d711e3044b8b7a6e48c35c608b308313610e5146907f27c5998e938b392f26e4ec25c6398a55c4dcc989715ea4a1a1662bcb189e93b48ca98d323e8aa0249425ca291f0348f715a2cc3e89f47c8684f8b549c27c2249b0d25798e24e5949b87f15e314499ae23e1ae254b511a54cd304287f18eb292d28a5b43a8e51452a63343a8c71a69e81689b2ca23ca98578431ee1fc5998e15e1dc499a68089b8b192f2ca578cd06b2e42e423d2f24c2e4b347cd14e44f427c5ca4a4b4328951ca24a4bc698c723e2e57118a1a615e4ed15404e905c9a63d4938a921a2345b44290d4e42e44189314e3d4334578831160ef4bc1986924c6144a8b929d3947c2d4418930be4ec9389b1ae0ea2545a89b1ae0c8c295321aa292f0d230501127454f1)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 160), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2).1 (Nat.shiftLeft 1 70), (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 160), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2).2) :=
(br 121
(br 108
(k 8 20 0x1522844a8a30a31169e8999770b68a89717b12e16d1309745c728f51a630445c9193d25e5442e88d93122e23c4b92f1e2668458e53044e95e22a06a2249791712a22c7892b334d713126648c2f87f11e2eccb14e1ca3d4578d715a30449ca58a312728423c8b9961025ac9189188145c9f9828a87a88b8cb1526ba164f88d90125e3946890b226122334b086514e3d4688c11020a71fc6684f2564e4a793f51d1730c2a45693f13a29c6b8a493325e48ca995e30c54ca389b1525ecb38970ce246658548ad3bc4e93f1862bd130932262b4358871a11764cd4913e15a77a2a1a2204978c342ccf)
(br 156
(k 8 16 0x24e16528a6d94b32c49cbb11528a6788991511e2c21fcb78cf2bc5999a10e2ec678678fa0ca2ec5b93711324e48c959151763688a8498cb45c9595326e4fca93344ac939130bb19644d7d3224543493a4486b8db16633c49c8b8412fa6449d19a454910952a62748694219a4cc9d92b11514e4ec99942394938f54844848682b87f12e2a43990d2424cccf07319e77832c32d4513f13eb2a028b9a21661b44a8a31122dc51c599762449088992f2465144289513e2442c9a24cc678a721a0d2594429bd274f1)
(br 164 (br 122 (k 3 7 0x24258c85a2e28c598cf) (k 8 22 0x8aa763944dd2719a15e4dc868858bb5cc9595223659c978db24215e4885844a8893022149296e6b8a38a79274ecae898a664348599626642c869172964bd6509119651c9b8b722e224b297622e4cccd3c451caa93121a35243565155256484939754cc102684398ef13e36c1f4c09e21024f48d8aa96f2fe59ca38d727e669274cc5aca39750d236d311330ea9dac62a63c48688da62bc85d8ef1522bc3a89327659921454484938933944f4a793b2626342549e9ae22e35d7514b21a4bc5489b9bd1f5651ca8598211229e46c8bb061ae45d4b13b22e6d8938252e64c45d8cf1272849d89b57445ca394f1ae33c4f8db2669e88a9271662ec65846d1510a508b192711b26e3c4498971368b8cb1862ec45c598c32768a87510a66aca2364bc9390d08924e4daaa8088592712725e30d0119e4ec9884c4b716630c6786792f2568584a9211528baea24e58c8593d5944cc5490b394d1)) (br 68 (br 84 (k 8 16 0x6787791723643444c4990d0b40286d93321a45cf119e404d71131764946791b1821912026d92f0cb2742d2bc3c46d8d721c6886588712a2ec6785d8cb6642ec6793f115624f10bb19617649c4a8679136252160441113236176304514f124216e16e658c49534ec9088a8a89085796526e4ec90b1a1ae4ac9b92725e43451b32624ce9132ea328659270db485251f432cb088b8b64dc859890af2764a85b95309346c4088d93324e80a2a0921948aa42494cd) (k 8 21 0xcf4844a90d11b1812ae3349d8cb24e46d6310d4842424347789393e4bcaf097a1a4849b92632cbb10d0ee45c6593a6087a8cd0ea304a117513e57c7787aa423c48689d09d33cd106884921a1d44a861554658a115a27634c568bb19a32d15404664658108ca22e8d95309bb0215e194cc99a32d3d1571362ec3bc898bb27e54455cbb821146254aa97d12648c8d93f4cc9795e8685789326e32c4dd27133216454cd484454939171264845d48a92155c13a3045da2a4958115711526e35c99a1a01456a8a32c484cd3c47a88a85d8cd3d43a8939a919a6094217626c898518a133454cf504389b302aa9750aa28433c5b9ea9090d34579)) (br 204 (k 7 13 0x10d22e46c4a89391b4045692f02848daca8a98224e5d48d8a293f0de30449a5e24e29c30478aca3bcb98b989d20232c498a745cdb2bc4bca292522a36c6b92721c688808d124e28c6b8db1964889392b2de54c9b8b32aa46c25645cb71ae3050b24a29e5cca98812362e64c493a028a8918b311e25ca98db33ccd) (br 196 (k 7 15 0x4949088726e15e4989d11b21a5f49292131a094484a293a55446ca79211a2b786133c2ec659130ef19e434d119a3054709d27648c498939ab0ee4ec5696e2cc5146b94733c8b8bb12722e2dc57c7715a26227c3bae613e5d89d12624e9d98222e49c3bc86ae62b5214544ec689271ae256b893119a164b997915719a46c989470b7196584d722e27e93a2a10a63422849d153342746b8898ee53d3155501) (br 188 (k 8 15 0x688a118255c6596b1b627e36c5d91713128a4cccb24e24e0b425e9f9534c48b9e219e9084a88b9275cc659652422622849089f2ec97893304af0f11b6594899812422425d8678228e5594d11424384cc5699633c36c5686789315a9f9534c436c9992725e2544989991b0d25cc36d312dd0108d8d22be49c7791b4c43c4b29451de14665d0d25e46d33216609ae13e24c858bb11b2166782bc6511724e8aa022e649c56a42076194ba9a23949109891526623c8d92722e1fcaf08f0ee598398932a646c3bc858652369898212633c85a4207f26e24c46d332165b8ef344cd) (k 8 19 0xcd2964cc9388b8cd16632c5d8cf21ab186d9312c64cc5988b9232665749391e25e8695e4ac44c8696104f2cc9b8b088126e66836d3122e52c6693332c9386789335d3f0bb17122e4bcbe8ca0db2dc598bb4544293a22e1265793308b22648c9b90121a4fc5c4ad95d21a59c4a8a724653c8095e658998979314348599e29e4544891322e5d9e22aa44c868cd10d18433c454aa8591423493a9084590d10a33c33c9f9172fa4a8678870fa12623c5999a1164fd0d594aa89d3442bc3093124222e4ec9385792322e4ccd093b2fa328578ef0af4cc9192122e868b896324e45cf145413e1dc858831426b93a608e5))))))))
(br 109
(br 139
(br 116 (k 7 20 0x83186594ba97124a28410e9394f15e4e87292512a564788b71961fc4b8d313a2a46089329ea39130ad27a2c234c7898685830ca113a32caa8a94044dc788b293a242594978f113aa786989d0ee1a44b8931962c64fc6392513a484af0fa8985789d26ccf) (br 96 (k 7 17 0x60ca19272b64344a8a928e2dcd71060aa254418692b41dc598af1fc50c928910892b42b440c4b95d2f64fca2a6e484419522cc930a9142554338a48aa0b735c41a2a5144893a24a32c4989715a18e0e64f49087d44c669521ae30c478c71361fc598b7564284284ac8b330c32c498c71426b8915250b0b7050a4e14234a920ca2842589315e448a908f334f7) (k 8 20 0x44c4493f11e2dc7b8e51424344e88186512a394ac94929625cc30b793f1023dd45186668548aa94f13b29e6595e2b4728c30cf15a30c40ac227486a46055574c488aa922864a8ce92f286548a10850e22549799e274488a293b25e568b310d11e44c5689d14228a25c898952ba4545688119a6996e9b84d8a28d31ee6694929629261a562de56cac9490c2204638b31222725144a995095112388450aa30c4284a9491025b8a49668086b8c32022dc49a8e42c35c538269010b21dc678d22449c835cb72249d12324e494ac9011010e2245392b422a594a794512e2449285b9ae6791315a2e62245396321633cc7256549e212729e22a1a49e97b11e5695e15a42c9ba261f44884899a152152224ad19a4e4f112712242c568f527a508e54841364e8d327a101514be90d1367b8cf1ea12a20c2a8672263d4428a11363c44b8509a65b85b98613630c859272b4d1)))
(br 133
(br 103 (k 6 11 0x998f71a625c6889d11513a3346987a9490e2b88668d120c4f869a02598338852c64c46b8d32ae3d4ad0851ea2b4c7) (br 166 (k 6 20 0x6b8b31ca1ae8092112230435c5989119630cb292b262204789752aa254808c11eaa48d10698cd14624e4ac6892111e4396e2121944a982448699312124fc97907186304e9) (k 8 18 0x1ae2dc6399a2449886698127a53c688f11224c5991251523c47a8d126253d492020d235c5b8c70ee3d509163226424989d22120932961fd592266048494519a18e28a6994219a5198228a30232ca30fe6187a8d70a11822a4c71d256854966af832d072123342847a90919a32c518a914e7b8928f523c19c448f11522b4c7109266404d71070cd1426384cd1524aa48668c318e3d5091d2b8841c658539ee3c4b793718e1864786088f35d5f0a711e11ee185490a1a27a89b8d71ee658b31bc28c4b84b88f196598ad14e31c5760c630e91ae31c30c658a11d235c808d12b41a48a9651e22146690714e344a90a912b242514869373dc809660c721a958748a9394839011ae24248c6b91e26e1d2424549ca146418ad20235d4f2dc87)))
(br 151 (k 8 18 0x10320e42411349cb79232425b82d15e2cc484d30c63442b4778698cd484689269987494d2762cc9989099a2dca71210af1bd52498a1a48c254be89d92329aa2a1221209142493959304548d12cc49c424689ea2bc1a28684d8f51a22a4578369d96e106669ee1e2514b88a904230c4e89b94527e4cc619ae2b44b89f0a10d74cc548972dc318d114b4ac30c4e8772ee4dc5b8a71a23dc31a468084f8d7122214788e91251e24dc9095226e48c789212126687a8f113635c3c4cd12a24244ca92dc3d46691326e4849290d2cc274869a2206484839252b4cf) (br 145 (br 120 (k 6 12 0x4393f2e25344e8cf26630428c6095914e5c46789d13f19e5ccac8ef0c149ca9454164aca1a27610e3f89d29a8984c4688cd33d01) (br 45 (k 7 13 0x18e44c579331863448489992113d2667494e16e2bc2bcb28a109e184449820ce6689d9271ea839ee2e21fc4e8891de0c62dcb88ef305150b71a23944e8a915a53ca38cb1864fd010cd22655c8390304293328e548cd42443422d3f1ee40d010c714e2dc42859a267487a8b7344cf) (k 8 21 0x24e41c18e4fccf13a8983299a0650d25484a8679892625795128e1dcc719a30d090a9052154988912b622c7b95311e40c674b28710d2214818913346590d13a30d0110905b93a2a4cf266404598cb186748404599ee3bc6789d0a3224d106328e20c5b8ef13e089256394af3dc8184d8c31224e98215244c5793316e424274b88cd0c61d233498a7a4cca71de2ca5146749894d2aa4e4b298e2147a85799a2de2ae638b710a4e49094524e3447aa0e7b8ac8890fa2446682bd71186226569470c6244c1454284a98548f728e5b8d12062b4658c3404226b895720e56c818668af0af112548b30b315219c914244fc5782a4af334818819312b5011132ca4c42dc9d89f274598a9196748d133dc3))) (br 128 (k 6 17 0x27e7898b2fa2b4a98b33925646693713f2aa4dc4e95d524524669592724345ba6630c4fc4fcac8cd4cca7a264244dd2b) (br 138 (k 8 21 0x2c633c5c4ac95a26e49c7b8812446689b8630ad4845bca98a9a7a31c328ad2422249394513d24e2249093715a41c630a218e274b997d27e2b49b82928a0960b4890f726e3e87305d0d2194af6a4a91221ae2448695520e2fe5bc5bcd74dc41d5308f26e244839531522bc4ccd74f4554ad8af12224d8b13f2de1dc9e93320eb8a922fa514515332a6494908549492fa49c929212aa54c489453dc2bc518f724254ca2926ac98224e274868951064fcc68c71ae3041129f96726e49cb2898b1254858d210baa7a57cb298d49c5953f1335c5490af19e59c5b92118e49d593c42b539) (k 7 20 0x1225249e9752062b4c6971272434304849ca3bc274aa965102244254aa98f15e224a894f1ca608d12423349e8e94ac5493113919e594ac90327a2a44349b87ba7a51461a0e3a5250f52065546b8afa0e39218633483a062546b94e3bc9989b8b715e5bca28d12427ba4e18d13a20ccb98e2ccaf8d72ee59c8194f2a259455c9ba7a0cd19e778c116e2b23345b9391de33cd74cd13)))))))
(br 103
(br 133
(k 8 19 0x3dc7a94f0a915a364808a71969f8568591223644e889152688569752b22a46687ba623c49e98e43413a244ac88095a26e23c4f86710e4ec7b8972a53f1b21b23dc5496727e2a22a4baaa62044e8f53444dc5d86c9371ee555592d62045b85da465947a93d31c4c4999551ee2544ea1a898568c32ea3dc6989d1d23649e8569491b21524589d2ea18e2b53f4dd170d127627c748cb15213a204618911a22a46686390a434a49130e918665aaa13a1544a8e905692a9d8cb1522aa5e463a262aa2a5095d52113b13a31c1ac4a9792b2788cd0c719a26c1969d92326645cad1866ca2a19a262334549d22b525)
(br 139
(br 104 (k 6 11 0x13a1060094b0ea5d8908ba9225682b4ba952598b71011062b49c8911762745993616528a5249d1212722ecba891236568909591e2524b330c524ac8c98752925649ba7a28e58cb71b22ccf5) (br 108 (k 7 18 0x10115e2445d85785f0d21f4488a711632c408cd18e5489f13a14544c7a95a15e31c1933125f4baa26a28ba915244ad1ea15e6689d4dc19a31c45885196244618e953c4e8ad28a13a2b4489450af3353746c51453d391023d45e44a94526e5d47aab22752f) (br 128 (k 7 12 0x9c92311211212a25e9d89b2264b96e30c46c9186112a2dc4494e12a3a41d4711221e25cd392cc4e4cc9790722aa594124b28852aa389d211b554ca8ac9552724a865065514892bc63c5b89316f2c65f4bb12e4fca38599831ae4f44994546c3dc2cc4999a1965ec19c659763dd131e29185988116e44d2f2a42545149791b2ca578e913630c0c4811152724883388d945122454af2a4ad) (k 8 17 0x4e4254568d22aaac82492213e4f4568914ec32c9e9032764945b8c726e8984894f11e254298410ca1844493d33458cca94d2ba2b648d2506714e2bc2a94512a9c86389751c6b89c9252ca15e31c6195926ca38e228e35c810bb2442ec389652cc53c5d9450490e624c950952b24bcd72a4244549390bb1864e49b95b22a2a44f0a91762dca7a5e4e9e212e2bcb28492b25d4ca84185b8cb44c20c4f95e4e87d1810fa3c49089c8950faa789292144ca90c327a11e3c4c68a912a595390890a2184388429665d475334e9))))
(br 145 (br 120 (k 7 16 0x1310d921c9f9211663a48a90d06c92223c4587510622431caf18924a4c51b1663a440c578891b28093933426c47965186274598c716e688b388716e21a086908330de16ccb16627c4289e92f262808598870b618c218730ce32c3592231ca9) (br 45 (k 8 14 0x32cae9550af18e4ed1319a22429c15e2ecc72b4204cd0ab93b15e164568ca2264fc9090a5487a8670812b4458a92450914f0cd2d63391b1ee41c5484f90918622c0ccc72363dd3f0f513a4bc618c70a9335030cd2622a44989113e779b208326c439131652e2364ad1130b219c4f8872a42dc2cc8990619c5499a748ae8852364fc59886aaa14744c3593d4548185788727a40c3645491b206b295a1ee2ec4d8af3350109b19620644c9d10718e28aa893f1033648d95a090a06405392cc448b711327e46c459552a4d1) (br 225 (k 8 16 0xa98aa95a2448d8c49912064353b14f1ee4ec9f8c716629e19c9f996898cd0af15a24c358cd1b513b0ce21c4f8bb514aa85d8b313f352b28ad214a908113a27c54922848458cd2724246187a8cd06730c4ea0612a2145d8308b195123641cbb212568a931c334459de6c8458a72a632c9f89f1664c4654aa9650891023b8851b2568898930fa32ca90852ca3643399a748a793d25e3dc26e5794710e19c5b8bb1ee54d130af21a5753113f0ca54d090429652722445493d15e40cb316e6685791b276424a98bb0c315e8195a8088989513620644ca28891364c49d1072724cc8193f09b31c8d95a18e4c47a8671165b84fc398c713f40c80a72598c588528a244459552a4d1) (k 8 15 0x10e13e9f8910f540c778779031161cc5d8c72a44085393a3342745d8d90af13a2ec9f116244274b312f0ad194a90a909e1ad0d424334578669030cb2b53f0cd21222a489662264250d40432c8a8b315a27c4353b1150f74ecaa8cb44c6683a98f1762747a90d0ca5d454a129083b9651212146c93315222c26c5b93a166214808a9334e913928a44cb28f518e25427c4c497955122164b295a2044a9b2274274478b718e4ec8909126641cb29552a4d1)))) (k 8 18 0xd91de3345e49f95220240c9c9662dc4c49c9333442bc598812ce4249f884881166be8b72740598cab29954245ac4994727e5c49d1a2868868af1a69b87b84f14e25c9f8af16627e24417c488652cc5d9521523c47493a13a2cc549a211220264ca91d227e8495a152274a88d112a21a344c30f70a91762440099a274524e912a344b31032a25690220622640ca88cd2ec2a49f95aa385690d10d292548b31733462cc5554915a808a79e2344b746c8383a468b2a4ec3c49daea4245c49c9553d5210448f52062ec988ba94b27e484a919a7891315a3a525))))
(br 97
(br 145 (br 119 (k 4 7 0x8b93f08112245d3d21a2f23c42c9392e28a8d1) (br 139 (k 7 14 0x12519a3c43c51514e2c62bc78a021023449e8952022c84f84e9e229c3f93f1ca1a23942c8691422444ea0245490a7227a1dc338a288118e17c4394244c6693f11312a18e2548994212a668f12bc3049d09f102274ac8cd27e539b22724946692112a404214d91ca304e9) (br 157 (k 5 8 0x4549292121a44c2743c4d915520284921121455271510a7256579030ca53c5647494f4f507) (br 184 (k 7 14 0x1391423c4808729b24f43043a9391425e4b71d214e4e4514899394542850b13113e22a6b4cfade59ca193d1e222a40d3911310e848438f10cd12a164a73a54731c3a43649c8f521a1b23d49cb86494a2942145364928a793d1d4c110d34507) (k 8 19 0x21253c42c6c89d4fc5787f1d2638a70f11424f46c8a721a3452f12f13d1b25790b10349d0709b15a31c578951ca484244668ad27e85878a2a404538689510aa1244a8b2434434638639464844a85990112a2d8c10c114248a1227a12a48485942164388ad182404729d21d23344e89b05f05e144608f1136518178a319a14c7a95325e4ac7295e13e839b21761b4728950fe4fc394af14e41c15a404d10f11224349091516629c3f9011643c4d95642bc6389d0a720e6c8ad0e521a48a12242394639d243b2a1b229c9590d12121a334788c11a25e4b72063a41b23c4e915e2c22bc72a124e52704f92f424789791452125d4d90952a61a44892b1ea9e90b0d910274a0e1b25e4869394fd4d))))) (br 139 (br 108 (k 7 15 0x670fa5147a8a28f52144889309ca563c4808a486d1e2214913344e42586b27423649c9c91e2726388d88f0c23d49589787724e5849e92b28e3d4a129c4b834c52d2b1ea58ca39272849f2ec12246cbe9650fa1d4a294225c4e98212a5947291523630444c7489519a4989e96318263472891564af) (k 8 20 0x1a927a21a176929bd2ea554454408a10fa24449a4251cc08b292f21a184499212aa2e89287d14215e28515334c110b0ba51c8a887242244669e210a2547a89ea42688b28d10cd1a2aaa0209a1844a87509b18e5849293b4544e8c78bb09a5f48589d142908669212ea3d45390b22a7885949da2a2bc4e8b989d2ceaaa022488a89120251c9e88714f2c66a4809422c83a86d1ca51c89897885a4a5553d22a10242c638638ad16f2ec3888155472a420e656c5684d2a6434b293d28e688f114e1ca4bd0111506a2b4638e52162ca389611e229c34c578f14045549282c65bcaaaa631d2124a8a9472ca1652ec7890115e668a75244907a8811a2644aa96528e4f4ad24a2545956413a978932561a234c50aca29aaa82c9ca20e4fc5d8d151c90880a2a9c849c4f8ad2b23353d1ca2542845696110a334698f142c46ca9840b2a3c4b28408f10c2568a1404e9)) (k 8 17 0x5b82743a8d31ac2e82e9766084952f0da174909012844a823c95122284d115d24a166394868ba9251ca908c70ba19628495304285011e2248869211225d45990118e22a4346395b27e4bc8094235c4a8b228a2dc988c72c22624fc8392f242434d10c7176244f119a29c8089785d0d62545d95f1462cc484d096527a689015242aa25e9e931122688d728a4344a9011655913f1a644c2cc4f88513d25433a4e484554a29651265246685994244c6ba022be58c9f89f92f44c4ac2984d0e220c4ad750ca2045989549c5d49789d484c10e52ea2cca291324248a122e644c4a9551ca45468851ca32b20ce454bb4c43343f87713619a9f8c1a629584d89f0d34bc358872263944e9ae27e839b20ad14228c668f10971e29796e29e3c49e95941ce9)))
(br 133 (br 116 (k 6 17 0xb09532f64cc9896328e53c4392524244c29c898ad1428b89093a41c274a98e511334c669ee10e0ce3dc9087f334cb) (k 8 16 0x2a224e31ca99e22b45151524a1e22b450a4235c868a68751ae0da31ca68d7284c109d10d1ca49c9888b9312ec23c7b9311e24ecd118e4d87288909f4bc6048aa7a1124a90135c22e6892b24a7aa9213e0e4479a12624f40843a9550cd484890b243434c2c8868e5124165514043d4ba8592ca0e46686690278835c728970bb1ca35c69a923346907d12e3341d8510ae1d423c9d8d70ea448f124cc15645948a84d0d20c4989631161ca3dc868f118e438c10831ee12c978c1202668bc94911311612a22c9319a8b93b12f1af226274c9a4e4ec43a026b95214612a26c7a8e50d60fe3dcb30b65145194210a1d46387f10e51ca79132420d644c9095a6989589f11634c5688910e44cd712118e1dc808b33342242288992735c428cd2a44ecab89316618eb28ca840926284950c72564ed4530509)) (br 116 (k 7 15 0x3a9572aa4844f86092b26c578ba98124a9382746992749449c66a7a26ca702d87b1b4599491963344b8af10624626ca78b310629e898898b310610644d3b292608a90cb3345e4b293d29e4acaf31c1ca638d306524a5bc408658d3604728820af31c9c8aa4e84e9232564f4554cb1a63042bcae8971522aa6045794f4f5952b2335533dc5ccb295f15e15e5546696532c1044a8a68e5256ae95734d01) (br 104 (k 7 12 0x14727232cb28d32ea4f4484a29390fa58d270caa420e49c89b33458c729ea29654c639570a946c214548939592762a48f2369094505918e26c7344191e9c889a1a7b87889c893082524598a2952668328a91ee43440a2626d01) (br 96 (k 8 16 0x27c508a393d6b44a84a98f25e604b2a1a12556d210970ee27a27caf142c484a95519125e6b472a4a4855907d24a24a9096509551c1a4c09552ca1744aa7a548ba9212aa4944944955312a124aa9631a66684a96349d491a92b26b4b886b95209b48c2d89328a12626c24cd70922a82989b1f49508f24e4ec27c55c939764ec499369083b84488f0ee25493246246778d71a62cc3bca93351504189f28a58c9088a98e23caf0af08a484ba91528a23c931420690de27c4b97612c54c454938024187b06d24c1b4a2942bc86389f106514ae89313b28e58c26c418c7126515791a55907b1d644c1f55916624c46c3f8930932846919a548aa97325658c2a44995325625e5c445563256a795e12b54cb18d31666684d88116693a927b81dc50b120ca22c13d4522a5489d8d75249d) (k 8 17 0xd252449830a361dc478c49150af1764f8cb2924e8ad15513654c8a8892be1a45249d15a4084a98f2f221ca99732c615e274b993b44c4989187d179514cb0a2849a6e3289b91e22a2ca2ccaaa9257c81334a908989d087224bc93d236699230cb1a6418b1945226af81f43a885595492841d44544789d15a2a8a59ea0aa26ca58cb1a61d58927a33649cbf93b13e26d4909da2a3953912317622a9388309d10a8983f89d2bc22c4e89f2362b41048d8492aa56c7592707d2242989d2bc21492a26658cd2a521063a4a12e255471ae15d514a69992925950111515e34c308a71ae12a484a2af24e48095a13e404898eb07735c7a93a28a0ee5d869869a5e44c9093a2b4810c09454942748d92751c2c6a28932368089d9251265d4ac85310e8a8568671122ecc72a4f1)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 160), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 160), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2).2 (Nat.shiftLeft 1 70)) :=
(br 115
(br 132
(br 144 (k 8 17 0x488891072e250cb98a1a5a998f715f2664dc26e5d897146334619ae16e55d630872a23348911b2861646b8a1aba624c14f48689e89b0ea254488288a32245383e8631d21d4b707326625448966176618b886f11e5cc2749b93f12e8d99d1b52e25cc5303993a8385389311e4fc4f893abe274890b88ee0731d44e89f12a4494f3dc5dc9391b1076c441c2a89a30c348b594f2666c4a1b1a12a59c838bdb1acca7a6084d8c72a202aca93d18615f26e224419464f4c119e214cd0691662dc228e90cb16e0823a45d4f4a95541431065255d02893a5c555304508419a11423dcc08a71272e658ca990728630cd712713a41ca19815549da7a09724c32cb31b62853319a33cf514329e0ea2dc63a164cc0c43989f05a13a0b4c727621c6d8cb4f441d7d21a244e5) (br 141 (k 7 14 0x14e3646086c93d31c8686786c8c13bc868a909316e33ca995d4f55513d0a714221c498cf18e77891889434668a38cf1de4fc8512f12631c608cab28778d92665c44dc998d92ca574e913f26297898a96a284bc568952964f4b70348874f4cb13d31c618638bb364e5) (br 134 (k 6 12 0x3a98308a4bc6d9452ca20e59c1e85190132c6d9422a4284cd04493a1ac6699e0ee2cc5b8658c3122a288910a33cb286598b0da20c32c9da8a1745b9952a52d) (br 147 (k 8 16 0x27c07a568554046083a9b215a1f4a18a9216405550ca20233454aca3d42ecb297328652c4385d9232de51ca5895216568a925e728989612fe5bcaa8f736c21c40491aaa60c859651ea16e30c5684f97f11e30c568d61743648717d11e979ca0833161cc518c318e25e31abe1ee439b6bd89d8a9202284438639011ae51c6095a27632c808c72cc61a7e1425bc978870c14fc6b8c309f13a4f43f98e3342ec4f8a910e3289b8b318e19a5bd73152aa858caa8a388331c9f982334f55246dc4194913e4dc998d927621cef) (k 8 16 0xaa96f2f6514998ae96117623c2a4cf3dc20c998a715228c4dcac92f24c3a4498c989d21ccb0e92ba5646c92f10e2b4cf4fc618cd15d16e3dc3f96d13e21c1fc8f27e0ea5dca993f0bb16e53c4399a30659c3485d9d2564ad09f0733dcc1152aa8650a12a221c518893263049f8cd2ba11e224518c118621c668cab28b28bb0bb1427b9831555654531c29c5089d0fe22c53c114a910e6384ec9887d28e1a4489ee2ca8598228e6185490b1ea2849999a6d85189f95942c9d93312a2ce5645496f2ec5b85d89d2de1d428c43942638858a936c978bf93f0ea1449d986364e5)))))
(br 116
(k 8 21 0xa191b1ee4048584f9213146c8a290112a3bc9789f1452848196607f1ee2ec46c59a5e629452a42ec8d9451b65684f92d2c23dc9192f28a4ac4043d93a36452cb32062b45c4598c50d22544f4aa95a40cc70c72dc5185689528a46c9289e9211b64bc8594506f25e36c4f96646cc512107f42c40c1686927cbb16e9388593d2e26548094510327a0d4308652a45b9254c49b0a2a364fc8392105b2aa19cb18779764841545d8ef0064941a48da42514a711712a484b30a72dcc10b49170920b56528a404ad0838b720229c779766298628e514ca8c50d928c494a294211224c9889528a5686789314632c608ad28a5485b8a929e4fc4acaa93f1424952142c6442e88910e57c4bc4987f2c60fc3188729e919211b22a499a0618a2849092545ccd)
(br 108 (br 102 (k 6 13 0x5f42890b24a25431885951174798c310a122284b68f326c4544396318e142254254012da31cb198642ca30c714633ca9) (k 8 18 0x14e52c358971ee1666386389d24a29ccf16124a514ea89691512ad096d06e05e454c517d24a1ac629762a41ac7b936115106554b18852a47284b49e9631632aa404f725e5998a46c58c9686727a2cc4d91b1032fa4f4a92ec4e90e9383d87314263c818be86b0f30de48c8527e4e89706f12e2444a89b16312a4bca10ce16cbb02c96d2924a84f0d64bc4bc9f90312e4e85b3044949d8a711e4bc9391b1422544389e93a2a253cb091540421cb18b1982274c711b25a404e528c20258c9f90317c478cf00113a45c67a4614252c92a2a5998610e46c9789b13f22e1fc1f87b13d25e8d89729c42c8a846c97952438cf2ec4fc8d8952564bc4b8c79631362843397623649c4e94f1ca4bca330c4dc4f5172961943592525e4ac8d83b94526e4f49d8799592be4ed2724a2926843f92630c4ec4edc526658d0725e46ca30b194e224bb304d7)) (br 128 (k 8 20 0x25629c9d8d726e31c93863a1632c5b861a1a45443419c4b93f1ee1746390b21a4a893a2a22e7294225a42c6b92f1862ec939153144ac4a93b24e25e5149386f276be893931454ad05392e1ccb790b0a70fa50c488530f67b85994b25e1cc4b99e40c518ad0bb21648c868a592321a3dccf1ca24636c6590d2453115525a514218a313e29e5a49f87f22a0a62ccf7314978cb49c5b89e8db25e4c4998a319649c4349396e6b8998cc9652c64fc328c548c5192f25627e48c5d91512635d0d1967595212a42c9690d0c727e11467891091574508c513a4f51512709230c9888593322a31c9895321a0f57355435c7590d12718e26c328eb35a4bc9590b6f4248590d721a16424adab2a9225e2dc6d8c71960d2508369493320ca36c9d9232668a9552a4569122ba5149b96310a59c9d93f06b1261fc489635f449ce28c742c8a8eb11259430c5b8a70b31d630c5b8a75cca78758e51155a46931559) (br 96 (br 84 (k 8 18 0x2b62b256d9333a55c9b94916115a9383e8890ca07d1942884d05acc9372922b42ed2728c8b91b05da2e40c839152a622e29c9b8892a6306604e28e522a32832115174d69491ca3496d2369e88593d0d23221c51548427a36c5d29227a8592f25646c72a621ee36c3dc3f87723c25c5d15a1f43dc4527a22427a2b51538a51435cce9311ee20cb893d10b22ab29452dc6513b1964ac7991b314cd11716e0521c434881a621f4e508a484ca88d92f19a27a9098a514eb) (br 68 (k 8 20 0x2743e86b1b61a42e97d0ca6048d89b92118d16e1144791b6044189d05a1a4aea921b628c938652fa17490ab213a26e4845d89d2566a4be989154ca93d19522e27c0c8eaaa84e8bb12e6289e95313d654ac8752364a8ac86522e2164dcb195726640c83a7a4ac8d96959426e4f427a15d3713b26e60c4dd3d0ba3cd49624be9590a49531d41fca589d0e6afa0e9085b97d2a616e6250715a958554938730fa518b194742c958ad31c2b4a98c745cf507513e4ec5a43e95b2b227456a2e14e27628c31ab2b284f9172667a88d98a758858f525646c6846b8eb1e646c4dc625210fe0373bd1b2dc16e2a89312a20cdb0832428594645c35c478db2b4cd) (br 164 (k 8 17 0x11723620e4f43aa4a2b24948daca2b28a88d93724a9886c43295922e494c0a7a25498921093166604ac87f17629c4f51b13b54c4ea2a618928958c312a4c42986529ebe84f8a71ae30caa91b09a41c5d24456ca392d20e4f428c5989d37a5645648b9254f5650bb166629d611e5bc0524e89327c4b4ae96d08a5f49507717463819c639591228a90712627a618f328c5c4b19471ae4ac798b290b41cb73d42cc7989d9370754f42542aaba5951520e13a1ec4188f35c594eb19a1661ea244598ef174b28cd12f1de4ac9097623645466a8e6185992536c5b4174929661344953101b88b2dcd72ca27a5942e8553ac9f12423c2365851507793b1d65bc4b8c32362ea7a5f46294e3025744792533a35c22a2e8bb4f44f49592507e45c7b8db3149f0d685a454af84515b2163151727469) (k 7 13 0xf708a3352527a39449c8592519a628998628bb41c538998bb1de53c8aa0642c2b420e9b94e1ae2dc7598a2aa394f74ec30c3f8a713e32c2aa4f5254dc40c6298e24a42c2ea8aaf849c90a2a79812a498db1865986b93d29c36cad45c27c568a735a0c65f49d9951e6ae9211251ae4547a8368cd1eaca8b70971e642c4991714e2ea7a05929c3e8eb19a1c4c51a559)))) (k 8 18 0x30c5d89506b8c32fa49486b2a3351513d18e4ece509b0fe28c4e9271ae29c5d8690fa3d4668639810c74f4868758bb4946d8cb06d13a35c5d82d31466ad2448b311b0da1f44497d13a2ec3a81698a3349989506727a22c5fc629ee4fc3aa2aa489999727a3dc8590d25a2d226c4b49e86713635c4112d2daac8958c713620ccd1147346692b13b5b4d493d1741043ac8b91b12249cf720e26e6453315d2e21ae335894f5951330fa3dc8585d21a245b516326e26c8388921a624de99127a5244fc109711ab2dcbe8c71e66689117d11229e35c7b95d5255945446c9e8538b705216e4e87127e0e4b68cb18a2446a5592145649f89d45426e6288a89d136638b749c564a491516e5f4cd554a9))))))
(br 121
(br 108 (k 8 21 0x548c10c11422e8be8c132c5d8a72363146988f09726e22e55cc512516622c979510b32ae46d132ec538d33bc52c9f91525e4cc85913115304519ae0ae3045385d0ee25c688cb0d62a458cbb17d1ca4942786b196858608bb2c21dc2786b4542cca31451ca344808689664f4418a119629c7789d21c4ec859362924fc21c9f8973444f48593f32c998a31a67a84e9012664ac4392f1152c65449989b202538539450f549c8b93b25e4dc9590b304d727c2544fc8a93d2564bcc113a284a38bb11524a4f44f4979824ac3446284b8a10ce4396312b0fe4f4952cc9f12b22a25e174a6897895514b18f516710ea38b08ca967305590ada5e5bc7aafa8b94e28c29c4bc3292b28a3d48a9251963049fa2e6b9861161fc22c9b1a22542149290b1163c49d0899472664dcaa90b2466888713724a48c6896625c4489f2ec22c3393b07f44c4bc9b92d2ec6b95229ccf) (br 84 (br 114 (k 0 0 0x0) (br 96 (k 7 14 0x998998d225c4d8a30c5216554979215244848997632c0d249c4e9310fe4848b8ef454db0a394f2f6574ab93321a5243344ea428a8959372164bc8998a22635c4d86593e2ec53a2e49853c3e8a7a9265c49d3b1128a8a4889194b7) (k 8 22 0x2362dc46ccd25649c658bb1ae1ae2ed170cb1ae58c24d1b25a13623645c2689b5f4ad1172ec6509b17632c6b8898db16e574938d722e236c8b2a17645c5d21453cb989b0fa16e1662ec65b2a1748519aaa89391b2920455249d8b327e2b4cd13b24625ccf1768a84e93f2762466592d0d72663344d91b10e29c978bb24c44c8b92336c598898b98d725a44d1b33cc511524a49c8b9130fe5bc8099913a2564cc9792646c4941bca59334eccf1132cc518ad1b615a29c678db32c1948997622622a52d171156644348b92527455d1b11b19e49c5d90e5b9e219e2ec1145d87d18433c669b522433c5d8690fa4e85d8cf0d256433ca48bb1965648519aaa88993b24e2dc568bb45521))) (br 164 (k 8 17 0x23608e8b90d12a12a598bb0bb1a4448b70c524a4f4cd10d11b21a5393b1171222546da4e27646c3c4b79a1322938598c31223a8a9877a36d692111724e5855d15723657ca793b27e2764fc4d91b22449917635151592764ac98886ab649c8b8b693151c6288691b09091b45dbb455550d725e2a64dd172422a68a9ea6084898d1122e635c2ec890d2aa88a93b24e2ec5b8698bb29e4ac5919a62a0227649c6b8cd0754546a48a8310923350128424e46cb71464c4608598d31464ccf51de33cd1) (br 172 (k 8 16 0x8a9172424cc628d7117262485370f52ba4b5450db16e2cc9091707514e2dc859452aa45cc11172fa574ca94522a4fc5995527a629e21ea48c8995121a6882dc619272ec9d8d31a228d010f527e54ca29552426b4ae89d9612aa3d47290b4f41ae2dcd48b21c4c510d19e4fc388b711527e36cc127a334f116319e5a46d93f16e3342ecad404394554228ad42c998cf2263d433c4593f1a6809a23486d9151de2c2d688990b1ea455210999272541ea5149519e969a243428c1893b09210e568a740489) (k 8 19 0x10d19627c6d89392b27a36cb712b13636cd319a2364b445d4522a568bb05da2a36c56a4239433c4ed152421146182d1765344949793f2562ecc519a7884e89b2c2654668bb0ef29c335450c5394c10971632364bc8b97633444c8d87f19e27cad27a284859a21210ee3bd3b1ad24253cf51472a2584a793d4b420c3485f19634c4d87a87f35c5d93e12e28c8a8cb1171ae28ca71212ec93093a7645c4993d36c2762a90b0ca1d4168690fa15522a26cb714e4b4928cb1764e885945242494cd0752b4f10931761764e8ad25a32d010492163d4608ef19633c4e8c09551365144e976688a114b1764bc9f8db1de21a334334bb25e4fc958cf3c45098a16e46c938ad25a17633c538ad3c49d8cb12d19e1e25d9a24843349092d30445c8d86697632c868a70cb17619e6890d27445c6b89519a608938f119a304ad5145082ec6699949c8da2a0cb19a788cf49426c668bb1de284c55a489)))))
(br 109
(br 139
(br 116 (k 7 13 0x1ca34c4195525e29c95895863a4a18e9e98a166254628a911667869a0237665c789610f151c40c2dc788b348c97a0225a4845b8c12aa25a5544105a56a2624a44cb78f12c25f432cb08f142c2dc314a1a9e4bc77856881ac23bc874f52708098e2843f8c10b3314c3) (br 84 (k 8 16 0xc52862749687f1ca40c454628c71de23d3b15a24c2749d90308f31c23ccb1262dcd71950d20b42e93d44c2dc1fc8192735c958ad3346ec5b8cd28624c50ca7a92226334a293f13a6ed0327612e3144e8a716e3947b9031ae9784ec4d8c50f720631ccca2a66832cc726e27445a269189b94527695a0210a4f48a93f13718e4f4ad8cb216608cf16e14e26ca1893116628ad80c87d22a1956f1155f4899061252b23357d26e5bc8a95a26e2b462922908b69572924ec4489092519eb192d11529631c4489d25a33cb71661264b49289d304f1) (k 8 21 0x669150c71ae454a72ca27e3946190325e5689ea4213625c509a20ee26c808d314e4ac688c719a7889e8651ca2b4c10f11a221c2c8950ce35c808cd0d72743b8f51962025087a8f710e25c4a89b1e233c6994e182334ad0cd1a213a608771962063c49792124a49c608d719a5686589b29c50ad2448b30d70d71e23346890118a61860852c6192e24e4593635c7a9062da274b194f34c454454378cf274454309252ca4ac9e90b30433cf111512e5944e8c340433c4f44a9252ca6093718a404592cc6a4b196d1864acb284d8b721a224678d31667892129c106174169252fa908951a250a9218a1e219d4720239425c96877092394808f10c1202689362763949199912222c978698ef304938939a222a7895a1a2404b18ad08315a2496618648c7888929d59)))
(br 133 (br 103 (k 6 12 0x145106554788e916e31c16c89885123404214d692235ca91011662a4cd13f1a6334a48d709119a908998d33a4c51a225a4cc6b8f512234c988699d2344ad) (br 166 (k 6 13 0xb460891202202aa9651ea1423044908313e25e34c999233945989fa022447b8488d73050910128a274908f1145202594978d70fe274a11231961944a9012564847894e3046291216614251449c98a6e4bcb720e304e9) (br 175 (k 8 20 0xe9186142848a90598a15b4ce98a14e49c658cd1e2344598ad3d44c47a87aaba8a82c8a11d29289e85911244c988e91011d2424e50d118244c66a2a15a7a86385321249c398cd10622c428638cd2023a43488f2b4334a31ea29c5989387f19a22c499491463d4838f71a629c628d116643b8a2289e90928a454788509451a63d4a712a404334c31d224427c809451d22023a4a71a630cc51a222a394524a32da608548a72023a4b317430c598ad13a1ae498478ad1265b43e8cd16628c3f0893443d4688cd1824cc979e240428c618c10d32de334548c14ac89a123a565) (k 8 16 0x28c418b30538c722a244728f549c83859ade3f8699331211a23d4f712326e8391e242246838ad1271422b4d753c17c3f96f16631c5385991e11e4dca78c516611e4dc8394f18a2cd8f0fc5d0a3296394909492f64dc6b8cb0c314634c6395526e2843c4539371ee41c6baca18e30cf51961662444f8a71ee32c3dcd71271ae838fe1ee4949b9231a64c45191ebf89b88b2aa34c808699211962a4629ee30c5689f0e9186314548d141c52c959aea790e14e3c4508908f1182348b315a20e31c3e8cb25a31e4bd1314533435c7294f25e80866913484789521ae2cc6092f0cb182a297d122154728f512a848e90a918a27e13e4b4929152a45698e14f22a909252026b8618d1292838e921c6246592d2426e4488f10d71ea2a549262404688548651ea17466895182848839312124fce914571)))) (br 145 (k 8 23 0xc71961fc4e9210f5284538ad09b25627c5694d13a608c515726e33c96833c96863196639371e25149292f1de3053f11649c4fccc93b2aa39432cf1182818ad90348433c7b9252aa4f4c89211822245849394521481999454494a290324221c48a0e548569152aa664488e52ca1646288a95222a2b4808cd3c4224d107b9072ba53c7793f24244c568e54ec81982ac8438cf2ae484b79450c530c4dca392f1164fc32c9d182819332022ae22c6094f2424b41fca298d09a214404ad28e284658c31de2cc788c14fc93a267484489d24e0952843294e2a449cad95129e41ccb0f70e9184c08c732632c5b8850b319631c4889f12d16632952678548508a94046799a18e5c46693f25e41ca693b30c584a286111e2dc54848aae136244aba6651c968cb30509) (br 151 (k 8 19 0x35cb71a2334599492aa2b493884a7a40c838779071662dc938d31d229c5092131435ca48912b231250c9393d2e63450714e242849ee14635c7b92b40449ca29370c50d2284619311e23450d26621a4acc59454241cc628930fe89903202af86293d20215206cab8512dc6992514e3dcb792b20641c544628f14840fc60896a92344389211660ba182a28652ca395094357110d18a4047a878921103226608c5224404598c327a14505a29cd71ee4e86b8931ee4f4c119a8488993320274a9a22620c809211ae10a52c668a92aa4948090d1a2598969072424343dd01314574668a9206484839252b4cf) (br 132 (k 6 11 0x2cc6084e96314e2cd2b19a30c678a7a260c3284b88cd1223952115f2de2cc57c3056f1bc0be4a94e3bc2a42f8cd182998608953dd27) (k 8 23 0x1ea3c4548d319a33c6095126618a31c418f713e5641f49e8425c4488ad0cf1664fc24c4e8b32a4564ad3c42aa1142e89f26c3293d15a4849384f93d24e2b4890f12aa4c4a292518e2dc4fc929ee48458d27564244274638f12a662c488b35cc1746058d2e29ea926085541f47ba4e4dcb713a33c488b31862b4d14547292d25626e55c668c312513a638b30d72dc34c6389f29e9e8ef0d70b71de90937314584a2832c908b718a6bab29989b8d133c2ca4b4cf2061822dd333a5130b316e3dc4e8d726630c2dc4c4cf20630c5993744c95a0227a62ca99450f716e6289f97f26c618b289d26e2be60cc5a7a514968c549ca88ab96328a524564a287749d150c118650c969a22842b45b8c1186554ac861abe4dce941c28428d2b24a29c8086b907186314538b3142594aa8b192114240c78a4aa484a8c55650d))))))
(br 103
(br 139 (br 116 (k 7 12 0x16634c4e9010c72a4254aa95a25a52cb18d309b18a598d913e0e616e494638fa548968952aa56a262c622c699650ce0ea24c3649092a53c9e96611626c9193b27a25e46c5989d93d31465242548aa93f07727634c4985487f34231d3d27eb295a494cd0cd0e61fc638ae8d32e2126214cd12a484aa95a364c3) (k 8 15 0xb71662a42a53b27e2b451451444b4230c5b8d746c2a42c89f91324c5649f88d9431264fcd752419a568c54ed3713f22a554554892ca6646285904996d2765546299a27e4ec658bb18e58d132a52306b1ae19c3d84112a2dc5984d8bb1862445999a16e35c5d88a93b1ea2cc952742dce492d2b24bca93c444c7b89f171196a58f11234f492831cf52ca5143792512e20ca70bb11e18e2cc731222264bcd72a41ec3e87b8750ce27a46ca28474049508f0ce4943288098e5488912e669b22c64b44895913a0ea26cb2a2626e46c25c9691b0ea2ec9b2dc082554b19132d2564f71365989693d0595644e8912b4d116d0753d4168910b71765348a8d222a2ae4ec695a43d48914911226cc50d7176244348b33341ae554adada1cc6688522a0278b727458cc535c494c58c51ae8984895533595065a4a1948a93b19a3dd7d2a521)) (br 133 (k 8 20 0xaca2a18a554d689d9133424f48a8d2228b19332aa32ca4856a76be8488ad24a554cd13125e4b45956911210a25c5b889166628999551664c4a9069334f115727619627c48d3d314a288992f2a6929650c312aa49d216e32c8993b13e30c5d94910a31c4ec4488518e568cd059a7e604a792314e44c9e952196574618b717631c224a91572a222c998f717631ca6a46a289f8618c7274a48cd59452c9182b15a21c4f88918e2dc669ea8484bcd08b729255d2d0bb21a1d4618cd2aa2544fc6688b3152340448c48c4f9252147887b93325e494cd12522a194334c71ae548898cd25a4bc4b89f2ecd90c32464bcac92d226274b285544113a5988916e2b4d1) (br 145 (k 8 16 0x15a3d4514b288b16e2b45384898a3492119a13a3d48089f14e2b4554b28d11163d4538c5242ac9122424c45946386511e514214953346289d0a796318a2b477a5a2aa908569934fd131134044f46292128a54d073a424c5987318621a5d8b785914e1cc9d8ea176b285d9535147a8d690a08a1d48d9933022145d89d9452b24043292d31cad12117631ccd42444c19c8a99a126184808aa8910ca19c851d24a89f08312227c789032745449788713e22c8d86b28a2cc3387489b10a2444499a32cbb06f28e27c418e918e539b21015c4a28b79632da4ecaa8d926628a494e92421d2244c53344053113728e5942749688f2862024fcb331c1a4ac9950ce24c5b8a3882166628913dc658749452422423ddb7115202485ad2ca22a56c9795528ad0976898a98d5a26574c192f12109e21c748a72b60d221c7b89f5f4435452026b4d08439132b24fd652144345985984151465424a9) (k 8 23 0x4c435c988911b23c57b1474fc96835c9d28e3344045d8ca30c3a85481525989516e4fd734c4448c3555490ad0ad13d28e6c8f1334684aa8851e25a4a4a62818569a229e35c2cd3d28a4b4ae98a1761fc4a8911a651ca89311b225c628cd0b32fa51c6b8974fc4b44b93140c2446c8b315a6889f97d16e4e83145d8d91667792d0b30b33642a54713a25d0316e122274598ad3451b11b4dd1320e10a624b4854a9e4c49688993f16610a2cc5a459a8a4fcca9552a46182688527e276968f706514e348b70b2564c540422618c998b32fa4ec5b94f0ca10e1945993b16e53caca8a654a9186335091a28689d8c309133453c9693b31455455ca7a364b4839032a441ce921212227cb88f118640cf548440cac8cd0832d22625d88916e2a4628cd3c4898d917d3a525))))
(br 97
(br 145
(br 132 (k 7 12 0x25a4f86119a1633a4668aa8e92ae335712b2b785089f1462ca5550b15d1462843994d3265389d4fc27cac821d01216b38428ad2e632c9d9134fc9089d8bb1b272a4e1ca20c438eb2ae2024c51b24e97848497ab62c627c438a32ae46d4712b13a21ca992f36507) (br 108 (k 7 14 0x951963a4508bb17113621c53c6089f49c7893f11b20649c53c6f27e5091707318226c6888710a0ae55c8d95b216404a10752264e9662c646cb790b13e49c8b8d088324e45c950fe5d98e1763045fc9f27e2fa50c4f89ea064fd2714713f45cc729c4fd2f0d114629c4949e8a731c51d0324e24e45c59c93a5a54d4f0418de29d6f16f4bd07) (k 8 18 0x171106604349312ca494554429212b4494519422aa41c8d8a116314270456a2e2144a88751c16c3c4c70e244c8d9532563949084a8e518e25627a908e51d57113d19a30489a9a0da1d451c4924227a5945b99a43976142334958a312141c5393f42c46c8b98d2ae2dc9792d1173941841894d25a4a8a1404484668b31de3944f88514e3c4c511515709629c5987f12632c7a8c892528e0ba9e9132ca8b8418751461ac4994520e3c53b30441cd12164044047298a1663949d8cd15a44c8b90b202314e90eb2ae49c8a90129e3bc344608cd58c2b4788c5202388f524218a334859152024388a8c51ca4053b1a559)))
(br 139 (br 116 (k 7 16 0x6391b05a484b292513e1a440c23d270fe3ac26d6351c584538f142c4949e94d1666c825c5b8d32426690b25442839443a7a484858cd0c7404ad1711b234c3643110a124c086919a0772c65390b4941d4952844841992f13e46c3489508e20c5546685f27e2548092d14e3bc4f9662dcc5) (br 108 (k 8 16 0x438950fe1744bd3f11e3341fc9f88f31c2e2404b190321c40c3987f2c64a89d27c21431c4291b27e4a86712e23c27c6991b4f446cb88d731e3d44b9014bc4f48a88511e4388a89116319c0cc4286512227a339250f63f8c796127a4b98a1ea10a1ca4ac80a5e32c4388210a3d49520e0fe25c348638f632ca38674f49d29c5347a8c72364ec63c2c94d13a24a5f4ac91b0caa48a28ba978ac9150b213e4548da925f49512f28a454164ce92d11b2fa4ad492549296644cc10a992a1f43586725a1225f43a9a222a4f4b092f11e494c10d712e1ae9788514b2164bc4bcd092729e51d2d2c64f88987512a2148a8cd24a12ab191e508478a10f11ae49c2849696d63cbea9a10711e4aac609e27c8729cbb) (br 172 (k 7 15 0x951ea31ca99150ad14e514839151ca928539892b66a485a4227a1961fcbe92a1ea4545398e2aa2ec92aa62162ecc697d12f5943d49297d2ca638a78f533a494be94725aa9892a496105d1ca2165142e92d5948a92119a3488386921a5943d8b19552cc5b8bb19a4b4608ad3c42c26549692f4f427c8590d164d11990ad12229c2c8c558c16462a5e34d01) (k 8 19 0x29c6989f0fe31c4ec958a292759c8993d25e594a108685528a9791b1964549393a16e2b43296522a6682086519a4549693d09f16e4ec4993d22a4a8b2942689250970b61c48599d21a1a21c4b390b21a7299528a1844e91324a15a6698212a27a8a8a692532a60a4222a404688cd3c41749085512a2ec634c493b24e494ae9812ca8a94709516e51c4d8309650ea494819766684293b25a6883349114e788a111b25e2762751514259495a0216e51c3e8bb18a4542e8cd06d0fa274be8552aa4949091514b0761345848595725e7a9552424545d08f334c112a22a334b2a0222a22a5543d4952dcd10c524a484a11a43d4be9550aab523d52109da2a22a7a8ba14e42c244c08f5454950bb2ca1d47a925165454a381d5212566285d182788aa92b22a5949ea0205a494be915202594a116549)))) (br 107 (k 7 15 0x1251762dc4e86394b0924bc868349152da175210f518e2ec95524568928ad1452c2728638694855912b0ca3d49794522648427c60922848c507a89d31c5249287d12a6a46296d2129094218a25e49d134042564bca113a27cd9) (br 99 (k 7 18 0x2dc8a8a319a33a2149286928a2548a9421a21452be21cd96445d89b1661fc5b8a71424e87895a1a24ac598a28e516e3498222629c908a10b3ad64852b09d2ce485551ca13a4b4ad10914e4c48a9211271b24c48aabeaca7e0b71462842548f5fc2753f15a2f64f48a94b2264957115919a27a59ca1a562d2564a4a6218229cac8ad26292abea3834834a56284688959e222a3444a9451e2b4849c909822ec68ab213e23c9f9152b222a5549536507) (k 8 17 0x1a4554ad13616622a4f45998225c748bb14613a304e55844fcc194d2d22cc95a8a2be4f45698311518a9092b3c44848494d1a60b324260901274788989594342cca5868868aae52cbb08f12a6990e2924c489872a124b45247a94516f424d32b22882f92d19764ca5957242296394ab88494221c7890125d3b14b21a564788d114b424a30a12023946092d0e5424748788d11822ca424748c11454d28a10a3041f43b946242c98a70ea2cc13c5192e1ca5152f0b312110a3344e8e50c46f11e9d86897d28a1ca142a6a9e25613c3b8cb0de0f9a711e43a4e5b8d912f27a484608a112a34456c9796522a3d42dc6913f1464344a91527a484c114222a68a921a62445692d29230468ab204f92a95949159454929b2146364698a1182254b29453a507)))))
(br 133
(br 67 (k 8 17 0x3d4849270ce31c3a49892b11241c7a9423445d82ec8906d424a58e92b4548848891462a4cd1312026b8158830da5a4a49091d22247b8d31422a48f18a24234420d171264dc3c44e8e9594a490915726e4c49187f0b349c49c418cd2f654c8985358ccb1462563d48491322a4c49090734c4244541d94223c2144a9a2334629ee2a4404d753c274749271ca484688ad2924c46690911322e2626888f2424347887a93a334d30c5242434689ee2a434c8990135d2f) (br 139 (k 8 15 0x1d24bc6292d24a15255521097a5a58ca3973276608d110113a28a594c112a1826886886d12e22c7b8c115aac8968f1202344274a1126448868b3126284688c72022ed491491063144b8a13a49b12f1a617c458f71963443b86089315a344690971963dc929d21965499a1272746984e9ca2142248a89d2a434c1a445a7649c898458d324c6698227a3344e8a2a6e1265bd2f404d709f28a11224c59a2a39495893a7a54c22c898b331c54c4995935c254d115a2a6454599e2284f5) (br 166 (k 7 16 0x57106314a289da1a3c4aa8d119a2848092116520225443545068a4e3c4908d2b4855527262242284809ae12b25a689311e27aa921425548087b82ec4e95519a93afe6392f2421ea48c24c9b2c21a4809ca848959551ca3140360fc349273045093615d0fe53d2b22649c4bd21334e9) (br 157 (k 8 23 0x3dc4bc658c70da28ca786594f25e29c9d0e518e548a288f29e6085492118e34c458c11a5090a316608324e4dc28c6f5bc9794f4ac72825a959823947893a1162c64ac4a869524728750b2124599593441d49e96518e53c9392d226344a115a7a8b797d21a514a88a322a2543088910a22c4b8a113a3943a85098a16628cc72024d8379152664949b92124e1a23047495918a1a4848a92022b52f18e6683488914219c1e86119a4044283d92b2429384490112119a4047522cd7) (k 8 19 0x9d0d7304494688f125a49c6b8c5196214568418550fa35c508f1202a48b233422c788d315a12e1f4898f1136968d72424043d4a1196448ae8b1a9253c979232a619a16649c5198e4bd2b1ae13a20c2746092f1f44d8d719ab29552421a64bc4e8cb3950909b19a748a594f2023c44bcb68f120e4c4e933228a334594919451d2254c6982395090c112f14622ccd212394a90d72022ba48c8992f2924b44bc6b8cd25ab29011ca848ad2423c4688a109b19a3dc508cb20e748ea1a571)))))
(br 116 (k 7 14 0x13a11648c5998e32c28e24c3a9610ee4e8b292513a508a915a0d620cc58a390154c9b9611f51314910613a13c89897314508508690822762b48089e15a4789f31c584459133bc9b05387d39429d250aa1714ac4f8f115725a5756509b14e7298224a5bc31ccb2ba34c5389d2841f44f8c7182548498a712e1d44d95d09735618424cc114e7283792713613c498974acc50d32b4eb07b92e23c4d8a912a0fe25c58ca9116315010c72b4cd) (br 84 (k 7 14 0x7f13a10a48d132564dc9793b14914e4bc394b1a4e2748d9ae0d244c5ccf70d723654c898c74f4ac84292727aaa89b93b106274639574552108920229ccc91b10a44c4189313a1d6639e20661743e85f1ca2a64849788335ca28554f727a899820fa1dc568979372764ac0a43e8b34544518f26e31c7b9630cb5148a8ca1263bc7b982484cd) (br 172 (k 8 20 0x4544dd2112528a58cae8458932c619cc89234549e89ba8e35cf50f519a1f43f8ee4b4584979371151ae494b294727a4bc9b9ea14e1fc770f54b422a3b89e9373d496892a481e87d1ae3142389712122a35c7aafa5945946b8af88329c3317d1764545d19a18e174be92f1ae4849e8cd5245fcbe96333235c89ac2348e50bb05528a4f8b30f716658ca38fa25422c2787f0ca27cd709710657cf516431c4f89725a1044b495059304668ad3c43c4348458e51a626cad25e35c2c8cc88b12e3dc728cd3150116928a58caa8e51e23343343b8898cd1a44f8393042c8ad0e5332808939ee3d4d1) (br 164 (k 8 17 0x1630ba4bc2789f2e62c622c4a8c71811164fa7622a4bc4849e9153022e82c87d254d70f724a1749093d0921a4b29d62c657492971256534b28c89533324b43dd5d30224e6b896ae29e8ae92525aa389b925137574b2a2a7a89d9271ea1ea4f40793b18a3dc9b1152cccd14b2b64bcb287a9471764bcc108722a52c4d96d0951a4c50c516626ccd3c42244d9470ee4543342c98a13635c629a922a4ea0229a5f4b688aa02508939630fa2764dc3a8cd45454cbe9153d426c9d98d0bb2763d53708a9ea5953d25a6088a981284d1) (k 8 15 0xf7242314668698831dd3b0eb13e25c6689b24c26c4b95519a12a5383f8973dc1349d3d49684855722a09d454568cd4ec274d495524a334f525a7889e8bb18a508cb04988327c5d89b0f70ee1a44988a8830d257d3d254509a21a612e3dd3b12632c50a022564ec9786b8c757c3f84bd1324e4e8b18e51a656847897334494ca8a79250ba4f5154842b48692d1ca4548d8509150cd1ac3f87e164d10a711534c4d8d119a788728728b2344b094519a6085686593a20c1543492121a494539150eb1ae4e9e24b43ac9e8cd05d5944dc66a8a19a26c9530426c6684d8cd0fc3f87b93d304d10929451743694d125062104368ea594a122569)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 160)) :=
(br 121
(br 108 (k 8 18 0x9b1bb0ee53c5095e29c4e89b8cf1365c8c12c21724bc2e44d8a7182738b899b31e61a5618230c4e9ca14226cbb8b909533c938c13442bc538b913e52c2bce51ea8784a8a31273446790f42c46c698cd40424e4051726231e43ca488123e45cb09de25629c4f90f09519a4047a89f2a6274b0a2e618958779554c4a89491170dea988b91e2d612a22d1b2c223c919423c44e95e102202554ca8a9a624a8912ca60a7a2560738a11e2668e51a632caf13a28a51c4e98630a694a58688cd6244bc55069214b945c3bc4dc952ca5547a93143d39) (br 92 (k 8 16 0x23e56cb328a0f533c328850a249c5b9a210a284ef11f30253c9992728a3bd0f05b8d31863351f45caa8a196729e4ac46cb3aa252c4cc9d8a389d302c4a7239c5cc4cd39256224a88aa16e3c42748b9a1256545390d20e4852aa2aaa4a1a584434a995d0ef44ca59610ca22622c679a223e27c27c8f86b226b99611a21c87794f256584cc99531234442826d13296215912743448689590d1655114b2265cca897915711652ca789795e39c959511de2aaea13e3bcba94b22627468aaa9886986b21639c618c10cf0cc8f8410c319e4e46089d63427c538af13a18c738d322430c689390678393bc459331a24e86789d332a88ad86923e10214c4d0723355521521) (br 156 (k 8 18 0x13a4344a8658893941dc4acb991f11e524908772bc4844787d2ec27c714918d262436cd0869256435452740a230c59835274d287524435c6685796323e484952ca44c988752850108792316e4ccb18a31662c68b9275942cca134a1f44e9310b716649c91917256225453c4254508591121f4514911363d4224284cd0b20724889b1ea4984d99e26e26c5144395326e26d172e215119e36d3744c44c509e2434b712720213e47c5d89d24e8b8a59271425b87a99e5987887889d45c8690119e20233c7930cd1) (br 68 (k 7 16 0x13b2c24fca88a11e233c33cd117513e33c608a8a029e8608b19532ea204868c12542ece54843343a86682508a1d4bb13e3042bc999772c64ecd292b2166050111b302788a105d9a21f46089989faaa4ec9399a908c08a119e2eca78f1435491812a244c4e96117522649cc29953426044f9e243579) (k 8 18 0xb311f2162ea2b9570ce0b4b721a33c2dc5147a8cf0e4b8aa223639c878338578cd24ca9a3e1664350b075544c114e2663444e8144c485551442a6210a594b88b34f4f107716616e595371961366883513a4cc428750970e64a85794b12f46c6694f23e12e2cc6d9951364a87510a275312aa8088b8f131a5e42364ec80a4213b484208d724e1f495614b285d9ca12b3c47a93124e47c2fa4a955484cd0cd16e5d4a393d1b64845950d1e22ca1844a98509651c4f49097d1ca51c4a9761086193b1ca35c93b4227a2888104ad1f2164053127a1014c48b99a3c84c43a921554c28d490d594728d26085187f1ea2cc61866a2e27c1f49e8f542c45c3e8914046784a8cd14219a5b8c108b96e3048da4216e25ebc8c14c46934549)))))
(br 115
(br 92 (k 8 18 0x12b2ce46d511de52c978a8907082574cc9c134230448d61424304cc95d21a0b22487799a1ae4bca387799abc9514c40e63340684f12e6c884a62275390cf0b25243dc9989b25e4c4749495649c9890c725646c7789f1b92928489098f28e23c5b851256868618913124253927442c8f89f1490b258448a124e4869b223e46c858cf19a4249c90d082144890671423bc638c121258427c638791ee1ee6450d3329888d97130a56497aa232241c848f7182584a893aa28aa2c23bcae8668592a29898527211231c188712a24e5652423288b8912a241c42c8d94f2ba3bc8b8452b2244d92c212f2e64aca8989434e088d8c723e1a55d0d95553109b0621041c9610e21760e4b342445c7793b0a64bc5982c88317625e7b90b2664e83f92b0a62445d92f5444bc7783906918633c2f8b70724eaaa9090a33248c978449074e4a491b25645cf5) (br 96 (br 158 (k 7 15 0x704909812925c4a88a98db334424b8a6211223c6391b2620843c9a111f1310c61059922eac85165454456485a0248466b0a2de40c5d92b0bb19a45c498d725651c2dda9312a4971189236112909492e2544809310f24a8ea2f20e48d9311272064c55920245cd08578690eab88e9109485550e90ca334d49892e260565) (k 8 17 0x1372ba394a98bb1b25cc9596116b11e3ac9b94547c6389b8652b22cca488f18e858a48e51462dcc49790d917691a3614f28eae9930e65fc5d86d95d584194b989129e2ec1dc299372544fd0147c8d8a7955202514a996b23e3bc8d95d0c72025142095d1141b646c53cef62436c3891f1de54c8d877082b892a988639272fa4dcd488088924e4bca9aca5848d9552e6a4a1245c61cb987711254c224d091f0ee4aca890b31c4e84044f884931292a991e17f3dcb88772565448598e46c950a18a327e358c32622b28184e839a125645da0246c564404ac8a315e54c5da0646d2f12720247d1755453ca495311258454c639271422ec8fa2e2448d90b39521)) (br 102 (k 7 15 0x5449187132a564429612ca554254618af17528a1144aa4625630c398a70c325e2551b40c4dc51a169884895f29226e23d072aa9c848ca11360f21fc679862bc5c4989370a126ea386514e30c579de36d09057834a3654c5392a154328848852a2224a11229089388f23e3bc4a8959312aa594af13729ce915535223cb09491de544ba9651ea2421449c84120e4ac859d24c4b7) (br 78 (k 7 15 0xcb1d62441dc478e51224e47510a6541acab87710e36c6b89e89393d11b584d891f5242ec639274356505d8e50d2128410c70b28d91f51415e2cca299e2ec9105daaa12115e638db14e729128486583490930c284538b30b30f21a4cb0712ec910cb225010af2ca47c424538af33c659d213d20e29c8b92b09614626ce530c26c49ca49452a24ac8d91727a4e4af31cd9) (k 8 18 0xef0de49c3bc9396e22c9e93f13e24c858af1b60761244791f24e19c3993d15e10a514a889515e3bc9e91f2ecc30a33060bc7a93927a2ce60c59a3e49c9d85b8db42c48c36c9ea161195731c47c57869092244254849762147288914527a254619ae22e48c449968088f92f27a212349330722242dc5d8c48bb0721a49c97131ce50d4a7a4042bc3487327a31c72a124a88490a9086b8398e224e424778e51ac2145d0b58d6a586b84d8d739426ca39de518919310a61d48b9012d62366b857945424950852622bc4d9094f4214ba87522e0ba4f43584894e3b8a88a89455d4ca93d0af10d372b8a624249530c26c3593d12a1491365198621c224a293924e26c9591b22e1744a93d2bcc736428ca48911b215e31c6c92a594e9)))))
(br 109
(br 96 (br 133 (k 5 11 0x848308cd12e7b87289f21e0fe27ce932c2564c4a78f71964994635c638b703911252452472b425c4a1) (br 139 (k 6 16 0x4ac878aea6e4bc1dcb71425e42897112f52416e23c688a12253d1d229255c7496115925e584e54844dd450650ea524489452745249e92324e514ac8a78b712664cae89716627493891484f7) (k 8 18 0x2a64347894507528a3c474a263444244790d4844c44d8772063121450d0d74dca98f109b26e224aca8a1262bc988d12b2224508508d112a3344b87531e848498af3a43a50344c9589890d0cd2dc84a428087490d22659444893865424224c49652a24c54527423c2089707213a3b85b0962dc518d71312bc958ba8792aa26c449592129089889d28a939ee2b2254b88b88f72925d4a893d4c42250d086aea2742bc4f4755950928a0a2a5e848790af3a45445546ba625749f8ac8af2ae3a46ba66498a28650ea3a4ba93a8982a8810ca4cca28f72b2938749271e25141f47ba1a9588989113a4ac6a46388929649c7495922672a429d84f49090d1e219a3c444d372dd0103b89b09b122404af424b28793dd23))) (br 104 (k 7 15 0x10914949c959011ea3344242144f9271024e8f519a5c495a1613649c9889f1223d466a4628a102938f512129206f1c46588f4044e92e8b80ec9091312245c4d93a678478408771e4448699131961a641c849ee4b84494610125c3d4a3254508cf2dc21223c8686992f404b720e3bcc3) (br 102 (k 8 16 0x1462bc448989450b22dc9992743c9589b94529e51c95a2e44c5e44095d27a594a288942c654c28489552062bc4a88b8b711e2043a829225592e21332de244b293f4bc4fc489812ae8ba922a62dc7887895926e6a44ecb29735152f14f2b251495955145166594aca6e8b84a8499e2284598b709510f2dc388c31222cc50a5e4cd130f126e10a244aa8951428995348d391b11462444e54525698a022924c45249896e28c918578a72845242c8950f52465b91231c93a122721668090b01214425c2c8a32b22dc4584b14240867106244a88448af27e54c489610932462150955521) (k 8 17 0xa22045b89e8932162bc2bca299e488a48849ca0d32f24e42a909186598a22aa35c3b88510910aa490232a27225ce50ca514144579952125143296e44a020ea21e45c898730ca4889b0910a62420ee898b66989887f12714e45c9132c4bc328791220912aa4f49b92745c9899633caf09b15e424448812dc22e5798e7485389b32a1643883c90a4e4748892ca7885392320213d484b090d1d24dc9394545c43c8985394522642c43a2e599070af0fa5b8908e512a296124308fa27a1d44ac7493d2264cc909314048495e3d445c9092f12114f45c9992f524858808a72164f4e90ef424b334c4dca29531ca44c8b8898a722e7884cc51a0229c1fc4291342d0911732cd71210a22442497512a404b29310852ca4c47a9214e434c42cd715e24c83885a2629c28c83a460ea25486a4e485090f11222bce930c3c48b8e90f51d2425471230aa4c4428e528a4e89193d1e244c8b92b21a4850b31ca1))))
(br 103
(br 139 (k 8 19 0x3a4a498510a59424c3385710a115452bc1dcb71592cc25474ae231c524c29372c656440438885514f10f128a4884dc812e21762cdb723617646c9f95727230c538b302914e4289f9395954909521e4fc8d95e15e2cc3889118e204e908f0e25d4428f5122204d94f42dc4e4a4aa629c2dcb1a362c6654aa95e16e2cc5793918e1d418e57aaa244e91632b24e4f14844848983090f2dc538af1e235c868539811226c9452741a4a295912a3645d44da263d41223c4909490724e8c71ea598908f52dcd10290822ec6c8f12ba24431e364d1084ac8690b329e322a289d8a7991514449e21a224c78818aca6144e8d95c44510709a274ac8852aa16453c66959322788aa25e5c44e8d91ee25e604ab9231544089c8d913a1b22722746c9e20e58534a204852ca554a4a1a584748651432b64bc63420c8947c47c9f93b2720291ee47d392c26e49d10642a423d4b9) (br 133 (k 7 15 0x9114e11454c810fa23e1f5491452a23653115707229c89a1a2a220c4489f2ea195210bb2c2594a49451222cc5248692112350cb91232627880ec40966748d927423e44caea6e3c4408398811e25987a972212204598791b22a2484aa8832ca2447a9724d8618b31b22e4429231024e8b73441e46c89f2542548f8749454fc4f47898e157172aa895484cd) (br 145 (br 104 (k 7 16 0xf528a1947885d0f72146589515727209e6c89511e4d82088510e2447b98310d266b29552ce4840c5391092249d07912f2ae1a44189f831244584a89312424e49d214594650791e24bcac9130d92264d9ea5c87a88b1551ea8491b1512ca0e4b91e21e4122978c31724842051309312146c899ee4e84d90331cb30791722ccb7) (k 8 16 0x8492120222446c7890924224c7a9762449f8485070ca1121129d9061124d8309392123a44a9211de619010ef2dc4894e09caaa1d4b2a02306214b2a1225444c9989092674966272114c492112112a448aa93d2364242e9b2578a29510ca484514911662144e4989e218e12231c3895e3dcd905910232c164438671e2204b70b7166539d24e8899813223dc669610f719a51c4fa622a63bd391e21d2104488d9102224bc81e4989021041e4f1122a28aa0f24bc899550bb102555310b34243bd3913b2a29089c95924241c6c922428574779754c4c28e91e24846513f0e2364788813d4b9)) (k 8 15 0x6c91f2422447712a3bc4c4788490ba2244252121e44cbb1091d247c3a49d8851de42478a425b8909091d23647885d16e5789e89bab25141d4ac94524452449a12226524425213a4b305b8852ca788b313f2aa4c48991f2427481789b15e6c93a14921e5d4898a48852a2848879312a2594a491f4e4b311327247c44d311e27786c8579a128e53c6ca623c4204448aa1b23c4852aa868524acaaa5449d975484272598f13d4b905d10a25444c199670ea0b4908f111e4349b09b12204f122849490724988127424c909131132ca554908f526c1944e48524255444c8390d236a393a5c8848750722a247cb29722aa0ee4252127647c4dd131862049d2cc14c4a9012262ec418b32dcd1))))
(br 97
(br 139 (br 144 (k 7 12 0xb188d92f2768097d18d1e2428b18952fa24d752aa15e29c54caa9612863c50108095318e668a14f4e90851e20921e4748a98b718e2ec8f8d2aa8e54e42aa0c4c11223c442c5d8d10b2268ab949276584538811e280ab21765544f97327647c2145d923274b9) (k 8 18 0xaf145166214f12e20ea488638748590e24a89590112a5389136413e1d4498651e22ecb71361e231c9f96668857847aa631c428f102ec6398925459d4712648c959b2405450d928ab2875284524508489450f2688979b22dc7893a23e4bc344ac88518e154a58e9364b912727e55ccc9811223042dc7909d0cd3124a9752ca3d4d90f52de15e29cd92c2245590aba922363656532a564aaa022b22443a86389d1e44a8b2a0229e564a989d3653911f11f54c538c7182364509d29e89594b1454bc52c978d10ea5944e8853c42549787296712a52cd928e9c8809d1302a4859ab212f594899a512b25e276ac89d514aa8a3913256555392e50d)) (br 133 (br 158 (k 6 11 0xd1182909432a24c42dc5389d04219ca1a1229230498ab22024c4959215840d2c092f2ca3d42ccd09715e43d4488c1564f11612aa284e9) (k 8 17 0x9516351c9f8bd9a72de57c9f8b934460cb7959584284408951365d4cc8b91ea49c68a5e2b26644e8a33165f47453f1724bd1f0b324644c4fc9198e404729615143644d8f10a30b8946304c70d718e1243492a2e4408b31d2958958690b32744ac4792a2e42e44aaaa3d5491473161dc438b907f1e24acb08b92dc48c429631ea554a48b1a5624658ca4a8e0d9292ae92b49cc73453120e0d2304408608950e6204b0a0212a1a4a104b8bb09b274b714e12a3045098e2aab0a1223e55c519072c22446684d84d20e48cc7564584838cd3a4214749e21061025d88f8b313e24650c4993a2dd552e52113112a4ecb093f1e221ca59270912f2584a798310e25493a0e4bc254d71211e2594808a1524ac8498a11e2604bc8d91ae0d2b289392f1513643649794f2562853151452469959086155552e50d)) (br 128 (k 6 9 0xee55c434950ca4acb28608d939446cb28a991b56c595a91e22ca8696e20658cbe9512ba4aca984e92b4e51f) (br 143 (k 7 15 0x9328a1224e8598b718e3c82bc28442aa26389d0f525e565033642842a8791ca748749512e4594508e92aa2447a8b90d10d14bc5d9072725d42cc729793d545424284748ac87930e55c478e918762c2b1de104578a98af16629c3957519a3a5090af1ca1a218eabade89a6212a54c4095913b13a644b895341c5643c89d27262c7791334451c899823a53d) (k 8 17 0x21a12a3ac9f8c7424204778c72e47481043087908a74891142194408952362622629c93a3053d06389d19a788668f513e54431d030b744cd10818f52ae6884956425e4c4a19672c28692110228e4c4978a731e2864e565302278f50cd13a3947a87ab3219a31c6534448a1224212a484488811a227d092a24f4c109b25e434538810852425084f9263d4b92ec53c7893d28a57c9c89f1511362543b9672b28684d8770961fc66a1246c3c46693d2729f83f828d470fe4f8bb27211b1069e95f1451dc4a94e3945646693d2bd271312be27e4249e8f5256394af2729784089f1a25642ea58d4f2364384e8af2de49d2f16f2564ecb392a2a64bcac8e92062ca4ecac89f1ea54c5c89d206b38788c728a959554e41ecaa89112a5d45c52f2b22b25e4b092f51466a120e62144089d0d25644895519a2364a84189f1760b4c71612e24ec54cf54ad3d41cd9)))))
(br 139 (k 8 22 0x2266048f9492fe3624bd452a61dcaa8a293a5944f8c08232844589b865913274509d231c4dca98930590ea4dcb18d318e598808c71124d8a11630ce3dc6398f0c720d1304a89f1367b8a149cd10ac90a19459489142554b90a72922ca514979231662850113a49cf10cc9813d4428792b24ec58446caba922aeac913404a592707713a284ac89389391e68a721023325c4cd1821d452c75957272b297514274a7a25e4ec4097513a3045089389f15e3c4b088912a404668a795524e3c52f0938ea4ec32a7a7484f4c70bb2de4bd1b0832141f4689815d4aaa9229e5249e98518e26c4288f9423445543c88911f27a508d16a440431c42b0a668f14e44bc75927276214ba8e50ea0ea554c72c23c55913910a5ca4228a254ba92f1ee2163dc4e8d1112bc86b91325e1e47887d3023dc68a722723c5492b228e524b297113a4bc448d10f1142555392e50d) (k 8 19 0x14913a3c4748478c11d24ac3a595102404951422e4428c68752b212e31cac85105910a4e8d12e44ace9202aa858c4e97112b1ee35d532e465a8a2927a86b8c10812c223c639751d24bc5c8f718235d270852ae49c978b91273521548912725ea7a3e1825ec19a2765ecb9949254d11d22e5750c70c70c2524939a2405551491a2428938a13d5310d30f515d4dc9d98e2c24cc919caa2a121d252451c4dc998bb2ae3dd5308929249cf1344b089d0a8963292285090d24c4a98c115343c9198e1ea4043dce918e95a7a13642444c8488f34426c4a87d13327a4bc4089d10a849312265084e824c9b1424a8e53042b241cc71e26681f849883214b94843c4808d7262292bc8d12b21a631caa8958d118e428d72e50d)))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 76 (br 166 closedC1_1 (br 160 closedC1_2 closedC1_3)) (br 160 (br 70 closedC1_4 closedC1_5) closedC1_6))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have h154 : c 154 = false := hFq (154, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136) h148) h154)
  exact closedC1 c hn f1 f2

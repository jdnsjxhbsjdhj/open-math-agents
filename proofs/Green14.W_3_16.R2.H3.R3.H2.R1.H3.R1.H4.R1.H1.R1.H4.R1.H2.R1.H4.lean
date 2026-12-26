import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 130), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 121), rootC1.2) :=
(br 103
(br 104 (k 8 16 0x692365688d13711226c56945282488349570695241cc2a88113e0e45b92a0d21244d95a2353113524231291965097236a29131570910c25e57d0510d21f44886122d312e42545c8859512b44d91b12f19cc313f089564af95325e12e4ccb19590ba53d350932d62dca794746c85844a4244c9185c8690f21721949188d2fa2dc898cb185312a44189b89f12e2c64dd3309755ca793f0931362cca3a3642c55c2cd3f13312e9a8a191f27e5c49aa46ac84d891ab225c9aa2226e58c9a92315247c24c5496625c25c889728989789b23653c5987330cd9) (br 108 (k 8 19 0x214b38710f624c3388711b11626c2bc91a9e4bcbb94b17647c26ca5ace2362ec488851269b8b094e5c85bc45ace28a54c9a88d9729b8a72740f635caf26e4cc16619c398bb12e5247d12f26e3321253f2345312224a448488250a224c9b14529e5bc398971ae266224b093f1225c8a707f2cc4093a4f9570931410ea9a8899372cc5392a51c4d49188aa7227e2361661ec97a3e4d4a195e9488591b23e26ca788d88707448ccd2261364944d49b91f24a5649199a44d812044489a92503b92f19a55c598bb5149b93f13326e4d51b13519a2de46d91454645255242144689b06925e478734e49112529e1fc859151772ce8989a9764a444cd09352b24ccaf504a9) (br 136 (k 7 16 0x1350bb224908a718626e46cc50d30d259c3c93f15e2249a95a13623e46cb30d26685d9372964cc59c3e85315a1161e456b322244885d16f27225c8a8912746ba7e13625c5d8cd1ae1ec2dc8f96d14e1146b88f9371ae3346911f1ec4e91623e2242e8bb1ae4f8c34844fc4e9352622b2224ab91f2422b5371ae2964fd1329e48cef0b72ce3bc908a69390f615c489773340a6174498851224397723629caf0532be47cbb2ccb9) (br 92 (br 144 (k 7 13 0x2664bc66c8aada5641de5690a262131234449a62f24c48a9a911a548cd04d8d310e4fd5911a4c46b92627e4dcd485d8a92248552426c4488725224c4f8cb9162cc6b898a5e5789a8b71023349489f92627e3bc269290bb1a64a45b9252055909327c0626743485510a13f4dc9292929a4d59715aac91230d1f) (k 8 18 0x4b8931571532268a95e29e2bc4d89b86712e26d572e69f8538d726e25c4994b0a7a3e5cd3f27c2ec97937126126214bb9374fca59663bc1cc2886116627c4cca994729642d1527e34c42c9b3425cc92a921262ce2b44b89b1265ccbe8614fc0fa47c8729624cb311f3bc698ac9452ce24c4b97d16e49462cb98ad342314ac89747c2b424d592ec6989294b2e647c8d8970ef26e47cbb1a6c090209b2665b4be9252e62ec4b8d35244bcaf1de27e34d1f0332662a62049f16e56a6229234c2cc4d48726246caf585290d309124a48c949312664bcaf11327e56457885594454988ef29e585571251125c49b92f52539)) (k 7 17 0x58c4d93f22a1fc4b8890932dc46cb311b25e578668b713a2bc3349f89993f0d24e9152b442c9b4c44dc598930f22745683d83488724646c3e9165f49a89a97d302734a19732f25dd4512e4945acac96d2fa2eea28a716e4cc9189fa5e9889793f504af24294913)))))
(br 91
(br 107 (k 7 14 0x8d8af14b23642ca39374a44553102f946214af8af08922a55c5795f22c6989f44451c858c98de57c498af14b1162749b9272164f97215e27c568d319a21609c2bc499392224f8a12e5350af13b28218256466a16939290c12ee444a08a14dc8da4210a3344c85395f18a4f43596528e44c9b888937242b19461824849c94128a55c55c62a7658c8995e494ef) (br 119 (k 8 17 0x2ec5089d2761768984e88a89755cb18ab92b47c998288991110de468b6284b909088d27a504a2a5211a5c89d9311d44a4bb2bc4cc4ec9d1152524ac8f933126284a309191f27622c438a12e43c85c9825794109f27a55ca594144c5d98a1265048a8af13b23e2bcc12ca26255cb895b23e6b49c9891125dcb28c52e4cd09f19a55c8993b256226498750a092111e4989892324266ca7890885246449729993d13652c15a9089b22244c54976688a789886b44cb18c38a110e1d4628c12bc688508c1252274899392ecc3) (br 147 (k 7 14 0x2249c92926e204284a0894a4222a5048599a4ac898872a44c89089f23e262484358a73945193908fa164c459939334b918a32a5145c9592c226c5794114214e9885c89d1861dc5089b15e5052b0a11162744a4c30ee26e28c9587722a584cd1362bd2130446cb79331572ce5bcb08c142c2ec284659412ae9b97b2c2988b913315913e2ee505331369b817446839224b9484d1) (br 155 (k 7 18 0x304a089c9414ac9083b82f93b24c44965065116bba3e1824e4bb2161826288893b2ae46cbc9612c6554ac89d89d484a293111f16642ccd04694526227d33242184858908ab91b47c8591268846c6693b4acc52e43444a95d1ca48c48d572c61a28d8484cd2c62cc8f0bb1824ec5c93e4d8ae899216614889412622824445051b2962745c90b4d513) (k 8 17 0x13329e28d312765a4948859ca29a5cc9593148453c859292224ec524cf93b2c62b44eccf9712c62348b48442ca494f2ca729a610a514b894913e0e4549650c211a5dc958872be4ec9a85199d1824ac9aa22484890a32de859a2252628988959151762642b893112a288892146c5c8a294f07f0ae1524e94223ccb0b92426985c929314af12b26217655c4b8a313a46c59879444544ab8b32647289d9452562845991113a54427521262564c109a94546cac88f1312ec859a22363046889f22a2cc4b9726184acb284692b26a5948915742c4acc52e44845c8a9292594484a4a5649430d3546c5dcac9892f2134b28c313518651c9d957332a88409772562e45d8b318298a8a6685d93d236574b393b0a315e27c61931176564a89154d513)))))
(br 107
(br 144 (k 8 17 0x27e4dca595914932a1ec5794b2b222cb91962522e46249fa568a8a587f1425fcb789489b15a52c4e8950c61dc668a14bd0b06910214eac96d12644424c4b9114dc6a49f94b4ac1425044093b12644495a5227515129286858c592712e20c28c1795e2965f54916d2b22ba524ac95e498a197d12652c9d09d29c16d2964e4ba93b1952b26a1267789da4e8a8459592be58c508932928597222a42c578938af2846991132c4293e2a646c4e8608771464d44a45185d3bc4f9422ae4fd1106b14e28c1f4938a113e244608a30ba778852e4c3) (br 119 (k 8 16 0x4e8a112e514579390d315e2524d5890f651d3113e30c594a38812b2938a0959095142574aa94b27a594a294127c55c57a56204c10af2764bc6284992f2e249c509311825ca260f62b4508af13e55c10e5953f12b29253c9f8874eca393705513f1e44ec9aa7244a5228e55c8a8872ee13264cab8af4ec4f94e2a62e48993126e58c5949e9692a229cab931264c113927a54c28c2a8911024dc9313e37663caa87109e534b895327a578b096927e6049c8698992fa9d9374a4c50c122a214488490be28464cab8c54ec8998688925) (br 154 (k 6 14 0x15f0be52c578990af3342745391115a2844ec9c8a1222256a792712b24e1749289d36453c4546c84f26e9f96324e948a709724e12e4a49393a859721862b4cb27c614a08a722250c3e9592162b42bc8899624c95) (br 149 (br 74 (k 7 19 0x55c1ec409432d6234b394b28e4c51509fa5227e8aa2246c42c939390c129254c9ba222824bca394911234c408a714252c9b89d2164991b0d318222c5193221cc518f22a42c57c4c8be93b4a41dd313041c46c93b29a284568a7444c3) (k 8 17 0x15e5ec618d307118a5c4698ad14218a0c4ae9312ea57c6c982174304628a12053f24e126204618be8af13f1b229c4e8c54ec9c9272e5250d9172858b7915115694438a49612fa0e85f13218a26444891304568488d930c4eccb98d27a1d5310c325c2b4988fe33e614449490a10921943987d122628ae955282608448c11461f49885f42f94d24c45451873132dc99f2e53f2bc304d34442844e9471464dc2349c931312444609414fc9290b0fe2b455c888d93263144b8de0ae27657d1133e494a29572bc27e888930592825089d0c509742cb90cd2b46949e86086d292948712bc9913b2fa4c4a28329310652524097218a52cae8d91022b459407d3f13a28c5785737e65cb953c378608732762b4988b09712ca2624ed2927a4dc930fe34c53a2213b2e469a4a42c4e52727c8b)) (k 6 14 0x644a895931e52424cac89d17230d3128a2c24c4a085845088f614a08811752704e8c51b2244b94940ba5ca261265745c96f10613c574a89c528c45851a9227225c5c9534dc6981d5151a630c9ba6244d11)))))
(br 119
(br 97 (k 8 20 0x2869896310e4fc3e867274428b30a70ca23c4e48a93d0d20d21f5990690fa1e4d79132729a93a5784e93114e5bca30a88be9752649d14648821c9d11e2ae4c4a70a728ca10a12724a4a59432ec24e5448f93a27628d290a713a48a425145749592123e23e20c9d89911f12c4d89f5644842ecad95147c69869a763789e94b2564c43f93f176888a593f0ad1424ec9792b55ccb9872cea98ab9652760e28fa8a16f29c27647c888d3176948591bc9d3046143784293b19c9c83794634cab84392125e2ae5cc2095924228a56a3e2b28a89493b10a3944c51f0ce9384285d22210ebe84e8852220e8a128ca709110e14e5189ca4e6283987d1132624294922215a1f44fa3e5d97224e5bcab95311124247c5149e941142595272ecd1) (br 76 (k 7 18 0x26a4a4454a9a664e4438499472723145394b2ae4bc99a7658ca788a9331824bc6893614e14cc389b1a253c9785c87f25226cc12a69886095318a4e45699a49450c5384522a4cc9891f05b2621fd3f05b1591528a9312225dd4f0e50da4c55117d2222628f92954c3942e9690e529caa9312e445453d312661c4729a6112544a099a5784e89d93129c4d853c8994623e30527314b3) (br 73 (k 8 19 0x10e29c5194f27610e4ec5389115227ca095e0b317688951282898a10c52e22445095b28e28c998bb133176624ad8b310e4dca392f2469891f0bb2a24cc518a90ca88d454438bb35a47c4795e9099a29e5149987b2ca28a4fc9d94714514e51c9d9314a444a3e25e5fc8f8af0d661cac89d85693a26c338af55c2e657c8fa5e55c9888b2b2538874845b4ac88f15a17c4549499f31660cb996f37e61caf9431eca3822429c27ab655d3b0be469650b92451134c4dca889114717cab8ab97b1cc584544ac8b92825857b26a5bd130cd2de23c334ac97226d2111326226c90a2213e26c8888734cd1) (k 8 20 0xb092717216326e49c892ca069564548b924e48a3e2ca284548b944c888939451122e6224b909724e8992909b1725f489942262262898a7444c111127223e939133142a44a9310572dea79512a64f49d89da3e5141d4730bb28a4c4b91612764ac999312aa534a884a9450892a49093145489afa0da514cc87b15211250ca89612568a85c93b2669091f2629184b8830e658c3b8571132ec3fa222c2544958a129247c928b906d12a284ae9612764f44cc7710e5452312717d302509511229c94116f1768898a4d4af07f28a17614c9116726e4d84d8af142244b913a2ee4ec3f94e22244ca4939087122176444812e4c52cc2ec448a30fa21c4e8ad15e314d3))))
(br 87 (br 147 (k 8 17 0x4fc919ab1364ac1791f13d26247c47ce524222a365451726084892b282628a19652ba28a22c5ca6244c8f8b68bf8bcac6585592d20e65c94d23e909411411ca6c89d18a5d8a793123e0872ec5687f23e908b09392764f53514126a2b498a8a26a53ca28e52823649d32c174b49591595845bcaca821225042e93e2c212a27ca119a5653509f272958e51292729084b89f1672ba4fce509f2b227e8f95d2829088f88a8952d647d3f256a28a092b0961751b304c3072923142454988a74a44ad1b0e526a26a564a28e513e4889a87d284564988bc8e61ca9491b304c317233499) (br 151 (k 7 15 0x11f12629c8d84b8a72462a44f91f11a23e4f45691b14e4998221c44c8d94f31447c4791b33444c9898f13148c9093505f10e09e18263c95152ab9265d85d8a294f26213c288912e44c8cd34c47c9291b1824c447d2113117612227c3b89536446c6c98222630490b1e378a29214d4c3) (k 8 18 0x53c1b44a8753044387f1511822448898a0ca4a49e89892322259c8989d1dc314c390e242444508b9266274972ec364548bb10e25c9889a8ad10e52498a8a28a48ca78a92424c44393a65848945262484d308b0f61dc8a91b0ea4c4538b91a6334990a6a922ba53c4389d1a6454a9a762ae3053128a29255c388912224c42747d4d4ac8ae979292244ac8ad0a729a4c48d9829088a8c50fe1422648713a5bc23c3a9292361964e92e276539661763146c9671510d93146087f17615a285351a71bd290910fe2ed451112421bc9d27c5ac9493509126a4e8b18a72a625cc12627298609f2e48d85c99a29c4a44c8a921c4844b9351ca12e458b313e5d89091134c93))) (br 83 (k 8 19 0x29a574ad9a71152424593315d266524e52de182a29591322cc6c89f14526a524bb0ad12122c4ece51293044a89913e2ec9e887166988cb13515d61c5156f12a2e44a498921394484b7976262304889212b2ab8b307d46cc30a10e6394b2923136364428c5095923172608c52cc658a29292c26149c89ca56394ac8ac8ad2566083489d0ba2561dca112223d2111f1821b22e9612724c41a4958671761ca3645d26a4f818c468a110a20c4792f25cb32e4c30b92721727292910e4d42e4988a114628a5049ca5623e4e4ac8b9394c326527) (k 8 18 0xc130e2be54c34a92514548a29352622a49088749c9489d1372d24a4978e528a3649a94919511a4c44ddaf0ce824a8a49c892ca3284b88724e0ba6c889244d116725258c3449aaaa4bca994d5ccb914527a564a983b85d1122855122211226e989272226086d44c6286289a875176102454c10c14844e8c52445eca293f1462b25152713227e54c4994530494a621371463c84913212e5ec9396f28a1244c982315130c1142274222524d12e64ac6289d07d4dca30d110e4b84698d2f23644083e92224eb98c52ecb92cc57cc388705d97713a439461fc1722e87f04e1bc9a9674fcb78a28d91592e42e49d09d1725d92e27e4d428c2e8bb1a2304aca626141462ecb913a908be9351b22852949cc30d92b231444c50976274608a9266658628bb1531743a9670fe25c304348a31124446c88f1322746292219cd3)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 103), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2) :=
(br 104
(br 84
(br 72 (k 7 13 0x3093d2b20ca8491310946c46c439661b24bc8a8909092268d9312bc22e52c85a924fc8d86117d10a4fca797526a18521010975224aa98d424989720e62145d85d15a126174611b22ce19c3d88b0fa164b923422cb382548b1ee44d151b2226424249210ad13e24c3888b1b23295e18469) (br 86 (k 7 14 0x8a1724d4b713618425491861216684c689b10abe84dc9aa2a0e49e8b70b726a4f44cc4993525e1a41ca2627a8d8b396b16e2d634a2a5788993f04a4f44787313642d315044c42896d342624b493514f2ce684c4851184a09594842e43284789311a2e51b2464c448c9793708d2e2d09212622dc6111b12651c478b74f509) (br 79 (k 7 16 0x7b848c279832da59caaaca4c43993d4245d4a985d1264dd1304587b47cb9823c3d917525652621a42ce6a4b49a126a48c7d0a248438a2a09e1c43d93507d5248a9b25c89a9b91b25b4b293105b0871a4198791cc26a12c4585d0ee2ec91a2a117372634048512ca2e9123289185f1152622e88a8d23e83b8790fa0e607a34851194852bc44c8488990910915e3492311aa288f262658848af15345c9882886910a1751524210a2ec33a2648cc7) (br 93 (k 8 19 0x2a64bc8b91b24c5f46910e26e26a378870d2a08999230511945bab212610c2353315e50c3dca190b224458c99872ea22c234890fa9a84988b2fa1a43791523645c2188f17b2664bc8508f2ae48c1bcc38af45c23c4d51752559514b915319647c3e94320626e5aca19470ec9982dae615e55c998cb206198b59350ba32d0b16e12a0de328490fa0ca1fc439150fa5c8b70e447cba87d0a21944a8c213623c5ba7a235311790e60b72ba1ccaf4dc32c574b69634dc978b32068d95318e26e54c918578674d4a193d1370ef28e99a82ac8578638650bad486116e0fa4693d4c51318d01684f3061c8638772ce514358ca21c59c8f8b70c246af221448c908a491f54c8585ba6623654ca28be95d2ea52ca9a42979122ce2dca38d488516e23d2f133332a495559422c5b8448ba5b44288f4f509) (k 6 12 0x59c9986511a26a56425c9191722abe9262ca4cc8d9230a22348b11322e47c4587d10a0fa3287710928244d1b2dc638cb)))))
(br 86 (br 87 (k 8 16 0x1d91713650cc98be8de0ca0f4931152865951116512626c4b9690192d22ae2b8c74f4328a09332ca4f45048b9214dc638da2ce0b4bc86509a4c43d28a2455917531e444b69a92362861cc888c70ce0b57902987b2a61fd3718e12e21c4289b10416ab214f59c1d875157266ac8b1955454b48da91509a22a61a42072444638b693d125311a4a289e96305a4849a86389f10e40c4da625141ec9b99312a2dc4389b564511223c84b8250ce46c4d871126242229450930725549b85da424449887b91f2662665857925e4c4751333260668d8bb0929e8d223648a1208a634288909314541c828aca244b9) (k 8 16 0x8f93526226247c9aad226245cb28a595128a4f4c093547c48c9094126288ab22ca4442c8419311a427e5d44193e2dc8d8b35a51316922e3dc8d89895128a594898832ea1b47926c4fc9885b846a428f823c850f24d5112ca40cb911f13d2622358110b03d27a4f88d5bd0911722a4848d8c1aae5948f9031ee4b89091527a28e30c4d92f4c47b88996511a2624f4671ee11a11a618f7165590c30e646c0c246c6187324c0e4a893d23c4ba3e1261369797718621c4b88f44410e4b90b1ee65a1226224c8991128a594514452b22ce408b291a5c97606259c198c31721248d86913315107e4bc9312e28eb9a12172204249450d24244b9ee1e491)) (br 74 (k 8 17 0x8b26e10c4d8d2224ac87d1370fa10ca985d1cc6382e87130c2a61a53718e988349232a21444981c46c86926c1fc3a81f8330fe1e493195370d92221fc498852921a42e8750ce398288492824d44d48983f5fc3c9070ac8f7242bf94f22e4d86731c9f11322e4f4918d92661d43c8899120a219c364998890f227c7351448c6c8790ce639062b22142e81743493e44c17434a361249b1030d91c48b1064886193122a3648384489319652440931544224671ee0ee224658470ae21c988f71592664543484486910a125412224c5371231260d20d2a09230ae544450570d228a8a10a51424c6ca268d95e27a44c578c32361cc498810578c327aa489226646c619b20d21248913718646c5789793d292564691122e9365d86387912618e1f51304194f2b21d4aa857224638792bcb7) (br 72 (k 8 16 0x1749a93f22e0e24d52322a0733064d4899092924691526c4b9212620e445c918358931b20cc630da2ae1f48b8ee2122122e43190a25e45cab82d172224931740cc6186d0c32b22245caae0d66c91e1862e4919171093648984383f22e8f90708ba5e1cc1a4448d950c8390a1ee45c47d5907312c1d4998f74d4a39231024793e5d89189313e40c24c3c8872063dd5111622627c848ea17227c5d16b22e24c2e48d1171264c4248ea1b22e48d8ba0ee45c7b88b8771b24d91e5d9661161ec5642e96650c2148a84304f2ba21cb35fc4243485d1665d85997725e1a424c3e91531a58c21877166428458e211258ca091510a2ec24a8a19c6514118f2c65f5491532826c8a09550d958c389860f658ca08d951425d130c33125dc4b9532e22ed0946c60481881a624244d4aa83d0fe40cc49122265bcd92e4af) (br 79 (k 8 16 0x119092464544787b04d22a1ec4495e09e4243d88f31c22cbb12313f26e27e2254d44444457a9218e9a93111422c9194326e5848b9670f623e48c8aa2214745444a920ce6fc4987b4c4690f707a47c4386b126684b28890191762f9021261342883c90229631c3986922a1443dc811c431c2298d1020fa44ca3881454448f6328498348831361f4388e61541e9811111212264444904d26a4c47d102154bb16f0fa204b293f31c444b19832da45c9f88f8bb4d4919b22e88b91f0fe25c45c8f93124214c3f8971540cea489305d22e6c89e1948d) (k 8 16 0x13f31c4088b11a11a6c88b845c8517c0ecb711527e4d4d911a4988f11725e2664bc3488b2149704293131c4088b11a36447ac610e31c444b19332464848488a22c0f4b39591de4bc2f85b12645c810f72124c44242f90213c1a48884935e08c429570aa448ba0822041545d12623c2791a0ba0ba5648503d10a4088b11a10221c378490a2154469365984242d81d2262e8310fa08a326594be9a91a48511610e2241bc899091164c48525c45c378490aa4d95e5d8998c71170ba4d422c8d25e222114a490926222c5249888b2461ac2f9020d2444ab8ba234bb26d47))))))
(br 108
(br 84
(br 160 (k 6 10 0xf624c4d8cb26651c45c31c928ce4dc51c6393746cbb07b23624c3288113726a45cbb24422454c8d9450d25d89f09d25217c9288b89510e524bb1045241c86926e4895e28e13610432851244cd) (k 8 16 0xf71661dc838c713a07b3343eb226049e8599650c751c858ce0ba2746588b0cb136a28931070f659c8f87d11609e3a49d1365c93e13522c9284785d0d223422c46a8a5d89284b9250e216c2890722c1f4469ee26c9f04317254c9b9451255a49a89d236898cd07b1d251440d5914f0f741c4d93e11b18e45d070650a64d48bab226cbb11527e4f49aa26335712044fc8b90726e13648c47ca797f30ac09172aa9a881a4a0fa8a82143eaaa21c1996312629e26c9e8f65988986911a22cbb10728a26c0a8b89450d21c4338ca578a994f25e4fc8b93705d0fa5ad1b1171121949788b2362353515528e9288387d45445c8a91f24a4bc4d85c8410ca22a104c891f2fe25e32925174b333411629e0f47d14e1ac4d8052e4234978b30ce3295ea48c89231332a64bd1324a1121ac2f9251444dc24d1322a1bc9191a26c27c4d8cd11607b2ccf71cc2ec8a83da262262245d88b0da514428a21a48f4e491))
(br 102 (k 7 15 0x910b24450320e30c20caa9392826385d9390f611b11e4d48a97630c5391a1d49b07526e46c3c9170d211131cb9282224af07b22e0bc438850ce11c418710ee2924cc5d9370da574288811944543e89306508e26e46ca987a4bc11c7b08224c429020522893625e56c2094e2a620caa8910670a65545da5e2723d84987b0a21c49c84526c578a72e4b3) (br 92 (br 136 (k 7 17 0x4e4b19371225dc9789b8d70ce59c2489113a174cc88914e26c9f11523e44c8d92926e13a53d390ca6388f8d71592969b8a784112f2ca18cac9132253945c21431c2ca4e88514c208894e5030530a725e4089989715e2062092231613c489610c629c89881224174a387b10630cb186189735c650651864e4898b887919c23eaa9b52ea4e4bc8598c744c5127535) (br 72 (k 7 14 0x23c1ec178512bc538979022244b89f8c32464bc30c970bb23e4bc918b195e8383d9910a224c2a91226c9f0811152728b8f710e21452443991212564429b11020622045388513ab08820bb24c619630932044d43398124a288ca11e1443d9365984e4979232664fc9f13a25c54c3d89d08153c410b7933236a289991f1745d9472c62142149285b11619c59ab21c4651932ce6442895d22503) (br 48 (k 4 9 0x41c9b91723626e494949ae42441c8490210a4d871) (br 64 (k 7 14 0x25c3c89f9470bb454aaa6a42426e299074a460c81874867455231172065249a93f49448c228832aa26a494ac9092526b89f29c1ec5389f2cc22c9188316624ca189f26c22c4388188b35caa8b32c62ec2664dc2f88d1162988b81907a2ec4945d2668393e11625c4683d16623c9a85112924a4189313e4db021161ec9187b94725e27e3a4aca2e48c531172aa2523dc9191f0fa4f967116598a714914e45c9793341c1e45d86525e46c898b326d71) (k 8 15 0xa191724655c8d90327212327c5f0150d2be84d4c70d718e5789a8c325e40c9980eada48c9f0bc31c9a9291663285789313315e4f88188b057266246a795527c0ccbe88b24c530cab98c184f1352164191b2261941e84b0aa0745989d26c48c1f5390b252c8d86391b23e4bd1741c0946b94f24a214be892917684848b6891897136074c716635d29058c4e95955d3929e194a690914320e48d292261ae8dae20af27e56422c8b93709e23c2f27c4e42bd4323625c4993604213cb885d10619c3295528e3c89c8210c6234328451164489d4d561))))) (k 8 17 0x6f2662143888f2721ec3a8c895530a2221e44087b0bc4e5610930de1e4408ee1947d13626a48ca084a8fa0b22884fc671d2409221164bc3f89187b126554978751227b91b12f08b47c8da9212214c478670790e226c4090a9f8c7424214a086507524a4bca2a064d4494919110930fa48c7508a11e504428712225853f16f24a4f51b45c214279031454e4c730c45c1bc9b97712531c88aaa112112a297727c6b8388cb1070ac6b9110951ab26e45cb318e8989e96125e644a193313325e889491912861592953c31c4a84526a524244a09130330925f5230ac94a8a9c84a94109f1394f4449612261dd110790e21453507b2de1c437966398a289a93e5241c4604a286f2544fa2e4b95e28a0f635caf16631c888810c7424a7))))
(br 116
(br 92 (k 8 16 0x514a916e2cc419250ef2c62cca7a524dc0faa49251524f8ad13320e34c4d8970ef1a625d4710627c9a84689493e4cc41c832bc4fc7783292f53c58ca58a941ca385796322e34c8347c2dc29c8b24a15a34c328f23142a8970a707214e26c568f23142a9251a42cc4f9a12ca3149315240ae21a62a42e88118a1843149b1392464bc9a94541c2bc4095a28a4946844685d18a495490212929cb02125102628ad0222342eae207b0e24992309a2bc9d24431c9b85524615a4a4a490a272272524852462525249326a3084585131a184698c513a4884591b16613eb785d2bd6107789355c2745bca792f18eb89290bb2529a95e2a651c4e45ba6e2521a50b21216627c638a713f18e2a44f93692a922a613e31c6b16e10e58c4b92f14913a4d49116e1a6a3a9e3bd1f09d12648cd092926a12625cb72b531) (br 98 (k 7 16 0x11706913a224549612824f834c9f8d24884e90b26e31c2bca888926e4f4a48539228f9612821668d82a4c711212632d3948d0910223e46c6389b19613e1944194109d0f2225511225784a8912cc2bc9996e8985991b1223bcc3) (br 84 (k 8 17 0x872e6194a493712542cbb13e2b49186384e85d0ca5d89f15a13a389795c4684a493929e48c5689c92313e2ec4fcad2745149fa7a9889794715aa089993f22e31c8f89319613e4544a89d0b62244294111732c3d8fa2622b4b29411122364987b1de2cc9f90e898989152ae0a25691313e2ce41c778b315a55c6391321420421c3313e4bcab9071172cc9326c4dcb285694526a8d8c701927a54c8da2e4945944494513a59c5b8490672de4cd3924a2925d88215a2b24fd330bb15a4f46389d2924cc9fa3e16e899254c428a2ca3e84b1cc4c4b2a26224498638ce274712bc0ee4584493d42424c8da261365cc9e9092cc604ac8aca8a4e4849310930de2345151b05a8a8892bc91) (k 8 17 0x9325e4d494915226779170932621e49f16e2cc2444098f2c6454514899151868f88fa521022ae26c49a623bc61a6a10e244b32ec20454d3120e0d24251b26e2824c440891883186b290a2f26144b94b2124c46c4338d260427cb288f11a262849172051f31c2544f89a9714c48b84f8952b24c4be8931a427c169590d2104890b328a0d24a9225784f8210d223c24cb314e2b44bca793f14e48c5993632c638918911361225d95715a24c8f8b70b7125524604338339494c4a8a3e1c4c715f16654cab8a725e31c9b8a893110623c4484792218e5688714e10e5ba3e77a121251256048a9612a22449884c4b48612ca494a8a3e6397610e31c6989b2dc5044996632d130671662444f8b72bc2cc378950e25045b86593f15a27e5789c8b32451345c9d))))
(br 84
(br 148 (br 87 (k 8 18 0x2e64f43b89b1234d44fcc71332a61eca192f27e9c83d85125e0f6348a983a494ad09f0d21e4568b71162ee54c6c4ad0961ec3388215a2149c85d1c412cbf8b197f4d450cbfa460a24988a8674e45b8cd98925e2da1a43d86d0ca1244d471322224772f60f624cb72b54f15308d2b45d85daba84a422d659c4f87d0ce2dc9c89b89f1765744496527a8485b907515410330f622aac89f9374d45cc4d92648c48ca095f2b24d44bc2891f26a6057d07b2dcad12f2924cc8f93715a4f40c5352ed31) (k 8 19 0x7b87314e2dc598638ad16628a3163895f13e224810ef34262c9fa622a64fcaea428f84093917626631c9f94f505650f715a1dc1bc7d1263142ecc297d2ba30a42c8d94b2fa47cae8e69099616328e4cc9b87b93725e24a1f4c727ca7a9226e15a5993127e484d086d18e848c526c4bca99251764d44d4a9b022cc3bc9a9530f641c4943d9536047126228e57c2089723641c638bb19d2b4574a994f19124a53cb1a6a3bd8106523625c838c71d533a5685696d13529e194b6945296b8b02388449071532c6568bb48462c7793f4c459a3e2b62ec4d98f18f27c46c42c4f8934945b87a0f66b4978c792507a24c8f93e28a5dae222a42c4992f12f27e2eca391519403e1e44593e4549b23e28e5f485a9e988bf97d1262c65da42a493909f29e2b46391f28a24a2468f9491762b424cb709b15a13c3d8e2b8939594b9)) (br 144 (br 102 (k 6 14 0x4489b0ca4544688f96610b0a23284906a0f43898a0d25044d51b27e0a740c7b1361412a68198f0511365791f45446c409125683486297926619cbe96f2a63988f0671dc63898a921120e2504672bd39) (br 152 (k 7 14 0x819662dc6383885113e2446395e17215e32d150b915931a2755525e9c8d49372921849116ea78c493f2aa4945b83793f2aa10a6bd250923485b8231961ec450ee24a4fcab94f17b2ae29c12aaa0b4bca120f65c85c8c69223121444688131a2452516e3083d9752166a448a2a568a992f2162662043092f216454ad0578b9454c692227c9b) (k 8 16 0x15927e50c9793318f0e20f6638b726e2820de48c498d24e8289125688b04d85f4dc63859d5918e4dcc51122749f0c514946cb392213a2342e87b08d2e2488b39710f6204ad2d626e4bcb718b13e174468391029a8204c51122455d09f25ea48ab85d1222341bcae9851a53905d865102d789332a24442c468d8b424fd4918f35647c859252924284488b13627c2c87915a1c5790d21762aa2924891a2922465d90a4e41262dc4088555c8f95a8a84b93728619c7b93f05d1ee408aaa720e485891315592e44cc4e8b897204d91f30a39ab22e49198a31c4ccac85d0d2658a48890ca5744688512f2bc5983298a488ba95d2aa15e215412461262cca092f11f25e52c6591248d9706904e9550ba4fa6642c1dc9193315e97b0a2ce4bc858a092f3dc4cc4e95e4d9761571a45b88114e14e55d3727e33a4fc66cbb9252661046911a204611120de59c4498d1025ac5b9752daa09592b509))) (br 92 (br 152 (k 8 17 0x1c89d25e1ec1a419c8d13a22c17451102184bb0671332be4bcc68be29c1ec38a2a2049f09f1ee1843885d2445f44e84fa724bcbd92312f246ab84e93f15e634919153dc4fcc716e298a48a982b2be5241c4670969c83d9330512e6498812be28e4d4ac97f31e2054915e4f8a499128a488a397913a0fa17c4685d1224f8c704587922a4f89119459a3e0d20e43095712291a9e05a438851654c493a9f93509d0c24d411e1fc4292f10e4ea7ebe8bc99a454468b70af12512652d3526628e45489899a4a818f60d20a21bc49a3e2042052522a5d95a15e244428cd0812b4228a486508a2b4610c711e21c0b4710f2124308568610ca5d8852749b) (k 7 12 0x1364f8ad14f2aa4089109b30a47c568b318e27e244af4944948f8629222bd4909131214f47c4693f18aa4b220ce2b438b0206713a24c81a4a42426ca797315e05113a1a4ad08c3144f44c41c59497aae918979490a20ad24ca48c227c468388610fa8a8c524539)) (k 8 18 0x4989f15a246274638ad28ea28ad85989b1262aead89f3069189fa262ae9794f4e44fcb28b2a4a57465822925704308998c71252ec9f89f524388a395526e704ab8712e231c594388ab98e54d3d0c224a42ca59332de54c8d8611332364dc8f93a0bb2e631d472aa33849463a7a6849f525811124089284b17624c2e86115a224628c4a360ba4786293f28a2b4598af5c4911571362bc4cc2bc204919250e25693a244b30932ae22c4d94f3bc5c4af92f13e51c204af8a728e27c9cafa514458638c29f8999391360a25c4a9939136bc8c714747cd0a9228a51c458af94744c5ba7a9885d9632964c49f8af26e54c658c70870861dc6588f19d25e5b8b184da66a38b18ce5cca78a793d1570ccd494708918a19c8b24451d3f18e2924f55346d41))))
(br 92
(br 136
(br 64 (k 7 15 0x40ca391707334c638458b312e9488903d8892b45d8b30cd1162241a63345d87945462c5ba52569361164546284d8f648aee0d70f29b88a8cd2862ec9ba464cc568a49371663bc5d8d74a56509096e17c488ab90322e484188b307a2444b9763142ec6b90920625c9098d2622b49a99a9788b97323e4fc4190322648c4783d0ce22c1740e9762449f) (br 46 (k 7 13 0x2ec2ec8f1a629c3289b09b24421c6988f19a2ec4886187b1061543387918d0311225c4e49a8450b22cc4b89b07d12215c348c312e5d9de0a626c0ac8917d40c106b791716526681b5e2525842f87d0a626d6d07b0b61ac4d91f2445b40242c935062154912ec5393e27207e29c478670b22684d8d30a623c538974a44e40c5b127e1365dd21214c7) (br 52 (k 8 16 0xa78894e44e4b29612aa48429d672b49d17633425c4191f2461ec4e4a71362724e89191b1392e6584538af4c50313f2724a43888910634c5d8cd1362752122c45c4b9632264c44d858d7309e65c449131a922659d470a3a9e194591362421fc4d8970d32beb19132b49d1ae1164c44489b06643190abe95a5d9de22e1f4299332421c41e8550ce26c1c4ae8c507a19c3e9120f2454be95a0fe2064cc21c5b08e25c3c88193328e25c388ad1941ec59c794554f0ef27e454b996115a9889b8870ef27eb384944c9d08910e23cb689b2ec9f05384f0ca2063d93e08b53d3917626c4842c94f15e29c328948870f61144e93642826c4793e14e27c6719a3c8bf9290f64dc6141d22614e14ec988f0cc4a49083389d3320e4855f4988cd2b4c7) (br 40 (k 8 21 0x9c85b2de454418930e223c4dc594849711fc27c3888f4fc8b12926a16e4c4b185ba6a4fc4d966998c597d2c653c165312aa27256c5e5312264cc978a7a8e9a89c89f1225f4b794707b28e4e4b19315ccb0a9281830c84a922b49493546c5cc778b71162cc4d86709b11e2dcad34c4d4328930ce2ba4a48f9312725bc9797513125e4e5032924cc7b1361121121e81b8f25689993f2ba1e441939136244b316e0fa4541e8791350f61949316e26c489165783e86715a5d8b28911362b4cd09aa0627c2789b09d1a61ec5b89b11e5688b0aa334114668568cd4d4ae8e231426ea48a3a6a106334ad194c7) (k 8 20 0x13e6b8a71662dcc693113116e078290670f658c64cb19ae948b19a61346388b93527223c4b8b30591344d99a0942cc419612e627c4d81e49f0e60b614951c4119c5b8ca23c2a93a0e225c59835d212462084587b0de2cc638d72c257453ae625e4c49f857ac625216e2bc97aae2fa8aa7219a57463a8e35d4f0bb12650c9b2144c456c908390730b23bc4f9c9242b8a6a5942bc4d89312e48440cb299a388a193919a35c8485d8c725e40d552da2dacc965214ad1570721240887906227c27c3d8672bc25ccd0189161de5b89a9291062ecaf0931765981c49c9331243385f06611c1e89d0b22ecb993e2981c8cd1a60f22dc9d03913a188ca3e85d94f1ae17624c53a062bc40c418d313a2ec8b0159030796bc9989d1ec5d8a727c89)))))
(br 152
(br 86 (k 7 13 0x21c5393f0ce34c8a8b70b71a64955713f1211024544a4690a22745649f86924233a3e0e629c4844da4626a9b91327e5798e24a33448c2b14f2463348a86920c998d896f28e6388d0638a722a6648326640a060e61c49c81d08a484168a39232423492911a2041cc3893902a0742292105a10e1ec389211a4248815f49f) (br 77 (k 6 13 0x2e62921246849190b25e4cd431de428308691de4984595e22a63417cbe9593bc2889d15e22a11e7b96622c91069116274564c72524183c88b1220f22867b8c72bc9f) (br 167 (k 8 15 0x18e3bc55c19c6928648c5c4a49bf08311e26a8a89aa4248c8b40c5b86b9b90b2214348a490326a0e45ba424a430d233bc1862344588520c9093931c9d1232724dc7b8b712124647c819265987b92326e23e2921449aa2a2dc919164a41ec9c92116e6395e34e5dca190b2662bc9193712629212c40d3518e1e4578a397320647c578c705f12631c6769c4d4a393325242c91a8623e1a46387923c409160e61c4348d79092163d915102be81c4c69152344085d2449f) (k 8 16 0x16629c4085d19a2bc309631230ce40cbb18e10329c3f87b126a386387907f274488af04526a2047109117440c3896325e51c8992922a3d93e2dc55c8492f25242cd706198e1fc40cb311635c3d8b715e2042dc930691161cc9193511326654c2b92f24a48d031250f622c3e95e1263dc3497627e6386392f27e4093e2985989f9711372867b95e1de31c2052355c204669990a756cb78b79de4844955724622a2faba8cd51d0313f16627227cb792309f2464d448c8b102a3a062149083993724631c778b7102ab81c89d18e2cc2ecaaa6a2a655c9b88b2524d52322640caf14d61))))
(br 144 (br 129 (k 7 19 0x2b46b88f18655c2754f10648c30c49957102234afa3654c2c65554f2a6342aca3e2c62b2918ad23e8a8569612ae5fca795308d2a65655b09d33e224aca4aa18a99172c648c50ccd94b1de55caf9672aa48c31c6195729e6a48518aac9a115a56d392de2ee124b39232ae23e59c598ef2aeac8cd14e99845ca495d26a2ce54d3353d2f) (br 143 (k 7 14 0x27c0e42ec8127e4a50909d58c4d4424931a6cb89a92f26615eb18ac93326a19c4588112e4892913327e62c328a98af266d39293264bc9f53c31e5d8d310229c9a9290c753c4e8cd14d1a62046692929e52c4e91758d0713726624c3d94b08a30c979290892f2554d3a6a3422b24fcb48d303a2693515516e5a49aa2a4a44490209a30c3089d2522c6564a98674d4a593731c12cbd86713a25c4988127cad) (br 87 (k 8 16 0xad14f24cac8cd93f29e48cb18d750c50c1c4418731ae53d3922a2ed0705d1ae2ec8392215a1744941f86722e4689160414cbe89313a0ba0849152421c3789f2460f627c35c6510a9486b9295c426e4484d2521365d88313e09a4a44189f1e4691151064a43789306f1264287b16e4689122c2dc4d4468f634c3388b14d2924fc1745bb3611a5649488b0721a44d9350ba21d530f64189f94f13527ea992327cc708b0f627c13c9c8bb19a214488ba10609220cb591b1c43d83d8110064882489f0e22445d604b3) (k 8 16 0x2e8cd1860f43f92f21208a4184491511a4893926c2cc6393929c41c0e446b424a49d15920e2964fc698cd08a4bd7f18653c274838bb35c42454c8925eaa93924c22caa8d318e4e422c24a4cc9b889214248c30c25d9360ca234269152fa24c4088927c13c6385909f31e498a68bb33a5d4929555acbe93a3489c84188b26c63cbe93a22e6847b96f2b22a658c8595b4fc9b85b89b1862ec639de22e24629c4d8d210612c5b8a75648b0ad1ae25c25d1514e4090a1ee2ecac8c313a22e35c5b89714f2b22345b95a2c8998bb1ee34c448698bb26c4b8a72045c44890916e5645d8d714e54c8b24d57)))) (br 148 (k 7 19 0x14f05e48ca990928e274a586527e46c6989707911a5684b91f28648c9a92527e5b45992615d4fc4d49f9392360f29198e0c75cc4d96657820c3d9251ae9a90709fa6a136ae98e13e4949b91b2cc5c49a89a89d2e2598ef1a649885584524849230831765948498e4d42142e8e23086049f1de1a626e5850924627e1e49f24c598a787b14e2b4598d312615a2ccbb12e14e34c498599762b44bb028f8778970ce2dc538ad14f15a58d6121481) (k 8 15 0x2ecb28c7524ae8575452269189f96311631d250d717631cd09714d44546393f19a2fa578d6947684ab8c30af2a656d590308c53429288195748d5d03488d17d34c6385689b1663346395e2f2674669268996116528e2ccab8c719a2864fca3a265652516f1ee31c4d88d13a4d4818818c3126164acaae91ae2388498af0120c44784949311e2bc23c311542c8578b311e3e85999a09d0493bd0315e568b89352b220e6c4c2859454899250ad10a918578851bc8d10315e27cc68b30621645d24448c4788d0910b23888108f0511c4c48810932c24fc4e8469222ec409664f85698113922653c8f89f862274ae91b26e5798e1732ca274c8a3e4dc42848a72604b09493bd09)))))
(br 132 (k 8 17 0x961cc4784f27229a6c44f92f3264e51112f13e0ce53cc9879204b592347c4bc9b86724c618458f71663bcbb09f1261ec3791111127e44c919530e29c8bb2bc47c8884e9860e64c40a434a2230caba421b49f8af0490490826984d24a24c7b88f8d315e23e7793f2424689d2ccad06189f09e4e95924624c3888d88d83d0d21ec33aba2921c44f89d4e44b95e29cc50aa95e4a4698912c60ce2dc919571961ec6293a29c2dcb199a106144398b70f6154668650ea29c47c32c41873274698398bb24a444752b48118b2924cc4089190e2444bc9b9110f657820ca987b2bc408931ee34cad0cb23e26e4b98a246664358911261743384995a23c4d8f74fc5393e24213c4689f10224434c399132821414bd732661211a4469533328f8912b41ec4389b1ae10e3dcad2dc538bb91f25e54c9c94110224225c3487723e29c8d334629de448c7) (k 8 14 0x3689f0ee4f444c28966164538bb13d2aa3bc5d899a069882cc4d8af4c430c5fc8a8692c64e43d95ea7a922862fa898712ee2ec5391238253c9889b9312c259d5909d224274b093120626e585931411126242c9372c2565671a48d89b902568635612a212e29c5d87922e1d434a6e16722e5c4d092f2a224cb30590ea1a4a75242ec4989714e22e5696f4e4cd0a707714e4e9611124e4ac89b89d2720c32264e8448772aa2cc36a36578f612a1a48d89d1c4c5)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).1 (Nat.shiftLeft 1 97), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).2).1 (Nat.shiftLeft 1 92), (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).1 (Nat.shiftLeft 1 97), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).2).2) :=
(br 98
(br 89 (k 6 11 0x108830de1cc3f9031552c68d82283914e0c42889d3644fc4e89910625647c3293e49c778e223649c7587791b1d649c438a248921) (k 8 17 0x25e35c8f853c9909d3649711f27653c6b82f92923e21c3389d9320744ea7e5184e91f14e21c4d9760ce25c3985506f12e444b185d0a219ca30a312e0c49d1323889792523e49c379071d245c3389794d22a45c9184b2649114216e084338490621c44185d14224521091176176244a707f12257c8b89935c8f8a793912513a2645d94959464d152420e22744ac48a4a484d716549c19495a3e4fa0605f16e4ac338228210c2144318f25188185387118c4241a430a9205e1943c9030c214e21c694e4591712061949594909e2dcd72744ac398a70fa21c3386506729acc86042c9461fc3d0924c82a84c8590aa1e41d0870aa178144388791643193a508888288d713219c9388f8d71fc47c87126518a127c4ac4ac49841274b08a10c2194bb11f13e3a43a51508aa924c921244ef))
(br 108
(br 131 (k 7 16 0x28ca48671364287d08512b26c418e227446c928b88d717626c28ad65f44947494d2722e8214418de9194211a4a44792513a608748b189d4e40faae85d13f2ba54ca794d2864e48bae224aa4ab25f43a49293914624421cbb15d49d230790ce22a519264f84892b17d24624c9f16b454d1) (br 107 (k 7 14 0x959270ce1ec6088f11b24a49ca493528c4ac23d392845ac5197d26a1f428c478e20b22343c959146174c114f2e64ac9c90904e87d2d6a78830824ac510a72be2ec43883234a10a322e4a51131c28c8d8970650fa1c49a89d5844d4a48a48a242c91182728938a30fe42c9788a89f98b2929489d93f49450c4d4509069384b9274bc530d9a7e2348187f12f12e1fc469434449a86f4ac9f) (br 99 (k 8 18 0xa7853aae5acba95f14f2aa27c53ade42c1f4688a1454445352b652444491a520ba58c9d94f29a424ae93903f97508a2349b14e28d2313e2c64249d89f3165d48aa229589a92b22a2851b129182145251491492b269cc988f1e4919250a61f45984e4958a5a6a4ec2ca2256c929491824e86095924a444a714f17627c3c9252364ac4685109f48ca145c02a15c4193e182729490e51045c49496b2d25348a89d91525288949129292445354ac2563a5352b2494a48bb1941f4ac83c84f0fa28c1988f22a4f8b33451f10909f27e2753512926a7285189b18426c749992ba4944e915252234c114d3325744e44689d4d4a115517627e9a90934527) (k 8 19 0xc38972ce2525652714b1224544bca487d1464b884a4e6888a945252524939354ac19c4e53f18227e304450612221044294914227248a06344468bb1ca10e1cc818a4a5e24e4fc8f16f2c63049f86713a13c244b9a4a6844694312516d53c831630a24bc8591508d1261f4a15245311107d0fe24c888c12ec93a5608d2924b84689125e5d9273449f45c2ec979730c125646c229662724ace513e0e50b240c3956f11a27c8a922122608959090724a4a149c2ec729292220e652c938e524640c1cc3f90327d2b47ca7))))
(br 133
(br 89 (k 6 13 0x9f47c5089114e45c25cb584e95545d3f0a792e2344c8870e62444f88f1310e23444890a2852717b2fe2dc1cc4b06510a524689ca45cc7) (br 104 (k 7 12 0x2287926226a4685d91f11f23c3c85110e5189388f26a4ec49c8a8454fc9b1322ca4545d8e513512228d3b071132234978bb17d21212c37b1a5951f1264f84f8d307d13e5189592129217c3088f0ad2149a8fe10a1846087911f132454a324cb712f28655c9a94927626507) (br 114 (k 7 17 0x9f94f2965349793510623c4b8e90fa23e3a49322e05d214498a293510a3891758424c478632924ec4384916e1230e4b094f2b25e447ca4a52428948a49292747905192625c7102f23e5549596d1f445c6b8931431261269ab3a6149d94918510a525291495e4691550425cc4d8692b25e40d2309591e414c7d1752113b09e2b2c689d2444844f8a7136184328b0893242564ad132244c1) (k 8 18 0x49ca5837a76524498468930ca2645b92e07f14e9f9630790ba48c4b87f49cc11232b224c484b788f26a8f94b0c124223ca589a9425952722e5d83588386083f0d649d2b05d15a2dd211590ba26448a6a8f84540ea0e2dc9328c27c838a129615a564aa95722a2853f2560ba4fc9295952427cc6959072454308a70b213e6b85ba569d89f89f8992be52d1f056a7e1645b92b0b748435c95a6a9d8851630f2484b085096323e1449f17635cada92948329491454ac2b49098d2aa1648f8531425ac4d94911f27695a7e16e1949582c94527e50a4e35d311852922ec9089fa763324c4508a327e4849d8b289d5242ec47ae62b51f424c7))))
(br 148
(br 89 (k 7 16 0x13b49c888729212722429396e22a214484e5262524889de27c58c5b86513e1ecb984b93f29646caf8632921bc4187313e95a3e0c123e32825d1f10a3045b92f2363ad2b29c16e418c112e1824f89c92f16e16e49c4f88f47c4d8a23f8494eb2360a746c9f89f47c4e45387f3bc93) (br 114 (k 7 16 0x10e31c6b9272364d45a4a194f12647c47c6388f1592b612c918bb12647c855f5211272460fa1e42989b14e524df8ad51442a621ae23c4d89f23e25c428e230424c9c85ac6394f26a5653b2f22fa2b51f18510e5644789312e35c4fa929086396b276126918d724e9884998234846d611765242dc35c930935253118228899) (br 119 (k 8 17 0x48cb786f2be2224d49096e27652c5190e0de32e10c8f8a321c398b229e4ec51832a4e1461f45b97327623c42869af22ca7213616c4251123e0de50c8a90a264ad1210de23c518b735c3ac9d8690992469393e11a2dc8493b14514226c4c88715c5ac698b70f448c848d32ca12c2c82c942276424ac92f2ce50c4ca229c82648888d4ac9386535c1e44289b10e0f621c8f91110a2284291a264ad12723e2849f29c47c27c5114b23e15da113214e35c9789f5247f0be94f28c5693b14229c4bc9d8908790ca1849894e22254c9d92f29e439a62dc34c2dd393ac56ccd9531422b428c3c987142538b713c4f9261ae27c3f88d12626aaf8848a10a1242b38d7126978158412424d4a48c747c6849a91f49cbb) (br 99 (k 8 16 0x12b2d61ac9d8850a110aaf8990be93e58d490d3236ad89a92b24246c5ad3f35c4fc9595316e48c53c9ca6a5145ac5b92313f4d53b10a0f22364fcb19a95845f52113ea4a0e08230630507041a6a4fca110a9384b83e89712c514b19062962dcd789720e49c9f12126a56a3e0418ce27c608a31322352b08326c214889590b6264ad13f2da5644848da922c23053b41c2144244295a2c227c608ad2428393149c4fc5244f95f2969589d9352b51f29c48c264ac95a154a988d2622ca2648524a57c494b189f524444d724e13e13a25c538850851323ea565644d4ad47c7f12326a26a568468852925650714b10a4849891f49cbb) (k 7 12 0x9390727e1a4a482789735e52c93a3e12b1468f91544459c608289632dc444d71d649c7f14202535c8f86b8fe2da4545b48a87f144a32f627e2be9d92f16e16e20c07a3ea58ca85112e2846089d10712e144b73ac9311110711e1889d95d08a2744c982284a709310707a23c74a3e49cbb)))))
(br 138
(br 104 (k 7 14 0xca25c2b42586f2143e89a9112c627c5b83d041a225248512216e244ad26424e518651442648f93b222484988ef1361de41cad0b70ce3bcaa88515a518911824982899303320e3bc9394613628c4b91720e49c9190a244bb) (br 89 (k 7 14 0x8f10647c988ef12227c5b8cc98526a45d270490a623c5b89f1de7583ac9393116e3f8a1206514274378550921fc4189b5540922753f4e4c71172c64ac6392713a4ec554a28e9574329821d60f44889f935236328779262c63ac9a93b3025e44ad392aa1de49c910ef24e2dc49c334c49d185304991632b64ecaa91f1de12e4e4779d614e47c4198e0791de538eb1260c53109915d2c23a52b30445) (br 99 (k 8 19 0x2293511a16416e5d49c955524228568672fe2346b8a14d53104f8636c44c5392c209647c54c9f1062b49ca6a6651111130425c21c4f8de20e55c9ca6a2729189c93b11a525a10eb276234be875aaa2b49c9354440c4be89d935342524be99135c918729087785b07348464c2c93b24248c4789c8569351ac7b2743a4988652763e83489714623c2749f94b276184ae8e913b2964e511262428428211f44513b0be4d413a2f8e49494ed112624685fc3ea6a564524418854449908f2ca584a28831326082748888511e468959325094e1ae4d45e5392c25544e42c92323e574aab02564b68a487d0a2308569272be25647c4ac435241f5354c41369f89a93926253c9d0fa0624e464ca70b725c4f8338331a64445b95a46a4212b2c24685928a5744c9823f84aca4939484288ba9272a647c9aa6244422228c4d87f3067789f20e28a5651722648c6712b1de48c8f8e90a249c5514546cbb) (br 119 (k 8 17 0x1a65689f1112ed3510a3048990323e10e58c6091748c938889571a645c378eb13e49c6b8438ac95a35c23c590c127c7f1110b227c3791f2ec27c6b8c11391ae5941a68891f45c9d09d11e2b46b89b2ec595276a4490d324626c8f97713e1a63051702b28613c57c3194627cd72ae2ae47cbb17c23c53c9589b0f630447b1611e24c9c93157c4e4c293224428c349990f6304c28c287b09230499122574650410b234c9888892108a62c4c49081d29c4d8d22644890abe89a8c10f60e42883d84f14e4989f10e28c24c4383185111a3a4608855844107b1ae214518758a324c4fa9e0c645c818871462144f936264a111110a53c4f91324647c4984f9231264e45384f3acb7) (k 8 13 0x13a35ca48a712647c41c45c8f98223e23e60a962849714b10e25c4984c4438a24d4d720e5189093512125c24c911421424845389d41ceb17d1262345088f1822425247497347c2844991f2c6839761765746092b2420fa154a12ca2429da4e27623c9c95f07313a1fd4f0908092745d8c145c274568bb10e28491a3e2aa4c48d9350fe53c908bb09f14e34c3085153b2fa488489422ec61cb19591824ec14e4789f6ed210e946d170a704e45c908ad0960e51f18d03)))))
(br 143 (br 78 (k 8 22 0x17648c6389f16e03960c5b8d30f62441a4438b705bb5e2649f1062446553c1a46085b861182228508a295766c49a6a0c210c48873276728778730b749cb790316314660cd899b25e5544997d16ea28638232de58d5327ecc8be92710e25c6393b16e18e39434a9e0664fad2958418251321a4cc84f9572f212c378b71449a8932b44ac2dc1996327c54c63966296778488652622ec2092b2965e54d06393f4c45989f2e62b4b2b3212e29eab91b4d5111650e63bc1c45b9991ca48c2144982dc508ae1c44c89a67d454ac264498ef2b50912f2764c49a8b708727c5548d96f2d224cba94d16e208910a31822dc2dc3891a2fa27ca799929a2ce53c4faaa3489d90916627c489994452b09335e214348912b5211110e6104308a124224221851922175276514b288d87b2ae3994e53c4b84b87f2be21c5193531c8b83f89f09f28c509170f6488b74ad4906929a4d507) (br 178 (k 7 16 0xe2264508e92da214234d89a119424c958bb10a688e5424ac86386520634c468bb0e51762183288d176215090511d241ca7942a485189718e2cc1fc248851766888b8c71174fc5bac656413e5189353c0b2a794b302764e09b524644caa9092f2a68ad44442525) (br 48 (k 7 18 0x28a40cab88197d08ab889716e31c428e505113213c651352b42444b9a25a41146889794b2be4ecc794d0ad122b8a62848a28ef18e1fc439030a31221198f09734425c74a0ea484b85d94624c244d120e1ca0424287115a22a4214e2644195520e344214328d12ec1a4288992b57917112653c688b990318e53c688a315a1c4450a114428c3c871039214534639422e224c5d839115211325758d) (k 8 17 0x58c4acae93e2145d9550bb1265c4ae89db3a25eaa8ae8452aa1755948411a194b72b2054be87292b2a61445715a14255c5b8870b712e2841511a498a68870fe1ca3c88509f2345cc9d93f2b652c1c88511a27c652b2206394ad29c484848d12965d8568a785f344664488ad24c53932988518b70a22e653c9791a2642844692641c5384bc249532fa2dd312aa444908ac92723634c498a34d4ad0c111e34e568a7107092428909425d89a9212920b712e17c539355c429c450d2328ad10a728329031de20ca79551a239454c69d0924e214ac8e92964d43a48893553cad0e579)))) (k 7 15 0x2224e4848530ca29a4d5130652c28b93124e2845149896527227254cef40c10a1043293a1f414c9387f14644c609313bc40ca716145ce5057c9096f40cb284788508250a4e1427794915f45cc713518e5944886394625cd1093a722421448d1a24bd07)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).1 (Nat.shiftLeft 1 97), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).1 (Nat.shiftLeft 1 97), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).2).2 (Nat.shiftLeft 1 92)) :=
(br 104
(br 133 (k 8 17 0x49c5651f22e48c9784993e4c44c42ec7f0f22644c44c91534cb70ad1825f4498b71a628c918938a10f23649f8ac9352aa48c908bb28c5b8d341d6109aa8224e9882185a2b249c9ea1209219a8490e14219c4293e06d23c4f93611a2544f5091425245244787926411c4293e19c49c3c9570ee2149b2dc1e4569590ca1743889513b2b22428f89191f27c4c8b71ca479820f210a46847c9d9312144792709a1ca2b43e8ee4c89f90910e212569421424ec9592726cb30671362140a22d84d0fa3943385910a5186914916e1bc3988713522a5f43993e5089a89e83197b4c49aab20674c45acd0a7a8495a358259350de23e5249a9312563225689586b10a4f96e2cc7f12326a1325048391524e4f8e509f2b2454c111529248c9a91723e136509666c83a85120e28ca88b393655c668a592323e4f4909312a261c0464ad27424a112123e23e4c459212284ad2ecc7) (br 108 (br 131 (k 6 12 0x11b23e2f254c9d92f23ea884f97117613e4ec6396348c554ae8bb49d59095b322ecb094506f12e244478a288f28451ade17658ca2af245c4ac3b88f1268da8211b28a2ec5189f12631d2b2762d658c5d91b50515) (br 99 (k 8 17 0x8d9232a25c48f8a0a5622a46c8f92326a0ea524a09ca0962123aa560ba1a48b88f0fe4189f91524e24e4d495afe69c9f16f0fa2461a43e9172824fc8983b88f0ea4d4a0a4e728a09350ce48c3d9110e29583885f2461d43e8889150fabf9a70ce4f93217f0ce4f8a0909246959425784ec5bd230fa4552b1154d48991b2b624623c6142a92a21c4284a9321f44d4849ca16450a3e12326a0cc9f19a9394624624610d592360fa5654928223e48c729351d48b88d85f0572b69391720c4fca093511f44491a5628245c8d9152225448f92b082174368753046681bc9394126a48d2b284b315f1463343e8ab95127a5148990928427c7296f09b0a2ac8aca129388f8ba93e1d43497d246444ac89745cbb) (k 8 17 0x12b2de48c5d8cd07d2562564a8bb14222a52450941276a98e622a5249e8498991224f53513d48d1b14f19a1cc5d8e52764787292b1551ca4c85d942292334bc8bb11725655c3c8a30fa2845d8e6a282585d22a276454751ca2ec1dcab8e528a9a91123c4d44fca29352223ba368f87295d1763342de8b909222478554339172ec4c9930bb3351b4bc2d69f9170951229a84553551458c5d96129e5148f0912862ec47c338bb1cc518cd06719a6148f5641749788f425270911322ec9392b22a47c4d4b88271ca2ec2591125e50c4d52723c0ea55d1f1263983886d12a28a958751062ec4883391e0e64ac4296612650a2e28c9708d22a4acb193b2ca4f4b792307715945ca596747c47c9d94149c4ac699632824eca584d4a28910fe4ac4b94b14c69a3ea989a93f25e21c9383392f16f49d1723c9f))) (br 93 (k 8 17 0x286514be93127a1d49a89894510e11c8392626c1748889b18e46c46c4785d2f65f44d8c70cc2bcd38be10e31c4789f1d44d488931136308639172ce9e92a12626cc10479792065948894611e11e228390c71d447ca093124e5d4a290711e4695a20e1bc4998227c28c9e88d2442a64d490a3e2ce9e96528a34ab226a2621744bab622e4849591b20e33463945042a3e50c4a8c74c5150ac82347c59cef25e9e858ccc94245442aca2a631c08ca2a3e184ad9511452824c458d3514322e4bc8d96d042bc88f8c25944c4479432364bd512843bc46d1720e2a2b692f0958e6989452444952421c5b8970b73626385b98f2361cc63a7a0ca27c3984f85114228c4b88731d2b16b18e52cb38b70b712619cc79214ac899de50c2465b86710e54c4b89197b2ca12e48c8f2b63283b89e94d2f2544b724625d1b4bc2845b93124256c4f4379212462b4959592aa6391b49d09) (br 138 (k 8 15 0xb71461dc4d81f90623c1e49585f0520e44189589f2dc5192a2cc27c33441932194c116b2221d1444249511b45b8478f209211e4fc37887242668d25683b97d12a2b44d8b313e25c6092220e45c2bc9a8d312e3348f2360122d610626c4792a25c668851a5691223325b4bc93d26a16e4d47d1222364fc4793b27a4d54108f1de49c5b85b89f26a63a624c82586388d8732a631c6687d155350de0a131c378cd2cc4c44f92b09213647961236142378552dd491d41a434cad19a184288591222625444189116e28c9909f3362aa1e47d1422444d4a08a09324c4ad095a0e27c4ad17514730b71362cc2c86710a26a4c46992106911710e668d32646095a28c4f91e34e444a78b32466349f9352822564fca7a0e2a65449f856a8a8f91346c93) (br 73 (k 7 16 0x544950fa1343088d0990c25696510912a4f8848ad1324c52b1491322bc3c9590d2488238ef12241c4f89727645c3345448487b2bc4387512e28455c7789714253ca2a2e27c52507196a98e62621dc598838b354c20e349452a210c2bd090691452a25643495e09621c3499a4c95a15a1e4608992062a6214870ee2cc5b9171467285193e478889212924d412cab8750e64b8848849ca0ae57ca594f1325152b15a5b89a92b41d1b) (k 8 18 0xb327e4bc5693d14625c2627291715a5b898a22292144469090ad2a2ac89109916e49c4b91723c55c939171cd451490f24ac3a89a8e50ba0e42587522e4c89107b1351dcb189091145c8f0870e65549587722e11e4d4889172b4ef0b38e65443b93e22265cb388f25d5314922256423cb292e2624d440cd310e3043d88516f16e524608a288524e4c9ca0e226a2dc9e92a9595e2a62bc9396b2424aca28ac97d28a54cb784a88e45c3d84f46923d4f10e28a4f49f96b22e27a25446899444444308494d47307909923447951594ad0252124448b8a495927e3048489a9110ea568889490ba1659314c1646086515a11a1742887d1acb727c4244793515e4ac4ac7288525ca49666384c90914607d0e63052b24e28caf1660791328892126a1a4a295a0ee4d4849272451b))))))
(br 108
(br 89
(br 99 (k 8 16 0x4fc3793906f2a22964ec9c8952aa534928ea38935282212888388a29592464f44a9061d49a8428972264d4aa9234fc9c89395922e272074aa9814d424aac8a2a08579532c647cb693f08312a66436ab24251126449c959412225644181d95910646c6f06f114aa88a93b0ca504848b6a5645c75049c9f90645c9592a00a23c9f8292d25449491f1290ea209ca1b49909907f0b220c4ca5624e54ca691f1d49d3046683386696f1092c21f4424b08832bd2715d29a1749ea3e0ea9a84293b29e574b18cd21247c8ba4695864caf14f056938368951236a41f4428513353f4e4a1) (br 77 (k 0 0 0x0) (br 139 (k 7 16 0x2742749f84ea4e2989f90315e23c54cb08af1d44e8510a126a40c9189a91f2464449d13523c9f5c453cb79270912a65bdbd06727654c2749f61c5144989d29e5644ed2316113a48c4ed4549caf1411265949e8712e2444b08951111226a4b093a4553f4e4264888a114f24441848d4f292b783288329264c8887313a8f828447ac223e23d4f0ee19c9f58c5144bcaf1450f693a5610e0e649c572de24c668668c51821144c92729d1b) (k 8 16 0x14e5743f88988f2529c8cd12b2d61d44f9670934943b85d13948c89ade19a8d8bf92313e14ccb91b2d62c213a489413944e49d8a292960d3512528a46d2b0c11424ac46c95aee4ec1741149913e2525044888f13a7292b5bc2f1552764ac1f4488608510ba6143e91ec18860ea0ea5bc4fa7e4ac628a093a1441442e84e9ca4ac9a9223f87291b13b2ce495410e53044ac8d94211e4ac8d8e51744ac4529d2711b0e633446c6687359c23c8a8cd1323948716b2b25543792b16b28a23c5248897f2565ac5d4fc9711b28a5f49a8a1256938ac8af17f1221d42ea7e40c4f4b6873206438848cb256938a59872063b81b8712124a44387723c9f0a12de1f4609592221ca1892313524e4f8b988f23619a13e50841524ac911174256444ac9823944529d1f))))
(br 93
(br 98 (k 4 9 0x24c888508931228b9232061ae28c539111cc4f929) (br 102 (k 6 12 0x22e256888888510c723e23d0328c4bc9b1412bc514849070be0c6494a89230a24251f0a712e31cbe8852468b85e46385711e5391740c4994222e1cc9388f12e41c91) (k 8 15 0x21614e918930d70c60ae14d451221d4a192f1269a88390928a63c4989392911e24e5151f4d49f04ac929272521cd1f5ac27cb7818a3e44c8492748c46c4f49c94549c6f1271ae5ec4f86714124e2e8c789f0ceca84789f0cea28754d4c708f2260d727260c8f13e9389a9912d648c4f43b93e29c4b8be96b5251f1272a644c4b8494bd0308a9834e4254338af12e18c4891b1063022c235d4927209f15e57d6110b2725052b5144891a1d5350a092b514c393922646c9312b2a62bc938a718e91a2e30a50ca2853a464442bc930932a628a50c499114a49393e122494a69450ea48c2e82093d28a244951450950ea4793e28246c8888f29c4bc899428b8538d722645c4991128229a9791b40c24c5789f0ea4a45cc9195125e504959292c20ee4f8d714626c8d394c1)))
(br 87
(br 114 (k 7 13 0x3293d2122521cc9caa249c468be94d26a3a8bc8c7252424a08d222e28c48c9aa4e4889c92918e2d62e61f55327e25c4793547c4a4a493f2264e4ac8930c727e4e48f1444ac4a449a124d5410a30ee13a4252712e0a21941489726a479224c83888f1261d2614b088f4a424d410a880525215c490821d4a092a25216cb694d28251447c9486d29c348ac91e4c8b188f244c1) (br 99 (k 8 19 0x4f4c084111a5142891721c929270de20e1bc358870410a6514674e41742184b15f20c19ca70a70ce2c61c48d0a237a561060fabf84aa0e19c1f4358871444693e0e221c479390fa20e1dcc79230321048492a4d47510722e5045093528a2a2a48919110e24d48a8a09250f21ec3f91112d2b12926a504369492560fa48c9a9092847512b0a62fe4447f0ea41c4243a942142524959411f49f26423c889172824942ba5087903a0d647c9549c1e8a088f0790f61443486f03a29c8355414d5052712523eae91511f27653c9f90914e5348aa4608a29ca6a229588f9230ea1ac1d4a32fe41c48ca1092afa63c918530fe4193e6085392b0f22561d4418e21441f4388a70ee41c1f52b2921d4991150a748c4392506f14e2348307909614e0ee2591a20d2b284cd05114255c8493b1174443a86f0538d22844ec9596525258cd490729e45c7d1072924d5454e4212508511b91062554149c9d) (k 8 18 0xcd08d11f14e418c10c125e959531cc5bc53ca29494acb1a361421423a91113926a2848d9112448f11b2224a4838570920da1e410c5391a1bca113a2524e46294109d16d45c4793528445cc12a23a8a289d22e4ac48c9e92b0de3583a92729a0724ac0c8a10ea10517304498848451e4349060ca26a4e88f2b254423c9584120e3045d0c5212564a085d1d2349224a8509612ba6bccc96d1a612ca49412561bc24e5fc97943284a087f4d4498a082b9822465089317722e58c83a5625e9aaa620e1bc5088724624e1dc9c8ae23e514a79850ce1fcb793f11f2ce58d11126958ac80f0ee49cb09114d52919f09a2646583e8ce2464bc8f90e2461cc8fa0e12a1092c224a224b83889525645c9a9290a2505272749f)))
(br 81 (br 131 (k 7 16 0x9492309128a234c78c513a13a4944892617447c3792727e17449a564f91b15513e25c428950a12c21d425460aba14233460a4ac791b17d24a5c48a91b1748f8859612a25046693922a144b891f0cd574a4ab24ac2844a8c123e27c5c4b29612be2de5144fa729594f48cc7) (br 99 (k 8 16 0x115292504ac93512529253cd488a94f22244c3a8713343348a88512aaca722165345381dd0b07a19c538de32e29c8487702b0ae4258b2ea2641d41e9153052306f4452b1291321749a88f2c246c9589494111e46c958a223648cc13944ac888992162164784e8950d63e93e2561424548d8be424be911252564264aca6a2744fc6092b129132888ada36a79ae0970f61d52b26a1321743a88488514c4784e9711f49f0c11510aa614514b88fa4252326a72a3e0ca0ba4d52b2c22aa66cc287d16412a2348f25653c4289d35c4ac9f09d0952465545907a3046b8a093e2b89593513509e6b89f26527) (k 7 13 0x4f93528a4ac194438e54a44d4849132745948a96d21224a4a4be8e526abba360ee5642e90313b4d44ac47a2214244494a3627472a9e2222363898f29a2749a84c8c10c126a8d9293941cc7285d26a5149f4bc4e4849292b228a1cc60d1b13a8189a89d27c302284229323144ac849552b248c379391224a94e9389386f26a10e214399274a42348891e26a4ac9d0a89590ee4f44a92228a4d4e529d1f))) (br 83 (br 114 (k 6 13 0x8489491b10423c8d922544194be92f2561048f91b2521b446c9491f0da22e5648f8550824ac5d25446c913042765443c9454d44686f2121149d) (br 99 (k 7 14 0x1f44293a1bc668591392562543b9912aa2aa47c958821aebc8339171035848493a335110d72ce4ec55ca6979444194554990b2668c21451bc9f9070ae27c1843b89f1741ec2293a20c11e3291125226c26c3c9230ba41c9f1252aa4f4a696d28a50484a5620c993044549291724e5144e89383e9454fc4e53d26a4f84c9351350de1784c8826b8af91f26a48c4d49d4aca1) (k 8 17 0x18247c748a284531e9598d24e4e44e49d9450ee276a18932b21a60d22749123628a11e274ac945194d70ee8b88d8c128a28aa686531e0963043d8d72822844893a9592a27a264ac88f08f2b26846289fafa63cc392f0b25153914d27263c9aa5613a4ec4789592a0761949d88f31e4e44ea7e0c65048d95949cd713d2b248c5147706513a26a49d8f2fe18f2969a9111fc534a29350ce26a4451b13a9f9ae1224f4ac8d328a1dd3945c13256447971292aa92b47d030a889924e508958452ba0bc3b8673048388f9274a49f88b9352220744449f90324e19d2b20e4e84c9111821824e8871031a61790723c9f))) (k 7 17 0x12913e49c9f89d11e46c5bc7490907512e9291b08322a4944b8a7a765344a9455f45048d9711748f92b0572364fcad8158d627e174c194f22646c5f0958ee15d1f10b0434ac8f92e26d6b09f1369198e24a27e4ed5122a24e46cbe96b2566392325e18e8fa0613a23c6b91b2465f517))))))
(br 116
(br 98
(k 5 11 0x2cc5789589917617629c45c8392648883a468d849c2a9461d4598958a22ec504992c210529)
(br 96 (br 70 (k 6 11 0xad24a4f42dc5692527a478a312b27e0ee25c9384a1442c69fab2948c7a362124c45b92912e498988988ea4ac4d82a824b02284951228a88f93120e26257472ac225c48c2552b126146728b34a50b) (br 72 (k 6 14 0x5d8831262b44b8b30831422b4958b31233bc8382e8bb21629c9892f20ea889509524e575150b32164ec1a4bb1954504920647ca887524a2162ec2cc4a89f29c83a4614e41c778de478ae86d2aa514728bb2a24251b) (br 80 (k 6 14 0x10318e0b43889323e2b4209953025142ec27c268611248b95323631c1d4a78838c71de378b723c3d88387591b45c931b41bc8484b0f620e45c9305d92b24c695744ac8a84992b154848959090bb46c638ba1d495) (k 8 18 0x1714a4d08b72a23c841cdca2a2c8858931c454c6384f83d4a4d0a560c62dc5a52b2065d8308c0aa24ac46c9392b504124a891b2e24ad15049aa61c430a622e828c9d8cb15e24c958bb4a40fe9496d0aa2ec95a2a1844fc9593b1962bc4996d0652ec252a090b5e456c8f8c24559d2a22ae2bc41c0c926252534a0951564151441cc4b8b316e17c24c65a5254c3628a8eb31c538454c725233a20ca894d2aa5e4a0ab20c91b1d44aca285dab650485a1214e4a49d83913b1ec2890b0c60d22eca88490721441b8de252144378818ac92921250498b3618d7103b8511bd991d442c538f20f23943690b0690ee3784b15915e63cbe83484d2a22bc4505a1d47f27c144378790ea4ec858b306d0a21d49f20c18e9890911f0ea18c1d4ab93b1242c9031145785d86383240c578a24a852c8aa765948193620653c5995325641c54c8d9152b22551724cad)))) (br 80 (br 133 (k 4 10 0x28a4bcbb25626a23ca492f1075448f90927c59917) (br 73 (k 5 11 0x979de41c9590913544c47d0323611e41c4f8a72522dc8b91b12e758778ad25653c4a90712e2dca3) (k 8 16 0x2e225c2a863861012254188fa23c3bc46cb32443489588493d2c69389f1672b64f44198f2de45493a0e27a25c20c6310a1d44f85113528a27d490974251f0270de0ee49c639de26a15c3387720e5183b92f1de49c8386727c2544f87d10a1bcaf1cc49ca08349252122b48388490748c5052766c5f45bb0226a1a44f8911490d2184489091d41dc4f8690691d495534514a488496522a19c690de2141bd0325e2124f85e4787792f23e2bc31da508311e2143a8c75e441ca293511f2ce18d5b2820862544f8af49d634a4424a092905d26a8f83795e0324d49182f24e23c48c9541c97a365d89492326a454a0821d291f45448a90722ec084b87b0ee1f442877906a290913d1463ac9c92229a19c2be584585394ec5153f41c4887727c49c424c29292368f8939292361dd6109798f12f06291a062dc9aa7a13e0ce6392f23612a2bc4fa4e3ad072eca7))) (k 8 15 0x14e4a44993921225242c8a88d6144553522e2364d424c5393b4f445c72a162e22544993b4a54115914e55c5793d25213e1bc5784f92627a3324f4b19296c55947c2543089f1d619c9f92b2063952713b2521d52f4c414483894a8227c988478b70c21048d9171fc47c2098f0fe4fc3a90908f8c620607a10430a3e3f89f93b24649c849a529d31282144c711520616e24c538be8d2104329290a2989412bc9911f0923944549388f58c5990b11f166454859531044d447ccd90b4c45147290b0ee2156118422e3950b1447908724624c858728ef2760ee3bc7291e54c23c819172a6584248ef4546905786520ea28838af54c9911a12a454938b312645c5390746c91))))
(br 96
(br 132
(br 93 (k 7 13 0x578a595328a2bd1f24e14b28a29c50a3e49c9f1a1316444579271bd29a54d1f08f13a4a4b089b2164fa4213a4bc939430e659463cb5ab644c4f4b597f28223c8992b16e54caf13d13a504a989e91311eb7a22222174ac9272d62d62969ea5225ea295347cef) (br 133 (k 7 14 0x35cb089b0d714649d2b0478a725248d1f25e9f8c285316e26c29c6b95712e49d2b0a715a5bc5bd2725e24caba7e4a8538b70a7256939662ae23c4a89712b4ec1d42b89912a25c5384f89513225d2b08d2b415a4689912e29c958d29387f12315f2ba48d2b13f3025ac1c8a28a70ea185232b51f13129a5148997d35cc7) (k 8 17 0x18e48c958b707b0de49c3992315a20c478c29414844a94218e888cb0ad0c2274b28a11960fe1043a8938d72564e8959423483b89b24e614208d7264a709b12a2b44bc4b9ae49893894a7e5146393b13b16e445552361324448d96631e9584fcaaa22284978d701cc978b712ecca22284590752a631c9f8a12546593a2ba25c568978612a65bc4b8d32ae6b9269e89198524244428a1dc9095a4692b0c892324e5989392f28a578938af28a185d52542cc5792229a52ca28cb25e4f8991462fe31c5192e2625145152b09f14518e2484191e4682e94513e4ac479325b8195731672ba6148d88da7e9e85b92331e958368951461ec4188f1225694e14e1fc4b95323612b15a27c9d98e28c4ba2208e3bc16c518c252c6587312eb58958a712a23c3d8751425b89589d94d3023089f8fe1cc51a464e85b853a5614e1dc5b8ad2565985b8ad2561cc9f24d1f)))
(br 148 (br 114 (k 7 16 0x1230e6614b58a312e1441d43587318e28c2d8cb0d28586111f2625846b8832ec4d86b87324c59c4f9850de49c27c658d727628c4188f42c4bc9088f9de23e478d71465d89b14e14e4995a16e48432c8fa162422ba66cc2a3e5d8931950f2216388932b2288a713d1d32461e5311d49510b16e52c308a72d60649d84a92315e2343f88256447c930931a499) (br 144 (k 8 15 0x13b15e32c4bc3684991aae838893504584388a113a3ac1ac8391f2221344e8bc9610e22343c906b184a91122a5042744535c50ca789d0aea4624c8d28234b2a2224ec8f8931c5126288cd8eb0ce25cb589313b2d697849869366a09791d4284388751761de31c4d87b0fe29c51ad614e2ec8392748c1fca19151768888386b24cad12f08a1fc2b89314e2b4148bb09211f24e3f92b14224c352958a89ae228aa4aada22a61465888af2136388538752fa1fc5189b0e20c8410d724c58ca188f8dc8f20e4711271aebc92a08223e3f9791261268a8752ba4684696324641c499112ed59) (br 119 (k 7 15 0x4e91f2222dc5383f93613a1a4759231422bc1e9155c423c418790b6104a2823ca28da1c43a88a2d648c8892a14e274a78a7945255710a727e2758d111454ad03994e27e52c5b94503a812d493a50412c378771c52b17924a4549389d0fe6b89e9312562e64ad252b2514578a28d30691425389d0de30a4ac9e96e8f91511f49cbb) (br 89 (k 6 13 0x7715e2825387f2222165696314b0e62dc4b8af14e24c2743b8b758c1dc5b93e04511a3f83a93a2bc4989f2b51f0eb15e16e024a71261d6444a993f27c56a5e10b13a2853f04b27c918b711b2462dc8aac629d27) (k 8 16 0xa715e216498991312ca2ba5c4b693d2628f8995649184a88d2c62751111f09d3529f89fb322fa0a4888791072fa2dc8887919424c9d5c4284b483d181585850932222dc1243c8752855d13f14247c388229a9154574a796907113a08a6a4468922ab022762165ccb898113a5091f05103238a8a1ae14e9f95f22a52d312552b0a70ea25c604950311065ecaf87329e14612a538971bd6b053ae633a099604a7a7a838b794f27e93a4611e6144a95d29e2c6274a7ad611a5744a83994f0e55905720e49d234ec5749f8452560b65e49394e1c4b195e2c64ac539310a70664ec4c5512ce0ea29c4ac614fc28c538a1362aea4624e52c3890b11e4fcb189713228c29c919af0ea4fab28f83a841a761dc5784f8290824c45089d03d1061dd2b47c57447d630fe2bc4191513a9396e2624fc959151ae2ba4fc9594e58c1543489913127658c95a3e4e83d444c7))))) (br 76 (k 8 17 0x23c5b8c72b2274a98950cd2763943495909520e23c898571664944e9268584a89f27656448a2a18e4ecac85644f92f11e5b8a315527a4ac8d94e24d1f16301927c4892b454554c8979275111230ce5bc3693f11e5141d4ab8b71262d25546b8da4e88187714e55c9591116e2225149f95366c4fc818cd0ca54d5912604a2565149f9532c61d959126368518b714511e5389f92b2a64992a6b51f041ab227c58d1112610627c5b8af28a4aca98bc8b70ea564c7255150c71152849d89312b27624d3f42d31) (br 60 (k 8 16 0x1450ad18e4ac48d450ad3322a607856ad21a411a2b4c75647f13f2a61cc959268f84794528644c5b8d724e1de13e3bd532c22c2268695651512b28a5e50b0b727669c398cb13e41c538ad0b314215e3faa615a544238af27e1744f92b14e4ecc717912258d1b0ad20e2845189f0ad2ae32c50ac21694ec5092b31d0b029c3a92e32c5691e12e50cb891724632c48d535e51548428c5688a92629c25c4989f0e635d530a72d24fc4992b19a2451b0a595a4ac174a731d11) (k 8 16 0x6f2864c43a8839265146d4b291b28a45c88a3e26c584bc87797639447c9d92b24e988714f41ec3f96b12615a24cb294d1768893a0be1549e85120e2422760629893d47c29c3595f40c15498a2263812e2c61047f4544996641d531071ae2624fc9e94122213e4447f0ee638258731264fc2289899a4442891e5685d8ad1ae06642c3f91e29c9128a23e282b296113b4f4282b29610a71269e8e642c2824c4a731c5048992722e48c7783985da461b485a4227c66c399263a8858e25142ec368e50650655049eaf21c41b48592713f0af2b48595b484a0ac20ef13e1c51720e35c4b88f97916127e47c9895b4843891e39553002a4239459c664bca42504ae86d1ca57897136639452341d4585411ca444484a09852ba8a8d894130a57427c2ec8f4f438aa6514911a559)))))
(br 76
(br 131 (k 0 0 0x0) (br 132 (br 114 (k 6 11 0x2444b89311e5789f14608247c3096e2a25388596b27a24ca593925228a4e4948c204b2b2665272b654424c9d8b728a9491b5045648f923244ad) (br 99 (k 7 15 0x1a727e48c9593113e5145b8b39a725627c988b7246c09270af16e5242bc95b0a5643899a1444fca493129a284958ab94d2624949f91b24e4ac2ea7a4a45994e16e23c2b45bade19cac8a29312b25384789514e1c4ac85114527eab9411fc29d4942c1441ec438b32ca29c5b1ae2fa3484e4a997d2d25351124e504166888a715a36b3209f12e35d3d2e64e54913f2722bca493d6149d) (k 8 16 0x698eb15e42c3145789d29628d1f24e2221221dca314225c758af4fc23e27c538d31d614e284af11f49d2b25424cc68a71422b424c4a8a74a45144f54908629cb72160e648c4f85091112646c488ad13e5796347c4ac4aa4e598a48452621644f8831263145b8eb24e15a24c4396316e52c519270a31221c4939252a26145b98abe89887f24e23e34c539492621fc93a7a222534a59491a63343f9315f49791e16710e23c4995a27c0b2568831d64e8d71422cc62aa609323e4443895a0825043895e49c758a110a2563aca597718a5649386528c4e4958a71262dc1449c8a30dacc84530a49c9d4a4ef))) (br 98 (k 6 13 0x8b91f16e3324ac5b91f1de34c24a522cc5f4599032564a42dc2d88314e2c6594b9b7a1945f49127a2065cc9e8d2a493a13ea9895) (br 102 (k 6 12 0x236122818959352924c445ca485b2f25398e15a25620c4fc418b7292de8850a24d44d45942ca565398e46d1f) (br 80 (k 5 11 0x9f89e92b10627d1523e5444e4579514a48d8988af23c46c8f9530ae23c93) (k 8 20 0x6b89f13123c1b49a91f25658c9fa5246c2623689888f0821a51506908a2543892916e16e4c49f92f22e3692604126a4ac9fa521dc8191b29caf1552a26a4348b795756464ca5a7e29e9583099316e989350bcb324a44fd3512a21c2ca2a2722ae5453f2f252caa8d497947c958604d29574ed3129cc70d711e29c8d92222a31c9c95b32a50447c978ad2829e9750be97923c2f859195352538d22ea3e8910eb22647c8b84f8ef09f272538a315a2dd3106509f272538d22725347d12f2ea5f48b9222ae5d4ad93917d27e31ca996711323c8b85f3524ac2c89894e348949652825449c8fa27a544911b59914329e4ac9895727e37a27cc889729e8f8b19792aa4c45e4aaaa62448d93f4f427e5693929e4f4a8a5225227c388c728d350b322e47c4190327225610cb985b10629c9c8621064e4b9b7a27e10c2cc4189f47cad97309f2c66a5292729889c87d2f6348779310a747c2ccc9afa4893d5249d))))))
(br 72
(br 132 (k 7 17 0xbb3bc4995712b1264bc4f8b31ca03659c2793f2723bc5989f49c27c43a3e2ecaf18f17642c8f85784d2220e48f29c24c5195735c29c4e94507147c2750b1512c656c6b90b48449c758af27c29c9190b1265989094325649c54c4789d47cef2843948f8af13113b12a164ef1ca9e8a891b0e62ec35d0b27a4695a1ae49c5796f17615e1fc9f09323e598952a60f61c4398bb1a43a8518af23e12c3a89714e48c29cb346cc5) (k 8 18 0x13d11a47c1a44a84923ed397b13e11a56c8a8672cc144a88870725d8a308f25e4c45d91f09f234a715313a23635c4f8bb12429c6b91f13e2ec693142e8479631762361dc30a3e4bca88c5146668478a72fa334628b393d2fa2aaa88a72764bc4d49e98d2e259cbea2e4ea7212e35c4f8288539032a26691eac82bc8b89797624c8f8b312f19a47c7594e8d89f0730de3bc4f8a723c2ec4789791f10e27abd8bb2bc23ca72742cc29c8a98321641c45c7786f14641d631ae11a5d93a2061cc5395116d2ec2bc3a98a8d877853a220ba29c8fafa47a4214d05e4bc8f14e3142fa544ef13b29c9d16324641c9795314f14f23cad9070fa54c35c839832be54cc38af07909e18440c98b722ccb893ab08b5a925051518a90a7250945))
(br 132 (br 89 (k 6 13 0x3bcbe8978ef1649392112a18e1bc5ba7a0768f87791f2c62725b8c71442dc2c91a25e4fc4b8730c711a568cd13e8585789712a25248c5ba723ac6389c8c72344f94e1d633493) (br 119 (k 7 15 0x4845ad270ad0ee5144bd1354495817921286504759270d725e4443796b2869587592b08f1462151116e5388894506d2a26152f27649c0b99d11125652ca196b16e90895274604a995d2de1d661cbb1b54bc9d9269485d9531262525149d14531a61494863945252958a294e24c7715a8f88f95725e1ec19c3d88712b1261cc3a9760ea51a520e224c518b7274c5) (k 8 14 0x11b13a13a514275292bc2ec9490b35c2dc8589731e1c51f0af23e2752713128258c1a42e92709328cd716312e298858c291f32248c9fa522752b4841dc15e47d2b0d25d8970491762b8d712b24e19c1b4a98871532eca295e2b4758d71cc47c8f27c57cab84b27e2826643695a35c26c4397d11e27c27c4688f15728a8f9492dc6b19d2de46c858970b727e42c9592149c6b85b92347c9d12b0ee6349c89512b46cbf8129463ac1ae4689f0f21d42e90b19c4e48f29c1745249e89e29c5152b13906929a56d3d15d13e2544795f505272ecc7))) (br 136 (k 8 19 0x18a2142a85d92f22e234cc99a2743088a88d12b10a0b4610ba9883bc9a91b1ae31d6325e3ac66863a6227c658c296d18e044b0866af222e31ca699d2fa4ea421d62744c48f93d2ec028c23489a88f24255c8d890ab65bca892f0b18af3345b97709f2569a92f47c47c57a6211f0b26a52b2ca1a44bc9897632c9d02119a164d489d314491492562144786689724c5943e89fa625ec9d12b18e6a4978cd0c72868b97625e53c29e63863af2535314f4334c54e45c4149990bb2c2a893d0bb1ae32a594b8b7a3e85919322a28c498eb09f0ae47cbb18eb68248594c43ac578578aa31c31c568bb2c6254a493a12e1de4bc6b8672ec4908f9312ec3bcad18448c53dbd2769c8d218e53cb193f13a2bc2546b96312629c7d0c727a124c69994c48d4a44a46389c90647c23cd713e06d12a4e89f2bc5689e9772764c431cd711e1644f97927223654c9317479) (br 156 (k 7 13 0x50c9196f20e306b192f2a6314c387927e2864c415c989a913f20e48ca1a6ab08b5a922a64ac918cd3520e4988a796b525b907599a25657ca995b60498ae22765e4a1a828a8bc95d28253c5f53b19630661cb19231ae41cae9411f44edbd14b29e2bc838b095327652d352fa123614be8a224649c8d60529) (br 164 (k 8 15 0xb212c5d4399852fa10c258690a46046698a16e0a25d4ce93a58441d53454604454538c75b44fcb798316f30e9d95d5ac46c7587312e41c3c86924c30e2bafa9484f8b725e41ca797b2ae8583e8be95e5b48a88f9154c46691b11f20e45c75b365d840c8d8c719627c2eafa28c4a4538ad9512ae54c5456d0ba4a4bb24c1b42a87910a274988274778bb4a4510921744789f2dcd70af0d718e5d8c510b0724543ac518c72c23153b11550441ca087d1ae1d447d6d4a453c4ac9d90b31d312dc61cc794f2ae29e46c9496e252674c38a892925466a0e1074546290b4fc454ef5ad63) (k 8 17 0x15a31c4f8730ef1ae49d9b12e31253cae8395b423c5191b18e2e88f88312e31c4f8a71ae24c858d214e2bc518a095112424c53c9d13f2c227c5d9510a47512b0c714e27c7592b4fc5785795d53ca08d22862eca587794b2a6b08a7aba505950b58a710a31c8589317656d410a0a4e24c6ba8627e4ac5da5eb68758c713a2829f9870af13a28cad24e256b18a78c70d25b4be89713e6ba7613e4ec624b5ac62ec27c58c9da56634544d996b5b4bcaba2e225c5d9272f25753547c2344f8ad12715a599961ae56ca983497d2d65854b2e224e53cb68ef15d2da3bc4b12729e2744696e24d4109315e54c5d94b0ef24e2b45d9612353560529)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 103)).2 (Nat.shiftLeft 1 97)) :=
(br 104
(br 92
(br 123 (k 8 16 0x2d25c44f88933a554bc84995a28e27c569552f25c446a460871662e2bca5e57cac84f830893112959792c6d793b08611a10c97a2e25e184bc93346c16c5189f09a2142344b89311215e25c4b2761a529a58c8927d1f2f284a9226627652d1f24e0853941c854a4642c93af212e28c1a628d772969790b24e126214a490b24ebc8c2988aa89d9771662b89d94727c8589d84347c27651c9f14f29252cbda169891b24649d151150ca4c4aa8448ba23413b24c2d8af4ac235b91ca1c82e88d10a4ecbc93156521) (k 8 19 0x2f21ec958bc8ad23408612ca3a925548895915ab289897925e184568a49932ae52caa91128e44cb195915ab28fe13529a9795928a2c612619c908af1492644b4ac8912b11a25c568af08644c444a49124ec234459070a32aa2b4a3a5e1ec934cc1462b4a5a62264ab9351314bc839170891662b52142c2ee4443f9314ac5692110b01e5845791b23e4d4889210f68b8214832422b507454634bc94d26e4c42bd5724218451c4689f06112e978a49595953319115a5742588884b15ab28af9330af2625a4909111f44b8ad1522049f45447c9985489712612e52d2b0f60f64ad330932464d4999452268a93e2c6296454549872de4cc4993e214454a488512644c9d92325655c99916a39127782e84b9131662b48d0d31324dc5692759418c3d93e1062cc4f9134542a45691310e1bc4d89d96522a14c9f11e2424c4429490f62cc7f42cc7))
(br 87 (br 99 (k 6 13 0x10a2648b9132d622c3d84aca293545c8391b12b11b1d58321207a1320ea5643e8ef26c3787b15c54a461ca519ee1161fc7b8a309f2761ec919132a515) (br 141 (k 7 14 0x15a2642ed2325634c938a30932261467b93d2662263dc2b9452545087d17926644c1751527a5488a95527a4cc5da921ee45c9a93724e0cc519130ce58c9950463cbd8d31490623dc448918ee554484a4ace45cbb15d2aa4d45d94529a28c20cb694f1467b85254528228cb68f74f52b4bc10a334549061d42a4ad1a64247b) (k 8 15 0xb89631064ac1e41e9120f6544c482d0f24c4c119a1f45c49992b2da12620c44963524989522b427c778491ee10e504109122887288b1c507e4984f8bc92f544ac8ad1ca4c4d32642242243c8958ad5149309f11315a1fca4a2a394cb0c12ee514aa8888932269e891aa20a624cae9155245697628c2545193124651448d332a247c47c4584b1331d4218ad58c44c918950ea1fc569963941bc4b8751452543e8cd08922a06648d21262548c095122e124988cd524bb1953709b0f60d645c8a95a3945d92f0e515a3dc1742b92f07f2ca3bc6084528a199232ed330424ef2b457c8a8ef26e47c919172ec48cc79171327292627663c979a62be4448a9231761262ec5494145c4592f20c8f))) (br 77 (k 8 18 0x11729210aac90916510a564a492722e5d8890e5262524848850ef112564a495722e5fc4386d13e16cbb24c25c4f8e50cd24c448919764248f0449115643049d8e510653c4acef424335490c129222a45cef1172c65d89723d6103186719a10a28440911292449131231de4bc8884b8a124e334811472c648c8f424bb4dc2642d8670f22564bc478ad2142252711114d11251c91a122e24ac3b96728a3dcb6a9228a3dc9383311645c9191e5da3609e23c4f8a78a325645d211792b227d2323606b2464fa162621f42cc919ee28c42c51a9218435a2a2ca4548989194910a4f88f2ecc7) (br 102 (k 8 19 0xa7945106484778cb16515a12ca085f2269b92b09aa622a4ac849a6e12642454a3631c2f624c97102264638698c10c7265471d45dca28549313bc598c74ac28ab29772b51f12b28a20c8d8698998d31263a92b2122c246cc125c53c8b8d32b641c9d92326249c46cb29411a6b191f1172822825b4c698146c9889198e9593213223e4bc8d8cb1269a89596118e1ecb8a62424ad0ad18e4d44481c89315a4acb891f0c28d9527b88d85726e31c22c4988d8c7126aa8ea07e24649d652224189b91b18e20c889314ac2224c4a29370ce4c8812566086083f08a47c4984987914518e2889920c4ec8fa565488893111e4dc4083f9111a6a08a883f88319c288658f63c84c95256a2a26e2b4448a31522641ec598ad0772645198e858888830c72b22c839126236212504932244cc518812261044994909999628c46c3a88124c8925c234134a09120ee24c8888328cc10a2aca21c85846d2f216848512b4bb) (br 67 (k 7 14 0x32c448638831465d8599ee19628c564bb1ee1ee72854a56988859413324542a4a0a6e3dc44a42142224518c7176b081ecb32ae4ac60454856a3e51c919ee15a1bc3a8950fe5d87b9232c634c51a160f62248f8cb1ca2cc498851232ec6991e12e31c8f89531e2ec2289396318e2cc4195a22c8142428c4c8d30ad0a34dcb08ca2a44545d822c5d92355c1e4651324551f11553c418ef31d13) (k 8 14 0x7f2ec8f8890f62cc4989704baa224c574a29512243a90218b26e5dc95a5e2425151f24e32d1b1212364ac9391f04fa3e484f708d42c544b28fe0c23a98e0bb0fe8588d09318e25c51a6e18e4dc23451a46a288f0790c22f64ecc70f64dcab81c94f48c908a391f11f1711fc671068daa20fe444478310d323e4cc972362847525422c2d8bb14230a2e85d92307211e8d9122e24ec4783f88f2661154524eb29521322621144c8ca2ca2a25049a9761751324f86f0fe858418a91428a98e22224c85915099152425852629b83a88331242449858c8491222a549768d859c85a125c48a87958513))))))
(br 92
(br 107
(br 133 (k 6 15 0x3046693122a1848996310613c4788514f11a2648b85f25e1e44e84c8790ca4588f0478814ec9796f16c3948534c508668c111744d27) (br 114 (k 5 11 0x46c5189309c86124cbb87f13a2bc2bc9c94724e4dd0913246d29) (br 119 (k 7 17 0x13b2424548b8ad26e2224c8a395d00e67c9f05927645c4293a4bc48462899334315630c544ca5861cb79352e668ca694f17309ea38f62ea4a44e98727c68cb2a6e2ba2144e9474bc89827443a5622a5949790aa58628454c198a9591310a27450ac6518c9813d6f326519571611161e495ac65ac2b21ec1c87928c24c512ca629132762be60c989211452e65aca34a4af) (k 8 17 0xa71a61464983f0b62b45087f0a71a616c50893454628594a718a4dc9792145c4ec6988d132314b186f0fe11a34c9311515a1f46989d27255c4c88d0eb0ae234498d32ae8886f57c314608850a21f43f89915f26e55c932bc34c5789314e31431430a728b8408ad13a23c23c408af0d629d774848b13b0ca49c8b91114722e4549d8c109324e4ec60899142319133ac1ac4c8512720a21746093924c27624c288a608b2762043c8eb4447d454554a787b27616ca592124e629461291824991322e49c9093a2de144608a10a49351444e899106242574934a44eca7835a42564608275a51823c8314a78ad1822749a8a62888d14244d152bc9f))))
(br 105
(br 87 (k 5 7 0xae1ec478bb93111a4e8639331330ba9091713272889) (br 114 (k 7 13 0x27246c948b093522e424ac98d16515a5dca79092c651c5cca78568eb28e21c935c4b0a524089787b22e41c23e948f21f44e84a4790fa12ebb87e2762d83e89d4e5210a28971261fd2b17b0f2214409632765694f17710a1fc3d97929e4a463a1248531) (k 8 20 0x4685384ba2216d2f053c9312f292644b891a1752916447c8d90b0ae0ec3187b07e2165196333623c5388d20c11e3c8cd112568b68633361129a87b2764bc47c9a92f3a44bc538ad485170ad0ce15a25d9b19b14e25812c1d87e20d8b0fe0b61bc3387f29664c41a9e0fe18d632760a61bc3f83193b47cf70af9d24e50713514924a4ec8f971182498b284493557d1116129e9ca2e0aa1e44687d03089d47c5b04713b15a8f87f24c4ec448470f62768b9394452111f1064e48f22c4249891724219c2744b85f0d628d2b10611e53c2b85692111e8f89084b2c24aca28c12753b08127210255c9d88588591f29ebda929890a28e5bc2f88f0b21828f8ac9312523228f8fe8898e23e4542042b9492224b88f11a4e4214a490b2aa4cc8b84c9b72de3269d87f0ca5c4cfa3e5381e44688b0fa53d2b12f2c220c852c64e4f704c90a16c6088f9334449d92107912f2144b17122e3dd39274b3)))
(br 99 (br 133 (k 6 13 0x728851711023946087293a41c6284747c41c408650c12e21824e8c520e8f93e15a4a46695909f1469889490a48447ca1136918524a6a3e12c1fc94921394b30ad21228513) (br 98 (k 7 12 0x42450a92304a68a5a522924a5111110c2584b88af2ba9c853d2b24620c47c57a4a07e1853911453c948284338b330e2bc258ae95aee06714620c329321542e82e8a31f41bc9d85f1361ac3f8671131362a9022849f0af13625c12c4f9390a24e82d8610a23e84d8972047b) (br 123 (k 7 16 0xe52e619c5785782c95f0ce5189b48c598a295d3265cca494b1062e24ace515a2e25652312316628c4e95528e84826ca10fe5c457a7228a5345793910a5644559448c4c89d11e63c0f24585d1362646087f0510fe3042e9065788a9312c62a4a583285d20d1f0358eb1f4a127c47c5792108626c3f8e185b0962844845f03794f1829d89f31617c4d83789f0be26d2315c4ac6b20c21c9c84b11e10a4189b2cc8d) (k 8 16 0x30e514579711824445084f9651824c8428a90ef1645989f2344ec3e8a10be2bc51c9b07d13222c4ec90a46518b322612c1ec748888c10b65188d2264f88986110a56a2a12e23c3587d13e28cc78ad06309c44c91830b122854516511aad85985f0d6264479073051f1111420ce27c3591a22c4c89391315a13241c5141292524eb28209070464ac74a522224844c95a4687492510711a6e42e8994a49f08109d2be2b88991a48c6686122c27c4e84e83b1ca164478ad13e918f60ca08525610a1f4a10ba4191a13a3947b2cd1f13926e47c5788f12110214c17c408ce1444f8f618f2b622cba94b53c4ad65272132304a38ad16549c4b8ae0fa2bc2d93e28e47cd281e8a22652320c22c9c93144c194aa8670f64e4b34547f)))) (br 98 (k 8 18 0x23e284b092b09919a2044f926272444b08870f2598409131211324ac8f8cd1022cc89a962ca4a49093908124224c9f4cc8b05108721222c9d13925622c43932242449131231152564f867242b189492114919a4bd2b1128f89792609e24c28899284a305709644c8b8499165dc454909331821743d8511150a2092909711f428c499710a24e8a127caf08f85d256554a69332e22742d83387f1164093e11653d0b0891469787789f28422c598ef0392e24cc978a1485090a10c20aa5bcd083125e274b88790b6184451322cd393dc4942b9392421023d8b29371821fc839173122925742783d2e23044a477949212b2a5e1de4a49791751c9c92609724c2889905528e408c113a5086088b13a1f4288a12bceb) (br 102 (k 7 16 0x2bcc48ad2ca47ca385688b0c225c4692f2ca998a31152662b4b1947272448469152ae24c8f8671330ce518ad29c2349c91113727229ca485911a5dc979652229989d9211022764e49091a5dcb28599630962b511454eb1062961fc429612762bc2a45991f524a68ef1990c2454548a391a5c42ee8aa9228e48cef4c4524d69892e29c9173dc53c8a94d28a45d0b) (br 114 (k 7 16 0x7587594528e48c939371de47d290ef2461842989b24e9884d91f48411b25e48cad94724c8fa522563bc918830a626c53a62484791792365148f9322bc3bc538792ba2a42686124608a2044bd2924212e264909de3a51f15e328a1) (k 8 18 0x5c424c9d2c22bc204448612965754514f2765341589996f42c8a86113a988c79692665cc26cbb82f52c8596315d262a289d09313a5489897709d0fea79452ba59a5225e15e4c4998452ae42d2b29a25255c408590c65344f82e96113a4a5634ed2108f89b4ec4ea2e14e4cc9b8e9123266514b9a5225e9887b89295529a55ca28e926248c9324e9d8598598931321e49393e5084949b9451d24c4329232a44595e444274aa94d24e52cb78af98f4cc8885e4b6a5248c508f720e49c9f4843a488a2e7585984e93148c4cd211212523dc22cb787914e55c4687b29625c99a5629a22c269122cd1f12b14730a0b22249d14e5195709d242574469d625d1109d14e23ca114d2761ec4cca28999454548fa562762344ec4684b4acf72bcef)))))))
(br 116
(br 96 (k 8 16 0x24e22c44c959762a43bca708d29e28c45caa8ea29e31497a5615249c5391727c7285989494e12a6292316d3b04491e2345383a9412e2254548bb2746394227a4dcc092924641c72823ca718a8b85724c4ac4792f2e648ca793312b18a27c3583f11e3bc93a7622445c598ef1121844189f17642c3bc468b322e31d5d1ca508478b31ca41c274729764993647c20c9485711e5c4aa88991f13e20cbb1270894a44cc94a6e1764cc93937212248934ac27c778a914241c468933943ad1713128a41c8991728222a44c8b1d61ec424c531caf) (br 105 (k 6 15 0x4f8cb24a25c3087f20e4cc978b312513e4bd1713d394898208bb1ca224af07f25e44c1442747912b2248b95e204ad) (br 98 (k 6 12 0x28c891321461944e89484113a4ca8229232c4bc8a93b24644c254a098e26d5115d29231d611842cc31c8b89312e1d49184b9810fa12910ec0830a822c8754ac454918c719658cbb3ac20c5d89f26c126a091544c81) (br 101 (k 7 13 0x7593322610e22649d1531c5cc31c8988247c31c4f87f11e7597625245427cbb22e5788b8552124484a89f07d1e41fc468971765094915e2161049b9270988632f69390e24e4c4849d62bce51122cc22a23caa89f3ac47d1315e8b93a22a4d48b93109d28a5944dd4918e225091061230f24ec9398e1ca18e59c9a9311f4a4a6e22a8b9d613a22645d4111f22a4f5312bca9) (k 8 14 0x11e1de3b88ba9255c234359422c623cab94914228c8714f2e25147787726c578a796f24a4e4938839251dc4ac9c94524e5094915e949130b788f31227ca893a2a44c43383e947264204ad1523b8258b30822b4418750eb1363e83f8ae1d61d49f28422e44c8314657a2a26212e4f8a11311163f841a261061462a450883594604939511ec8709f0f245cb585d1161ec4e95e8f8b0939292544b9941173082898ef20e25623c49c8393e4d89492b24e25c18c4a87522649c8393e23ceb10915744c2b41fca115c228ee13a5444f93147cbb)))))
(br 96
(br 102 (k 7 18 0x198a70f63ac3192328e4ec6b8833bc2044ca2e10658cb31520a30ea51d33246136116204ce95122455c2047555424c849ae9084c9112962461652145c598a90bb18a454908a90ca95a6e1661065488493328e9291529a1ae2ecb188b0c62cc548af1150f288a2e16635c538c5179093266204aa8af23ece9122a5212a28d8498bb0ee234579210409de5448a89d92b216909121e561093256174408759521524c8958994c545) (br 107 (k 8 18 0x25e14e2ec81424168a7a6222a604a093128a49d3b12911a1744c94218a22a1d95e29e27c9d8a109f1452249384091b1128a8949652ed6318c274a2941132224989572122d2574b191b444d30bb2ae52c1e91510b22a1fc9f1162521fc4589f22a4e92629646c32881159102ad89d21217352c9397d03d574a088d92726e584a59414240922228492a22c3c8810a1212538935b44ed594a455c839272564c410498a5e5d84985d0f22048384082d5b420931161252aca2a1162ecb095713a454b788f1612ae13a24c8b2de9d92714285a421762844f88a8650761765449e9374a42542c89b0ee224a11292564c4a295e5189d8af2c64185093b15e445133bc24c8d88da5228c4a44a481142909313942548d88128a264494938af564204c09594444ec9b9691152824dd5948517) (br 117 (br 136 (k 6 12 0x16c918b294f2aa5049e95d27c5989994b2de2745d95b2aa908a393b24623c9097d16527a574908aea5e2a24844fa462cd293bc4849192b28e1048d97d45c27644d4b13e45cc7) (br 87 (k 7 14 0x7b8518f75544791718e24c4849787b14624c9f09311a1ec3b8a31427284a88d1260961443395111aaa84993e394654ac88d90929a114950f55d1230890ca2344a8e511e31c8d9ee44c49952137242918ef25e1ee4bc8b88924225227c978891de5153328222e898ca24c48c04c2984b1dc3f8898ea0a21d47287f24c8f1212123bc4a91315cbb) (k 8 16 0x5d9331ca1764cc7292718e4ad3118a0965ac918c718a29d090ae88128a958a09271de45c9889094b24e3bd291214cc9d11728e12a2a85993e3bca712f282614b38b322e2da60493a56484c50c50f651c7b86b09d34c1846983a88d5745489611e14c2043d11a2a92316d3b02b0c22a459812c948924bc59a3606124e338590ea4e89198e0ea4c4a088d07511a2a4ef24e45c504948ef26248c4cca591324e45c6712448cc751c4787789b25e1521524485f12a4e88b891a5e4797614e2a4988792a2484e512f20e4cc48cef17d0a2234b687f176908c70a923c898b314e4f94225e4f4a29410b31125152913b25e48caba6217617655c98a5e48c1dc2c8fe27c9d13325e154948ae9550a64ac97a46728958c51ca3dc9b89991b1ca2a45d93b2562d683ae6908448812b22b24dc8d94513a2a89d8c51769084145c93))) (br 105 (k 0 0 0x0) (br 87 (k 8 19 0xa893b29e09e2a44c43dc8f92f514bb4ac2244d89e9413024c48493328a9589893d2a2514b991f2ecef0938f725613c3a84193e4bca092a2a44c9ca0ea0ea28c9513226c4484547518a224ef0e5256242938892ec224394959312ec89a6e22e5847b8958ef1544c89e94f13211222ca0a563bd291991de0e4b88418ef2a4228778f226531514651291422249d89b08b2aa5bc33a4644c3d84485d93b4a5210bb0f72de53c3aa460e42891f14624c4c8a13945711323e1dc259372ee484279230fe28a8b8918ae24217c930931171265d8ea1760cc3d917116418a7945262144144a91262844c9ca4789789312923e908a289345c898519170ea5449084995527a604939412a4f746c5ac8489f0f2284898a084f11a2844c9ee2424dca081492b4a4208791291361e4279426284f8519311364ca2a0f71443587b2a4c7) (k 8 21 0x408951ca45c23498891aaa394908ae23c5049589f0a65acab97725e28c8597f1ac204419171ee1e43798a1ee20ca713a04b1ca20c519de23c9789f1dc448bb0c706a124c28a2a2e5c449c8b86389d4245d9314844249794f1663bcb09512e245c26e55c638ce4c48d9174845d1250c2584a293d08d0c54dc8d88f5745d84ea422e6604518c70c22ec9082789d0c24553b24e11e12493841895a964f509615291444ac9391718e184991ca508538ba8992c64544194625c15c4e88f102564274b19de25e4ad3122645cbb09908a2049588a93e09645c9d26263a2226217c4192f14b0b6594988988f24549f0e515c3948f2362424e88884f88911e848e52ec93))))))
(br 84
(br 102 (k 6 12 0x2565b4a08ad05915a9988a90247c5bc9c88315e4788392f23e8d8c72162ca224ae9472924e442d3725646c59432cf728216632d0b31d09) (br 101 (k 8 16 0x1ee22c2744e430882a78858532ca4cc53c6388f204598ee1022165d8859412363dd492724491311a1332465d85d91b2820fa654f726e7289d863a4624c9f1791592829489392322e3dcbb15a20e45c9f4844a4a787b1412722ec7d1332422ecf713e849d624e53c569392be5c4988f726e394284524218a123c8da121370ca5649f1555047b8948f711e5053b48459c4789d18e4247291709d13711e46d3317115a5652909f2525da4226a4dc90a6291841c4a4af96724622d1f1ee1bc4f8fe0de47c8d8450ca45c479761424490644caf) (k 8 20 0x42ca112a4ec7b92312e1fc3d851cbb0724a49d8f720c5985d8450f627c508a614228c3187b1663b85187b0721dd4f0bb0b3132164771424e8778a3967146b998529e898850a391b2764190b03d95724220c9d8b65941f8a148c2ec2d87721651842ca12cc1fc5d8ab9061765944193b48c5085690b10a5983b88528d2717f29e3bc4ea264381ecf70772ec2843f88d10e23cab87707f1ed230ad12b15a1143b9152923f96613e4f4aba2675849c90895a3e0da10cf7115252284288de27c45c1f44fa3e115631fc4549489f2ca4f43d88489f0fa17c338772752309d44caf)))
(br 76
(br 132 (k 8 15 0xb289f102284698698b313685842c929232845791f3dc614bb89513e23e594abaa2252a08a13146643f93a0572165544fa3e12e3351b11f18a46c9789f2cc69a9235c5bc4184d8c213628d0b0fe0962bc8f90b10e5684088b0eb2cc5793a1272529d84112613627ca111f1361d51131411657c4f88128c4289d09313a5790b35c42c638f723e69847c3dd631022629190b1466392f3352b0509112c65185195e44c504308a11ee28c1443e89f09712622d11274c50830c52664c5372824ac8999a28215a4aca793928e4eca09ee11a2bc758571164e98e778518208ad2045088593754426c948af0612461448f8811462bc9d31c1048f8af34ce5) (k 7 13 0xb323e21c4bc4f8af2c647c9e91345c3ac8b8b32b25682bc4d9422562bc9191f1062847f08711617c518b30af1049d31c34c9588f26e46c758778af284d71411414e44192f1361f446cd73144548f84788d1a629c9793723e315170a30a620c3f89b88d1462b51f09ca5645c2b8a3aee504c531ccd))
(br 80
(br 136 (k 8 16 0x12911e4f88104697b2c64ec1d84f23e20caf484598eb0bb15d44c5793945c2924ad4122e15c5bc2b9471d6595291090ae8f89f05f2263bc319171365d8234248871d65944fa524e51531c26c25410515176579130350a21042a83911213e4d86110e0ec75113204c506d0411962243690223c585631061062551b2262264e51713b23612a2243ab0627c46d132bc574538bb2be1fc3c88522a18a424499352f64e49b92a2524bc4246d0f2214ef28cd7) (br 132 (br 98 (k 7 13 0xbb0493ac2c88713a2bc2bca494131a1644ea421122bc368a30bb274309de09e2ec4493e09e26c308eb05904242c8731c2ec5185d8778b0a4224a522568d83c987087254c717444c7785d8674a415d1b04da4e0aad88bb05713e1fc158611362ec670760f2b78eb31c75) (br 107 (k 7 14 0x9495f2c62bc4e8c0a9e27a53c3f9ca12f17629e4aa529082883310e63c1b48d027a52409de127236909471211d67294f1de04257c908ef1214a43d89f58c6306314658ca892111e27c7792928e418a595d29e28a5749c84e86d0f24dd6f1372564e5252ae7789f1ca09d2a25849ba52909262922543b94708f2965eca39264dc23c9d13e2150b09892f51d13) (k 8 16 0x14116f1d646815c8111324e46a7a2ba59c4c51328246ca484e8831469583ac898a32344789b15f2264f88da929b84ac4fa8e5344d93d49c4c420c2b9412c695831a6e7797628a26c198571472ec9c8af16620c4f81089f03218c759252e628d3b13b26251427c5793b32e15eab9670fe51d2b48cf715715e1760bcba94515e21c5183316624eab91a12e2ec9f47c2ce1dd131365244389e94d26e5ec21d1f1ee5989594510e51a16272524908e518d1ca17631c7bb0eb084f8c70f761c2c27292118e20c5d8821785d86d0fe2bc394858bb1066383d8872cc2bc5d93e2984389321646c7584e9669e8890bb0e527453c418bb23e2088916129e1ec7b9d62b43945992110625ca490e4087b94123e53cab82b95710b226a088589f2556711b282a482bc2742188f4cd271493424c45387b47ce51d4254a785d937236a485d89511261d21174cb))) (br 68 (k 6 15 0x10626c4f8574b09411de3148a9462bc4189f21624cd704912e2044e99605e1749c8188c624c3a85713e42c0cc2e8570a22044e86d32c7d) (br 156 (k 6 11 0xbb2c21542e8b0a2a1d44e83c8d7292de85bca688f26ea08c51ad2b6624a08a08929487585d18a1ec2b8d70aa2cb0229e4dc569612e223c4f84f971246534c71ae4bd31) (br 148 (k 8 17 0x3ac9184b18a23415c8588d2465d8b89412b449c568812de2ec014eb09517620475996314490c287b3ac590952162748d8af35c25c958c50cb1064bc3d95e2ec2ec638cb3ad6d13b21649c9b88d9512e258c4389b24e6285799635c5d863857a5620c2c8eb18a2ec27c578bb15ab6b021681d49189f1064ecaf24e11a27c919d610649c7789314b12e454eb3143ac2b8872166584189313a24e46c578ae0c629c49a5e42c4f9ae2a8a79271d62462cc7f13a2ec27ca79232164ec27c758939762756332c18c418a71961ec4f8572161744987f0f22bcd714b11b20e4d4859ae4bc4ac574ce92f29632cd70e43c91f5c42bc758bb0c627c274d70c716d1ae25c8ab52274391d47d) (k 7 11 0x1763ac6b86b93a4546284e8b32820e48a93106b88f20c5989d015c513333a1f4145512825b4bc9ca25e2ec988c713e2566044790b14e3148d93735c590eb2c635c35d510824545449b9754c44547d0c50c718a35c5d5e479))))))
(k 8 18 0x2364a43ac409a623c4a4978af1a653c859ae102534a49412aa10c858b08871d61e47b8c626664c5852729a2eccd90b48c6b88d2742bc6b8a329625cc697f23e25e13ca795529255c3d94123e4cc2ec6b9168d85d8af0ba2764dca099d575291411ee47c6b9272464cc32c1cb0a49428248c888631464f8d71449d3144cc4794110247c9790b11a6689091f13e3ac408498770ae124579ae21c1843b9291024849d1111d648c4848f91114725e35c494a425c49815d110935049546c3ac8886f0f22222542095e26628c51274c510b11b0a22048b3352b08f2c644c4a48993a2823ac2ca9997308315d291462de2bcc19571161ec28857274c50a0a6e61c6b98b2c2102568c5334ef))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 121 closedC1_1 (br 103 closedC1_2 (br 97 (br 92 closedC1_3 closedC1_4) closedC1_5)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have h130 : c 130 = true := hFq (130, true) (by simp)
  have h109 : c 109 = false := hFq (109, false) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h130)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h109) h115)
  exact closedC1 c hn f1 f2

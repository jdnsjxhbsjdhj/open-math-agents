import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 136), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 103))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1 (Nat.shiftLeft 1 76), (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2) :=
(br 107
(br 108 (k 8 16 0x31c0e8410308821a436845c9f8823c88d2546644a98521427c8198a03c89531c9a8f14b44fd1b2524c425c6993f272978ca26a3c48d84a98e28e27a8d9671023c50326c27e27c9b22e4bd0d02926a40cc89310f21ac8b89f0850f22a259c4507927e63d4d25427c9490d12e97a562064ac9882d1e226a58c8690318e4f84f84fac64ec1fc9c93140c40c9582f2b61e231c4290351c40c988fe8da9e18e4d43146112a2565348523626246c4f88140c5bc4a89888729aa389884aade6dc86a362ca4d44aa522786392926a4c5394fc1c49a93110e2b29c84aa5221a2147893546c69a5e5190b) (br 133 (k 5 9 0x3046988f17226a44c3092b06127621c9492b43c4ad5731c29d0d) (br 98 (k 8 14 0x1a4b194709145c8989588122e2e49492f0731061044092a26d0f1130e62551b07f292204244bb92b29e4ec89a1a2268d95721e4b84b92b17246d030b6a5644c7792f0818a194760c9c9de2c642458d672064f8bc9950958711f44393e43d2f10d07a214a78654b4b91c52b26644eca3ac612a4bc9d96343c1728683129243c4a96a9483890929a1f41841884b9221049f8954345445d48685f4b4c194927a44d0346ca306313e4fc3b84892b3024083992f1029490323625240c4f8ef29c8985cc3d8a72ae2e6c9a5e44c2564bd1712e4a4812065c89792d2521dc4f91b28cd3) (k 8 17 0xb19090d224c8b9392b221a46c4ba5e12e2b463a6a328978ef0ac92f594988ca10225c3d89f2844d90a2c65e4328ad142214950f12562143f91b22e25cf508b9ea40c1041e40194621c7a92a10212b27c9d9310ba7a823c84a9a27e46c959ea4a9820c70fe5543c9a6244ad4f456c8d87312e28c8683f93d1e225d3518e0c2114518310921b43f8399a72f2184b190d304950a32c61fc8d91712e7a88793517234c3f8f115a3044b926948b512d286434a784890d29251d1b2522061350f10312246d1710327655c878c72264bc9e89e9574d44c44d579252c0917025d2f1dc409223082c64b487ade1ccbe91740c8689f1ac29c4f8c72062364a49789f11325a4bc451492a258d0d2d41cc5185190f31c4f897a1a07e302308a712640c4112d2523e92a60858c4790f254898930fa4bc4f91732a5b4348a728501))))
(br 119
(br 98 (k 8 19 0x14720c3392b1571022e50f04b25e2449fa060ce45419c5b0672d44189594e2765f48692316a2e44f52f2e653c4b51340c4b45a8bba56204538b705b1064a53d1392924548b8948b720627ea5a5635a1e4e8424872c65dc52c4894e2dc16e95a3e10e4249f9852920712f29f9035f52f13f48c4ac5a94d4b45548f92b25a1634ac8f92d0ca29c8993d122b783587314e14e43c4f867114188b70e2be8a791323e50c9585397d16e17229c5bae21892d66452c5dca799b31e5aca3ade14e5dd7d0872124f448a3e29e1f52f5249d12a2564543988512b12a5249795b52c1dc33a7e27a43ca584510a6144a8314244b44aab294894894a721394a45913e48c4b49f9392444fd63434a3149102256248ab92f2742e8ab84f87f2041041784f0d227c9d92f2264e8670ee5a851c89929274c294608124444d7308708a1c419d630874ed2b2e4d3) (br 83 (k 8 17 0x1292fa26c8f87715a4bc4ed3d12b1290b61753d07d23e4a4879464bc5a4a49093524e48f92f1632da5cc0f25a4e8a592f0b247c3992911f2529588110e27cb90eb15e4bcad09d2523c450c9594952c3c88198128c9787893b4f49890d4d46510f27645c9594b2624bc61495a52149554878b989631c48a3e10329631c789294aca1149081292958a4aaa4e8a38b71e25248792d08a204aaa7a4285c93505d51ca894116526a9f95b09d1221dc63a3e27e505230b9252524ab9390d345ca191f09f92b5c4ca94118b22e9a8f158c5c42e87327298a962fa5948b91f24611e3c47d0ba28656ca588708111a21c9b2e456ab209148ca38879d94c44785d05d31c1144694716e4ac879353c53d4544ac2c89f21a05931c4790d2844243b8790c211e1dc3088d082018451092521e4af2b495) (br 78 (k 8 17 0xc71e2654bc86908a4e44884c445122408b292f0d2245490c71466041cc2283991e1c4a48d2256848349812d4489311945e45b94918e52c789174d443c84955106428ca87f0e635a5347907915a4bc518620564bc5989f15a1c4810b928ea489e9492722bc5181910f2562b44189e15a3081148313e2b48996a1cc488ca2ae45c184abb0244c58c9d8871264bc8b97d18e9ca6a2f2644a493d16643c2cc9f16927227c57881292aa8832151f0eb29e0ae5fc868671724e4878b3214418ad14f1e24acb986b13129e43ca311727e43d3d14b15a6045c86b0f228c988b89654f4654d52905a8ad286bb8a797731ca389487926a78856ae616620c879632a215e5b91714915e45c5b8ad5bc53c5698e3c53d14b0f61fc42850c4990e21495aee0f66384296e0ca4c44e494a9629e26a69c7f122c185c48192313e4c49491f2b643aee2622e494851d0f53c9196e3e93d28d15) (k 8 17 0x15311e43c4f8c11091952bcbe9351225683b9630565fc568870a64bc4083994b22e22e4fd6f23c614b188f2262b44e4be8a59392f256ab2144c72d421c4297228c4fc4f88110e26c19c9593110e6381ac3c832478269e21171ac208f10f21f44389589f2524a95e13e2443c8952b445c958470f12b240cba88b95934c872e40949a8b5206214254339021dc1dcf128d1521a16a2144888f2a615e23c51a7a246788988408591224c43e8311a65c8ad5642dc578ad10f3022bc344508ad25e69aa628c3ac898a30ae21c5b9728f90d0b707d4543f89793909619c8790a2849e8ad16526a454af4a493))))
(br 99
(br 108 (br 81 (k 6 13 0x2565349a9311550a247d470970e6204ac89b14e2bc2f13a22a58caa93509d90e1ec3b8d10cd0a21943887b0ee1e45f16f19a4553f51c6710a0730724a9150324249f) (k 8 18 0x25c398409012f28a9750da10246c818690da4288091b4d4848989672020742089a8ca102429091e45c49c9a92f22f25d44ed3f2368a84ac9d9174fc3c91b13d2721b51f14723645cac86d21ab290f214cd08f23e4fc468770ca11a1fd2b13f2564289585b0850fe4d93e4a8aa88130e45c9c9352024ac48d3b1350ce2524b56d03f0ce9d896ab28784386713615c4199709e21e5cc9a92b47d4f07910a43c33a7e04321c19c80a260ce1b448c8a91f1948988f88322642ab20c8818510ca2145d47912d2024ac4289f85723e4049a87a23e214309064a89c90144d3109d079262328a592b2028a9130b42ce4b498a1e19c9589727e8496619a4ec989130a70eeed93f1e22da404a790f2364ac4e48993f1e24c53519429c368d11661dc3f92b0d10ce2cc3b90e27229c2087725666a2a26a45c34654d1f2d65543c85743c47c98853a1e4fc958964a823e3c88d0471fc9527caf)) (br 78 (k 8 19 0x3f9472161ec9586890b14c1648f8652161fc81ace0d20fe3198d21610227c688590ca9e8329010da3441b42c93559c858765683284d29e0ce27c2c90315a9e8af1a2478a393d3020a615cd48231948488113d102568b92ce4182088f20229c42820c2092b4d44094908f114538d115a16a42c5391f1945248508088a2062de40d4d2d49c8852aa9ea6227210629c3490a292344b3aaa1c4169755b423647c36a7a205091e42045988314720247d310ad1a41a4b90531720f2434692060ce1b43c88310123e988b94d46511f08253c5c87f11740c4f46910b27e2cc419012048696a27220c5990a8983d96d2121e41043c84d062a3884a7e2148f851c948ce2143d9721c4a3) (br 83 (k 8 17 0x2bc2d87312325646cbca2a1fc508851591024ac9e86d15a4249a8a1046554429751e412c5acbe9151942043d87f27e4d87711f0b21949593f21e1e44104b27e43c30929424104809310158e62cd2b1011dca11312364fc349091590b659c8587f0ee19413d091b42124c48d1e4ad25419c9893d07727620c33a7243c4f49891f27e5692b10f0fe8589f82331e0ce2bc7f11f2c642c20ca4a7a349031234344fc51cb194323e434958fe28e47c3991b2c64ac6912b40d852141cc428611361ec3f842a1e0690e69e8b22a24fc8594727a2a240c9f92b069114beb2a1e48a95a4a84a84a8a888a5344c48f8ad5f48690b27a9da6a668168c105d1cc318811470ba234858814ac0e84688110a1cc6512b15e4fc818ee0c10ca4fc812021dc578850bc4fc5c85793f4542bd3519ca3) (br 63 (br 128 (k 6 11 0x9195723e4e450c9e8812924344156423e899490f29888b91f13e1b4348d10ba16a4c50b4d45642b4d398d0b217c8723e8a82e8ad25247c8b86086116e2bc948ad6042924acc115a42c0c26d4b52062b5474c495) (br 133 (k 7 11 0x16a4549892311525a25a17d7f19c2fee18d327a958388ad12b0922dd7f05b29648c9b27c33426c3b92a19a8a88f09f0ee10e4ac4f86719a3488f2d444c2e8d1256214b94fc28e4f4a59552b4334b794b10e23c2dc5c93e5a84f90a4d51f) (k 8 17 0x2d5c43888712905a23c3b8450e6408b191331e45c4243c97963458c18ab20c21740c23c9810c45cae20cd1341182f053056184310d2a49060c61cc1284d08e0d21e4831724f8419952ea4c4608d10772de958a68aa9811842e96a256578ac93f0810c25449f8959292f2ca88a272389311792620e88d0b72e264cd09312fa544bcaaa5685692b27a2dc4fc20d6716e8493e4a818c2d96e27c5a89891314934ca891b19a418b92142b4758b517227c21c9e9952622e53f19a9a8bc95911e2bc5fcaa93127251c4fc1789f13647d5909f1725a8b715e0da2dcad21c15aac9731590b2cd8491472e65649fa624a86893f2f24c448ca89492864c49f9471643388325613620c5133515))) (k 6 14 0x19ca38d32a243c948c11af21e5ec3c94d26a2aa2b5470b716f1244d43689552c2cc4d8b705a2d49aaf2ba89497116a9e84a84d182554a313544d3109a9152b4608d215a4e420843a2a5556d)))))
(br 135
(br 104 (k 7 16 0x1792621f49c8b910a0664f49526a08147c9a96f1461466549a9728a8ab82896f52c9a8a306b15a1e4598b79462bc2ba2a4bc1fcb68b325a47ca38c115a1663051b2de28d3d2745646089516646c4b8a315e2aa4d49d40459cac92f10a52c5ec4549693e0da19c2b8d30e61fc8f11511e4eade3350b1772ae25c8b82586507a2548f1352741fc3e87b11e11caa8670ca8d84384ea3e42c8d9665bcd9) (br 129 (k 7 17 0x4d48a8af0d96b44ac4394f25e2b46912b2c65544794f1b22cc56a622aa2149d96512d256b18a596b29e4ac298d39734bc5193e1262743587f0ce2b411c4989d15add8d90ad22a3644eaae2762b4aa94e28e19c538931b227438a5e12a4ec979594b48f5bc4fcb98b193b2d29695909713a314508ad19a2bd2f54c09b1a6438ad1312929a92b09b1492965452b14b2ea9a9468a8b194f25a6297216b2765dd2b29e45cf1) (br 89 (k 8 19 0x12910a18a2e4949532ae11c9312927a4d49594b42c21624c8f13e338be90127a3644d4628651ea8d862a525389d8f511a2146096e2aa54c2f8a11ea2144041889a92f3648f11711b22e5787d25e12953c2386d1652aa3892e07a304b724c26a2145a91516e9494942c564a599925227c27c2d96e8f83288513522a3057531e538f215724c8f87310125e3151b2162b2788b909b22a47c858988810f1454d917247825e46c9323e6c95e23e4f8b18b929c5d11f21621647c47c9f3149a8428810ba184424ac8c50f4ba8bab724bcbe92911509e54ca491e1e4931292565b4489593c44a44289a8671024789f17111e37219cab92f11e4989f1b12524d48da3e9e89a89326cd903384722e55d1b25e4a4bd8b388d91f2aa10c8aa7a6c95e26a4fc578a118a2447892b1ea5390e04f1e44048d8a725214e4a44f8b6608c191b09627c46c9312929caf07325227c858c52d495) (br 74 (k 8 18 0x5648087f28e2124781e96e45c5b49593910a29c8a95e29658cd189f0fa194a49470e259c9f8a728c45c308309150f4c112f2d651c9f93926a12f4ac0e91726a23c9f1152bc419b20d24245648093e23c24c8b9ea11e27cc107f1024ac3991718a6687a93d29e55c4551709f2ce2dc8b8fe4acaf0410ca45cab92b3655308f1290823d4c119a364654518b7216454be87109f2c610c39aa695ade12929e2485712918a1d93f1ea16e29cd38669552965453f4ac14e12c2983f0be45c2b95e2dc5a8398d915e2d5c11792522f27aa7e9a89a96b25e2dc058530ca3d4a794714f26a51c3d28d1b) (br 79 (br 81 (k 6 14 0x1cc188f50d61c49d0710d659c8f8471fc59c328450622147893528e5249493f12b12e0f44883f062194b91f458ca492f29e66411c3587e2ce1881d90a0cb83b23e59c35a565c8328b92124f5294fcc5) (k 8 18 0x51c339011150ae3f8c514722e608f11b226a554b694314d2fa524d396f4c42d45b91712213a3296d1e57307f10e5bd4f23e0791b24043989710e5bd7731e54c8f8a74ac1a4849b51020f24c45c8812d47895a26a3d4958d8a3e0b709e66c2994312e54c2ea56b780346714e2dc4783996d2de2153112b18a5bcb6a129485396d22a4e4488f5177296959e29e84d8d918a25a848f510b23e4247a9530fc4d54b12d2723d4aa89494f2aa594b79774ac4b5172922924ad6b19c4e48b9470b95f42e87927a5bc4b4b7aa6a1ace2fa2e46c93d25254c524ba8b52aa54d3b2ee52c5544297d1724a53114b2924b4a193d2a62e6554bb8972169d8aa97d25298a7e2924f46c96945c664b4a6a16e20c4b96709aa8e5385e4bd96b3c4b296f42cf54bc51c8a99723e16728e3c50b1ac4b4368830fe174488851a62b4a71b216a1fc8a8a70af18229d2f25a2146c8f545d59)) (k 7 14 0x388979721f45096d2022743347a84044e88620c3fb1e29e1e4979350fe1846687a5b84f49314222a608150ca2444b9011ea3348f1b227a564328c50973d41e4110d91a6252ac8970f212e7a8fe1e2214aa8c513a3d4949354bc174a39291b245417479304a7))))))
(br 143
(br 79 (br 71 (k 5 9 0x3b9171224545a85391725e4e8a392f22654c3b8b71a2698d9) (br 92 (k 5 10 0x3045aad629615c9f8b193f07a564872de2dca30c5226174438a321213a9f92e13a29ceb) (k 8 18 0x2f8830e61ac578970a62122b47a9a706b5cd2f16e1a62d45788b94b5fc5b96b25e898a302714e296664a7829a7e345950b52446282145708e3449794b2d68983f8650d63d4a35bc5345796f2ca3d4bf96b2762d25f4b596729e9793d28e31a4c4b989893d51d4b07d2763d418a194609461f8d30d91a61e435aee2d664c9597f2963ac07e3face27abb90e1b22bc4e97703f1e41f4a325c564bf96b2962969ea8e1822044e8eb0e634ca74fc2146986528e3ac4bc4a96a3145c4348c516a2dc4aa960f22549ea7e27a7aa2e2964f4c29512da4ac1f44b88715952c52cc2aa2d483e9591462b2a59512da2b9312c6a486c87f14e25c6993d1d69aa522fa64c2496b0c113a4f42dc97a2e5246892b21207e52c438d11092fec98792d69f92e0fe2748492f2a213a2b2a896758c1fcba97f2d644d3f2bc2742e8848d918a9793f34d53))) (br 104 (k 7 13 0x25621ca793911310e5c8a104f58525e8b8bba7e25ca489888522a3d4978a306b14640456ade4e84b1152ca27432935169076274a4a56365530b39352b46c90146caf1651020da0f46092617258c4b15e1724f425a7242c0f2578812362e4ad08122a28c4bd1b404b7) (k 8 16 0x6088f27e10e1fcb90b52848086981710e4fc9a95927a1d61827a8ad23c3d86993b4bca70c119a34cb196e20244c9d92f27a364404508af25c70cb70a10f234c5b8ad0ad27a23c488d92bd5314e1d62d4629350c115a3d45a8b752c2b4539471069fa523b8ac97d13913a23c94a7e0f2ab8eb0791d61744386093f12b2d64fcb190621c1e44bc5d24480a365382797704e15c5386cc538c112b5dcc8a7a40489895a5e8d85688f097274399631153655313f2c60bc438ad1b226a80a52578808c10f216cb18872dcb30852523043286095719a5b9172a61261fca98652525786c87f25248c45c9788aa7e4a4af16e258a894d14d0e2518a5a522cc47894a2e4d4a9a021260f4808c522e3645a86c8cd1662d49a91e9c82a22de24c5399a44c29c949130ca0a9674fc334cd9812deac95e5689a87f20c95)))
(br 139 (br 87 (k 8 17 0x1392ea126a98baa564d42b4a08912aa1fd1b1e227456ca792d2764bc4884ac478ad344a48a727424c4789115a1945b8a1276166244478ad16e4ec9d54c634a69432ce4544e8ad2aa2ce48a369e8508b512a5641dc4989d22a5684a8a7a724552b0f50f52b45991527d291652b2554254b506b34e2d4b787f2b22756312934c4d497a0616a254635230b32755716528267cba92b2fa255150b789d0feb198d16a8da0230a1043e9812da58cb88d12861a28090d25619a4fc8d8f113929e3c43c5811953513e0f217c9e93b26a4ac4e44799a8a869ca795912c9f88a97525e4344bc4690d1a49f254d9) (br 79 (k 8 15 0x7a90d13a2443e84e8912260b5314a08910757d05cab2314a79131246c8978b32024545393d12f2264f4ad1011724543144e8ae2ca4f48a8fe51cb50b52024543c895304788a994f1e26ca060ae16a2dc3c8fe51c51c438a38873148a85d0f21fd3f2063649712f1b209b0ca4bc5390e51c3c8978792ce16a4554916e34a523c44bca38f11b29d89a92b13a09b2d46c90e51d630f144cd30c12aa3d4428950a711e2551517921a524479291472d24a47910e0ceb393a4bceb) (br 91 (k 6 10 0x4044e8438792b623cb31013441154e495a9e29e9788f52c21c6682b4f51e255480a5e1e24bc668c553d1b17f09615a56433a2a4bc2549596f0d621c4784ea5e949d62522b23c90127a334bf91312b2fa4d4aa8d14bcd3) (k 8 16 0xf504707a1743089d12f122628cd1421fc2848f0912521a43f8f511b25e2e88d8509261343f88f334898ee2b223648a065a86c91527a4a48d92b060a1a18a8d895a522064ea5e27a3d4948a10249223d4a7ab69f82b8f222a2d454c8a85f1ea3c91e5983d44a5594fc314948fe0c14a52f09128e899720f63ac64c9192d2723c93d19a25434c7595912e434ba90310d3344aafe1592522521e49d8cd69c672ae0ce52cabaaa29651d491292928d8434328975654309d2ae46d3d4fc22a4a4a3a9621c4a89689525246d3d13527a2543c89113d274ad13d1664a44a8ad3d48f0f11b2404608ad12a2721b49e89513d56456935334434478951729d8958aaa3664c6693f2522b4f54bca7)))) (k 8 17 0xa881ea5228cbe9531d62e429c94a9614e4e49e9011d69a8439732164d4950c52024d4ad8b925652c8592903b2022151b101086564609d65989a90b18a182274a78858a62c83e826a524f8b89292765543f893272314314a319a4aca792e2264c48089d29e3c51b4345e452cb90d328c9e851a024e4669a213527cbb95704f15a21cd111e2cc40c4984b1661e212cb7a5627c9716e12a2b4818428955bc9c8f129c40c5a85189896a5546896f2746d4c286520612a5545aa5a4d50d1571262dc2789d12e194554a746d010a704ec972746f49d901256539664341f4a490d1662728089727d2912b20227ca788090d29e4ac8489594f4d46508726a2560544b10d2724fc4393e33495364af)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 46), ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2) :=
(br 139
(br 92 (k 8 15 0x1349c9491351ac46c8714326a0da20477a9e3447a89c84d21e56489a8e5d85d93f1a64ac5a8cf93927ea484b8bb30258c9fa6a1220cc9795733e594390910a796329aa5a562564bc6097626a3e2364ac899210a39390fe9f8d71de58c8190f12146cb51212461548992f08746cbb13b23e2069c92134cc509f14f276a592f22616329c4989712f1ae1a9131592724bc8189c9663294d5945cca790d1a22b231c2c90d1a252d4d21429cb18d31ae40c6147d08516625d4d314d9) (br 108 (k 8 17 0x21a256b394b2b2166244bc95918e2bc4fa5a2025e48d8a715e6542a8ba8829e8be9593b26443ea8259453c4f8af11a25643d5323610246d414540d650c8784f17621e13c5d8664accf87107a30462cba8c70c133e0cc3e95e23c9f254d110a25e4e46390f25627647cbc9430da4d48187729c2144791b10329c5d9226684089712b2c2868438878672564b9632cc164868f127c28243c9f92f1ae4f51b2722464ec9f9752b229e4fc9594d4e50d254c5) (br 98 (k 6 13 0x13f25e3623c49082c8d710e2bd4f12158d1b0bb43425e51d0d4e4ca85a8951c4ac89791f27a4844b81f4692d42ca788d88b2484cd0bb2464845989b0b24044a8a756481) (br 83 (k 7 14 0x824d4b08d32f25944ec1dc95b2a5b5150eb2424bc50cc711e43459c90ac205a20431a7aa489a8850c72d24bd2b0ee3c80b4c72fa4ecb18771852da86a722b647c3c93d3d44bca392b2023d46390d11e11e2cc9590d244cd09122a2543ac5089112a2eca390122a282485635244f4b28ab859242d480881184d08a2cab25a41641486127a0e495142638348cd434c1) (br 93 (k 8 18 0x2063bc4f8d49352ca454ac9023d412e18c9133452c8d8d712a29a35c66a56236594339a54bc9094219a23c4f8951ea6885088a92109a4895919a3d4c10a131a3c4488c12bc2fa52ca192a0c29e92f0d71de26ca192f4845d49793d2421024896a3d44848089133443cbe91b15e334254a597527a5948a921284d11151ea6089591b10e244a08c128e484979e22fe51cd096522647cbb89091b3d41ae9a91f18f1ea9591b454808b191526a44c9792d12b242124a488da6a4b4390e234e18458c8da026892a18e2048f92f23625646c979e25a8c15a41e2104688770fa3d4c116a16a66ab23489a91b23e4ac668d30f12823692f12a3044d48a89529a4849e8c10af1821f4cd1eaa48344af27aac8b215e48c8996319a5948095516a12258c5a92d2021423345a93d0ae2bc968e6a98b192d09b13e254969a2638aaa1a3c539) (k 8 16 0x2426097527e46c9a8af0cd19646c5847892e3c85913523648d790f1236164578d112ab48789412766a4c68cd1ae1e230466a4623d590af1229c84791b3524e4208f10be21e5bc8199a12a5d4d48cd27a484bc9230b52b618ea096f2862bc2546687948c7893d564c11a23f8b789f2c63ac698ef12a2bc1a45a86690212a6398211e688a48cb0da254688870fe3bc578508d314927c7790223c9347c21e3048d8c715918e4a9352cc6f4978cd18e46c154338c71ac608668d70c7564554ca9595a4791631a631d392d501))))))
(br 157
(br 119 (k 6 11 0xb90ee51c2549589a9725646083d89a97223d1f27a538868368a12e421c338d31032d24249c94921e5096a254524389592121a49e91f2bcc5) (br 99 (k 7 13 0x4244f89f91f11e13e19c479e25a85a98208711e26c5188116a1462145ab0e305512e46b87a834d15286614b08d223e254ba8669750ee4f5151a927a54535524454cb90312a3345048682d4ac27c4a88aa567aa722722550911f0b223e28d1513e2124f43c94207e4a98229648c3d5592422c21949592123e5d58d2e4a703295e28c6889f91f0e20f45192a2cc28c5783f13e25655ca0a2a1e4c112b21a2348f8852e4d9) (k 8 16 0x5844f4c522a36452410c545612e44ac609033c426cbb82f54cb30732543346890b27e2544e44987921242cb510b1e2598b911512a6c91e03215c9a90b1b229e5bcbb97254c3187898b37e23ca997712e4386096117216c498d918aa393e1b250ca493525a42ca389f14713e10a27ca116631466ac222a27d6f12a538244690f229c518818791a627cb095309513e42cb523c6c8c112f24228c6989790f24c3c891182364f11492aa29a58cb0959102404789213150d09786528e27cc50989592268189793e6c8ab90f42cb935c206484ad90d2845388f08f11a244d90c10f1364364c514e8795e20227a334a721e25c554a48c531a36410e5197f25e9593506288714e4d49f48443cb31a25c84f8d32422cc24c8992116327e4a95b21c3b82e465a7e34cb183b9632bd9706c95e2e56754d1f)))
(br 166
(br 119 (k 7 14 0x4c4959492425444b44a9214247893d0c70e623cd110d1e26082292126a26a43c9588792b135512e41a4308a99092625bc15c698a328e21c9328427c518a13045cc689652f24d4a89728f81dc8498e246868868690f2284c111e17611f21c85042aa2594112e4a704ad212261a4919a932a5091f151296204908898bb47c29d232e4c5) (br 107 (k 7 13 0x3c8490d221e6c8ba8651ea988a98f118e9684c49aa7a1ea4d4348492125d84aa1626a5950128442c9889f25a4d410242959364b9091102124848b914926a4c49ea165a851ca321e42c4a84a8a14f43645ca365648998a18a24c5392b2162b64f54f31a4fd21) (br 135 (k 8 15 0x1650f22025944a8bb9531ea29cb0a7a3354908d1224d4608953643c4488c512a5f4c095329e9c8598a8a16364b91732964f41f88f1591b234d3f1832169584389f94926a598668b531c4aafa122204608b51b24242e44b96627a3d4959672964f86c93534e4f49f98ea989c8a75bd1f0bb2a62ee598d918a2a63d45386c94f31d3f14b0f22c631cc38baad6a48609b216652c6c9729589e8950d92d2b1a6a8d85d8b91b22bc36457ac62ea54d092b296815d492564d42ccc18812128d89a8d912b2ccac8812e531) (br 99 (k 8 16 0x13525a2722e4808b514e418f129227a4e49a91327c4b4254d90951428093953c42c808a72ae254669491b253c40d2d27244d7f1133026549c93d20655c2ec5388495942c81a5a5256f0b6a8e2ea3442690112a3054914b2e46c85d921202142688b91b22bd390950851ea4e416976256858424bb1662bcd10fe30421c429b29e85393d0b91e46c89514f1a2365850a7b0a19a688d9094759014d51f0af1a23345c88f8d497719a9586995710a1025a87711e254598fe8584f44f91b1027a8eb10a5248482c89f25425c4189f2aa28427c953044ac7a8428590ce269725389585399a3449a8af13e254848c13653f) (k 7 12 0xc521221d7d14f2924843b8811a259d6f1312564fc628bb1a60d94fc69aee59d5315b10a3146086286292a908509712aa256364351824045e4b49015dcb313f1064e44f8f505ab78314438a34ac7a9725383c86884a25c334c51b21b2126544bc87f1792aa4ad3d18a364b31a28d8284d123caf)))))
(br 67 (br 193 (k 8 15 0x6c8cd24240c9e8368d946c5986c8d14347889794b12f54c78829cb94ac204959531e23644b49792b2e5032361423149591b1b24a828883166584408a117268a1e1b2344a588112e1463444b97209314e2448092a3645ca368f8308af10625c4d8b316510a2ec3587f11a26cb907120223c4d96a16a4a83586911f29255d0b2125098e2ae44c8d8aba5e2563c49095328e44c8da0613628c508d931c42c8a90118e2844d8a71b24a86c8c514e2344a89b434d71b50d11f43f8499151d62bc63a3e0ca4ac508eb23e2bc4a93d29c4243c4a592f21e34cb9314ef) (br 202 (k 8 15 0x15e4346388692a46c7888514b24253c8f9312f25942696a2023c4aa98a122334868a72022542148098a3442445956419a284810cd46c788c71a23c8688ef0a131c8d8c54242bc388810de12a434c5146334489b22624b4688c714f2ca6b8778852423d46386b13e3451f11f18e3447a9761664d41a8f529c2cc428d118e18e2146b12635c214688248b52424d4c713535cbb1de1764d41a8f529c4aca88852ca104aa89a9ea26a68a3e2685989318e47c6b8a710a594d912f23e25627c8791f2467788f97921635d21314b9) (br 184 (k 8 19 0x508cd212344628d91590f23641e53525a4783444d31a316635470bb16640cbeaa229e6c89798a5c89509516a2445c8d92da4247a880a5a4545dcb38972ae24d2b54c6ac9e9030c52ee2ec9f1350f2364aca2a122364508c519a4d495a5e7885a8bb2123346c8b946c4549a93d1352aa43c4548096a26c094788b906a2d4a140c42c808b914e36434cc50a72849f0a120229c6c92a2563144aa1a6b8788b51a2244508488a10a13450f2bc4845989315e4042d4c51a212e2bca103e9591ea4f8478d913e29cb31a25c812a4892129628c28c5a92625c809422e46ca368f84087916628c2cc9c88f11a27cd9136166668af22a1721e44d96a4041b41c43f95e1845a92a0b24e45c94263824c6897223c638508d10d11f42043c8d11fd1517921a2e44a94e0c22d434c810fe28c389590fa1022844f83d2e44a909314ef) (k 8 19 0x9f1e2424aa8a71762443c8d10c53641946c96d1494247a85a89127e2852d22a1269585098508a1b4688688d94c45994922a2d630ea99091a295ac20a74b44993926231434434459af23150b0c5364b916b1724e4979e22023145c8d90b32f23649528e4b51b43c21252495a1e55c4fcbf9312aa2445d92f2bc24c628a71b22ecb917912a5a45c8d90f52ce4f4bba5e594a385095e8da3e1b240c9591f2161a43f9151392424b4a388510122a48c9b2ae58c20caf2544043c96a27243c2d4a49212468591f16525a6c9721151021642a87912a1a501284c713120622a9591b0490de284485431212ce4e52b216a78378a111e29d5709f10b13e9090d4bc4248091521618e508b91b23150f35c284688950d11fc2e49c8eb18e8f88a88f21a23e4e4b927a254a70950a122a1f4789461724e4978a12d21943b9a621e47caf314ef)))) (br 49 (br 193 (k 8 15 0xde434989132722de4357f10d23c42c5c90d27222a81a9e2de24240426a52490a365d92a4e41764d98515b4849ca1a9785d8c51b218a4bca70628a71b24d51b11e4a8478a725e598d143c1fc238a390d17258c979ae1021fc8190f0f28a96707b1462cc3f8953142c656cb296f0ca314699722068688f29cef1531a22cc7785c8908f534c6c8cd16653a3e1422d48094f2062145c8d921629e8a91313d1424045d86c92d43d1b2421652fab18d32121ea2e4a79534d42d53d47cc7) (k 8 19 0x21a5188d13e314484b90952d4254a489726a4e49e828c5c959304d929e2d440c408953144d4a792f40485ace202364849391154fc4048a90b53d7d0a711e1648d8810a72ca102629722361845a8f2508809530c540c6c8bf92f2a646cb30b51423146c8730d64f8308b52ee42c8486b1b247852c958f52d651d1b0d923c4f94e1b24d454d0335d0f0d32ee0eb2e653c7a85525cb911e1424d4598d913e51c68a1e1722cc6c884865314a747c13e234688911642d50909b2e42044690f12211a2444a8d74545991f1fcb383c8c1179179554b29725384e4a121228c4a98a7789c96526a46c4d9210d92423d42690223e344a79551361b214d511e429c9099a45452c8693d2aa3d4469153045a8969132ca0e42683683d19a2d53922a16480879284c7)) (k 8 16 0x2924044a95921236464c2f89b2ec4041593921242c5d96a31425e3649f2165c827c9091e5848d8b9102508958c52724b4808d90d122a3c44b46751c2e45a8472ae2548f03c89b18a2d5031b22e4d743c2048489113627c3b86b94925651c9c93d1544a823d3916a1a2304788f28a9670b30e23c4509230b24844a909314ef0ef0b554c9582d49f8d3142a98b31dc8da3e0479de3c4979763146c8778bb25e314672bc1942988312a2cc304af1210951729592d11f2563444ac5a93623c4a8b31fd0b12325a12b242509ea2121dc3f89b2d434484981254bb08d1420ce3443fa728a8a4a02364c7))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1 (Nat.shiftLeft 1 40), (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2) :=
(br 107
(br 108 (k 6 13 0x1292344089791522e5d88186325e1e24f88693b27e3068d92f2144bcbb25245c4098a2364c48692f18a31c4fc8190d0e25548a84510221c3c92f27cb9) (br 86 (k 7 14 0x60c989471de43c8b93d25e25420454c3492231c5049e92d25e244f15641b44286311a22a234910a311a2442c9e29c83885511a2560b4b295922e235152e44bc9886918122a9c85d9151423044aa522f21542295513e5c9260bb31c244638794850b) (br 92 (k 7 14 0x12b0ca1e42688792f1de1de8a8550550fa489760fa524ba825176154aa90d24c1cc9787b25a2564b50d27640ca682192d12640c488fa2d4c518e11530e6288a9172263f84b4439290fe5187958c3149691340c6390b27c1b43e9751261261c4c516721c3144389f21624d2f16144ca1) (br 80 (k 8 21 0xb510a5248485a9091ea2784d88f10a9784693d21615c9588da5e3bc4085ec9693925e40ccf8d210c258850e22344091e1631215254f2724192a1154c44bc398b527a524b2848460b2a234390b24c52908f4e446c908c7424a310944c5d44a4ad94328c9791313122a1b44f4951844fa022421a4a493d1ea5949791310e2fa29a478849024a92611725e28cc18871a643c485bd2128d84a8d322a21c2544d88728c4244f96a9488094910a06420859204c5) (k 8 15 0x4bc9089784687f10243529129424951ea2562c6949092ae1a44ac77a1e2423d48086921216c3c91546cb713b20246c638f11010f25645644aa2a2c8650792ca2564849fa2a948aa893424a31290da1948098111a5642c89121212a5b93e27a43c8d92b11b2441842546088a2b2204488f20fa2045189f21a4b52902d4e50108f2ae11e1fc80a1e434488d342c1a41d87d0821cc4249e91e14c5442090116e409290e228cbb0a3236136124348912ecf12d42d44ec21c4f8a34bd7d27a24240c8d90d13e254248695b427c2485d9514bc96ab216a1cc51a121c49485a85a89f25494859204c5)))))
(br 119
(br 98 (k 8 17 0x25e4845185c52125a4548793b4a416c1485510e4fca58b88bb25e52d210af2c24fca5a761a59504910e254518a98e60b24ea120d21f4ac8598bb07d524c48491a62d4ac902788368630d61048985b0621a444cab91709e1cc9316e0211942d89311514f28c39a7e0da1a50f05934c870f613e4ac194c583b32e14c0ec29a5625e25248c9790e0da52497b0a239461ec03d52c8a9465b8fa2561a43694220628444c2a92f2ec1886d1a6409721e24ec9789793b10e7149093d22ade90d0d216a434918868b50fa1fcb88814b44ac8aa925c8578731461ed090b90d22540b248c9d91f25e554b91023c43485a4359509221459ca08ab87754455c8a9414ac55c8a94947c5c49d9412ce45d235f491) (br 93 (k 8 17 0x7f0ae085274868f12b25b88198e25a2342e4c794f4ac9e88f9432b25849693109d0724245c8338d6978238711422dc3b9462129093d2d4304508912724a85193d262262ac9211472a62fa488d14e5155c42549091f14f30a9c92b059242a484e93d11f2064ac95344ac8f10550d2524959821024ac8f88991f11f554552e54d0b293a16d53c2594213a4890d1e21a21025b86089243d59048959454244b510aa484789b1261fc3e89d1552f21fc5522a5ca2e2121dc6388496f4844b44aca68595448490d0af212c292a4c425413a959d64c51515921229a2743687d102ca88b89528651c5e4a1921565153044ac8b9213c4584958a32e529) (br 73 (k 7 14 0x4ec4a8a315a3c4328b510916a4883889f12a23c5188d1532b45b84685a93a488478810e6508568518eb0e6328d30ad0ae23cb52e51f0688a110e4848ba9229e5b490846922284bea7256448c9884091f262ac9172e51516515a5643888a90f2b24bcb92121a628c9193f21e4c4a110f25529) (k 8 14 0x2dc1cc9f2e4304951061225084889f06d32a594ba8a62ea674655cc42860c8508519428c95344344554555392e43c95a0552ca21432a123c42a668a72212344ba8915253d0a315a244468489e214648447c90a7e4f447c47c4514b0921a468acab68508d14c5491210fa3443c93d16d24458c9887d34e4389ea2e9c81ed3111e6549c869a2e29610e21e2453160c9c9465ca2a21e3044f8ad0ad2723048687107d0d24249c90ab29310a590f60ca38a489524251c572b616e15c4a91724656ceb2628aa520b52ca3c53918229a4e44888742421c349172ea2454904d0c24f44e88d0af3045183d8c114668827c6516623c48828c97a562444796a5ca3e0f21f44389512112a6895912b27a12a8b9820d2304438f12d41dc4a8b510e3449c94625626cc188727e4c426c8b91f0f2ac88793128cb9454214388a480522a56cc106703d11e1acad8a3454b94a47f))))
(br 99
(br 108 (k 6 13 0x4f91f1462bc6885d86b25627c438af1b44ac6884093f11a518af27458ca790f23622e1a52325610e1049f9464242bc8d92b19a28c8d0b319a408ca1823345184f8671460d6608cd2051508f1365945986919a45485) (br 128 (k 6 13 0x552462b44e8b52620b5102454518794c4b3a9216a2b433456a62ac88a9172ca0b4a682c61e55925a6048a92a1c4aa8aa895274d14e40fe275472860fe184a4b0a4b49c94b30230232a1c5592d529) (br 93 (k 8 15 0x54466a1e24220c4a94d19a8f80388519a8b92d10f23e0f5256435510c24e49510f23e4c4a311f0de4542b99f2ee90a522fa5948a9751754c5490f51495b4a088d92d60c959292428488f92122659443cf51312aa3d4670c7a3e5556325a29648451a9212aac84e9132362aa9193915528e4b44e93943cb284e8a147d0934422e4a51f25a4ac3f83392d2a22464c420462c9895a2192d5648707f102154968f544c0a61cc5088d90247d1528cb903889b21e5689f1464b4f1) (br 63 (k 7 15 0x2464fc4d92111e2cc18495a3e14723eaca2a21a4ad2911510651c3488110a07b2743b96511e4546095e10a23c8596626cd108721a0be9ea344ba9312aa898b510e18213cb587108e0ac4393e8f8a19232521cc1953f2568582045b90e8a9721824ac7a8790e24a44089b16a214668b311e2bcf1) (br 78 (k 8 16 0x1ea4ac44d311312f25254b14b0f22b46115505a51c988aa9ea08f1a45195504e5c84186b10e3449087112a15a5a9429c87a97d2ca284408692924282c8a31721e43391307943c21e4795747c23c3c90f15a308870f512a2928f8ad28e48496a9612a2848542c8182488d2623444842b44192112a594390923d4234908f52ca50a7222e20c4e4a890b21c0bc3185f13e23c298c128cb94541069597309b15e5a8b39211675b4f51464e41849c96d21221451aca29620c438a485904920428c8512a20c574542d48a94907914c2d58121a5341e4a48b559c5197212a2b4b896d2ca12115d1530529) (k 7 12 0x13b2521ea4ed150b51ea254a08961724b44a8ca2ea21c5c8f119a958228d12fa09f2261dd870de23cf10d2568a48cd0ad1152e450a6226252c15d494a4344b394327e96a1e1792aa9f8b521a5243043c8b5172146b38cd4ac6043c88110e3c52d51c594aa8b91552561946089527c2543c8872d42545a9832ca524a10a89212564a5a12b51f))))))
(br 91
(br 135 (k 8 16 0xb095323e52cba88a8a9a965c8a10472a69789d89d29a4042b97518a28414d5443088d28460a5227a4a450a124e49509f0b52b44e8c519a2564ec968aa93b13a52c7aa5e1261847919a60939030ada4bc58d951ea5089796d2c25549d9393c41fc6989d2e5171090fe3345256111f25e4c49c90910e34c3c88592d22a47ca998210e404af0fe4789e9832621463f91725e4b44b49ea028d8518468fe5c9a22724a4a49752022721e4b907925e42c94894b02608f110e2364e4628f1334b3) (br 143 (k 8 16 0xa48949392122746541b90928c4a4b191b163236c28b52bca11092762bca692930413a20cc115e2849f14b2922d4848cb0bb4e42d47a8d3292124419091964085793e2562924ad4d0af4ec4ac5a883102949829086683c96316a27c408651a62742ed293041f4909631212c652d2927222a0f49c95e2424ec8989d34ca145c2146089f06b3325344289f1a65d8608fe21234c4bcab9311265787f54c4245094916532a5548a86d2ec811462124c497850a5640456a366884546885918a5191b2e427aab84e8851fcb3) (br 139 (k 8 15 0x2742754919a0d21fc498cd1e427c5a96525610423c9483c8cd46c338811a68a84849793d1eaa48a48392562428a9654a4bb0950fa4a48993a608b792329a51c9d92b21a274564b18d3176524b292f4a42748a8590950fa4bd1b19a34c814049c8b294d37a3d4534a3b3225e5746112f12a2d48a8c52c6535210b522a6f4c10eb4344ec9492115d3626649092922ab6a9215e274be9011d634c9484a9851f4868b54e4a109512f5244b53912d2722824ed152025788a88f2c248c969022025548a8f510109e248a48f23351b159434d104ea2a314b9) (k 8 19 0x16d1823d43d4a5ae24ec6550914f18246cae8579010f4a5a524e4424a595d14f1ea274a5a524e43ac7a90b2e49f12b2722624b4ca881155304bb1290a62ecc292b272698988b932a8da1a1821822d47d1492b64e48693a0b2124669091772a646c8689d16a5d4b898d2b64e4a11e25d85bc69a524345d5711e2634aaa161412925098a9089d90d17228c6688487d0925944091b21a5d8578cd1464345251b404d109d10a334629010651ea274429d642cb3))))
(br 87 (br 139 (k 8 16 0x13b2824f4978670b51fc2b4aa8d12ca4f44697617647c4545f27a1e49d9261a2484968a15840948a897a1e22a594469421fc5a8454c116a498248ad16a1f43c8d11391ea508e6a98c51552424bc8091f25a5344885d90325e2423e85d9032aa454454b29423456d1eaa484058129a4f4b689e98f202524a09221a22b49ea2a1421f4329635945aa724e8879631ea56c608932023342563ac4689232c3acb19211f4404aa9152ca4856d1eaa4a360690e26289f13a1e41e44f91b25630515272788978eb2c65b4de8f506b13e2b458ca784e84910a27c3b2ed211bd22a9c8628b694d2729095d0f52926143f9150ee3c8b53c414f2ec3b87f2564a86505da428a982948488978f129a5c4c512b27a2cc32939274064399a2334d9) (br 135 (k 8 15 0x4708d302215ab16660c8189c8a13445243c84921247c254911423643648a93127e1614c497a062cc8f91e13a2cc6c8a32b21e5290314b32da4ac519494a4979e22d628c358471761424a8f103988523e4e89691f2564bcbb1b2688930792521c4808a11a2364b31531e281aee1a22cc4acbb9612523589c8192123644a8852523c48db06202274598911b23451f59c8708f1e22846c89787f3063385d8730ae19c8a85d89d93a5691b19a3044545d942688808a11222cc2851b13125a46c5252b15c4988d25557) (k 8 16 0xa991b0fe56c9e86d18a18a5989f0711767884ac6b27a56c4689f166508599b22024e46c84795b1b21955334423c8d8930d91222843c95d2de18a5bc358fe24c5d93e27246c3c8c111e3c5031011b221c56879182284429a2338478731e231431435aee23623480ace0ad2ec478d11b24048715b1663043f8f112b10e5d8d94a427c7889120223d3b1dc2364c43792f25627c34c6087311e2b5292ec9d84f8913146c8598d92a61ec3651b59c214b3977142454759631b213a64c9f95d18a365290c51762749092b25259c364688cd4fd5314929e2022cca10f23651b21c66cda89d0ae4fc9784888f0ee9c821c4893a958aa9492624049585088f2a6a683d86f0ae3644287f1dc2ec568668a154c873443641fc809490ee3146ca36274b355d1f))) (br 79 (br 135 (k 8 18 0xb1884a7e5b5292b2344a489fa5a52c3c44a559296b585746b25abb89c9011b2314564a4a52978a782394f0a30a353d3f0b93450b0a36fc478a493d17250c28c3f90110a9590312b11ea79761a25d49ea3e0b625628c9493d15127a978a991e5d89e9291b22e4aca3ebb8a489d2122cc6895d1494a4b194f14d2ba4a52b29610a4bc94a5a2561467894b04d88e214598fe2023646b6ac3644ea3eb390e10e3644c45249885b1ac3c8b38ce21caa8f52e44f43f85754c22a98ac227a2b4949612aa454f10a11b22965c4aa97212252c9e8a1102b08a9959172968f117327a10e98a5e8185249c96128c508b91992a634c5196121c5649688518234c9e9011b247d3b3454709517634c608398bb073176ac96323cb382b43586569c670d932c3044895518a2e4ba9591392b22e4ba9763652d28627a2cc3f8f51492c22e5434ac2524f4bb1263643146c8931729d8f54bd17) (br 143 (k 8 15 0x848911b21b28b85954b18a2ec4e8424bb27e34c2b9422120ae1fd850a122e4049088b856524b511a1021945daca6081c4958b3274468c13652913922a52c2f87f08e1764792f09583d0651fca308f2121fcbb15a438898bb13f0522445d8872264789c9494bd172e4304a396b1961215dc3268ba965d8568428c115a51c4789e6996754c11c1b87325e32c2546888516a2446592616a3f8d914208e27a53d931425d81f8570a66985090117658c6c8508c5202365290d125634d5307f0c12561423597634d170d918a4bd671dd6f) (k 8 17 0x488c51b21821e44896a2822448a89213a3d45c89122a2964bcd95f41f4568389152e42b42844889d1724796a25a484489e20f22e4c11b2818608790fa1c4508898792b4d30608791421964a8f510a25e4f4908c1275290ad14f0ce504ba93a32c3fa2a7586296d2aa1dcb094f29250453c330d31631d695a9625652d751971a2252a78eb0d31b2ae9394bc3151303332e62ca99632de9082981d0ee4f4688951ea13a0cc8513d1ea3445c8690e660b260855b43e86992d182948a48574e4898f50c51ea454b9284bb))) (k 7 17 0x42421cbb1472e221c8a88d92f26cac9722b22e43c83d2b45d4a48b18a10ae4ec43a7e5181e8bb15a16a1945f4ad22a488710531ea5083049793d1e24d9010b52523c43c9631ea568a120417246c97976236809153446ca2e28e18c439612fa34cb884396128cac8b795727621c49a7a14255ccb93d15a5f50113d1a6564bb1b213628c508ad1312a25d93d1b29789c8bb2b22e52d40c364279010f51012064a8d945c364488ad21cb3)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor ((((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1, Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2 (Nat.shiftLeft 1 40)).1 (Nat.shiftLeft 1 64), ((((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1, Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2 (Nat.shiftLeft 1 40)).2) :=
(br 139
(br 108
(k 7 15 0x1030ce2e4b0826a8a8cd2ca27e344668834f50f23e30e52c8fa560f2255011824b84044791f21e3049531c4bc968d10d623c3388a9820b619c688c12cc3c853d2f0d64ac8a8550f24d4b927c0ce4bc48c8693d1944b90a1ec46c958852544a4978a688525e3393507f0be1ac7b11e5c8b292f2b24f42b8830da6094e2561e4b291326a1221e49f16d10a0b4c710f2ae40cdb83388312e34cc514b4d49f89a8952c221d6329c9d)
(br 92 (k 8 18 0xac8b18ad0ae95962cf547c4ac9681d21e5d8358870d318212cb189a93f27c56a3e2fa1b44b83d182284bb11f2ce51c62ca3a262926c4969470c460872b28699632422b44793f1210a11362b4d309f30221c4b92115a5a8c124c0f29a89790a25c7a87a9630d325a58cc094356415442a42638c129c4845096306b59425c5096a15453ca58554d46097694858c5d99b142a19232fa54c284cda7e6345f48f9532c22c253d35252ae96d0bb1aea486b96329e0cc5b9495545241899126a4a4608b088d0c63c89f93b26a5b4aaa42a58d89811820ad16a26c4fac65552114947c484b186b1d63043ca462ed594544ac8692107b26c898a114b0d644c979210621a4508899210723bc6b86b142428159031211064b8959423887b2d42144889313625c44c2a94b25e5090f2ecc5) (br 148 (br 96 (k 5 13 0x2d4b284e92109316a1945396529a3c8e497d242674b89b116a6a41844e9891f4d282925549) (br 128 (k 6 12 0xae9bb29a69c5bc9e9692962d49a93a1e45a4a18c718a5741e462a9e6b85096515a3145a84e8d3296b3ac60aa2cc3e96312a25c2d4638bb12a5688d18aac96d) (br 120 (k 7 16 0x15b11e604a199d14933a1c4a695d56450ca49472567a84f90f3025a4ae8a4ac6256758f515a1a629c5683d457275670b72862ecb189b14e5b4968a790f25a569671a6ac90e1632924f94304d971454275351432925a9766343d4628c70bb2b650ca48f52d4539ae1ea2d48a95d25a56a422d26742a92b2b61f4ae94907d0aa3ada90b514b21eb295d25a53c46ab216a5244e875897594f54bc2145695b0ce96d3d45b55b27479) (k 8 14 0xbb06d13a13a909b530a8a83589d2d41e44e94d27a5c42c92a3144d45a8a796325443d6709d4bc13a534950bb13a6645918a2493d0c71d658c4ea4205a4d48a9631e45512f33258c0f43689d1631ae5aa4218a18a5a89d09514e1cca48922ec556a458c8795d25a08f0aa5d89361415c35895292176b285d8aa4289089785a1a42a92d21e628bea2ab68a696526a25a46d2125e1264d45392e22a5949a99925e2c24fcb98554849d0bb25e21c1acb399925e958772d47d07928e23e6389096e0e648c4f94e16a2b46b87924cf5)))) (br 172 (k 7 22 0xda20c7887889d9732fe634b29672b651c7595d1061b4789825388a8592ec1e4b1a0220614e9f90131432e26cc390317655c6998a1ea61c1a55327e3153d0f22a62ec86a02978d48b515a15a3f8972022c65d89e95d17655ca59630c54fd530d11062ec8098e8f85d8568831e22aa50c9f8c71e22d54913f584bea2a23e114ca98a908538c51821e52d) (br 180 (k 7 14 0x26a3c429c508b512a44d4723e30447c9a83511f1a22085099ab2847ca79411e2909811631a66696d2aa8a8c296522a554274b2a5e808a398d16a47c634b28b240459c2285514725447c9786528eb290124234853c908fa404a3b7a45423c8a9351662d44a93f1826685089522ab6a9212a344aa90112166c6088a8aa2024556d14d27e4bc8a93533479) (k 8 17 0x12b29a234cc9210c52549a84a8b2a6a4ec5945950118a979216f42ec2742084e91f1769a94d22a5a88d94d3141348a982488a39012ca4556d0610976342547f0972da4ec4784aa5e8085a93f10f4ec3c49d8672dcc53346a4b38ab94f4d49d94d0c516a4d45943096d1a22448713b2ca4fc6b96d1ad3d0b52ce4bc4bc084492846890127a20846c5da9a4d43d88f22a21e1f4a385d98a24447a0212e4f48a89f3445092a1422c25b44ea9a5f52109516a26a1ccb289516a508c5334690b304d1661f4b712a32c428be8b31913c48098a04910a614be9012ca4556d284454454953043c49a8eb2762361824a9660c61cc638670b6484699631665099a2c82d4c689529a4e9671822361228f82ccce92a194488a116a8099a23e404274b1aca4542842a8951222ca598aeb68f21822dc4f4334498b55944e88d4540f2979212fa24251cf129cf5))))))
(br 67
(br 119 (k 8 15 0x34c9f1a216a2143ac338792b4a31362544a45a8911d631d1f0911a616415c879492e43c8c087d0da154848a11a63ac4aa5216a54c4785ca1e3ad1f24c27a4bcf112234415c52d4f21e47d690b508547c4a8c742431c8782a85910a518c593b2b441860c4287f43c2b93f1d64ecf12122552927428c48961252424248b709d0f22449a95a254868398d31e20d460c850d713e20c9aac21463b89528426a1146d0f22922c8631232ca21465085136244479a65c94e16a2e4244598b90b92d50f06f1264349492d13e2d43886712b2424bc389421dc2989d34cc5) (br 107 (k 8 21 0x4112e27c43d290f222a1a4858cb12e27c3f8792441dc4888f0fe78885a123164ecbb88f28e4fca49290fa2d43689493125e2d42d9760fa0ce43c3f8da1948588325c3589f07d16521a1948516e23ca72e409e4849793516a40cbb05723c3588593e29c40c9311528e42c8495927a4888a8a707227c40c4f88514e2c8638f2244f12b41e46987d1262b44a8c716a508388b712912a1a446c6594e2dc4da1a16e14e2dc368bb4a417c978a11a61b44989114e5ca4214e25c5c8cb27cc50a311b18e3288525e314d9) (br 99 (k 8 17 0x2163ac42c8092b52c2995922613a3445089b1723645db3e1b22ed8f1461e21dc6889d91311567c948d61842144a9b24784a89b1592261d6b384927c7f0b9202378948b92861bc6c88f2761a22844e94325a3653d13b25640c58c818ad1465b4aa89f405671412d24eca18791b26691319519a344c593b2a6276949692624b44b5032f6aca9e13e23c4d89525a0e61b5010b517227aa894b236334849760e62d4518671841e413c8ab8e40c63d4325a16e2b45189522a5542b49f1492d5011a24249d06510a46c968598832544e9b2878349491a226c2e4138da2545442485683d1e23349b0be2cc4b8334ad0ce8a8951fc2b4418a4a2a25c689092744b4a18590ce28c26c9f12a274d94fc1e45189f06b1312ecd11063645643c8b5292292958d918529228e53ca496a595290a326244ca8a6a808a695126a5244e85d8970e22ccd108307a1c4a13ad1f) (br 135 (k 8 18 0xa12921f44886b13a1fc478348651ea47c4784d86d364b908f1722742494e0fe0548f91513a568a30a115a50c6c8a394352c19ca18969ab21647c48a9e3d56725e9a85d8a185f1769e8a323e08e47d7729e2125dc3c494a1647d670851a62445d94e958568a78a724c5a8a894f13e1ccb4885292334a12122122b4911492521c42297d2b223c538ad4fc2d43d43489f0e6508ad2d233448a6a364950cd16a1b47883d1060f15643c91b05907a4992d21425e858419263386c87312e2a63f91f27c5b8808d913e4786c88f16e539660a72ae5ad2b0cd4bc988508f15a44b55912b31a0d4328b51993021e4958a59494d5152e4274d940c3343c8a321254c1f44b93a3642dc5689d254508cc9090f211e27cd92e4d1) (k 7 15 0xb918a106508628b911c6581f48093a2ec951b22cc5245a89717628c6c84e9351423ac575014a43144e8ad2c62ed5308f15a1f4b927c1f49e8c593a21434c6b14e29646cc50a5a1aa38ad1572a24f49a9592522cc4b50d4045649484e8cd1765650d3c41fca58d321a688a38339462b46297212e2ae9a8b30970f22145994228c688b947cb7)))))
(br 148
(br 22
(k 8 15 0x126296568538b72762845682a8650d61e4b94d40f41dc538b752cada2a0d66285a9a71ea6445b8a39433c4bb84e8b916a2845ba9207a2746c8b51e4404a48f11c313a3651511f3d4a31491e213a7a8d91829e98e1ea4545a8538ef56c3048a89d364b30628a10d72ba5a85d8b51ad2f06525e2dc2a8a116a51a1a0d61b4a48c51721ea2922d4628bb2965752b4bc8a85187930e25c9d85a8a31ea8d825c8698a26c568a31ea978498ad1461fd3f35c15a27441a7e47cc706b8f113a8a8698b9166629de12e274498778bb2e22b4c58c707a8a86d30521)
(br 4 (br 154 (k 7 15 0x24c4e9612f632c8684a96a06a255a90951ae0da519211f42d41e449a960da9ea622965ecb298b3d443c7795d22a2b43c8f50ca2d443c3585690f04624cad8f26054b11b18e3bc8f85a9769097219917625ca7aba4b459852d310aa65453c96963292a398e35c58cb3a3e8084e8d736451c7790f29e274328550552d4f1) (k 8 16 0x2d90f2c62b45986086b86b93f28460a422b44e9631668a83c52f15a13a3c4a30d65a84e94f2422cc5a8b93d452c4e8b31ea0fe29c8693f11e3bc3d4d762c950bb0d712aac87d0b3092154698f10971722ec349422c90131429c2ec7790f42443cb92b236459c9e9490920520f4849824046c89594b3061b23043049193f3bc6bb16ca92a2ce31c4254b11f484214908859ae24215b160932e45d8a10920cad2a920d228c2a9e25a8b695910a1ae2ec109b22d43bc6b8d61725647785a93f1de6ba42628a38950958b962d1f0b535cf553462cbd8eb21e29264c848d74fc8686b8bb3bc0fa5a8d7163454328f50d710f2866384e9de788778d73146b0d721e2ce52c8790922a2147aa5622a11c339671ae12629c568ca7784e84e9ea1e24298e434a31492c64241951f1ea35c35c7a8b68f55252b0b50da2b4808538d943c7896613a3647885694f23e274f50852d4c71e565)) (br 49 (br 99 (k 6 11 0x4f4a48830b9154788a791f05515c1e9ea214284b51430ad4f478887a2a1ae51cf510a2022ec8788591f4f4ac96a3584e82089b0ee0f46c8aa47c42c4e8d91e24286b9ea518b18d72361fc5d90b159176524b18b747d21) (k 8 18 0x28c6c8ad13f27a3653518207f146a693b26a18a2d43585f3ae25c4799b0fe54d3f0a490b2d42a8f518a34c9fa5e9082d44ba8e5fca786c8951829590b0d2a7e97a1a21a4ecad94b2a257453c5c98d4847a93d0f524256ca586092b20286afa13ab28569662924aca388f26a5fc8693b1a62de29c6285b21a34c7a9654bcd72dc2369a8bb27e142908b318a32cb282ed3521252c106a78d30831f4658b92b22b5211665ba3e29e4f43895d0a70faa688d07d16e18a5a4c28d22d5011b20fa29c9e92d0b5176274a592d404c08d94d46085389507f6a425c338c1364478712cd0f0bb2424f41fc5389d2422a83f89d1e2428c111f10a3282489d0f629c15857106304950a72924fcb585393a2ee51cac8a31668795b45434c268850d60e62dc5d93a10a4a8b3314ef)) (br 119 (k 7 15 0x3c4978b32b43084f4a59091723c4ac94e4bc2d8b330428c3991f1261465d8538b70aa788518d71e21e41f45c8931761a931285350c10f25645992313f2462b460a42126284568c10f4ada2a0a72749f87908311e6386b9460bb4c4958d71062748a9822b4950539764fc878b30fe16e2ec9d13e254c5) (br 135 (k 7 13 0x29229c4d9732764c414e328cb1363c86289d0ae1fcb389b06529c6b09710b2765b8b28b72ce29c62a5e9585089d2c63642746c90152c524b38d90d94f46b4d445452d011e217259c4ea7e5185089d10a16a2845c9591b240442a9615a2e46dca489d1b22e48510108308c4796a3c89690114f13a8a89690a5198e10a172454d926a2d4b3) (br 107 (k 7 11 0x1ea4d458c6388211e3045b8ad2544f8a30b94ec26a8d90d0c71761ad2b51c5fc6587a8b51424546c9461ea284628b50a66986c96f2a61fc31d4746c29c6c89328e1043593b4ad3f0a9a425948688495134c7a85190d2ca1945c8b51213146ca7e18208a5f45393f484808d946d2f) (k 8 17 0x364608508c12c62ed211012cc58cdd94b09e0cc52cbb96332211d7f1a61ac1dc5d91e18a53c508ad32c1b22ec8092e1b45cc9e93551ca327c4f44b87f18a5245d842880963254208909632965d86b4ac2ecb19010fe2365ca6a2ccb714314652c9e8b509514b16e4fa565349186c8418d917628d951853064f4851e22569a8f522a15a4ec7aab2a78419430fe23cc19491e2564a7afe07a20c5d8a48c156415c4f9d62625641e4b19952d4b29354046ca3e2923d49089d9e251c2865389b4ac2745a94320c21429c368350aa0f4a113a1065a8c11e450c410a725620cca83d212284478d92543645389d28d3f31c1e43588d95d254d48ca87a52c2b45d9712b253c5f4ac94f6a41e95b18a9084a8c11061045182087d262564bb12b34d0d0ad9d6434b30712a242c7a8a596e46c5381e8b718a29c52c5a9492ba314b9182908b347d2f)))))))
(br 49
(br 166 (k 8 16 0x13d2745c87b16623cb28329962a2574b18d31a21a6808b90fa52cac86893b2024c56f2dc2845388f8a387929c6c8cd20c46c2d49aa3e5d850a026388d92b2fe216594808ac93d27662a9e2d24ec9a8b92b24842364acb92b26285c93b26a6ca7e6b85d8f118233420c608f22566449a8a991b2de2a65bd1f4f414e8f8f559c98a9218e0952064d53d29c5d92d36447cb392d06725a5994b42416a8f96125a25478ab2878634a893d1cc4189e96a5942ec5191324247d691e21a927e60d2b09d14e90935262a488fab20d71352ec4d2e452c8f91312a4b45c959314ef) (br 157 (k 8 19 0xa327a2b47a93518a11e4a8b31611b211e4d43045723e28c5854725c4aca193f2aa2ccb486283122ac38cb26a51c4796129d0f0ee1462e452d2f29e314a38958a319a32c5a8c10f2564848d48c119a3145396634478a1e2025f4eb2dc4acaa93521a2547a92125e21e85850a0213f2a22552f21e62886935364d713f11e2e48f9471ae2d4508428a116a19c418c114b242a4823a124e8c893f1ae51c8789d0e6284a712d26a6c98e2921662dd1f0b92aa2446084721a1944349529c29c4e949314ef) (br 184 (k 8 18 0x1a93129e594aa8951ea2623d42747a8d61764a9820aa1f49e96523e6282a9421662dc6399a0c514ea591b27e3d41224d89d16a2846b17d27e234950a118a668d212a236454469ad31a9896511513a404688911425542a8955b4668f20ca3142a8598c733453c988b513126abe84e97d18a0ca3152f1accd86089d1423151308a8d14d46292a22a47d2110f14231c9099a3489a91513a2544048a9ad0ca16a46c8aa6a9895319a3cad215a15a28c2a8f21a41a46b06915a5d8a718d262404aa89091f4546288a931182484808d2be92d564594b18f50b71a7322554b294e8f8b50c725e35d0b0a31de29c568910da0442683395931a304552ec1545a92112224250c9f90322647c971362dcc52e431c6b9472b647c31d512422422f62ed5525a2a85189b11a304234f519428c4b96513a5a8954242125641784791f09526a539662ed0f12f21a4d4d710f19a21e424ac9134b48f91531cd9) (br 135 (k 7 14 0x13125e4b4b389519a13a554545352ca3c8958b718e59c7794b10a0aa2d44a9761de31c5d94729c3449794b42c604989552c651cb494b47d0914b13a4d43f88f12a1034d49684aa12538d71766c8a994f2c620631cb08794c4a896525a3c559) (k 8 19 0x13a4c4668c112a2d490976554538c50d121a2cd0115128e5dcb69552ca29c6288985b202594759211a43cad227a2ccbe96528e34453a122e44c41c52b0a71ea32a629350d918a242424b991b2ec9514918234c6ca1a9788592b2422424bc4bcc52ca454b90f25644544a92140d4f35c27440cb7af653c9090b31c51c6b92112a07f2e4b481e8f2424a313d2de1ac2391531e1ec2b8830fe7589089d27a3144f4a394e819670968eb2dc3f8d718d2ca5448194e3144b53d4bc899de29e4f4a58c51a6202574b28809651a6b795929e52c9733e1fc4f49a89707f12e4a965166538508910c251c5b9de3ac274759471de5245545a9954049a92108328e2d4758a12925553d31d1f)))))
(br 157 (br 22 (k 8 18 0x7a98229c508cd0c713547ca392127414e31ca38d73d490a7a2a620c2c8670ee244a38f10b512e28cc71ae29d1505a96e2444e88f92f29c6ba020b7334c50a118a22a5a8808b314e28c53ca11011ae4845196aa483bc5b9a231c35c5693514e508f23056910316a3bc6b8498d6434918a71210d631c53a2a0de47c878a716e1acc52e414e69c7319648c2b4488b95542dc2e435a1631c2449d2d5090c722635c978cd14b19a47c23c8f92d31c978d762c788898cd314d9) (br 119 (k 5 7 0x1a61824bc9a83989127a4a94e13514e5544aa7a4e85a8b91a643cc5) (br 107 (k 6 12 0xc12022aa4545083496a315490254518b531ca99823c48084b98aac85389a95151c8592f22625e6297217221a9791526a44cd9) (k 8 16 0xa30d64f4808c5115161564968d92a24bc4c45c9512024f4c38d925a9a86098729a1ac3c4278d32aa54d2f4ac08f28c6993e4bc6c84e92e146184c796e688a68c58a363ca3895b4e4bc628b19612de2b25849e9351e24b5472ee4f8304788f245429ca318a4ba060a64bc2e49794e23c5b85b1152624bcab88f334199668784189716e43c2b45989f08321e4b85386b2dc27c4186b1262924ac498d14545aade62c4d4d918a5c8608d91661dcb19a72ce34d5347c4d49596130e4b466ccb9872fe17c5a92b51cab89092b25a9f8b7a3e2964848f88311f1cc9184b87310a40c608a115928e48cc194b1835555163420ca4851972284b48a4a428a8254a69829e94e22a4d4a186714644c0d68a92d3044ac688411064a8cd364364c78b7146146a792309f22a28d3f0b52ee0c48192d2622125246b149212518a48d952d0f274c7)))) (k 7 14 0x4d47a88f9351422447a8d61823d4508aa9351ea3c8b528c16a3151f1ea4d4cd2622aa2449ea4218a4048f87791f26a8988f99a48428cb691b2aa2aa909355242d42a89a99a5b4795a42cc5389892309a7a9511222842a95513a083274b542435c5d85d83d07f0ac26c835442448f8b70b714ea586ba266297213a17235d352ca314d9))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (((((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1, Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2 (Nat.shiftLeft 1 40)).1, Nat.lor ((((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).1, Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 97), rootC1.2).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 46)).2 (Nat.shiftLeft 1 40)).2 (Nat.shiftLeft 1 64)) :=
(br 52
(br 148
(br 74 (br 86 (k 0 0 0x0) (br 108 (k 5 9 0x11710f32c8a88510610a29cbb13635c4ac9c85913e05932c4e48f2bc9d) (k 8 17 0x4844b8a1976578b490b17625cb5097176368d493d21a0848093a09d4ec5756313b1ae2bab1a423424044913b2ee65c6b92b14b4356909094b22e6653d2b629e2365d89d0cf94b27a478c24ad71292d4831d6b1de3a62d430a7a988638a58c72743c91b27e7aa6a0e225c4e8411ea29c3d8cb0758f518e274b188b87918e2756d4e4684b18b793f2ee5ace1857262685a51844fc8da129e8a78bb2c60b2256d49636548481848f97613a6a5955b4ae9694842ec4183313e1de43d6b18aa5a9a27659ca78979992ce485491a512b4fc7794f53453cc197925e4ed390ccaba5e497935167176274b198309713a2ecbca96b484d54b18510d6644e969534aea42ca8ad86391b59c979495b46a4574a789f96a50d690c210627cb58ef52d3109314b29c1c56327e1764fc9d25e7aafa1de08c8488f18e32c868730e20e229c989092bc8d))) (br 96 (k 7 13 0x1de2bc3b84e89f15e1dc6b15a1e41fc4e83f8ad0fa9784e8d715e1f46b04d8fe1dc498f25a8989492ba2567787783300903a6543b87d1deac98315a2347912b0ef10627c6b8b195d4acb690b5249d8bc8b18d75253f48515) (br 108 (k 5 12 0x4d42a95922a1ac5390d06b10e1c49f25e10f0625c8869361544292f0ca4e816c3793a2142146ba1a62877) (br 120 (k 7 15 0x14f2ba534b69492720ce34c53a964acb387aa5e25e3144385793d0e64ac6b27c2dc4d94b1761494ac9193f26a9092f3bc29c3698e0870fa5a86515e1fc4988511a27a5947a8b5274628e21ea24c3e8af16d2ca3d45093a23479) (br 92 (k 8 14 0x35c1fc1887909e4bd0f1d616725e1cc8aa1e48423c338713ac9d0871d61e49712d0ce18a21c96a5e56445c96a425d89085a8c53024849f1d6868a390f0ce23c4ac3693609b11e3c92f2ca214ad14231421c9c94f0f23025b43596559c59475a5e0eb4d5212745841ac4295d4bc53c9596f23e4bd212ecef08f89d684a489a82789b1872724b48527e1ac5719525a22e47c5688d104830b51ea58c218d75252108a93526c4b82b935342004868a79a1484a493a0ad36e2b9491061081e88311a3889c83d2848714b0855243688309710a2b83d1e4c7) (k 8 21 0x15e4f4638330af1265689e9212745d84e92d0ce24c128af3064f4638970926642bc4b8a79832769c8d70d318e43a4215e2742bd3b1ac5db5214e6a49888718e2ec3506d0821ac4b87927e05514e419a10da6392f0c712e0d65d93e7a85687d1060d65d89789707d1061e49793e498a482b27e47c57897274b509f21a1a61ec5d89d1ac2bccc92b13e4f43b90d2924398a1d634c3b89f16a25c164c713f11e1dc4f8ef1ac43c7789d1e424c4e8a596350cad9532de5249190b2764ac29c5789d18e5253f0eb2920bb15ea79394ac918568d74fcef48515))))))
(br 139
(br 108 (k 8 15 0x272428cb11e4343b89a90d2561dc4d4868ce3c44292208f236368770653c48d08512a628248450c71ec4ac950ce3144284389523e2ce434bc9612144786758c9d18221e0ca4d48d8e231c21c0d6454499066887123c4d48d8c29392ba1b50108f27a12c1c4650ee4ac950a72561c43298e468868f10ca4bc9e91312a4886286293e1944d4c70972c61e467cb190f0cc9527445448982578b18672b21dc78825c2d8332547895e0712bc4291b11a688c51825d88692f20625e1e43392d18259c389590fa3149f10310e1e41ac3c90359c3149d90f4bc9d08518a194b092d44cb9) (br 92 (k 8 18 0x29c1fc4986094f03abe9432b444ca4a063d46884f92d09f5e4594d08852f220c6b27210a1fc698f521c3d49d93910eac85092b0ce46c9693921e5646a4a592344cbb51c44c5689089d9472926393a344094aa9212923d49a8391764ac0e43292b292778d167c4f8b38493024bcb195729a52cac82ecaea6a5352106d0be2dcc495955451d4913427c4bc3d89729227c9d2d51f13914947c8d8788b512e46d3513b2f250c9f9391494d46b1432362aa46cf11a247c8709f2a652ca18be9232ec0429a8ad35c53c91aba5b49d8b0a920be54cab9433425255509b11a0a49195309b2c647d7d26a9ca4212e17c2341aca715a6390f20624627cdf8ef32643ca4a860ca24d3b07d0da1e4c286243c9a5106c2aaa9cab28a85083887b16e19c5d8878b70f619c5d94e284ef20604a1642290d10e16a338b727cc5) (br 104 (k 7 15 0x2aa4b49a84d89f2023c826c269652ec49865202ac86684acc72bc1e4568cd18446c9595514d0aa4d40eda11844bc479152aa535010830e623c46ca689223e4057d5240c45a50125a4f5592ec0e48a89f1362b4932544f4da9010f224c1e43291b126404cd1210f25691a2021b4468931ea1f4c10c726a46c8f92b09534e5347a9a1184269650fa11e4d4d48a7a2a26ab2a921ea0f23348f12f27e8d9265090d) (br 120 (k 7 13 0x524a118221a4e49192b334ac8a493929644c584b28f52aa304a1941292ad9592ec2145a89d32a1ec5d95b13b25628e43539284564228e2628304ae91a1d653c3c86b4d4a093f27616a114a99414844ec655215a4524628c156515) (br 96 (k 7 14 0x2745a93d0fa6a47a8aa89e86b98e46cbeb521f45d8f509d105210af16e29c3289106540c8686d1ea668a69652022422348da2a194228aa9652361145a86518e3d5491e43342564e8ad47c484b2976405690b706519a1f4ba96529c2b4aa9262265d8f517909a1949e9010cd244b28ad08a3d415a3348d0cd2445a8791cd530a72422d48a90131d59) (br 72 (k 8 18 0x43c1786711a1d632c9d91f25e3292b0a70da23c4a95e26c5d86590d2360d41764bc5389d27a32db32864a8908cb0ee27c36895454a110a09e25432c3d93a2ec8696a2fa40c4f86b12a32c5f4b194d46c52c9d9a5434c509587727e25d1b29e54c868b5334454a990111e29a1cc5689322a5084d44d839254908ef0da4e82b51b2a66688d8b515e2844e85789d2aa2d42748d95516a19a9a0b546ca5a6a235491e42ec9689f15e5f44285693d454aa85a8388732544f85394911e6b462a0216a2ec26c9da428a8a490114f0f22545a93d6b45544da9a2356f27443c508cd0b515e256d694927a04646a2a22a235470ad4041ecc554c12a44c9795e51c5aa1a9c818c8f17515a54ccd16a3142bc9c95516a5344692d43559) (k 8 16 0x14125a59458489a6a3d43d44b8cd11e31c46cb084ea564b4bb51c2d49092f2ca27e13a63a6a8f850d7d2ea3362bcb8aba5848d91f2562366146b96118e3349da6a8a8be90d2ba534c291540421e6687318e2744a86389d22a1083d15a40451cb09152361152c253b364b480ad23c8c50538924ec3085d8c72a64ed2111b3b65cc6389d10e35c9f941594404a393d11b2c21b51506a1f43c8a797d2ee4ec6589321a66a6a0e632c2b8c711e35231c684bca9a4d4491a112f26a35c9da02be88787b11e32c5d87327429d0d2540ce1f43987b12a4849d21a21a1261dc8f8bb12a23e59c8aad2d48cd5c4b516516a43c9782489b1264e90d315490af11f2e64f4538b68ae454951362c659cbd91318a47c5a890a2a59440463d152cab68628955bc9d0cd14e27a4845d88716d275150831761e44f48f11a1c4950cd2d4c709516a3143eaa626a31ca38b543539)))))))
(br 67
(br 119 (k 7 13 0x1e23ac50895085244594479a61222d41dcb089da56698488ada464acaf1652568798a18a50c584a99221f45c82143da5650cf11d628648c58c6ba7e9086982132a60c488f1565150eb18e16a2542755324431cb947c4d45389a8eb23c4685249d12a27c5a8c554c234ca93b2b22d43c8428e22dcf118e9e8698c711a284d1) (br 143 (k 7 14 0x15316e1047a887939202108b50931d625c831850ae1844189c91502a8d61dcaf15a8098e27c2bc849552a62d4554be85793a4549c8bb3ac54c8da0256423c4e8a715e3ac9f24426a29c3e89710a244cd18a6c84f87d13a4ac4997212a27c5d84f94723c4b8a109716e0cc4687906d0f24548095a284c70d92e4d1) (br 107 (k 6 14 0x15a15c3590d14e23c4989f11b20621e40c859152d44f90d24427c4b8bb09f2d45b89b1267884989527a42c4b8b518e508868d31e226c5b8b90a71422e49f1766290106509521e54c5d98a25cd9) (br 99 (k 8 20 0x8f19a2d25689f21645427c4b9150de63c4794f09b11a27c569765c8f114222a284848eb27411e4e49d0b2574358ad13e3450105708a20c4f86513a4b42e446976334d909e85921651c63d4325a2549d056a2a5946684e94f0c24aa0226a184b19092624b49e90b0d61cc5784241788f2ec9a8792b42ec8d1426884e8a589d25a4ec95a164e44ac9aa2a5c85d9e213e4d44e91b2ce4b4214bb19a13a579b28784a8ad09e8d10c24d8970be16a8a8fe2bc454379ab29643c4792d21651c4b8a18919432768a9723ac9d13122659c2283c88d43c3289d10627c234af3653f) (k 8 15 0x2aa3144f90d2b220243462ab611e27d3d04f98a274a113b12629cc19e226a1dc5d86727e4f44f9b234425c3ac8da02184418b50ee3c4908d30d32e43c8869011726896e0fa3c45d8490ce15e668be8792b44b4789720e623c5695317625c5a8c61762143387d18a2d4508ad06280d1c45097213d14e7a93b22a22a4f52b3c49f23612d534a388089316a1cca109d36454c8a9592163657d09317651c5a8a11ea2025a52b29e8d92a15a2346984286b11ab08a59570fe25cb390b1cc2143f8bb11e42c4f8b715a5c8a13450f)))))
(br 157
(br 31 (k 7 14 0xad1ae17219a3044d9a225461c8a8b71224fa1e1ea3048a885ac20ce304c71030d61e44f972434a71d126a18e4d9130d71224f46691f25e254a70830c121a27c8d122579b20ee25c508eb25e35c818af14e5843990d4042bc3bc4fa7a2e45084f8b7136898cd0d915e1cc5b90f254c5) (br 22 (k 7 16 0x12e1ec4793d25e3346089797712e318c516a15a29c5a9ae27a43c789692b64fc8a95e16a10f15a8f8c116a42c9d1350ca55456a7a1721b466a2a3c43343d89d1826c98e16a42c6c9551722426b94718e8685b9011011262dcad15e126509a211e13c608a116a244d08a71554f43289785789116a28513314ef) (br 49 (k 7 16 0x31c2184287b0f253c8a8428794fc4b49a92b20626aa589543c978ef04793e2b45089547c59c9127425419c7791f244608878ef0da584568830cd2123d44b8d32843bcc123c272478c123e1ecc70c143451c858b192b1ae1e435a2a5c94e2aa4d468860a7a5646684f95316e23c68a3e2aa52d2f21a1a6434d740426c334a71722dcc514726a4fc68c4f94d2ba4fc8f17d47c6b90d1150f6304c70b791531c4ad1f2e4d9) (k 8 16 0x8a6297d155157315011b229e25440c4f89525c4784f9a66b89890d2461824f41ac2b2260d62748f0ce4f86c9231ae2755715e0b91824e86116a2bc254c29212ae4ac669550ce8aa7e113364364cb8432ae9f8d753cc709797215c398cd1e235c15a37623cac85766c7918a0e62845c8ad18216ca38b515e3593e10a1ec4d54b13d0f625ca18a196f12e1ed2b25a16aac8f226a2b43d88f334c70c11062146682b89725e6c8af20268a1e0ee27c1984d14e0af1dd5317251c1a611ca70c215e6c8538f62d4c747c4d44a8278c111e19c0c8b78c14f4a70a718e8f840caf1721a63d867314ef))))
(br 166 (br 22 (k 7 15 0x2ec538d92e453c9c8a713d0b27a96520250819c808d94d42bc452ca1e49d09b21625c1fc9d2d444c908aa8651ae3045a98e2bc2026385aa624b50f40c2845a8d72428686293515e2348f8b516513a314a11361e4608ad9132621e42851f18aa589a94306147d2127a7783e90104d0fa7a8450ca2bcd1) (br 49 (k 8 14 0x2848187916e4248d92d2723343c4418d92363349e9212729f85c88f08f0bb29c4e4a58972dc950759591ea5c9010b9364c70cd14268a3e22646c9585d8972421fc3c90b53c1b24a8b92b244c90a7e6b88d93116a1e46c8f11824b416a358d913d4ac5d8cd25a818638830fe32aa58608b5136564788a111a3c92d27c16e23c6caa616e29c29c6c8bb4d51b1535bc9543c13e8f8d112a28447c3c935262484ac93d12a5388f9650c14f44d4a79434844a97612a47c9593d314ef) (k 8 16 0x8f13e2144a8c10a111a2144a93524227a95a1610a2e44d89f09f25aac9091826c8428cd0f23046287f11e26a4ac1996b29c3985d96706b0ee2dca595323c6293e1a244c5b935256484b90c11422e4334538c105507a234a161411e29c8d1b2164808bb0e22844d07f2d4c747c5fc9a90b2560a116a36495172a789f0c50b936490a7e6b89587306b1365d8d915e4041fc5b8c729615c2ee54c5d9012b25b8d64f8c50b7a165ac808c512d25646c8596f2443144d89f3649543c23c5789528613e1fc284a70d12551f0b51e229d3d13d314ef))) (br 193 (k 8 16 0xd311b11e434950f2304908d112b1424344a94f09717634d2f35c32c979391e225cac94f2a635c6bc2b46694e25c6b94f23c3642297d1220f62dd1b0b715a4792a11e1ac429150fe304468a1216364d143c44cb788d92d23c2746c88d0a39552c62ba4d54b2b29884e9594b46b18922a66a1e226a792131c20c468a716514f4c49a97236412e8d88f1d64a84044a95a42c6c88d14268a3e09e31c43c8f16a18e4d8910851ae234638358c720c488952ec20c4888f13a3f83f98a1094bc4f5a71224843c89529c34ca1913434ef) (br 91 (k 7 17 0x31c8d88082f0d63145da1e1725cd1f11b1e215a134b921a17662a5e2724c49692f0fe4ac6890118a4848685c90d18a2544511b25e2ec0ec8992f2e68f95b21ab2aa621a25e4044d8c514e43c830fe21e1b4434978fe4e82746087d1fc5391e2543312123e3349596722656cb189e8bb2b647c4848991f0b444c66aca4c55366c52c9899f29e59cac8cd2264849c84e8c514b47c285014bd7d) (k 8 16 0x3d84e8ef16a1ac7d0c1234898950c10d9216314b909f2165a8ad12a15a32c27c5c94e8f88d94f2722349091f06711a538228908c13d426ca790113a1995a10625cb531c4bc8992109f0e23451f12a13e629deb38ba9471764049e8791312022ec3511f18e4c46b88d2ca8a84e91309d1ac1ac9f1a27a81acbb13a5a85d90d11a4a88989513e629422864e43046292b2429f90122a21a27c629030fe45485a9e13a1ac27c5d8d31b21dca747c47c8a9de2264d49c8454bc9434848d9134fc63cef29e63afa11a1fc328710e623ca98972063446b84784709d0ef106478350f6538d71a213a2d43d98e3586082a9420fe5a8d111a3c83d8d914e1b2478d12550f09a91512a5949c94e2d42ec8a8d10fe42c788d90d64e43c52131ccd))))))))
(br 139
(br 108 (k 7 13 0xc87d12229e244959670ce29e9783ca2a5c88513d0c247c1849e91e2443c87712b3c423d1b12f0ca21cb929c46ca69351e20fe4a88792b12a6388d94d26a54c788c721e3c8639352762024acac939254711292825944543e8f2608912bc51cab95b09759c5e52f22627a21cb0843ac64bc3c94e13e1c43c8c72bc4bc898831e225627cb188a29e4acb18a72523294d59444cb09292149d) (br 92 (k 8 17 0x9714e2b468a6a3d49188d8d32061e227c868bca9a4e54b2b214b2565090f2b25da8e07244c4ec979132742aa4e96509d7345e4ae87589310e29cb194f2b2b28f562c594538bb046a4b3e26a564a48ad0ca3d4b189793f0aaaf23893adc8438bb0e213a3d4411552764d5491351f15b0bb0d6868b198d06b60456838a7218e3c8388c11956507929256c3ac7791f1af53d2111b1a6b38d74d42ec25c5db521e43889d2b67aa521e23d4268ad09d14c53d0317608cad84b809a5549d14c818ad63c6095b1e456c818f51ac47c3186990e2aa524948c16a4a189d92310ead98f56455c569391763ac9493527614ee19430ad0e62ec2ecef16127681b1e296524949433366345b8972aa4fd5b48515) (br 148 (k 7 15 0x242574388611766a44e8490fa2963c42489a94f2963c442827a7a1252114d28e4fca586110a31ca712627446c46d2125e12a2ec4392f2ba404b29152bc7d284c084995b2ca08652ca38ad17624ca18578ad1262ed5b0c2ab2594594aeab63e981454c1) (k 8 22 0xaf0ee5e4b286127629c428b289aa023e8c693b0c24bc8084a9016a4b28b292b0ce5d4879472824549f92110158c9d99a6089d0872062ec599150f1236434a110a3041545393b1422ec42a42334910cd0f621455cb18f12362e64ac3b86b27a27c8da2a21a4289a80506118ea793b196669422c8f51a215a134358b313e194498f118519a4890121a12e2cc4f8c728e25e5548f9852865d8f10cd2449d8590e229c4956454c8a90f0d624c5383896510a6387d21a274524b38bb0414344045daaa4f41369086b27a8a8c78490e6434c293d0a72de434c2b52508ad19a4883090d13a13e2844189321a4044e8b2688f14e43341846690154c3991b18e11e16456901236688f50af0e61ac3f92215a53856895935454f111525656c8f8a728e2bc1643587114e26c9127479))))
(br 148
(br 96 (k 6 13 0x970922ecc08209810521f5a90ef1aead8d90a38c752ca89850c7166ac9211832de4ac092acafa2d6c683e8b7485a92b613e31c579b28a90d06b1de2743bc4eb52166ad9011811de868d906b0ee35c3c83145565) (k 8 18 0x12a13a4e49ea5e1766b84981c8d60a4534a592f4f5a902712a594418af10e4bc6b89313e3886b8c897d25e9085b966ad83d4388b20e46b8ef166296392b592a4bc2545d92f124869994c435c7792f0951761cc8a95e0671cc3bc388720b4a31f44bc3895b0595f42ec6b94753427c598870c71ae27cf5595090bb12e3d43bc7f10e14c2de4249d93552d671ae2fe19c5b89b15a27c59ab229214c5b9772ce5c48fa422ca4c4da95d30a34c5da5e06227c2982987f0da2924e90e13b3bc9a89a8ad10a8fa4235c5645d939296292545654bda9011449a4221c5d8d74d447ca394b10e14c979ea388429492ca1b4508b293a2ec8a8b312ead8978ef12f1deb287782d8bc93a43a6a869722564f45395b242574574908e26041e49d0fa14e01a1c49f16656c0e4978a31f4a13c41361e45392b27c35d0d25e36228c8f8852121949d0ee254d9))
(br 157
(br 108 (k 7 14 0x24626a4d91512e27c958438c118e564b892f25612e9aa1e26a4ad1f12f35c4bc35c638ca48c8f90d25629620631ca5a6a4344293a12b27e2143c93531c9799a254a710113e274298872063044892f1ae13a304488d70d70ad751e25182c88314e2743c8c121a4bc4f8418c1254af) (k 8 21 0x608d12c23342c89156423c568a11223050921a16e13e635711ae30447ca58911824ad0f2e4214688c10ef23e51c911ea25e214cd94302718243cc709f25e2de3d42d10e8f89a8c723e484aaa2a5c85187912251c344b195b1155bc4888747c97a7218713e4285092114918eaa8758a31429e9ea8493a17543c5795728e3bcaa93506129623c608cd1462bc3044e92e12e3b94747c6b89c86696640c608952b20e62751f03f206254d70792564d461ca3a3e56c6b9728a83391f11e1e25b90d1ae09e52c478d121a1dc6b85a859261464ac4e88f91e43427486a924f44f4b088513a4e5090f5262454699512460794548695121647d4b17115126a4e48a9912924acbaa3e2dcab95b1de40d2108793a47c8725e5c8518792c2424658978d32e46b885a1a4894e2a62cc8f92b1a24d45f4b792f274b090d0a125e344b795321a35d3906b2de29cb090d56501))
(br 166 (br 107 (k 5 8 0x1310922544c5392122924c48482d2ca194c10a78d94c47793f2724acb9) (br 119 (k 6 10 0x4243c8b39725644a83e8771a2304ac84989f087274b947c0f12e4519494d428485183226b2860859254bb1492b23c42ec4e98229d3d) (k 8 17 0xa70f24244e87311e25c5b8b92023041b2438a10f211e1945b87f2e4194c127c44c3b8a128e0b228c214a1172304b734427c808830c615e20c4f8578e6a988488714e36457a364a8508b90b91423641112b2724c48592361c2850311319a2747f1820c22e4388950b91466c89d14242c8710d26a4249c9032363185c923236424ac93513524246c4185186710a5c4a111b2b2484b929c5d4899092c65546889ea4219a9593542c1e48493a9f85c8610f21947a8669a20e210a5c909284242154328872747a8a112b1d63449895930a594328f50457109f0f21d64ac6c93a21c6684f89d0f2688611fc2844e43b8d10610ee6c87e1e49509f09a1ac3286105a60a3e638788d92122625543c8f52b25c81acf510a508329821e242c4e90920228421cb9182598848f10713d4328791721422e43c8788a314208ae2304c714927a4e44044e93d2723653140c2722ea4f50928423c6c8c714718cc12550f))) (br 49 (br 193 (k 7 16 0x166849592722446c8f10f12b22cc8d89529c364568c114247a1e43446c2ec568792162848a8c11b22729a884a368792113529e1722845686c90f14208ae226a274b793114708c62c4b89d344ba8d91fd1f31c46c1fd2b1352a64ac81a1e17214642c7f202a789a8971764352f35c2e4338a71762544548f88a8bb25e35d7d0be59c5093d6445249e85c8a7176849132b2b285c88793d2749783f97d18e43cbb53c50c89921434ef) (k 8 18 0x2b4689031661e254d2b08f1b24f4859772b21fc97a6246c29c5c91b47c868598ad1760d64e45d89f0ce3f88da066395b09e9090f22e43587f25e47c9d0ad0ca1245c88f142539de0451721e4ad1b214e5090d35c4348d8a12542ec5090d13a1ae1fc5389121a1588f0910ca3344789f12a344830913c43c55920219a154168c713a23e53c329310a310e8a87794f1ae27c8d90d284aa8cd245490ad23647c808951a223e29cc70e62743c4911e45f44a9551550f2255492722aa254c109d24453a120791d647c278d613423c8593a2ec0cebe84e84d17c3bc369421a835d0b0a747c1acbb0c704d5e42445393aaa8aa2f227417c568590c71c460aca3285d8d113926a21c8d85da42639ea5c85c88d88a8a313e4e53f31c34431c688b94d48a89547c1643c9391220f22449d1763050f36571)) (br 193 (k 7 14 0xf22e47889d0b312a1fc5d8d91e2578274b90d912e2dc9585b8ad2e4d10a720259895236878598d11722751f17f21a40c8991b0b90d117250c9d2161a26ca1e15a1ac508d91062751f31c2ec638ad202244508951b2434d70b918e47cb28951a228c5243c9431d60f29e91f2745945094e434ef) (br 211 (k 8 21 0x13a2165c93d0e21726c8509490f22e42e4bb0a147c5250b1391222e4d90d91a227227c9d21a1de5c8524a10f22e52b09d1763651b185292564388791728faca4284d8b30670610b2688eb1b24e891041122424688790b2568af139242584a490925602c7590113610430865949072364d10f22b46b8aaaa87788f16e2cc4b89f13619623c4d879181262244a095b50c808eb27443c5c879091484ad19a2922e46584e8b918e40d2128426c669b28a8578b319a31c3889c9210c72424f8b32e48f8518cd12e2dc51c5c92323eb884b8a31fc4f48fa5e56cd106895b25e2e49d14e508d73d40e2688a115a43495) (k 8 22 0x4e46587914f272789811d640447c869033646383c9a21c43e87890b14e15e6c8913345685d8538bb2f21e5850ce29e31cc28a71ae6c835cc29b23288d8972b62ec3386a47c3e97213a19ca78973024047587d12b3343449c8710f219c759010fa1a86c8af0d11c45389d0820d13648f8712e46515ab288098112f1760f2365852865c8eb0fa2b419c3e8911813449e9010d453c299091365841a8eb082524308d10fa5643c8ad2022aaaa1d61e20bcc092b2624d45b9392b4668538af26a6c87d2028a81c8a389f25e4e91f1e214e2ec4e91f2e4569ea18e26c308a70d913e6890d15a4a8668cb22a2545f48a8c713522a31c230fa56c3890d12a0a5390f52e4a1)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).1 (Nat.shiftLeft 1 76), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).2) :=
(br 107
(br 119 (k 6 10 0x9591b11a27c2bd5311620c3ac978a324c44c4ec9792920c9c89c8afa8251c4f88525e5189331451c97851c9794614646c83304a7) (br 139 (k 7 10 0x2de3d427c5788d2541fc7588d21c20c698f54bc254458c11a61ea1992610a27c27c4d8eb12620cc113d334a712f1822ea4d5630d32922545093521a9c8b18af16a34d1b4041f4b292f2da58c498b919a29e1fc9788346cc5) (k 8 16 0x2d49492f18229c338319d61fc578b78a119a0068d93908d29a948534dda360ec3e98a518578ad2523ac28c810ca4989489b09e2d50b0652722145c84087f12657c4f4429391725d50f0de62856854d0f29e9c88d4a40c23049489543cc9a16458698cd8230be4eca315e25e3ac698a74e428c8527c1a45688b0410fa3d451a721263d4f114e1264dca999a42c12619c8587f334579390b915e4dc8791b1124a49c916958788a72164fa6a18a54c564eb0a71122d4998b9159314a31472363144f92f13125e28cac96a3ac0ea8091b2bc851293522e4498a718a9c82992f1496949892b1314dc4e4a091325e2928d98a1263ac3f8339361bc4194e2262e453c2786f22c97a16668a88c117225e10a1fc66a8e538b53c50d)))
(br 117 (k 7 15 0xa3172204a589d24624c4acb32663c44cc9a947126698cd08113e13e918930b911b54c4e48d80724c9189a8cd2824e4378af13e69959454978c292f12f28e4acd34a5170c113a144668891722be18c898de27c44c4f9a617c3049491509e4ac6689f26c2bc8d8438a792b26d2325234c5989d0f244d1731c3c43c4a329630a2244bc3c49f2b2b2a522d421c318b313a1e48998e24cef) (br 119 (k 8 18 0x9185c9462544188787521228e43c954a41f4a088d0d62543aa2a0ca1a45c91516a4e85186522a23643cb90951668493b29c4ac4a9350ca214458af17228c2145196526a948518af12327a47d5915a20d1512913615e47d151d451c4ac5687721c424468750ee518b32a64e98e24c25421e27c3393a5188d94b08b0c615c4992a4bc6905993b3065dc5a95312e6392f0690934bca993a4389691b15320c498a588125a4344b83085910a13c4eaa65dca08a32364bc8713e2363ea261472765dd132461024384590f13e21cb306b23643c9309c89d164918890891822744b85b1164f84395929e46d2f10a51972628429832562264595713911b28c4393b24c48c3a8932a62464d44997218231c5c88729628d31454d1) (br 105 (br 102 (k 7 17 0x1dc5685311e26e0d8a498526a23d3906b0ee2b43a81d95e4ec614ba9354cc9308f2f63d49893d2764e42b42bc4b88f1d45187a94126a2c6262a99414e4438fe9b84788108f1fc5ca1e8a8569132762044186b0c10da214ac94d2e50b03f91515a0fe9597222a09c999472265dc2393b17220495a6e3c44791629c2d41dc5793b0d24bc931412a6282688ad0ad2b24d4b911a46d1511f26a46c4291529d17) (k 8 18 0x13a1fc9b90f04989d10a878224aa8852e24d495a1e20d0b2ca518439371ac554ca975262594594b326a9788794b10e5fc9e88786b23e58c8a89c86d10f0ce3e91b28c9e84284088f4548734442c4e4b189d0fa5188727a5986892f2a61a49e84b27cf50691630fa4ec9e8a31024f88709789f23e1f4850ea184a996610e63a122764dc9892b15926210a9e8791468f83a8a9a3e2b487a2a1125050115925e3c45084f0a607e5193e27628c4484490e6395e1ea2cc8d8b914125a2b49c84f8750d221c5788e2cc9a83f86b32a5f4ba93126a42c569722026ec56a36688304b887f2165c93d20221c5798e8984389312f1a215e47c6522a28e4bd3b2e464ca693b28e2724ed4b05911a344b892f55c1f44e93527655d011572969e92d44d17)) (br 89 (k 6 17 0x272404bb9412162b43788f1490a22548da122349882788f0470a24b44b480a62564b288f2264242f9672ae8593627454c3790b10221444c9d11a5c857) (br 77 (k 8 15 0x25627c8795915e0c21d45aa122e44e45785325615c8788311a00e3c4b39371064a82193115e0fcd193b21e284a30692363041888515e1462e443a762525e5592251513b22658c919290672724a57310246c44c9c92b2362044f1092de18c45c9d9062de4eca39468783391327cc509514624654c610a31125782bc449732fe54cc8a722ae1d4bf94f236a385713e89a0208928e405132461132624a86296f4dc3c93e28c1845c8b7915334344455350891724249b8cd4aca343d0b) (k 8 18 0x18a27c4785a92a25c3c831432a3e0f20fc4e8950d2194530ee15a2742886121625d0921c4d4468470de27c2990b11e1fc11c3787f1041fc849592ee42c3143fa2614c872e42a63445117207f23e4a9470ee6283f8b92a61dd150288b91fc37a160532468a91e6688a88d0d215c8f87908d0d24ac2b99a21c22a4a4438791e23f889098a3e21d2354c3c44491707f0d247c4285713e8093b44caf01906725247c6086089a3683113a1bc6288505f0ce43c44c1e83ba1e8594111a439010ea22a4048793123e46caf05906721c4286f037853013ade2f8af25475334a307912a4a4878a491b3144aca59312de25c56822c8f0de17c8d8b789191a3fa2a504878a39232724ac8d8d99230a646cc890f16310295aca504c53341fc62846c4b8810a6628ad334224429464a4b909515312a185090ca2ca948b922a32243c51c308b51a44248781e92ea98aa93b2be33541314870de8ad2629c89740483)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 64), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 76)).2) :=
(br 92
(br 98 (k 6 15 0x338a122625643c338430b648c3187b1062a8878a11364286391710643c9792326629613ca72262cc44c4190f26c26c971266088b93721e2764dc9b0ce35ccd) (br 83 (k 7 12 0x22e5549a88310f22e8a89b8b321e45c58456917644472a211526e598ad22eb285190f25e13c8b86512f0564543488d1062a8872241644191743443c979551d621a43ca32de2420d3484eb12128d1512f21a3ac908979464cc8535c20c8789f12f2aa3d48b90d12b4a44f8932162786b8ef22e48435c7791717d4842106b32a4847d454c1) (br 68 (k 7 16 0x9f14647cae95521626a2287a91f21644c5503d4544ec9090f2a24d44545948a90f2565193512e8f8a482d12d2269d9210a221d0b19425c8d14725609a54c9489316510e58421121565150671a29a9de1464bc498972667589583452f0da1ec3e8ce04643c8a90614647c2088712f126a386d08720c9734c0ae4d42a9211512423da2a2aa4d418251a2a4f9ae22621c908369a62164d42788a35cad) (k 8 16 0x10f15a4345088709f2b24a48a83d11521e3d43c887242234a58855249698e13e6b8689170d24843c8758c724653c6b91a1a6508870d724643ca312e28e14c599532465648b90f2963446393e16615a698a329e43c27cd742c1ec358a10ad11e2842b49aa266442f9a734c4b90f13e8f8fe07615a1f8970ad4bc4790f0a11464384790f10f062c89514ec5542b8a117c4a49b95f1a24cc8ba1a0ca1ec9783f03d10a87845ccd26a568a10c127cd712126a13e26a90a2a28e4d5290b34bc34c6b92113e4a517182758518852de43cab8d13bc93))))
(br 132
(br 104 (k 8 20 0xb52aa36a57c890b510e44c66b1a29257cb194d5944bc8d94729e43c9b82d09515a23c498aa9532ca4d8ea2c644c9793757c4bc87137292a6a7a1891263344a8893027a98515f2ee6145dab2176a682989336e6047aaaa2c65dc3692f21c58c085852baa484388d27646c2341464aa9244b92098afa34ca6856b0aa987b13e10e4f5550b519a10e334c73d58d0a392f2ec7a84b8a30d32263f90f15db504f8d21266688717630651cb88f536a554638a34ac918a39594bd6547c4c42ec9ea5a2a6524b794f2e219a51c9e94b4c410a9da5a878668cb0d32ec4ec2885f10e146668bb31c4c4a694b0c74ed6f47c26c5a498a760ea4f4aba9a2965a4959315245546d4dc4c451c958bb3166d5374bd0b14d0fa2245353d14929a0ea524b0a7a2e20b4be8d2d28c68a484a8854dcb88835341697d6144bc4d92d2b253c9e8b895921e26c97aa619a2d56159533) (br 80 (k 7 14 0x1492be4f47587905689f4bcbd9371692c252447d3d0fa4b4a683e95127a17c3a9765aa4212e47c7a97b13e5984e90b1a61ea2545a92e47c23e7a8eb30a2555d14d2521ac898951d628c4d9766383a94f11a2662544293e21c5bc1049e91b2564dc5192f09e91b16aa6875254bb04122626c3d8539463ac4f90a90846d2f2a65348985396f51c28d293bcd71132ba21c758b483da6e1766b86395113a2da47d952552110f2cccb) (br 66 (k 0 0 0x0) (br 68 (k 8 15 0x1531de1ec4f8d70b221635cac88a3ac4bc44cef18e47d9504dcc6a7a908c755429c4b8a30fab288d90b23e09747c8d98e2aa4f4a4a427a8a98971761969b92f06723629c9788f0aa22c519ae0d71761f4a71160f43049512e9589783d04f304a989312e7783388722620c242254832264b88f31cb506310e14418c8989f21e25cf512124659c8996a0a24a8248aa90f1de2a8450b227c4849d97d3d45d82292a608a491f11f27c879964e85545384563c7785707a2527a89508b03a89e4a41e95d0da1847aa4216a22cef35c1fca994113a20c368ef21cad) (k 8 18 0x13d0ea17c4d82923e14e909672ba19a2c8638ef23e65494845614958598a094913b4f52b29e166979231a713e6a49894d18e8f89089f2465383a84f29625c9d3d452c7784d9492ce35c9518e44cac84dc958ea4eca692329e234274f50d28f89d85513a32a5ec1496731a6149b91f2421647aa9a2ba57c1a8290a2468538b324235c754f55506b1162744b8a319a5643355d0fa5c4aa8358b31463346395952455ca494f28259ca394b10b13a51d2f19a18e2741494d47c919eab287792112b1d60a329c419dea58278ef25cb5)))))
(br 148
(br 122 (k 6 13 0x12f22e1fca98cb29651c4f8eb08312e638a98b51ae26cad0eb0ce2b45992f22e4e84d82a86d0ea418ca96628c11e438a308315a2d49b92f4845989f34c3e81fc6996a25e254a335ca1) (br 117 (k 7 14 0x14907a1e4a585949089f5b43e99545c51854c69a4228cd703c9ae7784f96516a1e48d8d312e2152f14909789f5f49527a2143a8a593d11e56c52caca9e28c9796a2344e9e22b22366b92d2664bd0109191b266988f111232a14e24c7d6144341f43ca2e13a6552f2d445c28c890a718e5a8bb02d2da3a87d594c1) (br 107 (k 8 18 0x17d11a51c9b96525e09e45cb518a35a594ac8c567445c90a7a176868ca8672545949793d0da61422c4189313e454c512a0d21543eb7a22a3bc358a324261443c998a32d429c9998a25559524066154564570520e43694614669827875126154518952ec5943a8b516345c616a415cca86d0832ec498610ef454aca622ee4bcac93d17d292112349592544f8a30a99210f65944f92f45c8798a3bc468d307915928c4a8979a912a22414a2e6085d89516a569e212a13c58c9a933256485950fa4c44848b8908d21e2d496d262698419c91e222e34d2f1de07a12434d950da4542ee42d6325e46c7d0348430fe4a8cb5b5212ec43c9896d1361262247b05a8a721e4a8f11de9788d075594a328443c44869a1a25e54d170a30fa4f85d9631a65b49a8a328443c8688b31501) (k 6 14 0x608418b32a651c1a4a992b0bc2b44f0bea783a91e0d64f84e8ad0ca1d4458853bc8092f10f2965bcac9151331062b21e428d8d4544986530531))))
(br 172
(br 104 (k 7 13 0x15a214468655945a86592a0b52b424c808bb254608d230a2345194d2624045912d1463bc3bc5db1657c2d4ad089254534348391826144a8fa899550609651a45543a9124d8cc9370ea4bcb298111248c032448468690b5224d347cf5) (k 8 19 0x15722a47c9692f1551ea455211a61363ac919de19a56c6291f2c65049192d11f0d75549988a98d2aa3d5490f51652116518a43c8f9153bc3acb354c53452cb496343c44d2d0892aa26c2eca49ae2925f4cd1ea908669663bc3bd314dc28c4f89722a42c47c858ea4c42547f07f2161645989717c34843d0b1493149b1d66383589527a4549991f11f2665a8b281d09a3d4cd1631ae29c4f89b3141ac4591312e28c4f49530a1942a9550d307a2ec0c95a23443c48ca897125e4eca690d242858bb3343343a84910a2cc608a71ae27cc51644bc8593b27a47c8a92126619a3d4ec8b219a35c99831c628d73bc99a7ad48d222a47c2c875863b2256842d232764dc9793329a24c25549334793c44c447c7596625e8b86911524634caf8499661948d21a0793348990d2a24c47589897d12e27cc72d420c8f9311964cc4bceb22a34c2d28b8d222e3ac892b4254a486913645ca08d71514bc9d93331501))
(br 68 (br 164 (k 7 17 0xc50d310e2849a88d2420bb2843596a254d70951014d49793b24225e255333ac2848b86b16a4841d4b196529e284554b296ab78c527621c4b94b1012664349a9213ac26ca594f1d659426c6b9420ee80b7a3447d13d18e24c6590b0cb0ce43c9d13b22e23645c909471e253824c35887946254751216b4b2a2a2c6574b792f42cc1067236236698a596326a858cb344f5) (br 180 (k 7 15 0x10b22a45c778628d31615042844e91f202314789550d11422b45550118aca8d2276534b294728212a68b0212626e8b85da024d85d98b19137a42c8f9423041b48faaa1a2808c51f51309d93725e44c4796a43c698a315a22e6049590b24214e1543a8b50a624c519131f444c6930413c3f92f2263143690f03a9174bc13c8b94125e4dd132ec15c57c3a86d1f4a32842d486a026b8434d6aa2254454c292f48415d2d10d1764ec979814d4eb) (k 8 16 0x13e21e8a8a321627429cef0fa18e42c9090116314634cd11413021a4c506726a1341e9010ea508c095a25e45c508d113d3043145087505e1346089f11e638ef26c17652c8d8a32be5089730215c608c51f5130f12020f45d8518c5454504aa9a526a3c4908aa94107a30490b2a348504aa91325e15cb29822ca508c51f4484a088993d30456b026b8348ad1ae1f49784a98232a5949694127a1a4909426044d4a08a722a789d62be22c4184185726e50417c348ce46c7598e13e5043a82792b10647d3d0d728253c97aba5f52114127a25c22aaf89e55489a2e2aa2b48b91b28248c9788fa424d4f112f1e24dc5689f21e26a4f4a884912e28c5f44b93a50426d0b31c42cd72844d4aa9812be12a50415d0b0a305a18c1986b34cc1344f5))) (br 180 (k 8 16 0xd48610c715a2ec9d09d2aa285011011764343298a2ca344309011823147d0a122a4ec4c4458a12ca4ecd11e225a27c9d90d256628898d12626093616a4c49a90f2ba34c8a88a9e21a6808899826b89891b2264b497897a0225e788c13ac1f44d8eb14f2da585151821852116511e25ca084d29a29a8088b1e23146099a10626a6b87593b29659490b7a09520234c8a9ae3ad6d0c11d64bc80a622ee5944545a9352cab186295b16647cc11a6668428b52622749d8d31d62ca22a7591f18aa586b9010d71a6b6ace48425c458d3182404cd1a43141f451aca4d49884a9353ac25c47ca989d95d4049508312b254c526a668b2a4835cb6a165945949a89b4548f8ca9651363ac9785096d35d0102d26242cb286923e608808ad136454d109521a5242553111f322a68658b5115202569a212a47cc133479) (br 122 (k 6 12 0x11524232c6390b14725e45c9d19a12a35c359651361a620c5994e12a5f49d12f166858a390b12118e358cd1a40b331d0b1ae334593040fe2cc5a89232cd1) (br 102 (k 8 18 0x12f2a66248d94d1a9092628390f21fca891503f22e21c3387922a808bd8eb1e2598c10b521e4044047925e16446c3485926614c8b817c979063182548a86930442ada26a3042ca623acbb063065a024545d8c153c7588716a3f82f90d1061e20a4c727632c20c2999f2ee4ec18c8b9822498a4b87889718234c6b84549511a4046918a4989e8a68f13149a96522a22e4683a91526a5943684a915235631631064cc8a8630c522a6b93b1d6608498eb0ea4d41ecc71e49b0450ea3049587f09a1dc42863965404a3) (k 8 18 0x15128e4543a89f0f242c778a30fa24224c21c3f92111b22e314979652eca10c525e13c9098234c808518519011845bca791b21a45c908b510e28cbb12121a28cb2901142de95d22a3e8958691765949e89594f05a0d42487d454124aa9150fa4349512f12f10a8b9211652ec454b2946508808f124225e43c9e8a712f1a44985913e6098ab69ae2664bc254a1065304808808a592f2666148689526ad48fa12a1e41482d2a240434ca089f10ab29150671763c4658952024e89e86507d254c15b4eb11b0b2274808d318e3443ac5089d1363449a9014bc54cd393b0d21e4859331151827591f52d31)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 76)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)) :=
(br 58
(br 104
(br 134 (k 5 10 0x1391161a41149d86925c4cc3c93e272334999312b21a49795e1a615e4848589b2ec999392844e48d) (br 99 (k 8 17 0xa113e18c54c8d94b0ca18c4591744c12e3c9a601e44c568b188b10a284870f65987a86713e2543c8a99130954e4af07b21c429122624ac46cab8aca624ac849362c64c48d93911b44c218632b27a826c8322618ccd1090ce4383385a88511a18c50a920672c622cf505a1548908b5645bc9095f08328e654af8674acaca129e85a86315a284469230f5336ab83f88b28e95a3e5d8308ad17612a5d48709f0d621c599ea26a234cd13b2625bc9a92b1572de9189588734d4714d26a52452484a622ae9596f2469b8b884294b1ea334b32c634d0f42c43c7a96f1061ea699310ce10a2d44a90b1a618234c49166a48988611a63342488b1369c83589b12a246a78a393b2a620c4384b867254f52251508313723647c9a816a728983d89b2564f4a48832722824ac28915272184ad0491172361143091e25cb533501) (br 141 (k 8 16 0xa994125e44c2d4a794d51c18c6984112b12e7aa3e15e8a8a7a0212e184b189b2e62d46088d1424c47a8578850668d65a892a488988b91f32c808d313712645c8788d20216aa48d33344d8f21261a44a84d94704f26a5847d44c44c4a89a93d242a988d06712a8f8aaa2a7a91221e4dc9788799529e57cb895d2c65354724614225c3d8cf8410fe1e45745d95e3342bc971212b4d30d328e4c456a260d63344a8334b526e4792625e24cb347c43c9791f1122625c4a689b12a478b98890f64bc491492e24c4a689091f2264bcbb0cd24cb54cd09) (br 71 (k 8 21 0x932624247a83482495e12e13d092541842a88b0921642187d10a1bc1e8c111a25ccd0ad21c3343d48a87d19a9d884935276284af10e6984b87a91a34c448579426584584f10e58c3192322a778848f514243c4c484a5e47c234508950610aa22c3589642d3313e06e6d42488921217c03d114af3424252312e2187a8ad08923e5789f10e498358b29422b43e93d1091425785d9470af2824d4188d67a88711f25e164028312b242424c8d182669a61262544f8af1121a62bca132c10a1e4ab9264ec9184310e43c3d88b0c64544b9decf84b83c8870fe0f649869a021de24c3e94f45413d2f2bc4bc8f88b12f2b48b86117625ccd2d421221c499763349b) (k 8 18 0x468a10de26c2555f29a4243182b48785f0fe234cd24227c484634cc278424a99314e4ac89f48c5648596928e4d499a261122343f88b12e18c8985089f24659c218a395353c259134cc879962cc25c9d8979ea62c4cc90a262b45781f4349422d4568af1042b427c4b95e2cc790ad0a63042f8850ee2d45799a698578490c61842d8970f248cef08913e1e44389315e2d44549c9352b44545a85a8ad24c8589990b44c27c4b8690fa564448b5226578859ea6584c5153bc65)))))
(br 96
(br 102 (k 6 10 0xa991523e2a6a88a8a3611e2fe4b9632360ca6ba6e0f61269794145c124329694ac45cb30bb12e2cc254ba879212958c697d4848d) (br 122 (k 8 17 0x1090d22244f88992e46c12e2845d93e6984789d2360d222cb89768f8eb08b22a654ac8498d357c22caea7654c55c9ba366b92f1470a32544b89089788312654c9546c5088f86f21e1dcaf89e93e34c7593a9589e96528e44ca994d25619c28c4f897336908a988b0f64a8578a113e1a47f15d23e564554bc95948454c418970924a8a14544f4959490a32849889b95728e4aa162de44c5089514622c7593a6386388d95356c35c5089d4f42751325e14231c4e9553325a44f5132ca4bcac8822b25748a97d14d2d25f48aa6e29224c4e8c719c9545c13a698eb0fa454b3) (br 107 (k 8 16 0x2c64eca989f2162de4a48d8538d322654cab90b13d5d0490ee4dc4dcb68594f446c8905714e1a4499165d8948bb14655c2766549f12a2da2553d29e9ba2a26e23623c4494228c112b2a5226e224518b195329243ca384a8af1429b93b5bc4f98a1764a4a392f146538b188f1062528da2a77846895080a261d63c89523c5948a84191e2549b8698eb6a46504aac63ac69a368b8459150c654c698448d311a14c8d8920d24f42c93112a5b4654ac4bc89894b2a2545187592922a4b55907935218a8989545cf1) (br 117 (k 7 16 0x19c948b530648c698a31422248d84e8caa664ac8d929484404b31e20c25242a8691e214652c9d8b329c224908275133061e251a5e4acbb0bb1122a64ac8d9230dab28b34a4ef14711e1f434c90a522ea5383e9472b24a4410f12523c8ac92932a4aa2e2422541848993a5545bc4e913404c7) (k 8 18 0x1212b22cc778b495922e4dc890b322628c5946107a14ea38971492ca5049b947314948a992b282574a498d23e2344484792b5d4224c525229a5044792d25222d652ec2cc959a611f5544dcd314b27a27c69a5605354c418a78b511251c62a267788991f106106508c513a2425249684f0c61164796f0f62844192e184c71a50909f26e28c3d92b10912a9482244a9e22264b98a1060441f4b68ca15c564478574c5151331425bc4f92322625c24d1b0cb93d2544fa3e23623d2f0571123c4358830f113154d133bc23c23d2325e24c4184793d44d17095236959762aa4ac44d0110113e2624eca322e5748989e2b2314898951467884a49591b28c66c9504a9062ba51a764c51531caf)))))
(br 68
(br 98 (k 7 13 0x25e8d8b19952569484b98e0971368d84d86931c19c2889321d4902f98e0ec26e54cc89737041db6a1062ec43c8d93635c4907797932aac92b2a25a5292543bc438d70c742431c6a45a8d2a48485691391a50d284328a693d1695547792f08b2c644c8d93335c50435ca69215a4c493b43413cbb94f10e26642d0d083254435951a4f1) (br 74 (k 4 5 0xc71e45d88a97d19678901) (br 86 (k 7 14 0x4a4b391327a3bc34909256564564848f523623cd31962263d4a58870ac9392123d4af10e2982a8850d62d46931c3d42eca10a115c4a49d9e20f24bcaa91f1371ae3ac8b16a45cd308311615c9e90b0a09592125788714c2bc20c4b9592d4428d263a4210e4bc8993d0870ae6b8ad88725e35c34b2a21624c6b8bb0da7a84392922a3ac3493940535) (br 90 (k 7 16 0x53a2e10b12e8091f22c51c9d91f0ae25c509132166382b8c73bc4f48592910e25c21c8993d0be13c579ae32c29c4591310e13c948af13d21647c5792931c65b2a24c0832bca391f11f44c7598e22a0249091f05735cef13328e42c77a1a2964bc9e9131de1e244c5d8779ae9090d654a11a435c5749c88993925e8ba0232c458ef1f44a4a492f12925e868eb12911e61cce98eac89590b26632c698c711f11e61c778859292de6b92f48509) (k 8 14 0x898871d646c15e9091311e4242b8790fa4f89484f95120245cc493944c75a1a1130ae28caf10e3ac0ae909292162364a48b8789395742342ba42c384ac519674d44ac5da42ce9ea21a48426c57a6a2468a84d88312e06e26c298d613d951ea26a136918d30bb0dc4187a2726a48f8da3481e8a392342c9491f0a310e1e43688f9395954912939261c858794850931c1dc778778632ec1b43382a9de2142b8822123bc7910e28cd711322e0675242c86d09493d1a4454cea6aca8ba91f28244d0931ccb)))))
(br 80 (br 107 (k 7 14 0x4f11e21c898518f110a4d4b28438d218a4c44394d26e51c4789342428c498f231254c2b92f26a1e22bd654a4ef0a98fe23c418849262363c44249a8790a446c9a8f10dc7787d28c3c45d8832bc26a518af0a33061d89b91723c2ec2c9e211b42478af60d823c57a2e1e4b98f132c9508525e23c3c4b515e0ae2bc788f22549f) (br 98 (k 7 11 0x4bc20c5183909f31d6d08325e2546909c8f10d2419330a628d3b06b1462bc908bb26c4b42547793d0b20a60ae9e973136b6a728988988312e1ec5189b05715e0764aa3632c13c5189710e10e145492de176908878bb10628c9531d09) (br 101 (k 7 14 0x218830ae234b381c82326215c698690a613c9f09d0bb104b38349394f49521a0fe34c5990d12a18e43457496a2e5789c9352e65847d44c25c438d322a1ac108950de10e4684a93e1390a65cc9492a1ac4391308712a28e4f8bb0c74e53d09d2b5173ac5d48791f10f2cd09) (br 105 (k 7 17 0x17f15e8983f9372824eca994722a2723490b13726a21c909474a4f510b2764dc9692b2521aca48a310e485091393ac2de1fceb226226282ca96d31d1709d25222e4e4639d62124387d2cc14c5689094725631c899ea25e23ceb15e1f418e758788572bc7927c5248b92f17325e8983c9d65850d) (k 8 14 0x1a4358b6879272274454858831a410e5d4309231a43ca620f20f2a789f1de899360be254358692ae234a089493145413a3c93623e5944e48d28caf08712a1ac8981e5232764ac898809292464543c8aaca89595322a22a77a622cc44d6d3ac4ac9889f0d626c4189b8989212ec8993b28e07266c3489f28e4ed1f069455390278909d615c4d8c62cc4182b81c8ce51a527a88f89d17625c25c858bb2a65bc4acb49392820835bc758674f4a692a23e42ca0aba13e4ed213d425c3f90b2de2ce5047784d23e4ac5911b24655c14c598871469589e8ef5055d0a323647d495942542d84a89b4dc778b994906b1541e89e9d628c9095113c9585da3eba85d90b04f21655d492d509))))) (k 6 10 0x8694e54c8b91f18e26a858298eb22e42c42c4d98e468a5885a422543bd1514f22631c75aca2162ca454ceaba66445c7795d22a2ab2a27245c5399a5689d)))))
(br 70
(br 96 (br 138 (k 7 14 0x4186b1332761761249d92a4f451a621e41fc5d86389e4cc498948949335644987d25431ca30694c428d3b0f2578948a39372764f49591b1a68b82287910645cef35c3bc2293b0ef1e4cc9850a797b4acaaa425c88b8792e21a42e5210ee2a60e49092a2cccd) (k 8 17 0xd713320235c4b96327a5646b15e1ae2241c9461721ac3099a20235c35cf11062520e4449760391124193324231c518930971e23bc44c449764d88993b2424cc809d62a8788c72a246c9992b1590fe27626cb38eb2b21ec891670a472c49863a7626624c519ae2aa52c088b8b32762563c99a0fe184149c52e25440ec858930f27155d1f45e4a886691f0422b25e50b1e4322104689310e431da92765c50910d2666248f8411d64ec35c9991f22e2ed5913b424895d49508908789313e5c87d10628c57a3e1a24f49584913a43427c6890d0fc2b225ca394b27a27841236274a4a2e5d8a49312f256468a021ae1ae15ca69492620a26d4b895f4243ca361765244244f8ee3448f1010824eca48390f2868c725555)) (br 104 (k 8 20 0xf52122e4b30f615a2e44f93909f534a988989a8aa0d4368250822145c8a225c2b51734c4ac878953345183086d0f2334658ef24c1543d8872122361fc6387aa6a094a111712627cb922446c47909172172448b29092624988788932c4aa6611e5c44386515a2e48683c8591a62b44f95309f44c27c458951662b47f05194d27c4390f149212508b9224c70cd32d0b0ad07225490850a9219a554184391369c81b42aa261393d4a122426c508ba95d3322249524614d2547aaaa14647c89aca84828c958448a24f49b94d3d40b47d19a45c44c669090ef0fe5c53d23e63a36142164668870f526c27a3343092a55442a1226e424a792f04a4491e28e4d49e89c96526a6388491e19a27a1eabb86e44c3d4668c72261f84b57c19a3484b13610a3341689b4dc77a9a2b90d2ec46c6593b1a62361e4978650d225425c4787916626d6533501) (br 102 (k 6 13 0x1390b312629c758c722e4a86390a35c4ac9189593b0628f89729e22a4c4ae9172bc4d88f85925643c4b82c9d65984190b0d626cc72e45d901) (br 92 (k 8 17 0x9493722e2c61648b94726a44c378db8672761fcc591347c24244d171151261ea1949594e2751f1131bc3121a43c8b17309a45c9b8a730a4ac44c3d8a712c21cbd95943c21c832cc44c508970b61ea2b4830f648c5982586b0ce2b44f85222c13e19d130f209c4383588792b34c6906b1fc9d09f0ca0a40a46912e4484282911623e45ca392121e4d43d4a596648c9d0af13a25c4382a9061e491912948788890de4849a81d8fe4ac4789f21e8584a48311242c4e84f08309227448c458ad1fc5990e26247c8786715a20c6b454c71332264a444c9590d11224c509a622a3bc3f9132bcd7) (br 60 (k 4 13 0x1130d63ac6b96510a29c849350d24044e931) (br 80 (k 8 17 0x5d86d12a1364191313a2524ec9c8b18349764ec8a93925447c9d9611ac438a688704f1e2c4939216898419391125188b84b1062b48790b2ccf514d26a27a4d44914b12aa484e9152269ca6222628c9088f95127621c8585da9a6442ec029a95d4954244c45d84e47d0da31c98a260d44c44f8eb4542bc8504e86930a9c8891291e243c8f89d01513a43d394d444c348da276544a98569394dd2110f0fa5985993524231c4e4788c744c9f3d431c9c849166184a592117613e15c4790a849a610e15e28c8a885212778978478f15d43c49b8ce46c3bd0922607714f1fc832bc46c46d351de3c4a32540fe698851d626c4993e6b89a9491061643690d13e2544f49c94b22698847c8a95e226224358eb27c698b31f4cb) (k 6 14 0x9c9131131467a8eb11332c44c5d93d1961a48a89f1363ad012122421a43f92304a114c71de10e5046b86b27644c209892ca2264eca09172424e4f504f9553d443a124d43ac4a861404ad)))))))
(br 52
(br 104
(br 128 (k 6 12 0x8994919a8d8b48cd24627c4391e10e5744b91723e27c22c4186b2bc6698e4ec2ba454951652f29693d26a568c1) (br 93 (k 8 18 0x22a484849332b21de564898cd5345682d0a99332549888a9692a634c4d90f3d46303914d2e2485332aa51c215a112f19616a284a9a9a0b53d18925e3045a8f519a1421c84d0f519a305a102122e2d4608a12e29ea9226e4bc18caba3e56c32da122e26a3d44d5a40ec5a8a118204526a4a8ad16ab4a2a0aa0b4909351132123e91515e1b413c9311624258ca681fa264244248b9892d4952251b10e0a647c9190926627c4b88495522e5c53d11b0664cc4992105526a57c988875a5150c226218469845cc0a7aac9092b413e7a89b15a424a11821de4bc2a9090d621c8923c4b4ac93d0831425c49b91714713727a4d456a3e1bc3f90e898b297713627c0fc2a91709e85753c4fa2611e4192a1b44c49a92122a26a1ac9e921224a13d443c4ac2792e57c24257c3186b60c4192b28422447883083554185712540545095a84820c8f88b22e10e4249725420c4248f12e46cad334c7) (k 8 15 0x7a87d1421842a88516a2e4198be8af0961962bc9f25432c8708b0fa2d4438a11410c71144592a27653cc18672463bc9b1231a627c21d3711e10e13c99a9e57813e27a4221cb945425c448b513e12e27c25cc71ec4381949f11e6585c88f22c34c12e909ea21c2e45a99a8a8fe16a2424d4b295a27c4482b4cd2422b28f8a389f4bc9d9354cc438908cd27623c448508ad15e27c44a6e21c305174544340ec3295a20c1e49f32c4ac27cb50c22ae4f48d931454a39de498428898b52844390d1711264549d88927c27c5688721e434479960f25344488789f34c22c4d81f93e8985a8b913621d2331d0b)))
(br 96
(br 102 (k 3 7 0x5343c94f11e25c9090d) (br 60 (k 5 14 0x918ef0ca31c2a8a10571de26c8d8831d626e8587f1260724a415a1a31c4c4228c25a86d) (br 137 (k 6 10 0x4f8d71763bc4045d8510fe4e84b49e8da434a10fa13d2422ec8693a09313ec298aaa88f9372664c49e84b8931421f48313e35cb513d23e4dc5044dc44a7a9093b25e142274a098e42cf5) (k 8 18 0x2e634c2ec4989d1a69585d8ee48c8683d9233bc48c758d318e24c3f92f09d1a62524f53725e4f90b1290fa0fe2bd152166b83684513e35c3e84e89f4547797611f1552b28a93d2d42523b94d1152ec9d0451b4328829088792b1d64044a48093304a4f8759291fc2a89090d18e1d61fc3f1065789d8f51a626c26c808c64b82a8af07e25218c3085526c4998a21e31c7590d25e3bc20c578f525c4996a1ea4ac848eb0772a6778638b92623d4998d30d326e2ec4f8ef6c4498eb524314169151ea5941767a8930c73ac594f448c498ef1363d52f04b0ef1d64f8bb4844dc6384b25e4c44d9014349d08497d05a3bc42426c7a87a2bc4ea4211220c57a1a5a84d831d492528498a5083189b91f1762752113b2623ac5c88aa4213a1142d8af14225d5310648cef0ef2964bc419652025550d1f46b))))
(br 92
(k 8 18 0x9b0f63ac27c891422b46042495921c2748b85932e15cb792b2169084e8651e44849a9b113910a4483589093e1fc45a2a15a46d1f05326e22c4484e8871422b51f58c631150924e44490b0fe284ac85692913e42d211291e52306f15e2b43591f13e1fc5087920c2244f87910a20c22d0b44c2b49c84706d22441825c3690f2240c42c8fe4782b87f11f44c9091707f4ac214590f521c8793a00a1b4a10870f21264b847c899214e44e4898964e90f22c9788592126626a4cd392aa869a62564844488f21e434194909d606d564cf84d2264f8a115a13324c7895510a22e2ae1543588f13e2ae778d3485152bcd714f0d644c27c4395e46c9790f0ef2b646c9992f35c14c4189184da7610614d4b2b24382144e93628441a266398a2563149a8f50624844792315e25c214628a70f215e25c628da8688f88322a2bcc708f2b4cd)
(br 60 (k 6 11 0x2bc4192a43c8484a8ad27c13a898eb212698ef09b0c21b44e88484f0c25cc2a90b2d442c8088326a4a98e0fe2545796522a6b89a89519510e34c7593a2144e43099a564f1) (br 102 (k 0 0 0x0) (br 80 (br 74 (k 7 13 0x511d64244841fa4616a67c9ba265d88785127219c2f9092022bc830f111e27447c9c93526642c9ea265cc27c9c8c710e7583d93d26e65487a126580fc5316a2363bc7710e28232c2994d32a9d89e89e90e898932121ecc513312623c24c999530c24188d8fa27a3d44f4898ee1f49790926e9c84799625e4542191307722a4193708310e32cc513e1ec4cca72d41dc6292b2bcd7) (br 79 (k 6 14 0x2262bc2bc5aa765342244b8af0929486b86ba5e44c628af16a78862a1a26a1fc568971ea22a908b531c1ec8f08309a4b4578eb1361bc4485311e07a658898890a626c5d84d04d16a8498a1f46b) (k 8 22 0xfa2245a84f22624c43847d2129644cd30d710e4ecc51491124048588099609e1544485320242c659091d6b18809a648c47c0e89b2123d480906164136789152966288086f15e47c4184794111516a4d43ac9691b23eb18c62121647a9069e8569371062d423c4c45326c9685a9d6a58d61b42bc8f94f06a2362129e9391892a65349aa3e42cf50bb21647cb506d11227a45c3588920c5d89b315131492e24e42bc9193929254cb68eb4a4a09150bb2564e44d84e8bb1ea4d5291391762b5154dc27a7a91526a07a2749e93926a32d8947c85a426388991f06a2425a8a994b2628a81294f2724a41a91508213620c8a8871d65a90f1152bcd708721e1b45a85d9ae4ec638af1992e28998a778a39132721b44ac8b89093929642cc725e3bcb52025941334e4b492d2028992f3150d))) (br 128 (k 6 12 0x1353aca789b0af32a4a92f12d1a6554a391f25e54c8b8868d335a36a6b4d4afa5a53944c4f44291525e25432c1e85521c21c979d6568d7) (br 120 (k 8 16 0x11729e3bc19c870ee1ec46c3d95325e0629490644c6049ca6612a21e4bd291210ef20c9ea2a2424bd3326c8681688325e4cca71672ea46c43caf1d64e435c25c338af2165f419c57a3e4aa426587593d1763d48990b0871165f43393b2524d4878a39531552a68b8f53364192a21e22c7592e6388988728e2ec27c9796f3d4758b786713e4ec8f8a98d321e2bd351d6658ef27448cba85d90e4bc45c7793d29224c8688694926d3b1492524e44549495e4cc4d93d0bb24c13c9f35c13e2546393b1de4353927a26e4b4b2b0265431d6944cc5) (k 7 17 0x35ccb07634c7788592908311f27651c8588a4b8af1390391165d89721e20c2292a6383588704f2521ac4386d1067a84192109e15cb51de29c4983593e254ad08b22621c21e639360ae4f83192a6285a8ef17647c2c90b2522d2554bc9413d444c6d09091f16a31a921212921145125434e4ec4ec439614f421c8f91b2aab193352431c4392d254c506d2920f68f84f89515355425d1f484879964e88987a8bb25e9088984e93e21cad10a3bc8f)))))))))
(br 92
(br 60 (k 7 17 0x8786b11622442cc713627c498779a23343441595d1e20fa2b43f99a1a84984f8ad18e448a304a18e94828d0b29aaa8aa216344a99171de15c1888f09e18c6fcb29350fe48c9f10b0ae4d47788f13e1146d1362b426c6899a27515) (k 8 20 0x6091503d8631de4342c8d114d194930d722a3f9460fe2cc8f12b25224c9791309e42c6893e22a09e12643c9789f3bca31063045998a1ae2bc978a31334e47788a89c82b23e42ca884fa2a5d4c694624c5503f1d62bc4910b26c22a1160c48687a5181c83d1350624cc5f0ca4bc8995e22a1241e9a226a12c6b91721a18cd31f452c8a9091e225e579170fe07a638870534ef28c13e3c4ac93b086424a3524450c7434c522452c4f91509321e438579572363d88908b13e23c8a9821e27593909f1162c214c4485918c1ec1584f112164a31630b628cb390e44cc70b322a22c858b790d10e10e1f539164879a64e87893b22a34c3d8871130de1ec4388982719444c959a64bc9d1261171de8992f10e4495a09e5749c8898d32524bc4e90b3d43bc4fa2a1463bc2789d136454c50b31ae27c608fa508998d11660fe10624cd121a2cca318a2b4cd))
(br 96
(br 60 (k 6 9 0x8587f12613665477aba2763ad4b0c2334334cc95d04a3c44ac77a2a184450d31261fc24d5d1130561fd4b09f15e1fc49a2a184b5) (br 172 (k 6 12 0x6290118e1aeb98650f13344bc4845daa27a8328cd11e9e89d93d2023d48a89229a4041c91508235d2909f18e574a48590c711509109252212114a891520224c9b1292025a8b31461947d) (k 8 16 0x8592128223631cc50fa5341146894736a534598ef0d126e3bca392104854f2825ecdda9a9e8c546c3bc2a8a11a216642c6108a4788599508a314c72541d65947aa9612a5e4508c211e5049582d2fa534ca9651ea22c4f9764e82289318a29a3447d2d44544e96502794f274274544aaafa5348a8a68b31f4955b42d4698831661fc5786d12112a4e9ea0da594168c51ae21a5344e9650ca3e89e83e8bb2fa4e9ea2c83d89b16627c3f85d8aa24c7589e92f2427a8a104f18a35cb50a3aaa574d693b02486113a5d95d534954254907d0eb0c2604b50ca1761046d4cc92122a654c086b9812ba26ca4882be94d07d3ac950eb1ae13a2d44f15d30240440415a9a454714c09011f40a92a248bc97d0c21943689d1d62a252c27875a9a29a42c3d8821b44e8b56543919533a4f49598918a5f44f4b52ca1062746384a97d1b4ae96516a1857942529)))
(br 120
(k 8 16 0x7589b15e35c504aa9513144e88f896a2e0b4ad09f1061de35c4d9764346389089b18e2bcb50cb2745f4aa93d11715e19c63b0a1acad5e42bcbc93d03d3144e86b95a9488b9952fa6749096121a2425a8909151ae5689d08327a534504a695d25a4f42d44794713a4389b44c4b49e8bb15a4345a94d35d791892f25fc5d90f27638a2b4d74a4584868aeaaa21a485372ca29e434aa8e688aa088589d4d42b44e9152ba2549aa5220b022724a44e4a093710e4ec8a92948447c6b9551235e49792945c26c4a84523e2ec31c9493922e12a4daa62421ec9790b22e899231265a9350d325e47c8987589b22c4389521e45c9d3d44d48a88513a22479)
(br 104
(br 86 (k 5 12 0x8a8639790c224cb69b52aa4a8a104110e2263293b2aa4c49a90b19a2c89b0af23e2544791523618479) (br 80 (k 7 18 0x8995f13e1b43386f146146c19350af2be1042a85f0af424a48fe26c16c3f83913e19c5186d1364989c86d1464d48589316451c9d9351963bc890359a60b24244291f22a2241b47b106578848af0f61b44293615e4391e09a2d4368bb136524858b284d0aa2ec5aa1221621c878bb05530e28c85224c711f0fa4544bcc49350fa524890b21212924cd5f28e4f454c8f88307b51d4d4251b1392da4c50d) (k 8 18 0x1de2ec4dc7d21a1de2ec3e90f276ce8a490905727a44c890f44284247d08f224778794bc3bc3e8bb5c40f48a869a022143bc9b11b2a63bc479265788087d2764c4668850cd15c778bb10f08915c32a3626c2ed0d28c23c2485190d0923e86b0479261fc7927c3d43e8cd21e21e778a31351090fe19cac939214368a48632be1549c8c20e43e9152ec808578cd12627c7790119415ca089f0612a6da99912314615c3d85d87b10e4486147c2123089f10f10e44a16282564a484113732a5d4959413350106d0ce22c7a85e4f527244949454c70cd2022824bc4593315e12c3f8791264054904d89319631c2b87b25e7a91227a24c4494d09629a47c4bca9a7a5d80e43088919624a6684a3626223e4043e89893d202a489245424c790391064544554921624cac9ea27c20c2ec4518e1850923c95)))
(br 102 (k 0 0 0x0) (br 80 (br 132 (k 7 12 0xaf2de58ca390f1760b226e6292910e24c519ae32a4eca68b286b06b092215212ba3bd290851de4793e16a0f4628872261ea3095d0da28cc713918e274659660ee1ec658b31de27a52caea521766389d1752ae24c8f8a89de4dc59885885a3e6389d53495) (br 68 (k 6 11 0x525392022d4428504ef25e27c2481d09f10e3ac3acc4a5610a6ba420928688695d17616a9489d10a3eb2a1762ce1fc2c8a0857484c706328e24c858bb27a44c19c6b27cf5) (br 164 (k 6 13 0x6584110e31c9505a0920b4a598a5d4758308eb5948a8908852ca34cba915129242de8fa2fa574bc86125e52c26ca5a6a2148a86b9c93324bd290b24e531) (k 8 19 0x6b89f18e4841c90d09229e4ed611790c2a68eb09529a3ac412ca0521686b89d94f1af67475aa24f42425e49e8670de6b8871d61486b93d2ba3ac1588712435c518c71363ac1ac62a421d64544d8d71246d0bb25e3ac6989b21435c3f8eb04927a5d95d115136314248da1764bc758d32ba26c8502925e5943d86d1362082d5b59509f16a0925c42bd6722a4d49525e21c5185789f21a2cccb1f42544390b2ce27c15c4fa4210e20c5989f10a69820c859151262bc9513e6b9ea18e12a5eca78cb31aa592f27a1ea1c8ae89b1ea4d421436a7a4bc4921a9884e8ef07631c9d8eb0d71064ec2d0d3296274638850418d32146b86b9532eca5aa27a9311642ca2484f91f1262149d8a31a60f68a90d13a31cb282d5b410e44c9091f31c8a89309f22a6b9ea13d05a7a9154c539)))) (k 8 15 0x2145d9ae55c8f92f1a608a5248d8491372541da563bc4e49084d86b0c65d98e23610643c2c946124484518bb27c26c3f96f13e2bcc70578bb18e4ec9eb2a4a98a146134428f51962961845d8b987f47c7792f10a90813d4d0c72361548f90f32c7a8852549d2ba0821364bcac82d0fa28d0d11e05a23c898af45c434579a622665826c478af0c68982089b3acc70952524344d85784db124a4411d61a628c2089521a4a489b2a1363ac948fa25ea493a1290951058122e18e15d590cb08f13a46d13276438eb2b501))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 97 (br 76 closedC1_1 (br 46 closedC1_2 (br 40 closedC1_3 (br 64 closedC1_4 closedC1_5)))) (br 76 closedC1_6 (br 64 closedC1_7 closedC1_8)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have h136 : c 136 = true := hFq (136, true) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have h121 : c 121 = false := hFq (121, false) (by simp)
  have h109 : c 109 = false := hFq (109, false) (by simp)
  have h103 : c 103 = false := hFq (103, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h136)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h115) h121) h109) h103)
  exact closedC1 c hn f1 f2

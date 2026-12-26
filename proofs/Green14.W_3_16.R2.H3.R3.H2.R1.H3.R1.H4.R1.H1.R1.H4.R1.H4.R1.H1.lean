import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H4.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 76), rootC1.2) :=
(br 98
(br 107 (k 8 17 0x12236c408cd09f12255d5902993e4592f10b25653c5dca7a7e4a49714321a1b61ec45a6e45c668868cd4ad031292862b29e89506b25a22c0b44fa524ba6619e5bc77866ac64bd1b1491021ac4592920646c46c019292844cc81840a7a0b240ca112a4f98224c6c89785f26627c4fc418fe2ee565030811031ac4fc9992a4bc4cc9f8fe1844898211b27e24c8b92f2664a84f1b6668868cd20636c9729c524979290cd45c6084987f3bc8193313e5c8458c119a2e42d43fa364bcb7) (k 8 16 0x488f32c640c40cdb23623e53c47ca1a7218c8d9470ea638959372de29e36c9185f1392465044b92b20c4d98e25e868dd85f21a26d1b2dc18ca39431b6304a105713f282564a493922e25c97a1a12a40d1b29c16622412e174b32d52f2c626c638ad8cf2ae2243f82c89f10220cc721c4b4958cf0f627410c3bc3d23e1a4c713912d5646086f1061744392b19e26c5ba5ea788189112e45c53c4fc8d92e23628e53c8d8ce4d98e09b31cb714e6697213619a538b909b14e2e55905d34e36ca892d12d55c8f92b1671b64f53f12f28e204434969224044bc4054b14e55cd95645cc9f93d29e4acab91f3349715119a524ac93925e4b4404b1aa627427467172818a489519e47c8b8668952524f49583b23eb193f46cc3))
(br 92
(br 122 (k 5 10 0x14919e244538c10a70ba21c6793318228cb30c12a65248b92b2524f8cd) (br 50 (k 8 16 0x4488f89d28e29cef20615e3592b14714e5652f0538f33bc3ac2e8872cc8198613e1443bcc28da12e408819330ef4bc4394e24c859ae1e64bc598b184f21245c5989f2744099e09a2249589d2720ce20c4e93928cc706d1de31c33c639022b618ec28d715909a4a4812f2b290a19e5341269c8949395e5650949124bc498cf6143bc638cf03d9667983d93e2454914b10a4b4b2867a5212e28c89204b50c118640c4487b0c631c4ac97aca0f60fc53891024072065713520f448c998eb2121d6425495446b92d1b575) (k 8 17 0x1032564347789713627c21a205232364c4274408f316627c48c8d93f166204cf4a424c204598934ac25224c81272568639128f82b44d98e4ad0b12923642cd721c19e4cc4e96619e26633c4ea924344092210329e678eb12e26c5795a35d2f0d71363bc5994624640c8b8ad2564c4518630670e66389b3341de1cc618b333c6390b1510c719a204c88b52625551f2661263ac358a74a44c46ba16958338f310b19e3cc3389a1069493620610e598ef0c710315e9784192f27247c8b93129a6699ea78978cf2e64e428c798872720d64bd2b4349d1332160da678c722485)))
(br 102
(br 134 (k 7 12 0x174be8cf15e2569c8618f32824bc678af594989a51792165a4638af12325631c29c8d96ea88538b752442c6c8a48cf21635aea3a8578d912354442c4acaf1ac33c539512565257d147216ca92a0771ae4e48f1e61e64a8b192313f08a98a16654b5) (br 99 (k 8 16 0xc897f28e144958a101d10222ca496a2147587308b28e2dc2f8731362824c49e95a858af08327e26c5a8818ce11a19c4c4ad2bc1643b8b710628a2a0b72722bc56a4647c27e48cb51462dc39a1623e428ea11e26c9b91b0f640c41847d950f6454952621d4254254478988f6568752d4428849372620f622a67c98936215392bccf13f19e4c4d188f11621c0e84d88310e2551509893625c7512b2a623c398458572864c49592a2624e43d8ea578c3146214d9) (br 109 (k 7 13 0x1162845694b27e24c4d90318615e2664bc5a926284858e614635c998a116a2dc35c9583e8c112a2d44e4934545090b1cd3714e2922543a92f08b8710ea24c48cad2bc608b74540ea1144a85b2b42dc568c32967a88b9031222dd3729c8f) (k 8 18 0x25e364678d714e1ea8d9370931b21ae798c31b52fa5692a0ad1acb18798753646b846caf33c6091f22c35c47c7588b2b46c8c12044cc9884bcc31d61cc3a89313635cb518222a58c6b95e262538508a70912b44d85693d332504a49b534a35cbaa7e16a3645693115e4fd2325e8d86b88d8750ee26c4882788f2625694e365370591422bc428830ea35c6caa6818b70d71262bc6c94913315a1b25792a45c5390303392629c4cc3a96522a634d90b23045a8e61ae40c9f84f2044cc6b8c312e36435d370e62ae1cc498952bd5309791f282544b291728e538a398d2e65949b95f27e4c51517523e5043a8579170765cc6b8b59bf3425fcc195f23e988d6a481e66b93f262136459650a25782b96530a4549895a204d946d2b))))
(br 103
(br 78 (k 6 13 0xad0d21f44886c84108e4389e8850830590da204aa9152b48690e10a2d4488178470c723c868830fa43a9e618978c313e2bc5c4a59492aa3bcb31231062ccc742430c5691710225c27c578568732cc7910e7a88b) (k 8 16 0x94a7a2553111225c3591b08f2a20e21dc4b8af0bc4f49791b22e21a564949012cc671e61a4c311711e50c8593710b22e5cca18c30f6949330970771de52486a628d84388112a23c579171de979ae0458ef4c41244095129e3bcc323c2bcb32442446b96f26e60cb18c313e4a42bc27c40a52598a388913e63a1208f2968b88905793e4c44cc79a9245cb33d425c30cef13e27264c3a8d72ce818b31150ca27cb791b09e91b4549ca2e25c4bd032bc204ac8aaa2a0da3283486d2540b4791030f626c46c3c859869254c32bc988328790ea8498e5688693f27210a0f23394b11540453c8693f22e4bd031e66187d2662442444f9554241ae4c480a0612e8688193f1e64a8b329c27c58cb789ca5230c8da2e26e4fc9889f27226e4b4988ea6389692928626e27c6b92d56446d2f15112313eac91b2864bc27ade25c9ca1a5784a88a9034c46b9092b4d9))
(br 99
(br 117 (k 7 16 0x14b1811049f9670d2112ac8cc9812b21fc348569128f8209594a452ca486925256498a2a2621364fc568af2245548086d13645c5793f1864a48f84510a3f90e179272b68ad0d20be2bc4d86915a104950c22b247c568578ea3f8f211630c478832da10a1a45a8f24249d) (br 132 (k 6 11 0x9c95509728c274db0892165bc4f86c95e1b2ba8ad19425c2f8c30e615a858858ea08a2044b93a2242844493913a6d96a1b253c57891898a3e4a430c6d89b5bc6108f8752de1fc5aaaa42c26c3a8a31b22bc9f1cc95) (k 8 15 0x554ba8b7afa5344048a89e8b71b62cc4fc4f885142858ad1e4518951d45d43c95913f42c6d8a48954542544f9472de4fc3c95a3f8478ef27e42c5544a8750f2569b222a254454751392aa4545993a0ad09e60c8b93915c5543287510c959b20f22b44fc449032724ac573bc2ae4e52309b0de9b92b27e16a4e4428ad2063f89b87527e8a81d4968651cc9c851895454d94c4af23e2522864ac10d1f4c42546904105a4b49892b0711022dc4785d2568f8db08197348c9492d25645c58c278830c216a2b5310e68f92a27a2b44385ba3e4a4404b78514c5151fc4288a95504f20223c9592a4fc0bc4789587919caf10a13619ca33644ac8f96f1b61060385a8db5cc9f81a46510ab18a3274c3)))
(br 97
(br 134 (k 7 15 0x52c9592f2ea489312021364a8830d728e5449f92911b1ae4c4979652144bc9f9032a24049528c20648ca58aaa5e428952cc2cc4a9552bc4bca38d912f1b2329490f31062523eada554489952ea4e841901126508ba8492c64e42292d12f2720b45796325a554a89672442bc989232a2ac9951311632724b50112a3cc6b89d4a4b5) (br 141 (k 7 14 0xd915e2d42bc539ea3ac126578d91063ac568b525e1d8d712f27e52c4986b89530224c578b52da9e8958af15a2565d5631d68a85691527a2d49d0f31062443b8af3651714615a5d49e8a325e3641fc608b513a2446cac6256364568b535d03) (br 148 (k 7 14 0x1ae1ae3d4a709d1de568a78a115b29e338ef14f2629589506711a24c3f8952b47984991525e2b64bc8b94f1233bd3915912a5249f9e64056f0a88e22141e90113d14e3cc4392b202364b31011b24aac657852c7aa2e36c274408db16a2841b54b2142d4538af10a52c808809151063cc7aa2eb792e1e651c4a8d722a14e2742888514f48cdb28c14e45420c9d09525a4e5012cc5cc8a8832b216a9ca2e28ceb) (k 8 17 0x147206244568eb14f1652aa544aca5e18253ca584d2aa1843f89136c4b89794b27225d17404614a08f512a53c2445aa063ac98a2a1824f477a3e15e6c8518b31812aa808f51551ea504ad8478b352ca788f9468a8d912d27a16e2b4808ad957454db13f2aa15a8f91729e424ef0ad27a3329692f40d6f2743cc958a895a25c4194b27e40c2dcad94f27a3ac5084b8eb29651c7794f4ac2b49588f4c5151671591822852f13d12e284a589d15a8b92b1b610255c4e9232564548b8732cc2cc5b83c87f2d49692a8084e93d12620c398c113f13a3cc8b92e4ad1f0c889d2148a89589122a5790336553))))
(br 67 (k 0 0 0x0) (br 91 (k 7 13 0x20ca385a8d211625c358a33d4224518ef12b11e36d150db25c4995e09d12914e274b352c8d96f3ac4e4428ca9af25e58c808852bc4184bc579121fc5394610a46c5785aa729589b92b12f29c4993910a2d4459de2ae3ac8d90b434d7) (br 107 (k 8 19 0x36c9990322e4b4978408ef5b420477a121de28c539031ac4b49f09eae236c4bc80a92aa84f8a728e42c7791725a25e1cc578d92161b55314626225e3bc4bc51a62a4a6eba8449792a20d658c4f86d94f655291a129e554bc95113e405531512668d90b12b22e1fc6d89491724c8081ed1b2663aca703f9b6544a360453c358a30ee0ce1dc2b93f1427788f22e29c1dc1e8450b24f90b0890af4dc4f92f22e1f43b90b13d6f1532363649b8a725626200427829c4f126684570af46ca988229e404518771f5030930e60ae4a4849630a71cca32163092a1372e2204d91b640c40d010399b622c808d92e206b1b23e9091b44bc968b2578368811032665187925e27a60497a2e538538972a22048493e14e68cac8510db26627c53a125b4950af1161448496d13e4c436c8b91e54c36aea42c6507326e204348998695249591712a1221464f496a064bc8ba0211e8596a13e4fcb789fa2e25c2048b92642cf5) (br 109 (k 6 12 0x26e24c2cc3b89328c5a8279032a627c94824d2914212480a564dc254949652aa25c4783a8b512a3bc959552245bcaa89724d4f2bc4e81ac3f8328692744493e2bc5d44792255509) (k 8 17 0xb992f2ea08c2f89f09f0d61644183c9291d4aa89523628ceb03f12e274978a593f23e1f4489151591e4811d61173cc518eb0fa5bc9513f0953ac9f3d407347c9692925e7785f1ea8485a9c129212e27e97aa61165543e83649f17d5543e8329225189725e8489f92b13e2024a44faa62e64e9033ac3ac4cc2793a25cf52cc554449172563d4254989094a42b22244992f4cd530f50b23cd1b044a6629c8d9292a2404404468f30da164ca829cf31744f86b4f451b021de4042242491727c45c48ca894927e24c998f53cc8083295327c735bc15cb786b12610c3c85088912615c6c81492a27e72cc09411165548b9ea3065547aa629b8a49330890d24f931256948358ef23c2542e82f0ea5f4bc96d2ca554518798a32aa9889146d1506b0ea254488ef0ef0ae24c454499554c4358a74dc27d5312f1228da0630a3d4048404958f51662c89f2529e92f25caf)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1 (Nat.shiftLeft 1 64), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2) :=
(br 108
(br 102 (k 6 10 0x12f12f54c9189e88d0da389351e620c31c678a194f2a69a88f1e65c84d82d89111a1f49310e08247c438438ae3ccc31712be6549992f12f4d47991f2e4a3) (k 8 19 0x3bc4a44794e146644a992927c254498639128482cc48c9e8ae20c590da618438f311725a10eb194e0ba22e4ac94a9e40cb306b1824a48d83791b12e4a88da5e27a27c8692925e4384d9766b88931428c958b192b29628c29c4b89b12f4ac519672144faca27e46c338198d71acb689fa5e628a196727e51c918a193f18e8d9332561ae2be29cef13631c598b692f4ac1ac4392326e4bcac8979ae19c35cb1a564289f59423619c8f90e1ae9798aa88b18b095116306b0c10cc7d594c532a1552d12318a5f4ca94329647c9592f1853625c42a8a306a96aaa0ca12e1ae3295d21c45c9695525606d2a2434792aa57c51ac6a582e8650d70ba5189b4bd352e433c4d86f10a2cc6385b06d2ca3c88711f28c418488488f23cc13ca30daa78618c74249d))
(br 128
(br 107 (k 6 12 0x1732ce4dcb093525e4f44fc9e93325e45c79065a7e3ac99a5222a14e23d1725e4cc891031d61d65b8851160325a4a892f2eca112f04f9852669496a36cc5) (k 8 17 0x30e594ab95104f1534bc6da5645cb78b7a3e25a25aaa8ad2921e4b7ad212a4d46d8b6aba25e0fa4e87925aa5a522da2dc598b512340c1fc6793d2ae47cbb1231222b45a90d2865a4a358c4bc5191f0a34a42ec488932c61e45190352409e2d4a592f06a2347922a2443495a25e4a4488869032a25a98aac8368851b622a5a44b87912a28cc31962c62ec968790950f228c3292926a618912b4aa89595718e48cb18518f24b425ea792b0cb2924d4c68c31e4aa9225aa6222457ca48410aa224b383912e2da1543487f1125089b0892b45b45a93a11f564b68512621d452cac976292564254732465a93e2b218c949492be2cc3596e06b2845f49d10d21c454b693d25e284988b55c45948a8569492c2c185a96522a47c875a416656ab20f223c8f895ac65749689d11a13a1e4a14a4c30b716643427c3e90d1664b5650a327a2b53532ceb))
(br 92
(br 98 (k 8 15 0x9b13e2144a4b09a9292564c71220a7010a521949f174c11a92925648591f0634ac2be175514fd550da9715448d83d8852d50d1712c626d2d0c10c70cca88b72660be4cc9f87314e30c4d92d4846b8a11ac2164fc9096753c2cc4f8a727e14e1a4f356417c509372b229c4f9ae2b258caa8b31263cc2cc9b8ac94b29c4d97631c850599175648d92114f31c6b8da0958ca4b96325a46c53cad96125a5d922438b982e9211362cc438388b310ec392d53c19d590c3176544194b314e4b42ec2cc90aa24b481a9e5a85d8a71ae2dcc14bc2b2a492116e20c998678b726c149242b684b9ae26c93284cd) (br 68 (k 7 17 0x2562ec2f89318229c4787b0d628c35cb285108a4b48b8c72065681c4971291825187a18233c7d07998235c53c678d74bc27c7994609e2ec2f8a70f623c198a32d45508b8afaa26b86095108a42c9698e33c33c8192b18231cb519431ca58818eb4bc33c638eb0cf52d8106d16a15f4ccc09632166b8eb0d73022eca58212ba94a429a85a9352ca59c5194b15a12e1cc51a3e51c2b50b09f10b0c66386395d45cc10b52664bc2f83d33cf5) (br 148 (k 8 16 0x90aa246ca388f93f21a3d49094624228e3bdb70a30d6b2890a6a5d83f8428710a662cbb0d623c519471e62b4b50eb22e0ca28c5689705709729e438ad2ec8596a12e53cae8a89330a358c85ace2ed3535c0d6568871421362562145a8d6858908a308757c25652c9f2d42a9352ec4198e26a29c5984392e35c5693f23610611750c85a4248c4394b03d23c428b307b0f21545688307a2149b12e6384b89f1364d4bb33c25c3f88d10b1ac594ae8a31860e64ac9983d24c29c971471d635c5384ba5653d4917d1469896a2ecc1) (br 178 (k 8 16 0x63abe214256af8c10c62cc6ba161ae28c4d47a8c6498428b5186538598478f512e27c9a8b531c40c4990d12e3d45a99a678a193707953c42c438cd6144256113725652cc193319a4bcf517616631c318cd2c258c2ecb1b1242485183266ac89987f18e3342c90b0cf0d63d4438a327c6b8bb52442c8b8cf2124cc42cb093319e32a5a1463d43f8c70ca062a898909f2164cc538cf11f05228c858a706a568f29a89a16e24c7a84986516e0547a9461263585b99a13323e2cc3fa5e13e35c32946176668a210a1ae2cd331ea42c8f85688f23e42c1fc651ea23e42c63145830c718211a2dccd57c5843292b26a2149686b92f15f08a2d4cd12d42c59c9795f19a8f891ab2a886b8cd4248713525e6c49683510a0624bc53c9fb628f8c145c39) (br 198 (k 7 13 0x19916a6544bd550cd1861fc859492660aa30ca73d450c868653325248488f8c7256434a499a56419ec2883292d68c2955234391511d6724d8991332584968618cf15115cc48acabe25e2ec5189b155550cd22e3044b8910312924cd2b15a26633c5693e19a19e3344fa42ca8b1b8a1221e48d3d44d) (br 38 (k 7 14 0x53c5d8ad30a334a490d0bb19a47c5104f97647c53abe0b21b45683512225a8591f21c24ca59213cc4bcc38a31e6176619331212664ac278b7334654af98e428c18d712642c61c8f90b53c1ae31c5d8aa84aaa23e1fc5b8a798651c858cd10b31cf5) (br 28 (k 8 15 0x1592b650c959493922b24bc6695a1762b49112b18e2464ad3f2863065b4484cf4bc4ac59a664288689125e2b4334cf921615b50cf0a32cc638ad13f1221941cd5927cf512b2862de9f8970a32464dca190a1b44ac91b0623e5245192b2d6a587a89195b27e14a5e3055506795d0cf52cb3a9e3ac7a85186b2ba18e574bea961ae57c67a5e2086783cc6714e24c35ca78aa5a89b91f1952108718e1b4678ad1850b22447a90d05a1b456afa6d4ae99a9a8958650c610c334ad12224213cb199e19a6dd0d25a19e36e2b92d6d435ca196314f60c9586792b114625b5372428908a391f53c968b394b19ab1a6ad68608a70f52aa2887a8413cc4d47a8973348d) (k 7 16 0x24c678a70f325628c3d0c72b453c9794925643414c979212ba434958516d4ca92d1210e61ac8687a19a4b4ad2d44cc538b313321629d2b13e51c5689595d27e639ea2c63ac7a8d718e26633c9799a1e629cda9854846145d99d2961265a89f2b4334594d43d49586d10a1ae3581fd1f2062ecbe8ba17653ca1a121ea5ad4913725a4d49598952c35c53ccf8a708a48c908852ec9f91f2165185198926e5b4a48f54bd55))))))))
(br 72
(br 132 (k 7 14 0x9210419ca5ac26b44a9a916129205d4fca39432924c4658db5545c52d1d45844cc9695536c1ccb307d1666784a8b530c2543a8a325e3bcbb2743d4328998db3926342e87a8b31b62d40e84913ea48ea1ea5b4aa84f0e62ec0b4288b24b49d3042ec6781e4b50ca504969de254ad) (k 8 19 0x1ae3ccaa90b19e19e7a8b095d2ce36d1517d0c303a2e9611eac68a78d70821dc9a8cb1863d47902d0ee4d4b38d21763d4a991b1864fc554d286331a9884f89509229c5a8796e46343294f1eaa085a85a941175ad38a1ae28c8d0c31ae53c0a8db146154be8651511462cc3c98d3d44d0d71b62d4758f515d11e2545991516a3c8ea6089093f23e4ac1bc3390d22a5b54f065a6a6348a96d18275856c97966454518c111a7a93a0d2254458610fe1e44995113526c518c133459c9782d0ea2ec5389b12f2da58c8d91f24229c5d986334c50cd0ca0d729e33434afa18626c7585699aa984b94722e2ec619231d64c42d4cd08d2b56145426e33490879614ce9a921a2d55112f2a24cc8a9210b20532ec5385930c668b331559))
(br 96
(br 102 (k 5 7 0x4990912b17614c4796e20636c7a85dab242c3d4858db424a3) (br 122 (k 8 19 0x30c4e95513327c858c713314631cb316e25e35c478a312e2d45989b9432d6594a390b25654c639312664f8b689514631c5a8b311e24cc31e414c418970953cc5984e94725e6189235a52c07e504d68ba5753d2fa2746914128e0d69592f21626e54c5b9551e627e4bc6b8974ac930a319659c7993312e4f84f93d2ca4bcad89d45c29c4b84e85a5f40fc3a8f310625d2b00f0be3acc711f1ae11625c419531ae958458cb12e35d1724c20c3ac958d732a17c7512e45c7993ec49122be31a544a987982d0a28f89fa2a9083ad1f2962b48a89745c59845c891064c44fc4192129250498a2a16e8598eac89e8512be302504a490b15f2e218d312b2638aa89e9592aa8f84b9492c699971484114ca8a32cd09) (br 117 (k 7 13 0xf4a895d0c61243c8590968b22250910318e9887d0a72da1e45b8a30c6164848848fac289193d16623c5b91b11f11f16c998b324c2549e92f1464489e9712a24e96a13e11251d592562b435c7d0790924a431cae8a32964bc59a121462dc7d1d430c5182585f2064f8ad19565) (br 132 (k 7 13 0x5d8922b430c6b81ea7a2b4290bb1ae1542f8c31644e83a9121762ceaf8b725211444b0a1f442c5389f13a2b43a9311292b2968af9a9262624c08512526543aa7a5a8a08c71b617427c6d93d52429c4f9332ba44828c779ae27cb50858a31066d8c71662664f8cab282ccbb2421632de908908751124c46393f46d3d0bb2364c42923e8ea8f8c696513a2e6a497114555) (br 97 (k 7 14 0x484978a78692a23cda927a2ca4544bc3e8950aa1a4be83c8551457109714679ada1e647c5aa621062b44fc818bb15a2cd5318eac8a485d2a22545a9655a46f4b69653522d4234a793d2ca5b47904e96a5b46916337a24265434b522cc5a8520f21b646d1516308a2ccb54c529) (k 8 19 0x484565332164bc8b8ac84f2062065648b93f0794ac4492614e32c478791125a8b71762b22ec1687d1952da4cd1516f4bca31590d22244a9152b4455314dc1a43f87911232c9888f15a2dc5daa612a54cab96718a29c9785da4225e9588d12e2b51b0ad13e28c4a8b513f2b6624a892b30251c9b829c4f8cab289f98714f31e42cd296f25c4bc8d94714e4acb711e2b48b96a13e628d492a0c548428d5912ace82d4c087318a2544b8bb5653d2244549092f14f2c63145d87d1461d5a912a14e224484228a728c4b85d8a73144fc8b89317629c51a2a255590bb14646d6d5242c642c9b94f1de46c95a2a4f428c9b8a721646cb54c529))))))
(br 80 (br 132 (k 8 17 0xb3a5246c24d2112167498857cd710e27d490d727e58c57c9f8c74a49891b0d73125ac9786d9216d5512929e8598a71ae1de52c9797626636c9f96328e6548f88713e48c2ed292d436c4f8b31763348559428c9f92f2423347785ac9497d484978a71373bc599761ae21c9f06907a5686b8a71864a45d90ac28398a324220c8f8b315a35c24c4e8b315a31ca39861ae30c5699a7a85b81dd3718e27c598ef2ec1de5d89f0b2574a713a2a221c9496331218e30d6d1742dc3c83b93a1ae7a8ea23495) (br 68 (k 7 15 0x36c5b8c383f93d28e4d47792f3125a4b728c24cbb1172424d45d83685513711b2b6594a39de5192f1b65b8fa32a4d4978bb0b72925f4bb8bb484691292a24f428c978495949085193d18e8a9d613a2d4398a315a16a28c5693d4a44544f8db35cf5) (br 164 (k 8 13 0x27a484c293511502d3156d1992d24847d12b2de47c4183e8a32da5d847c5b9761e45194e16a16a2e9292ca62ac6216174be94f10327a628979763525947d0492fa2a2979650bb0fa1cc2e8cb18622a1f49528d6d35c1e45985d35a0aac297d05a1ae31ca082922a1256508a85d0aa254491f44844e87d22a349d61714549093d0f212429e8b91f2e23cc4dc0fa8a8aa48453c95234499760c629e3cc8f9861fca333418e11a31c3aa9611a66a2a2964a43a92f4d531) (br 148 (k 8 16 0x18b10627e28c7d16522ab685a8a315a498a58b4b0e16a5949a921544bb1730aa254be96f27a37621c908691e6a593f3142b48d8b788531c5388a88516a25453c639465d8a892127a46c9f98ab183c84f0ae1d43f8619460924bcbb0538c54cc2b89b91712a61c4592f2ec5849f89e989125a91a44fc2ecb8a6a2665ccc3aba0da25e4fc6937a1541cad2176254d48923e83e93d0aa1d46588d8cb254b285d0ef28e5946d8cb1860f24a946b69ae0ba0343c96522a51c3a95d0aa0b41643a93310631c3685a8c330a16b2a0cb3321b42908d13a594491f46549992f0833521e4950c324645cdea2a349d60b309231d3f0f20bb2d227c8d93f35c24c6d9865a86395f1961769ea6a13f23631d4b455311230e628c28c8f8b30d617cb51211f425cb69650f266c3e94715a4985194e2de1cca584f87307a484ca9cd1d42dc318ad1361cc7f10616e36c348458b312e5a93a6385b88b35cf5) (k 6 12 0xea2556d2ca4d447c2686ba2a9889a93122a2b4cd1372a6574a094709f2ee59c8d8c72966d5350c32c69889593f29e47c504eb2744ac6b8cd31469))))) (k 7 18 0x9f8752be42c399b614e1ec7786b10e23ccf0eb2dcd728e31c1fc4387d0be25e54c4589735c13ccf09717b1ae438cf6bc28c6594e14633cef09731cbb0bb1ea1550fa1143598710e56c978a72ec5187309636cb50b516e4a93a11a33c7a84789d21c5189f09635c31c678873bcad)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1 (Nat.shiftLeft 1 70), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2) :=
(br 92
(br 102 (k 6 12 0x2a8732123f86f11e21c8589715e27e1944790b1764d81c89310e29c21c8513510e23c4989b5948b84783288529caf91736503) (br 122 (k 6 16 0x11f02189b1661cc795642b458c7b0ca2162243f8e62cd4b03c9390bb26e4ac9c942564aa89d12e2cd1f0a8a562cc4183d8bb4d5294841649a89708307b0e29493a10e1fcbb0c72523ccb330c48933) (br 66 (k 7 15 0xa792916656463840d2b28e46c9b9671ae56497a1a21a4cc53d4d25ec89610ac91721c97851d2f575550c313631c578598a71232a24a49c8af21d591591d62cc998a715e97b0a2064dc97877a3e14c544818ef1663cc25c4d98e24d8526642d21) (k 8 17 0x13f12231c5d9470618c709221cd915a9885d95b1860c74a479216a78618a727e40c5d9d64cc53c858758aa1143582290eb382989b2c250c8d9510c31661cc5089711b0f6948bb31c8193726642d2111f16624c47d1714e1765d4818ef0ef17640d313652f0a793f28e544af93322e978eb15e40c4f9ae272674ac9612e2524848949632b22bc3bc949b235c870971b235ca79572361d6818538c12cd2f06c8bb18ea786b06b13e51c998bb3ac1fc31c6b09e174ad88759c6b85cc4391730c3c8b715e35c998eb16697a6ab286b92115e2f25948598e18e4e8af8f32ce6c8359311ae2622bc4e8eb1669785391f2169088a262574564988f35248b86c8ddae257c4e84e9de4348ba5e13e1b47790b15e29d2115555))))
(br 96
(br 178 (k 7 15 0x518490bc82d08230c59a521b68b949564174359290d728c6c8ac94907f2bc6c8622cc7d0db18e22c578419668488599a1ae2bc1dc4e8a116e22c638d6142274a18b328e978db0651b6322574759123644ccb194b2ba2489b9291d61b24a49795e2cc311f4668ea1e453c949551632aa52c6d8d9186125a912908236d810d721648ca38b395b2a69991f564124cd0cd0c515) (br 138 (k 8 18 0x1f43487915126e5d49e8c70bb18e109551745549e88635e2b4228411421a46d9592529883f89d0d248c9e83f8ac88a19c568f23641acac9850ef28d2930c5248190b22e09257c3e8452f20d257d49262545371852fa5c4ae9512f25242f2b79494c51b1472a252415a2ed1721651c77ab227e564a34a4d71222de58cde96b2be5d4c897927a5c4a8821ab2554ae8911a912223c4e93d0bb252a795930d2108b12e2846345b9a1312248578f211e1e45bab228ccd) (k 8 16 0x971760f6398c30ca1763ac398c30caa984a4ef31251c56a6e11242cc70bb26e112484818d95f4484252449d630d5d15431c9b8730111b2544d70a32a23085106392b1d61ae1cc57957564890ca20b021b20f23655d1f4668ac9791b22248481949f27a4ac248a11591331043e9312bc6683283f2425243983e8d707ed4a129b8859a92e224c3c8490a33648f0c312b3648598e2666f46f4758864ac2e6849223341cc668af1ae51c2bcd92161663ac578998fa3355323c4ccb190921647c33447c59a129e85790907d2546ca9a095524cb93f0da989510c194f4f43e951485370eb2563645798e3aaea2741222a63984b92b262524a592f1228d8618b347c564a4a0225627ca387725e6c8921125444c4c28448ea4dc4c49536453ca494322e262a98732ae244364ac9312929ba02be848814a1236c9e85991b574bc8bd8ad0ee2362b43ba1231254446d09224956d4524c484f4412923a8d927555)))
(br 108 (k 7 16 0x12f14d4dc4a87318e14f40cae8c712226a0ac389390a23cc4885930ca311645c46c9b85d9361649a88322e1e64d446cbda564a89893d23622a45c989354e44a80687912a1fd2b31caf11712a25e4d4af92b23e254bb11612a578428af12628c4aa6e23ca71591de1d4988578712a256434a52103246989510d22451b21212a22eac86908f15e9884aa126395a1221e4578a321231c9d) (br 68 (k 7 16 0x2dc5186d2ca1fc578450ca27a2543a8f52b4ba84d8b71062749c8612c64d420c208578ba21c359ea28c484398871460d2694ab8ea8494215e454569b640425e1cc519762b48687912e254d71612ea5549a8ad3022543e8d72b23d4cb) (br 72 (k 7 18 0xa32120aa2bc168a3272424c30eb32c1ec518578a34e43c8be975106194389551362cd4f1d642429c4d8710925d8f50f51666593a56432c598db18656815d032a222aac9391b52921845389b22c4d4b19170f21cc5198636ccd) (br 132 (k 7 18 0x2cc6d9530338b72ce51c4f8d71b6d68da1b654c9517615f58d2118931a6d55116358427c8f92f27e20c2cafa1762cc6d8668611764aa9a1262ec638050bb15731c578ea2421aec188729a1762c24cca8a42309eaba86d8b31571764e84e8bb2146686382784919ab189f1ae2ecf50671b635c4f86b89f1b6d68c1929214a486b8af14e2cc751b565) (br 164 (k 7 13 0x4e8bb0bb0921846384789b08236c5b93a05d2ec498478b72754f30c6584a92925e25e36c4a8492bc619ae1ae2bc458cb12128c58c4a8979ae186434a311621a4a42495ed48fa1151965944a84a91f0de398c70cb22a484454af1463f88f0590351ec518cb11e254a758c1e69b96120622e534b289531c4541c92112a30c9311ea799a34236c1254b2ae31a6c4cc8cd4541e622abc94d124c6aea4e531) (br 156 (k 8 17 0x2f235c4f5150ea14618628c2a97326a4ccce98922a9089193336cf508714635c5b8cb1f457cd986f26e45c8a95315e26a32c4287315e3f88f14e668b395f2664bc6d93f2a61461066188725eb8836aa218609e4ac9f94328e639534d4c289a8db53430652cbea2a5349eb520a34d4a9890a9a1249b90d2ba3e857837a6e4d422c0898e0ce0e46192623ccd53c5f43a8552e219a2de51d4d3125e4479373d41d49e9ad1e61a424818e3199b0e6b89ea6746d2ba43531) (k 8 16 0xc733247c3993f13a2bc4d8d706d0c718431c57a6ac28368490c235c75a2a0aa1a40e49588b2968f82e8a31bc4f88a85912a19c42c2b8bb1545946d10a3a8d086d146358519210550821c8490b71a49d0730521842096508618c458fe16e1764988f0d629c5bc9e86f1dc428b313a0692f24e98e618458c31466b9ea12a154978779461de2ccaf1ae12a35c619963e8be8b32c2634a68a79910ba6f4a5a6a2ba5851525e1ea1ea46c9f8b31969e92f12531)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 76)).2 (Nat.shiftLeft 1 64)).2 (Nat.shiftLeft 1 70)) :=
(br 58
(br 108
(k 8 17 0xcf0aa28c9b92f17623c33c5d8a325e11e28caf4c421c5d86794b26e23d5510a8485189315e1944796735c2b44a4478b315a28caf236244848248af18e4acb987711235c5c4ae88918e5181cc3498eb389b9090a323c1d8490aa17c348c752c9493e6084d8731664e46386785198e8493a0d227c249950fa244438368ae31c48c4f96f59c2e2ab9334bc24c4d85712e4bc0b44d88710a5d9ae52cc503890e24c4289107310e5183f88523623c9b8ae93514326a46c9526c50c3888b0ce26c4a91712e23c870bb2ba54c958a31ae4d41a48b91e4995a22a256398a311e1ae19c3991b18e3cccf10e14619c4b85102b8670ca4a91712e6792b12623cad2bccd)
(br 96
(br 73 (br 78 (k 6 15 0x8d8951651f4a79290d211f0ce1bcb792f29e25c4f9764fc2dc4b96612242c9495536c56a1209f0ee5b83511e4bc598cb0d628c27caf9412e24fc54cb34242ec978cb1a4f5) (k 8 19 0x1b64f4b689519a11222cf521205927a224d719a3d4848aa12a32c3e9091ea988b68390d227a0e45387d4c40be4f86d12a1f4449ae52c2d44592f2427584f8b54252908487f2566d9172064c47a84cd2b0d653c7a82c8791ea978892bc4ac3188b2d44fc818af27d5306b09e2245a8671460f24a8af0eb16a53c4a85319a2bc55c4f9472864bd4915a5a43ac578a7225031152ca27c569432962128592f36c35c5795515a5049792d45c45c5984f0ad22a5548b95e11281aa629e4cc9886b12a55c218670791b62545688928c3f8bb91516a2b44a9312bca588b9ea3345548f8b3425370ad0fa2125a92112a1b62bcbd94b4552923c1761dc7a88f07a848eb19a15e2ec2dc798bb19a1d9160f24543e8391422ec948eb19a22457c2444489e25c334af176458568a119a1da5614225425450a2a23c568bb1293ad171312ee5a4448bb40d1b)) (br 79 (br 122 (k 7 15 0x13a2ba48c3c92b151282554caa6e8a8a795113a2a6a4a6626e4ac9995d47c2bc4593f26642422c518af1cc4cc75aa619b28ca186331c4cc525090d24eace18e2bc4cc8592b1d645c5d89995d21631c9b94714e3c85152425cb78a7176848399330c76645384788598e8494210b32a45cb78a736aae8bc9330af26e6a4d294f2c632a2a25c5d91222e23c5186928e5c499825ca3b2a525092753d) (br 78 (k 5 9 0x74a48b508f53c2d46912a03a194a49222b41cc818bb0910b25184ac3983924481929254eb) (k 8 15 0x731634a41b68187f12e2b451ada18a4ac3c85309e0a66a4b50b53325c4b68791942485386b28e22c22d3323c6905a89527a29c34a6642c42c9eaa615a9b8129bb2864049ea529889b93318a2ec4a45682e8492249b897049112998bb1542e25b4652a61241ac24889154d713712a1fc999492524f44f463a2a2ed312bc31cbe99916a1cc9496d29227e2b4958b52a62aa2d4519531421654908b12a4ac1ca529886397d2d21fc1acca9122faaa9532522b45a8d2758638339290ca29c0e8e62bc29c518af15d2164cc8f94b0f447c9992e2ec890bb0db0db664a4aca2543b9420d20f63f87707729cb50af0d22d4ad4240f24049694d2da4accc9ae52c4045a91532e989090b31d61ac628d70c51a43c9090b322a242254d718a2ec8492b4dc730a78db1a43ac3ac778471947904f2063ac8908914629d0923c91))) (k 8 18 0x1422025544ba9e0772e64ad312444b4978dd87345414c459154a44b8809290fe518cb35c4e86b8af18e555090a33342cc5786b8af23c8d8c70c718a23c5cd550ca2c85391f1663bc25c5791e2f648d1b18e848418b32e648c2997b0ee2da524bc98a4543143915d29651cb9923425290858c71d61662bc8a88e48d3111b3347908f12a15c348db0f62ec3e8778bb256988a78b291b2ed0910913711e7784787f36c959ae166594eb0c72162cc349ea5089588aa922ec4a4979335740a34851504f146ae8bb35c4a8a395508b2422543d12e2f23bc8d8a32ed0908f14e2ec8f85395323e4a92f0950ce958b194b0ce504a391b2164acc73d429c4ac508a30f45d9d6448458a312e36c31c6da620ef1464588f35c1f4778a315e36c6ba123acb51551762524847d1662a64bc519231e62ccf50a318e2cc28c61176758db274b7)))
(br 72 (k 8 16 0x5196115b27453c35c9c8eb112424870652124344e9b65a83b8971260be4e8a112a08e5d45093e35cbb15e2ce35c9785387f25e35ca793948422457a6a11629c9789723c2929887721226240c3b88725c57a3615e2d45542cd210da2bd09274cf0268cb2e25749a90d11e1047910d4e442c3988f2364b89b0cf1262a222d392ec5199a09313e9c9491494841944f92f12a9b86789f24225e5788712a2ec26c1944f94326633c8d89525e578bb224539ae1b626c5d8a712614e1765b453b6a22d39334c5) (br 102 (k 0 0 0x0) (br 68 (k 8 20 0x9710a19c5189193727247d0906b3ac5a4519753124349a8418d222a4a421c418d2758a893d26a1cc28d153d48495e1461dc4f8671d66b87d14e2420aa848919d60553d48493e35c8697607914636c9a87310e6399613f21c1ec4387d2bc6543e9031267585b8af10e26c948eb1962ce25c4d98e15e3ac658fa808438c726636c31cb78b723e61c6d8b18b72164a4b78871b66b94b08713633c978d70e629cbb485092d42d43489486911e33d010d71767a91b0a31ea2464f94b25e4a477a1214640c5d85d9ae32c4a475939405352b425caa90119e2ec6b92a13e1b45b92f06935cc5) (k 8 22 0x2dc21d572822528589e929454164819390d21462cc571372565b83493e27a28c524948a327aa68a68322064ad6927e4e48aa625788187313607727a8f9030de45c9f9660952723595e1fc4c49e8792b40e48a8691152461fc4d94f2565783c8592b49f06b2562545996e7584b8af27228c8587913a1fc348418530fe568758db0d626c518830d214651c1ac34a3e9c96e0672dc398b795e4f9ea2ae51c48cb78db2162544b9492364849d0b51668fa1211b20c5184a8a307f12a20c5191b505090672de4d8eb06d0fe2d44b89b0aa2149f2ec3d89308d8ae2365a88f04aa02578eb05709e26e5ec8d92a0ba164368a30fe499172065d88713e6b8538b521a2362cc8696e28c254870b721a23c9f11b05a2d44e95a1732522d42c94f4e424cbb16110e53c4793e2b50905b92a2b44f9ae6586389b1762dc2087b0c713e4382cb2a1a4978950176544554a56d0bb0c22d46935cc5))))))
(br 46
(br 96
(br 97 (k 6 13 0x12e12e8a8b51b2126578b302845a87b1244988f92f27e2bc988a33648492a22a24c5d8518bb122614499b281a360fa28caa8b51262ec7a97216a2bc519090f2284c7) (br 73 (k 8 15 0x3490912a2122443e8951ac3d481a6222e27c958af262424489b20d24541c8792123d45a8af1592424ac9f54c4cc1c9152ca14e3645189f2544ac4c4390fa1e4af15916a29c458692ca7585aa129487a8599e605a6d43c8599b28b82d4508cb1668b8578bb1b216a168e6a988b93f14e27e0e41e8892bc5a88b8791161b43e8692ca224909d64252915c3142927997f0ae5547592a0c62ec3789715e3142ecaf9290ec448399311b24a47592a958a69490f25a475a2e40d1b0bb2523cc3d8a70b68d72b27994d2aa45c910d71765084b8f252c2440e8330f22d4a30c51422d41e49f40c40c5d8970de20c3e8c52ccb9) (k 8 17 0x1312b245c6c831a121b21fc5d86322e2c8578c51ae3d4849421ea35c848a10ca09a599221e41641fc7b0a61dc0e4314a5916508988d92563d4599221b23c8488aca423144549511729a578ac9473122bcf52620c614485a1232a6e12a092154891763649883d8830ee1443c86915906927a254651464483493d12e224989426b8b69012626141c8538510725a8690ca1e4449653ac224c286514d27a12e52c39a7e3bda92ca1161fcb5425290808b50fe7584b8731428488a8510c62aa58c9e92b09a8b9ea638b98ef0d61ec2a8830ca1064b88ba061d61b4a48bb14ea587a9292aa5185e5532d650c4dc99a9245c42c8f94613f0c6614a49473d5550858b30f61fd2130a5a8d924429c2c87f0a73d45a8d91e42d43d89729253494879106314a59425c8419010b315e9b8c7065112256454c096d1469483995e0af4a49ba6231c1cc488a11332250927cdb)))
(br 108 (k 8 18 0x1e424c1c8621041f481939186544498b21e62be5fcab8791e64ad4b15e59c28c4487928e2964e50d4bc2eca590310314661ac625e2f24890335c19cbe94d2c225e4acb08f298a6a146224538358871b41ae30c35c61ace5188b92927214629c4556436b0a428328850fa10a1b44b88b244cd0ef17221a3343690e1dc434b08b930c1b41647992b30cb188b2cc4f8459291662bc4989f2b23e8710ef17225c9e8c71161ec6b92f06b1ae4f49f224c50930f30f321c5709231c0743992b1e629c4488712e27cd715115e4f41f4b330c95) (br 68 (k 8 19 0x28c438bb25e1ec4984987b2b651c819552162ec978aa1de124978872061de604819355946510a1ea0aa4f88504510e40c126278278f51ecaa82a9590fa4893e5799e2061fc3381d0c61948581e9462bc3d85510a23c378a191721651c51c75a6a0e2124289031941e4518492063d82990b17652c81a564f98e27224658c8186929e4f9090f50a622ca59092ec3d89314e35c24c5399650846c0e8cf15e13c3190e1ec818ef1ae3262ec438671e61942ec43867206958d714f15e21c7b27c27c554958851ae21c9795e4984392f0de1ec6b94262895) (br 92 (br 72 (k 7 16 0x29e2cc368af11f05e4f8c2a0610e29c7995519e4d45a986334334378c30cf2aa25c6188314223c8513e15e25c25c5997624cb50c322e4341a86f2662cc8589f14c2ccad92f19a7aaf226633cc684398d194a886790a10e1ec24c439352425448f8619511945188518c28c593bc2ec4d8670e61ec33cc32cc5f45d87f1363d4b38d70a628c4acc2955634a893e06a2cc8589f4344d) (br 62 (k 7 14 0x9a88726647c858b313e11e25c4f99e4a440c4bc930c62062ec4393f27c6698a16a28c6b8a58a327c418598630930f640c3990b17621c9f17c508cd14c51c8588f8b312e618a58c312621cc50a710e66a5610e1e4428eb0628934842496a16a25e17c5a8eb24c618620e624c511931664a44f94633465) (k 8 15 0x9b063534798a722e1de2cd1f18a1ae29c378ef17630c318c70b318e30c5d93623ccf0a317343430c5189e18c0f4678c31d62ec818f30c30c31142d4758af4840e50d4bcb319a498498a3079ab233c7a8c3146598948432360e4538af1de40c518da23618a46c9b15e28cc712918e0e429c239812122c8518778a34bc5d84989b14e348d7206908518a706926d0d084870ef0f618c4d8d70ef30c368368f529c858b306b89990b0de35c8313621ca598a29c9f0638de24231c830d227cbb0758bb4e41549a8e22cc848cd24ca10f50b21bc5a89325614e6180bccf07a40c498a727c42c6b8c30f529c29c4288f0af0e24b99e1ae18c930b316a19e6184f84b8fe63aa21284988518642c5988189333c12e26ccf31c26ccd1340fe1ec3493e0fe2ccb51de16a57c578eb10610a5b425c4f33c2b98e28c508578831d624c4b8a321a3bcd74a479))) (br 72 (k 8 17 0x848970b30fe25cc313624c4f83cca587d0fe4f8ef12a2c2598ac9392124c48186316627c4997636c1fc3d893109194cb4dc30e52c8186712a4f8871330f24243188b32c33c3f90315e6191e23e33c6187d0f60f633c13467916348679031863bc7908b1862550946c4d44a8590d21e4498a711520658449a364341cc849031de10a1644a8a715e868848c3236434932ec4f8498a316629c5d91b21a23ccb2845e49a88511e28c6d95321a0da1a49c8f50cf10e4597614e24c679211b61261cc9a82b9421263488f1361ec8b2d4cd) (k 8 19 0x1dc358931b61b65790d0f30d624ca39010932cccb07910a22e2bc4b1e635c419090af0da2547a91e4344e45a8eb2a625c45d1b21a4988b8b6aa64350130c4f8959011462cc5798e0a69a95a46913312e9c84a86910a4e426e1cd4f14f2b66690e35c21c3590d27caf0870ae0744a995272484b5053c8b2bc4a89b13e36cc70570e62664844593e26c3d84f96910e4e4908af35c49a526286b9752361ea1543b86725226c35c388f529a5cc989ab2524e4908ef1cc3d51b1a44a47a9872a23ac8691b16446c668b51de848a992123e4046388085919a4854d1e60ee1f4499511e612620c3e89511720626d632628d82c87d2428683488d8ee63a9212b22e154978af26a5450d04331d39077ada29ca098325e8498624218c4b9752123ac8194b12a32c578c527cbb))))))
(br 52
(br 154
(br 108 (k 6 12 0x55c8d94b18e27c9e9670c70be89317698a9612618d2f2e41dc25c5388f2b4b087917211e434b094f12e4885683685112e1e448a9e2e49333432ab188694e25c52c53972244c30b929631c9c87988b13624c2bcc353c9d) (br 92 (k 7 15 0x194958530530e62ec85a4240c4184d9530e620cb18bb13142cba91f21c58c4196e18e47c29c818930d621c9fa9614e46c81a426184f93312e40cbc8a116a30c5d89321621cd70930a257c8b88916e21c9991f4bc42c8f8bb1260e4cd) (k 8 19 0x17615e40c9c94723e1cc4d8478b729c2744d8832ec27240c9594725e47d8924224c40c638a689d0e22bc9092a5da9e6185791f12916e2bc6198e06b30c4992f2ed310db262658448950f62dc4f8af12630c4f45797525e4dc398930c32361fc4488b0e62797623cd709d09b21651c8f8832b447c4b93d2ae4fc4991b30c5387311635c2b43e86d12603914e909692544589f2ecf50bb08f19621a31c569151fc31cbb58c1865d88f21a31c85a9e3421e431c3c8e653c9e9ea14e24c7a8db21a9c99a13a26c438d721a1ae94898b622bc5e431c9889729e618cb1e44544e8d70fa1e412a7215e4e46d823c4e9953acad14235c894042025096714e22a4ac9791b29651c8f8a75245f4a98a9a2a47d3909321a2363cc8587b35c9886d9860ca4e46d95a6589f027c61a96a492f15a0cb27435a725d8568f503a0f43683512a2c653cc305396a22a22c498531865da9211e4353933491)))
(br 166
(br 102 (k 7 19 0xaf8290f25d40884934a18e30cba895022124b09712d429c438d71268487aa723425a47a90918417640cb52724cd7916d0d62066189317120630d692726282481514e5649c89b89327250819e4a98a1c854c4593719e29c951844792218a244c116e2e43cc63899a5610a5e49b8772c22444794e2e4d9) (br 74 (k 8 18 0x5395e3cca391f1260af0929491b2ec2ec868730421ec7996a2062ecb693d07b51c4a45d83a1048493a0ce48c418970e21cc4589f06118621c4f4bd95e8090b0bb1164e98e0a72dc458af10e27c499ae1765d46b8212e25b4988c32122925c42d44ea9e1d68b90d10442c618a6658a491f2464a49f91b0b496753c9e95e27a5d4b696935cc51012561ec4f8d719e15e2ec9d09598629c2ecaf31447d670818bb2746ba4216a1532362d4c35e4790579014343288f56427c6b8c3424910a717627446c638870f659ca493f122194778a789f27e31c9d1268490122446c3d8bb0bb29e61814c9310e21a27cd7186578c709718623c4ac5794e4246393a4c4d9) (br 144 (k 8 21 0x25247c5d8b90ee304678910c713a33c4a48f99518233c3c89130c2ec4d85d83c8872749f1de5ca9e26611627c224c107b2e44fd0d3029484495f29e15c208450ca584b897516313eca9532726043ca7a6b88593307d0f24f89d09712612647c618ef00a27c53942274bb2e21764b4a589f2450907d07d3044d9090e221235c6788717227247c99b924489156433c8691b23e2e45785243b8891224251f0971728593a18431c60a7a23e2e463836e959812964e51f0c71728593a4f4555542d48f84d88316e23c5788913a6390b26616e2750913e24485) (k 8 17 0x18123e4c4848912b25a8c51423d4304488d9112424508959eaae8658911b230c30cc543415e35c4d89f18aa489d202214389710f518a50a7a1764f44284989f2022445d88b10a30c4d84889f35cc51ea1590c3434912d453c3d8c313652c4fc578d956419c4b8492ea23c5789d2ce20cc707d16a52c008c509212e4e8d927cb915d2061968686b94b3147a9424384394b18e14c338a49424f4024308a127a6090909d1164884f89c86525252cb91162449e8a13d42527786316e3d44e8b521479))))
(br 190
(br 96 (k 7 16 0x26660c4ac758f52b24cd5f12b1422245691518a9485089d1122ec2086ba165543d4c4959454618b88b516e1b46187e0ca27461a2e2ba524ac89d22a94a421b2404948368c533625c319211ea1ac931292dd2f093112564618ad2622a64889d08f1372244ea2a5540da2dc8aa5254c8198a6d87a8912b242c5c92122a2b4cd) (br 108 (k 7 13 0x10313e2ce4a4978d71862524cc554711ae26c6192a578b087b15e538358a725e4249d12f2da58cac9712aa29ec284e89f4a498972136564339091ae11e31ca59852b22e22aaaa19430a5047797640c9889f18e4a95a15a2364cc6291527218a20961504cd) (br 92 (k 7 16 0x9c8850b22b45d8a49392740da4345d8618bb167314448a10cac28228a12d424cb38aaab28fa725d44c47a9752b22490e1ae2844f89d04fcc726e2ec77a5242c998538891265a89d2144dcbc93f09a2d44e895a3e27e85aaa094a564e8a111f14926e4cc9f99e4f9ea908948c506794f4cc43a0623e2ec4e9de978538499422b4cd) (br 80 (k 8 17 0x4c4578cd2125d46b98508915d0db16e2ec858c319ac297558c23e48a12908618892722444f95b4344a4638bb2822449c85929e1962da094411b430c2b8c713a5a85a85a88f22c638b4921504b099a8a8ad11508718e57c7732a10e53c5744e9754ad4124261418c438b890b614d092b2ea26e2dcc2a021864044896d0ee4ea922564843ad4b06b1764055d0c725e35c6d84f8d7176d785d8616d4116a58859a12f2404496548aa620909772b6c2a9258da914f292b6a524a8b086716e58c4188913a112184ad1ae29c2822b49d18e61890824c909431065b5292824a88b13e5d8b095b21647c8499a7a83d8b725e282524978871b61b6b19863525a48191b2c65849c8bb0b725e579ae266292a09630db18e43539334c5) (k 8 16 0x10d0b52b48085d8ad0ca32c5a93a31423c568b521a6693106192a27c30c3389313e1349d09f3144d8618652023144794e19e16a33c4e8f64cc3288f2bc46c2d5212ed490a71762bc8689b8c321a21a6689a0e627265ca799a0e63355318658442d0d3145bc4a9032924cc5d87314e808908c322e2ecbaa2a23c6145a9551de56ab214e26cb08390120c42c25245389b2725a8c335a19e27c5d81d0b2504f5274504ad42436c42895093272524650ae43435c3d8ef10e36c25cc7424584a088513327c27c6792f1b621d490da13621c578bb24432c949171b68093a16a52c9785a9de11e24c911b6404ad10d0bb10e27cd731489)))))
(br 34 (k 8 15 0x1d8732ec2bc9c8b51764e82544e94b10a25c2544b89f2ba3d5ad59c5b95a2d22dc9c8cb14e2ec33c9c8b71763acad1ae808c50b72563d44f823c909ae0ca7aa2a18a27d2d2aa16e484a78f518a5547d1290d64bc6d8b521225a484eb18a4e84989d1ea5b40e9552b42563ac498af1ea538cb1e4c119a14e50419c1d90d18e32a2484188718e5d87b14e13e13e6b8bb224c518210a2bc3394f1824249d06796731c608bb09320621c1ec0882d2c229c49b2a5049c99a569b20a615921623cc74a433cae96125e448439290f25e4b09b227227c17c6389f0ef18e27c4d8c359c248cd574b513a09f0ce30421c3593ab68cd314182448f32b665431c46d2919a3056d3d44e4988c511f12b5248d93121c2744b89ca064352f1672e252ca491b2864bcbc8638870821c4428ef47c85a4213a4bca593f2f226e57cac88325e8f84ea164c595554b9) (br 22 (br 202 (k 8 17 0x36c638639011223046dace23c5b8cd2421b43e86093a08b18e36d290bb1e64e87d1292b414e2ec569420c48911b22e5c4ae93f18e29c569822e4f50ae95a2b21ac569724045643689b22e22c6d93d3d43eaaa17262428428422c278b918e1e912bc8848b72d24b4999751091862dd61274564a78b912b2c22eca58b95752922a0ce35c569090f219a1ec638c32525c8ac9221885390b18e4a4508538892450d2d422c5090d25e2dc3648d8910a1182504ac87d236244592e22d4869ae2825d49e8d91226185099a2e4c5) (k 8 17 0x16e35c998af53cac84354f2b222c6b8bb18e2925c90e0fa4a4bb93d0c10fa2e5591422746b0c736c504658509222dc388d91822e4cd0c12624dc36c770da4ac5789b04898a31c3689b12e29c759121de40c6d8c70cf1b63056719a2dcad0948910f217cc31d64ea2a1425847787903110e33c3c89b564668ad1221762442445d8d75dc2e4311d6da8a998112246c63a2a24236cbb832a725c4399590db12630cc12d22b58504591f45c848c117240cbc8c71672123044595d19a5e4818b918e188b791f10e3cc33c5c95d6d447c9993a90aea30a2de30c948b916e19eb49594852d0ef0ce31c3c8a114714e30c91434b50391792ea4e9290ad424083484b708327a4394213a19c5698218621c448cf12927a274538b545c7702788f0d62a64998221c6687907d2521544e8cd14e2d4438c72848b0ad16a4cc6691536cf5)) (k 8 22 0x12b2065d47a9992ba4544dc858954848f8638bb09a455310c71861fc1a8bb09a1b41e89d0aa3147a96d0874540ce10e42c1a84d07a5a85557421d1512431c758971ea2d23cc868cb52c35d5d0c316a5a4b8a9e1ae2bc274c32ed214a410e638db06d07a2b45a8554a45e4b089a0424f45693a8489b90118a6643d4154b08c325a1861449516a4ea12488958af09226c818618af12226c8718e27c868b886d2e64acb08c721a23c8a87d122668b796321226c1b4848af11e5393a0c713a438418951364246bace10e584cd2b4d90bb0aa4f48a87989d1769489e92913d2525b9551044a4208f54bc6288a89113a404aa8c515e2b4db0a726e2dc6291b334c112f035a424e8ac8d92aa428352ea133274b50cf1e62ec998a12527a8b698a334b9))))))
(br 154
(br 108 (k 7 17 0x35c6385d92f27a33d310cf06a23c4189108a1bc4992f10e09e20c4bc551b42b44187b0e62246389b1852ce24ca31944bc819ae0e21e4368494c4b913129e2bc4590314624c40c418a312610e4bc5792b20624c792e44c48d87321a28c5c9226689685f326206ba96706f09e21c51a5e25e33c9e8c72bc9d) (k 8 16 0x13c9c8b70fa16e32ceb08b19e0824a9ae1293021f4eb2742545a86f2524e47595a2c22ec6584d9120e4104448cb1e49c88d88f1761261667a87f272658db2743d4658eb26223c6d87585711e36c891264e4ad2442ec2ec819391222f22ec81b2a6b85b89f14b42ca391f2422542544f9761ec4985d93711e46c458910e66b9ea25652c978db0b227e52c5d8d7196455294c4a109b1462bc568c709515a3c8b733440c1d88929659c28e20c5689f40c578f217627cf50d64c440c5c43f86d2ca42c4eb261d6a88a110b2dc4ac4388315ab385d94663833d6725e6b8958910cf2c64ac4d90e1ec28c6d16e2164ac5b8bb146284c7334b9))
(br 178
(br 96 (k 7 12 0xad05f1062ec5993a11e518cd1011764542c9420ef11e2cc4585d88b18e2cca32742cca119a1e4b707922e3142d4578ad0da818579030b920622c7a88f0da3c966498568398a152c6b85a87322a4f4568d715e5187a83f88a2b4368d91e49f) (br 108 (k 7 12 0xcf1262ec46c6788f0ca6b84d89fa064bc1eccf25645c184c291b24ccd13e049903166518cd0921b47d0ef2ba4497210e2b40da21d9d2f25c851ac64244244f89b15a4293a07b24c4348918615e31c4f8b30e21ac9d10a334c5) (k 8 18 0x15e33c3d8a3126274ae89f0b70ad136618930ad2123d4618930fa678c517625669c9f83e89d206a784e8b33d42ec61a1213618ca484989b292328c50631765684985f1f5590c70fe26c3985693a40d6721c5647585a91b18a35c5d8b73bc868478b710e26cb34bc26c26c8712b22e3184396609e2743592b0fe26c9f15113e498568630f623c21c9d0618c70e64e96616a1ec61c3f87b31c2b44490e2749f3d47904995a1f47990318e42c448d707d1761c46b9030f62cc4f96a5185b8cf2723145187d29a24ccd2e44240e8c718a5b45c88aaba3d44286193d1ae2cc658c51722c86191712621c5788b13e4f459c9e8b92ba6547a96a1ea0fab3a2a3146b0b50850d621c3f9de3d424c439669783687f18e224458638eb4545c8b30b32d4a30871164dc499092362e4cd0cd0e221444861434a10b71ae22c21c6b8cf2bc518c4939252214ad16d0b26544488528501)))
(br 166
(br 108 (k 5 9 0x7792b18221c53cb88871824245793a1722444e84355913a358cd3142cc4e8a319a11485) (br 92 (k 6 13 0x13a2246298e1d65b8c312605307a23c388a131c2444e98a35c870870f61cc608d71de2cc47cc30af24c2ccf51e424c4f8b314917624485aaa518cd) (br 68 (k 6 15 0x42ca38c727218e26c4997624436ca886d9952ea848c73222bc9c80921a17631c851ea5082bc5b8851760b715e36d55254a4a124e84e8db1422dcc5) (br 96 (k 8 18 0x184aa8af18635c5d89119a27a6549d11b11e1543089d1792d4504f52842bce28a127a194758c32f24044e95517938a684aa89226e47cba88f0921843295d16a244aa89d4241943e8913d5491510ef2125253710118a6389b8931864886298d19a3d46184d2123eab21420a46183d0424040f4808148fa5e5950952ba4f4bc86113a524b51590f61763e8db2961cc4986513a62a5213e0c311ea7963122ae90b0fe25232a61a96202818611951631fc6b90b2d430c599ea33479) (k 8 16 0xc31760e42ec9c8931845242cd1f2122924e4aa99632a5d4249764e86646d967092565493144e4cd0c50bb18a30c5b84621a4847d10b18a404290b23321646195108515e5446b87d61411b15eb19861cc4389b1ae62ada3324f48686131a0e42ca6217652cc69ea11e27c8d85d98e1952da948859953324a55d1244f42ed9516a3d41489371430c910cc9950126143d49e8297144892a1341d0bb04927a4a85d81938a244b096a27a48ca094f5d4c6a421d623c638af0bb3342ec6190a134488b22750911f13a4f4848932020aa4a43e861122c28988610724a4b50498c315e31c4e92a62a922a64dc478c710e4345a93101d3d48089d4e4a1)))))
(br 34 (k 8 19 0x30cb98d715d2daa48eb19a1942bc4f8f5124454564ae96d5246544919a184bc8f51e418c598bb0f62da3aca891b11e4987593e949090f50478c32bc3cc4f8aa3ac7a8f2424b50da29256c8097918a454d6995274568a78d716e32c4984e4a5b8ac084a95d16e43449816a52ca8ca93a2724a4ad0cf16e18e26cbb0c70bb484a48db0cf0aa2d421c4189f0b2214956549d4246291210d33a4ac44991262ae8498b395157433c4990d22466b0a1944ac2ed3929221625245c8595a3045d89319a1956d3d43e89d12f38a2963e87121a334c515d09d304519090cf0fa5e45d95329656497a724c425e53c9d2964acae8ad0e24c595554b912b0a89721b4ad0c22746098521a13a428cd35a1941f4598c309f18e2cc6086b2746698a454d9) (br 22 (br 202 (k 8 17 0x1e4ac8af047937244638712b42b49493a2242bc434d919a12426c669725842e47d27a4a43885d8710921641ac439612e4669421b22845c912122364104b097236c40c4396324236cc3274c50912b22b25c90d15911235c5b8c317262aaa08b18e42423c0c849274448948fa5095915a3343c8639590f26088d85da522525988922e5c9ea25626c988b0915202488a11b908b1b69490b224aa84495922a4046185c8c34a45b8c108f2b2179252618cd18e5c90916eb88621762741365646baf210436c4389d1361dc318932246686792d16614c57877424912521ea4249591f2ba5c40c9423052109318633c808c51011122ec62922122224a1434b5) (br 122 (k 6 16 0x16a27e2749e830c2ed3d28e4e9852ba334568b200a16443a126240a4a18ad28e5841762dc388b258422d394f529059224a11090721843e87915a284c1179252564599752ba224b9) (k 8 16 0x9f91b2564849792914727e5dc2bb6e4e46d83129597123633d0d2121d645c9588b1821d6448bc8b723e3055912f23e31c959032e451c8591f425490892062ecbc860ab2604544b8a1290aea1724e46d9751755c4848de981252545211825652d14f256404b88448622664bc95a92484334508790c70ca244448bb0625c85c8313adb55743029092f2060911665790330c40c508af16e25a584a490e5c8db0911123bc6c8b91b61422bc599211b661ac615e164948d927a2842bc2eca1206b68b935c1643685c96606b24221caf0e64349107d0db2249b56431c2c8d9334c515d26216aa485a8cd0ca15aa78b7ada9c95909116e1844e8653043883c96718e3046185519a1b4629b21263645d88b093242758db12935c564b722515))) (k 8 16 0x6d0ad1644f84913a2364a43d89f18e1064e8770aa2d50907f1ae314a795d0851865d8388b518a214208950c316a7aaa230436c438b510b10e5b4bc96122a9889e9792c27a8920bb12a618ad0a7aa2454569ea4c4590b50c116e8f89e9291ac2682685510a5d89d424a10c50c3176584304b88952c2aa92d0570da1644d424910bb19e544aa8cd18a3043e8188cd3323149110910a3149d21a6c82dd2f13125226c508c54347a85087d16452c248b72a23d4989292ea3685a88709a36494946334b9)))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 76 closedC1_1 (br 64 closedC1_2 (br 70 closedC1_3 closedC1_4)))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 148), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 109)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 103))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 121), rootC2.2) :=
(br 76
(br 107
(br 134 (k 7 12 0x26a30c9d11625c5a88b9332bc9f8a489325a1a4a59591332825949690115e25a4d45792a5b8b52a41bcb58978d25b459c3f8a732a4bc1a56d3149889896f296104448c5254524b68af2d4c11491250ba3044e44e98a4989a9252bcb9) (br 133 (k 7 16 0x10219d272e622cc524a3d43d4b29252dc5a8968f5137292364408a127c498c989508b59ca58514c11722d496a5e12a5b497a9e0ea2044a94516a1dc4e8f54f5270b92b24949e83b8d9514564349371b2969a68b8970b724e25c5a84f96329e2044192d0ce24c9990110e548d909726649c699729a8979333064f52b) (k 8 17 0xc184f11e3bc548b91ea2ca4d42f8b90ef6ac9f1261361cca088f2961e26186c94b0ee4f47a8a12824589325e2b45ca7e28a314104c12c60d24054916328e4dc4a9411e296893034875304a106f09e4b44e9471265bc1a45089d27cb70931b25688096a1822045093f09e5c9a628a254548a116a0ba2d45484b10226c26c6709b0f22548b314478c98732c650c5a877142618ad0b515209a594a28690692d454a922847a96e0d65ca4e2f216f27e9793d0ef1d5651595140a4b514f13614c4587b306625631a614124c7a89d2dc5c95e2ce15e5b4989e24f4284328754040d2d48bc9015b49e8bc96313a114750d908b0ee2bc4551428aa481f4b6ade144af17d31e104b19313645092a608438a10fe2d62923048092d2a4a306515228e9689ea922b6544be92d3bc5092b29c7648096e628254548d23d4b50d909e1e47a86c8ee0f52dc568b50c114e95935254c30408a72844bcaf2e51b)))
(br 105 (k 8 19 0x4d42569c8812a64b4b7a024f91b0ad2562568f81d4814bc17856967056afa4d54516d3023642d1422023c4568c10c12021dc568f1564390d24f85092e8b8968f110a2842844a92d27c13e1dc95a7246c968c147c4796e2763025148a93f30456a1e23e4eca094514627c288610e27284a85b1421462844aa2a274ef13b18a304314568b51428b88f18327a2849d96522e2ca6192f24a46c569de4d89c91f2a24948d8a327e4f4879310a71e223c3c49f9352b472ab25ac27c9589d0a2a7a524ac8ac9e28b8e521e5b89993f2da5a8ef2bc2140f8b712e1bc8f851c438b28c326ec19462729794b16518a5c43148a982ac89789d23e9893b3bc4544b90b21e59c5b92b13627e1ac77a9647c2dc8f93b1365188f22c21c9d89d92e2bc674a588730a13616d7120416cac8870a31455bd0f296a89ca5c89593729621c978711421ca42cd913e454f5) (br 98 (k 7 15 0x9e1e4518a92021de29c9388311f4bc4588110e214b913627a46c878a325a28422c5991521e9d89d89f4044ec8f90e1263bc27c7791528c9391f14b12647d5110a21c24c4288723e408a12e43f96e0e247ca48691422145a8328b5204614b89171664ac1cc5191550445ca10b30e22845193e6c84e95325629c5190d404c3) (br 108 (k 8 20 0x970ce2757d0ca4f456cb196723e1dd4712d27a3d420ab20ee21e1fc9513e9a856ca19472965ecc888224e4f47aa820a4d49492a27288b8974ac1ea8b8a733614b24e8b90e13c56cc196f08229d150430be23c2d96314e13c6717112a39429c4a89612a4084c4b992e6044ea6a878b388789d4d4be96b10a16d1b2cc1f48784ed1534a54c978f523e988b89e25447284a8960da3947891731227c5088b89f1420ee6243689f1421384b1e445c9d89c90f2848a92713d14e9892a9a95e15e09c978e510e42c4b8c19152564bc9f28c4c416c8b88b2ce4a8988ac8f627ca30989651ca25c5b4f45949793d0da22e4a8e514612349c9889e09203a8b92e26227c5644f92a46c4fc7792b28d1502f0f21028d9370ee27c878932164d96608a1d454d310da0f24c44a86b0af0f225d6b12c5f42fa4f87d254878b582d1468a87520428c9585181b25c4e94f51cc3304548ad) (br 97 (br 92 (k 6 15 0x5b1822dc428939462c646c4ac214f539447c518a1304a71272ca2ca59c870e50821eca392714e4fc9590d1de214a325e3d49d) (k 8 18 0x418b51461f4ac92f0950b312a4bd3d2862844b91f15e15e1029e8a289526c72a1e32a0f24f5450ea5945185b94725e72a361363949586530a5950d29c684b583c8d213e1a4a113129e4353b0a3102c1845c4f8d228c1fc5395e16e29cc29712a69dab28a82d89504bad62544b0e512d27a8b8298830fe1ac4aa4e25c5192b21a5b81d4b72621464b83a89a40a1613b3bc4093d27e4ac8f91713e16a16c831664e84e4b5999564a39490a7166b196f2a64ac16a16a4b51f4d495a160452cc3a96516a54d1b16528a4d45b87523616e508228972962cc3a8209450e48f83c96527a5b8a2a8e6089d11f10b25e1694b2d51721a8085785787f14e878608b513a1a43f88509d2bd3f25612e2741f54b28a4bcac8a796d4b421c9a84e97d25e4ac5b93e57a2e2a24c460898a7a21cac96628cf1)) (k 8 19 0xa71263bcac96d1464ac9196721a4cc8a8ac86128a988f108b1124b443c2784596742ce514228d270ef21a4ac5089312b23643c7790d22a256454931425197223e46ca790f24e27e3bcd688121a6145a8e522a5245094626cb30e62925f43d88baca43445c8d88f92322ea288a21a28c3d91f39443c9d90d25645d1512a0da2545a93108b92a8a89792e3947504dab253c5bc7887b22e9e9261120bc49ca311726c4f4728572824996e22a4c48f91714e2d2504b687d14e4ed6708a89523e9387711b0ca47c3b8ea1fc1dc3f8670f65383a933262564b728c1fc5390d2764b48f8f21ca4fc8785186512a9393b0750b63f8728a3236254a707b2cd3d3bcaf))))))
(br 97
(br 58
(br 120 (k 7 14 0x3596359cbb86f12e2bc938d70b510f52d1509b33e25c5644ba2a4fc26c6553d2b228d0f1ae9a89f92f4ac5245b9650d925a1a45347d52c3144b8b51b2305590258d91023045aab297a2e26a26a27d1727e4bc4ec348af25a1f49d2b213d2048b96a2b521) (br 108 (k 7 12 0x13a314ac8c10ac9662ec4acbe8551ea29258462ab24d49f45c8d83c89512f284214c509f3044d44d976176aca1e25e12a5ac95a3628c8a84e8a30d225498a6a12c1dc1dc8f8de12c62ab25789a89aa2a5649792521645cd7) (br 96 (k 8 15 0x810d63421665a8ef095454b2ada1ca22a594410b51cc9085518b22a154518950da40ab22363bc4ac77a2a3953108112e2d44e835c57a7e1dc47c8087d45c1f43b99725653c46caea627286593b189342104bc97d196a5a2a4a82d8670ee2ec1dc0c8cb0fa4a89d1ac2f250c729a92924a8972562764ad1513a2b521124394408808259a91216744115b28653cb08812768a83793f22e27c2d94f102729650e52422cc568810aa28cb55644f4a190115d0ef56440a2a23e72a623c89591728e1dc5acb993b484ac85b90f1de1dc2592f22eb284b96a0fa1ac389470ee32c578bb39469) (k 8 14 0x19f15e34a4f45799f49c5349e89f2924e51f1de19529642d272c62368f89f9eab58158b70ae2bca48610962cc1b48a88224e4ec8b84e8b32d45511522e2dc8f9eabe89e89eb2a27e3e93b1de22e47c3ea4e22e35ca593913e7aa6a16a25c6989f13a1ae1bc598f213a358a309d08f06a2dc9389d6541a44e8fa4a85192b13e46c86a622361dc968d30b194f34c568be94d2424b48f93a9a88f8ad22e2cc28c4b8fa0e635c5688f14624e5a44b97d0595b4a48aa25653c7d2846596a24e4bc8d8b70f21fc5989b14e254c520501))))
(br 70
(br 92 (k 7 14 0xda27c5449a871072214508f552c49c8da424bc4bc908539213bc47c7a84785f0de4289721a2164346b29e1cc8134c49c8788f8a12424e98211e2745689f21a22e13d2f10e1634549793523e908f52ec4bc5088312e0724ac3c8a4a5e1bc7a93e21cd9) (br 108 (k 6 12 0x5ac3795e4547714e35c22a4f8f508f29c428d62ba1bc054378e61843394710a4385791f24e5182c9311e221c4bcaf14228c8593a1ca43c4544093e45cc1) (k 8 19 0x4e95e3bc1a8a317629213a938ef45458c938770d61cc45c2bc3993d10223d272ec951170a63bc454ca8aa4289e8731432c6504a994b45c9793f3d424e9886913b25e47c51a8a0bb104418cb2b4a484e8698d628c1a83b86d14e1cc0d21c49093d2824bc7714e578a3254a14041cc4090b2621e4b284a8cb52c9788f9150b706927d6315a9086b8ad28e204a30279212ca4acb721a1cc6b85690d0e60e6204a39463f8ef1ac4bc5b92722a2041ac9f23625c45c908e50fa348a307712e4c43ea3e2b427c49c3186b1461cc952845049391f2d64f44b87d0e21fc398b991f12a9092f2bcbb0b70af1fc9e8790d6176604a4b0a22e2dc47c978ad14635c610392ec47c6b51425e3292722eb2a0223e20c658a108213e20515274c10af21e1b43386b0e618443c9797628c2dc879810de35c9d8cb0a31021543c93e22e1e4879664e82bd171764845995a2d64f4d08b722e22e598a3304f1)))
(br 52
(br 74 (k 7 14 0xda5b8e292b1ae3bcb5a9a3d456ca18d727a4fc9d8ef19f27e47d2709f27e7aa6a18a16e25a8d89093549c9d08f98a1dc5688f14e194bb08f97629c9711728e35ca594114e1ec2b69a89f29a5bc9794f2962984f96f28e5346b92f2369e89793b2624d48ba5650a0223e43cb89310712ce4bc8b9412bc4ac5d89f2e2564d087115e28e53541314d9) (br 151 (k 7 14 0x4c48d921202434778568c113a0d42849e98a2d47a87294516d30a574410c11de9e85aa423d415654214788d9202394c59310b91825ec6ca8a3d54d0d314921e5d84d12110a4c4a70713144b49f93d2923bc3bc3e9b15942b4e509b2d4c114518223c9893f1362bc429b218a2bc18a2c99d0e26a5172421dcf1081405590e513a3d4508f11b24049591b23e3bd47) (br 144 (k 7 12 0x938ef13947ca688a8851ea5244d8d626a47c7a89f236214a712723e5d83c86b06a2ec27649d354544fc2ec9f1ae2bcb506ba7e7a942102714d68ad07f09716e20c8115e5a83f94b17626c57897394c113f22a27e508858bb2362bc8b96a788938b18ac96320493a3e35d01) (br 67 (k 7 16 0xef0628ce2b43c93e34c43c970ef17649c8d94e2742743e89728425c4e83289715a5845389f4ec5d85d89f0722dc6043094225d490b72c2b28f552c2ec5a49f93927c3949715a1e41e47794eac89691f15a09f296629428084d8bb14e2745652d0ee5944fc1c45787914e285350c50f2ac93e7884f8c515e23e46cb58af1ca1bca38b9274d9) (k 8 17 0x10114213a2b45084510614e9a83352c3646088518a2d456ab223c34c478971e215e508c51b23b83188f15a3045a8a107a8c10ca1cc4b9721f4568af10a16e5aab222e4ac2e45a8f11429a85c8a12564d4b70a2a593e16e3145a8ad27a23e2dc4b8d9296609ca13a5648f84d8b715e20c3e8ad22a394509827789f88f08f4343b83d87f106214479de102364609ca2d6114a085a8b92e64ac3f87715a40450a6a0fa2b45a87f1425b83e90f13a5d93e0c10fe2b4808f11b24f8608c5262728ef0b518a1dc4187d15a15a9a8510f11b247a96ac85d8c511e364538ad1424fc7789f8c10ad39495a1645c45d014f46b)))))
(br 128 (k 7 12 0xa292d09716e8f8908b32964c42288ba8a2688b93529e47ccb15908e29c518938a327c29c5ba76082968cb2b44c43c89e8791544bc2b88311f25e9894912f13e07a124391f4952da5089585386723627c4e97325a5d87907121a21c539a6628b389d2425245186993e25c52cb18d34ec47c9092f4b42ec2dca31212da1e45514f2563e94228e45ca791f32cb5) (br 120 (k 7 13 0x2846c8509ae1b2454508d71464fc5a9594d44fd2b11518a2d429c4e8a592f1ac3c94229e4bcac8a79492b29aa5a28a58cac86513a2ecd945c5343689b22a284428d915a3144e85a8a112e23c5b8a715a4396615a274cf93d0b533e8b9350658a135d3f1954bd21) (br 96 (k 8 18 0x8791f0bb1366c8ef16e17c26c2ec710aa4f44f4aca622b88311f17629c3c8cb1b26c449cae94b0cb146909472e2228658771b2be85d90b27e47cb888794b1664acd693d604d88320d629c6584d8d71766c8a31f44ec2ecb68ef1dc6592b0a4e0b0a19643c779310710a60922a9311462b88f90613b2f60a46582d93f2ce3bafaa48ce8ad12a0b4988b91b2524791812f6216b991f0ee2e66059d1851361dcad9435f42b43c98521eca94d5641553d51428a5c9310ad16e29cb09594b443c2688791f21653a7609b0da2299529a2163592f097254519b213e2541787715a20ccb3945aca39510774ec2ec3c86b17258425ca296117227d4b1466ca2a1ae27435c7f1612920cc3c86b32cb5) (br 108 (k 8 20 0xce43c9e8971a60ee3d436a6a4ac1e43689514e0952143687925c8d96614e59c9e88f12e1ac9791524a4d4bb1172c249c878b30ca4ac21c398b328443c2784392f23e1f4470e64b83596714e4bc9b0e50aa19c21c8f9612564b8938971e44bc5d94f2563e93e5c89794b27624e8d8238871968b8b32560fe21c3382f0a20cc2783b0d65849e89e96139445c338cb29c214368672cc19cb927cc509f19647c4aca39350465ec8ba360fa5b472a1e0fa32c3f94f0831428586f17143c8d8a291f25e43c938f25993a13e25c8a94618a25428453a360ce46c508731a60e65ca2e42cd7) (k 8 15 0x1ae5ac9a9270de47c5ec869de10a45c938ef2dc34c7788f13e358ca83b8a30b24f4950f22568a93506f1de214ca9150c89de9a8822365840e4979463e88b92f13e7a94e2a645c9389711e3bc9797622e1462844296e2c24f8d710f12e49c4548691706528d491170d34ac118650625cc4fa3e25e47c8d88a87d584929425383392712e21c8b9210ef22e4851f0b5146104a791f284bb09b29a2cc5b85b23e10e1c43d8830a626c358bb2845a85d93e628b795925e52ca386712e2368b89f0d62d48a9ea5c87f))))))))
(br 91
(br 58
(k 8 16 0x4489f13a2d4418931464dc2bc9b91734c12a28ca116f21a4e85a8458872bcb193332c28c4f89d0c24844a84a92113e5088904a9422d4af34c28c4a88131501049d4b1368b86991723e9082543c89b24a24ea5a2e23e4f52112d18a454929210af27a26c628b5574a088bacad48d224214920245cd72055908d8af27a6b9591162ed313c42042a86911a2842d42a8a11744a87d16528e46c9e93721645d2b0a31162044a8508892564ed1548428cca834aca262564b69654549b93b11b2de8b9de16a574b69312821a44684045d96d23e4f8ef484728771310824a8209650f21a4a083d12e12a5048b09e0e5254909762484591f2362ec2ecef1ca2b8f12bcc1)
(br 70 (br 92 (k 6 14 0x8693724e3bc49ca48ef23623c3389335c428d30930891de2cc4f84089f1121ac553044e83688b34c428f23d445c19cd71124387a93722e2ba45cc11de21521) (br 122 (k 5 11 0x27a4dc1dca984e8a70d64596712614e4ac9b96726a27ca315e24a594a2845d214548599647ca9) (k 8 18 0x4f1e247c9383e8390ae47c534a4897104328a488328a4493b11f24e51ace1de5048f90f04149c9d96334a4c44044182f11258d452ca9e8de94d2824f47288a91f4ec498ef4844844e90123e60c8693d080a428b90f32c4f4728284a2a7a54c4ea2e484879a614222e284af09528a43cd31524385086595222c5786990e11721a2754f0810d620c9f1de26256cbb961216594509ab4cc0843393515a42c8ba4e11e5bd1b08b1de1ac3493b13a15227493093284c10a7a6a28a24d1723678a961125849a85496532259c9d8af4ac7783e85b0be1fc57a3640424c13c7789d2bd0d28c24c8593111b15ea296508b1465943289d28a808ad24a3c53d35c524448610d64ec858999270b651844893946405832621a4508931012761ac4984ad81614d285bcb1a1e59ca390b24649c8b92b514b2a7a12a3948093727a2845749e96126e3bd3b4844f48b86920242c4e893087146509ae2b49b))) (br 64 (br 122 (k 5 12 0xa990e42c358a789f20c498a32a442ccb1a647c21ca591b242454b9) (br 92 (k 7 14 0x438a32421bc56490a3e15a4d45198343c3948b90f23e4846916f26e4548694721e2b95301f0b649ca488912646c5086708b29e284d306509e3bca335c16c4984994d1e45643485b2fa5346506914e22e4991f39416cca97d454c10a723e27c1a42785f24e1e48f89b304c5) (k 8 20 0xa791f1e209d2fe13c9da421dc8b8b342cbb9410bb166628e51522763bc4ac6594f11e2243e8538892d54905b1964188a8cb3c427c7783f8d694127c54a9224c53c7d30427ca78f1182564659211de202196a79471fd3304990d22a515490a72ce2749593d4ec274a2a022de27cdf9532825b4ac94522a32c9993b3c44349a878a2e4552134c14e2b44e93d0ce59c5089f12a859171060fa2245388f1524044d49e827c4e8b65052122a9d84f94515a314788b532c8b49c304a09350ae2d45dc5494128e49d3b1772842d450a02202624df84990115252492a82869461a654c4a88f0ee16a4d48a85a9532826048314650a366b82cc729610e51265b453ab287915069112134a28b312122a2253b15913d052728b314696a4e32a3949e94530626e49a622b21dc9686b12a0b69d84f90f26646c5d9e2628ad14240424e3c48687d115242515492024589d8ef1425189335c9b))) (br 96 (k 7 14 0x628629de5943148b9ca0d625c6b8af0af1068a8931ca5486289322e5848a8d715e5a827c8b05113e498d312e2ca4344492b09617c434ef1ac594628a116a14e1949f1262364543bc9f0fe20c938d3126359aea58358a71ae574a587f10624c5780486b0ef514b282b8da2d48912b2ba2d4359422753d1590f22a44e88b8ef2965b45d246504ca84d85785721a21a5089d27cb511f11f24c3f8bb39521) (k 8 19 0x698af0af176176a4a4e47c9b90d1de2a65349e88712d23e504b492a12a4f54509521421cad0d713e274868698af1764a8c52850108916a53ca990b21e26c34cac8d716a26c9f1350af13553cb69ae49ca2820ca292705e5788b23e4382554f08b13a9394552caca2e12a6543c91509d1264dca115b27a4dcb511f26e658bb0579ae5648a9a6909e22660c24047d0652022745394712a4e42b24848b92714cb2afe3d48f12d10e27480a9e1ea2d429cf10562ba4c4b399f29e9993e2662ca4e9153bc4c4909012bc59452d8f13e46cb78ef0ef19ca788a94924a2d45246b1ea2a63d4ada423f8909272025790624222c4389515e49849c24c5327ca79010de10d26ea589ba423f8b78ce15310a4ec8fa4222e2748690f254af04e9634849890b3d4cb2a422e2bc9ba421448693114243c4843e84d23619c454a78932ca49c8d93a11e484b79a635a5dc9a931142579ae314b9)))))
(br 73
(br 107 (br 101 (k 6 13 0x29e4fc4a98128a45c508a714512a29d5927a12a9084a8a58952a44349994928e5398a11628e5bc6b10e4848593713f45cad) (br 98 (k 6 15 0x45c6987f24a3bc8690110114e4a8870951a629d4b0868b934c1cc495172bd2f08927242d3d1150ef0f261c950a113e5c829cb93044e87f10b27e21ca592f2a48103e88b2b27889e93322e8592521a3a8a3) (k 8 17 0x3e89f2422244690d1021b222e4088b15e1e8f11522164cc568a311a2a58503c96b1062549f0fa39e53c3e8ae97d4ad3f28e0fa255170d322e25ca38a5840a8e2a4a360c2544ccbba7e27e56ca18af2961e51728eac85ccc4ada4cccd97d32a2924ad512b6564a08ae95b0a4a7eaca2e90a2a29e45c5086553f22e4689583130642c9790122e3aaca29245c5790127e4f49790b14927e2664f4ac94b1168583c8d945c815144544387122e3044548b8c10f225c2e85f10e23c69a9629256c8592b2664ec564a493b2b69f93526e908508d32623047792121a9784f8a31de34c5252112113e9d89094929e52c779470821e53305d1a64950d25e29e25c978d32564850b05f14229e34c9f9168b90222a42c8b89292b21a454298f22964cc9f8d31de4352f234b9))) (br 101 (k 4 7 0x13a4f44a8bb0bb2a4448a7) (br 122 (k 4 7 0xbb12a29c5793d0790ce9789089f15e364d3) (br 87 (k 7 16 0x3643c52f13d13a584a093b14e1e4449de2de5acad94127a282a79011311e24944590e25cbb10f28a2469891f2ca1e44c52f2e4908b50a9242394c10d318a404608f109d4c4750ad17636469859a7a1a6908a188093953c504808d31de2cc3c89d4f490a2e29c8d) (k 8 21 0x28a524438a10792364849d84492b18a242bda168f8729452624ec9a8a31165845690d43c46c47ca288b0f22851727e4b94f0ad22a5143888710a2844ec518a115a979de1ec42c878671de1e44291e28e4dc8f8b521e2b425c388ad24a43c4953114f28425cc14bc4bc9f88711e3bc56877a769084b88516a394928a127e53d4b1a45444296524a2843bd212964683388f15a53ca8856a62304284728b50652a24f87790d22e4c42992e2e86089f48451834d0f18a5948f90e5d88788f1de1ec5383c88f14e1ed4b13e22e49487a5e08b2b2538bb13e6288f94f21e564299824844bc8f94f26e4848d2cc434728538439ca4d44697211e5989b88726a2549e9761664849f8a28e529c47a2e10e4f453821a979212e4d33bc9b)))))
(br 64
(br 122 (k 5 18 0x4b93f21632c428730fe22c909151ca4cc518ad1522d46b8d3) (br 92 (k 7 16 0x9786286b09e63cac85f296454909820ae5cc43c92a5e21e45c873645185445191258c438608c553c90a3e25e26ca79212841e443853a961824543685716a10e628b61124ec5f44387b3154914222a45cb992b0da1e413c3886d21cd90a114e1524ac8a92f22e0f2939b22b47310b2660e4b08349124b86c8ef24e5248685d28cd708706712e3c8959461b24ec3642db52454c116a10e134a585b314b3) (k 8 16 0xee1145a851117404b48729611526c9352420a219c5d90116a598ad14218a1fc808a71ca2744d4908d912a5d87295a658a30771de12a969150e518a6c88712d10e22c72952404508328954849886c8a11e24049091734c3c42ec1e4d90426090115a2849893b2cc9b14512a36453c9385396d1120d44687752452c8b90b514659521d42da4c49092b29249d3b12b0aa0b4d9089434a308b25e4ec4a89d13d24e20c3989b364434cb1150d2508ca90d282064a287d24a1964ec9288a5f41a43e86c8a127659d3f21c979526284d46991710e6586d2b4314358b78c5404788a914f0fe14c4186091727a484f114b2da5482745398218a698974ec690a720225e2549e98a1f4a12d4d7)))
(br 70 (br 145 (k 7 17 0xf11522549d88a8f11524044548b8a121d2728a4c47a8998671161fc4e93730629c8f8a907f0fa3c435915152394bb1466c89b1de23e4ec8a8d91461a4989451650ca2caa29014f44549d90d2022ed2114506f2ca394869212ec988a12761ac6c936608b9) (k 8 18 0x1460518fe2ecaf3043d4d313d14221e3c98f2423d49886b32c2fa22cb18d345c8682a8a1454659ae08335c5986b8d61e47a89da425c80fa939633021a49893d1364847a976404394658ef1ae5485d94923e2565cd3d0f2484988a30a325e146c083b8ef19628d45262be89e8952624bc394454868d2448d90fec788a8af1521ac868a30d922e42c43451850a2a42c5512f4c57d1312ce1a44549d9672ca4bd0d216c79ae2620d24f48792122a306454878418195f435d8f224af1a62849b304254328710fe47c988a10a28a23bc388a12624d9010fa21c7a8a72cc2ec9d90b0872e66c83493b15e43d6b23e216144388a12d647c86aca63c928f52425c8ba0fe15c6c8490ba2544e8a903c892144509010f51ae1246f152194ad04e8a92665789b12e49cbb0d713a176a586f0f2484b907f1762b44e8792cd35)) (br 58 (k 8 18 0x21e59c4545721a1de4d44d8989e252cbb24229c74c6594b2024848696610e43c5d90b14629c1dc958590d250426c853648084f44386b154349426288b8871ae1a66c9212024e8418af13a1642b87914252c274951231ae78815c3c87f27a579314041fc4a90f10a25c3c9672964044e8f52ccad07920253c26cb685915e2e8c52463c4ac8b31765a87881d0e61dc328a48f10e68a90104502613c658970ef10f2ec490ae28c8901c9152549095a22e15c4b96a1764545192115a394454a48972d42d1212021ca879150a31762b45aab22a8484b51422556d04f1764bc690572922844b8ad0ca3c45d8574ad29228515246405311212c25dcb285a96d1732765242a96d1429092b2622545d16d1de4ac2a9311bc1e44aa022fa454378951334ad0b0ad12d2d42d45385b196574378ad1b2168550891a51735cc1) (br 145 (k 6 13 0xda4848a8c51b22e42747910e2542e49e87a93d12a504789b23044f4288c13949a88aa425d8788a115a10e50c808ae95912a49ca193f45c2021756f12a58d1f2bc988569ea434cb) (br 154 (k 6 13 0x13d1ae254878d90712421c8a1266266364a90a11b22542845790e1521fc448a135c45c549ea5684a8f121e2a47a8908f534c4d8a59b25d85d96a24e2bc9985126252ca483c89d15a176389b2284b9) (br 55 (k 8 19 0x224568970fe1cc3d8d310a27e3d4568e50c10fe2b45d8f51ca1694d10a9085d92d27e34c17c8593b21e25c25ca93044fc60a62214214f120229225c9f8ef32a196548f110b21a1f4e51ea215210e5097194808854f45d0b91ea27a4bcd7196358549011e21f4428f512724a2bcb91e43946b90d1de1ae3c4429a607d394538851ea9085090b14e3d46b90110a9e8698f512e32c578d71651ea3152713c2bc728850fa3d44d89d1723cb1e12e0ca3c4890fe2143d5211721964fc6b21e34c34c9087d12e2e4398851e56b11f22e35c284cb14e2b495) (k 8 21 0x2a4778a11ae32c698a49e24042847293f16a224951821821fc6c8a912e49c878329492e44fc5da82a582d8570be2843c8b50fe42c6c8951e24053d0e52762144a8b916a58c698f54842ec8a90f13f66c4d82393f11625c5a94b25ab084b88b0fe3bc868fa34c658394b91ea34d3110a254448658bb1a62252108b0e518a578628628fe6b8970108e54849789b14e34c6b86592722a47c2791725e29c5722447c908af1521e46b9721a64ec2a8b915e5a9822422d4608bb06b12e42c5da924f4305313c435c628954044bc438d719f2e61ac6c98a1e43889515a4044486b8d315e5a89792122a2a42787115a22e3647916a22e4048a8d918a2243f9ae608f512114b15221c9097618258c5788735cb90e559)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 97), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).2).1 (Nat.shiftLeft 1 133), (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 97), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).2).2) :=
(br 64
(br 116
(k 8 16 0x28c16c3f92e21c34c4b8a11763b8cb8d318269daf0d310a4fcc516327e27c2ecc51723044d8239152b42ec9a8e515a1a64fc7292f13e3ba3e5384b97318a4ec3c4a493b4d4598c11ca32c17c4184c8bb1422543b1350d312e27a9094926ad78c527c314698a31dc5749081fc77052b189718a95a3e2ba594ad83b94b29e8f93b24e12a5b4ae9490ea3152109f1362b48f87730e314509210a4a8a6bc9091f2760a4d34ac59a5e5b8b18671b225c2b45c94607515a2e56307510a314bb4ac1e49f8ad1729a86c4a099106f1b258c4f8a327e4eda94ac9a92a12e2ec4a89f92b454629354850705b0521dc7291f0ea29c2c61fc6096e0fe5ccb395f2f64542dd6329c564608539423646285096d18a1693e6986989518a1f447c3046596e7292b2020da19c3e83d1a62ca2146993f1b232ce5202ac92e16629c658a116e2144b8e50cb142808ad49d17)
(br 81
(br 135 (k 7 13 0x1312124045c84f4a5b46564c194f4ec4248513512e49ca48f11824fccb09516a594a113f0b90b621567135256214a492a49c4798716e2ca2dc4384f53b16c1d48a85512a5098e218638a79ca4948a92b0851ca4acb397227652cae96718e4acb29494045c4a15844d49d92f1912c25244f5a54fd2d) (br 131 (k 7 15 0x2c6046c192107724621c53abe4ec484608b947c97860a7e12a2143992b13b2a26043d5a12460fa11c952644789a8cb18e7883a8550292544fc8a8f13022b24b48fac64798225a24cb927c47cc09270ce4b49788f0b223e31c4789f1265c88a88525a1944ac6388f284d909f2ca3649688d18e7885391f18e27c9d0b713629c47893304bb096a424ec4f86dca299d24e4f88f25e4843294f3c44a86593b25624c96982284ad) (k 8 15 0x4ac8087289a8c64fd2d1010c62ec2c8ad1dc2745d83b8f12b42553f49c25c5d8850972a29685a9270ea4044b87d11e2b47724a4f84b484965284608908c15bc7887289f0950a63c450ade07cd303b9761fc53c9f52c2e49687287f1324247712128a58c2ba568f84f4a79494844c82c9691328689090926a47c5a87f12a274609760b647c4a87d29e2141f47727d272dc2144acad11a5349a8f527a1ea4f44f59112b29a59c9094927a2eda71992569188626a3d49e850b42264a4a5a2961b2514a58958e65949190925a0f2809422be568ee11e4b48f9350b92c62b4af90912a5144e97613c2b447856a3e808a291513d16c428d927d2712d0ea0d92624f92b57c4ad490a113b0eeaf9655a434c8a89f4d41dc608951422e43089d14e26c994fcc7)))
(br 144
(br 132 (k 6 14 0x18e47c938bb12e1cc658658491364e8c109d1822289593f25e428b912b16b14c52d2f11e27a5349694327e6382b8c12025b8659ae5a89594d2864f447ca69432e4e5) (br 128 (k 7 13 0x47c6396124e6344ad5d09d18ea694916310e4ec478ad25a0931964ed4f18e2b631c5d92747d350cb13d2b4e51a432c508ad16a4bc9694918ade834c298a4ad6332979432d45388d0a71a631cad5645342289319634c2a8a10fa1d42f658c9592f524968398d325653d3b28629236abe8b18c70e4a181a90e1e45514f17631c4e92d2923e96a2b56d) (br 120 (k 6 12 0x12f27a41c49c3b93b1a620eb89490d314e41ac622a4d458d491a61dc4992d0411635244992d45c97976173292838c529e4bd2b0b505a2da5651536a1d4ad) (k 8 17 0x17616a1266987327e27e63a7629e276645a515a29e728a79812b22ecc89634d4214538b73151f0931763145a86390aa48a68bb21a524978c18a723e2d4568d358cb693b4b41cc5689d8d72d416e5ac34aba27e8aada13e35c3584789f4d44ed1518ac085b9721a620e9585390735c970690e623c314d712e06f16e6b86b8672b49d49c41cb092d10a29c29d2b0825249a84f88f27e4549aa7649c054338490f21044289d0ea568939070922749a9ae6385b8499235345c97d0b910713e5a92d23e9a8a19732928a8d283bada164de8ea3146046b8b90c50fac28ad0d70d757d151040eaa78d705f2be27c9794925ad492711e4a976508b88b72761d4418d707f1a44b8cb0cb16620c5693a23c2b4930ad0e2276634a68a6a5a47cb904514e1d4468fa0fa25a5cab2728ac8490a629a5a92b1761c47282925419b256a493f24c24d3b454c1))))
(br 74
(k 8 18 0x10f10f15c3b8c514f25e45c378771ae27c711320771ae5d8d324c25c6992b2c62eca78a7a964c40f4b594f2fe53462ab22de59c959312b297a3e0fa274989450bb0fe43ca097d49c43d1f2560f22d52f1312fa1545b8930fa12f1dca123c34c628248c6a62664b5265490a49352561421f4b52b28783894b1421e43487711e4b86b8532b264c879a69d84d86927a53452c5a4bd93521ea6a8a9684d8f51ca5749f8cb0e529643c939712ba4fc598bb1323a8ad12d16618e4bc6b90f1260c235c8794b24e569322285d9271424fc4b8c71ea46a124545243f88327e2b48387510f15a2ec8b85210c728868290c710d3b2f62b2514388754b443c838d7055534a58bb0fa21a47c5993f4c43947124c534144248711caac8418d724e124388aa1f48493132cc109708510625c2088f212509591362b211a2a90910d1ca4d88f3049a89913a27e3d44d88f96729a5fc97a1e4ac4acc72ccd9)
(br 67
(br 108 (k 6 16 0xda3d43fb065b48489b1a624c508728d30fa4786510d1424284784bab259cc387f25e1ea21e3987a8ce1fc9f2cc23c4f865071314498490ce5d89d) (br 132 (k 7 13 0x4e99724e29c5f414c97a3e958d711f0cb23e2ecad0ee59432cb892b2b65a85689f13627e498a70d33d43b8852642ec7a99b23e1ae2dc478a227e47c932e4e505f0ce2646b8771232dc4d94316b2862ec4ecb723e9e880ab26389384c8a131cb3) (br 120 (k 7 15 0x628850d213c4e87312f41c3f96a10a16c971a62ec25c4e8b52da50c4289308394d28650b0212e43c4d89f1630fe5a8bb07d136134428878c51061f44d88516c4993aa489fa5a12e52cf545c49c508509172d4b30772562149884d88f22e7a825c479ea1f44c83e8b61a43b96a0d216c5682d0fa13443cb290a0fa0f475284c7) (k 8 18 0x6b91711e21e5ac8f8d72fe1cc278a716e23ce51150d71fcc712d23e1a4a197629e2dc478f5176698a59452862fa114068435249a86d14f1a631c9395b39450c8f92d0c717624c698e525ab888fa62b488792528653c8f8d721a41d510229252e2728ad16a27c598c71e55912d296176a886127e1e4698850ad1ca34c9598e17634ca728609b13e5d8ad0f21850707f0d626c538ad1064ac698d72dd6710f21a35c9583f93f13f21eb89ca16e23c538d720e4fc9590f34c938b294923e2b4a885b10a4c4bb4bc4b43e8698d709e2dc638ee11e2dcb48d325a498cb1350a62d49592d09920c4bc9b14e27a45c4f9964e8434658b5166b485a8538d345c598f2628349852ca51462862aba2644f49896a25e4f4a59312fa594a28c55a459ca586b14e2494221e1cc45c1cd0f2564e852d1f1452e2584a196d2824f43990f4b4c709d25a24cbb2b501))))
(br 53 (br 151 (k 7 13 0xb510a2e46c84e92d29226c538b91b23050d12d10a364e518d1b2394608538e616a5ac478fe4ad3f14927613a3145aa7e4b46c92713f292126284a28a72ca4e92d1b28b89e853a76214b392d1b272a1e126284788d912b1ae23eb88b397b2568493d282364e50a1434d3) (br 158 (k 7 14 0x2b25ac5b89b2864b44fd0923e2742d45b88d136608478b52be8083a8c51ea2d49590718e27e1d424cb528a494c11271ae43c4c94b4243d4c294524a4d4a182d9710d25a8c52844ac5b82d53528a93a024f8b084f94142432c32c96a1e808c5394394b28c71422d517) (k 8 17 0x2124fc5c8932d47884d8ad28647c838879ca608d90e52da29c5b84d90a1cc3d48b93f01a5749287f1ca4d4ad2124042e4c294511a394c116a6388f8b51062dc498e534c47c7a8569011823394310111f27e4d4ad14e4789f90f0ae50c9b0a88b515a19d0f0ee2746096e2ce0a2274b192d2ce9391f09d18e194628b50c732e59d0f05318e8fa7e13b142938d925a6bc9f8771ae9a93e2e257431d7f2ce30a59c698990ee5b96105304f2dcbb8d756c564bb9631ea4ec848d91ae929433944fc5090f1ae3025844289b34249c879ca2d414cd30b52b650c699e20fa2d4ac91f11e2bea1a020f23d4328d70c220c498731a61fc429b28b83385b8a114ebf95f15f34c2e53f4354b))) (br 60 (br 151 (k 7 14 0x404524b394d0a113a644d731a25c80a4e14e194608b916a1824b4aea7a172214498a14946ca1e0d912627cd707f2b4879a612710a284314929b2878c187307252c53a0218225c6c9710b91823650f45cb310712e214698d91ea2d463487ad62763649396612e1364f50f13d15a3d4c6b668ba7e1e208c1e8bd9822d43986b9b22ce25c148f11b211f2e6b395f27a53d1734c6cd3f4ac1144c84b8a72565c4b494b1264b48fa0214e47c49982364e5) (br 165 (k 8 14 0x49c9891f097564a18468971b29a8d31ae10f1b22d44f48f8d95344b91e12e173292d0b4e3380f4d316a27427c418991424b96e12e4046b96350c7aa2e1a635c4f90f0975c44c8538931ae23c43c6b96a4b44ba0223e16c2e4539261a4c11b27288f8b713a29c4f90111516a3046711f21e14c730d910a234509712024b96613a2844b89f28616a1d4bd89f23c3b91f0630a125c7283f84b0c616c4e89e08c23c9f0b726d8304b0e66ecd389f2d619c5b8b1a2e35cd304297319c9d8f511e47c3b89b29cc7) (k 8 16 0xa193130a5148490113b2124048f9a6262428568931ca5342a86913f4549284c87f1072e64b44da2e31c58cad8c725a5b8328298931360c966a4859887a4a535313043048a8d312e1cc1cc8516522a49c2d92d1a631c728f51fc11e608d3166499721721dc2588f1320fe14c6b8c71963a88507716e4996a3624b44986f0970fe3d49f0c12ca4d44c92510f27cb336447ca48b527e364598f13141a466cb885551443d250352da1a4b5117256394928b50a45ec9f9591ca57492ac24c4594c991f1ae49c9f8b392b26472a1216a31c959430b511e28a1dcb298eaf8d316725a58c5b859a76574b094d256878728d312e43d4f4041d49a92b1ea14e2b44785393e24c4ea0e2dca7863945166635271351350460f42b8c74fc574a28c74ec5954d256879e23153d))) (k 8 17 0x4b44e82d89330424c4b8a12e46c81046528a26c26c4ea4a16e5ec5a8934f50f0b916e3045393d2862baa78f54ac3044d89913a16c3b8f51b26b85097324e16a4e91f4043641944d8f520e4f45aa5a13d2f6a28291ae53c2d43a8d949cc10f52743145b8652da698be973342364a48f520e1722dcbe8879452fa544bb0a44f4c54ac49c7a8c506714e23d911071b20feb88d30b913687ab29f93e13a56443c8f92d2d42dc6b89f0e22750910a2962ec5a49db9224c6292d2ca14b2dc9f90f1aea897225a2644e9b211f0a42192d27a27a389827286f4be8d88d31425ca9e4ec634c2901564988ac9014b4ae89d94f29661cc69852d25f4ac8e52ca2e46c8c149c6ccac92b4fd0d))))))))
(br 76
(br 145 (k 7 12 0x15f2b618e4b53510a27a214a79ca4346c8869672fe5bca785696349c364a194513a49c4f4a2abe5bc4798e838c093d13d1822dce526a29c534c996f2625149e98e8f8c99632b225a564728852569e8b28832fe2b47294f1b2938e91ea18231c4283884f92b31c609a711e5dd6f47d3f) (br 73 (k 7 15 0x23e6992d1b24fc404a08d30c10d30c23d51729c478b492d2e247c3b90122e22ea596e2f64b44ac84aa217228cc10791464f4809172562b8d912f27a1e4478e28784f4d313d12e1e52b0ee6b9ca20e364568a71011ca2d43b83f1cc6b86b91e20235c8b8c10b522a214959350e62b8711b28786993f1fc256398d308e5ec8386517b2dca325428c9f93b2b2404959071ae8686091f14e4049f92b02791e254538b743cb3) (br 91 (br 99 (k 6 13 0x14227c468a312a9e84aa0e4ac5349e95942459c8b9e22ce56cac91f29a504958a297312743c478c2808a588096721c518852742b4a593d13e1ca52c0c44f94b25443a3e15a21c9ea2e4ac7f) (k 8 16 0xa785b28229e524ad85b52c7a87706987f12e4049f14b1462147747c6b83142b88f0d24b89d91f27453c74a8213e5ec3591f12a60a4e2ca2341fc3a8a713d2b2808b92a2a488508708527d7b43c2846989710f3c443c518d325a8087882314228c8d0e90f22d45183e92e544e50a5946544699152553507887f1935045ca9631a35cb689529e3952f12d1723042144e8c113e33a4e2020be16c7487927c9716329e10c4b8e510a3c42147289525a1ea1e8b84b8f50ee47c02c83897544428d797b17247c2b93d28235d0922a1ae41ca084294128c8a91758c29a9793d13d15d0f4ac2741893529e2147287707923e20c9a88722e49c7492b25c284188850a110a9788712a3950f2cc394b28952b22d4518b90953041a435cb952d0d)) (br 154 (k 8 15 0x18e0fc27421c8f92b54471061296988a105392e2568394b22e49c989d204328c6992d19927a25c3e8ea1a6568b54041144fc9389d4c4b29452b22d4f10f122e52c6b9ea0ea31c3944fa960da4389592a3a431c958a128c6b9b222e23c2b87713e31c47cad16a41c3943b85c93f15a4f47a91f27435cd31b23585a8d30c73649517f10728ab287297f5248f8d93a44b0b3142364c38950308f11fc4e8d931c28ca88e927e4c4508f11a65383950f1b26b90710d27e1fc728868a31ac5986b8d927e544951d20fe3642d43fa1e1ac49ca712b18e364d720e4387e1a63644b8a30a88b312a2851f2565390d04a8d925a8785693d4fcc720e1b225c4a92b14b0ee514c3a9e41cd75dc3642d47289d23e34d0108714e34c6389d16a1acf145c15) (k 8 19 0x36447ce509b31c4b89796627e29c598404bb8d728a6390f52c30450880a3e3652710a454950b397f0ee4c43f91f1b2282728b695b29a86a4e24e35d0f08627e698d61e22d4598d91a67488796f29630a41d511e249c5393110701e2629d97b095172969823642fe4f50f15a5988f9912e21e22b453a76544a184a8c117229c58d3d10e43c1e44a95a9f98e4042e46289716a4947a8428f51b243ca19e20a712e8f8d930480a2e1b21b26092710f404428f539434c518b50c74c45ca9218e214988d9202868878d322a3d4838851e22b44b8b51b212e29c2b4968a73c45c84a97b16a1e43a982365170a72022b425ca788f2e225423c7514e8796624e2b64f42da5a404a88d91ea214e50a5a022144a8d94343a66451f10a36425c4d88b93f15a47c698971e23f8d91e4c712d59)))))
(br 58
(br 120 (k 8 18 0x524378851424844849a9492563d43044d4a31ea25c6f12b48c53c979592ed071262ce4f4988d91491b229c9aab2146256b39271bc49a1e20e2ec6988d1070ca1fc9d1460d61e42349789d1a4aca42304b70711ea4b43c8d918229e4b46c8f52b29a83c9410d63a41e4b294120e4b59512d10aac8f52dc4ac9345c2b4538b512624e34c358a32dc2ecb19271ea1ac4388d0fa3a43f8852b212e4fc4996a2b46ca2e3b849c9f127276544a587d43c4f493a624fc45c8393f24249d1519533a5248088721e2ed650bb16e45cf50259710de2dcf52ba4549095a12b4ec2dc4b8d22d648c7d13f24e988939652b227a6a4c89592fa56d3b1c4b508d09714e48cac8d21468a8b5304c7) (br 108 (k 7 13 0x22e47c25d6709f12e1bcb5a5e20e7489590f18e598af86f29e4bc41d2b28c45c4f88ba9e4ac5d90712b28c41c9792b0e512331c329464688389390f1ae31c2cc4b5ac3a4a588f27e43c4b8b324c3a523284c104f8c71822d627d4b16722e1cc3f91f24e5ad2f2cc43849cc725e256839464e87294123e43c4d85183d0da1e4868490e64a8d70a3284c5) (br 116 (k 8 15 0x9b11e2144988387324e58c988d224e4ec338d31c424c4686d11e32c539822764d4428938731261fc428d232a4acb29825684fc3c8d34d40f234d35256ca8a492327e454b2ada16e4fc188fa508ac98a12632c8f9312562da6541e43091524e4fc692841e4ac8ca91524e3495a0f26292a12a2da4f9070552925b5631152c640438ab218a4549a8b51b122aac92b25c25cde8538ad564b6a7e30e4fcac8cb18293a2e0a4873484498d2544ac88b93b19624c5184f8831464fc8d3045388506910a5645398a0b71a4518a723e1f4953942b25b449a2e4c419c3f8ad2dcb3) (br 96 (k 8 18 0x57c6b92d1230fe24c518a641c5684b95f12648d3f25624e0c424a9215a0d724e2dd491274ed210392e62b44993f52c32c569468a8cc89e9592123788392623e91851a56b2897a4a24e292ac81a4b523e9085a89311a2dc508f28b82b48f14e1bc3e85648f12e5243e94608d1b4228f22922e25449895d2128f93b494908af9090fe1f48f8a487d1ac41c3f8571e4b504115a24e5649da4228d1531c53c5b89fa5624629c4b92d0a712e658b71490da508931e427ca792b0f218e49d15484b313b1ae29e9e85320e24e32c498b312710643d3d29e0824b9074fc6dc10450a0e6388f86588313e2dc49b3e1f5170cb0248b75241897d06f1260c4415645649f8d730631c95a622763ea2a4a84185b12632c5a8a49b909227624d5d32a0b624c518972d4b08658a30f224c8d049023074468a715428cdd88311a2dc4156429c7d06b0f21049584b92b19624cb51a4e5) (br 132 (k 6 10 0x1ae27c638438b325e27c90afa16618ebe8962c22ce4f4809414ac282db94d31cb709f166498a093f28648523) (k 8 18 0x9f16631ca1845c868b549c96aca25e6288796312e0f26989d14631c434da8c728652462ada2a94b15f2da65452cd313a23e0eeb296d25e3089796d5a46912729631c8686392a2962ba5acad93d49c27d4f0c747d354c41dc9781c94625a1a49514b12e274ae895146b48fa27652c6b8b19af27e9386b839274428791170b727c3c9a625a51858c6ba0e1e4c709327e2cc6398b2be48c12cc58932465cd9529227e525150a31a635c8b98a16e2ec9688331622e2765ba2a22e434c510418e534a496e2b45185198a16ada14e18e27c4b88689f0861e46384ead64a9152dc4ec454950532d49313f22a91849d4f18e2c6404bca3e4fc23e698bb0ee2744ec4f93f25463b529a8d21b362c418b69732768a84996a16a4fc9391548c23e4fd0708220d3511529e27c5a8838412920be41d152dc4fc9391548c27c968a723e4fd350a429c49c2d8972d415cbb0b707114e4a93a348fa908f5))))))
(br 52
(br 74 (k 8 16 0x14e24c1ccaf8a70ae35c498539a625c9f15d18e58c4b8714ac1cc4b90623e11e4e84989729247cd31354b4bb12d13e1a653c790bb27417c5d88325631c2b89f25c5049d92d03324e1cc4b9411dc5391e11e25c714042dc4b8590da1ae49c638f527ea682c8c71ea46a120932d44786d0ad1268389f10122e2844294e3143946288f14e938a483296e29c4789f08714e27c9a84f8a716e8f9a624e4bc628b517116a5049f394bb08f03627c398b50ae29c3c93f1964b9d20b6504d9) (br 99 (k 8 16 0x35c2744b8872465a89fa6a2422dcd086d2ba8481b455242808308a116e50c5685b8ad21e3941043107f11e3096905d9ea2b4b090e09608c698f515a584b58a71e54b13115a29d5912309d23e27c3e8ad3942b43f93f23e4eca496a2764fd1514327e9aa425c8a089f2be14c8f8a707116a1f55907f2dc07472a7a29a11426c468ad07213e23c80a964ac9e9ca16e41c2dc9f08a284b51e44b48f8b70b71f43993b14225c2345691f08d0fa1045685711e359ca29c4fca4a2a909820fa2ec214908bb07d176508972d42349e8508f2609e21821ca43c9b2ce2742144e88f07221c9aa962ecd9) (br 134 (k 6 11 0xd729a5a435d4925a13e1857109f27e5653108386b24e2e4b5121274a103f96e5f4369010c63941fc6b86d0d7394208a74843943193f0b641c698d66084c46093e26cd9) (br 114 (k 7 15 0x9712623e1044d8932ec32a3e8712d4664358650e619c8b8879ae23e478bb126568d898108225c4384d8b712729a1fc568bb60c22e23c9d0e224c568b534c95a420c252c398d71261ae24cad17623c4b8a48451f4c12e48484290118234c564608b924e8b83387d1363145c8ad0931722d4d31765b8938b28712425a87911a214973a43a44389b1822ec30885282234d9) (br 59 (k 6 14 0x16e3e8a727e14e25c790e62344386b07312e34c5d8498d310e1e4359423c43896a31449c3f95a1261cc4683c95a21c3f8c50838b7284788d72d4404970971265244791f25e1c4484628822b4439768b8d9) (k 8 17 0x4797f21e0243e88527a3d41f49e87f10a5b85c832982405590c116a2e434cb708515d2122e4b70249ea5620e1bc4c4538c15653f09d98232c508f106d1e2285350b90e61fcb510a908278671360ca2b47f11a21e1b45094b24c2345686534c2843e92e21443c5c87f2125a87a9070ca23c5b8988972e48493a364790d315a49cb093f0ad1a60a4a496111c4d8cb0d31e22843e88d10a53815a4043392b45c53d1f34c8392604a114d90699422e4609760a72145c98a748909491232c635cb513b11a4e85b9150e225e59cb916a16e60a1e0921c45689388d08e2dc908d730445c928d710f2dcb51fc35cd91ac3c44e8d90712e45090115a2422e46c8852624043c88d15aac84e8b91b24fc4fd1f202285230ad0b91421c46ca6a27e49d2309c87))))))
(br 92 (k 7 16 0xd71b24d44e8979671b22844bcb39270b660a1e182144938d915a3d47f0159825249087f25c484538872ec2145389794224ab889792110e4fa1a0e21445b87d2860478b71821642587f1ae278d31e453ab215a0aa7a88710f2d634c7907910a47c438f50fe2b4b752c2ec4ad1523e1769aa42638539270b724e27ca58f22569089589591724e4550f30423c4387f31cb3) (br 108 (k 6 14 0xfe1b49888b9071c49527c18cac91f1ca22a48c9589b31ca30c72ce24e654869654bc918e910f18e0448f860ace2d611e1dcb5a8a5952f10a19c3797610723ca310e508838cb25626c728228653049d) (br 96 (k 8 19 0xc71662748790712e2ec274568b320e3786389f17628a9393d1a92b61f4418b318ea58a493d18e4ad0f2dc2b44787324e4846386d14d28a6f4b29251ac52c369212ec2b46386b17621ab22563a45d9671ca4fd2311716614648c8b8b316e9e88391f0e629647c9587327c43c9d25e2ec869171663a52514b15a4844f89d0c61245d8b31d28a89583983b0b623c299011a643c518831ac23c5b9764a9421ae27c2b44b8b620e47c878671461e4136285d75944ac808390b6868598c218e27c59921274b712112a3943287313f24210c39a3eaca760824ac9e89b21e47c254208791d28b85b90d13e838959ae25c0da5b8a48e925cb324c0b31ca1949e94925c3589524e879170671262744ba0e35ccb) (k 7 14 0x27e28c514c18f52864f44383792314e4a98e2cc2c6638950e628c27c5692b22a34c20cb8a6a2562ec8a8d326a20b0222a1cc18421976176518fa1761cc63a1290823e1aeb1909254bb10d16e5189d40427c7a9230c71fc53921196126574908e22cc24e2b49a89590f29cc70e624243c6397628a16410d0f2b634c939462cca112e1664c493867082404878988e22849d3c445c518950a3284598711ca25ce9))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 ((Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 97), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).2).1, Nat.lor (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).1 (Nat.shiftLeft 1 97), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).2).2 (Nat.shiftLeft 1 133)) :=
(br 145
(br 144
(br 119 (k 5 12 0x5b4c695913e50c9c89ca5649c29ca08931462de3ac539412bc93b02142182285271393ad172760c13950d) (br 131 (k 8 20 0x1e22e44795f29e27c3a4b896722e21c285b71412d65cc671721e23a462878a7a2048b92b2a24e59f2be2865444f55f25abd82f99d1026dc1366352d1ea24ca889d22e11a788348e92a2274788be142478b953d6f2ec1ea4d44a95a26a0a12b623c8b8691e22e54f4b456c789352867a9768d89c9432c24d42d44349d08515a27c5a94326a40b02142314539969385d92b13e29c938848a713aa093926a16a4f44291b26a29c2b49a93a12a23c8d93513a29c6960409f34e504519423c45cac6694cc95131a07516a1a4a115a3c45c85687516a47ade4d4544c08b915a4d48489f31a4e8a74b4c706910a4d4368258832545cc478428ea1a49a9760856147a87ab5e4d4a718a16a3145693912727c639e224caf08d24e2e620c2aa9e1514b54327a2d4c1) (br 147 (k 8 17 0x1e22745349c97d0bb4d44e45d96a2868a82d49a9764e450d015cca10c10ee2d44a8832723948099626a4e47288689f1d23c4758e5182809154ec17653d0127e176ca8c10fe32c5685c8a71761a43c8ad1961768687f1d24289c8bb19615e2ec788a70f23a5014d4504d597321a1ac5395b276634584c69768a8e52344d49e93f11722a568a1a020ad26a45c9d14e57d810a787712a3f89f18223c518808a3182539960de13e4e91518a23c6348080dade5388a98e4fd3b2045049f89e9ca3c46289d1411972b62ec5389521a454a0ada2ba584a194127e202628f16545050928429c348952b21caad8ac99f27a56d431612ba654c6941286848509614348a93f4ec75) (k 8 16 0x53c7886714e27c53c7893527a2e4a19ea394608a093d0c114234e30563172a7a5a25a32c6144e89b15a172285812c2b18f526a57c3d4a746c58c4e8c514e26a50d012722ec27c3c88d1664d42d45990115aad9392867885d85aa36454b19592866095e23658c8a89a915234408f113e5cc5384a88f14258c4e8b794e2723c453b02578568e52b22de29cbbac61062bd1b33e61d2d31c58458c5d8f11ca3a460a8215e25474a6a176214629391d239460a7a758a18f51721245385393929e2e4eb23627258c50cf1182578789150eb14e58c8495e2a257cac90d0569632be584848b9182b7939274434569632b259cb090913653a761021d45a8e534a3c52d31d3f))))
(br 116
(br 141 (k 6 17 0x2ccad8a12a645cb89630fe2ec5c9b20e5132b395310a45d2d2ca0e2404584a193126a5c4a8917364b2abe19322a6ca7e27e0be4d45993f364518bb151286514b28ad27e4b4c729c53c57c3d88311e29cc70de4d507) (br 131 (k 7 14 0x12a47c628b710e5bc27c96840895284284c104d90a5c83c4bda6a5398e13e20c8f9390b510a594750852ca2b45c9021411a4408db8c72f65acce9512dea2a5616a2b4418952b24e4af91f1612a2564751452e267caf91f204bda6a5d85d8638a289518e5da6a31527) (k 8 15 0x16d4ecb98428a11465e56f16b10e27c518433643647f14e2b2584a79812a22ec3f9bb1825cd4714f0c74d52707528a3ac49c7589a86910a305651272b653942314499de16a1fc628e50a18e525a4e4a68c526a5c89c9632fe539b222a51c3587316a31419c6c92532650c7f0c511a254508b906d12a204939825b4a74fc39428478a7e49c4285088a94f25a70c4c85724c6296a7589688530227c5b939199102082594c0963284968b19470f64e51f29c4e43ac5392730250a2a13e1251f43c88d25622a214469425c85084129c3d89912b272599b263a2e1590690f29a98e27c758a69ca18e3ad2b0bb26a29a2f2b396d14e4d41c55358c75a5a12a17c4d88f14e1fcb09590b530219c608cb1ca1fd2745d01)))
(br 158 (k 8 16 0xbb1361fc408990cb1ca6844c8ea29a1c45144a92d184394731451ca53c498cb574938f21062b4968751663949f8b293f126394791462ca604568e531d1b1812b22643a87913e13a638b68b2a8a95a0e1761944089d1462546b1471823945983f9a73269f8ae87327212a264609ca4acaf0830be1c49289394e102508b331c214338872ec51c728a32e22ec9f89f8c72c62eca716318e57a3604f0ae4f87b13629c5193915d11a514bb1af14e47c12c3286913e274af13253c2ec3c98e14e21ca3a368b86144686714e132b795e2c60d29c95d31c1947a9452ed2b41cd907a9452ec9a9270bb15a1d49a89392d2721d4608ad1e45a98e46c9f8ef3c4564cc96d19b286254791653525b44e8b5302535391650d2604c10b52be4d461c5d8c116ab28b295d176a794224c304579962ca574c08c095d3944b4728cb2dea38a71651951965b47296553d1746d01) (br 172 (br 74 (k 7 18 0x1512de29c5b4c730a54cc099115328ead8e52864348392703d0f220c20c411ca16628c2cc9a90d22e399391472723a9271c445c838bb0ea5443d89f90249cc536456ca78b393b27e29d5d2fa514839a51ca0e22044c8b522a3bc83ada0ca29c47d4511f15450d151732a6235095e4c12621823ac848518b52123ad391852b65346094329e578930eb4ec4248693b49d01) (br 81 (k 6 15 0x304939154fc8089c88115a2342648393523e424750812125c49f91526a13e608b93645d89aa026388a9270992de49cc51762d44545397b1324fc639724050d1091764049f9ca1e22bc628628e54343b88d23e304ef) (k 8 17 0xa70e213e13e1c462ac26c87294d16a51c929450729d62bc7314f27eae85696316a395273042bc064b18f52b475893182314f114f29a5746589315d2de16a4e4c747c75a0214e272578eb17215a58460a4e12677a2a13e2b4408b520258c7592711f1474e41e87327e49c5388d171364ae98e2022dce542450cae93b26a4e44d5271392ba2349a95e1322e4538a68af11a50d1728e6c89318a838498a718a41c9387a85da9e18e4d49d8c515e51ca18bb45458c6293541cf12c24c429c568a795d12632d170bb1d68f853d1f31d0111f13e15135e4547893e1047295e29c24c4d87894e2645798a4c4d905d94e58c5a8732da31c14e6c8794548686c8ef23ea88968c50fe3642ec6c98e4343c8ef1c458c53886a4e839312e487))) (br 81 (k 8 15 0xae93b0b92764b5632f6424af84c94333657d1b195099304b68b921246d3f0a7943284408809823645c8a70752ec2dc4045d89f31d0913f26a8da4e18e0c22844ecae8ad176534816144fca6a5a2564e4b6872a122c64b4b696f53c4d4a7a762f2604ed92d2e2534b68a751d0147c6049d86f2fe49cbd96f2be2bc544468812ba5fc2bca685da824ed630f55bd2b16f1634e415c6094105e2e49f0568c14944f85510a15a4acc28a12549d0ad13a0bc4691f13e2e4bb31c9aa0e18a49cef) (br 74 (k 8 16 0x17614e4fc4e94125aa68f5139342348538c51961ec41cf51d43d45387b234614a68a18b329a30a578f529c728c520e4c841c9598126a5749caa221232c3986591a27220e1dc9f264a112d212534da86933aa089589f24e45c53c72a365981f8cb0651645791b29c1d47a9350aa2bc628650d226c27c8b91f0fe1a4852ecd914d2c653cc095d14149c29e49c29c2b8735cc4e94246d1714d30e10229a56cb758ca78a994d2124e4bb1991325acaf47c2d4b89414ed011de2862ba8f94f1de23e8388382791a264af17128643477a7e18e8d89d90d27e5fca194d49c53493a0213e3641f87f14e2bc1d51723e5d8d49b5132404b51811b22044c87514729e604d493f2825447d394c1) (k 8 18 0x67c364bb16e2bc5fc9693b26a5389a93933e1dcaf94d56c50c568bb2b62022857f1723c4cf95f0d914e284ad8b733e46c57ac63d427c938d917265d4f45c364af90d2765ec4f84e8a72fe16e5da2ea38578b3236394a086c9412564349c93b28e638f14fc2cca98b72a25fc5d8b921227c6581e87b1b256c5349693b202c398e19664cc294d2c651caea7e8f84e92d2a256c3656323e0dc56c868bb1e2424af0bb13a2b4b89632fe65c5795b46c56ccba4e8383950d23e2bcef)))))))
(br 64
(br 92
(br 116 (k 8 19 0x27e4d4628508a624c778650c71821886c88e2c61fca697126a58460a9e12611c4791f2c64183c86d05b8da1f5351591d61f52511524a0bc8391f24e3ac4988a12e24c6513f12e4b48398a4f863863a8656c26ca70990d3236364930539b2a18be03287f0be0bc4c9d6564608d324cb192714e5b8498eb26a26cb8a4a0b70ca1054f14e8f9ca2a6534b99470b3524428aea3e2842847789f16e26a5945b86c89f285ab16f47d4f1491421062cc8d8d30fe6cac69583284d10e2142b249c6910a304a722a24cad) (br 144 (k 7 13 0x3141e43f86b18e29c608c50c116a3156327c26c1a66295b14e968969353d4534208c514e5f4b4a3e72827e499153d44fc5a8d31268f8c98b54b4ad14916a314499ae14e27c5a8d588f12627d2d09313e8f8498d71151041d085284bb) (br 151 (k 7 13 0xe5364b292d1262d43648f92d2ca4387589318a20c878b510e104b30310870fe52c9592d0e646cd93d40e625c42809514b29251ea4b425a4354d2ca1056912d2d23645cc4f8d71ea2d5a105a59479284524b291f1b26c44347109b12623e3654d1e4c1) (br 67 (k 8 16 0x494478990d21346c8f504d1b24fc7aae21b20f43e9692842dcbe93f0bb35c2ece09255142dcaf8a711e7a92615a28656c284d724aa296114327e28487867236938af8a73d42314f18e58c478bb27e8f85089f20e34c3e86508524e43c5694e2d4364428a715a43cbb0d309a1a45087f16a1e446c838d30ca6c84b89b15a21487976d591f59c394454698990971a61ccb497b1b22ec9353c594b39252865246993641c31c4f91525a7a8b1a3e25a12e31c698c514e3c8f510718a14c3e86512629cd95c42be428f50429a63d44f8c716a3c8539b21ca2a652d2d08f03a17c3387f0e625c5aa7e4996358559) (k 8 17 0x388ad2c62dc2e61945a89925642a925344344d9612929684f88f15a8f8878eb07214cb88b524c24a4ac9f11e6c84aca70432fa6c90f0bb4542ec4f98a13e5a9422561fca386115a26c7289587f3645a9ea2c25944b9912e235647c5b8c50fe136214e558c318878a110a3649387789f16eb38538ef0fe319661422f627c609b24b4b291f53428e53c2f87f2c62b56128a594a49b118e4d4f513f2f643c9694b08a674b289f94713f27cf51661a643c49d2d0310e62cc3d49f36434cb1a2a12e62ae629a2969692522a43c6993f1de498ca84d28a4b4a68e50462b43f8b322a13e234d91266081144691f58c27cb38632cd7156479)))))
(br 116
(k 8 16 0x24c4191524249c4f89b0771ca25ca689b15928e5fcb888fac62a8a689b0b44f8a69650aa3494e1261d4ca89f2cc2dc2287d13e1a425c2a8b30d227c853142144a8830852ca0b44b9590fa628208931d6564429662dc991630ea4d42a84127a51c6c90108f94713eb190134c4b8ca9152ca0fa0f21b43e9264b83496d22a1b4c72dc1d4b690125e3bc4f966214a111f2fa304638a125a594438a38b0a5a2856324e16514230496ac621d9507505a284808b2a2a2544844981691558cd35b43048f97120221c20893564ad)
(br 96 (br 60 (k 7 14 0x1661dc2cc9309b30a08c4989529c8a80744516a5345350f10622a14c4b8b316a3a8aa14d0da2d44988d03ad48d212632c564b30931b2468b18450da0b42b8611b224c46971595450d911a194a69650650ee0f44994d11a2d42d91511515a1945a94d1a55914d1d635c24c3a94d16aa48328b532c534d9155610b312e2dc47ca486d09a2b41a8951ca594a72c245429) (k 8 18 0x6ec4f80927a0b47042d8b729a328d289f1d64fcbb89d494274b50ddab227d450090fa2d4a285227a5642751f1b23882a9950fa0a43491f0e223e564478b71261d4b51732fa674caa2a908a586504608a24c328425c435c65a4211a114b897d3622966a4cf9212fa248aa13a17c308470e629c6584d91a29a6c8991f42c626c87ab2624d082d8b716643c9580f13e13e4ac2d8ee0861dc555f41dc5b86112610c4d8b3235450490aa1f4b512737e4fc5d90f09721ea59210b71362cc4991a8a8ae8ea2562749687d13628a4acb315a16657c728554f45a8659b720e3945a85a8fa868e21962743892d23e0ee32c7d0a495)) (br 108 (br 93 (k 6 12 0x3f89714360483814c348771ca504952149686b0ce12e19ca705514e35c4796524a16c4b43e8c723625c29c2091b2146b88f25423c698d600d2824acb39070fa4a84158ca1) (k 8 17 0xa292b2c621e58cb28ca2ca3c83c92e20e4ac2391b21e32c1ec6592e1e4950651ae43c1b43e86510a3d46b09f0e62143290f1064388f8611ea1f4428652543c8838838f50ca4a88392b6443c8220ee17c4b8830fa47c47c4b86711c3d49396d2c620d411047893228e31c3c93512f1ae2082d0fa10a25c6391f28e0e64bcd713e7a84791f0ee46c6988d8d359cc186758c1a643c8519623c87284468b898103c8f63d54b20e27e35c879274bc4f417c7b20e4a89f86b12a2da254a5a1e27c8399621c4bc65a3e4e89e94b28a1342a88516126a52ca29711e24e87a8428a709a20932314ac83992d27a5648788792d27e20c6592e0ca4aca709910a1cc5088792e5fc53c7a93d2569787a9964f88f2541fcbf96323631c5b44f85514e24c684538932843e9590a72650f21cb3)) (br 120 (br 144 (k 7 15 0x1762865b4a994b27e525151ea24e6044992d1733b25b4a4a2a16629c4f8713d49d09692f2963ac5d8410eb24ca12b2628dd94d3521a4b687718a1ac2dc2f88f13e1dd810b70750fa508359a522a1ecd48d2a48931633d4b510a12f286634a09630f22748d9ea4b4ad) (k 8 16 0xa72561dea184e93553c31c698b510a50c1fcd48eb27e655255945941f4604b5136c88508490fa20a9216e23c758c714e7a92d0c50921841e88d06a2145a8f50a113f2c64b4628991f44ac5a8712927ab2228649c638758f52b649c6396e25658cbb09d2b4411ac3144e88d1322b47a8808ad1a6314490f52b6274a1a9a3c84b8b5127274514698a70b72156517616a58c698bb13a1dc4f85d8492864d9075242b45d97f13e3bd2d0a73d42d453c9d05693a2d56517613e2854909f4b453cf509f0fa1046b86996324e5b877a863d46b0a71ea4aca68a48b729e2b4d31e54b59c49c4992d12516a24cb292d0ae8792849692511a195a91a4524208fa2fa50c53d2d0be98a49d495141e40487f0e24b4a08eb12e296274b53d52f0f506b2865cd151a640416cbb12613e2dcb294f1362ccb198a2b62b46a4b299110e1c44bcad9430d6a4a7e10a3d5632d559)) (br 144 (k 8 15 0xeb1a65f4399351812da8a86994e3141ec338b70be23c31c6293eb189791b07b24e26c539152dc7789e87718a46cb512616a314074a734c23c2987131cd70f50e62824287aa2a1ae4995a1d65f49699b17d58c49cb18ad76c19c398830b73bcbe88f17d08225447a926b9760be5b4a19952de26a4f92f07b0ce2dca989714f16a1f44e8d752c931632b625c5d95930e4bcb6a3e2b20fa46c255850750faa793d2d40b4699631762da614a68bb5643e98aa4823c4f84f8c511e29c970e69386284f2be3951b32d01) (k 8 17 0x28e5145d8248aa19c228a71261d459c0494d0fa664188a695d1e4b68752842ce4a92f36266453c7931419c5dab230a5f49e8ad95d2c666449ab22b24d47d2d41f4168412361a4b68d728a36a34cad1272c65b45d87d126104a28695244686994512e2ec9781896925e49cbe9351766b942b28d796312e2da698a59b12ca574b69591a418e694978f21f4cc86292f654b485a8939874bcb19692ba3156d28412b2a6534d3574978be85f0fe43ca798713a35d4b24d7316326a534a4869a8a10e1ac1789f15929a274d30f6b38a797d29a5942ec4387914223c12e3d842a28a6ab2a585d8ad29e2d4bb96d2b297a3e0ea4d41aea2a962ee13e9387d2da3585390e0d221c7292e24e5ecb790f06552cb50ad564cb)))))))
(br 58
(br 122 (k 7 15 0x959470ee21c4b8af0f227c978b392f0e25644c8792b421c9d06393a2bc4b852caf9ae5d89b09d15e2b44b89f09d18e27d631ae13a31c4f8ce23c4d96e13a2b46b9260a727e274b48932f250ca10f2524f148425c3087114246c7894b0f117652d352b251cd9) (br 182 (k 7 20 0x3b11e27c6388f973292a389306390d49c4397b2c64e449aca3144e49e897a922ec4e8a797323e4a8851534546288a94909f2d4629269089797d1712b4628a789d1265a93215a25438941202264628b50309012d43911f0fe1a43b8971d649c6592d2925944a8a713928e32d1518a5b8398ad27223c7592610a254568992c2ac9d218a28446d7d2ca35c749590a151cd9) (br 172 (k 8 18 0x4b87720217627caf0af494728349731ca0e48fa422cc24c1a84112e41c4f8f215e12c968b288d11e12c791264549095a2921dc318e51612921dc56a420b715a4f8931e4b50931764548091f2921c432c1883f23e1dc498821f44b42ceaea3e41ca181c8830a21c53d14327a729490af20e50cb997d4559f2540d22347285988f0b32349f09716632c3e92a1ca524a70b522a594ad126608c50b20fe4d44b8151961dc2589b12a4b44988d1c4e910a19926a2cc208b52b4b18950b533a52c9309318aa48b294b47c0e43692512639447c969651260d240432841394368f214e50c58d9f22a47c95304748358951d20c4712642643c91526a286498349011324e43697914f27e24d5d26ab2856a5a0d3314a390114e2343c87489322a0691267496a60a927882a87d32a2ecb088d0790822cc5247292a584749823c4d9) (br 62 (k 8 15 0x13a2548a88d89d18e2550108a942394468953a46285a9251ca3062d472a4224e4547596314e748509012924a98220226c748358e96f49908792d23e2644a8c11b2258b7187272504d499525a31a5254d08d142535613a45cc8791f0a116e2ba6a44d92a6f474a9eb3a8e27235c93963163654176a7a5a47c59cae96537a0ee3083133223e14c5989b0ee9081992a8081c94d2ba24e3596929221c52c778f62d2389e223e25641c4d8e209f16e404b523e1cc538808a725ca13a425c57895265350d91823223048088096e9784b8732363042ca4213e2dce912118a2d4a78908953041cc5387f0b7304e93ac26c4f89925e4fc1425d89f14e4fd7735c93) (br 202 (k 8 17 0x4b48f9270c711e49cb70bb1ae49827c7912a32c629654041c46294120229c4689515a12e1b44991516a1cc208d30ae16347c96a42509d20bb03a484a125a2d425c5388f27453c908b515a2bc1b4e90661046b87907116a7292608a3944545389314274a8e608498af22a494504a69692744bcc118a2d449ca087910eb28b2a5a7889a9272c61825d8e93645846c9271ca434ae86c8c12bab393d12d1427489e90119d2964b48f9d23644b0d724e2ce12c1892140434c47cb51012b4e908f16a2743c8af15b29a2752d3c42e2275692fa534b08e93653509d16310651c49cc987933a5344b8834d462a023ac49ca387925a7883f91514e2344b4ad18a7485789296947cc12dc43c5d8cb0e50da6748a879196104c125a3641cc778b729623ce91210f21343888516a25e484c11732de7489d0a116a0243c8af1062cc3883321a3144ea9e7585a8af15a13a2ec6c9ae3ac2848094b1e23ac609215f57724c55) (br 73 (k 7 15 0xa58ad1763a46c8c99832825f51516a394628594c495b32e574c597d366a599369c17c3b8908e92dc7783b8650e24b8af5cc3047297d1323653f0e51321dc4e860a422545a84a8990fe25c5a9d2434328af95d12e29256d773c4eb0c11324046c89594f20e19c5d93f5dcd7) (k 8 17 0x56c60cbba0e2c6176a78b50bb2e252c394b48f93d0d31632b44b89095e26d0116314f2024b48f95a23e58c539a63ac728970c724e58c4f8cb23e1c4b53a423e8092d15e0e94041526449ca78af16a2744047493915e10e2ec358b557496949054f11b22e24b4a6941127196b085695d29632c4b8d318a808bb17127a2d4a49671d2054c112d292788d951c3bc5d9a511e6d44a8b791b4046291517b2641e4b289b08221c8a84d89f274628b53c41dc189151ca2d44187911e608608b2a025ec75915196314e90c72ca2bc52c5a94922a9084e8e52644847286716a6088093d1ca5f4659d218a5048a93910110e4e5653c52713d2020f2314729014bc438a389b2544b42549a8e552ce903b9e2142748953ad8b0af1ca26a61cd892d2ba494608e552c27c8f8b5182394a08f12924552112a22a4b42966397147ce958cb7)))))))
(br 76
(br 154 (k 7 18 0x3286928a3d42786b04990e5c8790b1ab21f45c9d21d259c9e8af0b31ea1b41687909a2343d45787111a135451d26c9422c61945b8b517b352604a48adb126749c94f25650c3e83c949302255452bc50ca586905a1043e89713a35ca292628653ca28c70c20c20f4d316a5085b8d30fe61c4b9591d28fa0224a2d4839430592022845b94509318e3e84e9ea1425aa962b61ac5394316a645590af0d953c7592725a16aac87d3a4f1) (br 172 (k 8 16 0x1ea2e42e4568b51d2495ad12528a3d4578931b2be87a91a27261c8796f2c656ca794514329e665731390e652d1f072a7252c930e512a20c438a592625c2d8b18510fe24c268951ca3c8712d416a6992731501087a4a2dc4986c92d394364268ca2d435c4f8578b3104bc8b514916643c8a92d16ad690109307232e1946d362395650e516a24c3ea9a1b2468f22965f45787f1b224c20c6b8931b22cc578821f45f4468b38b747cbd92d15e13e24cd951424c6c92d3943645397d1262bc3650f45424cb5254c103bcbf8c735c748428f525a51457ac61dea39010d91ea2bc96ae2ad88a8ef15a24c428f516aa18a19472e22b65c44e48795e6c90153cf1) (br 163 (k 7 15 0x9f8ef2c65142dc9f8d31d634ea28f547c12e7a8d716f2d2a2a5628a5046c8c10821e52509f1de0ce25c3fa3643c0b710e4b90f5147a8af90f46d4b12d29a1b22844fa8a15a364652da142364604a496d5bc4294b46c878b51ea4aace2021425b8a283f94513e52c938a72f24a925304568b51ea9e86286294e1e25a8629712824948ab5210a2b4410851b210429ca08b7314969155b427c4d92708e2dc7d1712e4e9) (k 8 16 0xc087d08f1648689529229a1e45386118e508c50872921e44f8c72d45145788725e8f84f45a941404e91ea2e45143088d0fe4940fa1a4a70fe3c8b522a0fe47c4692d00a27a59c7288223e3e9152542d4a293a608538509451eaa588394f1de1dc80a5e3a4f106d1b2284788759661dc2cc8794f16a1892e23e8e52d2d6878aca28a43c508b70fa2cd4d1ea3c85b8d721e3586b90f05711e3aca129e3d44d8b315a2d45b92a2ee5a4a790d169272b68a0a4a2025b48792d3223c49288096d2d24e5a1114504729b110f1ae6945a8e5304515011e212b514879010d721e2e48097b5b478b42a68b68a4a8a3ac8f8bd97228235c2d4f11727aafa1ea1dc778b30a716a3d44390f21a2da2cc5c8f56d4778609cabeaca978b996d1a72da2145a8c537ad99c512d1b2594c096d35c36460a8a29e35cf54f430a5348aa562b4808a091b15e394eb3a493))))
(br 70
(br 172 (k 8 17 0x2023c47486912e31c598b28b28951cc789450f60d210487879454af0809662bd1f0710e90da2bc4f9e21ca3992615e1de27d4923e39412c8a8c187f0fa1b4259072bc8f8391264a81a5152fa65472a425d8cb0a287491512c9f12627e534ce9613948781264a83927cb09766c859492a3e4544844a97611e0e4930f52424044047118224cf116310e59412a8f915126608591e2748cb2b42ec7a89f9831d21e4d907a9b2b08850a722a25c9c89314934c5da4215a2925d9152420f253459831242498d9304b9) (br 154 (k 8 15 0x10727a3a416c6d1662dc3988689e89522a56d271ea51443c4a87713e514958f52ba6c95e24c1364ad6321e34c3d53d07329623c2993d10d34c534388d32366c92a23e3d4a783e95d29a1aca19e249d212ec2ec8089386b0e21e47a8b30931ea909e25143c4a28490f21a4389b24e85d8490c2654a28f510e31c5783087318e142b19270a1654e92b4364498971760e44396723e1263ace92c21de43c698928f50049c8b89b21b24548704f9b224ce92842ec839430d31422ec932b613e2ec838ad47c2cc4f89717629e6bc9f8a7584f5484b9) (br 163 (k 7 16 0x584388cb15a184a09011e215a184364c10ad3c4808f228a27c9293921a5c47a8a28391263883497315a08e7a9e21ca808cb1ac5cc958c49713648093913967c8689b254274b09011e23d434c8f85b9ea32c6b0d917210a5090f1ea46c568e521c53ca48cb1b20612ec878a72021b41d9423d49559c21c1689d0cb072364508c70f2274c115a4053d11f13e24c49421c9289531c429420ef13e15460925126508712e458c9f91b18e2845c9272b4e9) (br 91 (k 8 19 0x5d8b8b021765c4639276545251513932a428be8a70a74f44989d2c27a87a92510a34c4e8428f513a1a62746b4bc6048a8f5484439e215e2561dc0b63b93d256164af254b289d4041f44992514228a1544f9255241f4728930aa4957314b23e5241c80e45b11f25e525b933e26c16c1c906328970da0520ca49c8a95e47c7f0c224c950bb23e24c728dea2a909821ae27c7288a9651ca5144f89231c2bc8a8b31363944997b6cc2b48a88512e274214578ad6ccf11e425ca49152ca20c5989f0c21d627ca586122a3c49310115e5086b14e18e2823c450b2a569d210e4bc21c978d329c8a8e91261660c48686d142274c10ad23e3d4ad971484b9) (k 7 18 0x568b32c241c7784e96120e2b4370ee35c538b912b13a2cc5c8599071723bc3bb2635c538be0eb27a2cca58d7304748b9494304698479ae46c539421825348094525e29619c4baf657d0f09f11e3d43f89b1662b43286b1e229c4b89d172182364a48574a153c758348ad254358509ea0d6142778971665ca5e22a2927a901182395210a12e6104c68b90c112a394eb3a57d)))))
(br 154 (br 108 (k 2 3 0x2e430895) (br 120 (k 6 8 0x1ea18c8089306b15e0cc3097612e2c67487b16e2865d8da0fe1c4b51670e22729089094d0f229c5b88727c9d) (k 8 16 0x3bc2c91f08727e17c6389b1de23cd71ea1de2d48a8710e61e43d8f52b449c9e89f8cb25a58c8d8d335c7a89729c25c6b91b1ea4987a92729e20e3d43886996320e46c4f35cbb0a113e1c47291f0631de096368638f529c4f89317610623c3f89310e3d47152c0aa2ed4f0d312e58c4fae61a6394568b50e5604930498e5176a7a5a2be1cc4b93f13e13e498a71767a8ae9af1a62ec9f94d47d2111f11e27c4b8bb16a24c24c5a8338423e84b8931c5592e44e4939630b51260423e9720fe2e4969272b43ac2b4498eb47c4a92d07d18eb08c256424c71063ac625a5849315a509d20f215e31c3683893a29d2104793a9e82793924e4848688f0f62e650c6994b14c1c4a194b0f6958ae8d724e5253d25429c25c5386d15a6983888f2ec3511f0fe5942bd6314727aca95929649c53c4388311e19cb29770730da29c4f9a625c938af0af2ca6f47d16323e34c4b94f654a13a501))) (br 91 (k 8 18 0x12f16a4f4658ca89f0ee1ae58c4f9ea1682ed495f435c49cb1afa2c627d9509513e1dc4996aa6827c959632f651c9c98112b25e5348fa8a4f44f4b987923eca92a07a16c3387913a12a4344e8872361e52f315012ca12614e1849525a5948a89394f32a29c8a8932845a8ca8b5314e90bb2423d44b8418872921e43698a13427c7a93a31c2ec4388313e3a46389d2d4314853c449c4b89f1a60f26383f8e91de308e50968a6a3e728b697d3d48a8a68d7525212e4394369210fa24c28a2ed250fa454869212843a43c83c9211fc4d96a24a2d410521274c1) (br 163 (k 8 19 0xe90871b23a47118a2743a45a8bb1ea43c929e216a1f45689d304808b08871610f27a95d1611b23d43d46c92d23e13ac62c6c09270d71ea1b2184a08a12023c427c3f9ea1c87a9692ba6054b59c24c3e8712c213e1e4b51422b4939d224a3d53d0b42e4868771de142142789010e409c504508f123c2091b1960da24c5c8e513a364788451e41ec6284110a14cdd8791e2504658d6a586c84116a21c5686b10a3c45846082a405591014f42e425c4996a14e504808932b4494168b5284e96541244386b2023c423c438f50f25090f0771ca4043bd4b0a10d62589f59c5843945a89330480ab21424053d04b1260ca1f4b08c50e25c8a714274a9a37624c274d930246c659011e216a2e44e8a115a4041c44d8ad14213ace2c22b5590f11421e22844288787f1ea3948f196a58d6304584538ef1b23945c88f95a3044544b8ad16a509d2be86394112e314388478ad4045d85d87136495) (br 172 (k 7 16 0x14524a4847285114e304328908f22c24843b8c712e054498392ca1ca608498390d6314792d4594369632925fc1c4b521e31cb08728931e29090a4042ec2ec9310a3943687917328a4b4b285b0e21945a8e50714843c98225a454429d2568a494325e5c4538ad3623645d87916a48495) (br 190 (k 7 17 0xb91821723044bb5a10416c6288696a2724e9421825ec7a8412b4428a78970863ac729ad15a1043b8a71ea1e22e4870d31ca3645a8851ad4b11516a3d44f86b86d1d62747794213e4e4389e230480a4223634c8089f14e0c26c89b15a2d49505a94216a524952b616a3045c85a9422ca5685c8b51822857353ce9) (k 8 17 0x9d0a115a29e314748b2778748650fa314284b51b23b86d0b933e1fc568b514e2bc3c4a59d61727a8748c11e24046b8578b512ad48be1e28786b8ad1ea3c5251142b4908b90e51ae608f120214e4045a85a8770da255a917c4fca28c516a434514ef12a12e3d49090d16a169421de3a454c7a9452d252d7b196435250a120230478a1eca86c9612023c46087716a1b22e4b08c11e24046b8728a715e3045a87712ad48be09e304629011ae3d43e8538b52543a4909de50877a1ea68b09430a108e5d8792424f48789796921a56cc99252c21423054127a7586c92d2ba0f250c4aa9656c9ea8a2424f487ada27a7a89286092160413c9097213e6b8a194927a7a8b093d2da2542e49593d1d2494789d61e27a88ad68728748b92e6c98950952365085092b13e17c4a9211532fe5bda76047896d21e25650c12a508e51e264d4b21ea28788a127a7aa9ad0965)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 121)).2 (Nat.shiftLeft 1 97)) :=
(br 133
(br 107
(br 147 (k 8 16 0x1362ec8792f121196db853c771420cc4d8bb59c4f84d8990864045485312a2425ccdb96753c6dcc99cb29e6acb19bf27c878771652c610c8795936e61cb3a7645846865282424608bc9652b653c988f227627c448f522e3586593b13e29e07d4b59c2924d44aa7612a6595d262ac84d4549312baa790f0d69e8208a908135e53c625912823954909f0ee19d3b09f32d210a711a23c7289906b0fe4f9010e5086584a917213e59c2586b0de10cad90f12f116338b389f0ea31443cb916d3b03c95227a4a8548791822545a94f07e0f22545a8551fd6713e5083589f22e2847288125e424f560c6148394f06f14b43c3949d94b29e978ee1964f8a084320e0aeb396321e1dc58c879b72ba5b4c39674ec8b4cc83) (br 105 (k 8 17 0x5388913a2e6254a487930227493115302274a10694b445c4a89f13b59ca78aea5e9583c8a70790b69d84092f12a2345d92613e2d52d43412a26a5344f22a4085d16112a614b98b526a29220d4b45c498c788712641c8f0950ba24c20c3684945c9f12b2da1762544f9950ce52cb54bc5742a99514f14211e2855d12a5a84096122e41d153052112d1a728a4393315d1ca60453d1713e9e83b89f1323055909d30227ca48e51822d48ba428084593713e26e2844fa7a1ea978e50b529a16a9787525a65472a42848ac92f2423944c82643688153c9796f21e39429c8792f2de2da761ca1fc5689d08721e459261ca2652d05d284b9) (br 93 (k 8 15 0x5dcb994929e5a49b8a4a5a14e4254b2c6152394284831671424b4b9a669783e8b9a7a22e54c2f93721e4554b2561822a4a78894bc45c609530ea2c622e54d4b23c2f8c1a1e4bc8315d14e25e4b4424549263b8a08cb25aa98968890ea424609164ad332541fc4a8254a12022a54917311e5dc2192632c23c1388b256838b78608a49352d2b1a9e0a118247a968b8a894d29653c4183b94f4cd2f4844b43488ba9658c0fe8b88f29690844909196112968479cb11632c83a422022a52f07707e52cb988b1962e64ac45a0e20e4842a95d3264b52f14d3313c43c978549091530ca4554b24c87) (br 135 (k 8 17 0x4f4e51593325b5492ba2b2604cc96d4b43b87b0b518a2744086122e4245652d26c1eca10a731e26c4a87713212a1dca11611ca1dd3b0b0a7645d5912526a2553d079182254658b085a9ca53c8b60c52c4f4b09690c22543b92d2925b4a5916a990611713a5c8992625442743583d26a3d80f90922e5385688902b94d6dcc78ee2548b95d07b13a304a596d54c52c9b85b64d3d0ad12a544849352ba116494b083394e33222ca99824c4a95648a9262922ca4ec3b8bb83d524a91424d45cce298726a52c4d51514e60c2d4808c11372922b4a79612a5535653302d9520a911e608b92025144e96d1068b84f4bc2a4509452ba1824dc29860ae621264c6089d54c9315d2de27433a5e4cd2b) (k 8 16 0x45cbb8f52fe4ec3b83f99f1713121527a9650caa788a8f52122e44c98727619c3d44089917227d1760cd195320c15c4e8a08c15fc8a8548608891e43593e4983a86b1013463b8838a12b22989f0430ee30eac89d29627c13e6092b13a8393724c2625755318213207a0f25493e1dd0720c2a4ae93118267c53573332152be8b98ee0ce1361bc4c8a912a23c1b8865dd3b1652a65b48a89f24c4543b89325a11e4a8990c12da4555941c2eeac96725a27c29cac9269b9169992f)))))
(br 122 (k 8 18 0x14245c26c4a95a1762850909b31e5bc4f9720f72ec958872a4234b68408a94ac5c8e507524e378358f706b1725487511a274988950be3c49f28c3dc568f11ca598408890fe1bc458570c59512c6b793e27a64cc296f1462d45689947c4f53716508715aa88b54bc234234b48aa21c569660c247c4b93715a2d4c71ca2ce514ac88320e21c568f71662ca5348388726e47d2b1632b24d4a288316616441c8f92f4ac4ac7292f07a56ae21461465bca7897126728598f71161948312f2b42b4418b3235510e558431c258931065097227a2ec2cc63b121464f4a593a2645690726e4bcf134c2b45a90922e3dc29e45c58c34a4e7b8568e51591f4952a4cb) (br 92 (br 98 (k 4 8 0x21e4ac4392120e1325984fa46142214a3) (br 99 (k 7 15 0x6a4b47b915142494184438812b2598d30851ee2241e8990b2518544a4a4a5943487f2fe12c54c598c094526e534a4946878879350961551f2429584b4a59461fc4b84293224634c9589d2762646913b47ce504b08d10a3c84794b0fe4b4f70e511e9087b92114c4d8439211ee9195a2422847b850a4647c9d82a92522a16c7289928c9f) (br 105 (k 8 16 0xb0b0a24c61499915434598b4a2e4dc2cc9b8e920e45c28c748b30fe41c835bc28c5988547c1548f88529a45ca790d4bc908538a111f48442828c839164852b58c28c4c89314e3a413254c9589d2624286124a1028a96622a4949b8b49711825bcb186d116565451374b497a2e2b245d3543c53c8f917115234968851170794d4b79450432ca45d1510a4095a14e02928c47ca719429c9d88227625c5303587952c4295a30a21c4249d9264b41fc1f86d26e16c5114f03a46121e3287f15a1ac930e916c45c3f95b0824dcce90a409321a411f15c9992616c1ac45c9d12f2b469484e5) (k 7 17 0x5725e1ac4f88f14e1e43688d06126613c9b16711527c3694614e2c64ac8a88d27c9090d0970fa234a913128a368a79ca1521ca0ec3e8a90fc3944fb3e144748a71329d83089722e10c17c3789f58c27d3309e4d9231a45989787f1522c21744b0a90a907ab993b43c6548389b1071745389d27c13652cb984f204538599321025484c8a316602c7d394930b30b31323e89d10d2c243c8b92b2a2928174b3514a1)))) (br 77 (k 8 16 0x1ca20c20d6726627c2784f93125629658c14d330869d84f1a4918b304099320e4bc8793e0b69582050f0810f24549f4c42742d5212968492616a26424c8d14522e368b32841b4978e91022424cc2a9450da3948326254c4548489d2424348b8e52ca498729094b44348a86924245ca12ec13a58d0110a28cb292d1121d24b4c112121a28ca109d1ca8498a2b419ca58c50f713b27a4dca5942394c12022ba49cb5a124b4404849591ee5984c8b32565ccb28771594eca58f154c13a304b31212a64dd2323c4dc9892d1272621eecf90710724e4dc5348ca493b27cc7) (br 132 (k 8 19 0x16516a2845d91f0f72a44589d95328258c878952ee53c4584a98f0fe53c4591f59c9b81254f2ee979a6116224c51632824f45fcf72e247c8085688f9712565a9a63052113d15a2b2548b512a16a6997918a728b793124253422d0f1965dc47c968994dc7b8ac94d21e0a6224569610c27b8728b54dcd316323e534bb937242918ac92149cc715329e504b68a924a594594a996124a5989da42152494b288b2425d8c51ca1ee2024ec7b91f48421462912658a29211ee26e3dcdb91f11627c628990f71164dc8f8a691847c2992a484878f72cc0da2a53b25a4c49b92729a24e314b5a1e1524f946638fa15a2cc408a12764947289188b1b448c5993b0e528c990c295325a404b309931c4792110f0e5264458c72d4d30532f64dc938a11ee1ee49c3b8b31ca4199612e2ec879411891324e92f31487) (k 6 13 0x12314622426e22c969592968783a95a3941dcb196d28a28a5d87b27a27652c1dd6314b2c69a83a8c55750f28c9198e3dc1dc2c667d4f0664344187718e918bd8e52cccb))))))
(br 122
(br 101 (k 6 11 0xa59ae2b4bf94708f234a78478bf8d720c918bf89eb2aa989f1532962921ac3eb1a5fc5689f2352109389f18e17d6f2be52c2b4d591b25a908568931d617c939ee408b3) (br 107 (k 7 14 0x2bea995b2e658c418b511616aa78758af176ac83495f1365044f92710eb385a8630c21b4338a71262752f12d26a1744e8a991b2c618c4189516a4089393d2a62bc7584a8332ec4e84092650a422922542964596f02118d5315f24221c8a88913e12a5ac455212b227d6325e54c5790616a12a23d632ca07a23c4585354c53c119151424f4358870a6469760d22349789f1ca2ca27c8b25a19c1a4208872ca5d8af24ca9) (k 8 16 0x4f8eb17653c11e5d84357c57825c7ba5a454be92715b52c8f96109f4f49a906061284ac8568ca97d0ba20c9f26a9084d87f3122844b83693e4087b88111226a9091a5c84f5612b22360e43d95322a9089e9492967b8a59150fa02a1f5a113d296b081ecb6ac65fd210ad5644b8d20d608c4f8a28b910e449021210c241821c3e906274358eb2045308324247c53c8f85d8831633dc2169c3dc5dab228eb98478671063ac8118ca916325a2d458ca4858d5318d372824d45acad88faa622c338278568f6504504bb58d4b08f12a234568810eaac9e205915a504788fe2742a4454409062b47891a1d4b3)))
(br 107
(br 73 (br 144 (k 7 14 0x23c9b9a90f20ec788892022da34c4f8791124058513926e624a095b15e8a8e50af1a6625350a118a2a4b98728c526a40454a9e26eb684554b26e395410f11761f42ecc51caa985d8c532a3952f2041846291512d304579011151e21a4808ad5643148a9015b475) (k 8 15 0xb91522de154c797323c1fc3b85b27c4a83e88f21c27c3f84389f0fe548c11352c2314194b78fe2087d172c08658ae9652a643caf8875245052b07f0c4b2e2650f2deada8a13e11634c729722644e8729730ca5484789d0650fe0dc2089d2a49508a95213a23d4121d4f16529e63c9695d13a29e524a90670ba304514b68ef2baa484385d1de969765cc4b4bc92529e5b4d310d1e22649c8d31724045495e12a04634ca983d0e559496a8a87a5e2c25cc494438e554c9784396106b0f23955325e5c8338eb11e2bc54840a2a1122e45485d082978bb089076104bc92a608c188784a9472723485493e3183044c92a21d810c5534f10d3405590a289d14928aa98a79594d45c4b0945112328e520411a9293505a50872925082a08728a59611e4154ca92a5145345785792a2ec8f13a608b49392b25b4a284e8e50a1575530a293a304d34053d)) (br 105 (k 8 20 0x1952a627ca126a2f25052d163282274a395f2a6838968a14dc2c69a96d52454c56a8a11213a1dc17942142af90e10e254538bb0d689f30a4958106b12a9682ed8f0aa5093a2b54b0bb2ca2ca4b5454bcac8c89792e64dc9e8752da1fc2a83d14e25e2743b87b0fe29c4fb0a2be07a254c18f629208d5315e4bc4f96a26e52c29c9f4d44dc9c9612ba524d698f19552d150a70fe1ec29c9f25e54c204be9490ea454a684fa6a4e8ad3c52105d85528a508b516331e65c4c98b32660c6587f0de30eaf90e041604b493913213e2bca49650ca2656d0cb292595454f460c4d46926e27c32c3489f13a395534842bc3d8cb5650102d91a5343a8408f22ec9089094124a59497853889132ac9811a4484369952ca4f49789511513e4044e8891321a58105b0da2244c83b8995243c965514a1159302254a2a5a6084088d18256497921132132968af05d284b9) (br 65 (br 169 (k 6 13 0x5d8a911b2825b46295e32c5c843c9ca7a514524b68794bca5a9a27246ca280329a41ca48788812ba4e4a398125a2ed5916124aa5ac61422244a9011ca1ca3045a8d28af1e2a48ea15222c814842a4a089b25a32c87) (k 8 16 0x5bc8d95d24e1164bc5db1e18212a2d8b95e456427d872de6648da4229653c3c99921c43c9391b20e25e23c4f8ba16a3043a8811e43045d87d17246cb688db029085a94f21ca110f1765ac8d8b9097ad646c6289f08d9822e84f8f216a1d46b16c1ec9791b2de9095e1022369088908d2422d50118a12a236908872965099616a2244c8b91520f661d670a9484254b591a5040c6458c512a51c9f0ac8c65ac3d89f1dc664b68878c11ec21ca691a6fc5b454a8227c16a1fc2a5410f69085a90e27d812846545240d85b49ca291b2b60fe2daa486b30256db314922a56c9a8449152923954113e1ec18aa49351d5212b2578538728a90a91ca319455044f96b06721e29c4f8f696856d2d1162ec3582089b524ac8af59563)) (k 8 18 0x6089924227c5484e8bb2c613a3042498152c549211a426c358b9121274a58a92de27a22cb0a1e2ed2d06b0f23c45352f172484af12113e1e43690f0fe26c408a91210810f44d87f2eca10bb15e4845090132c13c7889b1d613e1421dc9686296f51c1b936608a90a91211361fca10a9075524508422924b4332ec3c47593921e0c2484a2a922a4808bb22c2a45d8808a112a4087532c5044a8a70ba1bca98771361ec4f88d8c1152b989387511630422c5d8c122a348a90c11521a5410a916a22c9f2a6a48728b526a3ac3c47513e968a484394f25a22c7f0be2423142e8929155249688a94949d4116f2fea98458459532d47b0b511617c9f59cb289387593e254a98bb0670fe2a45d8ee4b55958c63))))
(br 92
(br 98 (k 7 17 0x18111510a459d610a20c3a50f13247c3d98e0fe1bcb898125c48c4191f1de25c9f0b30de978578eb12629c3e92f1123bc4f87592725e24c9d115079246084978b32e251c878b790f13e4bc418a71a52d0ef47c499021ca3bc9930454c938b99d63bc4f8930c10da27c40853106979672842a653c4d96126e27c8f9ca20d21) (br 99 (k 8 16 0x5252b2e62b4928c688313e1a49c9494542844f88d2a62cc4c93a224494449821522645848b182102304c094d13a22c2725790d3125251509b10248cb19452144ace51a42bca9881081214b889c9d6142a288b2340d64d8eb13a22c9f3dc5bc579392924947292d08d15e2747292d26ab196d0a10f62468a8b31531ca26c469ee2bc584578e52754f1351ca939d21ca1ac58c4d91222a22a0d23f8aa394c15642b47b88934a6548a94906b29220c7b88922a1065248f91a1ca2bca488d22adf93e1ca4b48f94954d21) (k 8 20 0x14e10c2045487d11a4851524a13ea28b19651ca4aca28959450fd1f1452841b427c8d0ba0d24495e13e20c509231232bc7293622a484ac89d24a0fa0244ea8a4983f86d13219c318510ba49427c9309f24a8f96616629cc69230aa2845789314b28a604918b349431e4bc58ca98e925ea49374941261188b5152b1732b254c5f54928a4b5470a915e2644847d0af25e7b8a7394eb11b1ee2bc7284eaa625a47cb33bc0f4568791660f20b23f83c88310e5948794e2b4690a392e5c48783c89721e24c591062b48d0b31ec394a492d1669787487b1662641a43d9d61ee29d7115a11651c1e9a926a5c43d93925a2b4728b313a14e2cc4e9d6b08c211a43c174368992cc1d2514439634d48a81fc5928e43c4390a4094225a14e1321a43c94224c8fa561ee3a547125126284968aca8a4bd0f304454a989c94b2e25652f484d3)))
(br 117
(br 101 (k 7 13 0x12315e10a2549f0a7a2a1449396d2be2153918a15f0fa494e50930f62348f03e9212548a93e13e578a788112a57c9c88f15e2be31c448af27ca108915f2745798a1ca1d4b53a43dc7287b8951ca2744097624a564ca88120e224630bb11a51c2f8349ca1425649093e4985782e9763225e4e52b22545ccd095f13e90a462cca9) (br 84 (k 6 8 0xf227c5648d9450942bc928b328a3282486531e4ac950f70821f4b084a96124ce511517613a0a65d883ac6224630bb0c625450a462ccc7) (br 96 (br 87 (k 6 11 0x7b92b0fe0ea5743499f1ee484bb1e22ba4844688f06718a4d88b0fe0f711ea292d2425d8f148c2d43689912a3c44590d2364ac93) (br 150 (k 6 12 0x4a8752b249ca58539471950ea594f114749c9f0a70204b0a9e27c9792658c53a9649ce512f09f1262243a8a71422e83a84b254bb) (k 8 15 0x5a8352e23942ec7d0e55641045d89f2b21f8728b51ee6043e83388f16a3c4e9082ae8408e55148d8468a70750f22553d1322824345643d13d57c8393e3c4254868e531ea3852c5991b6044ea56b983a8d30aa56418c2d89b1666056314f2fe24d5d24225e57c2797d296a292714f11b2bab18b78fa1363145389318924a26c7d236de8a991b2ba5049284e8b51d24fb022fa5741188b5152b07534a624a083d95d27a6051b24ea383b89512128aa984789f075224932ed4908924a2ec4e85d28a3143c45d8c084a2e62a8318790ce58c9198a368be87798a0e8a38b89473dcae9274349082f84b13e24c3dd251255cc655652342349789f14549424cc516a4c87b92708258c3c92b12f3147492116a2c61e4b98e924a074908556542749299529a574908b312a31c7d1d4a1))) (k 8 16 0x2ca27c5244a89249457c3f92f0752928a94725a27c7293a292584189950ca5c4288751325a95916310e53ca98b308d282338b68ea0ea1125b4d32e60ea9193e22a5945a8959530ea5b41d43c93e508b3524204a083a9412752d14113a5798e1616244b55325e1d42bc4c89d0931320ce1b413c6908240b02a09393144542bcc725a3149c848d1512a2cc524b093d04f88d454b68754e4d318a50a4228a24a24a7489524257c979390b1912a793e29e54c29ca682d27c4dd4b28aa38254b685527c9793a0f221c4d8a2a723a4908bfa2a1424e45789f2d4c712d2925641fcb194f19c29e5ccb2ab2284a296d4e45998a788c28b1a924b4838c512615e28a504448b560c5c4a383d282a9854c3a86918d632460b1a965085096a6388d3c4bb))))
(br 147 (br 87 (k 8 19 0x14d272504db89f09f1826bc1a48f22c4043c96b15a27cc696312a4d89e8a906623cac9010d621c909760ca2143a8b51bb2f25144e8b99591a4a908d2ca5049c88712a509963dc514a4896ac62823047287b11a4544a8c507b2ca3155d1520a616c6285d15d0ba2a462886b78b591b14158c7f53c56448cc9ade2b4908b788d0eaaf86b236d782a4609595943d8b19152355b12307f39423cb398f2be46c524b2875505633dc2549091b16129a56cb5ac627a9187292f1521367b8d227a3a83a98a5d856c5d94211a484a932c83) (k 7 17 0x629410be23d2d236234728359b306f11eadac64181d44196b1ca1e222d634b451c909421161ed5f48c2a45092d2cc48c5052d123404448c52ec7b8bf88d8c751c358a71162ec599964bc514b59ab2f6202395630b31592ca48450ac61d2394b29150e513c47b062194b0e503d93e43c830c528a6745ccb696329a9695910a91a8e1ac5945a9452025cc1b45a942394f70a121a18a378850b60fcb18208832ca4b5232ec9b)) (br 162 (k 7 21 0xa99232823c45641e449a0248cc507929a58c4987d11228224cf714d2a69798210e5647b88932c4bc4a90113a1bc298ad2b26985041c81f9490da3bc5d1ee418ac8f723e53d230390770221945d1ee3f87b11613454cad8f108246c930049ee1e44985e1ee54c3dd235342b49e8f70831522543d9411e24498e2741e4cb13d2b216b4bcaf9632b254ca09e26991a1e226c7b90113a1ac4988f97112658c2844f8952828089d34c99) (br 76 (k 6 10 0x11b2c63bc9188b13d1d24548089d0fe3dc8d98e0d25049e92f2b222a3c42d5590d22022d4b68691d44e8b624cd3) (br 58 (k 7 14 0x2426cc978931a625458c278d30f62ec20cc506927a48c6992113e1dc4aa025083e8a109523c31c8b0f71ec8a8a091525a43c0d256ccf9765746391554c254aeac641822c4f08f2ec8aa4624cc108d0c52829092f18222a2d4629412ca4bc31487901654608d225a4546290f11521e2ec6296525e608b5564f1) (br 70 (k 7 16 0x4549095913d24247c3f93e4ac7290f1592a6604b18f107221e58d95163594504e5034921504aea2a418729152c648477a4609523c8687282d22a7b9261d22842547b88f1420ca448508891ca1355320c5748a89d1424047291b48ccb0219592a4b085d0e52c6608f115d21e46c9096327212a7891212b2244ea466388d8499d210a5648a9653c4202448792742ec2743f8872724845da2a0ee044368a99951151047f25460485284d3) (k 8 18 0x3149c8de96d75c8a88a87b0c543c72ab62422a47b9164345044a92d2720ec4046295931c57c9094122a4b49c9ee18227ab28f113e8784a8f70fe4856f0bb032224a69211ca4e44289510f272788ad1651ca21c4a952a98508f70fe1e4548728c70a93dcc10873156320c4dc729710952e24dca08e54849691518924225420d712824b51b2560f63063f9992da5044e8bb2ceb1a461ca2d46289d1d23bc9313522a394c78950e50fe5954107a07a1243c8a08a09d21e49d10a8084e94107f484808bb25e20276c2a92f2de3a4c187910e47c952841dc908890fe04397627c8f92a4e8853c4d3)))))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 121 closedC2_1 (br 97 (br 133 closedC2_2 closedC2_3) closedC2_4))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h136) h115)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h136 : c 136 = false := hFq (136, false) (by simp)
    have h148 : c 148 = true := hFq (148, true) (by simp)
    have h109 : c 109 = false := hFq (109, false) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h103 : c 103 = false := hFq (103, false) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h148)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h130) h136) h109) h115) h103)
    exact closedC2 c hn f1 f2

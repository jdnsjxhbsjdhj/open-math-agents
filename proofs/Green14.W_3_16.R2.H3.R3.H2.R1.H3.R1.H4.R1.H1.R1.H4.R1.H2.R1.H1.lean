import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H2.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 84), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85))
set_option maxHeartbeats 0 in
theorem closedC1 : ClosedState 238 rootC1 :=
(br 148
(br 152
(br 182 (k 7 13 0xa99472be22c8787b95d21e868679053263ac5aa7e2cc2cc4b8b536c4bc9b0b90cf35c64c5b8c72ec51c868d70679aeb9b2e27c36ca196328e4d86d8b72a611451ac27389587112b51ccb93721e3dc43d3f2b68f8428bb146254758730ee1ec174999412a650c51ac2414cb) (k 8 16 0x12b14f43c43c959164ec4348798b1762cd8f09595f43c459370b3116a0b4213e6cc9d8da25e28c3685988b25643da10af97627c9f8af8d717c8788b63c6f11f27632c598c75ac43c20c31c35c432f620a9e1dc4eccc9a123e9581198f2820ee184af973256104178b24685cc6b89f1ee12635cb8a9e4ac591b42cc9585d90f2562c643c958a2e28b92c24296e2b65044dcc59793365fcf748c1cc24c6b849ba6a789b14e4ac39c6b89f25643c2d86b0fe24c27c9387398e1fc5390f0f46d0ca6d8af84b9b627e29e6d9ce1ce2cca38c9a7e4bcf50a59632a64fd7311b27e7a99621e4fc5ba3e2964bc22c53c97aa656cbd8c736c1e89787129e22d3f5e447c7393f2d648c638cb0b72e6654658e733a5ad4b06d0a2184bd8a72566dabaa28b5))
(br 96
(br 143 (k 6 12 0x29e1ed7908242c44831c3893e224e712613e2ccbb0830710ce7390f1262dc978389763485d99d2da1ec4f8b72565c82cc519851269d92f2962eceb) (k 8 20 0x5195f1926d90d29e2ec28a50ca595f27e6b90714e1dc331d627e52c36d0722c41c7b8a09614aca296e2cc51ca786d8691762dd4514b0d2868b343c2164cc4cca9a1a28a4fd4335c04cae86b2de2ec758858b795f36c978a71767b8662cc458958a59532e24acb69414bc7b96e0db256a595925e51420c5188914e9f85383592f2dc5d8db1a459a1eb293714716152c5952f087a5e5aca588b14651c4bca988b27c4ca7e42c16c22ca792626425ca392741c28c4c87b16627d0f10b2dcdb05f21e1462249f2162dc4c98e2ca5843886518a07a4a8b32ed2d15f11e106348890b627e43495a4642c8789f03d0a216c208c90f72e425629ca59472b2b08d2254b707b16e49c9790f2cc3dc4483992d12e31c4c93649c3490f16e6da7613e4dc648459471922644684c92a2b659d2f35c1164e8a31262de29e5855d22427c838e61ee24c388d26d8254829d656c9b86931c324499662ece7))
(br 160
(br 176 (k 8 18 0x4ec448e733a28cc88b894b27219259c738eb1362dd3324e63c4ac5d94b1ae234498b719e1ae7b87b92b04c93ae62664ac50d271ee4b86d92b18e49c678d6b28c686b98d6d435cb78db17652cb885d8a36349caca9685d89d0da2144b41f85f09f25a33cd712ec981844299233c8b0852dc16c7386d10a1ee1ac4e89310e18a31c4e9ae56d930a39272f658cc50c226c289162dcdb0852b635c45946b687b95319e2dc5192330652c31c3dc639272de6d893b0652d3b2ce29622435c9389f29628c9b98a34275420995214cb0b308a3243286139d5d) (br 68 (k 7 14 0xa597f0d724e31c58d5b4fcc689d8852c64fc63a560e711a134d72f62ec35c9993f18a31d2b1bd0db0ca0294b71450ca7b1ace85b8870d618e4fc2532a1749685931a868c694b1372dc4b8c52ca20e56cbf98d33a2dc27657d8d33a86886aca638db23651d810b9a5663c51c5dab628e256499814dc1944a8872e623495820aca2ca6293b0f728e234c70512e6214b74355d) (br 44 (k 8 14 0x6d88b2ce414a192b2ba29e4fcc992b63446c968b312324e6d882aba20eb3b022ba6344b49fb120826244594316eb992b7044bc938cf1ae3ac3dc6d8cf2a61f8b89632728291b11b0e635c978828532a631d731b627e31c9da9ead818a1f91b20aa7a862c64b4b898d2a6654a28a994531c32659d6d4fc8da0e13f23657ca292f10ab28c71530f727e2cc63aca9da56c884ad5d1ae6346049513329659c14436abae692f1332ce48d6d12f24631a6049189192f1ae29ae625e4fcc0a0e2da20c4a8a727631d2b6450d) (br 56 (k 8 18 0xf718a33c4f90509b18a6d8678cb31c598bb19d2e61ec4f8871365955d0bb0c509f2ca1bc6b9762cc678e74bc604ae8e752d0d18f16658ca99332462a6a19bb09f19e24c5da9e20a9b84f9632462cca38bb0c928e58c57d6530286886a864ddbf17c27c5d8cf10d28ea588384999226cdb20a2cc8b17f0bb2662feb28a7907514e708392f27c9392328e20c6389b1ee39c5d8b34b43dc5d89d12e25439996b381767b92f2ce25d6516631d2b0c515d18a27c4e86b31c1cccb16633d3b) (k 8 17 0x5d8628c71ee4bc2f8cf176c9897ace1ae5b93b12f2764b45156741c36c598bb19e25e4e4a98cf4ec41c5d92359d5b0c512e4b46588393b29e32cc750c3dc5b8bb29626c3dcc08832729d92312f27e324c08d741d0d05b8db27e2ed651662146385145395f1d64bc598b72c6b2a76958648bb1632a641c41d2d26c2c64fd930ce2dd732560da25624c97a8a28617c2ec9992f196b38b7256b68b393b28e4acc6b3ab88dd8b30970bb59c5b9ce2ce2145b9961271d608d3253f6753b575c1)))))
(br 56 (br 176 (br 149 (k 5 9 0x1723245d817c7b9b62ec42aca2cc6385ccb29b62cd3b) (br 182 (k 7 15 0xd998f2be51c118c91362d44dccf19628e28e5a93305d13e2ecc943450c9f94721e574c70628cf21e0fe324499ee21c27c314871ee4b899a8e9fab20d617cb28e70fe0e620c4293f14310a499961332864988313a26650c9f28e21c17c8384128620e50c20933084a392725cc51361ee4fc6292d28e43cc708718d1ac1096a2ccdb) (k 8 16 0x439430db10e50c972e61ac50c1098f1925cc679230cb27e4cc9d8b56350d09d9b663c50c398831663dc871765cc91a5a0694ed5d0cb27633c5a84f95f16a48c858690de39d3f10f1ee27c27c4d8d70deae94705f09f196324938e61a4c51662d4db13b1ee1fc878ac93b314458b919e2cc2d4658cf27c7919421c498a19331262d44393b6542d44ed4b18a43c5ed271661962a66ba1a27643cb89532f663aca03f93e48cc717224c598cb1765cc17c4b8b906392e2ec87246278658bb1952d0b318e51d5d60c5644386495b286192868cf18eb287b8db29632c4194f21a2e263c6da1e9686d96608a1945994b1d65cc658db5747b))) (k 8 17 0x14f20e32635c4d8e720e3d49728e4142be9f9534cc5d86596716708c24c5d93351c2ec6b8f532665c459671364cd531731b632c638bb50c24c978b30b365c5d8f50cb18e59c7b8bb41c4fc658b32968fab29682962e4d720a39c658b324c52c4f88725e26c5991b20a648828f7192a9846c82992638359052e61ce3dc5a8638399664cccf89b16a4b9052e6a78a993b0a639c9f8bf92f53c7aab66daca20a50ca789d91f29e324a3ace19e31cb30325914144149794313d3f51424cb994528e4bc5946598328e1ed5b17f3268f86d8d709e1ec33cb330609520a1926d9471943dab61ee64cc19052be4bca594747d9d0f720e12a54cb595f19e27cac99647c9794528e6056d57452cc996f27e4bc878f513b10626c7b9b62ec5991f0872a658c6485d23e1bcc70bb2ce1ea2cc5db4a4142544eb22a28b991f16631c53d3b28e1763dca78db28eb6aba2d52b)) (k 8 19 0x29e4ac594b698e2ec134658b69722da3b92b1e435c5b9332963ac9f8b91761164ed2b13b43429cc187b1962dd2d224134659921b642c448cf0b319e3b84acc09852dc678d220e43c398d71d612e2961e96e33c5992630625c5c8b316e29c16631c53b262e45bada7a88790717233c36cb30d64352d1b450c7b8a992b25aa582cd0f1ee4ac6b92e12750cb692d296358b893f1263245d92b51c9d08f2160ee0cd9308613c3f84b2763ac4583b88f28c1dc478251d63683387f0be33c539722cc1cc498eb17233c4b8678da2247b1761462e4678891bc650eb19e4fc738bb0d70e64aca30890d625c5990e20c59c194338cf26e41ce70bb16e2cc935744fc419332a64ac4984390708224d5d6348d)))))
(br 152
(br 188 (k 8 16 0x16e0c21accf28ea597511f0ee26cba95d44c4fc2699507233c4cca291f296a39494b42dc4a9750be3dce713a4348d8c78f723e19c5b8db19e21633c5b8db514a487b8cf1ce5248fada16654ca495b0e20cf10e24d5b1ea16629d1f46c24c868db1662ec67a1ebe97515f0cf2b63dd571ce3d5954bc3dc6d9393125ecca9431612da47c869472f623e4dc7b9395755f18b2c644c51c5d961434a794518b5749999e9185d85910611648c998638bb1a23dc4d9062fa2cc73a72a989f2ea36c176234498b73444f97152505) (br 90 (k 0 0 0x0) (br 78 (k 8 18 0x1452c216e2cc9f8c706310e10e4fd471327ba5632ca586396b28e9391f13f28e1b65c46896128a4fca3b2a8986394b23e44c4189987322629cbe9b69d9410b70cb1662d66a4c4859afa18e51d4517c9d8b747c33c4f8b71b68986d93f49d052da15f35a6851314735e1ec4f8f72ae828598c118e32cdb2760962648f84d98e2cd2b48c8d85991f19e31e5d8b7059ab66649c85993949d4914950447cbe94116e36c7a9495143dcaf859aae52457c598cf2922dd1f5b52f) (k 7 17 0x17114b23e5d4738a192b57c4ac8f9451cea98958ba8bb1ee56ca5a5a31ca2a8e28e31ca29530f721e958a3a4ebe89588f95f2a6a2b12858c08912c24dc4ac4c8cf5149c87b8cb1b61d636c938e71eec189919ebea4617639c8f8b719e0be50d750e71ea33c36c9596b5d5452da2e24e456c5b9472a64dcb69a92728f99d28a39c2ccf55f52f1272462fa36d2f12225a95a821225142451319620c6d9390bb18e49c858a29571ee8fa5639d05))))
(br 156
(br 104 (k 7 15 0x1760ce27c20cbb136274c726649c1ec7589f1362742b25f4ae9d13062555f2ecf704197630e24c449722cc9996e17626c499ad3725f4c393709b30e2455928a1ee26c5da266787a8c91962748984ea462d45987f1266d8ad89723e63c6e4649a5744d48cf14f2da754a28d2a5a1343dc878bb06f12623432ab6b286793ab88878b316e36c9d848b5233d7d2b29790d) (br 72 (k 7 15 0x3d44cd2b21a2464bc9990d2ec5c89199647c32c5d895a3ec68cf04c94113e5386909f43c8986449927629e4aca48bb19e438c88853249ba5e1ee32c9b92f1d62ec8f8cf12a9185d8cf2928298a2d4174168952b227e36c4fcbe8208cf084850c2254c517d23e4ec918f718a1841686d2e45a89185119e54c9593b0cf24e1941892d1ce1755958419e0848520a254328bb1cea09122e63d48994f2925f48f8e71120e4b09891612662ec8fa4643579) (k 8 16 0xd249c6498a51c998999ce434d0913051d670d66b47babe31a5549586b60c4fccf12b1464cca386b1b6bea460c74ec5d8b728e2f64fce71ae4bc2dc679331ae3dd1312f0eb2645b8731654ec4bccf48c2ecae97d3426345f426baa39d0d1531ee31c33cc09612264dc99a1a25e3dc5d947266938b292d2669589d8bb12f33c32c5d92f16e75a46308ad8cf2664ac39d0d0f7176434898ad87f13a1cc1accf48d610e70891ce274c71ae2ec65839cbb196ad86393f2de1bc44cad92f48ccf644515045a91f)))
(br 164
(br 130 (k 8 17 0xa792b18e1964e8c50a712b196b28b318e3022dc959472744112f27e4ac638959c92aa67422a8228e53c41b020e44dc3acb7224810338770e61a4bb12e2dc598cb1064ac639a218e1b631cd118a8589f13f35e60c9993b0c74ac1c8b717d2ce4cca389f18e2dd790978cf28e4dc0e99b26659cbb27619e2ecb7196448c78cb2b62dc6144f8bb0a25549bb020e4449023151f19125646ca283587f724644850ca27e4ac24c109a2214168652e44a86d06523e5c4b388b1766293b1d636c91) (br 141 (k 7 12 0x282214488c517210e3044c8971723785c8c118a12b21c60976538930872822246bc9989d35c7595f2dc1332a656d4727e4985b86894732624c772825d8b333c56c678b51720d21cc9382889d35c4c98226c488518890ba1e4af8cf30225448a8e13710e2752f14b146608a395f2dc63927504e7) (br 134 (k 5 9 0x12216c438b31ce4ccc08c89751ce134c096118296979) (br 143 (k 7 12 0x17cb385ba7651c58c9695b07ac6813cab89a1a432c59a9e2169593a2fa10e4e94704d29e26e49c9d25a85b021ee2cc4a89d0a327ca38758e74bc254638b342c4ac2dcaf8a25d9822ba59ca390726613e5e45d97128e55cb714b26625ca395733c598518730f64ac2245d8393065b93b19e859a22ba564838859a219e10a574bb196216ac8b50cf0ca2d47586d216689125c442c6793b1d632c4a8f731491) (k 8 16 0x5d83188d29e224d711657c9d8b307b31c4ec4496e25e55c969850a7b064bd6507916631c9d16f2ca28c598c72be4fc31c538890c657c599b6b08af93b1162fa584d095f224c120427621cb713a2cc66cc734436c329610bb1463446d8c52245a92212207b2ee9588716f29e2dc6bab2c183d86f1b61fc458730db1962446094e0b2638d757c3d4a38a314e31c4b4a3ab22045a8b31224c8594af97624421c4a8db1964cc5ba822fa5844c9652864cd4739c322b286ba823444885b9471ce50c4d8b31a22862cda721c204468e71b651c4e8858731461826d98a2d4599321ea35c6290b0a35cd5f4bc4cc3146085c89d39c5393e39e18c858b34ac2143490b16a344738b924497a76938cf)))))
(br 160 (k 8 17 0xb328e28e4983b8c928eab84f94705dae64995744c1c4438c116f29664cac97610e3147b93333c564b696e2cd2d27622646c51cb399e2cd3f0bb18a2142ec5bae646c758b3276959270af83513a324658b73dc609331432de2cc99a5e51c8989336c18e2ec65a4e54c31c6595346c9782993b12a46c4992f4ad051072c633ca39891664ec638b713f13f19e97882a6654d1b1b618227c4d93316e2cc638bb49ce70488950be1fc979ee16e36c73a6632c3dd5b0c885b13a428c1192136738eb12b2da29c2d92d0713144e98e2cc9905f12d1ce3ac0ca2589b12a4acc73dcad858cc9a7e26cab97f31e23c9395b20e4353316e9d8a989f18e3dc9f8c51160f731c4090d0d64bc44c6389d2eca993625e488b733d23) (br 150 (br 151 (k 7 15 0x868db16a2ec434685c90972ae26cb6aca36cd10c527643c5d8d1342704c10cf13643c518a78392da194429762cc194ab96d0976456710f4fc0678725d8611726892216e39cc11b6bc88109999d28e4ed732f26a4688f516719e838c78bb50c5b8b98b327e36cab8b396d2ae5b8d744c33ca994b28e25c518f716e2ccb68e747d71) (br 145 (k 6 14 0x6da864aca28998998b71ce29d671ee14e3dc408934fc584598b72de5d4a29910b728eb294f32a95a7613e2ec8984fac22262ecc09472044899e12a20e6d8e713e204678679222d499) (k 8 18 0x244b2957266b08d107ba6634462ab618b28ab895941c31456c999594fd4f0c716e28c4a84989113e304c54ac51c51d3f21e93899a260bb12a878971612d655c655452ca5c42ec6b88750ca393b06bac22ec1ee0ac43976408c154cc712207e5cc4588316644c8f8911761366e49989bb2a26eac93b59c276564cfa1e47d71028cc711659c5b90e4ed473444cc6886310e56cb091324e52ca19b618e2046286119e36c5943493b12621c3d4388930d221d591b6b086d98234432c29c5a9b6204910d119629c8991f20c47d474fc28e264f726e49cc18b30b331c5b85b8c71460b35856719d18328a28caaac2998498bb10258cb0a8618a554caa6e2ae54c638b34ed0f09b16649c53887ad651c2cca393b31d3f09d08762451cbb47d2b42c59cba94b1064fc488538bb2a62dc67a8e27e47c598c7176938b1947434e7))) (br 176 (k 5 11 0x36c9d8e719e27651d131469f8628d08cf226caaba9188704987735c9b93f18e21e36d3b24652d2b) (br 104 (k 7 14 0x5c44d88516e43c5983882fab209ab88b72562742dc4a8851122757312b0122743888559487976256594599d60b7224bc89d1761222ec46d2f33c4ecc1a6691831c2e4368c716e1caf22140e4308691961b4638978610da67aca0e62e42dc8512a1b465912828db) (k 8 22 0x314a984a89d20a52d2b11b2464ac45885a269f88790527648c7391336c48c6d8598bb1ae6289f831a464cc97acaac89193725e2ce54c6d94325e8293f5e426c598a31764fc538b718e1b69d90726651c4ed1320a39c6143153b2665543ac739336a49fa3e11f39d1b0b71b61fc39c7a8a98db59436c5998aba93f2f29784d97310f4eca79330cf13e51c6593b13b22642d3323619e55d2f4fc42ca393b0871ce8d90f2866386b90f1661364cc5d91f1662d651cb289d31d0b20a958e22761ae4bc4d8f528e31c95b5218e39c828e225e2e4738f52da4144cc739051164eb4212b0e71c433c6117217482ada135652057112f20a19e658e71ae18a32cad9b64ac5d8518b917647c828cf26639c6582e91f19e32c5daf22544ac349070ee4eca38cf23e32c8988f87b254c55c491)))))))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 132), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 84))
set_option maxHeartbeats 0 in
theorem closedC2 : ClosedState 238 rootC2 :=
(br 104
(br 130
(br 198 (k 0 0 0x0) (br 103 (k 6 14 0x4d85911a144444a284f5941288d94d28a154429120e4308d095128a2a2564564895244bc3b97322648c9b072184911ee4fc5b8c7) (k 8 20 0x4bc58c91a6e1cc4389726628e4c43a87310e25d990510aa234b887d1020f44a8a8a623282d84b12611c3f82494725c5c4d0975137342564a389352475133133564a99232249109714b51cb3a5649c5244884689512243897098aa644c519832c63f93f07924c9398610e194618c932c3d84ad4922621c8881c88906224c428612165453707513e54443a3e26e608c90bb0bb2de25d2b2ae12e9d80e54b236534ab95114b42c64a5e618a889719221c8f99649cb71b626e4ac0a82b03e8674dca2abe0be324318934bc4dcae9451734bcb592b28c858b69832a64ac4ad3148c938b89792625241c88d1122544f84a84325c5d8c114f2ca554b78c142c5fc978aca3e554bc9312a2534b3a4649cb70b710a42ca4897122324939b6146659ee12e0e43090b1a710225c4d951072184349272ec11e17cbb13e5185b87f0ea2cc85982324c7)))
(br 133
(br 103 (k 6 12 0x3dc47d2d29e48c999370772220462143b8c321c479234bc44c8882b90e31c3d88b11e0e69196a25e2ec8988b18e5988889111116630c9d27e55c1d4c72024d8b7) (br 123 (k 7 16 0x939ea5346584988f10e4bd2d0c711ea48959492ce4b44b4a7a1e23c18ca49672564882f88f0a24a94629e524278939653023d48992d21c6388f26c5242148992725a2628790e0fc5248f12f0fe28c499b614643c499962926396a1ea2ec498db292608c907518e1ea4eca321e24e4c434875304478418932464b44791309b0b65196a324b712704e43c7a88f2be30259ca489b2de52c938c92dcb9) (k 8 17 0x4b4a492b0ea0b42548707a92353426c4a90e9b84a83909b10e60ca32569389587547c1dc49c9511a21c18228d2f2ae23c9b30c5984a8c125a0ea5c48092b4bc479b632c4ac3992727e26c3f88f0ea2cc8089892d16e0a22225d93b28c9512d12d2ec919110c224e32c6051f0fec196f10144c9d1920ea5bc3d93111e4fc44c3d88f2749596a638910cb1b644432c9b8db4b432c5d85a93f18632c9ba625449d06194655c9524e26221c64951093ace5bca893a276564439662d4c70790fa2349594f2b2614a895d12a54c3a88f2dd0f)))
(br 136
(br 103 (k 8 17 0xe6554124c688709a0e4aa8fa2141f41c87b0e63c8b290210e1e49f93913e1cc930e21a44483e96729228e1f45b93327620d2f29e1025244fc930e64387125c46c9689d93725a4fcb390e12643c98a5e1264c5130408c321e9791b26226e31c8da26598a393323e03243cbe94f4c44bc89a5a55410e56d2f236a48392ec9d0b31161f4388250850fa4988f0722044489794f0e609a4392e4c421c4b8850854e4969311332724c496a9628e24d132ecb9) (k 8 17 0x27621c51c51d2f0ee25c09e51d7913a988b59470ee25d392664dcbb0770c61922544e90e4ecc30f626e30c328b32aa1eccb04b2d647cae9531532624e44792b266978a393327c27c5d99615d2a6439832722aa60c21c598b91769c95947cc307d36d0f12b0a248c5184a90e44c524ac9392ca574ca92d10e978bc84aa5a46c979372ba878c909f18224c9d8cb0ea2245648999518d1822244389712a292554608b54c49ca565d95747c26c5ec9c92d4bc1ac2544da5e564898ea29e5b49c9532b24b412ca78a343c8fae257c2245a9962e49da6636cb712d146564648b513a44c2d43f8c31662745d85d8b716625c224a32b21761462ed5d25539069182184c18b314620421c8993a2d53147cc7))
(br 145 (br 103 (k 6 11 0x25e1248989788526e44c9b1661ee59c54d2d19626e3dc9b2445b87b88b0e62cc3491b2d46388d87913928e4c4a282998e898731166244b4c390726e2d4a993f3dc9d) (k 8 19 0x13a4043a8b31964dc534c89872b24e4a389baa64acb38b3a665d8998a286921a3256514d4b44b5271ea30659d3713312a4ac51a3e2be5448093b23e618cb2dc6d83a9512c61829988b24e2d45145a88f2748d8db41c2dc9c8b50c312a23c4f8b52744b4ac8c194644cbb13616a564af8af9830ea55c9521a8098e2f25449c9451453d4c0965163272594a290154cb38db84d13a684a292b1675945720e256684a9a5a31a2241d4c12ca28c6489b09523e4b56716b54c771450ea20ca990723c49c3e9992da1ec458c395f23eb384a97f1164bd2b07d1361a4649763424acbc9532620f49398225a1a4b52dc9f8518730ee6844a9071822dc26c4c4c127e2753b06f16e4ed2d2ae1761f43496a6383d95b25e1a4408a32620ae26c5a8692dc4789895724e608c936cf7)) (br 109 (k 7 15 0x12d0910d254465a1e52c0fa164a31221d431a4e24e0be49d2b0a324e22c9692a13cab96e28a16c4990d29a4c4c115f13a43c2544e8911822cd2d126998c92262c621c4e8c91664e48990d29a525011861464e49988525a324618a68a32725244296e2d44992720e1264b44295129a52451c8693125a4ed2714526255ca489b0d224cc111e0952e64cc4f8a343c4e5271ea5b8c93dd2f) (br 103 (k 7 17 0x4cc408c325a24c51c4b8932a653cbd84ba6609e4e4968572668990f24424c4288992d2449b16e112214878913dcab8b290f25a434a48428772924182791321a0fe5653327e52c7b9262ae4e44f8bb2ce14c9990d09da725449b93143c972365a89b89f07213c4788d13615c10a1fc8709e10e4996a2dcb317310a4b41c41c8c3081071234912d68f82052d2a25cc98a1e46c5aca388f11320c5c41e448ab6498712d443c4293906621e3c84f2cc9d) (br 123 (k 8 15 0x524a682588513a468870e22e256cbd92b09107e4ad5129e534a303a9264ac438cf8872d4a78a293aa983a83311e0be2746f5cc64c9593129a86850c2755309f14660cc797b6ccc59774b50f14937e5cca187749c1d43e9710790fa2145a93e4e464895051276224bd901139192404bd87221c4e41ac4285a912be9734aca30b513e28c9597655c4e4808892ca4b4a6a1a1314ecbc96d10e5945a95709daee214bf9730c627ca31764b50f14d1834b48696d0b62149d89d95921a9993149cb7) (br 117 (k 6 15 0x1595f0662ee8986311306624cd395f4cca381c88f09a2745c4a494d2ec24c9d97213a13c3fabe6182784eb064ac1260e4791021d45a9591464b87710e5983a83a8b513a9988715128a64c4984f165274c341c4d91b) (k 8 16 0x16b12e3360fc4b94d24c64c12c9ba965bcb317110e6bc9597b29e5bd530872a653c574a9ade4b49ca260ce44c288a992d534d395f4cc51c89895945594a886088d14657c24d711472662d54d1332025ccafa4e21d4908994d4cd2d0892be254228c90d20ce25c348874ad1f2dc514b992d29a09a5943a8b512d35ea68b74cc438318b729a8684e90d2b693a0e19221cac8c1881256575450d22ce564b8828cc1a8e5649b939102ad9334b498a1e1462924092b2ba5acac89d1920b89a95249588161ca992e09a62c2887551c2543787916b02a44ca58ee57c23ade09528c2149c93112a236a492d12b10a52d1f2a25d8a48a319249c9d95717d28a0c20c41c8932b24a90d305012dc25c27442a5a0fc2d8692024c50f0a29710ea1a4a8a1e4fc93a0e56cc3)))))))))
(br 109
(br 91
(br 96 (k 8 17 0x28d2b0a641cc094b2660d6274839334bc4792318614131469851a0209e4049b18616626c2ccc555c405491dc134b89332921644084d85b2528581849d12e62a5a2163143f8a32661460c4b68c312a4c4ac92d43caa8ae9ae31d110890a32742746712e27648ca294155448c5983d25e25d0122222214cb09062c22529391126212a8588335c839ce1ae4ec318c30ae08c4449583187f0ee15c4f186a588798509a35c4c47d0823143b88928a1143dc811844c4968772529381f88320218620c7508311e39c8892d18c1d43e89d4a49711324e48c8586f22224e35d2f14b07a25c8f26c69) (br 150 (k 0 0 0x0) (br 128 (k 6 15 0x1a43b8871ae06b43ca3886a5e4cc8995724631c7390252443c8992f29a35c438288695142526b8870aa10e4a59916439c4d8870ee2aa3492a52435242c978ab97b4c499a1e32c7394112f0fe4cc42a4622c899024e8c5) (k 8 17 0xd7216544c89811ee2526143b8d719651441443aa2369990b225e4a44284509e10e35c5112ea084b99929612ea0873951414d69021ce18cd094d25e1ae64431a821ae4ac8292f42ca8a920d625c4090510e4e4898c71ce52443c2889b216be9554443d4a58d31461e417c7b8d32143095915d0c21440fc3789f1ea4d89d030841274899ae24e0de659470ee43a820c620c698c721629c35c4d93a0c4614612043487a90b21e31caa89d4449506f12e32c31c254524cb27432ca4aa2288518512823086914b10e58c8597b2ce524918b98972669784f84397d43ca09392aa2549d18e8898a29a4cc918452165244e8228c2a1643c919294442c89d90f2264aca892325e1ae55511204b5))))
(br 89
(k 7 16 0x808b513a42c3688089d23c4f8a787726623c4f897a024091114508a4a42650d05b25444c9494f2164cc3285323c4a4aa90d12f0b68089f11e14cc3304252609392564cc939921922344a89718224e444208998972b6585291ea26ca890b274979391261921822544c88513a1dd2319621c4d90d404e70e725623c4e8c316a34ca7)
(br 90 (br 83 (k 7 16 0x52cc8a5e4ac9c94d21614325e31a4e31a5e49ca4612e0cc104e727227e4bd0b1a6888a49112de4e48684290d48c5c4a4822a882149ca466448890b14954448d790e42c84ac3b8c62e2444408ea21c4cc9f2744cc4392b07f25e868590d70c61d48692b2a24bc9190221639caa9390fe31c91a2244929) (k 8 17 0x6b8448e71964b89d92325a4446590f28c4f86594713e0c67391324c4d8a889d2aa2de6043488504d36a86a5a52cc294909713e53496a4e2ae32228d4910a24c95856c9595743ca49274c4244a384d2f22042050f24e969514bc32c136518af8a329a4b4b793f4ec97a4e7385189b48cf70c312b0d74c4a894920c2a29892d0e24d897853cc99ae9592d0c32629386b92713232c618970c34ac1d0cb24e4b41f44198321e4c4a6aa226432c7b8e7274810d318632c5c5511020e4310c32f22c92214d25c698a309724c534830e24b45c45c52d22224c9b30458c338c11362444bcaf93f18e9583f90f32a4fc9795f12f525112250b07513e1144e82965450d216274228e204a988c12644bc6b86b89b0e22645118224c35c9789321e4e54d10d27627628b0a32c889652241a4b69311862144988916529)) (br 137 (k 0 0 0x0) (br 83 (k 8 17 0x13649c959112522161d494894a22184950a492a4a50109b12710226c3ba761a64149d90d52428c858411025944e9411ae4a52d2641bc1ee604869711a53b1ea444c915125642c948a383d252504410c20ee1b48112f12b05e4a49718e23c4f87f27425e2629487f49c858c728c4bc9589f26242cd31491ae8089d8d711e5e4a884d92b274809071a64881dc8591a3d48888892712f1263d49928c32c8590125e26c9591127442ca887f244c930c998978cb20e5446b94928e42c4cc4b83794110e51a4e25e2748389f48c4bd1117113a1a631c4a97113a2c84d0ca25a25ca490b09b2829388394121a9192209718e86863ae221a4895118448c63893216514a49291ae8093224e35c3b86f25e10e8884892726442c505271ae41c979291010d241c592224e893324c5) (br 97 (k 6 15 0x1d4648a0a4e544829110c538a2743a8a3a565fcb38608990e61e44452b0fe9f96324e949011272524449684989d0de27c9390110b194299472544045cc6523d0f2460ee2542d89d1ea404c7) (br 77 (k 4 10 0x95a5e4049188f0fe4a41fd2d1121ae31511) (br 107 (k 7 15 0x51c4985b2b650c4e97321e4cc52c9394f2669690112f30e4cca395f15d5944344a9656241b89f0990ca96a522ca2244fa0a12a194b388927e1322252f17b1934a52739c4b4a486330260caf8c91331652b643c9692e604c52ba2ba28668c894a511) (k 8 17 0x4fc4bc9993f43c43c9491e13c4a43a89d2623dc4792309e638938c525e27425c2790f29649c7515d26248c939023b89585b52425425c990f62821ec4a44f0fe29e5ecb3b025552307713a11c1785911253c9d8989415552739c13c1087510223c264308410f611c4088083308e3b86f0fe23c2c9ee39c930e72ba5551108f1122564fc9992e6040caaf84f8be4bca788f2923b8648890770ce254bb86f13e959260a61944489d94119248c979ee2f24c4b08894a4324298892928589d9c30ae224b0898a46524baa02738ad8e718f252224c087708f13e53ce72927b895a021928598e39849c9689d112858930ee4044ec8088921a2044bd4b24e8789f92b10d12642c7392e52425e9d89f89d39d273dc91)))))))))
(br 134
(br 115
(k 8 22 0x28e56465ca394929e624b4a6248caa95f2a225e4ec24c3988731a50ca395f4a45652307216e48c35c4a5011ee2eca31441ec4b8871c421c399592362c29695120489081126684bc8408936541c88914749c0e444a365444b4a687948c9103f887149202538a493e126204438c20ca0e4538411064291229a5447b97114e25c5186e496955654309012a2564a788dae2408a698b29225a8397127c27c8724427c3098e1e419c3a8c724e1b43c88b12e28c46c9692735c758691272623dc4b88925a4096e2cc951472c61460e52925a25a679230871ee63828cc70c224c4bccf1d65991b14e4c8488892621764ec83a5212293848a460c22dc208511221c4678da0cf604939232a21364ec9794f4c48103e929136234a892310a5d8cf14e599721324fca087314e2dc3f89328e3dc408b91220e21249b84f9432e258430a522e49c9411273725e43092246c409762b21ac3f91b0f227c7b8b731cc9)
(br 145 (k 8 19 0x608659011662ec77136262304a695716632c951122564a4c08bb19610a2d45d9312ae32d272dc254538c50b730627c5a9591412a24c4324608990e613c47946564a70712a2146a098a44d3b0c30e6104288712621e48983a93149cc0a5a2ec6598e25a2ca304968c90851f45cc4292d30caf96e55d2f1592aa5d4c88a695b266659730bb31c554618c72ea608990632b65e4ac97b13e53456cbca6649d2f1721e45aa0e25e46c2d45997629c998c511325a504c988916e29c5d90131ccf) (br 101 (k 0 0 0x0) (br 148 (br 150 (k 7 13 0xc71661bc6189309f18626c598d32e45d85b8c514e59429c59932a08ca8e0b1a1a654cadaca17634c5ba82264504c096512626e3145a86d2dc4c94616e6a4bc8d897953c43cb78c70c249c75b061761bc538b70878c712e20c51a8e2dc5b59c950332a65acc09631325c4224c0a82a59821a912652cc11ee56561) (br 157 (k 8 18 0x2725442644f97225e5989504f9722545d1860a316a234879821c43c8b91862cc3dc5999e498a592f0692724a8b514f14f2be2e24f901574998ae87d12a224bfa9649cc10d31824c44c49c83d0f25449310a5c96e14627c30cb39a92e24a86095135258c6791218633c429720cf0e22d4f72ce16e29c4f8931d6574a88610e21e4678c310eb0b1aa38c28a314e3dc43c2b64596a5948918a11249cc096112a574b28e25455916f27e41c938f70fa26c398790ee22c598c705911e304938f70fa26c398790ee22c5985398eae8878c10f7182639322e4c9) (k 7 17 0x12e1cc758bb1a61ee51c278bb12e1dc093043c8c928c2ec618730fe214698cf0f23249b0c310a3ac991310993041a43c89922cb50c108528c3c8712e42d4678bb0f2254b30b309f0e428cc90d21e41b43085d89e1ac43cbc94d0b65181b4c10f216c438713146795922430c759531162cc679320e204f09a0041e9824f8b32e41444f86195119e404990e207a2dcb921565))) (br 103 (k 6 14 0x9d94910a5642cc4f93b25a2d49c94906129e98972314204892821262144c4d088910aa69932b229a564b89334e4a492d12d1723149728229c99) (br 93 (k 7 16 0x890c90eaa09011014c43dc878b720e3b85197120e1d49516618243c808891920b313e648b916e468650ea29a3244387518aa095910ab2854c438b51463b97305110e2824496528e31424cc12dc5989894d0b32e63ba4ea484f9731361023b84789b0c627cb50de214498198930de6a4a783b97328c53937136628c897914e3145a87218a29c610b29593148908910a2ccb913321e56c2045c891091145713052d) (k 8 17 0x65192126314b893111a594968c92dc4c8c89312e4314b991329a43c9894904996e2646915313e44c50438891132629571dc1149b93307713629c87ae22dd2d3042145385b8a755c9696a25a12a2dd4112d31a0e43094d2f250448895304988a58971415948d8c292b24e594a094b4ec1ac4987f11b28c5a85b8c10fe25459ae6a4a0212621e404ad8148de488b71653245c98a618878831652924b44494625a5c4a08693143b89519229a1dc4f94930429220c9f2d41d46490f29a0c9262405392ea43cac94d24e9d85349395d3046286910a2e56514d2825749c88555c4cc60a924b4b73dc5249892b2722545c4a794b29a1a49894930452c4f89110a4c4b513912a2cc5b87b982166a0a661364ac61826869292608710f22245c8b3314d3)))))))
(br 99
(br 100
(k 8 16 0x14626c2ec8986d14e1fd1115d0da1ea4443687320c6b87b91e28a35c5148791b1ae4fcd69ea2165e4919410b27b94e308710a72824080c4a30fe42c5989b0a32ba1645b8b30a750429c7513627c26902404c11652a6544aa94d28218626c1dc3489b29c1dc958c30a086f0b27b94e309135bc48c8291323e4ac518c310628228c8f91129c22a7227250473a4e28a504b89652564448288f92b14644c82911114bb0b897614649c439132364ec95a824093a1ae30c4d8a092b0a61ce504752724ecb30fe27c6049389ca3e1cc6b89b1733dc2050529c99)
(br 76
(br 90 (k 6 10 0x47c3992902725264d712a24e420424e1fca8902ac90e4c448c48c9b102104349ee2ae54c9f89b1394c44c49ca5a20255c2796724e6150b2766b513) (k 8 17 0x4f92b1022462161ed1f1ee2d89d8571ee42ce706110218c7710b2ce4fc9590f23e10217c378e60de4b8fa35c4d85250113e35c4e89b30c4ec9b89b24e4fc28c3c92312a9590f12909a564898770772ce7383b8e71850113724e4fc5cc3789b2d64dc5155525a23e95a163322546652d1012728fa4643cc506f1ce20443c8f873a725188586f44c7588985b30c9d0811312364383289b1394fca789d92d42d1333cb320e0c249c9b94727650460460a5a2ce4e4a390116f2ceca9414ac5448089d92d23eaca7e25a5449d89da8e1bc51c9d96d2a24b5594a447c408770a4a62184598c149d0b1470c24c430c208732043789b0d327627ea392b04e1bd2907b0fa1cc9589c92b26eaf9270de182404aca7e919460611461f86d0613021cc8090213e545311311854ecac92d0de948c092d42ca49ee27e2524acd698510b24e40a760ca1232be55d3118695a3e1a12be9593928246d49414a7))
(br 96 (br 90 (k 4 8 0x4789b252614409491112621cc9398513689897) (br 89 (k 7 13 0x4ec274a688348c738959113148789d8b70de59c3d44b9272624450f1ce8588f95929e26c968831ce9483798124e09e49d3b0c61ea10c2b8832dc7381f93f26e8584444e9ea8794610625c56c1cc2b94f47c9509d0964ec8d10239c85a0a2b630c8790b44c27e4ac7392a26d01) (br 83 (k 8 14 0x8090f2560c4938ea25651c9387e1360f649c4587d12d1cc7513f0ee56c8fa769184f88f875a461dca38ea0fc61a2207d48c448d311f0ce3984d90707507e44ab29489f8a193f28a4a52b20251c4d88786312714757c4b88321e3da760ee35c888590f52624ac939110c64089d30c23c9f87713a0f647c7d1361064047324e919460950ee2564fcaaa8a4c53b23e28a0c6594a2a7656437a52252859ee1ae554a39110c31111647b0c32163789f12b09e604938972742764452314626c4f8d31313dc8f90b20505) (br 91 (k 7 15 0x44c919ee292808c52161ea30c7f10b2021ec3e8eb13619c6987589b09b256918d33dc82ade2162749484d8c527c26c4e88940487851947262414a0a569387a8c506b26c859011162043d0eb2de0963d8c301b52928a8f88890b3d46190f28c610e70a60fc6988596713a7a89d9112526189b0750ae1ec468c30c52024a54f21e27c4094641497) (k 8 17 0x1112460ea27d291ae2564c494a160ea48c27c89404524c511f11242c9488320211a22c8087510617c7b0c61ee28a859ea202618d714711630c2f86f2223d46b84186321e2047a8c31ae555676046110b2fa4eca091315525656c5149f89f2568f94f16111e63c4f94f39c3ba4622626253482a3e42c8110b1ea37885a222b22049886f22623e4ac3ba462224a41647b1ae4484f86f314ad8c32160f65246189f405930c52025fc859111111022251f2be2822246292d1ae4048591f59ca4b0239887929057202274a386b18a27c478c308d1122049587d28e1fa3e48c30c7713b2824a44595927e1cc4f9ce27e43ca68e713e504f549c0be30c3988220c6b88d13e0c643c51ce711a27639c9f2242928590520497))))) (br 68 (k 8 16 0x610f612425ceb053216439010d20d220c4049f2164d83c86128a09c4b88f86113e32c4b90b1f47589b0d26287a9453022547384589b0b218c4f8a29871ce134a359c48c47c8792b1845189494f21e4b48f89486b4aca4a727b8a78cf13e4b451ca08cf13e8890b24e0c243c8090b54d1312e4e8a09492162268887109221648c6103f8f526c4a4738eb2be5348988727c14c518511849509f2164a44386f1551ea39c27c4386f404308b22165148f9532566b4810958f742ca0a9209f534948872548888589513e21c8889188313e1bc438c559d13274bb27e13623410c1f9472463d89f1a60731bca089f1b43089d91f2fe50c6587b27e5241689182d25251c3d9464441ec5192a4e8cf29c20c5b839c9490129242cbb3dc9c91114d0b24e4c2a262724049483c8f75249b1a12924e49f94324e4a40d7205110832dd672ea4b88587b29cb5) (k 6 10 0x12b1132b24dca6a8a4c42dc4ad1f2b29184f93f1662be28d271312ba919ce29228c44c1b13132c4acc18cb2829184b92739c9d09f2364ac7b885a6229cb5)))))
(br 89
(br 149 (k 8 16 0x992022ec829292d648c4143c8429052de1e57727e52c771861d661c3044ca0a52c4984e8f25ac4a8a325c30c7590e06617c4152321622255c5f49c96f33e55c5f4aba16378d995129617c2553b27cd304092e21cc312910e28ceb29c12e8f9052664a49b88f95726e5c8791374044ec989111721e42b8c90b910a62894a6e29ceb07712a2e43c88118a29c8591f10a324c32dc2044f9290de444538b712a12e12e4a98221427c3c96a21c2549d8858811311024ca5e3044449f1751822543a9012dcd306f14e14c6497f12627c17cc58732ee42c305650935cd2f2ed0f1410a72ed27) (br 164 (k 8 18 0x5388286f10e26cbb11a2dc0f24cce716e34c51af642c62846a6214634c5d85b93b19e42c8288620a28c24c88882bd8518b712625c428793151f10535e2dc978a746c9684f981262938539610b70f24e8950cf46c13e4ec8712e2765189d47d010eb19e34c828cf8c312e4148589318a4e46504b94d4e4859052c6a784e8c314e938619731364151b2644043788112a534a090b2b230c6284f8952b2404254a72ec4c4c184689d2ca13c4f9764dc9d8c5216888978c32221f41f4408ca2544bc6989784f0ee59c4b8a3216216a69762dc5c56353d1f0bb12f4449389946cc1) (br 169 (k 8 16 0xbb0c30ee2e49714b2ee25c9f90e1323045c8cb4dc2746595725e4040fa4bcc117255c9713921613a30501192458468950951f47a88290226c5a88708fa0a10625cba90e5c84389b10227cc92ec3044f8cb1050ee25c4d89f10e254bb13a1922745d825c4d9762544e9674bd11276759ce1372164044d92f226608c50d32e444c458870f2214c92dc13259d0b18a444978bf8952364bcbb22608716e9492f1ea61a1e18624cb888717225a4088d89b13e0f20e45ca5e414d30e708513627c872025d8b711b26222c9b8e7274cf) (k 8 17 0xfe3d44e8871d653c918cb1232aa4044b89d20a1dc438a31965383b9552162742d88516a31465a4e2224ccac92921640423e4ec9192929c56501216518aa93314e2c6444eb2168292f0a789d1d624c4d887264204ac92f1266096a32c5cc469611025547a89f12f24cb90810e640449c859290ea4c89b0812e47584692f1d61f44589f126609927384b87910b2a29796116121c898cb43c4444995710116b4c49912d204404a703b91b2624dd131571e49d2ba414cf))))
(br 149
(br 74
(br 91 (br 96 (k 8 20 0x21e0eb24ca99731063d4808f74bc8f8c325a3124b4b5a161d69184f90f25e4046316d12e5bc7a887a5a5745242c84b0828882c98f2ae3d44e90114b2ea30d494bc42c998f73360f5275912ba184524a395d404511111ea4b4838f718ca0ae209d18a4c454ca79635250b2aa4b448caeb12444a09274ec5d4ae96f262524879912ce47ca592f20248d5f16d2ba4cc7b93b1572664ed4523e21647c184a29d52224ea62828a994b21e57c448d697110725e29e98aba25d3b08930a6a51115d20230c1e98d30a224b898f47d29) (k 7 17 0x9d85123e7542144991f08733aa2a525242ea34849083126438948baa5e4d858c4f90f2ee4cc5754728cd706f13e2ea9789d3ad110bb2ea4eca39292a24442c64dc852522747a82099d31a5a4ba955102524968933dc9b03f1ee24c8712f08513e5189d35d4124e10e0ae5451f11f246114b38a3574ba9572922ae6649888f8972deb889da1650447c229372ce42ca294912e34d5d20501)) (br 93 (k 8 14 0x13610e30ca78f751c47c810a2a3e5746342c869174514c896b6552f2821ee21651421d473225ad1f4140e28791f0d714e408538512c61c44e90530c42c9787513a25c870c334e26264ca885928c54c28d2f43c9f44413cb78a894529c504a8a0e4dc1d46292f23e414a89ee9184089491126c47c828a592f32a414cea22488a49051221a47a92d0d723e1cca19631068890e2221a4948309512d64688111121d0b0a094e4444a44a51f1024b418c9ca224fa461ae28c208998c221c9322454c878b89534bcc18afa4626c2747b8772be514a0a0a2623ac8889b4a443c7a94525a1ee4a49f246318a48f507e21647c51ca71844e88890f352949861362524447a8998771cc3dc9b21e30c9f01507e4cc4a49d20a18c4d9ae499821714bcc796b2722d6949230a72be25d7310b52501) (k 8 17 0x13125a524aa8a298925a4c4af89f5d4c78a493b14942cf712910218d0712943c27c3986314928e858f710f29651c3989b4bc112614d4a225152935c918838839d62749189181921651c498524a08ea18cf513a60880945216624a09112464089496310e42c42cc12464c9862025449694109d51c7591112d2761dc4a48294b24c0a44f95725a1d4a485935cc1059126404504378e652425e398611ae6093248cc511a2765ac3189f07723e4b94b21e1ee28e12e88a5228e999ae49c4048789713e2444d89792912625e5392d35cc52461324e4408630b22462144e9222224a50f24e24e43c9f07710a3d44f84525c3049492d1ea204d730ca3)))
(br 69 (k 8 20 0x51cb485c9515b4839371ae28c5dc608a71a635c49aca4ec54c9693920e4dcb193b15d2ca63c9687520a5da4613335d1124e1472ae6b94b10b2924ed271a641d5f13325234ca58bb09c95f1d63045a97512e1bc3c89317688827c4b84f28a4e48d96329694a0a20a859ae10a5846b834c976dcbd9572ba0972dc6b8de17c54cc19760bb16e4984b89d1327a8ce9710be9da527b88293925a27ca0a4ea784389916713234d531b72ca59c51a5a57c9886984f933272b394b06b2ee5da22296574af8a30f716a2ec6984c90ab289c9671762ba29c4fa9688a5228a10628caea1655c42c4c8c516a5d4d31824453b43c4a4a5907146214a89330331ee52cb98b50966cc99a8e43d3f) (br 107 (k 5 12 0x890e225c7a9310a20e658c6188d18225c30c6094710a5bcb198a29c5a89ca6688927) (br 105 (k 7 14 0x2d88918a18a5d8b506096a25c9c8c51741f4a38770bb18a19ca74142242f8eb122314a584c9862d43e9461863c8609532622d4314a9931414264518b51763d5293dc4a4618438a31324043898a2243dc949761292224c52f14660a1e0ee4143d45d9122345a9010fa1e4b7) (br 97 (k 7 18 0x4095f1220c44fca592605721cb18c90a24044c84c8c91dc5c8889632de4143248890a2e4bb13a628758c12721cc299672c64fc314b92d6418a58851d60ac3989d27e5382051129214625d4b0a347c7596e1ea33625cb387923e14e59c8f90e8883889318216a3051123e9493b04712e1ac4e89911f2525c9468788797b27e5044ec8f8f51471d625ca089921d2924683927) (k 8 18 0x8284b96b1772d6d194618c6ccb5ac629658cbb94710ea98a794728a4e4544a3939182514a32524152315f34e59c51a662a6262744ce9672ee594ae95528a828489a11122146292d0c112265475102415230b91ea51c2b8c14a4f707526e50ca395128a4a4b891f10e57c28a9191f4bca494b41c2be28d6518244424c608cb9372524e5112629792d43c51cb294149c48c9d9492e26342f85393a2144692919223e4044086b1ea20c4987908123e6488d1f45a8279271271025183050524e18c9892925cb91052520f4a592716a4d8a489308d0ee24c6725a314648b505926e11412442a22169414c199935a1dcc293a4044082487705d20a4299223448cb51f43246083e94626cf52ec20a595230c10f52e41b44493106d3049315f1ea4c5534a432a3245c99d3d49d92d14126230499a527b89d85110a3d5073acb7))))))
(k 8 22 0x4782698a2d4538378991921fc5a89314e10624c6291328629d0f24649c23c59ca596b32248c4c8c93141fcb514e4bc7713ac284b96713a29c4c50f25e7a8829235844d851c539274bc62a0e20232e4c4a328e30c8283896129e15926e53cb09825052d28e1467aa520ee61482a2628e5744a4c31491824b444c4992f1129992929e5c8a716a889ae26e6ac8889326628e41c9696f2224ccb51052da4ccb90b516126e26c2d46089548d4323e0ac4a50729ce707b8870816144588f923226a79325845ac6188f11648839c9192f0656644888989753cb52e4a08c508713a3146194e26ccf09d12a18a3249494e4cc678e7202224cb)))))))
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 92), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 132))
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 238 (Nat.lor rootC3.1 (Nat.shiftLeft 1 136), rootC3.2) :=
(br 81
(br 119 (br 148 (k 8 16 0xb78618fe27e21c930b31ce588438618fe24c27cb107f0b630c588935cc5314907210e22c358a2328b79471d64c44e49783912e27c4385135c61a56304454ae90f1152dc6989f92b28e22c4fa922a264c1986721e208208930da0822885d23e3f829875a560622cc268e712f4ac298da16ec59623c89b03682790e8781895d03143ca4ab228e7393f04988b1ce9f836a1e27cd71471264bcbc91b07b06d5e41896e7584386d25643cd32242c43f8410b61622e86b1660d74d49c83d21a3e8c51365085b4758a74ac988ae87f1664c50f13622485) (br 184 (k 6 11 0x16d0b7344958978872721943ac32a3e094a725a24447c968978c31cc34c9691615410e1155127234e1145993f10e9788995947c7d14262931) (br 130 (k 7 16 0x48c9793112b02a58824c2284d10a4fc891473061ac618eb40c538a7a72304524758a718228e9b9394c4ac9234544ac449732268f8cc8b72b651c8f91515530a9c9591b12722a98112f1a630c9112f16e2fa5e53923e594b08d32b248c60912284c5) (k 8 20 0xc530c4b8b192b12e4dc499232447386294f18629cb594326224c7392f35c598978252562722dc49962224818c09392d625e44c95a8e6285b89f147292619592368a85b91b1668f89a8d72ba2145392d18a40c8f92b09314e47c4b4988498ce4ac6ba8e5b850c818fe52c4aca712d3141e495a3e618988911a635d2f60c35c29cb18b14ac4acb5a3647c2c4408a72c62364bdc12ba47d5506713e47cdc92b09a004539553425e42c49111f0ac49a624b59511f39c8708926e2c444c9591b24c5d48988a9d652c9f0de43c28e314b725e1ec4f9ae1ae738979370f66988f8a72cc564449032362cc4f846ca5a5e27c219473141bc2c82fa8e4bc4f8912c44fc6995b25e46ca71ce1ce2cd1f21c24c5989114e25634c5989c94f2b629c499ae2c42c8911431232565b8370ce2cc9f4544bc8d92b12f35c598d33144c4b19552563ad1f18c35c268b512234c8f8978b722634cc5142204738b31455f)))) (br 115 (k 7 14 0x25e15c438378632c49f90b0871ae2dc2449b192164a708725e1548d8978c62161bc4daf668cbb06712235c5f4919710fe51c979932ec811671ae5d49b93123e16e0f6918d74349f93e41442c9192f26a4fc2784f85316e3e89c8850b25ccb08c929c3384d93121a4d45387d10a5d96629e4e46b94327e4ccb89472ce08110e2154f2864dc25d3309710e2c4b311e51d2f24646d03) (br 107 (br 129 (k 7 17 0xaf9b730613e2055118318627d3915f0be4fc27cca8872c259460ceb12659d512724486189310221e57c8b07d1866645086d5d5350c346cac89f88528e4ec4984e54f0ca2922a23eaea4f90f1ad2a273451cb390f142b8a5a46cc51132365bcad8c18812b25bc2b85f2be16c2c86b0ba24d472ec4b48987f2562a25648994725a2269d93e2ed33) (k 8 20 0x30653c758870d62724fcc98eb24c43d291392ea21cc51331392be27603c4388509ea78ae9335d50f2aa5b89f84287b0a221c5f51c21427e25c8d8c32be17c979222149485111b25e5d8168c529c870850ae1e44185110e5b83f8f627625e9989791b2665d93120421c3f83f94718a21c4289353c13ca78894fc47916868328911120912a2324318369d87d0868a3aba4cc4b9352729585244189e3d83587b01608e30c459332b2328188c10f6448998fa49a520ca18c9b8810fa1b4489512722524cc8293906d07ea7a56276204368912ea9a83c9392661cc3e8228812924dc3e9334ac1f53524c4fc145331fd15199139292544b094f22a4884993325a4a44e49b8934548914703129e4488b1262ee22ca78931f41342d8730f61aca7ac62be16eb3a66958108510212450d3149f)) (k 8 17 0x1fc9484705f292314978c10fe52c9710e2524ac2444087d25c44c7aa6e112439762724bc4b9291622ec9193b2cc34cb98c91621ec918eb29c4a49c814d2b2cca384089f18a2843c9861621e4648810812cc3f9353ac428d110b0c62041d86293e10a524589a62251f1161665bc3f91f10222ca3a6e5b90313523e1ac7a89312225e4b49482892910e9598a1470a21fcc540c17c859710d64ecd114e13e3440f84323613e2cc959372164c45109998326256485887236a392b2eeaf8ac8854a44bca72ec4588a88727259c6049c91516e1bc204478b71fc3d8b118a598c334d0f))))
(br 105
(br 119 (k 8 18 0x10a126b988d097224298a116b25e4d84987f11626e8a822c679174149794e44c29c2e89b11650a8e25e2c40bc9893b10e4dc9714716240c989650de58c8a91726c25cbb90326e314ab94723e22a52494a6212e7592625e4146289330c4c424d0529631416ca72c64dc674ac2c24ac870725e41b4b1947116448ad87f2960f44588120621c368319031121b4972c42984496a2844ec5389720a22c8b9391122346189326c910910c327630448843a9627247c98a5e2961e44594214e58a564dc478b30a62c8b38851262446292b0f22841121ed3b2c64c48b8b32c50f) (k 8 19 0x13b16e1e4a59050de25c47c8a87919e13f20aa391f08716243d154ec25e9a8910e24b4eb1471122dc438bb44c43c9f89f90f4548285b8973ac899164a51711e27623c398ad939292584418bb26226259ca583f22e958878cf26a2349c9291062ecf521c4ac60a0a2c4204828b10628b122a9d87f1768b88707f2dc9722605d1020632dc8b88321ca709714e124b12841bcab93522e4ac33936598b19391394ec899731662d667449840a5e25e4c4899064d89c92b22625e4c4ac9134dcb713b11625c25ca48cf3149c92b06f27e4bc438cf12e94a2e2450d02764e55925c5a8b333c478932364dc24c50a1e4ad03))
(br 117
(br 83 (k 6 16 0xdd9631291de8f90d2664ec1945b92d2f226c39a2e0732862624a4a18c127e20d3b35c4a43f8bb39cbc91b1392465545d97945c45c8d966828f5036881116154970b20fa4ac2c86d244b1) (br 107 (k 6 12 0x4ec608b711623c24c1fc9987322d290930fe45c53c989172724895945424c3f897a662b23bcb5a2a4b8850948c127e4992f2ce2dc999132845a8bb) (k 8 21 0x1122c53323626a978978b110218c8284522a09322a4faa67791709c85b2c44b84e44b9629d91b09f58c60c8a88548c8983189b063136828972268b93322c4149785324624c999820f218218294819c631822d44bc4094257c198f212e5549c885414e72ae2724b48d88523e778959051352e24e4868850ce948c12265b88b22a1065549992d2363044288b1172c6554898591925b8fe13e4ec7791710613e13e268da2524cc9593b22e9691b06d12e4ac4793f22cb12cc4884891520a1224149711e2dc3042088d10a164779152ae4fc32e4a4a396b0ba4b8b32ae8f926618af96f2ae51c9189685526a2cc3ea522e23044b95728e19c2cd330fea583f96f2e257c2044b83393659a5e0d60bca389ca0610a2344b89b2cd0509986b1624b84b88116227ce747c8988f11329e2c452d352aa5248292b135162c392f25264c6092d15b25260c4190525e2cc4697d1367389745cbb)))
(br 96
(k 8 17 0x12b21e1a26185395f0c65d8779ce40c22e4a45089129c2046892640c11243529136144319172ec29c598b739c47c628b33bc4346188f12e2844f8ef35c14e9489b05a1443191705117618c8b98618640cef0499664cc9488d28e12e57c5390322e5d9ce16a2840ca9984f14e4f8ef35c5d0c32b23bc4cd3b0a22522b26b83289b1229896d142bc84d8ef2069b90b1ea35a5e1ae22a4a44b8f521626c4b49192f3bc738d71fc43c27d292062b24fc208530b2204818f539c4ac2085335c4d92621e25c738831262660249686d25e45c5b9ae5545a9123c85d8c31663445b9751425e4469710d70551de16eceaba2ecbc8458c31e4598598ef234988a14a4aaa0a1ae5542dc6b8a11363bc48a6245d13)
(br 91
(k 0 0 0x0)
(br 90
(br 137 (k 5 14 0x1349d87d0722044891f12622c2048b97626e3bc4cc3387f07224c5d88127cb30532844d889) (br 151 (k 7 16 0x4d8e717633c5241c8915e41de6889c87109440995072b283444d8a721caf88122439cb889b19e20444aa225a2f23287111226d2907910e51c6189f17625a6c4278c32aa51c3912d1261e41e4409ce3bc51c4b91b25a55c5d99eb28778e72b2a883f8cf11719e4cc9f4a48588189b12639c778812254f0998a727c779ae1022248791708711e24cb31a22a65249590d23e1ac8b9862b655c599de21e6b8c696f16630d034ec2148689f1a24a531) (k 8 18 0x574a88912e625c2083889f102688890ef206738488812b23446789713645cbb05325247c5d8b1a562844d98622e2447783b0a10d22044895f24c47c3391b33c124c08912ec22c67a161364489689b1424ac26ca890b10224450a9e2256314e09239ca39a72166049488112298840ccf22e3bc448a74ec224ba8a72ca33c419511225c44086788917629268a3e292664b084d136344129394c42244fa52ac86190b09f2166b8e70c314226c738d623e4a42044890f27ccf0b319e134948ac93b252b084f8e74ac4d94e23647c879171a229c3d89b2256721c14b2ae21c932ce6190b1ce21e454a588b15931653c4593307310e1389d95940c26e21c39a9e1784587304a454d127ccf0998732063287f0d64ac509ae22479)))
(br 107 (k 4 8 0x117286224225052b258c99973) (br 137 (k 6 12 0x16333253c969612ba5549a84792f1a926a33a3e4cc48cba88925a25a1544093623c49840c8b92d27c4092267957) (br 130 (k 6 12 0x7391f1a22fa29d311371a248c64c469791622cd31122ba8738958812fa224468ce28e40c9b11f19e58ac60b34c48b0cf2868b91b) (br 151 (k 7 17 0x3184d10e5ec348831024344d82b95110a5b4498392cc1c49b86710e4f82888716210e46d030825244d92212326624c4a45454707e2a83127d1f06325a43440c930e620c4382a96d2ae5c46290d28e33c949360e21f4ba8491360851261daa22ae13d2d11a599ce1362c43397d45c05b0c4224491573320c4b8aea29c6721e26e2445c481866166326199ce2e254c94a1e96857c2c41895716650ccf21e81aa2ac853c688720cf46c9c9624a531) (br 88 (k 8 17 0x1162441a48188690346c8592e0fa438bb90d1364d47a9a91a22065ac9710e46d4704915712e062a78da1f416c3695711623c4ba6a2453709b01a5bc948310fe33c4b91b07f07f21c6790206d33e13c9488725a9584881f4349f09710e4b4918a78970c650c9b95f10eac91b40c2ae25c2e90224c3e9667384f84f91610c8d87d11e2625dcab95926646c95abe0b325c9b947262565291331a24c45999e2367aa1e28e55c1591b11e2a246c5999e16646c9aa5221d1f17b2ae0cc4dcb6a0648c57c594adb224ac91b320de2244888f106136738a192b11552c8193eb184088b28e25c5550f4b433cae95510e2865559146c1745989f3d517) (k 7 13 0x19e4dc73895a2e0f526e46ca399e19ca888b9ce4d89495121e22c319590823d4a70371364b8958cf34e42c27c8d92b23e43c4549111242d4f129097136468911127a8868b325a9884b88b1a242c8194709129e5450f10d1a2988a794b2a651c8795d2929484b8a72a65451f56487))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 238 (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 136)) :=
(br 148
(br 119
(br 96 (k 8 17 0x7592718646c46c868b71361fca115b236534a4a3e39c43c6185b09914e5091f1ceb389691710d30c738d30a729245c4493b23eb583491b25645c8791f1ce1463aca38d716627c5098a25643c8f91721a27c4d88f1425396ea586b87f13229c4f89d91f186b5835c51a365b861a8e9785394530a5b45b43c94547ca6ab209f1e6449712564c41e44691f152225231ae615050791320f228c27c698b71466286b14e0fa234b2a5626ca14544344d8a323e43c6b87f22e0fe29c8a90521a47c9d90f34cf7) (br 105 (k 8 20 0xb10d6214508930b11264ec6189b19e13637a9e11a2145314e162084a49122d659ca29350de25c5393146c2c49885094f4cd1520a45c8f85c4930ba25c9a89b1352de3ccc38a326e59d51173173164c0962112ac84993727e8a8b28b090a1bc96a2e47c82a7229e54caf8c30712625444c46b15129c5ccb12968d8b986f2928b8539052a263c8b93547c9da562ce4e4998f318f1e6165730da2d60bc998f3256414b39595245151723e4b49da8e10e2142392d085126a291f26213127654c5388f24c8b9ee25a584328f711247c53ace5643cc43853a7645cb106f2cd0f) (br 84 (k 7 16 0x5649689d94313e2985991723639d4f1364ac29ca58b32ce28c969171ce48c60d1512d0b329627d0f2b248c214b394b45471292b088d0e72762dc758d711a1264147b88691b20a3dc5d10a126454c50d71662344285198a20a9e18a52c9791b22e20a1ece703394e3dcb74ac4d9421ee1ec8d86521e5148286b97b33a6451511f2762766b85394b20a73a5614e28c4f90522a19c958b326c2ccc091558531) (k 8 19 0xce4ec82842a1e4e48689c90d18c4f88a90f35c27ccf0b12921b48691719e1c46b8a71424589593613e454498a70c245c27c28a0a5641e444830937112b282d9330d222427a761b4b11471ee4dc3993321a50c8d91735c3248b9052cc2844f90522a1832ee5cc9991522e266339054ac1948293321a2249f2dc4d8a704992f0ca19c9693e46cb325c8f9d630c26a5b8798f7594978991862662646190d2364bc91a5a47c738798b328a4283d85b13647c738959124545116526643c30d2d29239c42ac21ae30c4c81ed710c318c2788b314308f70fe0ba16e18c6b879314214f70fe208b31152922141e46285d10a20ac20fa21435c8286248c9a83088513c0c2644871322145907b0f243c8d9169589b2843dc54442a9239c70c358a721e22c544a498635c8aa5610ab085088526d3112b23643c164869390c2225651421b48f82085d23e5989b12720a46ce72c4a3))))
(br 84
(br 152 (br 30 (k 5 11 0x2ec5a869126214508284932468d8af8f343c2922989b10e53ccf073ac619c9f89f14243c1b4d711633d45) (k 8 19 0xbb0a110a5193f0bb28a42c24d1b4bc54c9fa0a0e61fc3086d10a06f2b22dd4906f4fd5d3dc514c889993f654b485a85d14430842b8a028d79353061b44d4598a346c4d50b0f64157110f22a414d685108a1844157125e146564939931ae17c7392323e2dc9d90f5749a8ca15320a27ca393f51412628c5b8866555d08b2b228c9fa6a16a1149988310a0289a8f72ba46c28c3f95d21e3d93f5c43dc8291b0930ce174b18f710d26a1cb0633c4147ba2a1ec28c7b85a85d1443084788b10ae280a16e43c9f91b1ee1ed7114c2dc6b8cf22a48cac90f26a174828caa78a396b29214618442b12126b489d9052928a8f721a23e153312a49ee0ca215051534bcca85193f2be41487ae2b68524b890f52d350b70a316eb88a28e76842ddb115f0e21b4ca8125255d4ac5649a8a31424aca582dcf735a60c9aaba42cdeac225e2cc539bf1164d428ca28cf25e3dd0b1424149b)) (br 80 (k 7 16 0x4987b25e21c5254510b5843acb189f41c7a8798830ba14b26a42c5d24c1bc418b525e1743c89327c3cc3cc8707a2d44687b9160e62d44588d5844194e28e04e454790a72565749a91524ca335c1ec478338d70de1ec6910b20e4142693529221a6092d2360c217c4782f3dc7914514e3d44385b0d61ee758338830ba1ac930f64686443c90639c574eb214b71362565147a83385923612e7983c96a14e16c5b91a22c879261fcb3) (br 96 (k 8 19 0x20a0ba1b49f0d213e4988a92d24e45c7389f8670e21a41e45189a15f17c1c4b6a760c654cac94b42c60c958a314e878ba498c18b2a564347988b09d88b19528e574b0b1a499711ce45c9f234d70a38d70b641d1b0ce11620c7b8654541b42e8e724e25c978a31ee8588285d11a1461e4b49712c222a35c759632361848faca0f6b6b1e06920c758930f44ec519169584ac9687f2245386f0d625c2d8690f610622c8792b23436a1a1ae1ec4584d45cb71361ee41419c6b0e71c43683283105a1c4b88388da3f89b11e0fe27c8283311e47c8791a22c3dc9b8d70d70fe27c83871314468388f717c1a4388610fe28d0f116499761260e62ed0b11e48c8b87f21e28c43c3f96e29cb3) (k 8 17 0x26a564b989d89f35c47ccf1662ce2ec679051ee10533c5dae62cc33c4f8931164ec599361186789b1662ec8b859a6a328b191b0e745c438739663ac828f60931165d87396641447c5985d926c8a5613e1944988b3d44fc3387911649c8786b8a717648c859651ce27649c538e72461bc75a7e33c2dc96a2e7b82ec2685b9ea22c73a2e51c9595d14f2c687a961e63dc9f8b31762d42686d25a1662dc39c970d68594612e2245a8a58f716ab9a2a1ce33e52c4391518d2ca174a58c54ac9a92627c8b89687392d3dc4984f92b12643d4b2b25d84b97321e4ec85873a6a10a8b99e1ce5ac39c67ab245c3ccae90e598e2b088d))))
(br 89
(br 130 (k 6 16 0x6042ec938a71ce608790e233c4e43c8d30825884991f1ce3044288a1821941d0b226e49ca98518bb39c67b0a4c428c5d92f19e2e633d1b07914614e58cd31768fae21464c4538cf0826c549) (br 88 (k 7 15 0x10f21a13e23c4184d8830231363cada29c859ce2363249591f22a0a126639c4987f1ea4f89d91f1ea4ac9790646c9713b26e5645389322ceb19e10647c4c89714e0f212f22e47c790e24b859062154a11366984788f8e71541fc4f8da2a246c7d1163d4bb) (br 81 (k 6 11 0x852923043684c8f30fa3ad2b05b1ce26a16c739324b4164a492b214651851272160c4a1292264f50832d64bc59c9fa1613e47c979d648c7f09f24e1fc4389725a1e45b8853144c4738592b21f49a85119227cbb) (k 8 17 0x538cf0cf34c9389685f2ec6085d92b1262dc64a161e62ecc78c946c284b39270c92b224c308cf4ec96a1e13e25c5a85b8e70ca608b98970aa12e4349d8e73049891a2364c44689b21a4284b9451ea1ce498eb2845d0e722a1d639cc110a21e5a88b0a11d61744990f1fc39c8b89b2c64e47988521e22c6998a1a6678c910f1a64e46488689f21e2d4931ce0b713625cc10a22146998a33d2f0d311f16e1fc368c51ce60ab23c83f95b1ce29e1fc5089b25614d4b05d14e214508f312e12d6b0530fe0fa1fc3c9422ba43cc290d142979260e24c48792d10f04110a1fca712e508f534c46c879ad2ba434388adac24c424c478970e23e85109f262144738f5234bb0b50f234c24d5d1862a2988f556487))))
(br 79 (br 96 (k 8 18 0x13128e828b68a30f217636a464cca58a38d0a663dc41cb1a762921e4a106f11220c4ec509ae5b8c31768a85b86d2d663c9d89722a2ed0f09711a52c4d92f20a28c3f92724629c738f703909620c2924488287923462926284455270da5c4d74fc51cae83884d0ba2dc278eb12f2ec930c18bb28c538a394916e978c50bb1b52d12f18629a5742684b8d71764487124c8d16a28e13c358af8a39732562355125e2a63ac2ea7622c930934b420e43c9b8a325e0dca78d7116499270934b4b71e42349887f24e24e7594d26e30c6287114e508994342dc448d714218647c35c39ad6978bb1ee39d17) (br 80 (k 5 11 0x934bc828b10d73dc9a82b87f22e458c514e0f72561749a8a735c1f4c32465a88d) (k 8 18 0x478b706d21a2dca324643c618cf16a4bc22c3682913230c5a8cf1764d52d0bb16a1121e45b93f26a83a3e1372465d83d13219e5a90739c7a89586b25e30c8284549325a126678f523e39c8b9ee14324c1ac584c087b20a49893a5a7591713b286678f522c41c7387f25e47c49c8b91535c4b48b85b21a584c32d45442d93719e49c8f90f22a2c2514b89ee2b20f47a88916a1fc4592d21c97976388998b7176454829230bb2be15c6193b1d6388368bb2e24d48298147c5a4a793f2563028f92339c35c3dc9592e1ee5188b2642ecc086d1ce47ca88972353106d0fa45c7a88903d09e1b414d6d0f64548290f23e21a51c988eb09e52c8aa563d4a312b10624c358369152249714e2da45c8a99e3cc43cb887386f12e47c47a2e2e2958479af21a3dc4996d2562e8a888721a4ac4b85b1163683d496a2e6bc9792b22a21a5449692f26a47c959151b4890f730e22c2388390d0f44147b90739c7d2ecb1))) (br 143 (k 0 0 0x0) (br 69 (br 139 (k 6 16 0x35cb087905917626e0f4b8859154b10cf0b23ac338711ae26867867912184538b71d61943688d1321e4f516530a324228712ba4294913f26a57c8796314e3ac6b94225a284c1) (k 8 19 0x5b0f629c3788712e34c4289919e2ec26433c69a5a2ec512b2132454a392312d2b22ec69b1a21e1a434d2d29e2ed711263887b8b70b23cc8782f90f3023ac6289914e1f46919213260443c5b0c519e25c7589a9688789d93934c648f324c21cbb2c433c798eb1a62ec5b86b9461265883d84f1d634c5d8b714619e544b10871a62ec5b89314630224cb10bd4f0f716e5245d9369884ccc095d1e63ac698a724c9692705b1e634d6709714e1444c84b1e634d4b1766084b8a71ee5084989721a42c2d44d9763247584b949136136379372dc42c9984f29646c5d8b71466b85b8a314e2ec414b190b0de2ec999672966babe28e41c868f31471e628e41c608f324c3cc7b89e6b9234fc25ca98992162d4698a72be2ec588858d32841b4868a797728ca28988a118a3dc4b95335c5a8c10589af14e5b93534d3b43d2b)) (k 7 17 0x7b8531ce0ba39c890851f435c2e88920e5385cca326423c3e85d9362645104512e1e47389d8d31864b5710f72647111525a43c2da4cc969150364190f2dc538eb1e610626c448c91812a22dc7589b25a164a725643c799460a316e29c5b25a6984d92f19e1fc1c49704b91228d2d2ecb105f14e2dc9f9510d30d31849f92f1ee6c435d5919d18621d514ec14e35c5b8d3604a8a92988958d311e30c5d84788928c5243e94e264c1)))))))
(br 152
(br 138
(br 133 (k 7 17 0x878c31663444ac618d1069a9e4dccf16321e33ca38d13dc0d229c4b8b310a6e4ac95321a33c2126e5b8a78cf26a24c5386321e14e4152b2666ba761a63cc618b316b33c6b8b708115231e54cb599e1a6234408b31525b8d741452c2ec9386528eb989b0da0935cc3699b0d2868bf8f31aeb68b35640d66b8d319e9aa920c343c9b8b194732a7b8878812c22a4b71362442565491335ca1) (br 130 (k 8 20 0x1612ccb48ef0ab93b5a4e4a562862be58cab97324e54c25cef5a5ad13f1ee54c5991f15f2a63dc538204798f716633c69895a8e5ad3f2b6564a9ae660459136cc8a78c30971765d4a99451a71ee1322dc9f9895d4a994522d2b19e2722be54cb597528a958188a128aa79de19e2ec9b895af65ccb35242ccb98f71764ac2cc7114e26c508d89222dc4084889b1762cc9c93b16e328a49592a61222ccca94553c958a12762dc8d2a42cc678618cf58c5d92b0a48c147cb18be91f08b2fab199e23e25cb3186a987b89992b24e5f44f91f2ec51a8e13e204428971822a44996e23e214028c34ecd1) (k 8 19 0xd719e344931362e630c4d9421863ac9b8cf4ec2f2a78d127e0421263bc678d7244b0ab226c8712b1ae27e2648d8635cc3443095d2b22645a8a90a90c22c85dab613ea292b47c30c1a8b314e35c5b8b49ad072144552846e4ac8eb28e21e13c4593f2b63ad732563448f8d309b25653a76518af95928a52c28435c9f16aa392706327633c5d90f24e47c33c348eb17647c93952328a28cf1de30c5b84883316e5cc932d24ecd10cf21e2a4508870d2345611368984f8878b74ec318a10e23065d89119e1a233c2993b33a2849585b8a994716ec48cf184488fa23e4ac348911b4b10878ca54c6796125619e4ec498d317613e34c4d961564870a5a5658452c4ed3312b34c8f9260ca51cbb1365185d85d8ca49c55c50ac226d1310f19e47c26c959462445d962798f7)))
(br 88 (br 104 (k 6 17 0x48c778b319e3ac3dc478610f317618447aba4d4269592a217436a3e14621c5b92329a4ec758974b425a26c2e9763ac690b316e4988786d0aa27c8692706d0aa778b31d60b61844384590d21644c8d9261b4bb19e3e899) (k 8 16 0x15321e3dc4592d1a62dc6784b84b86d1d65b85189f8971068590539c6796621e49cef0bb19e4148f93e1763dc978678bb4b485891a0a34c8d84d49395339c798cf16e16e5989d9231664fc4b8a125a27e8293eb98828cf1762cc858911a6b08a614f25e8694710b43c8f83e91b11621c9d90f3bc27c4192d08125a1b4551421841842a84f9424b89d92d24e25ccc9510a312627c7d22cb70a70a890b2dd2f0e622c9f85ba1e25a4388f9d624e27cf32cc47c8d8538930aa7b88710523625c979223bce70a390b2a27390f10f0ba24c3e8a32cc4148791f11f20a49ca39231ce2a92d27c4b4a7896a1e49c8b0d25da562a21a45444acb313e30254555142408450bb1e634c24c739de27c910a112439ca9877a464d48289f0bb24e2dc7ba262ea2450b1544c85b89f24642c968f323612728e7b87f13e10c3ac5194e2cc2cc4393f0fe29d0b2362dce71b49b)) (br 168 (k 8 22 0x344738d723e27e3cc7795d43c35c798e729a57460d2d2968686894b2f654d1b14717642c8f8959ee9188591b2f247ca287110a6842888133257442c87a9a978688f325e5747394d25a54c7792321aac8678b514e43c4f90b05d90f654a69464345cc7392323e4b4a290d29a23e6544f9231ce3685d3dc25625642cbea5e9aa920f427c6887383110a3687110d2921e81697907a48ca489328c9910f29242c1326785185d30cd113e4d58910d2ba2148792d0cf13e4d477a3eac8a58f325e14e53d1b24642c4ac564f743425a24c9f0bb13e51c8589330c7788f89333cd10e44385d8c490f2c253c998cf1ee48cef10b1ee4b4498ef16a6890d184910678b314e24c5d9693324d52f25a32628c4d4a589d94f32a979661661fc4d8c30830725b8cf13268a1625639cb495727e1ce47d350ef1ce91a36aa8798679471e68695924647d39) (br 157 (k 0 0 0x0) (br 188 (br 28 (k 8 16 0x7384f16e3bc6b9470b31de5188f8e72163bcf720a27c46c8290b21e0d22144b8738972346787b1492dc3cc9a9231424cc679491ce4b49f0e7146414b35cc284858f72464b4778e71664156114c5ec9f84d146184608428a32c24148996621e26aa789325a39ca493e32843c4785b8421762cc5923433c990cf1d61ec4c8a309730c17c4786b13230c518971ee2d92220a1762c8828bb3047982a4cd9471de28c61993174910c22649308799e3ac7987b88f0da64c878832ec13c17c758b71062c897042468c31a430cb594716e21a9194d4b4d1) (k 8 18 0x4592d10a25aa488da6a21e5985b8f720a39c388851331ee524a113c284d30b31ec2a4859131825649c92d2ea5342a4738b307f1ce2d43687b16628c4c8a222d350f3524650d716628c4589f1de4349984391b2661ae858fe21619439c4fa5e28c4297609f07a2899e1ce42cf71714154f12d1ee1763dd1320a25a22ca48f342c4d479a364d85495329a51c4f8ef1ce1ee42d230a12469a9055841ee2dc2a85b982468b50f616633c9910b19e3ac4b8ef1e62dc55cb88f30670be2dc69182469390422649302113227eac90a1325f48587b9931de2dd1b52443cb588513230ca694716e21a91a5a68847c8595311630cbb1de2fa1745b897116678859ee41443c8d92d0e717633c5a8998690f628c368b72a428cb35cc4fc918b325a3bc738850dab08a625e5cc5188522627e1e61292d0a2414a91942dc3583d0bb2d44192d11f25e20c4b9231b424c8695712e46c87869312428969ad0b50849134461)) (k 7 15 0x16d2aa2cc5347392320a9c9b91b9272328a69232d657cb994b28e43448cf714b41454c5d94d21e42c459331232167b86996324622d056e455c779232664148fa7295891913085256ab8e70ef1ce82ac21ee5cc428a321614b20a4ac5d8ce46c48c5d9533dd1f1131ee50ca9893957414858256e4d1))))))
(br 156
(br 104
(br 91 (k 6 13 0x8b89b26649c8a91f1161ee5f48f96511f25a5953508348c3dd171230ca1443682126a8a9272a4618a694f24e4b4bc90f0c647c9194911f2c65249594b21e4b49192f10a7784992f30ca3) (br 97 (k 6 11 0x324a694710a5188989f24c45c7793b22648d1524e1362343d49685729249c8b87d27c8997622645c4f8510c21f4cf) (k 8 16 0x12d1152664f8589512be27d2f12716244c979e68787998707e48c89826a5a162624be84925c4290f45c54ca896529e4ac7594524e47c0fc2252d12220c4789b10a8b84195b25e1b489a467b88b88b89126c3988b0de24c8a84886f11a4cc7992322e5448a8979131332467a89325a4f89a92329e44c3e9625d8898b2a5e3dc3dc9195f22620648c45c819232347b8a2c48968932763dc4b4c6a1e40c47c8187b45d7115525a47cb6899b1a434afab25488190f0f644c44c4395f312454b892622e44c9795104a45422a498fa2449f09115253c45d8910a2244cc1e8550821ad5925cb533c47c2a5350c6534174898b145c91825c9693b206215173ac45c8691311f17621c4c91711625cb13cc498b98670674bc898872ba1848a84988d1830ce45d1308b2a24b48722a5d83d86108724c8b84987d22a21c9f2d44c8b133cb3)))
(br 88
(br 93 (k 8 17 0x10e49c7392f22e3cc13c9591522e2984912d1bc4548191711720610c458923cc9b0531173dc1bc8b1e64b87392d24640c7994622e5647b869086124698ba1ce57ca88cf0cf25a24c8b12725645c738279151fc9693e22e58c939830c64b42d88f92e33c45ce707386322a8192d1e6ac87388b5f46d15448c4191705311e2243587f2064b49f0e70a330254439c8ba5a86835889106174298878860d618a063683f86b1261bc4d8531ce0d61bd1706b4ac164a789b06b0312b23691223d031541ac33c6d10624c7b916488b30a188f14719eb195127c438a305f13510e2cc95aa234d1f1ee21e51c4595710d3dc4392614610c21c418a33dc499ce1a47d) (k 8 17 0x18c4c88925627c8b90524647c7788a90f26a39c39c4ac9a8e727d0d14221a44c8f91521e7789697314639c7588f90f1467787b8451061ac7584d1261ce3ac3d8229260ba418f22849f25c43c4d45387d1363487587ba2a44c8690f24c4dc1b4868971467b84191243d2d22cb72061ce4149792d08214c39c9b2561ce47c8991506313e24c419051170aa5089925c44c3795322e29c8b3acb314f0e713e8b89120a2b2878ef22a6788a88f9173cc3f88f9172442848f88f9171321345092e10e594509461fc4f0a110e4ec28c979174ac298b211226c3c8971321ee3bc898b62843bc115332a24dc3cd2b24c4ac6290d4b48b08b0910fe7784899e16487887226818458ef19e1fc968872061de10e45c3988b4ac188530aa5085d08b8552849708b0f6114ac87d26a4c89b2ccd3))
(br 80 (k 8 18 0x598d721a5849d88b44c739230f30c31a63486b8eb32443c3e9320825cc40c898d2324698ef14f1323242dc6b89f59d170d74144d9231663fa2a1ae28c698e710f22e454828d710f22e41441434a2a1783184d062b084144109110a52c698621652b3bc44c4b8d322e26c8b11522645c3495227cc512f0fe13e2a4c505496e39c4110f22a52c4bc6990313e2a4c54ad1f14f0c645443c9713e1fc524208690d60bc24c8d10a548d711628e2344c85911624c5b9a67b8799172ba5348290f25e0ba4144d5151d631e22c9a8a329ab19275248684388b1d61a622cf70d723e8793321a4157110f0fa264c68f731232458ca28c945496b221ae43c978eb246a8827cf708b2468293531a3248784d4828d28a95126614643c828f70e721e1ee48c9a90f3bc828d21ee43cad8f32664d4a38b320ab88c91056129c30c7992f1ee27c5489f89f2663dd1313340cf5) (br 168 (k 7 16 0xcf16d2962be33d7d53c33caf8778cf2aec5a6a5642be23cbb19e918a39330a318625aa78d759ca595914f2b2798f70f72aa56c5c4959033427a9351ae5652f43c4ecc292b2ca1ac4ed492b625660c2649596143c7794647cb38c8ab21de27627c77a561448f85186d2ccf31032b258c7993b30633d230eb1767ba2a21e4ccaf8a72ae3cc9d8f7067a6a5c52d2b213b29224d4b2b259c4ec5b8f74ac9b96d4550d) (br 72 (br 184 (k 7 13 0x33c9a95b20a44c9d90312b1523bc32a3e22e47d810b0b1a33c8f92b4b43cc9593b25e3dc738cf3d427c2d94712656c998f313f1de4cca585b2064ad0f10330e33c6992d1363cc2da2619e2a4c88872ae35d0516b19213e5d8cf2068b85487b21e40ce49590f213f27c368411062a5910a30ca1e54947cc5) (br 176 (k 7 15 0x2146291520611628c44a0a22a524b3a6a1847a88a8a329648c828a58f720a9d8e725a21e1fc778d719e19e28c2e9125e4308309ce3dda11ea2888789b14e28c898309174d48299204243c938e710a724c690530210e414918338311521e47b93f24c414854549689690531559) (br 192 (k 8 18 0x7390311624c918779791164b42ed1751c27ce88650aa1f45aa3e22e40c6b8a314e19e0f621ac64b41fcbc9ee2145a8ac8ca548514428d319e7b9470651de51c5a90e1ce4d503146a488b92d4346148788b21a324da8092f2368998778c63224585911f19e554a297d1b47b833d2d0ce22c518f70510a653c5a83d0843295226656d0d0650b2828c22aa40c8694d30a1b45484354d25ac888991f206ac877873a2e49c54a0a628618bb11635c35c5d90e2ce5647996318647c918bb28c2143bd332468289190d3dd15) (k 8 16 0x10f12320643c968878f55bccf22e27e5242883125a2d42a86d1231465647992f26a5d8e710334d1f0531de414428931162a45646d3dc28c898f725e6343dd2b0823241643690d214264d68531125bc7b98d2da5352d0a719e534f518440c6248191f53c538891362a428c5389b2b230a57589154324c495906229227c530092247d17d3423698a16a26c4ec7b91f16d1f45a8a2324164d0881ab2414868c92144ac868a923e4d4a286222e5148f97934257c56cb395730e9a98d52515)))) (k 7 19 0x614b288a96719e3bc8b83e88944d3516321e0c4458f70f23d4a91471a125c5497922a40c33ce724644c22c4789716e48c23c5aa264542765498522a40c898dab2889a6a348898b726649c9190f1ea2fa7b86786f1064cc3d8b71ee449151161ee3cc9d8e728c510959263dc539173244b4628d717639c39c478f225a878a319e1f47993520656ca39330bb19e1d63c87d14634c22d171e689ae21ce40c1a47912b09719e34c518c53bc81aba5c505))))))
(br 105 (k 0 0 0x0) (br 104 (br 164 (k 8 16 0x338cf10e54c3c8c324e2dc2dc7788917629658ccf46c2ec67a1619e47c3c85d8cf23eb191b45c30c5b92b1664cc6789b93b0bb2049589596e3241ac4392759c47c4ec8f9272dc9f8cf3dc5acd493b16e13eb39470b713227c679eeb2a2e24e2cc3c8ef0a296333c77a962dc15427c2d89330c598bb28d3545421424c970f610c618b319e2ca124bb0bb16e17619c438ef1462cc5b90a5489109591f13e5d8ef1862dc56cbe8b72a448a2e0bb19e8f88b1e656c9989bb9254c4bc648b7342625792e28d84983e89f33c778b719216b11245c548932dc59a564fc6a4a99c51929988f8c926612226c4189f33c59a9e30c10ca38c34ed1541430c5644297613233c5d8a90511328b93e1461a44c8c1899186ac94d16e1c85b94714640c51d1b22e21645c5b8cf0a32062dc41947565c92245e4678758f71ea2645487b9915351763441cd68f52162c642ca788f887216265ad28a555355452d) (k 8 17 0x678b3146266534678c316e8395714f1321bc518b318619e5b8eb1de8d8608b51322c44295920628c598c3044a8a5da1e25630c5b8992363bc81a4620e20e618588b533c59c6189b19e23c4984b2dd0b17b25621c21c8fa1e3d4a592309f11e2346785b1ea24cb313623647c9688391f1262e87d2c416625610e7a92d2ed0f10b12652cb70b11267794617628c6790b09a4ac9185b1262464ed072363bcb50631864ec4c8792363bceb4d44b4858870b62146189d8f343c5b85899e2762dca69ee40d0d09910a1dec190327611f2b69d95f28e2be5d8cf1327b85d8cf1d65885b8cf0cf4ec2dcba9b927633c4ec3f9628fa6a2762c430c9342d15)) (k 8 17 0x2244897910b0e635d3524e1262dc378a72be23e1e4488511814149f08b2d246cd093730210224450a6a47d031668a83689b9271ee8a9710c520624c6185d1ce4888a89118a264a143414228c3c89127610a684a39171862cc5ba564cc2f64ac2aa2a5e444a8a8291f1ce4bc09f16e4ed511321e4489074548b8959071668f9614d4eb14d2b21174dca19334543150526a2365a49990526ab896104d88512628c8120623e1ac518a724e41c7388aaea4bc41445d153dc9f09314e4592223660c7990b22a22cb88f7544bb))))))
theorem closedC3 : ClosedState 238 rootC3 :=
  (br 136 closedC3_1 closedC3_2)
def rootC4 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 109), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88))
set_option maxHeartbeats 0 in
theorem closedC4 : ClosedState 238 rootC4 :=
(br 104
(br 103 (k 7 16 0xcb2122dc3488b20616e26c8492e26248c1d4b187327a888175492d24fd151230f254444854c2e8e61b4448eaaa91712327a45c4f4a9a264c4a2890ad22ae4d4c996722a544898254d2ab29b9451e4ad2121234dc7b87b92124619c7311726a0de27c9a8931944553124256952292454c383493e514568a1859ac62b4a29711948492257881) (br 133 (k 6 11 0x22a32cc115a15a284b722e41c284b794919613f48ca393d4248393322e4789887b8b326255d2722645d370c10ee0ee24c5089095729a4f4c1424658428cb0ee1961cc69926264cd11641d53) (br 123 (k 8 17 0x2ca4f43c88913249c9b84888326c424cb04991513222491136518658cd14649c9b89b2a44ac5494112b45cac95126648c4dcc09732562a4264b987745491a6216f2c260491a4224d0903a942938b193326e659660ca25ca189b145286584c116615c4549d8938548ca1124a8994dc14426465256a284c9664f89e87b2ae4d46689893b12a304b09352a248d150c11124ed2115126258419495a4631228459a429b8ea2b22cc2643a8c1099514b88ca488909332462cc3e8cd10a22e484918a92121fc998991151124244b9824891e5785143488128e959270c13529d85794524e658ab8af0ea244564549664ec264d093b1422a4cd48c594ab97915e1664c82443d96527627c994555122e0f2544939150922a42a49b12215e2a4939660d649c469969095a19a5245793326248c564839152aa4cca893129242430561204908699152aa51c9a9451350cd4c49e83a95e56d230af45c8393323cb7) (k 8 19 0x3bcbb8cb15245c4c44f84b2bc41ca892b262568b30af16120e2b4a3a4e4ec3bc5488914627c9f90716e1de9aa9248c27c289490d22444994716e988ca15e50c9d90728e20eb089d90320e27c7789aac29086193b28a9193123c3344499332e61c6996310e292548ad13513e30d1311e48c24c54a0e2cd5309091124e12c2b8b0955065152908ef2c64f83d9225789094113e444544a48c132a1f4668ae23cb713120627c32d271360d24a8850ef16e2b610d5122251c991112a22dc89912091334a3a923a84acaf14528e244ef26244c4f90724d371412622148890324e1612dc59ad216627c4aa92244811452f2524668669131d41d4a3891242504568a488151426e55ca49471d531226778a087d2562444c8988991d44ecce87f262a288149c44c15c8995e4aca492642533))))
(br 116
(br 97 (k 7 17 0x1061646589f0af11e4688b8e72444ac3b9b10c20648395111a2447511724c3044c86108f10e57cab9271821e451a621ce44c8b926568a11311312f28a8791412629489a851a4621c9491723c48c911452125c4bf917146244579425394f14926a55c58d2b24614e4fd270fe45d0b0991a625c7386908254cc5) (br 98 (k 7 12 0x1031a62069f894a9e29e4ad17266146246538e71661ce4e4a905994339c4e50309d1a49b0a314e55c8194d06922aac93913248a4e27624c99863a4a45418eac89f4e44889b13b10e2444989b2cc2242247d26617cb744c2cc548c110627c5049912324a3489195109a44c928959272824ec7707d12a6594931c44c9f8c72461dc9594754d09) (br 103 (k 7 14 0x1090d313622e4896622626cb7126092494388451122343393308245c5448b8710924c44a9225784493d28a4c4838898b718e2c85ba8e26c4dc4494f196214498812464f84f49991711a5786111248c912a460445d4110e5443095712224c5049a83c97126a57c54a6226211a2a4488694dd1513527a5c5172bcad) (br 99 (k 7 15 0xa796127e27c9889d95311e4943f94527e4c49b0338d2154a29312bc4ac9f8c18a32b62bd270d28484c49393f0fe4d8af4a4898104308b71852c25447d44c388c108d16e2a44093627e55c2592b24e1522344c88212a5c4712bc49c6089389b27e898b712709660cb595f2ae19c7390322e578fe06b2b649c438bc89d26cad1823aa2a2621522753f13e292246494a11524f50926e11724e208a12bca7) (k 8 18 0x469452621ec408690fe22485827d3b1ca5089320609f20e42c4b94d1ce2aa614aba2a5652712612623ca88ad0d63bc3f89d246989220b72844cd3b20624d130e71462dc28c508911364953d0d216664c3492531a4ccb89471222dd0b1268484f8a2ac25444c4739432664ac478fe1450e61ec5ba56494508e515a948a292b13e2449290922e4995e09e5ec458b312e45c2f8a313e13e22c1fc4b90e2cc398e544c738c10b32fa0d25f439c518a7182182988538b72be9eac293a120e24945088d14e3044dcc793b2ee9994513713a8a8a196313a9484689f0a22847296e27653c5b87111a142538c122a8b95e658538911573044549294f2262051721241cd3)))))
(br 132
(br 96
(br 87 (k 7 17 0x19916e25cb39250a339c5fcb39612ca1fcb586b2de1ccd70ae89727e28c399ae9589e93124a31c4a8a28949454cc9d93e26648c48c598a182b14348c598735bc1eca78b712c2544b8731d52904f92a26c918a331c25c59a8a958218971325cc4a8a2a8628c469ae24450c4a89f0e62cc91933276939ee12a39c4f89b0ae23c53ca98b79ee234d712244c93) (br 73 (k 7 13 0x5149f84e92e0e665c5093e0892a62a4810972744789f4840ee1fda731e2765bc4a88930e2849f2be14329e5cca9146a3a5212b13e2353f2ae146afa4a143494a287b86128625d2907b00327429a5644c594af94b29e27c484c98f729e398a78f70c24e91128cd702f11e2749487308235ca38a1a4a0be2a417c92945554a38cd4cce7) (br 133 (k 8 15 0x2642c88f0ea2dc2464a4929611cc1249b12324a4a58127c5cc9115d2420a651c959812624849f15d2524844a92e28e55c4e87326225c8b35c30c234f70d70fe5b8ae8aeb8a6a458c99941352b28754a52704d8a32be9584d88f35c58451d2503f0a622c478c56049f31c4c4338cd11e50c5b8328288938a32754f24a4f41fc939212fe14c358a91a44493e0ea1a44795328a27463a8e29e0a619428db51d44489d24e514910992a60ea224a188f27c5b9ae73839ca194f2664f89719a1cc6188992718627c639ae2cccb) (br 98 (k 7 17 0x16c4b83992b2a62243b9422444449494634c598ab8cb13e2ae4c9533dc44c44c1d445b264845327a32c1fc9293d136174658972765489d0ce28c25427ca31524c8518f66384f87b2862744a43a89913e4b86309d09f19622d63286938a0a2608631ca38f72c227459425463996939466b89d8f70c727c339111ae334b7) (br 123 (k 8 17 0x2824a45bc91b5a2821a43a929286ae8590990b2c289e925252174a90952ba2524f52509d2c25742ca4e4cc4ad236049086b89b2422dd7312212e11e15c731290e62644894511a4d89d18e2b21d4aa828a5619c282b094524423c33936518b287109b2743084e94228ca918529e51cae85b2aa5ba7628e35c484a19851324d82849b2a4698b755c2aa9d8a787716611a1ecb78a95545545189d31e5bcbf93327d2717f152224638d22765bc1d4509412622252728a488cd39c16628c831ae1eccb) (k 8 20 0x398e716e0ce1cc4b95b28632c4d86906d2ca574a10b74acd709f2f63bc9f83a89f15232c3b8910d2284a38d716e16e27c26ca914615227d6727e638a193f048ade2dc81585271531de4fc205614945bcab8690b718e508779571422a5254ac2dc73a2216e2c653c731862b61fc598a932c4d8690b7186484a08951062a4a109b27ea38518c724e0d226c398b758ca3a7618e4fc0a4a38ef4ec88a5613f26c619270e691a520d226c268770912840f64949e9552824f8a11522aa349470a114651488922738b74cc9d))))))
(br 84 (k 8 21 0x16527e4844e86327220ca79471630d623c4f94727248c9084d91325627c9d09b1065384c53d24e10628c3293d29c5b4ec2dc518358630a625c5187316e505390690b74ac4b1020d216e9d9231022748314e2263dc2dc7f14e4f9422a607f2462749d93e7b8a72bc504ad93127a42c908858a349ce71292e24c4478c730a4f431c590c751c9089492522648c3e89b14931c4793e244cf09f27a20cb19390d21cc1cc3489c89e96e4a4a78b795f2ce53ca19232264f95e4e89192914629c9c88331c18e2dc4f8692745388939c31c348b715e7b8a792524644c4f99e24ccb09e88713e949132422441ee388912923484d8a304b21627c3c8950fe1b4418a331c4e94233c1cc3386f106226274cf07d14e2246793e65839889873122679266283489913f2425384c5232827b8a085919639d0b19e2163bc48c599ee32c578e719ea98930891390a62246729e20c4d92123ccd) (br 72 (k 5 11 0xda6142c89549c29c4794224e858e70931132bccf1a61665bc678f71492224c8a489922248c690ef54cc5) (br 68 (k 7 19 0x24e1d4438ae8d727c368e50228f64842769093e2521c4a892135c7b93a1210cb48c8989727c6b99e4ac4c8d30f71421ee35c8f3340cc2993908221c308f710239c1f45799e26c9584a5272266b8478811ce58c4e84e94f07793a5bc57a5644c859ae508d319a5b95b05110e35c28c2089910e35c771272425bca10a112727651a52334c5) (br 103 (k 0 0 0x0) (br 76 (k 8 17 0x1ae3063dc48c9f93b5bc939132bc4b88990b03188f48c9591311628cc72225b8b312b16e4ec6b8e71ca1664c52730a5249289d9732561de49c7386d6644aca2951394c2a522a25246389342cc3026c3a96f0fa7b83e8918751fcaf02b07e23c25ccd93d30a5194e6389312911e16e28d0b0921cc3589330c5994234c55c638a093922648c99a222841429489d11324631c8888ac28444508a731c951411ee6049286996f2c620c399252a263a921eea998a0a61fca48e721644426c8894e30c1d46b95e26629c8f0d754ccd) (k 8 16 0xde57caba561043b82e8cb2de23c8113e0fe3bc948750ba31cc50a322648c7287292b14639d0b07521648cb785909e25627c918872829c9ee10648c898998831ee3e89f32c1d427c9b0fe25cb798a3021f4908ef28e58c9e81ce5943e8571fc2f9469390b2266b96e24c1a4478e719a2de23c9497f31c274538c52be39c6b8ef2dc3986282e88d28a9585393d18a24cc192b1d414e9497727a58cc187795f18e9388f35ca330c5bc21c3e8d705324248caf93b27cf714e13e514518e724e4f4728949ae44cb726629223c9489518e54c6b89994f24248c638872a229ce513e6584a94914e0e64a52b13e6189384b334af07321616e42c5113e204394288a310227ce710b2667b8958b712e29c4990b30c49c77939334b3)))))))
(br 136
(br 96 (k 8 20 0xb891724248c4f48b92327e5d4b29412a226e45c91af24c93b0991ce3bccc9710c72064ecb6a422b654c77a4650d591552f250c9189093d2a22a2b189315116e2553b19515a164518955e53710254c8913722e4c48a9790d21224493a5a427c63827c2e8750ca244891364ac638990992845b88135c48cada260825e4a98a1334504959891a4c513f0fe50c1cc7999312e5749589596327e9d91224c2dc5787f1374c44993627a28ca192b09724c3987f2624547388a9430e69b8b696528656c3f9792b24f49893b13b2562868a95eb189e95f18a4544995b27622a1fc4999965458c328a30e6574498c522aac8b88750fe53cb493d4c53f1150fe639ae1320fe3bc5b8e72746b84b8af24cc34a42cc478ad12b24c4ac4ac9353c4dc3a94f18a2249119a15e224988e711e5b89d27644d33) (br 72 (k 7 15 0x2044e8698a70c53bc9984e8628cd34ccf14639cb306927224c4c8348570ca538610d313a45c4b8e710e454468991265995a22410c598332fa22a21c690ca2620da254892924e8599a62645095311e5782bc5249d0e625d171de2a65849d9352624ac4d49595a27223c5092b1a6585174f42cca99171ce29c3498a35cc3) (k 8 18 0x23c3985388f22a2ccd311625c8b9371ae13618635c188812a211e26c610231e4a731c2b45393113e1fca58a794627a2b51713f29e25c8191739c4f49897b2c6454598568b327a8b91334c22a10c3f8d227a1fd310712521943b9152924c42089894e5788731c9d26618e29c0fa2521a4dea924e95330c2cc6993344c2dcd731416e23c4d4ad13925628c9316512648ca74dc205530958435bc48c518832b240c9894e22e5647f31c204a092b1ce2564fca894e30ca987331429c5643f8a718a5ba66668b68612a24e49182a88b2c239c40a622e24ac9d9952464c49d13927629c5b4bd8a31ce6589b26252c9f8b309d1ce1ce12c5395e618478811ce4dc4389b0af30a66c0794e63a5233428c5b89b13a0d25b4c312b186669133142dc4da66508cf)))
(br 96
(br 148
(br 97 (k 7 14 0x32c3a8418ef16e4ec65a4639c604a5897494654b892b31a908a19312561274c48393f2f250c7512b146196288830ea4e86918d0321044e945242568282ce9453024a9328a84c89708f18e25c4cb025cc4a84f92328623ccb0fe8584eca789f12e2b4d70fe2567397b14f1ce42d4b1a62bc93) (br 87 (k 8 18 0x1d44c8a29312864a8c497f2865483a8a192a2764c4a93941ecad25607f27c5b87515a29e54a421524ecaea4a07f0ae564a192b0e21443a93e0d2064148392b41dc798d4a560fec288f26425447854ca2a56254918f324e50c7f2a5151692824f43d8a087b30a674929511142764fc9992b1aeae836921504a782995d1ca0ba3d82e932ca8d226e674a189f93d7046585b8ef1524fca8a9e27e9d9532c22c25e45ec9b99927e53c548976144ec51983266ae8d597315a1543a8f62dd2107b13e65448d612a68a92556450ca793f14f49c2a4e28ad35257515514890e71ee27e9d89d8d72569b84f9374cc6a4a09332be4fc5743aa9e2ba35c4b91556422a4ec4b9ae115564892b427c739529086b92b49493) (br 77 (k 7 17 0x148a30c22646286b22a2741cc3585135a50c3c8970ce184c48a38ef0c2394a913a314691120ba264b69a924224e51ca99732a2574908628b74ec4c83f84587f0f6ae9711325cd9b1440ac938939731ec4b89950c1ac2e88915a15a23c6289f0da174b29452e63d9525088a86f0ee23ca790b1424dc23c4cd471ca9d90714f2e619c1b84f9810ee3f84335c93) (k 8 16 0x1ac970c631c3cc459272be20452c6390b27ccb1272c62044f9ce22a484448399960e62243783925c4592624e41c3a8791121dc1743f8938562982988311623c3a847876398f303a8e620c658971732a650ca08b9ada909251ec22c4489512e4c8c081d0f22966589294b1844848393f13a2649292e499420951442e83a8510f72b4b28f2282574a885d0ea13d32c3b8be4481cc2a8391d44e8a8959032449250750ee53c7389d13e115614a293d1311ce53c390f22aa7628a1c49892507f1cccb2045089b8751ce52c95898a7617c4ac9d9651e4514ac8e722412e4fd3b0971022b56d0321ceaca421ee5944f92b494930929152da738a1262604514989814ac64c4589d0ea48450a4e3d898927264a306312126e41ca32e612aa592b08315924a454b19462822b64f4e749d3b1210c63cc0fe6049d1de17ca3284b7))))
(br 144 (br 84 (k 6 12 0x13a0f6508932061e64ac9b8ad1124cc6290b33427c7393f08d22a144348670d627c2b4654dc0a48f0cb15a23c4683931caf) (br 180 (k 6 12 0x2f26a4498750f2224ac85b444ac231c4e8cb28c574939361ae4ac23cad24e31caf15318635c3c89b13a1a50b09d136334c5) (br 172 (br 52 (k 6 10 0x1ee25c9b93324c27c6391519a4cc619962ea55cad9412866153b1ab1261cc4784f9251a92aa27c8d0f211253cad5e415a724ae9533dd3309fac254c4fcc7454af) (k 8 20 0x2462cc5795530a57454c9b96f5444c57905f49c24cba97709b54cb7a661225549f9072c21225549f96113630c83aa6136584aa8ad2051509b18632c6b95742c4ec6b98a26217c3a93b30a6a4494b7aa2574939a109f08a2ae62c9b0ca0e46baf20ea2f226d532de9996113119639c4d8d724e1d50b1952aa1864fc4d95520ea98aa995286b0a2a16e35c5198adc89d95d13b0863a89134249c2bc56af212224c3288115a136a996f4cc62b3a12e49c23d0b0751268a8c319a24a614494c289a12640c7387326e518b718a14642ccd2046143144d1410931eec2831144911643cc1cc658c519a454d712226c25c4f91511e42c2049d8cb266668912b427cb995711e25c4d96e1ca0de61c0f6d1875332b18b585327660c918935bc0ea6b8735745043789f25c48d530750e51544891e7b89f9332a64ed152bc89)) (k 7 14 0x2e640c498a185d0fe2da2a249ca193e1fcf7126578ab92718e3dc8b8c510b1ee27cad35c42c938c730c54cae8a0a6e5cc1943989311e42c2e9412441ee9394f27614242d5d2ea5046914118a42ccd0af33a2342e8a88d713a1158914114122a26d2721652c4e8a09ae13e4cc8a8b0942ca8d20d22b44cc4b89b1462b48f2a624c504c521666af220489)))) (br 152 (k 8 19 0xa193731257c3492701d8930ce1943a93711e31c3361d893286618499364a88126431c578cb26654c1647389918e2bd031530ca26c638408652544fc568f72a612a264c7164b08939a53526545544d2ea3cb822062b45f5792c231d71564256578831961840e67989f1ce204478cb1fc26c1cc95937102739260f62048193a5483c9710d2164408b715a18e54c2a45b99127e1a5571963f89f89916e2a49d0810b22744c9268989f9612be5643bca39612b24fd270a91ce504d19ad2b29d9710af9ee1fc4ea669284d92714312a624408672644cc1cc488811062645b89b19aab9275644f44d86119a54895a7627632c818599132646193a9182e88d19a2de4c8488d70d718e2754729eb984d94f09128425cd724c9f8b09372a6146564b89221a449cd739c53c9391314f0a62a65c5592d26b8c332d0b) (br 153 (k 6 13 0x514194568550d29b8b38f32a63f88f1265787999a2441fc6596f12b3350b17311232c9d94721624c9f84993d28e24456a6e27513) (k 8 18 0xb187331c44c668d714281854893122264af08112a2a41528a9653141546689120e7b8669131362dc6b8e542c204c0895186264624449222a40d24c89b12a2a5372746a4cc8b32de5acac9791a92aa41d672ba32e28cc193b13f2753714714732c73a161ca1aea79472aa41cf7514152594358cb14630c73a161422a4a285527414220cb48992b21dc9b16e28c6b98a2bcc71571962b43690313628457846aba6b4488578b4aba35a408d23956149c2b43484d8a113e2bc568698f727e2bc693022646d0ad0d22844e8991122c8478f710231dad1470932064fca99131a4668af2a4b8a4a1122a4314548c7316594a2a7615e244668c094b1ee3bcae8af1269e8548cd3151719927e584a98550f728e584a999a928b48d718e2a458cae9651272ba6b96d122334a118622e30c4e89f1ce35c9342d2b)))))
(br 137 (k 0 0 0x0) (br 144 (br 105 (k 0 0 0x0) (br 84 (k 8 18 0x29e1fc9591514640c4ac9189189f42c2b43d89f2ae4545390349c274418478a30d65fca790e27d3b26c45c9f92b24649c4fc938fe10e1f41787f0d61cd2913b2521fca792313a7b89494e5789894f0a222c4493322a2524cca096e54c124538c72344548b9730890d2234ad19c4a4f314122a31c5b52912909d22a40c894dc9f32c25c3988718e27411a48cb72da5684993f10e1e4a788d22a0791e624c409492749b0721853133c084948a110e2044982cce716d13a508339371ee1fc5090326d273141b44095319e2bc910b31ce33ca98b70cf1066386387f18a2da6792721619e20e39c8f1121ce40c6388f4dd6319c2a6498e710b19e21673b1a28444820c9314262a7e14e14e5b8cf18a1222b447aa64589c96326640c678958670d61a4499031cc12d531e61424789c87316e1ac4788715a33cc72bccd) (br 148 (k 8 18 0x12c4f84d4308d22a65049d12b42cad14e1ee1ec4096d12e224498498de27c5384487d14349c1e4ad10a3cc4ec939232863cc8713e579960fe27c8588702e8f32bc409960ef0fe1120c47b2825183d8939e65796d2166b96e13a1f42e88121624c4f93b14e2dc739662fa584a49410d731a16441b2a1f423ca09350f21cc778959430965789b32a1f44b8d233a66ca89712fa5bcde9912f2524c68ea24650ca794b24e4fd0b15b2725c423c638d2538398ef0ee29c7390712e1e434926618938c32c24e428c3aaba24e20c5b8c70b718e168415b4c5) (k 8 18 0x26249c35c31cae8d27b8a9a663141ae45cc313653c35cb71662764ac518a709d8d728645caf0b220ccb0af1965b8b33dc6687b8b713a998308cd186274488488f2124c5524544b09492a61ec54d331272866b84b1e627c5690b0af3344089b8811ae5b8c52245749d8412466341a4b7a622f2634989362c65f4b084494f2c26149889893b28654c449712b4af106658a995f1432bc538c298e6b89113b29e2dc9889f2a63344da6630c1d43989d31539)))) (k 7 14 0x2744e48f28e27c604a729e14253c7398a24c5984f95326e15339c4ea2a1ee13d2524653c67a6215a20c5393b13a0a10fe9194727220c9d9151464387384494f20eb199b28e4e47987996d0824e45194227213e174a39392847993662a4e32c2242e84e86926229c3291549c4c4928e516e7b8299730fe4fc4e92524e1712625147b93a4552314e6389313719648c4549195a19c798989235142dd4f33caf))))))))
def rootC5 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 109))
set_option maxHeartbeats 0 in
private theorem closedC5_1 : ClosedState 238 (Nat.lor rootC5.1 (Nat.shiftLeft 1 92), rootC5.2) :=
(br 64
(br 152
(k 8 19 0x2b49596128e684a795910916925651ca58eb7046089594b4849387b8a304da42ac8eb17615b162a65bc8f9472b253d330a78ad5a4848c12644ec5996b2123bc819532b2754978e50609334aca7a3e07626cd087b92b2e64bcb596f03b2de15b162565cd3348488aaa2de644be86512f2ae51c939365142ec7b84b98e29c6ba562ae40c749092b43dc95ac20832a48189f8cf23e908c992b28652ca393325e40c4bc32a42b886395b28e40d6112719e42c54d211091d240d7d0e9685551211363822e84d8e692b1a3084f8b71763bc5f4b0a562b20f4a295239429c1ac3d8a316649ca2abe62c418598a31de5b8d69323285d95a1762cc8d05d9332ccb4a4a2a619d2a64249f90b514929ee0c61ec398fe06211a4f976638608bb1ca4bc9d92725642cd70f726a4fc638ad0f63a44d4b0899b0e4244cca49352c631d7d1ee54c5f0b31692ec998972c229d2533d29)
(br 144 (br 98 (k 8 17 0x4b87f18e47c53933133154339030a72861ec6b86b12e224831171522449b10309125c3396626e0cc928f70ce0a64dca18a1216939761d62063ac9594e2843ac509031226b8cd08324a3348d8571ae5d9261524bcaa86119a1fc538bb13e35c24ca19271ae15c670e24387b85510624431c48a4a074668d733c0f2598758312361fc669260aa5088913627655c938931361265244daaa58c31cb1942418a707f12616c278f71332aa52c278f725c6393e35cb7) (br 148 (k 8 18 0x2123944fc2aa760c60861fc3391b194b710e27e4987793f0c627e3287329c4ac8393f1ca2243090b0a329c9706712e24c509762ce2dc9d83d93b53ca18498498a61269b8b70a741ca7ab210629cc790710725653c9309335e25c5392b2b26e4b758429cd49731121ca2965b8935a457c4195928641d615f449c5d87f16f176564a70bb12653c6914f4456d15f2c250cb695307b1062f835a7623e2ba5849591f15225d4b20e20c13c5489733a41c998572e25b54f2dc650958eb24c3d8831e60ae598bb234c113621435e4dc4f85489b13e54d2b27e7b84ac730c63f8a49352ecc708d18e0c42a8830851260c4b69092365d8a71e621229ca783a35ccf) (k 8 16 0x13f1949792b29e2349d85d92b31c5bc6699e684424a79991992faac8669b72be4ac6dd4334252d5542c53cc892b14f554aca3e14f5c49d9a11a1554cc9090cf12e28c9d867a9e335594cc35c678cd1634cc4acaf8a31e66749989586ba164cd850d708a675694943dc2ec488ae3cd7d09ba3e50c9d867a6619e214b892b3dd5d1332ba41c9b94b23e9a86389714635c5389b19e3dd5510b12e4ac548a719e26c53c678a7a6626d5d0a318e2dc50cb799eb0b1a3086451109a2dc5845387b106362494ae92b3322964dd612dc650a912e08a5d96123403142cb70a313b256c689b154cd08495d27c5382e9521062c25746529e3cc3988d1142a99e0fe33c5d8a335c89))) (br 136 (k 7 13 0x539a92963146c8d709714233d3f08503293e3cc971d62b647c9b9592ecb314630a3aca596f2ca5649b93f31c28c304b09092ca6354b2da77833c5d87a18e33c33cd71e431c5d93314e1c83348f83126656599392244c50c727e19e3c91b4a46c4678c52254906691a19435c4d95b6745c55d08dab6b095504b8a33646b8bb1d62923ac792369488d95b22535) (br 132 (k 8 17 0x9d9a316629e50c42c8d9435c4c0b0a0ba53c674e0b02b68c294f18e54ca391b27611a31cc1173136b8aba1ae47ca18598bb1363041981d14b59cd98b75c44ed815942da594c71de35cd09421ae3949d9471470f657ca593b53c2cc728599533422b85192757d370a327e20c6c82b883395435842da569a136250cb499929e23e23ea782dc8fa9e3e8ad14f3a447d555c4509615142e6b289b26e31c58c9f8a128e5951f2c2225490d915a2245188f83fa4e3dc5d90b0ad2c29d8b09534dc5ccb293b2d24fd2931c2ec9b8998915cc52ca989f1223289b2cd25) (br 116 (k 8 17 0x5689327c5d8651652924ec9f9de4ac1469f8ad2c64ac998bb24e859072361820e4309810638612ec4193f14e24c67a5228e20c31c9f2566c86c8bb15727e9593309599d2cc5ba528584389fa162645ba4e19e524498c120612f27e47c8718e33cd92528da8a45c45c85867ae2284488a91272b64a45d95528e46c574a123e13621c51c9492b53c25c4d91b14e2848d5c4d94d41e428cc11694fc538a397118a09f194c1136ac8a38bb2561944d8a149d25) (br 108 (k 8 16 0x41ca798127e4bcc38f70b32ca9595b1831424bcb889f89b4ac7b8a992f4ccada361a53221ec9998338a6852b2fa8589d9171771765c497a562cc53c7bafa8f8224a785da168b94725e1630f2a788947c28c8f8d715b51450a369a89f89f88916530e6047b90e9d91b49431c9f9070e522e27d272e64cc58c9d93f2e62cd1f1361765845993f09fac258d5b15b34257d272ba4cc0cca49553422251f4d449c8198726a5ecab8a49572aa51c45cf760435c3d8911612cc638a70ca60a4aac87b87317623c49cb987b07b30613d4f0d718e2ed2b0fe4f8678651761844aca190a0f24fcc526c20c798bb1ca4aca28728f711ab89520c74eca30c511a2a43dc518971523e9420331461946784119127e4d4728c164c97a9e0c10ce2ed7f1e62ba654c69352352b47c19e42ca91ae83859ca7182284518c70c733c938d746c584c58a10a621c0f4b0863982ac8d749529) (k 8 17 0x53c27c3f8ca2665ecb494529c5d85d9664ac28c3ccb34fc57c9f95b15f0f64dc9d93f5249598e2565fc5b96318e49c798939766285d9352924acd713f1763dcb093518e1491ae5158129e5845f33c60cb195307f176c993b10b0f61fc5d95a09e4ad4f09598e2565d98a22428c3f8598bb3dc13c7b8a353c49c5b96922424c5d95a27e17624d2b09353c56ada4bcc108903a1e44b93f33d1f12b2965145d8a70331462dcd70bb11a4fc518a72a4508c519e17611e4fceb11f49c2eca319e63a3619e2dc4d49f89fa3e4f8eb14635d0715d1064fc599531461664685d98a4d44dc479692de1ec9f98e0b334251c5b982214518a389f2163dcc74ec6787b93514b31d5913f2924d4519ae46d25)))))))
(br 76
(k 8 19 0x11732249c9994709a09a50a725a4266c88d728e2669ca223a43bc4f9390871225690315318227c7b8b31debc8654c43a50712724a18a184a12123043349b9592664bcad8a721251c334a3917236a6a22142948e90c52aa5345193319a29c31c398b307224c7784988922e56ca391b13f23631d29444534aaa12608e9115850a396313e4dc8d89c98e13727e46ca396f0626392f334c504b8a312642497a9e2251f0b7256335330c513a9489290923e44426c2698a42c3ac7b90725c5788491f2221d626c2698a3bc8199a08709a6387f1463bc8485919a3092928474846c4b89f117604c88e93143092219a1748189994f21647d7905d3621843289b16630d2912298a9228e42c9994d24e6042244989dad250c4dca18a729eac89f9672868d88d83f88960c53af207b564448ca5f52927245ce5)
(br 70
(br 89 (k 8 15 0xb58311525149084116e29a554195214442849285b92e2a42a47985b86f25d290b71e685895a3e4983889d0e615c1e438865256274913dc59c2a4a29424942a42b89d1291424449295e0de3dcbf85d07e4f8e630a5849093320cbb12b1362920f61148311e8f90b14516e164478832b27b8378ef2ecc714e2c240c328590f2214548bb13e3cc24c9289f1e6164710932121361243893a488998c715210a5e4248914953133c4449584b85b24c3cca70e609e2dc4787312e3cc4889314e8f9030c710647c7987333cc3) (br 99 (k 8 17 0xce1bcaf8870871363ad1b11e15a2747b16526a51c888d924a08c7491b11ea98758478d92223ac3f93e1b21ec579632de47c678ce14226c0b88512b10e339763987492b09f11e8f89b0de3dc4444792b13e1ee4d8c1364568b391f34a1f4d986f11f5ac3188f1fc51c4845086f46cab97623e17ca392926259c6699e0de15c6784e96b4ac5d8908a929e2bc6789d1045248895f1941245b9312765684e9210d218c5d89f19e4db0622e4ac3648892528eab92912b26a0b63054546c19e568d923d5320c4d4939550d922233d390d92924842188708347d2b1112ec17c2c8711392dc4792e25660c21c47a3e2dc53c2788711e02c9c9b22c25d94225212c418bb19e4d8444bb19e569860e25649c9111172b63bc93976494678c126248503) (br 84 (k 8 19 0x574aa8a12ec5b8f307304a1ec4185d98509e328410f22ce27ca593b16e20c1955d2aad091216e4e8849271ee1fcac83d87f6fc5647bace2849d8958ef2dc594ae9471424acbb4a44fc8d90b13a45c5b92b5147483cc56a525553116527248442cac8c126a144893341ec848cd1e653c2ec449752aa2143d8f31049883133c4884983285d2e649d5906524e45c2e9494d43dc938bb4e44d44d51b20e4a43783e87f1061bc9a885a525c441d3913949cbb0831264eca7284d9) (br 119 (k 7 16 0x13328e3cc938a711e25c6b82489d067284bb0a719e6686195928e608b70f326a2dc5389314d16e4d4ac879af249d3322e274af06f06733c2b44884889d15ab38a12ec5945099a15a15a4b8cd1ae1ec478c3304630b715e49c608c28250252564486b02f28459c4499e14cbb1364f8124478b7524938572be4cc30c3584932614c329670492b4bb0f633459) (k 8 17 0x2721ec9793b11e4ac5094e26c3a4a293925e49d470a125e5d925266236494cf26219a26c608c34843a47987f13618b0a645cae8912b28890924c49c49c912b2444849761224fc848f70f223c4e87f29c4446c9332061fc3984d07309e40c4cc81a421d2242849314949316712213c14c3582e86f0a644929564499111472524944992728a4c52b137222364a2a2e40cbb08314f07f20c3289d1d69096e60888888a6a0eb2c688a5660c1268890920e6c84e94e22e4ad0b35c1e44b94f14e424989470e23643cc4d92224a4fc8191f04d1361cc2a87912e275212621384e8911211b24247b84f2621543649117c9333c9f)))))
(br 52
(br 97 (k 7 14 0x4a4b795b19e47c2580d8972ec4784a4888872745d95a1492424ec9391b4a42e93613623ca10ac91b56c4c4acade15a5bc679312424acc740c33c9091723e4a4938569630fe26cbb11123e284ad88f17626cc71827784fca697d1265249a8a79354a5210852722ec4e95a29e46c6c936174e5) (br 103 (k 8 16 0x5143d93a2ec5685e48fa2e2ec8192911f2da40c8b9251c42ec338928aa35ca7879897126134790932752127c484798d72c645ca291f1362b226ca2976334ef08593f30a574a49612369486122e13a184389534dc4a5390851364fc4e84183909a195591763352131c0e624c77a5245c9c9550bb12626c388850ca2da41c9c88510717665cb18f32ba61465065272a7a520f627c9d484a90851110e24842b46109abe92513f0e25a4638851de444198778af17c929534a531) (br 73 (k 8 16 0x4e8c515a1ca4842b46c8c52a43eab221427481a8a3bc3bccd26215a17c6686512b1424e4c51b21b223c448c509e17d030c50fa3dc568891b24f8851de538ac91b242176514568c53049886c8ac8c118a2f9792de182444b7a2e41c584948eb4949892127c104889610a21c45493122e7783acb794f484989ca578a392b1de42c9092913a2bc2b253c85a42284989ca1822bc3ad1113a49417c4e8af24a838b787f4dc275470531124aca79b22525b50b27cd7) (k 8 18 0x24e2065b4a68732b24949d9274cc25c8897d24a5742a4c53049a892927182112574b79172b2889b22da3646284f0d95f4c79ee0e62841063f8534a46c84190b272444c51112060bc3392b2a64e98e1ee1fc4784d2060945089d1123cc274c510322226c7b9b253820c7f1273144e8a712724a3044ac9fa226c8418758974949389d51c3649d93728e4c425c3f89d09d3cd4b42cd70c51b203a11c989211421f47f0ef2560de1fc1f8b38ba2752126a5249c8d90a203a889125d8334af1b225c4d8bb26214e2ec4e88886713a2ecc51ae4f81bd212b2174509311e67285791f3bc1b22a48f0ca2b44d89f17618a2743f8f721626c5d83f8bb4448d8c613e2a43d87f176398548f718a2b45d89d0632164daa663853c97a221522ed5b40c87))))
(br 34
(br 152 (k 7 14 0x13628c6187b13e40c27d351ca1472da54c5693f33c9d8c708f14621c612a42dc2dc60927194674cd24212e4844d8870e24ec63c8f9111758d0438ca08313624cb724a335710a2308858c124a3dc2a49a88724a2e8c719e948f22a66e4494618cf1521c4531032b41ca7b89b23e49c859990e5332bc89a18e584518ad0a71ca28c39184949112143dc7288710a2a44b8a718664c30d3b0f71262cc798654947d) (br 96 (k 8 20 0x13a4446c8791760ef2565d87b0ef27e5185d84f0c640c838550621345389989713a26e49c3d93b25235c1898a41c6f0bb175211b207b15e1bc99a528487795522e40c61431abea8653ca692b23e5552107b575112244780e8cd2122b4a690316623c928b6899ab2534888c524a53c668f20e21e41c85d98a35c6a4be87b14e2a47283da1647c3148d9d62faa7a5236462cac8a70f640caea221522b5090bb1d62b5252244e9261d223c23c9d04b8a30621e5592224ac4cc578973bc549125b8538b70de41c4984993a23c24c3895a2ecc3) (br 136 (br 99 (k 6 15 0x59c248cd0672b426c8506f15e21c5189f12b332429b22aa4fc9484392129a4e4378830f24a440c8553c20c3ca123ac9d0a313a27c56976272484c5) (k 8 21 0x28c6c8eb0ad3343c8668f614e2b44d8a311e6184bcd90bb272ad90e19e26a48420645c0d8931ae27a9e12640c40cd72c69595e3ac538959761b22dca303d2523285d8930d61e60848487125c478b71d61b25181e92912626c758a319420635caf16e58c3589b2ee3ac5da561175bcae9030d928c759091ec539121463ac4849591f1245386b8f3256364538eb59c5b8f20893645c43286704e678b71461b2848eb2744246b8eb1465693e16f2b64fc9098a51c94867ac629c8488489b0ce2745684e9630de4297625217d5245b9865186b91717b27e1ae95a52579de0e221c314a48cf25e4d49c95921226e0cd292bc25c959763ac5183987b16e28c2c25249c86711e2dc51a9e2924bc9c94d2aa848eb1f49d10918652c758678651362744907b20613615c5395e3ac26c9d59c5b8f20ce5e4b09552c6424948848bb33c3acc316e256534b695913658599214b3)) (br 144 (k 8 17 0xa315e3149389a8a314e24cc30af2ec2ec5389719a2dc5188947c314388791122741644e8671463ccb74cc3cc6b8bb11e29c6689b33c19c3d8710a60e2498cd0429763347999e28c5b95213f25e498790a711e1ec93a162dc08226c9d26a1f4a78958930d62ec53a3e618f7266728628bb25626c1ac530bb33c3144b8a310a0e43e90b2dc33cc308f1462dc4ac110c32564a467b0e21c9d31c1264fc7b86731425c9f8f717619c1e831d4f07a5cc838d71c42ed8f0670625b85d92614e2ec9a89b97329e6049a8e20a424c9a862948fa19e24c5386389a3c81882e89b61c5b83d17612625c4d4be94642c538c535c0845d99e44831c518674d4c78628d72dc0f261c4997d4a45d835cb70de4d5710c49d27c4bc2a4328490ce25e4945d99314e498cd3424d44d41c8cd33d3318621d03) (k 8 15 0x1271b22147485388b8d924c364478850d911e8491730c5b9ca1062ec4d88f1290964d49591730c19c258e922e438b70b70de21c47867936106518f20ba51c678b7214c70932761d28b935256778498a30a36bc2187b8d959c1852512b12e40c7789333440c748d919a3bc6398a2ae52c6684386188359c198cd10b19a0cc53146a786c8732963a49c8cd4ac3ac518d91ca838fa166212678c714627c5cc8386789f2e641cd92563e82f833272554c52a429e24c338af1463dc419521861ec6124a129514c695524a8489290320e4ac8ba72568a19071294acaa91b29a28e424ac9572729282897121242c2bc438959264ec30c4992b5f52929a7289588919e4e4394278cd0ca55c958ac8af0ca394893653558471)))))
(br 46
(br 114 (k 8 21 0x59ca993b29651c9c95529a5148b89c9176bc1ac1c4859ae2ed2114e2a4276a194f23e1b2a29072aa45ca683d8632764a45188394d1296e4792fa1c5213041fc548d74c45848b94711228e6b88b9b24889a94d28a4e4448d71ee55c8d92b22e136308388410c22a66ba4222e40cab93f3224bc8d927212484912624386b9092b64cc4f90320e36435c95a161824ad1723e46c25c858bb28e11b212489172b26c89883f92236453c9094d1b2449822f8538bb076164428611b224260afa26c930a726a4c4268210a21844b83f9b904f0be1fc4f8a7594a2894a62484c109325629c30897042144988fa2764dc9391b2b647c6b93121425c989525b88492718231a14e1fd2b13f53c4c54914f48484a3e1463049097626cc3) (br 84 (k 8 19 0x1e4428890894e4798bb2061e62eccf09b17640c678a731e4a4be83793514e3e8638f24f8b703d92910a2524988716e4486518a208638be99118e4f8f32565b427241d592da4a4c5112388338f317640c678b714917633c79a520e4610a70b34ac29cf31262ec24c5d93e2dca1107181634be8c29590ca21242935372448a488914e28cb69592726684787d00d4d44d5590512b26347b9272664ac9a9854e4d92442bc7b8a317629c4ac9f8a322459c958b32dc2848d96d2125e49307914f1261c529072054508894847481096d1d24245da8a60814c5b8931464ac5389b176304612b223e0bc298b713e1943f87909f8615f4cf4a531) (br 154 (k 8 18 0x2c2484e29310b2031d610caac94533c758a314e24c98a521de28c33cc718431ca389f2ae4ac308b189f0b2889b214925255c5e5451265d407429b426c83a4949b2388bb10314e42c908d92521766385d92914e9c8c2508538ef1762222cc5d99e16e2845d8cf31c47c5090b14629c498f217629c9c8930a628c908518d719e949071847d1392b632a58c95ac22c288829865266604a39110a1266604889668182995939a654a789f94758451cb0a224f89994719e0c619c4d9613bc6124445c9592723651cc892122216e33c1ae4445d9462dc633bc4e45d8248912166b8a308b91f444d927c89) (br 144 (br 129 (k 6 13 0x13129e11215e67814c4498a29c6782995f19ed097d27c524ab96d2625546083e955062284488c127cbb11119e5f53925699887) (k 8 19 0xbb0962842f94f0b24a46b8af0f30c6164608a314e26624c318594a48f96e21c304c319e26c1fc418a306f1363ac518ca1463d86b8bb4ac154a711f26624c4b8bb0320f635c4919e268628250f6154538248d71d619c51842a489980726217c9d8f30932bc518b706f12629c8396d2166b83989733c7903130e26e124889291123dc550890423143141086b5b45390b35c7d0eb2962dc2783114e1349c9490d62bc62860a222eca117d10765414c3d84242488832911326678d70650859ae2ed493aa1543043e8d7444892449f16d09a072444a11761261c4068650f64884d89f176244cf0a719e6188591f27e4cc7b8af2d61cc939392b258c21c7582495e3e8bb314b306b06b2dc3d8c319e42c5d89f07b2160f44d86709723642cb714633c6185193ec382989710a23c6189b1fc284aa8c3304c7)) (k 8 21 0x6c8931463341fc758a31762cc8195919a3e95518214e5b4a68c1284928c09cd0a26e4c4991212634b69552b2488678830fe3ac5d8c310e23c27c7594f10623c538970a630c318aa28c669310ef14e309071031b228c745390a70421884f91f16623c518a712612b164ba89a18e29625c5f2ce948cd4441849292b12b1de33d294c4790590c530c4f94716e21226c478b70244993109f179714d48d4ac24c477a5214e2bc618cd18e8885b85d8ef0722cc9c92619a3640910e3e8819171471766387b9254e46128447c9d9332564e45652507b13e818c30508a724c58c518af2723d8ac9451e4b32122fa12647c619660512da47c8b991684be95927c3119128a5ac5b4b594729a289090722c8612444e48b97521646c7799109119e1e42ed790cf59d110ef25224c1bc418bb13623c498a71d628c2aa220e8b722549)))))
(br 84 (k 6 14 0x4c4498cd0723043089117607324c5188311723e31c9f18a3049886c8930c628c5988318a27c911945b8a11471792ca51c9f12628a8495515b2569c8308c504a4242c9422dc0ca0ca5b849832b3a1bd454a4aa9824e889) (br 114 (k 7 16 0x6c8792ca5bcc98eb32251419509053326194569074e44d48589c91710e23cc7186b0824cc317618624c9c95a3088f92b12723e8483d8f724e5aca38b72129c9350930c235c2c87116e24e10509274a113515e27cac893a12584910930ca364c114f256194308a10bb30c1f43094f42531) (br 99 (k 7 14 0x26c3093111e42c7b81399a304628ad93921213504ea78eb2124e44a4ba9351e51108f0f6444c12742dc2eca305da524ad311f44ac3389b16e3346284e84e8b730c4f8871f42c94213e2743782f0f620c5185315a23c004b09592164c41fc4e8f23a42493903736427240c9f16623c3799e0ca1f4874d471) (k 8 20 0x59c439472222844487d0c11d62ec988c52924949395e0f25b87594529649c859ae0931d69593926e424988628d94949389c9472de4249894b0c526e3652524e6b88893123e67a7e176304388388a11763047492625647c5d8eb445171111172bc9884897622251ca593124e244859ae15e4ac9388936450a6a1ae19c2f91b11e6fc6291715a2744d92510e1ec2748d8d933c2849889291724eac9861764c46787493149415e3044e8c51d29293545c9393e8189c85b8a125251d2b0a31ae2ed2f13f2f29884e85d93715e88a121226744e86189327e4cc5ba562242ecad47c1644e8cc93147c9aa4e18249c748af45cef0290120c420c60909154164478e204e5844a49c9354445b8f20ce2dc4e47118210e24c41922328378a103309259d1108f0e24988708f1ee3cc988530e22eccf16e11733c8f9290f23acc31f426cb08aea5215e25e4ad031761c511314b3))))))))))
set_option maxHeartbeats 0 in
private theorem closedC5_2 : ClosedState 238 (rootC5.1, Nat.lor rootC5.2 (Nat.shiftLeft 1 92)) :=
(br 116
(br 97 (br 98 (k 4 8 0x1063645d86114e126564379222dc29c99) (k 8 18 0x13b25249cb69630722dc4192b16624a4ac948378e624458c9588d0832cc488952bc1d41443b93f11a489466c88d92b24c4948b9092e246ca7127145254428752121de40c4986389720620631d271b44288192b63c2f17d12a4d45189b15e12720c578a31365bac613518e49c95a3ea697627a25c5b8770d931e5348f9150ea508b3050ab647c3a8b70fe23e95ac628c28c5789595312619c8d88f1064693b1b24f55514e0ea5149591711b2561bc9d85d1268a8539171468f92225225e4ac4a4a1122779032ecc1067a62504252a09312ec4a44ec4a9094c4af098a6a1bc5b8af14e2621bca31e44c4a2828ab223e3794f10318e518ac87f22e5f48f1092b24a42293d23446c8b91f1664a495926608349350ef10a40cbb11a21c4788b8ef03221c599265083791b2721244781bc8f12646c6911a4895a2a229c578a312b0da24c910b714e24ca10b20fe29c208a1159282638912b499)) (br 132 (k 8 18 0xfa244438770a913e534a893727a2245693107314629cc13bc5b85d94f16e2b4a38a4839953292bd9932de9b85694d322304a896f0a33653b0ad1462dc4c8c12929898e0c628c398cf14e9f85d9330c12e24cd2f26e1961965093b52429ca193b11a1221a44489b14b2cc5399e55c578b73bc2d25c4be96b304a38a14fc55ca88712e228e47c5d87f2846098e23e4ca4a5842044a94716624a2dd1f27227a21cbb0b311a1a457860892a3e4ec989412722ecc73bc4f43f95b15251c5691f262216364122364b315e4f94730444a7e938658a128e20c4893f15a304494938568751463051f1b20ba5d84b88b1362bccf31d1b) (br 87 (k 8 19 0x9508f08a22c7f0ae2446c83f8730964f839945129112959260ae23cb709f0a1256608a913224e4dc9f8fe1325445b93a6384498f2b224c15cb712b12615c329b22744397614f2564a8a90999295c4712a227454c9d85124e5649131424cb59310912ae2a62b5314cccf16b2a64ec4e8548a99333144ea7e5246793541c978818a498a55448933159122554c10c508f18eac9692824d52726233d2508b09f2a4598990b30fe2651515a0e25c4a093a11a13e4ac9ba2a608a709d0450ba3042a4608910feac93e25e55c95926628568910ad1229a92f33d1709a8912c25444e99e1c45087b2061b21fc6798e11655c398791221c441982264314b089d15a244508609551224689949d1b) (k 8 17 0x8f13e5093f2a21b2929170a9952274538b73149788f8a087f22a5482b87515a4a4b3145282584598d92ec0ce20c639760aa18e4f4b1929504b096650cc51960fe2a42dc9d09f2ec2ec4e88d36427c46c94a825845b98a4d8c109d11a1d4494c526a4e440c4e94327222c439762b44c9229382ec9b0c25bc5491f1892e22544689b08b1365d89a8a92b42b51f25e25c948c733c9289583a9250ce5987f14e07509e4bcb314627c5387324c4698232d31))))
(br 108
(br 97 (br 114 (k 7 17 0x23e5f44892b2524d449848893941082245092bc8d81d49a97d4a4a893b04f27e4d51f28c104a716b31e0a45792b22e5e4209271665645645384116624c1c9221c428c53929126a89322ec514b696324e11e4bc5391b2565f51716647cc1) (br 99 (k 7 13 0x2de4948d92711723615c1d48f24a19cc119a2b24449908513a44433c7b0ce4d44fc9287526aaa84fc16a224d52b14515135a524994e4b311b23e45c948b326a2bc45c9392512527e20c3a95e9c88d95f0d628a504af94f65c8f83a91f4d52b2844d44544ea724448f94608d1292a29aa3e1bc0a21bc4689b2565099a1a4bb) (br 89 (k 7 13 0x2ce53c8a8488c145c9591f15912628a4ac051595ec244aaa9e276244aca721753f12b28a3146089113a132274a719e22e5c4a294f212454aaade256b195e1322723784e84f25e5ad5b23e174304b089d28a8b93514526a1cc8fa56938be89124a5bcaa91125609b2c24e52512f4448f22a1634e4ac895132454aa92751503) (k 8 14 0x5149e98f34224c4e9411a14a447c53caea5254d110772f60aa2e82e841072c28930ea50c24c1497b0b235c228a30ea4e8912b29a8b893527a13a9589a93b2b251483888a565389593d18a28a564a710a5d89589317658ca789d09317641c9e92b132a094223e3049f92712e4e426a5d87916d0be33c0f87f2de8d93f2725388f1dd1713d2fa24c9792b12e45c8a89a91122a5c44789a89aa766b8ac9454e4514b08914aca708f13a2545ec3994f1d449c3b91528a46c4e91135c234508c113ab88be899222454979590ee5153928c4d493963136292584a889127a49c9a89392b195452ed03)))) (br 96 (k 8 17 0x8b83518a0442c83b87103651447ab21d445c1dd590e65d814841264468aa95112b5141143493b24e545850da24eac891107394444958a31165444a4aa92b0ea638e52340a63945bcbe927096495171274ac7304689931e9e94f2566391127c2248b8571ca23c4ac8b8911292a28da8a494932bc124578a713a04e12c34943126929110af17658c6052521646c41c60525236a086288912229c4fa22958ac86d0a64ac3784b0a12f25a4a09322ec4991122a1768da0610314e498bb16f09f49c9289294e24e29cbb56429c5d9592c613224c4f8a74ac97a228b89399114227c42c930a717624c8390b56442d292a2729ae0c6284b789314e2bc9991123e2c21dc9e8949251424c92f12623e494a28650652bc94a7e599570b32ce554b88144469464f84f4259255548d9712bc3494731d09) (br 93 (k 8 17 0x16f25e4ac9c9512521461bc9492b58cbb84d4a8929116a286f1ca5791f13923e2452706f23e63cb587324e204638914243944544a8492fa2529398f1e6578c71222fa63c4f45d28e50d0927c1444a43792f174518a09511464a56d1851462cd0924c5244086710a24c4bc938978890ae4883f93625e5bc5051524e494a112f10e538cf40c2920de1fd6d24c5783b88b0e653a2e10947c378a312e21c4d8cf31ccd028915334948af2b221c5984093e31c454948af2b221c5392716627c5d1223ccc507d10e14433c912520924d49c92913e508488be9a92724f4871291022448d49ca9) (br 89 (k 7 15 0x2044b92b2064949789f0571172744f8b192925e4384896b4ecaf0389792729b8870f317745c3995d25656c8183113a115612529384543c8730f6959250a12721c4a89111d47b8e513b0fa1d49b93f1ca1593949fa520812aa2bd3f49c92a121ca4d8b08a1282142254aa925424b88af0a11d44d84d9272b69c88f8379424d4e521cc70932d64bc4949e93709e4bd4927e31c1cc8489128a0f22451724a5787995221ccf) (k 8 18 0x2249b92924a1261244b89b1064a88d8512820ba4882551753ca921213723658d11132524a088911b284264a088907325650a2e14e20c4488b8cf10e2645111e11e5649a91b1c4684a29a911e5c43ccc3a724dc3cc87284a933472822d1709397d2b23989d08927e5bc8aa2245c9f1410ae1532522752b4449791711724a444cd2364989393713a45c0e64a9251224a44f89d24c8d9ae40c4089912b12e2bc9c92f25208227a204950ca2e91b0bba364a44f89d12e4c82e88713225c4d8af4ec1a44889910e35c26537334a73145188d8f72fa264479590fa3144a91109f29e46cc193633c4acd596319e19e264a993649c1364c8c51ec7309d1350de508950fe1a446c9286b27e274939ab21c4acb18950f64f8cf20c2848484e93b494888b1a365184c91b0f62e25048d9064e48b92b1392560812828aa764d8a388713e0a323643a5227eac93949c54c4788312b1062088d8e2284af2a4c7)))))
(br 132
(br 96
(br 99 (k 7 15 0x4583d96b2e6398b709930c32c4944445b9654a413c3a8b747c4f49730c2a4889213ac9d1632ce4fc9295324211e64ca98992ce4fc568af16613e9285096f1662a5214dc2c6ac9732d61a45ba3e7b84c88111a14254c7316e2cd0b) (br 119 (k 8 18 0x25cb78b787b27c2b412c9f2662664fd7d2225789996e16630c50ca998d0ad16ea3a4a2a48882b49f27e264598c30c32dd290950822dd331224e88887b1222b4618770fe51c5b88947c5843b8ad10257410456877254548668af1521cc494410af2de54c4e8a92249889b89d15a4c4b8921584650a323e12c12ca5a5e278508ad2c614627449ca586312e9793735c4dc5099a24e4dcb59112bd830b087550c2889d28a564911851852ccba8a12c20ee224911330c6274c58a10ee3482599b2fe2543997d166444af27c4a445877106334998af23e5b85087f15a13a484a2856a969789495949cc32ec2bc888a393b12e4449d27e4c41ccb884f12e574c29211765349795b2624457d0771122649f8ad16e30c5744b9ae2bd290b718616e8fa8a2ba51c98921584a7) (br 144 (br 148 (k 7 19 0x29664cb396335e2a45d8a7af6152154349020ca478b717324c2dc598a90ca30c411632ce47c634b19952f653c498c350d790a5b825e449caf88f22224cd997313aa18b197953d691372760acc58b729e24c63cb189316e4485d9711064e8a15841ec498b1a9e0725844089354c53cb39534bc4193b13b5055d153266504a1850ac253c2825d85087712a6b92610b1eea784123e584b7186b685b9591261d4cb8772c215e9d96d0934fd7d) (k 8 18 0x5c52f13a49c9b93b0bb25e5a4aa89db524fca69122962dc30d3f1714bc2753b614534618a314b4c4ac92524e58caa8aa8a32369f93b5cc32c938891462dd4f09d12619c554b893129a4bceb24e4ec634a196311e1025642bc478cb54cabaaa2eaa08ba97d2b2a68b399d2c6236af97d2ea534bc9256a48909333658c144c68beaf2644b88e49795655524a5b4224ac9430ca5b54d6142442dc9d14117d55492a36b985d4479852be1d4da94d19111ea9979153122b89261224ea9e9996114d2a64ec5f5a10a30761dc4e88114e23d8f0578bb11e448a95641962cc8fade2c247d5d12e2a4bc82093a102634488732f22a42086593a5857109f15e26e2252f23e5d9260813521dc5994f4dcb984f8bb09f1dc448651675e55314d1464949d2344ec5796e7b85989129e2dc50c9f8a70a71345d88936a24a52c4494f28647ac215227c4494126613e6581d49f126598a18bb35d5317d10216ea69412750b)) (k 8 18 0xbb1023dc3dd6b09e0aeac85d9b512652ca292230c23e4cc658378bb2662746589327c5a4ad63c32e53d372165fc9e96123e4ed594a45bc9793b2d22742ecaa88b12e13d4b0af4cd2512f30e13c4b8a591f26e498489311263ac5784f48d12297976888a089d2de2961aca996f27a9b88583f29c54c998932bc8f89e95515a2444f8b58a292230d1f0a34cc2c24091f13a4f42595916124456a161224bc2b8929292fe3ac97b1e5ac1dc4cab27b89e8c32e227ca70198eb252274278489334bd710672662755524cb323655c07e47c9f0eb15a5984a49ea3649caf2a53f))))
(br 72 (k 6 15 0x15b24e2044e82c88125e4449892613a9088712a2fa1e43d91114522c7b89c91b2bc538bb0b30ce4448d8f727e2bcad12e10a204568af11e2cca933c4c8538b31422b4ac85d13124e13a9097616623c3b91b33cc3) (br 76 (k 8 17 0x10e2a44095114222c5b84d8730ad16e3fa161662ca494a488d927504328fa4f45684587b1464388d9870fe578888d24e8a790b2e62cc51c9daa6102174ac9474fc2cd250ad2b25aca88a10ba2dd1f3dc29c9d91b24e31c24c9e8c72c62b4a10ad24a5549c91b13f50446c948511660fe31caa949504b711f11f664644b9a928893a6188910b12614651c4d88311655cb191114e7783f89724e619ae13714630ca9a3e49c47c888c312524e26c6190b2dc518af31c8d8b29392a4cd) (br 68 (k 8 22 0x5f1ae1bc204cf13e17635c4d96e2345783689d17622c4f82044e96e28ccb284584508b71166689e9752be4bc4194719a19a5091f093094aba54ca095516e644ba8eb13a254bb1061cc2344289b10e10a19c4cc4e93e5799e335212a4568908328a8a425049397615a2dcc186547c584a7094a5e29c9386524225215a2752f2dc669ae21c1943388d1022742e8cd0cd0f621cad14e679de10622c2b44099a2553f11b24e1942b4871262361a42487314e0be27c9d15227a296a893914212646cd71d61a4ad32ce5) (br 84 (k 8 15 0x15d27a54c9b90b27e16e2b51f0772aa9082e87d1361bc59c1c8770ca468318831d65b83e92927cbb09f0f606327c46aa60b22ec47890aa65cc7312116e4fc2dc9f20c7f09f0ad2eca989b1532fa2044f91b08111e4690617647cb32744a4c593d23e4dcb783787f26e3989e8773ac53c8f95a2425bcb30bb29e29c52453a7a2743e85693d3ac9f0c724246c4a49e91b17c3dca791f03914e2748d88f4cc598831f4b732c4fc8597f2724bc5b55b28e09323c9e8cb34259c31c38a8ea085694128a28e3893d20424c4f9471163bca9a6213d25225eb8845a625d843881262604ad47c5049793d13631c388af27e27e24c4095a8d8948b332e2bc4388510b26c468638af27d2133c24c6783f89323642c5386513624e42c53aca418bc95a4e4cd) (br 102 (k 6 15 0x118ad12730c578bc87326654c5688f10e31c578c324e2da30c56a3e778a707f1de31c6192f1021a41fd630af35d21) (br 97 (k 6 12 0x9d29649c8f8b714e13a2b44a456a3e50c9397616e29c5d95e0ea23c94854d6314c4e8ef2549e89e91f14127a46c25c3a89511a5ac5ba3e5d98e15b2c2494a4a722b44944694e24cb3) (k 8 17 0x53c7b90b06b47ca311f2723dcb30fe2363dca791f20c3bc5d8750a623c9b0b31ee46ceb0832bcab8578b71ca51c24e3f9761768585b94f1ca51c2dc7708215e5689e24227439aae4687b89d0ea2bc2e8811664384d8632162dc5787308b0fe24e3991f04954cbb27c49c7b8932c62044f8598278b347c49c348318931d62153d27cbb0811765389292909d4ec2ec9493d139495372361ca2cc3944e89353c29239490ac2174531f4b708108327c5b87589f2cc24c858eb2664c49384993328a4e4988d27295a658538e527a49c8589496f2f62b426d2515315d494a294b4bc51c2ea4e08311a56c5052726e8d87326224ce512f10652cc891b25249c858a09992da42c93484bb08713e24c98820c49976909964fcd7))))))))
(br 136
(br 96 (br 102 (k 5 11 0x14e51c9b881176988348994bc4bd1b0bb2822b48a92f45c644989411025a52b09111a28521) (br 117 (k 7 15 0x11e51c9591b0c21cc22e4851b29c1042a8913125a49d18e0b493f29cae8af14258c4e8894ac5b4b192f16d50c6a52b48424c24c9f2c65983098e9489092b0e6284578b31212566044893a3524c451c4e8811264f8979592a25988912b2ba545214a4bb) (k 8 19 0xbf8f31de4ac4ac4589f12a8a88f0909712f24dc819531cc4f88315523c9318e22a4a424cc4969132b68ea1de0d24f85b8570ea4a8c712b1de54c9b8c71165098a2520ba1e4948ea14f4a5712b21e62b44c856a2a2a627d292564985692b29c27a9492f2062b49b976988c488f0590da0952e28aab298922242242242bc9122041cc328790956a4a79172b62b49894727aac83149fa565e4ad92f26251ca893222e4841225b4b9955484ac9472628a91e15e4844b8a10a113e204c50f2265530a315e58c4696d16e4bc90a3614e454778bb159142674bc96d29e54d2115329e50c4f4b49652ba9fa564bc4bc9f92146d2935c4a4b693d26231cac85b93f12e28c48a3e2f22bc47c8f1662569491b24c47c90895a522428d94e14246c28c5689592f2624aa5240cbb0b29794a490834859132a7891274c3))) (br 72 (k 7 18 0x3996314654c8d84910a1d4448ad2b22544085d8498a71d68d94f11e15e1a4538bb2744c8ad0492a25f4b78ad9512de3ac989769c95930c9983291b11e204254a48c314e2ec9d2626788a83f19e19e6b83886919430c45a361de26cd593928630c598712744089912e29c5d98a092204798a30a7136ac8a98771466343a8390925453912b2825b4b09310c25449a9032b42ecc511b29229c58c479531325650330ccd) (br 76 (k 7 18 0x2bc15c4bc8b91e46cad23e14e1643bca08fa2063ad9917329e6f49c8695249d09fa621d6164319031061cc5b94216e20c3994f2a22cc308691312064dc0c9a916653c3095a3a95913f29611ca896d2561a498a3e29e17c758591161943b8710eb10440949274c709317d09322c6395e28c31c3a96f2dc2624ac3a95a1ac5089314645d1f08b15a23c5b91b10228d330989334ac8f88327251ca73344486192935c31c3e8d718613a5389f166254c5) (br 68 (k 5 13 0x1021021a5a912665409261ca89022bc2b88f23627cb715a0bb22e2b4eb32c2042bc6913a21cc5) (br 156 (k 6 14 0x8b8431962bc32cd710e2b44e8c50c7252618b79291290fe2dcd71963ac7d06298e23ccd09d1292fa454b79866146b8c52660ea624c295a13a4cc3a8fa18e66a9e18624c478a70cb19a9b85794911526e51cbb31d31) (k 8 18 0xd709330c5b88f98e3342ecb795b23e1152bc538cb2667582ecc51866b84e8c318aa785b8790af18a1cc8186911625c658d8951236484bb35c0b4658a391b31ceb09723e24c454629512422568fa361264789089712a63986b685b8af0f21d4b28758a332c4e85b48fa36274c31f4584a19732664acbb89b03398e40cc31260ee1fca329e18a21caf0628d21269b9771d623ca733455c3c8b7b3256ca78998c72de4dcd8ada184b88638be91553c4549b5e431c4dca695b2de4cc4791f124beb4298a9210e1a44dcb798e1f43c83c9212a22b44986118a1762562ecc7166b198629e20c398b69661766588b28e27c4f4a599b29e51c9f8a389d46cc73ac2ce21d2113e16e30d2b12f15e54cb194f13eb78971672864acbb96328e22d1b13d28e50c4589f23632ceb0c515a3ad3f35c0f2b188b16f18e52c958cb1868a8538491ae9f9334c529))))))
(br 96
(br 148
(br 97 (k 7 14 0x3f88f1060d2508598ef2b47286b865072184388752624a8ad91f28a2c649c2744aa8252ca2af60921663bd452da1d4514a096d0ea188990a70ea72aca4c431c7291f256a796e24e454518971322bc5b83cd21166538e511f14e28c908550ca1a472976ac89589911e6d4c08cb14f1764fc3aca195327e4ac2a96146c909593944e8958ad2cc93) (br 117 (k 8 17 0xa157439857cb715e4a829ca11021c44485788d2c628c6590654820979112584a1853993154349ca11a204a38b731c28c5ba4e2ec5989f1512d225e5c58f282584d997d0932a6394a0a6e14e20ebe9b350c284d997d11a574a08a78af27620e4dcae88d27653d61282d48d20822249d9612fe35c9f90717616e35cb18a91262ed3713324e24ec98b0a765442bc5d91aa18548b198f33a63441d790e2a189f8b314604d174895857d0a88b712629c6ba6eaeab20a21d45b83a9260e224c810c512a2ec409520e224cbc8149021882dc538bb2fa1d49f09f15223c932856d484296ca8b0a62266598bb302564638a588b0a393eae81e8292665a4388a1082c09bd2ca31c599534ad25) (br 107 (k 8 16 0x2c258cac8a7a762de52d370810d6564a593b09651d2728629c28ca187f14e6a4988934941fcaf83295e51c4b8a713152c5d9631814948585d8b711216e45a36958a78971322dc25c4589314e2dcbb0bb12e1cd2708b12a5e44b8a71121a51b39425c5789b93e15e2ecb71062564c49793b15e4fd253bc1fcb68a721605e42c538de142674a59372de6145846915d6a4284b78952a2b6afa29e41ca184547f0d61cca321627e53ab268418c3c9272361126a4be941174614510a110246c614a885ab6851862a9e41d592dc1744fc790af1a44fc578bb2de2868390b56428c57ca71762bd6d24d21) (k 8 18 0x18a0da548450d62b44a87511212a12a9386d1ca352908ba22a112a79310951125449094320ebe92563c5e4c287b04933a729612da18a9d8a185489518a9d8449611bc5da6e53c2b44a8449612fea7a2a24283925564d08c28a914f2a21b454892854a9e49d8f1bc224b190724aac8e52646043a8b09372865949ea4e24a988419a51792c64dc4f9ee5745d8a79674544850724aac91a14f2a25044cc4927c5d8f30a292a31444849236958628490ae4c45d92528a1e64cd3b3bc4785491b24e152b188a9465ccc71ca5b8574af8afa6654c7ba5615c478a88751123942b8b310623d2109e8e26a4bca3649493))))
(br 144 (br 84 (k 7 13 0x7f07f27c53c9304993e2ec4485d92b0821a4652629b8b18b723c0fe628431662dcc723616e22a20ca79264ac4ac499151425548914e42c20c4098a6689d08308322420853c9d1a49896d18a11a2dc5795311b126204629064ac4f89d4cceb) (br 180 (k 6 14 0x989512163c8134ce82d2da4c4790c514e2ecd7204504a890b2b2448a988f0b2668858bb2361ee408cd0f23491f1312b22ecc306b8d224c9d) (br 172 (k 8 21 0x2546b891102276122a990730a29e6a40e9852eab0a2a3142bc4f82d0921946188f0c315e1264891a14e35c928758c55848113458447d790d73159d1311312165bc2e9ae454668a88839ae45441cc32544c4a885d12630c9115314e1246188f0771531665543898a3348118e2681c9370a20a2488622c80cc7b9763ac668f31ae24435c468ae1261ec7989114e35c730eb14e27c6b84f83f1460e4248550e60f44696f062134169151153356120415e2a8cd1224783942e8419152342ec9f2bd5322435c3ac6593b1ae4f88d09f1ee23cb095e1de27c5d88113f2762bc668c329c63a2a11e1b47582e92633415d2aa494f708f454af234618795e469) (k 7 13 0xbc53cba89f0ba624a112a2e22556d02e8c324cb588d1a42746584aad628c2744685d0aa12cca88f27c11e27d4f24c5045096e24e23c8d8499332d67584990b35c1265aceb23e35cb084f89d505950eb142174418f31762345381c88d33a5ac9796e66af244881)))) (br 152 (k 8 16 0x669470ca1264dcc48a293717424c4796f33231cc328e4a8911020b22544795326624e4ec4ed532c20b263b820912ea5f41c85919a998c75c5590990ef16e3353318e49cac86685928ab8af2126256a294f26e0ba2dc9b89b89f2ec4c8a71941fc4c8ef16e478c715311e2049b8ad334a90779272a64789f969514638b994f15a1022dc32a5623ccd0a7a7e1a477865c7792b664992451f18917111e27e4dd1f24eac85b96f2c24dccd1ae31d0b0ef2c240c3dc4990b1ae1a5690c70aa9512d2a99795cc819321de40ccc97956525) (br 84 (k 7 15 0x4dc3f8ad1172245fc83b1e2ec4c88f11524c8d8b70bb16315a9b8972ce53c9d85b9272364ad33514394408cb11e274518af0c715e4c85396e49c4f9590f70c563c554990f627c4095928a8b9d611e5e44488b8a12561744494e28c29c99092194408539451de20cbc96e32ccd) (k 8 18 0x1d6236334ad08b274728af18f1ae53ca28c527649ca390b15e4f8c312722e23645cd722a22a578c30731d645c8a8799860c851c7594e24ca28c718615e30c6d1332167285d1a431451c0f58131a194590c50721bcb58a28b2c898924442c4094f3349906722e24c4088b9670935a4b0989132204ce850aba7584f95e18a454499692ba20440c27d172367584c89f2bd951251262bca991b14f13ec48aa2dc1262ed171de2562ddad0ad204ae98933425491224584448628f745ca38599032c69e90b28628a4f493a6e13e35caa82dc4c98a29cef1661326390349449c488eb4cc2ec668eb2c61644892726610259d155742ec28a8b8c749cb093339559)))))
(br 144 (br 84 (br 101 (k 6 10 0x5c45996e3142dcd59261a4272499062c645c9995f0fe5d86384988122a0cc9d1164f8638448ce29c498c516322a314a991646ccd) (k 8 17 0x18d22a9585329e0f620c4f89ba2a11a4545b8c20821a49d15f0fe27c4e85316e5d9d61ee0ba338831762522ec4193e4d8508670f6234438b708312b4c4f710313e1a44d8b316e4e95e07120ca986713b23e3dc75883272598378832b21743395e0b24e43d9591065388d96715e22c3397624431c9f88b0ce20621c63a4e083136639070e6224328838650210bc4d8bb1121fc5d07110e1fc448650322882746393749d8f2bc4893e0826fcd496f2a61444889d04089126e274b31592aa2040c89129ceb1764998a23e23c4189591624c5398716346c23c4184194e10e24c2844691e29c5243390314e23d37454af08310e10e5391f1026290b0eb0f642c4d8a98832726291b31ccd04d88b1261e4448650492ce0c88d0a989326d6d0931a49f08b24458c54c4d8672bc6388f3345d8668a98c72f227c308cd53c55ca49351ee5643dca7a164bc9b4c4cf)) (br 148 (br 52 (k 5 8 0x27c6384da4e4d46b8c30971962ec4588f29c27c20cb892b4544e8bd8c72723bca798635caf) (br 62 (k 8 19 0x5d90b14e274d70bb1ae29c3c985296654214caa8253c5d0cb2346183cc57ada0a44486113a3a8a790b20e47c3c9335c4224b09bd296505390af14624e4bc9591f30c5b4b191b12e53d4119d2665854b0cb12e2bc1fcc71861e62bc31ca58522243089d1d54975c5b4448790792dc9305785129e2743a95d14f0a3274811de4e4b711621c4f82544f9765c443939116658524bb2a628c4389395e63b1e1864fca98c58c32f657ca99394545394309f9ae2be2eca58721e5710f726e41c31c5d9076ac24c8593b2a6b08a757535) (k 8 16 0xdb90728c418af19614e174288248b72bcc509f2e247c9598e10a3144188d26a24c3c97d30c53c3a96f24e3ac5d83d8bb12b29253c2a9d626cc513332c7983f8a705a2bc5d9ae0bb1b46b84b86b83a98a578b314e2a93e14e24e32c53afa35c8717b25e18e338eb0ef18e28c428bb1446588a8bb16e5e57d30c32c5d85d88b27e6b8518550721e44b98626c935b42bc6188d1021861fcbb1e629e9c8d712b27253c438f31aec784295d0621b42e97127230d7d0d718631d3503086d13a6142e88d3ac22c538871026b84e8930de30a4697d26a618b20c72bc4391f0de4d44ac274d713621c811860b24e4a491a2487788b0924d41fc9d15e1b4628578ba1022f25045d5b42d0c330e5c46b8770fe18a32d8f10e4d43cc538b314632c6b8ba19630c8d13b2c627c3f92718a32c6b862986248930b71272345915581))) (br 156 (k 7 13 0xcc9790b32ceb896118f2be24c479376345b86688716e27e2f25c55f4c41ccab9716057d13f2a658d3516f16e9d84593f22e59cb193b5044d45b8598b73ac3ad3b0b72be988638b724e658c51227b8a98c526a5f424c6288f33533) (k 8 17 0x9f26e1cc6382cc658722e8988af14e2cc618530bab686918a18a29a3a88d2820ea2446b8c318a168468338c511e4893a1865e4b685d122be8a88d72625f4c089d1764085382e9764cc8a8c5102668658eb1861746b8af10e19a1e6618870cd2f22a25747bb122746946291529a2eb72176a0ad62823143148ab8a1642ec728a22741f42891a5b97d0bb0fa4c45995109d10e2c8cd2044910b1ee124a88910fa274628a89312f227435c5d1312f227462b721c8759c5262408f212635c668988eb1ae27cb08b598e8a88113a29c27c5d8d71ee4ccaf16f0ba24c5388f2f218e8f98634a9204a1a4758cb1261d49389d1ae0da22c6b95e27c408c50d72826244f875236654bc8c52dc89)))) (k 7 15 0xbb2ba1fc3d9412f64fc518b314f27e4dc9d92713a1764dc9393b13a8591b26c1fc4d89f1764dc598a09732a64e92715f27e5cca9a367584195326e5049389d0f70f626d1b2bc504264c894118e27e51c63a362eceb15d2722cc5d8ef49c2dabe8a0a4e46c4fc7596d236498bcab25798a13e504598610e2282639352624dc938e514927a20c63a366582ec454a293f2faa4a164bc144ac953282292988a0a7e4dc8d95e47ccf)))))))
theorem closedC5 : ClosedState 238 rootC5 :=
  (br 92 closedC5_1 closedC5_2)

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c hav h110 h127 h111 h126 h112 h125 h113 h124 h94 h82 h85 hF
  have hn : ¬ Goal 238 c := by
    rintro ⟨b, a, d, hd, hlt, h⟩
    have had : a < 238 ∧ d < 238 := by cases b <;> simp at hlt <;> omega
    exact hav b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt fun t ht => h ⟨t, by cases b <;> simp at ht <;> omega⟩ ht
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl | rfl
  · have h106 : c 106 = true := hFq (106, true) (by simp)
    have h132 : c 132 = true := hFq (132, true) (by simp)
    have h84 : c 84 = true := hFq (84, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h106) h132) h84)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = true := hFq (106, true) (by simp)
    have h132 : c 132 = true := hFq (132, true) (by simp)
    have h84 : c 84 = false := hFq (84, false) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h106) h132)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h84)
    exact closedC2 c hn f1 f2
  · have h106 : c 106 = true := hFq (106, true) (by simp)
    have h132 : c 132 = false := hFq (132, false) (by simp)
    have h92 : c 92 = true := hFq (92, true) (by simp)
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h106) h92)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h132)
    exact closedC3 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = true := hFq (130, true) (by simp)
    have h109 : c 109 = true := hFq (109, true) (by simp)
    have f1 : Fact 238 c true 0 rootC4.1 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h130) h109)
    have f2 : Fact 238 c false 0 rootC4.2 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88)
    exact closedC4 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = false := hFq (88, false) (by simp)
    have h130 : c 130 = true := hFq (130, true) (by simp)
    have h109 : c 109 = false := hFq (109, false) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have f1 : Fact 238 c true 0 rootC5.1 := by
      dsimp only [rootC5]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h130) h115)
    have f2 : Fact 238 c false 0 rootC5.2 := by
      dsimp only [rootC5]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h88) h109)
    exact closedC5 c hn f1 f2

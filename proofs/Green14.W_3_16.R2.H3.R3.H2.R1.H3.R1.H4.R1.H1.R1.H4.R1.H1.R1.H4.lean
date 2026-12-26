import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 141)) (Nat.shiftLeft 1 148)) (Nat.shiftLeft 1 155)) (Nat.shiftLeft 1 162))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 169), rootC1.2).1 (Nat.shiftLeft 1 78), (Nat.lor rootC1.1 (Nat.shiftLeft 1 169), rootC1.2).2) :=
(br 132
(br 160 (k 6 12 0x6795b0cf6444cc568aa1023aa421b635d132760d942c9da564442664ec9f97d2562dc5da162564fc898db1ee002265731b255d2322262832c4cc5b8fe5c4618b895529a2844395b1b69196139ce5) (br 136 (k 7 15 0x4bc9f88b2664ac508db18a4143045b905176a685448f94d3bc4596d256644b08db5c41d47792b1822dcb895135a1de4fc458cb1b66287584389f30c458cb1b6828da246aa8629051760443045690522c508e71b64bd2115f2663bca681195b0ee8f84f91f1de534bb0bb1de4e49193f554d1) (br 156 (k 7 14 0x9795b27e33c33c738b725e41c5bc5dae60872e2415616349faca3665847389120a4fc3faaa20e30c72a9a15116520a678c50ef2ed2f1162dd130d716e39c568918cf15a399050e72ec5c472aa227648c48ca927a414a11229282b45d9a2244b886d18a2a4194b8875186284628b09334ecdb29a4950f) (br 166 (k 6 12 0x20439ca790750c9f85b8bb3942a27387328636d2f2762c22ec6791f27e4bc6b8a14145ecd0979182404998b71a239c394578a11ce4bc68a3e4853d) (br 158 (k 7 17 0x4942ec7b92119e1943a8e52aa1228f92542c3044ec9fa4a55c4ec608a92de604b6a427386282d11a3943a91f1854952f12509b1b627cc09632be312928cb19e2ec8991f42c584e716f3222a49f8e523e49436c67af297aca1b63dc6b92b0bb1ee216c49822043945086d8c315e35d2b226c089108113e47c4586d925122578a11760e62ec4f933395510db27e3dc368e558505) (k 8 15 0x36c2dc9588b1ae548b4b423324bc6d98510b25e4146dad26844098220a36c47c5b8bb5e4b78815c43bca38d72464ec6d8e729620a304b494b27e764811ca245550872b615241c579b651c5d92b2261ae32c738ad16e33c5d9132768588392b2269189f8a115e2ec9da0ab084888f93315e50c5d8e714b176979de22c4bc85a5636c4fc6d9713955110518d3425c5251a225e5c462ada4045ccc097d0e72969287294f18a3dd3b12b24a314618af17633d0517148d611610b09ce2b49f973256be82b4578774cc92848a7e8289f9332c25ccc095b0cf26632ca7a0a41d2355521))))))
(br 182
(br 107 (k 6 12 0x31467899a1639c52d172a244c80899a825543ac3f8978679031dc3695e30c5246d8d68fa214a906d9031ee1b4af1863045b82dc50a9a30cc55d453440c8b901216a496955521) (br 117 (k 8 18 0x286674c792b3125049993f2ae3022ec5b9472868a89ea5e3bc2de304a893325e838aa8852662bd030bb3124bc548a0a064f52328e38640c579751331625448390327aa395b1772de4aca394f2ca5549990348d1539c2dc738cb3025ccca8e93065bc6ccb8a762ea2b44f8b733a4ed2f27e11e30c658af20620664c7288f4ec9f92f56c0735cc7393b196728579992923a42f87f1525dcc510a1862ec4f9612e218a908cb276a593f25e55d3d0c0ae25544f4959032e2a49692fa8aa2e2ae4ac738779032bc658a59172425b890aaa29a524998a594925e4cc32c618af1944159440c32c5b8908e72b62dc4f88b25651dad2fa8b94345511) (br 137 (k 7 17 0x2bcab9112821766649e9632de4fc618b88732b630cb495e40c748a59552dc4fc454ad17640ccf0e518a2dcb78ad1522ec2825d8b742c5cca08b72ae4fc67a467ba42296444c29652aa454454749011de33c7ba7e2eca389097b2a25dc9f96b1ee27e3ddb31829e90347c8786c9652f22ca4f5111d25552f) (k 8 16 0x5248f8c524650c978839172469e96927e5545bc39c5bae667c9f8b993d07320e4fd8948c5cc5d9894bc555111112ea56a42222114b98e932a5f4b29691332e6a48f345433cbb8e71752ee16c399ee58c1ccbb15b40c4f48396f206a193f15b19e40cb19932f24fd231b24ad411172de2144cd152062b65c45c55129227e29219ea6aea58d170db1ce81a4219e314b19031e636c9992b5044cc9091f1172a25f51525e55481a2219e2ae2dc8b9114bc739410d11ca36c3b94f3224fc458978f31b655c9fa6640d2111720e16e8788b4ac9b4ec45cb791f15b23e5acaf0fe40c6145d90345441c739414fc4ac6da1e15e3944447791f48cc294b20241c314a48e543c48c8394b1b21b28ba5640c40c4ac90a2e20683a822829fac62224bc839170852de45c444b29014bc52d1f43c2bcdc9491ce304bf94122a1ec7790f2ae41d034ecc3))))
(br 72
(br 93 (k 7 15 0x11723e3dc9097312f3cc478ef1d21252de40c5788192133c9a91f1ee6588f8f713925e55c7b8cf3bc5d4a09551394bc8f92545c5cc578cf4848f11729659ca390328611e27c8a9ee4bc878ef30433c8f915216484919813a51306891e12620c818d12bc45c6287d27c47c6890e39cc312528240c32c8189f11a5792b25e13e11e27c8298232c749ee11e27c248c12c244c888f713d182444ad96345cef06f2ae27c45ccb39ceb) (br 96 (k 5 10 0x619210ef1ae48445877494c286b8c30da444a693d062829150db24a41443c818ef30cb1) (br 88 (k 7 14 0x24226a50c4f9911b69c90f13919647c749412423950322a12120a644b8a7240c8a85557124a748e50e720614c778af0f61021ec9093533c9b4ec27c8184189b24221c7b84911e67845caf12623c458731ee658454918ee484db44c1b47287f1071e61fc7d1070e613c3e8830fe6589b1ce1ca3bc0bc298731b641c3b07f2421cc6323cc31170fa1d47b89e91e11e6183e85f1de3944795e26ceb) (k 8 18 0x614ad949222414619070771dea788b9331e66b8908e518644c8394164414c778c31261ec4c91a19e4f48992f222504db0d913624a3ccad9330327789f10512614c4c92318632c7389189293544cef6444d4c08f717b1b5431252268786782b22248c48c979672ae8990f36c4ccb193b019554d14e475848ccb0de33c4c8f321e06a23e41c619431ee2990f12619e3d89927c264659410c324232d232a233ca190f3442243b8cb21e10c7993327e39c4987398644cdb45444cc090f32a226605c32b64eca088f93b1de3ad770db0d65dc9d8c323e3bc7590e41c6b88a8db20e3bc7391f3a421c3587711a5dc758b78cf2864fc9ca2e35c898db12118a889961de36c298d70f647c688cf11323e3bc6b88f8cf12f344468d71ec7726503))))
(br 192
(br 107 (k 7 20 0x20211640d3b054887404819ce2aa2143e8cf082276214ad0cf1262e252c7f2dd0b07f2be1cc568850a910a808af3cc2bc4f90b2b630c6294b20e8289c8ad0fe2044388b12653ca699718a2ae9d9411524cc9e8b88f326a4f45c4999ee4150b4ac4eca58db15e3cd130629753acb194b20642c4f49c96329640c9d89e38a114428ca414524459052722bcb190b4ad17) (br 117 (br 32 (k 7 16 0x809152dc818628a91120f648c9596eaf839c9aa964448a88294724640c8899622e2c49a9230e640c5698626c7f0a922a32c3a56b13d48cab8749414ac44c3f89313d1124843d9613129183ba0a7b84ad1728630c9990341c4848891539caf13d0565d4aa91720a1cc578bb1d240c89923266524ef) (k 8 19 0xcb10e2ec3988527ca58438b12d62144543f88f0e62148b102908a91ca40c55c8a965112284284af9762be534b095e2562462345d8ad1968a8af39c4ac9985da92829ee2925542848a8c3162b98cb97305789f3a4658595c4428748cb112728ba91511533e22c6b186585554f48284595b2822147299d29220ab0a7622611e2dc40971162284748aa9c11423a5214f4b0a4655c2c27494d2225052b45c4ac214478cb48430c9e961414748b085728216233653d3d4849da2e838ab98f22e524749132464ccef10309f25641c618bb4144ac819571d2544a0a4651c778ab951246206739214444d4ab8ef44c2aa56c728618b74ed2145c7d)) (br 137 (k 8 19 0x50c658b70a658cab8b896527a584689013dc8a88a8692ce5845b99e5447143d9431711422dcf73bc404a689b11e21c618732ae5bc9e8af0729761cc534c19412ae578d22864f4b496f2761cc458e930ead9030bb2062b62ec81a2e678a693b2824f45d4728d20812d25dab611e27c4995b10e27a5b8cf48c1622a4aa9616743e95b16e859ee9085dd0328e1f448c5d8af1b240442c692727b8ef2969a88a94b2ae3dc458c12a22a24547b93d4ec6cc7ba6a40d1f) (br 97 (k 7 20 0x22a41c5049590737e9186ca2e47c2bc738ab9173bc21c79a3e5d8908d91172be51d412924d47791f40c5ecad8d9222314829491ce3bca193920e4ac8f88f8ef1ce41d631b615e23c4298711f0be4aca38a63044e4958ef23eb797b2ec484b09012924449c89ca2e4147791f40d4f073a2a2a28893513d30e39c2d963484ad86ca3e40d3b) (k 8 20 0x634a696f2b608266c26c498731ceb999f4f5171b64449a87294326a56d2313547c959051172b650d030b72e24f4a69491e636439c588db20a888e94cc554739432d236ca692b2224f427a728c520a18a2ed2b2068b95b4e439c1d22dc798cb13d1ee4e57320a8b8ee1d22c4654439051622a93e09f1621ec5515a2d22c4838f723e4ac9ab2a68a2a12b26a5894114234422a6d97119e56c8184290339c5b8f34847783945c4ce9495d4b0b3e61c20c65ade55cb18778d94ac81a2e22e3448a9332428886c93320a2222dcf347c33c739070549ce23c5b8ef45c3bc83a6652c39cab91722c3bd0326d3b)))))
(br 202 (br 62 (k 8 18 0x828f7152544c489189196f2bc6b8bb22e36c6448193b266baa9a21640c808828f71ae1ce35db923e9994b1934fd5510b26622e75913276186304414af1ca6c89d94b2563ac3ac828af162a89213a5251911ee60cb78c515240ca693331a6d4428e5113206aa836cd71d22b69d8628e93ac908ad8d914733c51cd744c2ec7296f0fe85a4a1ce30c5b92b26635d0150444ca58cb89f94b3262ed0b33240c42c838eb16e6445d86b8bb665332a22065a51f48456c999212a216e2bc918c31d6c48899611d6b4a82089a3e43cbb0e740c6b86b90f25611e2dc3d9892aa6649590f114a940535) (br 52 (br 116 (k 6 13 0x12b22a484584c795b1672e655c83903504588ce93d2064cc9591f22aa79052bc5d8808a59031b62bc2dc5d99e9090523e455130852061ee908730571168a84f91522e40d2320a3bceb) (br 128 (k 6 15 0x43c27a4d48f97627c9f9030cb1cc4d90f1b68984f88f0c113e44c8fa0625645ca6a1e61853c818b12e2584aa94d27e4f49596912b2764d4c1a42739d616e2fa3cca910a2068994121e45cd7) (k 8 21 0x10315e27c79821cbaa964f46d9ae42c4f4b99032b63cc85a262b64f48591515b1425c5694ec728cc91327a204d89690623045c4ba8e539ceb1071d61d644d154d44f44f54f1ee27e40ceb15711719ebc8d944d2313d1b23dd2b1231ee4ec6ba6606b0721dcaf32e30c8997d0ea5d49a98917b16e32c858d74949991f08b3721823cc6d8ea30c40a7a53445c928c32061548297d1412e632c8385b8bb18620aaa1554f4509a16e445c2288518b2169291f33ac4b822ae58c9d91315e2eca585498908560ccb9ee1364fca7913176859030b713b2064d8bb15e3ac1acb188f13655c6b8f3216cca66b088b93320a47c59d69141494c489fb3a4f41fc36d9d1364d49ea2a29a33c8b90523e6248aa0629635c899351d64545bcaa85927a5844509f214b70551251d6454b7304214728b08851ca5a51320a1ce40ca79173acbb22521))) (k 8 17 0x4ec858eb22635c45c9f91f1e64cc1dc8996209e5b8588c323ec989f8e952c50c8fa062de4eca59171331d652c8baaa2765bc63c73903554af3142c4508e91822dc504a696131575484162305031d615e33c818e72ec4289d8af13eb794b0b72265449d91f216332544aa9634cc45ceb484081665413642065553b1d674a4a15e554b88a88b119e27c4cc8191f36e4fca89612bd214141863f95b0db19e39c508a091f2bc44cad40c5b8588c32664aca093b16e3ac6885b8eb26690a9628240cbb4d440c5b90f24a58c2bc6148788b4ac4854318240cada7620a48ceb0f73121632ceb89992263ad250eb1ee44c588b731218636c679070b73ac89a4a909335043ac2ec618eb1cea08b715121e3dcbca022ea5cca194f2825a5214d515))) (br 137 (k 7 16 0x819a52c22a4a5a6a2224d4a88b39112aa449710ef1862ecab9a22c62eca393f1161ccab8f748c414b8a2e9c851d3513e40c2846ba0a45c72854961206414d925e304d0a4a2c25a4ba95b1ae4fc7588f9764e4a590317526a889a12e2908818908eb15e22c9f9390b240d252ea34456c9f95132258440c888d938aaa88a214d685447ba7251cb49754d541) (br 117 (k 7 16 0x2aa40ca09071331962ec9f85d92b3dc6ba0a0bb27e908d712139ca0a4a12f2aa505012de51cb29511de3dc8292548c55ca390312325e26a9088539c594cc96920a5d4c894929e5549f93b2b648cef44456c628f70aa9ee414928c548517) (k 8 18 0x20639c9091728e2068f89590522e47ca3a0e28e2dea093522247c90a7e34a5bc8f94724a45c6c8f327e878878b2999312314b0a224fcb89691b25544d487a722062a49c87b97323e9a9054844acb79232b61ee9aa8215511f4d4a0a424ac51d39121272194a0a7e27287986a788b8999554448f9350c89629288f95b266584a897122263481a4219e39c798db222a088388720239c9089792121e39c8395e45c22c8b96e21643c42d1733c9b1651625444288893547c9088892122e2bc4fa0623e5d4798db20e45d0f30d3b14b2aa41c6292b27240c8b92f21e2aa21e40c9ca6a28490a4a24a4e56510f28245c978628f720a545212bc504908a10ea608c312128e53c959172721e44392f20e2bc8090f2dcd7))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 ((Nat.lor rootC1.1 (Nat.shiftLeft 1 169), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 169), rootC1.2).2 (Nat.shiftLeft 1 78)) :=
(br 71
(br 87
(br 138
(br 109 (k 6 13 0x5249991324a24a4e4aa94926a58cad8a091127258c598931ea4944e49294955d3339c9187a832c2981b0be24ca1ade55c9aa7643cf7) (br 104 (k 6 14 0x438a11862c4828568448da2c47714130a5e4b4905654484a49331492f25c4b49111a56d0870f641c9a94f2760a60744385708e4fc839864cc5f49a90550c41d5d21e4889c97314145ca793f13f2a28f891a665d4f5) (br 89 (k 7 18 0x4f45694118221432c79152244748488e919a305250e219a26c9e93948c3653f1812424ec499630d94fc388bb13f26a48d5747c3cc92860a2e878568931822448f90f2264d445d230f67b84d93d093494a787b87548c6c86c9b53029d9ce1224847491f21e1dd33) (k 8 18 0xc699d2aa5247b8571764e41124388d0ea268e906626c284449872725249e8bb3cc4847986693905e3a49db6a27e4ec749410f56d43a9622ae3ac198bb1e665a4a0a1312908bb1ee64cac89089b1623dcaba824fc2453948c4eca79232aa3dcb18f327e8f87a93d1d643caf9411392864f47ba464fc58c9fa3e22e47c9a93d1ee44ca79b126650c5249e96315a53c39c9ea66dc8918919ce3cd5115727250ca788b94f0e648ce71e64cc9b0289ce5249c9331763343d9353a49fa42458668f527649424c229d623e8293516f3cc738ae8d926a24a5e44889b226a086689112526a3ac89a721224949a8f30d621c7b9135042f1eada8499491b22ec3588fa0a9985246ca3e4fc3f8f70f66583c8691b2504389352c4a9))))
(br 108 (k 8 17 0x1572de2cc668bb0ee4ec15c548b34bc838f71ae1de41420a9289290e505771ae7989a83b0fa264568ef1ae8889d9432224e4458a926a41ce70bb31660c194278bb5bc4589e8c12c2bd8ae9432728796327e27e4f4598ef142304b089c9ca1645049c97d1412fa1748727a5483e96f27258d49134194b089c87d3942c83e961182a4b0a09e5849c93b27e28460b720b318239525060a4a5a54920a29e394aca724452f1252c625ea494d16327e888e547d17) (br 123 (k 8 18 0x2ca534215211662422422ec848ca8992ae4258f5bc5ba2647c9a85489916f24227a0e2664e45987711650c9d8a917632c22c4992f47c334ac90926a4cc22c779592ee21d4320e47c9ea468290f1492c248c234215951953a4ab83a9755b448875a5e29e32d43276908358930712ec5b84695d2869088b11317307219448ade55d234e453c53c9310e1de33489963272674aba4610a1f4e91eaa0a2e35c584aa94116f2aa2a442a424f431e999511392c64cc9aa464f5052921855945457513d56c1f4aca923949aa1e6d89193b1d225e53c9da4222c584a089c95725e4cca89662b45bc599612aa22c428a90ca90a124d4e7) (br 93 (k 8 19 0x394848d154448c928cd16d1668995955c5b8f30c325e1620e4849211523cc7296e15132642490a7a4bc5c4a4aae43a3e2664bc10e5988b12288a1e2ee27a26a8f9872863cc499334142dc9a949444ef0e507f4e47a90f37221e4e5491050e20ea2ba5994f1a28889c8cd2b253d494bc5bcea94338e6e46596132661cca9812b211657d3929e918889492f6334929574845043949292f33a33a50c9797524abd8c092f15932e4944492f5bc3348487ab61ea6e4aa90524249455d492b207155cbd94f4bcc996347d17) (br 143 (k 7 17 0x728891961b4688a91662224983d88b1522247726632648c424919a2484599112c62125249a86691324c889de26a6588b55c3447a94d2762b63448526622c908cd10926a918e51521ca2a4f31573269796e19622430d3d25e4ec4fc9e8e529a484e908b24231658c498890ea414589212aa32d3f1214ec97a2227664cb1a928b907) (k 8 19 0x738b6aba1ac5d5212c26bc598d116e1523444286b8e72b5090ae89925e728e91ae3450704324a878ef1250ae3bc6da0a246372909590771b63bca09072265c49283b8db1a2908ab9075656f32625e3cc9187b1161dc6d8ab90725e554908db24468a723024842a4910e61c48783c8e90e51523a4a0ab215248a4a2825b4908839223a8889ea2e8799412422a4b289da6a22445cf50db2b23bcb893528248475334504484351414d4888751652aa21c978db15250474ab22827a91a20a21c5b8d111327655cef1ce1ca3ac92a0e25e244ae8f31ea444c0a1ea889a8f31ea2769787727e43c77897a0a24a48d074ccb1))))))
(br 93
(br 123 (k 7 16 0x1730871229e90128245427a728b11525d4829173ac19ea18c11422cc898598a14f420d393d41625999a1ea344b2947286285090a10cb2ae8b82a53d2862050b14d3123445253d1414e48288297710522e50a467584290527a84a422ae334898f52169a90f1172922024153547c484c7965246404304589052da48c5b89110526a5099a2ca43c4851f4252f) (br 139 (k 8 17 0x14215522a4d9132043688a8f52a4484618912922c4759550654148a8f527ca18a48eb1492aa1d53d222414ef066a5e4048894f43c51c6c94908319a44d2324232e3d46796f16f21690850a46218c09552225242a4d94e48fac61362425049c96327c4449186910a3648f8a1334878be9710891625fc428b335e2846ca821dc6589f15d19a50c3591327a9191f3d48b07d13624242c8f93e162364c092109f47cc314b2ba4e4ac9571de56cce92f3ac30c9e95f0b653c658932ba27c6c91f3d4e5) (k 8 17 0x44c484ac8691823948987d10e3348488b1091ea548619112464cc9a842c88ade5b84f16326a524a5a8e21c9f47c4bc8989f28e34451cf511323e51c44c8fac62194f14723e27c5491624a3444cc85aee26c5b947424cf0ab9471864d466a3e2123449aa5e25e2cc898898b322c439e61665dc5b89f11627a2e8c121285a1e08e15c5b93925e55c3ac978c315733a5ccc395f2ea2724f4a3a5e305132ee2ae19aa3a3e8288991f12f23e4f4bb933414a0a122b247cbba1e0ae2dc1889128e3048484f8a694729658c9aa264251f444ef)))
(br 117 (br 107 (k 4 13 0x14127650c8492f136284889052263dc92917) (br 97 (k 5 12 0x4ec508e51223d434477a22414838488b324239c838d11caa88588839174849a8b31223444fa2a1ce80885) (k 8 19 0x2848a93525e3bca78f52ae3944ec4289da120d64bd0713610a4249793515226472a460861d4a08c38432ae0c67b86b4ec2f89b13548d15115494e70ef444394498a09ea116214408bf8e91de4e44f4a1116919571ea4ec5547293910a3d52f3dc928408ad1622925489b07aa765744ec7ba9e4e4a495f22d1545c1fc4c90115a1b43c8851de454244398609872de405211ee424928608930da1cc569090f2214809211024952f07112252455d0125e4253b39c44c8aa0a2b65044587f0911269e8c127e29e3a46893d1714e48293f3dc334ac8f527e29255c828f53dd2f07f13e24d2545cb31150ea4ec5347299726655d2324a2420d6134488b315b29e15c8b4551727e0ca22a268378e51122dc429422cc5888104496127a2688116216222c60a7650ce70b116682873a66116454488b327e44d353dccb))) (br 123 (k 8 18 0x2724d49991725e47c3045488721e45c8a91f2dc454999b632c6c8cf0cb16e33c7390b105484554829652b650c878cb2769c94113d1de43c504db09913e3bc5496e1426598221e6ca122824d44549a9232e6364cf0e523e22a284728b316222a6cd3542ccb1392e64f4a391f1de33c4247aa161ea8b89e91f242454c12dd1310921e2828b89a9011621524d458a2641c3d4829071164ed150f516255c24d2f45ccf1420b62a4b993d23e4cc9c8ab91f4d47789a90f1de9794927622a55c808808ad1622cd1f0b34bc9ca2e5b8a493527620c5b93323e424e714d2464148a8808b31622a452459a2a678a136ccd10b0da404ca95915a1f430955101214194658a93044d460a2643cd7) (br 135 (k 8 17 0xcd2b64ec858a907b1624389fb0e4d49787f13f2724bc4590b45c4f4438932264cc8f9352227790904326a1fc2c4a92a23944ec8f9133bc8496e0ae41c1cc9295a42441c388f310e5488b1ca25e494c11130ae1dc438e513324a42d0927c4949a8872ee42c999666d8ac909226524c28f509f364488e510a12258c9c85985bae6798db4941b41b4d91ca13226c4f8a10fa48a6a1de3cc83a3e26a36c4455725e2724548091145c4e44449c9492da979012cc4c8929351e65682e939212394444c12dc7f14925e404439071ccc313d2862b49a88719a4bc6c8ef22e2664d47796e30cd7) (br 69 (k 8 16 0x6c977182424d710519e90892963166af91122a212455470d92124049e95f10524261c809ae4453b12144c584bb9972ae1ae2b2bab5e13d3346ba422263a4c293957d171131223346787a8cb19e06e444b722e9da3e1662b45487f1b216255ca39ea212444cd0cb15227c5b8a781f06e2cccd2ae3d51f13619a28e39c6c96227c53c9091f1474249d88515729e1cce72a428e8493b2165b99e1012aa21435952304568d78a115a51c6c89f2be2422dc4f95f19e3346ca129291135d330431b22042485b0a217426c990de2143d48a90120a47c1f44d9b25883cd3b0f2334196848ba2463e88511f13236426c3ea76215172a43646091f19e26c848ad0ae4f8db0f527a27a908db2664d4898c1212414888ad35d3f) (k 8 20 0x20a2f2b88f527a5b4b09491b229255c6caee1b6778c11112464846d88d10a304358a906b1b6214508a93d42c4cd39c484cc9091a227c6ca0e20e4d4738608db212858f30792021ac9a93f1821b627c6095a9088092126a214488d9444d712f1b225eb692507758ca792114f0ae1dc6d9352723649790b3d411c858571b28488886196d2b258d573bc6b86092f24235d0703c93f246484a916239c778a388508e1025689120e39d091a23d42a4258731222842b94f1ea39cdb1ca3044249f94729e47ccb0ef2cc12c358c10c1212484b187b1666696e2122dc509751822b44246095f1ce1ce4d4669b63cd251de444d74cc7f)))))))
(br 57
(br 87
(br 139 (br 123 (k 7 15 0x8a94d0e936e5bd3918932ea083f9970565256b12627a176db96150c0854f5812e6899632ae15b2c44384b0d611227c4599e39c5bc9eaae24d3b1570ee33c158531de2265546c8598a91de5554133455c6c9ea9188795d1492868a85246c8e72c2a78cb88a9432ae739714ed391391ce50c77a82958ab97129212b29e1dc82962285391554852f) (br 138 (k 8 19 0x30d59286674ca8cd1e62ec3cd632ae33a40ca198b3125c4be94937a29e5ad632ae9c89c85d3125f4ac8cb32a9f8658a119ab68524b99c52224e4b5888a7e50c5da9e9e85b4aba7e39c819634ec484609032de282484568b30bc588c31962726f4c68cd34e1851265bd7155caa9031071969fa7628259c838f327e30ca48908c32de9dac606693d5c541152524f54944e4444ac9392c6272b595b206298bb1631ea4fd5715927219e9fa86918568a11af41ccb89f28643c498aa8a790f2869c8a7a925d8a493d1260ac839ce3cd2b) (k 8 16 0xe41d48294f1120f4b14e45cc1590729e554658e9504a48d1125292604668468ea136448b1484344a08929132765b466a422865cc688cb1ea9f87aaae43c4e52f15d2722a44689f16b25e41d3f2ae1ea4983f88919a2343a8f533c24cc312132cb10f312524253d5d2b248c9789594f4e44947a92325e226445391debd889959242256654c096d2423f8b69591662a52f55c50c979252b224a9c94f43cbb4f42a44990f12f20615a22449a425248799e16b25e33a494979115ed2121e48cbb56c1c4498891622562c4ac9ca2564ec978c107d182565490ca928a48b11ca574ca9751eaa083aa2220a4449795d1411626049794f4e579111282142224499115bc5688d0b119a60495a7220a3042cc508b12724452f55d3d1391622925b4329395e488a1e56cd9))) (br 131 (k 8 17 0x1ea27c17d4f1352062c4484208b12124688920c668c797518a1d4a899d2ae33414caba6a4d840ca49231627a93b2da53c56d21212979150d12862921d4a1a424bc9185899a828919211b51623950314f31e2fe1fca6b2e21c0e24699e4f8a912329e4843647d18a18a4f8a9206498908e993b27c6786c8cf22a4d4979212ba54936738284c522a4ec438ad13227c4545089f13265cad9a26184bc9a97139c7b87516319e315051991ce4fca097b20a58c818a9494879ae1ca2a4cb) (br 115 (k 8 17 0xef1b62ecab8778db16630c5c4598db3d455c7784f8172ecb3ac653d2b0a12ce2642c4db16613257cab8a63cd3308910e264588d918a978498db0bb2665249e92b2cc48c7a9521b62cc36c9187f2229593527a5249f8562c6614b995527a4945bcc298b27a2a49a96d55c2843a92532655c9c93527a9189a8a91763d42225d93b58c55cb698f2fe48c7a8bfa9e7ba561422c49c91114157c4ac1787f1ea11d574cc5314f0cd2a2484cf1ee1ee299570b194f4449aa56b58cb95124226c9a96327633cac8bb27e2421b25252b2a4f345425e5649c925246594c516f24624c4c8a91165e4b299e15524a11d5d0d69984d4af8a64cd1540c4e4a193f26659cab92f29e13e3bc6da224ec554728853425449e9334843946d8728db4bc33d3b49509) (br 123 (k 8 19 0x8b266212c984698110a3d4849410a6b596708d1162645492150cab8930a108e34e5dcab9150ea0b9761ec3343a8a10d3ae25059f0575444395f2c6778909672ae2925dcab9352d65fc3da563d45bcac9412ae0f6174a08b333490a460f6504999572768494f36c126a795729211221c6d98f2ae9d8d70c51764ec58a561123046d8931492429589f1662ec67a2a2aa2c46c94d2ee5b4a88428a92e24845694d1325450927a91a0a1424ec9189585cc6289f5b4aba428493d26a978ca8c79b32e267cbb94f4ec6843a9512ea1941c4328754e4a48e51624d52f0712ae334589512b28a83d49a8adaba24c5daa22c48a99e44d0f) (br 107 (k 7 16 0x1351211090ae27d110552ba564a492524242454886978998429264bc48497a0a226798a931419a4994f0ae1acb189f2de3bc9792512f43c8989a9526c882890905206929411e6196484499032864144f8b98d94bd13113165152364a693d26a5252f43ccf) (k 8 19 0x186264998c51523cc44c9d8f52b2424db115282484bc9090ee4cc4553b10527a9794933c674a486693d17624c3b837ae21ea9a93b4ac898a491118611c799130ae16211c499b6978b895112f2a29a8bb4950f0f322644436c773bc44c909432462da4ac829132222124f45891136c3345d9091d236c88a6627248c8892118a18a61a063cc4f4619111b62c4828bb1e644c444959211e62ec5755c40cad8f317643a5e26610e1ea2ed510824d4a485713940c55c9e8ad19a1d2589b62852f1862ae524998991422b421c56952394f32564450f13324677ace27a4d4499331b656c928928c31767981e8e92a25649a90920a40c3cd4f1331e649484a1e6792310f1632ae2ae36479ade959233bd77))))))
(br 107
(br 97 (k 0 0 0x0) (br 96 (k 6 13 0x20e266444d910724257ca586320a45d0b0aa9494844c94d28244cf72022424947990507f0ae18c7989f24222ca7a1645c80936226414408a922e28613c9f85f22ccb) (k 8 19 0x26641c18ca48cf0ee63cb9a4252c8992542c738998d920244d2f0d919e8b84096528241c55c9c93543c8b88798a3cc1bc7992b2ba29218c379992ea8386b13e256a794b22e0a633c8b9333324249aa1e858978f326a21487917282808959072064bc879b24d85746c9352024e52f1ce26a8589fa2e0da114a093522e03e1e41686f0c610c229364c81e43f90f26c7b90a4983cd130c639c8489f892a428b88b90b10a1c417c7b99e4cc3f86f24ccb10f1113bc899031992c643d171332e225e3d48ba722264f4859335042149298d2b29089794110e22c4f8a11963d5092a443c848a792b0ee41c87a163bc8b88b2061de40cd90271321d43d86f2ca604b98d91ea45c44c8792120a40c6d9170de4e49a9410f61fc9333ccd0f73acad)))
(br 103
(br 93 (k 7 14 0x2c45489f12632c8b8919ee1621ee345712b62664e49a9131ee2989a89332c799ea05d0e213c6cae21dc44c8ba5e0a627255d171ea174799212c445c4291211650c8b889a5e1fc2cc90962488f708524ccd0851133bc908738a91362988992532d09) (br 102 (k 8 16 0x10f20228222c811011ea6d8858f325e0de9d8909ce3d45d10714c3d8379170991dc22cd906539ca90ef1b23d4878548db2425b4b087916221e4c8a791521e18ca5ace5dc770db41c214408792763d5172b420c1584922e17c3b814c97a2e43c21e4048d0ba0ba484809622022c65ad172ee158ee4d8870d92024842d8438911c43d95227e0565dc318ee09c0c4ba87945cad2cc21c908daa2e3dc21c21d2f2aea187b02f2ae45c404770d62024848b9770f64d95239c93) (k 8 21 0x1ec9b0ba32c8989a96311648c45d152161e426d3b12542445d1326442c8a917082184598850f221e40d1309f20e3bc9b1232828495a0fa22c9a8f712223441ca7936136899621de52c4d50f12520e4d48b9215d49789095724a45c9790f4fc4fcb694b2665d48395506539c9790515712648497873a6653c22d3f48c5f4b9991242584b38b32d614cbb89f12622c6588720e928ab93d2ca404ad93b21687a1224656c4ec498f743c21c978db0f61dc658432ce8189b44ca9)))
(br 101 (k 7 17 0x5d8e50c11164450910e4ec6188b8db2c42664ec9f82f21230c43942598849151e63d48b95213f11617c1796f1763b85690e16221c568828870de49a762cc314828b315a28443a122ea394858c144c9a8378b34cc3aca68912865049f9351ce21c8a8fe7b88a88713522a494e722e1ee45cf52121b23045698620d07) (br 97 (k 6 13 0x25e50c2b50327e3ac1ac598531b62b42f8e543c1d4488d90d927c6290f41c2ec3e8931171ea454378db0bb1c44c837906126439422cce70498171e650c2b90f22e27cbb2462b4ef) (br 109 (k 7 16 0x16510a1d49191521607510a4bca10ee26448c9f90f21d09123272534a088726a4bc3b9153d443c889133bc404978771ea3dc4888739c57c43caf893594b892f0852aa4cc979411269d8b293b1de43c871812465e43fa0e39c24a509821ee39c728c52cc48c4393b26a4bc4548190b41c24ce7162212494498b1394f52264f88a8a8a764f4879092161dc204388e50808c512642c9593222a9d9522cce72663bc9b) (br 131 (k 0 0 0x0) (br 93 (k 8 16 0x22a53cbf94310e48c4451327252c978eb09f1332022a44f9820a124a454b313ea88979ca0d64f4b792514b45c1fd5710e22e55d433d45fca79251230fe4f54310e2cc2cc438a94bd0907513621c9786089310e25e214498912c626c7745c4599a7388b92b1050c516f4ac82917242b88c127c284af96f0e71422268b8a4a0a3049f126018afaae2de04e13c771651ce3d48b91526a2864d51327c530a920a2da484a78932ae8b92321214224c379233352f3dc14c8497725e29245c4994d19a4e4a788725e4d4849ee44d0f0930fe1dc4f8f716715227c7284f8a12827b95b13d2de56c4f8f744c304498b313666a2e2122cc5489f26a4cc959ce7783b88b2662a49a826c9788b484cd1632a23048288894126a898a93bcf3) (k 7 20 0x15a3049088b04f0fe454872124d4898630910f52564e4829092267b9652a24549f2664046293b0de212484429011522c46287b9b209e2986c8c109642d6b02f1324244292518a4542b82992f10a142548991b299899916378588c527e142548e51b222c3790e1ea454909172564cc628eb27ce70f643c2468b87b22655c8790910f3648888898a39cef)))))))))
(br 93
(br 132 (k 7 13 0x2a4598a116b42c738b7072aa244c87a5e2b2594859054cc2c2828871de2dc97a5625e304828b31ca166548870931422dc738779ca27c4f12225e48d2b49433cb091f2563dca18414a119e3dd2f0e54f480a422424ac778548ef39541) (br 97 (k 7 12 0x10f242544b18e503585524440c6f0be206979ce1631ca4bd17126594818e73bc40c8b92f12f0c245cb70e72067790f1b21ce454878ef29a5444392622a4ac9a9210e93bc87887244b10f31ce3bc8788b84f0de0ee26ce71deb194228258c9089e9153021fc499821ac0562dd1f22e50c60a4643c9f) (br 102 (k 7 19 0x1412563bc2f8210e23044944382a1fc3b88308a4143bc468cf182598e910a1ee14c3b88b18219e21c3e8152c49108520639c3bd352461de9982994722e13c8188710c2dc22a819ce51c5dcef54453c0546c99e21c5b85b90a4590f0611163bc3f9052066093628223440d3502a1744296524a26a4147388285d1cea89de43c2143788b3dca1) (k 8 18 0x42c5b8b18d91266e4ce86f19e27c8194345c878af8b32de394bf96319653cab91748c13c5b94b18258cb79032ae14f45c9189f1427b87b90333c79a421e6564a88a89b31ee489571828f8818430b72a213c4888747c63c8f89f2b650c3885312232cf71de43d3514316f06230472a7a534808818911ca9aa5e06b10e4f8771134bca787f20624658c609651ca4d4484a493d28280853d232668a9ce182394b69611a21996047b9b91223041ee918c1504495492ae9e82b8c524a304575414ac6146096d0aa3952f45c09f10a32d4926a7b87f1d28282b8c12ae24c898f70c124a58c58cce981505173bceb))))
(br 117 (k 8 20 0x618b31011622cd5d16e4f42dccc8652b241c4d8b32069a8589ca42426c4f8a115a2cd2509f2762645684c87f0ee2b4cd1522761bcb789f2cc61a2a0930ee658498851de244b31ca30c5b83f92f1862845b89956c57474949152a384f8b0aba55c9784d8a12de244314619ca27d212c45bc4f95d1662ba9793f19627a244a68b71ca27d213dc12227c5b9071ce30d3d0c31665fcb1a7615222c4f87909f2cc664c3494334458591521525b87b89f0b22dc61b123a4ca97d2ba95a2a8b88492122657c99935101142234629651ea4943a935132424e71214bc728ae96f1821845fcb794f604b98e908b2ba604ce915484aba2e3bc484818ad1321228a90913e4045098628221c5892526a4f43a8a389f45ccb48c5cc5dd492121ee778589652924f8a488b2b659c3793b10e4949e90928651c4951722648ccb0c135d05) (br 129 (k 7 16 0x1b224c908c10e73bc24c368e921c24c8a8e923e1e460921202214ad13e2842c49d94f1ca1826189f0c527651c52490a2a8390f36c484998e71331211fc9f1824149a8c315a6b88f9351861fc7a89a92141c4846d87f1822b4d732c4fc9a88d22a54489832d2126a1968995233435c48c1887705a4fccd2b4cf) (br 123 (k 8 17 0x3e81b4830fa6088512b26a4543e95226a4bc4ac979ce13e1fc979824cc455411a2598db1b210e4d45890b33c6586d89910e2cc9795920a3428f891242202a083e88d1322b41f4779211525b88291f32c489822aa4bc6091f1de4ac659b28481ec9d91733c728c111648433c9a99622a55c4250b22e3d447c90915304b744c45c8a93503d2125482c6b585722621c9f95748c5244394f4bc99816c4187b48c8792f36c48c8b88290922615ccf1352460ac9790e77966212404898830ca1f4584b29551d2454a487d3044388a9172025447796209a0dc438f50be1940dc5886312617c2888720c4d4a08651f4a910a23e4ac7791722a4d4424a92b43bc1b44588726a1fc418ef2245687d212214992dccd0c12662764d4609054844ed131210c61ec418d920a42c6288b2266784591332cd7) (br 135 (k 8 19 0xb89850a90a9276ab913186c395d15d2ca1ae808e94fc608c51ca16e35caeaa21b222c608e920225e35cdb1571821825b8b313e85a563324fca88d71b64ac838f34cc33c858e947c1324bc99966304618d708914244c608ef1ae30d5109f1822a44acab99912628624d1725e3045b8a135c3046d8f310a6188b8db25e304cd5243bc898db3a5251330d919e4fcb18e90d94ad171492fe4946da1615227610c4598133c508929b2798798db545150f307f10e2a44588913e4ec42cd71de6c8c30ef1b233c9790b1524fccd1ca9a84c8b72b22b44f8d91a25444ac998b31861d4609b639427d0b23e13e33cb89472862ae3d44f8b71224cca88c11423652f49509) (br 69 (k 8 17 0x24a57c9d913256256a385052528e4d45993b0f5202959ce0c51969091320251c9d89b25624a4f45b8cd1e62cc6589ea26afa2e1e632c39c4d89f35ca384d84493d1ae668f51b251c2a56345ccf0cf08b8e50be1ec4386e3041ec4f4ec95a3e0de20224c56a121fc6d8911ea32cab8b31231352462cccd20a3d51f13616615c4d84c8a91265b99e18a55c669012123041fc3789328e27c608f307f13e5b8ad1471ce28456a129289099f2be3ccaba566ba661823d45989310e3cc6c89b0c128e44c4848091f45c438db27c668668cb0911b21c49d88709227c6596231455c9291711710e264cd1960ba39c65a125499e07d0ca18a2e8f326a21521266424608ad35d3f) (k 7 20 0x32c838c11ce3946d8a90be99e3bc838cb23e30426c6095a2cd090ef2ca55c548b11e64bc7a94314d24c4486308736c6082e96310e53c909231de47cb320e6688a887196234498ad13e3bcc309319e27c658c115a4d4d70424b19652b44f8e718a2c47a99e12215a53cf519e658b390924658ca786595227c779661ce3cc6596e26a31484883a5619927aa49072424d479a4a2ae3cc8385d1124045b99a0cb1b650490a163ccc135d33)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).1 (Nat.shiftLeft 1 183), (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).2) :=
(br 132
(br 109 (k 8 18 0x27a5049389e9422221ac3b8651b5991111de27a9d8cf2a2688a6951282b883dcbe9a92a2978cf10113e30cca92144c27c4ca4627628432acac28a08cf0958cf444938eaaa87b91127e35c1f4cf2a24f432c328f735a1f4aa8aa9332d290a4e828a788527227250d2f25644c8292707b2ee1bc3489131230c23ce727e24e97a7a7282c89927624e1644c93b2a29183d86124e9091112313b28248c9787f28e26c50a4e41ca592b30c5948893906d2e25846530a24e16c3d9214141424cd271ce7295e5390f0c520a4bc9d8a393b22633d612e20cf594b897d2aa688538f70cf2bc4f897b262849d89790721635d2b2fa0fe2646589f15e0a5275044bc29ca3a822bcc48c8a0a1424ec97a269e8b68a105a2c2c290b2e25f45c55520a4bd2112b25e5e49c90b43ca90cb28224c1aca08931a46b87d13620a5042a89b284c1) (br 104 (k 6 14 0x10f1a959424c3a86319e49c6588f98607b1864ec852b6c289392f0f241ce52aa25e25e27cbb19e30c4bc72b1290a4626625e3a8cf0852ec4aca392319eaaa221ee584619111ca5950b) (br 119 (k 7 15 0x14d49c2852b24206d1225444747c2449092b0a71d63dd5f2724cc9f0eb09096131e27c4893d1263495e9d8959332e62844798f24e35c5393b51c51c908908f70f69d8b88c147c2bca393b2ca28460a665b82a456a266789993f1b2304b895b29627a49d4723e738828578bb0dacc8b89134e42bd3f2762ca1d4428b08591764e4be9714143c9554ac4fcb5853abe2e230ca696e39c6793b48511) (br 114 (k 7 16 0x1c929a4fc5a47f2a25c429cb89514ec59ca88774bc5848397d322544af9712422a2234be9714bd2513b2820fe4ec2eca68af4cd2149c4ec48a3e32229a5cc4c84f171645410f24941672b64ed412e2998c548427ca39272ca89a4607f322578a116e13e104308691022451f28e4cc49d2f13b15123e30cb896933a6452f24e5852116128e27c49c61a5e9ca0a23e494348cb18626c4bc6451f27c39824cb711e27c4d8790d62a4e742c32d0f) (br 149 (k 7 15 0x1ae57c9d8f72821ee918a70eb1ae4bd0507313b2be48485a4e52c2b485a1e0a62bc499ee23e4449792530a5044087b91f52c399d62aa594929051021dc468888c52146097612642c568af2426b8a097d27a8093e2724842aa48497a82495230c50ee2dc4da1635ca9) (k 8 17 0x679c12464054d2225849287b90b1ce445430a7951414629254ec5f4b6882a9a978c29254f453c888678f721453c9e98aa087b8be95a2ec5c47b867a820ea0b4678a19410fe49d2339c504be91f1ee50ca592742d5513d2fa928bb90b19e4bca88c09514ec35c7b99d24a508a194b1ae33d61414810b8a8635c5b8cf1ce52cb097d2da4ec33c408858cf3143293b5049e92f2a426c6b8c30cf0ea538a124a414414888829114f4a8939039554554a392f1326556d28218616c398771063642b97724e3ac2b46594135c7395e22247c6b8f71ce24649ccb29c9f14112724a4bc7591f1ee9187b89313627a504908ca7384ecb299e859052a53f))))))
(br 72
(br 93
(k 8 15 0x4bc3292519e24e2bd050a70e730c4f8eb11f1e6898a4a0a33c8114f0aa414a392f2720c6525271392c21949292144c4944e493a0a2266293e2c232c62862a82524829028b88f8519d630c3e85189f10549c7494f2727b85191125e538af4ac2bc8291f1ce0c14145b22e21e29c57a221274143192322e9288885516322e49d2515ea08cf40c20a544a388293d0ea888e71e6608899470570ee1b447c9f0ea8b8cf1e619e4148f8c34448f15f1d64cc9591f24e33c739d27780b84f19642c24c578cb5d432855146614d1)
(br 83
(br 107 (k 7 18 0x20a2246589d98920a8a88b92f20ab88798659864bc518c548430cc29512723cca39492560625dc7ba0a4bc32c57a2e40c3b0a493f2c652c9d9211ce32c26d0345c45c798e7454829020e70421a42b92f4844146c9020c348493a063682b8af0e652c19c60899102829033bc4cc818f70e64f8929630da4549c86f19e40d0f) (k 8 18 0x1212864543386d9211368b82344c8753bc7295e41c314a88d923e4aca3a061ce534a59431e651c8892525647c7294625645d0f0e51ce1de39ca09231b628c9092f256818978a31ca8788792f1463946d88a84939c9b26633c7b86784786b0de0de4c85186d2063a90525e6d848c7b8a34548286d89b33c658ee13930c819de1967295e9d8c48414a320e32c798c323ea68ab9031965348f93355436cb98cb27622a9194d4f42bc6c9471231ee264a39b618a3949299641c818799891025e436a2aa08658a6a761d43944f8cb242b09793a44f49293323e41c5346d8e914632ca098a18a554ce92f2b636a720792424f93917d3bc748f7063186186329960f71968b92f20641cdb52527))
(br 96 (k 7 15 0x12f1ee47c6189b0de1ae42c8286b9861d644c504979ae30c7ba421129593e112364a694724e414659111d630c4da0620e39c3a48108d5244549e92f55428e8a90b2aa484748ea12640c74a0a444db1111410ee28c4d951322104408e945414632c7791e1043e8ea28211e61a4a414b11110ee3bc1de618cb4944f4889172063bc18a0a20a45c318c3454a1) (br 88 (k 8 15 0x1b64ac4f92520a4f4268d908b9053bc4948293e36d3911525642c8189c8c34954108ba2649c41c738d60d630c33c618a341483088975414ca8351965047d1b432c4f9071d63dc6789e9b23a48290214d0ea41c5189f50439c9d90321641cb19512263bd2520a24a749ca1de33c578eb22e0af24e3b8578618761842489e4789f09b0e63dc36c8f10227c7d0af0a630c3f87b11a28c9290313e204cb1071ce40c3e90b1251362348188308d1b43e88b8ee5789f11324e5d449ca68af1e64ece536c0d4ba9550aa27c5788320a6788189f0d650ccb58521) (br 87 (br 104 (k 6 10 0xc325e2a25053d24e1d630c9c8cf1394f433c8b93912f5f4b88aaaa8108c30ea23e53c9f8cf18649d230990de3dc818930570de24cdb45d1512729240ce5) (br 114 (k 6 18 0x19329e1eeb187b8919174f497a0a24a6446d93325e4f482a2641c1a42786f13e44c1ec419ee3149991f11f266534b0a0a3a4bc8d909f0db1b23389b5048394949c50503) (br 54 (k 8 18 0x5dc35c9791f22645c2f26b8e90d214644a2a25e3dc738d70d71cec889e0a64688a9490f7146a08618891d282a4e4f8888998aa3a43dc9995127a829411412220642841ca0a9c8651173723a4a893911a27c9f8cf1ce22e4e4bc9ae196619134545046193d1391d2454b093d4152736c4fc9988bafa4f44fcaf93b4441324cc6ba0a27627a722765f5273bc4bc4eca7857256d493331e25e50c9999511a1d48baaa25e4ed7d2da25e4ecbe89192f2766792b16d2c299a221ce48ca193f25647c50d5520e45c45c8892111718682a928a833c8b9231b60051550503) (br 144 (k 8 16 0xc324623c24d7b2c640c30c2b8e764430c3c87b1e61943a911234504379492a224c444918f62341aca88a885145447aaa1e43e8358d711e44c9e95119e3dc8a8ea0d224c33c7b88f1ae3d8c3414284778d71ee45c6795127a0de2341546b8652e2be9514543b36c4cc9194120e35c9391f22232c4146b90719648ccf06b92f24eaa8f712719e1d4468f712748c88a2a17719e9993b414db1412924f4829131ee0521d43499e22640c298ae0a620c6f45c09e9189193b36c44c41a2e778ee22a5049791706524a22e359960fe0de3b8658a3194c51412fa06c40c2d99e14c8b88ba2a22e9280cc670eb1ae3dca302d14c1340dc2682d0f25180a828198cb0a31961b8530570b40686f31436c828a30de3291212630c6585107b0661b64144f126999170eb196414938c347c3a4f71f49f) (k 7 15 0x7494f19647c6b83789b19620d1712f22a4eca794d2ea1865d54120a3a418682a726d84947387718a9c9033bc1b63643591f32c8286198a4f8738650d71ce444338cf0a645c8918632c2644994d24e0b47d0888cf4bc8389292f22233c6593e47c9386588345c7715f23e1865dc9388320a8b83b903444739de22e30c3e87729e19e55c8291129e998aa9114bc40d2736d49))))) (k 6 12 0xa125e13c8f8cb10727e51c9790f1ca47c938379a24783389b12f23c43d0324a204958f335c3149388f047a0a44cd708f47c9f))))))
(br 182
(br 136
(br 137 (k 5 14 0x3bc484af1463041ec1a4b393e40c5d94726628c978db19e6289c95129e51c8f86649ca3e344ef206b2955) (k 8 18 0x33291915199266454e72924e42dcb48d1272454a4a2e4ac1dd1f1432564cc9c9412aa1466889191f22a9095a286554819492565949c9de22e47cd90b71de47ca18f31ce27a43ca1a9a45c3bc9c9552ea40c6896523e4ac8ba4613252c85943256a094713916e27c818688db16e27c552e60aa5449c9472965cc819de28c45c819212924549c9ce43c8fa9e6192f07b19e14e45c6d91f1464bcc312f26c31467867a064cc978a08c5206c48a35d455c8f95b2a236c998a32068a86793325e36c658c113d0d21f447d4d314184c787b2168a97d52451c8b8db11e43c398cb09b18640ca4a2a68a762964543c8e725e08a19439ca69462aa588578bb1623e93e14325e7391512f45d0315128e1e4589992423225e4b28854f455d432767784295524240c4ec8189f10a5545d95b45ca38919212b64ecef344eb))
(br 138
(k 7 15 0x39c798db3026541d48b93f246196ad8c3b5252c4ec3a8ad352429814844ec4d9672964fc8f9472463ace90c31b66640861dc5ba2e42d210a728e4ac858b73045dc9d877256688319811275dc345470b722e85b5aa48688c31363cc48dad28e9c89091f256644bc86b86d9e61a44ed170ae51d3911f24224240c551a251d515f444c348d70c11ce28430d0b1d61a48fa9254565)
(br 158 (br 22 (k 8 18 0x1d2584a89391230fe27c2b8db1ce908908bb1d62c2308990d2605890af0615d44c98112315e604a58e72664bc9392b1b65450750464ca584db323ac689691693a4bc8d91b330e9c893a0e4bc1a4a887bab64bd1321e1a21842bc79b5235253cdb8791d6d69c50cb15e748d90a6a9e29d391232be51c97a0e43d890408e72e6a795f27615e0044da4e52c4cc9592f24649c6da0ea09ca1e648c738c39a53324cc97a926e4bc951101106524498ef21e64460979624a086d0938c31361dc408612d2909490618c22bd611231ee2c47992f34453c6593b1d23ac30c5d8d241cdc90f292c489d890a4e32c5394b1332564bc9192741d4139475) (k 8 18 0x16e2b435ccaa022ec87848c9da4226c24ca48ee5e57514f1d21862ec750af22e83890b02524879ca2c2628a48610c627c5d8592721762bd01101292ba8148278b71764d8cb17b19626cc312313632c5d8a144c838a79072262ec6589b09b22650839a723642bce9604a49ca3154d1271022a46292b1b61861ee9d92729629a4849593b12652d751ae65462a2e4054110f29a3a49d94925e505651411610613a46c9910310f2184408c3879654368454844ac6d81a45787749ca58f745cba965504c506190120e3bd8912f2964ac7389390721e4cc97a9aa4991107392185412c2246584839891d23044bd4923e644a0aca3a8878650510691ce29ca116224230c810a430899121292688838e923e524878f359420c538af00206b1fcb98a69029094b0af41d4139441)) (br 156 (k 8 15 0xdb24247c30c6da4e53c624a09272ca51ca692b35c4ac8f895ad261c584c328e26c27c539271b652426c3e86124e30c450e929e30d7d3141b26198729626c9194725e1b226d3b614674c38a699e4bc4d91f17d30d5507f1b252c9394735d170690db18651c979ca332614c52aa142704979510778c524645ca11d227d2107988556c6d92f3446ba9a0a3987614bd9570b11ca2846948c9d93323e19e1cc6ba5eb2a260d12ca9d89d99e58459c978db3cc5f462a2e5350f) (br 178 (k 0 0 0x0) (br 160 (k 8 15 0x196534d394f1ae2a449d231ee57c314938d736c53c9199e15229c578618af2ec1dccf9230af1a267c979d67b89b0e70522b49d89b07f35c5d99e8b86087f20e36c1274ec4f8f307f45cb727e41cc31ee33c5545693314252c608c51ee6ba162465446b95f1b656c8b8a192f33c48c9786332a57c9d86519e54575162818a697527618a344b392b0e91362ec7b96949ca58689951b60c2aa98627e36cb19032961acd70f74ed1712b0d62c45189b1ce36c688d742d01) (br 190 (k 7 13 0xa69072023cc4cc5cc4da026b8eb4bc3a4678bb2564cca48d70d723e97a1615e5cca48f71d660ca58618af23e2e6a48a94fd1707720e3444d8c0aaa21639c979075443ac57a920cb47c3d8e72663dc44c618af554a488213b44c3292b20e42ca486592b30c4d8d27287b91327e4cc838688e9142a89491071d65248b8f322630c858a490722e5b8ad0cf16e42c548bb15a44c6921585) (br 196 (k 8 15 0x2465cc838f71074fc8193b19e27e184c09070fa6288f90107d36c738f313f25e9195f11f29e5b8c317625e26c6b94f27e29eda880b2a1f4c52142bc8385d8a79863489b39445ca686d84514d57d8f10b25655ca7881a9a21657d8f02b85a53dc5314938750bb08e33ccd85d93b19e61c4335e25e40c9d8cf0f72c640dad25642cc55d426c8394d3954919510b27656d3f1232769586793b21665448cc7a562961ce45c9f8db534c52149387514d2561862bd3b0858c54ec7d39561) (k 8 18 0xa587324e738b723e44c2bc4f8f724e39c30d3f1768b8749690db1021ee8ba9210245ca119e978168812026844bc7382d2843ea4629e26c748cf0e92043e8a18610fab48d494360445c5b9331b6a48979691b65dc7384bd1724ea498131468aaa2026bc9395f1d24cca188b9131e648c7394f6644bcbb99b1a71862ecc38cf10cd7a9225ea888191f18644ca78d11011ee4cc4cc6968418444c691a2b484bd172f6a4aaa3a85cc62a761de30c49a2e22e918f306b1863bcb712f24e30cbb080973276524778ca41c4d8db17717727c490750ee404590752843cc779172dc41c3195b08113e8f9862a85b9010c62045d88086b11e41c4d8b712f0d65daaa3490a1d639c4f8b10d249c30cb9a5e1d630c7ba7e26c28c798db18f19636d4327e8993314f24626c4092741ce5)))))))))
(br 62
(br 156 (k 7 17 0x11f2c259c9f8939e635c55ca8a5e43c9587292f41ca48e711344453c958c31425a46b9512922e64ac88907292b2a0a1ae2568294f22e24e45c3aa8220a344a7913445551131de45c545491422464ec829172a4595411ca928a88899472c461888877911382524b0a0aaa98d0aa95728e2ec61d271ae4cd131ce1ce415070a72768f9115941dc4f95513b24e22e50a922aa524278b28ca2c4d153581) (br 146 (k 8 17 0x1170e65d4729611b22c4a88ef13b09b525711d219e42cbd99124232c348e9162a085484f1826243094b1915043c8b11d2e286793b1e62564ec938791d285aca1d610aa89272c222e35c2bd3b24ed08759331ae5549f9692c220971090976544658d724e408e919d1d2544b14142063ac9d9d21dea48a90e92ea3643c92f2d22c43bd516240b71ca8594749c5d9030752ea42c819654ec4ec858d615e3ace90cf13e114594a92c5411652d25d4aa87586ba5e58d51415bd13314b27eb09892a22064fc958e536465c7591715e4cc9393b242748798c31ca39c4f93b21617630c4f86b2a22bc7590348415e9390708130cb1072a1633ce950595) (br 144 (br 192 (k 7 14 0x1176654122252ca18a0aea2925040ab5a20250440c5b8c314e52ca08bb45c32c249b64442ae4cc5ba7650c39c998db2222ecc524e504850628db1e6999435554d0a916e3ac1ccad8ad8b7306b19233dc8591f07b96b2be1aed688597335abaa92214aa94b4ac29eaa99932216e47cbba9241c5245792b2ee41ceb4cd05) (br 202 (k 8 15 0x858eb2263bc6b853a2e18642c9386b8f745c58c9997715e544f314f1863dc75504544b595f1ce45c9194328242c89a2227e4ec858f318f23e3cc919072e257d5126624e52c5c4958a91ae29d3f14f24e99aaa8289d8d7216186628e522e15f246a193f216829110b10db09e57cd716e2ec8385393b2569faa20ea395415d455c538759071eecc8c31e647c6a43aa2e44430483933222a088b9431ee2766a47991f1a250c7b8b72a22ec8561452c4287b91f2eec787324e20629c5d91150c4ecd486331e36c88a661de1ae53a7e504c50c5266276405a95d54d) (k 8 19 0x60c9d9910e717645c4d90b444444a79af21618cb599b6b44fc4fc958d72ee4bcf72162ee60ca7a668289f8afb5a0ea4ed1114f2222769f92735a4acaf971415611832ee27e5c52f1e657c29c978b10ea42d3b5442ee4bcb893f14e35ca135a4ac2bc408f723e42c2ec6b97720629ccca5e20615ca78eb15221635cb74ac5dcb18a911e9f93312f0210b2dc86b92f5ccc38c4b5abaa92c287b93329e1822c480917176219af2222062bc9398f14f614ba8db2662e69785d8610f62dc8085d9036154913323e4fd113147987990a30e1a4758d710a56c818c32a247c5446b8f71d62153f17623e30d2f11f29e3bc539074cc93a0aa69411031a75246885db2253c348538b725e2bc778db1ae42d710978b71ce7590b44445c39c20461a4e978851e64454d0770c55dc278a725647ca79271712ee53c7584910a4ad3f16324e53d3341555))) (k 7 13 0x8991f25e3ac829710b22263822c93b5d44048989b554314829331731a29786d90f0eb47c26c68a5eb288091f15b2eab18db5544cc978db29e1364aca7aa21846087594723e23e39c5ba5eb28a590531620ab18db555a952416250c44cbaa664ecd10c3266a4a9a0d95547488529a20630c858d11620b71ee2c4751b6aa8856f4d48c48b11a23acaa933276524a592b1172763152f44541))))
(br 192
(br 42
(br 137 (k 6 16 0x614d59751d250c589612d249cbe95526624250caaa22085614da8998d724e828c19670da5f5551a29c8798b8aaa654829034541a24ed1f1ae40d51) (br 107 (k 7 14 0x214ad97508a5f4799550538933dca58cf414a08c29952a2292288cf0a32724849385119e7389d939141204809513cc2dc9c8409032ae57cb8955484a89274151512127239ca092741c3cc9d94b20a3dd0b1391b64ec7988aa560ee2bc4f93b2725345249d95b21651ca693936c82a4e29e584a08c3196305030cb52d17) (br 97 (k 7 15 0xef23e344a591718a58448cc29051b220e6254920620a45d4b4ac5d4a694b11715e95a8251c39d4313928642c39cc8907286919050bb28251ca590324228d2b13920642ca692347d4f11f1de53c2084f86d30e828e716210a6d8d118f28e4ac6889f28c45c539612b627c828ef10548c51d2b40d3b0852aa504a185e4c19432be3cd413124ac9d8aaa928a8c4a024e41fc6c91541527) (k 8 18 0x4cc5dc8891f1e650d4d0f31154ac8195545c554b091122a5dc45543256918498b72861621b68b86c979535232563cd4112b15b4e48b94114f2565c47393308d6148f99d5245a4ca951292272c28e92143bc7387b0a21047484f8e73dc5198a13e1a4bb9112a228458a0a9d82154d31222e40d4104fa824ac689892761ce36caaa928a883a72276584284b094f29a9c8d91d24550549c1dc958ef0f34cc4049992b20e3bc8890a3148a8d115720653c2bc8592339c99836d43266204cf1de9d89993b1d2624a487993b26648c4090329ca390b20e39c5b94d1763bc45d3949c9b))))
(br 168
(k 0 0 0x0)
(br 32 (br 114 (k 7 13 0x234cb1761ac41893a0e106484a493b132829030af11a28217c8116e16e24259c5ba4e55c7f20642c2162ed2127a2c50530c14c408b728e41c8590326c28216e2bd4d4f4ab89920e40c48491a0a758534b288b8692c46888b83d9429e850c8d1b630d212bd13) (br 130 (k 7 15 0x611d609e818a91131426d82f8eb2762847311319e35c770c30ce44c398cf05324624c7997122e33c618498ca578499ae4188b92325614f1d29e9152aa534328c4a4293836caf14e2dcc31031863bceb1271274845b8c135c7f0e92725249912122a2d2554a49ae44c81) (k 8 17 0x11729a58428c6d95513653c9991f0cf44d111d240441cc893313344485a821861cc2243f86d1ec1dc22926908838e727617c678ef26647c898499131ae3ac9d83f8d71d6a084d9b61ec4cc7592730a4ece711742d212044442dc4989945c6d8451415f444cd497d276272664c294d2e2304ef152344859035946529216e26c318831260b72bcb99d635c5049d85f19e26c7588f88fa4e55c759862aa42cc515a16e2c4748a09493ac7ba2e408888678d75048b94327628e5048b8cf52489a06132524738368e7234498be93311a4ac4987b35c504a4a4e44c6183d8ca2ce0a84d9331332aa5248594722e6b91333c45c6192b24633c83850c9ea4251c749692ca525271fcdb0931061ec36c939130be32c308b11027b89b17313644ccf34515))) (br 107 (k 7 17 0x4eca48af2564e43cc508af29640d1720e42c808858aa93d2724ac8594b20e998d62167b88093320642d131552920c44ed411170fe618cf1e6204858c49a92022247989f2dc2ee5c4809856b4ca82a2b42dc568812fa22e2fa5248b995152a0aaa6148514110a3283588396e4047b86514230c53975535210c28908c3284bca721ee24c6793d18a30d491b230505) (br 117 (k 7 17 0x5c49391f0e9454898398c32260ee60cca9550e658c818c30f749ca5a8222a58c588731522bc8184788514261a76908aa8e522e2e25345b8748f72aaba8a79612aa405272669e8a795515e114c4a2a5945345547ba4258cab8578b114f2aa9093b454959035052310329651c7292323e45c19623d171ca7b8809031ca589ce1074cc8a8658af3a43bcad8c528e2ec9e9335250504f9031de58442a4252cb89131012c44ac9d93341511) (br 137 (k 7 18 0x1672aa5acbe8e9202484a695f12147c8191127627a36c6c8749621b61b4c345c23449cd48bb4f4af9332864ec47c939861cc6d93e2c25c45889f27a27a52c9d92344457c5692330a1949d84f89e9762c44f4a188f24e4ecf324672933484ef15527236c7789b1211362ec77aee45ca399e1822a45889f0bb1423bd2321620227c5c52319e2c4b29152bcf7) (br 97 (k 7 14 0x1de4148b94113d47ca488ba5650c8389188b885136204508a7484589052ec484958ef23e414a3a062464149c91523e41c4452b13927a214328a118a5d85892b23e36c82a06a789e91118a1ac58842923149202739392563bcdb08d27c314e51412568194b4ec26c568d4957454ba85b89b3945086292328e4e4a08a12166d84796919658456901272284b11392f2164508d941527) (k 8 19 0x8191510a4144994314124240c8aa561525245b9071de36c799652569987990347c0b48b9152e236c1fc499152c482a462464f4959012065046788097127227a4ad4906514e2b4e714920a5c4a78e727c79903454888b98ab9392829190317528248c5b89f27260ccb45c22e6594947c48c9991f22a19e47c9c8e92823dcad18a49a762922148a85f4db13e2890313d1e6455732aa17640cef15a2c24e50513d2c25dcb294d06597b0862ec3997d33a9c9ca5a4a48c522a5083148a9420c4569072063654108b9411e65ec7791e4ec0386f2c45f4aa8f3405270cf20650c9992b1e61b62c523222454214a78771ce2a47796518a3943bd332961ce51c888ef40d3b0e914927627a2845695e51c818ef36c8390b07495e534e716e2ec41c858408b7454b149c9b))))))))
(br 156
(k 0 0 0x0)
(br 202
(br 42 (br 166 (k 7 14 0x99873a7645c44cf316e30c28627e2b91324e6252313f24e8b98a1d4186538b98e720e49d4320652c2e6b08f34cd5513328631575063cab88133c998999230d65cca78c11d6818c3554ba901504504518b123e2263bc9d95123e4cc7597548511) (br 138 (k 7 19 0x39c858cf0af2169f85722627ea195f20e59c35c8194b27e51c579071d63cd2b13b2b63a46d89b2ce33c538b72c651c7591325650d2310327e41c408d10b72bc798e71d68f9250db2225f4b993324e56cc494314f22e3dc9393340453c45d271274cd791632be27c9f8448772bc818eb09d9694854b0b720e0c62149f12340ca30cf15e27cb149541) (k 8 17 0x12b20e44c629672862eabe87994331e1dc53d232be27e246a189d8c347cb3b228289f8dcb1e3cc33c6b91718642c62824c3487f0ee4fcbbb72665055d442ac226649c3dc998c114e2dc618cf1572564cc759035c5230c31ae4cc5ba1652c3cc8397f45d5513f09e4cc8992b09f80953c8990313f3ad5517d2aa29e51cb89012f213e3ac5d8a31b64fd5548c4846d8b12aa13687a5620a27e53c89aaa8faa288839c618d11b657c678af0e71ae3dc7592745c7986ba1640c3cc49c7b8e936235d1740418642c818eb48495a22aa840c6b8e7266b887b21615e6888b8d14449088097d3157550442c9392b13f4cc4ac99aaa5445dc9f9133645a49091724e4ece912124e364cc8a88bb1ae3ac93a0624233c9392341c27c618bb2e228d0b50525))) (br 136 (k 7 18 0x23e48cbb8c329e51c47c27ceb1dec4847d5f28e1de52c9f8b1a4636c999476b4314d6ac2368998db1de1de36c82877a9e61862a762ea1964ac618b7454229d611f2968b8ef0f651d135c42ae4547594f18627d7513f29eb08ef33a5f442905484b4850c5793f14e3ac4fc9e90a18658c75a0a90aaa27a3ac48ca590328642c9f8cf4849992b276a08ba8b10ef2829e8d491319e5a48f9754854d) (br 128 (k 6 14 0x5793d2822a42ec9e9792d236c54b0a2b4164365412c20fe58c3b95724e584a690348445c9e83993320650c8593f1e690927554428ea1ee3a4c51a93625a43267498915712138e63d712822a5754f515) (br 116 (k 6 13 0x21649c8b8a78579255c4429554f448c9984d8cf1763a9a11cea68b885b9073ac284af04529e1cc608854856112127633c24c9e88530658cd884920641caf1822062dc918bb3ad41) (k 8 17 0x27e4ec4148592b266928f713b2564fca785d8d742c3f86b99e2863ac6b84f24e53c6790b0546a4618eaba835d0b29e29e30cb891348ca58be95f14e3cd1755455c838a78931dcb991524a276b09851552962ec8f89d96729e664cd96324657d1511327692ae29e8ab89189b44c49cb99a927e4cc772065d423c2c8f335222447c9985113e1645b8bb614851331e645cc29caa683f8b109e36c19c2f84f11e2dd3b19e1426a4c48ab93f2064552315a3649589198306258c798659b22b42b51520e40d2713d2425d4728c50e71892ea9ea2a2c281a765782c4959272468189f0a720e42c629232765c4959b61627289d88f13629c208a10ea13e72a4261853889152164508be81515e40cb98c32ea554410ea13d45c958f3216358408850a72165a4c536c7b9ae0fe5a4189212561ca588aa88925649cb19ee1554849f88b8af1ca9d8729621267b9ce10a3946292512129e4951518240d233ad41)))))
(br 137 (k 7 17 0x35a6bd3f29655c4ccaf94b1ee296675614ec2ed0b133276454929d251c9787996122e4bc62a0215e47c85915266be830c5d8751822c455c5d8e95542d2728abb0a5d45cc618a11629f93b3cc99a42a696520a36455c5c51f0cf27e9989f93b10328e47d335345d49d93348511) (br 117 (k 8 17 0x478c31ca0a928e40d1517128e9291f18c1dc5d8819ca47c751251ee4546085b8bb09360c478469b935a6847b9692c2394a68ca1864ec52c2dd492c6c49a12fa8aa4218623cbc8b99030aaaa9471552fa49d150f71966289e9550b19552ec9ea4292a822f24948a96115e29a584a0a0658c399d28b8aa93f2b640c5c5331864544548b8931ee2a44cc8b97630c4fc9992f25612635c618f65088152474a0a0ee2dc7787792b23e4bc32c47a2e23e3bd6312f23e3bd3b1ac40cba89f103454b109f0f632c4793341511) (br 107 (k 8 16 0x6791729a1d4428de9652e25d46090b11715e4ec93a5e9283a8db22e2851520a2ee2eece98535a4bcaf84cc1299e2664ec7510a3dd7d1170e63dc6792f12630d050bba5e12b58c93a0a15e52d7129eaa88b92527e6b433c92a0a625611ad2e252c1153b4f44cc3bc751e61942dc8520a3dd4d48445c9593d2161630f32ca5f49da4e8a9b615e2763cc83a7a4cd2f17136a5f414c979572ee20653cab9335c5551631ce52cab92725e42c58c9390b5549ea4a908284579267ba8236442c3b90330a43c628938999474f4bc9692fa8a89e92722e4bc8594d50501) (br 97 (k 8 17 0x7396120e20e2dc85a4a3bc9e90f11127e27c929071ce5248590522e4051f0b72824fc8587520a2828ba5651c5249796120a504b292b15b23e594ef10127c728498af1361263bc730af1de4f96540c16e9591f43d3b13b14d5044f49f90b27621482b9227e4448a90b20abd96110118a4451f28e2aa136909414ad4f11f29a2ec8a8d796113b534aa9072d29e8d687529a5f46286289f1b68596520e2f241c9f92529e2c515206a0842c29c659751ca208a14848a84d87b15e304db01d1752ca42c1d85310a23d6118a194795246c8a08c540527) (k 8 20 0x2fa534b09851ca404829171de4ac928b09412025349287b105282595155cc2825f4b2a2a5845b8cb25e4449290523e3bd330a920250429cdb1ca798be96529a4447787520a2ea584b29b68185b89f2825947b88291522e478c524c5549e9852ea414414659712d2584499832824f53b0934fc3bc7397b2c25544149e97d2aa8a96520e998f30f728245c8aa561e640d1f53c53cbe8739331b622e58c168752be2ea81b12a496127a1ce45c164f30bb20ae6a9a27a5347285533a7348a905175584b29692f2684a103f89fad63dd1520e40d410770533723a4a091e5881d45d9ce3cd0149c41c81877a564cc454408db29e3bc214504452ca2822924857d2ca5489793319e1ec5b8a91dc778e52bc4845794f12f2c26d8ef2ca818798cf43d3b0e92c226659483a7a20e4cc41c5b8f342c81a422aa2a4a48a08670c2538c11ce2dd1511516e2050149c9b))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).2 (Nat.shiftLeft 1 183)).1 (Nat.shiftLeft 1 190), ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).2 (Nat.shiftLeft 1 183)).2) :=
(br 132
(br 136 (k 7 16 0xef23e4ac256a098a2666548f93f33a5b49d92b099a0a4ad392c25343bc5d92b555710c8a564fca7882ae20ea67462a82535990cf1762ce4ad5529a688ab8a7256544af8852d66045d94d28227e33ca69512c22ed0525e4cd21) (br 160 (k 6 13 0x2bc6b8c318a21c978cd8b18291024cca936c51c42d5520e7290104997125e4ec618db1ae858af4ac6786da2613f0ea8389b13f24e8592b1511b642c439ca4ed21) (k 8 18 0x11f17667a5e1b639c57a761ee2765ac618b742c5d8e758433c8f967276a68b39611b61764cc9f9572c239d0b3944bc9d8ab8cb27630d4d33a5a43bc6794d17652c93ac22966a4a88a13262a4b896933a644b98ad47c95a0a09f1861523921fcdbaae30d0b1ce9f9010531365854d2d6aa89593316112b152a5aca31230c214ad92739c8287392b1ca152b8aaa3226a46248294b2d2c989398915e414a9256b2a762ca394aa88f8ad8c348467a764ad0b1713122e23946d8a90e48e52e29d93eb08999995954707520a5a49d9471022fe6346d93b25656cb49992ae684409472852f49443c7b9131ca4cc938e712b17121e25e6d93f1ca5849591f1455113b23e21c938db12728e53c95a0a18a60c6b8f727625e19c51ce549c7391f30a368b696527651cb08e71054948f95250849d0523e5547392220e53c8f857aca1ee30c549b6394aa92b34539)))
(br 72
(br 88 (k 7 15 0xf71de0a214c0e8de1fc394a093506a444519151ce1ca3dc7392713caf14f33c30c9393520a2ec888eb04939c6784995e4d84389f0be484b99961ca39c459111b622227c438a31ee394578db14c33c7386309e4d91e2421cc728db20628c7b84190511e394af0551b63941549a8e52bd8509f1de26c7392649c77) (br 83 (br 147 (k 8 18 0xf729a24a40d412721ae43c81a922163dc28e8199621615cc109f15e1064789295b2963dc9099627e074369822424147bae63289c8d90e91ca4d5630ef5cc770bb0d221c4f8af0c636cb98cb224554828e922a42c9793622a3649c9473cc4e52b45c8f87b91524a4ac8588f06d1ca4adc316714643cc88519674948fa924144147b92b26647c87a72cd8408e50890ca49472a4226c51d0309d9255dc978c329a82879a1e0da5549596d3725e47488145543) (k 8 16 0x14b10e6144d84da2a28c4e47790f21628d2510b4848f85195123e958978a31b641452c9c9516144945190f5849087994322e95873810ca19172429c83130c6093633c45c8f86c8f33bc26c958891ee39c45c348ee8a8678db11550c8b8670ef10e33c7388e818e52bd3b0af0871029090f0ef0d918a40a4a26a614c09172da43c9791511722a5b57911526a6146c8909172f25854156c076084478d9584bca4a32830d430db2be4bc57946264879174ac304398a31161d40d4518e71b2409360e61bc4389f224d7)) (br 96 (k 7 16 0x27caf9052aa2049994725e364929491031ae2aa24c408e92a28a9111d67388aa1e1ce32cc08408e92568a9493dc3dca791120a3ccaf91309e43c39cef0eb0a2282524a78c319451c9b1272246f1170eb2224548986d2248293e0da52488882875186908889de4797624250422e22ce72169287b8751b23a48894d41445c7b88b454a1) (br 93 (k 8 15 0x40cc29051d624e4549291f102524858a63365dc938258931361bcaf3cc42c4487708933c33c439ee43c27ccd83319e1dc798c49112823cc99a9e578e710f13e39c858f349c27ca09112864cc9394715b39ceb32c6187990f2160a245492893a0a0ee32c0e8ca4f82591120a3cc8784f8171d2939160d233c27d831e628e1949291f25e49cb989b30cef05098633c7990b3448f08714730cc392712720644d0f1d6127102829391a27b88186323e13c49c9f39ca3) (br 87 (br 147 (k 6 15 0x45cc189f1ca5245187f16126aad90524225e35c9a897a724eca08f321e5247384f8a0832a1a662f628c4f84f0cb1b68b9332267b89a95513e4eca493947c4d472436814ae64fcc48c329e4d5412da3a515) (k 8 19 0x2663dc828770a311235c3b89327c26ca787521e55c7392b222414679171ee6d8a08c32aa6884d87b9550ea494999de27c39c32c6293ec88d10cf10e39c7b91736c4f0ef13e3446d9050ac20c4d86b1261bc2b8e51a227c484db113276878d71de29e4ac329ce2b65449c8d71ce45cc510f24a414a791111132c909170ca24c1046884f0de4148333c20c778cb1d630c58c9f93945d1f40c444828c322e0d6629550ca1ce4183487b32c53d410d7242504438cb1d613620c79a2e3b8349550692da5558915b22e4cd411ce22e4ec9a89a9434e445c9a943504d715719e43c9d90544c45cc2921256619b61171d23b9051110a339c328a793f23e829172245e4a08618626293e14119e43c618774ec4e44e46d93b5051734515)) (k 5 12 0x10e314358c296129e4ac938d10cb23d0f14226c27c6588a9413146c8811e66b8908d923e394e7))))))
(br 182
(br 138 (k 7 14 0x51c9d97120636c688b594b26635c5c44fd4320e34475a2e9086199114640c6d8d12428885885b8db1ce208e914234445c798e90a11ee4ec588f32e6a786b2bc23e48473a7657c40caa8db25653c2ba2e51c7998605a1a46d9172f251cd70d128e47d134e42dc4f90f15e3ac43d112163cc6b91f2261ce1ceab879a3e5a45acb4a16664889074844848f94f27223e749b90f3272a389096b28e4fc7494f22635d0b0b123e485110b551) (br 144 (br 114 (k 7 12 0x2821421d45d8b73dc2bc5da3e26c23e8b8b129249d070830c32764da1624e36c47c4f8f72ee2851709b42d1314119616e7b861a3e26c15e8b8f724e838bb8db2663dd1305b8bb0ea26c4198644d0b10442c47c85a762168985d91f2725246589b30c69) (br 194 (k 6 16 0x3dc249332ae40cc892f12f1645086d8f32165451310320e45c9b1d614626c898f71d65b847d1713323e9c8f32bc6448188113e42cc31a92725245692f13f25ead89b1134cc30c5d94942c69) (k 8 17 0x8191f141184588d10290da27e2483966444c9f8eb3a447d391911363a4808748a0ab640d131d61884bc8b8592dc758af5248884389b20e1028091f2162223047391f1462b45b89b2024cceb0e723e4e48598619e52ca191f27213642c3b8c12061891144c4108b11e2dc5d94d28239c4d9012161763bc8f93930c3bc358c32163dc608b715a6b8a594313623e8593944c4e5111a45047392f10b19e209812be534604c895170452c75927302808d10eb19e56c999170f322e4454d12b21633cad93325ea084bcc894d52c99a7ed489794d14d604578eb22e25e23ea688bb8250cc890149c4cca195b2a281b3223e23e42c7bb06382664c189b1d642d332a2a48a48f322233c898d14e4551110eb0a442ca191711110632c5b90b44c5909b2662bd491a22725249786888342c4d9861b635c548cb0db25e49d0719911125e49cafb524e42bce92b49589b1a485))) (k 8 18 0x30a40c72877903644688a895718a6d9470d1057aae51c6b8a38d74ecdb4cca1897941286938b08b141c7392b0979972c66acbc8bc9492aa65c314a095e938a0a267b8a18c5292a3a2e0a117329e32cd58c324e28ce51164fcf31ce1ca53c89a2e8f8959271863cc428b094918a5955122e35a21c5d8f328e594a78c325645cd143c49c549511172c62a468aaa8083093313219434830b4a0c4da9991911956654d2c26b44cd41133256a88a89335244bc4bd5727244cb19515543646889992b4e48f87591f2f66649ca9235a504a79552923495159511)))
(br 192
(br 42
(br 147 (k 8 21 0x17320e65c41ccb97b534e48f72ee56c95aaa2be5ccb3b8e5a4a59611552164ed170f720e47c858db1462043dd612423154911f2d2674dc8a68523144286d36a414b09550e723e3cc9d90514255c99961292908b14e453463ca78578f32d60096914f19d9b0c31ce35c554a793e3045788545c62a8227251c83a8611731e4d44ec9f1551e6a7a824ad150a597529e52495829c9d94b13e6594706331230cb745c53c3f91f42c29c8984f11f22cf34d453c899672aa4ecb4a2a31501) (br 137 (k 7 15 0x17b206504aa9632d24446c90129642c2bcc89671ae2dc7ba2a2e261caa95128e15e33cd716e2ae57ca393b2c2778f74cc4cc779112164d432c518b73dc40452cb745d210872d25549094d18651c349031ee322674689154e42bd3b2b64cd1f) (k 8 18 0x14645499921117242678819012b633c56c82955139282484e720e8a84e441b2e24cc68b1907256555151b22aa1cd012b613e4e50345c56cb090116e32c779334444840493520a4e46c8f347c3bc589051a20ee2aa345332563dd1510313913e414888daa0240d151152023cd2b31a56d1710319e2c4525051e68fa9e5788190b23e20641c6c9912c29c857903296644b09511354045349090b5d52b12b13e6bca3a821b622e27d151de22e3bca391514641485a561034d4a593947d4f12122e1b254459c58a5656c39c828b11de9095e20e4ac82987216444a594613e28c8094b47d3b30c0f72165a54314b41c3cc4d4a5a162563cca095b5dd5515f29a4284990b29633d054845547993b13b2b619e41d9d1634d4af9554849584ac893220daaaa725445c45b89daaa5a4a8a028a8818c31824ac11257cd4a2a5ec808aa9610e613c3594d2924e4a08cf1b253c82a6a4acaf45cd7)))
(br 168
(k 0 0 0x0)
(br 52 (br 136 (k 6 10 0x4542290528628644d212722262bc47d0b1b29a852d352d219ea089ab824e42eca58ad8ef23e75912ce88591327633c8bac21962dc5d94b14b44c454e723e26a40c738871621654d11555501) (br 138 (k 7 17 0x6d8630ca44c4385786db52938cf1424ec4ec6191328658c738aba6a59c4f8cf4848f92b13529e15c628b7176285390db26633cb890318f18656c3188712731ea18cf2be9090523e4ec9588993b4e5550a79554e47592721651cb29d21b66c445c4533a50cda890aaa5a501) (k 8 18 0x588c329a2bc8f86188515a52d2b2662ae65c8392729a4cc6795b2beba94310b09b25649c898c31622eca18e7534e51331b633c6b893a1639c8baaa33a5549395710520e49d8311320e2245b8e71a91ce53561276998618a594333e41c9f42c1869388926644c7586199320e3ac898896749da3e21640c8287b8a38f72041286545c20475a3ea4a6a3643dc9596526610a4151319e2ca28e36d13266524738b48c52c2524828c345c8f9422aa0a4898aa94d2ae57c838d720acb88993b20a998578e724e8fa420e549c7389d933136284619131ca9091f2c53909f1ce16e1124789f15e19472a2e2ca44c870251d2594588548db20e18aa3b3a9c8758cba265249590714927610a3949f42c4ed330eb22635c9dab69088b9650ca314cf5042263acbb20630c42cad1131866d8909671134cc9591f6c442c49d131830c7b72a1a4223e42c8b94f5c442c93a9221644cc18db22eaa88a31501))) (br 143 (k 7 13 0x4d5011b23a4a49392061963dc678bb44c4448a9051d2524b49390cf22e2ec8a9032b6898908c394933a5c5392b64553b0ef29a0ca8294949caf0e50d10ca454a495e1065d89c9692924052710514e49d0330c3945d8818a91768b8738611863bca58bb444eb) (br 103 (k 6 11 0x2bc81888939157102415914543bc688b38b74444e4a08d722655515292998a18bb94358c9d91315e2064ec7b91315e1a8579331942ecc4a2a41521) (br 119 (k 5 11 0x1d24145dcf72b62062c4b89171a23a51309331245c2dd131052ec798e71032764153318690911) (br 87 (k 7 19 0x12124e40c8994f12713518624c6ba42554129134ec728328e520e2664ac6da2a73858cab9270d69a8c51632be40449caf9711a24049daaa4ac58c2b9554e4a78e945409914c3f8e644c418933dc534b09752aa22a938c5292ad84c8933651703518a5947295b2660ee24e4e4629890a461a2a7988a9071ae1864ed2122e52421c4998917645465132828af95515556cb08aa94f29a44d0118a36450c8b8db39d11) (k 8 16 0x3146089316e30c75a2e1ae624c188b9270ca80a421912429a9652d21a29ca2a22a8584d52144c44d1106c94e20a5b8871462b64ac809860a1a425cc6c90135c40c658d930d6311528e24230d0522e758819174447f1012963dcad9031822ec45d0726618645c828d71ee39d0b08ba825a4938619552d2808e91a28a9110ad0e6304518db17626c61a2610542c809030c31ee958eb0d71a240d150d710e49c4d8db18230d172223f87b8a91ca3cc518588a90b714642d2732c3cc889761461fcc317d4f))))))))
(br 156
(k 0 0 0x0)
(br 202
(br 52 (br 166 (k 6 14 0x11f286614b090125632e4049394b1ca724ba8d92d29a9790f71552828087591f1ee65c58c8ba02364bc9694d4e718a11360cb394b242242aa97518a21511) (br 160 (k 8 22 0x56c8a95e17c3f89f8e50fe1ad4b03695e8989a85396e2ecf711308240c548f71822966744494f1ee4d51511525649c54a02395751d23325cce49a90c355c0c6b38b1a86ce8b18eb3dd210c5152394ba89aace4ac4549f83f88f13ea58d620641c7292b2c42bc4993b1d615e56d152664acf71253a465c59ccc9712c65a515266909ce1122b43985398624c8989f8631ee4d4998c3226478a19790d724e7b9032024ccaf12728e18c9f92b27623c89a9e2024f8d48f72ce58cb49b510a394ad8c52ea554749332022424cc7b90139dc50898c63d9b614e2dc9d85b93f13e36d131961b62ec41c5d8c64ec3a9861b629ea587b92b24e9d9330ea6ba1622e4fc4088594744c51c9f88135c9985888a9029094f33c36c6188aaea3ac4547585898673899a4266511) (k 8 18 0x27649c4148514327e3a89d93f07519e57c9f9575d4f70af90a52ca1a6640456c7791f29e2c4ce93b1792164cc5dac211f4fc2d27b90322a4cccca8621641ccb9832666754b4841d458d3b15248445c9098b1b61d4899757246c8938490af364124588a1a422a8bb1521b244c588c18c332640ca1a4222ac25e50114b395350618d715249cb5a1660c8091f29627e33cc191f45c88835c538af2c62ed330c338e3ac6dc5793320e55cbb47cc185d91f14e41c4da060db4cc8290b0f715e29c9f9571ce30c40c550eadcac23323dccb91f5c445c3b83599314e2a89b0ea1045897140442c8f9c92c2365114d4bcaaa2962c235c459131369d92b2863524fc36c73b321ceb890514b27e58c9390557c39c5797127e414d094b4ed3313327e5c4af94b2d24ed1f1d2454ad9472f236525))) (br 146 (k 7 17 0x3643b8af25641c858cf1762c42bcdb13e40c40ce094722a408c110715e15e364519ae28e56d770a31b655c818af49c14c679031ae898268a11d6305c90d92d255c4f90326abab3211713e3ad152162ec2ce3055b2f281ae21e658c6d96916950c4fc8b90716e15e24ce70771ae67aae14e22c588a308314255cc30d726c67a162962149f8aa89b103585b93329987595f21640cc98852e25a49d94b47d21) (br 138 (k 8 20 0x9230c8792133214f11acc8813922ae908d15c4bc8688cf1d641c8991f22251d690871622dc4f8cf27e44cd896314f2f2cc9691351ce284b48bcb32938c115b3626448395727e304bca6615e33c7b9072c645c758679c12fe6c543049943336ab8739116a59133290a82202414898b11a21b634483ab61a28f94313f20e47cb8a4220e2dca785194720e758d74ac2ae36cc18b131643ca194f29651c68a5656ca09355a4404da91320a1a28f8db24250db909090b20a51ca1b0acc8c89055e551) (br 136 (k 7 16 0x33c878eb26656cbc91708fa9e344779772762563150f2264cc47ceb52c504a89c92f22664ad711a226690a0611f45cb08758af4ac22d332ec4cc6d9031170ef4ec4acaa93364c8f95e2ec6bcbc9993064049093323e898738732763bc5b9d63a8738eb0eb11f0e629d2152c688898871a25d91215e3445d93333231485) (k 8 18 0x2265d4bf94f176554d89933923646c56124e2c6bc88186ba2641ca58d923ea88588bb16e2bc7b92b29e41c40c41c858a119d271d62aa674a58ce8591a25a4d4b92157112ce9995d4bca2e13e35c6d9131a240c0ad16e35d991b215e2244f87f21c7ba4e5a49d92b45d01504428758c311f2d241c8594149c53450c8993b2ae999412a247d0314322665c999832a2a585895714e2ee618eb1331e639c4fd0b0510b22e6cc9c92be50d0110b47d2713f23e5aca682694d22ee4a962c660ca89410a233c8992b18647c6088f9572863046794145d035541ec518859412be53480a4e28236c8ba0633a29a4052714333265ca8a069aaea20647c9f95118642c42c8b96e20e21c758c320645c57b0a42a423224cc8197123e14e2c49f94321630c6b8eb0eb2c650c81b2252cb8aaa26a4fcc9893a1640d611332864ec8faa236505)))))
(br 136 (k 8 14 0x2922024f9892aa0424288b8ef2ec414aa941454454b093f1b23bc8588a90b4ac21c828c52929791f14b22a3bc504859652aa5352b12b2169091f58cc31412aa2147788a8cf1de8189592125e4cc878cf1de4d88a8af242256484978ef40cc34ec2ec4cc1290123e1862b43990121c2b4b127c15e27c618ad39c6589d92f13e8ba062565544f93b23e2148191611e29625e5da3e40cef3ac4cc778bb16e5a4aa94b11733255c40d335344bc5b9172aa2965a49f92f2669aa8211f4d4ba93348513) (br 128 (k 8 17 0x2e22b4a48898f70925b8af0af25e15e4bc6b8ca47c759520f63640e88f1121b62a450af20a425179152588548d71632ae1cc9596149c29d4b0a95242dc618bb1628588193347c87b7a22647c5887b9522ec154a68754cc35c5393b21e22e8992b52db115b11335c7593316e3dc7392f10b1ee45c619030619033b6ab9332bead89f5848f8738bb29644d4d48453c9994b21629653d131d615a2bcd914f226308a90491b22a412865362b08618370d653c6d8a95242ec5b88934e5343a8a962435c998eb117534b496126a44d215d43a4d692738a62859c5496247c7b9210c32423dd171b644cc497913b12713e2c48193b53c89a825a515) (br 108 (k 0 0 0x0) (br 116 (k 5 17 0x1962ec739ee40c2ec276449368591f097a2649c2262dce092b2f6395412e2858eb2f247ca39654948a905) (br 164 (k 8 16 0x18640c40c779824ccb88e510b067b7a40d41182a58198e50ca49c658619410ea194a715e6d8cc96913314e2ec75982128bb94722e5c4939611d621d751172163dc2bc5d823d0b14226c7298640c99a4e47c52c9993f23e10a40c99b0a2665849f91719e1822dc75186ba8e54ec15e19432caaa3e1543a8f745ceb484a78d68751422bc438bb1020527b8978a10a5a763ac612d229642c9992521eba8255c4cc8858a91ab2caa58f72665ec2166d9331ee5ed991bd1d624cbbad2a0a6a15e40cad8f713b2e65a4b595f19641c8b8998cb56c619d635c2ec2ec108815a5612e253d05) (br 160 (k 8 17 0x24e52c548d742c0945791320622627c32c3596729d470a90cb15a44c5b88252d0b0af3dd1712f12f2bc439131772c630c9d91331452c679032ec6645493559444c5d8eb1ce1d649dbd51c4ec618930fe58c67a1619e1121aca3a2e19e2ed0b0db44c2a46d92b2765c49f9033042509322649cb14942a440cb193f2bc21d4b1d644c59c898a949c1ac53d8324e30cb19134d436d3310326a154508752c449c999130db22620e44d27674b88cf6b51513321645cb98818d726627e8992755c4556b15b2264fd4d117226678859034bc58c9386322630c6d858c75913276624618ce5ad5b0931d62ec6188125e3dc8590724e1962bd134d4958898bb1d64ac9787b88722658d2706b94e20e44c9390b26c5688215e55c858f71d658c438cf30644aaace8ab8d389f12644d7f0af19640c4fce719e3ac89aaa27e2ecab91320615e55ccf1692ae35c678b14ec9a92f56c58c6784f94b19e898c5a7656d0b49521) (k 8 17 0x30a24c898c31751b62c485ae26245fcce9271de4947baae2d22a4b88932e635c898af2ae57c9986b91318661447cbaaae8aa7e1863acbd9130b193b226928a15a48398952c58c858a92064cc1864cd0b1123dd570eb15244c6788524a4cd3f1272063acb49072d656c8b93f20a4ad4b58455c7394b16b10e36cab95f1d639c216b19132ecc187391340c60c85ac220655c8fae29a8cb90b2c22e28f8858f723eab885a9634e454b89072ae2a4b0a7e8b8a59030f72b64fc859a149c40d774bd5512f20a33c9d8828cf2b64ecb092b2269987593b112176898678e722e44c3adb12e24bc30aaa8f89992f1ce25e5d8d73dd4d)))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).2 (Nat.shiftLeft 1 183)).1, Nat.lor ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1 (Nat.shiftLeft 1 78), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2).2 (Nat.shiftLeft 1 183)).2 (Nat.shiftLeft 1 190)) :=
(br 132
(br 136 (k 6 16 0x50436c918c54cc9e882a421473445b9511765c460ce894d18a4fc3287f2a233c9d9052b6909de2e2534a59472823bcb29ce18a61ca88b71765c50f) (br 160 (k 6 14 0x13910a5943284898a0d222652c652aa24e629522724ccab94f27e33c2048513b19e4cc9f86798a2146529a28e18640a4e24e35d1336c3264fc6d8518db49c6ba160ca2145b8eb1762bc4e4b2a0e91a5620e39ce5) (br 166 (k 6 15 0x739871ee57ca18af31230cc793f0e724e57ca1857a7e30d550e71ca49d3b13f30256c5b8c32a233d050a11de39c9d89f902344908cf2669e90f) (br 156 (k 7 13 0x13f30a36a6c4d0a4a0d29585388f0a91ee6149d9421763dcd10a928e1ac6189f1a21fd3f13b2be55c9fa569189d92513f276919ce2564941521843a8cf176314f716e918e512312273ae213e33c6191307d13e555270b727e30c918db12335aa8927114544a38b739505) (k 8 18 0x14b4ac6d8ef1231ce42c9dae221649c5d9512664ec8390f2462469f8e70a719e39ca88791b24ccef12727e4ec609b6408778c4a4e41c57844d3f20e9189591319e4ed0b2a431449cc699542c1442532221639c5dae2728618d71762dc7b9832261ee35c2146327e654a3a4e3321d52512533c27c5b8f70831b64052714724e928cf62449c24a43d2b1a2b28e52b618628cca96719e85a760da35c3bcaa8e510251c3953b49c4ec594abb3249c6da4a828518ef30627e4050b2762765952539d3d17325655c629851ee53c39c548a724e30d3f19e0c61d4939252562dc67ad60e727e928c118a674c2a7619e49d230bb29e35c738a92da394b58a18bb29e2a433d6d48c9285490b2b69dae230a2846594f3022eca592724a27e958c094b24a49d3b41521)))))
(br 182
(br 156 (k 6 13 0xc195b27a4cc818c31e651c2a4509b1322a088518a20e60c7b83452328e39d271e635c4fc6d98715e2ecbd9570d1206215271ca4cd1313311656c938f343d65) (br 136 (k 7 14 0x1811de28c48cd294729a29aa794130c40caf95722e1b240d711332c652cb4a9a6953b14d266a48a894928214e45c4d86da066945b94b4ec2dc778d10f642c5794144c1222ec7387d22e90947296504544908af2824cdad315751d62a248ca694113310a758918ef44d65) (k 8 17 0x818c329e42c899331ee4ac22c81a92196688749b52d2204228939891b242d95314a68939412e24cc9f92b2a21d2734ca8d924641da50eb0af3122dcc19412565c517394898758939411b23cc918e91a48998159445c394838fe304348d722648cca8c55d53d0911524fca593d016a065089fb3a176858ab90b0a932e9f8bb10752c2453d624938a78f720627a2dd170c3176858ad90b1234ac2053d62493b5a13b32e4fd171331ce545b51331ce154a8b2a41d4d13b2a229217c50b0235639c8397722e5b88b97630c70ca698f2b61ee2a4ada7e27e3bc6b9034ad8907d2064f449c284d89ce45c11640d2322e3e8db534c52143a8bb89f9432e27b8bb14b1d62e65a4a5a7608a196244a16244ed7110a9e87997f26653c9f9771b649c2bc998c31b6b8a2641c2446d8cb1760cb16e939861763dc73ae2859ca5d521)))
(br 192
(br 136 (k 7 16 0x13d2c64ecaa8538bb1b2594a785d8eb544b49634d44f5231a227655c8989eab64ad210d928e61c3f8c38f310a1fd2b2b648c2bc9195740ca58ab94b2763ac3f882ab690a2e4cc48caa94d2ca6248b8d920a27a51ca5857c3b86715a1954715e2dc42a6648d131750a392122e819574d53b33c5442b4690fe40c8b8578c32ae45c5d4a79634cc6790b484e7) (br 156 (k 8 15 0xcf276244798d92a23dc49c29a46898c19331ee49ca38e71ae53d071430cf2d249d1314e12230c509b659c49ca38a908229cd90e716e27c60ca4a4e51c2c46587344cf745c66c8994320e57c53c938ad20ec18d718333633cc993b226614918f320e99a422f245cab89f29251c619511971131de40c7b95b2d691921256c28938d71b230ca889193b2a2dcaaa242c686b92b2c635a5acb1b72394a4a7a828728db1072862147990515b18319e3a50320a9da462ae1e61ca82a4e19e4ed3344d65) (br 158 (k 8 18 0x20a939331d620e4148f15e33c778a497520a29a24e50ce91b24052b18f15e4ec808d913b1946b9054d51710126a4cc678eb15e30c6ca4624e535131170f322ea1842c3fa2eab8a199f31e9d85693b15e2a4085571946794d10a9089d9472c654430d870af35c678618db1ee3bc539210fe35ca88d919e2bc6505187f14e2bd3509f0d90ca57a9a728349cd0c20cf45ca4a9a3ccc50811ca2bc678d914b52489a0a4884986d0f62343b8db0ab87745c288f31b6809491950a21a82dd17194b28c511320e4d4589653944eca4a0a0d230c1a4ab8a71ee2a53b0e70922ec6b9e63ac3acb71551274d4aba261ca62448d053a4414a5921524999651b2778738af29a45c654629754ec748d92924145dd1333c41) (br 144 (br 196 (k 6 14 0x35658cbf9771ae52c938e5206654808cf25624e3dc6b9831b71b64ecc388b93b65448c9393b60c6ac5b8e722e4ec6ba1633c58c8b9eea787b9832066b49390753535) (br 130 (k 6 14 0x29a48caa8eb19655c6b93b13b52448cab93b65cc68ab97f19e24c30c3dc6d8d722e93a9e4ec9594931a8594b1771273155b) (k 8 18 0xad9012662843e8809172dc5d8c325624e0ae30cada2e41cc51e61011e6a194b25640c8b8898c325645c8518aaa83dc5891329649d3b30641c738f32567284ed7333e30c2e69d9ae44c40cd78bb45c30c7999533e5ccbb93b49c568b9891955276818b70c21865d88b8f335c3cd2760c2bc5b8531d648c4995f27650c2b4918eb404838bb96930e66c589230f6898d70cb15e2dc5389f1523ac3ac578bb48c6d9271aec19ee13e2dc24c4f8a735c48853d552769389d9272aa1fc7994612267cb99b30c30ca348cf2ed0b0af202122318b99af24e53c77a9a15e44c9386329a6d8409551de39c7b90715f2c63ad4d2ae29a1de39d4f33658c3189b17320675b729190b04112627c488af0af2068999e0f742cba9272be27ca691320630611455d5f35e5cccd94d6a4d9a762be2bc9d8ef29a50cf34cd35))) (k 7 18 0x53c3d94d0ce28c60c7388b2ae555272be2be2ecc18d71ee51c5393b17933251c58aaa40c6d84d84533a57cc390312751d5745c60c9d93314e30c4f8db1ae85851c3291709e364478af29e28e13d0315f30e3648194760d273b64cd1306b8db1d639ca38a32029395f29a55c6788720641453c658c320a2ecb38f71d62ce4148593b1ae3dc7596915f2ea5cc81a4ec1a2ea48738ef2c6404858eb1ae41435c5d90344d51)))))
(br 72
(br 156 (k 7 15 0x6190f22e28e484ce92b246b18a78d721e3dca38da97945d130a39b63dc5259117128eda9511511ee43cb19476753b10328e4fcb9a4e3222b64ccd0991296d292131a9287b9912d65e48b89998d5044d4a8a0a685551493426b493a7a1ae30cc59632462ce27e6b8f728e898919472e6838b1a5616251c618f343c43c538bb2ce44c6b8899ee8b89096322645c4d468a826855527a14e66cc38798ca6648b90f1132a235d91282524d0a4a315bd) (br 147 (k 8 16 0xaa855cef2bc32cb117615e55c9ab12276a689a9551ce53c9f8b9a76858658c113f39cb993b3dc40c9d8ba93b206e8ab6162414298a11763044d4508b115e2ed5b10527660cb99ee29a36c799074cc1fc32cb11422ec6086586ba7e4ac9d9ee1622eca68db1e64ed336547d13b0bb0bb45d5b0a11ae41d3d2667589d94d19639c2043aa7a724ad93350c45c45cf71ae40c29c508af36c518839332c642d3d1071469285d8a72ae22e7b99d26641c44c6da1615e3ad3d24ad484f8f70f742c838db09f20e15442c838a6304ab8da20e494e51a21ce68c4f9075e4344ce85535a4d42aa899071cebcba2ba8ba8d11ae1aebd82c4408a63ac6ba4a40d8d50427c4f5a51735d46098d24228e6949e8d2a6a5052514d31432c578579ee484608c524a3e86092120e758b9892b12314d09411d650c90ba2a485796330e63cd49ad2760ea4ec82957204c48a18eb3943042a8e715e2ecc4a42524e9) (br 93 (k 7 14 0x20e27c889251e630440903103256778a31ce2a23dc999211d223c9589a89594659ca584f8af1de39c62a4261a9e256494a38a094739c58c9285518a52c9584796329a414a5a92485170e72064cc7495148c32c51a227583b89f21651ca588b88f2423a4cf13506524a4d4a391e414608e9266778a694328252c749ee43d13) (k 8 19 0x10524a39c9992321644c32ca10eb29e4949d89f2463bc7391122e364c321e33c30c27830925204369051d610644c7589313e1dc4d9ca5888798a14621e9d89b19e2663dc658a311758cd729c35c4f88898a26a4849d87b28644c9289092556c444a68e520e43c9193f292494ad98a1072ee918c6a761b6a49131a2226a08e906b21e88a665786d8cf14619e41c1ac4392318641c7510665867a0a2827289da4a588589051d2364a494130448427c7792115e4cc838a321e39c608e919e9d89094d28e5044851721e6b94e8189992b29e43c4d90b2263ac414909252843bc5048591124239ca330c42c9e9332824ac39c4d8cf2269296221e6287390f27a4ac42c9e92135c18241461903494878f71254cd3b29d4b))))
(br 62
(br 212
(br 136 (k 6 11 0x1032664844295520a36c6c8958b710a52c999214ec1b6ad96928e4fc2ec5b8428b722e42d6327695873a426185892114745ceb) (br 160 (k 7 17 0x1631b659c2bc758731267ba2e4cc11e8b9952e264c6793325618633cb10d63dd0b0a91ae1629387ba7e18636c40cd729ecc90b2666c5012766341fc628810c240c52442903276594a91822bc65440d6552c30cb29629294d) (k 8 19 0x858811ce2162dc81a5619e2bc5b8bb08115e3ac3989328e43cf745c828ab8b398311e2dcb114f28e2c4ab8ab9864ecdb0933dc23c349671ee35c1cc548b12566da1e4cc35d0b1d68086daa22164147b96310353479879973206aa86196332617641c5896b32639cc7abe21640d551872d24054d45ca885792731a3ac35cf735641c828ba97114e35c7990556c6195110729255ca789f1ee39d0b4fc5345a4a69272e65d4829ee54462ca78c18e715235ccd8f72beba97132a634a5a1624e6d4c99bd33657c81847ac62c62c69399311e9f9510b7315014ec5248390129e61cba95f2963ccaa8aaa165452b0eb0af0eb18a214c68af404a59272929d85389b15e53c939b62ea49cf313b2aa64c589712be52c5da1699a4226a27c1d48191726a538af0c790327e43d651d6a58b28b71768289d9491761aea595b27e0aba7618d031d641c9fa669088294710558c484eb54525)))
(br 202 (br 136 (k 6 18 0x5d9130510922ecab87916e29d5b32e5a4a392325652c1ec4148b88b96231453a0607524645d131a25a4bb10a52ccf2422aa484428589212bc6d85d94b246484c339c52c4285d92b45d0f) (br 146 (k 7 13 0xa91ae3142bc67a262ec44d4b13527e6248196217f2ea5cd2717622e7644f8db44c838eb51c20e9f9751712ea49dd9296b28b48ba9134d4728728c331e2c489a962ec6097142c58c8992b1caa886b9573724d43f8bb2560e75549f9992e252c79a6654521) (br 160 (k 7 15 0xa9162cc8998d95c46897529a20651c5b8d719e4fc4fd5b2661ce7b8578a724e15e3dca1186404db13f1ee2dc939471ce4ac998db073b4e2dc1ac3b9030d4a92c43ac5cd2708a39451cad8bb0e65dcb886dae639c4fc93a0eccb1227e44cb9883a4e31e95ad29a8c1) (k 8 19 0x918af1ee2ecc48c32a236c8b84f9432a24ac9f8579274ec61c9f94b3328b98a3cc3a88087b1e660c95879a665c4a8aaa3948583594327e30d7514b2861b69f8bb08513f276cb90b3dc42c9f9072d648d5141451c2dcdc90221e4f833a0622623c7b8e713e224619b624e2dc2a88109e2ec490f716236c3b84d15e69427c57849664dc86b9b91d644c3dc6d9130c622679b32229521521dc49861a060a21cc81b7210f16e144dcb32228f217330e4fdb91164ecc199918316e4ecf718927e27e53d973064ed0b0e7177664588af2769985ccdc8a74cc39c7b9331cd930672024cc3a88593314c49cb18a1853306cb885b12ce9712ec0a49d9270421ae2bc6b0e70f63cc810f722e41c4ec85a9ec4885ad231253c9f8298d73dc2ec938d742c6cc9d8d74cc352a453c9d96b11714ec188992324ecc86d8e713e32c759131ae33636c6b8e76e53340d2109097635c48c5d8b120a4ac898cf21e81aa29a8d9)))) (br 178 (k 7 15 0x9990328e53c959570cf27e838859832064adc92a243c42c3dc99a565454910b36a4ac819353b220e40cab9831b633d992a227e4cc1e4438e749c52c9990b4ec75a92928e90f724e30cd69670a719e818e912727e89843c93a6a344958e53cc59c1dc4f8e541c6b92739d390b11b251c6d92319e4cc758e48d944d11) (br 214 (k 8 17 0x45c66490b1222259c9086f27e42c53c9f90b28e27c5b8e721eb198628e60c998a0b56242b98a08612ae48455c90b322ae484cc8d2ea8404a38fedc87390127e504a38db15f2b64059140c56cc895f2065ccb39335252710324e4cc959511392be5452110721e4ac871ee6b869cc1a06524959072221ee524a094745ceb06b942694a38930909513566b99613e21c678a38512b62849093930a8ba0620233c998b728e6451144c4fcb49772b62d2a89c928e19b12614e81a8e39c4fca8b92808618eb29e33c45d77524524a799320648c899c916329e44c8188b993524688ea3954113f282364ad9475c4d08c5099a2648421e53cbb1210f68186a29651c91933315115d44298d) (br 58 (k 8 19 0x1771ce2c46d8af1861ce36c6187364c0d256cd38e753c8997617629cad9172ea6750309199e43c6b99954445c538b11a2186578738a724e39811c3b95e44c58a068088b94715f1ec7984d8af39c44c588d12a261a721690c26d90b10b3dd4909f88992b1243dd390f724e39c618d716e2bc53b326453511724a42c95a921ee40c589912d226aa4aea22e49c619912ea42c409491422c4d10a4a6a4ecc69caa08a393321643c808b390121c524db0a39332166790f16e898858e748429c309ae226404918c10e93264fc5da42364a5aea3260c2a08c11b221639c9992b27e9094b554c6ae216e3dc578d116227658cab94f1912f661c56c7ba76daa421ee20e42d9d5042bd490af0f7242c99511cc3dc578cf29243ca888b951484bb141147176505492a23645053515b29642c6cb4a92b121032bc5b8bb0b124655413c5d92345c5b92144d11) (k 8 18 0x55c87887a8e39c838cf2a21864e4798eb15730648c45cb59890c31aec1a9e56c27cbf94f4ec56d3f4048889397727627635d0322241d3315511753c4ec54a7e4cc5da161aea8a4220242cc891121e29e114759861868b8298b72163ac8b8999511525790f09c84530c5dcafa4e27887b062b65a45792518621d4132c39c9d8cb1173ac45caf06130c8f0b720e4941a8eb22242c7b08b9112bc3d94133cb115b3325444cc9287b2c454445cb18c335ca38a3a9e26651d3b40c27643cd729e0d40a4cf14f51c859521492c655c7398342c5793349cdb15729e36c2dc6598315e11e2dca49d68b9471271b68390f21615e6b9ee28256c9f8cf2a24cc48cad93f1ae45c9310f27e5089c88b8cf51c9995f2a22be4e4d597319ea089c92322e43d7113f28e30cd58731526b99622e4fc87a760af43c678a38a39964e51740c2dcba8c99632ea5a45d98324251d1744513))))))
(br 156
(k 0 0 0x0)
(br 202
(br 42 (br 146 (k 6 9 0x4eca59271e64148b84294b18649d0b10522616244cc9a6a6c842d271764ac226ada0627c52c5889f322408a390b5c541) (br 160 (k 7 18 0xb12464cc899764fc2c4ec8898e72aecc8c78eb2aeb490749c4fcbc9832ae1ec998a31ce48c58c28c999b255dbd3228188185d9131243acab993176b49b10b115e6c8cb97932622c6c83992729e48c3190740c22c818c31b433c1c8a13447518aba88531a10330655d993621351b228c9f8d7162cc971404689115546094d) (k 8 17 0x2765b9072864fc7b94b18645c40441c939ce52c8b98a3cc3a8938c31e645ca588194b22eb8aaa27e52c5790310724640c448b119e42c958f76150513f31a37253c9f90b49c53c919a91128189f98d10122e31482a06b8aea11336444cadaa25a43ac61a422ae29c6b8e724636443c89aa241414e45d010eb3722761acbb8a114e738b14cd2140c27c408c187515e43c5388d1246c9911ee13e57cb58bf8a72d6cc97730e4ecc18b5983216a793f1af2163dc5898345c60c618b13ad2149c234ba869322256405512d25da6a1463ac8194b2e220a14e1ce3ac8ba0690aea3444fc8793324230c758bb87b44c20a9593314619e364a88ef44c33ca195714e30c8ba4281830d052564cc518998ef2d2545132ed3513f26660ca88892d22761ce998eb22e5552153511))) (br 146 (k 7 17 0x13b1ae40c578b127a5e41ac6b9b22062bc4fc45a2615e1cc6790336433d3d6646088992703a21626c9388208256d35102b48eb16921624e134d89692166d86da7a629750b114240c40c60ae23a83591321435c899572c62ec9d94b1572c62ec9d94b157276238ea2144ec548bb27a52d0b15721620426c40b72664554cc93f5c435c5b89b15e2ec938ea52c798854cd21) (br 154 (k 8 19 0x4f15e2a453a7e55c9d8bb2c61ae2bc49d1316e3cc83a6620e24e578a71ae7b8619271131865da160a632c7387b14e19629c6d92115e8185894f09e30c3bcb493344cbb44451cad8f70d92163dd3f08136e40c4d9471b649c85aae4f45b87584d8a74fc63088a26798a78d927a2bc7589390721640cd76f420e44d271770c675ad2a08938f31963ac6189f0a91ae3ac6b1761ce49c919ee1362b43d83d8d70043c9b61361e432c61b5e49c999112c4898548bb16e29c2dc4cca72042dc510af98753cb98c984911e9fb5215e49c61857a9ec4a4280889845113444b49211de26c45829c9d9b145c879111472564ccb11ae1de35d131b226690a0614e2dc6b96915e30c6c8b993b2ae42cc194f1ee9083b84791680a4e18653c858a7103116125412225d8ea15a29cb48bb16328e5a41514722e9585d99712650c3984f8f71ae8590348505) (k 7 14 0x1622ec7798909f1de7589590f1e4608898bb1232661e46c9136b441462ae2215112022a445c5790324624620661aea1ce53c77a2249c4298930a1ae49c5d8b18cb2ae35c9d93f2167ba0a908858eb2e255c8b91127e11627c6d8938a11b6404959652a5753625a444c809b12d23a48890a057a5630cb293f206368eaa088b94b1de4fc799013625a42ec938c30bb2bc8191109b1124fc8b88bb0a444854854d))))
(br 146 (k 7 15 0x35c4292718a36c0744388d2a439cbb1d603a1ac9d96326623452caf9b13325ec9f94726ab29021b639c8b9821ae4ed0510b2c61d422658c578eb04220535296da85889aa16aa9031271e629685acaa08b18d598f56c7591308990b1d6b4a762269f8b4aaa22e39cab9332066d4858bb2aab889393527627652db539a2358913b2964fc67a0a908d9) (br 144 (k 8 17 0x2c48083f8e640c17cbb05f1de2ec7b8cd973276c48c226639c8588ba9a4edb10b995f49c62499a062be3bc613622a86d89f1942b4bf8551deb48c995f30e4cc57c8890b22e66c550ca2be9d9690eb3362ae56c9d8eb332404c4a4e2c64cc758652ec58c329529eb7a32640c5d88104097640d9b15720622640d9b0a4b98899110ad9572c63ad3d1156913f625ad1272e65c4cd9571932e69d8b1987186a78619130ca5db3a20e44c55cda8b49836653d0c32e655cc18f342c998c1a060d71868594b0a927e4f517206266234eb5c41ee5cc81a2e3cc45c555344289e8cf22e2bc75a22aa87b8af22e55c49c9995b27627c57a7a2765dcaba7e15e35c939ab2662ec7b8e72761ce3dd87216a787386120661c40ca78291945d8818bb13f176cd9871d445c9eaaab8806a22ba858c3189310a29c578bb3dc5549f89da9253ca5a1633d05) (k 8 16 0x2c63ac738c4a4e5348b9051173a4898d92022ae57c59c7b93d49c5349e9861163dc819274ec58cc193b2ce4f4939ae08a4ec6b8790ca4f47b835c452566da1e4cc2c45d8c31ae36d0b1932b668cd894d2761ec9fa260ca3ac808e714710f36c3ac498af3dc61cba8651269e90345c39c859030650f249c438750af3dcb74ac82a929a849c62a1640c3dc9e88710a3ac80867a66898bd97928e4f42bc4f9bd2e66d5690db1d659c9e8f755c19451d132b63dc1527b9016b53f058a8e404309b540c3dc8197928e22663c9da7aaa94d18a52d1750455c9f93d2263ac51c6c8cb2263ac57a0613d112ab90f2ec40ca58eb14b3cc5d8a58eb15e4ecb716515e1146d9052152b10f4cd11))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2 (Nat.shiftLeft 1 78)).1 (Nat.shiftLeft 1 71), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2 (Nat.shiftLeft 1 78)).2) :=
(br 183
(br 146
(br 114 (k 8 19 0xd929651c9c88ba1627a878ae939091364b19232b61021943e88511a5d90b14610b182a4a1eac82c4c313e29c9f8cb2723162be574bcb561862dc6589b55c6240144dab2b98b9ab69e86c86719626d470d92ae2c43e9472b658cce976242284548b11362ec618b742c32c4d8a91663a4999430b314213e2a45b889136284b0a163a54943c8fa4e41c504938bb2a23649789990b28e2ec9f92341c2e25f4ac9e61a3166799b287897820caf2461221cc578e71750e620caba7a4bd2707318629c60a9628e32d3f5051723e1ce9c9ea1570ca484b893f2aa2e29c8e945c9183d48f9764bc9f9330e628c9f1731860fa49c488e91b21cc4e4b19552bd1716648cef21e8985d94112f0ba56c9099d2722728fa2e7583b8b32e251c4bca885da8e176a1a162162ec8f91348d09) (br 119 (k 8 17 0x3b94711f5645649192129255ca594327e618348c116232e9995727a12662459977186399474ec4e49989996127a9d96528e938679ae17630ca89d63125f4b89491491122c53b2ae2ae282326ab9494ec6ba7a0b31269d963364162224a4a7630655c9d85787f20c1fc733643654749c6785886b20a4846791f1212721826c99d23ebd97627aa58614508cd2424f4a593b47ceb45c2e29c93b2aa51c6784e493a8e4fc9d9e618645c58c578a92c4998cf2760b110230434b0a74a0a48d1309993e2dc33a1a53b13e30c9328e12651cbb0fe2ca55ccf0d924e33ca391f39d090bb0bb5246c89397b29635cb1a2e4250f) (br 139 (br 87 (k 8 16 0x44c828cd2823a432cd08cd0ad19a24cc14844843f8a20fa38819415a423d43d46582f0c44bc1d11526c738a487d1b24c922162454aa94924656c9f92f15b0fc8f8909390e25047a87a8cd11ada8b124c48cb192f03c9622844d2dca90430ce0ce3f9630f23347489c8752928f8710e91224548f88a95b282b19622264e4ac91f33a3d4a49760ea4fca487d0b21745089936416c5989b1232726149394925e26cbb15c6b8e18eb2f62aa524a0ac62725d89c87920a47d232dc77) (k 8 17 0x1b2204568cf13641c798508a71b26b8408b325e52c5c44c89b2e62a4bea927a84c8a11960b322a6587d29c4482c49f1cc35c4d8a116e20c538b31fc2b45993b1594e4b08a392f27627aa08a10d71fc811991642c660c3e92f0fe1ccb3142a49b20f21bc2e89f0f31ae3d41f88322627ccb1361ea598b72a42cc4d86715235ccd49c56cc48cd2ee52cb88858d71869785490b51cb186094716652c52cb097d1422a460963524d91871b29c8e943c484589050a71624848f99a13d2826c99d196525271493d48989395919a44c1f4aca422cc2a44f90524e3d48998261c670f524e48c52c9198520e44d4733a47d631130a11662a44f95914910d634e4bb0b31863343f8e91121594bc9195719a44c829632725d8838d71862444844f84919624479454eb)) (br 144 (k 8 19 0x2ecbb95714e30c5889da3e28656c6191f49c3ad3f09315e57c61a0e35c2129793f1964eccf22a5041ae52cd589b186518eb15e3342bd090af93b1ae9387f2a23ac5794b504a19070b714e4245993b162978cf39c8985245993b0e627d2715727644c84858a4e548508a91362cc4f91f21233c899432ec5844d8c317b1528386189f1ce2cc4dab244ca342c2dc334678b10e7504a593f4548591305d2b22243389793f322224a31764083e92f30e1e49f90519a1345788f9850a62dc6793f1ae24e4d8ad45426cb12a4f3) (k 7 17 0x4d893264af93b0c6146658bb1473465042dd0b1764bc8f90f2f67985d99e2bc284b889f4141d4749750933d44d8b725e33c8f9510d915e2442454117115e1ce32d41296799570d91362dd0b19e8a8cd8ba9572e25443b8b73364cd0b2c63350f0a7102544978cf414b317314e32c8a90527644c8f9271e62bc7585793913928ca59132c24bc849ae23e3ac918a9162454658cf27c2bc47cb193b19633ca70b12c2938eb28234a7996641d3f)))))
(br 144
(br 114
(k 8 19 0x9e9391592c63dc2927e47c1ee24d3d3065649f93923eb98bd87727e3dd070f716282815cbb1960a4398ef2e627e7981f47b22e2dd0507b41c32c9e89f1171e647c4fa0a41c910f320e4cc9b49c50c24c4fa5e4fc999271962ccaf8b71622921bc3d83e96e15e1cc3e8911125444d8a328673a0e10a24453cb093d2b64bcaf13e1262dc4f9622da3dcc993933a58cc795f2964bcad9768b8b987d2da2c457ca592f60c4896333618c738b347ceb1570911822ec4986d10a9e89f13d14b25e4fc9c96227d1f0af29c244498a316e5642e86d10a1f453a0a618798e70a12448283f94323e4fcc314685828c5989f0c64fcf70b11862ccef0f708d1621f44f91f4e42bc428911820a11b630d5b0811221d4c153419448ae29ea2e0e62b64e4bb13652c938a33cc9988b91f2864cd0b44c2845b86110a14d0b72857330241465976266234a79272aa4fd1f0bb14125e5ba164f509)
(br 138
(br 102 (k 8 20 0x2dc738731491ae63c7995b27e6d8cf1d623e4cc4e53b24e182292bb94f11255461939565050678b11862bc59a7e15e33caa95727a50cdb12713327aa497d1570c149d5539ca7a8216e3ac6188114e27a53ce71b627e67a462e63cc608db0d22b4538c316247c5084684509a29c6187f0ae24c2e87504d8ea588ad08d0da3cc5b89b12654810c399621ac568a10ad0ea224db13635c2b8ee1261d4b32bc50418da727e524a797b10210230c5b93614e2dc2d9669384d8b324675a2e13f30ca48632e624c7588b93b14633c9f8d71172b44885889115a35c51ab650c2454936d11) (br 52 (k 8 23 0x1361364687b8a72b42c45b8ea1ce1fc7b9b605d30e3049f8f30f29988b9952b25f4c195f1069393b10b09e1cc839273dc4cc3f8850ca14e1bc7987b13e2c468a4e488ab93b1b633c7393624636c79a265485887f0ba53c1fc731963dc6b82b13615c39c6b84187f39e32c358b11268b93f0ee414a917724650c498b18b12d25c49c88d2ee5044d90127a19655cac94139e26d2330624d1714939c24c3982b95b27e564525411e6999ae0ad3a619c3a8e62762b5631412aa524b19ce50cc32266d8aa96328249c8f90727e1ee1fc448830ae6589309191758c2d9332dc2829d89310103624cf72666d9a2578134a09272b618d1720a2465b8d71492b24147906b1ae2c49106230c1268b83b1411ee41cd10a926644c772bceb) (br 72 (k 7 16 0xa793f2461ce5390b0e724642cdb0f23444f8938f72b644c4f8a72cc30cb88310f241c6b8f713e224509d61fc33c2885d28219e39c8514e414282564d685f20aa4902022284538651a24f8598cf0fe3d95216613c368890e70f61ce5cc899432461ec4314636c1b648c8894139c79a663a95e1ee39c758af22e0c43dc491120444085d2c435c3b8e910727e3dcdb17329e598a7133292224a087722e30caf16228432c538d7136112578ca44cc1) (k 8 14 0xf4738792223a88592320a444ad15127a444a49820f20ae654d10521743b85b917276414498512b4af0da19618cce81508a2b47997d246414589520da204c699529e5742156d0890eb19426c318c330240a9222632c44c8b97735c2c45690710a6191f0c329e41c5695e9f87386793f2b69182c91335230451a169986085d0c12a433c8d08113b31655c83b12ae82c83d0ba1b454aea1622a42a4810db1ce60aaaa0858a7209a1b44089b1122b46b83d29229226cc11491ae6548985885716e16e368ee0f2304568292ccaf04eca789b15e3049309b0f2194cf11aa4846b522c4a90b559))))
(br 130 (br 88 (k 7 15 0x224498a10b61cc518a716633c1dcaf07b9332ec244a90a720e2dc8f99a18649c778730731dc66891152578fa2762cc538a307f14630ca793b0b23dd1f2223ac11245c518ee578a107317649c3e9a23a83c8d124e184508812aa18228c5993906114655c2d0e6668668cf1a4ad) (k 8 16 0xa78408ef50c3dc2852f1a21a2cc8812d21a23055519ea68608572162ec6794b58458450a7226636c3d86d8573dc518cf10732230ca70cd3224e4ad15530419c848978d12162864bc3b91f424a915a30b4223e0a136c978ad2161f45b8cf35c0f63bd392864cc4cc3b91727e8f8bb13b1ae9795e15a1eca488b8932bc6583e96e12656cbb0af4cceb0ad14635c57897a3e36c6799a4486d97714e33c7b9091ae3ac578678bb50c4442bc889d647c50d094bc35ca194f33656c50d2f07b1463dd1f2169daa21d61ee1dcaf17615eb08a106523e53cb090b57419cd111114f1ee47cad95520e585910a72722eca68ef2844d19e14e4bc5189f23e2ec679121d62ec610f709e2ec5396109f14e268269021843ac919271765b49793327e5342e9422b25843c8a1102184ad05f2a5091432721224fc779074ccb094f1772762ec4493325e8f8cf3358d)) (br 186 (k 8 20 0xb31ee07b96e778538ad126598619b66088b8c3126564808d11661173443b913166404eb14e20e44c8b90158c3cc7584490108e738b71de44c6b9074cc57c5893b1990fa5644d86745c6b8159ee4bc444899172a21b6424f73bc44499907344598e62120e62b49996626c839011011362dc3d8b31dc68a4e5786116324633c63cab9494f464d2f09309e2bc26c9e8cf45cd10f32e61dc6790b0611d61cc4d91a2c4b31572823cc889333bca19761ae18653d010b144435d3b2162924ec4d9011d62bcb32265187b8db14e35c8b8ef19e26c758691570d25d91112f26613ca08e71ee09e39cef0f71dc6d95e34404460861146468889130b218c4d86083d1366d8d12244bc7b88d0771a46882d2121d64ec898d714e424859821b61dc289461844995a328a9) (br 170 (br 66 (k 7 15 0x4bcab81a99a61c749363dc1a489907123424ac86d893022888aea025789795927c1ce669461092ec318691d61d61a46b8c327c47c4f8e71ee35ca30770fe2cc999111ee36c424e704f0f71b69e8e71a4af2443dca88cd0910d25f4a085d1264448988b9070fa2445dd4f24e688518eb176504772bc2bc6b8cd2dc8917d34222499959282246848a31572665046799a568574b09952449e87d212404a9) (k 8 21 0x1d61cea88691ee4fc888ab91319a2ec88ac22240442c9010c30b20c4a08f31b6178808b70bb48c3dc979b61ee4bc7b2223b88fa0e27250c9993f29e1ec978f713928222244d3d3bc8388b9111171b63f8ee1de47c7b9072a26896222e0cc738db0fe30c9983d89f93313c359390625881ac2786d45c599110665d92233e4bcae8979623dc4bc3d84316e3b8eb17622e36cd1224af03b9624fc3c8670d24445b8888692125d8c3971266544668799760e649c35a0257936022164348791820b314ca78ef13641caf0cd2042048924c424888938b12224241d0c317636d070f71024494e19a1843f849ccd55c504999132124bc45c6d9093dcaf0b8aae2dc538f32128f85b8a71ae2c467a2242cad0d719a5246d91f15e23e39d0122629236c3989b1ee39d0b0d7444a3)) (k 8 16 0x2763dc848ab8f7574979ad12335a42c979521f4a88891170fe5847392f27222e4e4809094f4858ba1124fc4048f9132a233484a7aca88b83c93f1a48992f2342dc348cc9611612244f8a31140fe33c57ada42c5d06d99a42c9c9a12c2544c091a88839c6925e4042e86d91a2843b8508e711a3344096e27c4882844d88d212688ef13e1dcbb1952763cc318e715b2343e9662ae2442bc2bd571e65d986a68a1884a9a5249c8ca89f15a24436c998e7334890e71ee33c5d90b5457d))))))
(br 147
(br 138 (br 104 (k 5 8 0x1810eb1eea485787f1d6a082bc205172f64fd4148c85905) (br 164 (k 8 16 0x10157c6c89915e32c9d84083a901174469652b21ee2bc1322bc7518660a825987a8d93020fe99840a823dc9f8a10f50fe57c6c952858ac8791463342bc5993b28e2dc2cca314e3d43c9527984093f2be404574ad8ab95b644af8f21d632c599ee15e3ace90a70ba2247b9cf33413e598851ce32c6187508929c57820c4d87318c29c4f8a932cc115b13d2b63dc6319653d010539d23dd81564508ba8810a90af1a45cc298a11021345b8af08a234c13dc2cc2dc608890b63f8f739e3accd50517) (k 7 14 0x588812ae64c234c13021222bcc08eb19a5a4e918f27655c0b43484919a2046c8578811eeb4981625012ea0cd51c54aaa2465ec9d9472ba2c432caf8d7304574b99473dc2c6564579752c42cc7a8368a928ebf9572f6668419471967baaa1ae304578b108128e7b86189f15e4f430c5689f16ee98b10b126dad0f75ed4f504574369b121627a4148592313e47c9d9d2246554ae93b2f28088b8cb1e635c7b86b90b1eea79075053f))) (br 164 (k 7 18 0xcd2aa4ec5045b8f728e0e6364c38f74ec5d8808d112213b3dcc1901504758bb15b53451c9d95d176534f55d4aca7a4e4244618691de2046c8a11a22dc304a697510a565172660f24f48ba722ec80a1e1ce8f89f8e914685907) (br 160 (k 8 20 0x3cc2bc548578e616cd68ba15e7485999a0e62b4469470772bc688a90f31d626c26c5d142729621ea2cc668853644bcf714717619c584ab8538732c2b9aaa3cc2ec2443d4c08ba588658853a4e51eebd8aa96131e5cc6185d9962aa5d47a9810af1ead6866976a7a4619a1b45787308a194b48d1152534e08598eb6a4c68854ec55c574669571d432cab8b313d2ae668d11762a5752768087b9b329a5546b8cd25e9c891a1214653c9f9091ea3950b10b1a24fd07) (k 8 19 0x8799110a604ae91f09f162322204a6981182618bb45c9d8c18491860a71962cc40a2e27d932762a4c0a0a39c64c3287515a2044fcaeb362eca38b998f306534a392339443c9db024bc738428a129a26c658730e5554ba8658af1623ad0517643c83ac21d64fcaa8cd5a4e91a21225842dc579a24ec6084f8f717651c6a55d3bc364b288515a27c508d11ae3bc8f8f728e9f88f8f739d090cd31244c879094043942ed130f731e30d0713f1622a48f85086d15247c6c9de35c3d50f3cc584ac8918af0a12667985d9864ec56c3b9970ca224aa93d574ef09f1ee2849d8c89552ba395610af186394b14fd051ce29e194349810b1302a69a12c23621a43c88911a5341dc658850ea53cd133a575591471b2be87d0b129a2b29e8c094703a114588e50fa56561414184689d51223345342992f3dd5545d39))))
(br 143 (br 136 (k 7 15 0x2845b8c69c325e4f49f89e8890ea7585b2bc338b180c9391633725b95e1343397618624658c9c97636429d3f2124f82ae5da2622e1d4a89d62ae3aca59131629c85dc4f10a4e47594b21e9d93f3bc4ecae9150ae4cc28444a7a22e30c5ba5e3d41f4829621094f4778cb16225e124588796e41917b26656c9785b8589864cc7767c3384691713e1f4428b1133186ab97628cd1) (k 8 20 0x2aa414348923348793b1de25e4fc798e754430c5d8b72ae43cd111729a61cd69652b22bc979071d639c72824c5b9174ec52c3f8bb2c641cab8518bb2844c98682a9214e28c3f95716e41c8b8eb0a4a7655c7294f27e10a395172bc45ccd3a4194568bb1463ac578bdaae0c325e3dc72b1e18cbd8cd41c7393b1e61221843e98107d34434897959162344564a68d116e33485554284618b10a6962b687d395170cd10a3d50f4e4808618f321e2dc7b8af31e27c82879a7e0ee2cc3ccbb93f3347386093d15a0574e49f9010cb132304669012ccaf30c7a8c09591712b2368451521c4748598c30af1d44f454902285493ad171391ee2dc34901061875272488b11ea8b8348cb15228d0534515191182544bb8578a91229d8618b763c44cbb9632964ccc79ca2c6ae8e72f64fc564595712aa1ee9f9131571d644ce519a39c77a728490b)) (br 145 (br 138 (k 8 18 0x36c889571112ae2c55b29e35a404c09712223cc5b4acab62025655f4f4564c994f0771962dc6894f44456c488b70ea2c45758f1a25c4a7a8224d3b1ad312614b89411a255c9da72142444414c49712b2404a79410830864eca79962ccaf13e9f8a08cd13e1ea5cc9d95d2829e8828791d258d4f3ac504349392b2175312a0a7a50c2722b2234b18e7a824e53d2a250caf334aa8a19551b32765cc34943504f50af15b344b70b714650ceb2267b87a96334e3349c8669391eea397b2662662bcae963554334ab95d2f630d5b0cd35255cac87bab640433475a9e2b23dd3d1752b653c5045489b29e8096d30a9d8e907527a9ca2e738488991ce24c5b8ab9662223f85994f4cc22e4fc4da7644ca92ba344cf) (br 136 (k 7 17 0x9f89b1264e4ab8911ce33c58c829132725d8eb1412764e43c96327e33c7393e3345192f16d212404898771622725442c4399091ea53d3313332a534a19712164bca339c29ca09052aa534ab9390a715514e80a7e8b8cf36c4bc678b11052b62ec9c8ab8b74bcaf146688a88d130a30c898349811861f43f8913ac9f85c4c2a761fca728e33cef) (k 8 23 0x5c45495b2aa33c9994715b2aa51cd11434fc9785d9ca2ca4fce48b726657c539571864bcac85d8b719e2c46192f56c27c588c31763ac7293f19ea1a0a28633c588a92c627c5995b2b2534535550bb2e250ce50f51ca27c758a34fc2a4418bb19630c51a8e4bc1767b94755c6da262b2594b895505da122c4e50679651627b95736d070e520e2ae5344fc8996333cafaaa8b8b88509ca1ea9f85da8e4bc6d87789317651d0514e2dc738284569ee2c472a0e29a564aa9612e619aa38b998f19aafa2e1ee45ca78691ea6886049da2e19a839d219e36c32cae93b2da624429812b28b8d14053d2162e219a5d4c58672e2244f510a56c728bb28e19a55c53c6686527e2ec54aea4ed010f72ae9c84292f1612ea5c4ad9551ea7b94712f4cc5543b8f526651c5399e0ad16629ccf15e4bca7a7e1ce72a1227a30c688a929e16e18c738cf186564848a91b6ae89ca2e8386093f0fe4cc728b7176176808a342d41))) (br 153 (k 8 20 0x19c911ea1fc7587316320e19c9d8eb504b28af1412f6798608731425044d8f512228d0b20a15e42c5b8cd2ae5048290f2cc8883050115a4e4a083f8a755c2243989d95229c568549870d27a8bd9470f2669ce0ce4eccf054a924e427c58a225647990b28e878ad9712aa524b987a8ce2e2334ad9392aaaf8a49590692b65c449a8212255c504c99432aaaeabe6b8f320a579b62ba5cc568bba825b4ac8a4a7651c56c554a09e6548bb9472b2244538d91524f82b4398771624445399a364cf16641d3f0cf1d62bcd110908535ca38f31ca3d48582d87b0d61ce574932022865b49d8f52b44e4c296219a5944d90930a504c10a094919e9f93e4143ac8088527219c498bb21e51c5b8cf345114bc7789e8b893d3bc9f8bc88916261cab93928e27e67a5e27651c978cf12f2ee9e93f22a8290b1392ae534a78b989f2023645894d19e9f94744513) (k 8 22 0x1865cc3d4e51ee3349d8bb10a1ea3649f9051a23ac5d8ba93f534ac9715245c4e90d72765650103a845394469c510a6d4ba93b13b2e65a4bb8b33dc394eb18f2ecad9550890891d67a87aaee1d63dc5d8f52e6ac8baa76ab8668af2ea55c9da02a094b13d0651d6394bd9495b45cc5793d0f73946cab229a5c4688cf4ed3906913b30e2c47b8f35942e2a69011a2276b2aea29a1e65ec54a92344a89ea2922cc7b8b71b6728428a92ba3950914d1763ccbe884aca5647aa7287855c608b295e2a44f9471626d93f193042b0a5c58911a2a43d8c314627c6c9ae1551765650113e3ad1717b2e220a5c42ecac9b28b89f1ae28ca390f4e467a261551b22c47a93b292404b982b8d719e3ad130eb2264fc9f3068b8ab9852ca544aa87d2865dc3f90f1464ec6184fca305d404a71262260b255ca89852767a96242c679b60ca554c18f52e650c518cf34511)))))))
(br 146
(br 132 (k 7 14 0x29c6097728e41c22c1c98911a2cc4f8a733c574b88451b648467a0a39419e3653318627a33c6cabe3ac8392713319ea39ce2ca654679772ae414ac8ac9654ccae97112751c30455c939ce2dc67a768583295922657427e548ad334488e71463ac5d8af16e41d23) (br 144 (k 7 17 0x679492760d74ecc68f34cc33c6b8b9a9631a2244088b1ae22e33c52c60971266c69521ce26c619469d89387537a57c3ea928589f8b71962ec758e715e2ee3ac9db123044ec8b8eb176b88ab96326639c7990b27652d9517b22661ca497719e2eca590b2763ac4ecae93321641d7110b09a394518f319e2ec5785d93b13b66c751d69a92227655c838e73353d10b20a52d51) (br 160 (k 8 17 0x15e2ae4fc691821fc4d0ce10e12314e524bb1b21ca609862c610e1aca4aea7a8d751c30c5d8af2ee4ec7595956c22c7a9b62761fc5d4588c12d218221cc18bb18355d7b0431829da4e1951eaba84895b3954b0ef24e52ceb18f1ea48cad93b1e651d594f41fc35c5493b27a6c8a5976678619391ca2c62a47295e36c51851a964fc7592741c24ca394b0e658c9f95b0499352c64e4af364758a38812e256c7a97628e3bc9c9631ae56c9d94b0af2b630c598b12e29f9e61de4fd231b633d1315f1023d458c9d95f5246d8e50b12fe26ccf96319e48c68513107292a597611645c3d4e508109b1862447397b39420e22cba8fe1a5352c41b2548a3a6a89a4e2fe5ec32c618f51634d52728d0b) (br 156 (k 7 14 0xe72464d4998588f50fe9f8bb1d62bc7292712326a36c6653f2ae39458d2744c15e3647110a36c509490d907d3344eca3a924895941444c564458a32269a8b327e18621c839571ae6da1e152414758bb15e2264153d07d1625e49eb7a1523647282243a9ca5c53d56517) (br 145 (k 0 0 0x0) (br 108 (k 8 18 0x9f1ca2a48588b97b30656c9d9332161d5352fa2762246693541442c518cd20a2963cccc9632fa4d4668a330c5d8b18a310e4f43e8cd2a4449021461ea35cb29170fa334a920a22461135135414de8cd28445cc113b1162bc9e8a390b2b658ca593b204c284ecf314b21e4f4bd9652ae409331ce778a395b2c641c7393b2964cc4f43f8c31ae56c99a1e2661fc6ba1641419c458a58e720e414a717628c064be96509a5488920439c3e9650d628cc152452cb19131de39c42c839131ce9981fd572b643cd68839ce3ccb19334f4e513b07998929257da5276938518a91654ec710a335a394d88bb2760d2549651124089990510526c1c45d90b19e204891462c4878ea266414cd0f52b53556430c589772ca2cc998678d742c838e70b341551) (k 8 19 0x2b630c348f50f50f620c458730fa52c1f4c31e43cc5d8731865185496e2961ca2dc9ea4e26a9d9ce07f1e4a39572be12629c3589f0ea609ae1766785d85d8a32a4728e714b2766d8af41c9f85d8a919a4ccb195b1472e2594a8a6a2b24d49995728e28e52cc12b65c46ba161ae4cc799b6878ab8bbab64ec3d4af182564a396329630658cba87329636cb897d17529627a5c58d2a50b1d60d23ac5d5590d666c6187d21658ca59761ae1fcac8bb33d1713d1ae3349d8a5ab23ad05)))))))
(br 144
(br 130 (k 7 16 0x49c48c93a8652c3bc83a721574d43d89387b4ec9c89f93b1764e42ec7d1831762142047d6a43044f8bb24448cab8a78db246a18ca89f4ec9cb6a448498399391221dcaf09d8b72bc750692b4b113b1121a23a86510a27e84b1a7b8a785098650c7b9091ae52c49c5887316622ca58a34ec9fa16524224ae94b13e1868390b1ae1ae2142864ec6b8fa4255d3dc50c8590933e534bf9492be52c77976a88cf) (br 114 (k 6 11 0x2263cc2b29a94b14255c2b612258a6a55c60cab94f0fa9c93f3dc19432c4f9350fe3dc1342e96248a7a8b85983191726c27c508b122e3cc6da2627e14e938a330d0b0e716e5c509) (br 66 (k 7 16 0x4f88d0ad33c48ca69133dc5d90707d42c39c5d8cf0bb246898f70cf45c859121ce1f4488f717627c6188b93f444859d12da5658d0cf29658c8b9511ee424ac94d13b2b65345791715a42d3f0cd2b22b44690b4cd0111331a9c87b917216272c18c38751124885489c98345d7d07f21213d3dc4984f27e33d17202a688b8eb29a52c9f8cf44555) (br 50 (k 8 18 0x8b8bb0fe29c7b8759ad4fc3c84f98f2be306759134f445c229012b4448918871d6224d122237a27658d5d0eb2c62b4811761d649c3790b22e80868912c088d1571574fc1ec53a762bc27c898691ce36c1ecaf1e617639d712eade830b0215e4685d8670e61b43c87f12629c579125447d0cf1ee2c66b95d15f49c7588baae19633c3dcb893e1a4c48a31d69d9110db08e21c658f72bc2ec4386d0c61bc8589f22444c888e727629c578d720ea89221ee604838db1ce3cc538cf21614660c9f93b0eb14e398bb40454ab21ce0fa15e48943212ae8ab9762ee2bc50ce7143202348489570d249d095f42ec64d01122ac91115d272144448738f71a2488898d711a2b4a30ac88d2bcbb4d475) (br 58 (k 8 18 0x58cb98d717344c618f3266186186ac8e70fa809070a72e635c99880b522243e8b193329e54483922ae88b87d12236c739334e41e61b4468b10fa4487bab25444f49988b0fa564839511ee24c5642b89316e30caf55c3bd7313d19e3bd112ec4ec7b9131ae49c4ec8590112629d5928c39c588cf0cf1ae2b48b0cf1629d8b30d744c939073343cc8b8f721624e4cc848f72ee32a3dcb198345c8389385d97714e57d1720e42449c9fa021b653cf72a2c795e1011ee58c66861977226b8a462724f51711326624d0b55c1f44890710709145cc114633463cbb9274244250b39c28c424a890b2eca593f445550db1332ccae8808b316e29c858e7142938938279271428496d2b2519111172766e4a487d22220e45c912da4245248b87d20e4445f488a125b4731771ee1861869aa46266798598912123bce749caf15f2a244cb98a890b50c58c899712da4253d0ef19e3cd33123266889492ed75) (br 34 (k 8 18 0xdb0a21ee5c4ad8b619c16cb72a224e4047395127226c398a713e45824ca89112ec5387a2a2248458da27632c738811831960b617caf2265887b14e548578e71761ec408a710b1ee0e4619992ae0e727630d272721b645c7b952578548af2ec5396217627c7b89314e4fc890670f23dc5786598115e80853861224618da20244c938eb16e2023dc6d9111270fed495e2245895a3483689b14e2b45785d8af18644c2bc5d8492ae0af1e47d234569620588890f2345272bc58cab8919ee49c5397680ab20da0b4539461762bc538ad22219e2048996214e33c468738cf27655c81544cd) (k 8 18 0x1071132229993f12729e3ac1485b8bb2044ed1333e41cf71271ee44c5d8c342c41c10c5787d176ad99a33c2a4318cf21628c5d84919a4686695a22636c67c3393f15e5cc6d9521e41cc8986b2162265d8eb2345885b8eb3023445795a05495a3bc5d88b1a429c838bb19e368838b12224699a15227c2a48ba163ac3bc8397610227655c4d1427b8cf0db1763bc6783d8da669229e8858db2ae35c5d8af0f716639c4f8791b655c5d81c8792bcb118624c538339130c31b61dcaf0af14e24c6797628c8d06b10224c5788d1b455cc089393f2bc22cab8af564ad40410255c5088d2ecc38d70a12461ec5884d1ce2343e90733551)))))))
(br 147
(br 132 (k 6 12 0x7b87527a57c918af1a713e2042295d30c4e4d713929a688e70c30fe2b28288729a4e4a08e73945942ec9fab24e4a689d9ce2a4ef) (br 130 (k 7 14 0x5da164eca38af2b21ca32c3f8851162cc2c4af16e3ac2b44090b17615e2b444a6a4fd594f42cc728448e53042493b0e220435c3a8bb15e3dc448cd4d4d913b15b28e9a8618d913d26a51c3e8dac086c9473347289a8715644fcac89f0fa2cc72aca9c8d1) (br 156 (k 7 16 0x1ca5949f82b8c31ae2dd4727a13e1e677a4630e35a5ecd287f2da364beab26743e95d0b12f61ee5043e97327e0fa245472b2898a72929a8918b1a761ce9e8c35551715f29e30c524778d151c9d8b122e878c789f18657d07) (br 154 (br 131 (k 4 10 0x13b13e2a43195514f1d257d231d635cdb90f) (br 135 (k 6 10 0x2449e88126657c9d8588e530261c9d94f45c8584cca39b24f44f4ce93b1ae858b18bb2168ba9214e3643f88b15235c5d85d8d742d01) (br 137 (k 7 14 0x5886727e3dc53c9f9ea2bc3dc778c327e2bc57c799751862bc536cc1d47793f0a316627c5b8a92ca7b8af6746b9330b31ea3bc2bc5089137a8b8ad8f32e6554858ad88d3561cc518f71964cc85b26ac9b21ee3ac518750569164fcad8b31525783b9591122044d8a315a30c858b3365010911ee28c508ef0ef33a5cc6195b2bce9) (k 8 18 0x778808f30763d4af1ca4fc524ad8408bdabe102c993b364364568891a229c2dcbb405590a92024fc4486587d11229c3889108d202112234a727627c569b23ac728a95647914114e4ec4f87388113e364488ef1492ed6310127656c5493f48c56ca78739525984f8e71161cc598f52b4f708d2764f4568af9b31b253ca38d997928e60cf75040d43e93f112604468218f70e62689b15211a5da02588458911ce3ac6585796648c1ee224588a13953d0790ee2cc61a0251ce91ae1620751943e8e50b12aa394cb1e61fcb318f112194a485b1421a4a70b129e27c7997633a4cc3f9360ee2ec9d8a10d23645198616e2445987d2660d22443e8631b24ccb11e628c39c2ec488d21962ec7f16ea49ea13e4ec569ae858cd)))) (k 8 22 0xd21b46b8a11020f5152ba8811ca5d818640982114689750c1122728608d12bc564b487f0d22e88d15a5882990e2ee3bc2dcd78ef4eca39ee1ca29a2c4799a9102ac93b3641422c4448f7394ba9d21822bcaf8d917609a26caf8af5049f8c69af2ae51c77aea564a6a9208a2143a8bb146174728de97531251d6509b1ae305590851e631eb29952aa136548d71ea1162ec5688d0489ca5a45d1ee09a1022e8d757d1750460caa93b32a1622dc284ba9822cd173a50b15b306534a18f51662ecca97516534a5647297517517626ce942c45c7a94332a574b29c92ea79a1e2ee30c799652aa2142a4ba86c90b15235cd6abe246204449651623cc6c9dea0a260b73946193f246838ac8cd054987525652ea27e1f4bd95919a2ba28c6c8cd1a23a8518cd2aa2c454aea2923456550501)))))
(br 139 (br 145 (k 6 15 0x5743a97515b32e4fcbc83495927e2b62a53b22630d014d4a38e920a1052265da222e650cbd98716d4fc749594f463c5b5131ce2da4ed471861ee9ea722fe55cbd8e915526a8994d27e1ee2ec9da7a53ceb) (br 156 (k 6 11 0x752b22b45654114327c58c3b87d16e24c739411633ad9706909f0d27b97327e4ec2ecc31aea38c39432f65ccb1835c2514241458889835162488eb60579) (k 8 16 0xa92c62cc2b46c98356c292858c38af2e69e8c5a8e7a8c095915226c308f54ec3943948293d42ce095b0732865cc6593b30653cda95b2bca3986152112ad9733020e657c5da7a758a190135e64ca797306c9051d2a78ef58c394444c89ea2229e9052ec5dc419631a93a4a18e70693023654f28215e58cbb9ea7b8504c08f52f27b8488bb1ea9e9d6ae8e693b1951eec182921658ca78ac94302b1962dc5688d15226c6ca762f265c6c90b1766186194335d010732ae2ae9e8a19571626c94714f2ee5a46c98728e5d4619768885498b2162ecbb93b0db51d4943c65c568f32f24f4618e52163d47b8ca8d72763a49e8f513d2820eaca9a91ea6c8e51ee3ad5d09115e2cc588cf0f721623456b922b65cc6b89b15e55c5e4eb5044ec6b8931e644cca85389b2ae1e621caf1f5012a53f))) (k 8 20 0x2e24048490f2ee4f4a38cf0931ae22c308b119e19e35ccd1662024fcaf1ca9a8549411824f45b89e9770a90a65dd3516e678db0db2ae6b8bb42c4fc5d8808752f65c49a8cb19e6044f8a316e6ba222262266795f1ce19a1acbc95f2821ee4ec9994f27d070a1a9e266b897b26a122574829550f532a2149da82544a693d26a42cf72be0cd1662c4568f53dccf10b29e0c2304c297b16233cf741cdb0f527228c564a395130c848db2164142dc6d90b27a4048297f09115a575093dc42c5891121256c424a933c759a20fe50c9a94127a212859010a70ea44c3dcad0911621267b88d10e29cb308529e554ca9752724f49a9132a4cf1863ac57a7e16633c759410cd1222844f845a7e2c49a9631d62bd390f70f72bc758e91a2828588eb444999de91949))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2 (Nat.shiftLeft 1 78)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 169)).2 (Nat.shiftLeft 1 78)).2 (Nat.shiftLeft 1 71)) :=
(br 146
(br 132 (k 8 16 0xdb24e2ec679071ca14e33c5d92727c1cc2793f1ca56c518729b233c4fc4f8ef20e28c4983999e146598c31826d8eb4ec484a88b38e71272ae2ec739ca4853d28e28e55cbe8d74ac43c728b32ba4844f94b16509f52caa9514cc594999274ad8312b2bab889e8e50ea594958611b227a394e74ec22c4f8a72422b4488e71b22ec9d99e858658db09f16e42c908db35c544ef19e82836d3f19a5bc06135a1b6c69134fcae9522446c99e3ac5b9072562ed23) (br 160 (k 8 19 0x16328e3947a86b8c106d97d2e6b197f51c304c69472d2314aa86c8e71962dc609952d26653d0ceb7a4e1623bc4f93d2ee2c62c61754949cbb0a598a758458cb0f551c3d56f0f331a52c338732aac899f0d731a56c728f51826d8eb4fc4fc304538b11462763ad3f39c28c9e8c536c938cf2468386c8bb3423ac3aca5a7a56c58cf324616227cb2a7e36c67a260a764c8396928e1ea5646697155ca587a8cd0cd29628c599ce35d6f1270bb22e6088b0348fe738459aeaf8b193b1ae57c6091312b26a1fca31b614927a2ed171b63954b27c67a162ee56441c668ef48c93827c658e731a35d6f45c594919632b63ac668ef2ec898db11312635c44cc68b126a4ecb7965246548ab8e7226668bb33d03) (br 144 (k 7 16 0x49c798b12b61626ac6d9712b6314c49352c65bc3cc67a269d8a8a0a35a5dc9a97d08b1361e4609b11861f4a70c120a4d46689e95155cd70cd26a5c43046b8cd4ece714b26652435d772e224eb1a0e29641c738bb22667a1620a11a6797d26a11655c679350fe859951762764d432ce51d62ec608ca93b5c42269f9571763049d8eb1a53d45c61449c89827c73a4e45d0b0cd33d3b2aa33655caf9554d40ea9d92732a2ec8295531559) (br 108 (k 8 23 0x29661c9d9a52c62c6de8a592739c8584ad0b6b449c6b9171d442c93967146be83a8a34d442c518a9186304f508735a51c7d0b31ce668598cd176828998e720e1e6186c2913394bd8ef2461491ae624459951829e8aba76615171272662fa58da32928189e89db0a394d48b193b246c4a6a13627cb195b18716655cca8a911630456d472c64153d14640c9180f65accb97d40c51ac622c57c678ef1162a55730a9d865d0b2b69a8879071de2464ed030e73953369411232d1714620a9e90324622e5543353d2ca56d350f30f343c3a8ef22627c67a66cc8af8ef206206aa9072264148b8b98998cf1deb19651a1127152394518e7266ca9655bd3b6c414649d472d65ecb79032b619e3bc81a662925bc8196508b4ccd69876c54b56429c48c35c669034d482ac61de35c51a2614742cab9131ae40c9f9073d551) (k 8 16 0xac8c10ce15222d5f13e1f42ec4d87d1525b836cf512b4ece70db27a24ea39572be0fe49c53875304d714b1766785d8a31a53125c4a92964d4a88e727e1463d4a394b14e334679b6838ef06da4e32c2ecc31ea1e652c998b895236c678a595f24e6b8b89634ad0b1692e25946b9872a29aa1e18236d030d71ea2964fc9db4a5741f47a89e90b5c4beb1a2166344f93d24e5f4c50b73ac20c7990b20627a56c672c626a758c69865d8a39772162dcb888d31a36c448bb305171172ae52c958c527e4ec858cf14e35c28c5999a28505)))))
(br 144
(br 130 (k 7 15 0xbb94b2464fc818a720e32c304598a30a31ae244538695dc212a882a8a70fe22c5b8a12924493e0890d213e3e8ad3ac489627b8798b719633449c284cd35d0b10922e41c27d271232ae1d67b89f216545352964aca49761422445d8a713e26c858d73142b4818931ae604659491ee424cf) (br 98 (k 7 13 0x17656cc19011552b249c728eb2b630d3f1811223bc5b875841302534d71ee2ec214a4a4e9e87b94d27e4f449c7b89fa2e40c779d630d230c310a2a467893a7a16e29c4f9ee2ba49c7b8499d61e42a8852b2535010b795b58c3bc6b9d681a761365c4ae93d2762444ec658b71867288b9272ed0b) (br 114 (k 7 15 0x4126a18222c588db0fe3bc498eb2453d0bb19613e759ee16e2c4998db18229c488cb0911969d89f8ab93b1822ec588b749c519868584f49fa2e5447b89aa4e8386593f13656c32c9fa164ec798c31172ae27c9a8c31222146093b3bc6da262be4f49393f15b2e236c49a7653509) (br 66 (k 6 13 0x518e716e20e33cc48f735a858bb246176a687393b296524958ad0f729652485aba564a6a0245c15466822ab230c7390b6344fc7b85519a1768087515a1762cc938a92d652cac9175f49e83489b20645cbb8c353555) (br 170 (k 8 16 0x998bb1de27a49c5d8c355c2a46b93f2663dc518912a2738898ca85f2a46795115a818898412ae39c4d85388d404ac8b1058a264f4a88c32ec35c738c328c4519a14e224224dda4627c418619261dc5b8618618ba738938933cc6b9030618b70c324cb10931ae404619461263bcb99272cc8199a14e2c47b85125650c8b8f32a2608aa1ee2fa224c10f71de4fc42461aae4981387f09130c609711ae1712c45b89f8d718258d073344cc4890b2fa849ce2465c4b795929a45c6190140c75) (br 102 (k 6 16 0x9b1de1fc4986727e1dc518d71862ba568bb1031ce1355110b27e41c6796212633c2b8c32061862ec279222245884d8a320e15a20e21a7e268ea2c655c3488d2a230c1ec858a896e5888596616e4fc4990333c55) (k 8 16 0x35c838f72262664fca693b49c41c6b92724439c7b89f9872be63c798e72e693ab22162b439c7b9624f5810999ce29c6ba062763bc488a31ee1462c4818c316641c489ce13e4f4ad88d136245173ac0d42287527a27a33c8592310c3ac3289109139c508752ae7b87b88716232c508598b12e63bc5090344c8b1330faa89761d64ec859072261ae62473b2a22e61c3398f10e28667b0233e2e655d3f2be33c42c598bb0d70f66786a4881f85327e1ae4d8bb0f23dc7589d9ab14e3cc2193f0f21b45688a14e35c4f93f15a1a9950bb2ae35c598a713e14e9f83589b1ae39c5389fb1213627ca78bb6a4451032ee58ca78bb22614e27c27d8b6247b8ca3ea0216629c3e8e711a33c9f85185b83e9d60fc2790760c6795714e26c452c4a9)))))))
(br 132 (k 8 20 0x10a1d4a39010c10eab28f50d910e778b295f186858e510b2763945387bb1a3d44ec998f5184db0d91462b47a8c119a36c5b92744c3dc898cd0871ee678438a729a3dc898cf27c39c67885266554a906713e1ac3f87b99e234618c10a326649c7b8b30c230c851011463dc488cd186aa8489ea6da460f75bcc993b0f74cc9f8af9833264fd551ca2de35cc993b296554808e536c439950eb2aa58cae8751762ca83a469587288713e57cae85d89f51c7b93b1472763045985194e394db20226620cac8c30c34fc3dcd12e61524cc419652ae3d44288b14239c5d9ca2f6394ac95d202c193b42c2ec5b8d91ae29c7286ca7e17677a0a0db0b3176b78b7414808b28a189318628c5dabe4fd0b1573063949d99543d2b19e2663947793b44d3d) (br 160 (br 128 (k 7 16 0x4fc58c2cc9fa4e3ac619ce15a2a4cf0a713e4fc618d719a24e39c61a4627630c66a56858f70f727e27e6b9031b633d130d91522b45fc4f93f26c4fc6796315a26c438f71263645ba262ce4f4ae9271b26b86c9862fa332da85d99926c618d73142c639c538f710a248610c531a66455ccab7a214a955517) (br 158 (k 8 15 0x57c539693060ce33c609352664ad231591ca344a48ac93b27c5a4b195d4ac7a9352461ee5c4c599e858ef195306524b98eb1ea2862ec3487f3dc22c4d8af8ba0f72ba3a943276aa8ef2b26086d8c31de2ec1cc859432ba3f84188b136564618752ba534c139452c244e50bb2deaaa561ee59c3dcad8f519eab8678bb2ae49c72aba1eeb4a6a1de3043bd7b0f71863ac6298f574678bb48d170d913e36c7a96516928e3cc779632169a93b19e2e23bc9aa661b645c9a98d48d13) (k 8 17 0x55ca787b8a91ce668c30bd8631ae3cd4f31e4fc4fa4e29e27d2b0a92d255c4ac739ca4fd0713f14e4cc4f8ef16527e4cccf20e394a3a061de1b2594858d71e657d270cf33e65cbf8cd17651c938b713e35d33206898248611062b44d8b31ca33c1b4249590a11365b8b191324e26c451ca5d8658b71ee39cad89f95b1b4468a38f719e2dd131361d63dc7386a394a908d2442442dc284f71165885d8c3122284e527e3a8588284ab9ee1d67256909b184bb2243dc548574419032cc5488227e55c3dc9fb3aac8619132b21a4b136517))) (br 154 (br 164 (k 7 18 0x404b28bea9e4ec3644493e1465344395f30e51c668bb2025946ba1e41c27c738f71ae2fe39ca8a0e33487a5633c8190516315242cb394707aab651cf720a1ee3645d8adab23a5011d62ce1eec08ad8bb30e3ac7b87a8b98fe49cadb4aab8d28d2b021d5694f517) (br 128 (k 7 13 0x33c739171b243c3647509b0d7196898548f710e26c899b215430c469132ec758898551d222656b2a3488792321640c228651362064ec99a2621e2aa4d8c31511271d25459521e4cd132ec758fa1ce1ee2dc2dc898f70ca3c94643c8b85b83d08a26c594b121e0fa29c492ec1466193b22635c448b336559) (k 8 18 0x1761ce4d8c319a2ae30d0709d8938fe30c8389f42d2b1de33c818509571ee4fc738cf27630c838eb1de266266a795f13e4fc778eb40d23067a665a45d8778f749c81a2620627c4f4cb1ee22c448a10b713e1fc468550fa0fa4f4448b713e7b8ad3ad1707713e4146b8c189f4cc878a7206654af84fcab927594604bd8ef2be5dcc1aaa1ce33cbdab658c3d4658bb18639c9389f42c2ec44a0a918778939ee28c878d744c27ca78f72b62cc538a79b1183654ce98157c27c7987131660d6311312242c9e9bd13d72461c56d5f49c5acaf99d2e229d034fc0fe2cc589871524ec7aa7aaba2e6c8d106714239cb18a31ee4ec2ec33d3314640d1318635c878778c31ae43d2b1ea0cf28e4fc77a26394878499074ac758f534551))) (k 8 19 0xcb18a2dc428f70a11962dce50a70f71626582d0651a4c121e2761826d93f41c5b4828b71821a42dc518bb08a3055942c738cd1051ca44c5189b19a43c838598a71862ec8291321e41d953646883a88d0b7146798d115236c7384285d0ea859070d113e36c7b907534629590aca165ccc194d30e39d6552433439c9f9135950110b14239c27c5b8e716628c7ba7624e21c5b8ef1ce1ca53462a2e6182cc4fa2e594eb16520e43ccd13b29a36c7390b14d19a4ed651e62162ed05524535510c319a36c7b8e74052b0c51762c4555171ce6b48390b105083704588a91de41cd92022ca6886192722e4146288b9b234439c8b8eb4053f2ba1de41c9d8f71d618ab68cd5447aa461e6524ca8f52ca1ca43c9d8b329221e2a5652ba3450b20241c3d483a4624e35ca6a561ea654b294d44d33))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 169 (br 78 closedC1_1 closedC1_2) (br 78 (br 183 closedC1_3 (br 190 closedC1_4 closedC1_5)) (br 71 closedC1_6 closedC1_7)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have h99 : c 99 = false := hFq (99, false) (by simp)
  have h92 : c 92 = false := hFq (92, false) (by simp)
  have h134 : c 134 = false := hFq (134, false) (by simp)
  have h141 : c 141 = false := hFq (141, false) (by simp)
  have h148 : c 148 = false := hFq (148, false) (by simp)
  have h155 : c 155 = false := hFq (155, false) (by simp)
  have h162 : c 162 = false := hFq (162, false) (by simp)
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92) h134) h141) h148) h155) h162)
  exact closedC1 c hn f1 f2

import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 103), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 122), rootC1.2) :=
(br 148
(br 93
(br 154 (k 5 8 0x17120e4f48f953163222a889b8f728661cb89b74b457d33) (br 89 (k 5 9 0x8f94f10e3dca5899a2a3262b42e96722a52d172222b652c8f93d26617521) (br 152 (k 0 0 0x0) (br 139 (k 8 15 0xcb03a1365b96d14126e11e30ca992526eb4a2a0f713a2dc278c36154b09d15a1747b84d96b1122744b8cb59c2bcb74842344487116e112908a091e1642348a99f04933e11a1bc34a8e2c9212744b91629a2465dca38c34b47b8a19592de4f47b8c496b2e24dcb18b1a8e6441cc208e0ade3dcc8963186caa5a5356d16335259c3188d096aa64843196e50c11e9686908f5345b88d48d4102cb820e21cca98b516eb699119133a54c7b94b31e5ac4531a28e234d49912da48ca994b29e2bd592828a92a10723c318cb0ac9475b4b589b8f728e8a8ba27458ca39434449f) (k 8 16 0x7f26e4f42dca8bb22464cda909d15e1743f8e20ba0ba30cafaa22dc2dcc4a7a2789b83b18664ca894315108ab693d32a4cc96a820fe4cc1e8612a22744cca886323e1185656d1124f47391f13d1116b15131e5aca795316e6a537246504a593345453c9e91123e2dc1245787323e0fe1e83f62454cb194b23e3583f8f723c5b49b86b1ce4542dc739231232c66257b2a652c9992a3dc9b1412664f48a91a0de4e89e96d22a26ea78e71ee47c9722c5c43f93d1124b41c4448972541a44486212e4444596a2749f)))))
(br 86 (k 8 17 0x15b24627e4848a92509a56c4da6e4d4454a996f41c22245c45d6f1cc42d4b0b68b25c4a88952428a89a92120e56d331fc20c929232ca26a4b42792545c4b49a97127e5bd0b08109e2c21e50b046a584f8b322e5849889d99506ab88b69711664c4658b216e90895454f723e1431e61e4db0ee2e645c8a943254418bea424d45043c92126a20c45d4311728621c798832543ba9626a26a51cc593e36d330951b62da26c1183b08614c4fae61dc1ed333dc9714e29627c4b8a192d2c627c8f9334d42551528e0732965989714e27d1720e6c889) (br 121 (k 7 15 0x264b797712e26e21c6c88b12e858a88815b4204418af0af13a494c893139c4c44e88124a5446c87f1dc2d44e8b912a4ba2a12548cb58975044cc7391f00a4fc9e8d787b29626e4fd3d2da4e8a193323e2de4f53f2bc5451525e9094709713612e4cd4b29e1fcbd8af27e2765c43f92327e2bd1525e6d85b8d92421fc9791f3025bcb3) (br 79 (br 75 (k 5 11 0x45c4588710b29e4b4a892115eb89471b61b61ed7311528e494544c5a4259c9a87b1b642d33) (k 8 18 0x10b22a2e21dcb189ba2a51c8b9b21b65a8438a713223c0943c85908a32c3882b2ce264d90aa1024849d08308f0c629cb508f1064e9e21b620c4084188f2d4538e64588a9350e64bc4a88392112a3f84189508b14e6d9071592fe4b4a8a425a85390b0e64d4d94cc41c8b8811062e245c4ab022fa45d6f28e32a0f650c41899102be8408710b2b2a2a0a625415c4a8d212a1fc7d10e22e1a442c1e82b36c2a8375bcb51372de45c839b27b88a8b507b09e1cc978b51e41cc13c398524a8789410f64483d8290e620c9d0592b24844a84a96b2ceb18659255c4584ac8cfac654467c9896313d114fc3c44a892ad60955ac8392d282918c4a2235e1ecb19432e64543c49f9155ac4848a8cb13216a0c5650f122a286078ba91ae28b859c909ee2666fc91ac65c4624239630f61dc97a226d8b88f12c64446d8398f720e4cc7b4d4af)) (k 7 17 0x4d87894e39c2cc4589b1ce3f8a19692e21b6a08772d61ec42c8f91729d4b20e27e53c9a8b31ce998b707b16632c2cd3120e27e42c9189b20e6c8b709911e13c4e96a7b812496835915062624278894849a85a8f126a6589d16e4a8a191f27e4d43e87706b09e32c7322a2a66246c93629c8b2622e4af11707716ea58a590726a3f8a58231362dc132274b536c9a9ee1b64fc9725e4cd47)))))
(br 120
(br 135 (k 8 17 0x4c9911120fa5649e9370d91744c8538910ba9f93e2ea5cc5793b2e21326c4832de30c449432ce8195b053ae64dc4dc598ba12a4c8b713f3369e84a83cb0a2e466c159852b25ac4589f4fd112068f832ea59672d60eeab93f25e166564c88810f258467489594a38c187b163254cc8810955642644d889594364c096351d430bb1222641c87b09b0e6b18b74dd352b68b88f8a991f4f45c9712a28a82e9611692ba2e4b08b75c450c4fc7f13a61cb89610c351d3510217251c4085c85d2e2a88b74bd25) (br 93 (br 91 (k 7 12 0x13a23425c9691213a23c468891dc0aa5d4c0912444ae96922a4a8a78af19a26c22c4b89b224968a9a6e15e3344d89d26e47d1127a17d2f20f54111a4b45e44d88f11a29e4dc9ea224489d48d2112309b0c63342a92345c3348fa420af58cb99535a44849e91f11e1dc4bab227535) (k 8 19 0x8a8b948c8f8ac8b91122743649508a9692503f9221cc2447711a2742442b91110e5646c9660fa2749f18720e4b48f88f9b2444c892a9a84b92d11a2b24b4690cd11a5c88391725a44a4210e1a41d43493e28e448b913a0661a48f921147282918a798b0dc9294345c61a0628e534aa87d0ea56426c3108a28e53c9b92a2245a441c47a962b2254a1903166ab84f8d495715e4b4d912d584449229a8a592d4944dc4494324a1226248fa6a9091513527a4b4b18732e651c124be88f13e3a88d0fa22a4f4908d227a454928ab9434d4d9096a6a484468692e444a4630624447c9f16625c8a8ab84a8b5935186a595326e9691545d0b08b2464f48f82554328e535171664cc1bc9091f3124cc5ca6a5451117421c6c9592e215c4b444b0e4cc9a95709525aa38929572660ea564b8a5a08a4dca793325a27c9e88d1229093541c8a8624891224d4599474444d496a16274cb)) (br 79 (k 8 17 0x9b26e29c0f4448790c61721647305d14e0f4139231724191e0fa1544849d11f15154caa9634dca388714c244348790ba36c8888332c4d4929370b514c9794713724a4d4978a392f48cb993228e4945fcaa92d42c5553732c7f12e2b24848885a94e26ea38bc8d92b2838b193707759c4d44c9592a6365071cc5646d93526e2f2bf91128e3f8a392125e1ec9a8db2164ba660952e24959325e27e8886c93d26e1e51512d1164448f9152644d4bb9370e63d83c8bc93d0f2889351066584b51723e8395e11e2b26644a88124a5049693517148499a0e11e1cc4393316a538ac8a794d2b296a8e2b23225653524224283858d4f28e26a51ca7a5a4851f13528292a2e0ba13a5a8a715e2ea4b44e892aa248425d472663da5e08e624ac8a726a49429d2136d03) (br 163 (k 7 17 0xb720ca984191f25a5b4aa9730c650453a7e53c8b0969862443189511653cb994325c4fcd28530fe50c619570cd27e22ca792e27e6942987f12e30c8f943444979074d49989f8530fe25ca1923123454999b60f214e5bc619b22ba1d5590791122e4a69594b458ca59851861b6b088f0d950c5754f1712765652d45ca885d4574bd9752ae97a7a1b222c5c97d2a29a96947d03) (br 170 (k 8 18 0x1322446184789d1223f89712d159286454889912e654c2ea7e2d22748892d22aa584e89720c2e458c6f1794449122c50c5394b136224ab89120458c5788909720c3c89109d12e16a2748312223e4dc4ba22458a18291361a481484998584ada860c6274b0ac64b42c6ad98929a20450d2f44445c29c47ac69095315927a42c9da2a4cc18cbc9432222c65c4a088b4845793322a4884e84ba5a25e2051127a22e9091520cdb0cb116264998a70ba33432c10e55cb91b23f933244b3) (k 8 22 0x54c3d8771162cc409230a5ab648c4fc14a3e9a82e92f20e9e89ea2a0ba27422c831666641ac5988b3521162742cc4d0fa0a5891b29a91526421626cb388704c87b5ac4b52340cb315e25a23cae92106f1ec8b2e450cbf94f12141c1ccbc8b90fa2cc4d84f0750fa538771969f85a87313a11608c208691bc3b84f0270e62cc3347755c27465a0e0461eca740c2544590b30e41d3312127a4d4a193f13a2864d4ad93d07706b07c399121966c92a13a818a72bc2cc5393720e1964444c87b0774dc3644a9412f236c8894d3661dc3489a8ba26436c9a87752cada2e1b245c5c94e41c8b1350f62e2908a70ee22a45ca19b620e45c32cd9254af0d92ae2648f88f14e17411aa096d2c25349da0e1b22642654110216629c8fa6a5351713525a15e29c9936d0324563))))))
(br 92
(br 108 (k 7 17 0x23e2ae52da50d12063898110214e25c58ca39ad26a5c46887f2045da5a1020c459a4a22e2ec818831031669299a3cc8a88b82a9251ee4fc710d25c48a95a0af116418819764bc569152342b44dd0b2c66142ca4089d1229289990715a1665bc6889d2962b52f4b551) (k 8 19 0x2aa4bc4689f1162866549691722639c1848192d48c5b93a15a20c2b48b92340c4b88b33445c9189d10622caf08d20639ca5976102798568798e725e25c8b9033344bc739231e622c4188d2bc3cc8b89186319a124798b317440c598e7266468ad2ed5908108b5c45c4c584919a6a49297d2ba564664d495926629d23286819632aa44c6a466848916176598810af08b2ec81a3e8ba6a04a2bc5d9590bb23e23c4e9711029684b8aa96327c3085d11a23e48cbb0bb1862344bab2908f322a6885989b9332c62ec47d1729a1769a93f09f29a264d12bc4089b820d4325cae9630fe45c244ad9630aa45ca38830f24582e90f2664bc3f88714e5644d966264cd07917d31a1862ec459330feca8690f224444c8f8972964dc9784bc59986caaaa908be82a88b1221e4618b3485511372c22962ec4faca13266438a86545352740d4188390aa1a42c83f88f10621c5b91721e408bb2b511))
(br 64
(br 68 (k 5 11 0x12111e03d484254d111743c478832d4a988b897334568568f30b534443c8b88344589) (br 108 (k 8 19 0x494968f712e34445492840cab8974d49f91514b2da9683f87912e2cc479151d43e88d45c1e43991511527e2e87d1362341f49291509253a462661fc4b8d124a79ac20e624a4b42a8d11743e88787109e1cc6847f20e4d89187522a4b49554c4bc8b854c39a6641d2d10f22e22cb08aa88257d350971363cd254dc25c2b91327a684838c88594943444188d4d49b83dc7f0b63444f88b12e8592f05b0c222cc09471331669e8d12ba4d49691312d2464944fa1627e4b4a596f1ee164a984e8c314ea389f26e8b99622a4944b44d4c590713e51c4193b5c4a9a2e4bc7b13325a44c4fc859a279a8226a44c3c91f13a1643a94712250c3e92d09b13a2452509d11e4fcb294d28216692ade5f444c83a6e26e4bc26a25c8320e9693309d12e244a09634950b04b8b34b4929613cd51) (k 8 21 0x1244187913113e2e88d1653620f4a695526206a1c41e93148417c5b82e8730aa25c658aa87b9330e24fcab8a722c1c85b0e641a420ba27c658150b61fc168550821f431131206154e0892b089d88708e1cc1c9990710d41887d1a22555309f08b1ee23c4cc8192aa987989722e9b8ae81924223c25c834c48787b89726232c418b711647c47819344590730f61a43b88f0db322266454b7a4240c17c2a87321e9894e3c96a2b436c4546191f3cc44422c2c9554849a90622e4842cd331ee5688d12321e2622cc8788b2ba5b441a224d48b93640ccd)))
(br 78
(br 108 (k 7 17 0x2ce52c9f92d14b2fa5995320628e6841c9531a20b4b0844ccf9572f627c9f8c340c4ba6a4bc9ba2e0690fa3cc568e64fc4d49993f2ae81a4605545ca193714b15a27d7f28e92843ca591f2069a92508325e52c998a59412e25bc37a5a30a92a163cd5107b25a1bc1bc3e92d47c9184392f27a42c96a82494604819234d531) (br 76 (k 8 14 0x9989f22a0ea4cc9b88a9712c69eb320de1d4cc8925a44d52d13f2167984f92312528e3cc9797d2466d8bb95712325a3093b40c6042887d0db0fa47c878f35a4d117d20648c40c9792d6645549190328e3cc9792d3454114b21e40c48d434d5310ad12e22a27e9884b9374f4db13d45c598799631864bcba8b793312e4bce49815e4b488f9795545cc918c325e1861cc91af21e69ba7a0fa2aa4545bc9794b22a50d7d4fd313442ca51d4322612ecc8b190f2aa5a57d4d511) (k 8 17 0xad22e1d4738f30752aa3cc9e8be8f36a57110b2864dca38f324a4848f93f21e988aa88b89f1e66a4cd97917d12e1fcbc93f5bc22c9d89f27eb089faaa9091f10f2ea2eca59152aa98a22594344aa8348830fe909ad12123e4c49f8ea15e4448789726252cc3a6a0db15e674daa224ecb793d59425cb189e95126650caf90740c6894726243ca994b11324645c5dcaf9232662b52108792e9a84b857aae26c4884fc9993136c6885ab7a2226648d655e479)))
(br 71 (br 108 (k 7 14 0x14d26258ca590727e26a9b8971352665dc5d91f12e4dd130b326e8a83487f49441c2185b0fe24a4f496873166898f72de5049ba5e16612c689473cc2ec8989523e53c9b85d89534427c254969769e91524a2e64b49f9371329a82555928e27e9b92f24a18617c2a82a9222349b85912a2653550517) (br 93 (k 7 14 0x4cc459151ee19a62c9b91f1ee60c61a2e23e79899957147242b79374c45043a89711a688a888b8ad0ee25c2a87d13e344c3a6e8883a83d19a08b3624dd112061882582d0ba134968ad19a90867c4dc950fe25c2685d1ee909312062488b91323e494818f30f724a1bc668ad25a1d47997d48445c4185526288ad2348839510721ee44c62c4dc45a0e4d5171e69084f96f1a21549a91744489) (k 8 17 0x632824d44593f25e4dc3987726644c4a8a192525a4dc979212664d5311312664dc9a92f34440c40d7d1ee25c2487389f2064bc989170924a8859511a245c798fa35a1747b8a71032465753129a1dc489472ca0e64dca596f22e1fd111a23c86891225e4fc8588b87f29625d11264b50a892e40c458b19330622f225c7991640c505691a45a4898771165444d8e22344884d9572821dc4b8c492205525c2447b0fe568f3224484564799213320742287928239d154c455cb18a68992b2c28310972c25a55d13125e9a8b187f0bc9430c2568aa0c458c2c916245211470e212e51d6f45c564b3444cd))) (br 155 (br 43 (k 8 23 0x11c3595127a4c49a90f0f63cc658db0ee2b44d48b8490b72bc2bc7d0f636c7b87a3441f44a9312d46680c44a931242262249761760c48b90f0921b632c5d8f71c43e96a10e668d22624847994b2de2344b8ad131334790af21e1ec2b46d8f325c1242dcaf0f61f46d8f71a21e8cd16a26244414c8b25a3dc2ec799532aa5a85399a3483989715a334798b514e3cad209e55c3d8a72821dcae89f1222b4798aa90f0b725c5a8f33442444f90f26614352cb78d12664fc878912d456a22448568919534c4798799a24c89e9592622ca534a09312467992f1234fc44c918cb17622c8fa6a2964fc4fd4145cd9) (k 8 19 0x798ad0ad21c2983191711c43caf0de2d42d43d8ad27c22e444ad23e1dc9707534422c4a8311f42544b80c89f21e1244c4ae8970970fe0c8491c4b505914e668d22342b64c4878d10a65785790f0b2344b519a3c8838ad10e14c4843a8632ce4448b88e26a43c8b95e1bc5a81ec7d14d022174be87b2543a8ad27c4c46892e0ea32c3b88715a2544b8db0bb13e0b24c44f87f12e389552d44845399a3487393514e21cad8971e62b44d48b85914e668b51e5690771163dc5a8af0b51172344d9762447984cc9f90f2d4488c49351961548b8912ec244ad44445c888712462ba878f30f626c4b9a2448aa93536a25c504ad0951232a647c458954d53107d12a3dc4f94134499133226454a08991362da4c4ae96529a504b39e622a4f4838f348c27c318771a222c6591f17648cb1a6a17629658d2d24a21e9e94145cd9)) (k 8 18 0xb199925e3cc45d712ba9e84c845c238220a4954b455d2509f12a2062ecaaa464bd350488ad176564ae93b45c55d3524a3cd4110324a2269a83792510f2ae27c7ba6a50ca093320e858f35444ec7b94329644c9994122a45c1f43885d11a255231673cc4d8a19330ea4d41d4ab93f26640c8388322ea090f2a25787990f29a45c9e9152821bc9a9232ec454b53445742a8ad0ea17622e5a8b197113e1ec798ad5e48392a3342b4918da95d05d9171e6ac92a5a87519a3488d1221170e20f44d9761ec3a89195a3cc1d49116a4489787399d2ba4d88d26a2d47b8ad1223ca422d20b515e2e96b0de504599ce3647b86c92d13f26a5c5430f632c4d4669ce2d50b2064bd31))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1 (Nat.shiftLeft 1 137), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2) :=
(br 141
(br 123 (k 0 0 0x0) (br 130 (k 6 12 0x4fcc796b29e24a54c9aa8e4dc54c9f94726e4f49aaa225e51c7984a84d9762dc4b8af544d115a2e41f42bc569a219a5a45c8ad26a2ec5b8d12cc28e2de9e97f2e69794f40d111732863645494f2c226a32c929662b4e9) (br 121 (k 7 15 0x30e2dc4b8a927e51c43c9f8c50faa69650bb12e2de2e423caf88716652c4d8914fd370790ee2dc25d6f17290931444554a093121e4bc4c5530b5344444bc98929a505214b426c5d89512f2a64393728e344399b223e54cb590f15229e26c8796e4bcaf) (k 8 20 0x4dc4a89e9de54c9f90313516a6894713f10e40ca393713534462a824345e4b88a98a912a344a68af4f4868b28c528e5554127e8083e8ef12e2cc548b909b2443a8ad2020b31529a901282969d21011a65b95527e1661f4b98a91a22b480a3e282544a6a060bb21e55535365311213525b4778953125a41f4b31352966c84b88716e574368951123443341dc7b26c2741199634d471212ba5bc6189b0f634c308990ef21c26c3f93f2de48457a6e1022549716f29e0b630e9a8af0fe9bac61350da3150310ea392207712e5a9651215543bc4789b12d3126a423c7796a554912241dcb295526e3444d8ef3644bc779552e44dc5c9665d8a387727e3bcae8971211664b55510325a5756509719a58c9b83aa5a6a4a3a6a5684a85a93227e4bc6294740c334b315d16a68a0288925))))
(br 134
(br 108
(k 8 18 0x4e84115223c6689191703f0772bc2f88d11e335610d326c8308f15226cbb04e859176c182093134c4d88a2164fc15e2ec9fa5a5c4a7a5e48c99827e889512c24ec919632e22ed2d5949885789d1171ee664a88cc951206ac9311ec5d84d9a69a8ea0ea28e5d84b9b10fa4e4389812a25c49a8ac8990ba65cca95115126a38882a78698ca93526215e23c9711a5d83496d1321ec209063b8398989ee4fc578bb08126a699364a8a39332a25549c8578a91762644db0626a2ca4e89b2a269a4a30e51c5d89a94f1768593126e4e51515326e264a385783a89576c2cc4db322ec773062b2594969313450f)
(br 136
(br 92 (k 5 13 0xe44db062662dc4094313645c3e89d34c2722ed1708f13e6647d2a21a92d08311251c4d89f132628f3) (br 172 (k 7 15 0x972ba40c66481a5a58c9b8791372c64fd5116f55458c448f316356c4d8aea022fa4846183d04a6041889b5549530a13e104348818972542543986d12e448b193f26cc507d30a1e44783c9322e64a89882d0fa1e4438891322624849696340c7b10360cb512d12e26eaa88f1364e41f41e92113725e0043eb2a54424931254c28248892d4bb09b1765bc1e5390892a21e5651731364e48098a1065843c96a4c4d3) (k 8 17 0x2ba2dc6588f12a3341c87d1032624fcd39731a42c62747b1a629a1cb4a2de25c5d93f13f0972f296ae626d55151266151266c08fa51c1c8a899a9a98508327e16a4fc9513e2020ec1786b12a2dc4fae66141b44a8698d24d98a1063446588f05a3349a93109f0d232c3b8b711e334b517329e2e634cb50fa334c28a887d072534aaa6a9c8f213620c5a8b713e274398a88cd25a4b89c89d0752fa9887d2a2335030c313606d1bc3d8ea07729e399032545a95e1e625c6189c8692624e83a99b22e668c295512e3343918a2d53f26425c8b9371de18a1743d8d308a2d58904c9832ba368629a612e5a8d211e2643a8b51f489)))
(br 129 (k 6 14 0x13516d2bcbc9532ce504a68a096d1669f96f1674b43146997213927e4d57324a575310578712d4549a22765049085b1412765788303f0951ec43c4bc2e8e61ecaf25c6688f0cd51cdb) (br 101 (k 6 11 0xb31763f87b02d0fa0ecaf0af22e1ec598e615e4fc4dca39b64d48b89c869176bc8579471354c4349212a49d04dca913a4e47d22e2042729f90e4f83cca920227c5d91e1861cc5793f1ee0d23dc5da4210495) (br 178 (k 6 15 0x3997b2de50c8b96330e2dc50c5b9174dc50c5b8db21e45d3513521e978ac95d1ee604b7a761ee6543e8d31766049aa5a2a225ea093303aab22e53505ba464cd150a92823dd3b25a68925) (br 150 (k 6 14 0x4ec799371b653c555231764e4a88dd97316a2ec929612469883c8890fa688a189518a55468898a1e4cc9792322eb883e84110236cac9311311322a52527215262a821322a4bc86649cb021e4b08992825c4bca022e535) (br 157 (k 8 20 0x4c4928f718a2424c4aaa9a27e3dd4114f29a32e60cf72e251c9f92526645466a6a11730e454ad8ef2de4c4979a6544484a09354fc5c49aa1e3dc21e4fcb51ee234d109f16a11e398628b524a4d4970f24488787512a2d44b8878af12ab98a894d12a4d8f70f716a808878f72de12423497344996244849293922a3cc484aa93930a262624bf9934549aa7e0f64bc9ba1e29a4c48a92324a15e4c4c191543c5f43b99329a4c4c29550971e68a90f4fcb509727e4848a9252627b8ae96f27e45427cb38b71ee13e6d9394844549f88a9b64949c9354c44952f34d591150f24e45a9251ee15e53c9b90b1ee908d116713648c468b331e22e7b9335044fd352a445cac8f30d31e69295522a1e6494998f71a6909350698ef13e4da6212e454348f7344b9) (k 7 19 0x1932865ecbc93f19a58c5c8a08bd96f0de36c9fb122e4689354dc929152664849889f96326e5fc4fc8a96f50d2313f3cc4549f9350f63446686295d10118656c9f9534d42e8699331332a69a9b60b92ba4c487a5e5049f9e64b861cb39334bc799232dc574929352c648cad93f16e8b8f75cc4dc9894f09090122a58d3748c7b860ca7a025ccbd8d33425e49b8b92ba54cad96f2464951714f3cd81))))))))
(br 92
(br 104 (k 6 13 0xa38830c62cc578b70bb58c5cd0f0af2e64449689d1212a24b42a92e1b23087226658c878d915e11a16ca885913e58c5790f0d47b27e15e2b48f8692c23645d85da6a1b2858b712e8a905) (br 89 (k 6 12 0x20c8f1323a43d8d30d921c5b8859ee0ae1744188709a2220f69b8f7274798b71320f64442e8b70e24b426ac220843c988bb0d316d2d1d21a60fe439331ee6c8aca222dc9b) (br 129 (k 8 17 0x16329e4ccaf9471122424fd850fa13a4e52d17325a6a4ac87110e2faa38a195d10e2865cd474442b4d9262978118bb12234c3186987b13a23cd90722969084f98b13a52d111433162c2564a193e4fc40b262725a44892d0d362d3b0af335171352f247c4d54b2862c66c93f2ca13e35aac9212e247c1ecc191f4d53909f10245cb995911297a4a26a4949989f22e22e27c5753351c6143e8ad0a7af257539444266204ad19a5cd314144bc77905106224488991252fa5784f9170994b51109113e5c488a42628d49932d21f49996726257515) (k 8 15 0xf70d248c7982a86299a888bb0d31062b45da5a2b234c9685d92d2b51f1350cd1768f85689103a1fc5b8cd1352ca5da2224a7485d92d04120a494913651705d1d23cc3d90f02e87b2242bace26c1742989a9051ec97a6e1d20e64d96523e1ed1705b16b2460e48a95e244f712325e47c968a795e44411cb191526252c05e2b53524a455210af2c68b90f1ec48cf327448c9891f13a23c23c2987d4444e52d13723e454928f725a9083f8712461a48f8968af4844791145cbb27c26a2644d92e1360d2554a892e698b192f2424c4bb18a0b61c4358b19512eca388f13610e1c48b87913a2285522a6c8f704891728e5946288734c7ba760b22ec2d94709d0b62ec228810c630c2f13e20a34c6287b2245b88747cef))))
(br 155
(br 71 (k 7 14 0x2424149a91722208880ec3af62b2484b29052a25756f07b12a4b88898b12e1ad3f1ee1e62547b87b0f71e64b9320a91e61d43644e8a911ccb0b32421b24c4b29111524847f2f60fe1a44eade5dabe1524f4748aca82534829110972f24e456a4251d3316519a2a450c968889654cc9722a4ecdb) (br 78 (k 8 19 0x1a21668a8af26a4844149a8af1cc43ca90af50c4c8971a626c17c4390f0962445689b1ec4b4a987b19626c598a924616a909e622e2a4438af2dc3a42a47f0e61e43d88110e3dc3dcb19470fe25c398f3176688468d11b61e62ec4f8e6388a096520a1e62dc990f228e414988b74e44c44094717636ce91b23e8988550a21a20749d92e1e4438d91962dc5d95a0f2204548d926c531310b215e554d6a221a24454109fa62828a08d30771a2658f3364364878a08d12da9c9212a44149f9150af20a36465a9e2b4e92541d24c4a0939286698cb22a414548af1361bc9185d8970f6414aa8b51412d22443d92a2042ca504d3196748b18973651713b2ca4b49985a9ad13325440a2243cdb1952d25f43a9152760e25043c8e2ad223e1e5950cb2d511484690e92621d43d89b1221d24c48b9112ec9a85a8952824c44444aa2e4d4c29a61d24e4a693143d2f) (br 57 (br 151 (k 7 12 0x4a8d91665acbfa6a2ba21c8f88892e16b2ba9c95e25a4044b5172725d8b35ec1d45489520a2ec6c94d13929a5552d139574564af9552024c4ae8e915533257cac8e92622fe9d9a66dade2763a4988a88d32ba4c49c9663644f4989014d50f) (br 63 (k 7 18 0x54cb19331ee45c54c8b80d5b48a89719a2a4968d910521645c9a9532ec364b282a921444a0935096036859a622a11c6687712e15e6c83a8cd0c62aa2d49f84b2624851126a22e5fd0b34c0e243c6889b364254909351eeb59661f83484f9211124d44c84a93525c689334448284d8f72bc7b0b294d4fc9085a84ba7e1dc66a22364f310f11a22a1d22d49988d1122a8889351d22452d1525d93f0a92bccb) (br 206 (k 8 15 0x1361f42b2368554d45d8b50771768b92108a90526c668771e62d4a909f8cd22a5bc2647515227c9b0cd2b4799b632c264258e91b232caa8bb0d31761c44b8910f6208f31351765ac5ac6d90f1221f88b90b21e244cb13f3cc7707707e27c34c808a921e27c991e62443d9362723dc5d91119612e34c8b8b33644c95a4a8969112662bc3a8bb0711047989d88bad636c5648887e414798ee08e63c7b8f320a4fc1ec3c8911b22a4369321c49b03d9a61e49682b8810ee4d8f70450aa2543dc9721e4f887176364ad0a910e2bcc5196348178910d315e1d4488fa2ec5989c89105e658f312d0af0e250c918531023c85b1e61021c46909f22a3dcc491711134c5989119a1b4990910c6204798533649b09516632c5d8488951bc43836d352420b4b284525c47c2285512a1341e44a92e4f9052b43d) (k 8 23 0xa913e2764545a87534c1d45689f07706e2bd6b36c3dc449760ee2b48783a9a626c8287e1363444484395e43c7b8f621e2ecf30af152628cb09715e43c598f707529e224698698e925c258910d627c568b30d926d7f13f22a1744686f15311c7b8a909f2ec438b512e22e6983a91526a4cc548b51a627cdb27612d1b22ec689111368586c8bb20a4444b0891323a46c95510e2bc4da7622227d2364c4444d9631171b25049093534c7bad62988794112311c7b91710122a66c8792e2a40fc9111121615e299172ec5e4d350c0db34ccc9332c621c6922243c7b8f609a9171d454cbb27643caf0f71d2234378a92cc3d99621e36cb18969411964453f3cc95)))) (br 64 (k 8 16 0x309225648a83f1361b2286b3952334998b516e0fe4b4ac8891b20c21dc3649b11a4543e88719a5987487f2ca26615c43a964549f16e6983b92d10e47c888a187925aa586693125a1dc8fa7e25e50c438e916e18c750b51521522e8e91b24884393e3cc970b313d32c8f91122e0be1dc8896f1962184d44b9b24549891124206244aa20d926adb8e91172ce208aa96f2865946d2669684b89511145c909a65d8a89592763647993f0db20225e365652f64fca6a7a25e4fca6a624544f4809314d50f13f26626a968d9246484f7) (k 8 19 0x25e1d43e8330a61c45b82287507e0ba689150fa2d9330531b6154828c51a208614ca08b72a636c6895d0f42442992e20a36cb4a2a4d88a9392662666d85b0ee3d82d87f2f60fe9990f11526643c9510e234cb11521e15a3cc879a226a6591709b2ccd909520a2b29e9412664c49a89189f17b21ccb2224842ca21d232664c48a9052222b227d351112d25bc489152664d52106f12e282ae921122336574909235bd171d2578ac89795129ac28d911715a2dc598f325e534a9aaa5949a85694324245c3a8f324474a5a5d827c5d8da15e9089daba0a65044d8b315a664a692f2ba3649d8ea15a26c6c8888d952c2b44d92e0f21fc4b8db21e308749769a85786d1762024f49c9416b43e88f8d957443c8089727e52c3a47d4d56509911214148487a7a6291534c14c3f87727616c318b33dc4fc3487911227616c3b8af07722a2249993b26cdb1323641dc3d86c93b26c468f72cccd)))))
(br 78
(br 190 (br 116 (k 5 11 0x8f25e50c488cb15e27e43c2bd2f21648cdb0d325e25e6c91f12e414a59151767787b8cb2762dcb3) (br 108 (k 7 17 0x1229c94b12e27e988a199561441418c3686929e4e49296120aa198508312e1cc8f19610e1d44890f28e61a0607f26c7b88893526230a4d92e7784fc2a99b21e9896f23e5c4a898513327e154a390f272082d89854d45fcb194733654479935594d11953024c4488989233dcb3) (k 8 18 0x13f28e6d9051de29647c97a2253447c8893b15a9098516f2a64fcc089116a5b4369150711231ee40c3f91f25eb2915344908999651223dca3a6a2f22342086d6144cc978ad0770b420ca6b721544bcaaa2247c9084554f0511a240d1f1ee51d811730e665c578770db222b79431a2988a38f729e1dc911642bc7b8f325e484aa8b522224251c7b85124451c8a93b13e494aa8510ef5bca18b0a42345310e44fc5bd2f27648c6d86d92f13640c4bc8f8ef25c438b744448c8a8b52c24948fa42614694e440cb98610ee2443bc8188a454aa8aa8ad6645a9350731310ea9a8b52aa8898511128250c9a8513026144fca09470af48d1534499))) (br 183 (k 8 16 0x8896325e1668189f9a60d91a23a52f196878979112ec5445c53920a4948189da2216648c5d87b53c0e66586f4fc4e50f59c4bc2a49c88d4ec4b49d9211e64e54d15125a3a56521625a4c4688a91d2364b29022d6554a68bb27243cb28de4141a25a8b5aaa594594aaa5e4c44bc699654fc828989de8892e1b230c2ec3e93f14c2089787b186454d113613620c998db21e40c444d390534c48c889763b85a9151e636c3489f1524ba8e1524b4b892f13f48c4bc4a8550ea688b29612726045a8912aa27e23c308bb48c97a220a98394e525246584654654929235952d3a427c568bb0cb0913065ac9da225c492a720af2d47915290a2e1d23448a8d907b26223ca196b1bc5542a4749028b94711524a56c488752aa58498a46242654988578c092115e8b90b19651d5516aa68408b51a21b20d2584b89153a523594f7) (br 169 (k 8 16 0x968f70732bc4543aa0620a4d48193f2a42bc9794712e3325b53f0cb12e4fc9a87f52c5c4f75a4414b892512a10e2bc2f8b72a44fcb098f30232ca38f72d2a189b5e46b49d92325e19682881a9a3dd3911f2ca5349697910f2f29a8b492d26a5e45c5311e43cc4f96d2762763cd3121e594a91830f6504378f722e26a48d812629c9a212e58c878f72061061d49c90f0b32442449c8729a96509714145c858f726243c6f1812061ee40c9a9555048117120a3dc6047ba821cccc8a948cd90db17632c36caf27618515a48c952ca454f714722a879d21b642c4d94f22e24a45ce0a8258426ca796153452c8a8f24d4bc88b84914d1a43dc5051729a489314e46b44693527209b1143cc40a823482d2a521) (k 8 17 0x13521e20acd92d1333524c45a8d216a45c4c47330a554a59222224d48b92d2425b44d5151250da16a2b492915484c28d2b48a391522e0723024ecb4a424b4818db0829a9a113f22a22e3cc7d352605651430faa09054e425c5694b11e12e4087b94b2ee45c0910ea0acd345c7321e598698971061cc9d88b9412d620487a4a4cc98a060d32964449113640cef18126225ccc96d344d91471ee60c779032421ecc087d1b221eb28b594711a5945790345448ca38988fa105352a44b48b98532a5045493912d59445d050af454e9))))
(br 71 (br 183 (k 8 17 0x15a20a42cbb25e36c5f4b28e920a44436c5499b20aa7888a5e3645d8a58bb3bc22254c36d4f4846c8a99053bc5db0e4b9030c31b62be4cc6da062ec0cd25e415312be45433498a66818929332465d89b11c3cc6c9112a64ba8e2ca2045492528e48c6d9012422d46685a84933226c418db4443344bc9ea2251c445011b2818a392d1b6334cc9732ca1b68884887520a6c83a9d249462c4c95910651d4b25c4949c84512a6dc4948887520c10cc585558cbb45c4ecc794719615a1d42a97112a6c90114f0a916a9d8cb4842544f8b329e0ac5c44a91529a4ca1622e2d44c8a90cd1062d53b48cf7) (k 8 19 0x20c658db22e10b06e1a45a92a6dc398771323bc5489b1b616e4d4178618731dc1dc4a8732b44489b52c970571061224d46188308316c8715f4146d8334a88d94bc82a8e4844b449490ab251d1740c14c2dca090357c2187f0d925e61ca389f29625e7788f966272364af94740c90aa21b245cdb8e912f20647c2dc9ca2e41a5a5d89095930a5cc2654f1592822dc9094745c919ee1b615a2a45aa2e152998908891364b45a8ef0ee2a46d845cef28e1dc54a961554fca39112722b4418ef4cc970d912e24a828cd15236c2d42d5332be4144f8a910136d4708327615a9281592530c3e89c87d1865a8db07d2a51740c4fc548db11125a62c15a4b9354cd7710e398999030b31521dc8b83710c40c9c8e9102364444ef1661b242c8a923272a79215446dca98972ee2dc20c44a2e2a52d2ec1d4418ef0ee0ee1ccd90fa2ec548b50b31520ac4f8bb0911022ec4b89f20c8aa160ae2ed233dd61)) (br 64 (br 169 (k 8 18 0x3089b15245432d4713e3343b91705308912a454989253cc3b85a89124a97861a3e0a65a4cc9414b47489797b2860ba6dcf31226c89d91f21645c47d2d1d21591b24b4f31363a53f52c971471860d24b49711712e30c348795a44388907d10e548618cb2c66c8cd40c2443689f136206218b78970d91a22dd171a722e6dc5656f20697814c5b92e8fa5a25a344a0847d4710e25cd924224244aa25d82dc6da5a4d436cd122a4948f8f30a924a5442cea8a5e6c85d94d22a74a1e262634aa9350b615a152989965cc4c46894118a968688658a92762d462a42335170bb16e21c5a89148c45c9a923364f7) (k 8 18 0x18b2aa698bb2be0ea2ec492ca242669250b72225a83b8809210554445950334c5a85d84f8bb4d4688c389f07325c7516a4484f8cb1362ec778b68f725a2aa1549f1221f4b51a44b4aa8891034c4a0a4a455591050f21544388b8f31b65a87d1122ec4b492941202344554c18b51ee45ccc94125a4149291225a3447925c4844849897626a504248750f29691524a3341ec348452da50492a764dad226a1cc3a9411550aa4d52d0ef2ec4b90522a7485d8611861fc2a8750fa4544b49993d0ee21e34cc31ec24a3b86b0fa554cb10e20a4543a43d8f721e598698f73bc9b15125a1d47b88a9171ee34c710e90a64385da164b9b213e4c48790119a2424ec969651b2505252da0f225c3f90321e2ec4ec8189f0f325c46a4a1a84390f1761dc468972068a84f8972d4a9)) (k 8 20 0x9892f152ac9410f32ba494979a50b66d86f26a26a1d4928e94b4174668a92168f94313113636c8a9412860ba3346d86da627983a4b687b1e6978d129eb795e364202b685712215a3d85690136d0314d2825ccb28772064d48fa9629e48c929152a2484364a79762024d46891524a36479a1e47c5445790524a504908cb40c4b54b10f0f323e43c77206b1ace0db3cca194b1b20ee21c65a062cc53cbb0f31b23a50f5dc2bc5d9630b35549f85d8aa0ea15e4fcce9632f24f4809852722492a1961ec578bb2c625a2645792f0af1ec658bb0e4b50972065c45795d1410f62bd634943a42bc9c9991a236480a062b21454b12130259436492a5ab1ad627e50c5da468b8548c52623442342ec4a86f2a4cb0cd15256465a7633e0e4b885d12e344d9121272334a189094327e4ecb2985564a0a2e25a364598bb48cf7))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 102), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2) :=
(br 152
(br 134 (k 8 19 0x2e246cbf9411021e44c94721e21e46cc09412c23e9792a25642cc4588f07625c3641d8f229c4c98913727658c26c3b84f0c62cc53a7e276ae8818b304613c53a460c62e629c7743d590b305908c278a721e1dc8dae217646c879472225e45e429c4d8fa1aa6aba8a924207d2d62048d9ce2a64ec4ed9b1475b4c099d2fa664c49e61ce8583e8b91529a84c8bb21643c2dc2988593226c2e8c78b30ea42c3644c84c8b31756d1f5b956440cb895915e18454a828a8738b91321844084c87713b28e55d39174b08ae99d09aac8a907d102264b08a94d42a54149422a4e4991524d45d87b88a92e40c579611024187d0750f64bc3089729cb5) (br 92 (k 6 16 0x1f4818352b2454454ac8351ec2e89715e2642ec73879102444418af0832647988593b1b2444418af584b98b314c538778cd96f2ba6c8e728626e5791126c2ec4781e92508a408250a2564ad) (br 64 (k 7 15 0x10b53c20cdb26e3bc1749115a134888858e727a674889032aa50c40d0516a2a657d3509122240cae8ae8aa2d456ab23c91b0799690c28288d0ba0b64cc8d91f11f43c818cea02228809591b643cb509b1e6504cc901134a9) (br 141 (k 6 12 0x598ad03a1149a8aa95311a3bc4884524a4d4d90e729e26c50d350ad40c992421011e69192f09288a0b4be84d5048783d83d96a4542cd0f4d4a9) (k 8 20 0x2a46d90123e4bc8290304c95b20636c7710ebb86d94f20a42c6c92f23e0f2244a925c1365490339c2a4598773dc2be53c4b8f316636d3b13d4cc4d48184899915a5f4a3a0a8f89a89b20a2062eca8ae603e1842a95a9286d94f11a14c568978e720a9c84d44890522c9f9529084c85324a2b43e8a92024149ca461ce48cf71051711362b4aea4a4fc6d85490327e27e828418ef39d150739031545d95127e908d914325e48cbd95d16a415115bc5bccd9833125342293b266454ac9231234e49288a8f32aa1dc999711de494d92422424ec928f311a1145a9232a56123c8784955d1594d44545a4a19593024ec29a6a26a4e4ad90b574db0b527e50450ca996324656c8f8534d482839d151b648c8091e5484949a91f414ae9233bc26c598af15247c9a96920225e53c5aab2908439392421843c8908612ba4d48f1052444d457490a76444db2b537)))))
(br 157
(br 108 (k 7 13 0x3bc444751390534349e89b8f121a5549ca4627e5549e93321e8fa6a15227e8685690f2e29a90327a2a61660f49f8692e42643a9334353926e27e4f49a937444a0a2a0ba2064f44d922154798ad1072a622e1a5592b64d486a721e6244f119115aa0a4a21a44438907272154568f309b0e741c858b310240c42c819222b479a4a43d61) (br 92 (k 7 18 0x14d0e254c488be91511722a9a89a9168688789114e47cb312323e7788791f2aa584554b292318a2442588316643c79a724bc45c62a1a2ba6249c9171222ccb0903494f110222a166129431154e4234478b23724e48a89b24a224910912ba5848a9e60e6372818972b52109f8af23e4bd512065842ccada9a48453c47d511434e49ba2a2423c4b391f26e50c869614d511) (br 120 (k 8 20 0x809911350db1165542486923d4f2c22aa644809611e44048d1351912021d4aa9351dcb09252448383c8832c24044588d1b65781e92f1552024bc9a9611e49b121272444b093527a1d45a8b089e96a2061dc348ea4785d0752c24f49c8c541c1e636c979654049a95521e6444cc4348322227e47c9c92f40447d9153c4cc47ae64f4b092e0f220c909011e622c9a86b11a36caf10d2223224d4b0a724849b564314919252ca5345345aa425446c48ba6a23e4945046d125484aa90d0971650f4ada6a9c9122722d49a89093536c9285a90f0ea1cd171de2ae4948f91e1f443c9084918a4944d48390f092578772224dad226a53c8f9ad12f24ae091110d0920943688f96a445592721161162588712240c1dc8f90607a0e63a9251f447c9282f20e28640cac97123c48c5793622e2bc4d8fa08b2232247c8790327a4945945a92520e43cada725444946d12f2ca4950d22499) (br 136 (k 6 13 0x21a484979030a61a44d98a21a1a4b513d45415a1d4628b50f259d3726a644b0ad20e21d4c888f0da2d48a847ad24d4990db12118a5b4c2a1a4d539) (k 8 18 0xde95a614a790d2da1022445a91511516a23c5329e2b46913621a34c538731222bc21a2bd2528226c4888f3cc1d4ad05a92518a4dc69922216694ca9252822343a94d3cc29c4d497102244ad624890a989b11e7993713f37a2fa0943a91253cb095ab486144da2a2d42c24788126e0ba27e4544b86a31589244a916f2be5f43a89288f14e26cb09855c4a088684d94316b53c568e28a93511511e614b694345c8fa7217d48c5b8ae9a530a1347710230a5b4590a71225b4c50d253455c40c69aba58c45cb52aa9e86284950459ca194f09b48c9ea2a22a434c092118111a1d4349152aa5349e8b22e2584b28b525e4f41343488d484a904787b16e1dc4093d2ca2a4b5225890d322a6142a94d2822d49797d0c516a614be9372ba4f4a6a42585690c315e23cb58b71b62cc4350f10d2da674b798d2fa54cae94d4842a445a469c8b28f326e2ba314a9915484a693947d01)))))
(br 182
(br 130 (k 6 12 0x4784729e5845385684d8c523e2b481902244b90912a4534352b092f2ca40cae972624a08b0ad28888191711e124bc90b2c223645d1123e454d9) (br 90 (k 6 11 0xf41a8a705214e4dc5914d18a29d6911e2b25353912f2465f49c8f32a411e1749115e29c3e90d11f246594868db1e62bd390ef27a36c8693278848454a5e42c3cc8592325e4851f0a92d22b290a062bd01) (br 138 (k 7 16 0xbb0fa564778f32fa2cc868868ab92327e47c8191e29c5c88f95a20641cab9a927e544aa90d27a21a9cae26052111f2aa40c40d4328e4f44f4b29525a49ca02266594a187527a2cc8190d22e23e9c90b3644dc488ad2964cc4cc7391f564c496915f2b25bd3927a16634c9196528651c5944d89115a484b92de2425bd59102132654aca7a46d1709e82c8ea2a248cb18b30ae23c9995a31248a6e204ac96136c1b29e91b40d11) (k 8 21 0x48c2e8872224349e8174da971434594b910d1e49715208245c4e4a09112a646c1dc8b95229a504889021e4970790a90f61049710e2dca71210962bc2d90b28248c88936808444859332c2869471b61724087914e48c1243c8db26c830a927a47cf30a092f2b24e4435170fa36d111524c80a91b2821b44c93d242124910732361a626c3496310e22ca089924646c308a891b6d4caa1a204504a990323e46d010712b2584a68b797129a564590522452112322e40c8d86d103204264a091b2f245c97933434534a09b247c4449194d2828086996307336cd688f1de584b8a72b28889ad33226454426480a7a54c5913724686aea3a89191b1b247c5342bc86ab255c36d6915a15a1dc8688f11b534b89d51652118f14e11e4dc578f110239d591362e41b43a82e875075534bca4257539282364550a71322443a9231b639c799012ba2a4a088121646c5c4549590aa6541e8910da1d52131555))))
(br 177
(br 120 (k 8 21 0x11b11b27a504998f3206629660fa6a45c85908b22e0d2908811d42044489ca463cc8896a272364caa4a4789a834c818b553c4488e24240d0717436c8588722221e21cc38831b62187311122e554a391b2064048b0889212361790107b1b64488b95721a3650723c45c8f8b324a21c8889091723e4048b23643cb729c40c2f84b0f620c9992321e46c3c87318614e1e44196e0864787789a96e13c8b06d21a08b0c22c8b94d44508324622c369411e618636c9186d9391b4779411e6128914940ba07c3d916106618b71b65a93214d26a47c86a7246c928f320643c1e63b9391f45c83b8db20623e40c8d925264878832465395e13521a2ec9290145c538f30a720213c7990f24a6d83c85b0e64945d8af1dc42cd911710610236c868c50aa5d59d4449b) (br 128 (k 6 12 0x14e2444790d1395041dc388b72bc4e43f8bb21a2221525ac29a7a435031ee1594347988d14e2dcaf48c3144493d1152c25749ea6e444bca362724dc45c8d94d1e65790348423c918f308f444a994729a46d1f) (br 108 (k 8 16 0x1350e22b44ca2e3cc136598bc93729e53453d4145d532062b213d0749f8a18596f4aa96f4cc2a4a39152b29290714113928e9b91126a8b89993f1e61cc2a49faa68f91e0fa45ccc8491051e65484787520ab885688f1ee104b0a6a20639c7989a91ea88a690327a11e50c4d93d312094b0a6a88a3629e2bc5d8710a610e1223dc8893629cb311b2f20948b9592a2495030e722e47c8d9de5c83cd3f26a26630e8d9353bca182388f0b21741048b90713654436a0a082554752441042293d26a43c8295240848c539914fc3b9072864dc50c9ba4a45ca390f0a723617642d255445e4d69852b24945d90726e55499a7215d2b24e4754450d) (br 136 (k 8 14 0x7f27e18448d030e62cc2e51710322e6d88687d13728e20c8d8b922c5bc5687d23ca707527a5bcc29332a22d48f8ae9210b21ec2e8b795aac841453c56afa4f5374e415a1fcce87d454c288ba0a314b924446c9b8d30489724583b93d2462465c96f40c1d49b99f36c3cc4d5391068693211b21c5b8c897921a8b891941102544b793308136c4e50d2362b2908434ac97229e434a88f222e4dc9914d9d0b588117222c91a6e11ea185c95921e5849e9332465989c8c50b948c99a1a36c50c9e8db21a15a244408552e5211fc9b) (k 8 17 0x8688395129a5049a9371e6ac84689b21a2888589111e5487999b2a254ca693d26a8d8a993f272455171370c51061743cc8b18629d3f1592f20e641c8295226e53a6620a6241747996f1364f4a946c414249b32de5c43f8912ece70c516e5ac4795f2663cc4fc8599524a4cc554b4a0a11a2a5b354c20a3cc9e9525351b47c50c4149194b5844949a91f27aa98598a99165489a8250a250c9e8b79432fa4f4a946c86a061e62a42a53707514e2ed1b1060db1e6494892e229c48ca9434af105122154628a713529a15aac93320e8f8798a70f34348b8592bc5648b8e71172f24954340c2f64c8f314e47c778738f328e868b34e4b9)))))
(br 167
(br 128 (k 7 15 0x4fc8b90b1b613d42c9b8db25e908788b71e64dc1e52322a46c46c3d8b71372362dd2f25c5049b8b71b64f49c92125e5495e2822a42e87129a2bc56886a5e25e5352140c282b09372f25a4869391374bc8da222163cc9195325e5d48a90329a2a4be91b2ca4451f) (br 120 (k 8 18 0x1e636c8b84189b1163ccaf1b247c36c8f879879aba888aa9592c25e45553f14111246d5126686aca2e248cae88b93f1b68890d282ba89c9511064cc978af2ca48c51d0312128e40d1f099444554b09b210e1dc6c9171511a62bc0e4ab9511b2b897630252c998b91b2aa84bd172425853911727254499a8e1a83c85d0da234444b91b22bc3e88b899a8e48c99115350af23e36447ca591116654c9e8ef2065d88b9912c22ae47c83aaa9c89c8db51c798aa24255c4fd1f2062bc47c264972062448913911644446c459114848688d84591f1064ca064784493908646c888af1f4b50f322222c3cc978832461f4af1172e647c8884584094145c77aaa51c9711b12144481879244c5) (br 108 (k 8 17 0x9f97516157446d0d23e5549c85547515a15a244b0937544a091128e4e4434889d528e4e4a0a2e2a68fa6a2162cc434a394348c8f88b98130a40c23c868ad106144c2ae29a93d1171725f4c39071e64fc8fa724dc5bc9b8b32c23022ec9ea068891b0a926e23c818b8a6a2bc9c88b8811064e59127aa0a2a2463cc9e92f1234d49c85c9372361ec979de4444549f93325e46c1fcef2221151e64cc3091f2365991e568af1544d4a891f2464442363d84140c5c51715226a4bc4bc9a8af45d390a92a64e4998af3cd05) (k 8 14 0x1d45d93710d17657861c9f91f554c292226e568578e717624440c7384d0aa478ab95a348738579174d48f8378b7106828868810aa1d44fd1f564534408818af4d48d8488311a646cb52ec1ec3f8bb0bb23e4b8912b48913f2c22b49b88f8bb1b623e5690323c4dad227e30c6990d13727e7384190d10d14126a4148926caf23e9c855c9f91e2cc8f90d13707b0ee4dd8727e47c8d9225489a91520a23c39caa91f20a454629221a62bc1141c8e223c8f9152ec1148291f2aa564ad0f31ce4bc9097d07f1765c48289128e3cc8b1de2cd392e4166998db0b940c2cd1b12e2424544bca885522e20645caca2a5c89bad21722665a5212ba4345ab365d89984d9665bc6d8458bb0db4cd3712127e45d0d4e4504ac92f2724d446cce95b2f625ca19352721fd171591025bc8d8418bb2e446c5d9691865688696f1062e49940d4708f08f2824cd0d1662825349ea364549c91f3cd11))))
(br 120 (k 8 20 0x4f414865cb993d2fe14c08b226a487a3e5845c89f88b0ba5fcc08a7352818c084d8311e43e95e2c26c8818888db246148f333a404445912c21de5449c89ea82ae9ad1372e6584a8907136868878db24614c4e48792343447d3d10d0ef1b6c88220a46c89cac29a92108b27e22e14c8389b4bc9089c9071070a69093d47c6caaa21a4d5751d420e584b88999432b6364b0a721b22cc8188712e2bc8fa1e9a88108b12e23c2e8530fa2821366d9212bc408d95545509c87910d5cc1241c8f63b96127a1de45c3e9030f22dca71e6246484888b926c1d43488b0f24898a23e2aa47d0f0522ae47c77a7226e40d0d22211e244408694841ec9088f2ae4dc315730fa2988f87b0d21064c85790b0ee43cdb1de9e83b87d584b5) (br 92 (k 7 16 0x12f23e18a48857961206244838818b30a623c4588d08f0952522a5d845891136434579153cc204438732b45f48a93517d26a264e70838bb29a5ec9f93745c7984d50726e60c908f347c8b11f22a778b34e443c2a8ef08d0aa8a87b11e2722cc4083d8aa3cc4789149422c419231e61062ed1514c8f90322e1221744789b102454a6a0e22e569b222e2b62996124213621c9c8ad22e6448fa2a40d11) (br 136 (k 7 17 0x3a84ca2e154998591b63328a95b2421e626c808770812cc204a3a2e2465bcab9012a22023689b101314ba99d091136408ea2d490a6e20623cd698516a0d93025053330a8a9215845cca89752c24e4908615392a2484b098a30a544909612d50d) (br 128 (k 6 11 0x2d48b8c513926e4bd2122a2824844846287922a4d8a70a712e56c5b92f04f18a1b453a469b95e21a454909171210f6174629222bd031531e62b4be94d2164bc2bc45c892462b53922a40d1f) (k 8 15 0x21626a36c8ba0e4bc8693f26e2ce798a59072662166ac5d935272b090d26e115091584a1aa645c2d49c8c54349ba7e0e214c0c45d89120e44aa27383a84d8751b64bc8ba722ec798ab94127e3cc5493925e8689c9812a25bc7395716f2ec99a6e5783b8ad2f24d4ad9252664bc2bd0717f27e554578bb4dd1f1532c24d45e4b08ee2ec5790d40c41c9a90f08aa2e21e2bc7995208b45c54a6e3990303a93545c8389aa2a1e61c45992526a41d6123c0bac893d13603a9f8878f31de41c5511526e41c8792f23e40c8b8ea408139550fa6b42e9910526a4b083e8a1b2a1a80f45493620cd496124614c3c8545251520a4254d426a9c8293225e4839612a23a8a19352061dc8391727243ca389c94749515434d9))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).1 (Nat.shiftLeft 1 97), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).2) :=
(br 172
(br 87 (br 104 (k 5 16 0x22e2641290323e1645d85521e5949a8971352724c44ba1a0d497911) (k 8 18 0xe911a1e43a85d13205e25c4185d1761d8298ae06925c2a96117629c7308d08d404418bb4a429c2e8990ae14c1ec9d89748425c468751321751722220232c4388d1cc5da0610e1a43982e8bb1e622e3cc5d8ea234971151b22d4994341743a8792aa08208e1cc750d21e4830870de20c468f308d41c3a52929c41c748a71290943a9322446d1171212aa764c897926223e74824996418b993d1d41049694123e4f4989351d25d88ba1e3cc4048793f13f0ae8a82c8bb0411321dc38855176176348921442b90f45c32c5b4798cb1dc1c507485290c994325e2ec40c378da63ce730e1fc404468bb08d1749722e1e64c4bd8d32062a240c9193f1c48b89f823306a688222e24645c535cc5dca891525a58c8195f27e48c04c2e86c85d05d09614c970524a4bb106978cb10122a4a4b192f3cc7721e27243ca891508332a4d45d90f4a4a082e9952724a41c8ca929272248694850743495)) (br 105 (br 74 (k 7 15 0x838832ae47c4b88f81ea425e4a08713a28b8f30de2426242e9932ae50c8393d1211063a52f2621de799352042ec22a9f95f2ce1ec7728647c8383f90b21e1c45d8a793d21e9683992f0f629c4ba3e8b89f93525e2b48383cc9716a9d8a7a5a908ef4a44e47043d92f2f243d352620f64549a8834a44043cc7722e0f44d4aa9b21b21c42387b10e3ccb988b8ee29c730772d53b09b20e53caa9291e648498a5a40d0d) (k 8 20 0x5d96522a4d43a93b14d20e29c11c7487b1fc5692222a3143a92e0be29c4b87f2341744b83d90718d2e29683daa6408b293b16553c8a9070f65545d41d4c526a969e21b241c888a713616a3da523b8584299070f629c489e22229482e85922a5546287525a1e64a49f92f25a42c8f8ad22a234438b60ee25c628ad4442762e43b8be93641c438a7454388ad1a45a9029089d92f27a1a4908b925218a2649892916a8892522a14e2644883d9728f9de1e22445d8c51111021c43992f173222176389612e4970839724bc4c8f129d0305d1b24b4888c50b21dc4946c9551c42166c8c50b240c348ea0b24683cc7707e1fc5d84b87527653c9f9070ee6c91126c4043994e2d50d)) (br 93 (k 8 15 0x2e478a465ac2990b0e728e4346ca0e28e40ca590e0ea1f43b86f1de12a67cb795f29654c888e64787790315a14c48481887aa622286929254928488811e221a494d90f121a818ea1ce5a85689b21a24222a485531354344088aa524a8748ef1a21cc9090d1023c47516a18aa223e122368918872c2399071231a23bc9a91f2a64795f12526a50c8397208626caa94328e41c779e222a45d290e722a21e3655309528e0e223c4aa72454a091140c7884d9de1534d4d15441d48185346cade4a9251d23bc4d4d10ad26a5f4b088d1a23988191124a5c8778d920678aea2a85a87d0ea0d61b43a8b51064889c8d91072728692a0fa1d453ca99572721a4951e6299291290d22e45a89090d10d4945a8ee0d225c5447720e4a4951532a22043489b12e6891e0aa4d49c8b924a5943a95a3a52d) (br 90 (k 7 13 0x2443983b92a22a42c2b82c91145c8f1ce0ea4388b88b87f2b658c398ee1ce1782c92a1221fc3885d0e63bc4a9320f212a1cc348810f2264910cb1d48740c3147388f10d091314418ee4f40ee478711e64a8c0869111242405171211515bcbe92aab88b8478aa4b422a9497d53c20c9dac2a588891f25a5d480a064b89a8cb2063c440c4bac24350f) (br 120 (k 7 13 0x315210ea15c4e4aaa2e51c438ef12327258c584c094f4049790713f2c6404c0a7a1661cca787f24241c3d92f315031352064f48a8cb222878a383a89945c4a48691743c45c9793921e544ba965132819b2222554968c294f14f0a623cc29472051701a93b4d48a8c54344bc2021a4799025d52125a4f5570792c24f50f12d28e614b993d017a0251d170914442e50f40c97) (k 8 16 0x8b92f1024a48684086d1661d4154a38e24d86890d28e1a28b9321322347909693516621c538cb4f44d89920e4884a85725a07c9488d11e2e410c4389b03e1a24bc8691e25e4d496917204750570cb2be408b92447982a85d22a32c468990991e432c5c92287a7e21e4c4869472aa4e44f4479554bc1dc5caea4a44c84a84a88f0de4353b2fa34447c9789b1d47983e03e1d48f91124aa881a529332344a9887a1a13221a0f8ea21a92a5a04a1d4444d11e49713111711e45453cc597247ccc9532a29a8a89231235bc9511f2a2928689533325bca388b96f24a9792310725e6a447947204868ea24a54c2044b9254bc888838d126a5c90d43d03))))))
(br 152
(br 119 (k 6 14 0x9914e26c9489524a4844449c9472ae979150a747c3f8e70870ae55c5989e87708621cb51050f61fc979a68183b90325e39cbb) (br 89 (k 5 10 0x10311e4a82e8478ea3c925054c7317223d571fc9a88893527e4e49d90327482901) (br 104 (k 7 14 0x2a60ee544bb8af46c878798872742bc2e8612aa09454c8d9b23484e94d4e446c878af2641f48d8f321615e2e86f10228e918ea3362b45d96f15e53c8d84ec7d09d52cb78ad2724f53f28612aae83b93b28285a2a2f654c9f8b09232d2ab83d8bb2e24b897a8e07f21ca38cb09d0ea20c4a95e1dc5d8fa9a905) (br 129 (k 8 16 0xbb12e4bc738b987f2d22ae9c8d909751c39c2b97627220260c97a1a28e25c9d09117615c4ba3620a9e0ea2d44889d27243d3d1532d25bc8d975132568658970ba2b4578578e70bb1b22445a8ad4bc2c62ed7d15a8893546c1d4258912222549a9751b22ec4ec8f93f1b239c5723c4844e52f27e2022ec9692f51d0d1dc5c8568e714e27a2b42e96b14e4d58b09726a222434738734e4538a99355a4411392022ec8f90f15c630d316a25c2b87913514e25c9297227481) (k 7 15 0xb994f1a6264748a79474a49d8a3aa613b4a44c90f1f452c698bd83254c47a0215a25c418b509d0ea2d47926a2ec5c94d0bb16a42c6549d0ea09682880a724d4954843649c8a197525c4fce728e13925cbb8e727e18c949471049082ece70ae48c2eca38970f6176264c192f53c4121eb983f8512024b4888a79471ce5d89493f272264348ae2724e93627e51c364a39321394fc91b2228e3cc809394bc908ee10639c5d92f21e32c5c9212050d)))))
(br 157
(br 87 (k 8 14 0x4a5230d21bc888b394f0833143492e2464449914e2d24e44e5111d248ca983a88711a1f42343ea521e2124b691516a4ca1a3b88b88891713d4848393a2025f4164550d30b24fd352a643c83a520de25c3cc809170ea10e3e88b93f1054f03e9e61a43a8831dc4a49187521e4549aa0e8692a0da54cb083a8791221ac3e98a2744bca989d2545390709912a275891010da2556940c1612da47c909a932a4bc751170e64443d82c8e24188192f43c9d1352721748888a8750de48c6c86c93922243c412744d497434d1) (br 105 (k 8 15 0x12e4b4a190118f26a2e443a9e2d4244468484b90ae2447493626a5843a89b1212e46292e07a1a49794e0b51d22647b0e60fc444a38810ea2b4531dd171012425f49c8d927e1bcc79350d928e1bc9a93a2ce2d44056b10f081154a1a6a9492a0d20d2364730d90e21a43e93a2d43cc878879b20e214d291b49c89491712926a21c879173649514e22253c53c8b8e62d4254469150c21bc889350f62d5291dd0d03ea6a3145a87896f2a62ca54c7896f26c2e4a745c4a50d3bc2644a89c97221c568568b91320fc9790d29d03) (k 8 19 0x798f12725449094d2163448f8a3a2e2ea4a4908b79e68a88a9551023cc4e4aaa22a08a70b51e24843b8991724886c8a384da2254c772020f24e44ea4209d272272908775bca992a2e456c45d551e61344448a8f3364809a2ab8888250914844d48a9a214725eb795515522251d612a68b90152c51c888c524a20e5c899097911102478b925c454929351324443bc689472225c86892a0ea3e82c82392258c568e72cc1222b4b31a2254254439071a23991e1a21323a92e4e8919251351d41e92f0f224641c9789a93d4949136425cc288094725aa789184f584838628952224c83a88712e51c8884ba02b496a818be93931e4d440d610d122a4d4819724344352911f0f251c9a9390de2c24d45bd034442cc8aa524e80890d12e40c4f481a5e4a4f116a878e9)))
(br 177
(br 87 (k 8 17 0x7b06f22a3e871053246444839323145388d08d0a72364c89d40c4888190d10320e46c8f90e1cc1d446841c8d8e63e8f32644443c9351321ec41d170990b60cc3d8d92428d8e92447706916724639d3528643c41c5d86910643d171171171dc8790727aa99031291012221c42e94345c9a834a068d82992108e1bc5d4a79675cc5388b91b1324e42588327e32c798ee25248507434504be90526a22248c3cc551112868b8a996724643c9f917286265354a441c1983f096174444a89415b448ccb9072e634a1a24622e41d2d2864d51b1222489e8910ea3cc1c44a50d206838399ce45c9d2544d44d50d22226a8d845c7527a4b48f8bb21e0de01c3b84946c950830d90b22652309925a614b2a0e0fa0e41b8270661e420d1124625517274d1) (br 90 (k 7 11 0x2063bc5d87103109a32c83063252478b693f22e314838298771f40824344196d1dd3904193f25a2485f21e3492a22220c8381dc8391e12a1048387d1063bc9d11110e13c3bc8887d1065d9e29c9220fe23c7890310e27e44481a1a21a3c4ef1110d309e3488f25499) (br 105 (k 7 15 0xb48751b2286404a089d1b29a88d09d1b223453a5214e2451f08887e2525c440a0e11a2ec530f63b83991112254c18a1a480a5a50c8884887b14e8f9029089f9212723cc8293512d0fe2868b82488114325ac0a6a9486c93a4a8a184a92945c43c8394310e42c79a5a44453a1a2ae494a397f24247cb58f32867785c85b0e626441cf10fe2544e85691527a1dc2995724245d110f641503) (br 93 (k 8 17 0x908e91021cc23c48c8f9212a250cb92524688887392d2222048d8b39254a47701a91b25a4943a9029087391511a1d43e92d1b28689191b17251c9c85c92d45cd11110aa779362464048290b1d2444ae8ef20648455c399170749014d49ea3e485530d122e0fa468691d28d8a094b28e0e2b387487d22e9a88588110690a5222240c7384f10e1fc4d8772ea1b44b4949391050d254254a392d10e1dc8f90712d26a5847308f3c42864b49290241447cef2e44943a90b20e0664451702f11e4f4838ba3ccd912327a50c8390b24a4b48d9d24882e4379472224a49a9430951ce4d90e1723bc830533cc2f81d43784d222418950e638812c7786f1a44384d23c9d) (k 8 16 0x3a8911672968582445686911e88a2e12a3bc9e9172863cce714b25245c3e89521a20e6882685f2cd1b07920a1349a8e71322368889f91128e4d44892d2e4444950cb24a1d47d09aa2e4444848897520e5c87913228e45c3f9111966891e2362e4478378ad39cb340c2e44d8871022cc8192d23e254a892511123e2cc8b92522a32d2920e878a094f1964f4439471170ea398918479722649e84c93522e9283d9173150321e13623c59859a1e3bc32c3a88b87320e478b340c9d3c44349a8a09351a2a3850d3524a24a23c838a745c911e61362a63ccb314325a25aa391b344869070711223451743c43443494a160921541a43e9250ea4c82d1022e455c2993a245171170872ce3fa1e9f8598872f641ca388b92a4548f8a711113923e4f51532a4144142ea4a4d49114122a2047890d11e46c2ba48a4a1392cc4aa6a3a90f40cd9)))))
(br 87 (k 8 16 0x26a196489532461a666c991292364044e87513931e41465911246174551222364044185d9154a42ec4e95512291a2e5f44844fd290831761d49d1229a92a2021d40e46c91b2464a4378fa1a40de5f49a87d4e45d1e62ea2221a52f27e46c9706f12e20c3d8f32744d49c91107527221c8a92a4ca1a24245c8a90d27e1d48f84449711a11746c951968083c91b0ae2643689d12a4884e90d1e25da060490831c5390832ec4e44e85da364a90106f13a20c828750791b29a84e87526a3d92e12f0ea2553913d25e25c8692d2724d501264d1) (br 105 (k 7 17 0x47c20ec09a94a44889d0d91e247c1044d8ad0fa2649c89d12a202948b94d41ec3f91b1072f65fc8da5a47d4745c5ac9a8c7935202968859050b94d51f48446c4a52f12f17240479a5a8689694723641c46c9090e11b51c9a8b3972172244788972ed1713915a82a062064bcef) (br 93 (k 7 13 0x45c8884f4a087546d2113d47c16a2f9670ea968a189a94745c8f8c291523e4355106923e96a7228254447d0313d2828b90d2721a244486a5a10312a48a6a6c88b8ef2a25c440c789731b24b436478b322ce45c205031173bd5708f11711e5d435245350ba84923654485923286568f3454b91512424b43bc9088308c45c969216142749688f23e5a9650951de296738d945451c8a9172465946c92d5052912d2a63bce9) (br 75 (k 7 15 0x5c93523e4bc2643cace1a447d7d0969215b4348ea29640c9f91f11f0ec0ed9b2de50c4fc9a96745c3c49f8689814d44a4b3a5e5f4a891f20c1748b86f26a3aa7227e52cb891b141222409211212364a88b91523e2549088a91f2425448dae28192225a2748f90d22a1d44b4d387513a2e647c9683b0c64785345c45d1b106a384893510d4e4408a5a522fa4b486818c4086923d033c501) (k 8 16 0x21c8284a96721aaa88a8b92b44d4908ad222166488455712522b47742c9c83a88102486911e555112741729a97110248cd91112d5171e60c5222454b31021a216c398659112e2242aa85f28e8b89490e10e8393a2a64a4b792d04e1dc2d8731a231e4445985b0e68b897a1a6c84883a9111114846582c97d0ea3cc7321a4796a8d89091117248c4c8c52360c6a424b4bf9412225683e92d1ce21a9790724210e8f8888732ce8ba720751f44b44e5872de2644d44a8fe47a8e4e845c9791f4d48a821c9127a5bd4709a94745c4390730e12c3a90d1794fca88bea3e9c9b222e39c969070ee2229f8248811e4b483084d26426451c658408f2264910fa1d4872d503)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 97)).1 (Nat.shiftLeft 1 92), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 97)).2) :=
(br 152
(br 86 (k 7 14 0x1212461c48889126a15448d252a223643c8889d1112760f21fc4bab29a89909d0b24d45da2a414d113521e3443097d20a4947b88184522a4145b89b34c8125a04d95d0b23dc7f10f2061544a42d1e4d90258d90b61441c9110f21a47b0d90f216c6884520c9d25a2049f) (br 104 (k 6 10 0x8793b25a42c4849c89715eac8a589b13a4fc4b95d44446c8884c95e2964443c8c0ad23e82bc55565350af1322ea4e97d0bb15e5a4a18d94d45ba2a1ee2bd05) (br 77 (k 6 11 0xef1661444fc869351de738799591352725c50d0a25783cc489de6c8564349022cc27c57aaa3bc888d089f15e564318ef1669a8ba11550c9085b22208ab78af2742ec4f93f21e04a275252224352d) (k 8 16 0x4fc7791110305f0b64dc739761161ecaf1a62dd351320af4a44690d26a8a85b8818b74d440a0a21644427e889214542dc919211028290d66c1ce4ed0b16e43454452d0b21a4a57f0d95548882a8911de5744093511a40d155649688885d89915e15d102948ef1f48189d09d44490a2a20655caa8790aa184a388592f0c25d8d30871ce242b89632ae51d430790aa455594d44e4889211ce2bd051032223bc3cc438732764683cd2122a106364aaa6a4e8af19b32a42c9491524a5bc5ac3d91528e349111150aa0aa494459514d47d1020f6444494d91749f5842644b882ae2574868af0f708b04a45453c8aa064b8af2ec4fc4e9050bb51c1541fc590ba4b8859331667393e1ce4fc27d150aa5548285b8e72ccf35cc53))))
(br 172
(br 98
(k 8 20 0x2984d21626c4b417cb088207e8389b117246454e92444ec9684d88b4e4488859d2454f71e60f22643e90714e21c08c4d8e9166224538888279361bc538b31743e89920c4e49090722226c2d82d9d208c1e87d0b3264910a71de799a62865b48b98514e574b183c96111229d030d65541bc8b0fa16d0f25754f2aa104538b206e0e44197709222c4849185f0928b8571ce21c1342e91708e20c246145171233dc6d58425c25d291d2b98b98444918e740d4f26e1790704f2524441c8418972060e45d0f64482a87b1111b42e8fa4f8055031d25f49f92222a1124e49292f09e10e4bc9f14e8691f3ccaf)
(br 138 (br 86 (k 5 9 0x2c68b87f22227e45c7993326a8f92311f05b11a699022ba0f68b8731de15421e3ca6a3dc9f) (br 62 (k 7 16 0x15517652ca38ef14b1ee2ecaa91f1a48193926a22e4945d92926621c7b8b08f72bc4cd950e927e4ec2a8f110e9a87b91e34c46827c7995e4c8a61767046991f33228e28e545251e24e50d1290e221c8fa6a30a51c6c88140d07) (k 8 20 0x2bc818408bb45ca3820c1683d2bc5d85787b0fe2ec8884a1544fc41a8e3dc408a60d94a48585d9021e5070a3a2e40c999351de133594ca9355844349a9212062422049a89a9291d21eca385e4f8d8a7205e4d44088b0fe0ae2bc318a63a4bb53c9707f0ae4d43d8251060d4298970aa41c4d4419071ee15c4b83d2bc15c5b09f32250c4ec869c507aca88695d123544a3955272b28b18052729a8f202709e0d4711d24845b81a8e922e154889215548126c2dc3648129c1fc27ccf90f0fc358f310e1e6698f107b2222bc1790321e3cc6992e1032bc9c8f11de15e3cc3d8d325c252641ac9a8991e626c749221b226c3c85909b12316e458792bc4b8bb0478459066c8a797f2465545d848c832aa2dc5d916578a624423c4b8bb1fc51c4e4a5a423643652340c8d))) (br 146 (br 86 (k 2 2 0x90881) (br 62 (k 6 11 0x30a51c6981f8d31ce9a8918b18710dab9a0643422c40c711171162ec8106d0e22064e435434d913521e20c8688b9b22ed2907f035206578551763a42ec8f11a264530bb2ba2343686984a4341cc868bb4a489) (k 8 17 0x5dac240c0965d87310621c45a0e1761fc2a8d31662bc738458b64d8878591761544f9472060e49709f14e1ee4b81bc458a71ec748f32422a90213e26c26c552445b88b8971ee34c599032724c85d8aaac24b43dc5ba7226434c4d96113227d290571024a4698b71e62a8912241046c88f20e29c378698d90b65cc5d89713e1fc5986f0d457c9793728e0f6145071ee1d25bc8187f20c434818550fe276364579030c61056125c0d42a9361b2478e220611c7b8972420fe2cc478bb1360d93dc970d48113226a6c4a88912421a648487a0620425a3dc869764d46982a8d31a92064e42485508327c974841543d8d34a4252245d0f723e07b0fe1cc438712bc69a0614e25c8b82520634c45a1a206244b30b090320e5d8390b21245842489b16622c1c95d11e11e26c22424aba4184a1541ec4588113648a4217620c2ec8f86a23e204738b3155290b33a48d))) (br 42 (k 8 16 0x5989b15e3a46c8ad91f11f12c4b8f605d41c4d8d923c224478e713642c8fac613658c23eb197f2065788192323e27e4cc488af174d908105e344bf92e4f82f85320e26c42d6111721623441d1f116478388531366c846951344948e92ec48c8f8908710fa11e68a0e29a224209071d23442ed9d19125a27c3f8e71b22ed2945d390790f61c44b8ef13e484ad0d91a213c4b8bb2ae1b22ec2725e3c454c9b8f11a28388b8f12aea193b0d11668f90343c47c43cc992327e52c789b2246748d103126a47c2cc479b248c204e91a2968968d31e622c1b49a85791f6c447c9a88d345174e412e22c8f8f127c1e8d318b15e22c479222b4204698ad14b47c73a169088f9232724b42bc4f94b1e24e44884fc4b93e224408ba2b52112104f97651c9088f174d144555) (k 8 17 0x15e034688698b70fe1c457a1e1b240c538b31021fc8304920e23c698312ec2bc2090f20e26c124e9244364908af1a24e4234688bb1062bc250578d12723c84d8bb052408621a645c909612762bc8183d89f3c443c8f9b20de26c8f90f20ebc9222e8788bb06f0d31062bc7b2445b84585709a1646992e10f106ab92f09e3a42bc749292763c40ac7784f12ebc9651742bc909171ec5b93629e43c4885904889b21e8b84b8e91b240d1f0974a5951045cc948bb0e71b21d25d93612e2ec9f14c40ca18d321e4e45e439d0b0e2b987492913e43c8141c6d06d13e2bc544ad90d4e474840d732fe62487843c8f87e9c8b29613a440a0e15e48c532523447d09710f1e42881887f344778910d12ec3644d85b34cad)))))
(br 157
(br 98 (k 8 17 0x8f84d21e26c2dcc190f116448ef13e30622c9290f2420e48a9ee2043c4b890f27245c909110e922c5988b84929c1cc7b84710e40c538ef26414c8888193913608c449064b9a61125cc3587b1110f2224878d325c538b088921e29d0310f11220c1bc869112da4547492126c539162225741b5611ee0d20fc258f722c749730490be3d887020d4f45c398f310e179071111e660c8a8e90f641c2e8fa2224489b27caf12d2422249c890ae22724447889f15e4bd4d04d1d20f44907d26491) (br 138 (k 8 18 0x2427b82c88115a2ccd308b04a2aa858f325c22e25c9d1172aea19372aa8884e81f89713a4187b88884710e3dc8384c96513abf98d6549f14f10e2dcf32bc26a4b87910211e3e88d15a26641c9f8971e22aa889296ccd91391471e227c8888132a8b89c97d3423c50d1692ba3cc568be95d445211213446911f32a4847895d15a4dc3e8d4890aa24dca18990532a23e90706a0542a8ad2d226e53c5689f1b22bc2a90d6b5292aa13227c5b87b8d32c6a89472aa2cc7896922e1669c86c9551a64e4838fa2b5650f462c3e96f24645cae96931a594a190d24a41d03) (br 146 (k 8 20 0x7d13a2242c86f12202992e1cc4d8911744e93e54c45cab94b1ee8395b135116744b189d1ce5f42585398348d031660e63dcc190316613e13e4d90726a8ba1a3cc40c458b30af12e2cc5914b13a51c9f04dae24884189f1b22bc23c9148c798b596927e5748b8b74bcf110211640c9c8e71e61161745989f26c4089109f1025682b48f89f2728b9432169aa4213e51c1b4b78d313a4d90b12247ce913f28e6045c47b85325e51c4f93608a4490b23e35e4bcb18f741d29) (k 8 19 0x32241cbe90d21e296948949073a4434919073c4908889292423a4364a79612c62cac893f1d21d2919291174848318322e3a49f93e12e34cad14c2746886892323eaa89f8d351c3448391f0e923e41c6892116491a722b55b15b3223069194b0d322e274789434850306c89b12e789210aa8e720c5689f09f2bc5313f2462cd5b21e29e52cc893f1111b24855b40c4346c8e916333a51c858a656c919032424a543091a06246578d32521d24a4b98d314c5849191f2528390f10f3447d0d49686888fa2e22e8185787b41c22cae93920e25c67483939242088538b311623c4848b8a88415c4a3a9e50c83a06488839232862cc42cc190722e4fc531471ce48c8b9072868193e22252c8185b11e2445b8d90ef1b24d8b891f0a740c5b87334cad10320e4dd0f1391e25747797d2a21111643a4811e2a688b8b32462725449984b21627c918a643d350d92fa584a890f25a48d7155455))))
(br 98 (k 7 17 0x4e4a689b2162242685b13e2aa4bcb884fa9a2164bd7d1d24889c8ef1167b8f312125a47c2688f9032cc4d8f334c11222c8325a11caa84592f27e1ec9b02f1110e40387d07a4a48a95105f0d24dc4b88707e12c839160fa2245d08705e41c4487d1ec7489b27c4a4b68f12721741124f939434a98b73cc3a49f903244af) (br 130 (k 8 17 0x6f1b23a4698b316e2421c40b6389161e45990611126a3890715e2426548f85109651c3c86903b2e64cc17a223d8e927c20c8389b10723e5f4888578ef1162f8831363d8b89d24887793922279815c388b23cc778b70799662dc5320e2bc1cc9c87f07f29a4e40d2063a43d8c28398691b23d87f1d24e839853106222ca894ada60c3d8f31d25793e15e2cc3641b8331ee41c4491e488fa1b21663644589b15e418f309b15e4e46c83d859102748f32448d03d91140c5b93513522a3a49f0b22fa3bca191f1362dcd31a23dcad) (br 138 (br 148 (k 7 18 0x13927e22cd49611664d452cd8891a7e4f86992e644584a39351e44083f91a23c2ec2a8790e61fcb585d87f2d6b28fa12e1644f95a0f64cc398b322e14c14c3987f1f45683985315a3bc972360e620c4387f13616c798ad11e1f4bb1320624e45991707f0b69a8b18ad2da4e521275110e916e0e620c971323cc3644c8970831e609c9c87f2350d0fa274114ae8f31356447482989d48458cb98458fa27426c3d8be87b14c198aa3cd9527caf) (k 8 19 0x27ca19392ba27e574c889b9514e42bcae99130a2dc4c88f9212ee50c9193a22b5a4cc1ecbb95f2864ccae9511e651d951511de3445d91f2064e499afa13e20c48903151614ae8ad0d32ba8b88b89730a1645d49099d2f6574a888f30e5d8909752a256b323a4604468ad36421c7887495e40c3bc6c95d28645c50c8bac2888c199530261440cba91f6652106898548c7485121647c81aa2b18bb98323e4dca196722e34c74a8e31e62cbf97b37e5448f8d92fa9ca6a0d126e61cb194b30250ca391b4448f8c88ad0f10af3a56111751cb1a6a1a24fc8189f93520646c46c91b2e47c48cb3b328894318732e47c699433cc74aa2b2969)) (br 42 (k 8 17 0x1b4459170ab917175110e20fa3bd511d2216948488970e623c4d8d32b46645989d0fa2bc4b87305f0fa3644788b2449493e11e3a49489723e2528b88191f22e52c6c82d8970e47393e1b24cc838af21611627e5751747c42c73ac21b2a88479511172bc7391f4849112123e45c5b8e91a256ae22ae47c244a68ad4b4818888ad25227d731032e23654b0e92ae3bc998b3206206579ce2a260c3e9290bb2963c5174dc5bac60fa23c4e89b0e63444f8a8a5a4fca192910325a34c59a3e22240cc7873a964fc41c699032ae39d4323e9082ec69a5a4fc674598f11d216634cab8bb64496a3e52c364838af15a13e03c7b0ad3a52945d391331852869796326e4a41ec4ba3e34c3648184b9034b4d799f26e5751751c31e2dd211de3647485b88f9163bc4fa7224247c47d172729a839c8b97625e45d430a18af23658c7b0bb10222d571cc2ed2313f1a279a220e945c688af0d315e39c42c9993e2b5215c555) (k 8 17 0x15d0973c44e8d909d58c818a891112e23c3e83e9032224e9760af4bcb593f09d1f4a188895123e8190721a45d3909727e0b24e95a0e61e23648b92e0fa2344e95e13a36421c4187d11a274688d91e25786c87d544bb0bb2cc39041a7251c8384b1762b451c9c8ef15a6c8b297d11654443a062a240caf34c45c468698bb47c7384d88d20e579d213a27e4585d176122274569a61025e48324611e2b65d92f1a625d1f04e93f22c1fc319763324ba2232659c4f89739c55cb193f32648c688d32bc34c3182b8630dc578ae97327e1b29c963242c98388bb0a627c4188f22d030e92f24e459d472162aa5c4698e94bc5dc978e729657caa90b48451c8b9111ce41d2912125291a8611e27ca395125e17641c69a3e2bc2cc738aa90728e8b85321a9c82191f25e13a22cbb15e13e2062ec4785b0f2978a68884f9d2344948fa1a92d))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 97)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 122)).2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 92)) :=
(br 87
(br 152
(br 78 (k 8 16 0x17521e1bc918f31762de2ec9ca4a2521bcd096f4549a8b79390de1d46c86c93944491848c378b74e5210d912e2dd351d24a84a86910e2349c93f0790fe55c4392321a29e5b9e62521bc86894a6a8795232a43c9792112121e3022ec7d1529a8978388cb26e4a96114f0b55850d10f0d31763ea6a88844486a6e1cc418f748c9f09189b89b4fc9993d2524a9350f32a21e43a8990954e49aa1a2a42543a9350b25fc4d89127208e13e3cc5313232d3f13b1365cca19ee4f5151112524d45c59b14d2224dc2892f4e40ec9713325e3cca943cdb07f13330621c1f543444418439391069184d8770fa2a47b1350ea0e627c7d0f64c9a227e47c3d9351521a64c8298cb1522ec1f4878a91a22ec4a90ebb83d89925d03) (br 57 (br 148 (k 8 17 0x11107a43c2548f8990ba5b4b51110fa1743c937454929051591150365844d93d43c4f91f20a404a907f33a6ac9f97123e4948892311123e48c832362a61ee26c3ba3653c8f9232ec34cb19112862a491a0214e20c7b93743d3515d21e4dc658b52865ec9a9632a221e9287997321e494b094345425cbf8a726643c4384d9cec8849437afa22a54c3eab22869a9ee27e174b79114bd0d12321a1dc4948a9230ee7b8970658f71a49787b1a68788793526e34c91a023ccdb) (br 141 (k 6 13 0x1f4aa90f0b516325e48c7995121e4c89189b2a64948a93521e6ca1a2f25349aa4222a43c2586f246246a082c8510e243d352a42549792340c25c81887a7a48cd1) (k 8 16 0x7700213c8294f24647c2543b91507758c9992336c4cc4cc8aa8232c6994324a4d48f9054fc2d4a187b1a629c8a8cb23e5844cc91a0a908aa8879632d6ba9350f60f64ccdb242414265233444dcab8b59ce2ec1612fa2a4b5a7e2e8db3cc1f4ac94323e9a83a84a8a90ea9a9234144e44fc4a88b25e7397740d5305d0ea3cc1046585d1644c840ca7932092e487a60455c4d9731a654c999b225a39cb797d2421bca909f10613c2c8279510ba1042c8fa32c1f481921344538d4880ade2e62c95113209f48c5fc4fa224bc879b217329e5349905d724c09510f45492aba8ab8d910348c878f72a29a8739353323cca082eab20f30d2ac84526a3c81f5571413cc4695229e5cc9b9b28a84c8590ee114469390e213622c3b84c8714d4d907d14105232c8d22a54a4a21e2229c87d2c21e44187b1a232c5389c84f85936c992d50d))) (br 43 (k 8 18 0x3592a4949a834c9f21e5a83d1a21361e65bc2792a1745a91507a348a78591b63444849787d694738738f34545c5254e425c9c83e89c92a29c3d16a4c86997124612e24634c998e232cbb21e4e48a9b20db08a53c689351ce8a84c96a1d4791551b627c978972f64e48291f10f1765844e4d108b13f242dd8db09b1321ecd11395845350c36c9c9150db4fc829592a639d3315d2022ba1e8911322224948f9012ba9c855d5907a4d4929010d24e4b08d1222414bb48c2224d44c936242b09a69b8698f30f309b3023cc4926a2d4878911a64c8698530f6344658f222a26a1c4998d11365d90f1a6244799b23a51b0512b25bc919431ee29e438829155c44b8d309509b222868db10d1b6a792325e47c8d9053cc0db4fd1509b13e1dd3326a14e69a1e28246c4fd4316a48c6993540446c919512f643c6989b90f26645412446a4a4d50d2ed29) (br 36 (k 8 18 0xcc85909b364798990ac9e64052d0771363cc54a425cc34c4192d43c3445384d87114e14c6887a08d13d6f1332223cc9707912e3444c84c94e81832c7394325e6c97620656cb782f8712e62c8136919432ecb190f3644c82c9524aaea30240c25c5d9571b28890f2a29a8879391e62c64e46d92f21e4684c89b2722a43488d1741644690313250c54a6a505250a70e227c4a88799509f2de255c91a453c6890f25a494aca7214e3c82c9325a8ae8658bb40ca08d12422ba58c9f8f311a5345b9211a24444846890331e39cb584b8f344595254264b524a12a14c8193f25e1a258d431a643d3546c828878a91110590e24455d2661a687a1a07a1fc5491136c47c888d32ba5441dc2aa362e687a6a14e1a4418bb2c21e62a45d91a15438a4a2c63dc3b96f1332a64b8cb069a0243ca792a2de3c8992d427c9a8bb41529) (k 7 15 0x43c5b93f2a62a64945392f12a2ecf32061ce24a4e52f2ae40c6593327e2665347b9532ae4fc36c3d8794bc775cc27c4c84f93f2a29a84587b2d416a4b92f11a418818bb2723cc908798b70ee17c4c8fe0de34c3b8db25e20c5b92e4aa9e1331e4738d924a2b21f4818bb1529a84b9392d5611352222ec4192f12e2a4d111112107f25e1dc9495225c808a614e1f4888bb0f6798379a127e5049a9292226985d8a931a25c5397126a39d031a28d905)))))
(br 167
(br 72
(k 8 17 0x770de4bc6d9a622e22e5c4bea3e2c68883b40c3145a9111b2418f309f08391636c7d0b23645544f48fa6a1648901127a3648a9062725e4ea935089484951352aa4bc9e91f22a48c799522e84583b0f616c418f30a092126a12a4d4872ae0b61a44395715216a463644848883b454771211125e49d93d0522a46ca0e6589a94318a47c8a9d21161d4818b52644d48082913222e6c95d15d12a1749a88ba426989087b1b622a2652322e2ba6e25a3cc8391f22a45c2f87d0f222e254d909b0be27c3e9050f213e1b4d91ec36c7891f22a4cce91324e80ee124a915327e5c4aa9151522e8cc8a92641164c8bb1964842348c4443783b0fa1745d89511732c4ca0625e414818b590563cbe9a63cd1b)
(br 172
(br 155 (k 7 12 0x2b62ec2ae4fd214042543693524220264d3f1212aa9da2e0ee364ada0e1ee2aa9f93920e2724fc2995545d53222117202ae9551b22aa574808391969f9510db0aa29a4fc9aaba05a1b22b8732ed5748c1dc6d89f27e41d33) (br 120 (k 8 15 0x7b1a610e59c4590720c34c1740c841116418b725c6d8a085b90d116348799b24d87982904a4d44d4658f315422c418531963a82a84581926c3a98a3c8949230ee41cc78658d90f2438ae93518a13e41c6d88b63c14c5b26c7d07522a22c4b83b0b2468b899126a4041486d8771b23e91f13513621c45a2a40c5a9321963143e88a9030d25d88a8b725e47cf32a448cbd9531a62a440469a6a25a4bd0d09940c654468510f324622e48ca94b48f92927a2a2504469170ba2aaf217640caa87506f0fe1cc9190307f09222dd90ea28648c39a0e2c84f9550aa1d5791832464bd0148495) (br 148 (k 8 19 0xf308e1dc658831525744383b84387920c9715d2e24cc9f8a19530aa5752125421ab89612425a89c8629071525945aa663dc2305a8db4e45d84a92d04e1dcb799f27e0cc6d8e6574176809392ba9089788727e45c2e8b709230296897a422769a8c9879a5e45cc507716e2244382d2d50d0f347c48426c41a6a59462a0e6983993316f1162a40b53316f12e4cc6d889116264b51334d47ba7213b5bc908f7404798f60c54044d49693e09f34c4591727e176a9a3e7484b91726a31eb097d21a41c5746c96f0ae25cb994320ebf82a8d30ee26645c971932a650c4fc4b22224250c9f91145c8384b8e70ae9993e16a0f24b895196364164628b512a2dc83917434834e427ca99211a64347b819a2e48cbb15d08b15c548b392328621d0d3cd15) (k 8 18 0x16f32e40c9692f2ee41c584918592f25744bc999234f46897d5c42ce4bc970e726648d1516727a4b4d120e624b98d91d2aa84849a9712068a95d1a236430240cb7a2a5743dd2f45c6d92d4e42547b8751a61ee8a8e92ec7987b93f1572724b84b9733446c8b9a5e57450d112a22de26c4c89512e17622eb093936468a5a1a2504aa90129a5cc7144ed1116a614689512caae89a94d25e4b4b789f27e554d948c7444388b9b213620cb7957202574a0a468a820655d9f1832a650cab8951744e5110f62dc6da764b456c9c97920240cab8d34bc50d071151a69f82ec97aba555234850d))))
(br 182
(br 65 (k 7 14 0x1692823641c44a836aaa6148a8b518d0d24fc972ba246444790952e2534be9153650d06c8da12e1dcae98a07a8289f91721a22c9196a16a69c8289f901076348f210721a4f8b518a4147d0972ba2d48284341fa0e25c5b8b21765349c91508a4348288220e174208378cb13e114731f4954a425c94845041087364248d25e412a6c85b11648cae8871f4484629231e4f10710ea1e42c86886f0f3254be9b248c9d) (br 121 (k 6 11 0x12d4ec9c9332364bc26c3f8cb11b2aa4b49c8e717439c9f21a1524342648087890eb394110d202274a09ce25a5455719691a7e202264788a1933444db) (br 128 (k 6 12 0x22e48c4e4909a21163e83c8b73148a8b511125e48c5b850d112fa2dc9710e3261f44b89ea2a2d4991d222a2dca946c3a4b589916e16a918db3c446c3783c9362864f8888b70ee4b8d316a26529) (br 93 (k 8 22 0xa09210772422749785f12e1f44390d34c485331a23a43c468921206b597d0472860ccc19332068889b89d0e648c25c9ba223c448cd1152484818e961440c5b95331a5ac548e9246ba8908e725a47c5c51709791750d1124614345c6993323e48ca992d155552ca28659c1c44e82d4848d834cb18331162dd2926e5951709c85d12a4dc78a4240d111211212a52345454c8b8332e612a48445d15103242348494e44bc3b8d12820ee22c4b86f45ca99b248c75) (k 8 21 0x8716a16a4b8a91320ee5c46587d4541dc8690326e1e422ca91e21f4c51290926b42e97d20607345ccb07884b066888b722c1fcdb0b58b72f617cd31961a64bc6ca1a08b45c86a7e21a818368550e625cdb1044346983f8cb45c8192f41c9504354309948d112820795a48aa4216e36cc492d11744499890937314be96116a47c4dc9088bae2585154e47503994345c7387393b28632d3f0491213c4594b093717124278a2a699031212c641c8f92f20639c4b09d9a52c65ac8693720e948d12a6534a092f23e40d7d20a0f62dea184b93907634486a661154e4b4a068888a8a907a16c3c83c87d1522e854834486a0e50c818e2458248a92c64fc8183e8791527889d32c3444a8f11162d49948c4a49c897a6e12a4b87897717b2669b8972868890336c9f)))))
(br 192
(br 121 (k 5 10 0x4543995d12d4ec9c8889832ae99899a362ba4b4948ae92d2722d50d36c8291f) (br 65 (k 7 15 0x1b41d8493644b82c90112e5b8d11962221b2444ae9050ec4b9231361bc710952ca5545a8970971cc890b50b703f16e48d0708b2248092a7885a8490e20d24ec8883496ac486d0b522a4cca98f105d08a4543da524b87893521a3441a47887f32c4d4aa8d1136389b212a4a446a0a20822c9f11a0b44d8434710a212a444658d1116574591cc1ec8692d2064d4ae8873c47d03b0e21444a88d0b21f49d) (br 93 (k 8 14 0xa92723e9211172865c45b8a892148d571031961ce258b706caaa91a824a427c1d90d0772ce0d25b87145cbe9a63a44dc8191b23e2820b25f491a1a6441c5214a40b24e87d4e448c3b88b0de25c4689191123668891955434d91d28a8789390f12721a44596e50c889231532d648c5ba2a0e650ca9923554444998a088948c4e9a22822d28aa062a88b8732f254c54c789b24e41442c9911ee27254cd34a421c9488d2064e81cc891832a64a55d1f535) (br 79 (k 8 16 0x1323061385a8231d20a4548d917458c7890308e2d5110732665fca091720e5acb790328606665a4613a1cc829a621a40c5a9b6222274a08d32464541c44e8951a612480a6a22257480971246455171b613a3444d84d8cb2542e84446d84b05641c730f632c4e8b29c82891128627247c8889d3441ec45888a728b9b22821ec254bf95504e12c6d911246788998ae448aa0e717440c4e8f11968883b89911550424a4636c0fe1ec9b0ee254730b392d2864ed2909609cbe85a92136c8f90534c69) (k 8 15 0xb50da0a615c238b72544cc818d313a3b8698431ec11c4e82f0ee3483692d16e36c6987b05a0821f4659030f62b8628d316a2487e11625c4690d13a1dc549551a20ee2753536444410cab8838e23a4254138db0961bc348771124b8e62424d43b9031964446884a9b64e8aa2222ba8b91f11746c5bcb58f127a4ec9691f236b98ab8f12225bc8a834874a528b8bea36a185b93b2ce4d42090d0732ce1dc2484aa6a12e1a43e85b0f65ba2e2aa3c41049ca6a1f44d49492d0fa86834a426d9a61962649e92d21a4548891b1ce8185489922250c9a8548712f22658322a4a465a4680905)))))
(br 202 (br 42 (k 8 22 0x398a08773c43c43b91b2224b86593a3645442b97913a1cc8a8d115136432c8f9712864ec838a1afe45d2916f09a8f66641384b072398b892126a2424ec9e93513a8a9a60473c4a889d19681ad616113a5a4a8a2a4dcb795d2a63c4839031a25057d08b0f650c998cb20613326e40d15282bf8a18d927eaaa2228640cdb27c1bc1c9411151414a4b72aa444444bc8a8889092665290712a62344d9b29a8a189d2a64bcd108da223448a94113a819763a447cdd96f2363448a83d89558c2421bc7496b27a4d49513e0730964d4c983b86910e46c3796e4a89f4a455c4dc9d929484969b66989091b26a5748aa861b645c4b91b19681a0213d2a28a8e70ba5044a4db25e46cf3) (br 62 (k 8 17 0x9b9330952023149f93b4a48289487722a2a43c5031a24142ce948e92e25544b53f2a240c688bab585448f937454a086c96128226494a1a0f623e4a43d94120cc189d92f50d1707b11b50cc188334481a2226e434998b09872a25c5290e93124dc399294042246888b20645c189150b22d4751063122a49b9532a244461c41a52ae89d07922222441a0a9a88d9350ae17622c2c86d12a2650d0bb20246c8b8e92a46896e2ba4a4818c488915d4a481a1a1521cc3a90345cdb) (k 8 19 0x4cc1dc4b116364688731ce0d950cc1a22115434788d10f120632cae8b7254504504908d94341d89691f24222cf15548312f1212e22c64f4628952fe3a4b3a5239c9790312f29a39c4b5ac50cb58cb12d1ec4489492d5fc5049faaa8893e0372a68b8e91a22525342dd171a24f56b2065f44a450d171a240d111332224dc9e86d28221c4b84393a20d150f108b1a2444b71d4bb04d95240c4389f2221160ecb98770e25ac4c8e90e90e61882c8bb16e5492a09b90d0f24553f31257444a223c45049e93705a4449796e3aa0216a254829432024b46994115246c444ba92d3064bd0d3cc4b4888909292820a650d112064f87891715224245c9e8ea8084a5113ccdb))) (br 62 (br 222 (k 8 18 0x6244c8228da2d44b45b95254c13e5486f22222c6d86d16a4346285ab12948b09d52b64544192d25e4a44e4979292c61bd073c44044bd4130a584a89693124b4b28a089d3a488878915176948521110f29c96903126c4a85d8db3a45049191554c1c45b8e92744041cc2c87b25a4bca093e22e6da522a89c92d2ca27420d2909d1652ea8b8a94fc48c4e85d344246b8929434d91532824d41069aa528288a9172d23c44cc9792d2ca444749762ca4bc8f92d404948888b73cd1b) (k 8 17 0x9d90d13721a315331e222a58c4188097122220d0d2822748285749c8d934c82a6e8b881886957444798d32664dd2f13513e36c6ed0120a2ec66c8693f07e32c6d9410f621a83ac61d236d3316b0f6504838b726a4cc831111b64cc8292f3cd29115112264344828e629a4049a9414344d4a09e21ce14c6593517645c869411b694a460f61744e8991524042a4bd8551554557109d132888798bb4a468a3e1b23c4454b197b44434c9988b2064bcbb14d2ba34d010a92824bc5b9e64a51b)) (k 8 18 0x10d24236c0f63984b95529a504829a64f9031292824fc4f897276418b895d2665ecb39032525d8a091523627c9f9e611121a36c5da5216a414ae9712aa9096961436cb98d31112ba4552307716a34c7889d22a32c629031031b63aa7224614c3b9831a62064b89513a5d89083b8e615c8892327c4bc8a92328232c298379112465044915d2463644ba1a16a1144a89c929174f120d1708b20610c4389d13222e40c3787f10e344459760a6224698cb2d64f83988d92f0ee4550d11136cf30229b2574799050b522e6244a86987b0e26c95d20a4f9061d89791124615c798991d226e4344bd7d1e2ba8b48f110d26e3d8d31d4a08908791323a5151111e2434ae93d22ab288d9232521164543993f24646c9512327c8198a8080b44c93632c1d88d9651e64e45d13a1e62ec164798bb504951552ba4f49c98a414a9)))))))
(br 134
(br 172 (br 121 (k 6 12 0x224b292512134c538870ee55c454c28892c22422b65d44b5552545a8948992aa8a92e1122a24bc96aae1f8b695725eaea7e09e29c908ab97112c1c89f8892c22d49709962412d5d1291365bd7339c55d0f) (br 135 (k 6 13 0xb193f2ae5844e4ab9ee5949b95b1392aa254ab8d34bca884a8d12a29689a8d31632fe41cb9935254b2a522ae4a515) (br 128 (k 6 11 0x3dcc180fac62caab93727e13f2e69a95548c4fc3d8d326e3dd291574bc2343a92f20636c2d585484254918e71ee26a3b8264918f7242a195526d15) (k 8 20 0x1c46c95d22c688770891361ec3b94e22a1b2a18772b62466592a05d4a4188a91b22d46d87513f2a634c744b6906252164b998d2da484e71b61d51522245c968a18d31295fc5858107522ecea6a5349787b99f1963144fcb50c5484888d101511a41b0a9c8699731a241c9791724a48c5040d4f1152605651413dc1d478a2aaa87393f1b234491868a2e22e8893712125236c9b84393758c4a4d3206a184495f2ce4dc4d4d12e6bf8699412ca5549ca5e18a2541c93524640d0712d2de554c793f12e12caf8b195539c364c29554dc58c9495f24239c4b9372a240d4309735e60c8a9371a63457f08ab063dcb690341c40c9f8f712a978ba1115041f4948594541cc388db2064a8b52642d43687d2aa45416c9b8ba4a458c9b8731a62e6978964d44e4aa87d444818f62524dcaf8b3a7e0cc8b96f32c9f)))) (br 62 (k 8 18 0x4a9150761144f82920e5444e8788f22a21e47990124a4498116a2c650cc19611ee5c48a88883689536a625bd2e61d4b685d4b4998a091107e2d4b89a530a97888aba4953907990f36c4dd230f304a5b8538c39512e28aa6a07141c458b70ae26c35e694ca8a70d69a96d1b44e92a10629c4c93913e2752509d10710e1ed352da0b4538892d52913928240c4e52507988d0ba5b48aa524a88085927243c94a6a5488a9712ba43c4d9171e2494b09512aa1d4a688b80a9510724f95548c5544a985444d9) (br 182 (k 7 17 0x12a454534a095d2fa2ce5047b95d27e63cbe94d266aa9851012664b4b522a9c86289f81da723cc968ee20c4b499a0e26c315610b713904a2e88898a1325a85a1061644c895092314411732c21e44d8b513280a522461748a95505d272554952a44bc6897d0de45cb289497d2222522092a1ce45cae955454d9) (k 8 15 0x12e544878f324a4b42e87b15729a3dc8a9511114b4999254e44dc7b90f22a2343148a93620e544148492824a8b18291e64ea521e21ecba9612ca3149284aa521e6a095213a2545cc6886b0f65545915b43cd90991ee454b290113a1243c88b911282454aa9252c29c89191524a5c4d90b512a4948a88a9252caa0a520b227cb283d35a2742e9521e643c2c87b07a5048085d03d3524042d4ae84920226c7112a1e64ea5205a174be83b8892c2615212aa404a69114e44e4798c513a2dc504952a4574b894d06d12a4cd7d14d2aa91911365811612225742e22d4db2224f8539112c263c5b8e73cc45496a1e2ba484c08c52c21e41e96540445c7984e8952022824c8d11126d81e9412aa4042489d0f288b1213e3cca90f12c25543a84a955444d965469))))
(br 120 (br 129 (k 6 11 0xee4bca196d13916d2d65fd3f584594a888b97124a594a890683897a7a2864d50f03588365c448b192d24a6ec7709d1528391127a22250d2f1ec43c9191720e2249282d10707b1ac7d12225c99) (br 131 (k 5 11 0x43c5489113e5cc48c5b899115282534a993e2825647708b22a4e4aa89b2544b4a908a92a2a49caae8b92f) (br 139 (k 8 16 0x11f24a56ca98830830c51062999326a3d83588b18a20c8796e4bc554ab9630ee0a63984d5552ca698a08a924a4e52318316f22247c9094d2ca69953286cb91223e0ee13e5347b086c384a94308607c4f86b0e6b18ca9231b64bcb5a7e5bc87ae628227c919432225649a92126e16e4bca19232720ee36c4f88d574104c09714d443ca95942ba4e429a864fc5b95725e48cb692118b2469ba0226e5cca996d5bc9b1232725542a46995727e6cc5642a87916e1d5714d45a8ba8b524a2444449193e16a6d8a95bc3a4404a921e4e45c5355942444190f56d61) (k 7 13 0xf324634c4d8b99a92ca574aa90145458c699912ae584aaa220d214c6987b0912aa246364949361225553d45464cc389a8911b2b1943115555114dc50c36c908c530650d112e64f4549254bc59c5b92922227a4452111124254cd30e91972da202444449e63b8b59235cd3f47c4a48a93f26a58454c4d47723e5acab8870f6b189a89736e1ed7309713e2a48f9112521ecf310650d0f)))) (br 148 (k 8 17 0x2a612caea4a266504b692324a454a910711227e47ccb1a62221246989d20c34c88a021a64cc4195322a8781cc7b09b12a6991515d20234ca18a1a2aca8839150f21c45a8cb09a2e61242b8d912e2e8698730491745556441cb893f2c647c8787b143444ae89d1d23e93e20208a1f42194e2743d84f90f2e2275152a53510126a2d4798b893f09527e9c8f34543a4548f722a25d0f36c0e61bc9f9a629c5ac738c3a8656c9f9391632ba1ee34c1927eaca6a5b425c538290b21e44f8d48290b21e44f819564b505a1521e44a98a2864cc27c9f93758cc68be95d27e2d49a9434e44fcf344439c2b8831e60a43b85945521) (br 78 (k 7 13 0x5510e0f61f41f4990f23a83889912e41c8b87b27c878830d1136244b08a695b2a6584970db1a22a65844fa2e20d6902d2a52106f0f21649a8d11432de4d5391321432de45d392064d45544447c8392f2e22c21bc9196f4fca983789545c9282545521e245350f321e4d4a936426c5b8950a632c3989f1061062a42592f4fc2728b9652824f48a92536ce9) (k 8 15 0x4a9610e74fc689031e624a0c4b48d14844e427d2121e1b29788a921206738f3121234391632aa16c254819ce43c6f0e7206584748d91a2be887b1e27a494909034d455c978f715725e878f336c454a995d22e504ac89193536441c8b87712a36c3d8439a64bcb786d9ee4f8504a18aaa2a8b92d0db22a34c3d8a9312908c9a3e2822a44c94348c97a0218929a61480a5a2c68889ea2a47c12ed08d32a647ccea6a878c99152a647c574c98ae93555c7baaa26a36c8a8e922e0f647c4d51525a55c909a616f1eeaca468088b93511125e11626cb0886a18ae87711536c6c93534d0f15d37)))))))
(br 152
(br 77
(br 130 (k 6 10 0x9b93f2463447d1152661e6a99521d25c4978ef2422a64b8399a10fa204479212a4e713f266114698b326a1e44fc99a8634511) (br 138 (br 136 (k 7 13 0x1372ea46c4e8730492aa5f43e8b313a408b788333650c4e9a21b22444b89d09d28e50cd10952e626e3b8d12ae6daf62ec34c8d8971692361e4d11b6ae84a4b5a7e5bca395d2b27785d8d09812ba5849e8833644e84e8fa40535) (k 8 17 0x51c9d1a643c2750d17754c5bcb1a6e09f0fa2548695243c9b8b713f2750b1391a65c44e94115910e53c5baa67984b8998db2a65485492a1f44e83c88b10f1e622c9713a1f5a915913e1f43d1432b225c4a89f2b5290b309d26a2ccd312e2a44dc4b8f742c43c1484b12e0ba2049e9291a6a38b73cc5b09b87d10e4844e891152b584e93323c5049f89fa52484a99e62dc34c25c6d94726e1ec4e891152b58909531b651c4089d152798b72547715910221a54d1b21e2822544e9534ec504ac8a926e54c9f89a8971dcdb55c42c9b8693361248093912e5649f93b13f08f0d4408251de4849a9372364a4244408790691e69d8991f43cc2e89a86f1cc4c92a549ce0f62665d89f1060fe22c3c91b0aa0b61bca388a3e8c588321e468ae94307f04e4f8b32b452ca385492e26a9b886a367385d9611a254c8684ba6615a25c4790d4fc52c5d9292664353706f2fe50c25a1e858779473ccd9)) (br 146 (k 7 15 0x2b21dc738bb0e72769c92d0ab93a39c6909a96355c3d8a892d2ba58c948611f44e9393644c8408251591e66345d25a4e44e95210d1e6a086c9431ce2b4a8a6a4a51b13b2aa2eca589094316648ca5ade1321e68684e8971762a42993b4d4348db4dc5749d9211765452f42c274598a925e3cc858978572364a48689d1529a8978b99b21a4b788328e34cb194355c29c9b90b4b50f) (br 154 (k 7 13 0x878db2425648684c9a11d28095127a51c29c698e909d15242c5b8ee48491a7625242c4188d92e4848687911b17613e2282091b2523e89491b1221cc952a4e710d10d4a48d8aba4609520c4c92f09912f24639a1623c23d0d5643dcd491b1321cc4e85109a27c489526c8869291572c25743cb422ae25cdb0d30ba1e4458910ea4c8948bb1323e8568408aa2443e8bb11e4343a89540511) (br 170 (k 7 17 0x9912f3bc9f94d1771ee04f13a9197d0de4bc549de54c9f9b239c54d2d0f71ce4b50b0d925a5849f9372f65748da1e0ae274bd8db27e27e36c550731b61de1a49d2541e44e9021761542042aac24048daba888978738551a6ac93915729a564791592a521) (k 8 19 0x13a27e404a917d3525c44e8d204e4cc379b22a629cae9ce1765c44e8d94b42ec7b89d8ba2dc4ec5486f1b23984193a36c3dcb8a5a8588684b8a913a4f52913b16f56485a5a5344fc6d8b70a95ac9e88684310697957159216544a6a5a3b84cca18994345fc6f25a3cc689b2878c794d10d132738d914116e4cd2d46c2528d89125a23625c3983da1a6c83cc878733645b529274124458732651105713a42c34d5926621a40437952535210d117648c8886889f222b48349691a23c8ab8530f643cb88798f746c3983f89717610c4587d21eae92315d1ee5bc3f8b313e236b689713a2de574b889d12e43d5711e1cc2cc3189f0e63da1a6c8a59323a448c888d910f2023dc57152484174a68d90de1765b85492148c88a360570e6084138d30de25c8789f10f0e60947b36446c9907a27e42c398bb2a50d1110d11de1cc9183890f434d911b3a45c4be8d92a49d25575))))))
(br 86 (k 7 13 0x13a2045d8e91b223e4448786d91e46c4e88793515d36d551544d42591120636c4e971102485150d914140c34c418512de32a39c809a554c444db155272908a091b40d7d10f13a20c7493b2022463648785956535254364ac8572362b28a881494484ab91524a2cc739111d21e505) (br 158 (k 8 15 0xd925e4145d8b31b6484918818d48772765c4978db27ea389707429c2220a4b522a348db1664d4748879152a42a4ab82f1352423a89a9231524e49096a47ac21b63cc858d927629e4ec4d48a9055dc4149aaae8f86d8f329a4e5210bb2a241445a460db10245a8ea98378db28e20a2888a90521648ca3a864b49a89c88121e2cc2888a90f2ae4849c8e9102a18d6a5ab084083f90345451c8195717687923242b793a27e4d44095d05f21e364a094d1552de4051126a9788a8993cc4d44d4a748d1b) (br 59 (br 76 (k 5 7 0x1b511a25c4e8a989d1331ec398832d44dc5991b13a1f475) (k 8 19 0x15234c468778a914e2cc348db55c1cc7b97327e978a68b325a4e91b06f24a46c8294722204306b2543e8692a44e86148c8a8a996328e39d0307513a53cf309190e25cb794714f2c64b48882591b28e48d0310c0988f92f26646c5dc4b961484b988729e7997618c22c819051e645440c7d0970b51848890326a27c3187d254730819252224d49d1020a23a4249211023a8a92cc40c3c93512e564db23c0aa40cb1840ca90ea2d48b05722a4146d9ee47840c6d96a4948a93511a34c4185a91113e43c929152c63dc478d2584598969d225a549020aa2d4218f713e204598b790511a9093527425c748f726a2d51b1ec54cc387f1764044e90326e20255c458c389d3161fc4096f2ae81a462a6274798b326640d1513f206164ae8811764d51115346c36c254b893a4d440c9faa613f2aa58cab90f4d48193346d730b51022064948a87d13a9a85648a9552725a8bb48407d48c9d96a234a9584cb)) (k 8 15 0x57c4093908b24618c9f13216a27c9f86311646c8295240c2a4919b61ee46c818e713e34c39c779032ec7d0f72c22748d9030bb13a22c3189f10e2a8ae87b91508e4e8e72063a82b87d1528296611618c4086908b2641f44ea2a17622c3520a4188888113a46c6d9030f713515241491a6e40c408d309926a222ab8f72741744c8a91d23dd1b2cc42c55515111102124738833bc819762b247c6992f25a4dc8891b25c3bc828db2764b440c8d89d3649c82cc458811f44682486a26e5c42d8db17625c3f83588d93722a43c3994e2eccb2d4a958441)))))
(br 105
(br 136 (k 7 13 0x26e1374549a95d4a48689490d2b25bcb68b7a2e22aa189a9292de4553712913aa38778b7a6e2025541b89f27e26e5bc9cafe8b87789f092275476cc5314121a0ea2048089fa8e968b0937272454879474a4ae8ef175484998d217d21aaa9290f12524849f90d3152f) (br 108 (k 5 10 0x27e12d2f1e60f62ccc992526e50c79a2a3bc27c8782597111a2549c9251c40ea409254bd0d) (br 59 (k 7 15 0xe23cc6d9370f624a4dc79a42404ab8ef159252314aa9572c24943d89d0ea13a38a1a1d23cc8a88aa528789295316f29e7890d2024844849b90d5ac54c25c810ba3da2e13e4dc808e913a3cc3d8ab9732aa3a49c89487b102274b99552729a93f43c778ab96f31654c9e96b1692829ba2e0e227c1ed0116b45cab8f327a9083883a84f8e21ec4943495) (br 38 (k 6 10 0x9c8b289926a7889b8692424b479a022422021d462a728684c96943c1244089f2965a42d93524a18a53c9a862a0251c22d0f60529) (k 8 16 0x2a6174564a090229e4e4928b895527257440aca7892117d2863cc8b8db2ca55462a023263c4aa9431d21e227caa95929e9f901137137052948f348450c4f89d2c61d2a996f0810aa4853745d151212aa1d40c5704b09254a4411392ba5f4a687b3124b44dc4a8f74a48ba02302554808751e24e41e87b2241cc654da8752aa1e87d13a38a1a1324e48b8b09012867491526618a54cb296122a94a1e2424fc9c9351e25bc5a4b7880a1e61d711de27e0dc3c9392de1cc4e86f14c4841e9392024341244c8ef06e788b790d0ad13a0b84087102e20c5f06e11c4f8a63064849c8790e61fad628e06e39892ade3424f43492554c27a1e84090d272484808d22b83984e8921c45f14eab85690110e1ee58ca393915a43c2042984b07e4f8ef166b5a5231255c4849490e4048a90f28e7989e939242272868aaa1e2422a8ac90d25212d254bc5b)))))
(br 123 (k 8 16 0x12f0fa2546d84a96d2e24fc9290b2b45850f1de5045b45f450c9ca6a56883122908978950f20a4d114f1552e2b08951de5f4949d222e1d4b591511e3448789106920c404978d112522a1b4db22e24a4a422436d951229689a39d4312d216564488d121e9992e2424d44792913726a12d150692543143697125e1dc3483d0691e49f16126a4dc4a92226a314978951223a44a53343ca90e72ca2549a8b7a1e4dc50cc290f15921643cb18e94d4a09074a41d43987b09e5949484fa6a4fc77a4a2b250c39a5e48cd9) (br 135 (k 8 15 0x839371112de8b89ea5e35e55c4e49e90d09e979150690ee3d8b71e64cc4f52925c2864dd852aa584244399661a44dcb79153449f90d07127e12e259114bcd90f32864349b8ab94345c4f4b08c522a948454689171a41e8f24bc4d48097125228624894849114168811293152d1571e63c48a9612529f9521e20de3a46d9111cc8a86c92925e4447483a93522a1bc4a8e22dc7d0f12224e41cc8aa2e22a9f88a929434691711e24f48a8ad26a4442ccd92449d) (br 75 (k 8 18 0x5d49b9253c44e88690b4b44e4268f126e1e48b935112565111ce22a494739b209e6ac4581e91e5bc9b84593714c3c44586c93a41b062424944348a9513022453910b22e5687888325e27296a02a98888d125e3bc2a827495272909153cc4d44a9151522da3888f0ea1292724bc5d20c42c9091710636cad0a915a23c911152520e24bc94ace5842a8b695925eaa89116b2c213cc79470aa245253cc4443a8f122a4045489792922ab68a71152224888692f22ea98a08db0aa4048892d2da244979e6b9a7e1b229ac39110d922250448a7e5d41543c96d10d0de4d4d90830ea3c4859151b2b784a0f3216948d12422252d11527222a6c88aa7a554929475644546d88a88f25a2589680d244a94cc1d43c8949522446c83887b2ea2746caa611642c7789693a2a5331152a64948589482d0f24e90120d4b) (k 8 17 0x1a4569a924a484419151d213a5848a9252442543a48a8418e223c9d09125e254a91dc3cc4c87b2ae2446c94e0ee27c5489489d0aa9a8ad41c14c9a90d0d24544a86287d10e1cc1cc0a2398a70fd7f27c54c38899092202484e70ee7984a9220ba2646d91e09f45c4a8771013162465848587323c928771e659c913c40e254cf3141272494aa9ce51cab8a39574444d4ab95525a8589c9631572c6c9a1a29c479b21b222a9c94715311e15c3888a9471ce36c5111a7986c8e70de1dc83121092254798d92449d19f21a5cc7794713a1224a8a69152a61d24e8b39571dc570731b2538348ef28e09a0fa9c9e65b84a8752a251c9c89d1521e2274408e928e9aa0e9989b83993742c888254909ce51c539523c4364908a920212a26e6c87eab83e9010ea1cc9989987322239c3d19f0e639c6923c36ca993509d20c999251b2838b752c8b)))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 122 closedC1_1 (br 137 closedC1_2 (br 102 closedC1_3 (br 97 closedC1_4 (br 92 closedC1_5 closedC1_6)))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 88)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 103))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 102), rootC2.2) :=
(br 108
(br 97 (k 7 13 0x9886f26a146264438a70ec2489a93d0de58ca98e61fc236438912561fc3a902262222454989352449e92523c40c2848111e29c578958932222bc83a368b88309b17621c4881a84f1422ca565250972b224c3f8ba2444c8751b441c959170911321d48b9654fc4fd1b13124a565511dc4ac4992515124aac9024450d) (br 87 (k 8 17 0x8308324c508958a12be58c5d8931744d87513224a564b189b20e4dc8891b2462ec3a89a8512464dc258931070ea2e83a8ae3cc1263885d46c58c499232221d50d1530ea4ca5624a4d40fd2b2361d4ac89314f14241c9197624a79a2e4584c84c9310ba4d4938a88872c25b4929310ec26c4c8591251b0931162362343aac211a1542ca7a26c8f0bb1e645c9c9724ec22c4d92314f13641893176869de0590e24789b0e62624e50d26e12646cb2a5627621c8a88d1272469c84da5645d350a726a4dc4687d414a9) (k 8 17 0x28c4784791f236b195921a14623c8f89b91123e535312b21f93b1031268b88187321a22c1f93b22e26e4ec5c95a28c4511b0e62b224d1712b26e9d88d8910ae1cca312327a51c8890d1224dc369322225b498824a6e5688b95527a1321e4ad23d150ad22e2e4818838410b22e445d5b25e40d3b13520698941236928478a30931361bc2484717205a3c88f0d2568aa1521064c93917223d0509723e23e8d8a88a32ba1644583f89314224a5185d2044943694d2e24142e8594a8a6a4152f46c414b940c1fc3783b90221c5684083f9220ae6644086f2ea508ad4dc5c8b795f11a28445a3625d1711724e26c49c9b87f23e45c459022e4a88285271265b45b5510f332298856893146544988de8d9de22e454989072aa4e4a5850ac6272454ac931174518918a330644498aa226249ca39592864e49b92509312e8b9de26249cca9712723bc8b94f12eb78388a11363f88896d2ca5552f434bb)))
(br 136
(br 92 (k 6 14 0x9a9632b2484a88c508708e53cbb11e22e26651d0316e10e25c8b8b73146d06f22e46cab8310aa6248289a8f3135434b70f24fc810a31067a94d) (br 64 (k 6 14 0x5e42cae8b097d18a5754109715a45d3513f2de4dc57cdb19645c7914615a22c4395310645c4b94708b9211b6a9a2a43425cc50711062ec608a38b525cb188a92116a488ad1a418c8b9030912d42a90d1e559) (br 141 (k 6 11 0x18624c579311314343cd171ea26222c5788188b15e3d48aa2e22e4fc988da15b544ba8b52628688194d26216a5046292f26286af24c921) (k 8 15 0x3f8469762444d8cb1792b224c0f4498910b25d89e88fa2e4d43c9964588592b0754cc48cb190b2564cda710b2464cc9f94f0f2a686589357cdb19722e30d030c112258c4d88727e256242999631262ec4cc8f86f0b21e4cb14e458a30430d622ca9857a6624c10c15498a66b1899a566d8579590ee28c6da061e627a348148f31eada9050f51054852b1392961fcb793f15e8b85094714626c488a7256818a69311362b44cd2b36c574dc53c5647aa6629c8f93d1352724dc9e8b229632c3b8972ae3ad172de0ad22e1e4b1921246618a315e818ac8832d20b622e458971465688b8ad8714dc9883b9212864c4a78ea5749aa726d91e096216be84512b242798bb32a2a2484ca84c94b2ba544959610d2ba8ea28e2c61969f8af12f256caa825844fc5784c93f29e95aa2484c50389793143cc35947256a88a091725eac8795944acca9174d50d))))
(br 156
(br 92 (k 6 13 0x5d2423cc8b94715f2de56ca89812e24ed252aa24a56ca193f25e5e49394722e9a8488a71764343c93f2ca51c9191723e544ef) (k 8 19 0x2c641c9f8498bb1b62b244aaa32eb092514f1b620eb1a661d653c658f34f45044585d22e176a78db2463ac9996d2b247c49c7794120e45453d991270fe48c8b9812bc9f96d2b247c5725e4f5371592fa674ab94b29e4ec928bf95f20e53c9d8aca4aa99610a7981504b6a6e2a655c4ecb7a4a53c9b837943126494a7857a6e24432d534144d4b095924616e25c518af2a4a687741d3315326648c5a9250b1aa61154d4f44dc45a3e4783e8db07716d53c9f8e22e653c578c50ea4482e94229e604438a31811c450a6e3b22dc50a5658483a1a2e632ca78a7ab22b2798a38db31e5bc9085bcd9987564ad8ad4ec8f26e17663c999252e24bca796127e1cc9384793714f15e5cd332c290845a5682826ca78af2d62dc6d8ab8db2fa57c4996d4ad1524a1b61dc3dcbfb2e31a1f4d696d044b992533a4dc9392f5650d24647d31))
(br 144 (br 92 (k 7 14 0x40cab91b2f220621cab8630d41fc9791f24e9282183111240c77a0a3d440ca888f0ba58c628f510325e42c9991f27e23caa9064aca70aa0da25c3187a95f11e79882a562565449a8c50b21b4ef1d61fc8696e146434aa8f31353bca689a8a111a1c42c86d0e628c41a6645caf) (br 84 (k 8 20 0x828c52d212c9e8f52461c4658db0db26c4385b8a310e3148289b2044ccac94120641c5bc83a0a47c8f13d23e414448f518a2ae5047a8c520ad498946c584988c54344f46d8cb13510e3148290214e2bc4b91508b1828291f23c4f4dc98113d23e3144d11a27a48c2987705a32c408731362246288f9832d64bc919411f5a946c5050d55436c4389313628c8284daa61ea1743d4cb20422e18ca70a720e32d3323e41432c4ec65a664144323c4fc4ed1514650462a1a0a21bc3d4a720a2f232c5a9a720a4fca595347c62a364888289390510625c4991e4348d88693f1151064788a90547ccb13615321aa09272624ec224828f54cca195e798a091f25e4f4919152c242c5849bad24352b) (br 172 (k 8 13 0x1866045387d10211e4949a86a18625c5396a21a45c918a712e30ca698a0da11e22c2e86d0d44342f87f10229cb51a4196478570924346085d146448408592622c241c8f0538a32c28a9314342a621c8111523c60c4392724a50c97a1a535551512c62bc2344084518a3d55314f28641c9892f43440c3990b1024344d436a2a26a228f51a57120c54c8f8b095323c4549190b4349b83988f0922044489993711247c47926658479270e63d45190d09711e349611366187786d1892e616426d3b2620e24955125e869172bcf312f05922c25c2c844963133584b502a408398572663cc8b91f4dc2d49b95522a16a4492f434bb) (k 8 20 0x27646ca090d09b1461965848f90723c4d51b2441249e8578491463990311516a494c19172be4090d2ec5f49b9250b72828294d3cc50c5a9032163d48b94118a19620a584d39832d65049e99518a3d51b20c14e0f4298a30a266d3528242c1dd1711736c36c8b90b2442bc9f9412be2823990b1b641aaa1165545a8f522e1ccbb0b5a0a2de5852716a3d4f312518a86af24ac3045788325636c818751e62aa58cc08a139a5f4da9511b62dc9a9250c522a0ea9aac24081cc2486d15e41cbb2564ec79a6e29a1462bcf323c4dcbe8f3137494aa96126a13f24e4ec959891e6b09411412563ccc4a6e9e84b88111e176b78a726e8f8b18b726a36c6589aac24fc304a587f1b64fc4b8e629d0b1a569)))) (br 160 (k 8 15 0x12f24e23c205250452fa6b43695d5648d85b92b1b63d48190b0db2b245d1520a0ba5f4b28f50ea415ad11b1de28c6d9530ef2d2828498816b46d12b18a42c8d88b9891de1b505574890a70a7414d687d12211492892ae24c89e90b2461f42684487d1062dc65877a0a7985393d11b54cbe8491b62dcb0937102959521de3d4928818ad25636c6d17d2364fc368f30fa0ea309590f3494958914345f45d4b486589b3cc4887d6749e89589121a0da9e94721623621c959472be229154d449c9b8912568295253531) (br 92 (k 5 12 0x2364d44090528e2b64cc9590308e53c2291f20a7790b0bb28e4ac1344509109127e40c9b4950d) (br 84 (k 7 15 0x1231b62644b91f19626a4fca991f09b26a28d1510e40c810f526a2349191f23c23e2ae57c8f9a71570d5554d48aa362764550d0490a221c23ca789311f21a23c3b94e36cb517d33a565151a924646c42c9d8db4d4f52444ec2888709b0e65849a8af14e6a4919030f713d4d4af93322a54d1b5c52b0b72764cca389b14648c858cb11e22aac90d3cc2449b9d51024d43688d15347c4d5271694ad05) (k 8 16 0x28e2a253482a0642c6d8499b510b28eb88f343420ca396126e1347a86587790322a675610ef5bd050ef2ba4944956f26ab8ad221a6747a91f09b10223c3b93d2c206a1747791511e9294d1eaa386d88121a1354343686a488c694f2c222a868f53cc5685687994f3bc2bc918a717649c92a0642c555371471e64fc92a1a21643404e29d0b1dc9e91f15a268f5165591052064ac8d83992b1b646c6d12b1e640c15e22c228ef1e68a92f23c48c77a3642d7116335a5f42291523629e1e4309ad23616479b125e4928bf8579573cc928912ea2d55943499))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).1 (Nat.shiftLeft 1 101), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).2) :=
(br 122
(br 136 (k 8 17 0x1d652ca38798e62464e91b22e2aa52c9f8db2621769a9210f322a4c4a390b1d646c8b8f2b48810bb1414dc53c9ea4216a6d9471174d422e36c8f26a15f1769095522e8daf230a2864fcb796729e5544dc5da2a9095d0bb4d485ad24484dd2116645c23c2048b0e67585848315a5184595122a45c9e96a2464ccaf8c984945c4f8b32ed5908a8930be21c6194b4fc409350490d22c29f94b22c45c9094746c52c9f91526e1a43c8e61664d49f89f91645ceb16f2be2744989f23629e5984f95f1d65bca591b45c9a9472ec23c3b8b326a27c2cc9a95a13e5d94611650c9e91522e2362742f9172eca38db2d529) (br 152 (k 7 12 0xf71270a92e2164949462d4db1271522525da6a0730a72a52916a30496a7e25222cab94b1ee24e2444f8a316a6d84a8751223cc9b8518ad16a9489f4fc58cab8912fa2d25647313f3cc939374851504793f0fa4f4a90f25445c52315a11e29c9fa525351b) (br 96 (k 7 13 0x5d95126613e2ec998f34542ec9e9692f25642c84509d31216a254b0ab28a891a0e2468dae224406f27e3ad3713e23c5fcaa9025c44ea2e1261a43cc8112212628c3489f1e62453709513e1a44491e2752115510242cad9252cd41) (k 8 18 0x858f314e3224f4938a91271526bcb694120e4945388b2047593e2a61cc3dc2a53f454b323627e0e69387b95a46c7585699315248c2e86f2ec20c839592be2ec9f45c23c4f9252e213e4a8228831861cca31520fa2a44a8b713a11515249ca311e4f8ad42c1cc1cca914e2b44fc399468391716a6d85d9510eb15ad794b1ad2b26bc8d95f58c1d4568a329d350798e21e6254892aa29e48cb093f5c455447941176ac89d8551861761ad371e69484e8a593f2de57cf303e95214e24c8b27c4882349a879112504912527b89189315d07e3b89489326e15c6f1231264f9768b84e8918a358c48c5183f2665cc3f95f2a20d69b8af895274bb0bb26a2a4288791062049f1711022749141c1166649f95124450c9bac61512d23dd5f0de45cbb0aba6a494a993d27e5457113d1ee57c59c3788727a41cbb27e29d2946d21))))
(br 97 (k 7 15 0xc11224345989d0c105e2cc2195d21a4d44e91e16a204598c127e8f88688716a204539590ad47c3049e89c93d12a4e8ad49c7f20e27e23c838b50914848b90d46c22e444812f24e458483a1a23c8d83c94107526a45c599014a49d12920a1e43498222e2543c9392d4eb08f0de1265844e8792728384088f44423c9d90124e2b21e43f91f26a24492955205212360752022447712124651d0713a46c13a809072b224429434a3) (br 117 (br 134 (k 7 16 0x7e51c8b2721d4938a30b322e254498de2ec22cb70a927628c22c831760be488488b72d424c4388d1462749a84513527e28c831762445a882b089f1392f64b4a88b7ab22da56cbf9b70de9d91709f16d146aca7e1769b84895112a20c5d89f2aa52d212368388f) (br 139 (k 7 14 0x3e8912b213a11e46c4e94d11f23627447ae2488448a910726a56444a2a1128f93e22a5bc4391f13a23e4f9769089a8a988f13e564c68b513a1e53d09d2ec8fa222c20bcac9071155fc3dc378a91821d44e8a102f11241c9f2ed2909125a24654c3a88316608d1cc539529489f83a8b333a2ed294dc4f83492d0694f47b88923d39) (br 144 (k 8 17 0x17125244420d5506d0552749b9294544ec9c937414628418911761cc5489513b4dc8f9550910ba20c4544395527c3689505512a40a220a312a1b49f17620d0505d23e53c5189119914e1748f94f07f2a45d88a24621d5522a809122021b45482a49d26e8a8952da3145548a8b32da32a12a5548a9125b49c93e2a89a92329a58440a629e89f8871162624f48890509118a44482ac247c8113b27e48c5b88b27a47c1bca78b710e6645091f26a28d014a44549c88727e47c48a6e29863c4596126a61ca994d53c63c245535bc2a49996f09f4a43149ea729f89e8c526a5aca593347c5b4ac95f1224d4258951022ed3741c1a4448458de21c21d6311e20e48c318790c5224b08552451b) (k 8 15 0x23611e41c9b87f45447ca71372765c48f91b20a9888a9534044448f85d8a924649c1a43a892948c78892be47c8f1112d24a48393a4f8458b529e6bc23d1514e2a627c4792323e27a2b51b4c447c0e6488b528e454a989f2244794f0a728e454a7a528892a1532624a51124e52c838b08c127a4a451c4e91b12283891889404a90ad16116f12a0f52912252c9c89d4444e50727d3f03a90525299847a6e13b2724cc93a9e4f53523e4fc404b393926a23cac93f1b713a2b51f444b3)))) (br 131 (k 0 0 0x0) (br 147 (k 8 17 0xad9010ea4e4348811e612c2054f10d0ea304a78db0e61b64587e2ec20c6089d2361a4458be10614c918f32e6204448ad08326651ca68f30fc4043a94d242434bb1fc1d436c9aa6e15217628c770f2868a78c11d22549d1124f8af8731522044189d95f14126a24a4dd3b1e6535211232023cc9ca2e2be4e41c8a94347711709f0ba1d5332248f1012ee48cc39051761240f8b18a30fa20c9d11e13e23c4544093a22c5f45a88b11e2752325422c7983310623e4dc4e9462543991b16a9f89491509523c9b83985705913e3f98711e518bb1231e650c50c508921cc4783b9790b24a87f2752110120a57c8f9370e92042992113e4fcc382f9212ecb308f1ee1cc4194313e0359e61dc3991646cb515f2865da2e16628c28c9c95f1662988f13e2c269c9d9230be23c4f8918d22547743487) (k 8 14 0x1470b31469f89f45454c5da16444919330bb2aa4843c8e92c63dc3a94d46c2cc458ac8a92de4f89da1648c3dc8587f246a98379230f23a51b14c4444087322a22a2a8888550ba0746910d11b0a6174790eabc841171266564a392310246ce927228e0ba1a51511a54ac212a2223dc5d8931dc5985a93f21c2549a915152485371610a948c7491f0a916a1dc91a0216a8890215b30e51c8b07528c7b88f9152421b67b95316a1791ea78598db24a46cad))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 101)).1 (Nat.shiftLeft 1 98), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 101)).2) :=
(br 92
(br 72 (k 4 9 0x598971e61b445c5387795e4144c9d244472921) (br 87 (k 8 20 0x1bc9394f2222561ac0d92e29c16425c8d87120c919d612912c5b9360e65cc8d95d3cc438508690a229c29c509d63a43a49b40c4444449592e41445c949272425ac8191105e12b3dc8890325c9986b1744cc8296e0da7488293311120a398873cc4dc9090312710640d2b2222dc7982e87f284749360d216c378730e204f5445b87a0ba40ca882106a01a388b70332a22dc3d5649327c3224ec6d15925e5349709e09e5349193b27c4982a8733cc40c8383792e22e498e21063cc439422dc1c4b890d1b7544998b74844bc9384b84f0fc24c399e612638813d6525e4ac9294d181064908368833cc24cb39251c51716e29d293943942e84f85f2ae3cc2d8871c42c88b92125627c1c43d2063e85b84f1e41743c87109e25c99903564ef) (k 8 18 0x2b62a24ad3b1260de24d1720a2de8f89690d04987145c8f9ca618ac8890990fe2254d12b24a839051de47cb710d24a2848f8378930e50fe839325389c89791f3943f8ef13e0f73944f90222447c858ef11227c4144f9022289d90b06325e5549cab23688b94d2b24e48284086d0930aa1b52b2cc7114e2ea0e24fd552722244f88f8b32ae1862cc4d1de1663889f1422254d1752104c8810e21ac2f88325e50d2711216ec189f9670fe4bca695d21645c5ba562964bc4c94e46c1641386d0c6564378959022641549691b1ca5b89388320a45c8f9660e62cc4c94e75a5227274911)))
(br 97
(k 8 18 0x14c86839242509392221fc748348391e63a48d9112641a47484f0d616312a5647f0be1ac991d6284b720621a0812c29f8fe21c5b8868870e67591b24c1d28d8610be10c9d94f206222404308f316e8684926c16621c1e86d3941cc868950da0da96a02444748a99892d2204948e922221a1d24c91b1023ac7285a1e56d11f2362044044848b9d624245c9288d829604e50e512a1262543f8360fe5a96e948728a7aa6175390952a640c8d9d22a84548f91727a41c7925a434404b507929a4f49293904187f4349296e24e4a43c93272ab24b8909031ca22a12e2dc8a84914d0aa125012b21d441a423cc8b82785316e2564e45389277848d17395290a102d25c7983f9272dc1a45b9260d225c778e510e1fc104349269c87782492a12653d7314e614b09075650d093222454a085b8834849f9172aa3cc938839d224e8190d46caf03950d03d4443e93246c46c409d248491)
(br 117
(br 87 (k 7 15 0x8a8908953264fc8b92622e48c9e87f136819430971162dc4d89785d45c5648ba0e41425ca1854caca5e8b905121454574a44ec8398f12658c918b19232fe395910be94d2da1a5390f220d5913b20e24cc79230411cac88419955647112b2dc254ac8ac92e24c564498792725ba0222a4e448ca908310e0a91129c8b72023942d5652112286824424d0529a908498b72c645cbf9234a51b) (k 8 19 0x2761042490d10210220c4998207e1549092923e4589790510245c8f89914b20a45c0fc8bafe69c5645652d20a54472a5e948489014349711f1261bc24c4bac24f41bc399322448707327e64c8a8970fa52c25c1f9434e4598af94b12b4345989624646c8b8b31d4614408b327e434a19062b2434e503f2b21392b22a92e2a52114315f55c4849b0824548fa021525644f48385487324c48a8227e1d44193d28e48c4f42787e0ac839434a44dc2091f404c10910c122e2cc728974a49b91f15146c3043a8910d6395071172562528089126c9929c4ac4594f1362540b4ac9610fe2493709b27622c9b9022b212e9793929a12e2049796f12a3052941c52c9b9610fa1fc7b8ae9374e4aa89b93310293a0a12e52c5a8af87f15c4dd014544a4459071364b4af897a5611217c97a428d83794f0a712c4d85386f29e14e2589b4049083dcb31261fcb792e15f17cb5434b7))
(br 147 (k 8 17 0xc12ba09b3ccb186f09b29e56c2867795d56434a461ca5649786f1d21e6458ae8b97d19730627c9995b45482848c2b89b55cb59434dc15c414e909209e58d2946c0825cc4494f48c12c9186f2564184189c8412b258c5640d5b422c4f13b2b653c9ba2a09f1063bc20c178892c626c9c8e50b559484958ba8683a93f0ee20612440857116378f30a92523cd2f13e20255c978f726e2043e8f309939421a1e4a09391d24a4378e22649721c4b4799371323948692226e6096602316d26e64d0b22a4352910d15251c979432644544091710640ce91212821323a53729a4e4869226d84dc9f0f71e65a8790be4bc4bc0f96f07e1bc9723620a15c7291525605a4ac4eca6a468691b2bcb7) (br 141 (k 0 0 0x0) (br 143 (k 0 0 0x0) (br 87 (br 157 (k 7 19 0x8189093f745151e6394838f70b2a4a4bc99afa1e627c9992124a4ac3ccb78ae2dc034ac8a74042dd050a92b61ac4f93341d2913f1432b6b19511611521c4ae8411bc26c4189f0d625c4593f2da1bc258a75645bcb187915913e1ad15152575230792dc2461cc455591c425c3c96e808538358730da53c9f10e2542242b8730f24d85b9391c10922a43984b85d0490862a47b916388b75642d4844e49143424241d0312948c5b8818b726d37) (br 134 (k 7 14 0x3525645649c86f1268b9070734dc3ccae849b322725456d22a59d3f0aeb06b192f04aade65c2595b1260e627c918971263885089715905a418930f25ba0214256c564a892a27c6f4ad86d0e6cf84590313e67c291260ea22e20ca186e4a44f96f25c45c4f8f3106206919de888b78930ea2229c8439521126148a8c397111240c9f2023941cc27c7110e2a44a8790ae0cab29084595b12615c91) (k 8 18 0x22caf94d20a5ac498af959174154ac88a907504c116d2b23cc95a2226674822427c8b48427c289214ac2a4909075bc50c998f31051e62396f0ba498e502989095d1ca2a425c888e5152168955649586920c1b4398e925625c4a9361e44ac4a9211ca48cae8a916327e8389692315241c4320a45c8b15d11625c9793320ead8920e64144b84f0e56acad88884f2023948b8975bc574a40cc378430ae454818748711cc48cab9830ae3dc5f12316e4bc8189589f20a4042e8e64984989498915c5b90526d37))) (k 6 12 0x1525a45045487d4845a88090d4a42a43b9292644a4b19470ae2a44086f29a7489792316a2c2504a6939484948488f73a47989493253825d6f11612e858f307911640c4c8f3394b31570de5bc9784b9ee4dcb7))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 101)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 101)).2 (Nat.shiftLeft 1 98)) :=
(br 109
(br 96 (br 87 (k 8 14 0x6f126115404938e50ea1caa98e615224c4bc24a5627c08c3695d2566044ad3b07559488a029489192b07e6849d92722a45c3a48a8911ca1d4571591121d43943aa464ec7b9150e515d5316d25629e58caca2e256104448750ae8aa524a88b82c8892aa584908ea25a4848a8919214c49496d4041d4b088922a5944543a8695541d4732e24a4571f4444a88c32765b49891508d1d22ea28c4a488912111276449612caab8ea112585150e925a48c8a92a8085548a9710622647512a4885bc9e9572c64b4ac94145c4692526211a565213948f) (k 8 16 0x1ca5c4419730ee2b4b09532422d4254728ad09516a2b53704d25aa98484ca9ca5345a8f2ac8690a328e11e1cc31a164dca69233a423c9907d1ca2d4a089f9150ae534969212069b89d49c454958492c2234488419262744aca791122a22a45c4e8b32544f44444b28e478b783493a2048382592f3264ec5994b0761cc8f55c4ec9885d1152748895909d2524447292b2cc45c4e92a9f92e1d2204394a3a522744c84a48f0e61bc9094122a839431230de41cb092d2024853b13b2c2a58948ef12e1fc3883b4fca309d0a30a62b52904e92e2cc3b84b9630fa2cc4e8ad4a51749c0ea1e4a31322544c4908c79212628a84c93d22e504e524a27a41c178931cc394a093b2b22468a92122212345472ac2494a323c51c4a8e525c1f49d40cc3)) (br 87 (k 8 16 0x2844b95d24a484aa8932de4e47284ac808e51012564a8971268b8c095d2024e51122a9483a9412b61324a50112212e508939030752dc952741741a4988992523a8e516f24250c565170732762468183a8932b615d171034454f0bc4bc9d8348790e657c9793b2b68b88b92f4444ed1512d0755849782c895244a98a79532b648c97a7226254ca89253950314f2725844c4bc94d64ca989e96132e5f4a98809171fc7355c531632ae554889153d48f08f1de48c4ed1725e40c5fc9c8e50690e25743785b0b512a1d47348c4e4969411268b89192f40c56c219172ba40c9c94358c1f52753c1f48a9272a21ca58c8a89d0fe29c4b89316a1f5295841cca19274ad0d) (br 81 (k 8 14 0xac9632724ec4ec81a422aa56c56c7920e8a87a9834443d48884512222a41d3916322a748e51270f2494a09212d24448158429e41cbe91e2dc3f8ad1110e44d87a8e512216e4843f82307641c7aade1f4792744c82b53f0f52b6919270751021c44d8ad0fa2f659cc28b513b4549f92158d071632722d48a94b444808e54a40ec2623aaa22444a43989114e1c4e524e1424e83e87716a13a4bc1d48a93b58c839274a4290b512e114728808911ca49d2f12d202164728731fc7789d2650d) (k 8 18 0x25658c8b96d22a2764ac2da9c8794044e4a68b725e888888f52644548b9010e226c4f44d8790961cc8f0fea584a517155272888888690fe4ca7e4b8b189916e51c8a89491548456a4e26a45c9f92f20e4944bc8b95128e1364fc83a2a59492a7226493a0611e13c9589914e5642653f24e13623c23c4f2564e85315a2c224e26c478534a5211220a728e978a389b23c2644e87312293a1a12a2da2648b95929e2752f05f23c264a988f55d0109ca1a282564be87526a2749c93d13d29e4da462a65648689724e5853124a819ca0ba26272891086a8e2749c942264254728e90fa24493099206454a884a83a91507a0fc7290d1fc4ca522749b09d05e2644b89b2dcb5))))
(br 108
(br 96
(br 87 (k 8 20 0xda4c44b87290525641c9192a1ca5388a8e92d25c4a095120e4ec8288a93b2629493724e22a58c8293326241c9d9162ce3dc829372760d61fc7b90649c8393e1d24bca19412565949291515913e10c498f705307624c3a9864949daa629c5bc4f9592769ba2e0aa41445d072da20e544828959054a48314e4c4e51cc0fa50cb08713cc538911112461ac3e891a6e29cef137276504539270e2414929613945710522a45c9181744586d1ee3bd2b24a9888284922e4a4be9231de5852746c2448b8931ca1d48f) (k 8 17 0x1d42092f09e40c5391b0ee584504a691b2ea5852b1ca0ee2ec40c59a6e28c538ad1ca1ca2b51b2c22b81c888a064942a8ef1ca29c8f05d0fa20a146204318f327d3704f9025547291e24a48c7493a24a4b4534989590ae3bd37092a0645d1b2ed2711526212e52cb394f2761bd5324e2864b44988a8625ec2ea36122574bd96312646c9393f09391b0d2234488ee25249c4095927a2c2204912ec498fe0b61d44e83f88125249c4e92a4b8949632765384089723624c8891e8b84ec4ed31454c28b8a0a20a254a38ea4f49284994f25e2744ba5612a25cbb40c1cc5d85f14e1fc1c4b192707748d2912b24a48c9f9290e224d5311e24e49491a0647c4a48ba0a4c441423ca189912a4ac5da4e4f449c95a5225e24c9489692b27a24c5d24698a367289585d1e63946dcc582d2524c44ea7e2224bc9291755c45c398e52569389289d256395032ccc3))
(br 93
(br 97 (br 81 (k 5 10 0x24a4d48a848848a4a4d48a8ee24a4bc2a91526249c5049892f2ea41cafa36818118b911a7291f) (k 8 19 0xfe0ec2b9512ea4d4b29251722461b49a92b14245c4349310d0e61fc468a12551b07d0ea5b49384086d06aa795f10c494285171672c64ac9a89a94f54c81850a364a8aa14225267c24d2b11b24e48c869594d44a4cfa2e4a95e2de24ca892723e4b4b497122e204be8a891727a46c95a521262348303f0be21a8d93625645c8f89b2e4e5088a2e3944aca78c18911269684311524e122254508752625446d2bc2f2544c095922e4b4953950d1272620ea454af0114f417c3f88d03e0a47707741c0da1d445c830de5794210641cb09222be2549346c1dc8d96313d1fc20c5089718c1f4508ea4083789729a1424c4af89349445c4091f12657ce52e45d14122227a9491b0811f45c8a113d25246c828b9136729e625249c9188123626ca789491f2a24b49892724641c1a44887d28e4c4498a08ba8da56136254938a12c62de57ca792f20421c828a11265c89740ce9)) (br 147 (k 8 17 0x4ac779612de40c8b88b95520a5c84d8b922e3cca1a5215a2e4508a30be0da20c378b93bcaf8860fe48c4c5352562da3a49480526a7789293522e4ac568e929a0e63bd312444d48b972146144818bf94124a8b90e4351b0a691b206a19352162a442cf328256442ca78ef206568548ac8572b4871352624a47980e8712ca124b09312525697224a2044f8ba7284a91f30a12a2450d16146c4e49a8e90e9282438aa89521a489310771462b44f88b90d245bf1d44345189113628245c9f16528245d6f25e47d254b42522541f8870eaa19152d64147989a9152b20964d50d3bc20c5084115205e14cb59352b2a788d8a124a9ea2e0ea5348b88317250c2e49994326ec190d4acaf) (br 152 (k 8 17 0xef0a3534ae9351e62462cc9594303f25e50d4b2de15c72a5214d1e69b8a7aae4bcb78e51cc18c4a8a926a50c4dc9a86336622c571572ee4dc3788b2de394731de8d8288750de50c4943a86312a25c3b94f5bc124b692b22a4f8a691b2e24a4ef13729a4aca99354bc4448a88a86f1f4549351ca1842688d28d0d12b2a65749a8af95726a3cc2ae3cd3315d150b0abe5bc978a90ba8931524552b24ac88b58a90a24a48a8750a92ae57c1d4439296f53526e3992346c0530de10c4926a20c7525226e4bc8d90e12b2224d4752522ea1a5791f1352065445792d24a4543bd1b25612b0fa2cc7503528c3182e97122a4942d10e86823657c4592a20c598ba3cc518e648850cac8a33bc8189f15a0e21223688d15a2a8be9110af4d4a891b55427c8195d2c24d446c869362b52512923640c46c6d11b05a654ad23e32a3cca1394b9) (k 8 16 0x32a594aa8a99294d4778ac88327255d1704b2464ccab8a992915d151232e259c8aa0e2ae5e4d89812e2544948e51430fa20c751594549aa1a20e1043489710d0fc14c24a2e1d44a4a084592a1441cc751f44543a92320e2461bc4105a0de22c7d28445c8383e8492464d43aa1a4540cc0e8a10e2234378e6418ba1651f45089b22a0ea0e44996522a284918ae8a1394998e67982b9573a42441bc5522e10c3e8599172a25852d15110e21a8b95d1e65782a87d2223bcc29615544689297325210e4949488d26d3515a12e10655c798da26c20c4d95a728af8312c622e24c4f84f8ba3a4af1630a245c4f8970ef1d227caf0d49685786f1220e2368ad11a216234968b35545507313e2564d4ab90213610e26c8305f0724d421c8b90325c3cc9b2046d0378a307a4b48304f20614c4d9231b4ad14272a9e414b9))))
(br 84
(k 0 0 0x0)
(br 97 (br 81 (k 7 12 0x22a1351747512f09a4949a9222da544aa8912225648113111e49c8d898a6a10d2368a922414928839592624bc4c51122a24a454478730aa3ba72818f30772da29c5793f09b14e9d92314f13629c47a064144a49aa3e14e14c2093d13623459d6346ce5) (br 87 (k 7 20 0xb28250d6114928751422643e84993129e1243988d13a1f4508e20fe41c41d551d220e236435551d459c9495114e67cbd8570d624c4ec4c90522eab89727e13244486929454ae9274ac20e4789d2442de23cad98f53cb988a8a713a4a52b3cc950f30ba2c628260c95a522749514e05f24a498948730b29a91e2ba49c544cf89353c9584b95911a24c4884e8e2418be84b1262da2442f23c53a1a27a24cb7953414e5) (br 141 (k 8 15 0x2887d28655c3794112b2a650d171031ca2064354710d45c4346f5bc2522044a93d0aa3f90323c41c5448a92920695abe25a4d41d96f06e16c644e547c4d465ca1a2e4fc818818a14f458ca689512227450a5628e24a4f495a82554b0881922748a593f28e23c45d432da1cc8f93d4a5270832221bc2e93513648c8682487540c92824c1e93f0de4a84a92b27a2e88f3944442887d3cc48c4c82090314e1dc3e92358448c9f89526c9592211a23c9196127a26c1749a93f11e445031e531) (br 129 (k 8 16 0x48c3c89d26a25c49c4782e88f0755e44ea2e24ca38478552622749513b2e251c1cc86a4627e98a2a26424c979274149124a24a26a1bc398b090d1fd6311124e4941b49795f20e5ca7e24a4d41ccb31713066b48696d1c44c93a9c89892f2c228e4ed592ca494a8905058c4695714eb09994d49e89509329e29c4f4929592c65b45389d584a9a821265949e8a74e51709310226c26d0d0f227421cb948ce514f2724bc4bc9f9714c48885983b10524d6112f0931fc1fca72e52b) (br 159 (k 8 15 0x394a8931142244244988ea2344948a8752a24c4889321ca5449c8a89655b4ac8e21ca0f220cb31071364389a82d0ae1a44c84b1d421c418f32545648d4a4544d8869222564748911e60c61ca388b317481040a2e21c3c91f2223cc7490714d13924a4d51723e444838ba234829722ae41c55c9590523e45d3b15b49c2cc9927426c4a96d2564c44d47288fa4e4c4570951062349887d1221d449cb096314e1221f585127262958ba07d1262544b9274ac1dc2e87d126b09591c50d12710e58c4d87494e408a6888ac229a9588b8a68931022e87d1c4749052e452c4bc8291723e938992747f) (k 8 20 0x12925a2745b4a38a74ec4bc4a49aa9e958a784091e4d41d4409710da4bd2d13a30a1dc368953ccdb92b45c4d492a0a2564c4a89594445648890547c47c8b88baea8a87989d1170ea4948a9662a64ec9593126a5f48a92a0fe29e409410992744d43a9251024789ca0a4c4e555c53c248391662543b93d06327a104af86b0ee23422ac266456cb193b29e0fe53d6112d2ca5c9022742b65949c96315b3a49e89d58497a6a1394d52914f0ee9189894d2725649d84ca4a4ac2723b9611364ac7f01d27626450ca3a4a23456492a62488949472624e45644a89b1fc2549a8752445952b4b42644a8418ee11e4d825ab786f2447329e4ad6307f25e4e4478992564ea1a2b6494b797d2528291f1170da4d45089b2560da2a8b30b31e64ac7945527)))))) (br 87 (k 7 14 0x4e49313a4cc435550fa2864a4ac8f31262562444ea1a28d2507114622e1c45197127649c7d414164b890d41c4d879879a2e41c4ac9393114f2b249d35136868da0fe4ac0b49311e0fe4889c95f2e2244438da28423c9d05d24613a9488f2b210e584929593cc49a2e25e48c9d95924a839053944ac8d92712308a444959172369a8a78870d64ac4d86d394ef) (k 8 18 0xe640d630821229c89791f2ea1cc4f92d0aa40d2b0911021e4798408f35844d43c95125295a4a12623c3cc9495f1330de1cc5190314c40d2b1e45349592323e42c25a5849a903246495591e440c3092b20c913943cc4a49592d1e63dc929060924389589702f8a10de958ba10240c889170e53cc378a63c85cc3192b1e645c9c853c9a8be11c2c93e4445d10e488da41425c4980b0820dc4d84d8de12e02c378411363a44914624424c888730de0f24d91e4e8479030ba2524b4929391052220a24948193e24c399223cc5306f4ac7d1071ca4a44e4a692f24a4a47b8519252528389b4348f8599630e64b47b8e545c8283f892a06444272819170830e640c3f8a32a22044ec9ba4a1b49c9ca8388d1360791268b88393e234918ef22256ab21ca47c4f9112760fe27c888ef1463949b21a0d21fca190313523e4a4e513b2b52b4c4a7))))))
(br 96
(br 122
(br 84 (k 6 12 0x12d27a4a86915d22a5847d0f326e2ecd689b88f32a4aab22c223c58447a2a2468d828c4c9e62ed590539231766547ba361ca478ca8455649526e98965) (br 144 (k 8 18 0x9e87526213a1f4a9a824ecbe9110f317646ca98a5a565aca785d9832366347999511e5d53d08133a6b4ca91729e23cbeaba4bc48c9f96b2a247caf93325e50c5744897d2aa24c39aa62661dc8f13ebc8af94326e15cba88b1e627c20ca8aaa5756917d1e624c5187997d2042b84993d0ae45c7bad20af09a1543b87d1263989f102a984f8b708b5543e91ea09122765c48392d32a45c20c3b8e21f43483193b22420c22cb3186408618452fa2d4168d68fa2243484a97d13e1545a8e51121a55323c5f42794b16e27c578bb08116457d072761768b8f74dc25c22c2d873186418b50e22ec20c5d8fa23d61564574a587713e2da4f44985a91e2c650c8f95146d7913713e5bca193f2f2b482e8a99662bc29c988c312e1f48331a2c245cb791f26e798e556479) (k 8 17 0x1690be2042e8950aa2ec53854ca593253cb089d26649cb31122663dc9b97d4ac4ad3f15715a56413c5b8bb48c9f88919931220491a56838a5957125126858a98932b258449d0b3724795b0eb1764fd370bb13e30c918952744b44496524a408409ee8b84988b1862ec4092724a1325bd3713a5845644096113a9f88b93f155564928479592bad49912c259a2a14e2aa1763cc54c47a369e89e9551022753f28612a5044c9692b22d2564bb4dc4fc4e88111e29c29c9fa6e8f856a5e8b824c4f9992ec6184bca72962ed3717f27e3cccc8991992d28b8b49a913328e4f48a9324aa3627446c4188b12e27c814ac2569982b4ac8994cc8f0f3322408bb13a59a2233e55c0dcb78acaaa22a2b4aa916998f712f3ac5d88893714e204518b49552e25ac22c3b8550faac8790791e6409612cd3f23622a5c4ab9892965a44f4b894d25e3125a4b89168d8814ac23c5397139531)))
(br 117
(br 148 (k 8 17 0x9f1322a42dc83853ab2c08e089f1022648391f5b42bad48fa07127e838a908315e2ec61a2e22e41c5d94713d23e14c88a022a8808fa23e46ca79534c5950bb11e0da1442a893152208dc86d0ea3883695d1524f5792c20e222241c5d8aaca8bc8411111d4b0995152274690c316e29c888bb16627c93b022a64f49fa628281044c87d102b689f03a8815b44fa0a565650448b710230c579850fa20247c399160e647c8393e958838af0ea22461a2e5a8448793321b40bc368bb60c23c1f8af0961743694e50411220c53a361862bc53a2e4158109915e27c448b707109e6544491e3486196128228c418a709f11e29ca3a024153112f2a622c4f93f05311ecc98313727a5389b9430a653d01564e5) (k 8 16 0x1744e87d0692da5d4b887d20a3c88296111a5a4aa97d5e44a81d46926654448961224274b689523e5849e9521333948184dc8ba0e20e45c891524aab21062a64c9690e22a4348b311e2ca4b48d8912b449c4f9030fa204b283e9655a4b68c8979264750892aa20eac8729592aa908aa31e3dc3a94709f1021543a89122424cb5947075244992da10624c4088913a54a0aa089e8ad2a64dcb08a6a4229e4acb0a0a09953455454a828d895a3e9881795326e2ecb992b15a0c61d4a6a7a2749681f47f1162244f84492f0c329a225532fa5849d91e14f1ca9d9612469b89d48448c4e9372568fa020752bc4f84089548447c578c345c40c6190115a2dc4f83c96645c4ac4cc9588f2cc4f8bb1123988292116630a4ccb2ab240aa60da204908952746044c83d15e2d43981cc892544f44082a96916e4aa422565e51746d11))
(br 97
(br 78 (k 6 10 0x12e23c1fcef11a2045983886d16a12e4045d8aa0ea1b4468b3104490d240c444938b727e1467784887d40c99) (br 141 (k 7 14 0x12d0fa2d48a89104914e28c478692aa1e52114723e29c9595f095932255411222521a5213944a49591545c29a2d212a749114b48f2424acbf8bb15e57d0314d2962d4749412a24a41e491891a52728ad15b27e444a689922a5450312f246535214c43949f95d22e2044a9150b0917414e90e523e4fd310c1af64c49f9174a527) (br 148 (k 8 18 0x16310241d8507141429c3fa2a0fa20c938bb0e229e4448291520e4acb687983d1022ec388525e4954849289691f2ce50c9e8a58bb614918b524a45423ca58930ee204454a58ad15e594b39231265d87553c2bca58811232ed631012862ec3683f88f2044ba4e8b8204a79061b42b9270fe48c5393f15e07f49c9088129657c3682d0764fc5791a15e4ac9914623cef13112e52c9384189509711e2558314e4ad2104a88333256caf0fe302255412562ec408a712e15e1cc9788f29e49a2e2622dcb28348932c290a0a7284ac7288894f52c9392e24cb3) (br 64 (k 7 13 0x9716a24c4c4888f2594b084ec598694c45852125e24a2ec4aa0e444174a992d24a59420e23d1f1ca9085688317688a2e1312424445a87725c2d43e8bb15a1fc53ac228cf3564184b292512325a49c928ef2ba5187f10625c53c8f92b26212e49449a062ed531311312b259515584e9) (br 71 (k 8 20 0x990c61a43788baaa1d450c8f9ca1de4eca198524a3954706320a4b48892111f24e4b5170972cc2647485ea787496506915e3bc7496e1bc4c4809650ea5a88d1470fe6d4148310721440e86112e154954f429a45d6302797b2ba485231cca381983b0a624c0fa1d43c8e5264ba95f0c2154498860fa254488e68183e87528c4449092e3b84987488d122219111411ca51c7f0ef2b218c729465688a92524225c58d1741c4bca58ad20e45ca78a8915222a3831ac64ec4549e92f2762e245c88a5a27a908ac8e5494988860ee5d4af9070e51ac498e62b222e55ca7903106298819471dc8392e12a2c640c244ef1ca2984c8e941caf54c244ac94715a1144549e8ad40445ce503a87f0e625c771de3488b93115722a9192d3a561) (k 6 14 0x17624ca796727625c2bca890117618c7984127a17624c8b9412467484993f1064c92a1321321049595120a47c953942448089740c52c9f83b85f0560fcc293d0e52fe9f92b47cb3))))))
(br 87 (br 141 (k 7 13 0x1e6534a092911e40c07648454aaa40c4451516a9e8b48e92520ba2d4ef08d0ba3cca95845049f92f2a23dca69110992d42a4c88ab95f1cc7ba2a958b69050aa2a49285d92a27e45d151172c25cca19231467b8958f31762a48a8f725e4fd311153a42ec798799de4fc5ba5293907) (br 71 (k 7 15 0x1cc358690690fa58483891054bf80a8752022b83e8790e61ca4493d20e1380e9071120b21c44496a2545483488920eac8961ca0750d2448e5404b71010575543bd314441f4488590f21a4494888951d4494298951525641d05e2822dc9792920a16e9d92341c8310722226e4450315911a244449de252729462aa1548295320620a17c418693948b8948994c493) (br 155 (k 8 16 0x45c458291324144f87507e22a15482a4e2ae14c4f83f4c49d828c8292b24c28c3490549c9d9121071164c4930f22243a8991462a47d06f1265388a9111571cc1cd7f0de2dc9e83f93b17d2224043f16e448889030f23a44a47492a3e8a706d2aa3944c4bd93327e4f4a728c4c49092913114e4891724c1048b86d1de00f4a47492a5d8ae0fe1112062ba6241c4887286f0ba0da1758105a1d44f8912245385b87513e49c1d53106f0e649c169050ea448912ec49) (k 8 19 0x7b90522a25eac8918932864fc7b92b50422c3cd332561128aa223a41525651525e4b49189f959206888e91030a912a8a92f0954449292320c4fc909031f53109f1213944cc9504f9252429991722c484f31931d25cc999071124ac5ccb09512de22499a421ca5a4749652de92afa9d8519051932ba6052b07522c17c369521765b47b83a40d88d0b6388990ba4988b0ea4a84842585d2467285488d414574ac8a9254830bb2de4843a88b09507e548fa0de2424ac27d251468a90720a9d8ae93d2da2468b899a2a11282a4e14e1f44a8932e607e3cc49a560b54ac97a22494918e54c449c7289891120e5b4750ba25c5488d07f0e520a4ec9388225625c3f8aa1de48d312541744a90720220e209111d22d41685ab024948283986b154891211ca45ca7124444829151762b224c3e92a17622c48c3985f49c53a2e2764c43e83f97629cef06b24649c7789384605f24e14d1720a4a94114e4c4e515d29)))) (k 8 15 0x5bc598290d224caa83990b2c62cd530a70fa4791b05912a47c9f9251264aca1a0a20a47c81a9a12a1cc1c8ad14e16a1cc7294d29e49456a6e15a22c8a8770811ee2a9251ca1370e6799252ed53092a1647c585153a42eca785315a23c6956423c728a716a0b88ea444b316abc9051e46b49297122a26e5388f16a4c83b97d29a53c4048591f15a9b8971062624dc9288b95d24a12d0513a534969d211e2024c44d25a534828f22b223c3a85d13a4c8a194d22a4b49290117935a664908e9202448204aa9254dd592ed27)))))
(br 89
(k 8 17 0x811323d43d40d172254484148b907527247d512ea2a84992f23e25e47d3d05f23e298f511e3c847cb093d1e41c93913211e4bc9582b8b70765bc9387711e8fa024945c9031510710c2948949320ba24c47972869ca172584868a71051724c8418732a21d426a8b9270b92724b497aa206a80898a3e2991e10245c8f86d2b423c8f92324e2648195120a58466447a1a10647cb939491127242504889551ca16e4048884e51f6044107127e404798db88f4e4550a59272da8691711726a1041492d24e4e51f2a227e889722422042655727e7a8aa8e52021d447c7121a07d0f2499270c65b8ad0948ea1549e8790863944890107510618cad23c2ded08808155d49789582f1b4418de75852c93a3e254218218e215c4c8e60ea0bc3e8710991721f43c8ae1cc0ea1cc8f25c37a064e8e9)
(br 134
(br 92 (k 7 13 0x13a29c518a3839256544779292ec5c4b9907131272a393f14e564b28d78a727e28d290d4244228b997f20e4bcbb25620649c9093a92851cb714e2ec4a49d84bae613ca79462565b4a39391670be3bc9b1292ca518e22724c8989222b653cc48690990d29c92114f29a5ccba9210d226429d39564b28ba29a51ca892312f28e2dd2b09d91725e4ad4d4e41fc114c6a5265521274e5) (br 148 (br 52 (k 7 14 0x22e4acac8368994fc938a08832564b4eb08629e4fcb688f1321363f84789b49c4d4b09d64e84ac79895a96264970971362652714f2b24fceb2d41d4478ef1592424d43888f06d3945a8498cf8824549553c538a695d14f22e4fceb2c69583a88309722a4aa0e584af) (br 152 (k 7 12 0x5447983086d13222a799010a31325a897176218a393f11e2be20c47a9e27e2d45d8ee28c538af9634ac2a22b84114e28c47892abe1484185d8152d4938a092b16a4d93f14e249ca2764fc9192f2a627e4d4ac92324eb98c192f4ac394ac8b5584af) (k 8 17 0x1011362eca0939106594928ce99529a4d42912b2767983b89b29a1362543f93a5b81e8f31365185d8a30da59c2057d16e1464ec579393222651516306249c8a92a08ba7e1245d93928e1de29a544b7102b28ea13f1641a82488f20e408af0a25a85ab689a9150b213222a2484b8a304629c4d9ca4683f8770113949a83b8419014d472b3215e1bc4787f60c4d8a722a4a8408578992544d96a0cf97625c4085b94d1322e6c19ca4d42ed1525425c9b14620ab21261cc318710de2dc1d4808b707e4fc4116a23c1bc4696311e2d451849a7e24e24c9084311e2d4b18a30a34fd4f14c2ec2d48aa4228e9f93941c2749c94b27e20c4388d1263cc2bc9c96e9585a88f1763b83888f2be1cc3f84a87f11e3bc9d13516a2dc478a70ee2552d12b1e69f83986b0ae16c478ef2bc291992b21149c8a11650ee3a9251732024ac952647d))) (br 76 (k 7 16 0xac84912d2442722c8690e23688d13a1225344b54b12d4e4938ea24e4ec4892b2728a88a9712d44b49594d16a4a8579710ac87a664a091b0c254424891454544248914944042d8a312e4ac4048a86109e26c450ea16e5644883d08a318ef2d45048a95116a184954c4544778691e615e4ac758592a220c952ca88907) (k 8 19 0x16d29a50c9f89d8b56148392514f1763cc838b89631763cda94542045e4478771464888194b22e12297a9a50459c2f86f11eb185b9152ba5bca09210732fe40c4849787617c3582f5ccaf40449caf8771212465749384916a5454f27e27e1b45cc49c432064fc77135311012aa5449f9734443cc149610f32c629e9f8492962d493a620a220c79879a22a388189310e5cc4d87f0ee1b425e49c5d2da45c3694125c2184526a454454ae9212e624c2087d0da57a023488b9271462825349d13530a4ac28d152bc13a6843685d5048b88f2b249ce51811355052d0a99bb3466b4b1a76494a19c525a49c7292f0af20653c9592f5c44ac5a9515353102c87720658c2dc3bae29d9070a15043942bc979cd36255481a9a80a4222e4ac5789795b28e5453544539))))
(br 119
(br 92 (k 6 11 0x3f8749212628f853c8f92328d1113b28e4c44c8e922241490a0645c4e4a889090514647ce512909d11a828e51bcbb) (k 8 19 0x1752ba444908b7a2a2b23a42448b9155849c8992fa9395110524245ce513124640c939112ea0ea7493918b206544829390f257d6128c20c3a89a927282b9882915286444af95754429a90895132444a983c8830ea395611d22b24c43488307a2547286b12305a1a42a8ea27645d530831cab08a69e95e24e206728bb0ad0da164a308f24e2843949097615f584a35a44fc9890324a47c47cbb22e749020fe24c53891a2a57429c79ade1e6938508832c229cb992b1244e44ec64cad9151e64ed2714c8f13512626a24c7f20a29aa884992b0d6284248b72bcbb11125e49c8f95f11524e479469488b92326a4fc5b42a93909316eb7a7a2564e51f0915443cc5190525e45c3949a8ad1022ecc189a999414a382bc5dab68aa4e4ed291350f228c8192314322e34220c5d8af5bd3910311e20c578a326426c2b88d0de18c798490e24e48b8830832bc4389c94615a1f4b7a062654f4449d))
(br 114
(br 128 (k 8 19 0x55c979270c62b22b220c7327223d5319519d2d24e53b29a4ad611711792724d413c4d91e348912742bc389432b20ee53c8f13d664418ac9270950a611b0626c4bca709329e48cb093d0eb0aa5ba56948479b707113a26447aae2ca564c9848ac24a425448caa9292864d4b093d0a61d48f1cc2049727693864cad9412569484195912255c53a6a0e44995e11a48c978930931cc2542c8691360cc810830661245693a5da2e29a664488ad29e30611e28d4b11735e12e2dd2b2ec20c5188f14e759274a42b44896d2aa4d45b5392745b42b54b0f226447aa68f83a8ac9324f426c5693d13d1ccb3aa64ec4f49c93a2042645789d24e5a4978479234f4b093913913a4ed3545d03) (br 129 (k 5 11 0x2b651c1cca88815bc9d84953113653c4c9a72765c83c8b946c82917) (br 139 (k 8 18 0x14b1763acb79a116f29649c791534e4204a69052721749aa3e2960ba7a87f27e2ec7985da72104958ad2e4ac95b08d15a08c5388d8ad8eb236cb91f15a1892424e4a6b2650c8db322be53c5691f15e958578ad29d351325043264d49295b23ca18bb23615e4f4a195b30e1fc759631062ec8d877664534928928992b650caf176a092b48c50c2988f12327e584a195e29c14c4791b08311e2820bc29a862e45387713f47cb0b262f846cbb16a2bc4b8a58975652524d29) (k 8 18 0x2c24bc9d88d24e24c3493f2862c64ec2e449a86be8a7a6a504a889a8933062dc58c5d93d26a4ed2b14e0ee0d26749aa52244bc8b797290824c5b95323c4bc58c93a6a948b94c51f13d3660de4bd7d12652ca99470499995949f89a9432ce664518e63324fd2313c2eccd9b109714352ca397b6052b0990f21cc24c4189925ca394e29a47ca594328e28651ca72fe4aca085197b57c5aac62822dc4788f87328654ca392e27a574198b7172518b53ac60c1dd7b27e9383cc5d16a146244af9d32de69c5a8654afa6a3cd691e4918518bb12a13623c9a96a48d290732525845689b2e53112b14d1e4bc94b14d34e4fca586d1e65c4b91791e69e90528248c57cb094125a5349e8518a74d457cb1af632a26cb188f2d44fca0a4694a428d959))))
(br 129 (k 8 21 0x17d24a5443889116365cb78af07d0962644e4989472c65bc4c8e916409e5c44b87f2de164e91d44449189911151c91083ac68a8b191524251c8893913228e968c62024d48a931132164950470ea2b4838990a21bcac89e96a25c58c0e9071322b4950f2758929272b2404968568f22021d56112d1d25bc6328c53cb181d20e54caf23c1bc3f92f27e0de4043fac223c25e4449693d2c2595010b54ac568f215b262b193f146544a388b83695f58d010b512a18c2c976ac8a986f25e27e51c8a92724a519173a48115b27a27a2ec9596a0e65789593515a56c478af97d51d2709789faa24552b14625e54425e5a8af10eb494d2ec56a6215a2ec2ec56a628883c9514851b09b1212a656cb094722241c37a7224e614b8839264264928710a314f2769a97130a4849290714f25e41d534e46d1022549d13124224e1fc95abe15a58c5d9312560d48712128e9d9170e927245c4fd3113a49c9da4a414b9) (br 74 (br 76 (k 6 12 0x8d0ba4043a8988a108e4447988285f0ea1b42ea2a40493a560a38e946c7f16e1c4444439e63ac809270931e63a48890145cb5) (br 116 (k 7 12 0x970b71262c89594d2b245c9112925a455011352364a44a4b184909a96a174b1a3649d2b1272de455012bc4088a94329e4b453d0715e4c4454af90525e4b457aa61361543983b20e8d89694b10254457c8f9950d253c988af4a49388f90522a4a42d4c685d2829892714151d1b4acbb) (br 172 (k 7 13 0x5797920222241c808b21ea1a483931202408505071632aa3cc8faa640425c5792d1a48f12d2862c68881190623c5a8f32024552911f222404408b508f0be4ec8088f93d2764045954c6e4c285f0e23cc4042c96a3ac4b4c396322a5d8808f32c6b38ad4a51717b2ce4fc8b8ad14f27e2bd1514e12120247d3b13120e4052954d35) (br 148 (br 86 (k 5 7 0x8a8471fca788a85722e0ea4d52d13523e49c5b93a46cbb) (k 8 19 0x2bc498be99516a2051b11f25e8889e8af25a0fe2bc1fcb548c49a2e29e44457c91a369a8b189d08e3ac5a87589618413a24c3fa4245c544be88112617c3b87f07f1ea58c3b96a8d9760af0aa908a99672221ccbda364b8a69434fc29a1f45aa2245c8293d09613a498b9a6aa5a5613f41c3f85d8eb46c50c8da6aa38a196927a534ca8ca92f2744d4979272b6534af1354b4a0a0229a52c4f4bba7e0fe26d6326253c13a25d8b204a389e92b2a62ec8f86b24225c62c5796309253cb50c592d2d44190251c533cc0fe52caf9274f48f92d12d23623608caf24e1fc8312d28252cf30af14d4f48f8a74044049394714720e46daf07f2be4c457a2a47c53a6a1264bc15c8d84086924c3186b13c4191f1d62464840ae8d8552c65a8918b52747f11b08da4258d5d13a2621a5152bc11a204274b50fe7584e91f136a591b25d2b2dc3d4124af2621a44442865788345cf314f16aa38a0a021dc8f)) (k 7 11 0x9693514b1761ea2d53525e8f8af22a1e6a383ad1b11e11e3cc9d05d91f27e9a8aba822824ed6f4f45f4b68aa97d6a51548447c4092d0af1d62d4e093f34e1bd1b11e9889d8eb1852ea4541886d1412a61bc8a8732752b24e2765bc4792745c484479172bd01))))) (k 8 20 0x5749693124a4ec20d3514124a2d47993b4f427479a2a2aa2ed010a313a4449a8f219512e2a85720e6043ccb68d213a29e21c799010ee1d42c94624c7d1272be52c4b91120e46c8f07f0e610614ca792e0973cc3e88f2d44f4a33d44049191b27e49c1ddaf10629c7aa6a12e1fc9193b24e28c8393f106164478f34552912225e4ec3c96110e1ea948eb0a312e2021cc7d2d40c43195524a2d42d52d2ed5912526a276758bb10729e4d44eceb1768f85d8f54a4b90f309720c47c5689a91b4551120223c2d47913512e2021f4b512512e164bb56446c4193f2b226c20c5d8931364387f0bb0fe298a711e1ea53cac8a711e11cad4a42420cc5095524a5d9723a404c959271930e625c8f20e27a484948932228d84d8730860ae24c488390e64952d2ea2be4d49098f2224bd1b2ec7715e8b947))))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 102 closedC2_1 (br 101 closedC2_2 (br 98 closedC2_3 closedC2_4)))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
    have h88 : c 88 = true := hFq (88, true) (by simp)
    have h103 : c 103 = true := hFq (103, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h88) h103)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = false := hFq (100, false) (by simp)
    have h88 : c 88 = true := hFq (88, true) (by simp)
    have h103 : c 103 = false := hFq (103, false) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h88) h115)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h100) h103)
    exact closedC2 c hn f1 f2

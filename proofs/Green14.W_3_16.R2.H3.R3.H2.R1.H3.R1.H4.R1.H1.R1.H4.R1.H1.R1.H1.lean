import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H1.R1.H4.R1.H1.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 92), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 114), rootC1.2) :=
(br 93
(br 83 (k 7 14 0xf50890ba1f443907206a884ac7d11245c0843e8c321228c4f84939c1661fc4185719c4388b1d223caf4845449392121227c2164bc5d146268a891f21a4949796112f4244a4a192f48422441c9791b2123286d23e519ce3a48190225641c4f90920a39c7988f1ea274a1) (br 115 (br 164 (k 6 13 0xb08f706948421c9389313627c26c4fa42448908fa28e4d43587f0fa484a1050a3647cf32160d646c6185126a154509462524bc288550821b4114612ae1f45d) (br 132 (k 6 15 0x27c909af38a1844844188713609e08861174268a686b09a48426c438670a66942c94d15e1345d0210e21664986115e1c90a24224c308fa1de1063287d1462149d0a329a214a1) (k 8 20 0x16725e67c338f510e58c59ca592f08731ea7afa5bc5c47a8a148c928b38a325e5c4495072be81849ca6a8e604b8a1a3cc27cb397d08505a5083e88513a0fe214338f32851f1368b8a897526a05aa692f0850fc1849a87f16247cb190e10250ca68338b113e8f93726a26d1709d0ba8689194f1711e69992b26a8591b48445c9093312646c4e83686733a4840fc3186b21a484338fe18a14c9990221c27c20c9095e10218c3398a4d83391b25e21c42c8d8f51b4a31262421c43f82f1262cc7d13a25e46c85828d0b0fa19ca393327c8b8af0a324c4e89e1662bc4f8a31120c41845c49d13e1b43ea4213a28d510e58309294b26c2043e92127c3bc619932ce4942893a1ee13e2b2515c528c4ea1614627490a36328a888910213c5880387f10e214909452964d89d4ad29))) (br 119 (k 7 16 0x11f11e5b4898e9149142a395314909f274818851662c450a5e1022243e88f14247c429492564847b92616247cc309f28e1122c49589d11e8f8478b31364293710d23e24c9395e9484d95120a5249492125e24c4842e8b12bc5b49091b22649c8f3cc5aca186f13e19c4799d2ae2ae27d4725e0af13e6892b1425b51f0a795e4dc5084298f2ae4bcf71351125b49ba3e26d210b10f363ca291f4a517) (br 123 (k 8 17 0x25e51c7a8b114612f2148f8f528e22c8f09343413e2852f11e56ca992b26e2362849585d0a34a4b0939514a3859894a5e23ca3a4e28e24d594148984489b8a315e2c55924e0fab38c18f51423a43e88f08323e23c5092613e54ca388f32643a264142b21744795e20e415571429091b0a32422bc5891b4a52309313a59cb891f0d25841c44996225e1a4299852c24f83083689d2c440a5213a20a5894f23e2a647c49a5e14f2b6ab92f50c4bca193e9085848f0c624c4f89394f4847a9428b89084087d1121c5291ea2cc5147484082f112948f523d0b) (br 131 (k 7 19 0xbd9212c646c588a791b2424e8a786326c1fc3e959112614ae8ac95121ca68a1a6a494908509351a2654929092425353721a4f8498872bc1f424ce92ae4789c9491262ce918632b651c8fa0a14227c24c75a3e2ae2bc8f96327250caca423d5170b887d1029090d0b1102595590b10ba4148fa4e3d48b8a184ea6a4349291723d0b) (k 8 18 0xba2be9c87110229e9089b9672ba4bc9283912542c9a94924229227420465415990929392de8992932252c908408892525cc424a492119505216d788592120ab6894894973194829d204f2865b5031a21942242e867046194194d147c0ba1943393526e8f98348424c3388f4a4ac8f545c0fe1c448c899512249f14240c414434828ceab86898f29e4349294924244cab90320a438414909292240f4948de3cc41882aae11623cae9292ae3cc424589214148747c4148988b0e669cb583e8d11621c4438e493a44c6288f2b62852f14d20a0fe1f432a5222c2744788b21d230b112144c4388f3cd2712f12120a424a892723e9486889b129121414891161122c44e88b11e43a469b8588411121949584f85534424e5744e96294855c8f8d69090545caf))))))
(br 97
(br 66 (k 7 14 0xa313b43c778e90779051c439c4d902b083f84c9250ae5250f246a889788f29e4144d93f1de45d2106b21e1e4229670ef414a885b94f24e4eca48ef0b74148ba424e88d92b16e3bc8b8a5a1e40c4acb98e920a3d46885b9462cc7f01fc778e72729594948440c3f90f344419252751f0e713922656474949212494489320c25449c9030692dc489362722564a4ada425448190f27448ca331445c2ce4aca32dd0b) (br 81 (k 7 16 0xa790b25218a4396f2e63d43d44089327240ca70c50e22744c824c9f4ecb394909f0fe858f311e2e64ac7990b2de8f8849ea40d0f0651a22c44083d8870f246c5b10b3d42160ae4ac812922c4931ea878688c511b05642c3c85f0f621d4b13a4e51f2dc13a9492324214e3d51f04f25e524ae94b0c64fc5848489113a2c44d94951c24c58a3e8d94f21a40ce7) (k 8 16 0x49885ab6276849032721ce114c8827206b39750932168291307f2ce3ac59c85923424929391ce40c898978eb1ce40c4bcb293527239c439036b4ba9131855109b2364fc1b4188fe4bc9589f92f29e39c86a760e645c8d93f24c39c8b8933143489fa160fe23c7592b2728fa421ce4aca890b11f0fe2763ac9310f0fe47cef11f23c23ce74a41cd392065883f89b13e42c4789f89f24c818673444bca88f30f324a43c74917242424c520a21e3aca485393f2368288d94b21e8487594b0c239c6292b16624c8d8a748492a3e256314a88929d243c8290d2c44bc878930e64eca889788785b47c4994e0fe29c8f42c91)))
(br 91
(br 66 (k 8 18 0x524f72b21ec85885aa241c6286288d92f39c3d82c8790dc3484524c28c1ec650a30360a4828b21ee28c5787f0eb1946b27441c8f0e707a1a42299d2a242c9b17307221c7790920e2164d81c85909b555051b12565244aca4a0a53c4da52252628420f61642f8870fa24c1f42f88f53c5b46040d8875243d9391948383d90510e45c85841c9321e4cd5b584a888595125e4949c9090eb2fa425212cc1949913630845d4d13a4244244eb5a32215c3da0a5248588f8871de1de4e86b0eb20e45cc6afa07f5349c96d4144da423d442c2c815494a10f71ce1fc978e28f711c4cc118371ac54c9587f1ce42c46cc8aca0bea893223c1d639c3d1de4d853415c9b4a46286148449443d2933a47c28c9084d0c25952f11f1fc5090b424810858f30c29089920a424d1) (br 87 (k 7 14 0x37899925242544629291e63e84e85191f1268483284e8fa0fc9486d0329084f8628f329a4144cb2209e1f94209d1a49290508a1542e962132688f54e4624828d111e1a2458f31322c44d89d0f6938d69650aa3cc9190707f344154a483584f1f4848592855d) (br 81 (k 7 18 0xb11ea2844983589914e4145090b1fc6289d0f606e18ca78359e626c758670eb24c3147982b1363c89d0eb12626c7b1160da4388352c7b84990720a20e414498c5129674a4a421266891f21210d29e47cb106b0ca1e521274344209321324d4a14e43dc688e7082a7625e3cca5a3e39c4bc9a8e7134811ea2855d) (k 8 18 0xce24e4bc7f1332467790f0a61290ae1d248c7d1843f92708f22e48c3789f0fe359d63cc41c2c92b0c60c6a588781f0ca3e8978b10c641c871051ec4bc7786720e29614ca28e92125245847d1421ec43a1e28a284868b116f3264cccaa427b89e1fc184a79451211f4434a790e20a5148b8e71fc84a72498878b12963ac9c8589390d24847591e1bc0ac3493924e1bc2790f1ec49c3bc6321c9b12b24609f54c419233dc9382c54b07a434ae87b13e4ac93a1e13a4e4688550ce1ee49ca88a711e144408d11f42c44f8ef1e61fa3e13648c484ad86128e26d170e942c8783dc30a2e42c9189f1a28f9491a4484ae8a7853132408758ef27229e2290b21e274b106b0d229c128b314b2ba5943e98a2644cc2b899042314650f43bc4848b8ef0d643c9d1022642a81d0b323645c8f84393b1e64949aa1e3bc3ac7b0fe328c20c24e4798ef102264589a2498438d12122e2644009091a24c8b13d48b))))
(br 89 (k 8 15 0x4f89120a2643186f12725e214f72ae27646c8188da5241449ca989f25e2457319411b30661c934a48282e96212654c488b11162bcf753c2bc9d9052422c45388f14227c48ac21624d8a89391ea4a422c8d90f12f0e21e442a52498869130932c2244ef15129cc507a89129c4796214623c42a167989485d18a29e4844d92b2445cc4885513629ca30a711e6241f94512113256ca29ee21447c948b1242214a342c1f421c9324647c309274242c48694940ce706f2122bc4f897897a365944f96726e49c378b14141e4819ce55ceb) (br 83 (k 8 21 0x1cc439052061361cc4390f20a5649592728a798589450e68b89d8732861fcc086f11e24c8691f17128a8d95d07f11e4bc9999b06550c49a1225e1b4328b788741cb989f89b21647d3b0651931e449a129090308f11220e9088392523e9c83908128e42c8391f236369032c45085187320641c479250a348421c839172061943986f4ec3d8f50fa4241f4a11325784f97d1425c4629511514d4868998799331335bcc08e626642c62a9622e9da4225e5cc495431261f5092441fc048f30d628a8d8af20613b272a183182b1423d90310e5184491e45c24a524869224a499274e7) (br 115 (k 7 15 0x588872763143147a93b0b12763ac7aa4a8390d1332565454910d4848b84389313228c1c451a760e223c3144489f3ac4c89d12624e1ac75893485172a27b83dd6113524a4fc9386d13a60cb104f87f0fa214438411944989393760d210c50aa1cc1886d0450da4e8590fa1c423c1bc3f9271de1ad832562ca5347113a58a1a574a8a520de2649186b07d10a2442792124c938ef07d24210e4bc105211364ea5257509) (br 117 (k 8 16 0x1352264244e44495104e5649989d162ab89b8ef2423389588b0664ccac8b10ce4989f0930fa224429ee24a2ae23c2c493142112418479169c87788f0d610cb1883116908928c506916220c97a42ad824c0b322134b896114211624cb118a1712a69788b484f745c55c918ef0a21c4b889d26e284224a48272aa88b21424c4fb1a0426049d484f7162828498f72c225e54c45a4211e1b44e96204227c3f8390fa1044bd370e22c5052a20a64848292342529) (k 8 18 0x13b2262268492109088b13614c2386b2ae2c53b0ae24ca9a6623e54cf71670e254c5897726e21c0ac198e912726c3d84595f2a626c7327c0fc4789f21a4848291f16221e23c8f93b21c3392694832843a0626c5092b0f711622432a0a2764dc40d352ee3dca2aa213e5441262c533415210872aa8684e8850e22c426c1c8c296532661cae9331eca7a1a5452948c63c154628b10f419c4789e242428bb92121e23cc495b07e27c338e624255c9594521a56c55c498e92568f89387d2425644289911e5152922c5649088f24e5149b45c2a2484229122424589d92620a20a4989d09d23e24c8ba429482b90f21a594a9a6613a4a449959122628284908d20ba3886d2c4f3))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 114)).1 (Nat.shiftLeft 1 93), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 114)).2) :=
(br 104
(br 81 (k 7 16 0x319032566148692126a3d4939050fe1ea42c618851264789390743ca288592128e2c44092f2ca4548289d0188550f4489090a88aa2448490221c5947a8ba2751f05143c43c4e8874449f0f511e27c4089d1852aa64c194a293e23d3922a4842468f85d1492421bc8f88f2150521e11e4348492142cf7) (br 78 (k 8 14 0x103312438930f720e20e4f88b09f24c4bc3592140c21c418932bd2311313e4541ac871030fa47c4689a1065542c94522a4e421cd59770b20e9268b817c4688b11225e1ac438cf55d3522a88821cb39211166785321e7990b09315e05b0ce13c9315e49d8312211a224a486115e19c358578a58a230c67aae228ab94b09e1262bc4551419e2d8f715e2c449a2a4788493912f1bc8a90b2223cc468858cf27256ca292f0470c648c2c90b24c469ee1e64ac2388d0c635816c2f83a12c238330c615c458908af2ca5446791522e3cc888b224630c8b9212124bc6121c85) (br 77 (k 7 17 0x671331c48486f0e6184418912a240c3489c8872a2424f52420c224485909222828810358ae4bc1748115722e44c9312f21c42c8995922e8792b0810c63cc679173bc4844482b9130e219c8b926544af2143cc678848ef22e43ca49510ce23c8892b2149084284f84d544a29032448d) (k 8 16 0x438228ce45c4689584291b21a9784797d45c23c438910fa8290b3dc54406633c6747ca490510d20a2e8aa88b9ea1a4888888f50d22e91a22616c2f8b30e21342e8692043e8499172463d4388a49111ea2e8a89090ba40849927222514a88fa1e8c8887151112554a2a72424414328ba23c8a88a9173d43dc7a91521645c3e92648819c828fa1a4889151249f0368891051664bc8521c4dc25633c44a8a1a48b92f3dc4444bc3f21c56490831226425050888be22c8a9510f49308b0715dca883684291e199350890724152f07b9132868b8830e221c9a81c93528644c8f890a0a5452f1bc03a4bcf710e25e4348a93522e389264888f83921a4449a93931a0f42a89185507aa88828532261ee3887d1111ea44c828ba28a5443d224134455512121f426e4bca4a0a4345d2449f2bc0f44981e89f15e478f30f511e2e8490da234b1))))
(br 119
(br 71 (k 7 16 0xda334245590e91142cc4f8af5141842e88119a49d050af2144bc33d571050c24844686f1262224f8b319c414909ee49c484398f71163a4308b31224287995eb984086906686b0de4689113a22c3489f10226e45c45d571d222a6a10210c5784899a1e613c4993a82889905102484618679053a4488f32149b11328e49c5389a91321a5849ca8a2c4444588578cd062184339262221f41f84b22c4f8814145948886d21489) (br 66 (k 7 16 0x1212064148491123e45c8993305f1bc3f8e709322e19c3348d8eb1052428b9511663f93611615c45c7f11b04e15c8488bb2a22d2b13630ca105f0e70ae17c958b222624c79890951222679160ce4d93a1e645c3cc73a4241444d11122272274af95312639c669652122268892908b126244f723422c448f30da0fc8289b1a4af) (br 56 (k 8 16 0x13e22c8b9111d24a411a1f49f1732bd2b08b122444ca9652b23a4a89290c24d84488125e60c4bc748c32265089108b1425e4a88e91026682044589f4ac4884f8af1222990d1f41162e653c7391f27c578931369482e912a289c8b32122047485893922222c9b11723e4bc2e8811ee424c193e0c224c91554550e92064bc3384912618433495911252134309360a24ac898cf0de19c60c3591327c4d8611123060663dc930e65e430881136aa8aa2e225225207aa89262347d1351d243481112a288a11122c4490d10d20418c8b8f71d22bc799220913a49306b2ce174898f7284c50e721227c7b91704f4a45144f8c52ca40c73909252b08949393a465) (br 116 (k 6 14 0x44c8f81b43e8815148f92124e534a393939c8783e89d1352842bc5096753c5389aa4e1261844e8b1142879214a41f44088b06747d05) (br 46 (k 7 15 0x43484861103224348af0fa2341f446881142424a88e717115e2a24247b89b11a50a521ce45c3087d0e61a43688111a2e2204b1554550a12222bc378298fa02a184910cf0de2bc1bc3194e0552225393e13e154912250510511a204848334578912241ca422c2485291941544444445521a448310da0d62242a9050ca4088894e2421ac2a89f284c5) (k 8 16 0x4f0ae414598b113a444898a88690c613c4e8499663782c82f8591a445c8b24e26c3995e0de29c29c631160aa1349f22222229cb28411b42bc678e709b1ce3188893e1b44840ca4f92908c8b18613e084309110d224214c8b24c9d0b38de1a43188906922c668458a788927c53a221847d11f2521ac448312aa0d622c8988914f136aaa223dc669452341fc628e712925e44ca886d14726e49cb191311711ac18173dc4a4738b090308c6b27c644318b30d25848194e4086688b0fe3dc20439c7f03f98aa788206b2664a4a296519a1a48d0fe4d9423392b))))))
(br 79
(br 78 (k 7 14 0x878f71ce30639c948da1ee20e489111ce1ac298e622247c398e721c14c3e84912507d40cb105319e4a45189310e909d245c5ec49c48436869122448b120e8f85302f10e71443c48917584b98a71121d68a9054441a4298330ae1649282f0de26e3dc8b9051cc9323c29e5250309a39c14c3991a21c498499160520e4269121a447c4582b88b40cba8a215e26a4148aa2e14648475913224738a744467) (br 72 (k 8 19 0xc58cf15e48c4391707207e204a68cf07f0d65849290920e03f0a2a49455443687205a434a2925224588aa2425ccc494d27239c918f709a32845d112122c4f5083a3e40c97890a724444947591324e5149c9111ee1548941439c2249196114323eb394b1ea39c871032c65bc8f8b88c52c69195121a899070578313148a8f520e7b844891aa22a2435551ee5143dc9198a9786281e85344c15462a5e4544385d1ea8884bc7b8874ac86a12388238532ba1443984922a4946b4739952fa144c51152161cc288cf1b41945d06520a314739152bc454739ee2060fc29916748408908512248792506a4440fc859ea2226281b8810de1c455123126434738f53dc074828871024847390d424a307b9074547a8890f7174829090fa4348f) (br 36 (k 7 15 0x33c40d610d242c8b8628691447382112f19e18a0e51310e4151104d11e0b4439514840d6388e906910b22e19c888c51b43e91626c2e87b8e92421748291e5081284f22e39c7b90922a1ee5743dc250ba434739092c25080883509a2841085091f11e8aa4210e1364ac8f94726e43cba8eb4542a85d2268891a0a61ac20e14c551fc4389a82d2fa594748958e922c90942174b1) (br 42 (br 81 (k 6 12 0x1ac6285d0288c50da39d290ba38873a2241486839c8185d2244996226a5c42694d22a4144d419c8292547c49a5242481) (k 8 18 0xf71361349a9990f714e26c2d8de1fc3d46b06b1ea44c6d18a4144143dc82a921fc690f731a544319051f42245cc6186b212978f519911a899150890fa47d054444a46291121a284368a220a4d47395105097320e4348f9ee11241d051ce94913212408358888259732c24acbaa0658809ec182ba5620e2bc8f9032228a89caaa588fe1ce1ac13c2297d23e679452523d439c3586719e888259032262385b22439c7b94525e4088b91f1ce24c819112266648688496324e584a788b20e3dc4994223e4098a26a49c7b81e9112c253ccf1350b125e3dd2906b25e44d1145c2bcba9510d622e44493a263dc5ac2b17329e49c8ba5e1781fc9296d2ea589091ee838fa12f4a4409091947101b40e9621c428895a1a29c892121bc398a490d0ce21a3f8711f4508829510f71ce2c48283390747d2911f28a435092044a47a94d2ea0d61a4188da4248688190d2121127b9132043d5112345d)) (br 30 (k 8 15 0x452222bca88510e20a306a19c3f91f4a4449022c43d43388115e5084444396521a1fd291112a240c3dc8f1460948911729242cb29292042ca5241522e508ca89591512922c868890ce2bc45514444899592927a8da20645c868369511169089792b22e45489a220ba5098a20e41481921039252444578590d2544408a119c5c4a890921a58445c228932122a22521152f2ea44d113141a94d15119d1421acb0a1244c4ac5795d2b24a4508813a5251c41a43688b222478fa1ee41424d0911645c908879291491d21a481959136bd9512264851512120a4244d05f2ce4a47b88b29a1a44a46284529218a28c7ba0a5343109093314e16c1d8828e714c671160744d90222e5641285d1c4890e71161a4398811f465) (br 87 (k 6 14 0x7f23e5c48192f20e918e71151420d46286511a225170a994526e2987d0b321c314448a14bc58a521132247aa222221c43e8a111a144438ce07108a2c41a8fa19c908a11ce7484687f06221c908511422c45d) (k 8 19 0x9a2c42e9212aa2521c43798a454811ea272314889292563d441c97837226389120e71ac3185d23429c748350e94547a91e2060fc1c8c503a134b091114b3025d44a56725e1ea39c445035448d0470c614c7d1152464a4a48e732a554518c506b1c4888b98711ce444618f512122e445130ba4686228e4d4cd9331170743149481b0d62f894ace2522924486b0e91460eb0e25248c818949350e247ce75448110720639c510b18e718a4bc9185d41c7a86f34e508ce1424dc9382291f20660c1aa6a4ac11c6b05322289847c81ab24388f9d223e14c23e8985f1ac3d4871d2338199110d647c1ac890d23d48f22c48445c5952947c314468b89294844ac90aa2738b10a281f88f09428a5248c8b8c52841ce42c59917234a48893d4f7)))))))
(br 89 (br 83 (k 6 12 0xa10c22444684892906f23e518671944788b93508f2445185194219cf513921a414489512523343dc244872367a9271464252b) (br 87 (k 8 23 0x1152224d4710b22a24848b91111e248909732a21c46d0aa15311a3dc798e707e06c1b88b0961fc2f9264140dc6f0590be26c2106f1ce1fc4588d0e617c368490ba21c4da2219a19e7b83f0ce19ab08f322e444438590da3890a14414c4d4629054442887b91725239c438370de10c45c7b8a644c7107f11a1c44391e3e84287d0e21944d8531e615c458208fe07388d0fa3290a24a434ae9351c4930268490a42b84f1160ae4bc4285d1b418aae91b03622c7121c9109b0ae1214a48a87d45c3d44d88b3cc1b4418f508226c749ce12913510a978de0021bc8489101626c20894a4221a7b9ce1ea0e244c9788526c49c9490f0221f43791322cf3234a1) (k 8 19 0x9b8b99375ec959572661ea10d1105512620c518a10faba90d22e2a21544444088528c5449b58c28c42a122ea4842084f1d210a4984343790923e4086328c7a89b19c488628932be1461748f84118a408490da1f447c4d8861462150921c4244293724647c8b88b8a124c3e81345889115f1ce4287d24c594a48730ce15c7390f1625190e234f704988526c9789484311a4248724e1168b8184488a314c24cf53dc8f0fe25e23c1f89994919a4bc418550a23387b86308e234af8e71064cc4a4b99512c21ce9a90322e3887384522a266414b2949214671941148b8999ce4bc2364348b9ee39c279051f44bc73902234530e711a1844888211e19c469ea22a104818f52c445c328470de21c48c9b90d25e45c849ce1627a82e8514444bc1296f23645c3f84992f11a21d4907f4cc8526ccf))) (br 129 (k 8 16 0x46c4e92714f0815946510a3d49282149d0da2042191b0fe4bc58a2e27247c519212de09d4bc3f88b24e48487091a3e24e28c3185720445a0a43c8888285d24230c17461a3e15c4390f25e8b94e29e1444982e9422344e86313611b214938830e224e448428c50c5144a1111127102929652c44d8fe28e0fc8d8c31465bcb894e1591365b44ea5e2460d44d89d53cad90e2222c492a2e738588a10662748b87f14e0fe14caf8511621ac5711110a2247485d08306c1942914e1d24e90e2224141f88708e48c2f89b1420cd2b643d11266594ac95124647c938e23a48b2bc1744283891a22c21c930f52c44d4a795125e444909131052264293a204cf) (br 69 (k 8 23 0x2244d9910ca1ccac89b8932b23889120a23c4282c4ab89a957444a4b3e4dd1f14528659cac91326ead88a8f330a26c928f511e9481f4b10961bc15caf0fe24d0f0910e24a4888af12922223cb113a6784890e19c19c4792723e27247d4908d13a0712342996121618c4994210a4087a962949ee20a284b08811ee15c478f310e5384495125224c14c47cad93311a49c6910e428e90f32c656c999370f32c48f91e33e2344380f8d213c8887f09b0d61bc4388d0b23cc7486d092244af0ce26e4d4829172745899e08e0844888f0b8a5248c9d11518a18c46893246508348cf42c589ee2c226c9185711a1fc7490b11e21ca74843cc588250fe29c4a46790f0f32524247124621c4795e2243cc438cd1124843dcb1142274339261173344494b0aa5b4898c514e88a1a13713619a42a2e12621d2324e1622244688520a06f10a4994930a245171092fe9185888d28e41448c9d21cf721629d2b) (br 64 (k 8 16 0x26c8a91f20a48c588438c322a22a21d7b24a2149191e2c63acaa93518a2521fc428de10e2184389b0fe8d8b88b097d29653c49a52848308651125542288518a339ce23e39c8a88f11520a508b13dc414978871e620e4ac8587e11f3dc8d8d22164ac9a92520a314a106518a4a40fe5bc8da4a519ce5383195322a24c3584f13526e58c3488644c54c978e746c8482e82ea3e588f70ce678b292526a28a28c9305526a4948a9420ce494588f702e86b162b18f728449a521ee5544991b48439c518a72aa6049094514284a1a2422144bc2e98a334314908933dc8a87b81e85d10a9491e14518a3482a8f70d61fd1f21e28a5089786511220e8f8ce2362248f29c09e2847388621c5389292b2e249ca693520a4bc53c5092f4a43152146c9b0f30ba47c23c9291f22a3dd292c517) (k 7 11 0x628712522c49086284110e0ba154629221e6134b88c51124a471162578a49211621443188987f0822c42884a1bc454269291541fc1785192728a958c3122274c528428c224948aa1fcb684e8630fe21cc512f0d63345888718a554af08929c2bc438b133d11))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 114)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 114)).2 (Nat.shiftLeft 1 93)) :=
(br 102
(br 89
(br 117 (k 5 13 0x8b11a1e5372664bca884dd152a24d92714622e7791f0b108f24e8a8f5050a7249d052c2544f7) (br 121 (k 7 17 0x26a5cc9588722e484524959212dc7790f12111e2dc2bd6512221c3da2a11b1ec4892f08b29e9b817c8d21e5b88710f10a4e49d93710e2449f88b0ae4d8ca87b2c221c4689b2bccf14228c26c478f50cf2364bc5b13924a878a11465888791724e28d0b) (br 81 (k 0 0 0x0) (br 119 (k 6 19 0x9b92f2ae122234a713527256c8490d2e65949987f10348c89890a0a45c44c8693520a0fe4991726c1948b94e6788b92f0a12c2244229494148489ca1a7b89d91321a19e8b90f1132364bcaa87f22e415212c44851f) (k 8 20 0x2664bc8690927220a588328f529c19c4293f26e0a61c43391640c7b8458330fe236116229154149daa60ce1848984f14926643c9ca225447a83886110244c7b90a0fa48853c2d9229083c87d00f0fa488fe9788989c8611028788d93325eab85b92f08e43c32a6e3d89b91b27e40c7b83c9650e29791a24219c4849cb42444444908912ee4bc33a928b88a92311a42c4cc8595122a8889f89f8e646c8783285d10a8888e4ec1848a88526a1bc4550f02522cb711b21e438458912222b84991145c9b0f70824942e8f50f52224d9622720ceb99510255841f4328a25244dc4391722a8880882111a45420a422462149088d08e2b24845708d45c9b2bc23458845a6e43c134438612121f49088d05d244650610ba154b089111a2c4f529ccf)))))
(br 64 (k 8 19 0x1de45c67d1f0fe2e64ac378eb25e0a616441845171194e728c4787791722a47c0dc8f11242c3687f2b442c739050ca2248a89326c42cc688595a26c3cc858e72364bc3faa24287985725e39c7790521a1e64ac8691520a3aca310f2ca5448a8891164da922924cc7791f1ce42c7b9d22aa47c8292521a42c7ba120821941594908636e524851ea24c54c298ef0e223c5b83098109a6347790a4ec7aa6610a1548291511722a41c4f0de2122148a8871ce51c4bca38e75bc4345116d1b0ef2b25942d88922a3d48691621a46c9f8851d2224b090943c2143f88f11b26a4143284d0fe4549d93608a184aa86528a214e910523e4ec77a12224ad01112622c268f511222e8a8779d2214849321162443f9032c4cf1422661161fcb70cf23c4cc7390b4247b8890850fe3dc39d0911242c82932234488a11050f61fcc49652664bc7390928cd7) (br 119 (k 8 18 0x3ac3c8410a22644590f123242414af0e235c488a11492c62dc90903276424868d705a2645945ba0a10d39c5b95151ca70730fe2364844990a45c9d88b8c611a4588290d2121ce9088d09320622c469225389d9130852ca4251b0fe40cad11b206434849326784888192129c8787f0f311a144af0a72061fc631421213cc919171232421a4b7173122264cf11a458eb47c2643889114235c5788288722e2dc8488d1ae33c8b1d67b87391f0a5a8e26c868cf45c22c8b8eb06d154aeaaa59448c9993522626644c3d8790b61343dc2795e5b8cf4148785786d30239c44c7593325e39d8522e47c33c8f8ad06f14e45c678e70fe47c3486d15a2aaaa11229c3593b14247c0e4478450921642d96e2b44d86119e24505484b1) (br 129 (k 8 18 0xba1a4868b122a44421c6313222218c828891ec4443d8f522c4444290705d0f64ec56949222419170a722caf07b14e2a215a5388d18c9789924c2f256ca896529c8d92115e4cc29c239470fe2be53c3f933276319212a649822c57a363369099e09e21c1eca7977112a38908af22a244cf2a62361222242a9112d25651524215a484cf2a631a0a15a2bc6795328e19e54ca382b4cf2a653c6324d1735c4d8e914921a44428c7f13324a57c909ae53c24448c9a8a724ccf0a30f64bc999210ad28e5884684c94e15a4189133c6d39c4eceb) (k 8 20 0x14e19e5886121611e41c308b710642c538a3162229451121228a8679590fa1c4888aa28442c9a88f0de1122c4a390b45c1a49594547c42cb087a91f0d258a4e1393a4a489591f2268b90921a7b8899050f22349f88f15a24420a4489128c508278ad11e2dc8685688f16e23450a2e1124342351751ca70b28fe5dc8a86314e51c2793f24243437867c2a96d2ee4848688922a1bc932a679a6614e858f735c1c44c8930b1244428e90c2132a481c447962888368590d21042bc1042d8a724c4d8858930c226c29d251943691223c24c4d92220a0241095113642c4688f0b218485484444588a713226c8a8891254850d33c4cca498d2f2594ad96124e544a39110f50d20fe2b44d88f2421b4b145c1fc5688f1d2544a48993dc6b91f3ac8b)))))
(br 117
(br 97
(k 7 20 0x544a39350c21b48488491128e5452b25e48c2148895118a4986f2dc2145690523c45ca39232a241cd120620c4bca390312324e28e2dc9392952d1508fa2a358524939074550527c7385992114247c3789d16216649c249670de2844e9de10a5448f22a26a24c4e85711e4948392708d13a2d68f89320e28447a2a4f9221021fc2744990311c9389589d0c218c368b11a240d0709307f27c829112dc2c4819ce314a3)
(br 107
(br 123 (k 6 15 0x12f614aa95309e5740f49d9432920ac2789a1cc4e8a127c4e4b48d28a112641c9ba428a8508a349c8d8284a304f1de24c45897a125782bc6524eb28ae9735141b4a397713a2846bcaf85748446a2a46d29) (br 98 (k 6 14 0x1212ca1429484f0da1164543490522620c8186d0de8b8e725e0de26424c428af132458631025b8508319650ae8189384f0ae4fcb2a524bca3) (k 8 16 0x2c2174b29490da4d47390707b13e4084f86d0e616c4c91651439c9f92f20e20c22e1e87b22c50c909de5784087b1322ee22cb28e70be4bc204909350e651c9f28c2847d11a2ba5240c8a322e564978592425792624e20a778e722e4bca58730938314d42893e2bc9d0b708548495848a5e39c11e24caf132284a5a5221215e2964849f4a48988b2753311115e50c4089124e34a275050d644c58cba8812a21b44149109326641c3595e1224e8a393b04f4a428ca38811222844e87f081122274028a127c1e456885102274b74148b4ac2041ec40aee20e2dcd29271424f84084e8570fe24c5086524e41caf93e9484987f27626a1262b53b27d11484594578489472722849f1332fa414574a897d4ec594aa90526a59c9c93351caba228184e88b08f0da2d64f88d2bc20450857b2658cb745d15)))
(br 89
(br 69 (k 7 13 0x1321021f48f0ce15e3144c88f1bc1543c9050c507a45482a3655c8f89495727247c4dcaba76778671150a248424490a0a252485170e911a3f9570ce7b92610a49c7b83f95f162214478ef24e8d8428ef2764dd0901711a3bc1f86713223c4da2e10a8284d89910a3bc2b933444b7) (k 8 16 0x47c478779271d24cc8282e96224c9f1212aa2845888f13e23e62495949454628f511510a3145892f414849ee2421043c8849ee26c4789f05d0aa5884c8f72761cc9289b314e707126647c44c9c8792a2ab91503924227236a4689f4543e82152125e94a2e242222949ce1a21322f9051062ca4a47d1151a2388428f22ba4e48a87107aa883882985f0ca2643892625e4149589327c573dc23c958244a9a2e1c43382987d222414999514bc9312907e3a48a9051112ba45482ace4cc3a41e82b1ea5748a9ee4f84288287913e8a92f23e25e47d371bc7f05924254406c3c90526e488818fa25e244338712141c4e70851364546f0ba6295e2dc26c4c87910a4244544c8853dc478af23e22a49c8f8b127c454378b710a2c5052222422c49a90339ca3))
(br 91 (br 119 (k 8 18 0x9095526a2424d4108250b2ae89c93524244c611130630820c55d102164c511a1124e4ae88d22e568a28ad0ca2049f13220a2ee51c9ca4615a27c4c9094ec5b12126a1844d8d228a4248b88113226c850890da1e44d8851322364acb186918b15a1e96244d11091a2645c369351350da4152913546c5bc91909226a889d8b126e22e2355d3022e256c3488d4ccb19131330b126a948c52b69ca4218a5089992322e414448691424283683d27220a20a2159310548ca9a5244d112bc55c55c2386b0be23c228670f64982c8c52843488495b0da46c8b9235bc27c898a11210ae3d89b13b0d244c6152c44c9993b2461a48b92f04520a0f62347b86926690ac20b2509112149d) (br 64 (k 7 13 0x12b24e27c2b44f9131627a88989b18a2c47a8d222a20a5695121208a4c88a8ad11c2b44c8fe09e2c47b93327c930930de23c8517f16257c9389789324e41c9f1290a613cad9151421744a47b849a5e428e724a9088389f20a4542c4ad94722a3692f4d4a3) (br 69 (k 8 19 0x5689d11a1e4b986f0da1a4309572765547a81a5391ea28e5b4d69992ba4d49d905444a48ac9052fa4ec9a949485150610d23125649d95b28e5898a22a234428632b64d44f92306d10a234af96324656d590a2184274309d20c20d48a85798a3d4b14a43a48492903795e424a488541441457d8109e1a44295b12315b41484a762666fc368852761a4a9a9290863c3693b28e3d4b109331e4eca4a428ba6e10a24ca791b08d22a28ca991b11b22aa4a5210a919131210a9a428a96116246c16c4983310a828bf9212120ec82a46958a39291ea4ec4ac9494d584a29490af29224627d3b1392e648d29485173dc0a63d4b11291465248b92348527) (k 7 13 0x12f1ee4540f4a787b25e1ee45c3f8991361ec8a846918888e722e22e5145508d5742c43dc572669c88491120a45c5887a0a244458a2a4987b91722a8981992f22e3dc0d2514289ee2428b9114549393a20a4444a41ea4251c8a93528a39c444739a703d24224e4e8591621d8fe0f722a3c9450a21ec4e87f1624984bd11264a3)))) (br 115 (k 5 10 0x5188b9112424484487f07a9988b9622747b8908389332c4274c50289624f89922e8195b) (br 79 (k 8 16 0x1224cc919130fe1ec4e891a2a2ba2ba3a4278e2274508b12420664ec1e8831468a80f5292ca274588908a1455052068381788197113a0e2498172564ec59c0f481b4e1fc1d8ce48c6b1391111c48312f1ea51464d2313920d290338a126c1d85690612635a2a22d171711de54c9996b2be48444c9084889c9a256490a2a9185189ca5241c2794d28a454a48b397f2a64ec8a9332ba13c83a422564cc499de8289d90720a54ca18509452a2918d129209e2b4839432ba555214bc20cb591545cf7) (br 55 (k 6 15 0x4e489897a3e17c4d41c89d22a2c4930b113a4189b0b12260ecbb8470b658c9d8670f628c8aa22544424908d123e4442c47b80f1360fca983594d29e224588429068da2e1ec8b) (k 8 16 0xad1323dcb494518a4a42c557115132244948b123c8b1a22422c42c4d111a4a4279132064d8829932fe4ac8f8672ae44444c88aa62422c5170328c52ba5149a89e214818b21030f717c9d9511629c92126a4542748f8f52b62c49a8909352722c51545c4d48989d1de2c48a89a91545d11344928819291093bc8d882aae444a984dd532e24aca68ef13b4841c44c8a31de21428c8491b48529165162829ee292292ae93b2a65a422a234712a621488a522927b8b486b56c4154505891f18a5243d10a444614a2a2aab85683d0e22521c48890a26e514b4a2a8da2e4592626e2a20fcb79650ce264314850564a5230c52529d8a89091de4d43394d2e255c4dc459131de4c92b2764a51f1212222664244e8b126a4841fc4989d162889a241494a5e41c7b))))))))
(br 81
(br 107 (br 129 (k 8 17 0x5b4bb93f14727c27c4289330c2fa4f8c34ec5c44c8bba7e5d44995f1162bc9d82a86d22a4f86197326e9091b3140fea388716728e1fc9aa2a25611457a36484a709a9151472ea4d49c93b44c06c9ba424fa6629e4fc5689d090a6e5d49f8870792b44e84f84f89353c9c8f65953b0c88850c29f8a130c1ecad8992ca1fc4489316522c484ac8712ca4949393e6288d84fcaea9214e9a91b444899452b24e493a8e8285393b13a2b22749d8a74944c94721a49ce7) (br 134 (k 6 11 0x4542e8c51862749783888124c454458712bc4bc449892ca24c4844496516522caf3cc484e714907a2443989912113e5244e4911b4458c0a6a55511) (br 69 (k 8 16 0x57c5f28e0da3184f0660d61b4318612dc40857cb715e60c9a92910e27e27e21c208610be51d1524a49c509e622a264278c510a1844090528e1025842142783326e17d113cd7715c2ca1e6a7a96086b189c90949c2242744496729658ccda52878f615e2dc7b88702787f49c8d8f305714e57c9d8931e6bb8f6908a489d1154fca785651529e4d48494b2ca51c8992524c60c3d9271273dc1ec288712ca9d8b72bc1e41584f24e15a57857a4a2564849f8c519518a4cc4e9a527e498288ad2bd152129480a22da2a1fc0c451d4314726648899314594a395d0710f24dca393f454934449f) (k 8 18 0x4ec4fca486311e13c3f8a71421264fc5093b4d52907b27630d1509310a23c3f95522a18cf709327e5249d8810af49c24c618ad0f2204a4a4226a2741144fcc51ee5789309a92b0fe57965126389210ca926524814541c46283892620490a121066e42687b0830c41543d8630ba194438792444a47110720413a9494726a45424a2729d96d4a4485154fc2445689d1372ca4a4a3949454849ee4989384d0f60843f815c2106e5347913f18a3dc8a93b26a3884842f8790e28a87b244af414342ae97d2c64e4b28312921b49a87b38a05b4fca48959370a23589f8ae2de4acba93751c4a49f8ba9214eca4a6627e30ca39370af4cc7f4540a22a88a8c31e42428a8792440f48291511520a18c3d912569262421b4828a390e1ec2a89c86d1c45dcd19432c64cc2524bca49431265353914920a1b4489334553f115484890448710ca9f8912124c98a888849111072124949f96d28a60d2939c9f)))) (br 115 (k 8 16 0x14323e4fc3989486d10e4fc398c341c9391b11b2122462e92f5545644399513321249c652769289d89b1863dc850838a10f649c53c93a8e24649d0b4d414d451472122b228490a4a5144d4a28da40a1a24a5745693f1510e64fc92a422425bc919551ea8889095d4249390d1213dc204929290810fe4443c89d2c642c5d54b24e9a89080f06e2bc53c9494749c224f7434b727c1cc9390b2924848688690b16e47c611210871322851123e4342648590d27e23c4387b87647c2509121aac96f29c5549f90d29e47c9c8f522226a4344888310e369625989a93b24e48448c8892127c4989f9772465149c8af242444a71662764348d933222a388717129e14e909110632229994723649c2045689d2a23a5252c503) (br 89 (k 7 16 0x49c848b113222a4ad2315115159482a522364248f9231a24e4589ea0fe20c5885d10e414a11291061fc2e84520a4284148513e22c2de185491a27aa162de61c9790f2724d49587a92b47c4547a8828ba5088d91f2964dd111111ea2844090b21e0c626c458872c417c4586f1362648783f09a4444398a5b8538630ce20c378870e223e3691e2144849786f24e2844c89105124e2561040e90d10d1ec91111214c52bcf3) (br 97 (k 8 18 0xba2143f8931152424d44549c93520a17c214438791025651f1fc938b10b11092368f9266889390f0f624c508588932050d10f16226c3786321a1b46289d08524624651c879a2126868c521d0708297b0c63d42e9233443682e86d43441c9785889343485a1e4789f94913a1e42382da7659c43824c97a6a34495a223d44bc92a160f21c4ac87f08e58c1fcae9152b20f4872de8f88794721a4d4358368f5264908d10a392f1fc2385f1e44949592f23e0da3d52907f48c812dc47c47c959210e6628f512f20a4544790b0be22a3144ea1e49a0e10e2045646284e8768f88f49c9f07f28e5bc4990f11b2a227c8692524219d0740c23c9785d23e2b44988388124249c9d90521e29288a062521ec4384785d2049186289d12221d2b12626c81911434a7) (k 8 15 0x8a857a0a51c3f88a97f0fe51d231150fe2143792742c454525452120da2761fc36a2a49c849022524547a9624f89486f16248c858b784393b1264295924e5552f0a4a0a48c24cb12164583c92f16222c6289d13925e5548aa3e2922529c83fa2a5788989d2aa4993e9085949f25e4ac5883693901a0e50914713e4e51524225e564af93b08608651d150ba46c52453c93a5e4541748a93e2c52111f2f2485094140854ed21212859a21a22745097113222c958ce939292274959474a449a1a24e58457857b0e444b88888adaca4d446c2785f24c8790b162688939152b648ca592b26e4448982f8af24e5890b4845745090b27252c878af434f3)))))
(br 87
(br 104
(br 119 (k 7 19 0xa983d21213c8893b13b44ca89592424d49c91b2061262dc8985b2ae6ac8791b15340c278f622649c818bb92326a4ec439261fc8b09f95924c89927206544b109f2be4ec27c9da4244c9385894526a2e25953924e91a6629a47c488c2a2e5545892121207a4240c95909e45c399232428281a4429452ca8290922cf7) (br 103 (br 130 (k 7 20 0x8f88ba5e4cc0ca6bc4da3645c1caf25949a83d8b708611626c268450f242a2a17426c4f9372ca1ec1296127e534aa93516245413e2b4790ba188a6b0212414cb893544d111032d226ada839839206c68ad1532d252424c6513e2b51509b12627c72440c2f97d33ac689aac8b148426c9983909a24509) (br 139 (k 6 18 0x89136634b698f0ae9c91114f2b226c4c89109115426c9d072aa81f86f1321f42b86d0aa27cac89d21a0941ca8a3d49a89099526a8a87a86d0fa274b1) (k 8 20 0x2869f9571622dc9b8b993f162c48ac8b1093455350f726e27e4d48f93724428ab293545421c3d49341c41c49a06136274b14e48684f9511625543490310a0a68aa4221a5149995127e0ca4fc43aca28a4f92142440c26d0f20e48cb291f0b726e41cac95d0aa1b48183c95b0e21b56521e2b2b69ea0f624c8187d0da1364ea8a13aaa89f89f8912141e9511c535a5f426c4eaca0fe21c418a890a1c4369ea515394244e42a9554342248d93b1364244e8be8b12a2274d084529aaaa4213f21e8988389f12621c4c8712447a8a28f5575354bc2749a89194905d5dc9f8250724d45541c96526aa796d27627484a5e2ca3d446d3527e5351309326e554ba89f26a1b45544d4b093b2b48d93a9083f9030d21374ed2145426c8993b08e21c7a8b72c511))) (k 6 12 0x4fa722c49782d85708513e16c56a1230a4e52122a918a283d09a4245689090a45505059c3349c8a87a8852464148f11518f0ca54c3490a2b49320c59ca89651624848a92b2364cc8488a92b2ca424a28b14148b)))
(br 119
(br 123 (k 8 16 0x1451121a4628b11050d218a2c517226122484a88b148c870b10fe1ac4a4e911220a4c84495a26e57c9182c49d98757d391052524e4918891322b42b0c51cc2a22c48ba52524868199230ac15c628e6c98a624ebf93e12b28a9191310524266c564a894548d5d08d214b709f2ca28a2ca2643c88d5c47121a11a908b1090aaa434a2a2e2762141891f22e2525889109f5241a44589f0e6215214145c4908911625448d822e44d39162244a887a1cc9f0b29192626e49cb094f10a4145e46291f2a65141c8389212b249d2945c284a88ac91f4a46052148cb3) (br 143 (k 8 17 0x12710e24e4e8c512b1b42c8b114e14257cbb88726e29d3b16e0be0ac99a4627c28a919512428185386296528a5e4594a2b2e44874a562265683d8c516222211e9fa464cd5d1371d227d270712423148512316215cb391324e29c8da06458108450fa23c4c8652560f62744395a0f223c5685889f2129c87f06416e5244789109e829131710e244cac88f2c43d113109276415210e25144890a2464ad0324c44cb294526a246818a288893b242bf9792264cc81b2e14e45cc394524610c81a563584890513918a90845885122544b29455b4b3) (br 153 (k 7 16 0x1350c52fe4345b8a71264253b10a13e4248d8b71ce35246c9193b16e4288d26a948869e61261444c8c996124e2450f56443c9d87b24e29c2dd230a70f6798e7027a5248473a6a5542dd1b2c42143d9452362a6484a79591325349c92739ce912918a49c2dc8b26e2cc59c5b85ba7660c9393e2765885545b93727c5885b93710a2cd290a715a2aa5e456a6e9ca462522149c94527649ca9a1282913) (br 148 (k 8 16 0xf60ec3588b13e224598a710927613aa887124e3281086515a1c4851450e249cb088514218a2143f89d2ce2845392729e8d9173a445c4997127e604868c52ca51453ca2aa2ac88b95108b2dc1c85b8e708a1748913a2362dd0927628448c8b88b27646c49c4e91b21c5088490d14e2244e84f053112425272363d88d96e1421669393e6289f91b4d52118f07d0e21e86b8e61ec57ca988489316e9d93713c24c4789914229cb31531424244dc918a72ce5dc452429f850d771322864ec9f2ca93a0a05907a224438792dc3887993f24650c2791b2b214c8b11b1ec3cc5388949c2469f90f23650d3513727e09e1ec9fa760f626d27414b1) (k 7 15 0x27248c90829d3b2362dcb19532264e429cc991316e46d2309339d3511116244c919451032e658493a723a48482281b10e2c45b8439771032c52322e9089c9092aa534248b124e4348991b0a71424ac4e49b90338288a46b28b391308509e2dc168b113b2860b50310e908ba8588d7444a994d2367393913722646c5344391316288889a72918b78b12364ac5ccb092b4e4ae90f29279945544c5)))))
(br 89
(br 121 (k 7 15 0xae4449089791b21c4e5171170e244482a5225643c4391745423422c21839106438388390aa1044888711a49848871226444991362524fc9194f222244e733c938a488d99e4148a88294210525e9492b2a245493a4222e4ec90905444a71290e710e3884122a26c5388510d10d5340a90508d98921c3c9055249104291f23689905444c5) (br 115 (k 7 15 0x14925243440c398990f6434624ae89b4452f15921a26487055122748329252de5842989b09a4a442a4224221a4446f10e10e40c998a10e63d8888912647488f29c5cc928552b245c135211393a45cc2a92521228a3d4ac94d0a2424928f210474a6624221c74a524989292125e25e948872b61225247483c89107e214b995d2a235ab8a4281849871122868978931224fc90a226281745398a2841c52912948448493a1218a45c50929434f7) (k 8 18 0x2984f9030f61947492911a4988193926425e4e49a9251d246c819321e42088b8f724d7303d0ae4d83688d0ca0f2234819710824d4931372ba15c42936b088a9612e646c7b87b957236918a78a64bc44c7493640c24c14c498fa0fa4944d8249232063293228aa211a3a42e92505744c8d8f706d2e213647c89aa2514629250652b23a4a8a6a0e52f1150ce4bc4555118a91818a328625849aa0a26e624b991b11348c7b90509294d4bc82a7e8492209107d1ec388855742444e48194f0fc136bd89157447c84a369784884899f22e1f91b44c4a44d93904926a3e91510a2441149aa2625284a0a8888a90525e27c4d94d1032120482d0748aa134c50da14e2e88a8552c222a13c9f1153a44d89b92f10e5849d9110da3d83295124a2e92215924645c9aaaa4944a43da2a4684591105e17c10c898c524a0848287b194b08258370be1ec419221262441087f25e1ec9b21521)))
(br 69
(br 107 (k 8 17 0x4949b9272ca4cc81915133244a888a8a71222ba40c9a99b26e3d89f0cf0b419e46c7b27e49ca99e627e1bc4f8b724e11e2dd5b45c194359350da23c1ec3986d2b42c84787b0a7314569531e4084368791f450a529088b8850e25743c8652364d45682085b89f1e4478ad10a9082b89f0ca23c910852845248d8c514e33c388a159415c8d87b2c616e50c9d8cf1154fc9f24e16e29c478c515a104498538931552114294a0a2224847991712120a8a93344c54c4988f2362865445094522a43c9097f23623d2919e434f7) (br 91 (k 7 13 0x1e9451211628b89c95722e4450f06916247c62a4e1e64149a882ab20821ac9486f45c224469624442889c87b0d61a42351510a10a4148b87d44428926264cf12b2664ec48c54d3924e4aca4a2a2b245c938852e648c99a521262b4248850828284486d314454288550d21f43c83492623cb10571623d442458a462145f4a994929a4cd21544f7) (k 8 20 0x14f21a4d4878e91221ec4c83f87b0d20a64489113622248c8793327e4f83886b2464450d07b1322ba6e40c2348a8912ae07e5cc819610d20bc7a82990309e0fc3713655cb123641426c2c5570920fa234398349712c2c989087955cbd90f2b629890a367488a81d2724a46288d0421c48884a43891a4149b2144ca2e082264a885112211a1e4498912721ac3e86d2062156121a1321cc4f88d0fa24c7986292111a2645310aa78819ea438ac9151624ecaa8e911510a9494908d9172148283f13e12448a422522650d3dc4549c88923e40c8790d1d2244a7)))
(br 54 (br 129 (k 7 15 0x9111a29c589172264bc8684685d09d11a208979222c52111710a4d5490532861a4978270ce22a438a74445248884289d4844ec4e5230a24ac8894524e998c50ac8d646cae9627388891322e4549a8898d2234d70c50ae19c8694914e10a4d52109d2ee244b090d23615c5390f38214e2aa2224229c2841f8910a2628aa9352366791139c284104509ce54cac91335c7b) (k 8 15 0x10e22453c670e2554a282aa6a12210453ce720e6b9150c52ca5144a4e711e1ac4496e162274cf0d711e174388889322841bc4388d11e2746782a8730e24444551b224514cfa56419733cc3143c8f322633c58822aba2228d86287f19e208588cf0cf0aa46c1cc8d90f2ae4557354c5305389909e1043899e26a46ce7246838948a710e49c8a933162958f62524bc5890d0e204f162b187a9492427b97b45c238869631d23dc8a921162838870f521a1623142a87a8d65747312b266424839112425144f15d15a939ce2f653c8983f8f21ac7b8448230725b48386b174d71072264348b88b9352225d491a2a1121121e4b08b157456a4e5b813d0721e1ac4188725e4443387307913a1cc438e90d67383148985e4544187f0d60d644d6324e6b8f64f885)) (br 107 (k 8 16 0x1110fa07a49482899a5645c8693b2064547908292f252454b88aa16c398791ac454869ee2263dc8b9350fe4144842387b8e21a42d9050de4488d051274ad12921a54c8b85124222e8a88a86b0fe44d332dc1ac14c2f8690d65b8f70ba0e23dc2c81ca0e1947d11a0fe24c3e85921a22e49c3e96e0fe2e8f20ca41c468791ee248ae87f20e3dca113a4183982d82b0e639ca7937434274908978933152b12144c24c9584f0f233c9b9134541e48393b1150664e42e8791fc3591358c2220fc9b93539ca9862ab22ca33c9a89080a1229b9711424950522681840d0526a4ec8992f49c7b) (br 91 (k 6 11 0x7b0ba1e4588832c607e2c4918f544448caa92528a8689487f49c8488990d0b10aca884487925228458a4e18a0842886b1421e458a2a0424544248a8a20660f42d8830fe1e4b124cf7) (br 115 (k 8 16 0x9296729245c869091d24440cc9288187b0ba5bc92aa2275210910ba5442788722e106594a89d2628869030e620c544b291126a388839d25884e8b10e245c889252ca4247a945095a462c406467c838e6574279062b22b43392124d3f1070a611a4d87b1ea09e14c4d87b61ca289a8f528a3fac69481624d50d21294a4e11248c819270cf2062ba1e44e90624c3142e92507b40d590d60ce9d92748453c3e8830ba589094cc49cc99090712fe868299511d22b48492124cf7) (k 8 16 0x730b63c86b1ee26a14ce92420d24443987b8e21fc5743f8731ee1e89d2b44eca190f07353448440c2fb161cc48a0e3389490521a09e4252122a2c44948a90d0fa52428ac622a52458a060365bc12427ac62225bd0307d0921190d0b120a4d48691524283a2e0f22244ec211621ea454a492145c1c50d3dc444829211621d24543285d1e42c42893a439060922b44c89122613c4687316d09e2b48a8911322385688d09e15a24c2f8f21b88a8e91222c422448d6329260448a42242154c495d4350713909e24c398279812c64845511a0e63c88982b1060dc2b87307f12260cb998b0560dc0ba5eb78488991628aa2e4d8488790fe0bc4186925e0fe4bca191543c1583f9051061a5630791068184882e9210f224c3496313c158908a98be1e441a060b8588524511624e879122438ae93520a4bc44d150560764386e2424a4b190509959c4548987307d11221e329870f29a8761ac4450d19c7b)))))))))
(br 104
(k 8 18 0x11324617c9d88492129e44c8baa63cc46c19ca28f729a544908ca5544293506710a3fa5e07240ca49210421342c87993914c3c8a79850f24291a07311c4588188b19c838f61161ec22c512de1064fcaa88b08b43d1108b09a8f81fcad0fa1e43d9264f89d8b110e27622e7b91f2222c44507f1ee16c4cc13a765151511b0be4ec3987f07920c2b82ba2a22c4390a478779571212268d8b10b621c454a284390a8783986f08221c588791fc2c4479164d8ba94910a2ca23c9084712640c9192f22e2221fcaa9621ccef0ce24249c8788f0ce1bc85a0e0fe27649c8f95a23c3389327cc3)
(br 69 (br 107 (k 8 16 0x1bc438b711a10b44c3d88328649c9f10521e4548691713221c43c4cc8786b454b70b70f62449f24c2dc9989319e3dc9c88b9750663dc45c6b1155cca68ef11528656c7ba0a2b642c9993f1ee498af9530afa0a0de8bafa68445d4d525211a44544f97122651c9389285325627ca3899236a48538cf2b654d2109313e45424c56a428b95140c33c7b8870b24240942788704215c3d90b15322e42c6794d20a5ba424289389087d3bc3f90321e19c8b88d1ee23ca1) (br 103 (k 8 16 0xb74145888b86513722e21c7322a2724cc438611530ca4552152445c9f8f347c6905126a434c288f8c22d81d87b07b4541a44c83b22a2c9390c213e2344c8128e91ec5f0fa2e646ca88338871845324c5944390527254446c8289f92947cab92311f10555c9c87b5352103104a5542987b312594439994448513527245c4292112326a4384393f26648c4c93e2c5030f320652c3bc8886f09f0523bc870b70a68b9032c45248590d1154a4429ee2c25242449f2523bce919d2c25d46283488542c8b8f721a40c19cad95114e3a49991f1153ddb5117103314348818c5222429de90a762ca4e43d8e921649429c9d8f71712c21f49323e0823dc4c88f27642c43a9227e749224a4a8a8a1de1b4a989d93729664c5b85b0212144da4243509) (k 7 17 0x52c938898899262148fa2e2764dc23c9986f4450d05b22e24cab8b893347d2113b24666cb29491054248f9452261a42c489a362761628692b24658ca290923e1a489889a1e9c9110512562763687b06128e1628f9211a4998799331472c63cc6116d4b1991051843148993b266908908d230aa290a7789993b0d224c424450da2a64a48a92310513e1fc1851524c414858c384e4a48514d2e234a422160d247c49a2a02724c8f87f24e1bd052c4f7))) (br 79 (k 8 17 0x30c6b82d8e71ae1fd3316725e42c4ec9f91333d0f11324a48c73a061ae15a3c8330d644c8286193b49c30c938fe2f62241491300f1ae20aca92724644c7b1d2818738a71ae2aa414933dc15a35c39d271cc1cc3393b24a44c33c8b9ae39c48c828d723e61a062aa5cc8f8ef1ce314828a71ae7b84290808cc7a0643c1fc3d87d06e49849c51ce740c4993f2663dc479ae29c4548f88720a20a9c9090c892120e8a95119c479864885385726e14c16ca793b13b0be3388a90e29c44c2d87320c8b81e46720a13c5691724d0307320652c9f8830831e4848871fc878a784c9212264144388980915a4bd1740c4788b8a6a522b48f92b04f59c97a1e6188192110e20cb390914e738978531352724552b2c247ca78ef2665ba2207340cb783713515a8787f07b0a61f4414731ee1fc8314f22a1fc3d96e49cb1) (br 129 (k 8 17 0x5506119e7386734e5145086294735c33c6324e4141ec4382787910e514cf0e635c4ec6324e418889510b11ae8a8219230ad3bc8795147c1fc349072a22348a86508723e1fc4843f92522a46c2f91f24e41c631ec47c97891aa244418439d114ac8393208725e3bd210c25694e6189192b23e2b458844c438e75443087385f10e604bb87f484484ad33c5148f91327620a51c4ec471212225848290e39ccf13c4e4444451ce51444d5114524639c83a4a17c6324c41414e8b90518c628629ce4cc9b) (br 119 (br 97 (k 7 13 0x2a86d0ca0d64bc16484a0a4c8918ce23c1ac62951022264318872145848490510534252473885484868b29612560ca5244c92b29cc510925e44c3fa8e2c42c51f49c53c888792c25341425f4a6a523cd5128e2228f88f8ad136252244a8842a2247c8759c1fc2d93b23e58c9396244d0f) (k 8 16 0x4bd2120a0749d92323e434898a89132769f8978e90c625e435090911d2a291346c18c4bd21099244f70429390c23dc3dc998612722992605322218d1b1124143f8f64787389915a4442ae58450a8a49c47c50a1248c8691106b2de4cc7492105b242444cf27649c6321e3d94e2421ac228690ce0650f227ade24245c319134e45245dc9d8692269090a26a10c33888889a424289b9092662c4bbade8d8a2917142314ba91326a3cc5891143c35c4391325e52c424a292f29635c5b0e91624443284510a44d0f1ecb71132922142149322e4ec4bc9a8978ce2c4a59131452ea3cc4291343cb70d796e29c39c6715122628a998a70ce398c649c9b)) (k 6 13 0x23c4891310e2c490890a364443f8438b143c184488a10c522a5947ba0e224a70731ee104288611626786b8411ce2c45083587b0fa23c4a4b10fe484889863dcb7))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 114 closedC1_1 (br 93 closedC1_2 closedC1_3))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 134), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 94)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 99)) (Nat.shiftLeft 1 92))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 132), rootC2.2) :=
(br 115
(br 84 (k 7 14 0xa193b1232e63dc4ed272963bd6113b29658c7795d60414cad92f2da14733497a4625e8da8217628c2e8a713a19e46d61202a2891272296514519952722bc9394713257c9d8388da9cd38225e29c49afa575410f25e449c5d967146b0a5272921) (br 72 (k 7 16 0x14f14652c5e4c8959272504c2a5e1612aa9d97926e2362852f17927e46c9ba8a2f22ae49ca5ac22b264452caca5e5549bafa2852536449c4fc91963056184a19390fe46ca70a31251425052f2ec3c8db51c90893961127554a393930a514f7) (br 76 (k 7 16 0x52c334518b488b15e565292366c80fcb313e678579ee16e3dc598a7204334208b328e28c2dc458f71662d21c4af0af0e2174651431265bca59ca948518e546d4124e20e26ca187f10706226caf0612d229d4d07308241c4d8af24651c8da8214eba8a585d34229c308a5ad29293916924a51ce519a5089192714f2bc6c84d94f14128c6cb322de49d552ea24e2ae49cba95e3644e8ca51501) (br 80 (k 8 18 0x5386124e286b69672b62eca58d483d2da53cd694313b6356114f16928ca58612ba8089f94b2524ec5b46d9672c252cb4b424054d2361661b456c9d2de1fc2ccaf1432c652cbb0bb2ba5bc4383d48c8da8227646cb49270af176909615d49c88d96924e55cd094329627e2bc3f87d19aae89d94b5844bcb48b32de6643d9831b66844e54b4a454ca59612725d81dc4d9463346d86d88b14b2c24e49391b14636c756854749429c644979b214e2ed251ee59480a8a0d652c2886314624e296c09692c2514584a2a4a6c83594b2be4ec28c6c9361a5471b6484e5) (br 78 (k 7 16 0x36c808e50c632c404b192124646c939071b24788d96f0e62961cc810fe4848094e20e46c929212462869787787724a484458f720c1ac4392f26c28aa085124240449c9189b53c4f9461ee4844f9965d89193724e1e42887d25e1fc4bca6969272144939213723a85514b494594aa94511b2de52d710a327252c94a82a3890945404484939ee5b85d8870e628c6d8cf1ee46c4d8c6995136614678f748451501272494af) (k 8 17 0x33c3a9252724a42bc8d89b30c7b87b96628a494bc9391394a40e4a684f13e194ac95528a22cd909b1b21897625249c28cab93f28a5bc8d8a29766c9250bb1b6248678f2b08918c31b21ec3388f1261e4518b31b614636c3c8cf1ee22c28cb30b31b655c67ac2388c20e22c62ec45aca1e47b9452aa46c564a191b28a55d2505b88b24e7287914b0c22ecb2a4a554a28db5844eca192706b176b28f76048108b06d286578a194f27e16f4fca195e3a89f9290d9146d894b12f0c232a9a146604b78bb554a2a0224e4bc9b8209615344dc9f8bb5547b867aea49521))))))
(br 145
(br 103 (k 8 17 0x949410ea329451012ea484aa87928aae8368bc937514949212aa1d47324a13e44c2e86b24221cbb1812c2404194898870ba5786125229cd90899964840a48d81491b344929212bc5383f8cb1672425d9132dc9d19a2c21744085386928e15e4ccb38714bc898b08715146582d504c292915915e44c54c3e88115e634cd494909523264bc2f92513e22c4844849b174484cb11b0fe2a43088b0e64e8753142824043a88b1b64d8a718a16626ca08110621c45c4a0975194a29250a29252bc539b215e4e8c55bc1c43288d226322234ca9294044095524a5489289295e364538a933499) (k 8 22 0x23c4f88d9412c6438469712fe23ca797718215ec789f3022e628c4e9432ce60450ab64a52119a0b61dc628d913e13e364bb1411b24ecaf1812ca5046ca366182a4b798a27c948948a34ccaf857a766584789f0fe1cc6098119a6d84e89128a61c808d913e4cc498a787725627cbd8a692121d0708d15e29ec195929a15e2ba14495b06266344578e5535732dc51c6c94d14216ea28b990148441ca18c513a484a0901159282484808a192528a27490ae25dade16e8d98655c264a08a7165242505012ba41cdb4bc458ac8a31b2334394808439593652f16e26628cac8ac93b22621c6896e658994dc5e462959242504a6a7e14236c584898e515e604c797632c36c978e54cc4fcc18b30aa564c08e525e304d90c30ea4bc629010e54cd210bb09913a32c871072022655930636c146654a111a286146b0b22564d88a18cb404750a311627c368db121274ac84f87313621ca9132628e54a527))
(br 148 (br 114 (k 7 19 0x12f12f5946d82287507d14636c53aca1849c9414ec4dc359852e60fa28c5386143ccb0a3364114d69950ea2e25a4a692109a2429ba825783087109b146b98599270e614629c309212725bcb18770e64fc7792730d3b0a686054d042104ac8b2908a30931c4af04d92710e5d8439612bc519b2468a58b715e2ce2dcc896526e3bcc09612b252cbb14624e27c5798116e28ca09965485184995e51c408a716e0af3bd4126e49c99) (br 98 (k 7 14 0x1d45b95307548421cb9a5e14e26c4188b0fe2dc36c6d15e5182a94b21e32c4586d14e3bcd905d0af1b23bc751165d8438a30af17451c6515d20297859c59480a5e678579ae4842e8a31b421c658a314e2eca11610d729632cc893f24e4bd651e4a90509b24e4a08b28cf2762665b46789f14e2cd010ba548b726430c6550134a7142894117605419e3289917615e33c6b84d136c89610af14636c399421e5652724949d) (br 146 (k 8 18 0x3285d0f212633cac8f628c19e3bd652764f8a593b13b28c308cf0e22ec1e4af2341464fc3c98d2ce31a4fc3c8ea115650bb146308db15e4e8839b22de25661d4b0ef21e4fcaf8a914621cb18db634cc8ce8618db4bc778579534fca19075a49c8598490fa27652c7517d12b14e2bca18ea41d696843bcb288727641c30c4fd070f6518c38a720e51cdb584a10a31661b628d6516f4ec33c46943176578cb5c41dc5d9531ae3bc9b94704d1865a4a38ef26e144408552dc4dd3b08789314e9f8af20e4dca18aea8e27e9d8b728c1f4409790e2082ad9432a628643d710508a91055d17d26e50d694bc1966b8ef1ad1cc5795d36cc1) (br 58 (k 8 14 0x9d96e1cc56c6597629c4cc5d8a712f0bb53da95c42dc52c4918614e2dc32cbb205410cb1261ee32cbb184bc84d9611461ee22c498a31c43c84d90729e6a4b093b1b22763655d1848d0b78af07a3884e88b1de3dc598778c30d628c4e8712bd4124e4c89f96f2561b632c7b8ef50c20e3986154c59cad9431435a54b1672d654c839432ec58c7b8b70cb0b230c398612745747b8cb0e62ccaf15b06b574b494b1463dc3dc838e493a1fcb49022ccbb15d1ee52c5787f3bd410b30fe2dc56ca093f0e25789596f30e4fc3093a2ec49c5bc7f2764fda914b6b42dca98bb28630ca093b27e27ec3b1ab09420d71b44ec659662dc2de618bd92b21e56ca69412ba4fc9d94221e4fc992bd01) (k 8 16 0x4385392618c4f8b31072ec248771270e624c2c8b0880ab21042e892578618368610ba408390621245785186d34a30c33c97b3a388593642cc4f8518b32bc2ec811b6608790af0b317632cac96715ea983590f13e24c13ca99de2cc51a76282302878c3a7627eac99e16d504ae93b126979521ae1b4598499010931860442c8ef0e209f3329f96f2b2b68e6186939532bc35c4bca596d504779592a40c22a42ea0229cc116f16617430cc13a2764539b24c89995f14653c7b94b06b1165d96120e1761dc5485da821b64ec234a9352208c214432c4f86b95229c5d982186bc83d86b1e49d))))) (br 109 (k 8 21 0x504b38a71663049394f1272725150f0a320e5c49990f2264ad4712115b1225050729e25641d0f1de628a084d2aa1d4508509823144e462a4e0d22346289d182909ee16113a28cf728253ca393329a4850110f13a334408f733c15cbd8911ae272514b294109e1483993924a3589c99b1391226b92633493890941142538a28d1122284939210a12723a9ee242274a09451a267859cab86913e234274469ae6d4498470aea28750a111e2344e98509d1591154525650d6f242335010f70ea4842089314e28a8087b87714e49c990f7284594999732764043989b28c30a539391ee488cd2cc2cc538b390f2bc6686b8a751c939861732447b87b942394ab85092508a4e8cf314624b497928204a1844e8a12f215e5e44c89d142808a597928299a8a13a5144c8652fa929213052f) (k 8 23 0x13e574ac8791730caa29751730e6624a097529a1d48d95d13c9092510113e614a289324a5041ac4983916f2361b4c4985072228278790da3a9251cc992723143449087905646c3986902b0e624c418ce264314a7093242504b99392dc9d1892022042e95909f95f28e5ec4991b29e5b43899d5947b9572faa09211651673268982d101514879792b2484c52722b2929522de1d49d92536a694c2975272484cd0ef1365e4c88651a2136468a92b249416c2f8a90e223c338cd1ee41d7314116654c548750d12742757324a579212ec5c45785991b1024c89f14e07711a8088128aa695d13a494d9)))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1 (Nat.shiftLeft 1 102), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2) :=
(br 42
(br 136 (k 0 0 0x0) (br 80 (k 7 18 0x5710e224da890933654168ba9ad2726c87985d8af1eea085d9632763022e819caf1362cc538c1181175171eeca8b793f24221c858c116630c798f708746c9986184598710e1c43f8930ce18c3b8bb146738f34e493afa8a8b489c8c32c61fcb48af1661661c4b49ee0ce53a821e639c1c8148da1a45787387ba82645ad5243dc5788714e6d4892c225649c51c498a715e2ed4908711220430c7145c9190b36535) (k 8 19 0x878d710b28246c979ce26c34826a4e4e7216b092f10b22a4bc499035048083f91b24e4bc1ce8d9752165b8c09232164bd0721e5197636c22a1b4090ea4944588a9331152660d83591533a6349285b08e1948b0090b615c6d1231e61b5611c44cc979591590828a9254841941985707e1ec3cc2787b0ec5f4c49171695048b13725e4cc9087122a1d46d40435c4587b26e26e57c3a87313b246908b48751ae38a2a2821b6484c197512621c5b9b530a97a02364a30b70821c43d85d073062404404b70e245936578be8b71ce6d48585ba2a0cf22e5794117617533c6b86d9231ec518b717618a024949a86129c45c7b8391e628c5389b0a722e36c4d8ba22e40c45c4d87b1463dcdb11713629c9086d89b2422eaaa13629c16a928a9251151121fc45490861112498d708aa920909e68a9ae40ca3204c1)))
(br 34
(br 76 (k 7 16 0x3dc9993525e22a4955918607f1ee24c8d89a074b48a30c23643e9020ba1dc1d91b0fa0924083b89b0750ee514ce8ef24a1353911519e11cce84d1de1ad6905d0ae1342d8930e235c7b87d104af0c2a08a705d0da1f423c5385386d5149287d524c10c30cf0e46c8458a32960ee579330b728e4cd491b216e44c4cc42c9996e35a6a4ec750c230511) (br 96 (k 6 11 0x8a86b9360fe48c9790b1765184cc7ba8a49428c8a89b595490a314917641c49a2a9084092122a1b43c95d2c480911) (k 8 15 0x4ac9998117b2ae58c4cd81594a08b0985183266c089b2229c83e8810f21025b8610af2224e42bcb724c45c3e8738cf444ac8579170fa16d41102478a713465488857a824e4564bc8812dc538da0da2bc4085128c1465648184787d13434b322861b65e43882086226dad4e439c9593309b076585792fa888458a336426c348518e715e29c3983b82923c3101b93646c7b82914e248458a31ee2cc538c22263363dc6793f0faa09272b29aaca3a9211990625642e8930810af14e23c3699eb28b2a76276604c497d4dc3b8538af4cc594818e714f1b46ca6a0b720e3a9410da908b895928245c9a8a711e33a31a4d57117d1266b4a3ada564710f29ca2a1261025191514e17445c6455934228c9a85d08b94714e564739891747910f22e39c9a98910f3224d5592ba3ea721ce33c538a30d201a1f49da720c424a82076136ac8cf1265044cc9c8192823e95d48525)))
(br 50
(br 136 (k 0 0 0x0) (br 72 (k 7 13 0x4e4548c1242504564ba8c128218439c891b29289190b12324e225453024549086d93916640c9087b921272268bb149365710a92762cc48d031472161ce5cd15112929452daa08ba2663cc9d8878f31ee22e39ca91b60e2598c34e4ac84485d9ce564b69394857d1532665e4a49590614842ec8b8b31ee35d4111b2661b2b0aea71475) (br 84 (k 8 21 0x18224a9090b0a24049c84784d08f302134810621444d9151250a290ab234229c1c8598af1ee29ca2a2a16e2bc53945495410478b79260c24bc1884102a2044586948c1ec4096d0de73873a16678539252662064fc53a463182686111e4545988314642c0745188b24c2cc5b8830d228c8584ccaf16639c5b86714646c935bc1844789b1463046b3cc21639c97a7e53cae8d89452ae5859d12f2562667bb4222a495593029d89289290260497915062144d91370ee40c4986322a42c23c5ba463dc9593b04d88316e28c49a5e18c8a90b27649c95a8a8088d90315e29cb393316e1a4a78931151360721bc610220c46088a8b7404f312f39d495944e4a08a0901514ae85a26645c3ccd497322eb194f1330e29d9591b25b458c999214e42da4041b86b216454f310b1ce4bca78370d66793b0e7524ac9275957d) (k 8 16 0x8111e40c7386308622e3390b07f0f30ba6788f22e4584794e01c52f1361fc4bd072ce3390e29e1fc879e6518458a71ee26c3c89093b2725048d92f0ef0f228c9b14e3dce70e71de1fc692dc35c799171ee33c8d95d0f724a7785cd151654947b9b610e0dce28da0da22c739411b628a9cac222a5944548b8422464ec9592f2d21f448cb28f32764cd1538aa098513b07d1b297927515011270b983131a57ca793f504a487539c276739e60ea9187789b35a1f499831495212bc3bcaf8a30da4ec9791705d26636c8092f14e37890901282174458f61e62d85386f40c3dc2987d1650fa2c88b0f62dc7788594e3cc691652062249d90b0bb21640ca3204c1))))
(br 146
(br 26 (k 8 16 0x15e12626c519553229c9411912822486105a1b21845d0af22e0322e89c9b215e14414a422421a4678d9176308fa20e45c879ad2b26249a873893364790bb1412cc278998a096242c57c9c9172926ca6a1f4459ad0bb0763cc439711ae30c518818d92cc5d24423c488d71ad4e4a48579694844e4aa89b2c218442c3ea42c488a8d7216a089085886c8a719e478871744cc858cf1b2104364084290e60e408991082ca8fa0a89990b0f21a44887d1b235d352a41f40b52135a524c1) (br 138 (k 7 13 0xd91362826444d841020a823495222e3cca0921272508a48830b2284248a90c24e4678d926419e23c42d2116e3045cc908d25485b8832f23043054915e3649c85926445c909412564e4a113426c2c46c9071411a4a90b314e41c549420a10c22dd410a71b6504a48bb13628521224224c48691b62e63045045b9692b2448a11665c56513425) (k 8 14 0xa59572d235c5390b0ef28e3ccb48d7216b186b9572169d8538bb1632764488f08725e364538a12a460a920b25248388956429c5090b1761422ec309122c42ec5a48911e2c229ca95243bca095b1662a499a729a9210b98d90ce4fd390c2644a48a390b5041fc608af0b11463046305789311e678a72565490b1472166d85d8a08411422bc89152305495944d10714126c2ca40c9b15e3884385311e3bc4ccb289997642c9b20e508858ac9551361c4b2962216694aa98d484a08a12a445c858a98e746c438a312119e36c38933282578aa9410db31a684a09551345086d8cf27e5045d8a14e4b296219e504579692ca14461c579de46cb72245d)))
(br 58
(br 76 (k 7 11 0x14311b272236a092b322184a72162363dc2489a91526646c0649986d1461248da82408859a327653c9788da920da1dd412728896e1151123dc7705713650c2e8771691361dc3d22c18639c97a72594aa8454771151350b43d5047113907733c4e4d9444af) (br 72 (k 8 18 0x12f28e19c2ed0b2662be4ec999ee2b614e3dc588a311e5d881966188691ae0ce4fc618b312635c2ed5b20620699a422825649d8692b625e99a7236449c2ec498e71ee8b9211ae36c45c7b966a488d94911e45c9990f20e42c50c5d89320e42c879463dc6d8d70f7136444519661664cc838bb11e56444888829112da94e14622e5e44eca30f69c8738bb1466c9112c53503648f0fe43c818db08f2366196224c58c8d8db102236478289622245d87393f2362ec85a0e11e8788b28c23c0f87709b0fe24c8190f19c5051b0a091e5c42e9912c423cbb29c2ec6c8a98b136c859212463ccb31ae8a8859231ee35c618a32c255463439c308b333646d152662b63365dc611ce5e430c5d8a72babe88d9335c5910d9585490d92e2524598d744575) (br 88 (br 144 (k 6 16 0x63cab97329e52cbe99527e42c5b84d99e41c2249b9715049c86d88f0ee3cc29cef13624e41c6dae625e3bc7999517121622c5bd411dd5708f171454b0822c4da82584b894b24e859ceaa911) (k 8 17 0xf726648c3cc998ee1cc3cc8b8e722c18ca78a791722a4fc1891616f25e738ee2661253b1352664550303113322caf26c33c8588d91506212439cef16630c448ba0926648d96e0c60648f29c2bc1e85b8af1042dc578624ec1dc9d92f29e50c6128c2f242cab9360a45185182911e8a9b23624ec2488a90325e52c1b4454958ee19e8184ac3695e40c196649d8958b30e618c369150c30da4fc7b91523640dc9125410f28084d87d07628c9d991256336644bcaca50c29c7399b256b082bc358630e646c5b8309162cc9b14f15d15e39d990c258ca314e3365e4be845a8645d355051109b1466444cc888cf1b2144a3afa624d68890e722245c538af5e444d612b21363dc458a30bb1365bc9d8f71b6565270db25e4cc798d94ac14e644208713dd1755439ca98f722e6249a95917d0e2674c89132764cd4145539)) (k 7 15 0x35c7390f0ef1464d88f1ee1e44ac85833893206a08478ef19e9092f1210be46c4852f11e43ca32ec1749c8311262dc5184d9de146368771330f6266278570bb1463b8e21ee4ccb28998251b248c3b8db0ae3894958445c4bd1b26649c8a87992b12b2764cc8ab625a428c770daa0a0215b33c998518820ee48ccaa021162666d87392b26654cf315931291a2a9095e1ce42c13c33a2a2fa5944d9152461aea092112322e46c678020ee5ba024d4a7))))
(br 138 (br 26 (k 8 14 0x8310326c3dc771824ac1dca9a022361ac08495a02438578e710642c9084dd7914e5659526a348790b992b29e16c4387114f2e64848391e348791740c21a48f1462dc538499030e61263597311e908518a710648c6ba02368458db18243c6b865436c5d08721615a0e4aca705d89a23c3d9361b623c3d8c314e3ccb307725626c49839c931e642c349ae2cca92442cc3b9c92b2364608611524041c4149390c220c690f21b61e4209222424042e9752da4d49c9591271ee41c678b31c43c8911b4b1) (br 18 (br 38 (k 7 14 0x3791b0c6174438a78af23c3dc831534045988098216e29c90901121202478da0a0a026849086120e4789594e348808290626640c8b995f31249c2ea4211e368808af24223c4d8a72ec5cc2e82907b28c538bb3045b9122422820ac909864e45d86c8a713624ca90f72cca1) (k 8 16 0xe70623dc51881a025649c8d90738a34e48d9012b21ee405651b2588909010e2164588c31b6304418d215229c4d8b317630ca10a329e2bc7b9b92921a46c83cc5096922e1c46c95e4cca486123c1ce0de1c5af2bc5393f0ec4ac9190f1ae8189d90124222e3dd412ca2d22820852128a579491826d9120de21c3483789310e175210a724628d010f322e4844790114e42c404a32ec4d41ac2ea424e45396e1e639c538318870e60b42e94610e3cc8b8f71071eeb988990146db10d916628c710c25885b86b9462564846b89096629c9312101d086484578a641c8f2a42241a42ea92484524b294122e514a712611e24c45c4988f21e798148a25d87b8a72cc2bc2b8799172ca478798430acc32846d)) (br 54 (k 7 16 0xb305229c518a79020d620c408930c29085107724e43c7b8a314e45c6ba0221e45c548b315e1ce30c2f8a90fe2cc4d4af0b30692bc5353c538618e714e0fe5d8ee0ba40490a5622e5c4ce87ba722bcca90b2428394216630c538af171126908d91350561fca0a72142809590a31422c96226a204148478af2724d4b894216499) (k 8 15 0x16e484679010b316e1ac838cf0874042908216633c9b07ba824846c9621464ec088290b22a44590330429cbc8af19e2c480853921164208209020a4418d213b1e64ccb8917524ca8538af0ee4cd4108b27e2bc549714849c94214630c858b71063dc2bd7105229c2c8a48d92725c4a10a7282284c126446cb992b0331062bc6c9972425cc8391e126538b988d8cf20628c5993633aa78598b70421a4ca9654042ccca959484146b287b89350490995304810f320e45c30c598811769a8b2a0265429c57a82292909392842dc50c8315e37653c8b97326abc8a11271421522dca78539825c4508ba4d549141564555392644d)))) (k 8 16 0x33c2d8f709993621c2c8932bc2bc4386128c4ec59cc7b225847388b8e75e426cd911b4447910b1ee126538858d236428ccc9811b156445d4122227621c28911584505912c49104394f136a084f26642c488790d22dc40c738af1261ce24c6912219e24451a72588d92a432e504889610c2538a31b232a2448396106111e244739b2548618a30f721c318b719e41c2dca70912cc1dc678b711628c538ae124b11b44cc8d83b9132364acf71632b64fc9995e302655030a913620e26cb091e4cc2987b4e442c998713225049c9614447d)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).1 (Nat.shiftLeft 1 107), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).2) :=
(br 84
(br 98 (br 72 (k 6 11 0xa4a09851b25149c94911b25e21c518f71b21414bc438a31ee9c8398f714653d490871ee25e53c7b887524519151b4454ac9371ee4ac45c3489f25e9c8e71957d) (k 8 17 0xb452c438a316d34a16a521a4564948e72da0b4a2a7210e274a282d1ee4e4518c23125945954505a4a4614b292528a40c59c45a4eac8f710b13e5243494525646c46c871eec09132049788592b09f28cab9332260f352ca29592264bc4a4a34fc39c9794519644c51a363dc3dc3f95e272564a28f70931a424c45c67893136348d698d2fa0fc739322088d9132b24bc4bcf7204308ca15e59c7b8592f223645ccc91315e3dd811320af104408f75644d065849b022bc4c88235a46c7b92f1a439c8592922604d1a44c82a3dd95275411952265a47b92f1335b403b2f2ba8ba23649cb6aca2822ea4cc9386d5b42685aa48b68438a3654ce92f12f0c621c878cf1e61e68dacaa282e8328a3105294044fc658929851045b49494114125e4a4c29b91742685a19624c1696d65442c9485d08228c978da20621c518f227521)) (br 138 (k 8 20 0xa586510b44c21cb38bca26308a49411493cc524b390e1e446d134047b8bc8631ee1e61e47b98913aa490122e6087986789b141304ba96935a3cc2e9011943689d4840ba2043890e24a46c8585d44c808f71b24843cc53853901594ba8a594f0b26647b989234350daca93904d88113f1ce40d670e2439730e728c65d130595792d25054b17924e60ca39410e73cca311b44d010798a3312a491720260a8a4a433c368831463644e9952ca0d2594f3133182a392922eb688986b102624bc8858f72264fc8d1173322bd250d6821c9b1743683b8870da29c498426e414b5218d42c798692525d43c8799292165546d5252156415913618535524be8b99170d61746ca720a72347ba821ce1b5210e714e42c898f71730c6134674290a22043489f272306d695f0ba9091719491) (br 50 (k 8 16 0x3bc9f90325646c9983591724a24ca390b266978658932064cc8b855c8b42d1313324a14ca31bf2ae4bc8d9ee1ee28a49c9aa2e39c28a8b8cf1cec092f36452c298b2b4a53cb08cc8fa3dc518999271463dd8110b2be44c4c8b489b2da97879a3608f4bc5186c9032960c45181b89f0942d0cf1e6594518e758428d814d54517338a574b09a112f38a2e8a58a321639cb693b594594be8a34d47ba82808498858cf29e2bcf70b71ce518b08a794b13e7b8591f4bc94109798260cb398128218440ada0e265ca7893873a7e24c39c7130e62c878af58497ab219628c3596929667429c4f8af2963e89397930a58c1c4b19850d65e5812d252d594d46c43e93330e4fc3c8610e2304a0a4a9487388d13e2743e89125e2663dd4115325e6244e941266a28ac8aca52252a0a4a9c921) (k 8 17 0x20e4ac8d89c94910e4a451ac20862bc21c51ac260434a020a75248983dd29226b089f91725e1ac308a74047d165256364b08578d911e28c419af09a0831462784610632c4986b1ee1c9574045391a14e4ac7b889a1625e524b2a020d224c40852d171ee4cd0114e46a8216e164248af0da20c404cb1361363085b88b0d620c1b4af1361858104f8835144789b06422c738cf25e3dc3988314e26c26c2d901106204978e72064383913e3e93a1ce0d21348d2444a4899590e24e452c4f9b214e1849a92f216a089492f22e18cc112248422c5384119e2164bc67aca282948488a33645d126159126305291224681dc8188121627c97a82304625452424e88584689d5249089a8a392f504679211f46c9bd2521392522e82e9795042888d242ac94509525))))
(br 91
(br 96 (k 7 12 0x13c1e857c3c8812da9091b2568a8a3913282455170a796528e45ca29370a7a4244d3322c4bc8987f20293a1621e5743e92f2da49c5784585b09f24c0fe5792759c9094b454524ae84f32a2ba9d8af22a92a522024841e90b2524cd11) (br 87 (k 7 14 0x53ca997b1e65648b9572261325648b1de2b226c9787b1062ba3cca312711744c2a83d9462b244c498492346289922c39c9788312618a9991327d01139126574574c08530da1941688d0f2264b694644d1109789b13e24c13c3cab26289c86d24eaa8ac89f12b39c898a08773cd1507b14639c9483487d0ca4953909f2528a92727521) (k 8 16 0x6291515352ca286288f13e4987795f1210fe57c8128253c0ac4a52110e57d530cb2725043b8ef44c1ac931410564549c89d9412ee604859291412526551548489a664048b0a38f3242a5880a2a44d1b11529a5949a90125e0691ce1b49da426191349c22a94894a5e49c49c94a024e489a1e1325b4c086d0aa20449cb693a1864bd3b0a089f2749782a89f25e3b8b6242664a08cc87a4989b9211654cc8d9e61374a4c089b87f14e41c97b5629e484a3b0e5d42646192122a2524544ed2113b26ac0822ab24483c92111a2644090626d27236738328510224e49d9131811041689c91a1e4b6899444a3)))
(br 83
(br 68 (k 7 16 0x8324e1e4498cf8550ae3cc9794528c7b8948a326622e4dc5189ba661ed152066d83c88f0da0aa24c3d946458ae90324e6543e84590125e1f4369595549d9290420ce28c2e8368d20ea3cc34ab28aa420f20840843eb5213b252504b28790223a93565428c1087d242c0a221460de16c51a663dc7788309305b1263a89d11e0ae28c7388f1946d08f1ee28c499164888889f22e1943dc858931b2a28a48931e64a48ba2a60887) (br 149 (k 7 13 0x7d2763047b8a315e40c22c4392f1b610e36d4d26a888608814a4554979112521f5210d92ea36c494b687d4a49090b06104a45c4885d314484a088b0d91ee4895e2422446c892a5245cc158436c9490b121132444948930a322c8195e22e364b4911304124308912161e63647b95e3041ec618d91ee3047d5859109fa7639c818af0e727e504628af4a4264458c51828888a9290f21f43a8c548459) (k 8 17 0x6c8c12223023048a9712ca4d4b48d90611323051128a565a909c97145c7994d28e4fc9991b25e49460894939445791892f2124188790d21144549b9b108a1853511b2da4449495926a40c9910f236364818978f71b657851a6e468814041ce4449108d91121e49c9128c1548089123649428cb2b5a24eba93a28a534a092112108a5949d2521d44098a2663cc24cef0da36c7b8778210761bc3d8488da4e8808911464695e05d24a949172021e4489213056112922219c4589f0f61224bc4594648439c6c9030552049d1290ef19c438f312f0db1fc8794625e4a4319012226c89f30c40c4983d8930aa42c6b1292169083644990227d2f08128cc107b1e628c1548d1012642349791706610c4c86b20628c4f1212662446c9de3040948b9590d646c614a32023048b2bc9b)))
(br 87 (br 76 (k 8 18 0x7709e0f4819350926f45bc1e8492663dd4527256412436813d2923649c43c9991723649d452063c8d94044049294110107a50449882388358f72da3642087991727649ca0a8a40c929822525b46c8112061049aa2209a494ac8d92224889293507d2523dc2096d0ca1e492a7240c40c7993928a0c44a43e87a125410d909224c9b8e71e622e26c3d8f35bc999272065045c446c93aca36449d29206504248ca25240d35404364948799892823dc3292516d4a47314522e55492a4e40cc112926a4e48996d1b265511114444a09372563cc1b51b2c64fc998a31171164dc369290d90b20224a56d4441894124a1de364188590da0da4a50124a5056f1cc244aca0622e39c488db49c75) (br 78 (k 8 18 0x2de1ac99897917266898f71460ca0a4358949150d63d825e67b3645c8d0670d61649336c8d81d43493b27e4ccca93744ca49292361552ce46d1726e4d49992921e22e1b4a092926a3a8e61ce5cc1a4751e61e627d3313b45c8da2a13e13e7392949c4eca294f28224e60cb895f282534e723681a02292494b096d02a1f454c7529a29a1d4208691362025188f2821f4e715b0424cc3e9010e60ea654a994d0ae9f83993936c368ef3cc524a69551264ec5546786530ab68c527231239d274bc194248750db0da3bc498751043ea52908448330fa1ac378692420b626c4987d0de1a82789f0fa738c5127115484498e72823a88aa2e2722e644c928a09132e645c9d8e74e48d86d2428a8c53cc91) (br 72 (k 8 18 0xa32224e4908909de1e64e4939211dc39c8b1411792264ec5e54506a49539121222818a097725e13ca983487712622c379e6629274cc44cb992529e22c7391b13e2821743398532a564504ca89b24c468a48ea5cc18a24cac9b5272ab899a9e7983589f0d217427c5532a2fa524a08ea314e74ec5cc57d391e626ea08504ea93f1d45649328c89a6a1b624c4f88345d1512722627c9789384f9464bce708b9710826b42e88d29a555390ea5751136448428d2712f09a5e49096f24e3283509324e58d151331266548a9351d4f7) (br 70 (k 8 16 0xab8ab8da0c49f8d919322a22a44d3545c52489935332604248f34cc554a293508345cb38f749c8d83a96529246c1b4a49890ee2921dd6f1cc9a851a4e27d2f0650f70e69aa5228a10628c564249610b46d0f711224c4ec269652f28a94d1e44d48a91319e1f4b088983b95529a3c8f7146809b249424c6d8f719e1043c88aa4a0f20e46c9255843ea720f21d4928490792ba494b09010b43dd810f70f23ea52388518531de4a43b8590774043483a8ab933236574819354047b929125410504b085a25640c929269d87f07f126364929411014551716f2664eca088da2a4acf307708222c195650fa49497a5260828c552ba12645c999032364d445ca6b02575010a305a1d42e87925e1f4a69b24a511) (br 71 (k 7 15 0x8892111730422e4e49990136c7b9216047989a92f1ee6644bc389b248475175242242008c11b43cc5d1131e61ec6c89319b1d43683c8d90da0088a9410ea1de3dc2e8751263cc691c44a4c094d1870da80a42ac8978db1823dcc29212225549a8fa0ca4549c8ef0f617545) (br 81 (k 7 13 0x938d9252454a083b8731ec4049f06d0e64984983d92112639c9a8c54a41b4f327618a1cc36c2b9264ec416040a47b86b1b21351d4799154044547389313e1746281699520224c798751b521282ac8a49011261ec4bc3b86d3cd45) (k 8 16 0x1170f21042ba2a0f21b25942b8b2a024bc888da1d440ca29150d20f23283c91319e79916388c08d927240c3e9450aa1e41642a83f0e21e662c8b2063bc7308b15c7b0530ca1ce1e48992f0552062b8bb92f2ca328da338a29332063647b9292ca22c1283d22a6089093b19e0f24555928a1e61ec348fa1152023d8711d40f4a28570f21545d0f30ae45c678730660358c119481a765f46f0f62783c94509e364ef0f329a33c8b890959282404388ea1e63791b22c9b0ee20624c9987d0f24843685520222e33c33c948f729a314ba945154368791c44542a92922e514c111528a4bc3282a86528ab08c50db25ea08b09390f25146c9211744045248ba2a41c369293042d05b18217422c2f89308a3149387b91364c5322e19e1749489b0a624d2f15c9f))))))) (k 8 21 0x1848a9391260646c86ca7e22a01559082202444268751b28d84d9951022a89f92913e2761b43d86b1e6184c50430a65b4309810f61aca28a387f1ce4bcdb26c4546c89f23c9d0411292044986d2ea46c24c9491b5044e843d6313a46d012224c87984452f24e4946589084f24e24e978938ca2c2194b19031ac3f56c878a792738e66c23ca391b24eb7851081274ac89309b09d242479b628e39c314a792b29646c3f07723cf345440c49ca392f2e25347713b25e4d481963236889b24882042749f49c6189324a266a08a496d2ba4952120229e29a194b2a02244a092124a978266484774ec274933cc27c2b8351e60a43d8710ca5f4ce98513a5741744e9712f21c595195104b683b8db22ab29254a4404978db0ee24c36865444c1)))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 107)).1 (Nat.shiftLeft 1 137), (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 107)).2) :=
(br 136 (k 8 16 0x16d12224cb89350ee2723148713936c554a093523640c808bb30c4d4a592127226655c4cd390c35b4349a94bcb713926a2ae4e52f0b71861861149d16646c9192f12f0c32dcbb2ca628ab9410f25d49f92351c6089c8499392ec4e93b15e48cd93bc2dc9195525e2ae5b4c089b93f15e4f89796e808504bb18255c9fa8e25e4fca598a17630c9fa7215e1532bc9f9572da1deb79474e4b09b28b88d87b22e40c5b815d392064f81b84722e2dc9b07d2725542e8c513e46c8196237a2de40c9c8ea1941ad6d26425e9b88722e11245d9f0d125e4fd1b0af13327240c208af4d4b116e4e85b49a9334e48187936420c5d4aa8ef2723e8b08771365d499883154164779911a226c4bc8b93713c4382785910e64427cd10871dc4d8831553512f08f1813062aa6a1363a91248426c2bca689b2de23d650aa995302a08394d4b12eccf) (br 144 (k 6 13 0xaf8cb17656ca68939012765b85858726e2ec5b99e24e33cef1370ef24e919b63dc2c45989d96f27e478508c52ec4f8b724e36c20c598bb136678c342c21c5491b0cf3bc4593714642cf3) (br 128 (br 103 (k 7 17 0xcb16345c8d9371ee26c46d810b138a46c628bc9591125a44d9371e6a2ade2c61e64c8b119d0d2136b19812de9191b45413cda96f27e61c8d93540c4543296d1ee40c3e8819471265a43e8b688d2f2315410b2a6e8d99522a42c8ba8a246aa8499412061f45151730258c919154d4a91372ce26eb789ba2e3dc6590315b2865d50f2c616e15e9ba364549197627e40c408b39692a45985493745c8588193f22e60487a6a48c59c5d8a9454d9) (k 8 19 0x312504588871862cc3144d4439965d8564314b29892aa46d411455349a8438a9236599e640c5b46d450a0614259c9d96f4dcc38bf9932de4d53314514515c998751652d255457cb2959112a2adeab9b613a13c469973060f45d8872366189b92f0d624c4dca69af2dab79412c62aa2be5654529e24cad9411661360de504beb06564499762a41d46295930a5d52355c5bc7999712656c9b92f4fd170d103a2ec4f9812aa2cc658ad8448995644da8a4fc08b22e554bb2be2cc65a6a4dc9fa469395e25e594658f322a0932aa284628a0a162a453c628a0a5e54c47a4628242c79a6e454bb55c284b698f0ca56c9795710e13e2aa2ec8a89f48c5098651c51c4e97321648c8a996939332365b83393727624cab95b1374cc4ec4395b2ae565151452b653c8a93b10e55c5893a22a60a1e0871669f8a128a2bc52cad9762dc2aa578a11b213e5654549cf7)) (br 108 (k 8 16 0x45ca590b06511a244448a32046a48b95f2aa42c2a47b8ef4fc6790321eb084c90321e28c57ae22f2124388778af19e3689f9032e252cbc8ea114b11270e26149b82e9662045489907724e66ca992f0e24dc77a4642c5c44c84d90267a8a1662c249cb18711624d4a195e28a584b18ef10228c58a462066790f216928a193f19e55c4097128e42d1516133a634588e52da314284ab98529ebe8468b108226449889624b885bc8d2a60ee51408b2226a38981162625791711525e422c3e9621422c4b09270b12da55cb8af25792f166778b38b0a4e2cc2ccef18a54cf70b889e1ccb684d4b127e2a52f33d39) (br 156 (k 8 19 0x689333065c4a08548991365b88793f24c1622a462a8e8185b8871a22822dc5893a2a53b13b2ce51c5b8cf09d12228c549531424d417621c49a8e50cb193f33c9d85b8a127633cef494ab8c894108959cb98ef11e2e6678a310f19e4fc518c351d2f26e798f724e2e65549b92512f24a5d83143396e394618b789112755cbb19ea38cb8b098f31659ca593f32c22c479932c633e3bd432bc28659c284388cb15583155274b58a94ec5acb98cb1931de5cc0ec2f88b19b16e658ef2e6b3847ac650caf49cf745c494a293521e4dc9384c8a7a8221c9b917135344234b133c33c438d12664ecab9374545089d8ef28255c938468990b632c4d88733c8a93722e28e5e4aa92722e634a094d30233cb698510f454929624e8c5117394db) (k 8 19 0xad96927e2aa314ac9451b64cd5726e11e5ec6289f29e42c518f323651c998a390b2662a52f2965b85494f1352c64fc608af56ca398124636c999de2ee4dcb18979731968d84fa0610246c43849a0623c40ca388723626cb10932dc9d1773025a48a94f08728e8d93713732c59cbd93313e819762f624a3625e4248a948d3f2b640c2062ec439b5514b4a5e36a4ecbd93f4cc76c6d92327e45499a6e2b625e8d9152665b95e678de86b2c6152629251de4bcaa8cf2764d422d3f12552c2744787713632c458c313e1ccb18cf27e858bf95b1571de2aebe967356a598f26e48c9a9632e64fd4745c32c2a46788314227cb28c511628cd98b716651460a662be50c598a5969302514e68bb32d1715e46cf7))))))
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 238 ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 107)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 132)).2 (Nat.shiftLeft 1 102)).2 (Nat.shiftLeft 1 107)).2 (Nat.shiftLeft 1 137)) :=
(br 97
(br 81
(br 135 (k 7 16 0x13525e2c45784d8c525ea48958af19626c5088f22a808628710fe58c4f89b1961829d8368c508122a49ca786d0e226c2bc4389322a508c5155810c11b6644205650db13e1fc3287113262ada14e2bc9f88f1621c420899136aca5246c4ec9c92911e59c5389495e344f3) (br 131 (k 8 18 0x286534b191528e4ecae94f2e23044fc25273ac627e31481a76a084e91521690845457935284608650a12be314368b71ce2bc9d1872c646c3786520426c344368f624c4545789d26a236499422764d42849a91b1bc4f9022ab0223c4c8499151361363449d18227e2745b8e715e4c82748716e4081883a88f1c44548115510249c8a8d12646085a0c23443447b12604126c3b86513e408711556d12b24a51c7385792b48c9c85797528e554858d92924e48aa9e25e4ac454738db206a094d2469d89192f1b2938ba88a83b2729391b4d4910871ce1a21dc4892323c61c368591a2264629751351215d4658a09431b651c23d231ceb19032442643644c9ce17c4119c4bc9093513924273839c410412344ca529f83a88d13211e0f44c8d118a364190d913e0ec912bc53461ca09394d44fc408871d40ec3a95e22a24c5d90b1b227c2c8411360b258c3792506f1ce4d8b713e32c810e63448d15559) (br 115 (br 77 (k 7 13 0xea58c728a292746c21c94a7e378b707524e2748d84ca7e4bc328551fc4781d49091b40c62d3f1320752c4234711327288f12f22a51c4784e9622344c9b6228808510871543388f14722a2e22045111e3943392222a23c538bb1623945d09fa2a23c4bcd91324043f8ca3b88a88d16335e0ee58d272863948d8d3890a762ed4f17328a4a53f04690219419d4f03d1629f88214e6d8de08149c49d1b23c63) (k 8 19 0x12326a4a45151500a1025b48a8b70e624c1f92f05a3a8b39212c61b46d81706d07e9f8baa5e2bc4112528a36c1f8af584358b697313218cc38812361225784889310e58c8d8af63c4d4a29291626d8a602a184949011621ec4c88a8870f62645d18715f27e504871262ca5d41886d02baea2a82d5b42ec4993506f1762b867244751dc36c4a49a86b1261ec4a4db6042515f30651c2044ea5e3943958f12f36c5ec928632da5643a8510e220424e6c92f244650a111a18c2844884893b52cdb14c57cb792310e4ec1633643586d244671ca3b83294522a49d1b23c1c46d8e514522a22a15428841274488ca0de298a497128211e588710fe24c409292023b99627236c3686c90240488846c9c9231b64891120228a30ac2123142b09210931220fc550c627e1d4509011263782a8a128a40451c6c90109912272b2e9787f1dca7)) (k 8 14 0x7f1423441ec818992021fc588731dc4683f98720624c8711e222304488488f310e3b8809654aca714b081296a78a48932ea314588bb15eac880a8a46cb706d922202364b684d2044843d88110e121162438814fc534948871bc3f8859291820c621c3f16210e3787f584771492061b6378910992522c4408632165253f13b3525248da5e4d885a5614e1324ecb78a725e50d0104895b23c538a129a909450c50fe1945388f0991421547713e94858915256344db2bc29c2643f8c50ea2c47716718257ca392328a0ee8584e88d902344318770f621c6f02d0da204525451a2979420ee2643f89f0ca344af2dd27))))
(br 93
(br 88 (k 7 16 0x15d2ea0feb19271031b22bce508f16e0026649c88a1ce2bc1e8d9236136274478ef58c2bc4e88f49c751821de49d251f410c2e8c1083274368af1292ea454a112628623c9491721621c1d83889b1822e86d1262842d06caca5d47d5b4234778d13061f43f96d22a1a23949307516e2042083a8fe1c43e936ac88a94d0d94d4888870218ef15e2e8870d921651c978ef0762048f1d491) (br 67 (k 7 15 0x13e2bc908b722216e4444f8671646886c8579071a20de1643a8923e8e210429c478c210328a45c3a8c50ca978ad893a5e838504651a241c9281046a4d124a39483124af06b22240c2f93e26c5945946286b202579112dc394688af2224793a28a1948a83291e1d456cc52560da1ac1c83b0ca09a49c4195b1c47720622a6888786511e4ac3b94e1472223447111e4f88a91127491) (br 144 (k 7 14 0x11e53ca18918930ee4ad0b2924e459c5388f13e48c95a522022448a9ce1025547282d0e515e39cc295529a404948fa216488949551225d4c690124a315594bc29e2746296d4a44d9033bc2044946294215e2dc9d1221ce48ca68c51ca3044686317527) (k 8 24 0x5bc6c8e71de1b24444e88f115106aca522521decf8d14d45bd2b2fe13a3050f0c52721f49a8524c697313ede8a10ef306222285171e6b683b92239d4b2062222845789146c46c4e8af14e24485923073ace26cc296d2aa53c22873ad2684bc90b26a6742f2a7a924e4a0a2e14e26cf35141c42c83f2f215e808751a25042b6578e714e48ab2106124309393125042bc5b88d9492824098a136314a09391d4479250d91426081ce6249c94145c2bcf35148d0711a250480ab211107227c57aaa194364a09391d42bd252445d05113a51c9c92513529a2bc40446949364a0a2e48c1dcf31b1202664a08d108226c388ba8772b63cc4d947245591ad2f))))
(br 87 (br 109 (k 7 13 0x2b2264b28388b111e26419caea2eb18495392ba5249793b43c264608b149c554a09432561944850326a514554a293545c5ec9590307714e4ecbda429782b850b0257481a1e808a28538674eca192b1932765149492b5bc5cc959412422c4208588912724856f39c4a4958d149c818ac9532ee4d49394943d15) (br 144 (k 7 15 0x10e2c44989d1272441cc81ab20ba4fd1105925624c6049c94d0624e8c10a72c4104ac87f13e24c4e98a9495524a24620c4792b2c6206af879a7e282524af9252724ac29ca127e598591492524fc4a43b93f65caa94329e4ad271a22564fc7389141d1514318a13a949751751667395529a2925cc9589d1a22da29a4e84e8d11555534a614564c54bd01) (br 88 (k 8 17 0x87a0209d1f43495916e29c451412aa1a49a8d9272234ac8911d41a4438710825643f84184d2064989c922628488590f6174808ac9392026588094e314274349752851503e91a304534949150824d49287510e2343e94211a0fe4fc5087111a6c87d1824789c91124640c9389293524e48c889b20ea49c364468528a9223b83b92f24a29c4ec9292b25e29d3912524624cb29393141046289314e1c416a527285b43e94116d15345c3ea721829f89c8a727e8782089d2da1f49a8c549d293bc12445c9387b11e4e86d12613a28291a2a444d1) (k 8 19 0xad8e71425948d88da2248c2748892311b24e5255b0d913a49d653140641dc3889d5b443d8108d0fe29d5d04f8772845387f49d291a228a2b660c9596331a50c0f4ada5248d2709f1a28791b40449d030d90d227c1cc218e21fc20881965041454a2824a824e4929292e23943893231448c3f9832c641cae84797f1de4d4368a70ee5549194f20e4e55b206282524838e724a49c8189f92728291a2a488d15645d4a29392560ea4d472ae211e41c9597139c918b88b895b4e47110724a1dca294f1354e4a11453048889c9270772ce5248395910f5c43d91136424e53ce8ab6508a790324e5145093a6284188f13a2644f8d10d64ac2cd0314f1a256cb788746c8784c89d1a2314b68ba96526a65ca28c513a3444314e29229c8749d01141322284c290f0a157428480a4e534a78c29256f41b44e89310f10113a9389f971282274888751f5655b443cb49711ca315594a52f)))) (br 96 (k 7 18 0x1112964ac9496d29e4841b2284bf8e542cad947145404a686c8250823bc4f8e5142155290ef16e16e29c4da02284a68ba20248c9789d29a22a5b43ea529089296236d271632ee51cb385522a494a29012561e6394928a4a8a9785092522a1fc9390713a3bcdb0e522a404b143c5246c92729e222589072428d8a592122a36d03) (br 108 (k 8 18 0x25e19c4ad0f23627e4549a92b16346ce70cb0e62e297a464444a44d9110ee40c0aab886d202ac94513f0e72524d92b2229788b81f1ca2346587d2224041f8610921ec4d90e3f88183685921c7292f0870ce4d84a49c8912229787b24e959072741f44988f21e11a1f47294e08f0fe1753f1ce25e29c4687524a1ec8190b2467283b8352069c9112444e4819112748d9622c629c8b89f05d1362844f8872c229c670ac939222978b112b24e5389f40c8d8438411628782790f1232224bc870ea13621cb11fcb3) (k 8 17 0x8d83292f236614a720620646c5e4a722e27c6594924ea389d8b125e514ca91742c8789d89f21e40c1ec48ace22e4949191b252c287f07b21e2849d9274ac4d8949610631024d88b8e74ac1fc40c879174ac4d90e359070c50d25348089127240c46c8789b09b504a490b272a28a4929136405274bc3bc252a4955272534918872061ad0725620e8da420c61d4244909362422d9291961fc5089789905b2421bc97a0e1364bc8392149d0311e4acdb13912223610e878cb41c818248451364ac8393b29e16c819ce27639c509032224a4909de5885093b0f632c328a713627c14c588a711e1a47394f0ca4ac7f127202444838a29272029789396225e90a36252314928a490226a5149292b2da358628949652769393928e9784a4b29250fe4047d2c50f2dc9d))))))
(br 147
(br 72
(br 156 (k 7 15 0x2c44fca689d196ad92115528a7b8549591d10aaaa8aca8a978a68d930229e5acad86055f29abc9ee9a8a69350bb29a65a8e18a1966d4578bb2aabe8659af27e60d3529a11e3bc538a28ef2cc65853cb319626a6bcb39a128a5357921c6845da5e4942c21d5350ba684c894d2c4d90cb2e627cb1a8e8b8598e728e28656432d551ce28e9a9621de4e89d9451621947784f83f1629a8999430b33bcf72bcdb) (br 144 (k 7 16 0xb10c527e1622245188615e28cf739c50caa94f27e2aa50cd694f2c2234e687d1a2ada460fa344ad9254bc31431439462a76658751b62ed0b08aaee2ba4dc9596d0d22a436a578cb152454f7206738454a71622564fc3f9ce1d46d8ac976858ac95d2be554778bb1730c273a5ebe8d48a132257458835102194629071ee3943045b44097f2b63952f4ec584ad8ad8c520472a4639d4d) (br 104 (k 0 0 0x0) (br 164 (k 8 18 0xd921660c8b8bb917376b98b39732be2843284cc85b22aeb4251ce08ba8c514621c928d292545c6dac2146554728db3042ec7290b1ee6943685d1332165d41dcbbab6394afb2253c28c929a51b61b6495172beb09557445843a95518ab685794b1462b66d93333642c21c278bb16636caaa2ec08598c51172166d8519763bc2cc628db1763bda90a297934256d2f11545c3dc5492f42c5dae617636d0708598a1f47386587f15e2244387514e36ca38c53946c4cca4a5156115b16151436c3dc4548918a73843b369d88394f2e627c45cbb0c53062eca31b685b02ac8608f729e41c57856c7ba5e41c57a761ee322978bb15b5748d94739c36c658990755d4aaa2ea68338cb09d946858b189b2e6738db10b1de5cc2cc5d8871ee32c838db45442c578db2759115b21628c738858e71464e8db58535) (k 7 13 0x8d26a2c4a28a686565cb987b20e16623c2c45987721c4fa2e32e5144f90742c604928c528a25e2c52307b2de2c420ca194545caf3bc132629c51361f4aa91515509b4ecaea8a0ba2c4b08589ca6649ba4a4d41947b94f13e15c4c8a193b2463d8a294f14f26a479061624d84686528caf39c42c7389a95529650c2e98d135604779911544dc73865106454ad9070832c450d2f2bcbb)))))
(br 77
(br 109 (k 7 12 0x9786f2b20ee539461f47783e93a588979661432aa194728aa9435f52112f142a489a8670ca0ca2855d0aa4bc90a526246743487f13a4a41ec949b513a188949621c468a2a5788b89f0fe2749787786329a275210ae899162579071de27450a5242cc1) (br 119 (k 6 16 0x1350fe4dd5913329e5552128a2424fa460f20f215c218730660c4208a91426c9ce45c0fe97822c548c126a9496245cb311729ca389983a9830ba45c94962484bb) (br 115 (k 8 16 0x14520602c514588be1421d494881a4255c5887f22eb785f44599f31e4387287d2c49f087071194274a91622048da5e0f20f456472a8a58c6bd031621ca1e41e88728a2c481a9e10e40c589214fc252908b127e2f819c269350ca548571290571bca3055102234bb4bc404468750a92164057513215c4591e0f22646293e598948b991525246c9f93922c3144e87d2a42722e93e132234598a922a3142a4c496f27227cb11e411518a27d6f27e40d3b07b16622c2c4da9ca455290e5535210790ca4d43146c9661152f1b529a1426c89d87f06f11a2642bab2459465785349a8692c4394a690b176909450bb4bc13e578728bb2429194525e418298508991629783f1162bca312f0ca11e728812ccb7) (k 7 12 0xaf1812da454aca4214e50c57a0213e2c45089083f0ce5785dcaf27252c395492dc28c58a8e15e1d4404408a13152f4a4154318b11b223c2087514629218239445a525b8a742c2cc3b95715e2522c61cca19232365796221d17))))
(br 133 (k 0 0 0x0) (br 87 (br 109 (k 7 15 0x1832fa534328750d136a9a8ac9372de3956322e11a598ac8ef28aa189793b14650c5949d982a48398e519629a286aa9890e639459a5e9089796d0891de22d551ca15d4ec959611623bd7d0339611629aa72264484608a7961575494cc56ca18d4ab25b44e8b782f2ce594999595246892313245c9aa2a22a2925943e95929e29c7296111513e1f4b1142ae84c89d1421429a8553bd29) (br 139 (br 51 (k 5 11 0x9f1232be658ef0a91de11e20d01082344598990a9132224688f21755914f0b329222460d432ed2f) (k 8 17 0xcb2c24e472945166292584aa9692762aab1a6a1a2a694316318250d2916d0fe534398b99152da5749fa0250c5bcd98c10fa9496229e5cc5b84f91239c6289908f1522244589495b1b2778b716f27e1cc4194332c5d96220227c548e528a56c4c9a2ac8344598c120c399434bc1a47b89d15224627c4e9732dc4789908d13e5cca18b31430de1cc9d9670ee2cc4490e2862ccb98772529794216e2ec5992f3041764fc7f115202348c10fa588979591354e4a69a222a6549294929a4a45644945090139c304ef15729e52420c4fa865db065cc5344fc808b71963052948c21c4c8c12c25646884388d284b3065b917b2566d49491b0c50713944f8c19bd1435654f25673827cf72520ba2843f8c153cef14d1a21a2a18398f7286b985899727ccb1392b214f2c473b064ac5545889f50c2c42e8d148cbb0d114f1a227c8706091e46c659ee5989c9492e64a42cc588d1564348b74bc4d)) (br 145 (k 8 15 0x28c1a4a691a1f43a8c515210e3943a9622642f2ac9751621461d49d8b125e738b08d10ca224da83f152364bb04cab22c4276acaaa575154043147395f0ea25e4dc3aaba3bc27e8a8e52c2c493314f03f0f64f9811962ec6045d95956c739895352108b15d29a5d8a72b629e584a695d08a9731056d09d26a694de9812ba3e9622ba0b49a85510713e659463065b42256331a2a4628478438a720c3d8729b2454838b789f5cc4fc9daba588aea02ac8a18a194d5b49b8b6ab22b28a84e95b36a5cce50fa90a5215255545) (br 148 (k 8 17 0x908b12b220e5846c85096650c8713e1ca3dca193515d1eebb8b0aca18256c999620fa174b295926a3143c8b127c50c9c8b11161dc4493f2ba20c873bc4dc3387914e3dc4cc9f10eaf86f17618a1127b8a30a30963383a87ba6a315011351bd26aa79430c78f74544593528c6294222a2c608ca18bb0e628c6e51556422adc9375b42e69a9832863e9620aa22c1949f15d2a45cc9d0bb1161cc599730f61f44e8410aa728c387f11658c9b8c3a766749fa2a909ce16713e22cf714d1625d8908f71421dc629461ce4ec56c9d90717d4cd5d20cb704d0771320fca113b4043042087b1661c46c95d1942745cce72b22245898a2421062cd593952f) (k 8 17 0x75112494284b2871454314b296f0d903e14c439612aa51462a02ac8519730833148a889202589750b311e22c086b79122e6564b68c5404b0a4226e28caf85f1060ca2240b93722cf708091528a7b9654ac2765195f16613a2a5752e62be5cc9d87b95f10e44ab21ee1d43e9652ea1462343e8a9404c88e212b29e654f72841d44ed732be3643dc6c9812f29c9629a89d8d90731461ec9911e2c45d8c509d1323283150116629a50c80a42a78588690fa27e40ce52252f))))) (k 8 18 0xa91ca0ce2cd1712f20e58c538b321e4e42dca392f52413ea188316d11a184208814a4598a305393e9192f09f14646cb136451ca2a065d89085195f31e27c5d8ee2425b8d112141c1dc1e8b11ee2dc4f87bb2e07d1ee588bb16e83a5216e2ec478b32861dc4e4599a28b9960f7162484948991611ee2646728a1023644cab229658cad961404a30e50be1bc8b0a12424048a8c50de1291ee7288d0ba3156111518a0f49092f051116ada9e5489d9351ca958628732062cc3b88d08d1521f4289211ca0ac5f4929430aa3888b03b11a67cbf8a918a2cc6727c4d427c6503a1d4929461174bc4f8a32364e97616614c9285513e194628e50412ec2ec56d971dccb39c13e48d812420a911e1e4d918a3dd6114e7789089f1022647284c8a12ccdb)))))
(br 87
(br 162
(br 145 (k 7 16 0x22a1555bc7395b2e65fc53c4c84930640cb291526e1966899e4cc779b60891a22a453cb996d594cf1732ba555334bc39ca308d13f22e3c8a31155c4978778cb2ba0ca32cb8a2a2a44dc9297626e5cc535790ca4952f244d9) (br 121 (k 7 13 0x22a53c9791b2564cc454db1460a186e075170b72e628c9fa56282534b49652e62d25489583f15250d174bc152594b3a5e28d1b266808999351332e22664ec9a9a12b28a8c52442ec8091522e60a921de43c50d17179302564c889d9171c4a095b4d499873a564bd39) (br 139 (k 8 18 0x1ce33ea089f20c11a27c9c94950c73149282a989c864473967454449223149b84484c8894d45b8cb4046889b95b272282224388389410ee9aa2a11e4dc448b7196265011a243ab213e5dc738bb2b63365dc6894f2b657cb4a2a5243444f8488a11065047119609916ecf9413121f8ef1b2c18c193b19e23c4cac62cc56ca1a3654c55ca189f14113a364809ce16e0832dc4894d4e5854acf71552d25e4a79831662ae4ed412921126844e8c51790e2224628830e62cd41292678ac895959126644a19222923dca11826c8da88913e20c598aa91b2861ac4f8d91a21dc599761762cc9595929ab78498b328646c629a12a5014bc55c7b88091523c454b78cf64c504a48a4af214e24cae92b2b6809662ce5e4ad99314226a3dc8a91e0ca4ac3f8cf2cd631492ba39c9c92f50cdb) (br 109 (k 7 14 0x33c7b8a48c2ace4dcaba72266124478a30aa15c1ec4c899ace10c9ba06808b198317f25e2759f09328653cbf87b18537260ce79435bc4ea721ce29a684b28e76042ae97ade1ceaea021ee595334ac524b98cf21e24456c879a23023125fc738cf50460448a929b8bb9653224dcb9949206a18b386719e6fccd9652a64e49ba661ce1329a843cd126e39d392d295a2a3bc4bd25) (k 8 14 0xb730664c999031031762a4b28c54042a4cda921741e4a69a10f616624c4ca06314314b3935236684a91760ee564bc82a91b65c9c9911c44d4219393450f07b12660c358d9292928ab9431572d29785997313a2ec978990a118a274274498de5ccc1a722c64ec4bc2e93b67cb9899504f712f1ee18a2ec438f7505650a30d621c7b8a49412ce26cc9a6e40c1c4b98673225053f173132684c1989173326604188a94046c9694ad1518907d0ca10c4c8a719e3155913f18a2749ba824ac3952f4944ac458ef1521ee4bd4946ce7)))))
(br 167
(br 109
(k 8 19 0xb187f19e3dcab88bb122224a4ac9410772c69aaca26a5947b9372564cd5509d48458cbd88f2b643c7992322e728cb8e71264ecad9170b991715ccf1ee1ee5342a9554aca48b29752b25249496943c3047283325e4045890f2ee48cab91111120214c518ef27caaa66c983dcad9ca5549589d8f72921ce9b92b55c5cc3b8ab9de3953309d9ee56c7792b2522464dc3a9752765947292b55c6fd3313d6f1792b2624888c495912656c808808cf25e56c7348448497a922d25242488792f292ac83e8491821043b8ca1a5650230e21946087d292284489ca0aa22ca19115555d1791712f62852913b2865e40ae499434ccb98ef244ad827c778b10ea5c42a8994a4c49732f655c9795b5642849b84494d1269591725e5e42c4ae89913a949333941a21fc8b8931665bd2b12f48467890a66aaa722aa2429d9692864bca494122258c9a891967272485331412ce4d44399e43d03)
(br 119
(k 8 18 0x9495330640c3f8831532861ec5d9352ae4fc8783d9412c66fd230c52aa4d4aba6640c5747296d0fa4d48895528255d832365d4b113514126a56c81a464e44e48b8bb26e43ca193527e2c227cb28b88bb4d4714a55907b16e16e50450a462ec2462cc3d8934ec9b84d89316e13ce50931ce9f8bb2f6949550a92ce4dc1dc9b87b0822722c4e54a5334841f44c88713318243cb726e366674a49371711825cceba665a4b7aca2b2154999830ee6553514307128643c9aa5258caea2e46cf7)
(br 103 (br 76 (k 6 11 0x54949222504b79552722e621d15111282168bd85d1652524e49a9ee21c7d13927e5048185bd171949489496745559) (k 8 15 0x48409aa645cbb1412b24bc328ac8e2818730690be236484949ee4589a87910e6889787b0ca0fa3c89f90e4f83d83c8bb0e69092f26c1f4948410da4e421c329750bab088a8871ee808c097b10e26d4111b20257427c4d8b307716626d5d454baa42468998798e62ec1e4d49010ae8a89996522a2726288d0faae88a92146c4dcd9159282484aa93926a454d10711b21f42e87b1dc45c45d730d205215c891361ec5646c8692ba0d23c87b4549a87d27cb10931661dc3c85d129092094a492122c4d88092112117427c3b8da8a84d9152b25046892119422c3c8b113e21c4da6a1294841882d2343dcb289a87913e3285d10e2c47d2a42ec5b87b22a34455c548d923640c46c794bc224418771a27b84689318a1cc4f87718922a3d8b70520ca1a43aa369088d89b22a3649a8832c49d)) (br 121 (k 7 16 0x16222c2cd571591469a9432ba07d29a565292225042c4934fc5ccac8532e2162394a6a462ccad93533e5d53b13f4ac286574ad97b2724a45c44894917740479564574ad85cd6f37a22a0a5412864fd290e74ac8d9628b9330b126633e5cdbd1462669d989236878de95b3124041b4438e72e62a4314c695b1ca554b2a82524ae93955c59480a362ae244b29494cd2f) (br 115 (br 123 (k 8 18 0x2ccc99351210f6674af85daa6b194d3922c62cc8087a5ec58c692b62e61cc908a19731ab30e518364ae98728cb987316550d2926ab385855d26a33e09d2115d11e4d46c8c504a1d4ba85ba4245aa69d85b9932824e45483d9b358c55c7309496122ac995d13207520ca09210b622cb754c484228593022ec5495d50c1b47287b1152e21a4830fa0f66c95d132498948252ae25249966958a188f04d1625349a96130a6048a9692865c4809574ac454de97326a07a479434a4aea2e0d5a564a5411355c42ecbd92b55c3145985b9762a521139292484aa8c55752f) (br 151 (k 6 15 0x13620c2a8b31ca1f4de9070e5364ba9352b6404594ac949282152272b693b56c908399232e6282194b29352a50155c59503) (k 8 17 0x101286364949390ba15c4c87b1352824048193f0bb2f68b95b2722b654c9d9032ba8a89c9712029488a899157272b084549f0da3150116f2ba4e462961244795643948a94113f2ba9490303e93e40c4549b9524d8a090332e54c9f87308b26c5712b2464d45649a97b2e69490112926a564a09372465cd15206574bb18324627e1f9032ba27e0fcae9830bc21cbb0572ba4549493927e4ec8b56c1f41b43eaba314932c412621c81a7e58c6b4b89672aa2ccba8d91152b2ae9612222822022b8934fcb1a461ca22a918d920e5c42b9430b11b21c4b994326e1ec4993e132564b32f622a584154b691559d3f2c6949460c52ae675712925cc9c9b526e15c4993f17610e4dcaf8b9a7658c9fa8213e61c9b98d22a1469f93b4041ec919371872925c4b39534542a6298598ae24d7333e2ec5c4439810fab193f4a521))) (br 123 (k 8 15 0x588410b12b24bc830aa28c1941f4728c115220c50865574b48a992b5bd6526a32628ca090f256066458a9454524a093b2724d48d89c92926a3e88a8d12724485887513522a1d44c865224479163145086882b05b1620b46886511e22d151610ca22cbd95246c8345c504729552025b4ac95d2720c55c465d2f20218a60cb7955236a0a5633e64c67cc49392dca188f4d4154478ae8aea1e67cb707e5cca188720e2a65c4b188f2865ecb495d2de8b8a99392425a4839bd0aa5b52f4a4bb) (k 8 15 0x1593064a4564b498923660d210290aa46c870912da56455521159242ba95d09312227cb29352f2998de9552da2442344e8911261dc5bae2292594aa90126a314874441ca9088737a13a5945887d4cd294bc162a68ada5e6249b95928621c2dcb389f5046c93513710e2c421cb28b126a9194325e94a0e28228258d290ab89b564ba8ea1229a9551592822e24d4a0ac68a8b3a3609f18a4a454b3a2ba46cacab61fc5990e1534e4808629791622cc6a480b060dc9595555c8d9434bd1712916e2f256c8094d0ea22e949032c50f)))))))
(br 129
(k 8 19 0xc28a4a4a3445349c949282999552ca242808aaa224549a9230b30f61461ec8395d2ee4dc338a09492724ad5f1410ce9f8d620e264a08a11622422420957f20e5187b29c504cf0a32a6564b384d8a49411b48930a13e2a4589230e25048a99eb783d96d18d2daa492325625e574ac8b131458c97aaa27e9aa022ce4d4ac89aa2a1629592f11530258c4bc95abaa0880a92b28809632ea2ea1f4728b329228cc29074945641596120e91ab6738c285fd6f30a9b891ace2ce4d8329372de1ac4d94e2821465756726a57c565214044949c94130a394aa9012ca9784f86b132564b68a71266789992f1a256cb093943cdb0a712611c3393326a4944f8e72ca21cef)
(br 138
(br 121 (k 7 16 0x7a2da574929851944d9730990f62a44d81749087b08a4d99e57c1a4a08990f62822c4389011395b4aa99eab8da8652ba1ecb98a305d1222343c8b12a4b889497354c928b35bc564518b1112136574b999e9f83295327e1ecae8a91665cd5b39c36ca48ae9494ccc49352865cd0f) (br 115 (br 159 (k 6 11 0x202504ba89a96525219cae9732a62cd87139292504b992b1361c4838671a422c928808650a92c6839062cd5b) (br 123 (k 6 12 0x5c49a9372a656c489392520d21cca98a307b20228c9aa6e30ea49551492724dd5b224524b69532b223c1bc359772be27ca9967116909175cc404909292ba6bd2b) (k 8 18 0x20e65d6726e2565559f2fe05f0f628265ccd9854dcaf9125c44dc9b16645c9590729c6bcbf9a70f630a9b85317f41cb98b322ead8b98713262c41ecb39362824dd0733c614ac96d2e24accf91709905d26c3d94e1322a43699e1231743997109b0e64c87b0388a92aa5b49b84531a1549b20e67ac608b33a448909412b245d9f0b12424dc4399e31623c368a920d8309b1b64e4a089099f60c61cb892133d530cf2da2424dc7910e36c5392b2cc4e45999720eadaae20233a58c92835a4211e56c3890119436d172fe59d7304d0ca1544e88d099142244628db0b72c49f16d22e4dc218db14228cb308f0f23645889d2a49b1370d654c918a72ce1224a4c0939674c395b14132e614a99732b616e54c8b906292504ac8b39b6484a31b414240448a92594a096302f26c9f2256f))) (br 109 (k 8 19 0x34250cc89812e65c4d4836ada32a50c488932e26a54117d2ae5b4b8a722da6a45b5572beac822c28c4789d60465ae6a4827c2089d5b4654d494914e32c5516512654c4786513e265594a458c61ca99632fa57d3926e4a4a4a6a2a6484ae929121272a18a32aa958389492022c45bc5393a26414c4385d0e224c4c9ee564cf2660aba7228cb19754acb695b2ba1624dc43a524cd0f1572e25b4ac93715911a5f49b9732ee50cada6a5bc244c79432ee29cd58c12b62b623d632e62b65cd6f19d2869b9931634947ba822b2744b69550d6126345892829c858ca1a825b44883c8914d49c92552517) (k 7 15 0x60c5195d1072b2a48588a15b463c878894ac2cc2742282d142b68608711541ee8390f27eac9962a61ac2a43c86d1812344e9621541544c8a95043dc4e93f484cf0ac9832e61cc9a9432c49b89f90e0a91062744693707a5c45c4b1a6a588d133c564a19752b658ca49ee11624c80a568b82344e85d2c4ba8a08589414fd5905d1572829f94348448494894a6e2422829b9a230a4a4b72e613e20ce188b2ae2dc23cd113f2de3447910e8b99628d23))))
(br 84 (k 8 19 0x104ce9872025bc5046ca5e574aca521294bc2e8790d6624b08d90d2959231411b2624504589614e4ae9210a113a26c4992160424c4385d0e21942842844d893604410b420c5387b0822424987902d25227c6c9391c55912b2fa1ac1e8651ee4bc8b98126622e57539292348958be9171b2ca9226295512f12b25eb286286511a4dcab9ee4cc30a5f4b696f4ac7995b2669c84694113a18261ca18389672b6438fa4bcaca5237a564978f310e284488e7524e50c132a2c4949bd272484266908d9272348b292908d27241db125e1a4ad8b79572ca56d6115b2caa0862a42ac8ad9231e64bca09229289f9492725645ccd915948c959330251b29286887392926620238895922344f719535) (br 156 (k 8 20 0x10e22c3689088716e3bc292ba282284209852ba588a08a12743dc28c5d2421211161b4e729a3cc349172840d2be98d30a534b10f713e6445093ac085f48b8ce27c518cb1211cea68978562564cc3d244162449572fa2448b81046d3025048b871122645c556422c3e89d14e20c28c892c230a5842e8cb36c284ac98a4fc778f307d4cc50c6d8d91e6958b084913a2c2588b08b39611625c47796f5649f92f5f4a095d4a42a65b9672c6574a19571b22e624ccb9531b297a2e7286c89f14366cc49630530e624cb1b2e534a485b88bb06958b896320e2c6a990f27e11a43c9f9731832c65cc5387b2c44cab2948584b1ab25c55b1531ee605334d45b4ab8b0a6a16e63c6d9670b72da60468b2e958b3ab64fc99aaa141554c498529248433cad833c4d8a70f658877a42504b0ade55d590ad9ce32c8391724525) (br 57 (br 192 (k 7 15 0xa48ac9374a432639caaa5645cf71712b65b43951725618a4aca69175750f13a1b645c808f7256594589752b21e65949195922e4453518aab862ade1712ce9a8b11671de6292322299839c890e702a534a1162174274ad9632e2314348a11621464dccf8db1963bcf739521) (br 174 (k 7 12 0x28460a825249287b96124a61480a423643044a4a11412c4495212023447d0589b11823154107d1629482a8678f70f2628c1485951652024a4c29251ca18a504b29290e24046c9122ea1ce6283a8d93941a4979712ae485252c4484d15643944a468911282554728ea05a149394752856d) (k 8 19 0x958d109b14e678b31de0ca234b98892a61966d8ef0a325e5844e9711822c456cca971282be9a530a949ca404504a689589b0f61043b8650f224c4eada564c50b32b63cd250b38a74bc3488b8e72a611c538b08891a25cd7f33c4788b9963cc484ad9770ee29c499de9f8379113125643cc9193722e4454d282282b28a1a4aab84489b0ee5cc798a09772ae594db0cf4fcca8ab8ab87736cef4cc0fc799071ce5d46c445ca495b32e41c791deac8b68a736e1c41d517101252564565b10f2738f34bc32ca31822ee1ee4dc59b6656cb68db22e4ac5dca694926a45c8392b4fd0f0629254bc538ef1011bd32a5c49796d4a4f715b282554a48cb24683a662665649292f07d29a5c497925694c68ac8b11772dede8c118a3dd4155d93))) (br 154 (k 0 0 0x0) (br 39 (k 8 20 0xac8b19332b6909612920f21a441c6892f29a2492b0191b25243e8c11292664ac978711822563491232aca26e4cc6c838825082224ac83a8d91121ec5b8c10921c4b14a4a49ca11a394234c08920c460888a92aa8908692b2285250798ef2824fc9191120e9992226659c9b96d3123dcad95327e16223c48ab228c13a224cf1464cc244daab63649b917222a68888cf132284b091718922e5848893a365492561ce1f4b88a33026549b8ef2c26141f4a49594fc1d4a08589821c424aba3266056307b29219645c978ef20c04c4c8b724cf714d2e2584a48979494fcab9b21e659c5b8ab9de999ca1411829f97f2c24cc508b115d6544cc4e8a08eab68d88e53225855930227e304728a09332be5749ba521825c4c08692ea3954d48c4fd2b59456cc88b2a5e5d4518910b10d9322524b8ab256d5d1410b6ab877a6613a10cb1879a663bd214956f) (k 6 13 0x12628c218349821c4504ba8690fa364750aa182534a49ca282104c524a1ca4a4124524e55944782d29a1d4929421164ac6c46c9ca3443697501508a032248793148887d2c44946d8b12c26d4ba99529a44491))))))))))
(k 8 21 0x2d8990f60be2643d87320440458a8e3bc1ec548b13642a4e512f0e63143786b274404908ef1e6458419750731bc4943ba5e2524849787b01f1bc0de8a8e5174a928c61c4a458a5e3941bca292f16223419c4313528a858874fcb189092f13e2de4fc4340c61cab93f08645821a2e43c498949de5993310710f3bc818e713321e7288785087751c2193328c1bc3184320e3944e86722e4cc4f88b1de538219331de24cb30a313a2c4838a124a1264043988b0ce4f8879170e6224339de609b629e14b2722756728e55d330b32b23ccc893922a4ac8b92f43c4ccba88d26e39ca32dc242282d48a71215d52f28a3165143897513228a242328562724a4a283ba92264389e622e2c48f09094e9991622e454588c51293125649ca5e8783b8ef2ce29c1bc8887d0ee36c548a722c2c4b09751b68793f2742c49288f2661cc16227454a5e22d0f364cf))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 132 closedC2_1 (br 102 closedC2_2 (br 107 closedC2_3 (br 137 closedC2_4 closedC2_5))))

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
    have h92 : c 92 = true := hFq (92, true) (by simp)
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h92)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99)
    exact closedC1 c hn f1 f2
  · have h106 : c 106 = false := hFq (106, false) (by simp)
    have h100 : c 100 = true := hFq (100, true) (by simp)
    have h99 : c 99 = false := hFq (99, false) (by simp)
    have h92 : c 92 = false := hFq (92, false) (by simp)
    have h134 : c 134 = true := hFq (134, true) (by simp)
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126) h125) h100) h134)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h111) h112) h113) h124) h94) h82) h85) h106) h99) h92)
    exact closedC2 c hn f1 f2

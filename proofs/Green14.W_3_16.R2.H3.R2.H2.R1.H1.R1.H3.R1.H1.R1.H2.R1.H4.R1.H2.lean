import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2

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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor t16 (shL1 M d t16)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 128), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).1 (Nat.shiftLeft 1 151), (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).2) :=
(br 129
(br 99 (k 8 17 0x9517e21c498891361f4619430c526e28a53cc913717e529520d62946195a29e5a42592b0910f660c1f8e325621ca90cb06a164a527c544629350710ee1bc428c513624c5494a27232c3aad650cb309f2da4841ec9b06489919626cbf62c9a8c51520425642887513238c2a4418b521c6587b186b388495126a31421c4f8a918a0fa314b3abe2d4a58f215226c6294a958b38bc9492122a443b2a264a5a868e89d0ad0992cc0d6438b31392aa69c24d6d3565ec60cb59a71a71065356d2f66ad670745344c892548194548528a953c9317e6287a92b50d1f07f10a26c1669693a2246089f1ad2aa21c498a52d511) (br 155 (k 7 13 0x17c2186b12611a9083294347c29e224908f624c4d9920d61dc908a507708e1acb08ae6289084f2ae51c8f89b18524244c4d9262c24249082f8672747186f2766096616638a514b18a2a56b78e313b0d62a45992b484ab84d4ab932504a6a3e5f89e8c514b27a64ca992b5349d89587b12254c3b86b27624c4aca29352761ec48902908af1350e6274cb88d47cc3) (br 113 (k 8 17 0x418a38de10e13c2b92609e15c4442baae57c4fc588931bcb30f62422a21a4a1ad2286a495906d13e2bc172ee11a44c51ace17c554958dca8659c284959c734e17cb389594f2ce17c5786f30ec194d4845451151c4d4608b52423b82b9871461dc2d87b55ccb16912a24c4f843a8a0ce4e83c86509b2744a96226a34e8784510a5a45352113510a0aa2149fa8a51952304c90a90909520feda8810f510a2bc8e8cb13a4442d88eb384b44e8afb622bcd695130e318d61132ae504a936aaa9311790e21ac1c4770fe61c988de2ccbf) (br 78 (k 7 16 0x3b87b1352344d8438972ae54c4c95f11a4f84d88d1325182b96f14626c3f8bb84695314a2bc9727c3d9962122a6969573041dc9a95525a19c988aa9ab11a4397e1ea524a18a1a8a554ba8b51824c45553525a8f93b0c929a5b4a994525628aa19550bf186524599434b50f1492b2264608b51614b511) (k 8 18 0x184488b125a2d44b889979286214b29091092b42a4b13242a44489b0fe5ac9f91332e5bc2b89598b10e3797e0921549686d12e27c3e8b3162212488b530c2145a92d0b32a22a50f0c91529093f3141845986d16225c5a8468428a1276518af8cb08d0ce11c308cb0d42295a136114b49626488988f91324c2943199662857d952d22264fc4fd7725a484338de5f8968a515f23a47d0916a6185288111210259cb51a92ce15cb10b516327e424428592644098a1622145a89b06b13627ebb9311bcbf0590e22244b48488929a8f90f30c1542c9850da13e26c5188115a0ba47d49214878b598328e1dc9d94d484c9194aa8c58630b10cb2654f1431091432851f27643d7709b14128c8f88d10f2145a93555c7351426c658c317e61c2fc44ccb21eab8618930999210ea32d8b21e1ec49902b38cd94f24212e4da8e50d53)))))
(br 99
(br 143 (k 8 16 0xe22545494a16a1214cc3a94a1ccbf11d26a4b4a284a9ab2a4568891925a42a45a8cb0a92d612dcf1925a42946591926a31ac6438b30a79352624c8d494529e548b30b50f50d6598a525c154318ada9a294b599526a2d8a696b1ea224b1a6e2ea4e48c83288916a1f8f516d2324a549242be8409351ea4644a4184552d44dca5949294330b324226e4849ca6a3a92610e6b43189d08d9632963196a2cc2d5291920c10f23252d24212e9c9454d4529860ea254a692910909e3044e9662124b4908a50a50ea4d4908c22422a4528755a48750c4744e95912a4a511) (br 141 (k 8 20 0x16a6345b98728a4c43e8a511929a01c9e8212cc448b598b0d69b83b86f54c57cb58b32b69f854ca69195d4b389b8e30da26e4ac9f902a290a27e1dc9b89b1371365a95317d29a57c8c89b3160415b46085b09eb39661c611c5549b1ae10e5a8aa89b1225994a2b42741ec1e88714a2d44a89d224274c109d12a4f431ac60fa1dc9313654c24c4e842982254b32dc2cc9484ea321371dc8c883224609867a85b89329e136464d707916e2244d8d710a25626c5996a5284a93a13253c4489b13a60a2216a21c21c4a88129413a5b8c334658d3712e2646b8cc9660f635ca896716660d5309712a224b389b94a35c59a425052d06f27e54c2c89b1852a61b49f96123226c930b524e5289095f07712e5b49e8f559c1998b09714a379662b4cb) (br 73 (k 0 0 0x0) (br 147 (k 8 16 0xba96d2964fcbb98327a4cc544658ad18238ca58969691c620d5527a4cd8b0ad2aa5ac418c30f530620c4c9574cd670471ae4b435c71a7e59ca9a861ae2746084a95f554665311392a235c5f4afb065549481ad83252a584ca66a485b887186b393f444ad85d93318638c21d4325222255c7a85f89913ead97b286b38a58d728632c718b74fd19167077294654872522a630cb38bf2b6af8a184395b5249894525214a2b49996729e2fc438b757c2dca1a3252cf50832861ec438e332d21) (k 8 14 0x26e32cd599d0a92724f4529ea1861ac5d88714b28a21c9f92909f8c15146952427eba90a2ae58ca185d92951427d4b27e6589f8752527aa3a2ce57cd58438488b53562dcf508713e6587aa96a88a89572ea32c32d652da1862444a85113a7aa120cb2122d49a8777053946428a5b52914f18261c9fa9a18a6155f09b0ad23a20c4d8a20ee2dc5290e2b24747528a3124e4cea527a8a98bb1672945999690858c6089f4fc2444f8b31322be2cca50b3305390d68bb5f4a596d4c511)))))
(br 89
(br 97 (k 8 17 0x14316e3144a4588af8b11fc234c11224dd2108109126e19640a124a51d0911c62c47a89d1964a51912944455c318c50a220ca69352924a41fc96a6e4ec52c9b8b11222844996308113a524509114ac9d8ce16a3d44a85b1261746284d12d2c4488a125c2c43f8949373044996e878ce94729a2449d93725a29a32ca38a509a284949114ac4243b92907f12e2749596e256a3aa68d84d4b518a16a9484d12d2424ecb11212364ac26955244508468a51372564d491135304508ee50d1f) (br 79 (k 6 14 0x1672b64ac588bb12d2628983aa222be26ca185716e48442a5222620c7305713a4743b941212212ab95f23225c11cb395f12e06b25c9f93a25655d2944ccb1090972749493d0a112a4d4b716a6b8e3) (br 91 (k 8 15 0x2cec389333657c24cadaa62b626c9688d4849b8a695f35a2221fcaf8c64841749c95f0ea9493f4ac9a83192913f2ce4ac9aabe26a9ba2608d0fe248931132522d22a4848996449d43c2747a9832be4ec1fc7a8974a42542d08525a274990e62224a48789485126c908e31322a42143989b2524ec8891a11a3f9820f52be4b4888fe5897e2620ee24c518a94fc4a96726e4d4214548a48930d65ec9a93a8794709d1361cc5bd0f24259c9f94146cd70a48732149a84291b1212362649a88d26c3f8933041fc468932c4c5) (br 73 (k 7 14 0x2643087536a27e8d89113126a16a1986b27459cb189d23e338a488f93727e52454ca4aaa2a9350990fe7a8b515c2449f92128214ca984115327e19c5d87f242244358ee26c204244ab84f65cbe89a9212528c91b27e54c898ae6281dc8d8ae27a4d4a48ad142484358359492749732c1a4548549652620fd4d2522a22844a8b117b2922549a85f2750f06b2be464528b127e1bc8f8a132cd7) (k 8 16 0x6b93518a25c4a89493b0d726a2bcbb2a4658aa9212ca18c428c526a0c62bc6591111c46c573044247509d07511c6b8cb284254408cb18a3044aca9a8e0e63153705705a274274e310213a2145481c8c66089b13116a1844288131444cbb91b32c7704d982314258628c14dc670c28b5102214c5142274548f525c524948812a632c8791b1426b9322125449089d2222521d442a2647c214909ae2126585f96a31416c5d87f22635c8792118a15c44c8793a46ca904e9520c2214cb1361461ccc52642144c90912a5094a132234b4939242294508950510c62fc238c518219c9b0c528c2847f12d25cb1)))))
(br 84
(br 141 (k 6 13 0x192514498a296938c4d95f26e35ca989b8c91ae5b87a99b0ee38c6b88987185b3246b96e9f8b514d13a5942843d9924a52b) (br 113 (k 7 15 0x2ce51c4a94b10a4dc7a83d8b7272254a596949c5781dc498bb27aa29292d24844d49c9212921ec318b13045a86092106b55cb18515672a29589a945252484204a393754c358a8a5658c7b2fd0f1571651ea9583192b5044c86085f9ea9a92944c1ecb192b2661ea4cd8b2f20b62143b8690aa21c811512ca4d4c92868c891) (br 78 (k 7 13 0x5f98f15726a18c95a824a45e4ab9491633062fc958f5226a88a48d74a4b4a1e2a64eca18a10535b45d8f528229a2fcc78f525252d3f1952a635c5fa92848a49a12525044a8c92565447a935464514848c12864cc44860a6a3561dcab94b4ad1f) (k 8 19 0x1211ae34656cc592b1aea988f9750f54ad132860c147c7a8af18718a2947a8af0975154922618a5149d9432fa47c7a8af953212664794ac514579571ea2fc9da7e2f65bca495328e28e315212d24e4524af14d2722d4a29412d24653f1252916928a484848aba2649c56c8c92b27644c28c2493b47c1fc2ce418530c658c8989b9631543c93547ca889b963162358f623e14a58c4490644c872fc4f8a4895a7650c8f824c4ba764a4451322924dc3c84989b57c1ec49a761761ac4991f21250c26c475ab2d2b087921c644bc9491450e226d854a44fc3c9492648514907d23a44c22aa247c90a6a6483f8830f221c2b87b1872264983d887294b185d91313628649c8e913544b19ae0d2214298830851362a8312fc2fc898a11ae24d3f31481))))
(br 79 (br 107 (k 6 13 0x14632c4092916a27441832c6493110e4e8198e62045a85b1061924f48c86912d2c43988116e2d448a6a4a513) (br 97 (k 7 18 0x3b8a2840943122304cb1ea8e93909116a4e5190772321827a8a6852a52244608e332d211450b74847189116a5089489d32a8883c9572521424a4338b760c5d8269552525dca59472de65c908371261fc4b90613a2ec3385aa6a15a909c654d0f1350e627527) (k 8 15 0xaf9271652ae4b42d84289511a3e89b21c534c288d13a5552904aa5a5249089b14222628c358e31364c89686b13a38c899852aa9496e04551438d3f26a13a26a1c64d48757c1e54d132a4895aca5682848729a25a4e96213a4b42dcaf8654d44b957252578214a8879204214a2939226718970a193f44c9d0712122444d87d0870f261c2a951324444949090911020cc468630e2af93a284bb0a303e16c718a112d2fa28471a42272464899271e4488959112324e96227e15c948e32ae579962d450c5252b25a424a689904194915aa1a1e4cc2fa958ad0c94d51314315744c958959570b61dc37aa6398a186b23a11c3b95b16a44432cab8b52229590f2265552918511a2dc44cb394330a939491512222345b9434ac5843888315a29224cab92d43d35274c1))) (br 74 (k 8 18 0x157276284284c5136489491320c9262408b717e0bf16e9e8f54dc4c44d8c52324745691f46c4ea122be21c8791b16e26421cac95f11f2fc62aea5a83891114a1fcaf859c3c8772b65a8a52245891f1372fc43c9d90923e46cc54e4256a994f16e50c6b91b1c64cc2f695a921c630caf05898a35c64a3e2f646c989511372be54cbe9950ad49d491262bcbaa3a1b12925d5372c238c588409191922c51b13747d2d06109e294508d717e244589ea909550790622445791f08e8a3324588664bc9492963b8614dca98274c906d16258c3089916a87ac29689b8af1c61c625a44c1889321e4096a15f25a524c92262bc9d122a889391f4842427191f4e535) (k 8 16 0x1920fe20ca526a2440774ac378d732c6189387129a9d92d07b10a234618932845d43392714630c3289b10e24cc926a5d89394925a28a4a4169420aa2521ed490870fe08418c4d8f6ba84d8bb10e584611225298a0f20f23d8850b2186bc86f06f35c8f88709b1126483c83109a4a44d885314bf1350a11749d8490d723650c8c935534584d288d2925e4524c498a12721cafa6a3682e8f5092489622360f25288c92707a1e41e4a19361d49a99247c5f84243b8870f2518a11062ea4d4bb11f244c30a319226c618658ee19c9b8bb24cad)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).2 (Nat.shiftLeft 1 151)).1 (Nat.shiftLeft 1 157), ((Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).2 (Nat.shiftLeft 1 151)).2) :=
(br 129
(k 8 21 0xc52123a62fc632d63062fcaf91e2aa2d4b488d2c2558bc94b15517e62a8a54d070bb94716623cd298a2fc21ca293312e2bc478ab1261865995357c2d42ad6f20e54d6d59c70c314584a099127a3d8875152b1090e22122144d4a311a59cc916a2c25044b92b2fe4fcbf38c59ca48558a908616c318530ce1cc2f86b1161bc579922d462a8626e21415c368a926a21c9b8a888511a2a49a88723cab1372cc1524dcbf96724ca1887156538a594728a4ac295370b328a29e9b9266285484a9465143595f26e1dc5799214e11e2bc5488b0e65e4558572de4ac8718a5f89c8870c516b18a40953156b392b0bf256a78294b32f64d4b594f156a389a8c50f651c2b459a569b9869089d0aea6e51454c5998230c648bf10e50c15cc18970a314e3045f90e1ec9ca56554324959392a632230490aa228e4dc29c599266295f2864f52d43c574aa93327225a4cc9c95523a3893132a2d511)
(br 89
(br 149 (k 7 17 0x13724215c4854912112e4e55f23a12e0ce1248525a22c4e9321cc234b10469c64dc5148e88b1321249aa522224e98210a474308c12422c4b398a2fe4244891127230e444a195335643cc191f16e398c111f1dc31448559222142a489a1423044889d0e313a44469212465810911c628a4b48493a2d4a509d28a4245a86b142444609394a4c3) (k 8 17 0x2aa27447a6e4a4464949962ee2c4c512a11a0ae23ca910a2944e8731371223d43396714e608b52ac4844dca58ab13a488489212c40dcb696703c4249c9451eaa198628c4dc22c9689d252a389ba3e0a94844885d1325344a95716230c6b84dc1386f304ad8c32be478a99492749309a921182468c314217e398a98a323230c4a8b11914b49d2dd0f16d1022c4464569391264888e85b88d1292154512227a544a19471227a9822da1dc588a110a6b8a894328e6581dc4688111e1024648e9222625856d24cc50970cb12e5cd210b70c64cc4bace3ae5b42789318687aa627247c988c397723e0cc2395f2fe628d71962da2a44289523257c238338cb0662da5348ea4225493156b39414fd1b))
(br 84
(br 149 (k 7 13 0x23a1dcb28810e326a154a30b12424a45198a13a6085d91f252274484e32e65f8538c510f26e2ce22c4baa6318e186b1921e45d87d14217e47ca09194a4a3084a321763247d142718f60c628c5f8324a89834649e8a118249c54c4b8bf11a2c52138c50c2993a15cb7) (br 141 (k 7 13 0x1c64dc5b8a70b714e54c4517711a57c0ed6d23a12647c5388f10ea290a1622dcf508728e2dcab15310e30651c632661acd709329a1ec8e8a98931c6a28498e32be23ac292a6484dc8f23a1dc15c478b3aa650ca71ae628539210ee0d623c5387760c5b8609470ee35c5b8c54cc60d530b106657c6489538d3f) (br 135 (k 7 13 0x4e44f4ae8a353cb193728a0bf2c6a28b1a524dd1f2a20c628cc193d23e939191292f23148c88f23e21c304b197327228c9a92924e24ea9a962a624ebf96129a9ea922de29c4dc5396e34625c1d88111e3195b1371ae25c4a4588c126e538b724c314c38570f242429c5f9021762345f8b11164794650d21) (k 8 16 0x1ec588ad9450b161c9f95138c5b53307911a5dc588bb1832da29cc12a2315430ab16e4dc3187717e1ec99ad60b708a3d49a96918a6093f4e44a4aa96714e5ac9995326e1ea5444dcbe8ad28a4f4a8a42a19574744e8e19371ae3242149ba423144e92912923a9fa3233e38cc193d1925041ec3054510e1921ec538a3156719374d42c45f8874fc1322ac4397e24c2ac5542a8ba5ecc119228a4dd350ab2a65b4a494b4fd1d0c399f322518519434f458c9fa3a4252914d23a16a21225464b0a5349ca9230638d354650717b24e514998b396514d162a295512a9f8a293712a9a83d83d94635c558a296290825c90a8a27e5bc3d9020f608660cad90724cb1943232948909434dcc505891e26e5589d12114e10d432666089b92927e4d4484b993506b88d23a49c8391620e84956518838af2ee49cbe9213561e4608938d72ad332fd1f))))
(br 144 (br 64 (k 8 17 0x15a29c29c5294910e5f84696116256c508bb17721c3798a50c1ac628932d6534a198710e0d65f94730c4643e94514a14a6288c96728e29e51cc510f28e57c948691c643afe29251c9f8a52fa38ca2a9a212464948c914643c5d8a79670a31ac5d8e330d434ac558368912322c424c428ab28a2b48d12926e3c8658bf19c534a19471ae29c338ab0bf18a30c8b26ed58659194244d4a697328a9fa3e4cc3d4c193312612e4651f0ee1ea2b4e303b88759c4a4b495111aa38a712e658d712d08d214bc8b08870f6295290a710a4b4c2a32628568d71192acc946c464949692ba244428d71923142448e96d26a286a2ad61c62c455afe2922fe5ac6493522c5db5631a0871e45588d192464ad0e2a888e88718a28ab59534fd27) (br 74 (k 7 14 0x1492661d4988c517e0e630c8788f12647ca308d26a56824c8e90a1862dd8526a55850cb8869362ae8792fa4f449c3d5532b2428958529593154d2841549c88f88f97e5688c8a31ae2ac8f83487923eca992448ca8a130a2729383485d4d48c8d702c91d2944d48e8750a23c85f314910ab17625a314e192e2bc8d8574bd95f23e8d93511f2bc5d8538c315e628f5244b1) (k 8 17 0x9359c5597329c6188f2de69c162628ab11e0ee24cc31929b8b996714e2bc558b72a69f8c199b2ce25c5387b27a2ac9b8b751c54c538911421ecd703d88708e538a319223c6185897915a23cbf0c912e29c628911426ba1e1222942c4608bc9595ac474df8c350c9ca8a1864e4609434a42acad88ea8618c61a6e14e30260c539494e55349c46c9b8ab17e15a464658e8a8a2944dcc51ea2fcb10558d724d9b05151b59ca1862a8e26a2da56cbe967326a2a4e1224d44497d28a9b9868f85689714e304628a50a718a2729385ba7e0ee2b657cb6a4ea98e612e30c4494314e304528a19429485889115a29c529670531ea134529290de18d7f4dd2b))) (br 141 (k 0 0 0x0) (br 149 (br 74 (k 7 14 0x35658c50d512924c48e9190a133a4648ea1216a2ec518771194249e8b1142968424a19c64c5391272128f82948491d38c424c30c32de5f4a993911c4453123e5f8a696523a1e4939071612a649c5bb0618628458b3e4f449c9892d57428c5f97b16e4748f93109d26e5651942416c5d8a10a12745faa2648ac8bb1091ec24eac8b116e18d372ce1372a696891204c5) (k 8 15 0x1371ea28a4b4b10c52842b48c8a110e4e92912d2124e4a504d18a2942b8948c115a3c846927142294a187959c4a44b8ad4f45bc4398323e204514515491924b48c93a5899615a2c4438771222844086f05f0ee27428a239610811bc872526585084395a27e6043c96264828452a5215cc528c4dca288112711f21e9a9192744c8259a72de1ccb089a9812321e4849864dc989532b42220fc4493a31447c629071eca32fc2043985d10a28a1e4949962745f8c10b132260cb393d10e28c5f89d1823d94e0e656c8e90908927430c9e8a34a45648790927a9b89e9671822741f44489d28c7702f2a64c4a38b294518a2b4c308d112264a30c51ccbf07d2863143044e93d112298a329cb7)) (k 6 14 0x1622fc264b513a3244e4e30b525a9b89c8b10990f22d4648d754c9b8524bc92d4dd272de87830c408bf162b094d32a16238d3913926e8796f464988408b11c60f2649512922f24dd272662451d1732724dd1f)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (((Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).2 (Nat.shiftLeft 1 151)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2).2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 157)) :=
(br 97
(br 163
(br 99 (k 7 17 0xa48c116625c488c925a295212ae0c12ce5fcab9ea08c94a3a4344b51112113a3044f44a9062cc224a192127a294608b504d16a418b34b45451146c4341ec459c650ccb94f1062b455a4e2b2182325211211212ae3084b4d44844a8332521d4458c91822ac4e86089d0952d4948d6938ac88b2951f02e8950d625c1344b91113a1c49a902304b31210961851f0c622503) (br 89 (k 8 16 0x5289129a474a292126e2224750323e43c1bc3f84dc9ea1e21a8fa862dc6282944e94128a4c50d22243c8fab23485a8c514a13a1fc950390da9086292d13a5885b8551062d44f8ad30450a920b728447c9118a1ea2dc468c51044ac18cb88ab15c9b8488af0e22844691d21ea88c198a2dc95081142474868c0a06554a684f88126e2444e90d43c8f8d62fd0909094d1968d8e315643c889310ab12e8f8558390fe13ca088f91b1c62ac912c440c9b89113e19c8f8108370ea18c4f8ae38cc12ae9c85288d28a4244446589f2123146b0c54844f4908ab3042dc1d47a8b71ac4e8b528529) (br 129 (k 7 15 0x13518a2da315872be13a43426b5a6043c93712d0ca624ac9112922748687907523a1444ba666590f1452a61d49e92d1633068788e8b527a4e496953445071452564746449c90d24215a535374d4534869373151f08d1352420ec4aa3e11cab) (br 134 (k 7 14 0x17c4e86319625238c6593e47c3f8af08b13e20c614a588914214d1f0a125238d0f0c516a8d8ac9292122dd2b21c2843a8c5091196184a5484224a48651390a516a9390f26a719371110d22844596726a8f8318888a12952b2544e49a84a8a12523581345957d2e635a562e6584329391226594623e5448784d15d242315290d242423e5b4a08a53924cc95861272888af224bf) (k 8 18 0x47c848911623d4628bf16e25c604628791ea508848a118a244a312d2624247a9490750848893a26e46c5894513a28ca511b28a3052906d24e4f43c89116a544ac949262424294b897d47c4b4a8a3a2a25345a8892e64b5112545142b47a8b51828e8a893329a2dc9694925288888a4e4f85891d2622d49c93311d49c488af15d47c47c349070f52552b25220e514999272724a43d50f27d35050a5625c284628a50ae25c2949132c8f8518a50f649c304579062562f86b21e47d2926e2fc3d44b88924e0f253494927284489c624e47c7a89a9453322f87b26e2fc719560e22244b44491f0c232c3c94a26249c8486d284284325090c2294ab12b14a135664658fe568968368792864d4cb1425189120416e2c4f50d2284528508f523e142528719622ac970b715a0f67a8b11fc518508ab1c64883195112250c418c523e5792a0cb1ea9494516e16e718cc89143c4ac488830d6938ab27d21)))))
(br 175
(br 129 (k 6 12 0x35e2c22453712d29e514a992111e8790d1832e652c4d4628508c14352b2ae54c4ac5a50d1424f4aba664dd4d21214a4e4508b550452c2d5ad18e2942950d1662562cc32c478791664b8ba8c155c2ccc74cd1d) (br 131 (k 7 14 0xa51061ac5f8ad02f0861aca115311d21e5752927c1c41895111a49c628a12544e45689392b0ad0ea1c4468f50f22455916a16a49d3d27c13e2accc9611ea9693916a244954d44244f45288909a2d4608ab4b446cf50a524cc7) (k 8 17 0x2865849994b11a4e44887a9391226554d0b129232d4125214a2fc52c5f8cb4644aa1214a24432d531422dc4b45287f09a1d4c70cb18a1d47a8c14a5210a516630425c5995126227c27c529754b45d4c4a422a6609ea24460c998972ae0fe2fcc19332cea984f8a538c949968e8485732ca2944a8908bf25265a1a2421294848c8b513a14a22c6089f434cb0bf2322c44e8950d29689093d2ae504a149c274958a11664349c909122256464b489121a4249caea0a1192204612ea5a487063967126c792b25a14212e5299690812d2b0971662945b94512a909620f514a544a994532c9b8938a89451269095331c8685892d12a3d52b1668e84b8b715e2cc3d52b0f532d2904ea565145aa828d86746288333e59c26a5a3d45089688ca7a5988d8b32724f4a48a794914254d2b4844ad0d09523227449c52553177584a285a89f1352d03c962304f512129e23c934d438cab8b30629424d52b4a50f)))
(br 187
(br 129 (k 6 13 0x1592d655c9c93320e3025d49ba3e434514ad94b21c2fc1d9072ac4e4a292d2a64844dc969216ccbd84893928a484869511fc47c4890d16129e2fd213154d09d16b4d4ba90925aa0911) (k 8 19 0x1331c61e49689d36a5ec3b99926e13a2d44dc5897120e5852d10e878438ab49c4b43b8b52de8f84893914d25254c418e32961ad0f12915643d2727c27ca18a10ea2ba2d45295917e4e5291562ce54c4f89543ca784249cab658ca185a8ab14a20450889212444951350fe2346293915e424bf47c424b391111221ca294146d0d08713747c998ab24e10e52ca193324e4083b8b99b325a1fc5193523207e46456d6725c4394347c5b852ca991f2045b90d43d4d13514652c8d8771ea1468f92712723e868c14a44fa42162664948c114226a484ac95b266242a18b4aae444571211212441b4488552c45092e26e4a4a285697e3b88f92112a244588a10a111f24537119292594ac98b2fe4449493725a338b743c4cc9494321a43c9b91128254d1b2cc5c44b8ab2424a4594968791229b95328221c2b43a92912d2ae5cd4326e2ad271350ea106655270892b22944991913a9484a9492ce564ab41cc7))
(br 169
(k 8 20 0x9f2924d4a790325a48425c41d1117646c81a1e2824742c44a89d14a2d463a224b44349c92d2ce38cbb2869387a89312741c9990310324e90893a1a5048491b1352ae4cc93a3a1ea41c989332065e44dc5993324e9090d08925a484488c51822aa544a192d4251d6547510919661ca58f525a5249b863a0e4348d90310323632496a82236234838839032365ec5125a889211070a24b50f5c4484a590d26e26e624a48b31492721e448a564344b4498a11c623d2143c17e908cb2228185b8628b743d1b1032864dc9991126a83a9a2a24e4608b523a2929a94318e23a4f49aa0e48453c9a90740c23c90a362ccab12132e3126296d26a2962ccbf94f16e0822ccab87197e2853743ca189a8869431965184597e1825252149c4e4608b526a26a49c9c8b528c5fa0e2422dc938b346d29)
(br 181 (br 129 (k 5 10 0x2748382cc558aa8c1242b79bf21a9a89c90726a55cc547c68ca790d25a484a58ab89092d0feb9a9a4450f) (br 131 (k 6 10 0x879592a24742d51f24e09694550c8709d16a4749392a4f44893e2124dc2445694926a2d449ca493526e3ca7a16a1a43b9111112362d4848511c42a94d254c7) (k 8 16 0x109296484998c10bf08b1dc4a4a190d2424d44a4a18712324849ab7e2b8a094d232d3a6e21a50c3b88b3962424649892d26ab390e2521dc4dcdf9294d4b39a710eab84e4968b52545585590e29e9083c94112a21c3282545589d21d7d50cc707710e304658bf26652c988609454742f627c658a1274459391829484f8608cb2522050d4d42ac4e8b98ab50c4f8254ad14a4dc948ee0d24dc8f27a638c49393563049a91d4852715124e444c788723e24e4f55d2520ee66cc392918e2dc9993723a9094112726e3142056716e2844388f91d484a0a1a8d861cb79572964393716e49c244a594f26e2b45192716e90851a1a2ae096234ab9c652c4192727c50cd388b13e21a24447d4b0f669c8711923eab88d9354dc5ccb7534524459b72f608b49c438b7484434908e32964fa524450f))) (br 129 (k 7 14 0x2124e48694f0a54448793d23a514908969411924248e95710f27246921544a68ac8bab0e65c4cc9589f21a1dd4f21e2b653c8e90f41c23c6394927251431ca8945474b0aae9a89a8b529a151242b791e29aa283091d434c5) (br 141 (k 6 12 0x9e88fa221dc9394123a2dc1620843c8a516ea691d2549484a8a1a3e282444ada4e2dcc70b722249c8e941434654b49452de4cc514528c532ea18568a143c43d2916e47521) (br 131 (k 7 14 0x1ea1462d46b09d23a718af23e5bcad93317349c2445a93923a3042d4608d638c949332b649c9f09693a4cc9495b24e2222124449393a4a8c54ac4d43b8bb14a12e112244ab1762946483b95a9e81ea889561d44d4ab8912225449e9392664ad4d254c7) (br 135 (k 7 16 0x5152d2de28a8f96311f2c228a47c8cb0e2dd2b24e52c51438d432c617e23c4b8b73d425cb3a3e49ca58c62ae3246086724e16e55d6f1d424d0d14313e2fe6043c8bb1ea28423c8f8959ea59c868a150c8729665c4849586323e53c53c4f97359c9714b55c03ea196f242434ab8bf29e5ba9a3024f4a78b729649cab92d4a4162294b791f11a4b98713d27252c8713929e22d2716e4a511) (k 8 15 0x3b98713328646456d352529087a9212324a455ca58ee50cd39662da50cb99632b610eb3a1a2965344e85591d4cc5694114115a535392524842421dcacb1e15643a6a0e22ac1c8632fe13c18c8f14132a5fc5a84d07e16c5590ea198e26a2dc1dcc72521061dc6383f252888a18c5232284a292948428c509412ca52d0d07728a2fc5a8c104d2521e4488c122c234488b115a9089506d12a2044e9350f22fa594ac9111025fca68ee4656709d2964b45148497d232ba91106f08d106c587329ecb89c98923a444a691926ab392e0e20842689484d04e5a8b312e294c747d2b047a3e2942ac52a5225a156b397b47414a2ad4b44438c2d4a29672a238c514a0a5a8e8a109511f16a31a229585294b292594524a28c14744e8508a5292315294342ac55d4523a38c9490d4d42949c96918a53c9a91d48527))))))))))
(br 91
(br 149
(br 175 (br 122 (k 6 11 0x29248438c4e90a1fc9c8b29531621249a89d23a5488492113a2249f05313e4749e9212a612e254b309d30406c21c399c614ca99126388d) (br 80 (k 5 15 0x14e2cc9f0a2114b288713a23427c7525214e1ac3a96a0fe14c4f83f9761cc4d875324528c5) (k 8 19 0x21224e654a690f14a4d55927a26e615210c12361362c42e8bf2645948913a2941d4438b1136274274459312fc2ecc5254274448c11364f8c183308959c628a51323042952127a6383f89f0ea4844e9661362244c9091822944f8b51c627a6383a96626a5a1094c4b091321e46c8c95d175212434638b35044fc4a8bf23243c9e91353443c8985918e48422c5709b27c164990953425843ca322622425c4ba95350c9fa3a4f466c6398306612c849211364cc4f88b51c27c638848a513e31c8950459a5a21a49c9e92d21e4648488d0b318e25454a3a4a42cc4393d0b372c4b14d09b0e65348ca6612c0cc4a92d2cc464e366c4f4a690d24e62487909252a9aae185166908b51271660d5592ca11660c59a7aa490a16714a448528792c45a84f95321a1a44358123a4b4264ac8b887d2ce164b791d1c63aaea0c659c598b113e4f56510d0d629cb53045d87195918262c9e89e8954c4b38b331d11))) (br 163 (k 8 16 0x236424a98e30b64742747186361c868a490913e51471a5a23a5d4ac9092424a486a6e13a11632ae60952424d84dca18d6298a08cd89f2ce448c126e12a2244a5371ec4c9c614a2744a8992ccc714616a5244cc59a6e5f421c51a5a13221c2988d14e2ccc1121236588a13142149b84484f98e4dca28c54b427c9f92926e5084d8c525255d090a32e650c38c992528e8a084e88b0d64cc1849393d16271a5a26e1bc4389926654ca185f13650a36648a286326e2cc7189391d27aab9211331462cc8489d1c62ba424695241a42393118a26c848a316649c4589d4b42b2869411c61c696929444bf) (k 8 20 0xb799726e2b44dc9398112a2a4b0933236429311312361652d1ea2e64dd4913732e5c4998bb2de318999812865449893d1514b47a8ea0650aa2d4b122643434e4c4b8a1a2cc8797e1122cc9e98e888b394318a4e47a8a92ae5248e90d13723a49c868a888b13a4b4cb90d10d26638c87b4e3d5572264ca6a166434548c72e2a08b89672ba484484a2aa25b49a843c4293d226ab8f5142484a91570f54d4588c927a35670cdb94f2c63062ed0f4b461c8795127a8d8b090f0ea544b38a9485892222364dcb390d2224853916d2862ea888a930618e65d215254d0c5142524888b89352929b8f528250d29)))
(br 135 (k 8 16 0x162399392362a49e8a195927aa485088c8b10d72be458b346c4f9450a12c25253d0c12929ca4223614e9b957286868598a887354c2cc5aa8a28a908a916f4645247a9570e61ae3154549c4b44c93d2ae2ec5494d1bb2b250c319130ca25a3d521152b589092d1622645343d9521cc59aee9b8b58a918260c89a1a9a82b29b8a9a6aab85dc9bad663caf88b0534c54844e8b512e5155309d58d4911b29260caf95b4b44f4aa98528a4d444c44d572b2484a484988d5dd3712d46cb30aa8a126c538b30d626a1424d86b3249f4a44f4c58b121a27414c5494f13e434a72c60ea1f44690d10a274b30a92422ca14c51a1a2924b4b993721a484b32fc50c9092d1621624a89691b12924226cc1162598a13144d44e84e8a9252484bf325470bf27252511) (br 137 (br 181 (k 7 15 0x1372361ae254548b30b350c9493d1ea53ca98a99452822cd3712d1524a45f8952a64dd274d44dc9489391627c24d5f16626e49c2855f32422c508b33142cc7a9272fd211412b653c8e8469414cc4dd2714524e0bf2829994f24eb99870bf2a6504c49ab0869b8ee13e1dca78c5129212514a689493135c304c555c930a9282574b495726a4c44487924e425651432ea554948c52850d) (br 187 (k 8 16 0x9b2ba4c9691421a48493725261c4d43798735c2945a8872ca1ecbf13729a424938719c521a4b48e9371ea908b09650b526e13c328994b4868f54d4950870ee26e3582b9412ca55c4e92926e498a31372425049493532407c9b844a3a4a49a9822ae214518871ae5f9521ae19238d331351571ac938c10c926c990a10359364fc9a83b2ce0bcc11c619235c4e8bb0460ec718398e315c3383eaf84a957142214284359570f66b8de26a1ac4c92e4f89691128225a4d53316d35e8d8428a113aa185f9092a6ab86090d2361ac6286f17e9f88d8c512eb383f96507224c609414dcb3) (br 175 (k 8 16 0x6b9411332824e8872362fc304e309d1522ec398930790de3584e9ae3049f16d15e194278ad1363046b8f50e31ae3d4499520f215d5d4b09262d4578f52553518a26e5fc6b86b9a72f65cc9f9372bc69c4b98314a2c52d09992728653c731091ea1e46b0a510a1cc588a135c9f0691264d4578f5162284a6983254604508f518f1ea8d97326e54a4213a4d43288d1322224d8ab9450d2424938930d603e24c8927c55c3f842863242514892a4224428a92844ccb281a88b03e2349b95e11a14c4e87d0ca4991135c2644a94f14262854893aca16a8897e868a289922254c9089b929584968751112a64845492d1269e9350732ae7a87a9212a22b69f937266282544a993d2528892d2fc116498730a5162b292d242444509ae126464b292d314b3) (k 7 13 0x24e23a4c4a09270931166b8c127c4fc9b94f24e24e554a094f22294a1a1974fc378bf1670ad1823aa3a1423d52924e9089f898979534b08a92ca2649484a89f2522652d11d1327a9274d43144d58312d2822b86091d2122a4be8c50c52a2c1aae1fcb389313f23a5d4a884c843126969654dcb3)))) (br 141 (br 134 (k 6 11 0x23a56ca18a928e126538d71472664dca18c51ae2222a6594b98b313a6b8c5142ba92a18e604a989c98a2c2544a98c530231d1d1ae51d21) (k 8 16 0x9c91d2c49b8c910e254ba88e93d14e59c5787710e4cc359ae23a314324d3abe28e9b86b9a12ea4a4f515e29a54cad86b24c22c3c8af1425dc628931c61ae0d49e91d10e2ac3c87191d26e498a996b27e25ca13245892a18f252a28a195f2a67a85594f26e1acb98af2665dc509ae0a135c9b99254a420a14f45289d1620a14f45883b8b14fd530a11629089f9291471ac9b82a9392ca5149e84e8994fc4696214228651c509ea4a44a4a2a5a9098212d2545898a59825c3fabe4cc8e8990648755349391d2222657505b0c11123583db2e17c8707b10e25c5a87515a29460a7a2e62ee2a49992e474474ad4844f4909332b6242505371dca9851c9995b54c8e8848ad2223049496b1331125d4a19472eea9a7a27a6f4a79311822944a4c50a530656c948931c6254569ea05eb9a424d83487d14a2744a8909092521a43e89b116274c11af2224c9412ccc7)) (k 8 17 0xa997328a214648c11531ea4a4a495225a554a496714627c39a6a38c9984d94328e21c3593d2ce12a4b44393d38c9998e13a2a45293305387b2a46289d254439292b217e624a99772aa5645ad370c110e8e8a9a522664a43d91d14523a60c94aa6a48ee2d2564ae95f159514988c89692b25251d0a3322564c2a52428a143432a428a518a6149e8349472a68e87725257c2943196b0d738aa195f1532a28e8af8c126e234568b14d42145f88d13f294afa527a821cbe9525149990d18a57c4f8548528c55247aa5250a4225257c524af9414fc5f49f14127e57cc72428c84e92911616a4c85a89d1731dd330990558bf28e57cb511a9c88b35c5d89f9852ea5545a8b9a6651c43982284294508b11822749f12d0d63044c4609550d64d88731d11)))))
(br 163
(br 85
(br 95 (k 8 14 0x11d0d7594438988d7071a6220c998d77145aca71494744e9ea292968b988326635c204a492911205a4c4c123a4e50d162888528c105327e598908a09395f42956708d22c096cc87b0c72ce52c23b06294630408de254429670fe11a4596609222c4a9465482748d1921fc548549bb0a6318908a913a104b307525a484b385728d3517d152524d488b2b618e18e0541f90e5f452ae626a0fc3790d03f5cc3194693a3e1ea4a45cc9a94527252d1f11d2a64a93325a44507) (br 99 (k 8 17 0x5a89150c548a191b49c849372062b44c42a4868a54dcbc8e28a910a5d45284150c5cccc87b20cb382b9662a25ac9a8c129c2cc4749ba8654450d5f0c918257ca8a5a8d8af8a895b0be20ca78d714e7aa4e2062951f4841749c85b2122b427481132324428a504505f09e3d86713e22227c9687b0b6214d7091206598e247c14a15c488b310a8d8a191d2662750309710a1c42947b47ca92544748d9971ae15c4894123e2ca4b4a092714147c4312124e5cc8f85f11d05f24e4d89f1348307112132e4d92d08314a8f91140c87) (k 8 22 0x20c5493514326a2a49c93725a818a99111ea4b51b24e14f57c9a8be91d26a2143395909aa18a719d2625f4a595f2d6072dc85115f10a1454914e4fcac8a48f5285272524dc2cc5392d31e8d85485991a24e3da3e9088f8a491f14e1c44f89b12114e47d030fe23e18c4d9661c660c998991361bc3f89d2a4f504527249c50caa90347d351110a749c9b90723647c650910f64444f91b23e5a96226a4848f88194308959c40c53a7e8689091f23659c8390327e5488f90711f20641c7d15a4fc1fca722c0a720c88a4e25a4849fa064f90e2ce0c64c53730650c182998852ce1622543292150d1d13f26a5545884510925440c652524cd0710712a242a185692d2422553547c38ca18ba87512a13c3d89e9451c62a43f89b6045d5494844849aa3e9382549b26e2eaa191f1832b69f94146cc9)))
(br 155
(k 0 0 0x0)
(br 79
(br 135 (k 5 7 0x10d2062cc4b4588b32748384194b2b627a26cb34a450c969290c115249c18c60a524d8948ad41cc9) (br 131 (k 5 12 0x519294b45686488514a2b4a89962445a8a198225227e54c81982525092661022749492b1822d511) (br 129 (k 7 19 0x194368a329a2444d48115a2cc508a52a6514244528a295a8e89d0b34442948891d1612cc53a1a2b62a24d52b24253ca188893a4b4c11791122861ec359792a45282b97530e1823a94b29c12c608a90a514e6543a94512a90a1a09618c7189593632c18c2f0cb1822d42d4059362a57f09926a2a4a74742d4989331828898e2624d4a194502f2fe5e4a99450832d254c3d82f0d6638bc93106512a514b107e264e3474c9) (k 8 16 0x484488690ba2849e89915f0914748889d2c4204af94513a568b68b526a16a514589671942a49490914321c90a1a25a21a52cb988d222439531624e98226a26c86829c3fa22b98474b39064346589b1292b225452a229984a83508b0d6bf92d0356cd43021a66a987a88b0f620ca892d1964d48e91138cc712d25225260871850b0a4a4a28954842525089525a849922a62b45287912229c4e9292224344a4a1865a3a4ac888b495325256c41831929484538872868689d3044844489513a4344c8ad15221c2567a92d60c254a58419212be1ad2b03aae657ccda9e32d3314b1ae1bcb98a754c43490843ae6a198e25650c588cb15a304948509532529089d32527))))
(br 129 (k 7 16 0x2145685692228a26ca196a16a4b4a8a221c65cc3795f25625656885142294a2a421414d4c48812868f89f91f26a15e5dc3d89b14a5aa1a24247c9a89d1212c4368a196526a5545090f23e5483c89d09d2c4cb14523a4249894320e4b49095e6484d90715a4445082b5430fa224889212bc878a907b1365a4328992225389a85089b23490a1a2aa4fc9a92d23e29c9d30426a4e4a904b2b44d911090ace4449c92d23e5289a8b49212b44e889324c7) (br 81 (k 6 14 0x458790c6594a493513a2c49686d0711ae15a8f8a12a45789589115a1e48f89391f13a294274489390f2569162bc5a9110af11649d0d20e658294508994342649482b8c9214838a12a4c5) (br 113 (k 7 15 0x214949212924c4ab90d22225a444948c106e294a70408b14848890d32c514a592d2a22749a8ad2424748898e15b2e6204869960a94349885490d2b672c8b2f2554b997e1422b45f91d152648a489515a2b650c5694a3249098e9384188b21a29c4d82b4429514844850d32c2845889b12e1b4c912a2be1ac6087a952484c746c4a4a891125a49c11c5489917324e5f94e87907) (br 161 (k 7 15 0x8d936284b392b0a91825388691f2bc484c797d21a0b48c69084b14e4351b0a913226c5384b14d14e218b11212c2434634ac24220ccb25293b0e10d196c195725a1964848e8a749c6ccc194115e29d1f5cc2725888d23a23a594418cb18323ab394131c32c90a1a2421522c4c116a4b44b446c969365bc4199610659c26c419922946585331d2b57c10695a0e11a2c50f) (br 49 (k 7 14 0x2644a8d494525243ca913a1122345689d19604c6b08912a35c9700e26c32ca59072bc474548ad13a46c1948911b1522b43480e324c70949451162b46b8892a42d4588af1526292d26a12a2bc9492d1624f51b0692525b4b298b27a4b50f1491124f49c91b41d63) (k 8 17 0x32c5f941222264648690da2342346094919226c508f52a44a85786088914e2fc1e4a48a4b5217ca88a14343046493a548cb0969111ea5f9210d2324659022922d45789d2364aa7e1923043246295e2785790f13635c6588786d20e4e5452c25bc4843086d12a2a45395b09e49d9b04689b15e8684886912e2d427879282408aa93a1ae2d463ca29674e4648cb0cd8310f0ae5849a90724e2742552b1ec2a49e9110a914e4f4ad84689d14a8f8af20e5853f5ad73135065314878d719241c8d88391f08112a43c838c91aeb389e14b15a5cca912a25283a7eb185f85723a46c9589b0711360ec88977236268cb11f2b44e83142b84d0ad1a51f2a426cb28a9324c7)))))))))
(br 169
(br 85 (k 8 17 0xa92da22cc3863a5250c304a12a24fcba9491511812d65d4a889926a6089f9453025cc9084a8a3524851732ea4dca19494b51d099155224528b983f2822249d1332ce4a82b8a729e27d3f2b638c51a222520852fc60a222850d06392e59cc58a791d09e65c538572ce23c7190d50c9f86490d4dd030b518224c7a9512961925253d12e16a425370b10724741b49c85d304a08b50b592a4742c889282638608ad2825748504e8b392a63a222852711112e1822a49f97e13e51a528388394f24e26618c498b1097126909922d42d4498a92825cc8892d1692a23d484893a5a1922044c95f15259d4d0e21221242c88111259c93a224a856c9b2e629c4a54f27e9098e4351b) (br 73 (br 135 (k 7 14 0xc915a2a4608b31761ae7a8c38a740c2cd370c0903292ba8a50c12069a86094b1169ca9a1031822cc9b98a1fc55c6b8ab89726e35cc91675249ca6a968508b32424249685986654f0a9585210a128ca598a26a484aa93d16a1c62269b99f20e1f89a90d0f2524cf8aa608a48a11132ae2424b5372ec60992949110a70ae41c534599132ce41cc521a3251b) (br 141 (k 7 13 0x910d2598b99522b64a82b459a263245892e18e234868548810ea598b097319612d6712e5384a8a9182196948c90a71360cc54854a520664cc9887711e4449527a6390d53c4f46591330e2e61c45493d12a53cc714f19660ca74fc3148e8b28a74f45891319232d07) (k 8 17 0x26a274ab93f11a658a51670be26a23454a7e1fcbb08f0de18c45895152628378379764f4b310d27e2eca892d2623246287191d132548194c519218a4589e8b35f427c4585489f0cc598a696552c88a7e6b8ae14b4849684c8330c6234d705993d26c468a91450de9492d55c7729e2e2534608c5152152435290a9252284628a6a7e6b85a8752aa2442b9351ae504629669b82ccab95a53c3c8a314a2d42c4a78a314f2a45998a25255c568990ea6492e1372425395f08f11d29c9998a0c61524249692128c9b9922b659c9b8a71c64248e98e818bc9830a655c15a9fa7a2ca4d45a8c9162314ac9132969b8648c718a5644e4aca6e4d489a524cd07))) (br 99 (k 7 13 0x26c38d7f196584a18a293329632d570cb2b28494f1331964a44a54f1c69086094b2da59d11050c9aab252cad1022544b91113928a1e44b95d282554ac9334a50711125247418c94a960ea4a4c594923a52d2112d2424443d8b51764aa4e1964449088896d53cad9071792925c4ac87186309b57d2150d03) (br 107 (k 5 9 0x27e49c8888ea0e4cc1dc9f85727a5989992125228441cb1324538b5) (br 100 (k 7 14 0x4ac908ad2122a47711341c5244b4a491353c8e93312b1c64cd072ba4c423c8381cc90a9227496b06938164988d21dc5484b0e64b8c610a4742a4ad2b22845189526423a44d5724e2566149a90f304aa89720e27e284a4850b0a11e9a9552a529) (k 8 17 0x13525a1ec44d4b2062e608c8187353c9f9330948f243c818468a92526245d87544d570bb262434998790ca23d6714f20643c4c49a92d25228687aae4cc570bb0e622618c48444ca197d19439a9e1764844c44c8ca284398ee4d89083788b0f63a8990750f650c398630ae27815c632c48f49c2648691d2524849383c8550fe2848682a9592864a5271cc55c4f50f16223c9f96627e25a4854340ca71bf0da59c6fd492ae2ce9590312b27a5c51109921255444c8f4741cd3313529294a0e20e1365386309993941c9088392b29c18c16c991469396224e18c2141e4e313a49c4ba622061fc2d9270c644d43142568999af2fe5bcc396707e53c3b8a306f29e5cc1f95f44c9f84cd2913a2c451a4e24e319760ee25c319670fe212274a692903792e2ec1584f2ceaf8a70fe18d2b2cccb))))))
(br 85
(br 175 (k 8 18 0x4b49e8f511135a5054f10d2924d49098b52c2345f96517646488ab608d29c0fc908fe35c2548895910e4845712126a142868e62724348891956d731352522848688e8bf11a5045d8c116288a660bf16a869c612924e54821c850ce1cca88a113a49c9484a95216225535324474969272e62c49a8a92226089f92d22222c3997e28620c4b8ad1732861065ccae94b24e428b9a2224c950212b62e656cb2a7e0cc2b91d26e52cbf31d070672124b44d4a29093244f48492d30469c6395527a67c719730ae25d330ac96711e38c5892213c524b99552ee59c998e32fc5989a871152184b49929f8998974349b84b8c90c959c59c2a44d48ea665bcc713510e26cc950c9ba4212e4fca48b529e4e51140c444588b312909625aa28f548423a888852ba4b47a85494d222b38474bf95b4a4a697348459c8731c2c49094d11d28a949925051b) (br 93 (k 6 12 0x31d1d13a4e48c85493718e4649090a4a49690d1420bf2b2b98a313e4cc7a91944421c588b50931062fd1d25227e938938a9254534948a926a14e6093e4442b45348889325420c99909222474bf31d07) (br 95 (k 7 15 0x908528c710e10e6a4b3941624bd95212a2c49c8a48952a4969211ea8c89892112d2666a490b2a13a4cc7a91d23421ca91469a81f8c70468e65443f9115ccc993709fa324a488a66838a08a92d258c4854b23a4c4968178571c65dc538548b9a6a8f92d4fc8889a9074cd030c715269c1b95b1164fc2f87a89d12a4448683f10ac187f08711623e5dc53a7e2fe20c2d83f60cbd8e618c4fc09d7728c4dccf9774cd27) (k 8 16 0x2e8450fa2c44a8a293352424e4a9454d42c49484a8ad4d44a51b23a14293a4214d4b48484aa3a25a4cd291452b64d43f93313a9392127c50ca29670fe2a49995121226a8f8a7a428189f9292924cc4d52725a4dc8891b16614e4450311d0ae2d246d370851ea26d2716729a29c8d91d20627c475271752110320e49c71893893a8a2aa524a183889b1662e8ad3d48d8818711125aa3a2364dd4d103444b109a87b14e818a92524c48691124226a12641c3f8a722c1eca947c41d1b0f51421423d58310d1cc458508832ce574548f550d2721cc113f25a2ce20d272224ccb98548892222229f89b46c27c88a062b42b4648a92924b48191f0a72364dcb989b2924b48191f105211331023249a85b09f50c25a27442a4e42490890a364d8648f508fa6658c81a2224c598e224240c8f88fa6a474499524a88181eca923a2b4474a885f27e59d4320c46c9e9670e66b89b21cc7))))
(br 107 (k 7 15 0x4442b95b2e64f4214b99332a44a8b597312a4842194e294484639960ba2c4949920c62c2294a292d2422849e96649c23c1e48c93a5888c93123a214549270af4849485788d25a4644592127a5444649e9512a5353245aa260d2284428c9943296638a289327e18ca49430e625c3c8912722a4b10952d507) (br 99 (k 8 18 0x29a4348e9210852a46fc8692126606a8e9415fc5d44184197f4cc71a2224262cb09ad2ca2ea4d51d21a2b253ca89492824a4a59972661c64749994b0d57f1432b24e4849290ad23a4d41c56732cb29732924b53d60c11c538cb0a921a485950e31324a40da22cd8868b5222294658a715a2b252c9e9212524344e49694b27a71b061323d45683f25a55c8683c91914a6587d4cc4b0608a947452c9e95728a424196254488a50ccb5a424b5431210471961f44b0a95fc4d93d4ac88a0616927a215432b21353064b43ea9613f28a4253d50d1d2220fa50c9f92d19629c5d88306a2fed984b222958a186249aa86294aa92b4f4a7a528389c92d107256674f50f5132428a792914f444ab84c8a532d3312d1964449e94118321c444c194110e14f24226c9890d5ac330de398cd935196505335cd27) (br 100 (k 8 19 0x8726215c2640f99708e25a4c4b090eab8658e32ee24c5446592e1c69684e99d25a38c4b17715225c8d27a9a8ad84f07210c5d88914b58452c5ac56a8a624a68ce5dcb785712e908439452ae25a4cc44ca1957514424e347490a061c62fe32c4298b4649085695d15d2c45484fc852424b5612fa2856710311929247481962484508811524b8549132fa5bcb090923aaba5613525a9588f27a15223d1d23223a2344e9411132a21e48ea6a12a654c09622b4549c627a38ca6afa8388c84b206304549092fa5a49e9212de5144b438c9302a9522a2485ab11e3044b1211262ec4791a4f53543c4848791d1134ccbea4e1c61c643c9590a24caa83049fa8a1ac4395528449c839132565549a9522bd29) (br 101 (k 8 18 0x12c3f8bb3065bc9488e91115a2ec3787f38c2843f86f2ae598ab90d2424644d87f4cc41897151272464848ad13a20c60867252434598c60a28c14748893512b26aa688f0c61d48689593126a26a2743f8e364cdb8a18bb21a9f90eb387192b0c115e11a9593d2322baae0fa264348a12422444d4a29212b4a78a508d1165792e8989e93525623a13a4352b27ecb88f2ee44c1742849095a2941e49692110e1acaf25c4ac9a8589454755740c214488c12324e4b09112522c21822b5032ce5742c4609454d494a265241f41a8592522852b41c1429498b2fa4ac12c3f8b16fc8696b15a242435330a121a4a45290618d27) (k 8 18 0x8987a9312269388d25a2bc514498af2064ccab8a713a41c4852d1134ad6112b226b78939672262bc49a1a2865649e89aa264845993324e25a26a899092de2ae8189696f2069f89326649c8f25611e20c4d8672060ce958b314e25693a1a8e84790d27e2a49a8672ee4f4ab8a29352ae4e4a590d27a878aba061035fc9093d4ac99a9a1662248196f13624e214498b320621c4ccae9311312ae4744393f2565a88944c44c8eaaa86a2211330a5b4c19572725549a92149c5994927e21a5245995743c2cc438ab8a72d49aa562b649cc592b157256a195526a2b64ac11d43326ac91341d29))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2) :=
(br 91
(br 135
(br 154 (k 6 14 0x54caa8b997e29c54c3e8771364089f0d62a629cc187713e4bc618a31531863985248a9992546c88b29e29a524aeafa98a5617e304538af9ab1632ae57c6b32e29d2b2cc22c399ae17e3043c8b53224e44ad4f25a35d29) (k 8 17 0x5889b2a64e8a32520fe1ac9897e13654cc114a0ee674bf8470b2544508c131629c3343b87f25e1d21025bc770fea98c61361ac978bb0f2204539462fc950bb1922043b83b92f0bb13669c669272b674aa625e49c4d8c612f1aca31423049f1632ae27a60cab92f5bc5249794d3165fc40ac2116948b09292fca791b2a66184e8851ea2944a89393929aba84f87326449c9d8930feaf89495d22a5c4ba89913d6bc1cc9e9ae29d8b185102594ba86bd7717e5b474d3b46c4e5275cc102948f55fc5eca389d96910a3052f26226257c4e9732768d82487914a1cc8aa7218294a9229a57457d490f5292574c18a712a9d8af93b3061acae83c92a3868a8b18d92a24b4ae91520453ac20de1dc4586692d25e6447f13e29c11c4f8a72749c8d395f14e4ec4c9831cd5317513954c9e8cb95f0d6978c346c2146089d139295294acb3))
(br 137
(br 151 (k 8 18 0x4c461c4d9614fc265390792621ae4084c8c92ca719394d42be3d49e99a35c3d49e9af2aa5051b0e91b2264af89b1265448e93103f94a5653d54c4f45853f4ac132594d91ae32a5c44c95f3053509717e46c4a9354e4614429552e24cc608814a4b30d709b08e262598bb54cbe86b9311029a8969c64a49584084e87b1ae54c5d97b2729a864a7e4ac6f12b26a4b93e1126dcd08319c60d638c7312a1425c49593512a2cc4d94f13516a294630598ae20499a522724389925c55c5d8e308912a294a88b51762844c8e319a0c62f64e4b3176cd8ee16638c9493313e1cc471bcc7) (br 175 (br 89 (k 7 14 0x2fa434a989b2ca4f4504a688d2524649e90a0e25844fcc195321a56c9b27a1fca515d0b234e4c4a69531367493d2324a8948813d44b46684b87911a254571914cc62c7f13225a56c999622a64f4a09352aa23620499871264d92fc0ae1f43187f2560864b43f8e6a988e95112654c9693113f5551b1532aa4d49ea5230a5549a895434c115529a4744a92926a0fe15c998732fc4cc9fa7a464d7) (k 8 17 0x26c9887b2a653ca68a993a38c21c5d8a893a71446850982594c910211d2328d89d09b54c3f99a0c65f8349612a224c3c8b52322a21f4588991825ecb29c62046b8e94d4274a093d1362625349393f27aad87f09d2ea5f8608d917e0d224c8c92a2053522c9489896724e192b092912926c254a89572f671853ca889692b2549893a54c938d713112a60a6a1ae4d49689d19226c2b64d85710211c4e8bb54d3f27c0cc3581ac9a89d26c4c88922c3324c81f08e624449692542943f8651322d41ec528b50752664d92a29a4d4a087f22cbf09491214c5f8999b21321cc5789f2d4529ae13a1d2694b492b2544f84f8a896966d4f1652c21acc489318213a748d903f18212a7484e9b224d510d94753f0c12523653108113a1a5413350d)) (br 187 (k 8 16 0x1e4a789d25a4fc5a8811ae15726c508ab97110e23a4c92a2ec408ae83c9b22d4298bb14a2a64755735ca78cd4344748693312d13a54c5110d1352ba434a79531457107f18228419cab9271ac3249b2647193e2a253c53d3509528227cab94f07f1c61dc358aea688c91b21c38c38c428e60bc2d4308e926c1d932638868cd28231c56d3316618e2edaf2fe2a631c56c9eb5e61d5706b1924f4b989b1b23342544489f21a13658c4fae6998a30690a628c4f9762d2464c18198990ae28d7327a13e464298b305d971692a218e8c9832aa62c14c4dae654d7f4fc6f0ba89927228ce32b64cca083c8998e62644d8999272ccadaae096951294719390e32544c89b4354f07313a4343285989912a4658309b12a3644c8b30a094d2cd614cd3f2fc13a2d450899936638bd9672a625a8691b18e4a89f1291c626c2989905353c2544f99a364648b317e5ec4e55355c97) (k 8 16 0x1ae4c460c8685723a27c598995042ce2fcc28a5544baa9a35e15ca69670a526415c4c8e317e958b294d4c494a7226a2364349aa9a23a2ec6b9b75c45d4c485710d6046dd1b1aec184c91b26a56c8e84c864877166518530e62e64d5832b62b84e8a113e26c869763785d88d91d32e62d9b05dae226ac1b0e2384c95126a13a19439ab647428c3995b0b31324d44a91b60c572fd3f17123629a30e60c571324345ec869354e426d1b25c264b698910d26a4b91b5cc4b41c8412ea4fc4c91b2e21c62549ea6a4acbf53c55cd08a13161cc4d8e318718c5049a85987f31c7189a99255c990d921c9484a8571830bcad8d704d932cd86388683088538c3255b26c4348b15b10d0f6718c90fe4ac2744d90d2ec875cc331390f6594b08b32da4d4a78299290e61dc43ab62565d44a8b31fc28c40896955254e32fd27))))
(br 141
(br 99 (k 8 16 0x69c8a89d14a2624cc9c93d22ac683b27e2c26681c8c11492be6693d5cc54c5093d2ce1dc2844c83593327e51c4cace304254cd27a28e9796628e59c2385f30d2b13d26657cba98f25e11c4bcaf8ab2843350d25630d4f10e0b62cc5287513207c1543d8c323a4987712e13a5342a95d2a24e48a89910aba89395f06309d1422246b59c3b90e13253c4c49994f57cc38b493922a958c381e85513a5a44292b57ca394f5252f16335e4e45749794953c2cd474f4e3) (br 134 (k 8 19 0x931c630c6b8539532560fa4c91d11a35c6192a2ee54c1987b10e1cc5985a8d91666195f5d45d4608270f22642d94709e4fc5583306b1b22d4810ee16a5d4b28770c18a72749f9160a72d44683494a0ab13a608a722d5f1cc1ec4a8c10ee71854ca39552145549d11a25438ca389d12a2acc104f2824e4a52cc264274b508b2ca2ccd930cbf1312ca474a392725a27e5f8b31510d2608428b5282594528c1524389390a71022e24fc988852749c965364cd) (br 149 (k 8 17 0x2ce358971321dc4c49b16325e334c18a994f1623043e9834ccc59470cd93157c9f96330e1bc2f9af25e358c38ee3183c89d0c5abe4bc6b11d2a23e8a101f08732e1ec5099d1bc4bc189392b61545b304294bf38c2fc2387710e25c0fa7198b18c4c98613a4c4ad86098307607ca718b14eb38a512707609c528770fa11c2b93d2b6a98d78b129e1fca98c651c264269290ee1f4c322c4bcaf8aea5212951c5292f2a6588409bd10a26c534b89530ea4e9b228e69c938ba97b0fe29497abe5cc0fe25c4c8d64cc4586c89914aa38b895f27e9785294725e19b3603959c5297511d4bc0f93d12934ea380fa4ea997e28429c588a106226c144468750c638c6691d0de4a829c4c8539c6284850e32558513a2325249c89c99a2be9789ca7a7a9822a24f4a392934e5344c92730cb3) (k 8 17 0x4cc9897b17157cc39812ee49c11cb29391332be1dcdba5e49c2f12d24e2d25544c93930ecb94151c4bcc7855a8e61c2fcc787315627a5554730ecb8a72825dcd71a729a4ec2886909d3644c8b888a9472fd6109d072264b29271dc7a9390730ee2c46b9422c65b49d9474f567050a7219a9d8508cd49c9eae615b2ac2144a93914a67c668391429d9290971565949c8b2b326bc4ed7b16d0e64cc1d8d754c4649c9652d25555b2829789492f2824f44f56519a4e54713912f0b24e456daf2da29cc112f2b64a459ca68ab0c64a57b27266abea489392f2a64ec644978a8a3a4f46343ca725d426ca38930932c4cd0c10ea264d915d11a4a45893904a8933d44f5653046c872cc8458770ce74ce194703624c4f4af8ab0d903e2544687916266ae608e54c559ae538474ae96511a56ccd0bf2c45092f5053f))))
(br 147
(br 99 (k 7 16 0xae2143088b0fe4a8599d21421dc4d83b87b2ce7190e19a3a4a08990e621c2ec398a51321ec999c614251c5d87313e13c2a6979c60ed4f03b04a88738c6b59c54c458572522643189b2cc26c7489f0c622c43859ace0fabe0870cd6758316a1c618d9b0e328e9592916c2543f94726630c0ea2657312f12a1798b0be2b24bd3338c16647498ab2504748c187b13238c43a8e30c179530be17630cbd97f27e55c774ac6f16711621a19a5993621cab) (br 79 (k 8 18 0x14e1ae22c5194f14e26d4707f146274458b30b30eed3aa6135266162dc8998810caa392f35c6f0d703f0462ec6489fa5ea990d1611324bcb387b12a1ac4e8b09670c91cd2b09b03f14a668734353309d1761362ec95aa63182b95b0852c2258398e954c1e48683c88535c991672c262c6b95318cb357c1ec13625e62d5f1161dc51aa62743192b1bc7506c8992c230c97b2a2d8618a70e62cc2ccad93314e1ea4d496abe14e39ac22ae2ec2cc6f2753b0b698125a3a49d97f56ca78ad95329e30c978a361d29) (br 134 (br 153 (k 7 13 0xa989518247451ca7a525d45fcca91d66c3043345989510aa39561321d45a85f83387f0b64c8751564a85a8d918266afa16a23a3c8a508e94a6047518f12a55ae61821a45086310a23a54cb30891322746c852a6a3a49895d3864a48109d1d21d45a8855d55f) (br 149 (k 7 17 0x890d2234c28a10ea294668d9175264264748749b29a89aa6234e1bcb98572b62ec2fc5d5591670bf54d3529ec19864fcca8c1975175304cd8c319a3a45742fc988c36548ead20f621c298c30870a630d875cd4707f13f262234a99352749c84089d3645a818c8b13512a5998223a4e4289533355f) (k 8 17 0x584c389b13927eaf8a30a51b21b266956252574408751b24b49f83da8e28eab83f2fc524b69352b22ae2942b92d272c193f2620fe524a89770811662f82f1832d26b9571831ae2cc74b0ea38bb5cc3346c8a72b217c3344e9363042746c899142198770bb1862d82142888d07e2043f89d1cc51c3a8cd13a1ec1ecd78fe3a46307f1021cc3b87230c2542ac669021d4748d914cbf53c2ea4b4ae93127421cc317615525a4c49d1862ecd914212a53cc138c4d4d189d1ae37e57c318b99ae2543b8fe2ae16c118a30ee5385292d12a1564e83b8631566082d98671ace0e6304d787708d28c5cca395f35c564428a312a0ea1a44e92914a66894899304604ab2cc59c558b31b2564519c62e638cb394f30d5b))) (br 149 (k 8 14 0xb514727612a1888d26628ccd0a51322d4c301f0626c84289916a07d26251d650a553c5a99a1622944c8b50a50ee2d46f30c0c43f885365531760fe4ec4c8a70b114a458571922ec30c5293b1762146c8991922d5611cc69c9d8bb0c62fc57cb98bf1533068a9354cc5185f86330c30c438358870a63182b8630a626a4c4a3ae60de51821c6b0de61b022949f91625a54c7a9151412ce55c3f95b0c30fe0c56131651d7b1412a64ec0ea5886b11a608c31ccb327454c8e9351390fe10a3dabe16c062378a318616c7d0870ee4ec618d60f230c5294228e54c9d834959292528992720fe454d916207510a3d49d0fe29c5089530418c3f8a112a264c32cce3) (br 89 (k 8 18 0x5288a98657c25eaa8a52ac948a489497d55c264b998657c55a6a2ca524ae9352c22ba4d4d99732ad3f04287f304a886c9022ac968ae8c1316948d196713a2a23a973155141144a486357c10a1fc1b8d71a41c83f8532ce17c5389b0fa234c11b2558a38f52929486214e2fc518d90fe11a3346c95619a3d5294e410aa484696714209c378428d91626b84b0eead85585f1462944e8530ee2b8969391b230c608d71fc538e6a986086112a47457cae91d4fc30454cae8d72e6299571471ab59cbf93f2520daf62b24bc274978de30c2d8ab0308e357cbf88a885524558a3149294bf1cc1147a8a50265fc4a84a8a31b27185188b11a5fd294e53b09d9534545291d0691861f44d88d0fe2646b8c14d45849889523a4543054914a1884d55d4e533) (k 6 12 0x5f8312924cc0c4ca8f556ca7982454264518bf0f230c2d4b11c6294810e32ce3065ccb3a761d41c664b2226638c4c4771ea0d8a71312aa55c19a9e0f25a93a2aa6944388114a2ec6b9391322d4ab))))))
(br 159
(k 8 22 0x4340f8732de31cc189487318e0b8c08950c60fc119831ac2744f8868e613c2b9830965846c8671764a42988129c2543197e14e14e3642b8a52b6b08528b14a456c9496730434e4a55b3164342b97e31c65c9498b2ce30e15ccb98ec18c28e90bf2b6ba8c0967584948c730699966197434b08c70a759c29c22db71d209e29d972ce0d8ad9970bf1cc298bb14e2b665c53b36d98ad93313332e26cc714e5bd835cc4f4ab8bb12918e2bc43b2e1024ccb794eb183584e9160ea3a46c8198d95ccc199a2d2214c109510215c1990d17e3020cd735842749e8cd19b0ea01ccb81b2be4d98e182575291852825cc59d8b197336654a0a6258414c31ade4a463a662b64a4b8894b0e2540cc538c92c2b9946a389486313a5bc518b1a7a474b0a5e16a2be668a72c62ec5749695f27425457d631735856f2524753b)
(br 151
(k 7 18 0x621e4468669595845d8a79752ae60caf8ac9ea584a89352d24e8af8bf0fa71827471b0e26456cab8718a311cc919a16c1bc3185b0eab48970a112a0cc318cd57c4d93e10a4ec4c8e90e928e264631621341bc4b87f30c6c8a89472c26f456d3b334b30b390e66c4b87513257cc70b316702e2fc598a3142294c493117630c8a89f1b27185bccdb5a2945d98e4a539)
(br 163 (br 138 (k 6 13 0x64cc193312a54c598a8ac219a4c43a88726a22c4c89f1669680fc4c9666255f15d32a64c998ac9313065b5531835844c4474a793170c539974b44ccab8532de364cbabe4086185b16a25c2682695330616c9b0992ccc7) (k 8 17 0x2fe6cc4d9971c62cc5d4869611591d258486aa21d29a8b78e33326053166c2244f96f17e2d48686089f2de6c8e916121a304cd1595451d0949822d4614cd2c41ac6389b166584b78b160c57c4495112a3a46695d292564544ac9852de58454595474254c08bab5660c7495929ea6ad229a1662d25454d274334cb8509970cc2987b30630c2fca69352950d0a885f09f2854d12e4d427c9b16663ae62a210a4d4b316a2924f8c7504364748c310e264364748992fc5389a8871123a4b488b13227c599712744d4268791322145a83c89929465caf85fa9e5a49896d1b26689a851132608a89691351342fca506926a4c45f30d0d0b30b35b4a88c118627c65c508c10bf14a27c428c1225890c3182294d90a315f59cce8a10a32ce4f49f324e311d14227cb388912e29a17c21cab866618ab93d2ce7180f88912e1d4a985b26c4c8274868a13a44c8284e914a4f46f0a1704b331d2d)) (br 175 (br 138 (k 7 13 0x16d30254c4c89d83f2c40f254c3f9664589516a1672ea14c2cc359515848106919b2a62d2968692a2408b12924e99a11253c428530a138c38ca99311421cc4c49b1d24f8a989b2a21cc8b324564748b113a2a638c952c229c409761c6132598718b365c38cc49751d20fc398872ecc7) (br 156 (k 7 14 0x5393510e2fc2cc5787309a7188b043821112c093d09a6389a84d4341ccbb25225238c868952b22521944694921a154528952fc1ec54d751665949a98e3c8538950a60a110e27c4b8951acc717e5a83a8a511a3d45a92912a31c8699a21a2fc9a8e3166294d9) (br 164 (k 0 0 0x0) (br 150 (k 8 15 0x27c8684b09f1022ec9b18e13e4645a85a89f2ceb090d1323583d9812fc334a09890992c24349e88699727a4d85d93d1ac9f0a50a50ae56d5322c06b4f45d936638e60a09d24f458a661d2204a795b21a22c5393b54c5308121a474204c493b05e60cdb87311621a6dcc199727a4c49b54c63081116266538998a08d660cc598eb185086b2ae5340891ec6384f0663043592ab38b107914a69c6250d2621acbf1b213e2546ca7a718508a51352a25049e8e90e931c6f17526a574b1ae614a31d8d07f0c6304665611c64f8c08e92a262ca0931434b3) (k 8 13 0x157132644749750a5282669290b12fa4f4b789e94d26aa98a896909b2ba5445297e2ec8109919a3a50d01549a8fa2bcc138c9517532e4c4508a7a1a162504b095727a282b39291ac334528bb1024a43044c8a121a19a2ec1f2523994e1922c44a9c64f82883d30625c2d4988c22243a85090d1cc3388e8a10e618213e475512524f57f2ce5046b0a52ba304e331c31c5889f1412a64a42345287f3a4294b133454c5298517e6c89e89f12a1b2544a993d5d436535304b3))))) (k 8 16 0x868e318712a2744597e1161f47492e25a25a21a31c1d42f26c97115292c388692910d2ecd79312ce9a8bf0e30b662c9c8a12925c494b1225a0fe5c4971622fd6d54c38c968c49391c62d86492e1165247497e9d8a685a90d65cae98926a19a5657d2d234e8a8b296d27a26a166254668bf14ab393d2ea5389e97538d2d13514a2dacb89a8b398b2ba4358104f65d7d16732e644a696d5a53310d149266b893d1512ea4cd4d2ec948ac8ac8a1262618b11512b2a98ac93d11d1329a95d11d5a49c919604b085a44289d1b27195b2c25bca50e30b61cc4086f2b25d9294ed57)))))))))
(br 97
(br 140
(br 129 (k 6 12 0x12b27623a969511b21b22763348796a5944ec6ca6a478969752822349d8b89571664ac4393b4d4a684ac439772769aafa4e89a86712e4ec3f8b32ac2ac5997713e4acc7) (k 8 17 0xcd11d49c4c8c12ae17e3344a84523a62c8d85d11b4f4b50972b613c52c9da1e55cf50b39572cc2ec9f25e2ae58d7d2c24ec9484b8470cea789e93314929e15660c53d611571825f49ca7643d672550706ca664ec4cc839564a51f4d44e4a794d0a21468f8a6b162ec43c4b49c867312b394f24e2ce49ca322c16a939292cc12d2a255cb526a56c6c89d176b082cd3533a3d4e32529d84f91d26a26ab083389726a59c9d14930e8d9294bd2b0510cd1827a91d14b4e459d352520ca38c4a88ea669384a8971320e2604949272cc5da5616a2642549693527a5589486b17647d6341c4ccb18b3a5623c71a361ea4d42744b8470d6958951350f512e3346094b1c62649a8c64a4b313e1ea4d42444e9662549495609d47ca78592ed2f1272361ac4bc9e8f526a5994d5dcc7))
(br 147
(br 134 (k 8 18 0x510b51825989a86d1762349d0051d22eca51470de59cb583786b2ec3688f28c5549a95129246c4e8c7a8e23a28cc1a9626a4e427c9893926a1bc66aa651c518a14ac51c4e89113e284959652620b551c418c11424c4a4b2a658468471062ecb286526a718ba91b28e4b44e86b2fc8712b28e53c20ca798323ea585b13512a5984e86912a22cbf06d10e5188d86b12a32a968748e31425644a96622c5189d1c427c5189d1424687f1550fe4e43489537e1c4968a12949907f05311231c8703b31e20c3345313526614d1f23c22ca98710ce1fc6089d0fa0d43689a8a121caa84e92d28e0de3183711a4a9c613a14c8f84e89138c0e45a8a50a6669660ca2542544888d0ca4e88b09109a1743489d0a621c1c87f3342043f92d132224a52fcab1692d6352284528bf1c6969991160a526a54c5195b4b4ae8a127422c4e8339423a4284748a52d4cd0cb13e1aca78cd30529) (br 149 (k 8 20 0x3b87d17e59c118690da106294718772cc28c529162ec274518a12b2474a08e91654c48a8968e92e6505470911462545089f18eca88f94b2920d43e86b1763a44e84d0d2234458b38910bb2a638c5f92a588a1146c190e1b26fc3688709a2942fc4393a0ca4549a8a538c56d1b18e1d20fe638a10a11667185fa36a381165997e27c2fc5989f20e87aa64c84a8790fa60c508c9132574a09490992ae5253515d2e622c598a515d2e622c598ae59c5f859877107292614be8a526a5b44716d10e5f89aacead8be8812ed530cd1021bc5d8a50bf28216aae96d0994749a966102748d5aceb0815c378ee21c3d8bb38d3b) (br 99 (k 7 13 0x16a2cc4791519a2941125a92d13a11f2d4cd89f14a3187f26420e334a794925e5a8e316629e524a50a513a9aa5212a3042986b0632746d4b38712845d8509650ca4549a967236264e313e438a497326a59c3f8870951765ecdd9732a614d0725e13a2942991f2ccab) (br 89 (k 8 14 0x8b1b227438dcb1310d2365150adb7e59c348a12945a843ce32e61c655c4597e34e234318ee4c8d185586f5cc4b5670bf0ee294a891556d831b713e21e2d4b9ac217e05e1dc609c6aaa7613a334274b52ba9485589d0a647c5f84f86f2545d4a88e30534749c94a32e264bf94723e8a8a396717d2ba5fcb38ad8a55848d8e34ec11e22cbf08b1623043696738cab0a54a4470a52523fa9209d18222c3b89f4ec948a386b252116254e30bf25247c2b8e3116ed87632e1829d9472662520a62fcab56c1dd1f1bc1dc204390da13a7184f8771c69d84a89f2ac1dc4f89d0de4687f5cd35) (k 7 13 0xbf0b613a54cb514a16a5d8a30588c958459c9d0771164ccb39472fc8f85d87738d3b09111638c2ec718bf25a4e8c10ee3641dc6c92d182274b521c20c8f8e311e4c8a795529254441c8b1730c92aa2650729eb08aa8a78d923c60cec8532fc99947176a98468bb11e719560a32722eeba8e909dace2acbaac22eaa992941c23ca98a3a764a4528c132c9f)))))
(br 154 (br 131 (k 8 15 0x5f4adb3a5cc5f4489d216a53c879330990d2d4827899604528a78ab2ca3023053938d2d13b1552a238ca3a5a5251d09d17730618c999732ceb7a3e06154c608b393a4a43a4588690e90632c42c48154c8f87a981274954ac4cc4cc969394ac5591d08707e2faa69530a32ad7511d10f59caaa7a4a4234528b53a49f09911a3a4438ab0ab282a38a795b0aa1d24f4b690f54d3b00798f2d656c238634ec5e45f8e929e99a5a1154ec96a3a21e2545d549132204468e94ad0306327a2664e4a7a3e54c59ca98e94acc7) (br 129 (k 7 15 0x2f8c096151cab8262a39af21e55c9d21a4a8c707d21a3b828ce90872ae4e83b93332e21c9795754c8697e2da4c4434b08fa3a49986b2a61d228e958632a6a78b19611d24c418d4f4bc58411cb0a8e52c9792b43ccb156276664a58c725616111a4c93b51cbb8a3a1e2ac979660ee4e4a686332e264558cb10e31c8f) (br 135 (k 7 16 0x9d9310c92522447d19628c528830718812c44e8b504716a47d4714623e1c44e8c911f51c2d02a87338c8f8648f51264e8d91610ba604988932d4871531c610251c7187628c992544eca98948bb10221c4c9c628c25c4ac9794a304cb08723c9f07311e1c4418b50fe254469291620e21fc468268692964bc991624e4948f225638c94a5a0d91144689522c20cbe92912f0ec9d92b0de2381d97329625c585471472fa9d92919cb3) (k 8 17 0x14b1923a452c649311d2b896129218e1c64352d296438b6975116584a88528fe2c24548d11506e27c35886aea584a3086a5a18c8a8764c84c4c095152cae92d5349d8aea521c625c68c98a9a4a43a4988872522342aa8e2523a43a4b3a5a9daae3525b43e8bb14a434be94125252c55c51caba5a17ea094b28d4f0871512c62cca7b0e55c6386c8e30e918e2cd8352c504265834e52f08733260cb595714d55465c3197d33251cab2562cc0dcaa97d16a30659c5a94a15e2acc14349489784c84314a5a8c131c4ec4c8b115e2ce4e8ab0992ce32c5a8ab2cc958b59832ce8684c98e2ae12a0dc3f98e5bca68748972ac9dae62920c62a2b99322de55a82998a79972ae32e21cab0ee5dc614bc99729e5dcab92b2e65056f28e1662d4c74551f)))) (br 168 (br 70 (k 7 18 0x1822fc5189f1760fa2844893b14d0cab295d1ea4541424383e92e4a88b38c3644f8308290611644487d23e528449424085288b21e264be94146c2942045294d2ba4549f1424e8a59610f522a3b91b2723a44c87a82530a5944a92e1562ae3b89921e04a2549754cb32aa2aa29459d5315620441c2fc59a768e8599611d2254b28a54ac4753340c254509392661544e4a09792b20945594a27456ca59035550d) (br 63 (k 8 17 0x8f903364a490d18e3a451c51cb3a5a47c9999210d2948199a07d21a1ec2a94a21a4b4999152049d18234a594bc9551462cc4089786728e206649b24543648190d1d2254cd0c72a651c2fd150f64e8a392b13a3645d982288b08c71ea2945847496921a99852a5a146294b99331964b5032364e4254528bb1464cc5cc5295d23695a3e43ca9a9a23e2ec4089119a3045f90e2062542b97712e31c634969710c286820435a5647c2950d28c32c9f1824c88a90d0ca53c478998a513343459a3e27c51ca788f40cab) (k 8 19 0x47c559390591d25089d13225641c8191b2722722657d122ae93d25e4742042089927a174be8552b257448b0a2362bc2a8bb0c22045085199a244574cb8bb0a24e83c887132244c76544bc2ac8d89524452d390ab2e24e85089f2762cc24c3c8b3272668810992061922288199a23c4089d69427695b2a9682ccab276264b892d1028e88f89d19a15626496b0a8694a0a11d226427621c4cb0a2295d0732ba2843e85530a4b4528bb0bb0fab090228e4f49d92d14a4e88f8bf0f225e4f48795d2cd1b4ac244668268a119a2044ca564e4154a58a519a9692f0b315653c83a7a6388e8992b253c3995d09909925c438ab29e8d85595b2ea52c33435a6647495a3e8696a28e53c4e51f2ba41c2fc559632da53c658b0a5a474aea0614660c969471d252c81a1aaa86688b13a15e1745293b10e27c4591213a2944f86b0b23348107919508a2942e91210e1ac478a50b23348131cf5))) (k 7 13 0x16921e2747a9391825741f48f9391428a89c82c8a12721f44e94a5747a91527c2049c8991394545a49c94a2d25543b90f09955c1dc5092913243cf514a305532cc1b2998a12e643c28459a561665a464a3a25e9c895915272b28978cd13a4ac9c94a2e2474609412ba4e55540c23656c528652064ad392524cd0d)))))
(br 134
(k 0 0 0x0)
(br 100
(br 104 (br 138 (k 7 16 0xbb11e27a4bc5f899162274ab0bf13a51c4c8e318e0bb2543a96d13228c5882b86917e3089d2ac474969672f65052f07311e31c5593e938af1472664ac9785197e38ca98c71562ec2fcb78c713a2ac950950826044784787954c559620fe23cbe91d1c654c6389f0922ac994d4604558e3236474a494127a13e38c6b0ab23c9b) (k 8 15 0x12a46c4698b23e554a689a8990a2164249690ab162328bb0ab2061243b9692547d12b2f2464d890f1295540c4cc92b07aba8264588c48c72de55c414d4468cab685d94b2142bc1ed3b13e1763e8bf1290950625b446a76d8999154294448790c21b4428c710f25e2c4bb15623a5545290f28e2aa1ac398c727c4789315613a5e44c8a52aa2ac47ada4d8b092914a2fca989f9530fa4ad4718e2aa4fc8996713b27e3791b4bc1544a87912f2265d8c727c41c4e8a52aa184ab49c594978a323a1761a4638a317e428610aa2c44ea3232a164558951625b454c3d8ab1322945784a962165810621562da9785f88f2aa53d53184a082753b0aa4bc55c938870452c4e318e54c794d52d)) (br 99 (k 8 15 0x528a1224a483f93d266b993f09f26214a97a060fe5cca58953062a299a4e2a215c999191532ce4bc308cd2669389335c474499732322a25041fd7312954c8ca662662a615c545330264aa4e8389f8575330c621d270e94d41fc4996326aa38448d74bc8ca3e32a5b4a884188b1071124fa4e14921cba9651264d86904385f47c83956608448570c22ca328428690622247504d90a969510752628a8cd07507f0ae524a092f454206988415549d12f0fe54c4588708322a274990e29a83892711215c9a91903493620c8c93a4a86b92b23e26c1cc378b389768c1b84d8592141ae4386f0fe6691f13a9783887308e18c8187f23e49c2143fa5a4d44d44d93a5594a5f89393d29a4d44a82ad0723e4ad5d12924e4fc9985094b24e23c839731d2af8839263121d29a83f0d64fd2f0a510a55a5a09b2fc438e313341c3a45c4b484dabe53d2f4ac5cd1f454bb) (br 129 (k 8 29 0xae87b0550ae1ec338590a61e4bc9070d64bccb0ca4c43a8a522a2344b8a313628441c8c9132540f624c7d10720c5dc9d8ee1b45bc41c8a96228c898c62aa2babe96126a4689da322ee1bc319365784f89511a1d45089330422410c3589506b1bd2f1165f8658c114a25e1fc4d8a514618cbf09f07919a1d4d719607727c6598214a2763b88b13628c3197ea98e609512e41c51c6b05512626c458fa9a9190c09792ee55c988950ea25c9d574b485087d33428497982256254ab8770cd25a1bc4a87f1462c52f2fce312f2c22624544ec632aa9a8998971fc30a9d96526a8c812a4e95122a3a460a6a2663f84993515d2ce2c49aa6657c2244aa768ca0e0e6254458872621fc9793513526654c4a93b41cbf1792925849884a9911c60fc608a54bc38c38c6325c9f8bf0c58e92c2968a9a662850726cab) (br 149 (k 8 16 0x1f49f8a51420cd38d2d13b0e61e43d8199960fe5296919a4e9150a112726c438988850fa29418c98a6a4644693a22a55c8c93538c949761122ec428a13041ac9999f1d233e3a54725e4ec4d44ea52578518378b11829789892721e1f4508c1136264838b127c0c424ea99191272329d92f2ec3f8a113615327c4d85f0ae4bca311f1621bc5197e4e88c8af93b23225e57c5093b55c9397628c2c44e8a325e5f9c623226c9393146c950cb13614c32ce32e6254508a51462bc27413a969271369a9150a13045793e14227c2fc748608bf0bf085812749f84293f4a4528af4ec8b) (br 79 (k 8 22 0x56c9d86b2e61bca588f1462544b8bb09d2da6c49d956156b09294b4a985d8e916254c5e4718ab2a6999474544a4c114f20e1cc4d89991e13320e2544c48f2e64e96226626c4a8a997620cc108f1ae1824d9560e9574998c14a5271531c628c5289d9512a6a593d25e0fa07255c479532524ed2d0cb454b104792660a1e26652c4b8af89d29a4a5531164bc5d8419290e21ac4d85710e35c9795e0472824e88395ea888e88f2621a43c88d19331e49c998471364b4b115e60a262e62766043c89b0b395d4d5192a251d6125213a3346c87111a54499aa60ae68c5d94f29641c162838d71cc52c838330de112558a586f68ca31061ae28c65860906b9a4e16228c528771760925444686308e2bca996f25e4c49d0cd2de4c43349895154c8f44d3f) (k 7 15 0xa392f0622748a8d71260ee0a23d88714f12647c6307b11c18c18c7185b25a3048716124c979622ae49c8394d0e618c9b2ec4bc4bce30c623c4e89891d0e622647c9325e5d9462762ec498718690b26c8870ca2c44794a11e4c46b91f20e28e5cc6b84983141c97a5a1c60c4cc8b986522a164188931365550725e2665bc8a9732328f93a5442949887b08328c4e89b17d28e69c9892f14a6651f364ab))))))
(br 104
(br 138 (k 8 17 0xb320623c5f90710e5249e90f25627218c3e84e96628e53d0f20e2ac9f10724c2ac498b34bc25cbb92f14e0de1ec498a740c43843a1e0fa27c59a564d93b0ab1892664b432d412cab389d8ab2cc624a494f2ea292a39415544cc504669662a65249995651caaac20d2334a38cc9412d2a48a39534cc146224ab21d8b155196264c484cace978b393b0c62d25992f46d2704f8935844ccd29852eae489592721e654b29756c454d892fa60423c4994725e4ecb68ab4e535) (br 102 (k 8 17 0x1e4538ab11e1021e41e47511eb2844d3325e2acf50a70ca1c44794a2b61a41ac8fa8e10e18c3f8b314e1021f43488f10e4ed6113f2da5e42d4ad99514e2cd5d1493d52927c2ea474750e22740c4248a313a164595293d44cc5396a5584e8f523a38c38ca490e97a4e1664f44388f12b236a683c92f1249487109f2a618c4b9890d621c478ab12f1ea4cd290fa3a83c8732521ac25cab84f87d0f2a78711964796a2949b1530b24ec9e8ab25e2da27418a5249ca084993d25e0e44bc9c8f2b28189392948d13313f55c4fc9390e4f44f423c4f9075ac4d86d002274b49561c64749f8872569784f8af92f12626c29c83ade558bc9492ba8d9292d519) (br 90 (k 7 17 0x12923624c4f8732aa2ac46c398fa21e4788987d13e554478ab126bd82a91d2a625a51c3392f15323a0c45192d2ac8912d15525aa98f212a27ca392f06725a5595d4e40faa997b29232a4b4248f54fc4ea521962fc5391346d270552b641cb791f13f23e8e92d1835245595d35262423c1e447b029c85e52d0f61f52914a9a80c87926a4ec4ecb4b7a2ba2a8413522ce1e55915f25e1e496a3a4e519) (k 8 21 0x49c558f52d2362155290ca4d41944a93b10e27c1b55509b24e44cb68ab4a4c08920ea5643e8653022529a89a91a4c8cc96937a565190caa6a2da554491552648c8718992d225e8c9551b513e2b64cc8792725e18c8994f2763289d86923a1556113b32255c97a32114a9a6a46c7912a2324a4aa8aa8470d21244492a36a5a24e4ac3f929153604aa85d37a2324a8aa88913651c25c9d8d628e4ec4985a2cc17622c4d8a327626449a6a5540d495965206de8fa06a1c41689b604555591810ca1d4ac97b2be2b239aa60af1c640c8713e24c8f12b2765241284528e194499810fa8d8f229539))))
(br 129 (br 95 (k 6 10 0x25a1c4319391c612a5a46091d272468a685aa5a4e44589d4641154c474a6a1824e49a8952344d84a8811c61c6bb9571bd2f04e8c14643f89789b0fe4385726a27254c8a93b41c4c48a8c129cab) (br 101 (k 7 18 0x9c8e91ae2742758713952c61ccb9672e658426c6b97941d6d0a12ce4acb793f2c2af8988a11752564cd19021ca59392a61ac79232969314d45e49a93115f1d254cc49191b426ccd204608a789b09110e22c33abe43c8f1072a651c25a1f49995328e23c650451e53527451ca789b14254cb4933256274b789119a528d388f4549f06b35e38cbb8aface26c4aca796751d2f) (k 8 16 0x41ca499727a53c9589888f1ae5784795611e35c9c8af2ba12a4c44789c94e718ca8692745516626229c4992f11625e55c539530ca1ec439c610f54c458931c64789d0a70e621c3e88f1665593625e47454c9511325e475352345f4cb97f2e626cc594b2b653c958b320e0a74fc4795d166266af95615f25a9a896956274b78b54ed191490e62842943a96623c41cab13d2564cc97835c49933204368ab9695244f4a494d26222649887256b689890f256bd8988b34bc7926c4bc409852a6294ae81d4b314e5a4792344ccb797d0da2ac25a9d8319561b4b5464cd))) (br 89 (br 85 (k 8 17 0xce11c2b81893514726c468ea26a3f81cc3aa4e2364792f23e4d51507a89526a12a9687a8730ea1c433899455270ae12a4d49691518b23615c9f94927618a8e4e8b991f06d0a6122234369730fead9672624fc9a91923e14e8d8ea23a0a71223e81e8baa48a4a6a33214ea4a3647cf530452c9895b23657cb28ba86930a27d532762be51c9d8489820b24e88b08b2824c49495d54c23c4586f09a2744089393654ca388d46c8f9ea1ea46c4d84585327626c18cb3a36a491f454cd) (k 8 15 0x11517619c4095725a2644d42552d2924e8ab91f25613a46c949361fcc101389b54c2943fa9247ccd13532c2642ec46c94a924d49b35c5248f97b22a4ec9704922a1cc4e92d06728e29c9495343c8983a85910230e478b487514a94a4e0c619c879572a65dc18d271ae4d8999272ba4fc4789d1132764a49f8ea8c83f87106327a4791907a92d14a66a520d63d44885912b0e21ac7f23218c1c48f12b12b18c9e87a9150ea3f8712323c93a6589585b14e23c46423c6f27423c1fc208ea949822522526095729a0fcbb27c4d4ab8630ce29c1fc409530812344d84d94a2365244da2a6689a91f11b59c5388fa32658bb11f1ea23e4548135c93)) (br 149 (k 8 16 0x3a9350ca26a194198e20f24cc8989a93a13a1e44c93b58471a5a14238c968914e4978a98332668a9191731294cc658632262264a454ca3ab64bc284b0939252b697b26c1d44393b0a49964ecac93a938e31750da524ca8a730a4ec6592f1362d51933426c8982320e2264ccc59654a44489d3044d417ca38e226c508719192364ec2643c89d23251c71a6a2952d0939294ed391730de2a6604b993a46d1512d12e54c5197311324e16c66c3194726c8c89727c274538732524653b3342bc31853aa626c7a9730a72ce1aca389d27c27c53a7660846c969c65cc3044e86f18113a8a8634ec8997e4583389d1361fc2386320e26a4bca386f3162348d89b2bc9389f94e0b22324e93e26a5ec9391b1ad28e49c348af1390fe23493b025cc5293f266b391f2fc95) (k 8 20 0x126204478ae93925a5582797308f25e15553226274968559992728a89d9390c65a97e26424c8992f0724c42485385b2641accc87d0824741549789924e0e53929215e5e49da327187a8718f65244991e274c10813124cc5ccaf96112a8c8839612de5ec8ca261ae2ac5d94f0ae23c838ad92f2b20fc5d93b0b6398a989b0d635d7308f14b28e18c199730d66583c9765185d8458bb554668f52ba19ab0a269389791312f584a693b11e61c3f84793229655452d5b13a9498912929a5d4b084123a8c89d87d3a42b69487f08e46454c7188c93a96aba0d2464978ce95529644d2911923c51c9992f226368899229c84c83311e4bd1513113644c4ec318cb22643c8396f23c19c44c499530d25248f12a4e89395b20e262136a9a269482c93308e56c4786308f41cab30421ca687514e0e61d45a96f0b64784ca521225d4968af14620436996454d74d49f)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 156), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2) :=
(k 0 0 0x0)
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).1 (Nat.shiftLeft 1 83), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).2) :=
(k 0 0 0x0)
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).2 (Nat.shiftLeft 1 83)).1 (Nat.shiftLeft 1 100), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).2 (Nat.shiftLeft 1 83)).2) :=
(br 142
(br 85
(br 129 (k 8 22 0x2421ccb2857112264438c212c3442b88727e518a382306710e4f97b04726a30442ac24fc454a89354c42548a92127e2423055108b27e9a8c60f62c43e89d87121c9fa3213257c528890ae4cc4b8fe718ca97522a504bc96725a1623345185295f4844a8652a62d628c579530c22a460a6aa18588cd12a1953f06095122a9a9a32ce10a424608cd2c25f51913528e544bda86306548934ed0713f3161bc2385732e5049695522a31c619352fe0765349aa8e0fa255430d122a2a4b693514750d2f11526a334238c328e838639070a921c9a8950a928c31c4490728aa38c287f14a2a52f20d1f0d91162c43f8af8890fe4645490e2a22a46195f26a1fca993b41c17c428871062249a91931cbf0c10971f45d45489513f1f4a0a0e32e52c8384119a1524384b9470c74bc8383290e505532fea18bf0df93f54c6397f3162fc50d2f4c49b) (br 143 (k 8 14 0x1632d628e41ca89555ec25411cd19064cda708f1062fca19475940caa594525e2544ec52c9792728abdb0626e59cbd89729a51d63065232594a2a86a48bd90715134ec496512f1b24c8c14d4a911226a304148a91264c458c499430fc4383f87d11221c4a853106618c28a917e2244d5832fe49c20cc3286a3854825b56126224d717e13329254ad29798e0ca25e568939431432c61c5151b44ec1e8b2b4a11e11ea68bf25e50d452a452cc895128623cac8bf424d1) (br 141 (k 8 18 0x26e1ae29432a8e17e24c7f0bf2dc51cc189715a24c428b120450c2989b1261f4438328da424a88cd2545542e8872e650c9793717e29a174438af25e308b127624c9986686127a4bc838d196318c3f84284720e4183288750c5882d92a2ca49a9220e2146c93b17e59cb98aa9610a6a188326624d212a42c423c971452aa484328fe24c57850ca50ca08251427a7a4bc610af42413c2e82d8af2c43f8932a4d11430ca3346091512a10650c5681b0a610650c4a853224548bf031a862a45b8bf15c50c238bf1363f8b186b8e916e26c8917e0c62fc5b8ae2a43faca429331430c64cc4d8b72a217e20c7f4b441c4196724cc7) (br 152 (k 0 0 0x0) (br 131 (k 7 16 0x25203f3044a98e4541c61b53f18254c57cb49271672be51c668a92e69f9530a927a2fc668c713f19a7498242a9254438c30422a6a33428c4089b26a9091514a1d2454950a305b04eb393f13e688a184a8852ec4d87f31d2d04292a1122b49f88c93f1b4d109531c5492615212628c9aa962422a43184489f1d241854926b58c32bc54c454578c12a21853506312e5845793513e54cbd94b27e544554a1919424d11730a651c518932a53b) (k 8 16 0xc11762a49b8cd0669ae5fc5f87f26e59c5d98e38c182335471194bc38d4b0e32c218e2dc5f8a922d5305054750c51ca08ce52c51452cb48ad19a22c6509e5053f0638a907e38d4512f4d4c11a5492a208523c6093f0532a22fcb993f2ec28ca893f17ea393313f28a4d46895118271a76116304588bb05b8c10daa386b94b2a62b82b5531fc5d8c331c23c4d8d72e627d351c61462fc589472f2504a494517317651c9512f1364dca28c22949a9a29688a8b694115125a6b91526a4f8a515f2762ec9b95332e2aa6ecbf2e628e4d85154328e4184c93528a295512a4d9))))))
(br 91
(br 137 (k 8 18 0x2828d95133262d7317e29a334bd9151525cc6c9352429b9570932422fccd9372aa24250ca8a5a31425c5f92b24259c630d70e627c2685492638c9a9322ae2a46385495712e498e321d5311514d55c2b45485f08eb393310e4d490ad626a38c3789713518e24c9515e36428c4995212e4f8b28af25a27d4d4bc5344392f27e46c2643983f1129b8358a913e4b89b9532564fc6c98f17e12a168990952d646c6296326e35c4b88b15214c9365c05a2144992a2649a94507b15e54807c96a6a204ab93e998398812ce0fc2a5372ec1543e8c126a24c2564293e364e357c55c408551822a455c54d454ac27cb597b15510a3152d15f18a604c293d2b25ad3748529) (br 141 (k 8 16 0x2a635c2b41b1431c6438568cd12e21c168d22865249694d16c4984dcb3abe4a438daf08d12a24c0f8ca25c254498f64086b9a30e61acb38bf26e5cc278c30f624c8b07326610a4b88d25205e61cb19370e60aa2243793f27a58c9b8731ac5f8c322c644bd96f27a49ca99630fe2be286a48ca88524e0591a4a1abe969c6316998c32552b13306b35c498bf2a4204318a92a615a26427a4d8a9132318b18972ce4ac3e8ad15225426d432a6348c352418ca195309616c6187d06910a2241692a1ec458909532561ac9b1329681786b12a14d2ca18c9e8994dc9b24cc7) (br 147 (k 7 13 0x25a62c6b8d918b5acbd92b2861b262c5f8ad2560e61dc6b937132b98948c730ca1b562762fc6182f87498b0be43aa657c364a98c30d7204aaa8a1362fcc593f4a463a8e1ae4849b8bf0ee2a41848a8d90d957c54aae4a459c6ba7699831d2913e0a94a4998548a30e918a9da563b9761362763043b91529203616c3483122a9a83e9a7484950950b65245142d95122a4c8ad31ce3) (br 113 (k 7 17 0x2b44849688512d03290a1e53b2522648908492d07951c9710a568378992623b93e2920d42f8870fa4ec4ec438550fa2646b07d07d27c7b17628c055112ba8b11762fd2d12d5241762149f1124fc5fa765344382d1a4424358c10f21769793f16c2143f94913e28c772544544fca89151822643ba920bb1124a94705a0fc4f9214b4c7) (br 59 (k 7 15 0xa292d17d05e5d47492d09a30cb39332641cc872521d24849aa6e2125149f89f91926ea68988c54a52f09e92f524a09511192e6714949a733662497a7e55c4fc8c89525e59c2543786358c61b5618618622431ade1785193715226e2346508918a948732ed3b) (k 8 20 0x8496519a5d4b19572a24cc5a4048612ae28d2d07338a69ccd8632ae0e6204bb133186a38d785b27e9789751418610a25c4ca7651c2642043c9125193f0fa4584c8a32a458ccd9a318a6cc8c92f2be5cc669330fa2660b4691864aa6e152484304409120e616c9b8813152916328630cc712f16138e0fcc78532665cc96abe4dc948c398b10266cb993112950c50c179472c266d5f12904a3645883126e11c448a39290bd530e6458a293f2665cc408a98bb0d63992f27c2923488514664446850c409531124dc9890a3292a25a58c3587312d0f69998e4d89989718628c848ad03296f2761fd6307f29a0aa2048528c1543c86530c30c7322c1fc628572622663343c88b1a44ccab93f25e4ec5b2542be1fcb293158c154264989b2519332a4bf))))))
(br 97
(br 99 (k 7 12 0x990da4bc1e48388111e265350e30d627c2650716c1ac3f93325e4dc478ee0c61fc4c94d09559cc292b26a8f88c8872ce4d43b91f20e8187194924223caf83087925e1644a92150c1fcaf89949c18c908771321853529424c4ac8f90709348430909294bb) (br 129 (k 6 14 0x2325689716257c6584a9351ac6287d07f0d64ec8c94b2665fcb984b93332c55ccb8810ae21cc08634ac5fc408cb2f2555470a53865fcc086328e53421ca69572044ba3ea28a39332fe2de10c9997e14c9d97313b41d53) (br 144 (k 7 13 0x498cb0bf26a41c358770bf26e8a9462d21b44543508a568229470ee454af82b9471965288a87d28620c3988f252938578d914a49c9591528e8393e18a5d48a8a51c618a2944babe4dc3b89483f8971141144487f5541fc4789711a4dca507926e2bc5f8b111e62a364d428c5f8ad1061cc9493711e252154468a30fe3b8e349c8b0bb26e23c5f8454c529a1fd491c64b44b49ba0e1432a64bd2d0b111625c5d8a513e9d8b620e2244f93524c95) (k 8 19 0x50cab9091b21dc51d370cb35a1e4812522522244a499236578c111f0ca2bc3b91903a1c44dca308a614468812b4252204a32c4314234388c52c49706519a19a50c93a8a0f45344c87723e3f94a21232c578408a3182364578968812ec948ab92f0c115432a926154507306b1761dd4509738d1515f1290e61943e8e95243343f8e9614a527c55c2ed2f1a717e25c9789910e27d5306b0ae1fc650550fe4243591918a2ec811330fe2762eca6a5e1bc2b8c14dc7192a1963649689b91f1960aa9695a30428c8f96225c55cba88aa6e5846087925a578d28e327a528718790e34546c8c10810ee3645da4e23c54c7191541c9f1832ea21c1157326e15a27c3687f26454cab8bf1c610e8393326e4bc13e0592f23ed5a5a0fe15c8f9371c6264c10e320e4cc978c123e2d84dd2d19147c9325535))))
(br 151
(br 79 (k 8 17 0x2ce358a29692a2464c9835b1668c9493128c32c9d99714559ca589499725ca3a860aa11c378971525b44d9432be2a2424b493132ca5aa627632ca88850ee2762143bace4fca39c61062a454ca18e3524ab98e15e59c4a437b5e2d24f4ab96125a4ac2149686088532c4d96f17659d5325238d5f1752a21cc6389686b2b45792e898a18e327e554c58b498755c3382898e51c50c358970a9286639576bc55caf9af2761782b98313254c4d86712e13616c4b92b0f620c2c4e307b1062888e0bd9713122654c718ee81870ca98a359ca58198431761ccc189b13f292194204833865946c8a3196238438cb59c9da860f657c3988335d27) (br 73 (k 6 12 0x1ae28c2c25148126e548e314d152689290c10312525498e02615c2793f15e2544dca48a531d1b0a90c1196544544d15244dd350831a21a25288926a63a3e0a531c4d88315e57c718304c747d03) (br 61 (k 8 20 0x1122c4968c51962ec4eca684b8511a44d89081b26a518a50a52649515e2964242053b29226e2644390a3644dc9aa3e49c49c5304729228aaf8a394924230411ccb9472d252490b2649c66a520d64c88720c47d33087252898898af26e8d9522fa44ca895f1131522bc4c8958ae9b8514a9a124b4909554a42ec3589b1152c4810a51521365793b26e8d8e334447c294c516238652c6295e57c5e49b0e616232c812a638d030e325615c9a87f23e0ee52cb488325254c5f8358951064a44c87f17e8f93326e5488f8832ecc7) (br 55 (k 8 21 0x32c5892d0b124e5189723623e4ac47d4713b2d2484a48992d644caf8ab88327649c6591358449c898658a350c28c8d54c810a32322c257cd18a2a8658cabafa54c50d3b24e21255ca394d2923351f26644d2912b29a5a4b595f276524a19092429b85f8658d744c44cb19064cd1b2a42425543392727e4b447d094a42ec448992764ac4da6e11225c4c90212e2bc8995526e8d84c8a538cd111f0ee4ec2fca987335c4286287190a5192a15228c8f8548a30870d626a44c8f9463b89b5dc60c998b793310626d8b1454ac8faae19661c7194323ea384c93b0e62949715e8186b89725220c5f8851322ec1fc3e8d70ee25c238a9294c7) (k 8 17 0x1622ec2b4a31ae2fc4b8358e30ca2c4468a58b112e20ca315e14a28c5789b1dc26c658ad10a264224589350fe25ca587723e519028184190922a52c4d91f0d625c2243886506532c2d86b136454b109b2fc20c4d9762521f4568972325787194a6889a87f1822149092b212112418d113214a4d8a4860aca2241a4b123e294bb0a535c9506b2321fc428bf23e1a244c3c92e2244c87713615a47ca511325a214a18e307d136529766386b82489f91b254408c5113102e593b1ac5d8a30af1463645d85d885254628afa360d89e85510a1dccd84b1ae4ec5f8638770fa50c6b93628652cbb0c52ca294429462e88308512e2fc5788f89217e0fe15c3590a3148106b15e20d1b11ca9)))))
(br 79
(br 137 (k 8 17 0xcd10a5949a88d05510a2964849f93d28654857962204398548cd10a266c79652e619a2a44290210e35c418e6b383992e34a5649690355d4513d1062044ccab93d10e214ad08925a26c9e8ad4842b4368a91ae9a8a188d27a1264b5352aeb096f23c4c44588520641c9f8cd0791a24ac9a96229621c9597671842945256948968ad11e0e622c22d9715cb782b4608e21824689b2242a441c528ad0ae534638a225c6bcaf89718c9492612e10e4b44d8cd2c4469c62da4c42393528608d0f2544608a918e1553f5340c132cb990eaf9292ed53) (br 129 (k 8 17 0x3593f17315a1acaba8662c525532764ac32c95a8e116334518a515a1dc99841a8a4ec958e626a21c4cc9d8cb25608a21d3f51450c6590a28e54c4393b2c21c40fa32c958655144846d19a1e45506a28a8a8952c41fc1a8268790ce1dc9d9071ac9895a4084189b28e54c5281a88350c4841aa0e12a1f43d83da8e12c52a5663861c908652da5046697351c9f95f10707e10c2588752c5fc5fd4b3226b42597303526a234848a3242a393b27e1af27e9993527629a51af229641c9fb16358d7a6214907d294790cb0fa5144a89b4845144d931232669621dce3) (br 147 (k 7 20 0x21c518a511219a1fc3393314658821caf89b5ccbb14732a5acbf89920e35c6593b0871761bd732960de11ca383b10727651c87132518658b117699895abe1524190220e0cc4d8d706f1aec386babe4ec7301b4439b22c42bb062ec15c658d72cea58658bb1461ae1625b4b5a8619668ca9976c3a762ea55cb08b10ae2ec26d3357c4191e13f12d5847496208a214c114327641cbb4a450c99899947116294891072ecc7) (br 149 (br 157 (k 6 10 0xe92860d63045881395f23232a5220e4b49495328a32c22c2c46f10e2ecb985892e5190220e57c4b8a32521763b9531cc67cb796916f2d22c4972a22d2484a295130e2c54727e1dce3) (k 8 21 0xe90ae11c9998b14910a15a2641b93510e1ec588d15148116d286948a494327a1ecbf93331c5343594b2622824b4c383350c1c49a96231ce314b25a196259330f61cc41811d4911a25a9a8a488525a2244383710615ccb8fe25a21c3986d2122142b92a28e1e43986b2ce4fc1ccc384e0ae2149560c32c428962922146590903e52cbb12d12a4d4659627185d97f0e64f4428830961ec60ca197f26226c528bb2ae9983d93d2922921fc9e9514d48c9c6638588af23230466a52af87705d15231c4c8852522e6ab84581f57c9989495f18c398d907b1b218c4243f95129655ca3936838a18839471a24cc8125257ccb0a91824d4b683ea0e4a4748ee03e22ca580fb0e2625fccb8471164b8c713118e5d83c8a519a588b394b162a387738d53)) (k 8 18 0x28c499570e6554b98810af8e6454b285512e204b99572924d5430b126a3041bcb993f1ae204659269d84d89951c242ca88d27a54c5789a9494ec55c66951212a3ac224225a4ec528d122a22a909351a44d44689b10623c49885254234a993d2423f84693d10a52c6c90912d12a9f8a488c9792da554c38474fc52d3527a9d9212ec4644a84b54330e4fca689b484b488c921334b138c15f14a6054730a9086b8a52763048ca7e9487187192d52c334428bb27aa189093f2962a4ab89354cc7)))))
(br 73 (k 8 21 0xb112e2b44dc6b8c522c29a588a51462b46b92a55c06c4c93512e26caf8bb2420de57cb395712e65820499594439292a42a4328810fa2ecd10a51292ee4dcb3952304c70c118e2a4544b2a9618e9e94125215257c9a95527a2b463a7e4dd071872aa57c57d41296534b39452ae15a26d3125a1ae26cafa7e81854a6610e25c568c746c4b49f8ad0ad182254e30aa9a2949370c51623446093d16727e2c4a093d2a4748548572bc4aa3625a4d4a58a6a6e1a294a3e2c226c2a4358a3106408e32f68189f937236236b284d94a38cc888931d470a51ae12a1b4295090bb15e2c5153442c49493d2a4102a4897115344694b4895322a695126a26a1a25145494b5ec848894dc1969f9071a23a4669094a51f24215a344838a90a92f622c909732bc4aa3620e1bc3b8a918a2bc70c5188120e54cd740d3b) (br 157 (br 61 (k 8 18 0x2821a32c60772eda728ca98731211a271a6e26e4a44a44097626e6c56f0a614a28c4b8cb1cd570af1290aa25cbf095102848e3196a3828ca911e08128c39a6e4a4a98a898d2d25ecb188f19625ca994921271a0e25235c12a194398a511e25659d5754c5197651c28c42899162484609c693838ca9aa29989b8d116b4d4948b3a562e6534409272a24d422c579091ab21240a6e4a4a31354cd1f13328e2665cc4595e38c6ba362be1ae409530e638d03) (k 8 17 0x528a31522529f97328614a2a4b9963196af85d97315e1cc430949760ca578d62322a4a892960c50c0d86b17ea389a8a51822fc4a95f262718528a90b11762a4bf03792d23c2c4569c65189081f0ce304cb1160ad18a518a917ea3a4e15e1a45d91914a2a625c6b8ad2544a49f95312721250ca98ba54a0e0a512a2c44b92b38c838d715210ca38849510e661ca589a92107e588771ae2a4a315e8184b8af15258c3993f17e54c218e346c5fc2b4449465449a8a8a8611912ac28939513449a8ca34a5449393528617e2eca1ade478c194314327e4248396928e958d14a51f)) (k 8 15 0x5696b2a658c57c30857aca1a4d112a242254a088fa6a57d0312117e22c22c9712a32c568838cb1122424b4a28cb22a47cb128c28c8f92b10625c5f8c511f5dca1952408629451432be49c6b8bf48428c8110915e32cd11932422bcb19530298a32141f9430b62e952948a28c110226c838d124e2945884d4a1a5626c50d0724e20648440d352da49c514cb2c4a312a11a2144c92112a49c5297e718659430fe54c1445f96229432c2995e2542048485689529457cb115e908a892725620c5796315350ca946c23647c6324e2a638c8193626417e3f8939360d850d2d20647c5d08324e2543f91215a47c4d8d729458c5f95324e23ed39430690f647c3186b0c2b28832a4c7))))))))
(br 104
(br 76 (k 7 17 0x6d0b21f44d9852a44f8258a32bc4685f8191560ee548ca30a0d451c408652753503307243c4d8190ca144a50cb25e44c9f9192362ac8f83595e24e4d4c29a108a194e48921281c48b0fa4fc1dcaf1490ca554a79912268d847cb58438fa194a919d1249d104ac85f852446a8a1f49d14d0af1f4469952da428752b2ae8368368851252d) (br 66 (k 8 18 0xe316327e29471a5e0ba26c4796521c54c3888b24c52c8781108a4f49789313a44c24d3b12727eb294927c15c274a393e24c1fc4e9131461ac498c6658438a389227c524b291b38c2f98e1120d621c9d2420aa514a913611e20e524a325a2244cc5188f14921c9d4ec33e2a92d09d20490846aba4f8a992f226499762f657c458439332da9d9470a099528a5dcb290e1124fa8612623c3189f26c274ae92d464af073232106294af8af1365548f9190a510654c898de9788c94b25647c5e447aa623e8987321cbf) (k 8 17 0x6f49d89d2364bcac85d91b424968b687d0af06123458a42162969594d4b289a92d12126a4b47d0aa2343294a1522fa4ccafa8a104ac8bc88f23e50c5749091f4d44087d29223e15247d09102b28ca17e18c4689d0cb2265948f90908320e31c3ba425488480751f1261dca90770bf2748d0d4a50492ba2c47553427c968bb0a32422ed0912d294b287509f25e2343286b28e2041884907a1d54d17447c9f9991c652c8989f21e13e4648994b23e3e8be8da31a6149a83e9a729e32c93962d888f88faaa584b690f31a4f42bcaa94b2da27c4593f3721347d0ba1956904d32a5f43686527aae8a286511a20420cb495f286664bc95911b2fa54d553625287527a84850c9f9530aa849354b471)))
(br 99
(br 143 (k 6 11 0x4983f03f11221d6314150c58c5f8890d64ac24d4151c51c4392b1762845245d8a52429384c8c113a53d35232618a29632121451862ec52a56a19192f697913) (br 137 (k 7 16 0x24e41d9b18252c4b84dcaa94f1575b4839524d4968bb24c5f8e18449831d250c4b5411362ca238a161cc796b1872822a4b292b55c938a09654dcb71430da10260d2710928a1b5650bf12e4f4b096926eab855c3a8a54248d9194ad2f) (br 131 (k 6 12 0x15524e4d44982949a9572a466aa62fc106668890fa59427427c7d2821d48489094a5089987494150c55425cb4a86afa5a4d44b4b294124cab0cd242242528b28a513d2d249c389654b54312118227535126464c3) (k 8 20 0xa992f29a5744cc7192f2b650caeaaa19a2954107d0bf514548cd0bf10638d2f0cd0fa5baca1c60e4c194135e35c9582e8751ae56d6902d2929e82a8752aa0ea20c6b956748938a910e1546199a294a10e911e1423349786083e38c9b14f1ae30654cb0a9218638d5d49c334608668e91826b88f0a130ca4a862b64f4978e32dd2d0c0897ab627a604b29064d8b094d1522a638d2f0ab10a1d44786b10674abe0661542d8e30d65b92615251451c9e95d214529611432da57c52a5624c4fc979bd29e8d88d92b30a30c9987514a2a649ca593d32a534514a55258108f0a52b64bcb48bf26c618a7a862b650c7196e96a424d4ab88d92d30a1546686185fa364ad4526a8c89e9210c31dc514528930a5604c78bf2428d9372aa4b509))))
(br 79
(br 154 (k 7 15 0xa31625547485b0a51062c40d4e94b46ac2d8931710fe5149d0f228a4aca99822a651460a5a8783052d2664f43022a4bd95d41c71a1e0b129aa18a34ad1906d13a2a6154a584929a3a44c8351932962be54c7b2745c44e94a13a60a5a15e2dc54cd713149d4544c3a4604558cb5f49f8ad95513f32c9689225a534e313d17720ea989696e8993b19d1d22ec44c61afa6049da4e16d6749e93b43d21) (br 170 (k 6 12 0x16b2be4b42d24d8b8969664b68e90ab2fa57a8618f2d6a1a6633e25c4693314f20ea98a796e8984285888910a284c115f27a50ca39169392f09796d2ba51d970c325a57ca395d2662a693a0e4ed49) (k 8 17 0x16e43c608228ab0fe4bc5da12292bc819087913424a491e2ba748ab85d87d4ec4ec5b95750c4bc6193b28652c9f96d4844eca1a322be19c50cc32ba60430ccb1434ec9f820cae8cb2869f8c3465270a31c6147302a798319630ca692f1c69083047729e2de30c5b89b65c8ca56878a789b11a4f452c9690f54cb5927157197296a99194ad1351438cac8a327a57457d570718975144515719432c2ba28ca919a3048506088b29ab6a8a878b49610cd5342bca9a8a8985794b1828c8504619532768494341c3043387912b25e8c9075249687194307d1365b8ae8668811622eca1a4e83a7eb28a28878d715e4cc8992f10f27610a655272269e88491315ea28a390f22626d2d11e9085091328e41c2bc5084b8a919a65450a7a51521090ac22742ec618af515094ac38c5196d2a64bc939334fca5)))
(br 84 (br 154 (k 7 14 0x9324e2741ac5b89da562749e9074648f85ba261c653cbc86594f2764aca309d1965f94b27a21e24c51a0e1568c8b194d24e2ac9fa3eae8a99492564ec4ec95a324cca191f0b70d65bc9391f28689a8a18a4fc2ac9993b2bc3142687d092658d69770f654c43824881266558b753419667423b2a24c3696d055336104bb815072b894530521) (br 149 (k 8 16 0x2ca2629e8a515721e4648fa8a2a650c7195d13d17eab82ea0e10a57c29aa2b2229a38caf94327a5045d51c8717d10654c429192d231420cbe8af15c52862963286226578629650f2294a325c614a295351c9b8518a98e30ae44c594a58a52be315092d2ab8b690918a11c519531c6a39371ec27423451b361f458ca98aa25c528a999731465cb2a862bc28c69d6315e54cb28b2ad233469d215349e90e978899412a64849783326628c18ca48a393b2a657d312fc3e81dc42a8a5742148d98b2fc9098519454c898b110a2bc5094111b24242585154b7) (br 159 (k 6 13 0x9e9412be286294d718a574b289314321c5945f8e32dc50ca98631964ec7189e95d1968c92149c2b6464b19653962da49d6b2369d83289351ca1a3e2a624c2a8a527630e2fc908b131507) (k 8 16 0x5546285f92710e2145196560c5954b27a28e2149e8c1604528068b71265842e83c80d0ba594a510729a304aeaaa668af95324e55c3053d0871262752f0551c632c6b871a5e4f51b11b0b62c44987719655c9994f1272ba5954b27a8c8668bf25e8fa8a29a2c2978b699511f5745507b2a629656c450b728e49c8d90a0da1f45dca98a9a2650d9d10a47c2854913b27a47c20ae2608a78978afb22658e287b2da52cc390f142c091f5354502144389317ea396d25e8f8a291b11b2dc4982b91f142305bd5242bc3791b14510a4990932d5517b22646c838a10578cb1ec174c188121d4715508a6f48d9452129789b88d88a5142ea766286286ba8e47c478870ba23e1dc4387b2125b457a5e0fa174a495618a4bc3e88f15629a5543558443c9d88f0de15632c5780222c8529521)))) (br 144 (k 8 17 0x17e2bca18959431c628ccb0ba0472c4398bf15323647c7b4ec534968e90e6234848b118223644caf24c1943e89328e46c3b82b849097136448c111aa982b85b0ba0d42c8890fa3346089317e5896e2862c49d8a18e318c3f8a68c124e1ed1f14717e35d1b16e5588312b2be0cb28c5f87f0a547c578b75ac314468bf1122ac438a146c61ca794714714a8793b16e4dc4ec558cb49c95ac223e50ca990f21211a47d871420509d2c390e1c676c3143a9454ac9aa8e2dd4d0ab24e2845b9826181ec2a88d1622280546519a4ec368a13a42dc6692d162a6826cab0b726657c2ab0a16e0aac291a4289687d28a12e5c49d8968f25b8a287925a5d8959332262ec368b105a5098a27e1e42a8b719626c1241a94d28a588ab4d481) (k 7 14 0x314a28578bf4248f93511f14246c3141f8cb2ae5645bc1f932a285f96516d322a294327a848790cb15e284c10a128e4dcab9532be669862ae57c9e94315f07761c9b860a6a8786287716d51cbd95d26a8f9194ec28c424a98732fc3e8a38a4919212a088d26c8984ec298730fa8491918644c43c899363b84f489a12578848772360d64654316cb7)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).2 (Nat.shiftLeft 1 83)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 156)).2 (Nat.shiftLeft 1 83)).2 (Nat.shiftLeft 1 100)) :=
(br 129
(br 131 (k 6 16 0x504a48cd2be5ecab9512122ce25caf91e2cea282b95654c3149a8299352424b481096ae611cab51c62c389350fa2d46284589733a29a629351674ec39a8a958c71152ea544b994525626a2a25596d51d1f) (br 143 (k 7 16 0x156434c122a25a2444b85696f514518b395618b13263ad61452b45a4a5156a38959692ce21c969551565ac8682c8ad1823d5471c451cbf9552825cc998a39564344791aa88a29332e65ac3645450d25a2a23654551c5ac4c86c852ae65054555c2d4568ab0555d412d5918263a6a0ae2aa1bca5818c651024ba5e51ca689696b31e478a69332d64d50d31458c9994b0d955c3345685b08e25cc717310e58cb39565ad19) (br 163 (k 7 12 0x12a1f45a8c51355149885789910e0fa26a1a31c2ce9d97329a264848af93b2d6a284c8d907f11ab99512125582952b0a64846c8cd4342b42943a9222ac9a89931cb308b13e1b49e9791671122d46289913314a5ad452a64084c9210992fecb8a509713299949434cb) (k 8 17 0x3163145056708713e5045a93512e2cd0d07f14a15c164399192446089912e13e2d49a8d66382588115a5145290d1260c11325995606e27c0dc3f8570992fc65ae6484958b095928a2d4584ac8bf0f6b989314a4ac65ace4b94d0a516a3044c8244b312e2652b11263a662662aca289714a24cc396f0ae21c95a762ce175204a89675845445b46297e57d5301f8bf31e21d672a69d93518e1350d627cbf8ad31c5293b31e5152b55c5446697512a0ec628b50992cc3144b9964d459cab8970fe9583143583f84655c58c4b93313357c57cc532c26440966b38a895732e2964ba56a286292d026544b188715f12e27c27d3305e6585354c2644681d97e21cab0ab12e2de59cafa564d44c86331d2f))))
(br 131
(br 99 (k 6 11 0x15a46c8a84ca5a47c16a294750af92d2a69b91f18d3509a8795ac268c11320c659cb593725226477155282156a192b47d271262ce4d4af8b3ac65ed19) (br 144 (k 8 17 0xa28af1b21b25a4a2a5a23cbc9551531b29e8a9967156554568ba96f2362055f1472be54d3707188106a1844f8bb65451cb38f528d2d0179470d64598f0a527caf08311e28c178bb28e304d907518227c528ad0a51020c2568b60ea2b4518a52b24a4409ea2b22c4224188ad22c4f95e3647150c4f4b69510f5095204949450e64f474a560610da294f51452be4f4719b2a18319531b2116af8930ee6753723429a46c4987928651ca514722a3344a4cb1265889108f1264b45892a26e4b46589489326e4b4a19624098a1c654ca38bda6e1552f65bcc79452bea19533a43d4a995f26e24c65ab29a8569951c659c4f4cb26a4dca195f0c194a314609b22ad27) (br 154 (k 8 18 0x2bcb297515a2e657c5aa920631dc5789326447d590710c2234578a48e92a658899061102315151432be54c8f947352544408bf3325d45896aa28584af9891c65248f9471613a46114526e3a4a194626e544719492e647c774b4204969511671d2a98752d614a28c9b932564294558bb1221324b4b596a2d95f49c4dc5788111515a5c5511374b44ec9694718a295451822ce524a29592ae5bc5644caa625a54d371372ce544c195e3d4954ac0b624cba8a52048a89392d2ac24d531752b23a408cc1132295450a538c9f) (k 7 14 0x5e25c5f852865b2e2b45724e1732864a4a8a3e15d3b0b10d65bc56abe1592fa4543345faa21b545292a38469712ea5147a9822c65ccc78870de5844b8938572ae58c9ea6e29a46ca4b0629263cac8a512e5ccb38378872e629527366a98a195f28e1e44c9490b554c9b9ea13250c2945f8832861bd1b26e5792a11a2945d84d19612a09a219470e6a98c103589551d451454a49f))))
(br 143
(br 134 (k 7 14 0xb194b15629ab393318e16a364949491824d4b4967266938a2951132534948a09692a25d461d4d1693069395526e4a54b10918a5456318332a424b192929aa1a8e28e4a45946ca6e19a20c3292950c51c598c12aa2fc3b862a6e4a4a0a9612a3342a8e92c63053314128618a949514256b) (br 149 (k 7 15 0x20c3b86f17e61c9aac628649cbf8a526a9d84c8e1afe5354708955c2d42e92d1d21bc4484587f1911325ab2e2964ecbb14a3041329a919176294af2542644a8b892e4ec4bc4b85727613259d272ae3996616a2c4668c110918255c8b4a4182a59672d22a258c669872ce5f51926a2861542394b1663344b8948992d42641ac5983f50cb3a4e16a2cc4b8994d449c5994ac18a592712e2645a8a551cc7) (k 8 16 0x5acd59692765344dccb8a28ba5347712d30a594305292fa51519145276a88b189730655c5697f50c464bf9372ae59d270991d2524aa8c786323258c999272ce29228655d2d4bc54547276a28968b50c116aca95939659c55c3a9592aa0ea08c8aad650d2f0e922a515470bf2ce9da6e0c6162234af1ea558cb8631324ecc796708f07311e55cb98ee15c93947276a283b9592ce2c650d2f28e49c9da6e14712e4c9191b24bcab2cd3514b28e58c989971370c20c24ddbb2b21fc4dd9750cc28334849512ae97a3225a3045e4b6a8651d270c128a266cb9631ea29a524a285598328a9994b46452d2759c2ac7a8938b32664bc4c9432ca58cad0b1875266264ad2863324bc9b943464b515928a2d4a54d4c7)))
(br 141
(br 99 (k 7 10 0xfe1664c8449562dc4b8339292941d44189911212e2b425489182718b61661c69397f2c61324bd370e325e12a49d374b47705922a4842b45a8f24a41061dc479692b4890630f21d4c13d41e43a9092523a4b68a50af93225cc580f85b26e334b32dc93) (br 134 (k 7 14 0x3a44c95e5949894912605d364579491265ad670b51b222c4a96529248455b0e1663349083f97e5b8a296d28616650cd9126166294cb0e92ca304a28cb1325346ca562123a466a82525470ab0d918a2dcaf12619a3a4772869b82fc2fc368ab1664c8e93642cc3a4a532d27) (br 144 (k 8 18 0x6547a8d921262cbe9612f252429459aaa2ac5a4bd9872de58469c9597e6284f5670f618236457a565b85293b1624a42545b96119620ccbb0e2ce254968810de2ccab50c2945682b8ad15615660c5782f59c4b90623c1bcb797e10622451d670fe1965f87a9532f6478658931ea588438931ea5144695a1ab50c9d8532ac8114308917e15c4795e24c950cb2862441a96911a2ac4ac2bc488cb654b489311acb8d397e0762bc5586309132a18ab48ceb395319719a4b4578f52fa24c972cc364b092b15a2fc449432dd5f0ee292126568af1b20f225c6c9ea11a2944982d1dc4ecde8d90953464c5a712d15a3d46cb22316164749125f8c18949ea166578d94ac2944b84b8a528e5999615a2bc4996d12213b6bd5138d2f039256584a292d1b2524304d1a761b208d2245997e23d5f19528a5242fd3b3142acb396127623cb895f50d37) (k 8 16 0x1371ea3647186c8c10de4547a89728eb28cb09517e1dc9e8975442b4454b11b212a1bc9b9823561dc5f85fb8225c992dc1fc4998b07f13b2fd372be51c2998a15e5f45b8f531e57c968b10e31b2668a384107f2b4e950c4bcc997f31e65c3f86c8969c6af9430e3286a3a4e03b1262dc9d92d2a24b8ab1332a22ac9e92d51c364568f5126af86ca4e15625cb783783b0aaa3a8612905b12e55a8e1dd7f54c15caf8971c61dc50c939370ee9e87d1370fe748425432623a43b96f1ea56817e28899346658f52de5885f8c528602221c60abe4dcaf09715a5bc3b96e25254c3a44094157c9385791a2121e4748a492d2c4970e90ea2eaa68658b112e5f4578c4a9ac692225e3045885b8c11ead383093711a304a283988312e97927634992cc4bc3a4a18c5162265470472ca09c25ca559c9b84b96e1435245a4a491226e20c993d4938c497b1ea3a4b496715e18a9b92d12d2ca514b496749c772552b))))
(br 73
(k 0 0 0x0)
(br 147
(br 108 (k 7 16 0xa294a07519a489210790fa3a49694a145156a88d59474b41dc9b92b29615cd284b0e30e43688f16e6093259833452a422649a92b12b13250c3988f54c4d4ab27c1fc3b92b0da27c668bb122132558558298ea13e57c4911a2442e8c516b10e24428c398864caa21562dc598b50b726a0d4993050d) (br 101 (k 7 17 0x132132528a313e4d418a3a4550da26a484628a522c51d2d54c2fc5986318a2c44c8a314a4b54516a0b620ca28990b32769088714622c730a528a1461fc9a8ad1324f8b50e632859899a865fc8f12111e1dc5a8a538c484a98e34a427c518b515f14aa48e92522642cc4f88d2d23a4948553050d) (br 150 (k 8 16 0x13710228a4dca314a10611c3e889182294a993e38c27c948ab1471024c8a52cc69c38c89256154204791453042cc9908f2864a4a531c3a44f88f1792921d4dc93711e154790e209f166b99372646289b8e311e588a54d45cc1fc9497f0d65f8b394b2a631c524378c7604528408638d6294abb561fd2b07d18a5ac59a6e14a4d45b93b0b51823a49f18e4dc479292ec1cc608890792764d49494a2cce31dc38c5a8ab0e627ca387f1291162ac51c3188b2654916b28e27c264b30bb4dc2cc5a8a52527198e2e62ac2acbf26e14a22ce34d45b) (k 8 18 0x15659c5894538c9b8719211d24dd3505a8792c25145acaba6a63c165212a6a896627c3043692f17e4dc2fc949371c69085f93707938d350b48c15ccb384717e4dc5457f1516252b09914a0de6bcb98b317e38cb394b60c2e6464a5aa25153b2522961b4c10a592b2e659d3b26e16760cc79d2c48408a52a259c132608a29ab1c695a761fd7f1192aa2244a85a97e61c334339451822cca888359cbda5ea4822c60ae64bc3a93b252292254ba8948954cc358bb2769b84c88f12a5f827d331764ed2b55c77))))
(br 99 (k 6 11 0x288811322ec5989714a26a2444c96912e52c65c37a6e16e1d44392912e26433461ca55252f3063b85a89714a4a41444a4b50ea0c22d4a52241443f88915a1d43c89f304f5) (br 134 (k 7 14 0x12e30e294b516129a628b39822663a45a9212dc2244c8ac9bd2d2224b996a3142645a8a31d25292951c242af8b70d62ecb29814dc27c5649a87f25c27c609212125b85189909929a2285185a88ad68608cd24238d9751c514a68608910ea3345a8c52cc35a6e2ecd90a50a525c27c8708d13210e314af16a1462cc4f8c126a13e0dd33242d68298e929494a8e65877) (br 74 (k 8 15 0x1872e615c398972961022fcb993316e17e2b8bb5443a465c992665643aa6a0d6514514449769d8a88c4afa2ec8c8a59092ce5155729226a4c4b394928a4646513b132366146629595a48c8e69787497f2ea4bca685296f2a62d4ac92f16f17e4f4ac97525e9a89da323985d85d8cd4ec8d1829b88c94d25e6249a95125a27c5294938c154969670a50f24b94d10e1621b4608b551c52d2f07d1dc10e4b4a3a8659c599570e60fa59ca58c3a5e2647754c2d46092d0b11822d471abe26652d1926a9b9ea16a2643b88d17e2942cc748b115716a4eca68e91122c8f505a8ee14c2f8bf1953710616e4dc4583a88b13552c418d60c61bc188a513e2d47d1470550ae21c4555f35e379670b525c1acc392f52d4306f2ce25cb338caf) (br 89 (br 113 (k 7 12 0xb51323d4588af0731161fd670fa14c2943e9190fe3d4968b11825b89092d15e34e66d7f29a244454bdabe0fe65c52d3554d371192be26e58d6713e1822b45289f2dd2f1451162944f92f1820994d4469432bc4bc5a8c13d42d45289f4b547) (k 8 16 0x5248496909f28e25d5f2ae116244b09492521222645a87f25c51c2c92912e07c6732c5245b8992527a82994d2761bc4f88b14a1165b8459322862d43f88b099295453641064656716e0c2294cb85512225c4a4cb8b74cd571dc4bccb87f12e4cc22cbd89716a6c92d4dc564b789983f1324ecb086b2de5b8f50ce4a416e62caf9a732eb799f4bc4eca999718512d2d265d7126a3044f45fabe99aae12e2de4c8998ee0fe9693b4dc7309112e5344c84f89713252c5f902212948849694ec8c85a8ad1222640f44b94d2ea1fc5b8532c24092957c32cc189909926a1322ca8a4ecb08f51094a54708b21228a1f4488532945d49909915f1352d0b726a4ecbd8ee2f64cca387499f4ecaf4dc57)) (br 79 (k 8 14 0xe913215a65c23836a8a5841543894a4083a8e90fe4c43ea5225e52c658970b725a3e8990910f25a88719a2b22945b80390927632c8114712f57c12d4b50c32c52c994c4ad38c2646086f0e30472bc59c368b51327a95a0a23d4318910f2264b09291f46b0b528a3043f8408b51122649707a8af1ac334e321c2d42d4870f538ea39af12914a4f55715c8306f10625c5ecd78974ecb095913d2c24d461cc29c565cb6aa62a65b49aace15959c59ceb9535b45bca98a30de5ecb75a48c8948e31d2a58388b730e4d4948b394b1d265c368975146087306b2521c48c8b73662965da5e16a30454c0f83b0e615d872f625d3b55c77) (k 8 17 0x184b69511061e44b43c8e92fc25c3b8832be1c4cb0890772a24699a0612949b95f1062dc32c8d2b44b43f88d1962dcb113b17e20c658610f20c2084a68830fa1c4748b71624b887314314659372442c49099714a2425f96115126a314a685f8529964b4815146082944096d2349885290950c9a9c6182424a19491ea9488484ba5a2dc9d86b09716ea996f15e18b12e50d0926a454e3252af89a9890ea1bc514d91212ea4555f0fe4b47a82c8b1182234409291eaa384085911228c2646ca5a0fc579290e65f85b894ac654c7714d65c54c9694726a58c909450fa71a6e2762fcaf8b497319617c4b9372be4649d8ae336454b795f31e5146b25a2c20fa315452523054755c8b))))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 118 (br 151 closedC1_1 (br 157 closedC1_2 closedC1_3)) (br 136 closedC1_4 (br 156 closedC1_5 (br 83 closedC1_6 (br 100 closedC1_7 closedC1_8)))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128))
set_option maxHeartbeats 0 in
theorem closedC2 : ClosedState 238 rootC2 :=
(br 138
(br 104
(br 147 (k 8 17 0x21e4ac51cb311e27caa83c8baa2e4bd3116b28e4bcb0aa2256514449611512d6584988e62ac9b9232f462c599831690ab2caa98a98b361cd591b246a38668a30bf23631c59aea9892f1612a632cd592b2f299a2218e1fc4cc47c99292aa82f4cb1492c26d4639450b25f861d490b2c588908e17ebf84192353c8fa8ea083587f26656c53c2fc918cd0b320d4909b4854709188f1065ec998a353c4d8a3ab64f91326e9485e93717e60c9093313e45c9589596647d1d) (br 145 (k 0 0 0x0) (br 77 (k 7 15 0x25e2642244c90f22e44c97aca4842fc48489883137684930932aa2c44f8b89174c444d375f427c638a716a2bc338830b117e22c9595346cb1a8e28d290af17e2ac21c9791317e1c44496a0921e43892a28c2fc659328e89092f2c62bc4185a8af166495532fa31c4ac9c93d2624741cc670a715e41a362621cc5a8a492527447a1e2f256c848989670b3156b6925525174442d4578911062d69c91d15b0b358c13eb18835ec8ea2e51d41) (k 8 16 0x8395328e25241c9b9472361d48794e24c51c6689313a558a312914114614e5590220c18c4fa8e5e89b9a32ce504a992123a4441cc998b9ace54d1b2265f8c71372765544791f07519a44c4e8b5122a091d0ab23e32c4f97a12a1d42e8a097a24d6904717e28c2c624d2f16a2fc5192155458c8d91e54d291691e428e8e8932522d53921213e2ac8791f0a1156978a98ab2e224c28d2f0b2588ad897a3618e9585898b19631c5fa269488f94724a63c4dcaa92f4a49ca8212a29c9588928e2444f8c715624d1d1fd51))))
(br 132 (k 7 17 0x112124ac825a8e23615ca38a726ea994917f2f25cc8393d26225ea9883a92af85789f23629caf87d2349185d96714e4f427c4c8810ae2b427d5d44c5f96e15626e32c5b97a284888ba87f17a46cb595927651c509112ce8f92913909113e2841425b89f2f4a9a8255427c4789b1265c44089d2aa94a26638638bf25a464658888a117a8f9492cc2549793d13d4dc4791f1660ea2eca091130cb38cb0832f517) (br 140 (k 7 16 0xa894119a2264cc9393e30c524b594519a30c97a1e0f25da424a44dc5fd452364a45144a4b32466589195928a1c42e8a293e46c979293352b1232622625149f2922542044c4408d61dc9488330c254538ad32c204c093325a4c4a289889132c9c8b792924ea49672ba5994117e4c8c7) (br 144 (br 80 (k 7 14 0x2b22043c867147102224249292341c42a88d1614a455aa222e5045157914726e2ccab10226e2ec599470ba4bd2949c2249293906d0f625c518bb112ba8ab2dc2dc2145b8a08aaba9270912ea154ac8af93b2a644d295442ac498411664598e23c0d24f8a389b22c4493318e4e4cd15e2524bc449612722bc1b49caea0b22249c92957c5aca99452d25e4308979614a49daa21510c75d52b26e2bcb72821e4c3) (k 8 19 0x14517e2f4668658b717e2ed2907324e26c3289f11e4dc1fcc307d24e4f4bd14524e5449d92917d2b25444a93d2f41fcc316e2a8224a497a5b4911270fa41c9881f44d902524c389f262a390f33447c838c324626224e5e83c9862dd2b0a29962dca98a297a878cd1762484f8bd15e2dc5f84f88789f2f45f8f23347162432c458bf1762bc669a11a10be8bb175071fc12a196448bf41c5793615e5bb3a22e5242a8af2a21e44c49988b15eac866ae220e45c9b85da464bc899334a5610bd29221e4dc3e8650e625457c4689530c5b9121366a4aa8bb2924c41a961042488bf0710891cc408408bd2a21c4ed2c211a4bc5e85e93e51c5f92b176ac8f2ba8aa92716645c5d88791e292664979334a448c52459aaa136254bb2fc4a4a988f156252b68a78bf2dc5d98610241ca896723e2a626c408974ac41c3395111e4f90f0ab0e22345f9ab27226c538caaa228c9133511)) (br 88 (k 8 16 0x6691726e30c478bb081092264319362fc598c793328a3b4524a997f5045fcb59752665854715d4bd270ab12a24e4ad491534bcae895a76a88a98bf0aa2d45d8cd13e5b8a88bb2b257c5548989f1765989395908111663c4c9662dd4908d0b2224658a71362ec164658a111a2ec598ba0d419c449851425242c98916613a32c9f26427ca89311c4524a984091a5645782e89f1421c4acaa25ea5628a2ccb08811762b22ec49abe27c32c498bb26c93a2e948a393d26248c4c49513e29261440840899a522749193e668658890fa2dc46cb49491322dc9530c4a49784a91a29e554554319292fe2ed492fc12ca982591a25e4f498a1e6191f2cc4c4a09912524bc1d4a989513e4d88d0470d65bc4784690f32c5599a47c2ecc345d11) (k 7 15 0x5196725e2664bcc70510b221c3c97e2a249c658792922ec5f96a4e447c3491713e28c5a8a733411a2744487f1062d52b1390e22d43fa3e2b21262d44f8b71ac124d68592a22ea7a0a22cc49c690ea4a8871391362d45399a10e2ac8b93d2a210228c288952dcae9865084596324628e358b519630c28ca48b7147106244bf97e2d48f8a11365985988d19a2ac578c345c99))))))
(br 132
(br 143
(br 140 (k 7 15 0x6a8b92722eca186a8c1276534489312a25481593b16610e368a89412442fc438609269c8469762769f8ab1431662ac208511522e43b4c697f2ca58cac9023055d31c4ecad88918e3b46a8a91723045983c93125e2e44bca693118256ac6182504b39222ed171591761b43a8ed22e244305412364bd21) (br 161 (k 8 17 0x3892508e23c4489513a0ea3986b08928c878b30ab17628c2fca91510ab28e4f45c8bf6d428c7d0409461d8305392a24f4a95ec28c7687693b26e1d444902296a893d0a316f316c7a82318b30d50ad28e2248114a3b4294c1ab225ea68438bb16625c6a8bd156244630811aa5fca69526385e8358d5166a38a3a5e17e9194d3455d18f0c61062544b8a925e2045c98e28c5f8b307117218c518a11661525ccbf82b0b5afe1bcdb8829d9292ec1da564949061ac544de96b1742ac4a49753c528a085d25a53d8f11b0bb0ec9485f8d11523186b5ec2ec3188d2cd47048a8e5ac354948b35055511b0c312e2cd4728a5ad0f4844dcb189d0c32ec2ecaca9a2045296b0bd17e2ec2f8c348d3f) (br 150 (k 0 0 0x0) (br 168 (k 8 15 0xa391128a2f4a088985e9111058b0630d624ca38b314111a3545294d28e2ccad176ba89b92f1265cc51c51c558bd0ea9793127ab585190f27a41c59a9606b2e6518c31662242a45d94e504d0a7625289a4221e2525148995921ed093b272226254528931120f4548715d4838684a3a1e4a44a5554842cc51c9ca5e41d673443544197d1131aaa091115b31e52c5d52f2f44dc97a422726888d85eac6345470a325e51c5644dcd5112908499390b34ed3127a54aba2b6444b593b05f8c713a29ca6a225049dae615a15a2944590641c4e8a084489514a908e26182a5912e64849e8632cd3f) (k 8 20 0xbd15a274a28810a1252564c094d2224f448a2e167302254a1102534534914fc222aa90f1224bd210b313a44c4985291327a24c5085694f2766149b89ba724f4bd5749189893b21e5ac1f4328a521eb293d13a689290bb2522644894d183226238ad1a348d1711312f1da4f54f2529085191317e25e638509472e29f8b295510f15c2acb8b9a5d45d45f8b312641ca53441844e8a718e24c5985c8ed20c2fc7109f9552ce3084aafe2e4c10a314e4fc498b322e2ec468c7102508bc9a2a28634a3a7645ca286a93f25eac90f1375552112f2762948b8bb0892ce18cbd4f44845e8d50834e45da52bd83b45089313a568a6967176644bc8a14fc2ed3712327e51c328ab13253448c4bc91882644a69221c4594469429c8768c122e9e88d9471021aa2f5174a4554a594f25e90ada54941)))))
(br 118 (br 145 (k 7 16 0xc127217e1e440af22ec28c8999130235448aaa2f444c609422f22b45cc5caaa5349c92924223c2ec4a8bf25e9b84994b25e89af617e21c8b93962428c5d8911aa27c608af17e0a617c5786b28e1764193717e1464bc899530be30c659370952fc7f2f42e4284af0d528c2f85e97617611e2797e548df92f18613e658bf4fd430b911e44c50c50cb6a424e4aa89d11e2645c8952fc6191a1aa4e45d89f0e2244659172824c48986aa4230d19) (k 8 18 0x59c4989d92950c9f8a697127651c4f55d27e9b89d92f14a54c499960ee26c21cad10618259c97a7e5484194325e0c350c9b93f2a629c9e8a532cbd0cb14e3048889489b1224dc5399151d2105395f2769688729a4449c85ba5e46c4b4408c112a4442a423d434848d9552326a84789093925a464b330c20c2ccb395b4bc9c91b2f44da1e15a354888cb0b707521e0fc4098232d2d0cb4a4488569611962bc949371220b92b44895b0c16348789ea36ae97a4641e4b396f22257c3f84092d12a294548bd5c4354912964dc87a428984f44a97a44c4e44588109f19630c2a4508812b25ea7e9489b2924b50709ba261743c91125e2440f21755330656c598731065d89888b06b33a242479312aa9b8b99666384c49d85d93a8c99628444c4dca92764c4c111312f10e4848995243c658b32f517)) (br 93 (k 8 14 0x14650c234528731464f4889294844449e89d28a5349d937254112285412da2429493b24a5e89e89f95b2fa28c499631429493b2a4574a994927a41cb295b25a152554a293d2a62945c85286329a2f52525aa391143c2946a8bd28254ca585c8c12329688ca6220c52c6585997a5049d8528c34dc9892d4f4484c495f1964445986144e8bd152acab658c57d4b4a51709093b0c6548a197a152524318bd63c9f95313e2862fc509311960a720c5797a28e2bc9f08311a8ba5246523) (br 140 (k 0 0 0x0) (br 148 (k 8 22 0x978930d65bcad9572a226c578bf11325e8d94b2764dc50c57a4625e44c9184092314629c9f2e444c518bf14e27ca89371262cc2cca39aa22650c692a429c598af14618c4f97a2b228427c4094668c9d8bc8632be5b56328624c6189293715913a5bca58bf50ca3a4612618c6193924650d1b18b4bd3f18d2f25c49e85b8c3282aa89925a18e46c838cb1aa264930cb11b1725c4408d51a2274a38c31566388d92f24644cbd13213a598ea11a1b45489915e2deab95f0fe2f43545e95914e24c65a0e1969193ea98389110ea1422acc7152214618cb17a1aa2f45985b5231664185b95520e4f94e20e28e46c839424992f4842bc618930fe2ac598af913242564919061662f4989072aa52d630d51131566384d966166658bd27d17) (k 7 17 0x1a244c8b845cd1312b28af93f0cb2be3045ba1e30ea386888729241c89a4a5551126e22e27d410b39390f253d252b612658c889494c45343f8d11369684192d2c624d0706a8d626c8395b272344298791722f45f8908932c641a3616e11a494988b70f6bf85e8832daa785e9210ea9ba462424c4968a98a51262dd1b10724a46d3b0b31822dc6594724a534439392622b651c5b95146c9f9074444b5414f4a7))))))
(br 131
(br 136
(br 168 (k 7 18 0x3a95337260cb114e47caf866959112b89290cd13632d2b21e4744d44d89f85921ea99292262a630c4489494729a29453942244608af1aa959161292741e4949330d629c4fc9094223cb116a0b12c64ac3c9592524f4b93544cc59c2397d0d65552b05907f17659cb91994e535304164449291764e4609964f8908cd16f1aa6086a8b395332a1645094d2269992123a47c478ab5a419644c355214ac47b124d44cc9a92b52495) (k 8 15 0xa989529252c5d8d122e2a629c5d94748451d29153196344a396f23a52d3912b1726642c53d25225253c9e8912aa90829c558bf34495a721022546894b12951c4a45b5213342ac5da72af91a21e4e4948cd172354334658bf11224c5d90f2962a6a38af8a117294a4219a2aa524a094b17690a2e2422045f89523a1122745d84e9061cc5186b5ed3f26c27e4cca39711565c899a5221e23ca99471671862bc5588f14e47cb930428c1cc9493e23c8b88b1562fc61847d0f0d511e6bcaa90f18cc15a454c2e489a7a2d22ec3c9174cc4cca3a3e554554899714a5210a71a243c9591713e29445c8f8c32745d85585d91f30468ad25555d14717247c948bb4e535))
(br 104 (br 143 (k 7 14 0xa592116a2c4468a78e60ecc186313931a998ac89517a52c23839af6a185c90f1223344389911a2f4498b128c23a58d6728e2c628c488735ec458a3963146244399592741d4999625f88e9290e60fe17a1ec9f92b1569984895b28d3528e24c244959332a4a7) (k 8 19 0x1b43088515e284184bd1962d4548658ab15e28654c399252fc2bc5a8cb17e898929464e8930a917a32c5a8af15622e3544f9592565048983193b1323552d0af16a32c558bf4a44d49da4a4e89a88122e264658b524d3312919a32c5f86b14211e1cca9abe28c2724a55517223c13aaa8aa28d3509912124a474458a30832f46b17213e1e48f1424689308709146c8789923a5494e0d64b4ad9330b1a668b8548d52fe5043ca420fe57c4694315232c44c999292aa0fa4cca919a50d350d53161f48d94928645d2d14e2fa11a6256d28a505214ac18c6584b09e2bc4b86f0f20c63588b12612657cb9943156334671292be958b19430cb0fe29d2b46ca0a8e22623caa89a9130c694346c9f99a948b692b0715546aa425047504a90e0e23a97113514e28ca28a94ec5a86588b12e29d4743cb1)) (br 96 (br 160 (k 8 16 0x28e474478bd23e23eec84eac25e44ac8e93d09f17a2048e93d764bc8a98ed23e4749e9612f234ab225aa484f8bd15a9c8bc88f27a44c568bf13a5c89091326e4ac8b9531212964ac8e8ed27a54c4f4aa88f17e89a6aaf88e88f12229c29c6a88911e5c8508ad13a4fc9a91d08f23a554228409132562746a8fe4484888913a204769132e49c93e2564745593b0ab11e554ba93f13a47c3f9124e48b5444c8408af11e4ac618bf05c8d50861ac9f2ec5089092d2c64e45fa261762f49e88f1322051d23e27543) (k 8 17 0x4f4cb89307f5e4aa85589f5a424c5595230654cc49372f657ca192b56420c4088b12a0f2388930ab1622ec998932a41fc498b157c1e4a487508312255a866a8959532be30c998208831aa2549b83789f12a30cb123ea197a17a29c17e3a8a7126174910bd1763e8b484993323e588b391f06d5e4aa85ead29e84086528e555512a45e42ec53aa247c47d9b17929e57d471e417624c3c88112a9988f8bb14e1e5515642a45d83f8a913e539729a8658c317647c5549ea668b85489f1261f49b87313d17a2a450c8317e1f4ab18b26a1f4498a929c47a3a13e2ec5c8ac91f1562fc5c8912964946192d28e25a4f9da12615c5d8bf26e2ac24c6594723e2ec9b8ab1a4908c313e8e88e8618bb1222b8bc91f15227c651432364848e93d2a6174ab2f429c4789f17a47c9692b26539)) (br 144 (br 80 (k 6 14 0x8111a2ac8f9532864cc5d8518b908b2ac40a521764cd170911124a43093f116a08548ab23e50c309170812c42ac548971532824cca72f4499aa2a245c1029491710a46986186256116a39172c4cd) (br 92 (k 7 14 0x2045e8a59332fc5187725645c2a45191708127a4b48f88518612e27c8f8a92f52922443cd892b2ea34e1ccbf1aa08651c559330e21cc2c88f01aac26c4cd27c184224ab15e27c5197a5882f87914a1fc4d83997327c0fc319292fc3b8c32ec4d43a95111a2569985b1762ac398a308123ca7) (k 8 16 0xcb1865652b25a26628c4d8932ec32caf94312d12e408c31161162345397aa38618bd0aa0972f4afa8e17a43c399372ed350bb11a4d461a2e33a5a4bc8948bd5846a8bb12a28ea48c217a5c44495511a18c8b96d15526647ca8a8211e5548f81f4afa8e47ca8b4a1553524432c518910891460f4338592b251c8b8713122442456122c44c8b90f12b2fe26cd28aa94551c0f917674b093e6688d8878912244f84183b8874fc518792ec53c5192913e17644962266124a98a311b26e2663eaaa1468f94e10224cac82887d07e9a917266116544958494a427c4483e94e20cbd0570f24a4bb32c20c4582495914a086558872525d88111d1065385c4ba9225897e0a610c4aca193529e4182542fa9e1fc5389f4cc27c930910fe2ac4388b12e27c5ec4f94e2c4bd11e6a81944089992243d610e22ac9c8bf334a9))) (k 8 19 0x5e8a997e1965885094717e998bb12b2c627c5d91d4fc14e2c4768bb1265485f93627cb512b19651c4f8bb12636211ca78cb13e408558af1462eca10af14647c428a71761745a85e97e274b914711727a618b91762fc6a828c0a82714e5e8d51762fc409522266444d89f2d4b108516a28c9f8bd17ea0a8a1454d41bd1710213258c4e98727e28c9996127ca182849992b45ca391b2e42845389928e46c308491025842045587f14e2245092b20ca933458c2e9532261363349d1cb10260c499712b254c9f1aa2fc5d9490d52e45a89f81b08e4745a94916254c27c27d6133444c4f91d2926585c8b1354a954463c5d8b88bb1361fca894316a63c6a93e51c11e9a89b2a24fc8f9432e52d0bf17624caf93719623c44ca993f58421c2a8ed5446686694211f0fe57c4690f2864ac8d9131124889d96917a46c958cd08d2be4dc5da5244ca911312526a668bb27cb925a9c895)))))
(br 135
(br 143 (br 104 (k 6 11 0x4ecba91113211648c8893523c4ec9a9672e421cb51211625e89091113a4d48e9662b229e5aca38ae2cc8e84953508e62c3f89aa3a51d510b30f61621682c4b314443952264a7) (k 8 15 0x589710608b3514a7a7650c2cc668b127621c618ac919122574d528a46d3108998230c8c8cd4e4334518bb1668884b8831324c4888418a11122651b09193a30cb48b39752a24c4918a1514bb14e08720c9d8468a51625d9521a72b2a28ed08d122275351352769c861a620390c66aa225988893525a4c44288927228420c4c93946c4d4a68ed1322cc264418a746cc122d2b1132b25143691b2ba30c9589e87922615c8d8c3166608a10b50ce22c3c8912362cc2b25a535305312f430ca18beada1524e54506315246c61aba1aa28c528b314e166488599822862cc5c4ac986305a15443345c8a19c52325ac768768da6aa9e2722f622ce69a75aca285888b14630c608bb1669d86a95928a5748d8aa9592f6c796b50c5ad674d4a581d493276126126a28b92ec318608b128a12e5c9861522c4565c329659a8e2da564a39272d64e42e53511619a2e51b44521)) (br 118 (k 8 22 0xa185715326a4e88914e2861431a5192aa5483489d24a27c448a92842cc519592422442cc48879152589762644d423c538b30da27d390b322e889720fe44c9a92728613e50c348a707f284248b15642cca1871142548790ca524448a79431422a43a91709f2ce538548b10b104cb323c20c4acb394e2cc8112b2868d84595b24633a59d2b0630ca172359671762442985f16ea189085491b0d621c9d9230fe538771164783a87d0ca2e44888f2cd3911d1490fa4e44489917246c29a562d24e48da421162ec4096711e3f91724e889822765243c8873322844487b25620c608499112421b49c88516a15a274c109d182509661062423045096623c8b12b23625a5fcb49112745a84e87925650889254c30a914e30c5985385b87f28473167142142518c3166102328732b2a289591346c46c2443b8b3494539210632462b45d8c32862444f8b33044ca725e89b) (br 93 (k 8 15 0x1190870b210e8c87d304368850e22349c85889b1262544695208924629c8c93e24c4644a87d10624c9c96612648ca18448a74e4598a8a3228c27c499431661661064d43b92b54479484a904196624c488a54445449182f86f2cc549626a8988cb26a26c4d5111420f22245a8cb1362853d1cc56c538a306d10628c2a86125a232444852cc8b89594b28e4f49095215226a244888889664f98230cb915f2a62846192522e55456d490950955d49294f246574a49171369e94714f1730ee15c5ca965745c4af9475a48ba6a0ee20c518932864443545b979222a89354649d) (br 88 (br 163 (k 7 13 0x9792d2b20ca1266088b0472a4a48b9122908c192f242245111570ca20454879292245310548b307e27c9130655c2f43293d1a25a4ac8995145bca288b18248c9693a1864d44892312656ca1a36658a4891182444988b71522623544c88124c2dc3597b48c3f94e19a2c64c44589f2445b8b92ae2cc50cd10cb29c9b) (br 158 (k 8 17 0xa70fe57cae83f9612be5bc9d05513a334c49810baa48ac92f2c252491a5a5d457c5e86f2f229c29ca50c11aa5b9490518a72a45b8731720f21d45c93b3545e8c49715d4a4a462468b8a999f13b14e49ccbb4253c30450cb4ac229d5f4d52129a1aa32ca88691364d432a45d491aa308978cb1aa46c5b83f8d110e45c4d8756649193504398627c5b8d5172a893a2be45c538bc9551665b88d92b30248535304544918b72d454c4389714648c53c9193e66a221820e20c650c518ae1aa2dcbe96522ec584988716e1fd5f2a4508c59672ea48445c90ac222e4d448ca18c315d1b1e45845996729e50c304d556531) (k 8 18 0x5644d8cb1520542b8ae9671592a6a294b4acaf96116f1122a48d96b29657cb3aaa524524b591b2c25e4a68d52b2989130cb186274598609aa2e44ac5c89b2ba32c8da422e2a4a32342514c495929a5252d05fcb7aea2cd432c22de5c44495d2c2a7853a9215914eae9492b64ad3115f29e56c32c599b528aa1854a621822dc618cb122256a29714844acb59432e22e45b8c35251914d0d11042dc3595b25eafa5a9d88988f2f258458453979554a7847955167084598d511b15f5846a8a7166548aca5ad084ec53ac24b42ea9214e53c958b311b1e4ac8959633020ca3445eb12664acb422ce46cb592f525310499aa24e5cc9dac254c8d92f15325ed0a429a86a8b915352455432ca9a929794d14f17221c2ce4bccb17230d494d511))) (k 8 19 0x46cb092525a5242f24acd504d48c52ca7a6a9094d12302a88717a1b4a919a9aa624e44d42dc449aa1523046a8734ec8d89d92129691a3a0d22cc4589511232c6885988d1125646a93912a1aa9091d262af85b8418d514a30456c9f2e454cb31d42cc659355344d45a90e888284bd0ea26c22c488c113e1c312c4d52513e4748d18b07508e4596e23a2043c8992a4b313125a5ec4b56304b2b259892ab646c8306091b1aa8888d9710a111a2044481f32e1948d96719a3aa424985245c9532dc5e9112da2426597b48d4712322214e1d4584469720ea60815d354943552d08925a19c28a9216e12a6088d09b16e1dc3c89529213e18c3b8a319630c4d8b729245d8d3349a82945b8c32e416e24942ae8ca9591122845caa288a7a4e919)))))
(br 157
(k 0 0 0x0)
(br 137
(br 143
(k 8 16 0xcd11219a28cb91822864d44e92919a4b46d0cd25230450b42182224b4a662642a4508bd19a504a88c12ba14a3549a8a7a5245d211272b646c97a22302334a894d25a45c28c8ba22b1906152494a08518b32a22a259ca7a6a45d212220d518214a3554122e9094d1272b65bc8d94b25e888995541722cc51a224dc5495528652d63244172888a5152116304348cd2422a29489085e8f62e43c8a9106528992fc4d443868857132544bd08b222418750bf1522e4baa42518909290a9304a091113514a2a4478c12cc4c8b51464985e84712e1744988d17211e22c4994a25e548a32253906395224c608b30a952c968534ac97312f25a4cd512226894159c31c9992d0bd28260899a229a8a0a2e8e89a8bf22e2e4498b30c71462a44484491d1521d4478bf304498b34e4ad)
(br 118 (k 8 19 0x2d258c4b54328a4f4a9abe53c9389392d3124749a84493724e45a5608f122354408b72e457d592cc4d4bd0872d222421d231452b259c9292325a8b86a96e1626583c8651122a4bd0871621ac3a84b0890ea164810e628645ca09aa162658bd07f24a1c44d8a92362046a922b8857c2bab2354918a94ac5f81a4478812cc50c5987d11b2dca88bf2a51d48414227c3c953286a888109f2d42a48d9614842a43a95523a4b49a88912d0f25c899354484bf196948a89211512d45184c9661264848d89f050899242534bb96f27c9788f16e22c7f22e22e23c5b88b242939820b711e24c598af30449c1a4b49292dd213545fa2215246c3a8891724745689904f8b32c64b4a892b2c462c598992a2569962fd19) (br 88 (br 86 (k 5 9 0x25a21c3488b1120ea13e35466a2e63495897aa28c8bd) (br 72 (k 6 12 0x9f1724d54129a4bc24228c5f97217252c979128885991b19a32c909632e28c8938b31962bc5a4a6a6a46c4b8658b92ae46d192421aa504a68b91520c695866a2e2f5631171822649794d55533) (br 149 (k 8 17 0x27c59846d354b4508c112f46446c46caa9963345ca222a617288937236908a997f30e0ce12d2f1232fe54d570a12aa56c59a9e2b625c5b8b352c51488a422be65cc58a12fe8da522ae2bc9b96309f60c2f4669111825055b04f9aa22c5e8cd342508c191729a49c9b91b25e55c29b162524b449d21151242548c12cd3d0c11675449e9172525cca692715f27a5348b92955c6594f0d52ae13e0ea4a8790fa264ab94d28a6088d0de2a4b307f0e218ca68b325c8d8608d12365349b9572bd33) (k 7 18 0x12924225c60811460a424d48b0491aa2e46097a1a22e49a8a68c126a2f5511322ae264b28a91aa6246685995113aa989194f16e9692706b2de2bcb189695f142aca2e15e5c48b8bd2aa49d354a44d4b89272a28c894a220e61e45c86725a2a65c49a9552dea88a994532e24caa971152948af4842043c84b04b3046a8949962f40d518c3793a5140f231982598354ac87f0e62245ca4255ca688b8974a5554cc9f)))) (br 148 (k 8 17 0x10225a2a49084b8a93443c8d505488f2c62b296896aa64f98e13254c479551521d46a9465c8c484910a2049288b1324641423685723a2a4c71aa5b84c95e04f942908c79390e2354a91325e84c8b715246c998888692a6265390bd1521a45b899474b5145102664969692a225c354888b94d43551708129e48c5484b8b8aae49449caf95b5049e9332228b89699f24ea98b492d28a5c493a6a4f8348548fe166ad8284548af196a885499a2d5330a10b92322a4851572b62bc4086923292865932355451532a257cbfa36958184189510a25849a98e2cc368bf11b28a28a6a9512a44d45aa22aa93a12e2044f84844b93e4e48d881334a891d0330d61162146a8832a48884f9390f215454942264b31460ce1d44e89f23a11b2a48c92d0da2144e8892226a8cd1324d4b70991522dcaf05525a4e44c91109b23a4b5172d493) (br 78 (k 8 18 0xa788111a3548b9614d45ac6a89910232c5f8b30931aa19a20499465411611aa19a286419514b4d10c119a182334ca9694d45755f0af1822cccaa9e106172304caa6aa8a220cb18e2bcb4b062a2ac9570469722845a8a515e46c6aabe264304ab91145c968b49731695448d95924a9a8be8a512e2d4344af15118e63d8b24e24e57c6a8ae821104b315f2ce5442cc3688119631c57a324b575142a0a5617e31c6a88b92b0bf16631c95a82634c12b45ac6aaaa24a50ca58968b326a6a858c9595d29449c528ea11a0f64ac3c9594d5513444d4af8d10b311a31695a661a28d84691b15d0fe4f9172fe554a5af211aaca222a53d) (k 7 17 0x9f0ea484564bc8950fa9a93902e9024888d08d28a354d11320d157ca689922e0b218e59939484a90b32422a4a11210ea45ca0899142444a516311e5343a8448a9272909170951525441944b86b2a2599a2578b50b31425046a8cd15e26a2a4c1132aa832c8e88f19a2c2475354648d9511aa4e4ad))))))
(br 143
(br 140 (k 7 13 0x27e5a4a691b2e24742ec60cb893a25c488cd1230d629c939162e52b272272304234d504b17e4d4559271763557d2525989f9410812fa59cb88875444d44a8bf3345345f89513a21cc112e2ba3046693929a204b931c172608cd09d26a334a0a662ad17) (br 147 (k 6 13 0xae91b2ac528bf2b611a2fc5c8aa93517651cad9562944c8439510bf2ac4c8e6b98b994f2ca56ca594d1216342fc66a7247495a6612a52c8e8b519a2eca31213062649c88e868a564ccbb94718cb3) (k 8 15 0xc318e1862ad170a5b1a5644485283a8d52445389919a95a7227a4ccac91b2aa52d2113a0f22fc6a8a51725d431c3c9221429c8518bf1562e44a8c73344a459cc71564bc0b221c308895c440a564cc9d17312220c998498c3266b38448b90b9244998cd4842d45292112a1d44386a9291725d8b1116958e257446c4e4c5ac65cc5d4d392f296998b19730e630c8e93359c21c5d8a50a71764a853916958558932f615624ca38835cc99a4228c7f5441172c44cc598b15449d1461b4544a399a12229c5989d304304979cd22e2c4a3861a364cd211632e621c8b94729a47418e66917182484b91e4162608d119a27e908a39632b6344608cd27e21c8b94d1e56908d88f1165289714629c598d51720f22cc518930c21f48e8a534458c998a70f21f42a9829c89c92112113a688b14a535)))
(br 139
(k 8 15 0x119162554a09351192921dc4189a8d518e52c9396623224ec69964bd331272aa26c5d89118e2e46a9da1422245c87f0b14d53d14b306154418479da16266d3325e17621c618b11fc9e89e95d172169162959769a8b98790751aa588589414ac4d4a092b2b22624d4a0a665d94d464c10c725e4a49f91b12b5ec2e6959830cb11e9995b09f2cc9492f49cb50cb24658cb98770d6274939331220d61ec938c714230c4cc4f8b924e58a56668418948c12ec488aa8bb1da4a4939664cd21)
(br 145 (k 6 11 0x12932c2ec94a4e4f4bd8b713325e5544a4574c197553caaa4e1821d42c4bf2dd2113d28e1724bc62ca98bb13a4fd4708b16252c90a525b9194ac4ac9095527217e484484aa9394a42c53349cd1) (br 141 (k 8 16 0x9c8318fe1962c44eab61ac54ca704894e20c3185085f0ae20c5b9869f85253d19aa39270658c32c42645b8d53b43044fc5329c274539191062324884392b0d2464b14d4950a118b2562ac41a8e0cb51c6544393f4acb109f9474acb09da0ea28529099aba1429e9610a72da47499a924a82f8b92a24cc9793f2520ab2cea3933252a4902908668932ce5b49c99326a26aa99631632c460c4989d0f62425cd6d12b242468908a3955069182ae8a3a425c9494d49ca7a17e1634ac5c8ab17e6689d16a56c3349ea724d5291471392562944e8b91562355f2920ce4f48e8b38cb14e95a6a998958630e620d2734430c3589d15514257c4389b20c9985287126620493887182658b99332fcc7) (br 147 (br 118 (k 6 13 0x16a1722d4479824bc4a88912211a4bc4d8c132c51c408c72666449f0bf12a5fc1f447a9e2fe51d251429082a99910220d5b1830be65c26c5a94b12a5449c92154c2845883b8cb2624fa6620d2b) (k 8 18 0x2fc59a9e4942cd730cd4ac0a6966608891422e46684f996958a308b2b618c59aaa0ab13252561172172524d50b911229227ca788917262dcb0fe0c64c92b14f0c6c1aa6a38a78af9192925344c8b914f1322e46886b19a32c9f0fe9588f4ccb10a517e2344289b0c19623049d1422e42c4468a53544c44688703993621c3d8b727426ca79311210753043c9666a8a1254354a68871361cc5c8b50d50a24ccd19732a62e45193f29a2b643aea0ea2c4a78b31721332a6654b330465a424f8a383592b2629988308d13a20c4d89516a18cb30a887f2944f9722a229eaf8468b752c274bc9310a24a9426385891927248442863172304ab2ec3345a9331761512a661cbd983166a394b2aaa784f94719aad89fa721064e4669215fd29)) (br 156 (k 7 13 0x2662cca78619da2ec2dc318b31323444d8c319a122264418b3186166688cd664b912112221c304ed155182224489766a81f87516614a27c5a92221c6a8c11531191062d46a9664c40ea3c921284bb31c1849788b27e1862e49a8f226427c3e899166344b519d33529) (br 144 (k 7 13 0xa49692662b221c544ac96926653ace53c978509512b24cca49021623043446310e2665456914727a3b45ba926a82493d2e21d40ea3c8afa7e488ed18263860857d3f2a65b53d01996627c318c32a6285470a9a7a51c318468912cc6196217627c2587b2a6102a89470418a12e254c59a7a16e4f4af95d51c7529c57c54ca7ada5742bc5d8c62cd332e425e2e57118310a54d691532aa5c4ca9814f4214468cd1422be9993d5b529) (br 159 (k 8 19 0xe620c574349491965986083595f2fe524388892aaa893d1412a257c6688d4cc6307d2ce56c4689b21c5c4af92f24a5a4508ea16e1c46688d2646885887913228e2048c98226c488b51761333345d93e3062343997b0964ccd12e420c4384b1864cc52c3c8c316a14a2d49118276827ca49190cc5b8c310e5d98e2920e65b83c8a11122445caa225e2c4af87317618c57cad87510e2b2474c58bb54519304d50c716e16e6185b8c30e25a830cc28b5266508b49712ca2d4b354529) (k 8 17 0x15119a2a226c6692925e3f84d95721c3b8b38c1ac62c61fc4b9a2318948871421763b8970ed16254c4c92a618508951622042dc5c8b112a4d93513219653c208750b211a1dc4d8792841e4619722d229458922a884c8b927a2549a9471762c4579821325a96616232c638618b918e8c9471672d26553516716732c6a84f93d0c730cb907f284354588b395329265922a885088318e54c4e8b11962b22e4a70952ec306b385c942a884c87f0fa254a48ac8aca9e50429c37b066a8b918e8c8b494d4d4c10948a114e32c9f0c615f26aa98813042be4f84f91962c508810b25c8c318e6689496a9988b)))))))))))))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = true := hFq (128, true) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h128)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h115)
    exact closedC1 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h122 : c 122 = true := hFq (122, true) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h122) h115)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128)
    exact closedC2 c hn f1 f2

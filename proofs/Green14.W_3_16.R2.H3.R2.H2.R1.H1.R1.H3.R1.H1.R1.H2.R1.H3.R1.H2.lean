import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 131), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 118), rootC1.2) :=
(br 139
(br 136
(k 8 18 0x33e5cc4c88a9722c42ec6a8c71324244eaaa272094ba895162214c395d2129e8438c71762e48993d4a44088a9390fe44ca684bac610e2ac4e43c8b52ae5f53d2269484095322a4a4b4a4a2124a49c8a51322c45cada4d92d27e2ce534418932265849c95b199316584b3a9658c5bc378c709f0d6565631621cc1d45093d2aa5351315b54d2b0b5172284ac9630d544d291151132f41cc898bd35c5545298e13e2c4509762c64e49e8c985098b1aa60c4997658c63a962ac52cb1a8e9689c8d525a564b596312d44d291fc9f84389516218ea59130c130625c588cb17631c6aa7a51c2e4609851aa564295131029491aaf8968d91ae1324fc408d72d45792913a4942446b8ab13a2c4929760fe2644087b1162449c88d1762ac5889993d11a44c589b25c84ec930f24fc4f89d1322342d44c9592e4c714927a1e44e87d2da2ca4f46b972254428c735519)
(br 148
(k 8 16 0x4f8a51322a45b4c293524a5c8d91330af13e2a84189f26654d471b26085ec9f9330e22a49f2a64549294246458c5e93525a4fc32c294bb156b883b8cb17a35e5789a87327c55cad9932acc116321226c9f8d69632eeaf8c51265090e232524ac95f2124b44b49fa3613f57c424d725a5555b11b2aa4e52b1a923a3865c44b95f56cb093923614256cbf8d72e247c8db26498a29493225c4c088ca5a14227c969091e45149695f06aabe25d5721cb085c4a911a2f451cc193f62c514ab8c92ba4b4c512d12d304b8aaaad8aa96b25a51d1b38c5c49b9551572aa46ca48f2584c0aa69e88115517a3425855d3025a44f49595315e554b89694dcb18658bd1023043142d8a92ec304bc8814741966296d1572daaaa5611d55c9595554d4526a23a2ec4d8af2c619218227d3d2b6464b0aae1fd2d0a926e30456ca292b2aa9a864ada364ab9194cd13)
(br 140
(br 88 (k 7 16 0x1590c52e4ca93d11f18a22c5c49a8656543e91d6643545c8c90fa3146b8c21721648f8cb18a35c7913a11e25c5586289b15e524ab89115658c5d92a27cb507d16a47c49895192314a915a1764dc478af1563565a47189516a314a90d71964f8b297222d390472764dc1981989f12e6491f13a23e658af8812964dc6589f1aeb289993712632c4b8af1ae2744f96a2e4d9) (br 176 (k 7 16 0x23a4e42ec848c95249d82ac648934ec2d430a92534534968b994955c4196b2be43ace1922146284f96a2bc4ec6288126e4b4950b518a4943656532a6249f90e27660c4f86c83554919227c6c9522bd631563186392527e64c9690607e574ca96911a0ce2925789d2ba4b4952d699a962764b5591721b21632b65c9570af16a5653f29a968aca6647466c6497b2e24b49995b2b29a8579651322a46c8b51964744d44c8a91b2355794dd13) (br 72 (k 8 16 0x9993727a47c2bc12895172b48c59852b61529e8952ce12aae84997713eba96a27a4dcaf94d27e2e667c9b96f2ae2ea754752c621a24c5586323eb3a964ed390a6a6e55cba8aca7659455c314b28ab52d3942423c4f8af21a2e4d90b99524f4c691d24a3649d9631ad1925946c852cb995b2ce4ecb49529a9592c6998ba95f0a917631c558b952c5c4ae94d2be9ea722964e48993b2b684b222742d46597505a9b14f45dcc493f47c52c499731729aaba1726c85595f0d918e2ac3ca960c65c860d5727e38d3d4e581) (k 8 16 0x1aa4b44244b4ae93d2144995633627c4293d23e354254319092ac4244a8852b4c7085212154c588d27623a354a92ec2b4d91390f24b46c90d18e264cb05523a264658d92d455cac94b27635c8683ba3e364b911f24a4d42ec568ab27e29a5749a92d172364658ab18c2a4b98cb27e4246c863a5a4183596d4cd4b0bb25a1e45b4b51b24a89695717225c4c8ad133212548d944c13e35c8e86a9353246286a91d192424968d92ec2644e93f1b258c9d86c89d1329992d2d426a4cc9693e18cb90bb2ad4b12d1b22d42d4ab2544d4b78a924a4742a45c9252c656cae9574fd1360481))))
(br 108 (k 7 16 0x5e8c10c61cc9e8932a6162324a290d17a24c8e9ae23c9b84a8830ae4744f8731261422c49591d44cbb13928a3244dcbb23623c8688689b8c917646c86ae24888a8bb192b08b91022722548d89d19225ca293d1722ec4096218227c304450b21b4648bb10223a46c9f94526e8485c94526e8a90d57c8d24a26e2044f8870912f45c85c9452364fc23c5ca7244c514508c91772c654d395ed2516222615c248589024346491b474a9) (br 132 (br 137 (k 6 9 0x3425a4a2829425cbd2ae5c8cb26e0bb17a5f462acaa2a562c23049e85d88113a9589726e1aa594284529652e49b0b915e2944a8bd3152d) (br 96 (k 6 11 0x2b44d83514223454849a3e15e2ec4698a11e27c4189319616711627d2d2364ac58c50af64d88f94928a46c2bc5d89f256228af91d1264289f93b1c6524d52a452cb98cb1422344c96331487) (k 8 19 0x2a45d84b495276514c719610e25c2a4438bb294c516d2e45249c89327e4dc2ec498cb192df89508d64c9d8c52a62c62f4968c51c655c4993b1630c654c4993b25aa58528bd1262ec5492ab389d8af14a2f4aa8c52a61963148908d0ca2145e9929e89d8a50c511a2a4bb12d0fe25a638bb276558e22e56104d15e2e4549891595b451ca9957126af8ab862a762765655311b5855516510d17258d1f276a5852d713569b8ac96d2ea51c5584995757ca593f2aa4ac9b8694c54ed1d15f17a254a98af93651c9b93b4545854d12b2ca55c5a49594b1568f93b1571c646c9b8a98731269dac29e92217a46c9b8ab1722346585688b26e2ac3697b1724d8ab98125635c8f90d2925145e8b92a447ca992b23621c498a38d7256a292d15e629422a64b4398e3126534a394526e1422ac5c89694517254c4b43583b90e1f8734ac4b53726c6045e9531723249d88e93b59ca911d23481))) (br 164 (k 7 13 0x9d18e214c289512b29654cb19574744dd1509314b59cb18e314b27a5f471a3a26e8a8fe4fc0c44996f1964dc9986c5992e226656d610734dd2d0d515a1261cc4a89f2c44c937455351752e225657c9a9372765895d5b4644b798901e8810ae2ea3a24a9f95d2665489a8b90e326a2545a44d95f1164b4b916a2a4b10b19671622961fd65474969251bd23a5cc638cc9720be59c5592b21c9d9451c623a664b79452c53530539) (k 8 15 0x196624af87912629638d350af09215c5d9371b52c61e49526a6288d975156054c084f8bd18e19c4391b15611a26caf2444eca995723e32c4f9628a87194b27a2f43c88d9554d42443087d27ab885dca993d18446825c5589f0ca2348724561494454308af1363143c8308792c52d0b50c70fa1622d4cb57c8f85905931452c9b899162514b98832a42ce55c8f8e32c4ac94b4d40fa5549b0e32b22c4a5a6a1762bc5898a968638af09f11a4d93511b18e38cc50bd1631c6e28ab9361cc46c478930e632c4f9831c69a84698a43a4a1965cc8f95725623a554e097d2e20cb15e5ec62ae6c084f89b2be58c318af8571564990ea5a1a6088691f2da33258c5ccb6ad257c9b92225a57c9b91f3226088f85a925244434ab96511a60a962ae38c8f8bd1372962e92d2669e9610bb0e626cb695f1161162f52d2c4b9)))))))
(br 97
(br 99
(k 8 20 0x1190ad4242b48c8c9126a889d0469390ea3545ea123244e91924425a224a517a8894908f0b250c50c9a97a4745249d9350aa56893304444244929110b2234b917623c27c14d272722348891904d222222424bd232324832ac424a28c91090e22349a982568968c12225a89a95323a26a3891921221224c91119444524a693b26a2924d519212568970b922249ca51e44a4af8891162449293511e4748888d2324245d8c910926a4644948c9090ee4ec4f992568d69e87d0812c21648e8bd222276554b385515130e3893d09d9562ca1a4ae93a8c8348750a22ac8e91117a849224d42144989f11a1c48e84e88513e1c4ad12e21247c3688513a244ab32495)
(br 134
(br 95 (k 6 14 0xc515e2f452a8217a4084e96514a2349a919095915424528b5204a89112e449c8c8888652da5848c88124e4e86d12a2bc4745192705705a164950da5a8938972f4d9) (br 74 (k 7 14 0x23ca6a3e5548c8629614fc8a88a9392a2958d48714dc4fc9c975137256585472244fc4fd5526661cb489d11614a164ac9552d2a889993f32627e5ac99ace1764cc9d4651108310a28c30949102274122a89812b25244cd1149c554af95113a388ca86913a18c488a88af1760b4319334443aa32234d91492221a48a8ba8d92224687118a50935) (br 155 (k 0 0 0x0) (br 81 (k 8 18 0x11e43c3689f1125244e95922a077141454bd16a4fca89494e41dc3188d2ca5b4428bd2862a2514a196335615d5304735632c2b95b57c21c428bd51c4545786317a32c2bc658bd56446a52050b126289ca862aa2ad2921e5342560beb988b3145590f08b2524ad4351d1f0cb0ee0ee224c5475090aa9872b29483b88f474424c394523e23a1982391f35e0cc6350c28a47c9d1224e48e91a13a154aa8330a157c4e45da52475273644a44685a88d4e451d6d23e27253ca48ba8bd252524c191d256a9a4e888a19091724d4474498851964f8204198472e4848891762447718a24e4e4848b957d19) (k 7 13 0xbb11a22451c8e9560bb2343195e24c4d4a8943292a085a8a123e4e4495470388772d4488a18b52bc49897474d916d23e2724ad274442bc4489312e1024894111f2824e8d526a315190c52a257c8e91f2325345f48c8c12e627caaa728482f5390e24aca692923a17a49c5d9b22ba214448d917a4e5112324d559)))))
(br 94 (k 8 18 0x13e6c84f982284564a98a991b0e26c85594913e54cc11429284fa2a1531062fcab14109f1466c92d2725c8508a505092aae89caa671a2212d2941c4a10d921c43c4f8b90851b2ac94128c284358d91722b6a493f4f45fa522de4eca290f182584a983c8670ae59c57c8715e8d9371412c22c460a5a2de584959452a64dc8d84f9b20910a617ca32e454c448519b22bc439628a83e8830a3082a08438892042acc12b29486c93729a524a29152a656428c9e8bf17294a4e2824fc27cac8b912b24e27cd94a47150c4b8489792b21841b9612822b223e25cb11416648d8c622a0849f87912e20c4fa5a0750e23c86717e9285793d2921e44989f09f4b4c10238973065189f27a304aca522553509711b0f22bc10885092489291462842561d5090a12123c82687925a1843e92e2241dc84959244b912b27e1f444962204c5) (br 79 (br 154 (k 6 12 0x9692707112258471ab21222ac950f208f27457ca68ab54ca32524f42444e8cb15a2c24946aace12259ca98ad1e411a948cb4f4c108f2ca4642c94928624449448a7a2a24aca087107512e2443e9711764ac7728cb9) (k 8 18 0x3025446c911292059286a99631c69c8a99431064e4a486b19629a2ec358872ce88a4e0f22548895b1463063547197529aa193d28e968a494319257c5585c94914a164888a10ab106438a194628e35ab235655ca48a48a12ba13ccc9572da5a5812e258488a7a949331412b62ac4393d15b49d2509c9091aa214969922d46c8a8891272584928b58c6a686585a946564a8892951286409614a424a2e4428771965ccba9671565198f2d656499a8217288a320ea4a44f44a8a093d28443c8e9614b4424cb60c888519471424a44b0cb2223288e9292662b64a451863266a986c863252a38a097d2e621c428878cb22a2158307d0de554b990f54d6d0831722548a89e94221465abe468438a32ae14536442a3a0b92849488145487a8623a454968a99822826c9390a32e48894549d2b)) (br 149 (br 74 (k 7 14 0x12d15510250c18aa21760c4a88972c41b4a10bb12e32c568a34e44e444854d4311a568a195328c1c49d08128e21c4e91b2850913729a46ca391f24e13a28c3a92d424234b09392b249d1536428c6587706f12e204399534ec288871aa1941885d83788b2e62842c8bf21ea98509aa938a98d523511) (k 8 18 0x16756ccb8258b12e646d4710e11d21232d552522846aabe1ac3553b0ca28a5d4aa9371670fa47c8888770c5157317f2725644e4472ea554ce96723a9d8454752224a49daa626e2e20c4658751b2b9858875236354ca8218fa28494aa61292b251d9d0c61953b5440fa2e441a5232c5f8ac9392768a8608ac9628eabe46828c488872746a8c11391122e45f962182568338832942e4508d528a13a28d2913b4b48e8b11c42fc5c8b123617e2e48d8a506c364a29412724a46b12911b252a3a3e46a8605f85faa688ab62228f99749c47c2745c98223e305294d4284488448a12944b89d92d2de47cb917e2c4c5)) (k 6 12 0x35615e4dc8d85d93f21c5596a15e1a4a191f45443c9d09d4b425c5849694638c454969562b428c4b91f17e4742743491d2b4558478bb0da4e4a892d23a25cb15242445689d464c9))))))
(br 157
(br 149 (k 8 17 0x8d17e3146a9370a70bb2545f8c931c29c8b1091092f45d89d11a2a417cc697f0565ecb38bd14e51d610d71764e484a8a28e5b49a97b12524e4448a92d2a25c8879152729487313ac18cf89d28a584514ae9490de49c4b99f11f37e274b086f5cd7b2aed194612e5144a57b18a11d17a9489d1722522346286512a10c4e8b96ac2f42fa3e378458bd09c2f44089d1aa28a4a4518d50768f8cb0862ec1525f90f26e10c4589769c6318eb181b87318a09c2e46287e4f4294bf0560c515c3e82717e5182695509513a2380f04e1522f4a71ae32c638bf12ec186354c524878c526a2c4a092522212a324848a92862864b492935146b093a28629c5e8891522ec66c5891d28232c32c538e660a8a17614aa089d35a5642845d88507615c5a8c511632c5e94611629c519ad1922f447d4150c39a520e6324a48b106321e4a4b18332a4304589290950aa3994e23e4b8b535487) (br 99 (br 85 (k 6 10 0x46ca499f12e2924646495a24c54c4988d29c29c458bd04317a11cada6621429c8f89113214e54d111cc264549264a83188b0ce0ecad8a70de11222c5386095f2a28491915b2a64ccc91ccbf) (k 8 15 0x1e44a86f0ee1ac55c1f85611c2fc2c9550d632cbb0860bb1322941d97e32c5744588f08625da705d1652fe5f85f92729e52c3b09d12e35a660ae32d5318c5383c9512222d48c8bf14e17629c4b93d1225c899192398358a90912ec4488f08f29c2ec4e85d9272924d4a92222f45a8a72542e4238948674dc649a70a523c2e4548c925c53a7a7184c8bd046951424a51762746488488caa25a44691f2a46083b8630e214e474719521525ccc109d14e2d44c863112305111920f21544e89289d23e6085a8c14442f4c91ad4b08f1a32244948e9192ec174911c63245446495b2526b8948691224446096a1523043587512229212e35856538628a9252524a54f42944e8b517611946c3595523e474a91ae1ae47c5d91523a2344c88117a6492a49943)) (br 94 (k 8 19 0x21c588c127e1422224a93d252182a48b127e5585893f29c2529696509122c22cba9155244b4e28a72522c53f28c4fcc18b92523243191b18235c458bf14e0f232c5f88b2363daa616a4545d877196324928c12521e45fa6627e3242ec509612823246ba7a10e1ac558a32665f8508c15641c64a5770a754c9f84598114230527126928a98a291b57d092a446c4089327e21c4fc408b94b4a28b09452722fcac89c91b27a514428ac926a98a98bf2b29fa5212250446c94a7e2824a5534245898a19227a2fc51a122362045f8a2a92565291094b42525dd1521e304b2939212272424b091b0a1122324718c11565f46cacaae8b121d43091153304348a994b2e48d85889524e43c5aa5a0e21925a4b2a365c471a2a5142e4304c91714549b9455244f45c88b11b2ba4b45aac20ab25a4fcbf204564c14a535) (br 84 (br 154 (k 8 15 0x14e25c5784994321c47c9f8a888d564a30d714547c5d90f1465f8519532ba1ae8d9274f438c21cab0e32a66091b1722c24e44e4c13023545ca922b232a46d5527a4dd294945a42d2558568971612a26d44b956a984a9430d657ca894746c59c5f9471472a28d9a70bf54ca294b3053916a8e8568d71222c44f49328628c719371612be8d89f91b21e47424c1ec4995726607a5a9762365c4ad09d43c8e90217e1570f6ac96d0fa5d85d9431468791d2c446c46c8e87b11e2e49b97b08e62922b4824caf27e22c1ecad933306558b907b0f24fce315f1922e51b4e519) (k 8 17 0xa993718221e12a545bd3242aca5a72192364c68c1aa25742d4aa95d2a28786a8b91824745da8a4cd290d92a24a49b8a88c911228c538851722d4e30af2a238c8f93752c29e5d8c915a282604b19514f53314331a5a44288b0856150f1514e5190e30c14e4a28a70c11724e4a28d949c4986c89d2d22046a941465250a19824e4a88a197e18250c5094147c8ca12102304568e315e2d46b8bb0a59832fa4e51d29e54c998c7a4a46c9486614e73c318b614a1542b8910ba2d4578de17254c648b511908d214a99332fc2ec6a9272922362fd1916a4a89c8c914654ca486487d0de2045fa325895619216a3545d85d5344645d91b42452c2986b0ee8e82e8d5112305252522960852b29496128a5f89488d23a204bb126318588b528a314b089283b0a62d46291d4a4a321d3f)) (k 6 11 0x1261b4488af09123e2b4cb1562ec1b44e9372fc6a88d8c51aa4c8ac96d2a62d2594a896d474968ad8b10bb2445fac2162272605150922044545893a245190ad2e21544dcb11325449c961524c9)))))
(br 163
(br 85
(br 134 (k 8 17 0x24aa089295526aa882bd152a25c4b91432664a44291f3044fca5973272544c988b07d29a2ca3199350d091332524fc458bd1724e51111d382134494a891b26a4a44895e444508bd0c114e2849f1c12c25442c8812922845e89f11f24a8881d951142455095cc2a42c9512822048a8a68af22a4e5592cea18a4925222424949c6438a187b07f0e2664baa2a544928508ac95d3225248f943142544a94a42f4528bb32a5545089493f1ae1ae5fa3e4750915b2962f51128c4445d8b517a4dc9a93322a46c95) (k 8 18 0x2b647c4a8a516a26e8493325210628c7185b0832e638c928a32664692d16b1aa2ce5442144a951292b98a32a68e8508e327a23e38d6b2a6948c58ad95552c2fd530c09b311a2e4ca8a352c719536752509111a4744a9412a68d9332a53f11510e4dc9c96726646c454968810fe3056513e23e27c60a9254c46c47d494a423627d431c61924249c8c1222a48b157c9293f13f13e524a98609894945149495326e46d091625497a1462b4a488123e2fc5888f92a54452c229410b252420c9f14647c4aa3a0da28c30a5a12228c8e94f2a29280dcb117e12e2fc51a5a01f2c45d93e2d4a58a91771462f52509293e2fc589925c8a482fd1f4942bc4192527c4f44889f2f4c10af2a226667cca96d28a52422cbd2fc6053d4a535))
(br 155 (k 0 0 0x0) (br 67 (br 113 (k 7 14 0x15512a294a08b121235427c509590a117662860a5a2864b5492f48e9111732ae46c388991822ec5e91113e4942f43c9511422bc28428ab2444658c14a50d14911d2962c492a724b42f426c4ba5a2544e8c1152648519452a24b4408994a535) (br 161 (k 7 13 0x284a893d25a2364749689f5045046492d5246c820c57a365646c9492f49c8418bf1b25243645a8bf1828f91b11d2a22846a8bb17a3048da565ad0d10d10d13e2f496a721525249c9929a89e9351465ac4b49586292b192304a4ab24d49eabe1b247ca48bd2f66dc9a8a484b3664d48b0a91825452b2fd29) (br 81 (k 7 18 0x1962d44d8c9152256444658bd4949a86c93926aa28548af18a15212cb18851420f65e8d71b232c88a3e454544888a51422bc62a4a0bd60ca89114ac9aa1a2e64246492525a47c9a93a2921924345ea7e27c2f58b18a12e524cb0c926c314b89512c2ac8af86518a43d3d13d0bb0da2bc6588b18a468570bb10a1924691127c64d3556c3144344f8bb27e63c88a1217a8a865911544454514b896f2ae45555282545934ad29) (br 49 (k 7 15 0x88a565ac4082a45e8a54ad29095274494578bd26a4b42f4a892d4ac6b0bd21a52c958648651ae2548d1964d51f161182504a88949092564b89b46c4b46591f32a204888234cd91d2964245c51f2a42ec658af2966295f4fc5048e92d25247d490c11b22123051b292454654a490f28244462a4a1963648486132a454528cba4a524ac9114a44451f43563) (k 8 20 0x1763644e93516a4fc388af93515e3546d0a72aa3245f8a516a4d42ecc08af2965449c8c91b28e85f4a0ab69492516733629c5aa362964343d8432b629c6b89b1b22d42bc6a9765244f09494916a544bf1922ed2b2a413c6c85d92b2343246c95222a4e5352545ac5794b25621e4348494224a4fcd925a25226c6c8a92d46b8a48a921215e15496a522044e89593f2960f64ada710cc90af32c9f0b51025549288697712927d352f427c65888a4a4a44a45f89e9292a496a9210913d2528e86a88d2f65252523e5492d4fc4a45292510246c9e97ab185f97f149654284928c92929586c9492568e85a8c91822fd1f0c11925243dad213e1ec4aca917a47c710bf0d63545444f93a1522846c8508d95144ac849aa47c33053a563d91a21a5356b1454b42a44f9490bb2da5148ea722ca524b78cb2c24e4c94d573))))) (br 148 (k 7 16 0x21a1364343897f17958c8884b0712224e4969c6ad9512560e24e48485c8c6305532662a654460a8622a2ec929551924b4428c595521a50cb097a32c234658850cb2242246b8cb1c44ba821061d4a187f1924b41786b17632c4290210a2865e8bb1964b44345d8cb15e2f511564a31490a322238c54a7e27e604ab9454ac5544d96d282a994310f4d53d) (k 8 19 0x14b51452d091821825cca98b9504a18508aa9b25142e45ea128a93d06b12e12c2d4608bd27e0f651ae626c172518b517aa9a22146286a98658c1434444d528a1963044c8e328a9c83a94328a38d3d474172654acada584a6973336644a49411a72e65d42e43f973534be8a92aa5050d28a50c564649491722c4a19412228aa662a24548489b3164cca18a49512824cc888a19331c4d51152224acbd28a4fd2d07128a10d1025183f3641b23189b11abd9110c11523245c9810c925c9f94925a43c43c60ae22224e49f8608d62564fca31d419628d2b1524fc64a9aa8a4a12225a38cb114b2663393f09a25a494d7176272172354a0a5a27417a50d531aa8a8a693d494c90b92824cc5e92b25a2665893d30535)))))
(br 169
(br 85 (k 8 19 0x2223251d15a4d4998a2a4a2528d88e8a196527a4ccc12ba5146b82c93d1ae50ca29332a49f90d15d4a41124a417a3a56c9984a4b90ea2646091d4348a95e23a59c5289d21a4cc6b8b94444a44942c952214888c92f4bf16d29e27c5e93d2b23246245e94b27a5d4468b4a9e2fc8899528a928888b54743245a8990c915e5549c854b122845f8814a46b857a3aa189f90d0bf10a8885c90d28415c4586f0fe2fc4f8b52aa2b44fcc08a1324bd49ca311d0c63548a89b26614a4c93d1422fc2745488517a284c914910a5345790d22a4445ea124a81f82f13e22c718649262d44a89b89f19224d1524e28428ca593309522a28c5a8d72665e93d444b1) (br 95 (k 0 0 0x0) (br 73 (k 8 17 0xc11922046c8b52365349981f8c149428c6489e95e364508d74a43043a85919635ca59552261529284f4c116a32d292664f8a58649294dc6a9092662d5490af0912b25149f95128214264487a524cc8d98a2be444999828689e8a08d733a445132364dc35c718a31424344083c8e3102928868af46c999521ae2049c89f94122635c658af2ba64850891272848b1314bd10924a1224953726646c304204a493912e8e82a90927e2129e8814a48d8f2102444998c929a4a98e2924e43a83c97a654a684c94906389f2a55f32a8e95d09f2820a25897918e2bc5ea2a29631c54939292296192525411492c29cabe65444ccaa4a24a8698215521e35c4095119689844ca928c5553d4a535) (br 148 (k 7 17 0x4448799d1250c1222aa90f3645249a92e1270fe4ac208712866c8e321e2bc23c388d911221457992286584a08972f465857ab2518a48d926a30455c4e4c197f142524ababe4d4b6a561722a49aa7e17a284aa94128a605434f46744248785a942154608972a421e6099722a1e5270d750c63ca297f19665cce91135655d2b0af4d513) (br 132 (k 6 13 0x2924e43b94b136304658bd09b132538d597f0ae56ca585095b1aa5551121a29d4128615e32c6a8a195f0de25cc71828e94d) (k 8 16 0x4944ac3c94b26649cbd18e4f45888795f17a2a29c88995f0e32f4b88c7266a088a89d2e2244b28711152f42e49e94b292a6a4a12e214a09511962824e46595157c4c8af474c90992962c41f8428af0fe6d4658c644c32c4d97117a2e22f513494869821225249c8bd1422546585193d2922f52516215223c3a8cb27e56c5e9151624cc9ea8214e204a593f1752a223c9f899324868cb474d90b52aa10c538518952ba4548ea7244c4753f18522a9982648986319631d2b16922a5252508697f1965654b12a495330c7136bd8a49151154cd6d5c4504a493d0cb28c2c4c78c644c29c7190d0c131c5aa3a1aa644a49671963048983a8c121a6ac7f14e31c31a4eaf8518a71361468693d27e14149c9291327e4ccd70951024fc5799612a4f4c75344344ac7f29615c4a9971961824fc6314e4cc2e48a86357c898e32f511))))))
(br 85
(br 181 (br 88 (k 6 12 0xa085c92716a9a87188b0d72e625d3318223a21c44a7e578a10af17e2d4a889f1424a8a09350b517323ea1a3a548bd12d17a49d11) (br 74 (k 6 11 0x12d11b3249995124e13e2451911f25a22c4f89698e1224b51916a2a231cb08a88a9524c94743544489ea1246496949132284224bd444354454a489d152648bd12254535) (br 95 (k 7 12 0x9695526a2ba4d499a522920864cc9b03f274c913f26627452a2215150c9488326e8488492914a1552124a4c114a8f8b91412524cc4e8a517288a1a15e2ec23a324af21a49c8f8860c9212554948a503f4d51f0892bc83085112434a295118253452457a529995225a4248895515a324bd) (k 8 17 0x625111512e22e21945a8c28bd0a44b4552369494d0bd26688a7e27e2f44fc9b9332a45684d942a48b49a5292244ba9192a29a86086a95e294a488916a2842850d1652f4204578a71424f85e92d21a3048882f486b7e71c9693535e1524448c8bb19210d674fc2329393eb98af92d27a4d43545e91914e9f89691524e4656708916a4345e8868c11092525e8760ad13a2d4750fa17a10c608ae204538a127c8350c27c4290d1424b45e85e92926a4b4a1a3e7185a8bb2e635c9a90d1023984d417c6b8c10b6548c90b508a29cc59652f46bcbf9350c11922f5672224b5734fc9305f14e1cc498e30a94342a4499110a938cbd22c87)))) (k 8 17 0x4448689696d26a1ae9e9594a41655ccaaa7e18911a01ca30e315228d3d1022fd2906aa1aa681197331c4a4408c713d1622e4648911465ea6a9389490d17e9b85695d12618c4385249e98b4742852d60c214b290d14229c498c117a7186b9512225e45090d2fa26a4345e91110e2945d8632ce4fca308e91921a445670c64fce349d4b0b925216a9f8c113d31c292514ac8911524dca08a592d28a63a3a2328a90d054a922e286a52428648588c7504c69092ba434aa971182564a683886327e2123243897e5646093d1029497a2524fc86971285430bd0a90c90c62a4a18b523a2f5671424a89b84d17a17a9f8a12c51b))
(br 148 (k 8 19 0x4fc9a9a3182444c989a8c92ee08c8a99b49c434a493f19f1b2535275acb18bf841ac64d488a562723048aa861b227e4d4969922f4658a48a4a7e43cabac61821761cc8c96b23431a860e27190e18b0c65acbcb6256c304b48a15c4b091129e2ba525270c134a194b498317a55cb08a150c4fcae9390a10c6659492ae4452b26a9e8214a49350a51f44997613f22a58c95943364b919622a2d43286d10a4243a8d9192124659610fa5e832c6b98b2aa9594529e49c2ecb8a86ac8b09351275053d0cb0c656c2659916a38d1128c284969551712aa5142e4548cb17624ca153c2ec6a8c117a32c5e46b95519232c5486597a939434d44f4b198f2a26046a97b21e4d4ab9154ad13) (br 154 (k 8 15 0xf225a4ad0f27e244938d729631c5c4419410d2868659a72c2514164389792e24acd59494b45c8a892b4342f49688695b0e6b98b488d172515431269c9823021c46092b2922a231c6aa4e17624c5e8b944c25a4ac524c72263489e93f18e5849319614950c409512264fca08ad38d1d0718c71a4a88899261465c4638912f5153240f21244e45d8a718eb09b13422d43543c9a116a588409b134217235c5a8792d2588d25c52d0a91aa4f4518ad1762d452cc70ea4984c95d27235c6390d32d19) (br 142 (k 7 14 0x1430bb19250c21488a7a49c364a492d14e2a4a09275149c8324b10852b45a88d38d3f0c1222222aa9671c61c62ec6486315a8c8b19521822349e89150c35c9f96b49cc7149296222525652ae25aa891512710a4f4ab90911324e195113542823252d1412146591131c6ca56152464938888951265a8d919616a12cb586332e1fc58ca28d510a50c658930c6a598228d0d) (k 8 16 0x18e4fc32ca1a3218d30a5e52d2aa5149c83297a31ca4a4e10659cc58631462c68985098b0a1306045612aa355092864e52b0aa9ab3045a8c71724648aa1a27e2c22e4b129e574d09510b528257440a262842c50f13621e59443d2d4e44b45e94118e17a5044b55b28c5e4c18b927a594509812a22f51349c4e44d8638d549cb19431392828693d22695a9a162594a090f27e2ca5049f9062ca564a093d296b185e8b51824fc6aa2627a6ac519130e668c234cb9ab0cb44c39b66258d58a32ae43c9f8bd0362b64fd13346cd85e8d50d713a3551334626c2f58f09d1626584a89d1461fcbb18c1c4538831360c64556106516a2e4389733541427197a2c66393f4b41ae5c8bb19631c5d53929253c87a322d64fc50456d9b2d6418cd99303662c258cb2fa1fc5d9462fa06c5d8d513a12c12c66c5cab69f8bd2d68986349d11))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 106), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2) :=
(br 139
(br 144
(br 138 (k 6 13 0x2046493d18b2eca28579352e21745d98a28a418199c61cc4f48f973252292719450e6b58b11811562c24f4a4abe18e628af54c2ea2d211d6151c5a4a09730f2bb8ba8af2e21ccc59de54c5045c97331533) (br 98 (k 6 12 0x8c95b25228e28e52ca0a125cd531371de2b64891930c9984b8c717638c618313220de44cb5a125e8718c30e3424bda3e32222c4d8af162968a1) (k 8 19 0xb797b07f57c969a727e2324254b1110ee2f4a498156c2544689b27e20451c84a9626aad8ba1cc4d45c95d23a2a48c92d27e4dc2a49a8c19553364b55f0bd22215a26cb784395ed985dcaaa225ecce98117a25a96ad92944c4d44d4af1225245e91130c35c9f9291475849e8ad93527e2bcc78b592d525194cc4f4b49292aa0fe3244b97f2ea5555328e2a61761ac4a88b26ca39812ea5557b2e64cc4f4af86493d52c5cd550b4ac252d474d47789a8ef0a926a5e87331e524969734744d4a68398ab1a46b89b89693d2b64fca085f2c29995e28aa4a32588b497331613662c5593556c5c45845da8e9995329213e5149e89b27e5247791323654d1d2122a4324b894d12d26e4fcc8a928c9c61626049f94713f2b65494b13527a534a28638af176a58d74651f)))
(br 132 (k 8 17 0x19328a4ec30c9b93b51c51c9d8a92364dce30752565b4b28a6a5a4451f15723e2bc2bcc118615e96891232628ab87f23e1c68c83198a23e186504ad96532654d4511123e4b4b98c313654d474ac27c619190af25cb98732f69d82bd1f16118218cc51452f6274578b28e346454a7628a30ca993b09d15e2c2318c13152b2556727e15219c2945490e2b41987f13627c58cb399311a2a49f83f9672be1520ccb3a562ad5b11913a1ec958a90fe2ac5798312e8f9064dc26c31aa6a59291670af32ed98648965749f8469451522bec1a5615e2caa296f1821362bc5d96b1923052d232629371532ae2f49698916b14a2ed4529a2a65045ea6e948b285c87727cb991138d13) (br 138 (k 8 15 0xbd4d44d5410af2be4d45049d85d89f4d457a92648958ab0e61fc2f4a991f12258c4d9c618d110ab26e1fc5d8730ad35e1cc5d89f17a6753523e1371027798f26aa08a99372764cc4cc4fa6a15e315413242aca983fabe47c9d97b1612da56ca497715b4ec25c23cab0d725639ae69a8ef4444b4a49410862ec57ca093518c3995b322949621de224af9912fa4b45089a94716d4b44b4b12e454c5c8ada5a57c55cad91f236474629532be2e54111115318eaf85049d1722b458a6aa49925153d) (br 134 (k 6 14 0x14117647c6294923246c4fcab85715b222a38a387511a2a48c82a86715e574968d699896911232b18444a0a328f89a8872821acae98a54d4b11d0fa264558a911929222496a224a929) (br 136 (k 8 15 0x8c8b124a4a45d4ae9354f426a61c9e95d4951315316a3045583248c9774d4b692b1572be2d4ae8aa93d16a16a4644b1752ba0cc304c095d4959b56d132c65d89e9532c64eca39622328fa962e65c4ad8e09bd157604c918130ab49292922e42542546093d2264ac9d252ae84d84e9af1e426cb4a924a45c96a17235c35c608b930252cb52e218e274648691722553d4642bc52495226b6a661562bc5886d10211e574b90948bb44ca39630b1a8e56ce309d16251cb996325238c7f57c51ccc9810d23045b5693522942ac10e4e94a30427c369623022c45292a6487181654708b12e26c5d8da4ac6b9625c8999134a5351333325c460c60c438655e45e49e96755d3b0b127a106276999765c4b1a962664a49e8c0af22753f1ae8c8558c116a15651c528528c12544ed3d226718af15b26a51d293bd2d) (br 174 (k 0 0 0x0) (br 142 (k 8 15 0x18a192294569c62648f89593b15258d452ae3221327191f2c447d4b22615f18a4ec8d98247c5aa7a3124f4a591f26a2ce2c4c093503fa8e52d2d1de47c5499251447c47d452a655c8d89696252cd152452460c9a9494fca08ab93f1621bc9aa8a106304a094516a75d4b05d9410c528ac0a264ec61a7a12a44caf8b996d29a5248f96726e4ed2d09916a13e2ec609624f489a8a71a3223e524ab84d91b4b43145a92b2a6c88a991b14723e55c418c35153d0ef29a2d653468a6e2ae294b58c125aa295344d29) (br 162 (k 7 13 0xe344c9e8608c512e2b4c097d17447c568d710656c4f8588971061762c5671ae1ae47ca09772ce4ed4b4cc18a63cb5a5a55c6ba2612a2b45c986408ab8948719652f241ac63148f8d71bc1549b93f2524cca495723e4ec2c4c489684227c4a9c613e2e4c305b10226657c9f92944c3b91f35d35) (k 8 15 0x4fc898e31624cc50427cb14f456c9486b96d2269986b8b12b644c4d52529aa5858a7a0b12c6a58d725215a6542ea665b44a42e8e32e4a95a42ec9f9573021ae4dd7d1923221bc64a4a2d235c6486484123ec086291f2e44fcad9572eadba6a608649952d64d4c096d18a2c29d85854923e53431c274428c526664969182ba92a2e41849d94d0de0c22a8c918215e5a56d05d15e47c6286f1ae23e62c9b93f18a35c6d2e4b113315f56c31c578c10b113227457957165791ae3149b85c9652524fc9ba9a898898305331ae3148f97230223e688b911f0c22d4b1182caa9615a2ec1a4ca9626044a8c10b9162304c94f52d)))))))))
(br 136
(br 97
(br 144 (k 7 15 0x13d2a656c4a533055a8e474878e21922ce43c6488112a4f8af4d42bc9a89f12a4f4489411725cc27c4894115ead90f3bc2444a93349c60c9488315e1825585c9470a221c94861102388b984fa8e29e9f8a093f27a47ca885e92d53d331292eeada6a08712a0da47871b06558a521e9397611a4cc1f4608bc98129e4a4bd10e9a8508873bc93) (br 158 (k 7 13 0x2247788797615512d0b48e92a1de4795e2d42d49d09f17a4d44688f8ba558578ef15615611223434aba5449d14a2764ac43c9586393b1de38aa24652d0af1568a99212a3bc9591f12b2ce4748fb0e0b24ac5e88d2b222477a824fc22ca890f2b2aa9220b238cb385d23e5c8718b9112524a1) (k 8 16 0x848c115e274508ef0c715e2e48c93f1163bc3f0c11722bc8a89313a31c998aa9472669593f2929483d88b12e1824648317231823947266244778e31062e48a88a8458e349ca115e25c8497a2825548793b22a27e5248f88f91510f38c4e94223d2707127e2355121a13e20c8e90f09d1691c64b4aa844b6a50a5210f0d65058b2f223d15126779191352da5448c8971922ac8795308b07623cb990f49c8485092b1c643c4989715e4244ea3eb390e12e21c3187707921e0f24483cab25d89994938c46446477a7e2564ec2088d232474465590bd24cb393e284c115121e5543884791f2ce9a8ef2324e88e8bb2b23bc498a889327c4e8558a509359cc913314a50a5a23a51c9f91f1c62ba324498e3234a492d42495)))
(br 85
(br 74 (k 7 16 0x214508c72fe47ca393d0c70bb0042487193328e224d10c22b2464689620b128e2c8ac88908e2bd551424e86b91d2da284854b4184388411425644489991f0ef31c38cbb01993b08e18cbb1c651ca98a716c38ca49422bc9154438c2d83108247c508a395f2ec5e89995127a638348bd0ae29c5da920ef324a48da21430a422422344d92d17a34509) (br 67 (k 8 17 0xc90c113a2c9a203610a539092f42f4468c114229c4e91626a2a226d6b0c917a3449aa96424424458b117a5ac5f17b25254484a922a22444d52d0be26a324a8a2a4253b0c117a5549a9290ae9a2544909923064a45895123a182474d112225a214c692922a5ea7657c5da4e0924646494713b2ce2f43b47ce317304e54c488d127622a484489de0aa3bc5912916a2248497a1624592624e1fc499730c12c4868b51762b62249f93b11c6b86088b14c24cb3a3e398908b513a304a881592152c5ec869670bd2927189b0ec4545a8e315e4f88c8ef1351de4a46d0931764d4bd08d11917a234bb2ceb9a7e21a5444691947c83) (br 88 (k 8 15 0x25223c4d460a424fc2523e85914235c9f86625c1fc5386bae61229f86b97327e25ca9a662849d8e607e25ca987f1763184e9c61210c22d4aa89323a08f1268a8b51f45246493a9a85d8610da14e27cb513a9384d49d89327e23d2d464d11550da24e4fd2d27627c49d150931c65cca39820e2454af8d10fe4a49689f0c61ccb922c5245a84f95522c8e851cb92d2488970a717257c7f1422242ce284e30fe2ec5a91f22a13e3053349cbd0c122a5bc3f85316a52c2a24888b0ea4a48c93d13e474a384895b29649d2138c4f49f89d2aa4eca89191924a41752124cef) (k 8 18 0x2522ec8a8831c61920fe26c6b8a1524234591154d4c70c1142224428b525a5e87188518259c969153bc4246489b13e22cbd8a89292d25548ea6a3bc2fe15464a664a477a4e17652c8f8bd2b60da434a595b2ce17c8f91517ac1846891292292a092d2e62cea595b38c54477926252544c5959136434a4a66a388687190919222c9486318e4555113f26635c948a72aa938639261ae4753554c17635c868ef24caa85391d2aaa98adae622a56c9f92d26a21a59c5e95b60ca585e88b32659c77926a38455530c693abe27e524a79291292b26390913f2a227c4a58123a9a89faf63bc2824d4ac8c94cc94a4e23e15e3049495b29613e3249b26a544e309f29243436a66062304869262ec5ea8e24e4cc9a95115124c1f4639272aa4d4a7252a986394f32654c62c948498bd172a394e49c4fc938711271f4a58d72ed5f10521))))
(br 157 (br 67 (k 7 17 0xef0ee3224644a959182b99ab0c612d2f4e304f8d123252452ab20d6524aa85922a47c9588912a5884695112a42411c4f44aa6a4e89109513a1f4608a8a92588a538c2963195158c18c932ec47c948bb1c62f44a43e8914d45451912628e4a49e90f2962c44981cd0f2e616ca596a25a38c6097a7789a8bd0a64694e1a22545a8bd15335c4992e0ba1471769a88d1de0ba4b43c8912f4e32a624c47c4e953126284238e325caf) (br 73 (k 7 18 0x1152d216a304578fa29c4a48f1711c627e29d4752c574318714f41c4a492a12a204458c708f18231c4088b27a2a9291351161ae638e2a883c91507905b12e57c9a98e1425ea7a2124a91a1760aa4749493d27c474d118e3026a44a90f23a35c16c4794b12a9f8999692b23042bd352c24749e8d727e31d672e29684e92d5442a25893d0c71122a96a8c86393d1922d42f46496927e2bc4e9292c4ef) (k 8 16 0xc708f33a2c4508ae9092fa8f92a18e2ecafac60c652c23c4b8bd31c52cb384b96d2f4af14e9984a8ef10f25625d830c61122c453a66a983b8a517a27a2e45894e71860915252234244a709708e254489150c729c7b0791622e4238589151f4bb13d1272aea5831d1924e2547b10c0811725248c95954449c38a2a588588a1254b389e8331621de254a709ea98bf85b2b229c4b88f4cc730c717a0ec31c5e85892e3587307d2962a23b89a927346998732ec6306b0e6294aa8a106b2bc5e8448952aa2f4bb08f2523bc4a88917a3685d90a2322bc468a514e3bca889a8c912a544779624e8911872b28a90938c9f))) (br 163 (br 67 (k 8 18 0x4e9510e21a22f44a97614b21a5acb88578911a4ef0d115e2744891a5384e86d10212a29c2184f27a4a47789d3045a8a126c4b843c4e97b2a24544b8bb4941c44d8bb1ae59c2ed0d4b42f46890d4a45451f58c224928bd0fa5945a93511a16a4549f1921c46b88692116a2944a8712ec4bae616b5445acada6a14eb99630bd12e13d670fe0fe4584288b1222bc6489b3bc9308515e2d4589292a23244b8d709715e4589b14b15e1c44b8d70fe26c9354c2c45288914213e2f5211222748495111a12511a5aca997b26a24d4b2a21bc554b593d26a4849494911616c4d4a48aa54c4994e608279361222744d99214a2444e9291362b64d58f09689d14e2553508492156c4a91a26c9f2ece3) (k 8 18 0x508892121b4428b517223a4b51513a0f25243f86b2ba34486a5217a1ac3d8b503c8892e4288751922d5155cc4a89a8511221d4928a9a522f4484c089b2ba344648852122ec2c59507929e106968851223bcbd10d2ce4255f56c2bc5d8bd0bb17a4286d26a0ea29c428af17a5452121229648ae217a2349a92a718a5808a6a45412eca868ada3a85c89129211ab69592f4544b68acad294a662424d42bcb69830da3445393527a9485796d2be29c750d70fa29c4492905a22c4a86f0af0120de7787f344b113d23e09135c588950fa09c2988b13f12a52c488d72824f4b391aaf87192d22a3044184689112e1544195e25421e344539624f529079182a4a6a2ce4949e850a5a7797a09b322588c12da2da9e8ef1a22421544b8711361fc6b8c116b1c658c688ef4a40d82d57c3047512a6488e8810d25248689484fa1a4d8d10691127796a1335441d4a59632be1f49f2ec93)) (br 79 (k 8 17 0x10f22a22a4f44f48e98f22a2ba454aa92927a62cbb18d2b16329618c5d95764c938731350a22424d5152b65948794907b4ac4d49589693532aad89d32259cb2a7e24c524a7906b98a094b2f22aa4fd9b1262b64ac6088b29e4fc1943f94f27e968b50a58b525a4ac7b2ae5749f8932ec4d49d4f456caa9971264ac4b53d2c6424aba52898ad94b2ae1361ac5088513a294648bb1262c46045c9672e25753523a26a63cb38ef0bb1363bd6517f56c9e89e9094a54f2ae899c62560fe24c3183190e9a887864b1225c4845e8c14745a890a562922424994e2be29c4793a9e84349295d4fc8792b2b25243049596313a2d4ab93f4f46a44e95d27a24c84a269485390f2e21270fa538754ac3186492525249a2a0c91724a53513a4244842be4a4b914a5746483d1622544ea6a17aa5a1e7189e95d2560ea4b8a5ada66c5b4bd24e2b2575294cd53) (k 6 10 0xaf9210da955474b12522524747189e9095b47795f44c8a8868891922549496d17a16225c4a44b99216ca5a6a998a592121209c438d71923050f))))))
(br 142
(br 97
(k 8 17 0x524189752b22044a84a4a8ab231c4aa5a1221844289312927c27caf1c615e558ad4842bc5688918a8a89d8e325247cac8948bd276a991508f9294ac2947189324a4a4a0a1a1269087192923e56454425953485431c41d4118a8a4227eb38c90ac8af254868498c925a9094a628568c918a8ca122d44f45e90d2921f44795126a1352541d48f2ec948309512524991905b21e24eb595f2760b64fc9d823abe43c90a7a2124d5470a193f10e2929e91911e434894a49f08688f13e1f44590e11e13e5da42558948891c65a9820f224c8a84a98a12a2b457992464608ab0559822d4848a49411225145a9091828f8c559c99)
(br 157
(br 148 (k 6 12 0x12654c5592b2861532ac4b90f2d454c9f90f30454c49a2a23250c9fa5a10e23c4489f1262f44ac6489f17a24d1518a2324fd2d1dec8887895ad22d617651c2f4b52c451cc15153d) (br 132 (k 6 12 0x1432be24c5391915215258ca191947ca388a95f28e38c5284b8471c650cbd95e1764f8aa96328e38c51c719432bc51c9f25463ace27e464a4961038aa257ce314e304628bd0d3aa22245fca917a8f82a53f51d4b) (k 8 16 0x18a46ca995f2d650c938a5aa234e8f8e31431de2be3bc3b97330e2a9a515131a38c2a8d71322bc558c730428651d7b23e54863a2a25631c7792723e38c27e24c4fd4b2a55125a24e8aa82648548930890d629454893324a98969831561264b44a99226427c4991f24e5496227e31cbd8b89a92f68f9532c2a589389aa8a2368a88ab0623e51c5ccb1a2ab38304548630fa24cc68a99356bcaa91f544a2a96a48968731822e2305431de5145489695123e22a24c2a9513244c94911f126549622a2a5a82688a68c508f2c25249394b2865a8588ab304504a28a689f4b42248710abc86094312a1525858333e4b450cb88955d469c6496129231c5847d1ae3154b54452c4b8a5926304174bb8bb1832961dc93286548c99a328658cc726a8f8498c92fa28a324a898e3665c4638c93bc18a718af94343d354f519)))
(br 85 (br 169 (k 8 15 0x24e4d4429090c110a424a88b529c24c398b52b24251516930255d291452ae52c9f9752a2244718c922a27e2bc9a8ef1522ea7a1490d21044990914e31c529a21271d40de5e8934a4a893d3042944289f15e648a94844f4948549163041c44c85f11e26c0bc3444588751c53191086304630911827195e0611512a4d1122152648c115f0e654464949484930949592ce2d4718a39350fa6089109f24e4d52112c4a422c236949823446b9121f46f0a715a35c3e8d12424997a588369450f638c308c910a29c8488497a31c95) (br 163 (k 8 17 0x4b414e9f92d2f255477a4247c4a47789f14e55c8f9154f44a88a8bb21a12ab391f2eab989094923e6cc2d49aa7a254c589b13f1524842e90d16a778648b112a21a909090870d2254649090d57316727a3249097564c1a22f44490d5cc9e9164989492125a0aa52468a6a1925145e8b53bc4b45a8c126ce30952121de5d4ab8c10a6181524849752c23bd212ce30a5ecb387787196110a94a42424abb2a258548bb2a2214968c91de0fa4a44a85497a47cab92d2c421c484e359c610bd2523048f9574f5430bd12a6548f87514e1fc4f8b49212fe4f43449f12a47d8302aae64b44fd1f17a718549592425a4af93509526c9e84d92126a1545e89aae62a43f99359c9352c20cc984b425a425d49e96750d1b) (br 175 (k 7 15 0x13f11227c5e8ef292a18a1887212565790c128a5a4a5a6a4dc9389a86112726e46cac8c7324909094545a49b9932fe46c4b4428a519255d4324e94855ca48b9a364b4a5926a885a8852524dc9389a93f50ca58a88e32d25149b99316d24e64d4b5253d) (k 8 18 0x908538bb1ae9e8952ce2b42f4638a912a8f95114d2a28d915090ac2424ac8528a90b528a5849394906f1de2bc2e8c122cb12b29489512118e2541d49681497657aa212a1845ecac8730911121ccb1154244318bd0fe2d49a95a25c63a3e12e2f4609292322b48fa7aa19930649215245e884854b122b49aa3e4a42d2a4aa20b52924a53d23eab88f88752c46d9324c464b49492965fcab92d28649c24cb49352ae52c4f9272ec6544852729246c485372128a8df8ca97f0e65897508ca7e52cca92759d1f5cc2bc849510bd12a52c428c2654224db8ad06a1842ecde88906d17a4845a88527d674b49e84d4a8ae6524568ef1220bd116308acace5244d8ef484214488bd2925bc449512549ea7e29621c5e8a5a1a0f64345e93d26a4aa3e0a4af61ded3a42254a593d4dce3)))) (br 163 (br 79 (k 7 15 0x4c8c92522ec259531364f43443c85d93525a3048a9920d65652916b1823249495735652462d634f4258c58ef0ea4a44daa64983d84b2864b4688c91632b2498a515e2d43442a43589910a4f43a9822d4a70c916a8a89520c214498af1de4d45e85e9491922148492a2d434484885514e3) (k 8 17 0x2420d29a93d192152514ad12a2942545295e25c3a858c6088926a2d49e9525385a8c93bc2d4648539634b49b13d13d0aa278ef1ae0cc47c8494925ab584b0af1360bb2be20c610969593d0af3bc3bc578b50ea2245889b176b588614d430b118a2bc4b8d70330fe11c8789722c4d83f8bd18a2bc588d725225c4da86a983787112e3bc494b5ae61de3585e8ef20c1624a8a52ec304a7081112264528ad1623244589526a26a968ef26ce30c91822b4b68d126a26c2c4689de1324244844a8c129a6291f252868488d11061ac778488d11d45885486b27e3bc9b8629363443e8834a45d0c11364a4b518f2a66442943a885102162c898a3440d62644a97a18a58c4854b30468a1a14947c868951363bc891492a64349a8c11363bcb529c2d69f98f12917aa981f837aa664c9b12925c3045ad2922a459ae13609c20c86ac660cb58a585f01d4b3ad2a5ae627a62d634fc57d8f2ec93)) (k 8 18 0x9313f256a89190c909a2f4e3149212544b19291152a29594b5a44a4a491529638d7f0752525145a89110a2f49a9411de5449585e8852c64ad494f42b45391510a9384a8ad13634477864aa223c5ccc09210972c4428d1122212344a89293041626288f6445d07926a242719370c14a50d0c11364a4b513d07321a9488687323615246cb98b6608bd0c126a5a8d109527a43cef29c3465544d88f0fa44d2910917a484c522a6384a513192424408ad2e625c879ae0731265e4ba91303b8933445785918e90849992425150a91de55c448a71825253d13d2264842f4538a5192af90f151126214579de25d290992924a4a284996a26a344a489b12e2d448962292648852127193ea991f)))))
(br 154
(br 134 (k 6 16 0xbb1522643448a8a9302a09490bb1868c8488550da4b48a868868aa63c8c35645a4958bd2ae594c097524e4b4bc860448a82608b929217643d1952c2a495) (br 170 (k 0 0 0x0) (br 140 (br 97 (k 6 10 0x27c568710fa4b44b49d1211561845a8ad18a5c89516716a4c84fc8f92a15e46c998ab324908408b91322d42551f43cc1) (br 175 (k 7 23 0x2e652c7193f28635c909690872869d8d48992ac4ec718c506b95643c0914535253c9b94b1ae2ce38ca5a76308398830fa2544d89d35231c689711ae324568e314e2ac908c522a468588b51525a460860ab24853d24c5642c4c52964f4d79731ae22a15a2ec9e94e25c6b90e1ec55c53854ae24fc6491516a25c499c628612a484548930831c6cd8b92ec31c5489532450cd72ac69) (k 8 17 0xa90ae27c38c870c620c4a87792115221c27c47c8a93d485a912a649430b388b2b260521159302968648d12d22344ca2a0692c4b55c45149491f05727c459ae2e64dcc08b91372aea28e29652ae4dcc1a964546cc718470a60da2a44a95618ca5a6627e4ccb98ab26e14cd98770c652c930a1972594638951322b46ac4a8c70ee1846d18a3022643b8b927a13e31c499762b4b50b68b493e5893d2b231d150b92522b4a197518a54ae2162254604604a59ab6a49d17203110e5d4c09a24f463a2a10e38c4a9822a4c90b129668c52d731711b118218a549624f53310e13ea19ae0ba1e4548c10a72ae35c6b09514e3bd930c513a22c4f8a91de1a229c6291f1cd7313d15222a2a4ab97635c4b86092d27d4343d3b))) (k 8 17 0x43c578458af44c538970bd1261a45396a23c2744d8931ae23cbb09711629cc504c88f1362ec7792b21e0d22bc968ab2d2ac951322588a98af44c61972106286199512262b22c52d1131dc4cca39262da154488488792e2ac828a7a1361eccc8931ae23cb152444c58a5227644cc732447c938a996f1766497128e28e4ac939531561562b4c928a265511430b513a50d8128aa0811c3187359c4782193b1454ad4323e0bb11e3c8b523e4988f97121e51c4f92d0bb082514935445144e96916aa0843c8f28619224d914a4b10bd2a624c4c86b2e22d224caf92d0d69494344cd11792b22b2324ab10e27a4dca79430ef2ee27c629291921a23bc4592910629c62972a38948c508f18a64aa630caf0d70861f4418630792e63d83d94538c538c318a2bc55827cb3a8e2ee53d5310f1ae4a59d27a5880feb4989252a38948b112228e5d8a743cd12f431c6194747d21))))
(br 134 (br 172 (k 7 14 0x5491913230c5e82e92518a508dc8850551124b49397a1b4d10e32861dc538a896b2ec544c715f3144fc4fc9598e544968af0e31261d4c52845ac1a45388d2f4528a118e4b4d11431ae5aca991514315e524968bb27cb90552924b45e86914a24c2ec2ec4f2e4849869089f8a1143256214b692d454498e30830aa35c57893096234848578e314250cc509f12650ca89372ec50c5d972a38b48d7112454848af18a21e224b954c79) (k 8 18 0x688a9182182424548a517aaa8a493f25a2f4bb1430550fa2a48493f15119cab2662124f8458a92b64cc930ab1a220c24d1f2924b45448789b294bb0a692d424d497a14212d23e718972c24ac8717a50cc505d883116a19330ef0bb14e25d4327c62972a389f92b0c713e234608b950c2aca38559723451518a28e28e4fc628ef56ca48c714718f3023156b18e5259334649abe29e50c9597f2f21724ccad92b5a4aa8a18930b9534aa99d2f42e46b90f604544c08d71c6a4aa61162f48a8c510a1c63156b12618a5283e96b17623c4f89330413e5d85d91f2924ac4f2e4c3)) (br 140 (k 7 15 0x4fc618878878a95e4938a6a7e7788a89915218e2a4c11e413c4f8b494333253ca0b222a4af959163276514649510c89ae5ac5d94d2a54916d2c25343458915246d3f1333bcb1071963514bb95f2ae49c6bc6189da3e504c7185292564648c118e2a48d8608c730d3f12d2d6514164619715e4ef4f450d13) (br 158 (k 0 0 0x0) (br 132 (k 8 14 0x12d04715e35c20ca39432a65483491695824ca90fe54ca197a13e55c4b89b1862945791f0a925a9f8e221e4ecaf84b0ee54ca88a695350c554b292d5b45b4a88bd17cd10929152a29d9b92ae47c55c8f96d31c9693f1e466c4f85ead25442a44d8ab2a29b84f95326e1cd412be19234454d4118637e2ec3a90f3525e85490f47d4d11f18627c47c5e8c32a62de614ceaa2a09432bea284b8c533624c25cbd8ab2864ad532a25ac46cae97b0bb28625c558a7126a38c51868faaa08715655452a8e10a2bc558bd14a61826c6094e24c61abe6242e4c54b5211792aa50cab92b15d3125146b95f21e2ae59455d4115f50c9f54d13) (k 8 15 0x2d44e8970d22ec578931272a624c629712f463c688692ca2f4af90f4ac1261ec3593313657d4725643cef02e45fcbd1fc4d9275242be1a45e9690d6a1927236778b69452c695b2226654c6b8a9a8621e35d270d731426c479760b21de4b49597a0de54c71a9228e4cc968a9a76388a188f0da35c9d8999532acb12e42745d992ac8c714f32a5c4ae9451332d654ca892b5a40fa2e431c610d2458a193326e58430d8d1e4314588d717630e4dc62972324af60449c4695d12631449ca18d11622be49c58b1acc8688b11861ac53ca093725633b0e12e24c61cce8972c45d8c31872b25c8f218f1c44695918a514af2f435c9395314750c958a9864af64ad37195162a0a92908b195d25a49cab9432560b12d231c5a89d1de2e457877a824f94354d13)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2).1 (Nat.shiftLeft 1 97), (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2).2) :=
(br 119
(br 138 (k 8 20 0x1830b65644b44e8b11765589c97e9493d2c22e65745c9414843a4c9a6a1551062245c9492b69094112a3a48e85d45795110674a6a1d29ead615513e9487d1d24f49c91d15b13a50487a6aa988e92d58c5049493512925a70c584748913162ecab1721722ac4392d5cd472c64e43a49289127a4e55345c20c749712524d49c93d1722c62e4b793d23a5c46392926ac18518b6aea56cac8e91592aa9c93d1752923a53554c316508e92d210645c3e8951422642ed29162aa92d51d2b18b1530a656c9695658c54cb7ae626a58c83175292254ac93d2724943c89f0790d25245e5352ea5c4ac8955acb1a1ea78749770e32b64ac74aa630656ca9a9e25243c30ea986b17631caba56a485d94f2fe554358e350527) (br 113 (k 8 18 0x4d48e93910a4b4418bd13221e51c8b885212508968832c6544849af2a6578968a894f2ea5544e92723a524a515125a2f460a4a4e44b49c82bcc12c62f52521d59065452ace594c286f51ca788b987156ad8649670c22253b08921a574b29592a243d190c92c2434aa8a50894ed1d05595913a59c308894eca78308bd13b25a55a72938528bd1392ca205754d49514715d106949251872c653ca38830ab3052d1474e454c47a1e0b2174559729e8878a095529243c9e88c94927a5553922e4888b89108b13249c6490f29e22e4a5551f42f48b8af254449822a21ec5d89121e53ca393d22e4e962306244bd9410ab45cc38a49392aa2452707b3362442556913506aa097309f0a110a5254f12287ad649521) (br 88 (k 8 15 0x2949f96528e4a44a493895554a78b598128e67cbb94f4d49e91918b27654c878c18b927643ca9a562ce53c2944a967474ad95549c4ec93a324884793d0d62c28c88e89114609457a5625653ca3a1e45c14cb59532b621c518ab06b0ce5da4e5a89e8939172762aa23ca88bb2d4ab15b33a59cb29170da51c9e9722f256caa95927a94a7227a4e4c596f2a626a4e52922e0af544b394713f29e9489493516aaa8fa17a2bc95129224c112914a2549a85550f53c9e81d86331621c9494d27a9f9270872aa26a4e4a494f28e558a39694a48bab627e2e4555474ad21) (br 93 (k 8 18 0x14715125a3049390f4945c8948848915548794a232434b89470c9474959351192124e56516f18e4342511725a1e48c93a2720be4fd0d2764486088b88f24e3044893a27251c8baca21a2ac528c1225592541a4ac87915e2524f8b90c72ac2e4c985f2ca5445585855128e9d92b14a106939192d45c49d95b2ca2ac8e9472441562e4a3a5a475093a44d427c5585590f2945cc55a6a14a4d54151c53c2aca512a4d424d614fc254b891717229ab984a8530e655ab615118e2e57313e11cad90f4ad2117315651cbb90f28c2d6d788f2ee45c5f44783b28e56c4f91712d11e9d9562d653c4f97722ec384792b43d3d) (k 7 16 0x2fa11ea98bf1564ec8c9170c729e4fc8b94733256d2d2561922d4a88c10c7182969352b253d550870e64ec3589a8b215e18d9f3221062ac991162ca5c89288113243c3c8bf2ca17243c4794aac853d0f13e5189f841865424208610f24b4608b94f423c9690d3224f47483a53d21a5246090a13b4b4748792942fc8b9471832d2a98a3a769291215e27454d2527221c2253d155192284e90af2b6908ad98b3064fca324d29)))))
(br 140
(br 99 (k 6 12 0x13b25212920c2988f09123a2a9260d24f44c93a0e913e2244096a1632f641973274bb04a93a59c9c8bb0b51122743386f0be335730951760cc9fa2e0ba2662ec9519a9d95613a25a2342ea7a434b9) (br 134 (k 7 18 0xb192d24e27c94933133122264449713a4254a799a2e25d4a092725a21ca793f23e24e38d1d1d25589693f0a2234ac8e92ec3644e97e2e4244558e30b2274364a324e4745d8439591d228c4b4948bb2663a44c8b914661d630b914947d710d92824d51d2045c49a94d266264498b913f23a4b44489324e4a45d9463bb061d2274668bf0871320ee3644096a2751f17217293aee2b6504949350bb2da13a6693f1d2505331591769689f94d4e517) (k 8 15 0x9513a2d4ad83b97624c4a4998ab1762525cc558b90ba968558b95348ea760d224c5d8c11624e4474b29af13a59d610bb1652ba56c3c8cd4e46bd2d21e7189f93b33643c1f46093312a2e4bb01b11e498968bb1025dc9c90f0f22e4e327d3515d1924944a9752825648f9351254ec60cac93b12a5d492ac612a2b22ec94a92594a08ae8d919a31623cb50e31762bc770c91765c4954f42e4578771261c6b88b11769aa6612a564589351762ee2e45d9632b24fd4d13f2e211e38c3b8ae97299a7a1762ac1dc4f85597671a76968968bb18222c4f8578b527a334968608b527c9f88b2ac2c4b94e517)))
(br 147
(br 169 (k 8 16 0x9917a21c559151394a443c2048689f97e31c3bae60d91bcc78588691821dc874ac1b21bc3b85b5cc4352b1562bb061922acc69390530b623c438488bd4fc5a4aa90d182545393642a261c554bd2ee9d94f09f256264558b14d51509a8b54e461cb28c9272aaa52ad8d5987132274159492ce2c46386398713a9d84c86695632e4389a8508b1615b92a210e3646390d0c22e6555b92a248a7211211e21ca888b2ca6084a93211632c4488f1021944a96219a1e4a5474304a8879132274528a118e64827250a421222549a89914a5ea1e718cd8bf17a5f43b8e31964ad33) (br 157 (k 8 16 0x43ca8955176644d48710c90b6204ab1323a43a4aa87713a32cad9335842945d9c623a21e10e5da522fa4a41d8bb2ac19c428911b25c82443c91535e508bb14a12a559c65e85c8ab12a524b383a4d19764a53f08f0d6584b98a49610d65e57517d19a5549d2ce9a93e19f3245d88f9160fa334b393e0ce3244f8bb2e4364588e92aa22c2993f35655c21c4589f08e1625089d33aadac29589992b30638c1ec3b88b16c2945549c91e2661e4a88b519a3a44e88f1924f88b07906660ae62acc7) (br 187 (k 7 15 0xa51763a45889f554648b99511211d22445e94d21aaaa6a21a2e459d4d22a968ba8bcb860cd4345c8792ce4d458a5a1215657317e9c8a885e89113a545551c30de2fc2f5734e48d12125a5447189490d2b265cba9554e47108a82b95b192588aa9512e63a4ab90f1625da6a5056b1672b22b29c9692821d247c9a88f13e5ac4a46089d11e20c279b756d9b0bb0ded785c8b109d1c4a48ac9250c721a6097ab989c8bd2fd33) (br 181 (k 8 15 0x30a5941225598718729ec19a31612ba3a45eae65d89497d3220bb252638cb13ea699229a5645897d474324c18479762c456d4d23a454a8a5a43caa88f87d12a5d4529671722fc878a88bf252aa82f4948ab14a90866cb983327c529d25d848410cbf5cc59c45ab632cb14d4364588bf09f09f2e46c89d5f4455610832fa2a25d8e913a638cb5042745a91521a2e655cadb3623e59c5887491f2ce9094118f2e65e469caeac22822256731cc915117a5045f9675fd33) (k 8 18 0x1351c65d4ac9650d90ce968b2ae615617a5cc359352524388f0790ae2545a88f10e28c772ec5ecb397d27e3a4c916917d274588b928266c5057318e30e2c45f8c75442e4d912d1b22645e89f8588bb5344c8bf28c11ca894d13a2724d4a6a1a43ab62ca4744e935282146588d918eb3a562c2524868509252f4274379562722ecb08448bb2ac1acb98ee63d571351925fc564cd97f192334c71351922ecbf83b8890462743d81f05609c2182f09e23cc75cd4f10d37eb38304bb17e59c3194d4ad33)))))
(br 154
(br 49 (br 93 (k 6 13 0x4a85f43c2ac8a90f07133643c9f51c60c66da34fc12a28c5c877252298238571ac638558b125a4f4e34ec38c529291722749e8c70e91222945c89d66c5889f09529e60ca393d2f2434748e316255a6630e43d2b) (k 8 15 0x4f9172a651c9581a49f17e2550f18212a45c4f9472aa9f860c879612aab59672569685286b3362545f85f8952ce17e2552d2821b54716d18295a662aa5049690f2ce04632c68c6597aa78a696129e51d3f12930653c4fca88cb2cea38b7a1ea986b1392d25f4a98b9122584584969472a64aa762aa474b68e91394ec8f88f89d0da4f56728e4b52b1872768b8348af192102478ab4ccb109f09719227d211725044e86484512a6ec5c9c721a968969411722de51d1f1821828789089f1814b48a97aa789694f14129a53c58b3625a544a7ae20ab08ea790d171292434b6ad25054712129e2c451db34e5330ab27212a14a2544ba8e8789d22a2ce282a38b3a7299aa62ce18e6484c9671724f88aa3a28e5c43053922ab495515512e23cb38b914f4cd2d4ece3)) (br 56 (k 8 17 0x4b4348872764a42548e8770da1e46397a20c528b087488331c8688f2444083d88f22e20c2444086d2ac4ec3b9465c86393922e1b49484aa5a6485d87d21e32c4a91d0148aa2948e8c22564ccad8cb12a4852d2a20d23a4878cb12921e4744c97a12c3384a9025a89685c84b11e2649691756c2e4bd1e445c95881334b11532522c445c4f88f1162546389488f18e2546d21a9683988b22e25c408e918e908a992118e4892616256c3245c8a512a27215625c328870d627d7911e3690d4b49e83785523a43c34843c2089f22c5d8588f25ca4211625a154308791065293d10243c45c40962669c611625a948790bf19a1e4911170a327c868c72e445c1c90d0da31c4f8b12649d) (br 42 (br 88 (k 8 18 0x25a5c88f12911f2ce5850f2da9091d10f23a0ab1f46586b1b447c9f86b21c54cbe894af61a45c896ada4752b17b2aa4849c9772768b9160590592344888b1c643c32a721e4b084991521e30490a5216a2ace910f10212c38c6b146244cb12e05922a5588b2c23a4bf09109f8671f4be92d2829c92b21e5c97a21e21c5a97d2a223e8a9550e31750826445d56754ca490f1535540e4ba95521e1f4d48695f53925a1221a42748792610e24ca68361268b84e91525a244aa87d2acc908f2764fc9986b2aa1924752d3a495) (k 7 14 0x244468a517a1dc648308bd22a324c892a1722ac1e45196a294544aa9221222e5153a4608be8e92aa43c4aa7a18e23c3488122a0e9151554a0a1a31c9104a9670b24346587711e4f84a88f2a6554c386f2bcc107711a1cc638951822443e8af3249316116a12452852aa2554608cd03714624c5d87d2aa32c2ec8a93e25a4fc8a8a51765543598e649291724e85549516713a528c717611a4a447941156274879821161a45588aa7a3045289d2e4e3)) (k 8 18 0x878929560c25285290f2aa2f53d0c12545186086515122a3048111504e17c47cd28c20f2488c11291ac8b0c38c92562f8531963683e8e9082324608a5254b103994645c4b86518e184578bd102102194479621621844795d1d2528408bd0bd4346392208f22e5888695e609263223248791d1723522ac1e4b1058ace1f48f8c11565c91d48456c478af1562545e899454e312514a0fa32c10e3e8e322cb11d2668518a522e31c6089916232c2444c86b20c5c88a90d2fc9d))))
(br 168 (br 56 (k 8 17 0x9d89d2664a47489515513a2b628474aa62aa1ac5da8e22c4ec8e92d08123aa98d69532fa1022c4be9534ec9d2552b0bb2e620c4e8510c6264aa8d393f4ec20c558b8aba272334649714ed2d2a613211f176d39614eca9a562b29486693d1564a52531c264ad9550d92b2959252a62d25652911d30623e9589591f5f4a09552529c869d733064a4c78ab0bb2b661cb19592822752b4b4334ba8be92d1b25a4d789c95626495252495334344245d8cd1b2284334254a51722ec9289985d97254c358e319a3657118c212474aa95b172494a397638c668b12ac51c9692b1024343b9692824946690e29e51cae90d30e14aaa93f4a521) (k 8 15 0x5d94f23a364948950748a52aa949610432e61bc87aa60d620d4705fab65846086cd5b54ca397122cc185887d2762844cc4f858902185532552b14108123e584b494151c4a89ea7e22a4a49e90f54c5548f92956c2245049291523e2ec9f90230618c929152e44fd294ac51c4f8772824a49e8b095d2565f4952d21764ac2ac9f0ee5a5254cd211251724e48a8cd08b2424fc9589f1262ec3582f86b11e3a57309c13d272485552948a8cd1324a84893d1122e44e98213e1065d89d2acc70891d22722ec719222645c84389f2722e44c9291262ec3296513914226495304254329791322e4d90b92b24a4a79332750d)) (k 8 19 0x51c294458b92ca23cc296f156ad93b155122304ad8a51725946393d1762c52b12b22e294c29650ca5a52913b4742e4b88ab19a2b65a486aea1922c46097319a574b48c89612b21e4368cd1825744493d5d4950953062ac8697329a504c6aca35a5c4ae99921a274a094a99828c5f95b0ca5954112a23e1726b4a0aca2553d0bb23a4f5391650ca94a121764f45c96112a60ca98518811725ea1e2725a45891d30e43c9e89e91d06123ab99872d243c95b0a1462bc948c119a4ac5c89e9411562e57521453c9995318713345c5d9831561562ec29aeaa08a993943ca517722e54c19d392d653c87aaa9084ecb1953554c397313b1724a53915b4f454c9e94723e27c61c4f97d2de4e42997112a54d554ac53cb988794f4f4aa8a789f2b622caa92b4e52108f13a2ac668b931d15))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2).2 (Nat.shiftLeft 1 97)) :=
(br 94
(br 147
(br 157 (k 7 17 0x4748785d90f4a41f4488d910e32c3b8bb0ca1ac9f0f60d91761dc3593ec389511f0ae2ec2f83b17e5585c8872a631c4f8ab18c26a588468ef29c4c8a113926a0f4408432ba2ec17c2186f176b994b25a518528872be1de5883888d08e61c9694631c60c5094e3d82ec429925245c93911261c21c509671469683e84494e214468a1304ab38c504ab9592a6634bf94909115654d3909514e2045596a15629cae89530533) (k 8 18 0x5545a89483b17215c3f9b22564a4a09974544a46c8c127e1bca58c66ac538658c14cc8985c93f0ae5044d4a08c74545e48692912908e3326586b56ca317618c0aa2d49695d4d4448b944d5f15514e2c453c3185d13e4d499a2a1421c45c8d114a254998a74e4224ba8a32ba4d45c8beab62141d44f8b926a8a8429154a46b9162d45242448688b112194ae9354e41f42b88909a1bcc923a0ba15c3f92913e0eccb8c6272999824fc27cb385d8aa8bb11c5f94611a454969c622a59cba93f0c635cb98a70a322a22c4e56733671aa625a13ead92116aa5abe23a2d48a8a72b64a44d46091d2ba2d4ad92d08725a53c4aa2ab99530d716a305335acab))
(br 119
(br 139 (k 7 15 0x2264ac4e48a98754c608499292a68688a95b0c924a4a4ad8932149a9390fe244e317213d28e20d292c615b27ca38b12767189a9412721b2a5a1a5d8969392a655424cad953252868b1172454af1151124941f42a935272424932964b44188a93d1762545889138cab) (br 85 (k 7 17 0xfa474494aa9592b64d4b48b4a522e4af1420c6244d68b515e4f4ad9294e4a58928b4a523a50918232e15c4f8a71c601916a3a49f56c8ea5a17e4749c8bb25a28c5896b0e91462ec4996737620cb5a7a56c4e45d88316294a7e14e31cbe9291624e45549294b23aa981ec4291d12a27d2d38d3b) (br 157 (k 7 18 0x58c538970e954c5f8578b11591d22c43586f15ec193f27227a3649f9392aaa98c14a44e4318e917e4f4138bb2e658c6089531c60cb918535e4a4cd9732f256c2549e90a1b4214215550fa538c714230423a4f9732ec578b39410af2928e9592529c8a38852e250427d2552ce3) (br 79 (k 7 19 0x1f4c28631245d8a71421b2305252a62ce54d1d15b15b52c25496a3a494e32c24248a87187b12d4542d9721c612c38d6b15554d290d90a34b49288a92d125424418c14a44a4968991c63644885b2e459c929531254d44896b17130e424748c113d56cb58834a408e4b43d95f0ee5185b2e54f296878518b917b4a45891d14125216c4b8b92964255344c44c4e4ab90f22a29c2d8630aea994709694a4d48a8a12e52b) (k 8 15 0x12d1124e43f90d2be52c60c3c96b2522d66086d20c4a4a585b0da3589f93524a364968af88313963c96a5210652c968a594e8689695b31e7194621a38c2d49a88d0f62c4a992b52caf16b2562548a895a5222a29d7318123a62cb992b54cbf1732524249288993927a4a53f22a2b64943293927a38c5544d4baabe2847494e8784192d23a4349286712910d4749290a10243cb50650ea3444a8a11253267188a9752de5cc5a93925a58c4b4e343ca3058a5258c2d42b8a5146869761d24548e92d2d633269cb796127a4549296b20caf51c93)))))
(br 154
(br 90 (k 6 13 0x29643c968c10b12e2a495d09126612254c3918223a23a54c24b4286a721822952919925a4a43c8a52ba7488993312a22620c3c895344638911024546044f995226254248650824744096238899) (br 96 (k 7 16 0x2aa47c968992f22ec9e87525223a5044689914123a54c94a1a49894a2e0fa1e48788d1161320aa234952bc5d84c8810932543f81e84b1161d4af0ca35d530412929496231c434948688470b2254bb1624f84588d2521a25e5211491222043a8652525883a88111a4a44f90655838ca991d4e44f4bc9952ae52c2c4559794e5490879471029088327a27d290ab1061f4438e31fca7) (br 138 (k 8 21 0x15b2ba61ca483c97e22c1732c451cbb90f0f2298afab62fcb0972525750490f227299849a1e45cbea4223a254164b112223a23ab7893106585490593242bc308ab1461042a90f23a5246488b11a264e30b10e32a6a48992042ac164b79461532e64cd392b661cb107b1331925598722e4b47f15322e4cc5193b1322bc559c65c8418991722acc759c63c38c3599f2f6b38b991d10217271aea2be15e5f4a9ace2449490e61c28cb386b14e5243197e4f44f41e8539262ea24d6b14917e4f53b43c2a6324b88b21ac9ea6627a8baf219247466c6255d2b65a4a4a7627238cbb92b45c28d4747c22cbe848849102639610af2923252907111a2fc1fc832e4d7) (br 150 (k 8 18 0x124688a50713a42ee949331c6648c788b18e4cc8b90d17251c45c9983a8a5252605470d114e7188b9723d8908630e21fc5c93b3224344c8e9021252104b08651326f43912a2e218c5390d1d22547527c32c718812ce58415cc988b17643caa85d9551261bc339bd11614ce31f451cad87d1161d4879672e4b11a11625843a8c7474790e914e1d4638538ab12e5c8539321ae44c1e4558b95843a8358a72aa6048e8538a313e22c614d899137aada722ce204b938cb10b696212620c4c86b34ac88d295d48427c6491728e7483a9ae2da1d4648e9132aa9134a46d) (br 156 (k 8 15 0xca474528fa31c4688e99109a754c087534a6889911f1461345397214e14e23e6ac518523a87d132185a116d11a1f45c91317e9484386311629cd983d0e256c0ca67c878fa2fd290538e327c8f9172e4b111716d0fe1849f8ad9531e47d23a1292aa2ac7d30247471094a7e2bc5e4499470ea2548b8f2688c918e09a12453817c8b2c44b89491a1d45f4b889481f2e2ce96d1532b657c4716745c8f8f25ca4223a5bcaf91722631c4348fa664ec47c3a88b08fa2e57d0d11f27663b4254c5c818c8f93b25614c8b8a58af0f25cccca6644cb92c491) (k 8 14 0x22e0ea20c5f0ab5c447c459ae2fa87972133252a99170bb1c49e8b93a438c4b8931462ac2899237a324408e914a3024cd2917114f11c7497214f23aa3abe31c32432452a522e41943a8b921e4741720f4ad93e7188e2da3243e8b923a74aa63424fcbc8e316252c4a471aaa2e42e471a8e8b8f20526941e81e9a50925888b8d5917344790da32a5548f8409ae2ec8e9d22a631c558e3324610472aa2c4a987d23e1ae47c5849989f31cc90af94b1f41a8d721e16228d1f2e491))))))
(br 90 (k 0 0 0x0) (br 175 (br 70 (k 8 16 0x4fc2e54707b1025bca396118e9585589092b51c6ca3a15323a4acd922e8688690f38c5744f5211591469c8a393b07d2425648ba722489f8e92524e4a993d1224ec8e9562561b24ad47156272949174344acb18c132654c9498e38d5515b2a658453cb58aa93d22e505534842ea68cb39092725a4b9aa6644a39614744ec8b88328e58429c418bf2e4408c74ad151171224ac6b8b92ea5544a85d9293045545891d13b4ac4a8a99828781f46caa65a4a386b89f10231d2b29e27654d2945585) (k 8 15 0x62cb090d2aa50460cb99171264352d18b30224cc19554a42fc2b88693e45c948658812e620c868ab24d6b17522e4e45bcc48c1524b994127a4756314d0935d4b497b12d2425d49c97b306ad8ba93d22a2c4a0ac627227a969732ce27a69cc5a421d26245ed933062e440a8e87a9e1b21c6948518b122a5246ad210c624c40a1e475530e3172344b395b2822b62e5211092ea614a095554c8ea2621a664498ab2ce60c5749e8bb2b68985d8ab45c63831c559494e4898b3a5a8e86c8a70d917624c639870d94b489b4a56c6549e92a4e52152c4544f52918e4344a46889516232c318d722a29d532e644c4a44a4bb12e31c8a8a08bb20d1712921a20c4f86351d2b)) (k 7 15 0x2ac4742d879192609390c127a31c55b6a13e364a68ca27647c4e4a39565c8998e3172564908a597323a4cc8ba728685389f0b94242acc118d2f24f48e90f256908438bf146564909611828690a1c62662a93d05a584ae95909f21a43c9998227a9090911717631d391564a8ae871a1e50447cad95d1d236495a4221a19ca58c71562524acb98ab4ecad9b94e55510d0d71724297112a2262c44a8ab3044ac948a712a47c60a1e1562545c9294e585))))))
(br 100
(br 139
(br 119 (k 7 15 0x9a8c114d12a4d49594712b2b69e93b2ec23c5c95e05d3265cc4fa763a4ab1134a4554ab8d92de51c9e92b2a626a948899729c8b08af11313a5c8a09732ac2a62bd3d2ea95823ca99850d61822ec55aaa9ea52848478bb096584328b904f96b274832a62ac27ca98b91565cd471350662c44eab62d627a44c9d92d274be9533654b1892d266c9a97305d9ab15e49ab61b25acc189e97251cb98ab52d21) (br 140 (k 7 18 0x154438e91224f9410e32265c8af1762c42bc668d71626086086b1261264a5771761a41a4ab8b9154228188c12c52d0e313317258a7225255cd10af09b15eba8d11d4334b694d25a36419a5c53d14d2ee968d95d48509d29631c4e46c91e4d48f89693929255caf89709d1c623e65ade29a245612c45749685d89127e274448e927c589564a84a46c99a27a2e4668d952c2ba2e4bb93d276114b893e2ee63a5a34525) (br 154 (br 137 (k 6 10 0x2e4588bb17318e2e44ea9a29a485610c112d2c25a49d0550c1624bb56c2bc5c8bb0c73044e8cd4f456c9595f27a555290cb18e2ec9c93d1826bce3) (k 8 18 0x51cad9572ce35c4989e92117611e559c615638c4e89314ab98c38a593a28e55cae94b14b2749c97213a21c4f88f1265791a19319a9986312659c484ce9391567194b13922a484a59a212138c48961254b10be8671c65d52125a296296ae93d2754114109f94737e4e9293361acab8bb16114d4b44f495a965885c8c72fa574aba82998608bb12e2ac588a384fb122ce5895f5ac2fa01cc9ace5554b24c574a695716d2d25348f97d22a57c9e9575acaa9c62961cc668a088311e558c10d72c42e46683c8cb0c2334b11c5736045cc47c4a9672722b627c9cb364f4d794933e1830a65c8c15cd330e916213e13e38caaad65edaf30e1c6274998c7182b9aae57c5a4b38cb1832e62c4b7ab61762c44e8b7aaa9ea96bb89993d22a1490e29c9af22a266274468b9182b99572aa28e67ca69552ae969c61c61c62ec9c9722bc1cc748c117211e2ec8a9890e64f956be843860cb3a663065e55b1d29693d5853b)) (k 8 17 0x30e4f48994b1c61c65282388310e44c9d0aea2a13a5297219635c4b9620792263a49d0752e44a4d392126662c6595317235cb893e23caf0b92ae32c5788310a16c5d8ce8e32e2272abb5e52c18c3343fa661227195d2ac52c958a59721322244e9411265598e35e52c23c4e95e1c62ecb91dc27c3a89d13329658c9689d2c44683989d2ec9505c9c61fc3b8952561723043593f6bc4f4ab95b27e51c830c725c0aa51c4286738c38c9518e5585d95b30651c1fd5352d7b26c24c4a9631151153121823644d485530a51722c45589f2c654d4b1292e654c58ca992e31c18cbb4ac2c4a694b2ba554a98399b2454a386896322616251d5536a6148aa5218221c4b8b109518e27c399132ed2b2343345c85ca2608e4f49495d54c5589c8b12263348a88a9550e62145587f2b69694938c0aa5049f93931225d5325658c5ac669c66384989f14a4b46388a95638c9526d5f))))
(br 85
(br 119 (k 8 17 0x4f4848e94a49c91d127122474274a394b14cb10230b126a4fc4492951c1044389aad651d5b14123a2c53b12925a4ed930b123aa99260be51c2093b1d231c3f84f8e917e31ca08592b657cb79652423984893914754c8c93b13a3049396252d731552c24d4c997325213a4a4c9973424544c090929e4644e9292e69f85f92949c57ca383d94724a4e88c92525a49d7352c830a598327a4942e9292425248506327a2c4c108524a27c4393912a474911251624e8bf94709314b464a991d59c9e83d88513e464449512a61128e92a2524744e9629d83d91d10a2446889c8912c413aa892a2a252c1b41b4870fe6088513aa992149ce3) (br 99 (k 8 16 0xc492d2964fc5d9292a22a25c4aaaba24e378b28b3a6a65c3345056149c1ae1f91f5b447cb38a4951282b685d91523ec58a08b091f5b44549b11529ac5b6a2a8348730664ba6622a4fcb28cc9a70fe53cae8389a763cb2a3e0e95044f96508924e594bf03335d331211494cc4d4668e9454735cc4844494f12a35c4d9261d25449f8948d72aa4552709a89322a53c1646b96d1d253d5d4cc9f9291544d49eb1226a4b97354c5948e9532e64a44d48a93f2522e614d5329693abe13306f23e5f89f2a64642fae60ed3b) (br 104 (k 7 19 0x14624c5549486123e4cc494999792ae56cb694f2aa5244cc670c24ed151670bb0fe27c4a94f4552d1671c62d220ca31421424a8bf0e32ce9689982d25a4eca089f4549d49c47c518e31761fcbc8591721d46948a92d14a308990af87b28ca99410ae2fc24c950b12664a4418bf12a9685f89505a47d15275350b127e26a5b4af8c089524a9693a8c909) (k 8 16 0x550920ea4b8732a64fc1629f8730ea19c9111f27e6684cc7d23e4e8a391d2762c428c274419c6b387184e19a5f53f1550da4fc4788a8ea10c518cd1c6275530c44b406d1d49738c9f8910631c65d8b60aa2ec3393f07308215c168690fa54c9d24c4cc4895f29654c2445b12616224c5515f0e30d75455327e938939330ce12e588e31264da422521c44783887d0da3182449b05e4ec7314607d4cc318a32e63f8519551d223c6097620c4ec9482a86d0fe2544c8b13342651538c65c8c8cd10e2a24a4938cd2a621c470e60fa21c5190619a2443986747d0e62ec2c8d24a93a2f610a7195f1062a254c4d8fe5cc9a8ba95322a35c4795d2a222a53ca38914d5330a4889272ad88a8948b154d3317693a420570e610c3697314711e1c4a318b2e623d332c44ccaa8afa3249cc497328e4e8a5887276154a38630e64ccbb4fc9f))))
(br 163
(br 92 (k 7 15 0x1bc4b90f2e620c5193d16307e5889088d2c6524489c63561ec5193d1622ec319630b38ef29456d972c6574e357ca985190f2665cc1b466921179494488a138d7110f1c64244e8bc9931d243c959534d458ca9a2a4cc335254a4224719321763bc6b8af2c628c9583d9732662ec164ab929142494e327d3b) (k 8 17 0xd12da2544d84f9064cc9a89a9b313e2fca48451a256c3fa4a0a628cb196b09524d6f0a313622a26c51a6a4fc498ef1351a2928ad8ef13625449b06265530358892ec5788313d1d21f43045da424984b96d14f2dab49510c143d5312d4cc3347499524ab18528b10aa92d22a588bf57c2fcc8921272455353442ee27c588af0af60c9313d1d2555533bd2913b1a24d4668ad8950e212a6889b4b421c668970f29083344bab69483c83c92626c8f8911b26583a95111a26ca315523e5ec9c85d42c86b2a21ec36af2234aa84a90f08e1ec3592511a4e93e15b2e62f6c586d14221421c912aa5043d93e9089084f89689d242baa6a6881ec5124a24a2beb58c62b69483397312a244238b98f660c9e8634ec419de5d8338911352ba47ca489d2ec508ef304e3))
(br 157 (br 99 (k 7 16 0x4c8a523e11e35c8f94b0ba4b8bf0d62aa254959732962fc9991f14b1d225499973274bb08d26a4644a99b06618c399332e60360fc1986726616c3d82c95518d4b1633a44d49291913d29611e31873142998bb1ae3a4b927c608778330ee30493) (br 119 (k 7 13 0x9d25211d26a274e32523595b13523a11e9c9262522c48c8730e356c488892e4608b08b90e623c5acbd9352ee26a0fc4b4630e6af97338c9489e92d17f09e0f85b09d13e0cc6c82d9c6b994b1ec4d44e97d15b14a27c29a5216c199265d8a98932bc54cbf) (br 104 (k 6 11 0x11a2962346b10e23e4a8bf15b24e57c25460c2a93a1628c8a0a4e718368bf10a27d294b44cc8f8b906d1722948ca5a4a5390630552e44982755b2660e22644a926a99291c608647c5d8e312927d274544a509) (k 8 18 0x9391925223254c9987333448838cb69330b21949d1224549499607d122318470e21e48f08f0e656c1f83983c87327a4cd5b21e4e8d49710770c6164468a3132b383c84f1623e9c65c8a593d14b2325f49493d5b428c8e855454488ad95122a28cc894b252ce8a88b127aaa8489d25d8658359530b91969993a2ec4995e26654c9498223a14a2bead8498a313ab99632ec2944e9b226a54cb39514cc6449aa529f8588588b910c468d90e61ac3183e8e90e64a45c9769582a9512aa2a218897161244454a891f2aa244cb1ae2aa3a42c55b27a4cc5548fafa4e48a84e88d0c62b6ce91523e16ce32ec38c4e86713e35c2744f9766085d87b1465f8a98b08cb2a6498a31612a616254c8c91d54459ca897d2a69993e9f85889f05e10c27c5183198310e5d91f12d0fa59c8f9534d49d4ac95)))) (br 79 (br 169 (k 7 15 0x57c5196713218c4544c8912244a42b87f12927a264a30f618c9993a21e4cc4cc9091359c1bcc395f1351ec7d0a5284e304d8e30fe6c8719de0f21fc9711d226274c78cb1c649c3fabe45423c398478939463bc6589b56c3f8af963122274879c6438bc9852da454aa8449151424b89d13912e294aa86d3bc6c86ca664fd292c43649584d90e4cc23d29142264c113513a234439131361623644ea6624caf) (k 8 18 0xa493f23211e9383983990e28c318b986323d6109e8431366aca7ac624c7792127e49c4ad134a42aaba8e92963bc4494906b56c9e89e8732262344553527e46493afa1a31de5cd6107b29643cb996b21cb191e2562321fca8ac62848794f24e1ccc9862c9597111e3d99b12707d13126949760e612a588831261264d49089e90919a284a8a26949821461fcb183f8632c420c4e93f0832d626c3988956c3f8a7ac6948239632e628c1ec3e88f25666c23ca32e618d352ec20c878bb07b28c3185d94f58d152e45f4358830bb5cc498c131c4f466d351352c64745ca961763444289523a352474668a88cd2e45da6a1a22965d8b92c62124f5292e2a7a2631ce3)) (k 4 7 0x9d1a24a408f48499962608ef0971a252caf))))))
(br 139
(br 119 (k 6 12 0xa38b51472722a6949731564d4a0a2a52c38ca5a4227225c9087922a1c6484b916a2a64a45c93d1162d4898932bc38c9093d22a24cbb36454c9e92b2c644c2aca9a96484c1) (br 140 (k 7 16 0x1965bc368304e32825bc8113b2964fcd107929632c32d390c25d4b48d9182102488d71571824a4458812d21b2e08d11d5651612764e4584949135349e96a23e344af8971822ec38cab065a720c14e4b3a7ab796125461caf94b13f26652d9d16a47c6648f93b1571571829995f22671a722822ac6693f2264b4af93935d35) (br 154 (k 8 15 0x16f2c22bc5c87b12b2ae4e5af14727a10251c66ada4ecab13912d6044b4cd2764b8b49210b92f24f5812ee6644fa961ae2724ac47a3e32c1ac4b88f0d727eb799918232d335cc22c4889d1362d46b8cb1760d235c74ac235257cad88b4a49314b33a3a42e4d727e3329c8c994b2de1d4999765544ad3d2528986583c89713617264cd118232cada5a47c4b45d4b0a6690957065332304156524cd17255c658c14ec459134e432c2acc15542ae4e55f2ece3) (k 8 16 0x2265844987317254c608968b918224cd712913d2528988f0e629623c932ec558669212ca4544a49093915e2e4559162aa38c9088a8af32c951651651949089514a554d111512922a51c0e6244409266591313d2da5348a976908a59132ae35c8a8974ad5f2345bc5d8c117225689865aa62c655c5d8a4a727188986bac22aa4ac4e49088b4a440850a2aa986593915b12a4f89138c5c8660e628e56caf92d38c9986b93f272484a38e3129242b48b693d0fe32c9c8d74b4cd08b1c627ebd88130423c3a97237854c6090219a478b952c304378631c64b42e53308f09a2846b8c12044a95625c9b))))
(br 85
(br 119 (k 7 12 0x2965791d3321b447494a7e49c464a59272d44e8b59390af316284b4955252a98c58a12aa4e9274544e45394b11226c55c9e9294ec1643a89c85d4d444a4e0b204d1d5552a22044f92954cc115527230448848a4e2a24e43e8e947449c9c91d18cbf) (br 104 (k 8 16 0x2c92d2521044a427c6911f4744796a12d4e45d4b0a3a23ccd09919a4e82491f2ea48456c5e5752922ae22d4f096a76b68954e45e44fc9da3e5d84e8b50b54e4a4aaa22a6949f95723e16a335494745512d0e2254b68a393314625a524c38c28a8a589f2d654c9988f87d51ccd1bb0a65d45e48f976554a593a3189691f2666ecad8bb2be3f88a96713e29c7187f0e21c6a58631731c64553b08e99a27c8a88e83a86d0a3484a49c6ba8b513a4fd5313b26a4fc5d95308e27c948635ac5fc9c9534cd2713f28e12638d1d17230e4fc148391764746106728e47451c7191d06727e1a8650fc5099a2748d04d49d96a1b4bb11f47438cad93325a22c3689516a0da49cb294b1762d55f4e519) (k 8 16 0x23c488b911559cd78a717349c5d4a9a664744b45248a871936b3a8e07328e998adaa60ea0c454c6313611e25c48a662a26dca98e6669ae26651c539292aa5cc399822ec4cc3986d06323a52cbe9272e652457c5cc49cd756ca39462b64b48ca666689995b14e5cc399822ed3f05525a224608591332d24a4af8930bf1ae24d471822ec8ea6a2662a26b98712726a8e8bb45426aa989991d2725aca38518674549699a5541fc224aa88e23cc11764f8ad94723a2b65aca38ea28e1cc51a2a2aa4fc5554703113f0e22347323eb997e1125548f9473048b4844842388d24e0ec3184ccb795f28e1cd3923217622c57899454968339190d24e84d93513f12211c8f94722c5d89987324e22c5d92d1a431831915266224af484bf1c627c95)))
(br 73 (k 8 16 0x5a9611ae43ca387f25a38c464aa93a14625a4089d22a27a948a983393a4a437a7e4f84a8d72662d24746b90f12a4084d54b2b613e2555338c38c8a95521e21e2846c91527c40a529088f89c87a2345249e9331c629c7311e2048c89d13313a4b48c99525213a464565294fc9f04889f09f11e2ca6a0e62049a87f11a4aa426084789d25218c2049f98b2aa27e4e8a113623c9f2ec2ec23c4745d0ca3c85d93a07329625c7913a2ec6316a0a613aa984e86f27214d5f17623c7f03988f4844856d0f20c65345d93b2d216494a6a2748d0369491b213abe8bb2529d8b5464d113f2c654c898e312110244c9fae62524848a89f13a19c6f12125c4a49f86f4ec5cc9095b0662526889d2ecef) (br 79 (br 163 (k 8 15 0x5c89724254c4ac9689d0f662c949631962522a621caa9150ea90aa23f86b87f07d13a1fcb98d721c3a83889917221e94aa69a84c92922a1761244e8949726c9de2525eca58ef1722522e47f1ae1a247477ac62d65b4bf8ef28262c9594b10e1363350f12ea98c622a2e64d44b9024ec5445d89b1ae5c95316d25625ca892d4a53305b49da5a604998692423c89d03e8871393225a55b4b49089d12a6881f55b16d59ccd0b493912a4a52d19a2e43349486694d4d52126c1e4b68911352542446c9762e466aa22b61c45c8950af1162aa4ec7912a6889d3bce3) (br 157 (k 8 16 0x3317254c4b90f06b2c243c4fd2906b3344d4b911c2e46b8d12bc4d46b88715e34435b5613a23c2e86d0d611e4fc35b6652c3d97617607b25d290bb2e4a989f8a58475844d5292a621a662660f45d95b1821ac4a86c8ba9152cea99290951821ac3330e0f68786f49c5f4998b994934659c7b1735fc4a84a9610e51915522a4a44786c9762e4711cc35c9f94b1a2232232125631724cc39976318bd92923a4cc56cab9292be5d4a891d3341946699523a1e4a483495b08a334ab9330b92f22da6bcab933334674ab9768c86692d47494a6a689c61724a4aa92b24e4741f4aa8d90d249c9489d12a56cd116a304ef) (br 169 (k 8 16 0x1121c44d49484b0de26a224a332c1c4731de27226494915115252252cba4e43c3bc908959394d48e8c109d4f457c9e9554a51302a9213340ccb998207e334898b926c878d11cc52c631fc5349e8a8ada64cc38478cd1ae364658870b91b266cc388e9380cc3aa4211c4f5294fc8784a8305271fc3888782f0de4789e9551421729389e9554fc879363982be4d99a27e224c797330468a26ad8608d92522e4a68134328b523c3ea6a2a2364608fe1d24d94e0cd23a5544a8b92a2908d11de0cd48477890a965450f38c35c4791535e54458c958750e6504be9022423449e93552c0c653d3525d33) (k 8 16 0xe587b2d64f465c9e8b511e56c204b49212ec68ac226a24e6b86ba7a2ecb91692c6544544aa92d49ccb9572569485ec8796327e9491511514b2562748716332649c335131132563bc5287f22ae5a522585c8b192b4a433065071344668890cd0ea204938d603644c438752ec7b28c3346099714f56c9f8bb1a201714e5c85ca4e43c9f8a88d723a554585212ce5249fad619a08c4649394e2ec7b5cc0c4959a31276cc3d9463989f86598f252898aa90f2922945c92d22a0ca9f88f1de52d633262562523a4aa99d1721fc2753f29eb18733265d8c61de4e4b39490ef1a24754b17923a554668475352f6504a79a24f4ab8ef44ce3)))) (br 157 (k 8 19 0x58c544b089d28eb986f23e33a59c54c53ae625ccd15314e18cbf18208d1b2a99610730d618c4691f6744a48a97525a5844b4b08e232655cba8af19354c4a4bc9550f25f43a8bb2c238a6a2524aca69352355b0d910f4a4b08632c62ec691352fa4e48e9732c61d5193445848a8d92c614e304688d90bf0af1d44886587311a538a618d5325413c538a587513a51c5d95e25c3484b55b0cd4644651d15b2ce464554529271b28e8961271cc358ea2ecd138c52c608a71162fcef13317618c7186f099aa65f8d70550d247ca38b189714e35c5f8658a708622c4e8d754c95146958a992b2965cc8a94726647c584a98632f652c58454d7b25a52c38c5d84e876318a6ce88f9473562bcab94b25a38c998bb1a459c3192923ec384e92d1c64a88f8e32662548d0bb23e5348e8a496738c5a8a4a528c9a22a255ca59270da60c4889d12924e274e33bc7b) (k 7 15 0x664908951166589b1ae25c5788a88b27e22a9089d1154a4530a69353349687522a224224bb09d08e4a4879162d412e948af8a12744aca595321e258bb34456c6c93915f296259de5188e91f25a584409531deb189c92d0d22748f84d8228811225cc2386f116658408af0f263c2397614e66a4214b0d218c3895b1e46689512d2744848d3444d4af94129658c948cc95e2746089b3bce3))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 139), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).2) :=
(br 100
(br 138
(br 98 (k 6 16 0x871721860d22343887910e2148f06f2e4af1120e310e5d9291721e47493a242694378af12621ca105d1b22144e85097635c8109b13a1961fcb112e4a89909715e2e4bd) (br 154 (k 7 17 0x911625cc9b83087913e0da1e44e8c31692546593713e5895a15627c65848ae24c86687512a2e46195913e12623e24c4f956b88af09707e15a23c9312a27c579627482ad4705c8af46c9109f2c5391590e9156335710812c5290499622366bcbc8c72deba89926e27647c9692b2be17247d4717d25aaba724a4d10564cc9622653326e35e6749b95f2f28da8214757447ca3ab626e3a55f04956447ccc9754e521) (k 8 16 0x2589325a5cc24d6b2c61a215c4b9732de2ec644559372de62c29973272498b78cd26eb1a8e2ce51ca08b146c2b45c9291223445d8a48a11ae5544b93758c20d734ac2e42984711e162214438bd12623cab54c2124e49b92912220457ae21d22049496227a4dc578be9b25ccac92931e47c5d53948431c4a9712ce46ca988d9624844a449921272a38909472c646caba8217638c5c8b114219c4ea7a0c75cd3757c8d13d2b251ca995526e2529689993929223aaa8468cd4dc91137149604c890212a1bc9b8cb15e5889b9832d20bb162b38d732c2524f93926e579874842e420ce31560f2624ab981126a99210a128256c969212562ec4853720454c318931566385d89b9022564dc9c9222c49092aaf8a98c706727c58ca98e317112a0f539256ab84a9470c61c64dc4f9762c4cb5ec9b)))
(br 116
(k 8 14 0x26c968af17115e25c4d94d3bc46c9ea6a2de27625a224810ea254ab15e8c8a113915e15e4f8a10751425286695707f1562bc5ecb68a515e4daaa464894a42bc5c8448c315a2bd190ab25235c4e4969269aa3e15e23e464969291de27caa87511f2324ccaa92d254c1049a7a2bc7791f12a2721d44a91f464912c4604a096d26613e968999412da2c55514a13e2545897515e8c93a10e23c588909222742e64744291e25c5e89d24c1ac4288d13a10c96936252484968908330b67781e5212ba5291b1022e44c8b130cc5)
(br 132
(br 98 (k 8 18 0x1362144e8a923e4ec2a44e89b12a38d630d917a26d1314226e2724785713a4984e8572f61c65dc8e891254a089d83483338c8e92913a2962f9b713b1bc122284930ee1bc1c42b86f5048e92e0931dc4b86f26ca906910e4ec274438950ae49854a265d8a089103c92e244a91425e99613a13646ccb17a2e4d70658d92763184b10e13632c504a990e18caa92d44c46c52c8f08f17a9c89d24caf14108d1ac4889306514a24c5c8f227e25c9e9410d92e64fc9baa69089910e1322442442d8a51722753d14225a908873bc4dc8d88f1262ec24ca110a2644e887254c3) (br 186 (k 8 15 0x5dc4f94d2c25c52d2424ac254be95511e2842852d19659c64cae8bd15260c50a769e8254469862724b563306a389b93b25a4e4ac94d0d1152529190ca474242618572a625a3f83495726c468c59674647504f89509b13e549812326594711b1822a4b38a12329d89d8a128244cad87910a2952d0c155d3d0468ea54c534ab9812a6474b0a7a29a464968bb44cacaf27183a88129651cb094d23a46c7193707193e35c7f0bb2c22f49b8af0e317a4dc7f25ab682949591d2424f85d89314d0663a89f2bcef17911e27c578e3464d9) (br 82 (k 8 14 0xfe21c3a8ca8952ce2ae2d696a7a1522e51338c4f44ac9e96b296ae8499932c6a388d1865d8548792741c65d88f14b27e5049591d1222548d1966c86c9292424dc9e89e82132a4ac488952ae5cc6391a15e27c658ab0c25cca99130ab0fe1a44795307f31c6589e93e7189d2a41a44f87f11a4745d87513a4daf60f226e58c8994b0a11864ecb91565d88707912a2364b53d1292a62ed1338c59c3e8a109515a54c5e93e23c2ec498872f627caf36411468891274ef) (br 170 (k 7 13 0x822549696109f18655d81282242534a58cb27615631c4da5a25a25a4ecc715f2ee2a44694144c20c468a130d3d12d26ea39761864e4a089f1395cc8e85093913913246ca92826584f89b23a1fd2d09f1222ec558a94ec26d5738c44c13e1bc2a9392a426c9c941674c79962c644d2d06f0ea634126274a918e2bd132daaba522422bc4e8438cb0ae25c638ab13a15e15c5591d1295b4a0893214274952a51f) (k 8 15 0x948e326e4f44b4ab8bb2564dc5e44ea962fe2e4959794f4ef14d26e4ec5dc9d9c64742ad1f11f13a9e8d946458c5089692654c4745593723666cad95338cab83c87708a1ac7793a4d89689b13e2ac508b398b25a5d8d70e327623450a3e1424dca692115632c4d9190ab23226c969760da2b44687f18e2851f1d42424b47794d284a98bd15a46cd90a112b29a344b49811365b52d23e4e84886b0e313659cb79371565d8a11ae12e4643f89b2a61421fc4d9763a8969832de564624ca8911429e93a27a5dc9b94d2a62a6778c30e3464d90c324207c4e8991821dd1f61495)))))
(br 140 (br 98 (k 7 17 0x4e4ab834a5a12211a21d6114b0d6a092d27452c908c0a7235c44c5749b32c3649d27a0aa2546b86f0cb26c909390fe21c479635dc4f494961474a90a90ce1b44b84991f12a1ae4f48f95225d2125a1fcb10350fa10e44c5897312e4dc4991e274948908998871864f49091e10e4e9291dcaf0e318625a2644d902274b9) (br 146 (k 7 14 0x13f242564898b89594b49d89f9132824e452d4924232c9693b1592824ea7a30e0d64993d24244c5d897090b2a25a30c60897205610c12824e8a694123a58c66a6e6c8364a499a4f4524b095d27a9c84d89f1562e52d24271929) (br 74 (k 8 16 0x1c61c64393b1262c22c42745d9c64f89717313f4ecc309d18230c5688d31c4ccab0a911a4742ec96899aae4753d0d91c62749b86c89125a588ab6141d4568b10b123a535730a91023049096f296584a69b22459513315230c5d832c4e9622b4750be122668a691d0339b252d3d0b114b26656ca687296b2a27a38c4d87513a11a17cb1126c28d61561246696f2ae4e45345895711a474e32663eb1612d26611ab99572be24cb11522e61629693a2b2524ca84695d15299ac252c4f4ad9210c61621fcb189d4cd6f0cd0aa55c4e89d94b12655cb0a5a55ace1765bc658a91325f45689d0c313a0cc5d89315263847461a7a1262a4b11122ae2649a8c719a9689d2ad1f) (k 8 16 0x14b2721264849c93b19a9e8a0859242a68bb89d4b4244ce85d09e3342b457ade0cd27a535371942b8e30ad2747709695626c5b4ad1b206a32cb12046888e89e8d72f2584acaea56c30caf89eaea4a45899a25256c61aba27a23e64471971162668668cb15e304cdaba9986389b8875742c4cd52c534a587186132a43889a5247c5c4cd17117227c658d12c52d0bb1c615a5ed1f1332825349b94b2de56c578cb17b1968f96223e3053d4842968992119a172524b09992c444c258548ee7045c9c62765351f4e53512d14b0661f49693e25a4e84389313a578cd0e325a24c3989b0969c623c5d12123e274cd2ac2ec4e9720d9334bc95b1c6484438658e30e23649d854b02274de89d94b0d95c49119a9e8b195b2ae52c9da9a1c627c2e9770755c44e94d05d4f52d15f322534ac9412964b51d5d485)))) (br 144 (k 8 16 0x18b1ae554c196715f46c558aa88d30c4dc669592725cd5316111a27e505530af30cc51062ce60c418ab1865d8528478ab2ec35c8d9373143148d9530be59c418ab2f444cb594b3221cc5d8af8c595318a9bb56658cd0a51de614618bb5253d03327e4dc2f89ea9a564c288d89c9732964b5a52ea5289b89e952282564b6937294c5364664b992d17a46c26c9a91b15651cb59494fc5bc5e96d0ef2da4e4c693f1f53713f0852924d8ab54c25c968bb1b22f4c538c17632c248e3156aa86514a3142b2524b08c138c529a34dca689b94914a9f8c98ab1c630ca493f46c524428cd0cd29264ca51372aa38cc554c2a49c93d2822aaaf8c398a15e3055344d29) (br 108 (k 7 15 0x2a4968ab95f2524b5130ef2a69e94b1851de1521944b8a54941125d8d71866288227e3144c93715e46c1a4ba87f057564b496d10a236105412a43683fa924884f9253222645e94b2364b48108f13e614568ef2c459c8d8992ea38cc1) (k 8 21 0x22624c5893f2c646c54cb1947236a492906b88d0fe2644f97524a5e8ba92a4d424a5e93d2924d4611730fe55c5793b1473bc6296247c4fca38b111a4944a91f3442ac494bc8a505e82925458899136629c614a314578ab2922553d13547c9111f2765f49485045da961e4ac9132c2226505290934f52503f23e4a41ae32d534f44a4a0a266284798d25447d351371562c65d92527a31c47aea5489e98523e2e62ec7187723e9a9291b5390851864949a95515527e2054703e8c34d44e4951394f4b113508f2aa5045e8c746cbd8929354e4e30931394d51f12527255c8d95516244d29304524ac8852822725249d967236555830d128256452c9b8952b25d89c9592822944d9623154723e18a102344608b12d2ac8ef14144d294b4304204779622a48f87791f26a1de2a49e91f2c53911f182214928814a4cd)))))))
(br 77
(k 0 0 0x0)
(br 94
(br 132
(br 84 (k 7 13 0x242474c193b2c61e4438a516300e2844fd5b1834f48313f2565d49e8a544c2ac529450851562949347c46c8e91f2c62ae57cac96b44c5055317d062184a54a42961ec3799631c4f4638e905d1763a4510bb05d0a23291b18e908639222420d4b190d28e2ec3d9424986393d1375649c82e45d9424852944cc5) (br 98 (k 8 15 0x484339410ca12a244bb10d0c2364948592822643292e618a08771de32c2c899077244930ef3224a490a2614a2b635d530860c22944a4898935b42269b852a364a4d90d2a088e85cc898ca2525051b2244dce94844fca589326e1268d913244af0c30fe2ec17c4a85322612130c8992e1fc1dc869762482595b0d60fe4b85307f2be06a4f5410911412e64e4d72c64dd5311a4998e508458508470964dc4b8af0f6295130a1252164a08e9242244294ce9451323a48b30cb9) (k 8 22 0x1b24a49e88a81d10d1724e47527a2b86505ca2a19494ac60ca15c9322654c2543289094b1292e42593d20c8992b35c29825490aa65ccb198e0f60d42593d13d4ac2949e85715a9b8a58a58332b62989f24c419762ac4ac9b9212b64f42644f9b22b244c25d3d18f595290a99574e4a293d0a3a564f494b224dc4f49b9295051509115a27c5c84fa42344408438c31061243c88918e24444c9095e1264f8811212acbb14112a2969096347c2644093d18f2d6344ac881595295b48d13713b28a2bd590d61fc4f949282644c196725652c24d13156142126ac89dace60c2b44f8a51e44ad4b51c2ad3d0b09391725052d0ad2362e52b26e4f51511d23621c8693711d11314aa088d2c24344892615e24c9d91d15a4dc8697627cd912b2a629a4e4790931822bca68bb44c9b93d4a4ef)))
(br 116 (k 8 19 0x1651651127783ca6a15e504428791321d4c509f26a46c5083888d1de4d4628f25053907f0ea214528710972721e44989915e1c4c536407e24c9f2262c4558aa91a2b22bc958d930a2c4509553bc565353042c4b50b287108e126af87f13e5ecc12a62a422454a7a44c30c63a3e23e224aa8b11822349f93914a9488989318e1c4a092d102294c50a5162102234589861fc6b8c10a50924f9b28e85793932a27c9484287955427c46cc99372262352957c47436422c8323a5289f2aa54830d552522b45049fa3e27c9e94723a9a82e43b92e14c498ad9132a617c329671164dc5c95e2a46398a908b298132a5342725a88525aa0881139304508c296526a4e4a08c116a2aa4e4528b52249fa5210a6349688e96510a2545a88930450a3e16a2a4408c313e1c42d4c13650d) (br 134 (k 8 16 0xbb23e4acbc95315b2c655c969651123bcafa8226a25654cb1a82688c516104e57cb98d12a617446c61926152515251024b4d916910210a5149f95f25a2344c89f8bb2be48881364a085148d26a688928712d22044a45089f2e42449f84912e604a694926e4b4409b23447956428a4b4711831de1d4468a913e4888e96112e408bd96308d1266c8532a628e1a48e8d91125947923e6085595f0a08874e4aca6a6884f8831025ca9612b11aac8612ca53427c779222d4a489a83f8d9524c110228495) (br 138 (k 8 21 0x348ef06f08a4949a89127c568d70832bc57c57cb0afa6253d06f2a627c6b84b9532ac458c32c42243e88b0d630ca983f8470be1bc4389713e2ac664892362bc3e9de2a60d4468cb0fe35c5798a1ae5a430a6a0e261cad9493165e4429251ae2045783a8ab13e35cb12e52912a35e25c2488128e2e4ae88b24a514c383c9874a4ca94109123a23a54c9c89132c6b9622bc4a4c496127a5d41fcb9a6e126b583a95b13e524b9aa6af89c9590c51865146b8a09594e4719729aa421262b47188313225c38c9493e35c24ca98912562ec4b8b11fc4b421d791721f4589290b52822b4408b126e4a4bb0bb10624c3595e7788d88712a10c61893132629b212654c3592b0e32ec2c4ab0812822bc2bcba84f89333a47cdba924a814c971290f22d4932c4474a095b28a61d214d41562bc17c21937176998532c44d49b89728a1245891b1562bc953bcd1) (br 96 (k 7 14 0x1022ac5d8e312106aaa8930949563644a8991f454c298832964e4639ae13e164718c70fa2ac7f139156524204b38ab24c6b8c19762420ce2ec558a4a765943f87759c2ac909652aa2647d38c4853d1732aa564ab93f2d68fa6a1212264f424d5507d4952909c9261e51f0932c4a9) (br 104 (k 6 16 0xe31221e420c719762ac60cb18b12523647182543c8ad2729085889313e6cada4685883c8950fe5143392d0ca4f89714726e5789695615e5e4aaa521568d9de06a2ec4c8830770c2514558b50fe46ce34d44e51f) (k 8 16 0x1b52d28a2d45a49e94113d2aa504b19392d22d4c19623025044dcac9574e4b0a265489487512a2a62ac4a49e8952e646abe11a5fc9e87f1ae0894e45794d24463c3c96b1023098a2d252c6749f94b4e4aca6a1ae31c4f8bb18327e2968986baa620d812920d61846b89f296102c197311a07e2ac244578d724c4684354c41a8e18e2ac32cd713712e2bc5589f0a528a46c35b26498831411871769b95f44d292a52111319348451cb105516329458902106494548b50e223458a522441de1f4589261ad370a52724b49f92138c3bc189392da2d463ca38ef144628a98ad11a1c452cb68713152108d152264b10c50e2264378761de3142949096b2965649ba262c4492bc0c54a5211222c49706b0f24b43f88d27e48420c3e8711629493e1260fa4949c94a26438c32891102468b130cd9)))))))
(br 140 (br 154 (k 7 16 0x15918312e474a293f2f23344e8990ab11e6089c972718a297327e5651f27a18e264558b921a33459c4c8cd1264f8ad19916225c5585595e2da584ab8b1302a08588cd524a2a72274156b39769984f93325a4fc4dcb28471de588b9242494574b693b2d24fc2b4cd07915a2644f84b89f16a5ca5a18a47c718ad1723a5215c55b) (k 8 17 0x2e466945242172484e311d364628569331d238c6289d07521a254718c5264b88628e34742ecb8a522e42b4659211224742448e9213bc6296223a484488668c12c6474e309119a48448545172588c5174594314990bb2e2948b29851d24946294d28251466ac624258c5149925299896ac884899145252474848c513224a4b56721c2ac7194d0ad2649989d18a3649503304d182558449451563145a93f12a8e8cb11d196254254458752743c95a2b24cc912c44b49489f162364428c53a427ca68a694118a49571266909021c62e69c9250e94a40ccb9863a720ad1f15f2f24a4ac8ba8d91c641a7e2b24a4748ad4dc57cb98629732c44245684a8b12ed3712955c1024354129a25c4b57347d5b0ad28a3144e8b51450ee5049909f1769482f97312e58a660a638c31c7186630e38c9ea6e25c2544b9622e616cd59572724ccef4ec93)) (br 154 (k 8 17 0x478bb1962b251c51ca0a6657d2106291f2c49093d2e45945889113f46cab8b3a825649e8b08791c64b46093d4851d09323638c4a93313a5d4669291728685c89f11f5c45a92108f12a4742424e48ea365cc7797d26e554ad1292942949e8a09773bc9d96a4993f11d1214a446cb08792525742049493723633521294968991722822443a96a628498ab1de2042693d18a47c0dc4b8b891e18a28e3188b1372b64795e0fc49a2a2725543a840a5a2d5292c4e9) (br 119 (k 8 20 0x2ca2348a92b0ea132388509152043145292227447494894a5a1768a89c92d1322942249c8e213240b022a625a9d8c6534792821025045089d1c64ec948c521c2b46291529a18a438a282eca525a8e93929a4aaea29a4eca08990952c65149c92d14a3144ecbb475670a51291841ac9d8ab256a08b386918a524b289d11d294914f42d45294d0ea4e49489127a474669091372e658ca49392564cc3589319115654c3a8a12b4668b54544dc3484991e254488a0933294408b5314e907925230e4e51515659c868488c514a7497212925a09c2ea7a2ec4a90d1d260823c4592b2b2204558b92821591d24089b93327254c934a51504985788b1022ac9492b454e909a8e9622924f45652d15666cb98528b1141424c58c593d25a4245d9565cc27cb98ab2e5ab1735ec5642945895e28eb98c38a54b5371592e63322bcb117225a2845c94d14925a56d293a460a6647521) (br 98 (br 134 (k 6 12 0x2d44c95f28a4fc9692917615e5844c92a2a64fc9c89511e6684b8051371768e92d13228a4b45d89959c4ac9f92d2522ec872ea848b9) (k 8 15 0x1022664e44389d15e1762bd2119a9489912a19623cac9411022e49581392b1029496210223c288710750f223c4c9722149683c88525a578b116a2b25f44085889316a2bc9ca528a88f89512251caa84686712257a42748564488792043085d2820fa23c2ec4ba72908a086b0e209c48971121122164772bc204b50911261e4579370af0ba2044987946c9684c8af12e2a64dcb192619a584389029496211b3344b8478790921643291b0e25053905730646c4994712a9089b91b25a48447c9086b1264584692d26e4a95e0c2204204912c4e94741d41d51d12223419cb09712822441942c93d3a423c3c8a1484a513a14a4e4958910ea264749720da07123d591220ba508b913224c244909650592e24845d1592ca74854c9d97d2ea9b8e92e6bd84f294771370ee24c5788f09e9552e26449128a2ed6507917625c294478932b257a3a0f24c89d25509)) (k 8 17 0x11d22a0ee488cd25213924ca0881122434a51590e2504a289e8930f22244883c8890c24851d12a528909766c89d08f9c629a474b19763228a87488f36427c8f8851b224c3c8812750913d2ca1e48a90d0430ea7497223614a205212721d45589e92a15a2e456424ccd8bb484aa92a26e26e0ac9327640a2a09b9164f440a2a504594ab91f15e1d5293a4b113d29a46ca984b88f4dc958d587910e1ad2913d10623ca68a6953236908b11a52364e5290d6748504b919a25421c4998f11e588994542c4484d294a2ce4f45889bb3a63c5da8a26460a3a22a21c4aa1a27a5f4a995528e6349c87189c9b22151d18f2fa8a86c93f4343344094527a94aca23a20c9586b14124236449a2a12628e14d1d242588e35cc2122549fac65cc25cb993d2a61769c94d4ad570a510a244418cd15a21c719530874ac8689732d5f))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 139)) :=
(br 142
(br 97
(br 140
(k 8 17 0xcb87493d2ec4c89e95919a7184f4579c65586096925a2643349ea8a4945aa522b259c9d94321e286564a28a19c6b28a497d33255c5254547c5f4609431c656487a7a19a2446094527d3509927e4249c95109f2922d4a692927e4e4489b216a4e4c0941182b18408932822548794524e13238c949823642547189919a4f8534ac9272128f956b58948c10bf1b2b5951135272a18ab24eaf828d5f4dd0d0e90850d62bc749922d42124f4b59562646684085b26a24cb515e7187184a95127a22447a7e4dc5844489aa723c8569612441e45f93d0ab1222fc9ea7e55c9b95e334b10cd28a2c5293bc58c63c5a8574ec5145aa5213e4b44288f9352ca4f4ad16a5d84f4b519a7184ed1f27a4a45d8c924cc7)
(br 96
(br 154 (k 8 18 0x17a23e4187107922c21c6591a5044783c88f8308555cc54c9f91f68d3911e504468469325784c88f2ac5a86487111e2044688b0952421b43c87d29217486886951282564478e2234af16a16a28a3a463a768f89924c4f8b293927a5444dcbd15127a908a48a193b23cc38b292b4349b95e17a2344795628a434b28e904a4f4478ab0ea4f9760aa24c08eb391f2861c64fcb391f286d1a7228e11caf9650621d4319d22e257c4a8994ac24c9b8af1562ca8f93d11f1563a4a185a8931162643a4b3a36dfa7212615a23445996265412f4554a994324e1262f56f17b0f222c5e93951c57c5586315e164b495925aa893d484b1) (br 147 (k 7 16 0x908cb17a2564dc479761c65249d92b28a8f88f9452ca4f48d8cb07e1964e47491f0fa2b44a91623cb11b24a4504948d92d44c808cb59624344a4a893d484639562a660c2a86b08696a10cd912d1b257c9586b10a28a11c4292d23c4a8772ec9f) (br 70 (k 7 16 0x10614c3b8a195147c3791b10938c4849590d2441d44a8949411b20882d10d5449309321a4786386b21a12c928931b20e9434a18932bc4a88f18725657c3b86b1020bd08ea393d2544ec8f2ec9f09527a31c9d83c93d28a57cbd08127223cbb04198e18e95a3e2867495a12a1122543593e334990e90ea21c2f4408cd38c43438c4188f5ac9d8812ecab07d15632c2b54510223c24c578bd2725644c8e92541162588f1d4b1) (k 8 15 0x9e8948bb1229589512b12b13e1555528a25a4aa421b22aa9092512a4e4948cd4342ac668e90e321a4a8568bd1223244c8868bd2ac4844889f2ec2ed290af122264d904a8bd1124b46ca4258b2a2be43c4c93708f2ac225290471561bc51c9b95e4acb108f24227c449b2a98a39532d6256578b889517a57c87aca2569d8d94f44848f88f947434364c485d0bd0c61f4958ea2d4649220c22ec1849e8c488b16c9b886a3e2ecaf12b17a588b52543648691f3121849e91e10a6ac5a85d8950d4364959472764853d12954c9f1c543))))
(br 108
(br 41 (k 7 12 0x1d4b124e294628674a2aa2315470750ca204428358871621f44482f8890764ac3e92e29441a862c64ec328972362362fc910930f21264f4a18774844894a0921943089128cc52f466c205510c50bc4689326e49c1c65e9430da5786289717e65c718af1265a82aa9094516a5e86d51d0d) (br 30 (k 7 16 0x2561ac418528470d620c8117e11e20c244cd2428684086b10627c5297a0ea2d44285197a2445885888f12e335211291893624a45d9024e4489251672722649295927a2449f1922c490aa238828c5d9ab19267428cbd4841929092b17332e10d5317a4f8518318bf264488bd0a34850d49c24cb99373065ac2aa14615c4c91b212294a393b644911d213212251a8210a1c5212f4c5) (br 162 (k 8 15 0x1621ac4c8588e2524a18388bf146454c50930c22245186719a114288b781893d1264a4c511a5282585f91a1c4b104b1152c44492717617323417927176528a39792de2ecc5205210b112e1f4718891061062044b8a3083295430851461462147113211a2649c844abea08813145643796b34248452a4e5e89591f28613f234288bc8c531a47ca397a3345917610e5c4af8b58ee5245e9392d45c42645aaa250caf4341c49e90d1022a69084499d1023344c88692b1322244695927a484715442d43588111a16a294e30b514a20447976a18c386b0bd112294bb49c9f) (k 8 16 0x32ca50fa2fc4991518a29a54c5191690842840921141554ab95931493851a865e8a197d2ce524b18b192b2bc5a84092715e234718b554cb5a1a27632c4547493b1f43a49085d8a51324ec8f1969386488d1265444c89e96a38c7127c4849c8991621c654c8d97a31e46d2b21a10a4e4b291511f1c652ada2aaa8828c5897d15e3344caaa5941f411c4091e17a46c8329463c74839039214409650e32948d50c5a82049c89eaa25a88d06f13e24c5a90a3882b88f0892bc0fc4992b25238c4894a2724848687b1d221a1f4a314a5e8479022d4c50852ca2648a85d91f1c65289591f11e484bc955155116484868e2a881c84789f21438c27c8f2954308108b1262bc9598310a2fc51a422ec4dcb58e31025e89ba1a2d4c509d71))))
(br 132
(br 98 (k 8 18 0x5045f88b0ee17a1d44392a0de434438950061949e88d17a0b49311e13d1843894113727a4a496a421de254bf2942143192d0ee2764a43a91610a2be2893b0ea4a9462ce6944293d24207714c8d2762a627e5a54724224c24d1b2f427e57ca984b17612aa38934344344687522a5c53711e518458bd0ca23c46c718311e45f8b895f11b2f42fc1e93d71c951711962f49ea425292214a15e51c3891f10a4a8c1947065092244af1412e2529de2e64b52109512629427a909711e4bd3a44dc8d8c18a512225d2110e25a1224986f17e23c23c9b89107a579de6484588f17e25ca286121a2541dc54c9b82b8bd045710bd0ee24d4510d28e5848795f17e4dc9528c99) (br 119 (k 8 16 0x8689515620c204358a313e10613c2b92214a28d412f419c578912b44dcc909514928a568b086b26e5047496728a5e89d9810f21dc5289308a504579213253d08910215e1564888112656857992a88868a097a23c28c4993210621c358991562fcc94a421c2284110a4943c8950931024945588511a4889905685d96716d3b1064b43b8933245cca18af25a1022449b92a28608c428b29929e94a7189e96b145102a384887528e5d4a093d17e9b8a18912a22bd2b05bcb0922264a0a860d66a5792f515) (k 8 15 0x23ca28c708b14647c868c71022fc2945f9651214f4a097a948a992b12a0bf2acbd03d0a623c4a92b1d51519211228c5144f440a424acad14a31c2444a8ab27c28c5289f18e6497618e29254c488af484869c612a16418c24a1a50428c610a32049084f8771262bc9095a1021e44f494a425e838c63871956568bf2442944a8790c22448a9d212a2bc488bd264484578a317e2ec298953248d10d1062762ac40aa213e9e8479430f22fc868994a45ac9d94347c4344c93d38c484204bb23e5681e8951062ac9591f32471)))
(br 100 (k 8 19 0x518af13e11e7191f09f4acb191b05b23624cb192b31c4a424cef2562bc4f8c754c13e24c5d87d31c958c54ec544528991c64a4288669622044549495110222a9384ca6a4f83bcb118a908c70631c61c49a85452d09f334ef0e322a314b9a42242224c761c3d0cb25a12d1269a96f252454b112d2522142ed210419c66684892d2425789a85518a484c392719a589de1761f4a889327a112a991f31c5312112632c2444790a15f126908914548f82148f1c631c1dc4853728cbb09327e57c4c85118e5247489687727a9086c462a72484910892426694a18a2948f97e1462044986d10a11212632ce325a908712b446c4992d23e23c4b9624a89e871a2a3344843089718e4546688a9351322946689a968b38e30e318d2be2ed4324e5cc218670e30c25acb9a5a54c8da42334485152145883d93b0da224948bf13223c438b113e57850cc747cab) (br 146 (k 0 0 0x0) (br 116 (br 88 (k 6 15 0x28a47c9480de308990da06209c3785d164468931764ac9392a20421c2a63095623c58c338af16b1762049485751c9309277a2a08f10e4ac951de24c23c8d93723e24d3909a20491) (k 8 16 0x12d16f28ea29392b2594408a08578ef4849d96508528e3c8812944ec3088525a484cd12d19a282318c711a5145152747c0f22349c94a4b44c896a3e4984486d15e27c3c9610932820c62ac89102252204b291f2c296a8a26a4b4a0a720f24f4418a092928a4f47113d4d493a4223e49c49d4512730e2aca1935504b893d27214621c5789308e1e49e9274844e4912b42bc418558793bc93891095524c79731272764d455a720ab0fa20c7109249c40a8a5297624e25a4ac448a2a4eb495913523e4ec469590dab88499220f22244687515e908b891f0772445c4c896112728651c63a5a47c8924266a2a19a11ab0842915116254912824844b49b9650f225a254a293f31e4d44993d0a2185212f412a234b788b1268d88f00705e28c2889312a12a46ac22720f42a94522ab884b49088f214469395044895e2044ec8d8778715149c8bd17131a51c4a98f2e627a4894519a90941294c5)) (br 148 (k 7 15 0x51c388c50612a628c448cd236294389965244fca195914a46ca3a5a1961d4ce9491265148a87120432ca495f2763348f88f902958a98bf0e249c164328711122ec9f91a2d42044387d28a2ac4b48a8cb564a309e87922447c8d0aa23e5ac3792b0ca2042a92d28a6292e28e2343885f897256628b50c527e1945a84e4c88a8968231161ac8a9453145a9265e85794327630e0ab51c959372bc4786f10224d150c507e09c478a529224cafa42334ef) (k 8 16 0x1f4514a4a360fa38c4495623c3584f4b694326e9c88914d272a492a10e2925544a94551c5cc7183f4dc28e21c4a9830c65588f31ea19392567785681b12e0fa6044ac93b4e1c4470e327a2ac12a718ab50c63cce96d27a8da722ea0ab49c1c88d4541f42988712e1d4468713144a8812242249c8aa8e329a4e49ea4ea497a12214621c8112a1b48a8518af10e2545e91226e28c4395f26a1cc938b38871c64f51b4e4a49960a893538c4d48151c38c3995127a4e4a488f06f1c60f2b58669f846cb58710a22e6af98a4d53715f37a21cef24c57ca38810ba2f418cc193727e57ca38c5146564b49122542bc5e8955252d)))))))))
(br 100
(br 85
(br 169 (k 8 16 0x2f49c92109b15257ca885e9462a2908779d2498cd0749290be5251b0571469389b242136578b392118ea882385908746c479092a23f82544287f23caa8e90c726c934542ce7793d27e4d4668778cd27e348a30ef27e4d44a9262525848524212250cb392119aa484a89b9272aa584a59211343e8851350a34e53f2f415a9089b11e17466982718448369a24fc488ef1822a44a871832a7a0ca3356524227a1549092a1a227c90a2a3484989f1de344909430524531f449aa20da9e84d49f182b28a49372364a41aaaa0c625c4993504327d152bcb1) (br 157 (k 8 18 0x23c318951de1de4482446110e2549e8ef13d2254708f27a49c4e4549611824b5671de17c6389393d26a27a5f4ef18c2545895f14c9b97626a8f8968bd10a5249f82b52d1222bcb10af14927c42895224a30ad2325544a85894b2be594ba94314913e5ed512ce4883195529254450c5e899102525354544a48a90a1854f44b8870c24fc51a1212d12a4f885122668c138c254688911022ce5eca498e19c2f88713e4d4214a313f22a27d7308926a184589730be14c431cc2c4a893f0910a62243986d06d12a28c6334427a4548dace4fcbd13d1224a474844962778a88d12ea5848d9471ae4a44a95231c93) (br 181 (br 73 (k 6 10 0x52c2091b27a4fc5881a91525468c9b84a98e26a9f8871512524dcef5942f4638b99492a25944a9de4648909b1ae31c73) (k 8 18 0xe922a23c638ef15210a19ca38a90ca23c408ef27c3044289fa521362bc38a2a448969490963bc7f04d8a92bc4789513f4b4b108918e8f89a91513e17a2a28a91f22422a4d4308954b42545492747c9e8ef08f2bcb10849de17c454a397d2a21f4544ef27cbb18c3044284a965122424c48812a2296424a88a890917a7795727e2c25456725aa389496525a545272ec2f42249e93e55c544cc97b24293a2a18e23244a3e1a22f42f51f1de2924b4214578d127e3bc5ea5247c891672de2ca3045494923ebe8528a912aa8976a183087f11249c8f961236b990627e57c8c9351822ca2944a89ba2a19a1ec608891a219a4dd1514a26a5a3bc27a454aa8c109b4b4b98954847790a14a2446083e86326a9093727e2547797a115212688bd47ce306891526a59c6393f4b44f44490a27e27c8d83093d1294fc2b49f50c831155cc73)) (k 8 17 0xa49511152ca969091392ca5b48a90917a3347489a8c6112544718c125ab385288910e3a4589de3085d8e310a0e259d2d0c65448f8af212518aa8948b12bc554ac9094549c9652ae47d3d03047d13ea88a90951521021c44f8af1122a4a32c424a4e4a0a6a2424d9c610615218c3f92d3445ea3ea583f8a926a1a22f4cd8a924c298b28bd17d06d0fe21c9e962b3a868d88492d12d27227c4497d454124848bd25a9489099a15a1a22f51514a2143563f897122215751825644d4308a511506d27cbd1222149f90928c6549513522a669c61150612422552d1a4779622ae5045893522a4853d023c74906c199315750c51cc989694650cb1139182162334688a512a9689310a1825e9c6a58485291de4fc27e26d4732666c930d5a2a2c54315127e3bd7346d5f))))
(br 79 (br 163 (k 7 15 0x9d8a31960cc32c9312112a50cb10d91522642d87b13624d531060891363a4a18a32943a51524a0ef29228c959435445e90914358c5a52d1fc2a45796b17a4ec50caba564fca992535c544499092ae214b190f24a54cc14a42443386d12e4d4484928b126a294449761965e8a30688bd12e5289092d2141f52506d12e335351a4aa8a893d02a92d1ac3e83693525a658852ec2442a885135484bd0cb1264b4b1254e3) (br 169 (k 8 17 0x4d86087d15107a0c48a941182478878e6204d905687d364448af12a23cb104291e2b4448b122a2545e8849152966585b0770e22c4948d10fa254178e63bc18c3bc7311e10d9715c17a1c4608a88c10fa294731026c8bc8a51021a49a865196254b104717a2c465a2a3f84883c91e20423ca6a764f45449090f1822045b4af8ef4ec9fa520c10f22c48f1023bc399b22be5045e9290bd16232d3b15e8a92607910a32c214a083926c498d21963445189b2a20c64992a1de5246889b356544b98a310a52c4c8cb1fc524688518a51b2b2955242146335350ef2a225c952c40da638851223641647f06887d1549f89094d0712720f44a8991e49f946a186c9692c61fcef2f4e3) (br 157 (k 8 16 0xd19af19650c3985b21e28615e2f4d388e16c58ca493f0b6d787312e43c0868a8332aa1cc6cb563586888911e1d22d8730e927a27a238c157c879761de1ac3bc731a232c930931491de478a194b09508e50caf8930b652c8f2ec28ca58778952c53d0bd0cd1d2464399de35c6892b4a5611291512524249689e89511e1cd5f2ec27a23ca5976545631151764998e0ef26a588a319a25ca589f9150ef2c250d390ef0de25ca18c7424a492a19f29a584b197350c9c8a093919a19a969de5249f8b09494d4691092a22944a9251151412fa1a2a194b425672525258713908927a544658332546c8638ef2923644390a4949a84a84a95119652c9119a364b1464e3) (k 8 18 0x898a0951424b28a8a2a25a364608ef2fa5244b4608853354312617665c498a188518258d652a22fa214545652953f21e49c0b41f8731270e65d89311e2ca4d493a7a2124e4604b49572a29589324e94ac22922242192104317a949510e620c5ac5e82a9572124b49ea868a89331c33452885212364c687912a544469292d210a2f465a7a27a2344f442a325545eac62a2335130a5122214848ad22a10e1bc399623345244289519a2c43342a8b127e9a9096542f4428d92524649f85e8994d41c48c94d1b22141b28c4fc9a91a17a3bc589612829ea8610a5842c4b0aca5fca88b287f01b1b2a18b2ad25fd391092829e8469691392823685899a4f53552ce3)))) (br 157 (br 73 (k 7 14 0x4e4a88a52ec5548f8bb1d22646b9820da25c4691906d2b4528911370ee59cbb0ad1121c44643687923caf3441c44e4a4ac23449a8810b092d1494d4469467197a0ee4f44fcc52ce47c6b88112e16246cb38952ea52c3b8358bb18a3649f91b25259c8f23e9c95226e25214ca51521625449e86b2524dc4f49b8d12a22c48f2bc718973bc244a88951523a4c7) (k 8 15 0x28c549623144b8628951a21a25d8ef23c2046b8c109f94650c9c9521cc6885f8733bd2906928e50c608bf12a35c658732e610d1b06914a2b412a5d9a218a2ec348c112a2645697a3bce319d1623445e8688ad162334a88ef12a718c117e2bc39aa62c212ec191f0af10e25d492ce2ce47c8f23614a2fc4688931c2c43444a8748bd16240a6e21e4540f52b1ae949460d14dc479290863bc638e613917a3b92d26a21c688cd11e25c32c688972c42344a8810952f4588c528ce30951ae21c5787311e31c4d49395130e424138b119631ce354c7b)) (br 163 (k 8 19 0xc21fca48ad1621363146c99610c32c9a8891a22f4a30952c650c6689112e28c59448976504928c517a42454ac221e4fc504afa8617a518454ab93924a54487aa620c2fca895325a57d4314c23e54465a5617a43c5f85b1a232d53143306778fe0f24249f96b14347c968cb1432f4d70852c654c5889915e13692982948348911b225c5286c8c533625ca90a92f45784d8cb18c878968630bf1ad431290ad14a64c659b22bc8304197a50d6346c3144b46089114a5d81e88128c3143348492a4d8ef38c0c6594a48c522a9a862a7e28259444ac24b4554b48ef2a216c878b695121e4fc0f4578893bd6b13f10f2924fc6558d290578cb5b443ca59214d4484c990f2122042b9de9b83796324a122304529630be2a45e88310e0cc4bace12a2053f09754c17acd9372bd1b0812a2254368b113226c308851b2244528d112e26a5d4408d10a614a4242f92a518ef38c93) (k 8 19 0x1c6314a692911228c8a88a95a18a2c44395f27a5248a93926e2ae57c9e8511c629246cb29391b48a8a318a2943ca6a4a8949150a09152126d45505310e1fc3b9653644b804c6c8ad38d550cb22a2c8811d2518d72f44e45e88a86d2b44243689122a4d4cb3441ae1c4a49b20a457c8789b4a45693723625c544b093d2125cc8d89491b0fe2c9671ae23625c484af8972124dc608b252c6b8ae18a40996548ef09b1824547198e17a0bc3d9211523445685f0bd24a4e4a682f0be2d86f1790be3a4778c56cc4d8b4a5252c5dc9c97d4dc6b84397730e3045f53723caf)))))
(br 85
(br 113 (k 8 16 0x30a6a204529471152444194b0895649485383b06f096a994710d0fa938a48911052116a22a224b88a58b5524ac92125451cb294109a2868a8408955244852914d2a61345d51525252c592b25189393503da924a4b508111a1c49393514925229c3e86912a30a420fa254912c44d42a8b388d26a22c86a8214e24ca39351169c8b493d25a60d2908d11611a4489488d1f44fc4094e5889e9952ea2a6ac84a55551c4084a48d0855d56d1292aa93935484c1) (br 138 (k 8 19 0x7d12646c249de4dc2243ea922925844f8a4a7203a4f42987115e4489b96b2e659cb783896f61cd58319492e69388d2be4d4074348710aaba84488d26e57aa628c49a423a26e4d09791024a45889a8a71de1161c44b1872f6554b28948a3a42308a6d58568538ad21c5f84396b162184896543bc538952765245fa4e2aa2fc538a391b0bf1547f12a2bc5a8409752362bc3789f17e2444a8c612a25c488a72ea224408a6a985f86107d254830a39373bc9a8a993527647c872422549312925a2864a4a49622ec3bca192d2be1fcba929164a33444ec568872d620ca98930fe2fc2442444690e1fc564b897e4489d89693b5d43bcc18351465f96b34509) (br 143 (k 7 13 0x5041dada152494bdb063442725ccc88c1434ba97b50c9a82348488925249c752ce366224b388b24eb98c58c72525bc548b511649c3a4608d116262c9a8c74b5431690ea59c9a89aae64b4935ac28ca09091a249ca18a4a5231d3b) (br 148 (k 8 17 0x31c4f93d11a3bc51496a4e5bc9f89e9ab12d2423a89eab2af8aa92116aa38af9471a261ca4a7628a2ec4849693b28e2ece91a20cc484a2844ab225aa396225a424468549625f8c62b22aa21c778e951c9d89696528a4ec5a96210a3bca71762987795910257c604b493914a344549090810da344bf076318908a90528812a4748b51822348714c524a183042a949484b48a9554b28b596a588a385f05f2049d8848870b21d4428ef1822994ea982a4a4a7e4b44b490a4e2aa0cd1b24a0be42460860830abe51ce908128e294bf10e2421a23048b29c5da864181989095f1626cd3f16d2124854707d1ae14e3bcd193f08d6b08492d0c1212a993f14d3b1092762a51b1931d246c8324c24cac9532422762944089f88b2c44847493b24c7d1062fca3) (br 158 (k 7 13 0x13513950c518932921261c42a95526a748c89652721d412ca285511c654893045a8938c99352ca55d4707793f24e1dec990662c1dad6242504ea90913951c3a4588c126a5649c94759451d5750c2b44aa765d8a08a526a1450921d44687f242749122c45a8909492a61062a893304a7) (k 8 18 0x9fb5222c65c74ba65253513f316b68ef1610ef046c5949076318504c11a22b25349c8124b088b4e4cca6a2542a5551550da12cd2865525211530bf15245890ace8d868aae0c24e45a8c11d227d2d50c3a4164748a635c779260fe22c4987d11a2b4ac9490650e25dc469451521d5211d2518928ba9350c65181b8a911262c1d81388d5cd6713510e3a4cb89093524c21ca315524ac1a7e27c2a42a474a6a4b4528af8a92922241f48494904635d3f1de499375ac424749612924dc6ba7618521a754752be182b38b9a7637e2e657c60ace28c4fa42182ab92d50cbb0c11395247482eca189712a688850973a45891a2824945d86d1a22d4589de0d2224609bf10a424304831fca7))))))
(br 79
(br 113 (k 8 19 0x54cba8a988b2261dc258635944fca59265644d49297951c51c5282a8a5254929222ca254594a0aea5a8b293f12652cac947089524254a496a5052d165292a29290af332514b19612f657c9483c8a098f2925189513954c94a861532ea514a4a6a9da2a2ca154968712aa2d4a08388b51de948912c41e43e8890d61123442a8752ea4545649ead64eca38e227254c3c81ea1e4b41e4968bb04728c35a860874e43c8af25a9d9de0de4f4b594328e122504b2ab22aa43c9e9414a48d08d2d64b45293d1870f2a983c92d2d652d0f0de24c7f3642d630e8798f1465cc37a8627e1e4c189527a0fa6d42395515a2725051529668a6a27a5541e89e95932a3888d08d5cc07154cd49414e4a58a59a24f4b09552d29a88351d21) (br 99 (k 6 12 0x50c908931d228620c12c41982538b188314e12c4982a8cb4eca989e96b2862954118314a24c24d534841f5134a425515) (br 134 (k 7 16 0x1de5cc359632961455944a9791211d4a31260d10aa2d4548c120c2a4608d124ca717907257c0fe4accbaa6378a596d2ca554ab96918251451459ca9af29c8b19534fc92a8e10651ca49632865956b13924a3bc9336416a689710990f221454ab2272748a99473041c46895548529) (k 8 17 0x52c5e4a31260922247492b1de14658c58d61256548b52c41f45895329c3a4498a395f0933a4b116a29c84a7a1624ec87838ab244c908b524a0a518c0e26594612114612c458c156422d2b12d28a49c9fad6256494518318528eaa1a8e4191311c1ac8a8b10fa1bca98932d644c1bc29c430c62b24f431a8e28c4984986f24e25c4494754c1ad1322c3bca49272a64f451877a262d50f1471a25a49fa4acc8318ef16a1462d4d115314e20cc15941ae388a29613a432c59496a7643c3a962424424d10d11d210f27aafa8a1d52119422437837b0e24e5646b07d31e61cac85b2ec1dc658548a506f21e658d158c5147793f24249c4695306b3454318c28a0e243ca28fa1a265a8e1a2528a9ab2518c08ef25658c9696b0972ae43caf8a554d1312529))))
(br 157
(br 73 (k 8 16 0x2249c86f12e35c658e31152cec78719472526893f18e1d21123a4949b25949c8c75b410a32877102212658b514523e9c8519452be59c8d94b4fc4f4659290e92e6b6aa616a4e49498e548c88d927a1b2224e92722448486b9ab14e38d5f1292365946598d5b4244c71392ce57c3c88110e5148d90911f4a458a7e628328c50811127489527a0b64f4429c618a4a49e94715316a9b82d93d2524dce32bc5949e8032be58451cb28b527a9b8748af16260d292ec2a4d18911c6639de23634632d6717635c6391f05a9c629c5d91523e2963bc5aa926893d0b293923659c9ba8e31c8f93d3a535) (br 61 (k 7 13 0x9495260c4a89912e18a31c8f97f2944a48da8e344344529092822121766c91528e408b19a327a17640ac228e59451d2d2123453711507a514a388791552468a52518d188126a2544d45282318c6586291b2125d4b294b22a17b0c2778891a2529351292ca454469352565546294653aa61b22941f4364c512a1dca3129272504688a38b12a6524939355543e94e31ce3) (k 8 17 0x651de302504688972925c4528af1962ed290a5a8e10c5dac228e8d82b8530862bc314315391522042044329c28294a3e2aa254608432e62362fc6f28a0ca345350612046b06b26a67c6b90f02e2042f85b0b52c24a4432ed4314726a1472d4969625049e86890916916a2ec194a70e26c91528e408a393d0e20f42ec812e2b080d8538c5165272748a3a7aaf83e92e43d2928c22a4f49488114c234629962965949a91527a51829d7126a07a18ccb0b646d8354c28cb88b88a70de5cc790da2c68a94525a2962d6b88a49462243486b06b0d25d8a73640fa1c53511a122234bb14e608a38991462045281f43b9461ac658851823785b4a4e3)))
(br 73
(br 163 (br 113 (k 7 17 0x25a0a65140e465a6a908b512a26e704ca8b51392a6778a283c89112d17c438af3bca319629c469a21a2484a2877896906438b10531491169b8b993f26e5b55308d26ea58ad28c2c43e88d21a484a73642965d4b79cb3665cca994124a9c93d0555244c8388991162d4cb14e196254af935234c1) (br 43 (k 6 12 0x21c8789b94e1ac6b84a8a724a5149491b1169f98f1462aa3a45944098a14c1e42c90d2ca11655d6d62c4d42542996d1bc4b8bb9934dc27eb692562ca30b122a314b691b0de658d754c16cc596b1062e62c46ed0f2ecef) (k 8 18 0x4244c92924a244ba87112905542448a822d42d4538389452a4949823644945a9a208918b26e6c909315210b09251524f48312e57c1bc4b87127e4946c8d12be868459494a4878a490d1d22c487a6e1de4f49692927e58c2d486ae60a737e9f84b8cb59c77b1628a43c9f98b5bc25477a6eb586c8d1162264b48e91524d462cb48a35ccb18a095f24a4d50d27e4dd4b14b0ea4dcbf94124a3bc8784389715e15e364a29ae18a514a75cc4f45893f2524dc4e484b4a5044a56d0a73bd8b12916252cb68991a265aa61a22ce5889510e242344748b112a578c192529d1b194494b798b11621e1fd4918a25a0ce17d373bc25c65ace4fc5cc538ef2524fcb784b8a72bec58cb0ef4dd6b0a92de5ccc580b1ae28c65890a7e4dd4b14b2524fc2d4689214d4628ef04390d0f61fc4bae662ca31ae2da4fccb54c19c6892910621c4b8b19753164344a98327e538e946c81))) (br 154 (k 5 16 0xa590f27e504aa90d36a59452c5695f182182a09372926883ca424f4548d71d23145048d93724231d15) (br 175 (k 7 13 0xa90e21fc6c90f14e3bc6b86c90d11229cb08d1194638628712c27183794b21e2424f437b1625c8d89b9210a64548d90f1aeb987492906f3bc204d744c44c6b88d94564c3a9652ce52c35d3d32c4fc588d11de1a21fc5319626e4549c94e31c879c6d98b39731211468990f1ae29c44caa8e34fd8f) (br 119 (k 7 14 0xb1941252272504a298721e718811292ca2ea868792b232661ce317517538cac8b55dc40a6e0b11a26ace30e324a1947710e2053f1692aa5244a93f0cd90eb998712e5dc18cac90922a1c6454c399309522a2d82e9b95e15c5cc408571c661c4951b12e538748a916a244c7) (k 8 18 0x14621a10e578571321dc6b8e211243ca585324a4f42b8772448d8a71372042724f4489592e2204d90658654846390d1029495211b4e4a688d8651c6205292c41529c85793730e5a42b8e2204b28329627482b8c70e928a4a4d8a428489e9291022b21c632c74ae62049292944c44c5896527a17c718d9081242434658a5aee53a6e2ca4a46392514e32c9ea36cb8b79650ea1943b8d714b09666c8793738c4fcd194118248484a521125944a9211969e8868cb14d2520c4b28d703d1ae194af16529cd90a72821644c891424c505914e554748d710231c1bc6b85b12e52c4a5a32e6868aa8a51ae17c9f93d2ce659522524f4ce9712d56d)))))
(br 113 (k 7 15 0xa291b08e4b4458908c51ac4d4628530d62d8ef12111a364254c509918a35a960d62646c85b18252d730d114a2446c89c9de4181e5350d924a4e46292227a564314a1a724a8a52ec0d63784708d132568b192d122314bb14a6583055332a4f4224514d910a468ef29c4843a88110a364418911292421e86292112d1b44c885514a3) (br 81 (k 7 14 0x810fa14e2c8258c521e3a8911612524185890d12921e3bca7121252584830f4568908e92822646c86c8e20fa424539a22d257c50d2121243c8f8a74a452c2c8712045688a9964b47f16127e694689672f63bcaf8748a918a20c4d46c92152c7796364c1063bc538f62c440ae613d1165cc92af62b4a08d110221a4a4c09412c64fc578473bc3a4628ad14e4553554d45) (k 8 16 0x10d1b243cb988110f2ca2c42389515a2bd6b1ae15e1d4408a71ac4349497614a2c42588684b0b658c098432365f8d70bf07625c16865096578b985b0961b22444d49c952254bf15e25c8b0c50d12544889714a658b98bf1222bc6b89708131e2fc5894108e2bc4b857b9635c4b0d6a18a608d2a45684323e14b2a44695e28a204af97621a294629963bc364528b10a62bc35c579351623d88a96d18a65aa6129272194bf25a43c8d90d04716246c2995e21a17e578ad1ac5da86318538b092b1224841688113f21a46cb096a294a909ca1a36a5e4a727a455351692124545792b12a7785a83b08a2949293d1250ca468b696727a5848a9deb184ac3a8951ae5f84089515a294bb15e21e53a8612a35c6596114e28a0ec7792d5ac2947b5cc83)))))))))
(br 140
(k 8 17 0x6090f0855948a89f9434d450ca78409351623353f2a249c4b48a9a217e334ae8852a438c498a92a249cef0a31c6454a187511b0f6504b28cd22a4285896522a46c51926af9563149281c44c8e94b4998b119a304494e58d919a2c53f27a54417e27442a5a1549291519a19aa898e21e46c9f8851853025b58d18a544a91492e2614b29811d21d25c4428c10ea26a564a798d2ae5c5652ee969513bc2144e899092092264589b14b4ac95124a2a4d14ec28c4787d3224f45e49d88f1721f5251d2146454b88cd4d44f4929513161f44284488d126264a89d22fc588cd3bc184748852822049e8711763045c98e314c3)
(br 116 (br 94 (k 6 12 0x6285588918a15d6113e18a2e4c08518851b5410528551c4559414e45085597d09f6a4a98a987911a27d6d17206252885085055292528a155428c51c5d8891022bc933152108d0af0ca4d44193e284c1) (k 8 17 0x24c304a989b4d44491518a28e26ca19552a607a5455f226294428b19531623050f0c11261262ed8111a2242145288d1265792d4844b49085785787f2344c89094a3c846982335350ab121224358b113a5953f27c2c4498850448c551c9693b30e4dcaf0631260ae27ca18b921ea38b885326650d3b2ec1769d8832fc4ccb592b28e5346687927e4f42bc498c51129685289330e3054908514a2244c8c549c589860fa53c2c8810812a62ca428596045c8a509f26a554528890893264dc93484ab3bc564209653021f43f88511e26c4f84e93d2e21125242c90a5545249d87d154668669490fa6052115147c4ec9689d14230c144908320ea484cd454305352ac1d42a89b08511e0aa454ab06124c2144d93e5089385713e4e9352ec334454a0a5a26a8f93b2fc08c5d83bcb29762648f9350f6618971361fc2ec1a8450f22749f2e4c7)) (br 138 (k 8 16 0x14330e51c898a113913a1e4389131465c85d89d2e2284af0d91422bc388c290f0da1b2afa72588c308d06d06d2e45448d2f29c89d0710fe544359711862bc994d42746192d26a1d49d84092512d1429d9721dc54c4489d1762145c97e44c4998e14211c388b18af13e5c8558812825c50912b18e54c578ab0931566c4b888d24a408498551562562648724e494a156426a578870711065597e2be5049a8a192b26a4fa265e8bc88715624c57c578b9156a893b09d2be38c4788106312e4ed4915f10e95a860e21549ca6a11e284a1a4e2aa23c50c3588f092ce9953526c45c82e87115532c49b22284b109d10a2ac4e43d9470b112e3089d10a5c8a1a125f8ce9412861ac9597112662c50a26688508af10e3145d8bd0af2da63c9398117a558558a117e30c358309871723c85c88d18a5790a17a6442089a9712b2554be8c318a5b4af4e521) (br 98 (k 7 14 0x5544686d30a4944c9511e41e4438b914a25c4ea7a11a186a38b90af10e24c8512e1752122612e2644e97e14147c9c8a115e26e56c6b98728221c8d89b9de4844e43d94f242a39262862ec5f8328bf286958a31254fd3b2a41b49e85d0ea2345084283128e2e4509b133a1242e92d484bd) (br 146 (k 7 15 0x2ed6315717a284c892b28c134e30e313a2b24ad5526e30627471aee4f4dfa760f631c3193d10e2ac6589d0fea991313630c4ecb48958831e430cbf2361c68989d8558c3182478593229e9de25651caa8c31471474dc559872d2ac86197e44d51) (br 178 (k 7 14 0x14f2864fc4686086b1de0d69f95d4f42e22e5692a258cab97b2568985c8c11b238c31c6b96d0fa2bc4d95118249aa62fc47ca185083f89b21d3d06d1024b46891f18e2f4bf0bd23e4fca32ac4ac27c639592ba2f45753d2344f421c469572fcef4ec28c544630209912c22e53d1511025f9de0f22e4778a531cc3) (br 170 (k 8 16 0x6085717628c498e32a65442bc528c112d15e3c8608bb1c6544392da5054322609f32ca88e30aa2f64f4a38a10ee8f95214a1e4518af13b0c14f43f8a313b146c38330b65d86093a13e57c5093b11f66c4ed532a52b0ea272614508a92e25bcb486c8611570ea174a6a8215e2ec549829e84f8930a517615ecd86f26e57cd90af9992daa187b4b423ca19869086c95f1822ed1315117644c3f8d92fcef0a69532c29e83a8c118f47ca9a4244c5f98e2762744f92d1962845785095629457c958a393b2ec578ab0af54c4e48f8af15651cb492d564a312d0f60a950c958a527ca988d48421ca184687b2c64eca52fcd1) (k 8 16 0xf221c4fca197f27a608a31522f447c968871262fca18a08a0a6e46ca1abe5585193f0d917a32d3d18327a28446c9590e3bd5d54c21c2689d2be1aca08bf1de286644b197b0c26845e8b18bd3053d1431a228d2d4ec1c4958968af13e4ac5c8ab12613a9e8bf3bcc30bf2822ae898c31430c3142aca7e2f22b63bc4fa26a989f91f09f50c60c3e93f11e50d6148447c51c9d89d1472bec19370a32c61ed9b28230cbf13723e5449586197e21d5914211e1f45358523e90aba2865e45085c8c70b22f4549431de2be3bd41534364c08ef286286548bd2ba2425e4a1b2ab08a38a928657d394f41f4d18c712127a1429d9133bc584909712724f49f8c350c4d88984921e284bf93d1832821ecab27614150c8f8a117e61b0a2424f4898b892150d954b4a5)))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 118 closedC1_1 (br 106 closedC1_2 (br 136 (br 97 closedC1_3 closedC1_4) (br 139 closedC1_5 closedC1_6))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h111 : c 111 = true := hFq (111, true) (by simp)
  have h120 : c 120 = false := hFq (120, false) (by simp)
  have h117 : c 117 = true := hFq (117, true) (by simp)
  have h133 : c 133 = false := hFq (133, false) (by simp)
  have h121 : c 121 = false := hFq (121, false) (by simp)
  have h130 : c 130 = false := hFq (130, false) (by simp)
  have h128 : c 128 = false := hFq (128, false) (by simp)
  have h122 : c 122 = false := hFq (122, false) (by simp)
  have h129 : c 129 = false := hFq (129, false) (by simp)
  have h131 : c 131 = true := hFq (131, true) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have h126' : c 126 = false := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h131)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129) h115)
  exact closedC1 c hn f1 f2

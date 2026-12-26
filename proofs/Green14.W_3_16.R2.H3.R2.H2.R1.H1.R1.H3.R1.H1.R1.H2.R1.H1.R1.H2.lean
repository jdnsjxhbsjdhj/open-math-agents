import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 121), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 130))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1 (Nat.shiftLeft 1 140), (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2) :=
(br 129
(br 158 (k 7 17 0x4c4ba8b115726645c919b25441365889304396a26c2d4bf22e35c578912a24789f5bc2bc6c8a785721e1dc5f92329c598468665312fe62c3595f2ae45c551172ae274b510f2ae3644e98b0d913a5998218245c9d92516a2e6539ae4f85193317e17529e4ecb3364a49860c625c5789f13a26c5987521e4eca89625c8478c330657c23c4a8e71862fc164588bf12a23c4d94eb397f12e34616447a465cc598b987f45cab) (br 168 (k 7 17 0x2825f44ad6f21e2dea691d15f29e29e9190f25a2fa35d3312b2462666c87925a305850c912629c6091d52429e59cbe96f4ac878af8a729e2c46c8d703a3065657d156998b38ab4e44ac5390f27248c324d90f23058525a3a9715941e4558c918639c438b09652b21612fc6b8c953d3325a43d25) (k 8 19 0x156578792c4498a78e714f332428a594f12266442aca28252caba6a0ee5dc648b0a96344aca4a26a52c52ca712626c6189f1ac344ba8c92964a8cc89194f1920c4acaea588ab84b89b11e53c53aba45cb5274504a584d87388514e2c4bf2ac14e0d4228911361f45588116a234bf2e45e53523a35cc11352962d42fc4a98b0b153cab0fe2253918f26a5dc4ec64abe29c6b9174b430c998c916213a2c49589589b3046b8c95bc4cc338329251022d49a9661dc55c409330ee958c913629c6bac209a4943188f0b321e4acc59712c24ec988f20ee23c5847930c4e4ae92512b2b625cb7a9630ca31ce0f653ca59391332624e428d751d4b12e423ce091d2465348b8b30b3254438a32acd9)))
(br 104
(br 150 (k 6 16 0xb537e22c53d271bf4cc8797118516a27c5d84e899192304ac93d1622ec87ab64cd170bf26656c8b9134d449c5989994f24e9488b17e5592b12b30a4e4b893d2764d51b) (br 156 (k 7 14 0xf20430fa4996a0fe5f8c917645c24e45c16a43c9188d4f4a713d1466c93e176082194aeaca588c91325c8588b92ca2cc2545d93316652c8baea26a2549191627a21c8b92713d10e3656526a194c111d0951269992322e5d41f4c11665a956172254614d90c23042546c8c11725253d2ba12639c3c8b91b244d350b92d51b) (br 108 (k 8 18 0x2524d4262948b944c538a08a7262918b694f26262c274c591d0fab792916f2c52b2761621d49a8ab13512a10d632de4a429c4989b156254c10b526a5048e8c5929086b189e8ab12a6085c8a093d575c10843c89d09b1621ce27ab88bca6a76d4f23e45c45c7389b12a9587612a2ec558b116a45c254bea6a23e4ad1d1711762ac5891716a23e4ad1d6645503c96a26cae92b0d624c558bb4953311f2c611e274b195f2ee2fa4c49509523e469291292c54f06089d29e56c8eade26253d2916523a58a962e255c599292b62c53b43c2bac38c10c3925182a08856642c53323e2da4c4609564a48ea4e31a4ec9384aa56214b889d82acb55c53d2261562cca09134d51b) (br 90 (k 7 14 0x55c8b9272962cc53c5f8972ba5a445c4b84b8bf604538550fa4e8d484f91758c4e8c12ac2ec498b127a29c45cb491e2ad4b09b13b2c50f5bc2c413e87927654ac85592713e608a69952764d5694a413621e4ed3d1662049488f29c4e8ab2e425c2b8a689b11e4f4a713d0c616618d5d2d226c3e9261624f4599562e51b) (k 8 20 0x9894112703927c4cc651622341a83110a1f44ab325642fca592722626c468ab2fa11a1bccc97d0a24286493d2558114b0b32144a88d0ca535691bd2c646cc095f0bf0aa59d332d230e58c8993352d3515921e2c4af9772364f4a694b13105113e4c4408b12da0cb3227a4ccb28bb0b9176be8a59331412be4acab94f2b244c9394b0c47513327a52d3512ac0aea17e53c558bb33a62c4a49192b266a589a95943c93a4a1322cc5c8bb13e0c61fc4693d12627c5585992317ea58871292b2938468ab23a17e2353d0f22464ac8ba9649d8121e0924c4a6ad21312820644694d27a4e85f89b17629cb921429cb387d10e47cb48cab289e8a09634ccab94f29621c1f48f9a52fa57459cafa36c090f1132964ccc096723e4c5694d44d48794b10e44cc095925647c3e88793d5f42fc9389b22613e4d41ac4ea7a49c5991f29c44c939765c88f91710e49cab5d4352be91b254c1)))))
(br 139 (br 143 (k 6 13 0x1721e42ecb797d2b2324a48c1254254771351822d4619330c120c6b861923116478771660ea2d49a9729c929) (br 107 (k 6 12 0x5a8c108f524768791ea4d45745888f2ea2ad3d0c1252938a09752c623ca687913230444c608b72d49aa722724f52d) (br 137 (k 6 18 0x254588af0b30fa25c468830f6204b78bb1222c44797213d2e45646547d08e949822c2304b78b1172648988911762547692949c2ae4f4ac982324364a6ac2968b785aa7a5346489192723d39) (k 8 17 0x4a4c19670771021e4a487d12a9982c2968c1254c907909d12e5b8ab1620ee1fc578952ec4945789711e2e4488488b91b22049d0d927a589862922ac9e8912824d45c89d12a608a09352722da272bb97525a9e8ed5cc5749c8b11564d4608932c2b38378ed1762c44b4b68f52ea524a093512d2da2e47a9752925049a85ed785c8ba8f526aa58ee2824e424c559312724b53d1dab989c85595b2962749aa7a3b56755c57cab8a592559ca692949cb30b9282324608b11812621665888d1062e24d4a69023244d430c4699f30e1345c49a8f23583c8652c4b91351623243044a8c920d6f3645c4ae88111a2c4ed1690b52c43f88908113a25c468b10af0830f64e8c31622344b9726c8c0935304648768f533a524609352b2999314a52b)))) (br 149 (br 148 (k 6 12 0x6183f8a33646085888d29c30c3056510a3d409c5396aab91b19724663cb78608b129c29ab29310b316a30d3555c5947a87926a33a4c4ac8d71821ea58a9e9993e3244593b) (k 8 19 0xa31221f4448d717e0e72264a9622642544b9831ce59c9395111a28c5945a9623b4494b293529e29e4a8b14cc3b45997e11656ca89921925449d8c10832be39c4f8792a2505335f4364ae84393e22ca8ade4e860853876a620c11944c9351335bc2ce20d332dec58328ed4c46b52c5d49389394f16a6193113a0d64d4988c5a7249cd928c2d5130750aa1b41ec408d70fa6c8f52c456c928a709710a204af9512dc1dc4b9860ce6144d83c8a327c6183c8a3226a8a4e1862dd3909112e2043c83a9ae30c7a9621250ea5b8b118619c0dc5a8671629c9da1861863d49a88513abea3e598448f50ea29c4d4d92262c444c4e8b11921ea8f8c149c8b2e429c39c5895b2e68f8ed07724e29c3b4b7226a788f8895244b4608f509b18c4b8c30ada9e524951351822344c8d744c1fc588b722657cbf2cc29c2c49a9b23b4594ae98b3365c5511132de0caa88ed57ca4863caf92a44d4f22d1b)) (k 8 17 0x3d4769252c24a42ec94a4e272244558bb17e2c46089547c17e5a8b9182276a892916716e43d3d2be8d84d8a717e3649d8b383b4cc29d4b0c9176478bd95616e4584f46c85e4c12d23653327430c2788fa725ec458992ad7d0618c916e525672b614e87ac21ce5ec5a93d16716a56d3321e57c2bc9ea7627aa4a3627a2ed1316511a2545d8bf18639c5186187917228ca593b2c2b98a5ace17d12a28d732764e51f13b17243c6b95f46c12657c4ba9659c9c8bb236899660b530a504495812bab3859c8f52c5d89e89d1565f456ca78ab5e41ac9b252608c31973320d620ca729e2c6478ab35c2e42dd290c325457c9d8bb12a10626c26c5530461a7a2c22e423c55cd995f1575f4ae93b2cd3d5cc57c4a96b2f224c53cb18c108624c4b88752cb2961186b3a1e28c35d1327d35)))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).1 (Nat.shiftLeft 1 147), ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).2) :=
(br 137
(br 143 (k 6 11 0x6f13f3b4478d713a4a4738950e72ea5acb28be93913560d5d2361b22c4172be96960d3f1652ee23458ace55cb31a11665d4c59292ae2f4bb) (br 118 (k 7 17 0x2a93108e364298571362d8528d716e22d8718213e53c5dabe2ce2845185085f2f4988d716a4088b91e18325627d531b24e8a68572aa4aca98aa97626c5b98322e4c415ccc9252a64c4a088b30645cd71592626c87a82b9466aca08d93062dcbd2e422c6095f1b20fe4c42b9412f44d99711e8d929) (br 148 (k 7 14 0xb714639c3f860ada5541b473955274554c38b32ec5542ed355343047394d4c49c898935242344cca96272176304c1a2e54c6baae13e15c5d9233064e45a4bc8b32aa61d5315d146364364608fe1ec4d98316e1a25da6a2254f) (k 8 17 0xcd9532be6b8b513a11c4d8c109927259c6095522c594b48d72b22646091b0d718250553272598608b30b260c4595f4fc3349fa421725545a91b2f4648a995f09b2a69a98b07a8472e52114f1ea61caf9662b257c1f48116625a09c3f9355849c97a324bb04e8e253c238a50bd08e2947711e3162945e8fe26a57c5886314a14a5e92108514a13a53c7f3565996e0fe4d8989351662546b8c916227e358a09212a64e42c49cb2e3f94631652c9a95f08122e1dc5991e2be484a09253161cc5749a92523d530770ae5c97611e46c5c93f17617623cb11850da26c9a8a32dc4c8398bb0f620c4388f1352c22ec588b713259a2e13a2346488b8a52ec9508310a26409c4a8b5172518bb345650771361366acb70d72aa588a50c116e1bc4195f1fc5d8738b71822c420c4d96690815c8d9662e4588419770fe09ca30b32ecbd544d9))))
(br 143
(br 148 (k 6 16 0x60c364618c113234443a6a56472cc199921e5e4c5a4224260c2c4909512babea7e18229c5d8b31322d45893f3525549a8f519a38a29c5d8a33453b15d2d23449a8e72aa21d1b) (br 141 (k 7 15 0x7687f13228429c558b52723164497a156274d106711e2ac689352926fc53ace2e653cb588b29259ca394d17a0fe23cc389f9672925596611e618b394e588529491351ea2e627453ca6ad659cd1292558a79412a2274458b130ccd0c30ee3d44c8c114a29c29c649734ac87) (br 197 (k 7 16 0x59ca39332922d65a4c496529e534998272ae96511e63d73266b3947292558a68f529e24a474a69a251ca48b99570ae1eca69310652c4a78d128e4cca49725e81ec5198f21eb393329215d30a5346882717d4e4545732f663d672d24cca4956908504be94d2ca5c8b10a313a538471ce35d2b) (k 8 18 0x28c5d48a9352f49083898708a0ec519a21062cc5fca3b0e739a308326a2f4618a343c1c4928a31ea0d91629f9152f4182b28851ea494519a24d459c9f8f52724d5215cc5449f9392ca3d49a8b28aea8e53cb3a821b22c4e74ac9985884c8b108e518458b32425384c8c31b21389d8a732e5cca79391b21b259cac8b14fca48b28c322a2052b16a768bb0cd16259c4395717a1422c4459591922989a8b31327a8891672ba3d4aca4226a2ea22cb397a2a25352112126a264f5112b58b38cd2a2999562ea644178530e22043c8b50ee3d4538bb0790b130cac8bb1322e4b311210e2c43f81b88728c3b8b314e9593abe8a5))))
(br 149
(br 141 (k 7 16 0x1222348e9890a130c6b85e9928a9390c3142768688d916e2cc5448a9471923445baea2fe6bd8304d96e21c45859a7e2fe5442b99f28e53cc1abe19853c5e88b1a2364b30e61ec4389b16c738c32c42f46c8b322a10c2dca711d2be1cc3d88b08617a544988d129c8a96221c61ace1ae2d45989d2922a251c6b8d108b0ae598e7186588598b10f620c618b7364cd) (br 92 (br 118 (k 7 14 0x9d8b51824e4c29490a72f42948b8bd13eb981895328e5255514d2faaf81896516d262328c31b245c5e857d4f0ca45c5e8f2a58488991424c49f85388328e2748a91630e5ecab9992a662ca787d2ce35c9f28c29c5089911a14c5b88b13a14e2dc5188b0a70a617c518b7116b989d0cc6185b8c313aa58458b626cb1) (k 8 19 0x991a22946b846a4228c5e8224518d71222eaa695d4841ec4d99a2ca3d45b8c32aa65c5184f86309f2f4618a32cc2985f13629c5b41143caca294aa9aea89622d457c4689a8b32dc6cc6b86727e18646b2e0572cc218d160c2740f94b11a5389b09b316608cb87714a30c5195316160c60cd084e29c20caa8a613517a494539222944688935c55490982a886688911a2445885f14e2dc5189b08d186608519aea39b232e306214b71421c46c9471862f42844ecaa9672a665c3293e26d2114928e1226c95511626c4e8af82a87b1b26b9550cc2fa54c9d93e26c5b2c4524e18b30d70d65259730651c524c187728e5b89b33422c4f9468a859c9c97522a2c5990bf8b745c6193a2ea335c912114e1ec4189b14ca88a68cd16e214618b51ea4d48b89b0b50f24d44d9b24843d44d96526a24252cb7132538893041bca08ba8b526a2248a80f88d0e614ca714aaf9af35d33)) (br 78 (k 8 16 0x2ca28cc38e711653ca8852c171ce6bc388b729e59cd915f1861bc4ca2a2be53c439151da1bc738c918219a1a46c88916a0bc648b71cea393326c364df94b14122a598c12663b47704c98228ca70951362343f94b1171a2255831ab0b31866acb393ea88ac8953122a2334b696529a3e93b2aa4c54709b0b31363685989b2545a49d95529e50498a8e192a896207727c508831832ce20ca09869984f88d16a254a714f26254cd79352661620d2ac899335155842c4598872a210e2c4c31463342844c83f8834cc768b10b72662c4cd1e44545a8791462548915116228c418c33257d) (br 176 (k 8 17 0x6b8a31360da564ba8551224848a8fe1622dc2dc909ae39c61a6608b25a5d49897a25a2f4d113522a524b298f0ee3458729c14619a9a96d29a5746b87d1732fe9f9b21ce62c5a5412963644ed4d262484b11120fe294598e703919a59ca30b313e1ac5aa9628e4fcca9852da4eca695f48435cb494932a2d4ba8892c407c5898716a1160c21e47f2f4a754468c3585ba4254cac86316929e5cd4726259cbe93504892519aa393526259c4c4a48b4b2a2349a84c935475990634b5c309a92d5a4cc95913529e2c4cc9b2c0820d4726a4c43f84d8b516e3649a931132669ce8a81e4ac96226430cc08bd454494909150aa448b39750b11b2618d166429c5349aabe39d514cc81) (br 57 (k 8 18 0x1e47393e21c13c3c8872dc0ae7699710e518608b730628c0f87687d1420f25b8891bc4584735c2844889914a2d44a8c90b62ce2549099d06a53c508ed0de29e59c35d210de5b8a51923455f0d11463245285b0de3f8e726c554c08171a21825947691525459c6c99f2ea454aaa42182254588a51a21c318255468a421b8e689ec78688c14ec4c5570951212ea254aa8aa16a2844c96e2f4634c89213441f0d92ce4ecab89987917a688aa83d8d912a5e8baaae608b291516712c688c18ae21c12ca88d14ed8711ca7) (k 7 15 0xa6844ada3d447450a9219d4d43e93b09952c304188d7112b48c18b559c2656d3642241ec43a9616d3d4254618bd1751222d4f51695758915d484b107d31635c2e6c29351aeb68429b75a4d951c3645d45b8c12a22244c8d957cd78608de19a1dc2c43e9310d92a22245a97a538f630d331251622647384a8992dc5a83f8c38b71123b84a94e5e85085089913e599868a8428891162642642b86f28c1f49889f16a608988a130ced))))))
(br 146 (k 8 17 0x1214d4d589d1da2ac22c399332a21e4358a316a5e8528ab2422745e9a20fa5fc174771a226a3444d87754c26cbea7e06d05e2944daa6d593b08516a2445e845c90ac2bf95351c2345c8b70a517a28c2f4b7364a70531362d4508d106d14a344b911e274bb1ab1724c4a48a7176364364538bd05e5fc738c351c9da2a19117a30c4f8d6156538538d92765251559cb31921a22d44d9151b230e25ae6a624cc76899ace18623cb08b5266a48998a725a2ea545351da5654b0bb13e344585510d92f639c2dc2f8a717a2e57351c3644d88f13e59c3fa2a1a25589f8c3292769462ba4b49f95332e2ce27d510618a515619cb30be20d472662ea2b2c196929259d153354f09b1832ac53d5914610a23c5589b484b38ac94f2ce28ca70ab2ce28c28cb93b49d8cb88e95359cbf94f0b38ab1925349da424d57d4ccd7) (br 122 (br 107 (k 7 13 0x1211321462a655494a4222e26caa94f1125a96229258498915115266b3829cb30f627c244599565882ac2ad15244aaa425e89093f16e28ca889987f2524f84f8a30fe4a4b31692ea57499a622a24a49f8672361ec5588f266a788d87f15f25250499a2e485153344c42395f2662a261c732aa1bc51c5396746cc1) (k 8 17 0x32e2dcb083fb163165845b94e2ec54ca59351764e4b0a62156274b296116aaa85b8c129660c5e8a7176236184b293916aaa89d5441e4b089f2f25a4a89412aa2348d8b90559412c43591b13e15627ca0a622845c88d3349d8bb45428c4a8990990b116a5591b5544e53126615526227c4716e2662e4559512aa909352ca6084e9a21825042d4cb8cd13a544c1a2a59ace28219a11c2f88d15534e604a895d2c246c5e8fea38a38d110a2d49ca520911fc369411461621fd83183252524cd2ce8a8a39290fe5d8aa967272162574a496a52c254998a489f2aca591b09d1725748d95117659ca59664d4c10c117652c58883131162a39291466894e0470c627d491834fc9a93313919a6644e8c194b4a4d123d4f)) (br 107 (k 7 13 0x2ea5748a89f28214c2044a91b17d2368a8ed26c304770d919222a564b95841fcca95514e0d929a5c88151c584b389f16e46c5cc3fa928a8aa9152929496608d8d651cd91da4a53f0ae949454ca8ab0b11b21ac9995359c5042ad3328eba97a0d23243f91b14e2646083244c8b7334519b24a535) (k 8 16 0x9517606cca92d3224e44285d9532b21fc5baca55463cab9971ad54c5e8813326549f8a58a5aa6aa80d8bb14e595352c2a38504a49b330e07f26c2c8532ac4f99a30c5389a9762f5150d92aa30c2e4c38990ab30461ab20ee2caa395f33454ca695d1824a48d8a7176a494b17529648cca94d2b231661d292aa1b24a4bc9992824cc66aa61622723354d524d10b90722364e41ca92624a983f9612922acca95514928eba94b2ccbd0e72d630ea385d8558e7342be8a728e594b0aea2825ac69c338c12d69497552d351292a65ecaa9651da2d65cc769cd29252c949765d53f53c1545e8348992544284a89d2362c4238b75942c40cc078b713e5e8ab1368a85c89f1b23048d939156194ed05529646c4c8b717a45476816e8d8d15945245ea2a598d629e2f48a9492a63b4b29174cd67)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 147)).1 (Nat.shiftLeft 1 91), (((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 147)).2) :=
(br 137
(br 148 (k 7 16 0x25ca69392464d4c79872561322c4264d919219a27c1824f89756c684c78a112e3f96613d0e44c8c9182498bb09ea582b96d15b3065345544496116a204bda962aa6a4b29714e47aa2e4c42bacb9710ae56c342c485898b0ee264518d91923059715ea5a56ab91b2ee10246c9c983153564928ad94626c6dc528a314260c368fe24c24cc39162ee1467389b0fe24c9f17648d4f) (br 93 (k 6 12 0x518ee17c11252ca794d26a3e8a12620f2296544af98b29e1acd926a4c5612044d4be837923135254c92ca5449d) (br 118 (k 7 12 0x1dc60c430530be1dca78c11fc304b98989411bc4984988b2621665eabe1361fc49a9e8d94b17e2a646c5548da5a4c42649f8588c10fe9593112a1e44497e4949d09b12e05722c5291717e4e88b8b30ca3d4459822ca57445a62116294a589713f2a22fc9d494b9) (br 108 (k 8 16 0x1250ae57c2f54b28212669c5a896a9e4ad3505985712ec187f16a0ae57c4c91d2824d57903f8860ec4d4a310e14d5b1360a622c2943f8991dc4d8e6a9815c3594b2462b69097a0f2408891164d41e4338531392ae08e544e1a96358b28852ae4c4d598327214c5725c29e4e4b324619c398448732724d44689756ca502f2624e42425cc36a7e359365c8ab8b0a7e2a225c318573165843f8b293d2624955326a24c65cb093d3322c2294aaa560da5452526a126a7a7e2ca53c64561182969662565b49a88112624a4d4b308b1262cd3f0b34b51727456c2643588715e2943188b1363784e8990ae10cad8bd08b13637ae624c56ca98cb8932cc2bc4589a95524d3f08b1262f5310bd1661fcc18935055f09095357c9e9632b65dce715f53d1b) (k 7 18 0x1547a85c8551eac18570fe17235c15cadaae53c2742d44ea464e4578c12a64753f27c594b48d70fe624ac89917e30446cae8c123a9c8594c2aa6969662f22846b955161236b38cc9612a65353f4840d63345982984722cb912a16653d1b0a11312fa2cc508de1b4aa8c10c92c2334aaa462bcaf85997e0ee2e262da9199304518bf0b326a1e44a88917e28c3faf224c254519513254b06d17e574ac8aaaa69683b88b1722cc2ccbf29e8d93a9e8bd)))))
(br 149
(br 148
(br 144 (k 5 12 0x1ea35c35cbd9162d2172ca93b2b269c3694b292598ac8af2baaa85a54d2769f96d) (br 139 (k 7 14 0x4095919a48c48c648cd5245253509735e2de25d3d19a8d8aa98b2a665cc187f4e4998104919a12661b4604b795b2d25659915d1025245a8a12aa364b7b0e0f261c9c8c59b2c49351ac2fa5a49a99a26a594d92723024d4c12cd4b) (k 8 17 0x1322fc178508fe0fe2fca30d910a2745194e19a26c538a34543041e46093229c4da7246c1e4c39692b2334c886693d46c4945a59118257419c6088ea5a8e1021dc5386693514ea5853b320da28c538ae97b0c428cc7a9e26a33451a2a4e82d83a8994e4c114730e4d4a49392aaa8aae1362d261ca58ed1ea51c9936e19a3b54909d17e2346685f9462ba7e13a13660c9909b1665a4988b793155cd794f2c4538d714f1551861dc239315ec62d511aeac8ab9462b22aa4b8e729e1fc539234e44f51b0359472cc988d74fc8b14908b2622744c9512926689894956456cc59554e42844b9310ee26c6ba662aa9e8408ed16229c2b8a302b61c262668a71864e8c587730425c3b8b62bd4b05a4c8923335871ce30c9c8cc9314cc63c26a5955b2e2162c78c105e5992314ea5a9e27a334c394b15d2b216ac484d88b1da2254906516a19a7a8ed2646b17b29e11c9d9231ae2b9334fc9f)))
(br 92
(br 153 (k 7 20 0xac8acabe4fc4d4be95f0ea454768c10c12caacb4e5bc4f4b284b8ae988a104f2e255c3386f62c57c379ae12e19c608a131619416c4086f35c3044c87d29c29c2d8d927a3b8e626262c5093630c4d43799733635c578c118626c1bc4b9021dc2849c8cd12e2bc60a968b88a8d70609411aca58d718626c5093e9085289914227c4b89a92122a5f48b9bf2364fc429411acbd) (br 118 (k 7 16 0x4f93115156458835955262224a312e26c27c8d93906d0e25882d8fa2724fc8b89f23427c890a352c2943387925cd91312aa13eaf816ca78452be262aeaaa30ca497d1ae588cc94913e2644d88912e51a2a2a21644b95d11a2248b833a7e46c22c8a822c6b0de598530be6189b2742844483a8ad93e3d444a961121f44689b1423c982112504bf) (br 138 (k 8 18 0x4ed871922f48d8ba957236988a10a1316234b29871bc4f43495717a2644e8a119a198b288b11a27a54c9c9b22f41f4339510ea2349f1322845189d2cc4c44e48d8d65bc4e4bd96f15e4c48dab626214c3188b33462c989924d81ac5999a2243186c9172ca224359162bc0cc428810e62c44486b28c2c4a135c242134b28b122ccb8a31362741546049c9b22f4bf8c09ab55c28c50ade2dea9866538ad8d72fc16cbd8358b323659c574bda2e51cabab611a2bc3e88514213e51921162224d714913e62ca7931149484b393b61c28cbf5542345f89eb7e15e589650d72de29c5e97b3122995313b1025ec9a93156c554b69310bf4d5870a88a755417a27cd71422cd3d1872da6042984088d14e6ba6a1bf14e6b9354e55704d99a1165895f17ea789a93127226a224d730e8bafa13219a16c3393e5444e8770812ae5545388513262ca78a113a4ecb78e62bc53cab9460ae0fc5fc7d22e1dca795522d23) (br 88 (k 6 12 0x4d8a713225c19a3e89913635c448a727c26c5449e85328e1660f92314e3a8ba85913614c208c32948b08b13f28ea693108d985534909492948113d31665c4689b0a617c55ca38a31164f44696630cf5) (k 8 18 0x1ae2ccb289194f2724588918b1125bc62c8ba4a4c4aa9350312aa53c9c93535c62cab93513f15c4c41d8c30893425187315ead8ee26a26a0f9612a624aa89664f89a9592da27e5655f1571cec583b82f28e1d44849f55424a39caf9024d446cab9212149c9660ea4d4ae93913e989361361ac4296f2aa04d2b2358af86554457a964e49704fa4239ca58a30790ee28ca580703626c8914713635c4d29462cab8653024c45288d136224738d92362a6504aa8a095f51c304e7484304284851321320c49e8bd06d10a6c966a583653928e29650445a425184d93d0e64e43b97e538a894710a53c2b89709b4fc8d84687929e28c8d94e1b24fc6091b08523625c1b4f43643641896630461859a368b8468890a31dc25cb314e0da19c3486096619a4b88926228d3d1671611dc5989188932a56498a7a9f93e3565bca396719a57c25ca395f0de8d8a722c9d)))))
(br 141 (br 167 (k 5 11 0x599671490ee22c398170cd1b22396714ec38199330ae56c3f87316229d5f0c31a72b6598bd14e1ccbf) (br 159 (k 7 14 0x1162046c8ed13a2f457c3685715e3b44c90a182274768cd2541bc3986b8bf16615e0da8e528b396527a9984d92119a2cc458c31823b44e9ea16a1664f4459622644a84a9da1da2549e8ae1ae5bd334745084c89b2be254408bd13d1621da4746695f254408bd65c2f46ca6622d31) (br 115 (k 6 13 0xae9352d24cc61921272534a88d91391320d22c4a722c4d4a99332421cca88d90570fe29c8b57c3222f91512e59c538cd0ae87d32a4b4c919a4d8608c91b2908c307d18233425c9b08e36412ca722d47) (k 8 17 0x1921da5e8731b23344083f96f08e458988cd0f20d611c3386f112999212a23b46c8179164d82c4669150ed115334bd85e4d88b0c11621a46c8a512e3f96603e2545887f0e628259c768b31420ce1cc1f08b254bd29c2c43986b0c9266112398a52f42721fd152ccbf1651ae1fc5bc98aa633454cb695f19aa49350b12ce17c6b8668972045e8774cc2625b5532b6534ed07d13a294294b136454c36459949139136a98c095532a62d6f1531ea4c4c5aceb98508988cd14230c5eace2cc972669ea2e17a26c38e59c5e96626d5519a504364588c58d70b119a4843f8d612c1fc4c89717a2847684b8cd08e598b6cb8a761c3122c43388b59c594caaaa62c5089088a98b2422c4c918b3346b17a0cd1acd386704722c3f8970de2f4b3282182504b28b129d5f03e8895543c8a514e2be4b49090230c35813a1fd8b14a604b127a598bd2fd47)))) (br 78 (k 8 23 0x14b2ae4fcb38731165f41162049b13e5888708925404a4d52506a1543280594a23445cbf95b32255ca384fa9659ca788b87f2ce53c738ee1cc9989b54c52c4dade06927c9d85294d2ba595612fa1f42045287926cb112a2b21dcb789b0fa1049897d30445c9a9326687693d10e0fc2695114207e65c4a9460dc2545096f2fa32e264338870fe0fe4a8a152c330d90a32846f1ce06a1947695509f1161bca526a2e645c45897169454b10b122a4c89514202e17cc597f30622c51d5722a45cb389f29ea984fca59321fd7d2ccc31590e26ac1048d15311a76825caa96522aac8992c45a4a78992fa608348871824a8892fc1cc1dc4493d1750de57cbe92d27e11a4d4aa8871621a89a8fa4c49b22c2f8bf0518aea7e24696a7a53c554c093129e8a8b38a129e9989895d2a64f4d48890824b41a8c127e1f41bc588774cc9b254c9) (br 64 (k 8 15 0x458bd24252c518a51422d45645f84a8a526d331851ea564a49571692ea14a2d4509310b30f2a5b125bc57521292a38a692d14d2da4b4ac9495d5332c41cc448e716a0f2224c30d216659c348710fa668538350fa544458b326429c468c31ce50a2a0ee2c42249b0e219a0ec4b8c30b618c458b21821825394b0c11dc7d0bd14e30456c57ccb8624959105b1863045393e30e4554f2cc51c0850c60cc9b57d3326a6b9b22665448e8a8a2a22c4cc8e92d22a1162949f92d624bd8d216626c16c458b3334618bf11a28e4cc8e92d2942fcb51e435cc09511152b25a51d27e4b4459120a72d45f4b4a2a2242243b986282234bd2841f45087f2ba29c6b8cd26462c9987d13324226652ca693f0ad5d07d2b6264ba9334b435ca79232f66245ea4a17c35c668792d44945e8b6a662351508b0e24b4598a792d28d3536561) (k 7 16 0x8d1da1fc1d8a10de36a4846095d16f31e53caeaca134bf8a12621da1bc908608d72c43ab364d87687f1dc2640f8909ce16a4f4429ae538cd86f0ee61c294608a113e9087f29e1321fc5087728c4b8bf2f40b61d43793611c2985f0ee19a1bc3b8fe25d170752621f44387a9622f45289093b29e55c4f8cd12e3244c8b115c8b))))))
(br 146 (k 7 18 0x4e9a52a213ca585ec66a8e544a597228c50949029c5c88b3654f16a9a8c917e2b252c9e8bf13108b2b26c9725e8a58a717e2248a88125a1cd2117b27e5cc7692913e20458c948ed27a1722c2ad92951c294558909da4a55335ca586696517a22a22a3c84f99a21e4a47691530613ac58565c94914217a2945c9494d4b345c9d86b95b09f8bb1565444baa64d44691d2f42f44d85c86f35c9f4cc28c498a10a127a4fc96a2e0d65e8a713a2fd23) (br 122 (k 8 17 0x2c4369750c11dc6688b2761da59c5393b57ca38a38a52a24e4988bea7a4a54904088b2c44ea7e2b61a45c8d7136116398891472a257c9d94e3b42045ca529089e8cd2529a82d4a488927a3049513d1da4fc5ca422fcbd0bf10a3344e85f97a0aaa361cd3d2762044ec2244293b1625c8815cc2e49e9555fd210bf1162f44097f4749889c893102264a78bb4d50f04f8bb27e5e88b0a722a2ac948539552fd2148c6244f4c117a22a6684f8ed0fe644499154846053509d19a2652909926a204769210b11264d44e8b4a52668a48931211da609664d898859a7a1cc24246ccd16a9485a9da10257ca093d1412851535d17) (br 152 (br 139 (k 8 16 0x4f45888126a13a4a88709f1724d43b92912a24c4e88d893252252b29752c4cd16727a5cc8785881b254c90768d91625043653f2ce48c99a3627c10a3593d1165c8a08cd0663b46c95619a21c5896127a9485895d12a31a4b44aada6bc4e55554cd716130e27ca999b0692ac6443489f24cc781986b21e33261cb48c127ec495f5fce3860887ab25849e8ee0ce1dc358afac654c8a92d09e89b56c58a366b88792d282274b68a48791b20cc1b1752b23b43116132e1947690f1722049f5cc58c4f8adaa62741dc9e95346d670a9a8e24c334ab4e4b3) (k 7 18 0x2d235c4a8ab136664ad97b2e629c6445396757c4a5490931b212a3b5992aa11633476a829f84c89d2be2ba2cc5393b27a3049f92a35d3506b91d27e4a8c594f27a4fcbf2f40544c8a118219a29c4297246c4a84c8b914612627c9b0ee12a28ca718919a2fc61a761463345f89552c4f49d95729665c5d94710229628c6689e89b1463349f17e5c91b5cd3517a8786b86513d13a54d5f1ce53c1cc5089315615352c5594e12a5f97a99923)) (br 139 (k 7 14 0x21e57c25c8d8ab59c254448b90953244f93555443c4f9423162a622c6c96727eb98b9a462463995913f1da304528851422bc589720d648c9fa5214a33446887136284224952acd717905caba5b4968d74a4a495f26a15d4a4a495f1724d4b991b2ce0d8509531da4a46084b9b227e304968951165888e2b65849a8c09351975b46ba5226a4549083392e5c93e25a3168d9294e4b3) (k 8 21 0x2b659cc185589517e234bd1652aa2d45588917e5eca99a72ce8e84589b1852aa332b2966bb8968aa9752f6cb93f2ce62ca48a09352f6254aa92127e1b204c4d95526a5ec9fb2e22cb3956a380bc219470d64fd211427389693b14e1ae26c4994912a5584d8850e2454558772fc3b44a8a71565045f97aa78669590772b65ec2d8631361fc254a7aee51d1b17e3325c4c295d15b17ebd96d4a418294a924548e88d94913e2cc8e8bf0d92e4bd0e9a8e454af85d92912a294a11292a657d550b12b62144487717e153112bba36b98458a5a521cd7f48446c4e8538d922a2fc5e8952aaa7a6a8785584e9651829a85586b06b2360fea994e25c3b87697e5e8508a729e1fc1ac29d211127645293f2e4738972962749f4cc1265e92906b11a4a43f8933164f89094e12a2ac9493f13a3045897e22d23)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 147)).1, Nat.lor (((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 136), rootC1.2).2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 147)).2 (Nat.shiftLeft 1 91)) :=
(br 154
(br 137
(br 93 (k 6 13 0x14a5449684e8c11922e44796515f1726c93d0688c914a594b911e36423caaade27a94a96242534ba9391a22dec3a3e8b94f) (k 8 17 0x15e2cc56d532565848d8738578c911e6b8738479ae9686b9614acb387394130e15d1b0a99a25bc47a96af8b296f0930fc968989552deeb8b288d2f65bc2db1e14624c5788f57cb981986318314a1f8af0b32363b84988f2366b96f59c344874fc2e41c4b325617223cb7a968b8598be926256b396f53c2f46b88b0a52568b85e88d1369f83b94b12a3345a8b323c3991b17916639c23cb78a516a554494d39662bc64a2e1665d4498a51822d4688d915e3253f2364e94f4f42bc968c91023642d4668a315e324930b311e1ea3457909e1ec56cb788f4f4aa8ce98115e3649ca568b8d74a434eaa8872de63ca69671ce2362e42e5411675352119912623c4b9290d963cb79674e461cb38871872cea08e75442e4458930c92740c616c499ae59cb32e61ae518bf4fc59cb793f53d1f))
(br 143
(br 148 (k 6 12 0xf643c5a8c309d1b21666187f0a339c5b4c88cba7e545690b31ce30d0f3341fc27eae93916a6897e25651c5746c8830d92c668a1e11a45c68a7e9e8cb99d3065bcb594d2a2554b683246088b986b6ab690949) (br 141 (k 8 17 0x16a2f4648811723365049908328e25620c5e96a2e40f64f4619922d43045c8a51021952113112135cbd09511e56cd12ac2f46187725610e35d690d72f24c57d2825786b94111e26419cb38771ae264712ccd90a516a2542fcc31691921922d4d12ac578358bf2cc9d08311e2d45e85e8a513a2d414ca484697a1dc91182264b30b3132254438c12bc9308725658ca38b98d22aa69d9b12117228e5a939116738458bd262a08688791ce25c488d71662644e88712a2bc2bc4e8912fc4846c96d2c65e91a538c890f0d93423d4b6a7a484ba8879932ea36490b0e242604c789518614e9586b60c43caa85f90f2d261cba89960468ad64c4b996f06089129a51d5d33e2da8a9392a22da54575242ad8b98d127a2ac438c9182b18a695b282604b59634cc7f) (br 92 (k 8 16 0x3929e55c9e87b0a32424f4204519860ea2ccbd15e6c8409760f630c7393a11e50424435ca315e6c8970bf11627222c908a32f4a717617e334a88c3274552ca27236459cba93f12e61ca78c39575b4b1ab61811a2908f519a1a24fcbf2ac264578bf35c8d0bf27e4846c8bb0bb0c312e3645e89909d710c9146264d718c2cc3c8358c925c6b8af14e2ac29c5597a1ae18c9e8ab21e5186c89725628c5999a0ea2ac518c3282264188912fc56d21664528a695127e1947a91729e4ac28c4b85193a2ec4843c83b29cd10ab1321ac478908a50f2186518af0d66c89d1211565391615628c204b889709720c6b88d0d66c8a092114617e59cc7921234a72f56f) (br 190 (k 8 16 0x2b625c438518970ea344b512612a2d45f95e2ec538ba89f9334f4a088d08328c5d4a891d2d42cc2cd152a24cc1799a11e23a998b33444fcad8651a2908908bf0ca0bd0bc329b22ea22cb59632664745e9a29c83f8bf19a34440a922420be14c9087d2f42ec2eca799130c499652546899222e2cc5a8cd1a23d45f8688b323428c5f8fe4c95622e254688cd08b17133233461a9e21c8b87316a4c8ab8670ee4c4399a72f629c578d10d12d4d90c32ae2ac4b9171760aa1fc2ecd1256a78af3249d) (k 8 18 0x1410c1234234d70bd22e4184c8954545cc9e88b16b266c091d29e1161bcc094f14a5a4484b3aaa39c9508b12e264468c1344d90e72fc3444a85f2ec304488bf0bd0ec4588d29c22c7f03c94f0832e628c8b1021163f86b30c6888b93d0ea24c5048e893344b507f0c65449f97e34e24c438b517e5782044aa2e28c579762662eca723c958438ab0ab19a4cc518a715e6c8c112629e18c9987f324334608c90bb16a40a2e1861fc318710d20e63248aa2e4ac608a722c0d67385a8bb43c505333449d)))))
(br 149 (br 108 (br 102 (k 6 13 0x46c519310d613e54c8d9292d427c53c9d1ae12e5ec4f94f2be0fc528a38a52756109d2ae53d2923659852c8aa6235c0444888b94b2ce599312062826b8c61154c4408b326c45ca996129e1166b93b234b9) (k 8 16 0x9697125c4e87714e55c194488971926b84e8c90ea2444ca622be65c9496f34e08ea38948b914a29cb30ee35d830b916a3242e25ca7261c4eace30e27c304d725a25aaa8b39891462cc59cc31a216a3046189b16635d5320498828cb39863249d0c12aa1b46489d18622ab694d262186344b69315d51b2546fcba95d2a2554a095f1412be2beb08a52de4e8c095b332574a9851af62d44c4b899932eaf8c91ce8a88e8cc95313a585414cc45ca08a096d51d1b2529e831861a62294468204abada4742cc8e8468a309e2cca759c5b4b391d0eeaa8b994731e61d3154c2e44084088d0be538c395118228c8e8d611c29c494ca9c91464e4b908e1ad555bc2342a8aa9651463454f0d151cb79174a54b)) (k 8 19 0x971ce52c2b9171ea4ec8d8ad9032ea2946191b0de39dd32a22ba544d491b59c2d4c994714117e544aeb426549d8af352aa8c48c322e51c8da6218646c4d8af182544c911732a644ad99d2aa1463354f07128e2cca7a6230e5a4c88b522e8da524b42342a8c322e3445f8c912a5a459d9d4cc13e2f4810c9136264668b527a8d84d9670ee19c8b8991922ce0c61e4578c9136c49534f451cb382a8c935ca308d136264bf2e42d4598a317e9485a94f2064a4234c30bf33417e30d312da6249117322e18caf8b389726428cc317e5c84a9033249d0bf1ae27c5e8a494f272598fe8a84c45c95540c264b4894a364cc5548d8b32d44a53925a6882e8a51466b82444d9332929e83593d4a44a49c89b2ce439471332522e635c7f264c109e97310622c4094b3048a88d0a8aa6474a089f11a4c82fd152824f44f88a8b31ae5548d2960e4b92f4a7)) (br 122 (k 7 15 0x3044889d352264b493929227a6945789d2fc57cabab653c3049e8bf19a6b89f95f2664f4908998cd13a2cc988a4a7ab38538c11562f44995b166525731ae8d85d92112109f5ccb396635d1715524222c1d8bd1664941b49c8c113ab994f2620c12e42f452a9217e244688cd1824ea7a17e2623054f2ed0f) (br 146 (k 8 18 0x5f8af2fa574b09492a254cad8738bb32e3646b86bad29f83c8bb1862ce604d117a2fc3e86187717e1f45e86cb5e2fab3a96a79470d733a2fa5bc6ca9633435c66a765441ac5988713b11e58ca99830b66b8598d74f43345f8e74cd3f40c2fc58c68921116b096f0a3966a595311e1a22f42ccae8bd4f45f8a30a32a6166544a597b4f424c9889b334e717517e3649e8cd0a34c54753c22ca392109b28e5a8cd19230c5f89313a13a53d610d9242a98ce8bf0f45ccbeae261d6743c4c4484a393d0fe33446ae629660cadace2ce4d89e92135d17) (br 152 (k 8 18 0x4993d2aa52cab9470be85c8ab29e4d88f13d17a23cd73653f1291721b22cc3da962ecae91513224c5e829c624554a44a48aac2ab8b08cd1825948a8668a34a4e70b28c358c5fa8e15f4f45f861a8e4542e4739975f4b0ae619230c9e96b2e655c24c2f4bc93d58cbd96b32e1b25b4538b92e2a5afab3a1e14e2a61ccd10358c11722bc458bd27a21c7385e8b359cd92529f87395327616654c56c7399a6cabe43d1b0c92d25d48a8af1721ce5d8504688c3334574ba9574f451c6685c9361c4cf99105d2363344549b0fe9eae628e55d672cc534a38b933e21c46ca09472ba9e96714128e8a92935d17) (br 167 (k 6 12 0xe70a70fe1cd5316712627c458b32745c8738c309d55ca38bca76818d70a71721b23244f8b959c6b8bd18657d330d910676ca38a3163182bc8a595314e478b1aaa9493f) (k 8 18 0x6cca591511e2749f85a89b1574543f89309113a1fcd90cd22a364ba9495b5171474ec8d83595513a2cc4790327e46cbf0ab1b2304aa97327e22c5e8b315d51c9d85c8c12a20aa27c60a4247446cba94752413e5a89517a1362e4c111b2ccd913a4550f09097111b344b92922bc544bc89b292608a088d2f452c2f4b93522ca649492fd3314b14b236b6a2eb392911523651c8191711b2be52cb305795f32e46cb328e22a46d672e459c739172ae52ca3992242948a3ac65549f859881abe4a4b995528e9dab627e17a504bea3a2764fd032e651c5948e9472828d8be9411ad2ca5053328e32e534be9410af51c318470fec0a2e23a25420c4d89715e254afaae2fa5045045795f166a3a2e4ec56ca3a3615e27645c2ac8b8af5bc5cd1b244518b50a3156648ea11e3fa2a17252440d3b28e1223051b29c234668c911e4ec818c124c604aa9214a4d7))))))))
(br 77
(br 168
(br 129 (k 7 14 0x15927e39cab98525a53caa91521e09d2cca98ab15e24c6b8c917e4cc87a4a51c51c4c8a11ae604928a08812b2584b696f1412be4949996f62c3245f89f06a264a78e75543b4a106514a3346089728e5997217e1ec3195514a11a334b78c1364438458873245542cca51925bc4397d5c4304812752b) (k 8 19 0x1331150fa2942fccd1421425c89f9829590f10f4941769f8c125a8983b4b11025c45283b87f10e648e719a35c6087387314e2e43047a8cd19235d1b0af44d2121e458928ad86c8d719aafa420f21149088108e16c378a125220caa9731150f6302294b98e70b621d5313f4a439c9496a304cd0cd2ae1629f8631ce584b78c09a732e5bcab86f1cec59551425ca5627e474909290ee25257cab98221d1321e4f8d384f8991dab08738810ee294a38a09550fc4b855d5b2e251ccd0d9304b915b1da53c8a96928e29e4e4ad957555290770de294738bf0e714a365710bf252304812745549483f0d72522fca512927c7f0ad8630c135c56ca38d717e4b962264528528fe1ae5cc9c8bf15f17e9f9293d42acaa94f0fe1bc4ba7a8d8bb15319a2c246d5f1761bc5f9571a12424743f88d25c1ac499ce898a394f0911722fd2543cb3))
(br 189
(br 93 (k 6 10 0x17239c408951a210239c59ae60952ae4c4771cea789095f44c4c44095715726251d0f1472aa4c45a91557c7382a9312ba204368af2ae08e55d5f44d17) (br 73 (k 6 17 0x29e16a4f87a9312c2274948589032ac37877226598a08830de57ca79312ee1dc7384fa2616a44c92931272275172066881fc8129e2cc8989f304578689252ca504a790315e648d7) (br 63 (k 7 18 0x39cba8c913a2fc598a794740c57c399754846093907d28211c408588c1141204378a11166b85286f2cc2cc409560662044b8b314a284768d91823d4bbabe4c42ac598d70ee4c4bba9e8d87a8872622944b90314f2ee24a56c3b8bf2946086f2cc4f8e743c5dc9591b1664c4a7a260d11ae3049f09893d304928c92ad17) (br 163 (k 8 17 0x25225258d3f2422bc3b4d713f1171151b32b658889484504c09312de9f9720b32aa325152ae4fd294ac2e45f8d12524544546c88e2843345f86f2cc4845a8cd08e364d71da27e454b392b1ae334f52720c09792c5212ea1566c8ba96a4543246c85f2921da9094f5053d07391517e594b11324a4595411151ae3646089919ab694f08327e39c5f8ab0cd4a4f52721922ac8a82ccb6a5653d414f42f46c1da3641794f46c8a89d2522a67a88a8ed13a9284c96513a9889488329225c5986309d3d4929310952624397e45d0f0a11665bc8b93921e2ad03) (k 8 18 0x11e22c3448e9211b29c91b27e2ce55cbf0948af27a5051727e95889a9e2064ac40cd908b454769ae20645c2385f88321e1dcab8e722e1986b95722e3780f8668d918255c6f1ae10a1da5ccc115e3b84f103226478688d71823993e12e1bc73855d151da27e9484f94122a4fd2124a8b94f2ac25c5f95f0ce066275671ae2ae254284672ce1dce70771ce8985c98124a4a435cd588f27e2bcb986713f4a492a424ac768a08c91ae8aa2e2be27c6b9672de2ae8ba0626253c13cb32ce2fd0f06d5b)))))
(br 146
(k 0 0 0x0)
(br 182
(br 137 (k 6 16 0x2ca58c5d84f8af1664c43f89919a5951729e55c3245297528253d611532e219a8ba521a22cc768cd0b31171cea094d57cb392b48453cb192d1062bc8b8c124223d390af17e4a51b) (br 122 (k 7 15 0x608ed28e1ae5bca48ed22a55ca3aa628e35ccc8af4a44e88a8608cd27a4e54714922a1a29c8ed242afa362ba1ac508d719a2544b85f5672ba54cd12b217214e54c4e91b102608cd0cd35d2b0cd1622bc4a89d14a4a457c9c96919a274d155c2ac5d8cd17e35caf94151d3312917513a4cd2b129126264d709f175484d115e2ed170cd18258caf95728e28e524aba725550f) (br 152 (k 8 15 0xab9671552ea56c55d0315d29255d1528e5c853496a8e3b4609021030ce454a39622044393a2929484f4b5a5a2c240cc59492ce50468a8e302334b084089d25464851cb3aca68abe9989489488b25a274b309595b4549493313a5c8598b913a4a4d115e25a3445792b3224e4669921a25d8454c92726ba2e172179266504a99a222c5cc4c8d123a504a99665255f1ae2724f4999291321664a4d115b2ba4a44e9331a25c8af45d1b0bb1922c24a4b2a8e46d0f) (br 149 (k 8 23 0x4b4458369952049c9292362744849e9292ca25a214810711024a49d2cc4b44b88b14920494867236274274948948650749088d92913a5289f2cccd0d12c24e422ab094719a9686714f12e0d49098112239c3e8811322aa598a510a162688cd46c948998b122a40c4a891274bf0b31325783f8bf1122845544589913e538771491124b476921204364768aa9732be194318872c51b13a2ae266a3a526083194f2ae45c738a51461dc6888b1332064544a8a31423045793a17e30490a526489090314a2146489d0ba3045f83286312120618cbf0ee1bc51ce70bf2b63b422c22c75236b28538c12423648515728e8aace3463047695d2825244a4e72ae51d5522e3585188b19a1b44089f1823b4a10810772943789f08d93a688ad89f334214c12ccb9) (k 7 13 0x16658439c688a510652411a5994951d2923a48411ca38a38d62846146c96718522a3645797523aa98498b1524b307f16656c6ba428d86897d1671a225459cbb86b56c5092e17514a25d5315e5f43594e0d919a819ae142334455031725255709f19a4b468977236a7a660953245c89d15712a12a1d4d12ec578b39212b6274948969292ea689662ea40c54c948932cc2c4c935d17)))))
(br 137 (k 6 13 0x15b2ba2ec23cbb89706539d6f15d2de9587392b2ce3b45d89322ea09931210b929a554b98810932c298a2e4753f2ae32e534b893f13f204a788f0c908e11e2fc768c92c64b85f8c939c6bd5754d2d0ed12e39d1b) (br 122 (k 8 18 0x172a388a8b7a8ea085da7e28e2ec5853f4c4ab89095d1212ba254bf14254c9f9170338971562744a95359d5b1171826b8cf93d2ce5f4b08a986693d35cb09674fc5f84c95d17624c6689d3449ca62998688550fe29c4a89c8cd22a35cb50951321249089e89889529c3e84f22e11c3f96214e7698222a4cc8115e1621d44493f0e70a6668af2e23b4194768b314255c8b8891326097219a2d4528891824ea560de11c132959552625388b92b1312c4a692127e2749999a2424fc9997e14d1825393f1264e4304498b113129a4752b2c29989d3451b0a38c14f48e8be91b4c50f) (br 152 (k 8 15 0x24c9f8b0a8e3b4358cf95359c3b48a9ae2ec51c5c97d2ea2ea5f4aaa7ead8cc9472ae2923644c8b93344e8bf0a31162e45799210222a2fe55d3d102a9a5a1162ce554cf9573045f86c91505e2fc3b460b2e0d12c44c94e2ca5555b2e5390e728e13e554b29b227440a7e9586c82114e2bc1825c8af2c21826693e25619ca3a7e1ae12a2ec8aaa6182cc96145c5749c89d10a14e4744a88522ebe96116727a4e49f89722e29e4acb393f54c1244c96717e32466ac2b29a299854cb3116254a792b1922bc538359972a61fc408a71ce5f8538b393f12e504d116715e4ad174cc22c4a8c9155344738a736476a3627a274b299717656ca39571612ae8b8ada9246d0f) (br 158 (k 8 17 0x23c5595b0d7272364498951561b44f8cd0c91768b96345456ccf95715b17653c9f8a708f1a258ca78a14cd531570d72b2998ad9734fd614b4334599731724fc8a8931da2ecbf9670d917219c538af17630429cd112a9983f97f1da454b78bb43c3b48a95b1762baa39932dec5a4215306b0a99a22bc2289525cbf97e0b5364448ab12a14e2c4c135d3316643d1d1172fe4848199f17e304ab8e728e5bc3646896f242454ab8bf1ce5387386899f17e53957172a988a9172a6206ab87f2de29c51c53a5a4e8668751422cc8a84f8671b22fc579552c4528aa8b314a2249d564454ab9494752b) (br 78 (k 6 11 0x17534a53cc59030e72ae59d3f266306534769332a62b6534a9aaa26653c53ac21da4cd594b4554ac8b51671665945a876aaad8a8222e53c2fd2d3325bcb095919a4cd15) (k 8 16 0xc919a0de1fcaa9822ca26612a2484d3641a9171da2841948b8e722a28407cad9171ce454b514a304cd27c1e460933142688608d722a334649160ea2344b8a38e714a5a93308e07e60823917192578588a50b114a1fcb98b39ce138330de1622d4ba95d25a4cc3e9a25f8a119a1da3643f8a503f87e18c4c8a511a249668d88d8952ae614ba8a527e4b44c84f8d930253c7389694a0f22848a87d54c27c9f9672ae54c8b8972cc8d8bf1326686c89514a6545f83a97d23a574429532ccd10b3162224a48ed24246cc120422a325211da1da588589031da5f8b293922a28e504a693f10aac86c89f16245451c8a82d11645c9fab2aa83a8b522a1a240ca392122a3387697e45c2046c9ce1bd8b1ac2b646c909392ae51c5786f12e6c8818d91328a8c11da5983a8ed284b9))))))))))
(br 70
(br 175
(br 137 (k 7 19 0x608bb2ea3b46c9230bb0d923d4b1ae55c4e8579612ae35c294bb8b914254c7a975166584b494d2aa59d210d711e19d1d4fc204ba8c10c1112475892d23643647688148427cb39574fd2b13f0f530a9089586c94b17655ca886530aa993f6c4b18935044fd1b) (br 122 (k 7 17 0x15127651c8e8cd0a9ab612a2f4bf4cc6b93f18b14e35d2313f24622499a2e06d2e4b38ab13934446ca72462424e446cba88513a5fc8a86348cbf1aeaa88d9412a248d4f0892722641e4598921cc3288104b8a70f2598af0de1cc418378670c61cc418591221ac508a65c4b913328227c3991b13d4e4519a227439c4c9331421fcb48a307f1465899a35d2b) (br 149 (br 78 (k 6 11 0xed332a089da7a29a5a4d789ea82429511812a209a27c27d03236c5826951141264b496615e29ca159428c458b3294334648b0aa25a51508b18227c598ae94134455c9f981146264648d16a428c578a736555) (br 141 (k 7 18 0x9c84a95b1825f93315e17e17ec585fb225b4a78e70b91162cc3245cb722842e22bcbf30659c5caa23354711d4cd150999473164744494f30e1fd151394844a88503f8431e426485102254bf0a116662c9c91d2aa6889129c0fa2545884b2f4a88b90bd17217a2c44a87b29caf19a6c8ed) (k 8 18 0x6f12e0a63b48b2b64cc5c4688d90b10a62c85e8fa2846b89189c86525c338d910a0d935cb88f21425c43c8d91ae4585d1b927259cd11eca71392da1ec5b49e8652768189919a22c554304b68993b44cc9ea2a4ec9f0369911b259c3292e2149189f0d70aa60c3a8850ca458b295d29a62caa9a2538d60bd1755b450a7a52c488668908cd22e4593e22a5794f20c4841e4429471392ba51cd11ae13e8a89129c2446b8318570ca4b84f2c41d48a9da304b300712e5c42446b17120c20c528af40c2c4d12fc594529550710fa20c509552428a8ed0aa9ae14c48499b022949d92e1a218c528832fc294738a31da55c3049e9652a213e3045fa666b88b0a6a98e61661b25d5611720a308e35c668c1364308ed2141e4b08cd0c22248e8ed2543122e58b2ea54cb68a9aba4746e4cc96927654d5145481))) (k 8 17 0xd71b259c9d8b324253c27c3c94f15e2721e45797e2ac4e8a10bf13a6684f96f20654c508a99225e86b8532de584a9a3a1562f44a97d2a60650962aca9ace2845eab614a0a62cead8831564a93f0950fe39c5288315e2ad0317a5fa429994713b14b23c3991d29e8782745f94e23c15e62c4493e5846085f8b114e5e8951561b220c5f8af1561cc4a88f2064753f35d2311511e2bc5889313f2ac1ac9f8bd1821725795308522a32466ada9985788f2b652cbb96d2cd17))))
(br 182
(br 137 (k 5 9 0x14f0ed1024848da5624255ca894f23e46d3d1234a4364aa9211210ae6088f1212ce39c9594f46d39) (br 143 (k 8 20 0x12e1ac4c89d0ee20c528b91ae172578a314e2aa6644f5152fa55c5f49d8a3264334608cc96515e5c4609729c8304aa9854e4409514a4b306f0c119a5754727a4a9330bb10a2546086cb0a1b2aa86088514727a4a8bf0851225ca565e88f1732564cc5d54107aa524545c8c1156a88579152de304ba85997726659d51044b52624b493930a5744796f236a0ab6266181332694488c14e4649296142c4d49992d2baa9a2f246c9c96f2522ce46ca697125295aaa908529a525223c5c8b99571da534b889559423d7505c99a2743b47a93d55c5a55d2b62b63d4b2a82999550ab1765cc5ac5c8af13a14c5daae59c51c618891ce2ec6b4ab9721cc47a7256c2e4be947555151672ee2e4cc97d2d617623caa96f266664baab622c94a428b91d) (br 122 (k 7 16 0x27643c8e8449292ca53caa8a312a25222c4f9691122764f5155449c816630c4cae25a44093a2c4cd1ae958598ab1325a4a089996224c9c9a22f44cc4a53d0b315623c9d1261664a4b388f2ca5845d9551ae8aa2e27255454cb89672962ec449392aa878a5a2e4a521) (br 149 (br 139 (k 6 11 0x22c5888712e2545284489d1710ee20c458ed2e49f1ae19a30c252668d72c4a58d10cd162344b49292364e8ed2cc4a44e84e99235c598b91625786889110a554bd) (br 167 (k 6 14 0x35c918588b32f6aa89512919a8d9030cd2065bc5f99f17f2eabdaa216256d4d1912ea554b38aaa065353b0bf146334b4a822ce5bc8d8d714e1da4a4bf15b39d391670d717e59ca3ad2998be9652725054b) (k 8 15 0x27a4e4608732a22a2408a69510ea4e89e9672965d45cc9194b0e62042048a9510ea4eb021b85754b16914229c5c8d74cc9c94a2662ea54cbe88b4f49c91d182688608d929631252c9d29aaa8cf8a52aa64435cc89550ea21452a761622fd3327a948538a896916525254d3d14d33e204a991d52d8b094a725d4a58a72cc52d551551023325f4aa93930a5448daca47446ce093d53452c9995554d6739ca086c93d2aa21460835cd92aa1b4428c165c2286c99a11248c818b9a7a59c668bf4542e461cb4922214544b488927a8a8cd0cd0be35cd946c29c1ac508c13443445c89714e458bd9650c119a5c9892cc9d16911b534a089520467c528d93226149e8cd0a315e35c538c69a71321746b8a31423345c9668a9334a547))) (k 7 14 0x999792ea46cb389c9331622ec8e92329c694668612725f8c10538bf1ae224c593948c6c8538d11b235d1d40c54c6149c95b2fa9491523a40cb30891922e42148e860a46ba97a0bd1da56cbbaa630c29d3b24652c54ca590f16673a421b22548d8cd0af5049c9731472e69189ca5225251c5cd392ea55ca596627517)))))
(br 129 (k 8 16 0x1823642fc5e88f14253a9e4fc584d726614e35cc488f1b2182aaa3a2cc48c9993b484504c29472ca574cc86693927a8a8a50e717e59ca094b0bf22aaaa9e0e62c255466a9e454abb162ea53cad9ab2de51cb0a7614a5940745f8c96246c82b8bf14e06a294c49991425c8b32fab88ab99922a51c62ca78a75bc9d8b24e8529024752b1672a6504918a79234cc4845e89d29c2fc2b89714e4f4ed0cd21e54c95a2a5a462ca594127e4cc5388117a484509122464546b89332525) (br 94 (k 8 20 0x12b2360441664884f9b25c8ae8ca3044fc8e93d2ac4846493b17e4ac27c02c3e8830d613cb391f0ee27c9f913364b923a1725588f8d905909e2cc4f8d92e463c4f9472ac7555448ca796723a55c53c9d94128e56c4ecad8c928e59c4ca36204559211121843ca3e4e412e0d65f93927a2de5cd3b1232764849c93d14c2645795356cb90fe3125a49c95323a4f51b1852765a44490295a2a2664f48791523e2ea454a9ad22f228432a722ac2ac2fc8993307356c54cab2c456cb58ab2a665c4b8ad86729e27c7929cb91210b643ca9857972184408ab224f50611530ea094648b924454ca394145525) (br 144 (k 7 16 0x970fe29c6195d1b23342ac508cd28e8a94d1610bf5745c93b23a3d43345c93b4552b0a521e4cc9596911228466a4a17e59c4b8e744c6087a9772364a45acb9a7e1829d8508b12764742c4b395e18615c43946958518e744c5391629a5849f93b2a64a4b7866a2623c5390f27c4744a47f24a2847687a93d30a4fc529253345d84091511e47452873a52334bf0898ab5d48f865304b3) (k 8 17 0xb90b90ee474419da1fc1acd7182172454438610c12c4af08713a2bc2b8831ae518d991b1ae538ad9291ea2bc5d8c31824ec5e4b09252de54c8e8bb13a335131550ea55ca78538d935c8a8a788313a55c4387f12e6189991531635c6c8c314228c3f99a2aa0ca2846688a204c14ac8793e1622acb89532262ee14c3f8ee0ae47c5591b51c23e5c96123651ca992925c47c8a8cd0fe1471fc62c2b23a588a596727243c9d91b13d1fcadaa61221dc8d8cd4fcc311b11f2825f53924a284959152d24a44549e87524a44c2949291327e3c8b289f2a64fc9299a5c9ae2ec2945593f13f2562949d2ba0ea3d49288d86b12554d7919727e59c8a8cd28e2ad39244bf0588d7156489550fa47444c2c8312e423e8a8772aa6193223e55447c162aeaaa1323291d114b8881304b3))))))
(br 168
(br 63 (br 129 (k 5 10 0xd72be3347390f2a629e39d330bf0ee35c9990f2a639d2528e30249457c2845994f5f4b78a72752b) (br 94 (k 7 14 0x8e9150a106615c8ea4a44c7a81e47aa925741f4448c32446c861b0634e51c618d714d47c23e525333d52115512e29e5993314e29426452890a8e25c53a3e1627a97e23e524909332569e8a7a268d8508d712b4cc35d130731122fc6b913266408bba3618669c528a111235c9987aa36a38a395b43d5311b1ea4945f98703f2928f89c95d31e46c9692524654c99a8e2a627c4493325cab) (k 8 16 0x1750c1122284668d92525257b47c9685090f4944b51311b14e4a46195f2a635c8b10f2524cc9f03a83894a28c6697e2246c8669862ea608439530fa4a44e86508714e5184195329e618d722c284238810f61ac4e8570ce21c7384e95529e608c327d2b0489862845286c93a58430e6acc317e3052912d1291822fcd714e52d4f0d914a29cb08a393aaf894860abe18230d4f14e1864a49c9ea4f51b0a71423044e8ad9393d4a794709d49494a1e27a5f49486093d2fa4a52b0ab17d252d389497728256c9e96b5ed2147c35c8f94f44cb3))) (br 129 (k 7 13 0x1ae17e5dc6ba66296b395316617e2bc99a7e43c59c6c8588438c31dc558bd2fc57c9691d1254fcab93b2cd3d06b8972c45989093d27c27a27d1518648427c598973644caaa13e3b4449612de4cc8aa4a1625285e8ed22a264529020b32946c84f98b2c25bd250bf3126d42645faba5f5552752b) (br 94 (k 7 13 0x35c878bf08924a11651cf50ca2940f24f8a10752422848314a2a8990a31ae2fc28c630d722a28e518b31867684f933186449221161dc4f49f1120a30fa4893d0af10630c4487a92865364b905f8bb16a2a89311623a30c5d9531132d48f9b2408454891b222a1dc329321da528588c3284244579268d84855522a47417e8f9152462d5250d717e27246d1516a54cf50b51222fcab9234f4ab) (k 8 18 0x17e0ea12e4acb92264944999a3645d8a50c31ce21c25cb10e71ae4a44543c8991625c85898657857855962284768871ce24c11e474b1102494668911b22e444986909162fa35c7395514a1da2c49e97d2aa8d8aa8b114a8e9612522c24a5250b528246c8e8ed17225a46c8e88104a19a1f4488992faae9292aa2c24a52530c39c5c8771da474a50a11ae2645192917e574aa8a52c52b21e1721da618a516219a4ec9ca2a14a2ec589151569e8588cd13a3645d85744c43c768a113a2945d8ab495530911ae2e4618310c30c35ec5d88e1744ac928a5126668d9484b315f0f62c48a8b6ab24841e4589212528988aa4a29612952c9daaa484b682e95d0b248c90a7a27e4cc478d72ee48c87a4a6c8bb01653d252ab94f13f27a2ac3594b2429990f30c9f))))
(br 137 (k 6 12 0x58a7a2048e88f1611ce54d312462ec304cb99911e1ce9585da829084c9690731a22f4448c13645d86b8b31da2aa5e85897e2ed614b48d94f) (br 149 (k 8 16 0x35c608bf16629635cd922a2622645fa6639c2c4448b3142254488650a123a528529a214a1ac294a589f12e4b4b312a6688a83325a334bf5842c44f4d10ea36473890875192594519ae3346a4688cd2fc364669390a7142344668bf22a96aea1a21744c8329621b25941945886635c3793e1ae204768d12fcc105f88119a45450a5ab08e612a28c65c8b92d2064545294729e27a5644090314a51cd12cc5386697d1122aa40c8a9325f87689e9654b4a3850a666083e89910a4c42c89514622c8b8c13249d07d06a1ac4b83c9420d625c5092a304738990730d63042584e4d125cb112114e51c4e4a48590fa364aa96228e688c12cc648c39491ce34a5c5330a48b15542f43d8eaa38b32fd1b) (k 7 15 0x6086517e25c739751a2236878d728e14f2e21ce2fd6528e68a6628e35d2316119154cba91b11e17546c6695356c2ccd745c2c243d172a646c2b653c8a88a97e3451b2469c86b95311e2eca5a822a645c2722fc6baa651d4f242999ea09d15639d032ba262325530aea624749087343c2fc528c915629c4f89d48c2448a89d31a4844790f2ea5fca38a58a5a42524ac93156c23cd745d3d)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 129), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).2) :=
(br 118
(br 144 (br 96 (k 7 16 0x4bc5496b0c650c9892b09b0fa5ac3c86309f0d615c59a8627651c4cc9b0f250d3d08d1361dc438630f2244588a913e958a189126a30d1f35450c1cca71862fd5312326a54c1982b8932cc5f8c30c31362fc538a91342049693d2864d45f87111a30c6a8f218d3713d262504b991f22e5445f8a70c196f12627cb31352868f88717e54c53ad64dcab) (br 95 (k 7 16 0x1e4418870872541849709a8ee47ca315e26e558a49390da1e44385287929c1ccc58b330e2824bc9992b1fc5ec0392d21e4d8c386126e1fd6d1590f228a64aa24b8348f523e1e49795e58825c2b8cb91f11caf88724629c9b88920465cbe92523c21cab0bd24a29c9593724614e21c4354450c9b88f1e42acaf92f2bca9) (k 8 18 0x811464dc2043d98914627c790290ab19c112ba87d13e166529161e429c3c8830fa2b49e92b262a88fe0b32ac5187913e3886303f87914627c710c65884f8a31661c45594206a50c8791f06b0660fc2e8891262722142e8891262ba6e2a254cb09250f25189f15e2c2494519565484942b2284b112218c468ad354988a892f5152b12d47c07b29a514568931454d43194347cd52bc9b82b43fa3e59c5493706716221c279173022549b2acc911e11e5e43b8b31531461dcd90b12821ec4286b122324568a11162ac21c399371452ce354774ac2bca8966468544489750da2243c8a08b328a2945e9b29b8c90b30ae1cc3ba563f8a295b47c47c988790d626e6488f4d4c3))) (br 108 (k 8 20 0x4d8811422a4bb895a464fc9789722e28c28cab1512725645094a1561e4518a710f0e218c51aa213ea1825ca325e45c9b8ab2a4bd10e26a4dc959431366481569ba6a1dc5188730c45c4694b14647c559511592ee28c9789722e146558318a31521845094a9289193725647c3889b09f2a62cca189b4c4a88633042945092f12527a3049895927225446a3e57cc316a7a89a97506b12e50d2f15728c27c5390f2662620dc478710c6a196223e28cab12f0f2468a28569734c41c4409234ac54c29cb10f24bd43097102af97a21c254ba8b11751565187932428a4acb09314d423ca0877142469868a89a87f2a622e59c33850cc5a3e438b114e26c15cb3aa61dc959822a51d) (br 100 (k 8 15 0x1452924e42049b8b1314a18579312c22ac5fa4626c47cc18bd2868791703193f262524a1a8a1224fc9aa722865052d0a913a29e4cc97a3e272584a890e19cc392b1391561ec458934dd2313628a14648c9aa72878b492d28a2ac4d93745d2504587722e4bc9b0b12ac618a30978ae25c2194f2b64ec9987f2fc25c4e9312a62b64cc9b0af29e15c55a8645d250ad17e4bc5153919112a56549097a82468a289d17a2e458855d412925f85fa5ea193147c354c59450ab93b28e50cb91865149aa6223459c62d5709913659c589aa515394ad15) (br 96 (k 7 15 0x9b2ba2645384389b28e6a9612a61624bcac8d513e15e27c5593545c354578711564d51f25648d2d0aba862ac5387308b8b32ac538734f459c598c30a91aa4d4ab14e2351f47417e1cc97aa64fc2fc5389b2ac9189d26e26e2cc62a2e1568f8b94c42fcac9312d24e4968c992d1164dd232be5444689b15213511a59d1f1662c45f8a713326c62ca90f51024c495ac211f26a2c459b5626ca19691354f4d516f27660cb59332be4fd5347541) (k 8 16 0x22c5eca894314e3c82b88f14e4893508d0bd5ec228d52864d46293d47c9d8b98a721e4dca5a462965851708b24647ca194127626c0ae9f9632a221e4b84894e51c61a6a7a8b512b16626c5894311a26a25c2bc4d88d264558579625f89285589f14e2fd4326a5e89a9868a8a883fa5e2825a5571611561b43f92d4749191f0ab0bf2ae29d4324645c8f97a0e26188b87315e28c959532462c22051d28a6288b91f15630c4e9450519531c44d83683693a2bc539622ac5f4b98ab17e13e2fc53a8617e264979694d4bd1868a97221531)))))
(br 122
(br 140
(br 138 (k 7 14 0x1330ce174378b524615d30a28c318d6866a08b50421155904eab25942585d1c35140d72cebe8caab221c8f50455c1fcab91f1ac55a465884888114e23429cb288d2ac18cb10b12c249425835a4658cb29b25c8a7857a6623caf8ab94526623d3b2c261893) (br 108 (k 7 16 0x56cb2917095902262b58b50dea689b93313a27c274b508d2249583a8b513a59a824742cd350ee1564c44a89d2a20c34dd4d0b31862ac4f83093713a58a8215652c4ea6a1668e98210a304b588b91e28c1165194b2666186b12122e50c9f0c32a229c4f88b2961444891a2b62d6b294507511a2445684313a22cb083515f29e2ccb095715a15a53ad6a08b5a2e28a62c4fa465889995b27613ea19450ab52c1d4a34d4b9) (br 143 (k 8 20 0x2d24e496945171564408198971225bc9b8ac8811221bc0519130a918ba88f092215450ad05a5a9395048e8338a715a59c3a82111e2a4214b92aca681cd3705caba2cca292115e29a1749116aa08b78b525a8e8a28b548cb11ab28a26e5149694f4d48b8850f24e45044e96523a5a8a0890ab25f4558ac9572a22b45751725a4e847921514b108516a27455d170b31169a9392e4c317d0a3134468791372823f91d09d15e2cca29626b89c95115e10a4b4b88791724e4a892130cd51261622246189a89ab020e65f9971865046aa6e17e65c29cbf9175acc08872ac45c5946a89a4d49d0bf26a2644e86b0f630c3c8d52e4c1) (k 8 18 0x24c4091d1373545c89d1372fa63cac94f3062e44dcc31aa24c8f1572be474a49210a797e2e4478d5186878ada86b584f8b325a584878a71562de2acbf186cb84d44b95707701e164378a90c6234831562b22e4c32fc4d4791aa1aa2a49505d2b2484a88c107f13a5655f2ae1565845654b2865045f46a959156aba3a13e35d3b06b89b172ac95b31e8b8558bf2b61aeab9175ac1e44795713e354608af156919621722ac4ec9aa9e2829b83584726215c594bba9e2ce4c5372fc478b486d13e274d729c4dc4195b29e2a44dc4194e2bc29c41956276474b524d33))))
(br 144
(br 154 (k 7 13 0x11a4e4a987911d2a42549e98230e2fc26cc12ac5289f17b1164e42fca71fc4f4a388123e2ac9b8929472622cc3051f26e5492650c13c1049715228c45c9f0252945444a86708314626c4f8871262548111a668ad98725e51c9c8668b913e25cb312519a2941e4558a51cd3730c24c5586309f1ae254598ea28635d1d304d9) (br 142 (k 7 16 0x29659ca982fc971562a6355674bcaf93b15929259c5a4a4abe958d70c2a5630ca98ab11e2fc98a6645c5ac5f94310e35c8b8a52469e85244091735c479262464eca70559391525992b0771564ac498b314e608c3364246a49691752d25e89598636515) (br 106 (k 7 15 0xb386b25e43c9b88b15e15e35ca88e22cc25c518ab13d12222c518692f47f0732f6344968b313e2664f4248692b251cbd98213e3049126c564bd8b312a11e4cc3581b1362944a9a248c2554517a5484d8a8a6e17f5544193d1371822ac579672f4688a393754447a66498bc93906b28a2aca91552724dd2f22e50451c5592d175544518bd8b32aa24c9c952688549393041ac599728f8c3) (br 160 (k 8 17 0x15e2fc3445789f18211e33457a8622c710a191e256544a18bf1a2968688c322cba8fe12d28a5d48a8478b91a21c8d95642e45988b089345470691a23649317e4d85686688b2e45f89592f3042fc9b85ca8624c63186067116096609620b12fd1509b24c7104788b2a2668d717e1846c856942244268fe408618bf15629c9b85c95547ca389587723e2cc5693917250c5b4af9a22fc27c6187f1a22fc30c688550fe224b119d750550922ac568611a23122b4669b229c598bf0970555d4068490e22b4489252e5511510d9162688ad0b133454c1055130c8b15e4682a9752d24e4204449373124e449abe1a447c4b8b10752fc5989f08912e2cc588bf2aca98d70bf4dd430b11150aa20458aea3f8aa97528a2ce2c4244bf166112aa93714e344b9544bd) (br 172 (k 8 18 0xa29750a71365eca18b31722866c9a24546b83f8b330c1161cc9b9362ac2ac713043045982acbd9a224c459231c4574968c11a4448458b39470b926ca188b6741c4c11744cc23c5198354445943134cd08b08b3642244d94313e48c61c4582ca5a2e8af6743c853943136224918af0430ce4b4458af1c5891823a85f8d114722aa186089f07c9517b03648c4f8890c12542695215627c3185195229c2cc458b10fe18c2cca910a4b4d115e35c29cbf07923e1c4508b930ca50b90f22945189f0bf13e15e27c528c6a18a71531165442be174a19023c8890a10f228ca98da3f835c3487b25e1fc358a347c5f84987b2a227ca71612da224a99451462bc3889f17e2acb12a4bd) (k 8 16 0x5d2d651c56aa20ba448c38d222c5144d96115a18c388a305722c22ccd2e4578518b791f23c234b330c14a5c9232fc2044496909b4dc5598211623e5f89896d304529521661c41c45c8d235c448408bf1565485c8b595527254c9d9232a4a714315664cb99450a528e4dd2f2d68f858a2a14e0c11a2285754dc544398b15e449417428c4fa7654c9194717b2ccb114e5c8c497b0c2514918918ab06b0e21f4bcaa25889f2662aa2ac5c93747ca95f4bd))))))
(br 108 (br 142 (k 6 16 0x11716626ca185389b11f28626c45899152598a305f1062cc5389b2d4ab10f2861fc2b9170ee28d530438672ee57ca58b125e45c712ce29c4cc9b08128615c3b8ab14ea99821121dc3e8af8972ae59cb32a66192b) (k 8 18 0xa888111a564124a092f12f67456972102528d71320ba264a8838ab2618488a712a4f44c9824e430c9e88d27233497a1e2b66f4528a908e5944c93d0b325e3049e85989918230d5947c12a4bc9e94b2acd79494dc6ba2e13214a5c85044189f2e4cd48c30cab8b329a1864dd2f0d24f46095928a28a4d4a914d26aa889b89ba3e8784f8d71822cc4bc9b8ea4f44d4689528b827ccd28a29c548b11a291a6213650c3349f95d2a20b3292584a899a28cab10e2746b84b8a313a6184c49b87730c4b8871ae3a8934d426c13c5196615226a4bc9b1425c8d715121e2cc8b8a130ca54944f4d897512b524114b090f2fa165310b5031a8625e4d962a083b8570fe20450c4d95628c9908b2344f446857c9786b16229c8d1331164949b5049c97230d15)) (br 104 (k 8 14 0xa88524b1132ac8449393544f4a385d25a26453a622f4928b386b286276478ab15f2564bd2d12d16a4ad3327a24c59c9895527643c5492b29d1d0b11564cc9291d11a9189888e9252622a4b345c26e29d392fa2fcb783c96f1aa5a44492217e164a39411124e8959413343344e8bf2662949685e8a317e1e458a3a51c7113914a63ca691d28e4689c8d516629c8b92f0d22de4ac538c11665342fc87a728e88b9ad0925c4544a7a9a13711e588591224c91d4c4a913923a162274c384e92d2729b84493923a5ac4b86f31e479572ac274b495d28a4b45a9392ae5994750d1f) (br 92 (k 5 11 0xab13e2649e8a51365394708d28e186448a384e29c91a2a17e47c618a7272608b1) (k 8 17 0x1412a226c409171564dc9889a9410e222e4c42f8b3152559370978872722a4ab10235c619372251f1492ba4e448cb089f2724ac8e9532a42622051d2564d94e0690aa1c51f2664f448c989430c645c50c69136136448995049d12f25645c4c8ab07110e35c3e88792351c999521560544c9492825942744d88f13e4dd0f266a185497d2ca1e48a933292a884f52f28a0f2204a495713326c5a4a4aa28a8e993327a5944888a9692d656496aa28e88e94d2d28f8b896b2b25d4b483e9652b25a51d2a49197e13235c8e94721e4dc958b31152b22ac8f90f26e51551145256474918918811f448cbf1565497a09728e2cd5929247443c9697d23a3898621e2cc8b8ab15e17e2acbda3e4745f45593725a4ac8e9364cc524524398932b22ad1d14747c95aa21661ac9993d21e4b49b95b28e4ad4312b27a5a44c9490ab26e8b91f246a09825888d))))))
(br 142
(br 108
(br 169 (k 6 12 0x13557c9892509f24a26c999314fca4839a2e4ec27c25cd70a615625c9b50c6185297d1a2156998c52964ec2f4548d118a9888109b18a304a593b43ca7) (br 85 (k 8 15 0x1191450fe4645a8bd2249a85a8458bd12e9a84b2465685695116710e204c115219c5343297a418b698717345c3389f8674cc4b91e121096204278bb8810964383f99a1a25a8bd20c21c39cb196a15a21c468670fe6691ea18aa8cd182244335250832ae27c4086723e25d4313d15a50c668a1ade5144b8328669215bca28aa9a87f12109311655c3f97728659ccd2a42446184889323e1c4c1081126304b1464b312109e1fc43959182204588608851ce5bc3f9664d89e9432ca0862c44d96a1621fcb324226647c9194b1022c4244ac94b2429a98b1366083f9212f4a7) (br 96 (k 0 0 0x0) (br 162 (br 57 (k 6 12 0x1625dcb594322e57c50caf83388b17a57cd11591462145a99a30d7509f14e35c35d1f28614e11e50cb11366884f8e733429c224bb88d126918810e239cc511f2ae17c3786b11e39cc312357d51) (k 8 22 0x14b19a34e15c9996f31250d3f1672de978ac94924639c9f915296ab85e8b50a92822d4a48b394621ca1a7e2462a268a5e45d250c50a3162604b38599771ae59d3f5cc53448d59282644a4a561661595cd433451f07d146544458e711a30c6b8a918a8c8538e708914a9e92f12e2ce2ce4fd1f2864641c53d3144384087f0ce0e44d8c5292624568932d62347399a14a39c264b330c46457c499232d62f44b8c35445396224a2d6a49390930ee22d190c89492ce25c9c91947c4192b2be5185a87f12e21c458a3296539a22e630c52ca89234944d84d4a89692ce9f9c347c95a8227652c91917256908ca55422ca893313d166628cd18615950c28ca59331ae8cabe2ce504688b318669d3f13f45c25cb994347c8f)) (k 6 14 0x2661fc9a86911a27e21d4316639c5048791713f2cc73a4a1622cd1f09322e4fc8f84094d2ca39c498459521fc4694e26c47ca33444ec9f94323e15c4c8d713d1221ac5488b29c18c529466287396723e21cc3)))))
(br 104 (k 8 16 0xd659c3396f0fe55c438bf14e1aa2ae28c439651e43aa3219a1d42aa6225e4ac19c4b89359c354598ab126ab88ca2e1264ec919190e716a478b396f14a5ac3f9532465594e9e8a992b25e4fc2055706725a4bc9f95717e559171262323045481623097f11a55953152ab88f29d3316722e15259c518b10fe5f83f91916a2f8a71170aa68cc4858aa227e22c4bc9e9951261d5512442c42487f0ce264b39173345aafa126524a19191622e64f45887f19a17c8722e2861544a88d0fe538488b512628c5393322e47ade21e5cc4b9591172ac5289788f156598528b10ee1fc5397e2b450d2d17a1125ec1622cc5589359c264448b1116abaa22aea199a2864e42fc5d4aca322cc21ac62869693f2d54509f96a4b4489510fe2321fc5f0990b10fe5489c85d22e9689e9822d4b30b32d62944987b0de23c439190ee1fca33551f) (br 144 (k 6 14 0x16b1aa17e60c35ace1744992317d12650c5289b19a6b85f93b12648d0f22e22a4bca88b49aa2949e9454ac4bca993315645d3109e94310e2449987d3549889c949254498a73042cc9989514a5145393121e45ca9) (br 96 (k 8 15 0x9d96728217e2b4238b12465fc8b89f2ea988299570b124655d190988aa3359526aa885987116a24c1025dc9a95550c9189a85f88126a62d3310e52ce729c50c5ccab94321c8b84393f4d4538a49b32b25cc919632863462c4a1a664d51908b0aa234388cc8bf21411c3896a29d8b47cab0a90991522244d8439492829583a8790e2232ac96b2469e855d2b1361ec558af4cc2cd1f2c415e59d330b11369e93f07113627c2b98b2fe599551412aa43c9f96325e25e2c44395631267caf47c9308527623e9593525a35c2c43e8950ea24c2a95e12a0d21d4448914f424c598891328fa72629aa13e2ac4d85594e2865cca491750429c548852aa5449a8398b127a2bcc54c553) (k 8 18 0x17f32a2ae654a92d24cc8b95912a0d25051511723c45c9786b82727e15c4f88f22e9987f01b89f204b594ea983886713629c3f83f8a92f41fc5499a30cab0a904e0fcc785716a1cc2d42685a87f23ca88750ad0ea55a3e4f45849c92d2a22ce2a4b593d2a209e47c8f5142a24cca925a559622764c4919431394ccb48878e712659d5111a15217e154539232ae4b5512042444c96109191e24c9eaa223442ade11e28c498b392b2ae588e713912639d990b158ca58b395e12a1cc408a930222e58c992d446885514c508f1360c4968811322544ac5789b16639cb394b21e2aea193b1511028f84d8950d624d332a42a4851411412a43886b96225664c9d9432ce2bc5589b23e24d3309315e1c44d8a189b27d3d2d4d516b2ae5443f9630911024b46a8a310a51447cb526662845c9d93323c2d4ab12b514b130d19)))))
(br 159
(k 0 0 0x0)
(br 82
(k 0 0 0x0)
(br 138
(br 140
(br 145 (k 8 19 0x5045a8b10b12fc498af0bf16a26acb9331262bc3243d8a317e13b4e63c28c929611064f4b993316a1fc4993e0bf28a5049d9aebb8418ad1161925189313e738ac92b2764f49a8d928a1b23144c9720fa2c45c97e2d4a71710c92d6999392c617e2922fca893d2e2324ae9351775140fd2b28c5445193d0f2224358811222b49335c558558992b2172274a298a13258c5897e5389e94525643a3e0c2949544459aa1162a2959322ea1025c95a2c45a8a284a8b12646c8a09591324d4b929c2c45fca792b14e398588d528253c41b3a2d4bc93e2a25146c89516a2c46a8a72ac5044eca08c91dca289516211a32460541162ba8a794529229ea08519ad0f265c77544b197eab8428c926a2743246c9622d41e4408b513a4787f09d09113a23cb12fc24c5887b146578ae8ad09d0e21d5590af3544684e9614d45a93e26a3545a8bf1921ec4986f1a332e5cc5755d5f) (br 160 (k 8 16 0x2bcc496b12e2e424c5189716b13a2d45190e2b23242db4eb386c94e27254429c9c87f5ac4eaee17e61c2ac538ad97e544c383f85b30e2fc498a715da72eea78588c317515b2fc3588728a5649893d0a3016b593a27aa88c399b16245aae37e13a354cf9652b230eb59ae6dc5449caee13d16262c6a82e9164e4d71812c2b3abe2ee2fcafa9e3165bc5ccb79672ba62c6ab0257cbbaaea18b39711ce55c39c909575bc59c648931ae5bcab8e729e6a84e55f1ae55d454ec24c5395b15b37e37ee19a93262b6274acad6bb8ba8588a717ebb9a759c2e45a96b102274584a297e2ee13a2bcc093570cd596b2b2a184099926a6b4b5ab6af85795927a1dc5695b0af3246c8d51867383089117239c9e8b113d1621557555d33) (br 157 (k 8 14 0x18a262618710519575d535071266204618932c44c4628af28635c4993316264861436932072b28538ab9464f490a6a2b62bc9989713329ee196b324b90d93124944e9511591ce5442421cc8f14e174578b32c4bf0d70e2264b285394f14655c55c994d4b90871622bc958b586f35c2fcb93256f0af2426049a8812c62ca5644caa2a2823cab90f28c40853c8f1594ac4996a2ce5243389721e2ce53c879772aead81c88f29e55cb58af5bc2bd3326a5c859c628a35c4a884b8b787224cb12642c4339a32ae5bc5794329e4ac738c3324d5) (k 7 17 0x11f2d655c4b92d0b099150cb694529e29e172a195b26660ca28ab32227264aca2fa53ca298639cbf09528a0b45f8628d50ea5c8e49453226485c4c917e388519b129e14318a4cc95932b092218658c6292b4c55905f97d1aa3c9690da14e35c188bf12e154b90a31432fa4e9990aa648629430ba5c4649b21ae27ccc8c31ce58427caba8698aea1863646aa7a1b21728796f10e29c354ada3e27a5b4ad9594cd21))))
(br 108
(br 60 (k 7 18 0x1862d4cd4d458a924849289e93b24a22eb088d23c04e538c30c318a2349091e49440aa632430c6291f3424843a9310922b43884ac8f8492b21c4598750712443188310225d351312a62cc978c3112244c52f42cc3189f1020ce2049b24658825955234b9) (br 51 (k 7 15 0xdc908b109f39c3192511723c13e25c618632b21c42053548423450a5e26c45ccd0bd0c623c5389591a26c919625c8648b91322c44785c8912c24f44f4714d427a102b085e1864d4648ca3f8254bd16526a328c32342644692126a2aa09cb924a3249b2ac53c6b9772ce5b48b9232be29e57db72d650c50c9a91f1232924c4628854f423d2558d45) (br 69 (k 8 17 0xd728a53c9d9530a312a5641c46688d2e43188f16351490a3e09f0e25692106d12a1c47395654c5849091a9e8a38c311a28e4093b29e39ca2a5607111f48429cb112a25cab08d1562c4b58970c64089a8d713e1041349d9211025dc6b09b0c65897221c21c4f8d71326689a8971ae64a8616623c9091723e11a5c8c31212a62342442e9592e2484469029a8988ab27654cc95b41fc5888f2e226c4683889129e28c4d9611562cc738c32a623d352461ce30c2f53508d0a316625d351365c98b4ad5f0b91352b21c4598910e62544097a324c5) (k 7 15 0xc315f1866257104088d50c51899abe28635caf8851465c8c350450ca997a31411e234b92fa2829e9611714ac98a6a1ae4acc90b111a3242048f93108d1622acb92a61587381b95514e39cab14120435c738c523c7f0ab192204b58b10c639c18a478fe4885588f0870dc850a38d750caf8c511a54c23c73840ac227c57c1b94310e554478e714e559531fc5c44795328257c5c88d2142f49294127a2c4b510d63))))
(br 100 (br 149 (k 7 14 0x8b0be20c59c459650f23b8519230f626a2f8771065784c8af1ae146448b12fc51cc313624222c4086328e4c423497b3262c5249d9124d49705c8b1142578c311a50c4d93514f2da4ec565350a12a2644428a8a464d5990e762d49143142136494b91862b422c3193b1ce58a426a8a389897d0922ce4eca3aaa13673aa206d116588a3865224af514694629b12ba124999510bf0fe4c85f96714f28e978b12fed48a891f624c58de9515149d) (br 143 (k 8 17 0x2b4458b111209e11c9c8890f22c4af0811122c4bf12e0ea244508991624e4b691a16f0924889911a9a89092f12e3345886b1bf26a63c9783195726a3597ea185089a93125e5183b9171424bcc30a30b619cb13142425242c45088d15a2e4389022ce58c63544564908979212b22444c8831fc5ca6a0792a25789916b3020c4a116214654428458a5a59d493141ad4335422ca397b28628616224c4b8ad5443684692113222418c5c8da50caf604b18234c5286aaa8a25e354b38cd24a2c435ca38911422c4aa8fe1862fc2fc8d15e6245c8551470c333443ad618d350cc9870626dcab8d62bc6b88b50c0fe62456a6a62c0c4c498a9893a0ce21c1d4978be1025f82f8bf10e0962e4890954e5431620970d551d430bf5548b8fe15a2e41fcbf0a308e2fc0b4d4ab) (k 7 14 0xee65c3f90f266266ad91715129e54c3f97f2e66fcad87382f0d64d53b09b276505332fc59c5788712e08b2bc9b0d61720dcc086315653cbf14129ec595706f10e1fc53c3f97e56d5328aa18588a114625c8b83f93327645c6293a2824d49094f286a295735c20c9094f21e48c9895309d31429e1dc27a5e56c9993645c28aa889b22e6b865cab0972f42f4a988743ca78d750d25))) (br 144 (k 8 25 0x23e4ac54cb08711315c4a09022be4ac9789115e2ad2302cd4311a26c8b15906252551334544a98a89450ad28a1c53123e4085f95911247c539512acbd12b28e2cc479492be23e5f4a38812c22fc51d2b234c31592721f4d517b11e28c9186b93e26227c9e923256564b11412464f4890bf15e1f43c89f11e0bf4e46a89f1d427c4b84b8d7504890bd2c21c4998d71022b46688528e1d4488831163542c4af13e31a8629c23e588bf14e48c4ec8f8c314e3345f9251912be409235040e4af92b24a48cd52344aca393d28628e4f4479622826683397e29c9b14119a30c9c89ca2e22e51c8f9ae54c51ca993121e27c4e4b091a26ca71aa9a97212e29c4f87328254c5595f0812b2224a9931156a8819c5589f50c244c5953544711391125448d0a39362043894317a35c4ac62d51136234b114e5c823d5f2da6184d9950ba256b897d11e4cca48568b111a2e541334a1) (br 92 (k 8 16 0x1f43c88b11e15e20c2b88f2665ec4f8ea17e27c9d06b15e27ca7933083132a38c62a659425c358bf5f43161545888119a2743349924aac8e2a88334712c6674ba8990c322e2ac4789f0bd35d9917e54cab8668630e230c28e3348b8c64c93a0f65044f8ab29d351471564cc51c999622742c4d392f2fc9b18713220c4f53b08118628c87a5e45ca986b8a10d62cc538a30b323e4ecb484d8b62c2cd8a7ae6588418730b63344e932ac85649e9892ea5e82186b23e29ea391714e4ca6a6286b87b1462ac4c8c31aa17a3545190f2be6288794e1aa4d9410830d62645f85f9571ae2be2fc3b8d75447113d13d1aab58bf23457c20c46ad64ac4c8418af354264af85b564c50d55244b0bd2fa55c9592527a0bf1ae28e57d6514e5e8d51255048d06d2922c45e8a398b24a146624a4a3e2be9595e099564c494e62a462e650c45d992f25b4564978acaa26283c8a329c53caf95725e25d2b4d539) (k 7 12 0x2c251453d2f2a60990f25e8d728e334408e20c6514a988783f8b31561acb3a5e5f82e87f059292598ab335430ad2ca2ea23c9986d13a3c88b8e712651c9906b0e712a18c3c88f2922e8a49412049997e4d8a79432e64b45e8969731a4b488f0bf07212cb586193b2924082896714e4ec2b94322e47aa611e45ca3a8a194c5))))))
(br 158
(br 154 (k 7 17 0x8fa422ccb48d718a2be53cab94111e47c6b8c318a6c84d8d726e47c6189318a274c10c30c32de5e4be9430aa17e3193a22e4cca19310871261b91f2ac69cb78910aa1065d43d9ae22c908ab11e2fc4d88d1811ce27c6b9753424c42fcc10f24e8c52e4750870f22541084e88d0a21e5752d213a234c52422e4d5) (br 106 (k 8 16 0xaf2d65645649d0ca5142464e43c95925a519121c41d49b15927650ca290f10e26c9f18a254908cb96b0b522e5d420995604b493919522e604a0b3216a2a2564c0862889164791862b242a9205260426c4f87310e5f4918d630c950b311a47d2130410e1ac4189b10a5193312128a2543489b25a2741363c9465883f91710a2344943c8a325a4e8b592d126514b69590750f24b49d2c4b308f93715649895304d11231563143a8d124215e22c918918a307a3a82585d2ea24645cdea423c9592c4b9) (k 8 17 0x4c4618c10ba3443049d25a2ca534b7860879262be89d09d0c614e4dc4498291aea1261825bc61a2e18236468a46242344988bf0c317eb58c1163242918688b324d4d04b43a985274be9825355925413e2ac2ad6515e9184b16b13a618931943445f9230bf1ae2448f1172825346d43289711e498488a327691a6e2d6564224388c31363a8332acb50d712a5444e45195d2c62d25446086324c2d4aeb2a2a24b4ae8b55653731427222427475594b885c5232fa544ba98a5643897222e48c25c5a8ad13a1943686a1b22b4368ba15e9c9595145cc9c91f33e65ca586babe28a738871454ec48c9ca2e2d65f44785d2eab88344c08b93040d43488f27423e1c44e9823445b4be92316635c5f8c1126345752145d4c0891091937574ba98211e30c30c85302344d959424c9097d495410c10e6194664a89755f434460a461862fcb19512ea36442868982558428d918a478a88429824949d5348d)))
(br 108
(br 88 (k 8 16 0xad2a24996b2722e48b8368ab48c2b4be9311864e4609952da1464e4558c10fa64827c73a4665c6896b16623c8baca3a823464a465a4952e22ca48c3497113a5a8b589d0610fe204b784d956274d1081276274b092b30c6488f96f2465945b4c294b2ca48d3709b1925584a95f095344b291e3a86091f2462ac9593915723e4e495ada654b553424c4596b16b272166a6a761335acca86913b2664acca902a09170738ad2725393748c11e2e88b16b11e4689d04688b48c2eaca5c8a081a8b19512764ad4d31e4096b30c35c22c9b12b39cb58ab32545) (br 100 (k 7 14 0x21c9b0ba23e59cab8e709b08a0cc2445707612446a6e2a223e419371364094610e2344e94b0e71452629b8134b588d1544a8e6274a32b450469cc196714d18a4d4458ee958b59512828f93b30c608a293509a28a4849a8c09972ae4d54320c1b84389526cab) (k 8 19 0x30c4e8a714635ca289c8c313639c6098a2a4688a889d12b2b622c5595d15b16a6183113a344499461864383299d10a47cad8a2aba29630cbe95b13e9283288524a5494d4845f45a98110e2441dc90891534c10429652ac2fa4dc8f95d30a48d212d65c8c314646a823021fc5387316a27c5589d19511a608629a14c456c2089190226e5584a93b25627411e104b90ee2547530c4685c98a12a5144b8ab10e23462923256c194615f2b650dd526253c5c5a91412b6928958970ae4cc4794f30c878ab09113a20424450c1a89155c389171e4518ab0a71222744691710e35c2d93b1262acc118ab78489311822ca1fca79862ad370710924c4a0a8aa589d93312e56c3391721e282514ae93339c9b89995647c4dc5c8998ea47c4686b8a74ec9898223e22c9984f982254c348535)))
(br 143
(br 154 (k 8 17 0x2346a8af1862b4538d39994b4559452722d44e8a90c310223ca694116a3569c8ab96d5a4a28a2a5a18a07e354409722a57528c55c5385d18a324b28d48b548c968ab9b324645d6328656c304549690931663250f16ab78609913421343f871302594629413542e4629a912a43d45564184519591725a4478a09b11222cc318a9272be850c9895955c8796925a58d370810c62a45a90f25a70c47a8a12253435d6f1824b4a287509194625d371452e4c914526e3245c9862721924e44d11e2a43a9565f83045c9a11863a86a8c35e521) (br 150 (k 6 11 0x959a92c653cac8b595929e58ca1aee192564609ae2ac5a4ac9632b635d451772ea5653714d0b15646492116b2922bc248e28eaad8b59594cd17) (br 162 (k 8 21 0xb12825bc5f95915915e9182fcb12ea186a09591ae95851af60b15042c45f93162cbda9e50c5dc9b93313755c2fc58957152de9892b210e2fc588812b2ba9211bf26e53cab9161662fc4386aaea55c5c89997726e53c4dcb3aea2caab93aa88378c917e0d628c2f8770bf5d41bc648bf644c193a17e4295914348458cb55342fca792b2665dc4596318b2661aa5bcc4b7a17c5dc8b2c6c89370a9102354588bb95722c2f9a95642745f959545231211213061acab9668b9a237e2b256c249992ca57499b4e6cc56c4993329cc197b12e21c21cdf95959c15d4f14f1674dcaca9a1752fe6fcd3a6e63ca788748c30c5c8c51628b91e18635c4384518a2545d45c9591162bc629522ca264bf8b92b22bcb509ba2e908649592462466a8568919aa4e8c554581) (k 8 17 0x1ae4e8b79373045a85aae21723145a83596f0c62ac4a9375dcc48304c52922545a8872c5590ab85898a214b92de29254537324192595372fa55c4e9312728b9430991622b44996b2f616223c6ba461862344c8b11266085892b11a17260a421722c53904115a26e23ca310e14448cbb8190d24c4ac9620c628ca88a89834e4910b93045dc0c8490d221c98851864962488c11956506926270c648811a22e4234438d11266084793736a5d5212142fc9185f8d128c204b92d5410c52865445489882394153c4792328617550459d31286be9562d25445449cafa2fa28c609261822fd23169182545591ab3322caa893918264a6e3662d2574a08932d4b28c91992ea1943d91714e5b4ab86f157504a796348c90ade25650ca08959430ab286acaa258c3565a85111a304348648c15b53912b32a565213554d))))
(br 98 (br 168 (k 7 15 0x9886497d2e63665bc98a965653714b0e72cec19310d5564a2a562d62623250f1ae5dc5653750c274488af9752ae5f89314e4e4a59630c92c263d311612de14e265371ad2fa5344985c91a2049d0af3055d0d51ce4cc574ba89d12639c468d54dc53a4a2d62bc7385897e11e5945193aa2a4621e6a4ab89d0a313a988b792b2f6ac99113752c4dc43ca789d29c53d2b4b439c578a317e19228c9d5153b) (br 153 (k 6 10 0x9887b1862fc5144689329cab82e4b111a3245654524a355230af12a1225f4c345c2e42e41f94e35c1525f8579ae26d5f08d17235461aae45d35) (br 173 (k 8 17 0x1ce1bc4089b89d29c328c90bf2b229c51873962a292513b09a5ac9c87512d1260fe4c44689b2042c8f239c4889b96f35a274564ca9aa6089b8b50f24ac3f8c127226e4acd52a40ee7389cad664a9a28a13a514738c14ecb19430a732e15267cac8a7136738acb1e60c4b53b53c4945a8c12d24b4274408c111a39c618c90c909311a1cc4d9824a8b907928d750a724a245592969b84ed451462449c94b57d3509292d52cab84a84a8b10fe1ac3b9666189a8952bd17) (k 8 23 0xbf32250ca597116a18c459690f24e4312574a1b0253c4586506b274398b930450ca492d2e6b0896a8a28a0de518b094529e5fa6213a254e7163292514a78109250ca35c4794552c60caf946498af9750bf06e1dcc1aae2968b89b9612625c98629e52ca4969122644a198125a4ec2ea2e4c11222745a95d0c12eab796125a1720f25a88f25a11e498c31d53528aac94d0a92962fc9c8af18615e968274a915e2e5310a329a1862bc631161b44a8578954e4549226489a8598a915ea28a5a5a0612963e995157256ac8d715e2e4c13544e4ca8bf2963241266097116aae8a687d192968ac8308a317e918e62c24b4650a4ade63cb59592fa5844c430a5a4789c89c8d24b4d50539162ce45c9d95e0ca276578732d496a8a2e4b1)))) (br 153 (br 88 (k 7 14 0x4084b2ce2423043044769c4f9390c927227c368d11821821ae258eab28259612de0cc3a96b2d42e46098b2fe53c564c91991222b4368539824e42e4648d111e32aca192274ac92a2d5230c319256c3243a8b911e4da2e11e164198d713e0d657c6b96b0665fd230d734639d3b22e2464ec2fcb589b2a239cc913122e6842a8d5282564d12a40d6344538664ecb551423cad94f14e45d2d) (k 8 19 0xc92ae2d44781346a8c148c4093e4dc618d106b2f24946b9312e255c264b695710251455ab24ec55c7395f2ce2465646b86f5943442e439aea5f4b290a2d41a2594b08e71022d491a6e1bcafa8aa092d0e72fa564a299327611a184929790765643b8d753c2343b96116a5ac234e755d352fc26e969511523445c8f22764b430c609aa56432535254254548af1560414845795b09e2ac4a94f3244dcb524c2e46b94f2764b41022349197e2ce908b50468ab4dc5a94b515410bf11e35c29e52d432b235d574d4a7)) (k 8 18 0x37248cc293904d26e614c115f316908af84c94d4dc4f94f2621ce2e46ba4629e32e9b982ae8b58ad14e23c3c89109e0c44f8b306b11e29caf9a230c534618c915a4c42bc53461862488919313055d25a0b31ae30ca68c926217e2e49125a11a60aba2ea5345589b15a2cc3c9a23aaca2764dc9c89d9376544ec918d70c14dd6d08f24650c9bab22562bca689590f32e56cc1ab25b52d1726a82fca6865136504c912611e4dd230d5564354499592fa325851232ae4dc2cc4984517e689850d12562d646a82564590ad0aa3544d85faf62cca7835a462861ac324d511a738878b3286b59021a25d4594a48894eca681f4358653452b2d614e3246b8bf48c5ec4f9233229895228648c354a19612ee4ec48d5f2929b90f0210e21f46a8c914e35c1f4448712fca948545))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 129)).1 (Nat.shiftLeft 1 135), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 129)).2) :=
(br 140
(br 139
(br 155 (k 8 19 0x2042052f0ba4c40c2a595b28a6ac9912a4f4468488ed10258849982162364b92da344534a59aa0c152c5148e9734f49086c8468b92e625c594608eea589514523a9e858a42328a59af165182ad862ac633258c948c12b64d89e2525948eada5b87b096aca2d4b686a8c92cea29212b218b16a5989b18a59cae96f4f43b4c588116e3d4564768b710227a56cce8aaba8498771921ec5b98208f3d49d52c2dc379592ce1452b275cb39622b624cb392a478608c90f24846a8a295975c77296b59760d916a31597046172459290c620452cae92d1024d42746092d6644896d18b0c10c12d24849c8370cd730b70d2574429792b2b192908d13a214459291ad972ccc3) (k 8 19 0xc51323249e8b92e25845346493d4b47683444f9774f5291752de57c628378932de39c96a7a0e60bcb3a921a224c7693e9788f0c12922646a8f528a28a304931752042044e9da126304979ab2f2514ab93158cc187a8e72c6594948ba9995749092d0b116f2ba948ed1aa2e53d0b91323b49692952460c588a285b05ed78a68471aa304d998b1da3445d82a86f1265346a8ed4f47714d2c65749894959d570bb2925a4ae9591a20811b23b4ae8aa5943b44e8990ecaca520f24a4c08d11aa5d5250d54854b15913d4949091ead92711d1aa3b40f55bcb91aa9a9610b91da3553908d1aa16e2d49d2b2474588930b12624b49e91d364ad8b19daab95f0d52b252d275ccb3))
(br 144
(br 151 (k 7 18 0x4895d29a4b44995f1a2524ac8b39372b65d9350930ca2867045ca6a6c85d9da2b63647689a8d51da9b8ee192122a88ed16717227cc794910e1764b460b5a3447aab61a28d9361ea76ccc89d9764d41ec1ed373b4bf1062b22b4a88b91924d46a93b27239d15) (br 154 (k 7 16 0x15a27c988b90b712e3246098617225cb395d1863b4f51aa0ce154609311812ba9e95939c3552d28a14e39c6197525a5345155947c8d8b08b7116304d78b0af23b44895917d1aa564a2a2a29a9e8768d927a35e2445353d22aa1ae60b32f622d6f37a6d4a28b598728aa6a3e9d8b08d92ba5145156f2ce2e69ea6e0da66459c9b9b23b54b) (k 8 17 0xb786316656ca8a8a1d44885f95b4542cc479614b44e4b08b717625a7a9155c42e45895109f172e29430671821662ed5b2965acb095f2a2a28a8a5a15150cbf95b26e47c2ec934f41b4498a295109623e12c4b97765428611c4f94e56c4bab25ca2a6a89b87715b11e50c9b8bb2fc5ccad8670c24548d95127a8f99214e0ee2dc538bf1669b86496f2865e4ca85d8a716e22c408bf1227aac246c2ccd511b2a4ed0bf16639c4f8bb1b229c36464b322722ce47c408b32e56f12d1731922fd3b2be8d8c10b117632417e9d95f46c46cad92725a4c5612543243b44693b13157d1b09daf6b789f21444cb395f15924e4e48d96f39c2365f4c3a6249c9e9432b28f864a5a1622e4644ad93d11f305750f69d9aa1da36452c324d54f48d92d4940e608e10c3087325a5daa21524e4398308732342a4a89922c51f5154d)))
(br 104
(br 108 (k 7 14 0x6044b9832ae10e10eb18971822754b14b4ec9783f87b0e615d4f0a79762e45982a89b0ee97afa2fa0d446a3a29655c4d8a711e4b49893b27a53c9aa5217246c9491d16644c979ce27a11623a22c9f2ce16c3189717626d6b2ba204b1) (br 88 (k 7 12 0x145236549750f228a4749c9292d41745946d1922fa3253907b27447cac86d0d25483089d1524a823aba8d2594bd93d13e5aae22b25144089b9492ea2d56b2c627a2a46925e39c4eace2722a4a887516a0e22d4408c94a55d) (br 93 (k 7 13 0x3b8c10d24b44f4a293b2a2524968c14a42d44789d2529a84689b8de23a4948109d0b50ac8e94f1892b26045aa7a26e685292be9a89793d26a08129e4dda707263c5456b2b68f88559cd51492ca4ec9a8a912a514368850862ba4ec928bd94327a5cc3195f2765d48515d10a5451f2741bc3487b07b2863184f4b4c9) (k 8 16 0x4088d25a2d4a318221c1d4bf1290e72762e41d5295641e42e4e71222d44695d4d53d06f1922fc19225e989995955715925e738c2a5a2d43542a8b930a4945aae228a44c27c608bf1921352d1ce9a84a4d52762342b27395f1890a2ba82487115a21c5faba2d5350ad25a2fcc94f49d11d2522fc5688d1720772fc5c8f628c398b30b32e24ec28c3194f1721ec608871669a93a0f65ec608ad1fc2e43988b146132599ce1021fc5389d91d1e49e8751351462cc9e89d0ea5a8b907f10a1d4564ba88731e514ab84a88723a19c35ace3d8b3304d51670aa2b4b283197e18f10e5dcbf1223f8753251f))))
(br 154 (br 79 (k 7 19 0x2443896907b11e15c488710b62cc35ae2b79292620915c4599292629e9610574bc4f4989151ce4bc6043a961262ba8b530e21c4a8a925a5d89d8a713224c7393916a4b44e8a294f2862b49c8b52a4d504d8a72925c8b495927410e4ece892f3023d5790b30d61444693a4f42349793d2e4d919925a4f452d1310e1ad293044f42e49710e59c7687f13d1da6acc18c196e25cb30870ae2cca791e2ecc3) (br 84 (k 7 12 0x1452864ec5ccc111b2444bc89b563241dc9d87928c1dcc78b289d21c6acb48b956423c2a8d50f20f26294623a1ec4dc8d8ee2345188d8c5146648b92fd1f1592ba67cc183b8b71463543c8e753c1466a87b16329ecf85b96552d3715d2ca4dca5a269485f91f2ca3148d8a18b91163142391b1713022e46290223648ad22363245b8bb1722fc6a8794e4ed0538872ca474c51922ecd9) (br 89 (k 8 14 0x28c9885110228a454b092f1024e84791b26e47c910692ae5a8519391ab0f21a44b8a32d4468713544ecb78f523e2d44084889d46c4797e29265c9493b1ea47cc308d1494bc738b50a7132234b08b52e24e4d509912e619722ce53c4e83ba9646c4b4b39434bc5f8b285d8e71aa30c4692a2fd1f09d2ca23a594c485d5a4ac85c8c316e1d48db025253d08116a2ae969690932d22753d23629e2dc6188d2d2274a2a962fc4b4c194b26e89a52608d498106a2c22087723a13a584912622f246cc19290452749e98218a3041b8e72ec4bc39c4e91b1da4a83f92e6184b94b1264f43044086b27a4e8ad2dcd9) (k 8 14 0x16f4544086a9610921152ea5e42893b6c53127a4e847ccc97522a1c4b09392ec9108115a3542fc8f8da0e29c95d28a18a29c518c94544544996a4c84c91b26e2d24983b99f11646cb714526c4e88d8a291b24c21ca293210e10e24c610f6564d50a710e30cb2861a6e46c5f95a07726e5d8c929e2fc9d47c5a8328d09692b21449d2362625648e84130230cd516a9e98210e4dc24c738872b45a88d8c52962ec24c8d26e594568b51da5389d11b26e25c9e89d30cd9)))) (br 89 (k 8 17 0x8d9911915149e83c93d684b88812b24544ec59d6f28649c9b88d9371728f85b89131eb28d091b16e2e53d2b2a68b79511391029b91b1391b25c9594bc24a174a28c152c628a90c113e2a44b8e7186978bf1462a23049686093d102625452b23648a96217e23e2fc5b95928a588d29487a9590a710a2d45189318a1821e4a8a969485892d2da3d52f2640f27a92d24a5146c89792d4a459d1f02a89b11628c979520c25a8851b22442c46c9862ec652b20812c4738c313e2ec5f89b9432a22fd7d0de5648f474254498510c22dc29c478a59511464bc349322e45b98a25218a8e86911e2dcbf11f1725443f9860c519427c5f91e2e48a8bb2c4ed) (k 7 17 0x23cc91763b47a8b092753446cb195b29a948a29511da574b292508da8a215292fc5ac9296528a2b627cc108924a50c9c9272e65ec4789f474af93b26ea588d8c917249c4092526e24e2047696f24a47c6c8bf18211630449a6e8eace23e2547a88e957286594ad8c889f1632aee58974a54516a57476ab218a1e46c8c918217e4ec3b94b4dc6543c8bf26e305291432e42c43c92946d2f))))))
(br 118
(br 144
(br 96 (br 106 (k 6 13 0x21c4f9af24e2444a4429431222c44a4a74f424c968a11ea69c284118b30ee2445d88d11c24d391869b85cca69424b45d89b966898a28810a714250c4696630d1f) (k 8 21 0x5bc9491b1132529e89495947c2444691f0b69532b2388ba9b88d9432ce12d2761dc5e967126538bf186b589c8bd34e29c499761764a4538ad11a2762f4b98aa9e89b8b72362f49486509313e96a260ad2fcb38b118629d1f5145249694d05723e9e8a5a2632a1f44891d23e5b49d92f2be8d9430570ca1261eca717e30c204a392d69d3712d25217e50c4491314e0d615d292369e8b684712727a4495b4dc2b453a3ea290a0665ac2c8bd1625f49c83193d224898a296b2e652ca387f14e2fc9193b24e16660cb688317a30c5fa8626a474ad9612464b454d4316624ca58bf44c8112247c69ca883e9350a65e89b1262ec5f8448652865b8c34dc508498ad96e26a2c48e8b74dc2c44d8a116659c43a262b68f8c346cf512d27649c2fc5998317a2454317724e8985387a8bf69c3d4538752253723e1ea30c588bf14e47c24c4581ac5d96e24ca714523e2fcb122e9b8ae28575)) (br 84 (k 7 13 0xd914e4ec598268a71922f494af626a2e92313e3544dc0eca709b11e60c9b99210220ca697a35429c648bd14223cbe89a84129263537252355511e42dca18971360f62dc498972261462b44489312e44c812f44f8d5166458b98891621743b95316e3244789b1aa2cd1b) (br 100 (k 7 13 0x4688f12212a5889689508e234939172845e8a486512e2f45889491b12a508214950da2845ea865b84b4938b71452f51328c19cc3856a6e28cc307726a2144693b06d2765cc9a8790b72da4ed3d2262869692a2865e97e24e1e48d8a392729a5889726a11a51c589350f24b4a317a28659cbd96d2fd1f) (br 108 (k 8 16 0x14d0d25648e8f513d1623693522a286204a693513b23c2dd375d410e1dc812524dc27c2c96624e59c948b687b14e2348112f2cca10b31024dcb115aa888994316e22650c4789310e2c45b9175844d45ba6e4a52d08323e24e19c4b88f89724e4184dc1b86727a13c478fe2dcb32944bcb393723e23e46c9b81d9661ed3d2c4c311f1124f48987714e1c45b92712f1869a8204198bb13e25d7315a4f4b387b15110211c5693d1dc2dc4ba262720e24089f2cd53053ace62c9289293528e254528894dc8991f46cbd) (k 7 13 0x49c50d372be1024b48d9372725989b8a394d0f2939671668f89d9792922467a91f06125a1b45b8971764a89788f34e5649c9665f8930599225144f8a713d0e61c489abe1130e22fc795440aa1fc5194e9391b2f4286969372a24e4d511f10646c408b32520ce4a44491a2be5244a4a496747c4389f106938b713d11229ca485387711630c979174dc1fc368890e24085b8912da57c38a365e84692923e23e939aa26ca1)))))
(br 148 (k 8 15 0x16e5dc4b8d92960ba1b21fd131570fe5fa6e10a1724d88d18a4b41424696d1aa30cc14f4175250a518a4943145aa6e53c518bf23ea484994925a47cc191327a29e47c9e9131865c89b9591762e49e8c3365350d90d928e1fc53a6e494584609512ae36432513151494226a783048d2fd1f4d44483c82a9550f29794f2b23044489789794f3644bcc4a8a9288b13528a5746c91d3222051f524a91531465749694914215228d2508d0bb1aa928a3152ad8a78a11aa4d4ae8a944c4493e25a314ae94513e46c46c968d90d91acb324a12d2929786296d2a65253d1491421ed4b4dd17) (br 100 (k 6 12 0x488931b2274a881f46297e50c8f88f5242a45d91f2922fc898a12f40e228ca28c11022848d97a968544399132f5150bd0c52d65d89c9710ca2f4408911429296d0c115225a6cab645517) (br 108 (k 8 18 0x55c5b88327a29c92a861ea304a18b78c12465c4a49534f4b0a9e1864a829c9e88257c4c89795f12a50c47a7211eac82443288f4f423ca1a725a4aa9372b28e84c8c316e8a88984f23a322284a8ab24e52514b0bb17225d132e64dca785b8c316a2e53d0f52f653c4f8b723e4944a84e89923c4bc4e8f522a44c5b972ac897a729a88e935135135584c124a47c16a1951d2ca4e5370670b12ec4d91e0fa2945891f22a5ca92598929230814742264749a8b5204ae86213e2c216697981226929725483e95926a102574899355c4608b10951624bc1dc598a54f4264aca26a989a93723e8d88d84107a4dc4dc1e8715643693905b88b2ce50c2044b94e27c2944f966a8aa625e4f430a929289a9532e28a97a05c8b7524f522a1761745ea4a2da23a5243292d17a4e4b69660d62842c48e86b2ccb74dd17) (k 7 14 0x1e4a79512ce2645f9592964bc8d8598c317e50c664aa91b2f4354618bf12e29c59a3e0a314e27c4b8912f5530bd2c24f4baa9245d2513525e45d1516217a2cc195272c254c9194b25e46c2649b84c97a27c9a9494b450c9b8bb11b4d452d4947429215c6a89f4b44993545cc1)))))
(br 122
(br 108
(br 142 (k 7 15 0x14e47c4589b12e2cc29cbb11f30c8b8a18570fe1dc49ca187f14324a2d4528b1204b322627a564908a909f10e564599172c48982b44d8b70a611d4322e44c732ec60c3b9131362ce44d6f30461aa61262dc548318bb2ce45d6f0bb1a29e89a8c147c47cc34dc2dc898810812cc4dd170a993b14e599a230d1b) (br 166 (k 6 11 0x5e49795926e59c8f9511510ad13e988ea2c2244509511174b41845d9491729a94a2ae23cac91726e2fe49c8b89f0e6989512c43348d) (br 88 (k 7 15 0x2dc8989b0c1136458478a725a4c49f14311e07caf92a0e247cb386312a9b854d2f11e4f48f847a5a4c44e96624614e9b847a624f454d2d3444bcd393745c548898b328e23c8b9231432ea9d85c8570e646d2f0a991645cc58951529b84a85d0b7226254afb4e48c4f8a49132861c427d5134427c54d912cc8ba5a1362744791f26e988479531161362ecb322e8aae229248c478548b72ae49c9ba2e45565) (br 172 (k 7 12 0x2dc8f8ab91f29e2dd6f0c316e226db95754c45c68a6e14959c5e491a9e44c9b94323e4083494327a1168984bd2127a14e9a93611f22c4e95213a13c2a44f8970ba29cb911310e174539391525a9a212e47c9b82084b91726e4085118c5b8a130c45c3b8b91522ccbb2944e447cb4ade23e9b95315f28e5e49a91f4b445ca49350a74dd3111745499) (k 8 19 0x2c254caf95512539a57c9e85d8c129d670bb18619c598b932e25c0bccb96e166194b095351d4313d12e59cb78bc96f12659a2639a24c528c34dc30d1f09f10e24c5b8c311f15c4bc9e88d10216e2345d8d144c5854f57c3445c8c125a46c9091f22641aa222654c2946194715547d1b0d117257c2447511aa892d1829c85b9370b746d311791824bc9695112613e3345c9862865b84dcbb15a2dc5c8c325a52a9216e2aa6084f94b25e19a2dc56af24b420c53a8ea48a192f0cd25eb091b28e47d312642cc9789f16e274688ad22616e1dc4191311e6685b9862d216e9b91b0412e653c9b91316ea888d8c14e47508b2a2468548d122e2c2694ae8d127246c478b71869a94a45565)))))
(br 104
(br 143 (k 8 15 0x48c938b8a5a4ec184da97927a594b39274742fc304469321463f8b3176475350c115221c3c85f8fe28e2d52525a2c41fc5f85aa4a224968b115c4b45fb165d4664b385395914a2cc49c9d9430de194599522c4968c13551d54459c8e86f27648c1626a91b5ec5755117a0aa2f44f48d8fe0f63545993a2a25da6a28a51c58a4e9884e45c88d24e1522c4bb07f2aa56cbe9666a8a19a72724dcb48b928aac849ca89aa2a2574baab29d8ac8a90bf1fc6046a93727625cdb96b0fe2b8bb4d521) (br 78 (k 6 13 0x6a8570b88830a657cb91822fc2fd470870ea494ac9769a83193d18220c598a51029683c8d52c4564ba8590421249a821c4f8b1166549aa16649c9a86326531) (br 88 (k 7 15 0x3544592311e46c5144f93723628ccd0a709218444c9194717d2461a42a9a528a308bd9552b627c919526a86a8bb1470fe18c5e8d55d42543c952ac8cd4845a851c51cbcaa24c44c97135451c6a83555331e57c5aaa2ac9274b4224969210a52a44c55917d2761f43c92d3425ad491791aa5d4aca7a4dd1d) (k 8 20 0x5a45e88d94907f17a2cd531724ec4688529426d592462921fc3c8bf07510e2f4c108d17e2964756726e9095d4d421422c9c9525144c87910246c1d40d22a44595148420c3a93d4d48d10224e22cac897272528990f25c89510e26a12a21ca924e0fe7389b17b1664d4b39326085297e2d411620c598fe2721b43c91a49c5a97aa38ae9312d25644a88d2722a43494905a8790ea484ac93d12a234348a923d1d28a56c12353cad9372862b62a5131666085185991726ead9471e427c438a90f624e53caa9212344483a88d12553c9089d93926215cbe95950c8f13128e4d53712511e1fc3e8c12cd510870d22b6544a193730459a5a6a84a95b14226256c508b52a22244694e26e484388950fe234ac8a28d527a4f89396a2851328624251c3086d14e514608b5142244b32f4bb))))
(br 156 (k 8 18 0x3b91316622c488991792aa52ca794e30c4f85388711624c4c8a914f51d450ea1664ecaa8cd25e58489a3613528e4b4599765155326e28e2649a88e976a486a92723e5648e9671474d44d41f43a91b122bc96627a2245393e26c2f42dc1cae228e50d1f1122ec47ca3ab2508ae9350a317e24cac8b319a354134c11128f85e84d23a224bb2a52105b8612f23546088fab29094929a1462fc494b98751822fca5a8e9a860846a3e264c49491aa4489a9512ea2fc6189a8b3136224c12ecb903c9725c498949122624b294513247515) (br 152 (k 8 17 0xa296926e46cac8cd14512a2ccbf47c35458d452a249ca592f51c46ca89814f42cca389b09b4f44c88345c5148da920d22fc4c8711162442f8b322a0a18b74ec4ed1d544a38cd22aa48a28b71aa28a5a45d95249c8d89397f2e62749e91b11b3349b11e11e9ba2e5889d8bf92f16b2d224c6086095227d614742cc3589f11e6a85e8a70f2ac88e8d52ec22e514bb56c4d44d4b495b0fe49c584ac8a92cc2c9431866a8358b10ba1fc5d8b717e26c8ba6e24ea2a8e2b65acbc9371512b25d53b28a2a216711c3f8bb12654a6a8f89a91b11e4742849a8f25153d14545521) (br 138 (k 6 10 0x1431362fc474da9132c24089e8ac97e5849192719a478a18bf17a524668615144bc3993b18633423cac88128e58571284244245750920f29285f85192f12e5e8c3564b9) (br 143 (k 7 16 0xa13125d43f98f1664b45e51b2d6145224588bb12e20c5f8b33225493d2f617a2c425c619aa4dd4314549c2e4a28c11452ba548ae9752c42e4174458ad2c4db85893d3726a4c4aea2957d1270f22ba549aa2ba5b4a19371822f62b9b70da5d5594ec59c5986d07b10628cbd1162fc5d8a29371aa2e42444a9662b4c11470c20fe2b86d16b276172458a18fe238bb2a535) (br 93 (k 7 13 0x9317e26c4793717228448c9388f26e2b25c86d142cc93515217a5149b8ac89b092184b90791865085c89f17a4dc4dc92b1a224a954418c3b89322e2a427c9a8ca1622a424c3787713e5987d14e6a8508ad14e2ccb88851122a44d8c32e4c11591265445393515a2248e8348b713622426c4793e28e599622852d) (k 8 17 0x7213c3d91b0ca4dc5645994913b2864dca92fc21cac8b38bf26e308c130c39c9389f1725e4b891d2b224c899370ad0e25f97a0fe49c9d8b92be56c5488f26e6a8a99132462fc28662cafad248cbc83888b19a5cae217e48c5e8b709b12227c918933051d0a10e2254478b93553d0d505c97a46d950fa23635446c3192e236354c596722c49af627a59da70b90f60c61ec3134e48cbf15926c9b88951c4745f92d08f142524b38b74dcaa8aa991152524b08359552fc644c798911254cbdab62aa224ad94959c0ec458b70d64ec4d45b8b90b96f4a48ba08d2cea895516e2aa59c5c98244a6ea38458792ea2c41a9891420f259caa8348e7136b88599674749a85b972608aa86b2fc4d449c919352e4d54f4a7))))))))
(br 138
(br 139 (k 7 14 0x2523344f9712ca31259cb2a8e4bc2424c43b8732f66489f4942924b49084e8ad254c94f45945885d09b11e9c935135316a489a86a8ad1b2274b092951d6328a4bc184258b908e16e175c72ce172c58b294755c97ab61624b4ae95711e3640a6cc9722745645baa611e5d49689d1aa2d55b4f43649089114215a35527494b3) (br 144 (br 148 (k 4 8 0x26a5b45f98728a56ca8923) (br 80 (k 7 13 0x1532861c461861ad210228c3c9722c4648b79132a62925b4399a91135bc9891f09b2a222cb932444c399a91730e22c4b92f41a49c8771922be48ca992f276938498691722c4713555915f2a24bc4093b2622464ec8f23e27a57c8986914e234648c335571) (k 8 16 0x448e70ad2a25c4b794347c47ccd0a3a3e5f84489eaa64c44097a2b254429c564ad0fa5e9aa18650c4d8ad17e21cb38a196704088f186338bd126c381595f2921ce2aaa2a28568a31162dc5f87727a4ec739130b70fe1ec458bb1465eaa613b1265688b354c912726a4f45694311a0b30863b93e24e13ca189f1534945143495b4f49194e17e5884889f12531e5cd5922451c4d4be9c92a2515432b62fc4bcc38ad94327a1dc569aa98a762b21aa38893951116468a89752b62a25d59514712e29c648b15653b0cc8d25153547c4d84794514e1ac5d8c5a6247d492e4324668a191319a1430aa22d1330e398810810ad3252554c338898b310222620535116b089e89f1122c427c4b88991f2c55914313b28e988ba9c90729e861a3e4bd352e4d9))) (k 8 16 0x28a474b388f132564ba8ad27a47c9c83149393b4a4d913113219a624c88a318626458a525c84b44094923a264d924a2c22f6a78812a25142d47394912f28e524a12e25452517e94aa617e17e97999316332494989b223e4f4b78c92763154916727a4e4988be9712b2aea8a3020aa302284b9143524c9162171272899253655313b1225a44bc939724e4d52f4264a78b71864bc2eca292f0d25245393e0f61e44f8bf051b323a89791327a29c3c98a5e8b0a72226948618bd17211327ab79492fa3c86705ca3e64ca19852924084689927ab08ac89913627c66967226584beae20972f4be891186186b0a6219a2e46288b09344d29364514b88d912244c388a2a7218a23e57cb193a5f45d9754c41cc5d840aa616e1d4568972e4bd32535)))
(br 108 (br 148 (k 6 15 0x564a58b527a2c49793b15918a4f4b6aa62a6548a594d2d6564a996d0b11829ea2e11619c5884314e304468bb3444f49d96d2a65549ca421622dca885d9372e26885b5532965452144c4ec9e9371763224f493a928f89f) (br 141 (k 7 17 0xee29c2dc66a4a4ec4d4a893d14a17c1d8812aa5bca992508718a5395f186b385b4c48c50c52fe8ba7a33a5c461ace4841dc61a5e1622d659c6196d16690931554334c396b0c359c2dc61a2ea6a6e26e484a996f2be2dd13) (br 169 (k 7 12 0x294ac9171431fc9a8459592a24ec8b87f1cc978c114b18a2f49e8ac93d09f1162a45b93616a2949e8c519a30c8f50c30c6687f093a8662cbf8d4a5e409669286bcb397a11c688b111e0fe23cb308b1432045996e898448990e623c4b89b18608f50c628ac8b54d449ca49711549c9761622b25fc4f2ce538a58c12c66ac9c9132b21a22c461cb4a924b4b89391825d85894eb289a8b6a42564305394f537) (k 8 18 0xcb96729a61c59c90aa24945f44695f4e4a4865c9aa865241a5671672864e4ac8bba929291352c4e49a94947c5ccd3977292272534a4a3e61d3b17527258d171b12724c42c43791e2d46088113d23e2cc5a95518a50ca5893ace4bc5897a2e22c4459521022d4b58a913d2f2b88c10731224f45696514b2ce4f4c15243025e8a90bb14e30d1f1595e4a5a629a8589492ce4d4b786f09a91f4c49c8ca0ba5bca48b1204234234b11525d8988a90651322c45729cd10b88c14f4a6854ab22c4344b888d18a16e564b2aea3054b179162594a5ac617652c478b10beb5a2e16b166aa9732ce5249c85ac8996d5549a9392b2b793d2761824e54b48537)))) (br 144 (k 7 15 0x48c9d9610d1354584c69232764bc5f9430ea5d8498b725a5dc24c4b9772ce2dcb11ce8989d939292214a288713e24c738d51372a65142493b112524bb1491390b3244a50c117e91873a6a17a224609392925d9a217e304918af92324c5a4a48bf26e9d9430a727648c9391326e2fcbd2c53d0c496d2a630a6f452a962969d8a98d127696a6e162534a28e744d29) (br 148 (k 7 13 0xa298f2962948d95511f5ec5656d25a24aa88304a89664ec8d8ac96d2d64b43f95116d49d1f165182214ca8b516b34614e23cb36045646896b4b53713ea48b69510970bb18225c618ac949276588992cc3349c8c12da68a6e27c214628991622da9696512e2a25b49686916268a26a98968b08b52724b4b59531a23289e84789b6244f0f65b517) (br 104 (k 8 16 0x1225e8a91672924eca18bd4c4968bf12d16a5145e8a944c2d45496224627c598e712326a5645691b136608a50a510e1a4469222ea0d29388d9365a89a89393527c4d88d1132622cc9b97a2e22d444a761a42f49b8c1524bb0b53425ec2e9230b64c4a893907926e1b4919491665e9629e89b96f2d626e355571252ca22c609524ec3553509a9a726eab8ac8a5226a2ace16644cc385e8e765c39c4949ea46b185897d1ce29ca28a94ecab89e9590ee1345e8bf0a95144e4538bd11a2a4a29761d43fa6a26a5d4c493919b36619440aae14618ccc98b5acbd9132c6b3aa227a0fe39cbb9272464d450cc797724eac93d2cea285ad5927a24eb3a6ea48604ba8994d43f8b293517a2c5374c51f) (k 7 13 0x2f44f45e8a92a254c9a89e8ae8d91f0ac96d30a44d3526e6a89b95f2a63542ba2e0f21aa2a4c50cd28655ca88bb594ac8ab97327658cba8d52a28f93d11f1022ce63421c738b75451b5242ed1712f2ce3349b8b3aa22924e49e88f45c6a91f2c531)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 129)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 129)).2 (Nat.shiftLeft 1 135)) :=
(br 137
(br 138
(br 144 (br 143 (k 6 12 0x2cc5ecbe8b3167366a28c28933125acbe8b32355b0fe10622c5088f1762bc938b30af35443a861662725d4a89ae1662b5670c92b2a18e714549d35) (k 8 20 0xd923a2c4a08a10ba3163549a96128a475911ea11662c890b32ce324365351762c4b498b2fa5848e8509aacf86489723a364449775bc15e26ccf97b604154588d915e4f4f51973062ed8f1970d38892ee2dc458d932e2b87f6042bc5e88b13eb992ea98c098f18117e2bcc3a862f622cc08f52dd230b730e59c6b9231aa95861d9726a312b78a29390bd166b7ace2ce6ac8ea5648ce725233a1a45443c91211a5b88516628c17c5d89511228c35c598a32e4b10731462ecc908916e1462dc668d61aa3f83397616e3243f8bb15316627c649411aa2e4bd50c958aca621515053d153282949421122c4a28be8a12a62cc27c9132e1e45197228a0d615c469252e42e529334f516117a2cc6a89893d19a4a46a942464649ce25259caf95527a1723344d88d19225416ea19551e58736527)) (br 94 (br 108 (k 8 15 0x1fca30b622c5d8ad12e15a53cb78e725e2c45304737e35c9c9312de47c58a8a2c25dc65c4296e49c58857c7b1062cc588a324e488a095b23e2b45b8711624682b4af86b0f29a88d1572dc972e45cc584be96f1724b54f16255c574a9a862464bc9288f88922c95a8a14625c4c8a78e71aeb192705d0e616446897132a283b8972e422cab9852e647c93aba4b44b4bd8b92ae57ca19270a631553112a090207f0de2652718a57c47cb78a998a57caf0e724e2bea093929e15a4696e24d1b) (k 8 16 0x2a60c635c59ca09934bd350bf50c132ad9572825b8cb9533322a6518b749c5cc93a3e0b349cc38b2a5e55c49c9795713525e28dab1ac46c2b4a195117e28d2f2aead8a88bf0ad4d51f1d416e1ac6b8af4ac2998a07518a9794f2ce25c5b825caaa5ea984f86b13228c5b8974d5390a324e2fc5b89713212e2649c8c5664b784c8bf12e124568af17612a26531272a284a8911324e4a088b1262fc5b92746c2cea88ad9222842bcab8972be49c3143a8a110c7684b96756d4107515a3b43b8b92e627a5455f0974bc938979671ceada62081122508af2ed53035c4ba5e53cb912f2aa54c5f8b729e8d94506b95927aaf85ccb955c12e2dd1b2a6ad857c97a3655c6b28a98a566483c86903988b2b4518972041c495ac20d218a4892b3543545985f1462bc4b8bf26422c578390962045f8972e439cb19552ae50c8f9672d62e449a7248cb1)) (br 154 (k 7 14 0xa99b24b48c8d395f2e6244a987f39c39c3e9672dea792701797e53c3b8b718a29e2448d8b72520455c4993644685d8c50de1d44b89ea3e49c408b714f24e6c9725983144388d15e10e1dca99272625d9b2244514488b88ad1ae244d91451ae46c5f8c50a32ea274bb16e50d310d716e9c9924a8a0848a624e435cb78430ae6a84e9324a44992d1ce3349f) (br 73 (k 0 0 0x0) (br 149 (k 8 16 0x73a7a1fc1ce2c43fa9e8c9450d515e53d390812b215c6689936416c4d8a10be18c5187f1724e457c738c5102264d954c39c544d70e716f2a22bcb88d95149caae1b218756d571391722c4509971465b96f0fea7a521b23551d15f24e61c7693d29e2b249ca8b062e64f4a289b29e57cb38875bc53c9c8fe15e514a793d2be918b8850a625745446ba8a24a544578432de4e54f0fe94859caf9b28e91611b1422dca28649b29c96113915f56c3f9270c90fe1bcac89d1025152f4c4272979314647691d2542bc919391572b6949271272ce5b8918451025ec50898abe1ce2445c8a12d4939aa2b62cc978b92460da53ce692f10224a584369729491d3349f) (k 7 16 0xfe1a45d8f514217ec78cd12e12eb583f8cd24e5b8ab95f1aa1a4628bf0d539d310c51161e4668b116e1ead799b057ac24f53127225cb909104e11c5089517226caf9570571365ac5c92e2ae4e43e9670a32be56cb924e53c3b8c515a26c1b4a12dc738a78913521c432931264d9))))))
(br 118
(br 144
(br 95 (k 6 13 0x13f26e2dc28c28c4a9372dca197a47c578a28a50f22ec5993f13f0f27a91f15e12a5e96210e57c6b8baa3e2244fc919532be35c8f16e4a49b9521662dc5491f11a2bcc1) (br 100 (k 8 17 0x50c9b8951624fc3691708f10a4943d89b2a40c4399232621f44d9260812142a49513f11e9294228654ca593f4b424cbd0959524c4458509312a63b8a5abe28a4f46a9291671aa4a450b2e939461772a45884488311e2855f24e4b41ac4988f26e4b94335c28c4d8970971ae24c28c4489b16232a8a2a44a84a83691624c4d4a095357d1b08512a194af85e96130a968a0a8a26a0d6cb8bb13628449aa212a54c3288526a5153d4dc26c968a14a4b707b05508e60c4688716e2188b88d10e25c4a59715c4989a89716e26a8b856a7e0a64646aa464a4a914525a4f41425d9530c615d4b2460ae28c5d8652a223c318b74fc7705ba3650c8b97a578a188922e11e518972524dc514a088b8472525485799b12e5ec0c44bae62b535286ad8a19275351f) (br 106 (k 7 13 0x15926224c4f450cb11431064ac9f8a12a4f51594b49488f943129152509350771f44d95e2864d41dc9595225245c34a5a1262a49ba3e5982b43d99f3121aca92ba0d650c9b8b30fa6089f86089b16221cbd9192beb992609f08e549430ce2c4af89b23209f2462cca92322c5172bc26c3b89b85f2c4928a54b4bb) (br 107 (k 7 15 0xa994317b26a3f88514a24ca08a887914a4b8a29432bc9384495315e5489f0a913e2cca10971122bc4f8a92b212e2245792a588bd84702115a4488510e56c2ee5e8af2524987314608e1514dd1b15e1262bd2913e5483c8af14a28c4f8732c4364428b30a628c49929284b7) (br 94 (k 7 14 0x24c8b8b112e29456ca184b85354c8f8e60d65443b88f8bb22e9a94324e4083e84d4b725c1cc9516229491a6e1b22042849a8ad1351825ba6e27ca68b11e454c528ad2862846089f1022bc891272de5dc4f89722e23e225450c124e5442391f047182245bd1121261425b8971cd375642b43589317612e54cbb96f2c215c588508a52ec449022bc4f95219150454c5791228216e504af2a51b) (k 8 22 0x3c93f16e24c1cca514b26e114a10518651365288711e1362942e9624089b87324e25a26c57aa60ee5bca5a462ba9a92a0fe2841fcbd96226e529660ba2049183b94b15f17423849a6e504205231230ee11c7a96110d3f12916e579520ee0ee144348550da1fc438932a42a4bb06512224cb31021670591061ac890f24088b8e64f85d8b096f2a64f84f83c8b110e2248b8a9204935cc9481943a88526a164a19021261dcb707a90226e4d9172ccd915b22e2ec4dcb10f621c2dc5992923626c9b9262c2564448b728a4a49f4b44dc458752361244388d2525084d91b12314254d292bc22e468b126e50c0cc598571162c43d89328657a3e60897))))))
(br 140 (k 8 16 0x988bf12924eababa3245949b9272363b95109394613a4b89b0a31724a48e8b124a2d44096622c4a9b2116354f509517e2742fc408b1324598ac9651324c46c9832a28ea5a13e3d46a8d92de53c9485995d3262a45b9314dc2be4dcbc96d16aba95d3021923d54d27a8d8a58b09652b29b94d29e4bd2d4d42e47a8d505b96d364648f51aa2d471199176324629b116a5d4c895d2444d436442aca12e1fc6bae60f624c3e8973d5370d912e0fe19c3c9752dc4fa5616a4dc948d52ea9e8648991612c4ab9310b13226046c9292629e85b87d2c22545d89d1924a54d4b44c43d4b92fa4a44a53d09f2522dd4b49d17) (br 148 (k 8 18 0x3642a54512e5bc27c4b96f52c4b52f0238a11ea364b7336a785a84b87f52d3705b8d7364b08c115e24a8f81fc4988d53c26c498c49b22345c8a92da9b96615e3d4b793e9a8b896d0d92e2604a9b0a4c455c549532d24d89786f12e5c491a7a1027a8a293718a5e4aa971112284b093d08124a58450b0228a4f49a8d51027a83d5450d62a42f8c555d4b1452aa5746c8d70b22d4cb8c915d1921c4408b331426cb09633060f66c95b19227d354b44b416d4d2d64d49e89eaae1821eaaa8a9102a5a4e8b86294f24a1972dc519b22ba1e4bd9972de315570d53d42dcad94f116182316314850a90c5262428d956d571eaa28978d746d2b) (br 152 (k 8 17 0x2644acbf1760be6a85f92328a2f46a8348991aa31424ab23684588f0971169b89d0bd46c408f22a65146295f28227c49c629532464c8354b8aaa3145eab21e4c109712a1025192715e142254bb09756c504408a34fc2dc2544e8811aa31493aae10215cbd45c0b72363545765c2dc55c6a88127e45cc52a2ada56648938ae8bd1760fe4ac598bb255650b3554a28958599a513a2c4ae9451421543a96e49d170af176919413642bc4089d28a47c8b8a98692821ae9789723e49c28a5b8871264d4aca2e26a544568bb25e47c8b96626cd912d1722a225d4517124e2046289b13a2449aa2e64a4a23656455d5125a6342b51f0792aa35462862982544b10ad1462c42dc958490e645cc10b72a62c4bb3651d) (br 108 (br 142 (k 6 12 0x514499591452a64b4ab9513a61cc8da8245c19cab84988b136a09591551262648b96e2bcc10b10fa54423ca093710e408498b74d45bc9b8a89972de9a8ab8672c452966162294398b745cbb) (k 8 18 0x10221ca08b715328215c4b8a091a204b90a92a22ccbb12a162304448608b11421624bd5f12a26e9389b1451825c5351cc0e4ab95f26a49c4a93a1353248f16128612e6b93d26a24cae88305e96b2fe5dc3a8f56449b8b50a159460c978bd5742f44b8d71822dc4e94f2ca265352cc18257c7f30649c4d95b1654d491a56a8853c4d8a110224c9a8d716a2ecb308924e2c4ac8752f5414b413a1947a85c922585650d72ee17a939a154c3245e8970af0c649ca28975a496a5e0bb17a0ae5c9454fcb794f48c514c089d2a246c46cbd17217624c0c25188715a24c50b12544b705197a23d2705513a2b667cb192746c35cb49792ea46d614d422c35c9388528a224458972f45142ecbd0ae22cc954c35c2b87f2b653c2cc1fcad92728c4b97a24e64a56a08978c912e4d44989b15e2ec4785b9661221bc578d7166294448b712e2ee2dc6b8bb12625c732f445ab226a4f49694545d25)) (k 7 15 0x3b95f0452e610c568570fe2ed2716e2b25152b0772962dcb317a15e2dc4dcb313e46ca895327a30e57ca893d26e2aa8fa6a4ad1d02dd3f2ba2d4bb9352cc4ac49ca893554c6d54517a26a2ba49c4f93a34ab224e2846a85b94b27e53cb095b4aca991f18a50c894b4214214912b215e24c54c4091b12e2a4bd54459ca79270af17a49d1f51446c9f9ab24e2c24d48d8851822bcbd4b4c9))))))
(br 122
(br 108
(br 91 (k 8 18 0x484238a30da22c4c9552862b624c4c9362b4494b31511365e4548368a92cd350b0a8226415ca088b484919652c42c44592112d26e8b9610a793a1743a8850c496162cb10da5984c9369485189d116684448971352425dc9f94315c104308a109b2c69493d12e3697514b0d245cb19772421165893f1652a24ad351352be4fc588392ae4ac4847704592e598aecb82044ba6a24e948459621022944586f16727e2ae4fc8b162358458509571bcaf9662182a4408ee25c2744b95f0ea598aec1828d3f2ea19c2987712e13a1cc4ba2e2ea2843685293d24a35e52d292144b96626a59caf93f1661145295315e28ca956cb916128a5440a97d13724c5a91713a0fa21c578a98af26cb117926e48c9913f2a224c2e8871166242b9792a62743a8af117265350b32a62651d3042943285291d0a11461fc438934a49a95226cbb) (br 76 (k 6 10 0x52c8b8a287749ca99431391714d425d4b23a57ca903b2be2049b1272de2be4d98208b2a44d85989b2c41bc2b8970ee4e49a99a518af) (k 8 16 0x12926a45c8d1425482d43f94f4a4a29661423989501b10a4e4a785d1390ba3189b1521664a45089b2ec5a9a20ea46c8e82b9762bcc104096129e9a9391350d226c3a9214a45188d33427e5c52d2ca04762d291212be08496840892174d123247448424d172ae136939821025642e8492e426c9392118b4a46751d09708b5042b43a84b847246b8a5a59426e1744992b246c5a526684d8af91e22cb928c24c4d8499662464fc4dca9a5a5948c92a12648c3f9525d8328a925248c608631362d4458b912e579620d257c228b12b618c4d88f08f5bc3391f12103610c8f87b16249ca304d87d03488d2e4770fe2bc4395222e2144d894972244b30e607354c3d887254bb06313649c4b89b92710e47cb516224c3f84bc5195226c61d672ae13657c2388319c3789aa2e25e46ca986f30e30e20c9a96560caf91f49cb3344a5)))
(br 148 (br 95 (k 6 12 0x4c8a28990a567c8d88712e4e84c8a92c45d80fc4389b2748d8bb05894b2048d966a98928d126e2cc2cca7854a6e4e8bb4d416661d431ce0ee54c5da6e2dd21) (br 106 (k 7 15 0x13e4b43f89aa361d49c92136a504a598912d26a4849309928624cb689b11b2a4b115724e52ccf8a2893a425891903589d1174954529e50c9b92727254c909525d83c92715e2149c84592b2361e442941224508752422860ac5789b2c4b9) (k 8 23 0x408412d225c5acac9272f64d44094f2365a4969321d415c3e8750a21044c93e2d25289687d14a47c3086d1523f93924236e264369171362a22a52f05d52c4d454a9e4981b12644d8a35148d93a5c85456104b23625c4993226c474474b34842cc48c6b0aa46ca92c450c9389b0da2245891f1265a85489d33e48cc484e89188525a2744123a4f8428b51524b44e9265d88b92b24228c49c1f8550724d45194b23625c4d93a47c2e49289a88512e1a4484a11524996613e5a892893242117092409122644ac908cb9212a25ec4713750ca983487510a264a093a5c96e15249c274a324627c484b717111e54c55c9797115724eb598f126598938e727c61c4b94b2a649c9b8a691b4acb096ec584d8548b71a2504979372968b92b2a646c992c4cd))) (br 140 (k 5 10 0x172564499432ae1aa1aaaf8932864e4ab98253c5f85789f137504978578b34845f8b917647551) (br 156 (k 7 15 0x5c8d11372aea985ba3a5343048e92d2962fc4793754452c3595d2422dca795756c2eca88750ae2645e9451664d44dca192726a2f4968a1166294d51691352fc5a88946c1ce598871122445a8a113228a24c2b91b2bc5f98226a2942a4891162645e97224e2aa56c308739272de514c11a22e5354851f) (br 144 (k 8 15 0x27e624a18b6a6e146174bd2d64b44fd5909f10235222c710ba304578bd1a227e57c9bab215a5f4ce8478ae1162f4578bf18448972a085b96711e282af96147445c6a8d119a5044f82cc4689b45c9f92717d17e345692b63c86889f11e1162bc6689f5c45e8aaa3a4485e87909f9375c45299522eb085297b28649cd52e53d0a50f22a45c89f8872ceac89b89b14224446861172a08294468b9326af8af4d48e88f14316e4d4a08a188d0e64d44792713526e23d691423c81f9550d6194479120ea2bc918a326a0ea1a44693e2e22ccb109f17e529729e8529590ad4fc5f4a288d172624ac89352c54c498c485ca7ea59591172a64fd5f59c4b4a1aee11a2c43996ead9761626245a4589554dcac86928614324e588b31765c8ad96b2b224c468af3542fc5d8af1591aa36e564571766888d9451ce4dc499522e5350b6a824b42c4be94126a9f93745d1f) (k 8 15 0x2561ec4886b0ea6843c9594d40ca2047f0bd1522b8b911225ac597547c8e85143a82117a4948fa6a4749697614d2a6ac9792c225a5651d1126245c8a928a5889e8d51022868f8a6aa22644b4a291f0b92b2a89274942cc348d513f24e39cb927a27c24c6a8910d24b4bb17a9a84894b0da1a44c93d47445ca18a992b16645cae8b997111258a7a204a888ba3e17259ca88ad17a2d22e51f0bb0d254c9b91f1aa24c5e9594f5350bb23e5849b86927a8e89930541))))))
(br 80
(k 0 0 0x0)
(br 140
(br 144
(k 8 17 0x2bc8b8c925a534a188b9813726ac9697356c504af97b13e2bc96aa249c504a694b22e23c8d85c91b2ba1b4a288b2bc9384a96f23645c919452ba504e714b2d25752d1172825cc9eab62be5ec4f96725649c4ac9b8930c148cb094d16715e57c8d39c96aa2588548af0a314b4f44097148ca892509b89359cbd96b2be56c1544295b5e4214a2aba1929e85c95b4954116d2c257c49860af22dcc195b14b1822e45bb5a50c4e4608b316e2042392316f179584b394b4dd8915b2be50cbe91b26ea087b15f26e344598b71725049e9ce9a83045493915aa08918af2fa4a8752c4d9)
(br 149
(br 148 (k 7 13 0x2b95d0c556caf14126a3244689736448cc78af53c2ca1fc5896f1926ca6e0ae2bcad96f1aaab83b88531e27c5b8d898f2bcb78d917b2d22bc5956f52c3045880517e162628c09892da162be951192229b10d93122042cc4d8bf1ae364c12a2b7aae2ba2c455cd8859152628d916d152574b285497e27c2ba365932dd831515bd4f5145745996f29e5fd1b) (k 8 16 0x8e8b325a1ce324458d11d460c4c9233161fc55d2d23a11657a8a1a25a82a4a2a625a45a8911925c449ca795716e236504b9a721621fd4539c324588d526227453d1b2de504a295e1972be989834b4514a58911921aa4bd571452fa55c5b93909b2ae45cb386a8c128a9c9667384686493a1945c91b0ae28c15c378a92ccaf0c92b24d4408a7a3622ea2a5aad8a285149d1621e44d96e2e44e4ad845a8a5988e84e56f22c5995e166564408c923a96aa26289294514556c2f88b9832be52c3f95b2c229660cb395b18aa291a11a59c8d8a587527258498aca11a594e74d43d96f1372e24d44595f15a4bc1dc458a092f25c8b8c535c608468970fa46c518a28ad35665c505512ae458b0a2e5b84e9ab32e2de8d95e648a28a91925c414f60cad8af5145aa8216f15ea289548c979622ae16e5bd37474d9))
(br 104 (br 108 (k 7 12 0x4744e4388455144d88b0aa07313a1ac932d45c89a951282262a29290951365f49c89326e102b39622e4bb08b2362d4d485f09d13546c7392f2ae5449c8ea16a0e29a86b18249439c3f8711743c9022964a49695128a2b44b49c95125e4a45703392d2a225cb526a494489028e8ae8a313a5f45c8752520fa26c2a89d15a22d452c4b3) (k 8 20 0x544608b929a45ca28bf12d1822d4b89aa5643548d8e74d46485f9231466a48b9711aa27c6484f85c885594564918c11023244d9691528b8b52e2ab95115d1462fc9a826440abaa794315914648c4f91719250d2739c8d839c42932204608bf16a3252d15d30a5ec9a8a29510c128aaba9625e60ca294f29654455c6a96522d2d23616a4f8a319249a522965643a84713a5f437923165152305291452b21bc549232724f4d50949515149e9922d22d45f4a595d36e1929892f56c3253d04908649cb394b2b22464f8c95948513724a59c57ca7aa22ce544b78672be24a8b93752c3544c4cd86f2e6ad85aaa29c926166324574a792726a2f89f17127a51493a4a5452d2ec45ca798f2e622cb38af93154459ca8a9646c6a8458952a43547904f8fa164b51450aa2548b9712ce2e245cb39521e454539236738a193727a1e4ad89f12a5444c4ac86d0aa2fc4a98f13e2cc45aba5142cc4b89313627d174b4b1)) (br 168 (k 0 0 0x0) (br 154 (br 158 (k 5 12 0x772522e4478d716e0ee9b94f2be0b72526c9412ca5984993e1923651b) (k 8 17 0x10e45c5b8a19672821522045b94146c9c91739c0ec8bae616e1d4b8a5a1ce46c39c5786911a3245a859a3615235457a960a94bc45a72a08574a18c913aa2a624b56509113924c968a293929e1922449caca6ac57d731651aa5cca793925e4985b89f0ea96ab65d848c9b8e716726e66d6558458cc19932465ec18428af256d4115b4c435cbc96f29e4dd4b05ba9e4bd3914115e26cb792f46c5bcaf85d88f12e2ceb295f2d6176b7a6e56c6249195b2ca4dc2044b8ad16a3056f172a58b89612ca968a08b296f1222e54b25e9ca2e2c2204608c52620ee2a4479922962961c4b795a4b45d8c516a5186287513a5792a27257cb29250ea27434ea59414dc8d92f29e17228a46cbc9024749c96e599b20aa6045a92529e4c46043d8a91666c96509f0d939c24c5b8811b239cb2a6e324324a69611328ba5a2b66449896d0e725a2642cc5b982a7a8a46d29)) (br 108 (k 8 18 0x4595d0e627456cb906b2ce1cc6118a3042ec4789d15a3146095b27a4985f49d18224e5984e96149424ca2ab625cae9020a92ec6085997d15e2745a8c111a5b42cd892caa283aa5a2c252cc48b284e95717225d4b24ea08458c510228a5489726e4696e15e2345492717273a5211e56c52cc48c14a42c24e8751762e44b88f1161ae2cc4985d11e54aca11e504b296a254b89622de57c9e92d2ca2e21f42a4c51ae304594b104910225cb752c978408969454a5574744dc5d9952fa25c5792927229648c9b927664568ab9372b629658cada5257ca912a13922c5d8954f43144aa5a2ee296624bb9732de4e52325a49c9793d494c9) (br 173 (k 6 12 0x2ca166a68548b708d12e2395d2fe16e27c408b318211daf0c918211cbf9ce9485b8c11925349ea5a31e5bc9e99716f16a35462aae594325250d50c51aa23cac8932c4174c913296a9619231460858a9a5852f) (k 8 18 0x4dc979410d555c50492857a72a58548b527235527139152184368d53322461ac5a962254c48b19a32ce15e2155d13a0fc5ca62a28354b113a9685bc5c8d518a3257308d23a354baaca55c39c978bb0b12e665c5b8c9126a58be8c917224d572ba9c8be9591725745a8772ca2c44e44e89c93e324e749c314739812ba2725944592313a49c9b89193739cb1165332574b5a62a28b69450b5959514c90b89926aa5a9e85d85e55d3325bd6518239c1aa094b2a8218a58812959312608704ac9821dd5d0648b115264cbb2d62e5310b12de24d6d27aab8355572ca2c65354124a14518216a3155d55cb2a7a5854b0592ba5946a99127a5b4b89610c90c128a324b29714f44c96152d2d12d0c127a2744f8b915213e505232c2c18d78b31622d44d8a906611c2d87927a4b4bb03245ba7a2a4b097613ecba969387392d0ee534b7963282978609992ee4f45d9630d518a264b2897152a59414dd29))))))))
(br 108
(br 71 (k 7 12 0x1851121dc5689b26a14a14c9e89b0b12b52122e23e204488a91361fc5049e95115a26cb109c93d2ca9b9290ce1524fd1726a499660d245c7389b14a2645444c9162041ce4d93d2ccc50a91251022a4b696716caf83b8b312545c49443ade9f84d9350c545c908a94dc5c445ca917b0aa2d4812c4bb) (br 141 (k 7 15 0x356594cb96f27225e63c2d9393564dcaa8472deb389f96728a554b192b26e3b95316709b0de39d5119b30e17c2386326e57c2624f457cb8a7ea89631ad9712b1af26e5e55f1fc59cb28515652aa6ac9e9512f69f9265b83f8a915531e6fca2862916294238b326e5b9ae05b0de2cc9787b10e39caf8ae24caf) (br 148 (k 7 14 0x26e0ee4c4b6b2e25a304b1881296c2852a7a11626c5287f2ee4dc5196f18f2ec29571344494a295726211ab68c508d1622953d12e2a45b4968c116a2944c897345170a8aa65fc7397b2ae2dc2cc52897146314688a92a2a5a5610a334588c12aa14a2a5172a251521) (br 155 (br 64 (k 6 12 0x62b2e2d42ccd11625c43452d28a30a5cca986885d9594d5455042cc4d8ba99f57c65d5328a9084d8d10d11369f8892da52c52cb693516690ade1662d44b8bb152224b69572863144d4a196d5051f) (k 8 15 0x34423871272334244a092b2ca2a49888931458823939143152314990912c4514ab93f24252c9c8c524cb30b117a334334498b128c468a91164b8468a92ca4e45884695f152314932ec21428c549124d4298b10ad28211a3148b1822cc58a7a26a50c9c9731522c5652dc164368b53422f44fca98a9b626885e9751a224c919350d11524d4a18d296d286344baa722be54c3f8c528628668a5ab294b23e988be9352461a26ccb6a721572fe5ad8913645cc29b35148f93d50424c9f99717662c4fd792de4b4a58ba94126a2da4d4cb8cd1769eaa6908ca0fa2a66144492b2429682949aa423c85b98225a5946088d1214d4514514bb12e8b8ee26c4f4ac9392ca4b4a19571570b115c60b2e5144e4a295724c2dc8f8c135c529161262244885e8afa5a1e4a334473)) (br 169 (k 7 17 0xa31521c44b8b12ce344bf82b8c506f3365988712e26d8316e16e2c4448872ec3f8d08afaa22e65ac8ba7a5e5211631a250c9a9214e455c9592517d26abca8216e244588a525e11a244bb09728c1bc6b95f12e8b89b1a2136458e61664d45884bb0626c5189296718a2cca19761fc2cc3b88714626c564bb0c7a5e45caba8a2e64d4a0a42bc8bf9672ae2f65cca593527eac84d9351664ad215bc81) (k 8 23 0xd716e23e494bf9432a45997d0bc89355c24cbb2862ccd10b31525a43b8bd24a39cb995728647cd08b72d6b3848d6f0d61fc5ba5627e25c624592560b234438ace6541c42f4388d1264baaf29a85b8932d22e6b19230d13326cc624be97547c8b96755c9596b29657d41052ca0a6a50cd14e45ccb797d25650c9196b0b331627a2345d8b117a2dccca8659d5f22e52d2112b17a45c688b38c12d29a8a916e57ca1857d731ae2a44d8b308d0a311a5d89b24a50c5985191f24a2864fd593425ad672e26889f8d72be2b221d67049132bca6a1ce55d2b5445cccd9a73064d46b92b1ce64cb596324655c58c969592ae26a495235e4a58548b112e8f95f5045bc9197d2e22ce50d591ce5ac39ca897f2ceaf9172969090255459caf9431364d49789a91f45c36e5bcc3a4645d2105518a26c688c11161fcc18b74ac73))))))
(br 144 (k 7 13 0xaa97926223617e5797917a5653f0892a665cbb8731672a62bd5f11e5d8668d70ca3446a88f08f1aa2fcaf1512725e8c595526223c5797617a1d46a8a1935345814f47386a95527a2da344608a92f6a98408c11a235426c518cd1aa344e74dd29) (br 104 (k 8 14 0x13f246204b891b04d126968bd0930ee24428659cbcaa624c792722a4bb1ce13928a6a9370b51232f4b11ce9e85294b28a296514a88a29515949311714b2a24f937146146449ce09713e2245f8c1176a195109b26e1822d4891432ed5322e96a5222e59c595312e2504594b8a8a56424c918a31666a9290b30a31666a9295ec22ca29411824b49fa861765ac9f9672b21d44b43a93d50498a6a0931123042bab217e304991791411ce48c59286549295451f) (k 8 14 0x17a2fc8d9230af1260684cad214624d2d19a236654b095515223c2c88154445c4d9431790ca3c9b534a594245510da3353d0812d21462fcb4952334a8a3e1aa54c5e9431172ec2ccc51ce26a52cac8be9bd0ea254baa722b25a4628e71cc4bd1b4c452cab9172b2a087395f2ae176398ab93d2564d49faa61625dc9e89346c584498578b31622f51b4c426a4bc738b517a8d9754e55117f0bf55c2fc7311726a6a98b2864dc22e1fc9a9aa2fc2fc734e418a9c8ad25a0a94e4969aa5453147cc10ab8c12ca4b4bb16d0974bc25cb2a6e588b295307b34a2bca28b5314ab84b91f5ec2ec62ada09b2624f4c51372dcc11632c25ac979532ae25c35c578bb1823146695552ca29528b8428b51aa3347391b1572965049891b14a628aa8408b75148d84d8a908b39c5798a608b797d14a2dcb14ad29)))))))))
(br 94 (k 8 17 0x18928a25c18c53916312a88155750e722c388d22a644824411ca891725e49c2aac24088d1121c47912715d29ca1869caf9232fa49c2e8551da3c8892041fc5d8892a2559422bc4ac5f8210722044f49992312710253ac21020e42683d83910224435112ba8448394942342345ba862aa8f857850caf47c2445897e388a382724e1224092316e0d2102588a492323e368910d5751472d254cad9514954109f15e1d44ac5f8a11c4518a70af14625c8b96eac9722862dc9985189106b50c918a116e2352b143524a08a98911161e447cb592316e16eac92f2e5214e41fca38710ed0b218c1d8711261cca18f2514644c488d951332baa922a6544be96115f0e23c96956447c598a717e50c9912715a1c43c8a986d2d21da5f42e8b08e61c4790b74e4a148531) (br 95 (k 6 12 0x1ab11a54c948a195d2b64bcac87947c15abaa662fe234cc88f07618d2307511e544564b10621e49497213b2e2565190924a8ad9292861ce2455312928e252a9a360f25d51f1324e4b3) (br 107 (k 8 16 0xa289d2b22568c92309f1362bc2395913a13e2bc518a748d291550d22bc2bd290af185211230b62464988711a2c64b4a32362bc46c958b316227cad16a6c93914727a13e204b11291362d4578a70e627c9e8874ac9c8a312a2aa4a457a425085088d2c24c450c4d8890ea2dc46a822b44bc4f89116e2b52104097527a2348fa2e136514aca5610227ca09592fa585310989692ae56cb6955286c489f266585291290ba5844a4b308f1664a4a4aa290962254cd) (br 102 (k 8 17 0x26c408b8a8a584478ab08b22e2ad292820c630c4989b2764bc8f89586912645c3aa522dcb312f2365244e84f92725226c4797323e8b85449ca52959720b2504408690f22e41745ba5210223c4587925225a4c494a36a495905b91b2a649c54c939595cd312522a64bcaa89496e234204b884c97b2665b52927a2e49b56d1723e0f2164408baab228e48c5157109b28e9884095328aac9b21461f4448a113653c165b713e4cc2242c9432922865b41749b0b24f932125294acb10b90e22dc172509892923648b0b716656c318e725ea889111f0631b2459512340fe1943e8750ba5989f0b311e2be4acbe9611665c8a189f224a4aa21552b28f9612562c24ad490e24596212e2044492322e22cdb933133284938b708b2a24bcb79472b64cd610b12b622ca88896249ca5225521) (br 97 (k 8 18 0x5a87f07727a5b85687712a2526ca3254428c3093d1422aa2849f2e44644646c96f2522e46b29e23623435949254b109d2a22e45084c87f11a2847912a0c24c4248d91724a42648c85d1d42348c8990ba3c8a28791b25bca393108e4a48b095232274468472523f9624f44f51d0b70470be1fcb11720ee39d2f236a982644587d15a5889527a0f21fcba93d23a8da92598d39450a133a9489497257c3b91d0d92be2e44a47f23228ead85884f8b928e5ecb350d2f0e712e27cad8af0ee9988f1471a726617c8112a2cc308790b310e51cd91420b3504b947d210b10ce27c4c89513a1ac484770ad13a3f89092f27a6349291a292474469595cc5bc4593d2b627c4a86b0ee0d612a6c9291fc46a5647d17) (k 7 18 0x1dca18b712f49ca08489592823b54923e2922dc1ac2c8910e21d425c5393e204598652c44693912f1232c5294ac1ac468b108f1462cc4f8b10b313e2c46716eba8af1192464585b81d44795a2bcb09752c55912b12b0ee56d2f24e94a4224e4bc9e8ac89f1424a44696725e4f52b23e8b88f93b24e2762bc9f096a8e1742c49493e1bc8f96648c1fc8fa2e5d899)))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 136 (br 140 closedC1_1 (br 147 closedC1_2 (br 91 closedC1_3 closedC1_4))) (br 129 closedC1_5 (br 135 closedC1_6 closedC1_7)))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h111 : c 111 = true := hFq (111, true) (by simp)
  have h120 : c 120 = false := hFq (120, false) (by simp)
  have h117 : c 117 = true := hFq (117, true) (by simp)
  have h133 : c 133 = false := hFq (133, false) (by simp)
  have h121 : c 121 = true := hFq (121, true) (by simp)
  have h134 : c 134 = false := hFq (134, false) (by simp)
  have h128 : c 128 = false := hFq (128, false) (by simp)
  have h130 : c 130 = false := hFq (130, false) (by simp)
  have h126' : c 126 = false := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h121)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h134) h128) h130)
  exact closedC1 c hn f1 f2

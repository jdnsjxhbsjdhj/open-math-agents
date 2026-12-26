import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 122), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).1 (Nat.shiftLeft 1 136), (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).2) :=
(br 132
(br 91 (k 8 21 0x4588708b12c1dc358a727c8784384d0bb44c44c8d92538c590c725e5244388b0e328ca51ae27e4ec8b92f16f0d74bca994f28e5e45293f276769672362ce7189f9652921243094721e48c5d8e34e435cba91b2764bd512264a89792b0ab0c24a86b22625cba97a03a92a55490a5621c8d90f0c329e67c2689b22e43cbb25e0a721c8b827cb79474ac438934bc6a49d95f2925e5210a70be1f43b89d112a78a592f44ced08b9212549888d917136599c66088992f22e52c2394f17a252276429132924e4a58a338c28caa8e30a21bc4fc4712f29e2e28991a294ed10f0d648c958a513627c6088911628ca72e452c13c358a22e4448871262a20952cc52a922768d9230c122e90891a4a2968993138c81) (k 8 19 0x9517a29c5d84a8ed48c639471a20ce4e45191325e2e52910245c204b28ed13aa08ad91b18e3b49092922e41c719410ed44c9785c9412da5949c8a093b1ae4e44855b2ec1226393f0c75048b9212aa7689d14f13a2e4a384eaca35c51d551652da52d930924ed2915512a7191aaf8558870b331c27252ca09134bc8d9722565ccb193926220e46c638af12224c5c9da2362e4638ab5b4a724a13e18c4acb194b24a8389595344c5243192127e4c5172ec2e49c96527e4942aa44ca9a2ea583c8bb13a31c24cac939554c2abe25eb6a5226246ca59252264e4e326c14e63835c52cbaa3e4a9761764949492f0610924697a13a1fc4d93927e2ac4848795329241c499412724fc5193e49421c4785589b1061fc9513a6392f1252c21dc3f89511227cbd2445984f90f28e2ac41cbb13b29c3f84fa5227643c3c9672a65249c9252524fc9590752c518a495327e11ca788923e4852f2e551))
(br 96
(br 140
(k 8 19 0x2cc8983a95922621c3798316e30d2b1412268b89d92552455c9d9bd2624ac9ca6a24644c2ec6b8448bb13a44c2ea8213a5944aa628b859caf93145cac8c34ac0fc3a85da2e564a59130d624e9d89323617623c359862ad690a7262504639351862ac52cad8d72628bb022be29c4d53b1561d5394cc57c8991b11d246a498d2ea14e2764a8b90c315644d6321e778b39350fa4e42dcb31410fa5a49d93a12a21c5d8b329d2b12b1562ce5045593124a6052721e8b9c61ae25e438ab0871565953122e2ae35ca78ab23a26645c3688525e49cb3b0aa085591726ac084389326a186598b915e25e55a728f85049393b3bc4cc8f82cd1f25e8e89d24a9f87184f93f4bc6183ca76958af87529e13e4e4afa7652c60c588b306e1e45d8ba96713aaf93b4ac638c193b0ef704d299930a2753f2545b4504ac99527657d8512a228ab0b3316664a593318e25e4e4ef2de17635caf93b4ac21c5595f2762551b52551)
(br 92
(k 8 18 0x2aa2dcbc83f9172429e93324e20c4594222428445c832264e44486b0f24d8810591360b213d212960fe59d3d1162bc958771024883c8591421d49388b2764fc3f88f15e09e22c2094924e6051715609b2042585710622c618ab11e18c5b9667689a92722e4ac8388b9270d6478ab08311e2acaf1710aa1b44486320e45c4793611e214b32ec1ec3f8732c648c478d11661de578c30939664ec919171061ec3b88f15e30ca11028f88f8910ea1dc4f8b3142166344458399331061661f8a39564f823c4f9de9d8aa93324e6844797948c154ba89b13e22c4096e9085081ccb88751429e93b27c2cc4589f27a3b4b71aca7)
(br 156
(br 80 (k 7 15 0x919212562bc3a8b306f2465587f08b1662549592149c48c1141584b2ea3bc908b30faaa8a592b2463361f4bd44cb705d0fa1149b034a4216e4ac9503d92a5641a53127e225471232a22562aa179232dd3d29c5445589792149c8989b4cc2ac448671ae31c5384486122629c19c3b8af14e0bb6e25e8d8b314b28e1ec9185594129651c47aa23f8559211c644ca38b349d1f) (k 8 16 0x3b8d70c60a45b85b9512bc5587514e07f18e21cef07f11648c8f0fa0fa4d47695e2263b46b93e1c624c558bb26c4ecb192313d21e48c8b2561dc638930550da2764d43693e24c3929c9110f16e48c578830af0ae48c3d88f38c2bca70b7136498398c316e16e51c9e9332bc4d84994ec191f09f0ba2ec3a8b496d2a20f45791d27a308731225e8318931762dc6a5514ec30c318472761d4779270599763bc9f1670ea1bc5d8932bc5a4a58510f64d8f21272dc4f48990f24c24c9793b0ea49ca5a3e0c65d8919492562ec458d713d0c2778959331760e48fa6a5784d42388f2ec7793e2c92a24e4cc2dd132a253c3f88311e35c7784a8831c623e1f4a390e27c27c2583f10e3f84f92349c46c878952461c622c3e8ca5b94e24c1ae474999130be344a397638c2564387d29c9b15f2a226c26c4988f8931363444f13e9783bc39a4e1de9788f13b0a61cc5388f1861fc6892747c872ac89))
(br 68 (br 147 (k 7 15 0x44c719471da0e4a79651132b63b49987910e9291d2aa25429c9284f87d16e2845394f2aa0e57514727641c9508aa885746b84531652d470779c644d1f0a384a863276958ef38c28e67cd714259c83aa6a8871a3ac492f1671da34a5d452cbb1da1023bc4aa8ea988b92f12f0fe18c5b88b22eaa8458a71de2dd6738c4bcc19172762ad330ed26638c4bd550ef1c65555d48d49) (k 8 20 0x8391b2e654c7189315f25608620c509132f29993e13e08a50a5e27e4cc7191b07b13e4bc8daf68b8838d113e2c4ab06891718e9991b25e2264bc8d8ae9692b254c638ab2da1bd3326c43c8f92f1ae30c4f85389f31d511fc48c358c313d44ca392f16226c5e8a71c634a13e2a88128e116919514fc26d1b04a86b1869e92f28e8783589b0e63b47188d89513643c3e88b13e538ca12a2c44d8d71c63780a8450a72ea4fc8993d2f44f8c72845596e12314e4191716e181494ad95120e4bcb4a8e22645ca4ae216226c5393d23e9584e8bd14207321ca718614e14eac88f1628fa7e15614c719132464fc13b29c419ae59d3d23e8d88f88b236162275892b223e38ca3aa22d251d2543cef)) (br 60 (br 172 (k 6 12 0x4f55129212a22c878959252762424aa3e23c9e89f0b325e2bcb127e7783f86b133256cd87b1264f49789f93d2664aca48d13063185d8b121c9b) (k 8 16 0x45cb39532961662b84d07515e27c14c7188b23e2cc5e9627789997328e644a58a99470630f624d4b484c093604284889f4bc9f9de1764bc9f8b126d212da6055513b1224f45785991b2c413eaa89791f4f427d331fc27c978951024daa23022846e4b9aa21b52509b30234492aca2fa48447ccd92f2c646cb29556944844d9991b5350a888f2cc2a9352962bc49c8b93324a5d44393627e4ec9191b1664984d89109b2bce305d17b3bc3283192722e4cc4393e22c2bc7788b10e3e818c9f17a4ec458932cc27c3bc598934ec4d49390e4796222e5d4478871792aa1b44187d0fe24cbb18631c579daa485888711327c1624f8ed18c2cc4f95f0bb20e44c3225888549d3f26627e51c9998322e9592526c1ae5d94f1da0c61d4619172be999251fc4ec5992724a5244d84388ba5623c9d93f2c4ef030b22344524b38910470ca1acbc8b322623cb104712227c23cb1095a54d569)) (br 164 (br 36 (k 8 17 0x4585910245c3589592a718599762ce4bc4da6614724e4ace32aa0b611c3f89b1665d85389b4ccb104ad4b1764fc9117a25e1fc8d8979364a9334f421c419da06b2446b8598bd2d63b4811765543e8b38d703988b27e2f4b124417426902d28638bd09b1da134810fa2a8b38539222ecaa8ab0ef1f42ccaa87d5ec11c5888325e30c55a9e4eaa218e1941e85d34a2c45d8bd0bb2f22cc5b9671ae1161fc938011645ac31951256145a523a0949509b0aa22ca389114e5ac6c41ea3a1348104d1f4368ed484544b282514e1660b46b96d12b0c632aba05392a2f42e84a1de2f55d244268ed0fa0b22763593312a59c1a4b127569) (k 8 18 0x25e4ac4ac9791b10724646c7f27638d5f0b311614e2ac5d84d091574129695944285588b122204a58c72ce4bc9d0bb3b52704e8e310e27645c4b4ac27a598ab2d28e8d71765b8ae8359221f41943189b2ca1744587d2c4268810a70a70d62c491274ef12b1762fa6b43393310e3e8450ca1753510722e48c0950fa588559da24cb309313d1764a9c60af17a45cbb35cb726620e1769985d9c61892043488b2cc5583d88715622c998fa16d4cc8f0bb0ee494478871222acb380e8552d2ad85d92b4cc38c5592f10e1f54727427c8b92b16e31c409da9382ac4893f2de1ac48459a7a5884792123649c5b8b338cef08dace52c49c3991b2ce51c2e89f122d2a6a2c951)) (k 8 16 0xed2f22c444c5889b4cc4ac358c72d65c46881ac638d14cc5b8ed57477a625944c4779654948e84885d1660941c8610a58772ec719330b32e258c9599144c9d4d451c9893d18e16224a4f49f91327416c4594e2ac114908c7284b70d125e3b4509210c64f420c8ea2641c998ab26c2ac47cad9652844d8e32d21342e86d0a5a8e284b490f274409de25e43c9893d26648c638458d70b113a4a87689f12a5093d13f13e22c718bb27a8988e9311421dc9f93d48c4c49589517635c9ea1e5b8504a384d1022462ac9d15e634274408872c51f0a111e2541a45888114725447a4243ce308f23e55487a7a778b2ac951)))))))
(br 78
(k 8 16 0x4190f1862ac3bc53c918ab664492d228e262a58958ed28e878bb11e1fcb112f13118e77969344998558871020e31365d9231462bc911862dc08425855122588718b31021f41f4bb11e3bc1dc4f8c70fe3bc911654926a2b21da8796913527aa382c87b2922ac18c4d8932ccbb0a389b1de494492d250845c3193124a18e1dc4789b524bb142488d215321caa89f14e18c358a5226226254b58a49a226cbb0c71de204b70811de6191212a14913e2553f464ac8a4a5225e8784793d26a2cc2482492a574bb0a315e2c428c35912074949422920d4478a10d62943c83588723e2245589592713521c588751564a81f4478f21c44697127a4d49293e5d88124551)
(br 156
(br 72 (k 8 21 0x1561bc3f8a10ee26c3389e87748c5190f24e44c8d89e93b4844ec93a5616318c8d9210e648c1d4a315e8f89193b12111a20c4488b0ea52c9a86d2ac5194e2ba53c9f97114622cc193b1567684d91f14224c3195514a0be3bc4d86214a2544d8ce22c4cc254a59210a68f96323620c574529261124f94e44cc705789189622643c4b8af46c2bc9f9210f228c8d10f2a26853507928e44cbb9231fc9383f88d95644a3e0ce43c8993b25648c27c9195b2bc21c9591f28c744aa86314710e979232ac3bc8987729e4cc918ab1fc224908750610ea22ca349ce32f44cc958af92110e2f4cc8a39314fc55827ca31c6a885188727e48c4f8ab18d271131ae0b24185389f2945545383508e5e489972468188a893e574538ab1fc44c26aa591307710e418d72f45509326cbb) (k 8 21 0x48c9495f1fc8c93b07f116518a524e16630c8787f2364b89b13b1462944d89595311e4fd292241fc9d88d1122951f11911e4d43f8939132ccbb0aa93f27c949da17a23e2a647c9f8750fa56c7188f8751c6d29bd07b615550e312a21caf8595d4930e3146448a88c722647c6c4419de0de57cb385f18e1d43489f2cc528b91fc554ba91f18e22c5c88f16627d271365088989d92315e1d4598b911231c93a3e23e49c51d0f09217c47c9aa7648cbb34449c2a95d26a27a5d44ac7917549c9a91a24e0943a89718e26c5784d8da27a5a4612545284d93524e27a1d49da3e57c26c9a97617a2ecc195f2ea2f29a822d2911f4d499975234ae8da5c8438949362bc9395f0bd5d45ec8f8e34f43bc5388b15e16e7191f05787f57d3d184ae94290931))
(br 140
(k 0 0 0x0)
(br 152 (k 0 0 0x0) (br 168 (br 72 (br 92 (k 7 16 0x4cc318a31422fa1e43193317a4d4a4a4e0ae174998bd0c628d2112721e4ad5313320e43c93a8e25638c49c998750a63b47b4ec8d91f0e321e15c9589723e1dc768af15313658c398319c63b49993e9788f95724e51c46c9387520e3183188f1463bca9839a0e51c978e327c24e51caa91b2c4519161530e628d2727a4d49292126646c508939351574bca393b2668f8832f4ab) (k 8 16 0x4a85d0aa2c4578e31650ab5745e8c70aa5d87782385721eb494909f0ae234a30872bc3bcb4949266498d713b26a35c3a8971421fd1f0ef1c62bc498531465846b8298a308e2a85d0625883a88f0fa13e524b08578e21044197a2942be6743a93d2f223c9f254bb0ef2d227c5d89b31c7905d2aa59ca587b10618c3788725e27c498a112b10e41c528c70311561e4952ec56c5d87f11624c5252f2962ac2ac11c418a21c42ec18839162ba8610870f631c4f8790c21292a15608225cb113e2ec0e5792665a47509393e2ec2ac3f8ef52446c939335a44bcb69750945d2f489)) (k 8 19 0x35c8792527a1ae9989f11f49c3884989f31c1c6779862bc76827c35d2726a3e86b93327a27c2cc4f88b2fa4cd272841fc5791f1c41ac41c9b0f62f48f8d714725624c9d8d72cc479765888d0ef21e0ea408630f626c4787f20e54c4ad471c625651c28c4689769c1663f88113654c719330ea4fa5e1de23c3d8519c647c3aa760a138cc307b20e5d9720872ec7788f0c72664f47794230c284638c35a463c2dc3d30a65446d8d18b15e49d4b16132a614c692b4bc22c128b32c4674d49851769aa523095d)) (br 72 (k 8 20 0xbb4f4aa92f15523431c9b24a0da56ca391d21e5545893d4d47789a9551c60ba1c65e49a85d2f4458ef11e588938ea3b56910717a11e1fc358ab2aa59cef12e1de41c959364d441c958bd26a9985590726626c54c4d9972665ada951c4aca312f22624e5e8810fe8f8a392f2ea2469d89795615625caf14629646c9993604215431855946939c61c622c38d3b07e4cc49c998938ef0ac8f91b0da17cab29c1b43a8939474fc41caf0850da1d4938ee5d97212a294308ed0f211e0c42c4792ec6908f2aa0fa254bd27e1ae4fc8388f1c65d83f8932b6af8bd95f09f2be2bcbd9764d83f92f22e48c319331c6bc85d88b94b2664ac8d87711631c9b4f428c45cbd8ab4f44ac318af1560d64ac4795548c519621621ac4788129c638933bd49) (br 88 (k 8 18 0x44c8b96641c9188f08f1665c82a84930ea486b8bb23a5a4ac9754cc8d8a38d72aa46c5d9854a44cd2f0b91552566885c9752aa524a390725e2564bc5c95e0ea5d93e204344599070712ea5c9492360ca9f9291474ac97af64d822c43a7645c979472462b6246a38e30d7176a790f20eb091f05da8e5d4b38ed26641d1d09f0f64ac718c58e352426c458b956c8faaa116524129694a52707107a28c5992b13b5d460c958971660f427891aeaaa88b92309b51c8f9a27785d87111e2e460d5523a0e226c998e314647c948bb0e326661c94b7a1e8de91f28e2bc9491d1553511714648c5d95525e17623c2a87d4d42843e9de2be24c9d84cc898e311ed2a6a3bc41cad92b29e63469282b485d88b2961ae6bc5d87b0b716625d2b0949e83c8bd0bb0f5350ef2c24d4c28d72562aa523095d) (br 92 (k 8 16 0x11b13615e9788b24e08b1d54707510214625cef24e958830971468782b8ab24e4fc57a3e57c49cc38690fe0ce1dc9388b4ec4ac398e309643c0ce5987710215c458ea3029496e20c1d4be93d3325d47791b09620cab29c49cba8b32ec29c688ab1764fc5788f8bb2142144791f1464089f91b08a38c38c8791f2f24d48113451c6884111f2045d87195b17647c6884105395e10c3f91b27e22c5d91aaa840a4a3a8478558b317629caf23622c56c2f87f1765bc978d892f52c938b71164684f9551769aa523685092f2764ac4088511a2764ac970632bc5188d92f2964cc9b04d2961548793d4d41d42b8630f6938518618fe1c64f53515e49d1f0b32b62944188515e28c478a392b20e4d8770752529386187b3324f5352ec79) (k 7 14 0x49c9a84923e24e22c9aa5212e19c1dc9a8932aa11c9e8b327c3a8518292d21c5292340ea4f44797647c1fc5393324ea485389723e184558d24a8124c70e21342c89591d21e164611562bca509b1c618e778ed13324a1d4769412bab489995f1da27e2bc6189d9130f27193323e42ab229c4acc692307a14eaf8b70b70451067191f21424c638338b357c4d8f211657d2725e1862bc9389b16ea588b9131662144693f15e26c4fc5791b2dd3d4a4a1)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 ((Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).2 (Nat.shiftLeft 1 136)) :=
(br 132
(br 118
(br 76 (k 6 13 0x970a728c2ac7107f1021c46109f14626c9109216629644c8b84288f27c5784189f23648ca72a41ac1944888326e8988726c3f8ab3044a879) (br 96 (k 8 19 0x2ec598af2861fc4d8b712b21e1762a49da2e40c24d1f143102514a490f2564c54b2821452a4ca8770fe43d5921c274a09492be1025c87d26220c43d431222bc2bd3712647c24c2689f10f13e1f49f89e45cb307f2b621c8d94326d2f0ab22e27c27c9584f96e4d8458830e21f44789b50c54c3f8b714eaf8598630e24088f85da764bc27c97ac22ce22ecb895a86a488b93b24654c3b8bb0bb13e2084f94321c35a8a13e4bc18c5d92327622d2b574a90af13e2ec3b8a71470d64bc9b14315e26d7527e48a4217625e47d1711f2e2598598b719754c9196d2b24bd2b14d0c64bc9193f0ae1d4439031262745784f98327e2cc9596e16655c9190350d2d12216e2a44f93f246564959434844fc24440a4240caa88386b0f62cc3b8874ac57c219634bc1444394356c9191f50513) (br 72 (k 8 23 0x5042a49d97128244d2b2a227653ca19371262ac4f8a994f28e43cb889f5848982ac710fe28620ca795f14618c379372a624c559232a44f913136ae9414844dc9fa620ee1ac4789b2c24ec9f8a689f1c6624be96510e9892b2aa5b51712f2aa4c42a44e8a50f624c538ab2628f9171372764bcd089893b25e4dd5f13727624c4f9522824bc52a8625e4eca193713b13b2869589354447c55a8258575484c711f1561b4308ad28626c2ac9d93f52c11c2891f4bc1bc3d9892a64fca193724647d4123645cb9) (br 152 (k 0 0 0x0) (br 62 (k 0 0 0x0) (br 68 (k 7 13 0xe18308569172dc468c321c11caa96f27e23c4d91f44c52c8794322616e638c31131165ca5a042154b684510a274528b91cb23689a5246413e4644595a2941563893f1161844644588a5c8234378458e22261bd3f29225c9f2dc4643886d0a2184968b714a4a46144686d2ba5252f31d411232824bc3a84b94611660457d0330c6b8a70ad12a45c2952f31c81) (br 92 (k 7 16 0x6d0a91541c45688d25c4d88f9612460aa234529614a4c091925a184a684b49f246a08959230d622e48c7f12b2a427ca096640a2615a1ac419490da2a61445291723451c568a526c5f4878b316e1842cc27ca49031ac30aa25484f95e20647c5992e9783086d16e25c2485d06219452820c1843f8ea26c9d8ee18c27ca686325c539025185348ba5a47c5690f28e2764a4aa90f20e46ca590354479) (k 8 19 0x594a684a8c2574a28ad0afa568c9291472a65348b9295c44a483ac228e27c4fc8d9531262cc8196123e979021ae4ac3d8ab07b2564bc49a9e09b1ae9796727e4a48b93e9083788711912a5551718e54c4fd291372c21ac918a993f2c24ed290f2254c09191c450c6b94717b7444651722628e54c959192ce6e4a7917524ac88b95f22624ca18b393722e1ec630b31361ec56b36a28919812f214a5e47b10a1ae44c8bb0627653caf95324627d2b07b21e53c9b92313e53aba908a388c92b43c838ab544bb0d71664fc639292322549c8a693b3424bc1c92916725e1844588c89d29a23495145510d72264bc358b396d2c24fc8ba324a4712922e65d44ad5f093226878ab11b22635c878430d64a49795f11929221e35ca1846c18308b89472a64a4b312910e6b9434ac254de93f11a1c8bc8f613f51c9494e238518610e229c4b87b1472be4a51b21e44d4f11314e4a49f484b7))))))))
(br 151 (br 148 (k 7 14 0x2a231c47c5796d2865e8af8c716e4dc958d713e2564dc9d87716e1a25993a548c309f91718e2ad4113b0ee31c558b2544114618830b25289b92506b91b5442c96e5485488327e0921854112654c5597a10e1743584f97a52c968a33448911707f23e50c468892f44d93224225c6191709f09f1a2046a191f4ac44c3a89b2f247cad93745ca993f224b9) (k 8 18 0x28a46c519562b49092b15948c9d94b0914dc5c4be9371392b2e09310af6ac5cb3659c2e44a8b317a44ca58a59914e4ac8a585c8b35ac2bc59a2645d410ab0fe2f4898c115929648d392a56d12b02112628cb19a22b64ad2112b4c4102484b892e17230cc78b32564c4b6a8e242234d752c2a44485e98e2ac5c86f08db2e59c638a530c6ba6e0c2274488ba8b913a48431c6b9211c459ad6a0aa24b4544688618c749451cae9c322630c6b92b14a28d410d118e968a292b24618e3452d0c15049d24215631c4189716640c488870b32465054714529a4b5631fd4314d2822722cc8b8ab182638790b9272304a08568a327457a5612635c9592d48519)) (br 139 (br 143 (k 7 19 0x147246a59672ea176264408b90ab13a2645ca82a29291c130659cd09793223044384d0de44c2ad231024a44885d96710e38d310ab2ba2bc4a589484a90bb0bb2621fc468a29122d62ed67254256919572d6a587914b48519) (k 8 16 0xad11a4dc9093112126e3793b13f2ea4ec9bad60c713627d5f152528549531362344ec9b8a69894b4a0a962be1d4a085d25a54c5b8c309526e91a422421fc5b93759c484b351c4784895f2561745292d0c88892ca5496e26426c26c5485d2765d88b12223c4c98218223c9889930c464b098929a46c2442dd6f2b69b85b4b291951448a562925e4449371021c448aea4a827c5488d12a1c93716132a67451cb09754c40e4b88b726e4c555282bd8358811221d4c6b12246524a089f2e21d487a32908aa979176176504b916b102608569550c14b44883588f2a6a0a461452c29f830975505210c1246684b298915b1822e4aaa829593744ce3161302344554bd96f13e58d4d2ae2562ccab96f2a657cb59712b65554505c9572be2f48916626452a8216e56c5c43a8d15544b4448bd30253468a6e16e95a963262f4528a916e10648cad98927e504b093725a71a424c529)) (br 148 (k 8 15 0xaf8c327e30e4fcaf8d7504688a08ab1868f8a291f1a24fd232c22be12e4c4bd16630c2f4a095124aa38d11cd3164ec4ecbd9434fc95a3e2562824c44497a12618c558af28668a46a590712b0d631c918b709d14a062114a2aa2448990b492d2aa54c52caf9554ac8f90e2cc51429c3f0d62461ac8f93a2f45994668ab246c1231a220e4fa860c22dc63af223caa8b3236a98af8359572dc91a5689846c91895a8e44c9b8a39762be2944b94e47cb915f2a22dccd96109f20e35895907246a38959cf28635d1b0b713e544972a457c538690e21ae4acb31c62bc44cb724620e296554919472d64697614322641c8faf267457ca89a25e89d93f22648c8f84189f20e538bb2e5450e316e22c5991f143176689894b521) (k 8 16 0x578952b2a192509095d2de5854320c03e1c43cab24fc1d4bc84d484d719f2ba54c358950d115295a960bb54c5288d08d0d6ac84f8bc91a24c14c358850fa5545c96e2ba65c2f430b02624a9484484bf93f12a24a4c45b94124295a9653815a164a49521ac95850d2b302585752542dc3595715629c30c53a56a58a68ad12220c478bb15528223c9f15712227ca09374ad130c11721dc2690f15d2625544b4bc9592aa23c254acb062b5432323a8a18ad13e30c5b8bb8b7102304618b90c2bc8988ea9d84a8b911916e254752ad2138c518c08a30f22544ec5585d97229a176519a112a5d49110212a2bc5592530452cc4a62548a594114660452c51a7e28e4dcd150c2a4378631024fc3c8a3172604a08c306314b30c558af26e5343c8952b215e2acc11ae81a321372ec2f49f85da86ae86744d1f)))))
(br 131
(br 148 (br 97 (k 4 12 0x20c308bd15f14a20c428ab2e4358871da27444899) (br 94 (k 7 15 0x128a72c4b88310e22841e95913d2d644c3022342aa7a44ca109711629cb151422c54ca709326a1845d95528a29c55897152588499170752564745d8af1b44f9a214e27c068ab1262d65e40e235c1a8750c223493156c6a7a3a611649ca18b15ac33a8a508a18ab28a45c9a91f2e521) (k 8 15 0x590e218c3a89311311e4b49d8750fa5449f15328647c498a10fa5584788b12629ca78730fe4ad21049aa222c9d850c3593e958a71551435451d2a45a49994516124e9e8511332be898a384328a2bc9f917484326909630aa44c20ca389330e4dc55951274d113514a58ca889330e4ec5144793a2ac2ac3e9211126888982f8ab09c498890630d22243889d294a92c4bb0a195f22661ca99351470b65da422f223ca98da22614244d692a444c528ed0a5132588a29211de25c8f12d1da2a4a10bb47d1709f2a25144589714e2c53b14313e2eca984293d174589565c8998ef23e1e4309171332c2604af89f91b0d622e50d454f450ca991b08e2ac2ed1748424c9091b44ca9049aa62ac8b8bb15314a8993b344c7))) (br 144 (br 142 (k 7 15 0x11e1dc9f22e1fc938439361245586903d9511564aca183920c898932a41e41c5472b26884d97b0ab3bc9a8a493f26a65d5317625a0f25ed791812f6ac86150c174349592922a47792605d28e23cb487d11656457c4b9a228618cbb1e422c2f88714a254578c117624ca95441a43a89514736e69cbd8952d2548a994722e2443497b12a175490a513e18c4a9492ec5ea7a5884f46913e2a4a7) (k 8 17 0x40ca29531361ec2ec1b14e08b0d66897117a2665d89994e4f82c4bd0c60c69983195f312a788724c1945e89123e254418d713d28a23436899aa2304bb1532f2499560b11ae2ecab14e1764fc930638bb1529e927147126ae92d5a4690bd16927e50cbb0358bb1264cc4193e4f42c42f45db02438254549762b45e86d29e4f460abea38a884da8e2aa5793318ea98f21691762ac3caa21550da304ae8a754ca8a6647d5907b2be4b4c18ef13618c51c318bd24459ca18730c65d88f14e34a0e45d88d14a2b42686d08266cbc8818bd15a51c5d962559720fa2e43088130c3bc27caaa6a35c5284597528a2a4688459821525149f89f28210d5351c44cbb86127a1a46b89e9522e430451c3d95e77a662ea4b468896b2a3043445c8ba1cc5f44d8a509615212d370870962955b27e8982b4790e60e6bc8ab13e2e44fca94cc59c998c1292619761812ba5c9891031624fcb99331765487547d17)) (k 8 17 0x2a68989e91f474509251de24e3b49e8a58ef24e9291d2d25d4ae88525aa48618a71565c48b949096a8e1622ec5ea7a29c8f8a9a4e17620458aa28e8a8a4a4481de8b8932765653323e4c84d45d9172668993b2e42443589f25624c438832a626621c49899a8e266554a38931624f89714d2bc4ecaa98e3c83f8b12e4554a992b13346cac92552449ca59255048982445ca6a234928ef0ef15517651c2e4b14d492a928b89d8549565644ec818a195624c23d2d2c452c3c89515226a3bc5494e0ae1bc4389f1264b4a0962a38a69a714325a564ab14b3522c4bca7617629cbc9591321ac58a8245d1f474d1)))
(br 129
(br 104 (k 8 18 0x26c779131592fa52ca085712e494aa87311244d1d08f48c51c549391461de2a49c9264ac28c33951286969250af17a294518549661822a44988f2ee2cc968492ac2a4448ab312a38a18ef0ef34ea392f4e44e4968a314b27aa3a828e89689514624c54a468f9170a32762cc24c5251d4bc8b92312b28e28c5988e85528644c959369689191321e51c968a89725a46110f246254329170970ab5ec036388a50622582f0ab2244acac86512a44c1949e9470722544f48b836bda4248d1d2a4a096223e34e1cc87a2e44c9d92b2462822a48f9172924ec919334949d) (br 140 (k 7 17 0x15f13e154598812762a4559670ab13b1565498e272264a78ef26e27cc315a1ae564a09352564e8b90a32a21fc448af1562b4bb8a90a328a2b49c9211722ad350a91822e490a2e1722a49c84a8b91522acc148d1f1932fa59c558752822b25051d25632a5a450d3b156a8849a3e24212c358ef26e1848fa4623e2aca29512465c96226a20cab9630ee4dc4d85591f1068b92b21e1562425886103096244c418ab23e8b9672e4e3) (br 144 (br 92 (k 7 17 0xaa95114a25c1886718625e2cca38ab4d48b8a393325a26c21e5992d22626c31a6a23c5ac4791f1ecb39370af26e28c47a4613e56ccaa2e22e22c918be96b2869e8a892f28647c2e8ad09b22e1ecb58ab51c28c8991f11e87a6a4889788f1462cc612c42a49c8ad1470ce3bca990f0da4f8770ab1464dc46a7626a10615d4716b19c1aca190f1522044187727d2f08b28e3042a49a8cc93ebd94945ce3) (br 97 (k 5 10 0xed1c49c8750c62ac778279410e2234918609792d21a4ed284a487f) (br 99 (k 7 13 0x27c958870870c20f61ac435449c84e47b23a0de1ec9da563c85997511e47c7684d92f27644c9f0ed4e49306512a644238bd23e0be23e2f447d7510ea88f23f85593b28e2f43d8912821c42a4559134d41d51f05f1362cc4082086b10e4e42b8932a4ed30453c928a8879054aa249a3e45ca1) (br 94 (k 7 14 0x2ac598389172844684094314715e28c559374d41ac4890f2aa2049a8ad45ca90a792324a4e4569522845991326e14228c4f88d27214227c17ca79374d4a938c931592721062bc559523042ac2393909314f4bcad1829a94107f12e2cc57a2e8f8919892d216644cb495947448ca89434f443c9e91d2d26f4389594d422e5a42389514250cb30c62ac388d22a4b1) (k 8 16 0x2583a9330fa3d88b10e15235d1725e2865445488722e2924a93e28e2269a8ef2ce4dca082497b11627d171534bc9b09b25e12c9d8478951364f96630619c8b93713728621c48a8e558a38d72a252435c4f93628e26c4a87b26e21ca903f2761225454f0ea5041d45594913665d4725e2725449794f152b39374cc9313928621424c9c93628424c4395206b2261dc8729e1361ac1f87551c478ad8a128e5251727c21c4d88f1526bc2454f0ce45c9b95622e51c509430921649c83b82322e4aca92cced0549352aa5587507716624c559954bc8ba3e13926c5089c9de54451d350410460e4328b12a42a45549ba6a1d450c2a89b474286ac8ab136524549394bcaf0459564ec958752ce1dc2a5172cce3))))) (k 8 17 0x28654c7792b0ef47c9d94914745c9195104f90222e1dc9183b9530c248c969de26c9912d52448c558409c65c82e8e30e22e4498ed17a4ad692a29a84295f27a1d44ac9e84f88f0c22c4a98631ae31d4313d26c890588c64f42aa9226a4ca3a2922e44d91311250c7796911f4b4a8a4a3165fc899352b651ca792526e2e643c919250c712a4945e8a93bc9aa3e29e2649b92b23e1dc448b30af25623a4bc9293e2ac598958479232bc558b3154a90872e654c97936768a18198472963bc37a3e4dc8992b24a11d25a4995f2ae494b30f64ec4d44d44c93d0c68e956718a79431511829692512538c3043c87b24a1c64bc358790c130ca3a6a8f8548bd11a2bcb693512b10623c3394726e76a460f647d132e539))))
(br 164
(k 0 0 0x0)
(br 135
(br 140 (k 8 18 0x7915229c5c85d8b930c2c29c92b0c31724e5214bc52c77a3a2d65f49292b24e4844d49392b25e4b54d26e8b85d88129a4dca586093910e9789316ead93b1d91ae4dcb58618b938c35c599950c225c399211821e45c8379d910e28ce34ac8e8a7176a883c94d1325e416e2542284d0f2588b913e172968995a49c83c8871764ec2a497881274184ba9510f22e444a5a1764ec5ca722652b0791722244c8588792a51705d89a92f22e22c3ca5a5f4c59625d440a4230ced1390f621c5d91d1de2e4768608b32422e48e8ed30d1f) (br 104 (k 8 20 0x53c9593910e50ca391308f0ee4dc8994715c418389272be4ec898771064dca38b34744e4bc95326a664969592624acc394748cad85492b12223c4a93745c2ec518598311462ec2ec518b35448d9521d52369a834a4612e4ec258a91423bc459230f621c9ba8e56c978478871de2c215ca3b421473bc968ac95527a59a3a56c25c9687d1022a45d49ea564dc43a5ea88f2588ad94714722e2cc9789f2a44c8a993716607f1762a55f28e104418b31e427c208c110e28c4c4438a32f256ca192d2c49ba5e225512746dca38990bd1322c49f1311de2c44c89f10659ca390e1664dd1d08d1522f42a5312722724f8928bd1725545884a8bd1624f8989452364954f51d2329c274438c11761523bc9a8bd14b4e460a3a51c1e45192d13d17a2c42f4a3176988989471bc31a462cd1f) (br 152 (br 88 (k 7 14 0x2ec718711de18c4796b12e242304b7157167286a385d8bd38c134c89212be2ba6a2961c645cc10e34b477a3a12a4f49a96925a26a1c4691691824b44bcb491f175304968d24e91d5641944793b11624c21ca709d27c2743f84b0b222c0dc6b91d28e5444392a10221c5194e5b891848a764848b89184393a45c950932ccbb0e32461ec3489f2f4a90a91c624c5986f25e45c2cc9f09f16618c488a92f499) (k 8 17 0x14b16727ac49790d60e451c8f9021c6978498910fa174438bd16728e47cb2a8a4bc6904a91d5444091f0daac8718a2a3e4c833841aa247c7189928a0d714e4d46649a8ba9e89513547d231591c64e52f4ac0dcaa94f27a47c7187189928e28ec091f147514a8a6a7785d85d12f16e48c599522651709f2b64f434848c5e84926a4ed3d2b6538918930b27191f2a218148c24a4e4aa97a1449d8b732629e918b351c29c4591724646c2cc8b9827187188b9230ca0b45ea7a544bb23e548a89452aa45c9e89391748c1d47186127a5391f28521)) (br 156 (k 8 20 0xa724a2dc9d8ed1470b32a2494a71c628e49d232764bcbd0952862ccb8899142544938538ed49497a5625a56453ca1a8e2642642cc978872a451c9194e718d593b0ee49c918c32268f84187911e184a595324e4bc1e4598830c252ca992725e2a8498b3264458650ba1f4489da9a89e83c965494544cb8b31222dc4fa6a7783a95b27a1f48f8ed09f2764bcbc94326a3b4498550c622c778bd24457cad91f276134474a39674f4978438b70f25c41ac418870ee0eec696f1612e25e4b594310e47c93a6a28e27ca98634944dc53a3a369da0a260c9d94717a38c418b30ed3048b02f0f62cc4f43b97324a56ca79371261ec9589d88729cb709716e24c8f97a8d95228e38c5e92f2852112530a5745e8a90c25844892113b2462ec5388f913176304a3b422dc47c4d1a12b2a8a6a09113e564288992969a8a88c118627cb33b427c508a924249c4c89109f2564f4ad937122768894bcb9) (br 92 (k 7 12 0x5d9131862dca891b0c316628c27ca70e347c5897a11e14c358bb05da864f8a893d2dc61a762be27c5e85389f05a1d45b9622ec5e43a8b11862ed470770a929c6184f861a8649c7517671a4618646c928b396656c9b95324e2b623c0ac309662dc9b96218223c9b92d2ed170910832864f84f98626e49c7522e2b650c9593712251c244e32c52f) (br 84 (k 8 16 0xc610e4792b14245c24cb11530a65c44747689f21c1944a8490a69d94e32238cbd94f0d72764749794724c958a72cc57c8e93b0872ce2854706311620c3b8a115308248ca7135106284459467186b8a347c474918692c4bd0d72260ee1c4569132bec18a12561ec21c3d85503e3044585711c1ec1ec570c21fca3a9e27c48c2988b11d1ae5e85189326a4393b29c3046b8aa94e0364744086b0de11c459665896e22656ca38bd0f61065386513d1434749191725421c8e9230d645c8f04b14e4f84786510624c4f80d28a3b411ca788ea7608ea761bc4732253d8d13e3c95d544bb) (k 8 14 0x27648c9e824c8ba7a3f9350b30b322e4f49a8c65d88f1de06327c7683e9471ae09624c45966589821de6248b8c496247c769422346945e8bb14f2864d52d12217a1d453c9312245cc108b10e1dc4a8911371222c5172844ac8988f08f1265989e89ea2e4d4bd0830fa35c6184996626a2ccdc89329e38c953043bc3f8b317a24c9d8b1284795a45448e92f1da2be2dc4a95117a2049f14e25a28e608690f21431065c43aa5e2347783ba467187693b29c8f94209f16e35cad91f25423c438d70b22dc3a8711a456c76951060897116388918fe4dd7515f25e4ed2d26a3bc792c559)))))))
(br 140 (k 8 20 0x129286389452721c648d2106f0f621c9f97312648c3895904710e2b45b8931351264fc715a4b8850d3528a565212725d8811351525149082a49093f3b44845494127e28aa6a6a8b8308a92561da9087948c2cc4d52b1172b64a4bb2362045689584a95f15e8b92f2522b52d14329a3b45991d12b246224599295144f95217645c5788711628c7192b246256194a9484b72c41dab089787909f08e718892044d4a90b7246205450812c4a089985b89f4d491a422464bca08bb4e4b916125e4a4428e30925a49c93217231a2242585545c3a89314129a56c9c91d0534ba9529787518b2569191d2bc4780fc2a8a945c4781ecafaf25bccea465d9c61452562d24ac4fa6a16626c9d1c62ed1711d27224d2f4ccc10a292131e2dcb28ab93f2665149d1128b88125e304c7) (br 156 (k 8 16 0x3e8991a215226cc714a0d10da63921296598af14f16648c3e9351de4bc3696e16323458c550c72364b4d12824484a45192f26e5088912249c4c84893715e27c3d89793527e2bc3393724e9197225a22448c21c5ea5227c568b91125496e10e3bc9195714d1422f41f4a68ef1123a86725e12a1ac3b8a91729a91d2dcc138c4d4bb94f2ae49c66c688a94a44d4a79372ce498304bd0ea4dc2f4bca7a344a18908d115e94a460af4d43e8931365048e8ad93d0fa2a5212ca4a4b72ec19c2a4871722522e4831571bc1bc46a6e1764a46093708d55d232428f8508c128259d33) (br 148 (k 8 17 0x1de0c42be6242dc4fb5a49d171de3687906d1325c53509f18e13a17cbb23a6884f8459a246c5d85d824cb3136cc8f2474b103f8bb2e426cc092d13e1a24c8da2f4588ac95f22e48c9a8932363bc12c4992324e50c9a86892f2461a20a44593e7791b2c49d51449427ca595f58c9a9711572e24bd2b0c597647c598771261622ccb718e2462c45b92b142578959162aa22cc39b90bb1622dc9381930a918918b757c6b6241ec4988b0de274419870b71c62c4a58a7a46959de1065c45895f46c20caf94b15f4cc9391d00511226653492a6a474284ed0e30e2494458a127c4988e85dabe5144597724e5b8d623a31c508d11068dad254831c598b715eaa92b1a22ec45c5b88315b26653c9f25647c57c5794324e5fcbb2e41a22cc8b88f4745d843a562aa25a2fe584938bd5549b9722fe50c9b9272ec958f25888e92b1060ed1768b9372bc2dc9592361ca908e96e31c8f88346d21) (br 144 (br 145 (k 7 15 0xbe8af0b7152aa91d25611a2be124a793f2ea554a18bd11e5487503f0d65d4a19725d85d8aa8a10fa3065cc5e87d14217a1f45099731aba9614fcb70754dc60c5688b11e938aa92725a5042b45da7e2de9ba2e7185089325615e4dc9f9432ec2ec959351e4ed) (k 8 17 0x13317250c49ca18661c615260c4395f24c8d87195f66c76aa61820d6549252865545e87d13e2aa2f45895a2e4b705d0ee3b4718732ce4dc6389e95310638c4fc9e8ce1dc6393e1161624f45d87d1c6254c110206b17654c4715a2f44f9525ba3a2be21cad93323e204528ad0871162bc5694213e2cc5b8752c42ecb95043044189127e31c1bc598b13445086395a26a3b43a8e31890fa23c598bf9622345289515a5d89f9533446384d53d2f61254d43188d4fc5f4b58a50c64fc4088d54c554b0a96bc8f213e2cc62cc98a1584bf8a517f4cc5b8ad17f24a5aca984f96e718588ae8b124e3784b14a2f62e29a8a5494bf8ad2ec494bfa3e5c8608b10fe47c7187695f23e4fcbb08f2665ec418c71221361e49a86f14a2dc3593f2ec471550d623c54c9f95b2be59ca28a116e244ed12526a27a9993f2ec4fc4199b38c9f2a517)) (k 7 15 0x31c8e8872ba4fcaf84fa563bc1b4418b30b713e40a6a2f448ccc8bd2843b4b18999232ea958bb0a110247c769432da4bd710bb13e194b48570b620c50a4a2f416c418bd28631c5ba3a4485993f1c62148f8bb09f2562ec8911725e47c5dae227e49ca1a4a25e48c8b91f2f25a42cc8f8e32045ba6a5c89a8af23a24c8f9231c64c84f4b8a5e2e45d893a4647c20c6393d2e22ec5c91f1224ad350919892b29e9452ca47d2509eaea4b458979474d1))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 118), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).1 (Nat.shiftLeft 1 140), (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 118), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).2) :=
(br 136 (k 8 16 0x4cc938a593f07a958bf95e58c538589660d22cc988718951665897617225cb88891022545588713e6188b92f09f2e4c717e12e28c4f8bf1561662dc559611722fc990953620643c89f2c416645d3b2562e4064348b9504910ab12b2962e51718e18635c438b113245c5face25e4ac45c9594915e998a692b46d9316e43d5d1711ae2cca591f13e44c9391b09f31c94ad25a85187911616e27c3c98e25e166618ab2d45f86589d9332362fc658bb2cc4f84f96a2acb11ae15e2cc8d92b12b1ae5d824c9d96a2ccc714b2765c89d95648aa225e27c9d8d71964ac4c94916e30c5f8718b329647c5b8638e323e2ccc313223c458bf2e539) (br 137 (k 8 16 0x2565049484b8891622444088d0f61d494a5e11a08e2ccb745c28d231292ea49458458a7e55c50d2316e504bb12717648c8484e92710a568af1662d46c85d8d916a2445691d24a25ea689691d24a266b792952c2c4584a68b523d3745c57ca596b25e4cc23c2b56126e26ea59333648d8364bb4b53509fa2e674438a18911665d89f1612861cc4389f16646cad4844a46c91b4accb14d25e2dc1cc479661722b48e94111d15d2864b4599625052f11e23a58d234d42c45b90f484bf) (br 138 (k 7 17 0xf21867186c9724dc50c719371ae2cc5b8be8792123647193730c5ca5e1324c46ca5225e5c45894f2525752319130638c38c6ba764a4ac8b35245f9410953022444bc9d17e16e6144095d18627cac92b252524b931c2ac4594116632c4f8b71411669d92f0a492f12f25c5d89115e15a0764acc320447c959312d659cad893891504919169b8b313e2464c4a79332e2565611270b31ae2a89f1225596231d21) (br 148 (k 0 0 0x0) (br 153 (k 0 0 0x0) (br 135 (k 8 17 0x2b94f24e4ec8b8478b72e64eca1a6e13a2dca592f0b323e4bc7308b1b32565ac3a93e4ed431065c89c94b2ee4bc9d86c81f17621c3645c89f57c9b8418e312a2cc4dc268792c52f1374ed2b0b913e1e4c085d92b11a24c598478952744189797227cd92729a8ed9af2561c69795d2b211b57c9ba6a2124dc599612b44fa42618991431164dc45c9596b10e5445192f274244a186310628c2dc771665d88135c4ecb194316317228cb71712b2474a688f1c65984e8b709d2766049c82b8b91465b9522cc3645187915a2e4c34d44bc5684b87915a618b7484bf) (br 76 (k 5 10 0x22e2aca688b8b31464ac4bc4a91b11612a24cb307927cad32c2b41ec8112f4fc3891f1665f8b9) (k 8 19 0x2fc5b88b8bf16e24c731411762cc8b8b72ac4f88f23611a2dc27c30d492825b45b98e26e5acab23618e1089d8c313b4e424c6b8cb13e2dc559172da18e45d5d4840aa63a823889189787e45c6109522e4bc1e8d711a32c308a331a5d48122447c2c9171022acb38952ba53448c498ab12a5d84bc8d8e65dca09964884f8a315a1443d88714e2bc4ac5998614630cb717e2765042ac0f4ad25a409121171c41a4ad2449d08312e26c8d91f15f2ce26ca194d08e31c9f0c313e13cb309145c234558c30f2a58ab9232862cc5b92d29a4ec8f88f96708e5245b89711e618ab28c5f9720b70a6958b31831268f8c196727247cac92b17606a204ac961594a4a7626e4eca48811221225b44f95d4851703092a2b45d51723e5654d0932be45c1c49b91b24215c518ab29a5b9231766b8ac9392a2594558b72fca9))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 118), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 118), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).2 (Nat.shiftLeft 1 140)) :=
(br 137
(br 95 (k 7 18 0x9288125a4f4aa94527e2a443d0928238c8e9112522521d4a08b9106444848de28254c8892923a3d8264c117a24a4dc1a8592aa49c8a9090b12122a471a425683a9711322a42b9370a9484ad8b92125350f0949371523f8951c68e96e10215725a9f87142442541162304888af88111638c3b8a995f49c23a2a4458e318c474548bb57c3aa6e15a5e92948523) (br 108 (k 8 20 0x12a41c4743b89715a15a4a89315e2cd2f04593510e49d2128a2749592916a9185693d0961643a92b2522561d4bc8af23a23c94a6a24493a2e12258caa92b1172b44c8b51431361dcaf14f27e504978830ce12123a4ad35102425172ae5983b87508e2844c87d13624c4d490a1e4745048e91628a4dc8491d1268b96e608a903387511626c4b90f2cc544469611254a4a907715f12e4a43b96e2442345090f15a244408a524a54a5e40c494609352122a4515290a51625988315e14a2345895a2451712b162919720e20e65085286510e24c5696e1825a52726a24411708e22e418770fa5442a885234528a88ae24d290513061ec59c3d89325228492a2e478b92a42da1fc548570f69092d24e27e9a82b88d22a1ec9a8ea2de4d487254a082e4a50ea12c1d49483f82b9522451724ca189b2ccbb) (br 101 (k 8 17 0x17324e2fe4cc938892a65e43a951066af93e13e4f44492d4bc9184e95312b16950492a4e24e4bc46d2b26c468a994d27a494a591b2d24cc95860ab2a8a2212e49c2c4af91105ea4e5649f54c4f4308792b224ebf9452f25844f452ca297d2664f55f14b27a5143ca6a2ba5fca28ad49cc109b29649d1145c21c8b92715f10e45c7195a2bc2ecb898723abca469086084b8792b45d82b47154421cbb9571032a659c9093e4bd430a187d26e5d92f256274528ad26d0905991126a4c91d1762d529) (br 96 (br 136 (k 7 16 0x4e9532421c65d88f0b92cc41c4392f1662e55113316621c499211160c652c498b12a6424aa92125e38c2969588b2e620497af68b93628266c589892a62f42e4848bd4bc7191d2362369082b2424bd1762cc4ac9d15e2391d61c13e9f8908bd1c646c8eabeb982144d9662ec718bd1321662f52523a4854b2dc5fc9793328236618c8ba5625645c9d2a614b2a29589b09903e1dc9f2dc25645ca98b493a4f8bd2ed27) (br 132 (k 8 15 0x17d14222e838838d61ccc789305087327cbb11e2aa43c5e840a564f49084f95e10e15c4e89e92127c5e97622e599521522bc8187b2824b44091b25e2cc2cc9e94121e27a5052b0a12ba2043592b4b44789e8772569093e30645caf95b23619c4192d26e4c93610f4bc8d91f26e4842f4908af2a618c5d93748d4315f14b2be4dd4509b1524ac6d4249791662a6aab129e89f10f18316696a9a13e4b4ae93f22e3062369ea569784fa4209b2422f55f08b5cc2cc4f85717238d3d504b7) (k 8 18 0x8716e1f4489690bd15a5dd2509382b8bd2bea993e1365ba1e0ce2dd711591522245bca987327c2a44f83589b17627c471c65ba3a2964dc2849e93311e4dc52c589375ec9b0bd1262ce4f4568bd1062ecaf1022cc564ae9610f65149988127ca90ac945296245710f2475351532d238d2709b23a2cc3e8490ca2244f8a92dd170bd2de1e4449530af8812a49aa2e2865e4a78a78bd2fa2a4a1a1e54d2705889f10e38c5e9525d85694f1064749a94313e57a4610e4bcaf8bd0b70b70c620cb594510ec195f26e13e25e38d252f4590a12421d449cad97954c2cc3191d10e5b8a985bb522a658ca1565692461021dc5e8b395f08b4b4928a151450c9d07325a274459550ea38c9293723a52cb709f136579122ce55ca192f1532e653491a4a24e4ac838bb1235c4b1a6a1425549f8239125b972a0899))) (br 136 (k 7 14 0x1790f62bc598af92b2ae38c3b8971660f638d7927c438930792a25649496a1c65e49e88916e16e4cca894b4a52105d29e534a09531322c625ecb9462ec5bc3b9612365dc949212a6a883e8b31462541b44f4a08b91aca1132282584909290aa4f8bb2dd09) (k 8 19 0x1352f2584a089311248c16e8b9232365084fcc6a2e1762bd232662469b881236548b88810aa22c8d8af06b0f628ca988b17624c418418a124e54c4b93ea88458970aa46c57850c5089727c40aa22c6494b0899092aa295a2a5c85d8492562dc8d82a8972fe1249591b2a440a429489085d07324427ca312614c124488872ec20c568870ee2442844196709114f5dcb388757c9f02b2eea993754461c5d9372ae41d4312f14627c5c4878b08890841a8ad2e443c8f92b2464849490246ca918322e4bcba8a31751fc3a83d8a52e4458571522241acb292f26424c3988b17228215c8b92125c59821c4c8d617c298b30b32365348b92e24c549425689082aa822cc3b97d27c5445754d3025c490a1e15a45c9588712a124bb2dd09))))))
(br 84
(br 132
(br 95 (k 8 18 0xa310e2043d8bd1470da1344e8ad0f62949f90317a13f2c643d7715a09d17c5190f4bc3d8228850f62b57107b60458c9b8d728e43c9f8559032ba4fc5eae2a29020de66c3182588310a5b47b25e25e9f9030452acc108b0de2945580d09e1ec7148c838ba88d08a2ac3d83d8e2304c88818818ab18e2b43d9822353927a4bd1f0a38a72ec2f4ad1ae0f64ec9ba1e27e4dca294f10f0f69da3e40c4dc6386f0721ec4dd0f1ae978b7484514a391f04692147c7193b16e4bd3f20e54529) (br 96 (k 8 16 0x9b89b13e16e5c88111b29e48c8b91f6b42cd3f0719434ec8d92b21e48c978718b727650c50ca391747c12cb290f15a8d87191f48c97a8a3825fc3b8a72561ec9d8a1ab259c26c63a5e23d49087a3e16e9589f25e9e90e25629a20c4993b4f44dd2f0b916e4dc46c598b927620471a5687831ca1a764bd1f0af1722562e42b87715e47d2f26e2ed231ac4eca994f2064ac4f89ba5e11e1dc5392f1714dc50d0322eb084195913e4ac48c5b91765c4ad435244bc1a4bd2861262ac8f9172ee4187b13714e50c568bd2ec45c9f0e309f2a62cc71b2e2ed2b5749f8918ab0af27c50caf93b2462ac45c9f07c1a88b8b712362495863a5e27c7714316e27ca391725e26c958a19492b25ac4154d4505e881059882a99954bd6d07109f1a41562f55306306cbb88913e8b85d9472ce4ad3b4f521) (br 99 (k 8 16 0xa797f16e51c9b87711a1264ec568d7122b381692b2e6554a690e2a6978a692f51451cae93f2a62ac9c8be96153435c1a8832725346112b0d238a7a2762c6978aa88712a69c7113e25e20c4787129a4892b2e260440a2e27626e21d712b245c979453022051f15f272534b08979512da1e4a6ab227e54c50ca98e29ea5225e2dc5593b04f69c69c958b7286af9371290c61f447cab12b0ee5b89486a1262ac8188325e2ec6bac22b54f0a50bd0632dca995a1ec8916716e15a1c459c6b9534ad7d27d21) (k 8 15 0x772dc9d8a724614e2ec5b92f2a650c24ca691725e54d1b10628c54c908a7112948ae2c20e4b88a516e22c288369422462466246d09a0f65789f06d3724ec8b89f4f456922224b90b912f47ca49292862c21bc9190641c4a49096129a43c9d8a988324c624b289921ca72041b43e88113d27641c949464849b95623e46c9794307620c918498570765384c83b25c4f83e95309e224ab10f10f25e21c2cc43c59a861c4b98ae8d91713725245c958711422549d14d25221c23443a2e28cab2dc4789494927e15623cd199317a24d372ca26e2749498312209e52cb28488ae558ba9392345ea462464e50f0ab41c21c5192313a5952b2ecd7))))
(br 129 (br 108 (k 5 11 0xa89251234744190223e4949d11d23c4e44848f94d24a48c9d90e4dcab0bf14622e2ac5fa4a5c893) (br 144 (k 8 20 0x8e8ad16623a21c9194e07e2cc5796222e4f8718b30be27cb688f90e2c4ab0af15a17f27a5a4832e643c4bcb994b12257a8e4ec43ca99772d624c9d94e0aa8b8718ad14e4ad3713b2c2514a994f24622c2b4a72042bc53c8b8a127c8f88b82f90e28c919065597a28e59cb895924a53c8f9532864ec9785e92f29229c4396d2b48e93715f28a524c1a5615a4ac4f84e55f24a978af8934ec57c9ba2e27a4e4b4a3a0ad51c9a93b1492764bca7a5615a27d1d61c7909b12647421d2b15a23c21c9289b25656ca788f14e4f982286514b09492f2256af93525e29c4789796b2a618ca193b0f659c5588e4dc57c9d8ad3124ac2b4a3a5ea7aa2638878612e2474568212462044eca51232c41fca791f26e5584b93718e1bc5597a29cbf) (k 6 13 0x13b2a647c918ad17e1f4494a392f25647cc712b24a4ece30bd24a48c26c4c88309184d0960848faae4942a8fa5f9564dc22c8f92318231c468bf1072ac1461a447d353129193b494b9))) (br 131 (k 7 15 0xd646c9e8a291b21ca389392511e2645e94710e4f83f89b10608620cab85723e31c928fa22c4d4498bd10627c872ac2344f92b28609a8f94b2360ab4ec8fa4a5c85d89f2c214654c6113f2a6092a29422045449d8a31262845589e9530f2204bd35c0e250c3ca7a204c7153147147144a48812ac9f89c93f1064397e948b115f1254dca392b0872a2106524a34a44ecb909d8b12e6439252fcd9) (br 108 (k 6 14 0x11e4dc21c9b97627c5b85b8bb0c45249188f58c1ec1acb715a2cc4791604f0a220c5f91a574408250da116294a8a4a5c8358508992cc5c87b24620c4388f12626c5aa3616224e53c8f9232fc5c88b8b94949d) (k 8 18 0x12310e4ec5889d88123a4bc8b8b12cc24c4182394f12629c8f22e4f841925286224a792315a304624928a3286a98a185688b61c3b85692510e1dd511232a627cb589329c15cd38368572a64f89329e22ca338c25d3715312657c418d722e4bc91a365e8718358632c21eca2871a5e20c9d88f21c254468a517a9197e143166b694f3063045e92b14e24c1dc538c12d61ec3594f2e646c49a6e2fcb708713e2c435849a6e1245b8bd07709e21c5888f10a18ce308716215c4789313e05a5f5511e4bb14317a26a59d1b12325e2a620c0d4a71164c89b16624c929c627c54c9d9230fa2fc2fc9da922cc8f13711e1262761e43588726e48c50ca992327c3e91e0bb2f4e33042dc60c4393b35c20c4b8932f446a369083c86d17e1fc244a88de1a45386089127c5446096e2a227c3c8c1494469729c89d)))))
(br 154
(br 131 (k 6 13 0xa994718617623e3495556430cb48690b24b54909f17e5c88e8c312610e5144c8bd156ac855a9610e5f8d293b2a24b48f8a191f18656496946132234638bd2fc43d4b2e53922e13e31c5e8bf27a94895) (br 148 (k 0 0 0x0) (br 135 (br 144 (k 7 14 0x1b48d8ad2a24b454c4988d8bd244144da82c891694b09452da56a7213e1f41943e84985913627c2569496ad213e5a43cab212623c4688723627c1d42e8590ca1c45f84f95a2dcc11866c8a316908f1fc489451af26e53c8fa5a46c53cac8f228a54c918538b717a8d92f6845e4b093d1594dd1d0d930246ca98d72de48c3c9452b22a61e4a2a9e2a21e53d57cb1) (k 8 17 0x2565bc3191b2c22cea688727611e2b89e92713d18330aaa9674ac6b94f57c30c4ad6f2c246c830b12aa46c205671ae8e8ab9853625ac4393b1255849b9710bf24e58ca593d2a20f2de8b69371ae15a1e4aaa96254438bf2759912712a5c4a896123a4942e8615a4c08a593d0bf17252c9eb022546d1372e2664bc9614b54912f22e2cc8f8b595523e24ae097929225659c5991f2e44748b91eb784c89d25e23a11e4c9624ec968b984123aa8aa60bf2548191f08b1825456518653d371731634dca78c194f2ae969815855905111a4b44f86d2c22a227c5992213e25a4ec4c8ad1c621c5bab22cc26448c568b35144883c972a582644d9c62dc2cc5b9551c695a5e2fcc112d09517e30c8f06b17e5c91b36539)) (br 92 (k 6 12 0xa72564dc5dcc09492f26c93919d17e2b49792513d25e608bd0ab2822c55912f2b22343045faba4b4638e328a9ca3e16256c9e93723e8b951) (k 8 19 0x4f89b17e1f445ca88bd102664c086d0aa14e1024f8c323a908f227448c2a917524388b98772d24ec918b49992c2af91f14f23a48d4b0e323a47c91a5e2fd392b225e2f49c8ab17e22e4bcae89f25a4ac3293647c990632461c48f85515a4ac17e5648baba52c9d28a5441f42a9590e2264569811512451d0ad23e4bc959232a213a48d315044c49794308b12f29e47ca18811864dc7951cb8a425885649e86d10e4783190626e4d83b94f11e28e54d1d24645c9593e1024748f877136538559611365984c4a288f45c9b9531224bcb18a793748c9584ca3a24226c9591d1531364744c94e608439170e65684e9451464ac9287f23a264b332c21c4184c88d5549c8c993715527a989452b22b25052f2728f8919394842044ea4a14e2c6485232a64ec97a3a5f89592f16651cb092513e13a1c491982246588608b30ee51ca98cb2562351d30cd9)))))
(br 91
(br 135 (br 144 (k 7 17 0x7a2865e96b14a30c2244a83988b2925146113e5885d84f8b32c4448a70bb2945dc9787f22e1dc5d44488221c4bc8e95a2c46189311a8d8618bf2d62c42c4ce9472362357122e1dd373640ce2c4448ca2ec5385706b1664f8bc9266084f94325a1862f4a50da604b585d953276224c096b186a29370c32864bc2f4a9b021865296b46ca1) (k 8 17 0xae9852e247422cc0aa229e4949ea22172234568a512a9c89791b272274618b91b2305090c117235c848a78848e61325c9454b49284ca3aa483f825cb913b2e235ca6a8a27a8d8d62722b44c8c11741fcac89711a2646b91b17213a4f4d92c42c4a302998221c528631ae28c45414cc10c635c51aa628a0bccb93713d2ccc322c1625c8710c662cb789d09d16218cc11451662e4a68a122254ca798628c9f1091424dc4e8b11371422ccb79532364e4c32552b11b2921941543097217614221c4aa222de1cc2b94317e35c9ba5e25e22c4ba368489291125629c439825e86b88b16608b12e599372e44e85984f91524e4f48e9371165889b982a48b08ad09312a5089593713e584b89493642ecbd093304264358b917a304b342446c278b90ee21c5e86b12f16a564a69251325249d865162454d744517)) (br 132 (br 139 (k 7 14 0x338ad1822ec4a84e98d15a4bcb88950a11120b4932aa3b85e88b1b22b44e85e88d1425944e89f24c8d83b89ba3627c1dc224bd0d62353d10e264978e61370ab2244c95a319ae17625422c4a8c621c66c3d9650d717626d531cd2b07f12622c6c83991135c4bcc70930a11ac4689f4842744296b27e2f42ac9913e31c952cc2944e8711724c42561bc8724231c59982264e3) (br 141 (k 7 12 0xb351c31c59a7617a2e84593127e29c6b87717a27e9e90e2561265e93f1ae18231c6b8d909e53cb34bc25c5389315f2a618654d5d2b45282cc979531265e8af28422c5295f36416622c31a562bc4989b305210bd16b27e1ecd706b2865cc9b93d0bd32a4445293d484890534508925e88526495) (k 8 16 0x35c278bb18210e1d4b785917627c4a9531464e8a38a313e254e309b0e62f426c4f8bd0ea609311666386188d14906328ea095f4bc25c4e8c152c52ca386089f2be31cb3a5e2783a89f13a154449465c84445e9122642845e89921c6c8b90a113a38cbe8c18bb13a51471a765186b95318e1112e44e8c75f49ba5e8a8b68772fa26c6b836946302664428bb1ae2953d0508fe21427897146598438a326e4589e8b897263821c4917222c9c84c4b8a8a5b49907312e4497a9484287f1161cc9b8631ae25c27c4b97a2944d89794526e13d1b5291751767194230e5ccaf9371c61366398228a1dc4593713d0da2952936521))) (br 136 (br 139 (k 6 13 0x2e45d87710e19c9585f0bb13a26c4c890b0e66ce313125e554c19572964ac8d8752cc484224498993042d4a9853182958908c12cc5c97a2422cc3048a972254c70af16252446cb18ab2525a894949454d7) (k 8 19 0xa98e324224254c591214a44485987d1164ec9091506722a485591122ae1ecb529a5884f8a31162a25f5152e49c84f8990f6224544e32a622c5c8552f4284448bb1214e4c395717a2924e44c9531662c4e3116151524b896f0b1136a593a1124fc3d88b2e4c1153067484429151626b84398116a5444d88b2424e44f82d89b2be25c1ec4d89752c9e84f2e45289531c4ac9c8b927a484474b111616a4849e9530e32242c821c358b50fa165391666086093916a54c259322ba1543a9725e85a8398852642ccb135c1622e46723a0ee4588712a6184d838d2b09e53c9e972254c746c2ac2c4bf17228c6b89592a38c14638c990a10e654c978631162a64c850956608b92f44bc0f8588de16c3b8b394f0ee318950bd13a2e5731464f84f94f15613e5c89531d27)) (k 7 16 0x598ad26e30c5194910e22c4c812e46ca89422752b22e574a089c8b095d364a089e2a2524a093928cb917e2544ec9789f2fa4dcb094523616a1848d98626454c5c9371762564b4a993745c9391b364a88bf2825886b8c32ea2eca88af0ab17e2ec2bca124e6c8950bf17627c5445788b282a28618d72d62ed372c521))))
(br 147
(br 131 (k 7 12 0x28c4e54d22a18e8891d13d2d6948b38cb13928a4a4bd0cb2225348a8b917a5889518ea984e8c713354c2e44c9452369c9291b228a4e45e91b25243a761253045c8af88b27619c438b5182495392522ce09d10626c9c97e6092931cab) (br 135 (k 8 17 0x24614418c50c97a8a4f93b26e13e5446094510e51c9d8e326e5d83189b12a4dca98438ad28a4e48891a294bf1230ad3125a4aeaa65144489f0ad16729c4f91f30425e27d952844944bce31329c8484a7a4628c52c31967246978ae95527235c3186f1464ec5245f8731ae97aa627d110b11464bc3789792227c1644886f23e27c92a725c9372f41cc2c45c93d3065388a92129235ca309d21c0b914611cb38c14455313a5149f4ac2745c89f11e35c10e5dc9195328a26c6b97627d2112136517) (br 138 (k 8 21 0x9513e25627c7910246c25654c9f15313e514559892825a45a93129c519622aa51c5591713e13e2ac7f0a71ae27c55af21c4a104f8630e2889322224bc518992929484a84909f252888ab12126250c959370d2489491622421b43b9112526b97613a234538691122d429c4f89d26427c979670c62549d8979171cc4784eafa2568d84cd1728221c5e94725e9888b86324627c2b430a8a9081383f2629b9626588b86d13e1564a45149ba56484bb1026c81cc3394e29e48c3a8832924ac4f9462a2979291b25c83a84a95351c568559ae15623a51c8b087156b48bb1b24a5212fc2744a8a716a1a4a884f9430bd2fcb92924c4c7) (br 144 (k 7 15 0x3b83592b2726392312b28c8f8810892a256c929560e61dc538408731460ee1ccbb14ea988f1510ce2ecab2941f4ad9252920fa51ca8a3a23e2ea244c723a9c8bb15327631c0fe18c3e8394e45d9565e865c3c8bb10e59c9293323c9586b27cc11672e651c6085f89517622c60ada28e0e635d2f4745d4a38bb53cae89da561462fc5e8bb12a53c8f89da567184789f29e47c488d7176559622b62ba51d4f25638c23c928a516235cab2842ed29) (k 8 18 0xa312aa9860a5e4a45c9671ae2a622c5189f09f2e444855898ae647ca092316725e2483599923e2a659c419562649f89f2e438c57caa93f2a69c8459532e5512441dc508bb1962fc5385510254421c9c8892ac53cc39512aa5252906324660c4193f2ce4bc65a365a83385895329c9c8bb16711609a52453962284ab16727c979825e89c95127e23c8f8558e310eb38a98ab52c4e44387711220c53cb54bc474aa93910e2f43587925e13621c9f30424a53d2f13e5c98e17231c2e44e89c89d2542ec5e8b91ae51aa6172a385a94913246c4f8a3272438608bb12a11638c4aa7231c4e46396721d3b4ac2ec9892b2aa2444c8c71722ce624a6828e634c385554c9f89d2ba588c75245c9292d409b22c5e88f09b2ac5d8478ab27cb10c7156a592f30517)))))
(br 161
(br 129 (br 79 (k 7 16 0x59a424b4ab2562742c49790f1825c8e30891721945995321e4ac4c4958b52722e4e32f413238d1d13a454cb0c111d2ac2046c8c11562344d84849b0d64ac8789d17a32c32c7189d65d4711c1ac7190922a43ca693f23c871332ea43c102a39530ae28e21ccb47438c46a4aab828e9e92d2666090917a8389589b14f28ea092f11e1562a62ac9b2928e90718b083066c99511c645509172534c7) (k 8 18 0x2343889d23e474ab85710923e4c84595720e4b45789d23e5885182052523e5f9722d4364ac88397e11620c718b31362fc588d94f45f471833812c830ae2bc8b14227a2fa4188e8b126c91166a393748454c8ea4a28e8f98227a2849993116230454cbb82e91f1661f4108452ce4dcc11422c5210c10ce9297a1412be4eca989b22a47c9125a2745f8b597724a474838b304d23a4c4969252124d8bf13a47cc131c2346c8b10d911a8e88ea0e59ca68968674258573044a8c7474a6abe1122444088b23e484454849312f45788d13a1362044195f15125a4e51d2563644e91532c4548f8c125a4ac8e98ea38a296f1c623a4e44c909234608630849934f49c88d2ac41ca315f17a304558bf31d3b21c294a289d18713a38d0f2aa26ca38af88d28e274a29552bc2f45786d16a36431946182638bb93121219626c87a8e2122343049b2aa43c3f8bf4dc638de2e52f)) (br 131 (k 7 20 0x23a14227a1685097635c5ca523565f41bc2baa651c41851c419865c84f98235c8b0d92722c45d92a23a22c2e46193d15e1768e94d27d3f1562d24ec8788128a4fc959612a657c21c57a3652c3f93713e27254c9593b1628a8710bf2da5349e9450610c6154b896127e2045fa122d5292f420427c9117e2824b4848bf29230c5e8b392d2824f9822e4c7) (br 135 (k 8 16 0x724546c8b10d925eb38a532e1b21fc8f88f86b10627c8722aa381ac339452a615c4194727cc107f2e228e26cd9212304bf09528e4ecbb0c10a54743f86c8a132a8a92f1369b85f91514a204418911464245089b0de22cd713d12a4845189b29a08730c5a895146535671724e46c8a59492724ec4d95355c6ba562464245f84a8b10de21c5d89f51c19c438e3272b3897a6e35c59c9b92f18647c6b8bf0bf14a27d090b118620cc1146318588458a30e6514b38d726eac8528a31329c8e25e85889d102242608bd0c11722743189c91a55cc314925a2f4a88d90a52f690a5e4ec2f48d8bf17213a13e318a11c66184b09f07638c27c408c612c4789b59c9d8ce35cb3) (br 138 (k 8 17 0x4c49091d16221231c9092951c5649098317a4a4af96718ea985c8638b957c6c9550d718e57caa8de9789d94514238c9492116a2ec5890e1722c44848d0d92524c490abe5cc2c4a485897d242a390e1b22c5570b931cc312f29228c658bf2a61464bcb91620d728e244c4a124e4979294ac4dc4a87917628cc38af1ae32c4f84a98715e5745189f16b22c448791472d657c57c7f524b11222f235c2243c97a50a4291828cbd2aa6044c8711422764bcc4a56364589391471664ac9c83c8a115e5e89b92f1371ae588bd2fc63a428f89c93b2ce48c6c9291722c51b) (br 141 (k 6 14 0x5349493b2a64fc5e9af2ce11e59c718cb57caa85e94d4dc2944d8c115e25212a2f58713a554c32e618230c508bd4ec8709d9732aa53ca9a7a18e2cc2be4dca5302a392912935d212ac18657430d370bd186a38d748523) (k 8 19 0x17327e53c9795f14125e64ca8b1628e30c9d8989494bd5328a28e16c5092d18252ce306b8c717254ca3a823025653d28a27aaa8afa96948558690951022e4c325e12f1342ac518b4ae2514a58c65e8a29771372ee21cda97f504978da8633065041c4258d91825e4da94f57494852a5a18e304438c34f5470c718223c3f97711a21c9792217a2444392f2ee2fc509ae908a38a335e52cab8a28a389d31c4c92914a28c6b90e29635d2f4ac4aca68a11824853f47c55c6b8af8e30fe4bc4fc97b0e1962fc618489771865d8af95d2feb79294dc2bc468bb13e17630c830c12fd4705717e27cd748438c5fd5f2522a660c9789d252a38b914b182ab85d9ae9582e49592951c11c4a92f4dca985f9ae1722fc3388725217e4bc5da6e54c2bc5588913227c3a92f17e6b94b146319572f523))))))
(br 77
(br 139 (br 182 (k 6 13 0xad13a2944386312a2c44845282b46b8810e21ae38c89484a289d2c4cb09d2222245298e2d44dc2353d2b252cb9) (k 8 19 0x12121241c3292b12112b20e1e4a11cc4789784fa4243c7191d40c4c48890f11e06a444988992ac810810c627c4987f2565a43e9590e310224c5d1325984e8910f2424d725210227c4cd671c613e264528bb15e8489493d2ce54c58a0e25e10e5f4528ad485030ad1d4cb0509031022cd2f0f25c827444a12294424408ab0ab20e1a4bc86638c599824a4454529070351032b64cc199732563590711e4f94b2e4c708d2e266ca987912a4544dcb1a5e1726742eca12e658d2b10f29a56c8d94b10e2acc18932c638ca98878c125652d2f4448e86b8c12224f45748aab222a2c4790831422bc5d8958cb18e1425d8af27c4a8ab4245642d4488792c409a2c432aba5c44095930455932988a295312621c5584494723a2c4878690f29b89b9c61c622c01caf21226e494ad14a658498cb2b6514a38e310652c4244a8e31629b9769081ac3c92f2e49888129632c509214a57b)) (br 85 (k 6 14 0x27a25cab94729231c9892d2a217e31c44a424942e4849632ee5549894729a9b89c89924a2e48a90918e4a5070849664dc8384a93110e4844c49b9074249498e2e51b) (k 8 18 0x4245c89098235c5f8948a517e3045a98e13226e57c4c8fa42452955172306534aa8990ee608b192115e204d717e378589391672ec6b8cb18e18e35c4c85c8c166c318988d701f1ae398b30de18c264588b91762cc6baaea98a9863252a386b8c710697a22182284318471ae32c5c9630cb1724186b966848484750c626431c909411824752b29a49431c554cb1c697a0622218c5c8b115912a2c46387d1ae17231aa62a640d471672a299a0e0672cc4190307928e3a8bb24223c5340b4419031031664c97216240c92921204479828793e0c71129590714214243cb591b5cc364274c118e21e23c9f17e0ad13a424528b51826583a8cb2fc63a5e8188d88e88d1322948d88b32c4a95f13e31c5d9c623a364848632565190e14a484274528b514e1dd5309526e2045a8a708124297a1e27c4444fa0e23a43c4f84c95f06e0b4a987310e4dd2f13a266494908b3212294c740c93)))
(br 168
(br 70 (k 8 14 0x13a0ad2e20344394a27441c6b976848b392526e52c1e481907296c284e91524acc89d94b5c445455888b0a42452c2a8312049e97130c4949491121e5f9722542ec454e09291845c85993a35c489420b92cc4a830c51c9b91623c408bb1e5212c4424424a293927a4cc9793e6144a90f0a31762ac578ad17e26e4ac4189f14213e1cc3b97625e21c5697e878cb4844dc47895a3a2843b8a511d28a2424dc9992f2b4bf13a1464744f8a717e2745690732c9c8b940cd9) (br 63 (br 131 (k 5 12 0x2522724245c8a5252a98a9a8e21c425031261112ac4787b126294848b912a26e46c5cabe4a4c7) (br 129 (k 7 13 0x3187d2b226e3c8a511e11523a9796129a989411371661e42cca696251c4e84f8ad23a6585689d1565f9b21c62c4ac94231c5244f90f2e2294928d91565c84dd2b2961422ac599452ea36461a8e5044784dc4dc5f95f764b1a5e564a0a2a53509) (br 135 (k 7 15 0x2ec4f94714e35c4b49c915222304538969395c5490a994729252c5fa5e46c26e524aa95d2e460a7217e764cb89b8a71ae8d94f424bd15329252c9b82fcec8e354c8da5e9084e42b94954c58ca794b30e54cc30c11025f47192528a10e61a9a4dc65c3d8152c61d4a685c86b29a3b95f1462de28a46cb78770be58c3587b59c970a11622944b8a321c9ba5e35d2b) (k 8 20 0x2aa664a48a11222c42e4598633045d4ce93a14d31a594ae8a32ea305392924844e92954c4a431c94a42245471290c714a12e1dca98a52443e89516632c2f4c14e45894b4bc28c588c12e651c8717116221c1ad390c2484609862424a438c658631464a5530c7172255470a11632a628c6f0f64dc2945998e2b46c84e8ad32d2f12f21c4a4aa93727a294518d912a2b4af92130d0911d2624a45089c8b92922cd530b91224a484879106a382b8731c6172424588a106708e379660ee518cb26e16663a5e1ae31c9794721c4dc458971462a625ca795f2b212e5c9372c4c34545345592927a12632c618a994f57c58d374bc4e4948a38c34ac1222cc608a113a9783c9625c5550c725659c8e97112f5f4a98ab2e69ea2225254c2849315630c284b90c32d24c4b14551b)))) (br 129 (k 7 20 0x3041d44e8b117a508a50bd2562fc4a8a50bd2565fca394212a2f53118e2747908728e2ac9d8bf11e12627ca38ad43c8386592117e244568ab1024ad1d0ad10e2fc55a4a6c85589f27a4bc9692b21e2fc6c9150f21f45195d12a2945ea7222a2f4489a128e4ec838512ba5c4928cc9072e25749592d182a08d92e4364638ab1c620c658bf0bf45509) (k 8 19 0x16a1cc4b8871ae16a9484389516a588c70771162c45a8bd2e41c66394727620c458971764885a8e313b2f422c518a09732a6554519220d65a9729c84a89f1b232c488d713b2be27c418872ec2b4c709f11628c5088108b18e5c4aa94b4a4b94242d44a89d15a20c6b8cb14217628c54c5aab224428c9488110631cb92f42745d8b910e58a2a12625c558a117248422c658d91ae31c558b94245885e8a11722c51546c2542b86726e25c418889531b22c46093e10e27cbb14635c2fc4f9150951e435c4b88111651c22c438812a624c3b8c110635ca115a27cd90408d911e618e31462446b8bf425211470a12448d8b50b917e35c9b91b24a9c8c11372ce35d212f48ea1e3061828e9672b2424a396b2664a412230440aa622251cb928a21c2e5290831470f24a5530b14ec8b1111623644dd3b13e21c954ac5581e4a592914a2fc9d97220446cc131d07))))
(br 70 (br 182 (k 8 21 0x8727a3649485592910e52c5f89913a454b491d0b92f64a4558994e5111622aa4f4a09bd25218e3644c8b922e1729493d514428a51422748a88a96213a4446391d0a11b219681863a964a4ac90e0e23648e8b318e264bf1454f4588b218e2e48d91731a5849491122a2c44288ab88b49712b2454504509614a4228958bb17247511614274b88a317e2acaf8558958a53028e93325e27cd914111752c518ab0d92fc45cc1a2a2c5450f214a4445187917e949021b240cba8490aa2948893d1624743c8811424a81e49f1025c4a99171562be5144097116b11e5d54130c488bf08fa064cc5390910e4bc6589990f2762aca792b2ec4f9b20f21dc248ab15a2bc8b8bb0cb14e47c5d8b3092888bf294564b0844a061e445cb49374748883c871ab23642245199629c59a562ec489621661d43388310e28c1648d91531a5c4448612b459c6c93e10e28c45a1e2762ac878b3895092618611665d89128521) (k 8 19 0x4acaa90714a28a2049d13d14621c4a85d92b13e43ca388310e909422cc4dc4b94b27a1e4b912b1665884ac9b8d653c43c83929236478839060ea59c479071062521ac9588330c2c4419562bc5397211e29c43c9593d0a54e4952ecd92222722cc949ae0ad22e8189915e11d256245211665889d09f162204448550da2544c89d444cb0b915a2644a8812121f4b38408994cc4dc4094f48c9e8b10ab0da2051d16725e21c2043c95928e2ecb1484949111665f8a28410c2124aa8791752944e88b8a532a5f4b289d2aa4f4910790e25a4848890922146649d12a888cc9112ce29453841a5e5c45f8b883ca5246c81a722125844092f2824e48da8a0d62cc4b96726e2fd152e4c7)) (br 129 (k 7 14 0x5f820851132ba8b09414b43c8ac9412722545f82cd412a651c8b9235d44dc7908f474659b227430ca0895a5e14221ca3a4615a3649192f45d0906b11e454958b30cb2562cc5e8bf1844885588f13e294146295672245fa1216732c3e8bf0f24dc9586595a294d90b328521) (br 131 (k 6 10 0x949372ba21ca491113e26e54c8d89e9532364dcd92224a517060a2e46ca591131c32c5d8bd13923a454b398e2e45f450a521722ec524a5ac62c435c639095cca9a2e21d2b) (br 135 (k 7 15 0xb38439862544b8a317646c2f46192f09d08e8b8a31761343390614c30c8e92f11d2224b8a586f51c4f44a94b25e474275590c129a2748d93d44490a2e598a48552364246089e90945c4b9c629e25c9191e2924449c8bb1662549e875242112284a28b1242304bd09f1b2484b394721ca706310e4e4958b328a27a4e44e5452f4d7) (br 132 (k 8 16 0x318a319617218c51ac62044e94915912a21c659c610e4e4518b78a14854117f2824c4aa98922a17a9c9214a42f41cc378a531c319672a64dc43a5e2ba5d45ca8e25e4c4a388712e4dcaa86595359cc30bf14629c528d71422ee4dc5192125614ea992f1865e8518a714a19630c5e8ea23c4e8979424a8608831861ac6583a92a28c0ca5e94935c9793e38d2308f1c625e254438a51722f4c30c312a4aca98c713a658ab14e8d8ac95529225e4f4c729614a5d85249e93e2646b2a659c3042b86b17a9b8ab08f12a2b4ac8c12ce2ace30a112231ca588f0d91425d89d35d17) (k 8 20 0x12b1862fc17a26461a5e4dca48a317e5c89591b13229c5d8c317e26e2e4ac9470d635c5d52b25e30c8d8bf364919625040f2ba9871862fc2fc9792b15a6c89485597650a4214718e608d712a4a4564ba8d718e8a85d87514e20c8a8a30aa2446589913d3046ba722ce14a2ec4198e28494a422c65bc3399712e18e54d1524212e65c6f2969784e8c12424bca390e292304bd94b0c663c4546baa64bc5246b94b1821ae9ca560e6304478ab2c24a52148c4f4b494713a35c4a44ac4e9232ea59d472664bd150ab17631c35a961663049492f26690a2e14e51c4aca9a721e42f44a96710e2acc7099162658959820ab2ea9c92b2c24a52146d11))))))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).1 (Nat.shiftLeft 1 97), (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).2) :=
(br 140
(k 8 18 0x43c524be93528220ce313e17e998418bf1464ac5b99a2724744f92b10f47c7796a13e2d444a5218e45c33e335172364ec4c8b5274578ab09333206e1ac4985d23a4e4a693b2d445c6389d2ac0aa1fc558894e495a3643d1f1510ae18c3788b9260ce4749591708b43c9913a24612f24655c991269c91d22e5b88311d24619c418919de4acaf1172ace30579c62acbb3044e4a58971562d43c88b8b31162344b87938c4f89f818c5a9063bc3390f52c1a49a8f24e8b893f11627c7787916a948779490f24d44689f1565d85d94621e5f97212f23e4c46f43ea6a8793312b2668e81cc45c5b16e4a8792ec558958572ba8d93f09504b12ec19170594a49d8a493113126a8f93b1652ba4bc599495450f087a2e55c478b90471561643492a5d93a17645c9991f25646c9496a2962644b91b13b22e5250f334b1)
(br 119
(br 88
(br 142 (k 5 12 0x43c5eaea4bc4a8992d22ac10223ccc94948c5544ca5e2dc8392b4547184090727e23c9d8979564ad21) (k 8 17 0x9d29252cae9211810f2484b918238c9488a94b2ba5445c8c11c648494a5e25252c9a850941102908b51c6305171351611722bd2116a305071170fe29ea88ae96929e4a53f0811120de22491a522e5150a50fa38c4a8b9484274a487b24222c4c93f30451c5f55d0adafa58cb98948792e5151c62d22bc979231c62e43f93b48438c9095110222c44982338b50a11322d25b431a4238c608b512d2b08f1494a4a093d2964d46083054b1569084691513a2543f8af1469585189311e4ec9fa0e0be4a4578718ab13a2c68a8b51268b93f47cbb11513b524a88529351e44c88a9352fc1e434942254524458811352fc19cb312abe84ec4ec8716a2ecb390722e23e0f52322ab791e2965248a95527a2b25249588148c9aaa616a2544c88115d22a989352a2b084792b4841f49593512a4f44acba88112a4f40f44aaba306a893a27a48c95917484e30e313251c8f93b2a21422648f9474544ed212e50f))
(br 96 (br 93 (k 6 13 0xde1dc9d84a94b47c56c9892b45c8795311e23e23caf13e11223c508852e441c8b89f0894f43e84f11e5584f88f0a247c4a8ab22e0e49d) (br 78 (k 6 14 0x3e92327e554878b523e2ac4f8408e316a2648311e2842843f88f21243c418b392f35a4ac2656526a8f82c8872e22ba4ac5c93f11e41c691069e8d613e5bc5a97d2621249a9512d222495) (k 8 24 0x1bc5546122e22e4489595328e5acc795b22e48c979310ce684225750610f25ac8791725e2248321c4e4848790c2224484512621a48b0692dc4784382b1650e43c89190f18d25e4188b1844488f01f4448ce4384b12a5b89c88b0ba5c93212145c9293b25e5983e97129a2dc61c3b8b7254ab89916f2d623cbb8a495525623c4a93d4e4a792148caf12f27a58ca895722e4249c9562ba55422ca095515623d5131a1325c49a87d0f24bcaa8c24f41e4aa9091231ac908439560ee58cab88b11e2acaf20c1e49094b16954417a265472de58cab95e2e426a56262544b195725623c5c857166878478908872ac3b8c705d28431c5592f10e22cc08490ca2044a8559324189c9412762642698122e10e254c71022e52b12b11e2d45ca1e4484789921e254958fe8f89f))) (br 76 (k 8 18 0x4acbe94b2ca4fc20c4f96d22449820d2b26259c8789517e7188b96325e1dc4384e85e9065cd2b21e8f85589d93138c20ca38a388743cab91714727645d0914b10e8f8a32755d15928e20c5c8a112a0b317ea3a5247c1644085d12a1b4cc94f256292d28274b4a8e55ca78952d628d7523e2fd3106712951c8ea5e0c22129793150515084879276948599c6123116554979c60d25c497a5223ca11561c64548385712b25e2122fd15124b94e423c4480a97d27408ca08932b69788794160c5f8558b947cb5) (br 92 (k 8 16 0x51c9492f0ae2562563c92f0fc5588511e28c2ac51a3e08b454478a316a29428d1f15659c891151292a21755913b22e908b508910a4fc2144f88923e848b52944545a88d10a50854436a425589590715611c879465d8919290c65c49d84493b25e9c89e88b11a4843b92f11219c5ba2a256484b393b424544ac91525e10aa593928448c4f51717e4bc8a85710a5588b9492ce2fca538c27c2ec550120545f41095d1943885d89f3026a46d17b1644ac8f96131628e8a9552ea5c48d26a0922928a92909a4d45a8d22564bc4a5152b25d45a86902c94a45434a926649a8f213e43c5d94638a454878a32fc9d) (br 80 (k 8 20 0x31c9084190f24641d6b0f223c5a4958294ab20c8784b47c27c2c8a50d61e4368d09072721b4c70908f21ac8b14624242a5205110e1e48115520e6388f08f07111e48c8322e43d1f0a795b25e9c89790627d2924c55c478832961cc2acdb883096638558930ab31623a8e27e454504c595b0ce5cc4f93f11e31d2112a28d071632c21ccad95316a454425310ab26294a2e1064e43788d10a45452d211462b24847312a10651ca993b31d2b21e5d84a9292b61a42bc228bb1064e447c959171563685d2a21e44a49cada4ec1b49c88d5d5212ba14b4e49489c8691569d8b696527221c4a93b4ac4aca088b45c879314244a42bc9596d2122043c8890ba9090a2e22ac9492311f50498a2a2425d436883139454224854bce312f12a21c398928b22e2948891290f221c1249f8b529e2cc3c8ce2622c84393b43c810b49650ce43d5d22a176be836a4a0b25a5291a45549d94725e21c21c9d9474948a9712349d) (k 7 13 0x2ac164951153025443c80549ea564bc95144be83693d2345245591f09f28c4a90218e2524f4a58f22764bcba92127a4a90f14622e4ec9788f92a0f2ab8a313ebc887ace23ca510f25e25424c3086d10e15657a3e0ae24c638d659cbd))))))
(br 91
(br 95 (k 5 10 0x9092313529221c9091543c8e8b511d12a4e42c43593543c9193227243cb9) (br 113 (k 7 17 0x182908a510e2c406e17c298bb0fa2849518325e6384a8af10a55cb38ee53c4bca99671323fa9606113a254a111a2e4528990b32425892e0b912a8a82556f13b2de90a8e4e46f09493d2622ec8713e13c4a85c8870b62544b99b4544ec9795317690a2e22a4249c8c113a25c528b913213c24cb103d11d0ce43860a420de23a0f4952c56911712e53d7d46c4249c95713d21251c9f0b91492f255498a122c48da2e10a1548d8af1821825c8b148523) (k 8 18 0x14245c448b11025444cb2e51c65c544608891465d89f11c28c2c88122a2f80bc45817892064b122e424508995f41422d44c8cd27c45a5210210e274a1296304c712f2961ec2349f10a264518b11420fe13c398a318231d8b2e44fca58be8b92c5670a517227a4844f8d6142264a594621c27c47433a4621c378950fe8a84846395312a28ca11825d8ee32a564be84986b10a3485c48d26a2143497228443ca783789354c1bc9f92111b21ea889225646c22c308a52422553d093116b48d2097a1ea9961564234b91322428e9624e425c12c3387d06e604aa8b923a588cb94212e4ca2a296334484ab93f296588588fe24255c6693f29629252c84a568b93901996213c5a4592723351b4a4b3)))
(br 154
(br 96 (k 7 18 0x26620c9591f2722e44c8ab13e1624cc9796756c51cad95321e2b85cb022722e44e89f5542545894d10e2e44c89f1e44cc8f8c7117494a991b23c2acbb0770fe1bc2644795e2e4558408990d621c4a93d1724e83f88b10228e4f44392b254578ab23a23a2ac990f25885889d13e5d8c615e27c27da50af13e908cd11d15e4cc5d90725631c5585d93e1762acb8955275490d25741e4b909513e2ec5c8ab4e455) (k 8 14 0x9489d86714b4a4b313b2564a8ab1760b24c55d0dea1e17a59c5997927a6651d17617a2fc53caab4a2ec41cca9b50b30fe47da51a51a56914f176948c25752111b0b32e65a4458a312e9588f0812ba4850f33428c4f845d0f75446c8f8a5162d28bb09721e2aa51c408ab25246ce314621e2ac51976368598a51c61ac4f8bb14b4853913b13e4a45197117e27641c5f9292341c84690f11641cb113314a52c1c8109552c4418bf5749d2e421caa89f2e24bc5f8a30a31262c4cd0711291261c46d23e15627ccd4e499))
(br 152 (k 0 0 0x0) (br 168 (br 63 (k 8 20 0x71863a3e23e478b38971962acbd13a2522ec718c713e1562cc3888f11a25c5194917624822c238772ce43c638bb1028f87192921214c31c7194a4b89493328e2eca693e23c2eca31e420c8783c9791662049f23647c478408770ca5188f8b312e55a2a2360b318e31ae229254d29274b919a1062f45345e87d1024990f0ce2ac5d89f0ab2b22245c93a6084a8630de5cc5e82d94f17e2ad1b04747c8785e8ab0ab19d6712112125e2750f18313a53494a564b84a89711f4741ad0f06b1962249487a256338bb21cb1) (br 96 (k 0 0 0x0) (br 56 (k 8 16 0xbe23c3b84708315683831c4fa5254d2b21e0f25d42c93d11f12a43cb9a725740968f92923643d0938c6683989f28e46c878e311e08f2f6948e30e643c611532e643d3918b10621c4f8e34246692625216a6387927427cb382590f1068f88f0a5274890c713e2ec3284925217a47c43c508a538c0f4639763c84f8812d41e44a49f0bf22c9d2e44a4ad90f27a12c3193b10f23a18c9d8c22ac32c5088d12928c474068a3a52154612f44089508910f1761ac952d418c4a93a13a18c5593325e47c47879334b1) (k 8 16 0x31a1845e8490aa1c62ec4ac4ac9489d9471f52145441c4485e8c71549e9791071c62cc224718aa8489793d14623d1518438c5d8bd0bb14622d15124a109f21e1643393312e2ac294791331244188388f14a1245591227a484638cc93d142424552e22ac249765c88f98321e56c9790725214641c948b31162c8870ce2ec41c4386715529625c22d474a45d8c228e4ec5d95b08114625c5c91b12a9584a8810be32c5f88f54c2e4948492a659a2a5884b88b15631c2cc588559021e59911227c5c83582315e28c40851942074188b30470ce2fcb95c49d07195628c9c8a58970f22cc485472c4cd)))) (br 88 (k 6 10 0x951024a4508a793d27654cb31230ce0844a88145c5d95508715341c8e9171769084a4259662d226494a8e23ccd) (k 8 19 0x21e38c6397110252c15e4387913e4acb386b2f44a89c89317612b2ec458a342421c4489c8891545d8448e316710e38c59947242c6a120b231c8493d272225151841648b9671471732724a53345447c8a939252484b3a123683091521e20c448a3084a4228cbb12410e8a8830d629651c4086b42415631d2109213e4ad091465d90a2a64849c92b0b266851975166334b493a5088788310f256554a78aa8f22521acaa839106508ab12e7183c93b0d64a49e93315646c4791f14a4485d49f0724a4508ab2ec24628e504a594d2844f4ab91f2ac4b9c62242849494d28e52c559768484855516623c27c5f84b1124b899890a7a4bca10bf2ad150ab2e248494855a2a2ce4ac2e86b22455c83863a422acbb4e41e4a992b129352555092965d41c4d4879664b88bf274b909713a2bc508851461e46685c916254424438792962ac6689545c45c458490f21844b85f9412749c96625254c3c8e32f499))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).2 (Nat.shiftLeft 1 97)).1 (Nat.shiftLeft 1 94), ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).2 (Nat.shiftLeft 1 97)).2) :=
(br 90
(br 91 (k 6 11 0x539151020ce4bcc723622a27a8d84a91531d390871ae22635c7b25e27d2912b10225448d1b1566087112b0934a45191313e4c8bf) (k 8 18 0x4f93d2262721eca11564a44a48d8ab12a588810a997620c1e8af1532ac54c898cb0d6589121324a4584949462521ac8990727c17cab0b112221c4e45083d1ae6383990727220cab18322620c50a525d8318284c72525d8418589230c620d1b10e304839564484189f16628c25447ca39492362a626620d49146a88f257446c418ab4e460c9ca522a94e9389306b0ca1b46087d1222ec1dc688a314211c4549e96724c6b88714e304284488b10a754c8f90208729c6092f14a22eb4a3614e638f222a4ec3e91b15631c0b46886515625e48831ca989f284488f2498498c70922acbb4e40e2a091d09512e8a84b87322e58c9195335c588298d710631ca71172465788f9172ec27220ca091d1762c51f15328221c46c918430e221ca99272c4d708a9272c4a58bb1f4ab22446c578731122c48f89f264ef))
(br 132
(br 91 (k 8 15 0x9191324209619c6b85089252c1ac458da9e8b486d0ce1d49189f4943bca38b31ae27a44c9188d24a52c48c928c24489924c1ac5984d10f2363d89f12322c46c5584d3041465c9311822ac3051b4f453c3688b17e1722044c9469494e28e45c4f84b89f4ac1fcd714e166504b092527a29c5f8a32e424c5993106717e2589f2644bc519231ae10e54cb4923139246519174a4a145414c6b88a87312627d2912a1752528998e27a28c9d8ef2ac4843586f08a1de5294914e254578538ef2ac468278870d631c2294111a3091215615c4f895304bb) (br 119 (k 8 19 0x5048983f12f10644c8704b0e646cd70de1ec224a522e2645c85c9662bc1aeb994708d12e1bd630ad93b25ea088d12a4988b83d8ba21c7f2ac24c4394616644c54c9791b24a5345191316d4e49e9262a61249786d2264e40f4b886d49423e35c498da294ada7a44a5227a12e28d5b09f10ea98a98b958c2e2b595312558c58c4fa622ce31ca9a7abe9470ab2ba29e2acc5881262d68558b3172b595b18ea0851c55aa658c978b92924a5170a310e5bc058b194718c688a09472e42acb988d12e55c3d863172254c747c4f45449c89510e2fc5753d2ac1dc5788727a58c59aa625e8b8cda928d90715710e1dc318af31620cb18d72e620e518a398e95a2a0a990e1ad3b2c62cc5184b90728e20c6b90f1464986b91f28241cab10f1722ac9493e5386b86ba4a4c45191313d27e47c9d8a3226276248574a447ca388f8f629cc70a720e4c44a8a32acbb) (br 70 (k 8 16 0x11f24259c2ad8b1064bc2ec5589595314259da11062a88d9a128243c4188991b34220d8d534579250c71424e43f8b91121722ac9292127647ca722611331c55976ba8598daa5e28c4bd6713d2fa32e9791b54ca0a2a1422f224c538d7142d28448d71561545c8971222858d0d714e56c508da59c5049c93d24618e4e4559232ed751711392ceac9172d25e4a89610c710635c20c5fa5e2ad3d2828a8be93d1632a628c898bf23648d8d2ea59d4d57c28c484b38d71131464887924c2ac2429494212e59cd129c146958912721e415cd12ec4e44e54b21e48ca0827c438ab20e9e88123e5389e91723655c5388391b4e4a38a38d72c245c9095329e91a52368638ab1171561e440951242498638ab0f24484e495a7a2468f94e23e45c398ab2423443c89c872224bb5d56d) (k 7 14 0x4bc4f91309920c328cb0fa13e45c909532266a4be855a7a0e4890c70790ae2644a8a320ca989494f292505071ae2fd150a510e28c2b85288714648c4f8e625627c5298e2ac8797626266cc497729a52ca495b27a51c2ba45494aa62a64c52327c51d4129c284638630c716646c448a50b32c620d1f4bc51ca98792ea57c418a58a118e2949124c31c538639762a651d2921e2be59ca0a264f85391f2ad51))))
(br 96
(br 91 (k 8 17 0x5986b0ee0e444c3e86b2245dca491d1230a654c1d4931791bc590611f45992a07b4e425491947126a79310450ea1b4bc9592d24e55506d2b252c4993d2f22ea1b448ca588727a12c2d4e51328425e5d4aa92367ca0889b0a08a50430b4213415cb395b26246d8d11b2726d4a99414ac44c52cc6a56258978ce2725644a85b474991510fa5743688109a0ae4744fa721c62ac51c7188d9422ac41055c9f91b11c508e624c2843e87f2ac8712a4486b89509a1ac9929c24c4f82083313e8988704849183b09e3bc8927a254a722e49c9885903fa2652c4a9427182093d2624e49d84f14224c8b8ef2acbb) (br 119 (k 7 15 0x2243b94148c2b91b1061ec8b85888fa2e59821ce323e28e134aa8b3127262554599c6a4843a720fe0ba21ce3284ab1552624e4224958495044bc89a3e54c5598e1ae4ac8f92729643c2549e89eaa646ca591f48c1123a8919272ce8d81e4751ae47c730d621e46c8321c15c3f873072124589565388f858859a4e55d170c624e45c5986f1ccb781f4ad97304615c3fa4e41c9c8a71425597612324e538990b314e59caa8bb13d1769c95643c9f) (br 147 (k 8 23 0xea10451c3d2fa5d4b386d0ba2f26d4591064c49c87d15b2ce1f44188722c1fc9c84e48ba5e52d972625088b92b14251c9d89111d14222cab2cc22cc7196266154a593b0791422462387f0391121fc5249897548c39aa646c8701f88322c3987f0730fe524492661541c956272224a483f9530ea2249192a0ca2554727ca708712a0c638c4896604495d1d48729c244aa8650b209a1741e8da8b259c3e88b14e1cc3f91241cab0ab27cb10d708e2243784f88930644c43aa222e5244493b4cc9183f86f2762461fc2a8350761dc4a9310771eca702f8872243e84492a588b338c29c3e89c8a10ce1fc439490890e61fc4f94e41d2105f04621c3e9072c4ab2ec29c5ac1641c91d4e4ab0a70f62ad3b47c22c4f84f8c647c99) (k 8 14 0x918ab2364e4a78589172369591316f0a746c63a8e16222448cab10711263a7a22e44c5590f2ec2ec598cb1322b2524bb94e31e45cab38c4cc4494708728e63c4584b47c5d85d96208105a19c718d724cb314e22653c978b128e2248793e27a4bc24231d2f47cab544544998731761661fc4a8a738c4f8aa98e12a2445389f0e631d6910f1562562c87908e93b32d1b1931c654c99895a96de8a8830893176244244256944747f5a436a925741fc5e48f91b2bc46c3996618e4f83287514e2acae86d1f42ac2c9492453909f0af0c206a1f41296227c6326535))))
(br 138
(br 91
(k 8 13 0xaf25613c778b304f29c5585992e21e5185789312e27c278b30af0fa5183390f0be1c43b8a721c9912927643c8b8484bb09325c638ce27651c3a84f18e35c66444a7a8d9422622ccb38bf04d0be1c4c188912c878919531c631c18e54539097265551461c61cc638751ae0861b521146949423085d923095aa246c4915928e484199310970971462c631c3f8723a8d74bc1049f4a424231c5789f11c4ac4595b1de29c6b09f25254c22e9595b14e13c7f2844b8a30a321e4097252455)
(br 119
(br 60 (k 8 16 0x55cc393d0a11664750f2ce49c29c29ce32522b6284b91ae33a28429ca7a624750f57c29c8792525241c9323e1c646cb383baa61226b84f8b958c35d2b1554c406f58c959722ce58c1bcaf8a32565c9c646d3d11b12e2cc6b9571571aeb18ad96b12e58d6731e4aca98bd96325654cab8d757d394bc2bc4992f12f2c653c4a4a317e1c65783e8a123e43aee25647c9e94f292538949ae29293a4609124e27c4992321e4acb12ce2365642ccb917d1726648d84938d3d45c2642cca88bb1249784689513224c264912042444f8a12ce47c45c578430c660c298bf1ac1fc2488d0a629cb32e547) (br 42 (k 8 24 0xd112e29c5889e8249462ec5784b91b1261acb10e627c368b22622464ac98aea634aa8a38bb262204aa98d2c4a4ab21c61fc5d90f2461cc8d8979230e646c390ab0d61cc8d8bb1244b83a89715e2ec918a720e15639891a36688a495116327a47c8390f246bc8bb24539063246284358312721b45d4a894927255ca395b25649cb38631512ce0f4239621624e4ba9672a638caf09e0630b25895631c1d42b8298672c49c8af04b0ae1d44d2fc54cab8a794921e4ad2720e519220752fc3586706729c5e49c8338750de38cbf0ee1ac5092214e1dcaf18e27a4f91a28e29c5095921e4ac59d4920458c4f97309f2725591725cb91472de46c4e497b1a0922e4469571a24e44b8b10af28cacaaa2729185192b13e2e4988495f529) (k 8 18 0x23e4749394113e1ac4f48798130a9c8a38c712e2fc51c9c87a5c8b12d212a4e49e8b310235c4b8bf1622ce1cc3a8b106b2cc2784b97e5c8c719c4bcb489795f2469c85f97231224cb49492564c4b10b92cc2cc4996b10e25444969262508588b31264ca3624646c718992924e4b08164449621621ac7197e28cb92bc1743593d1022545f84394e1662249c8a124460c24d6322e29c971b511b24c4b8aaace2545398e246518c893d17e0ec918449c6578c21025ac6b43f93933225ca385d27c6b92906713e1cc4318e25217454cc69772c62a6af9234e51b0b909718e224578718571761cc6391b10625c4492224c688d61222ea7a1324a48d95925e1063384321c2ac918559072bc9392f28c6d)))
(br 147 (br 141 (k 6 12 0x60c4a4538ab1ae32cd4a4616638c246545475d456cc589918ec1a9259c2cca38919ae1ae6ac489471c6aa85995147d3b14f25298866494a9e4c52f) (br 168 (k 6 13 0x31c5c85c92b0b95751f0bf554948c596118e2e4cb95515624260ca9a52a48599612524ec21c55aa6a39671471122ba554c2a7654d4115d2ce56c31c51a7654d2f) (br 60 (k 7 14 0x54c718a711225e45cc38bf5e4a798118122e61d472620bf51c51cc3925266a99172f2625610a726220e22c4c8a72044f8398bb1462cc4f95f5842cc5195b316316244b3ac25c84c87f11645c599c6a48a992313b30635c8b17628d290a79314a429c989c62fa4ccb093128e27d755a4292344989762926b90f23a4bd99) (k 8 17 0x2845889f2462cc4c96904d2465854911228e2cc5f9312ce504978fe2ec372504ae95351c9192b2762aa344588951022a658468972a489d8cb14e6ec4f86b2245aca793b4a4524689292d6c18a09552623062fcc588d0d647d73149262718b359c53c9295d05524a5acbe95d5049593b0a9b1256cbc93b29e448bd95d2ee5cc3196152456cbe94f27694838c638bf0d65c8a10d71422c4891324a5831172764ac98aced58558d72524c59922c204718cb1662ac688538e31565188705d15621c27c5588722c5d8ce1c62c4a496909f1664c88907197e5ac518b127623a2464f8952921ac508b12242c499262458bb2442c4cb99917925e4ecd485889f106029245472563129daaa66454c54d472fe59c4f83587f23e20c47d47021106bc89f20e59d21332a0851cab13e2ce40999524b915575)))) (br 168 (k 8 18 0xaa85c9574e4ce96925253c2aaab8cb33a53c2ecaa98e35d3b0b11421dcaa88319628cab8d715531d2f1732a62c5470a31ae2fc6383c8a31ae2fc8e8b14ec2e448455272558b1a8e8f8b493917212a588c70872a65089d93d33231c498b12a655a3617e09f27a2eca138c448b10509c62c4449722050f0911721775549e97f2e251c20c71a1e4a52112528e46d5315328e31c6b84a8a109728c54c518831c6224508f6978a38459422448713909092f5545997235c1acb48b31065088927d2b234474bb9532522522fc558cb16656ca997d4bc54d3d03c9872de244449631bf4e4a79292921422cd530c751c9f0870ce1dc27c4b91d2be5656714f12a20c4b95331ca3a5e95859d5312e1c62249c9534bc40871a9e102a3a1e2ee58c46d7d2b650458d4747c7f) (k 8 21 0x48c65c538a12d612eaa96128218e5e450ab22ec5185ca7218e2442c8931764e4672d22244caea1c61665c88112a35c5a4919212b229e5652f2c21c629c5995912e9e89190f51d8713d172cc8f21722cc5189f1c6204a98ab22eb182fc448b114e5c8488b90da5584394f2827195e25e2564bd8924629e60c978bf2769491d12f2d66c4c88954e51b1310871ae9185d92f1262924f4b31ae8b907153246604978ad9535bcb484bc9ea4633b0e09958448c408871561746d21e2724842acd118e2045889112b17709a18d971392824bca38ab246aa8d12e4550bf15545c5394f12b1c627a9992f14748cb913122e4bca99023caea29241ca792f117554be853853aa62cc811221292664bd171465dc919470a78b127ca717941cb915622e24c558a325e71ac622e54c489872ce51c318930b110e5eca392309e54c5997e31c2aa20c4697e5584393125648ca746c7f)))))
(br 144
(br 91 (k 6 11 0x12e1764fc890670b32264b8bb27e28d290a493d22c5189491b1021d4519c62bc13c22c6b1021fc8912e5c819ca88891cc25d1b11b1262246d18e38c61) (br 154 (k 8 15 0x10f12231c6881948e8bf14e7183a91d20454c498b31620aa4748123e488d16943686389291f20e09471b4ab48498d716628c5d84907d16647cc099d0e30ea17e1eaaa2ec7901e85551c5d9a21b5292ba2da15e1257925e1e4664d091b0e2488e34e428c4b8a715537e30ed2ace15e38ca38bf10629c9c93b25e35897a3e37a22e294109396942508b12e13e5385193b15e4bca391f0418b327ca71e429c559292046d19722629e2fc8391f05f2a617e47c89abaaa90f06b2262cda93325886d244b9) (br 147 (br 148 (k 5 11 0x53c5985095125e4ec459ae3325d8b493b4e44e49196b2be53ca592f2a216627c54c7f35654491a8eaa93f) (k 8 17 0x2fa5541f55b0d652c9d89c9672a22fc3887d2ac45c3c96611259ca88329661564ec598390de1d44188b28cb90750ba1ec3688b1124e41b8a387b25653c792265084a93b1ae0fe48c48c59a8e4f86890e1a22844485583daeaa38e310e15656c598408a1112a99611c6458a31b43446129c1ac4a81ac4a8aaae93f03196648c718719460fe5f89787186b17e1bc391461462ad2317cb90fa1c62a21f42e9071ae5591228e2e4518b38a738c2f25c8e35445cc599671ae1f45185095f2d2a79075844ec6b8812d64bc16627c44922998e35b428c958b313e29c6b93320e8e859889aa228c3996912f166284538a338d551e438cad95514e2844fc38c25124612c4544544248265742cc538a309a2c41b46713929245cadb32146554598a7142a89c615528e4f81c4790921849c942638369565d85f8508bf51c5983d98e2e417c7193b18e5f4b4838c8b2240ea4ecaaa722246d2ad1f)) (br 168 (br 48 (k 6 11 0x2a644c8f88791f2565e4a9ad214e24c3ea922da5541289225e4eca482a8a314e25c46aaa1252914727654c28c5d82512431c31d4f05daaa5a4711e42348928438c449531165a4498710aa23491) (k 8 19 0x24c448a713e0bb31209abc9615d42a91a17627a4ec9992f0e635c949552264f8a31c414c1463888d4bc1c45388d27611a5985989743c4fd1327cb91471064f49994f0b31621143d8e32a64981e8c726638c38c670f64f8ba8a50721f427cb08b931246c9487a23e4ac519131725a4baaaa389420fa15c44c0e8b10fa598a513e31c5d91f1c625e47c9e95f28e0f44ad69284294508e31662ecb48922ac35c658bb10f29e4cc8995f28e4f8ab2240ce2242390f1c61dc9f1565c87191d21e24c8d91f06b1ae28c4d15f2fa5d4da8b391f1743a83d19531a4946d4b6afa12569224cc8284b593e44c9d8ab0bf15631c51a3e5c8e231a1ccba8ba83a12426851855204638104b0831034a384918eb4844c54c55a7a634269c615e2cc14cab2c4b923491)) (br 70 (k 8 17 0xab28e1d515e9c98712b51d2912917231c144558b924428c358671424e4488892ee31c578c218e2445c828c4f87f1ac4a8f22a84a49f8a115e2ccb90e62ac6d4f4162224359714f456458aaa8e8474ac8672a6408a71765a4aa8c72361a22849e8a71791224f4638f29c8578970f214e2cc559625c85d8af09f0e62ec638f244aea11f2523384f0662048d8ab1552521ac8f8b305f2ac8b0a72bc4ac398b313e4b8558890a71469484192b0ce2ad331766883383589322c518bb2841e45791b102584c48931761849104f2b20ccbc8970fe1ac6848792b332584c693d0c629620c99a3e0d625ccc9624888f92b0d64744748789f1a2ac88f94f25656c3b8a7554b08f21330f24f9554a412e2ac5088b10628ca715e24d391545549c83c8c71c6584a98a116b1c648c3591f2e4a0a7a2c24f4aa89993b27a1c4b9282194b106b12e2ec208af10e072172168411e4895d56d) (k 7 13 0x9991316254ca592f2922ec284919170d62cc3686b8a14a44ccc74f48e8a392b37229cb688118e22648cdc84d1029492f14b20e43c9792b0831ae32c55a4633b0e2722242cc4aca38f631c8e88110e3c89c9260b30ca1ac9188125e3c9622664aca38890e62acbb5d44ac978a793919f1025256d4a51b))))))
(br 91 (k 0 0 0x0) (br 156 (br 72 (br 92 (k 7 18 0x5b2be2fc598ab28e52c51c33a4643c2bd2b23631c28c558a112f1131462bd67156285511c4554a99132e619c8788b1661dc9189917e2ac7f1552be1bc264aa9790ea4ec3797e51c3188311648c174288570c61b45185f0e231a128a12f21d4ab18e2cc44a4e07f12e31c2fc6f4bc51c9388909d94113c519de2349a9561562fc5195748d1f) (k 8 20 0x41c898658bf15631c1e4a495b2962fc5791b10e28244ca58af21e46d6710f226ab86718e778a99632d653ca094b2261535dc44ca5b1a8e93318d46d511752ba18c879412462cc55a4e7188793d26250499871abe18e41c930af93138c9e8d748c49ca88d727a3bc839565d83a8a095d26a9791b21e48d1f019c938a315e368b393129a1c4ae95f134309c624646d1f2641cc8d94716648c24e3bcab2261563bcaf2464481f46f0ba21c528a11662bc8e8578ef2922845994f51c28cc19852922cd3b14d23a5b4d4955142362a495615631c598b994b47c8990f14748c294af9231162cc7f13b2ce54c898cb9532261c8611472464587515d24622ca981d156cca4ebc86381c4ab0ce1dc4586f2bc6591216621e2bcc58e23bc47c339332ac919474f4e311d25648c2ac778af2a22353d13f08f9072ac508aaa59132ec49)) (br 104 (k 5 7 0x4a85308714e4f4a31162be27a8f92309329d1b04f91f29cb9) (k 8 17 0x4c49e9512364cc9310721c4a49387f0530761254d15123651c9186d4f44509714a4cca588310e1510ee5dc3a8832ae1bce328c25cd70ef12e35c2f8490e65986388316693a5e11229c5d85d9992ea4f48f9331cc19909220c8728c458388ef2ece30970e649c7187125622c49a363d8a68a895525e614a69134ac7793f12b4f44a49196d2ea4f45444bcef2667189e91325e63b324f8639771de1bc999132e648c26a43caf93e49ca39230c70f6509062464584193b2468f88d0ef24609635849d554a44b91f10710647ca522447c9586b05e28457c5327620c48ca390706b1662ea4ac359510c450a7a2aa5cc87ab64d49393e5397225e474aa84a8515244bc518af04a9a83889a025634d08c22d64745093509f5541c44d1a518439aa60128656346146c1fc1de5649d88d0e2af9271b457c128918254ad6d02512655445a9a13e695354a499))) (br 92 (k 8 14 0x9e88914224e4ec508f61fc4586318e2cc1c415c33a564945cd332764f869cad95f276224a395349c9e9252ac4cc898e31464ac0c63585f2bc4485f8af0bf28e25c578ba1cc448de1c62fc778631169d8b310f0970fe1ccb312b05724e11c25d2f44c778d61de448e327c51c604b58a38bf1c6aa89d9472a659c5f0ef2252703faaa5cc468bf1de14c44a365596228e52c2b93314228c3bc319a12669d8c716616215ca093b26628e5fcc59331462fcb3a4e25c4ec939de05f0feb197128e9a9564fd1f) (br 68 (k 8 14 0x254ce88d93b1561d49e8722763bce68ab2a66945d0ab0ab17615627c4a85149c3087f35c1f42eaaaa486391f0ef10e35c1f8532ac55449c3c861254e35e427c1e4399ae1ac5acaf95329ece96d5a42aca98a594124e2ad67113284495a511314ac689593d226588398c731a0f4578ab2ec24e2bce311331c38c9d93307e0ac29956bc8939672664fca584f8c72e620c9987323606154c9dada958b3a4ab4b6a12e2ac578558791160ab38c399133bc3885787325e25c47c77956d287a12a2c45586731627a44caf1762a638cc591323e1764eca98974cc57af21de32c2ace31762bd4957449) (k 8 17 0x43c9d8b12662c6474a988727651c9290247c24c54c5d94212a4f98e31e43c9e94b12718e24ca5ace29632cb095b22628e9393b266a99c625631ca98518a109a1d43f8b121c2ce8d90f1c654c930c712759c9f5a427c27c6b0ef2cc1ac9992635c24e7194b18e5d85f85f24e21c4f82a91b06b2fc1d2c446c7d0552ba56c5596b2965b41cd3d11b4d4574d299530a2949e96b24a7193f12f4cc5d80791d26a52c0e90f09a2361acba8551e44d4aead64fc53c598ab1272ea52c8792b24a7788792b0f23f9c6296999022c88d8bf0af1962fc9f92a2ac3bc4587f2cc4ec28cb11162543187f14a2bc5544a9562cce31551665dc6b8c728e2acbb12549))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).2 (Nat.shiftLeft 1 97)).1, Nat.lor ((Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).1, Nat.lor (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 94)) :=
(br 91
(br 96
(br 93 (k 7 19 0x350b21dc9f04f2a22243e875484438b114922e44c9f9272a20e42c93523215c5249a9190ae7789f14723215c189350da164a089f1d444c7794713e3484383d0fa12a164ef13e5893a12324e4e85113609222648c44c9383d1d4be88ca6a0fa8baf20a24643591762c1eca12542bc538a98a105b1d4951622be89826d212ae8b9de718ab) (br 113 (br 142 (k 5 11 0x31ace1f49a88d92f24e4f43e9134849895513b12510a9384a88527a54490a56554b312725644cc7) (br 156 (k 7 16 0x1dcaa8590732da4843686730a594538692245c83992f0de2fc538ab04514e2842247d21c9913609924c5c92b0fe5984489b10e2aa2cc7509a194c700907f29a15c3e87b1641ac9587f08a15c3e8890ce4c83d95f2a624c918a595f17e48ce187b18c9e8ab94b17e898a99272461ed811d495) (k 8 15 0x1091322361fc538a11264248b96610a2e43d887312564849de10e24c2b9a115e908890890222e4908599262742b87b31c46c48c9293112321246d9718c9e84a8c722e42449d23236c084984e98e48c77aaa14e24c639171344841eca0a2e58c49cad9634bc53ccb95529613d484a49de918cea382e442889164338d086d2be3a88b93d28248ca58c744c3bc9188921c1ecb11552361bc848731720fa4483a8670961bc2d92f1628b8398b12cc9924235e66c6386d24611c598369272964bc4241f48b8b32643312f614909515540cca995f25e52ca8a265082bcef0ee07b16411ace2466743d9091f45eca7965132508b32542cc2cd210a11662c49529d2b))) (br 88 (k 7 14 0xb19352922cc43c59919306534439364ec43c3a88929c2d42d91926a498bc89093f25e4ed5918313ea4aa62c654c65cca8b232aac83913f0b25bc4a859a5e27c8793b4649d14f26221e65d4923a29643c7784597e26c22ca494f17e54c4d8935bc9d06b95b25653c458392d2598932468da8e1de1244d45913e37622c3d8ae9ad16443cba93a4a83f8ef1161cc8908713624c4a90f09b126398895653d) (k 8 19 0x43c4a92127e2ac938a587525627c284b187f13ab78438d7132a98ab48c8d85584a8211ae27c4caa62422ac66a365988d8919564985991317e26c1e8ef0ce27c4a8ca8b25f49a84286d12a16459c3593f1254913505913e3f89b07b226369722465f42596526a24618e3391b51c2cc224152ce4249f0ab966074bc8ba8b21b49aa1e34846c899554245f897ab22aa878a590f06b04a21d092fa25467045972a88ea24254c54c878b312a48435c95a36848398654e4558668bf1425c8398b327624c558448952b24e55105989526a24d1b67c268559394747508e9660ab65c3a8890da2693508b13e2ca21c8ea565344ac3a91d46c9aa7e3494e9e8af))))
(br 102 (br 76 (k 6 18 0x6b89594e09d0964ec318a32a62c43792f2d249c8993927c4983b89d07324695893a268ba5211625c398a32460772a626ca387324695a2e2fd15) (br 74 (k 0 0 0x0) (br 92 (k 8 19 0x1a49a84e4909161dc4d8ea1b422ca38470fe2ac4d91504244c4e83a93f15644c9c8a712c26c5393e43c8d0a30ce27e26c9f21e0ce28c468458fe1363aa2a4081d52b18128e8783a93a20485017a8e49c9c826a1e46c46c7314621e4ec4ed472a223649c1793f56d7324607f1165882586713e1fca710a1162143a93a0c648c22c9189f0f653877102c5a562fc0bc2389f8313164e93944c6b07718e4fc8d82749393e13e11d3d1212a24fc9791b51cb11532764bc8d92717e19927a54d5f4ad1527228e1cc2143993b03e57d2b08628c9394eb384f87721e26a52491a5221e2420648111a22c10222c22c8d2cd2b09724222c9e8c5a5213a5cc9193e899622fc59) (k 8 20 0xf41990f0de51c1642d86527c13e948398d213a2992e0ea1bc8a82c93e0b25a48b8750ca8783986b10f2264e88619c7f18322e46ca98b994608e25c94a8e4583f8530d622c930810fe46c205b73161161fd471ae08b13a1244085f4a4399175644990f11b30a4d5192342e64f88d11628c0c44587345c8c91b0592364650f01f09e4ecae8310e64844083d23622c2d88d115242102064a326a047066348b30ca4e91b07235a562a22d4518468621262a8672366b8408591464844d49f93e898fa115204328188c58d79ae51c8113e1ae28c898a38d70d762ca496619c494a4ba88b08d1ae43c4988b13e8c9361230d24644691b11b51c8b12126a1cc08c939191663a90f27ca7)))) (br 99 (br 92 (k 7 11 0x6643a85c48d1028984b87113612450a421424283a83692f10a2389c89711327212e44d551ad292241d4165512ea1a44f90907189f212468694f4424348634a4424a889f15322e18c4fa7a4a5132742044f88511226c51c8d8ef1392c2504929c60d22349c94906d29259a7a3585095f12e13622c4b8ef24e4291748515) (k 8 15 0x13d0696643a9690b328e2eccc92932a08e53c751020ea4aaa2085126254bb13e4a4b51792d22ec27ca38bb24e4bca08d210e94a2a12a24c9488715506908a2552f27a12aa897545539077a2a2ec214528bb0b24e434aea90814c2097521c4a9130b99554e49d91346c9892115930a204898a791324c90a5218b1ac4395f16f26c53c97a8e0d657c198875549d04987310251c9c90e4a4978954541dc9d83f85e1368b8931732725049f92b44cbb0810411145592104f8670d64091a25654c71894a2636819c871292e2204718bb44c4ec9792a4e84392912a38c24207c2510e2546112b274a522509)) (k 8 17 0x16a1cc4f813c438951fc9c8b551c5185187788101e1b434a4227c5a8438909462d4a74a44ac398a324221228d550b30fe48c4f88722e15e90a528a8af8309392129190f0871462545990f1fc930731de21e518ab13924e28c7792a5d9420931021fc43a522945a93225e1ac4a89f28e1cc9e821d3d28e16c3bc5387b1029187346c948ac9972626042845389b0b61cc1a4408891fc57a362a24bc9d8a31de0aaa4a528a84d8b30fe1668d87307f29e51c9195b0e64a49a8692041462bc48c5529294a2a9096212a1661a4a485521e4b84a9160b324e4bd0f2824c49a95511b0ea3bc1d55513b2b287aa24e8918d72365545547788b13a4c4a48d74a5152322325a89183bd4738c538778d721e84887887a922aa19ca491b21e778599232c44a91d4549c8b52643025451508527e2042c92f1c652ca8a8e42451c8491543c9c828d5f1622943f89b0ae1c659c2ac2b8a52be3a89b12ea389da1e4e5212e4bf))))
(br 102
(br 104 (k 8 18 0xb693524e22c4b91f0cb23e22cb18c641c5388396327e9991b10e23e918a58471365d4979b31210de156949350ae25d1723e46c2583e89713641c658c621c4a49a91b14e53cb992f23e4988fa463384fc9787f26a49c4b89b0ce51c8716613646c4d48d92e07f25c5706732c43a2e14e19c9088b27e4bc65a46958b194f2a651c58cb99750d68b9071172a65a4c0a6648422a918632261964a5331732a629cad8b09531875a49f9212cd470cc97211d2b49c44c5994d13329a4fc979271d44c8598930ba5f4b988703b0d63f9291164088993f2660ce958339292ae1e87f1cc4782a8b50e65593627e26c3988f1475749e83113d1564fd810b30fa90a6a4f8439170b90ea53ca49174ac32d2f2422f248c9091a25e18c988a49752ae8a9472364844bc5995b2a621d7b26c23cb398b2c219629d4726257490a4e0f24bca485990714ea3a6a47d0f) (br 69 (k 7 15 0x1070fe5049891927648c56d2716d1210ab2525986313e938598e347c8391b0a71c653c5096d27a4c4ce91f48d4711f27e5248989a93f2328b9072462464549f58c524bd93509a534899272d2464a089f963173172518b34ec1548b87109666c4b8b30c627cb9a8e13e18c5985b4a89135cc59866a988c8812925744f92148d2b) (br 89 (br 149 (k 7 12 0x8129213318cb915714e948e30e351c57cab84b2b638ca3a5e03e534878a709b4a55313524e2e4a98e31029d816ca590f2523f84d8ce0a64648d86b25c9d80e8b90810b2074238fe4ec11a3c8730672e49d92e2b8a101f21e16cac80f90f12e5c93523226a204e316926a4652927d17) (k 8 18 0x25ca488f87f2aca988c88d0fe22a47c630692324d49345c484338989990ce3049b27e2d60c65acb994145c9f8c48634ed2712712e8983f86303f95657c4712e2e69f86715f45445cab93f0ce898a758c9f1312524cc7189493d5b44c4a4a6a23462c55c718de4fc09a244ab0ce57cc193b5cc2be53494a924d5311871565cc4692f53d2713524e4a51f14f46d47026cc385b0de9493e232558b491915f4cc908939194fc5b4a489324207c1993f187142244b9a4e235531568b88c92927e45d1f1212a649c4d94708d12711a484ab26a4652f13d11a8ba366b8b195b2a64ec66cc18e311a55ca69472360fe9892727627a104a4a6a46454ca38a3a624545d53d2b24646345c484978979612f62e4a992126c38ca9a6a49c9d897a324f80f87f1422925ed2f29a47ca988d27a4ec38cc0a6a08f292205351c646c508d222e47d1924d0f)) (br 64 (k 8 17 0x2a25648391f23630e46d2910709e9a93f09319626c4a48f8cb1ae9a91551c4d50f0cb097136439234ac4cc9f89895d2924849f88754c4789a96529a21c478932a6b994121e2620a443c378d726a3c8a5a521f42349306321e44c8f32c5c89887d11e47c5248389b51c4a48f95916a6b95628e4ba2e20e23c959311ae1f432c35c508b911e53d231462b68992b0a302f07223c338b51f45c8a11552701f86b2e4988339423f88992b131256a68e313322a5345088f1c64d51713126a564958ea21c1fc8985b07f2843983f85d0f63588f2e463c9392f22624ccc9491c64d424c7f0498d61f42a8e612624e978ab5f52926c9f) (br 144 (k 6 14 0x4888f1264d4398e30b90fe26c4d4a39730525f4c58392ba3e83f8318e305d0ca1887f2e491142a88488949474d53f0590ce1cc3f86b136564c1) (k 8 17 0xb90e64a4898948a4a2a44c97aa237e614ab90f29248c9793b2528c8879071ae14241cb92524d8c594727654c508a48cb2621645c93a938a487322659cc59070a135c51c4bc98a2a29a54cb48a98e3132ba84c9751821e55f4cc949360fa32c95865ada0915255d3a22e44e8a497911e879294644a41796711e0fe32c3c89d2562e494a6615625265a4644d2745c45cc28659132462fa4e8a72c22e55d0b922623d5129a3326d52912f27621ca99471912ca94a4e13220e4f49391e08619c978750e64acb91192665452926d3f14123256ca492917925ca793d2ae29ca38af9192d25cc319472a6958609ae2e62e445cb9a0e44d3f14710e2f2584948ab1ae23d3312b28c89a4e256534a795325e1c6274479310d25253d0e32a653c8389b14e2e54743d35))))))
(br 104
(br 90 (k 8 16 0x632661cc43a561568e83188728e4cc4988f2ec23c5593e14687854ca692922660c7b23a0cc5d83392f21e23c8711d25e4984793e2ad7b18712a1549f89f9752a65a46900523a23cbc9553125a44cc56d1504389f2744794d5a5531e4254408630621545591217e23c5392b46c51ca68c395313e8a85523694a4e2d22ec5295d0bb2a62ac8e98d2ea25643c33b021565256922451c8a92311f22e4f49d92725646c89ab62762ec5309f22a978f213e5a4558bb1a4ef) (br 166 (k 0 0 0x0) (br 78 (k 8 18 0x25e27c1f87d0e62ca18c399332fa3589314614654ca794141c4788397e2924ac18c5588b55443ca99552562ec554b08f20fe4c8b9252b28a79911914ec978aa9a925e6648ba522ce2d2b2a62132594cc96950475095a924bc9d941252caa4e2522c624c51a5e48c19c979872d624c988d696932a94a8e0a61f4948810c20b42a97332a28c4992352447c918a316752498a7a7785d55505d86705a0f4795245592f169266525290630f62aa0c4238550e25052f2525c93615f3224c48993e4ec498a591526646c3f8ef13e5588f875226072aa9315e447c779a507263449c8a91f2c6a0b321de1de4cab226cc484ec938672461e8ab176154aa8990faa48318550b21ec478aa8650b24c8750590ea1460c47b4bc0f42999d25e918d889726a9d972ae88d) (br 138 (k 8 17 0x276724a39412c6276504a38ab4841fc1fc4388b62c5589b13305eb384d8d24c413e2ac8e8495bc26c579752aaa98d8a36448b395d0960d49890223a0c4328812363ea92392644519633126c49d828cc498b0fe9087d0ca20549262585290d090722c4d8479530c6579331275742ac2c86314e20e458bb124504169271944097212647c45c909494cc9188f92329221ccca7a4ec22e9d94f2664c4b083189713e24c9b1cc48c9793129e4eccc877a7a12648c9da922624f49793b4751b08f0b30be4b8871464ec4acdc898ade46c18d1d17481047abe61c779672463162cc4791f27648d7d11b1164bc9d8af2c625e60c9db72aa849cc5967266a493b194b91e46643f89d91720449c248ca0c621c348fa0971a49507528e24c9dad211e21c4989185f8a151cef15512e28c458af2924d8285470b228d274a461) (k 8 18 0x11709b14e4d4a4a7a4cc0fe45c4f8918975f4b08aa0f4a484ec919174f4ad9612b22ed6d0ef1362b22e88d55445cea86511a2ec87a6a0ca4bcc1877a76ba97218324ca98a724626a9d8778cb45d1b1532761c41e89f11d07a625350931fc998aaa3e478da8a395511626c469611472265558d46c1fc4693323e4786512b28e634aa88f9bd1a5690691de1e42a98d11b56c93895a6627aa3a921664d429c25c5988b1d54714b2924f4cc8a4ada5a52b08f11a6643e83d2ed291845595d)))))
(br 92
(k 7 12 0x1ec57c9a8f212246d670d647c5252321e23c4ec3390f0a720e3a91611638c4b8bb2262ea4ec8d90f25e2aa1d41649da4e29d232260ca43c8d829aa60fc3a91354491022c228630f2aaa468a84d84ec8d93f2ee4590f15e15d23274ef)
(br 95
(br 89 (k 7 13 0x2ae15c2944d949282a38951472ae294469154746b89919912a1943bc2089509a1944908f1a48f847a320ea4c845848a621d4a792f23e46c3f89893d23247d1d07523e1f5553041fc488a492925e46d8927647c524948ae9490fa15c8aa5e06e19c2ba3647d55274ab) (br 119 (k 8 16 0x20e49c9792912725e0f21d483922a384bd1516a8e84e97635611c2ac2989b23a2d52727e2ec9d88ea0e21c878c61493065ecb990e1ec5245447b0b621c3caa6474bb82ac4398259c5448c93a4853b01f89d11d0f08734e1bd1b15523a5744744724224255a5e7189e8792525243e86b16a0fa10e2ac909221291f54f62c564ae9156742d4a4a620f22448d98513257424251cb28a0a2a48a920fe52c8d89d4a55507b2a6262574909c6056564ae9494f44f51543c5645551523649c9f9990d24c44c8b52325251d48c5648c9292ba18257494a462ed13) (k 8 15 0x34a49c438730fe32a53c614af995332de96915d23a4c9193042361a54925e46411d0f2744bc719330f626653d3b10f20e4756108729657c8791d4d41bc6b96727e0fa2a819c7d0e66086308f14a1cc998fe2e651c3193326d490318f225e4b8c156425c45491a8e94830891276246554b49131232bc838f227e48c9dab20f223c398630fe26d4911b24e38c899230ce5252922c51c979951671ae2053b063176558ca99931657c5589392f32a3f8b223a5249189789b3049fab20551c626d490c25646925521)))
(br 101
(br 90 (k 6 10 0xd721e2e64bc87af611e4cc176a991b4c489a4e464304538988a746c8c84d843ace1c4579192745348e8fa9588c91711e40929) (br 138 (k 7 15 0x8713a1bc468632de4a4a391b2462462344784393628e49a2e22e5bca38a312648c4396111a24649c9da52908b997b21e2364eca98a3a629388d1812c661c8797326628e45cbb2469583e89396127a47889484951231272768b89189791724e48c554a449ca991730e48c9d27c4ac3988f13a46c4a92112f25225e4a48d54418c16c879731324f92949cb3) (br 144 (k 8 16 0x5388720e2760d6478a527c4d43989f11e5989a83f0c624e4cd07226408478e31a93043089993b25643c4789a88b95e41c8b0a391345c4f9663cad210e2044f88f2aa1f44583188b13e3f81e89f1169389d8e311b1364a89d9164888d0e313d2a24ec8b1e48915f10e2661cc718930fa4a89f09f22c2042eca3abe43c45a2e2b657c5d88f22e2769994712f15f1e4ad92322e2be574a9a8e22e99ac212322e488a313b17443c5d8a71364a88b2aa71a4e1264bc9987324627c0ba7647935a56c99902246478fea488786717623c2cc4788119b28e38caab4a2e8a509b1c64ecaf88f3055917d26a554478be9133261992313f4ec45c919c626a408c692710223c4696622649ca397d24620e959162da04a49cb31ae2c25448118529) (br 96 (k 8 16 0x51c8d90f2c621e6659530a37a2743f8475a41ae4380ec32a76175691241d439932464274878e3047aa646c8993149c164238994d438c9993121e8ca2e04393649c8c87f14e8d82c87d13619c3f93a38d2b08714e11c3e9310b246449cde92f13a0aa274492329a88785f09e21c1e49306f1c644c8f45c8109923a46438d2b24623643c21c9b10f2e69391945c8b12322624c4a8591121fc22624c4da665444f49992322e26d5323c1ec3388717d13235854c590ea4a93a4f84c89304f8632961fd2754c35c8b92746cb3) (k 8 18 0x23244ca98590a323a4cc8f0c65bc4ec3d8e311627c409194ac0fa23d5323611e1cc1e91b12b22c3789222623c958732363ca6a2a61d43388f0c614e204932cc51c2263187f1ac4796927627e4ac4ad4713f1ac47a922921fc810e31135a44bcb6b3220449c95995524ac8b226a9491907b13527c9491627621c5d89d89f10e332ca9bd1649f92b2b2464951473424cc9d8319470fea488115f16494835a320ae499664e8a483788b13e524cc9194ac27c2c953092599351351354cc8794704d8ca154958b309510e1cc478811162cc3187f09526c690470fe5bc59524256a887f166ac89f90f29624627cbea4e13e6349586921d190e30e22cc992755d)))))
(br 96 (br 79 (k 8 17 0x10f2ae53c1952317d2ce4ec91a665443bc4d8b50ef2b24744494954448d3308f12729e59c8988f10e41c2da6a16a1946b933126524ac8aa12a5648990714e2647f13116623ca6845a2e0d21745a92225459c4c4ae8630cc3785b2649b1cc1643a88908921c9d94d05b22e57c449234cc49cb29312ba21d472055309b24226a4645385911e4c53312714e3996309d90223c5643f8ea1de1344095912704a3a8a88938251d58b16449d190ef0de1cc992cc23c51caa9272627791948cab0590590d63f88112626463453cb388e4ec3792327a3bca891e102332604ae87532a21c592549d) (br 89 (k 8 20 0x7f12b1ae1fc950f228e19c9b0792644cc9587789b2c6c196b2762d62ec4a8670be59c6bc4895f26c9d88f21e3183986f08f554a38ae0fe504c09212d2574d28390824cc1763f88f15c4c8a594721e3183e89d12a2641a43f84c87e3189993d1c62babe2b62aa56caea8e5949793d26277aa60be38c4793d0aeb326bcaa89793d4ac6f0ef2aa49caf845a8e2ba368b88b88e90f14e8d9190951161f4539c60de1fc3e91e0fa1bc3f93a49846cb294b45c4f48f94e55c4c41f44587f1671165447192f19d49067136ac845932a38ae8630de26c3987d09b1deb482e91723654cbe8e3524485595541f4aa8a3a365648c91f474ab) (br 69 (k 6 13 0x49c1fc6923213246447c5d077a4e4648d91f23a2f8318fe4489a9170fa474b191e1566549593f23215651c10e918a3956719633bc47c958a385d14c4a8fe24ca706f11b0f623c8b84485d0fa46cb19567788ba325789b) (k 8 20 0x1bca892f12f28e8d88715f05b2a213a23c3f8c21c62e8a98631c608ecc89d1654908992329e5f48f02b87d23c3a89b17321c43c318b671a320fe18c4389385f10e26c319c624c892ec0e44383787d5242a87191b464908719365788e8751ae2462bc6b28e38c4d81d52121e38c958671ec4d49329c28e11c909772aa46c478d748c8b83595123e51c7b14726c9d89d12124e19c4487b0ea15c4a83e89084f2963d91f0de4784d93a13a35c69c3c85b11212c3791e58cb7a765d8a384f29c9783e9310fe0c626c4f04d2a64d45903e93229d5508f14e46c37ac61322249a86303d8af2244389d2b229d4708f34a6349195924229d551d42741643e93b22449c3a83a88954c2791e41cbb2acef07f28e5cc18c8712643c5cd1b23223c54c7782d53b07e3d89b1265389d07d11e4ecaf93523652c45c318e33bc29c988590ef1f4339590eaa388910726638d1d2ac81)))) (k 6 10 0x518912a62d44a4908a32a64ec28c4797324245421a4e558908932a211a3bc9a857a42558a495916a4792a11a1844893f0ce24cb3))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 118)).2 (Nat.shiftLeft 1 136)) :=
(br 97
(br 142
(br 96 (k 8 19 0x8f26e4c48b9352b22925451907d13723238c4392a0f61fc8b1370aa1fcbd23e4984993726223c2cea384726e5a52115f45c4d40a4b4a425891908f1265d89ba3e5682551715a5a84c4ac94913b2969a91945c0fe54c8d92622d472ae59820c9686d4d48c91f11f1fc9911b27a5b859ca191e2243589a9765846593e10e54443c4392f0551b29aade26a638a889992643c9d8ab18e47c3645591f08e31d352cc31899917092264a993d1b2224cb2568189e92b2b22045d8958bb23e1654110310227c5a9b220647d391411324f46c89f0952ec4fcac92b16247c6c8e231d430bb2b25048f85d8ab4e44f8994d507) (br 108 (k 8 16 0x16e204604524b72cca08b89372926043c94145c46846ca994716e59a1e15619c4f91f2562cd03141146204818bf41c25c4787f13745cab85b89917e23d1504791729213a0e0e24a48f9491374649a87d1960926a459c9b8e25e4879152929092b20441cb395f27624c4c8bf0fe07d276838bf54c4b84093517e55a062324d44587d16e0461d4a68812ae4b85b83c92925c3aa2a40c12cbf8a4a2a29a4d4752ac4545b88b2064c9665889b94716616626492a6a04f1124091f08f2a645c7196627c7f08b22e4d48d11b2dc59c468a32ae2aca98cb2568181383d10614c2ec164448650643c80d0832148d41ca512d272454978b722e43c54c8a96622e4dd1915640cb5) (br 76 (k 6 12 0xbf12a21ca18b7149092564525a54542d481a5a4d42ccb58ef11e24c51c498f24b45b8b54a44e49d94922e4d4b492d0ab23e5f5032528c86d) (br 140 (k 5 11 0x2064ec9793322e38c9591f26e2a25248b92d2065a929) (br 148 (k 6 10 0xa187a07a14c7905288f0aa1f47958422ca393f22e9694d16a1560c41e89716a32c5f83e8b31632361a8f216a2f49791b22e1ac328cb12515) (k 8 18 0x4bca3897aa25ecaf8ef0550fe2043388f25a25c518a389731a57cc1ab2a185ea920bf26aa3a6e1751c61d410af22f4a4a7a11617e2243888d1de20456a8e2c25e4a4a7a83854c9ea9241c95a062665547792b27a5449d8aaa8e12625c0688911eac823c1495a175490290f619c3585912a4ac3c83c88908b21e1e447a8641c5192b2b4b08b79510291e44a84a87d5849ea922aa2a22a18c478b30ef0d43f85e8ef2066f4bd881b3a06ce28e211a23c9a95a0e22e859835055146234d295abc82ec528350fa3f85516e3bc18c778b70b238c3bc5d8b6144294792b54918438c5995f0e32c27787788722e1d4af8ad0fe46c5acaf97515acc8b220657c5a91515a5e9350ad25a2d45e83f9472a62d496a064d5790bd15a2c2735151034b49a85f89520645c5b9152d55909692a1e4a68b552531))))))
(br 145
(br 132 (k 8 19 0x4089d172284ab87729a17a2e4508991029f88a9452521e44a97545c274aa9392b22ec8a9294acb08a091727e25e565472564a48aa6e2b24a4a094b38c5f8b096f2362e44a97915a2f52106b12917a9b94d19622a13c5e97e17e52ce308f2525544f8bd1392b25d4aa8952421252b2355f0968ac8fe23494a8e2da514609752962e2204ba8a329646aae2964bd3f26e1551b22945da8228e364528bb5bccb98d2f225638c448bb1372e452a529084f83095f25e4dca0a2a2944dcbb18717213cbb93747c5145c8ba9151164fc8323e4dc5f91a5ea8614350452c90a5225e8a8bb12a2964bc2956f14b2429484a92f45422e9491525e2553729a3b84089d29219c5d8ad05b0fe234388a50c129a29575254a58948c112a909c62fcb709529a524af898943364504a28c12ea52c2aca5ac62ec272a09652b28186094117295a3e15a2ae5ccb593b13e58caca82255152425e519) (br 135 (k 8 18 0x21c21cbba3e5544b4a7abe30e2e4b092522a51d430bf2dc2fca192b09313d05a5f49d1722d44f8aa17e5ba9217a28e2f55729a2dc4d48d9b209f1322dd3524a26a5e9829c83c92b27a1ec459172362543f89313e10e61c8b89d0fe4c93516e1c65245e49e97f2762ecb187f45c2043d87f13a4b4a2a8e28651d571471025244c96e5888f93d28651c27c7f16e6ca622764ac6c8bf19623c71871a2e22a1c63bcb785511a19a8aab216e2fcd91462e5710d90ef286ac88f176528458cb10627c508c11871827191b1150b11fc3c8c119c5d95f0c105f106c396d2ee4acaf90e45cbd0b916e6248d8659b216245ce34d521) (br 129 (k 8 13 0xee51cb695f2b22842e2778a147c9a8999552da2f417e5e96d2e45285e43e8cb51c3bc9d92f19d51c43a56589354844949693917a2644e89e8931622b4969332424e53530424219ca28a2a56588c89792b21629e9214d5310c12b20ee305312422aa2949f2721bd182b796526e958ab89f0b1137484cb17eaf9b228a5349a85894b0c2a083b85898721c60a5626a9c89891f31a5e4589b211e28c668d913e58c5c9ab14156455c4387925658a2a0f25043bd3913e2ae9a9594cd19) (k 8 18 0x13916a24a58c428ab17e1842044288d15645cc3a425c89d1391462345b91710e2b2204468498e32664dc5dac21ab2f66dcb795f2345ba729087792b33a4943499a5082086b2521874a42b4814844851712f1292de9b8890d2204ae94f1372525e4b99875ec9e8ca8492522041e98750c0ea908a32e4a108119a2bc2dc3b94245cd95041ac8f88f14f2924cd5925216a1844e51909d4a4b90ef1724a44649487d5c42dc5c9421852b137282584a49790fe1f48f8b945c9905791a29e8c8b71212524642748c9962328fa5616e3649087f23e23d1707928e2e28b96323e23e45c94a5640855917057917292aaa822566257112b14725650ca4932116b0a5217228c5b8870f24ad193bc5d89582b9b24f4a996122e15e4ac5da424a9621de2561d45d9621370ce51ca9a829c8588bb14621c2ac9b8892520832ac3c88914627c959723f84dc5f8feaf8af484bd))))
(br 140 (k 7 16 0x10e48413a2b52b47c304909c615a594214b92425d42b54d12a4685594d1722821244e8792b45f4a284b93b28a304a5ab29584394138c990932fa2962c490a822bc9a84e87f0f25049aa6624232c9995927d030cb2622349a85d8b516e9b97d1a12ae2dc9a97d11abc8b913729a0b106e5993126a514ab93725eb18958b924a484afb065ccbc9c687929) (br 154 (k 8 21 0x1a917259d2b16727a9b8305690c22c25c56509514a9e94714b25a196294bb8c65943f8e323c2ccb192f2960f65b47f0aab38659652e227c1fc5b932bca921665645d89525e4f44089784733a6248d89312e23cb99632ca5e44dc4e93b322515470c14f4b113b26e4ac4dc9513b0fe51cab9661625d8b727a6ca621370da2cc2e459b02a38832be4bca289e9732b22cc77a761b251c97a969084849e94736452c9295f2663f88d08d08d2c4cb1212662741fc65d4728a1d4d92620aa2349095528a65ab62b24c4b293d28e1dc569554dc132594ad2b23651f40c9485e89d1022642049689319623c4c9622e49e851c4b8a3af23c9590ad0f2514ac98215a2ac4688f07910623cbb2e5210408e6594a289595f17a6585d91e2424acb94a507) (br 91 (k 8 15 0x508ad089264468968775345d4aa9452924b55913f14a234952422aa484a689511213a52a7a2624dc14251c9893238c38ca497110252a5610a1d49893d29a484529666c89594b0752b4504a38d95344e84a921296529761664ac57c59457a964c4b09374bc3023bc3a9372c236a7a38c2ec7789314a38c4f1a115e264a388914b262408bb2e21b48711b17227c52a429489594712f2c28495517210e38c2253d17256c57c77a4213238c31937364484af89d15a3bc84976a08959372aa2be55492961262ac9490b512e2345999a4852912911628a4a89089bb6658c9582e89926e3a89484911a224909762b4ef15f13a11c4b8a388b0fa1fd2b0e619d2aa4a44c93b4ac7793d1d461c9095a599628a85146c95729a9888d2122625bc9099728e5949283f9972ca5345292514523626531212959662564ec9e8959824245c9213bd0f) (br 119 (k 8 18 0x6145e94d27611a2f48703b97a4ac968a5254234528bd12a2ac51c9d52c2752f1872aa1c4a693725a4eca484e87711e43c4190e2ca4549d8e325420c9591513e4a52f0831562b44ea964c89488113a0fe2748716717a4a44e8a110a1ad2f14a1e459c359452549e91213a17a1acb089d4f44549589f13a978408a51124ac9e92f20e2924bc9588528e8aa525c857cb09451562d22953741c4a42bd154cc9d94b12f08f1c65683988f2f2204499551c62964bd292850913726652cac8aaa5e11622499a0e5c90f48458c5e8812920f25d87515f1025652b1993561c623ca29612aeb497f2564f44f4b095d4ed0f14126610e1e45d8af0af4cd0721e908998aa9334844ac4c89309d0925d875455292c42742546695343c8393316317627c1341124f8ab1425d98110e8497a49423c319552622f49793d17641d4124212a5644793b27a4ac909072c4c1) (br 70 (k 8 18 0x25e5e45e9912ca4fc958a585d94b1b29592f1c64dd411410da24c6c97d13a17a5f4b90f222438a7a172564c68bd1422c4998e31592664f93d09b93341cbb0a117242471aaa27a2950f484554a29372ca26484a2a28e204a28cd155484184cc86d2824bc54cab9695642e5214245f49788524224cac890959585151212952915925e4ac1b227c278852aaa288719a2b251c438cd0bb0924acac8992c5154a4878a994b129096294409150f218e2853d4ac8d8951592525041b4ba8bd1475853d4dc4dd2f424584ba93f20615aa98a396127e2b51b0bb1260fa1d4970a523d370b127a4a4b30b110643caa8bd15a65a42af925) (k 7 18 0x1e45e8612424f4b90812e614c4e8ab32e564338ad12a24c3593709323cb114925a294949371724f4988950ad1725d4719371ac304a09292b22fabf8a51c64185d94b23d0912d236594a394b26229251d731311314f48aa5625a4f4388991824c4264bd38d0f10927a364364999552cd03))))))))
(br 139
(br 71
(k 0 0 0x0)
(br 91
(br 135 (br 138 (k 5 10 0x491494dcb094519a26e2b48e8992b219a4bd3136457ca28baab2474a988b4845e8958bd2fa264b9) (k 8 19 0x49c9795313252c9d98114a29a4d46086b296334c093114b65d731492764d42d6204a592d2c44683da6a2949d19511d25a5acada92424929212768d89795b2124b492aa66b8ab85ca9616f35c6085ca329d89da5a29a55ca591b56c2c45092126a4745643d94926a1dc9d4c4ef09892f2963053511a0fe1de608d72c4528528b131648c5095b2e4a68968a526a4bcad94d2128d892aa6958a693b14a5acb187705ccb6816b586324c61cb2aa69b82e53526e4944686d23a0a51162a49b8ef2f235cb1112a48398cd2925d45c89a97d0c12be8e9b2908329352ae14226c59957584684c5a3651446c7512f475312129e89b94923a27618c9b87b2e648c498cd4c41ec919352e64dc4c93a4244f4509310b922c4988e84d52560c1624584b0a625d572da599b2a38bd0a517a284588548ca27456c4389b1621946089d24c274449592921ae6c94748cbb)) (br 138 (k 8 16 0x12312e5ac428c70448aa214b4aea2bc4acac8ef2a60124c8c58312aa09255589149265291231de4dc2b48b4844dc4aca29020d21245a89f09b0fac4a920931c43f8631761545a84e91d124474a4a52988ba8af16148c9da426b96211b11a5693d12b2364f44693715e5883986b15618cb509895326e484569620d715a9b8ab2a6a084684913249424c774a42044f83293106a498ad1565999a1de2b46b91d2522d44382e84913e589766c84f86b25e2b44f4a0937292588d0937282584589491792aa2cc5899a948a086b276334589231230d6292599162bd212e44bc409231760fe35c9b8c70770d648c779762824f4890ad2e4bd1372824c4778a39262cc6c9321712ae9594126e362ac9554a509) (br 132 (br 94 (k 6 12 0x3585d1326b89f1de2cc89827d1311624c9b99d2424f48906b14a22448c3589f2c6104498894a4124949211de224609562a41ac9894731cbb) (k 8 16 0x214358b313e4846754713f226468ad29a12e27c9e9611021c64844853d226508959669487188b0fe0fe2e8b32944a44f49094a24c24cad02b126234508af1dc4847787d1124f9762645c43024e84d0c6408979232361cc40a9a2a426e674b0a422049788708d1761f43f8892a457ca58a911248c2049590e4ea521564dca58871231121b43e8a587f4ac308a1262b294713126e4ac2cc39a5e94895264d7030871142528aa8ab93f2aa5951326ea093124228251c4a89f2424ac5485489d29444a7a2ea2b44e94d05d11221c2849085b2d658c9b22652976172584584b195528e1d44dc9325e22444c3a8892744f4979371021d4b91523684d8871122a43595925e4855f4a4c70ef26e2ac958b91491de51c4487d26e4ac9916644c44c18ca389b0fa4c44a94d0ea28a1d513264e327a2ecc1)) (k 8 18 0x4d42244989b142494e31662fe4ac5e8bb1425553d23a1de2f43794b152152638638638a9284474b14f4408b90bd1370ea6091d16271a42594274438930e61d456c534a089b2ece323a1725046091d31c598cd46449c459211692425c94b1262fe48caf9552d228248caa93d2325a420444952cc8aa94d10a0b22049926a969272424f855c9715748c504a695b2aea5a5624e2aa4b49b927296464334a91b4c723a372684a692517225c409412425ea5227a6746089d2ea2944c86b18b13a54c528e349459c9b8e34d42ccab8969454949a850982ac8594a59622a49b9354646249295325e55c5795b0853344c82a8af2aea5a522ca232be95326e48462c588718358e3484592e45095a474224104528af2846089315a0fa25a4a4a59422b4499de0d21125291d26a2c4a92ecd9))))
(br 132
(br 138 (k 6 11 0xe648c498ab107252524a294125e4184ac9192927cd70979814dc958992345148f9492822a6b39370ad2565046ba5e25e4dc9505986a1242e8d1172224a09594f4ef) (k 8 19 0x24ca092b2261ac838832964dc24c4f8a54f44ad4715626eb19231612ea564a089e9474dcb292b2462a6564a09131452ea2b41ca562ea56521246b691a242244499130cb20e5949595929a4dc8993b31c328ab2a40e64a87909f1451cd2b0650ba6b4bb8ab15b262a99632829b9de2b24f49f969246484a583f85d1322a4778b351c44cac94b0f226441c9b8992a56311306a1e41e4ef15612431c1cc6b2424684687d0af184249a20d61f420c498a10ee1f42126203a284a2931534a92ec24c9185787f0722349927a2a4894a44a4498bb31202462c5c8aa2444ac6d0895d42442bc3f9320d4ce9756444fc4894b48435cc99830ab131282514932bc898899631262acb30652624a45996322652c559767786b8418ad0ee49855891a9a304569761674f49084095a4a4892a51f))
(br 148 (k 8 19 0x2c646c9f88b18d5646353d0ac8cb0fa22cb11060924945d9b11069ea8a13e2842e96115b28e46c509b12b21749a99d2c227c46c1753f60c9316111a1fc35c4f8a11121749354c4dc4488d2aa2b6564aaa6a28533484514a98b12d417c4589919629a5ac4b925116124c39422041ec248b11022bcb52823444cca09450578ea32c5fc4583d27c2c43a92eaa824ca911262468a3a15e584688a92ed2144c4ac2e4791073624bc909891a2cc85086b10638c838c746c4bd631321661241c47507115e2ccb911b0422eca1132468a389996b13e51c5596624c918918af236c18524cc8f22bc5c9250daac8a987926e504aba5e778b58d11722acd896129260c8d9310d72665052f49d15) (br 152 (k 8 16 0x2a42cd4701b0771ec378588b29472464bd3524caf8b509116a2845683f8912462852127c244509271323bc5889f242599c61623bc5993d16a484548a113e1c624c2b87351438d372ec674ba9612b24ac6b89926e16663ca38ab2a624c1e55907d06aa483c8b513e4c9de29251c408ab2665a4a0a4e2361cca483513227a24cbc8352ea494a48993bc2aca0855236939a226e524a983c85d0e2155274851527e2b247457832ce313e6084f8cb2c461c8791f0721ae2bc2b89f1966084f962c48ad9550c1604cc860ad25644c84caba5153526645503) (br 144 (br 138 (k 6 12 0x5f4ac883b0e0da5642a8795d41e42c4b315e0f29b91a27a514a38891c6554a08b58d72b6588cb1a21c62ac2cd412e527) (br 147 (k 5 8 0x26a2b41525153d2824ccbb1791522e4e314719638c6b83f935135246718919532764d4792ed0f) (br 175 (k 6 12 0x112152b5935292574a28b928262432c598ab17215613e32c9341c87a8e296304c18a28c4ab65651321e5d8398812b22249b96716619635c9b8af2c4204cc97f2f20a62ccb944d33) (k 8 16 0x1621763443697d1e41b4a29722aa4dc5b49293744c878899470ae1345589b89ba1e71976206494269792f64fc9d92f47c2bc2184925e0e5330ab1c61ae12455ad20be1566baa623443c9b8bb11235c4088d32cb113d2aa564c48bf9252aa4bc9b8f228e4585698213d27d0f09320e5d49196d0862bc9f9763125ecb98bd8d715e818bb47c2b4ea9034cd7d0c11621ac3896b14a12640cac989106a384f8d74cd1d2a41845982513d154de82ed690e2564692ba5142bc568b113e1561f4598792b22b44f8d26086b8ad12315a494578c11565d844c5d88e8f89f9c623638cc4b4223a55431cbb15538c8fa7a12635c5d89f0d71c44682a9552ba1c4a28c11f4b12a42ccaa91f2b25e4a29a21661ec4f9670a61ac419331c60ad1c627d6120646d5508b1662c50f2e535)))) (k 7 22 0x28e24c9984f8558d2124a28ac88fa06b49494d44c841d253bc4952712326e19c5c869132124b185525e2c42964cc8923a564b51692f25645c8555146089789b8fe41c1ac598550b116a564ef4755f2da2269388d26a09912a32cb3a4e2bc264ba8913bc624af92750427a7789ea4e3051d2da1760ee20cef49443c4893d1629aa92688a9)))))))
(br 138 (br 91 (k 0 0 0x0) (br 104 (k 8 20 0xa312e2647783a88b1122644913b1cc8d8658af1561cc598898ef0b320e5591b0778a31665591b10d8310712e544898a313e2c42f8771664dd6f0af1465445987324e2c49da3e1062cc9b90f23e5d8a488191f21c164a31272be1e4b19512369d8449552be4f48391321e4f896b58b78a989084f17e5d49991f505390d21de20c59907276a482c4c69851c441c9992f1deb0939132948978ef14e25caf87b0fe23e4a4778992be15c3d8c64cd371612a22ce4ad5f26e8da8e0bf25228cab25e25e5441fc41cb390ea49790f2b09750892641164dca316a2244a8991c4810570e60e65e44dc5585716751d391670ea58c33873102265410af2364e489a5215664cb0a927782cc40929196978af92f44c9d91f5449311327a504b094723e5544e43591b2aaa48ab85f91f1de558a490246d4311b27a5e44c87149d23) (k 7 12 0x9f2762b454d470ad1a45443c96116aac88d8930e60f215a18439664ac93228e4dc5590f1dea4898849a6e51c5584a95f12e1e4a8849112ac89e9510922d6ca84495aa4a421961cc5586593728c4488113126e224659260c24849d8409594adb108d0e20e22ac188aa2d429c3e84b0ef24c3889f1e41c43e8d208729c49584104248590fa0d4498b526529))) (br 148 (k 7 12 0x2865a94126612646c689512823bd390a593d2dc9ba4215327e46c5aad25845a4b88a322630844953042156248df9692369c95f484408ce94d2c255c519271272d44fca093d14734e5ec5589f585212c4112558a312633a49ca496d1844f8b534507) (br 131 (k 7 16 0x16115225c8d88915e17b50cc595f0690629a95626e4d4a989715e2ac9313e1432f2154a488d26a9093f5045a85a9a22364dc4dd5515613e4e4778fa538bd96913e52ca4957093106255390934dcbb08314e4dc639392361561562545789f30457c1a94e54c286182154b49495ac9a9564dc498388a927cb14853d0d128e4ed1f) (br 137 (k 6 12 0x4dc638b52462e64f4b71321c65d91f2661c65849e8c726e47c99a821822f258858aa23125e49c8b738c99a4227a48c499372662048d89091b26e2244c96247cd1) (br 135 (k 8 16 0x4848d9311532c63453715308316e2cc499823443989c9671a29ba7a1a91262ccb4a8e1266c4919754f435c9794327a265311a214e46c4f8bc96b292a893d1a2a984986f14e54c5f8ef2861a29ea6e588a18872462c434429ca1a8e9b9762ea4e51f0b516726211626251c7b48c4994e11251c2a8951310a7262525232b4bb03f95f24cb30912ea5a4388ef0bf0fa5a8b38a728e234aa93726a26ab49270a726218c4f8491661943eaf226a2d2938711a44bc9b8ac88b196305430fa448b48250aa2b49e98d525212c4e3) (k 8 17 0x928d719627c744cc96d2c29a8a718e23e4bcaf8ab2a447c4f8ab296a18398ab2b2204565350d22645383593318e26659c9f92647c978ab2a4a1a6212628e48c63a3e27c538990891962cc6389f14e35a822862649a8551221fc7784c8bca865a8608b50bf18255865132548a98b50e31566f42c9355a44c817ea18932d531504b10872a648c31caa93d2a6498ab12b10254c9993d1562e69a871304a1840953166af89125e2864bc48c998af999266a1889256408338b318222453956588554a88872ac3d89519631c9a89325e2cc538988492864f4bc93525e589c6908a894319624c2d4608930d2484304a7162558cc91f2621e4a88c1204d1))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 106 (br 136 closedC1_1 closedC1_2) (br 118 (br 140 closedC1_3 closedC1_4) (br 136 (br 97 closedC1_5 (br 94 closedC1_6 closedC1_7)) closedC1_8)))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have h122 : c 122 = true := hFq (122, true) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have h126' : c 126 = false := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h122)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h115)
  exact closedC1 c hn f1 f2

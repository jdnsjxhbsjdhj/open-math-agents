import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 140), rootC1.2) :=
(br 144
(k 8 18 0xa922a01a5892512519622a57cb9afe4f8a68c31b229a53c6199347c9b8aea662a26345494d2ba4f5432ec26e28d1524a4fc47c589432666888d8cb1265d45d84794f2ea1741688126e4f4c513d354a913d1724949f3242a4a68b913e4944488a9332c5391b528a56430d4f2f664c518ac94f16b1468793950c13e354bea8644c8d84f8bb6a46086a97b2ee69c8f91b43d3d0c323e2e624c45a6e61c578318752be17e4f53728a21d134542449c8bf15e1dc4f4a093f236548b097733650cbe8cd27c0f624cd593d11a1dc408a713e4791b16f2c26a8a227e22a2fc618cd1224957128231e176334bc97d366605432829c95627a32466c9c97753c754cd350af1822ce4d53d2b22c49f9611aa1aa4e4a0a92135574d19672be354b09932e626e355495aca294d09f2c2564a695f44d17)
(br 134
(k 8 16 0x2c2564474a098a3546685c9791da122364b08cd315391b331e2ec629591aa968768478831723355712a8b8769291812442e46aa223443354f47c544a08c3141122254b29452a2ac8564688c345d750c33353712d43c454628cd0c328a4553525a4a44b41d44b55919a9483b973252a095f1414e4334a799b28a565354fc2be9f94529a5045a52926a3351716319b14d2a228d7526a5d9392829b8ac94525a87ab6196314b98c31670e6574a085c87730c5f9762222e46a893186b188795732630ca29154d44d46184f96326a889514b45349a91d17e3443b42ed5b5648a8558c3335375ac58ca28a28c54e4595371911a23b49b89f21ea692d04f92221e5148115b19a548b289113a68a6a10e28c84937306565411612b25441bc51a5a354669354a5430bf0cd1a2b890f18621e254b88bf1a2a68991aa58c22c9b93f5051b)
(br 104
(br 138 (k 7 14 0x4dca491b1021024889f0ad0aa184d509113a146a48bf13755cc90568b14cc53d7d19246c89a722261c54521e08e22662d1b19330653d1f0b14cc28c58a6ea08929512820991469c89d17e558539352668d8a48ad2f62e658d6713317e408995149b84e90f14e2bc4596316315a648533553b13321e14943d9d19221ec584188b13e5797917e2ad29) (br 108 (k 7 14 0x27ca09852525943292512a07512a25c6091a1462bc6093e23647d8f1bc45c1cc3a8654756b0c112a21c518af17e17227d394444a4898c114e10a1d4888b92fc4a9020bf12aa68a31392522b5452c427c538519130ca4444a9292c493) (br 143 (k 8 17 0x7328a27421c3c92921eac89494515a2a44588d3344e4a694525a4cc2993f15a22c499621aa2443d972172304669351712444b4609832865f4888b90488532222c53528a66a7217b0c6a196727625449a3a558c91390be1d4c98538b115a12631ac61712c64e4a70f61fc4ba666584eca29414e48e8c908d93b14e3049f8c913a9a92d28a998a193358cbf10927e2125144893912cbf89490f093156b9aee2ca524a09392ea255831652922549c94523ab18424a8959252bd983282a189a95121e5948e8a88812724d48791d514475294eca3) (k 8 17 0x4b4b2945292504b38669351aa0f22b49a8c92e4324a915e3162a4cb1412c62049a97e2ac4eca897d19a5142743a9452bc5f85f89d2a2514730cd09f2a2b894115228a1d4a09654e4889560fe659621aa324b889c8792c460c8b94527c194a88850ea12a2c4608d66589c85311e254ab24c214a09452b23545149c98f13e2746a8d61561aa2c4d39452ee9d89a983156c794123c4e4a296b282564c696313260d4329d330bf0ea354334899590c6a18468810af2f2b28751aa0fa548cd10a30428c31959276a182386b0cd45c24c5154f2a28993b5fc2157127c1962fc9f91b17c9d85f892544548ac93312646d5d3245ecad9ab0ea29cc191b0cd2a2514b1a768789d8a319a2345486091326e2a49347529))))
(br 139 (br 153 (k 8 20 0x4b4668ad1522c5352b22ba614b793726a4b49512d3146a83588899f1865885144c8610ea234aeaca244be9410963547695a1622541f4328751aa154c11222a444427aba16266992c68c58752766346485d8ab34e5144ec750be5885599a44d9b16d0ea4dc629592ba4fcb095713725217d4927616f26e1d4b110a2b4578b918a6c8348d91923146596d0c512a4fd5d2a44a46299ab8830d3b16f2ba6548fa924dca285c44a8c51daac8f20fe24c578530be4ec4ec2f8930bb514c32c425424c888d51723b4cb99f0f65dc5893e25c628c92ae898cd58c6645493715718a3249b8cb44c524cd0ed1922c4628a92e25253d06596544c9e8cd51539) (k 8 19 0x2ce564a69490c129a525292822ca9c8ab9451621f4668d488b19a969394fc514a08950ed564948cd4dc2b44e8ac9762e51f15d27a4d4928ab1933065249ea5a59c4dcac9412ce4f5090c681d24a1dcb3976564314b395958c9ea8a3265f4928c50bb59c4c87912e2e419c4787527e25c489622fa4d4b082c457976265450c54dc9508d23e2049a89911f2448b13713225c7730c366504d1983302425572c60f2495590ab2fa2a4ac8be96f59c951834f48356c25a9a9450c512d2c41dc2f85d2ca2545d88f5653727a27e4b49b8ab2e6514730658ab33a5e53f26a1b2a288fa7a41ad6122174a697d1324742453516126e6486c95923e156ad9022b623e5659322c2b45d8ee27e6cc8f9592b6b988f8578c627cc1ac69d85c8c529a584314658b91621266bcdf97b27d4513d4242a49e86b1922e46589f4e4244608c91722722b45149c92626ccb4dd13)) (br 154 (br 79 (k 7 19 0x2521761ac4a96527a454648910c91722b49f99a5e44559d196b883c8bb1451acd7841b3acd83594519637620c3595d35e5e4ad94518266a7232a5c464866d334fc3b50f04e97533a66c9f9672e213a2ec3597727e0af1ac558cb176e781e99a76b98948b90fa6ac1ac4894f0fa59c5c88f56ca315b33e5149c97b0b10c61d4a29294cd130b48d54ecae86a89d3329f95b25a4e4a28968cd0ea19a6e5394cc274968649aa1d4ed0cd4a543) (br 74 (k 8 19 0x11525a354c089693327e1d4b79822442a44686117e2446198a2e64fc9d88f8ab30c31ace28c888da8ed18a27626c658c31dc47c6291519a468968bb4444b48a88f28c2449b9111aad499250c3321a45d8cb26e59cad18a176b087111b3022ec488a33245a41548d8d5324b0a5a4442b48899a1e4244628cb19a574a95c429ca284896244c514bd94f2de1065646193b0fe23c4b8bd94e28d432ce8f89691f15a2c4b4864952768ab8548a34ec8d95d4f432c4996718a5bcb09131928aa1e11f354b296127e3b4968184ad2ae57c578a95151d) (k 7 13 0xae98129e2768d91d28a0c62ec8f88f8cd1da5593b4e4244ac96b14e4ed0f0558913342ac13cbda3ea1ae623e0b4558ac90e1163243c88764c9e9262e243c5c8ed10f19a5152927a1222b4b09392ae196b999356c5142ed3f21e1e54328c2ba24c6094343c8e9452728985f8ab0c653c588931610aa1c45d8ad1aab886699217611eb88b909310608f2fcd38cd18cab4e533))) (br 159 (k 8 15 0x4ec438ab1161725149d8c65ac564a696b23a4185593b176505331291620b14cc498a32e6a28438832e64f4569aa08115a2c4d511d1262ed4559c590948d52e44946a9291726485894529a4a4cd1f44949e94d09529ab089994d514515291ac1766086b15a3346c8c925a56c9985895118f1625454519a9493950c6c49b943236174a897b13e4e4b085c57d1165342864f8a1976a28a287929a3349e8b13146aa5218a2ae4a4a494d2b259cd50c12e23b4b393957c60c30b1e1aa31430615529304314314d512ab88cd0ca2456308113e14e2fc65855a7a364a290618a2046589f24d6b4742ec949391a91163b4c188510659c8f8a286f4ccbf14d266514b11672e6614c197528d410871762bc4f98314d2c225458c589290de5654528c2ad334eca9) (k 6 14 0xa086f10624c948949413b4ac90929a1828e823c569631464dd3d2862fa2ac4c9091aa584518ed26ea686a8cb21e8e92a57450c9b9331aa1aa1623042c4658aa3555927a9488f9671b25449e96147545)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 140)) :=
(br 136
(br 154
(br 137 (k 7 12 0x4cc1c89112a52c184368cd6a4544a98870b792d53ca89534a48ba7214b2a254c9cace2e52b09495356cb78915544f4bc91725a4e4354b88b51964e5330a888b22e344b109b2d440a52498518bf12a1a22552d2a229a6bc5352912acd9530c79a71729995333a4f494a5622e5a4969295549d) (br 142 (k 5 13 0x2ac3a8bb32a4349f91f0bb23ec98c30d525a9593914617e334608d11924f54b) (br 192 (k 8 19 0x1152e224c4790f2f22e257d471764348f8b88439175e44e8951e423c8b8458a99791222fd152aa47c499565c45d88fa1a9c85183c89f11e334518752c44e9721762443a8cd22e4ac578b90bb0d24f8528950ea6899235e3248b91f2f64ac86a5217645c4352b11523e3994b09e8755c42744a88f2dea68608b111f2fa584b797623d1704313e5444e8832ac94a6614b21a57c8f9472ec304408bb11620cab24c4ccaa90f07913a4cca389713e6588b1262ad5308b24a4b48a92923e518fe29e29e27cbb14d2da5a4a8b5259c304ae9692a24b57128229a304b49412a29c89294f51c5bccd9471472749284f8952ec2544f8bb1aa2acc98cb24c5195521aa582e4ae9614cccd9a332661cafa5609553c9e89c96716729687b4628e6590d2aa28e95aa63189484e8a722abc94b07359caa90d08795554c8692623c43451d5328c9b) (br 167 (k 8 16 0x182354618558752ecb931228e4cc5da521962444a43a8af14e6096b22c6481d97329232c1d48314e16a5748a89499622a274cd19252c2ac32c64a4216218d4b12928d9d1f43049094b115126b88c915327a4a451a1e4788a8c92e22d654d470af16a3549359c4f49c9295549f0af28e324b88be9572de4fd6b2f628e32c9f93319aa98ce98728c5c466ab652cd115f22a1464789991554c274589aa2be0a218c51a3e52d49254146274619713345d8952ce52d0d) (br 159 (k 0 0 0x0) (br 187 (k 7 14 0x9c92d1730ea4348aad618c948bc9552b6a98a69531512aa2ec9296f2ca4f50f52c52c6197345c182468630752c433496a964f42e64f93948452cd49612424f44849e8cd5c49ca2e2de574b09472926885892d13a4a45f54912117e2962c45f8c61295748d5e4478949492fa9cb3a13e5ccb2894b3632c9c99d6bc5d4968af18632c3a9511512965857116151c9c95359d3319b2e22e62e4b8a7229a484534d49925c468852a72999472525ed1f) (k 8 19 0x9491521e47c242be8c12e22424b5292c22523349093909f2d656c559ab2fa6bc7f16f182318b396b2ea5bc9c8c115728e2ac9c9291c45bca68c6ed87611f66447ccc992524344534b122a9c8ab92d4a45516b27a524a092b2725bca39571bd331af21a664a58c111f1723355d0959624353911f5949089c99d23e8aae617656c3b9392ae0a54ac4991622a22abe8d7ac22ac951412ce908b095728eb590d30c4d89c92d25227c6894b21e518a392911e5e451d0f2aa1565353329648553)))))))
(br 168 (br 134 (k 8 18 0x1aa29c6c94b2a618b28ec18a7346142364931872e65a55329e9295b04c94d5cc69d4b2b60b92ac4c95528e38a3e2aa5a4af91d0a51b20666043197e284668b915e14a2e4488265471c4c317d2be14a2e48d5cd3f2c615e5fc2744d8cb69c8f95f19a28e59c65aa65cd4b4ac28c4d85f89d16aa58c29551aa0be5c861485410a319a51ca7959242554b1a521863645f8cd0a519a17e45a3e0f25d51d25219625c5d8a32522564d85c8cd27c5f96a9c8c188b2ce2c630d6b2b22ce57cc1a96132364354658cd58c5a89c8bb14a274c34ad2d) (br 149 (k 8 13 0x26c455671150bb62c8994247c304578b50c59532e4608b217629c4d8831ac10e6a92903317626c3dac662c24ad987b44c19a56ca393632d5328410669cb0ac644c4e52928eaa93e2920afa7e524812aab08b48aab4e23ed196332644d2908a93a2bc39856cc322629439942a98d522c30c5a8cd15f13227c6583559c334a115d2ce1ac3f8a10e22d21c4cc989292be8c32b24e8a393309d147454578b22262044589d2855309b2662c45088d14e2bc6094935495) (k 8 17 0x2e61cc519330a73348494f0d913a2d4558e24749c89b25214e43c29d4711e11e4d8a992914ec986b19653c4184743594f2aa9f90f5cc4f4be94d2522ac28e59d7129a2ce5586b2523f86c8cb1c5331531724a51306693f05095633573153505470a12a65a4528cd22661d7115315951ca48d90c65f444c8f8bb50494aba43c2ec18c558d50d64a54721e9686ca3a2528a9021962ec618a989f142898ab23e23a1022ac51a9654d3f1471565a45344796723e51c7f0e2998998d51569692a0890fe24cab11e3544a4284849594fc4790f54c4a51322d21))) (br 77 (br 189 (k 7 18 0x12a5fc8b90d09527a9f94f11d51c2546690d1562e427c5c836a988f1291b24543f95b22e4e49f8ae9090fe59da72de2ac4f43b9175ac2543553d10d19a5c84a95eb19060fe1bcb58ba98354cab9a332653c730d62960831224e55b12a9f8579251624f42445c84727ea9a42324a315b24a2b61fc2d4658af17e2e5394ac4a435a4253d13) (k 8 18 0x4245395721e24ca593f10e18c554878cd08e1245088f172b18833262b650433494a5625264d2144c2e45d93f0d917664c24d4b2a644c959291752828aa4225232c959492ba504908a522a2ec55a2e4082989d1b228c5283c8ed35427c5196a32c3b49496b2a65fa1a15925a2448493a1626a8ab0878d925a4e8d51562383252d2124fc20c9f94714623ace3065843f87314e51c56c8b91d4fc5585591528e968fa16a2ec6b0d91563b50d2541cc4a89d08f1024b4519132426689586310656c8996b32651cbf1aa458c18bb2724544b49c8bb4a45048999312243c43c538bb282a793906c879294a995552d2128e28e5f4a591d29a4848792d27262c2fc2fcbe93a51c578bb0c922e524a3a521222c4d55542743195b0832fca38af147355670af1aa358b94ac354658b395b2d6c188b1634ac8b8a985328235259c6698322e4ad2d146a591d15514a9c9214356d)) (br 70 (k 8 18 0xbb14e34e62c398a72e443c608992aa534555391aa4588f9552c23348a92a2045a48a8ed2ba2662e4ae9092529e85d8959b24245c4b2969212a6a96554334528991622bc5588b4e440a2e47429e2944a96118b15e664b4a9a4f53325654c4ad550ab1723643c88123e4ac9c95552d211172de23c558a524253c8994b15330a35495a8e296242664b497d33a5e54d4cc8e9a20d123a194224a54e49492113a86823c5f85321e29cd18cb12aa996b1531461e46a8c152ca388b94b4e468cb995321a364365550d9424aca7e1a24e4b29152da43caa91721a21a4e4aa90f3264555b2422aa2aa9c9830d143c869850a72729f88117ea98aba26948538a390f27a61d6d09c8f643cd387327eb998b04912a1f4408d5172063176d39064356309f14e32c9c94b102a985c8b117e60cada26958a589f2e64e46888f22658452d2b139196868c94755f) (k 7 15 0x35435971252524b5894ac62f659c658bf23a869730930ae5bcc58270765ec9e983484574898b1a2e43460c4a8d5226909491172ce524b1a7a23a5eca49672429ca9627227c27c8b94144c488c921a43d530a71421b44a8971962ec2748a96121a4842e49090f14e2ecb089d22a66c835cc2ec5c82e48689632c3198317641ac63166049c831916302484b699652d531872c61822e45fa9654c9092944d2b)))))
(br 132
(br 84
(br 148 (k 8 18 0x13e474da95d2a62e2c191b3224845ec499532264848ea6e17a9e88ea822be4f49f91d4ec17c9e8a127654d431532860e2544689462da46c47543176908c48cb11710e43cc12425f53d13d15f50cbf0c11362bc5f88793a15e32c9327289a8a2242ec5f8d12b24f427c5390f0b217e5d8b194317e8e8cb0a30fa23c5083b0bf2749d99218244c649324289708b95313a558a71da22628c76992192274cb1762aaaa21a50c9f8a38c91e45644585d1361ec8f86f192236498bb4842bc9b8bd44cd5) (br 137 (k 3 6 0x8d8d11225449c921) (br 144 (k 7 14 0xa12be52cc48a694512652caaa7e4dc1061dc4987a514534a294b51c05f64cb7a865149f8ae94d0baa5a822829baa217228aa18c912668c9ba7a13e2343d8a32a60f628ca29532f44994d0330f629aa3953126a88468bd14223d3d29c8b8ac94d16b3169e94532650c53c9f91b3061920ca29c7727a498a294650d410bb45d1f) (k 8 18 0x559712925aca69512962ba3b42f455afa5d4a2a7250c304a1a7aa3852c2fd6b4fc28caa93927a2ce2fc5186514ac48a160cc99435042f4c18912a210a5542fca48cb13f10e32ca71a23b54528c68d434ec50c519852fa47c47ca5a8a28a194a39514e452d3716111e12a609414f420ca193d1822f44985d91f2c6564a18a8a7aa28b59592a229ca597f1564eca19aa27a9ba7e16b2825f96312632c5e8a597d19657c5e98510f23e50d452ea9c9374341fca293b18232c648559261aa4e49d94729cd1474a984a91f19629c3244e89b14e2e4658b097514a5045097a2da544a0a929e89e9392c664c224a893d504af91d11f0662ad432765fa361562361e5391064ec1e49dab61564e49da3e1721962e45e8ab13ea98bb4f517))))
(br 77 (k 8 19 0x1921963249e8d54a452c658b917659d250d50ba44c648488b914a2841e4338365ac2141e8891421a44328a18c499762ac658a18d914a504508bf2a632c11c508630a7504b9113236224498a72a6948ab2045348d8af0a73543249e8a71128e9531564a88b484564a689f1124b4204a114621c4e8a514b12929cb18891da2424a4d91465c8ab0a723a46c9b867122042214928d91224e8409451762349294d1da5c82987323a28c4a8671da5297e13265a1a09d1062e43187313922a4a450ac65d8af0bb26e5049f929242454d504706510218c868830e65d9962ad17) (br 161 (br 104 (k 7 12 0x17a3545c9131462fc578518b917e44c9d11d06b2f4408a50e62e44dc9488d1061fc294b928c514388752d6294af041913252468af081274bf36411e5c8ab13b2a25f88789d89d2accc8c10ec2243649486b17a1fc3197e2783a9294fd1f03b1562724a49f0bd23643d5317e1422fc5c897234a7) (br 94 (k 8 16 0x8985f8bb13c364868b90c13862ec51a1e2445093e0d6434c18971462ec7691b59c4e47691315a324b389f0a12ac2d90f236a988788693d474a08518c910219227c8521e10627c9528a9091323615a27c5949d8950ab4b428d3751c5153d2ec62cc191d27624443444959292a085a54719243caca424fd1f10f14117e4eca2a3e54c9b84a8ab27a8d9da1821d4a08810be2fc5c8acaca48417c9f9535146a93b4a46305d8bca6e56486a4221a4851f1aa28e4e4b28b08c12363253d07532643c9ea3e8e86a9612a627c9b96723a9d83788121a56429c1c8991b2312304810dea293710d0c244cd54a48d) (k 8 15 0x2823545391f18b1aa29c878c94b4b685f8c114e5eca88c9474a288e8c914251d290469452525c8468d917254ca28198851421d437855a8e9498214e6a8428870fe284358409b223cc927c2442ac96a9a26e6a9590ab26e24427c4694e8e92a17e224558a70a1192948a28a7254a98608c91aa0ea285210a515a2ac648d514e8e93e9f84dca51124a4484a39373644e89494114a2244c89d0d91b44a8908949022548d0a30952b259c9d242319860bb23e5354725230c6c90f0711321da4a48117613e4b4909b25194b2e4484b294d1da32659c9ca3a1da63caaa822a29497e8693b))) (br 168 (k 8 20 0x1292761928e88e84791d11621c3b89530c494535372721329497e2525ca1a192564aa8d512554ca286aa6e2aa2ec5f8c91aa9493d06494b4f494a3a9082245396347c318d925212e1e44e91f276242949132e427c499926889488e94535e4ec4ec8e8ab1aa8a8d915322655529344474a38a09552be54cac94722a3445c8ed2369c9370b949458c8a9591aa94a1a09f51c8793d2964dc22c408ba92528aa3a3e44ca98d9252908e25242845f8892ba28e514a9a824749483b8a71061ac6591327c4f4951161422544a46c972346474b394109926e2448b12a5f93909f13a264cb43428c648b188114a5f8648a326e56cb188719656429c5c88db0623ed188b2fc898a14a42b45591b28a4a51d3447f) (br 70 (k 8 15 0xc30f24e49e9130d12ca54c9f8ae93727e2aa43879564514b09552c64dc8a90d2fc324a68319552ca609614f42f46888f1261ac5193717e89a522524dc2c6a5a2e17a28a9494b2c251cb39a22ea3445d45e9454e494a1a8e8ae94d28a29c4a45e963186434bf2ce44d1b0a72aa13e29cb78a32a660cbc95536444c539534dc30c459a329e4dc8b8a2a9611e5fcd1aa644d3d11b28e2266a8ac97d28e236c79c7515294844fc609612e23b458468a2e12a514538ed46c8991516527e46caa91322e21a8aa72182514a68aa8868e2305393428f89f8bd1a211643cc989f93754d5923623a4349c95528a454bf0af22e89a521925348f8a70aa8bb515294844a44a42497a44ca988f0e245c23aba91f28a4a5214f56d) (k 7 16 0x4999f2924a4bd89e8ab24224d6b0c63166ac4f895197376a497b27ab18869212ceb98aa95b2ce1cc43895242504b9a3668c898949cb27a5acad92123627a56cb99210e6bd8ba9a32b24f48d8c62424a468a269b8be9bb0d618cbd95b0a624cb38d18d91da58d0f226a58c193d1924348d827c40a5290aa61562ed17))))))
(br 118
(br 108 (br 146 (k 5 12 0x2a622c5f85fa1a25225222c61a5621c52c8e8874347110d1261ac5191310e2fc459364ec8b8bd) (k 8 18 0x14e1064e4aa8c91722d4878bb2a422c618bb12e28c3043e88128257c89a8a1d414e28c7d12e1d44caaa13225c2a96a5e85e86b2aa21c9f0bb0bb15e2a53d0f22d489a2e0890822044c8a35244dd2b08d26e24c958a51025d8a08552aa544a499246c0e69594118244c498a522c16a205290e623c9f0a51222b4358c909f11e608b545c61a3a1722d4549391322f46184c96d2b25843087912a52d471511522449588d26e1026049b97e30d1d12b27e17230d4d23a2fd1f15f16a2e51709546c6d49f89f97e554ca98510a43c2f4aa9392a2655594a50d0951922ec4f91b17230c46c398c326644d5123e50c9f88d8a3147172534a08c312a2945390f23644d432f41265d8bd2268ba5a2264b48d8399132aa54c9ca562a68b85f8a3142868568a713e45c4a90d09f0b145cae8951024356d234254589130bb28a53c4893712a5645091b2a68694126d15)) (br 148 (br 96 (k 8 18 0x5249284fc8323eb18cf94926a5744586b24c9d85ea8630c4d44d45511619629c4f93514923e2a89a8d6cf88e92551c618f218623a2b255cb49634fc499532ba5249a92527c57c9a97a3664ec538931760c63144994960c46c2ed2b27651d4326a192a995225646c4987318a2921e4c09b5236574aaaa68ba7a10e22c4987716a26a21c8f17a08343c499332842f43f8d62a6a186292d26613e3145ca6a1ac27c4497a5784695122e3149a89313a2d4cb44c27e574a4935226549332a6494bf) (k 8 17 0x1f4aa8c08a14f4285590810aa20c2b8792662bc8da2612643ca99130f25445149e8612825d9aa0e218ca189b15e5045443c8af2d247438945272ac9332266282ec812ba51ca98419612a250ca98a34fc2342c91f23a20d392665f8b493f2921b45e94125a14254c7902a92d17a314509250a23cab230c4e4a29852c2504408a10ea4942f4969862eca312d26a2bca087715d142494bd2a23151313a28a4e44e8711564b4618b51321522244c97a5f97221e28caa91b09314622606ca69511aa9a9595a42eca797b2362bc5faba12625c4d95315e28c9aa7211e2043e84e8a90fa204bb13f2724944e9722bc5093e18a5541c44195510a154ac87d2a4504929614e45089aa2a5e89296126a4cc9b93f22a284a98968932a69e8810af1522851345cc9)) (br 96 (k 8 16 0x13e1565cc4989f0d69f8c085d8a727a46c5f9522a24f49b94556461a5613e5a49a8ad0aa5545aa921261022648787311e4f99227652c4991b0a1a9258c9ea8a3145143c93d13d52cb193e9c8a588d8f24f44d49f93916a515492268b84f8830e644c498514ac84f8b54745ca824e53514122632a514a097aa189989ca5662cae88b54462a5a54c45c5e88b96f17a0e64ec6189321ca59534e49e8a595327aa091317e2e22e41ac3a8874e454d4915627244c4ac7932a1245594922d5113915e24c408a131525) (k 8 18 0x7729a29c558a928227e58cc318a2fc17a5f8c34ac2ed1723622e5444f86189f0632762ac4f95128c4d922928b11350e21d4928c50b12864dc7922e5845a89a96127ca8a5a26a1f45e89526e4944d46d28658457c8798123e50c9b95124a4e89b89b97110e54435aea4ac4c8a10a115e8b89a9332e24749290f2a251c958a127c6045097a8a8b08952d21849b88f2a41720ca23c912fa5844392d1621b48a91d27c46c6284f8a32c29688da2a5e8a89a50aa5d49b9529c8578b909d10a4b5250ad47421ca9a2a11b4b4604ac91b454bd11b04711e46d5127254a826488b))))
(br 134
(br 108 (br 139 (k 6 15 0xbb29a20cb995f18629a19aa295f4dcab82448ea3e27d3f22a494968a98bd11f2a6ac84f95352c66a7212a57c668b9186a48a495b2a611a4b48a8f233529) (br 148 (k 8 16 0x2891d1422c230c508d121450d5524a454a985da1e14229c284a894323a234bb2a62e44c820c5d9025e8f211a5ec539532a220c5489b1851a2234b29252a20f4c3a7e1a230c5c92d47c174c6947272555430bb14230c9c8af172544969250a11868aab25181d44f93612c2d86b0f61cc53892972564628a38a330ccd0c330e2b2344c69511594ac21cbb50c6b45d9472b21a218ad98d2b19530b51551442d45c9811853904586730e408d14542b23148f9164fcb08a385d50d2d2fc234ca8ac90f28ea985798734261857926272474548a390a27c61cae8c51472be2bcc313e958936142a46687510a17a4dcaf9874ac28e57aa624d5509f21e2729598745521) (k 8 19 0x1150c315e314c995322a959432924dc28c578c318a968b991f2da58c32a5b4ac85d1762fc5c89d30ca18794ac4848da722869b89f8618b518a1e4a5a5650c879372364c92553460c1c96b0bf18c3d89093728c27cb18c31465b48d2a637e46c9b96b2de5a4b195721e4b4a78519632da2d53950c2b24b93912250c53899314534be99f30a1945a8912362a646d3f143306174a9a564dca92f457ca19711652569b8668a9132a286284883389131422b029f8a29653442f52521e16a5d4aa9450bb15213e669a10de1865d55914351d2b14b2e66ccc392b0fe51525544334132235592f21bca385497e3343886131426ca389318a2a4308d117a50c3496a34e46c5ea4a16334492943515390a8a8a654aa8912ca13692a921462aa6554314b2aa564378a194e25d6f2f214e28628cbf14d554c18bc9511944985d94326e4ac852a42f4548548a724c4ac7308917a6198a13e30ccd4851d))) (br 104 (br 138 (k 6 14 0xaf1aa24254c948949732425148d953153504bf2d624c2ac6aaa23f9170b505f8a328a5e8a71262d5390d24a535) (k 8 20 0x184a88a52c60f24b4668bf1834ac2185350ca989692528c28c544518aa9a8a88ab24250c1849c89136a66cb1906122494a8946468930bf19a2d46588b14624c4d4348d55342bc992a42a45c8bd16a2aa494508b5152668558a30aa54d2109910a2b64dca1a5a2049a8328d513e2d49a95210f21454ca18971969091a538ac8711522d4669350329321c49aa5a16a8793a24d2912b1122344e84b2d623c318b50d62645485149687927225cbd16a2d64fc7315253851c3291d26a2442e448b462f41d4489122746310e13a0bc33a7e558a787f06b13a23c2983397b2acb589750d731960fe60ca292125a29c4889d21e1b35449689e1122753f0a916a2ac4489121ead8a090f13f326a38a093f2f65494352ca314d25263c60ca909495215228cb917a3181986f1722d45e87f50d630b50f221c908630e21fc4698924d1f)) (br 144 (br 92 (k 7 14 0x3141d4529951525144b45293932a1d4a2a3e4946297a23e3142146295227d4d12b26e24a4ac9f9060862f5533542ac5d8890bd3143155f0c303d3661a4559872722ba5652b50d1f0d506a97628c770bb10229c5f8c52be534a916b0ab17e5345f2455150430c2f42ecc33144f826e504af96f25aa383189f25d430ab21e27d5335529) (k 8 17 0x5ac4587b2a628c54ca697e2a66589314d04fa8652c4995e25628a5ed7312628d3f2ec66843cc1aa65345a4ac91d1aa54c933145545294529a2b25154714329a59ca3a564dc554528af28aa08a392b2a61ec2e89f10e24c4095f29c6688d8a089507723a32cafae69f93714754c474a686f28e295433155115912617a60c629435344aca19aa306354658bb11b14e22cc98ab24c518a88c550d4147c28c65861c418a3286544a70fe2ed550c48bd50c3795335417a54d4331449a5223e2bc5d8ab0a32862a42ec654c48611766198a5e8618bd1391262a4c55341fc3a91518a24cd515328632c2a4af94315e628bb0bd0da176548c098f0ce2ed4347c2446a875544544c38af455410af2b2504c393f2be584658ca9594dca48af8af5543345e8a693f2a6628d550c54c658831521964389f0c52f4668428711512ecc314317a27c398833552b4a4a1)) (k 7 15 0xd286d152294bf2a228244817a8f89914a5f95129c244959410da30c8b9762be1a48b87517a628cd08d26a5445444095b26a9689d0bb13a4d44e49297a5184c8611421a427c928ab2046299a28e57cc093924a5f42ec3f8cd26a54c9592516a4089c97a5f82049a90f544b08288a14e44ac8e8632861aa5d95521e2f48713516a54c284879390aa554ac97a5185a9551321026299a17628c5a9431064d4a98a88c52ba5545aa725f95294895))))
(br 138
(br 104 (br 154 (k 8 18 0x26610ea999112628c47487ac213e2ac388632523244993353c54d3713919213a2457516a1623248e8a32fc255210630fe46c3389117a2262445e9711642ac4916a14622624c518d498925656c552c44ea5223a2f46a8692524cc24a923eb3a2e20af484c88d24ac3545e8ad1624b451c5f93a14621cb785789f09235491087475510d517a9099225a46c458550ad0ba154591260e43345a8551466ac9685a8723e83348f2da46c7915313e32c2d2b69621f42bc9116a3a88d93b16a8e85f8a315a2c4b69920a308e0ea164832ac1697a9c89691b0ee154558af13a1962665eaa62a632a54c7f5cc51c6595b2765185186324d4959c1a44591312e3244789f1062b44987913a2764cc46c9d86b266578ab17e15e5e8c629c2264dc408971464b4539872f454c6490f22e1ac8d8872b44e8febc84b4ba96f524ae94f0ee48453c2a87f1214cc64ae60f23243186f16a29c9314528e324be93b28d1f) (k 8 16 0x13923e5549593709126e648a992135428c568b125a15489889ace4dc23cc093754c909455045544f8892f21d4959534ec504bc9391392f224d712564851d0b122616ab889314654c90a523164a4a49392e65d4b59631392b65051b22612644c474ba921226bd88e96b68d3722e1173244997d54c2fc9b8a723a204a485f97351d2b14537e4e4b585696d2a61d41f8913246a89c96932a2246481ac8f83f10e244c90ea2ac9c8aa515410a71460d65554719213e1849306b10223c6497e12655a52102324478d517e2ad1d5447f)) (br 108 (k 8 17 0xb996326e43cae85193754c43c9e9472821622ec8793928eba9874845648e93d28e9589b89317a46c6695345c2fc488ad27225c5389f15910254cae97a2544dc3993927a5ac89953484564a293917a28a55c569392ec4b85e93e8b89c92912e334538af13e25427c5d94519a2049496145c61caa8af19226e4e42bcc919a8b91d4856d234234508a712a3244741c48e95e504448c317e28447443843942408c912a908b503f8952ec458468952bd170a99974cc5786322630c4c97a6289b87912a2ea324c38a12822bc7507a27c878af9835ac2bc4aa2618a28a5546293915eac8c909f4744a8948af0ca59c8d95318a14d474ac9b) (br 100 (k 8 15 0x11a4a49a8509762fc5b43c8bf1864d41e45fa265189094915a234948999490931369b93b2ec4a44686b27a29220c9b936484508ad1dc57a2e19a256484890470da24c3349c85d26ca119613624444aaa0c628c3891e26632c3f93a26628cbc93508927411cd52ec44c4988313a224bc9551425789d9252564cc45d412722925e44393b11e45c959aa5693e2a64ec8f85da2e1762765c43c83c8510aaa882a87f1361ac478972c4ad4d4508a48bf1464749a8ae9592da3348eaa217e44ca88ce22e1147948495063346284b391725620ca991b11d0672844b8ad2364689f12126e2445d92913e2bd350571022545f899314bd) (br 144 (k 8 17 0x1594d432c5f4b99673163e93d1692ce4e4448811395849e98a555470a4a824d44a4a89351d4314bd8bd4e53704092227c3aa2e1351aa3144f90f54cc191f043996498a394129261ad618a514579872da5849a93d13d2aaa08a289c89c92627d3527a2bea0a9e2822f44a88126a9ba26252282564a98a988f4e494a6a0812449c98a998a896d2be5ecbe9371864cc18ca896718627c2bdbf1554cd474ac30c1f8751362ec658c50892922acbd0bd0d2524d504f87915ea795f26e27257c4198715e544c594526e11a4e4cc87915e61ca89869586592b2be3546289b97a2bd13266948628912921263145d8c34dc8f8b995515e99a2e28e2726289b176122a8933504a1) (k 7 15 0x5649c99d0e61421ac9d26a25c4c8ac81b0c6b19931472722645555930e43c3aaa6132274aa9ab07e32c5088112e2bc35a2608f4d43a98f1262c22ec4989b1561d4669028b855caf93b5f4c79472661968b8998cb1462d46a8bb4d49f1372362343891322e54c25c538af05921ea98c7a2e628a989f1862ac4b8a34d4bd)))))
(br 104
(br 108 (k 7 13 0xe218c3487513227c1ac4184ed2926ea18ac88123450c1948d881234a713e5e894839883242539250ea608aa89917d10211450cbd132a284192b29a50c4acd18fe1cca70ea494bf0a294727c5f96a252264a28a396b28a23623ca28c656452a865784fc4487b26e24c8d9132d411c439551121745a97e2bca9) (k 8 19 0x15512620c9583f8ab1022a46a8469260d451b0658c264468530d513e2a4469064dc234ab13728d43046a86286ac8730d658c668cb19219d4844c96319a3a92d2ca17a2ac5496a226928899aa106334519211431432ac1d4a2a42468b50b508d50ca929c3048d8b522649a52252234539450ab0f23f85f8a329259cc992b14e1fc73056ac64ac63060af62ac244568c609e6544ec96995252354a28c6a486a95511a29d3f1290c63552b50c51c6086514a2546a855941292554be9291aa4482e89f89950c6a94e548aa9592a259cb58bdade3545645488d16f28ca74d432c528a71461e4648b51392c64a432c94b125493524d1f))
(br 108 (br 79 (k 6 13 0x28c3589318220c6686095f2ae2649d8b522e3347311e2f458c2ec5488319a3045e8b513d19a53a860d61cd3b03a92b4847d11723d29) (br 139 (k 6 11 0x630bd2344788986112218a648bd2a452c1949487958c399832ec5c4ac8812822b25792916a29a2bd2112128a4e49e8cd15e2f460899234c3) (br 94 (k 7 14 0x23e214528c51522ec538a496a0a3abe5ad2112b504650772262fc5c4a488b2f61dca092128c538539430b5524898518a74848113906b14e5ad2119537075075302305432824ec5c4a08c127aa482bd5916a4f4548c893d182505454ac8985389f947256a28a192d28a1bcb793728eaaa42948899430c92b45a81d87b2c618c1781b10e44c4586b2bc22c3b89113221c5a98614a204a18c529d1b) (k 8 15 0x2bca38a71022944f4234a530c3144283989307f3045f88929c618cd0c928c2146183f10e3345b4a298a5286188918223c51c579130fe26ca508729c2fca322d210a8a764f44ec50d392828d8a59732865ac4993d4dc54458d590c53349e9414a424c5388107a50c6684484090e5f82e8aa9462145f9393241949e94732652c9b8af2525da4217e4e46684093f2525c45691b2d4aa8328ad12220caa8a889111e554cd26410e5d88b23620c5794a24c6948d95525264a920ca44c9e9471431062bc20ca70c68d81749917610a5c48d16a9485d99b27651d374aca9)))) (br 100 (k 8 17 0x4ec92aa24d44292d1525e4b289089310606b26c148a5079122a492a286548a194d13e24c9da8e2ea5ac27c52879095322c68b590a112a0a86524b18934f4d52722423049593d25a9b89289b17e28c6a8959211961f43989094645c4d83e99f19f554409525d89f91723644c934a44b43b9632d2244a88438932549c89b8910c25049c89b97a528a391712b13632d130bf50c4a44fc3b88132c932a445ca189a92b22e8989312126e3521c5292f4af3144d48b89c8530fe304879551469488b9293551f) (br 96 (br 148 (k 7 17 0x9f91f1962645f8af2a20fa57c5f8ab27e8d89f11e31e5ec4785e95e07623cab0bd1525382a8ab0ab20cc29451aa23c5393e14e51c584c3a36594ac95f2ae2ae595454ac314539650448a748466b1e1124f5594fc4fc4c8bf1521854950c20c20466a8628e2054908919620c6a88b4ac4fca393e0f250c51d3d2f42bc3c8cd45d630b530c524aa93f1471869e8a48a488f4f56324c4946a88116a1966285492124d13) (k 8 14 0x26a50c52c6b1351832be47ca193f5644fc9a86b52d5128e2864d48b8a393529245d1b1869e82569e89903e5497e1262645a91744c2a4a289313e1cc5444f93d29c479170931160ee22c8f0e68f84993526e23c2645a8bb45c46873315390a91aa24c4f89510217a2a44089522450c5789311a2a44487509f2ad510a912a6649c813b06524618934f452c958a907d26a2a44998b03526a2a54351c112254cc93950ca4a7a5386591b26e51ca191317e2b221c468891161265495e08f102c189e8e650ca731521)) (k 8 16 0x1f91b137169306335712da4086293b2365fd5128228e286ac8cd27a2a250c5c4cf9813351b081302334a89415143143f95f2ae89a5617f0aa54545089362aa8d5282a489e8df97d4e45c53f236335171430aa1745184184f8891f4408bf19a3546588f29c1fc4f8a713d1361fc5196b2fc184d516b04f89b2bc2355150c518a293f2a21066a9372521062a220cb4877355676245ad9f11c204518790814a47d2ec898930a52a2204544cb04326e60caf155296354b092908f2522946a9b911726e22caf89723689a7a498488528812ed4331521))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 140 closedC1_1 closedC1_2)
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 131))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 139), rootC2.2) :=
(br 140 (k 8 19 0x26c60c979960f232665906095354a096630c5c46889108f12e1d4558b33545e4a293b1128e8b193b11209156c9d9765ac4b84b9662624ec4e44e90d30c4b90eb385b56513a32458d5b15b4ecc197b2d60ca59ca695b16527656cd55244ed414bc474ba96509d4ec648b293b13a4a8608c92c62ec6887f2b6276ba94d1652765344e92aa2ab229a4ed2147c8984dc9d9733025049d13b47c898ad9131a227630cad9135344e91a224b289d85997655ca0a3a9e85791315a2ac3c89f0950e24c4bb24227a13658d3713727a27c5ca2647cc909125e5cc9b93117525e4c49b93d126ad88f9371021cd3b12148c47c989752b24f56509b89b152979232426a98e326594918b31125d444c1c49caea4f44e95a659da1924f43c8b92421863b8b18951a22b45d8b947c4f96509f2425ac3c96312a598a097112a2cc688b944cd9) (br 175 (k 8 18 0x478891261912d24fd2f13e9896721a1264348d95360c5d5730608ab18e499592c61cc0f221b7659c3586089515a1ac2e43c86b15a454949862c65d4ac8c1126558fe2c631c49855a7a1aa9495227a1ccad83989919224c59c198531522ce284932ec2e4ab1fc1a2318b907e22caf11e02f24c398b927a3448aae62621e4ac8869592556326d372ae52c2a42345492d32420cc117a3523044a8651722745ea7a1822a42a4498752f63444e9922f5291b2296354a08931552ae23c3994d0630e655d311061422444588d152648a98833045e9da08f304968ad2749f44c24c2543188b1da31d3d05087354c21d3126e5d88f21a0650330f24e8894a45282389b0f60fc1ec9f0ae5d95230ccb) (br 84 (br 189 (k 7 14 0xaa91328a234528be9a517d2b4a09654bc4f90f27613a3544484596131e56491aba32e224b09020aa906ad97f06917a325134f42ac578bd12632d0d08523a35440a6e94824c31c9b4dc3b8568a11822445c8bd08b192204908bd2464fa267684a49e90f2ce1dc8691d32c1dc8796726c59c3b8cb18c32c9790648cbb13f27a23c18c9793d1ec0bc9312f0de20c6384a4898a54f4ad99324ccb09f8ad32e418632764f4659761064fcb993b2ad1f) (br 196 (k 8 15 0x182254868a291d21a264409960ca5f4459561a26383888111e1644d8d10b327226c6391d0cb554551130f22ac578ca94858c8992f2b6254508931568f89b1fc4fc869451a721a25e30a6e2462843045e887102184658b312656a3e21a47d2906312632c2544292926c26c5c90f0ca1649d96760c8f82548d28259a7a5d84d8d50d51e49b8918d52549d13d226226598558b347c8688993727aaa85989ea2627a174baa6e27a0ba27c5d95b5144e91f32447cbd21a4289092323e2cc8683d8b325226c4fa266a88e9590ba5548f94d2264349e8a1254ed) (k 8 16 0x931661e44a8c92ea98859824d312b4d49210b30ab126b9aca11a1ec498a117310224cab1232b608cb38630a624cbb196448a68aa94b28a0ee43a824ea3e1962cc9b91f0d516617a56cab93e2ca9c86889d30e1744d991282354c92aa8995911f26e90a520c712a2ec9091a504a2856c9896726e47c89a8a5ccba9921125ccba9531765ea7a15e23c3c95512913e8993d12a47c54c869231065248f8b32266a81c4909662e220490a3e09e1e55b31c2ac408b090d23ea28a12f4ed))) (br 157 (k 0 0 0x0) (br 77 (k 8 18 0x9086a8ed59c948bb0bb1da45420c5c9151aa345672ea5cc2222e44488d282c68ed25216687a7a2ce52c5ca1aad854c448b931c509210e624c578579921922b697a2a1b32cc454688ed2fea9a7a2c62b65649e8ba1ac90a523121f4ae8811426f4578978b32966a84489327e638a584492ab19769b83989113d2748694911213e50886b060364dc4e8989262ecad32c274274b309d4f4658ad0a293d2bc4e94b25e4dc274cb1667687f1128984989d1832ec478aa98b2ce23c2ec9796720cb9ab618e1262b47f155079284579760dead86388a8e6b989796707925231c558c62e5634dc4dc558d115e2e50d12f2222946585792117227ced2720aa344428d513a324198a11da1a2624ae95e32d2944d7b) (k 8 14 0x2546392112627a254ab15e2523645e8931610a995b21a58d752465089d2ec688ee13a4a4768b59612e63986b2723441ac879292722e43c8d123a9e87691523a4a44aa1a5989093913a4bc20c5c8bd1326185e92118658cb311d2524844bc27455a96cb9122422aa5fd3f0ab17a565395cc3644a879272272354911025688a9650e25648886491d52d3d47c4dc9e93923e2423444089111625c5997a324568ed1b20923643288313e2525e90d1aa274478b32bd13))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 139)).1 (Nat.shiftLeft 1 137), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 139)).2) :=
(br 144
(br 143 (k 6 13 0x2da07f1b23a83ab6e20c6a96d55453c355430d61d4a88d932424c52c869450911922fd433b54d11a1b25444994b2b2182c28751aa0c9126db94b5541da64c46a9e5450f4a45043f97124a4a511) (k 8 18 0x549a112e574889512e2624b08db8831963245094b2c246d0f0d508f554a291b57c5b5370b91522a65848d94125a52c9b9431521422a4db98e32c5faaa2f48911914152c8895301fd4b2f63584357c9183a8bd0551022a46a8c110d4f07f0ee234478891022ce2dca914a32c4a8bd5c450428c529966142342a982354504af8d527c989222fc3548c8a984b1465fc6aabe2a635447a5a29e9e8a90d48a127a29aa7a8a1d44b4d54a460cb38408855d43048c92d16e6a8a997f35e62c8d94b0ae1ac9ba8aa085189f1262842fca79531969ba466485985991e46c2f52d29629a46cb68608892c246d85161355290bd09325a51a46879da10a4f48892325a1822843048107d2f54530a254529250931162244388d21a2542cc5c9062942dc4d96f12a2fcc955448c5293143cd9))
(br 134
(br 108 (k 5 9 0x75172204a593126e2dc4b50f13128643c2645e96e24d23) (br 118 (k 6 16 0xb194531a5fc328751722464f88909f29654c4891b23e48c9b8fe2525488a8a12625b8a68a926e2824dcd4a522c65ccbf8774c446ca68a92625b9aa2862624a4b314a26caa9962524c4bf09f1aa4a50f) (k 8 15 0x1aa13628cb712e284578208af16e16e1d4a10c22a44097a0b75744b8a78cf95d48d570d515248d3731c2a44097e1720f4658c70fe1664b4af941196b88b709194d0feb2ac60d632c5f87f2de56c46aaa4dc8793a13926e5b88915211a6a95f1462bc2bcb895f26e688cb24c2a45c81497e2042a45188117e448b310f27432c689251464982fc528a30ea3555512632c29e1ad4d2aa2865b4aaa6e2a4b192211632d0f48c1c41fc918cb17eaa96528a29e32c204638b33265fa861462e4658bf0933125b54509914a13a598971462fc65aaa54a828f8bd91f2aa58c4189f13a24469c2fd1f5442fcaaabe112344969550d517e2f54107f272555530bd15e2dc32c5faaa9ba521325b49492d2821c427cb748d15)))
(br 104 (br 136 (k 5 13 0x2725943f95f26252c5b4a987f272968c2a9a494494428509252242da26d5d24a4ea7a364b391f) (k 8 19 0x8795d0912ca1d424a529db5342fc5198b2c62245997a12659c389921224f4144bd8631aa9b95214621c594968751fc448354b7922aea868f84985793a224af8a31220d6274418a1098a320d65444e89326c2544b89328ac495a2fcc917a8a8468b31591665687515e43c43ca536443c2045989f0fe2a43888d1d530446c548c71822ccac9aa4e8608af152544931433644bc4bd1f3164c453c8f9b325e61d434944dc9c94b0811b2a1a5a16627c648bd45426c549150fe2b25798b2be26e50c96a7210226ca895f1722245e8d943c1c44985084b93a548b917a64aa618257c5c8bf0bf146448d91512be28c931390ea20c4f8c1126274638b917e3f84e8cb18e2fc27c6a9312e49b16511209f21eac89335447c692a55d4a4544548b295350c9693716d29e4dc969120a12a4931253422f431c4e8892a42b44486b50c14632c4489d2a4a1aba8f82fc2fc8d2a65e8a53648c88f9452a6354948bd45523)) (br 99 (br 179 (k 7 14 0x53c56464ada1124dcbd5445b4b293126e224a90873422ba448932ea2f4b28a695d1125fc9c9655b4c484e8a2ae21d44487f2725549baa2a08929314444e424c448b73545084186d13a35612625c3989b132c196e6481cc4a8631325b97a27215d10297aa21928c84e89f12e24c448511322a25096e2aa624408d52cc4e49b8a896e5ea828a943) (br 169 (k 7 17 0x1265cc8d95515a0824f89b87f13a6dcb789286091b12e2643549b2a23a8aa9412a20fca191b12e2f44943f8bd1646a8a92253914524a234aa8571321326088f1511aa548458970c623c2f89b2745e8b93245e4a189d15b13a209551451aa4c84e96118251426c5b926ab87f27d29139102254b88d50a10466149893d02f60ccb85732455c9f09c85748c989370fe1969795a272284c18752822723544ea52598648ad07f15a5b89f2f515) (k 8 17 0x2da2e4a88b6a624b43666bc98aa22244e8930a119654a6e53c2445158d1961cc2e450a725554314516526224c4e9255441232de9299328a545712c6a18b293115a284a94bc62cb99872fe48c9b89793714217ca90c60c3aa24e4b497e2d2c2a86a085bc3f98331a5acb19854bc9294d262505110a5151444504b295914a27c2345289f6545693a9e84f43f92f282224a90ea26ca889885bb6e27a544a7906aa8598b28a7a4a354b7155132514928491aa4d9510d51123045b9512a53916102f16e26cad8bd9511362dc9353c9f4a423e5445e9311421190c6448cb5045b4c688f1429195a27c948ab85994f1062fd2955515))) (br 94 (k 8 21 0xbc84f94215113158c878a20ee5088109711a20c5095a2361949493d32c262164511712041dc459225f89c8910528972a4cb22459a3e12228c8785c8891822449f091102284a18408a11325185c85c8ad20cbf12325a4f8fe052a8a5448129a4dc8d95226227c968a8a1e5b8a088121e0a927c4090f514b89514a4ed0c12b224a1cc9110258c28a57c9b92f252264409463f84891a2dc4a4468511225bd0f3644bc918a112e28c4192913e1125fc9e91a15a2fc5789f57c2ccc894f246284988d513e5ba2a13225c458cb13e2bc1d43c8811922e45688912a244cb8cb0ae28c28c48c9f1fc4a49b85f09515a1fc4fb2e2cc112948c915a46c508b909f11617c7f05ec196e23648c15ca313e17ca90af13e46d5b3b4284448948730ae15a5189f1fc2b4c18a10ad1fcb70b715a0f49495b2deafa2a16e1cc9488b0b721e3f89787f56cb78878a515a28c488971dc2dcb19412b64a4b336553) (k 7 18 0x5290f12213255c399112624dca09551972b6968468a913a9e92504e8930ae204b709d50c54a5225424c39857286244569b26083b82c9520bc3c8990991524e9430ca26c5c8988a28992ba55cb785ca5a2042dd3127c978a294f2c250c56c49a5a879da2b4d522a12928a4c9750ae4f42944fa862a4cb))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 139)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 139)).2 (Nat.shiftLeft 1 137)) :=
(br 135
(br 134 (br 148 (k 7 15 0x538b91122ec5e95f0a89632cd4f0a947c6192d1511261fc8f95524a2e25455318632d391550c35ec5b95f06b29a494ca8cb4c447cb0a8ea58a692514d2c25554f23e2aa3553918632c96ab211a2a4418bb2be55ca98c324626c8715323e4b521) (br 118 (k 6 12 0x548830c61124f86c82f1751465cc2794f20cbb11e23e52cc30892e4294549451aa1868e95329a29a30d192369c89b) (k 8 16 0x396564b9ae29083a89134a214ab9461461e4a515715d2aa655212b26a86c9591465444da9a16653cad91f136a294b14b0a712e24cbd8a697114e5d8b3354529451591862ec3185b97323e50c418689465ea4a46d391a916e53c4d84189f1662244e8a52422b65649c8a52c63655f13668a5a1b2344618a30bb14652cb316329c16e2a44aa8658c2e4bb3544c89b4c4534618a11321b251cbb1461b22925944c88314651cbd17234468c234a18c594354d471b2a794e23c0892ec6194f1a22e5431a34b51f1612e61a28f93125a30c4c996918354a6ac25cc20cb9a8e23c61829cbd19630d1f1731866c8d106504f97a2dc8913623e25c3189114a2244f8cb16621cd109b16627c618b736451d4549422422c8c87130c498b30bd96f50cb696728e46ca716e2e2494ba8890b32da2a51f28a31a5d42a4b5a3ea18538533225144d96151cbb4e51d))) (br 169 (k 8 18 0x538b318632a604d18a1a9e398be8254529b23445394514d1766e4b92cc478c94ec684b998316e26caf85d8b316e5284daaa2be5554b4442f4a2a8e3123443b8712be23cad8908d12b659cb6a8e5646489b09b192344a388711e88a5a28626c6089316e30d1b17f0c159411e2ccc11daaa8648ed272a28608c917a2cc49ab6948a88689522f4182498bd56c25c4e8a550c5b8648b726d2f0d10ba3249094b25e21c444ad85397317a56c948889732fe56d7529259aa2116444a684f46c9665644d9212aa2e24e460af6a796e1aa15a4f4bb0ae17c2d89f0d148ca685c8ad0ca13c6a93d13a29425c6c8b70de979662e229c6c92f29a4d88f50d25) (br 104 (k 8 19 0x790ea14625c598b950c2868d94b1821d4ad8fe26c56c4b54315226d3127611e52c8d852a76182a38af93b2e41cc518c116688a7a1461d45643a96516644451c5286310e2b660c9695f24a52c8da22b389da929e9232741d4a386a87b10e519231122743883b8870c61cc5c8cb1fc51c468358cb10e5197b12e1962f4630a513a51c388632cd430cb10e18221ca18cb11a538a389d2cca90a49674751947c1948f8a90ee1cc3d8cb17226c2a4649592624f4b695f1fc4e84f91216660cb693d2be3244d8cb1ac4f4448bd1524c52f11f19226c8717b2a249497897a62b88a895f2761cc3a88910646c91a42948a185e91d2344d9191431722864a4bd27c4445e8a52ccd9) (br 144 (k 8 20 0x1d8bd0c64749194727a2762f4a791d2222e652c988a951c1945e8734f4b31470c64749e888a9e4d8a79192be294ac91d22259c928c897b0b753c4491b136514a58a784f8b71449d8514a892553cbd13698a8e2220e61161ec399732768d89d89dafa5c97a9e94e11114e4649293111114eb091e2f42344949e88d2f4409112e413c9189b0c31422049888725e24c4789b59cc78630ee22d1b3641946096729e0c30a74ed4323c88947073222474b993b18624c4b8c916e26d1b0d919230d193b449426d4514a2762f4528a597d2765da7a65832c6488c8a946c5ac408a51925c8598a90ed0ae2a54d3541dcc997305e88d2cc5294e22c644ed5153b1672f62cca68a18b32f60ce2ec3d8a32ce24d4f354a28a18c346d472228f8519892be24ca28a7a7630ca391b11b276564a78aa9a3544b6a3e48d29) (k 8 15 0x7f11f2b69892d24a262a287511f1662dcb927a1025c4929311254f52917116657c5b991302244a892d3b42526587b0ee56c598b71471aa4a4769469789688f8d94c45b850a7a4a8244469462843f8971860bb1163f97b0e620c4684192527a4c55b2ce5389897112f3544f51b50c870ed2c21da364608768d913a4a9451724951922229430c4994f10224a6c96e26c1144f42288f25e8e95513223a51c5d93d13a4a86512323a464979310a513a46c97a7a659521512ce5651f27a3b43b52f0ed0a51dab383c93124aa58a8a7a4bcb911f0c62a46593d25e2dd1b2f549)))))
(br 143
(br 140
(br 144 (k 6 13 0x17265431c4a92f21a2b25ecb3949286534b58a6a5e24cd5171152434a28a6945355412ec354d29951da5141b53b097941354a293b2a4c9) (br 134 (k 7 15 0x1525149f9631a22c64fc990bb1a26a84193f3b42fc688cb13230c63850cb5967544c88911b23453f16928a2653747459c5f8b910a1962fcc48d52ec2d6548912868ea82152264438bb29a544689450f22fc8a9750d12ce2445fa3a9c92d) (br 104 (k 7 12 0x31c598a703293b2ceb293f2445144ed754e42ac4085592a194514b99431fc18e2ac9513f2462054524c6c8b88ab27e32c754744544b4a69590ba524bda5e48c4b48a93b2469c85589f9492b22acc116628d1d35411e4743f90e4ec4bc8e99631c32c4785f1430c621c7f13a4eca905493a4ecbf09128a23c514bf18e25c3f8752e4c9) (br 99 (k 8 17 0x5446094d1222725bcb494d25a3b52f28229a3b48d84ea2a514be97e2762762b4c128224448d152faac93d1370b31763244c89696530c4989e85c93930c49a3629a0c1534ad951354acac69789c97d102564648d50e658c32498a7a13a2ec6a873454a2a7627212c4989785530c1869795917e9d93d5044dca494d28a1aa534a2a768eace0fe2245d8ab0891ac3245590e4f41662b4992e22ac304988991311922a4ed5342046489908d1123b4a913a9192a17115624c59d1b4bcac89794f2b26a4c6a468a8459312824f5455743242ec8e8ee23a3093d12329a304498c965446ca185510e254564bb15924c9ea8a2821cc4989d13b2545981c8c110e505593553f) (k 7 13 0x2fc9ca8a1942721944e9822449928228a2b4bf8b929a25e254c12826a8ed11d0ca9325d4768baade4a876951354a089b8bb3324e46aa2a23aa29660f221cbc8a323a22428ced27a26e2ac4c91b25454459d4123a172704a09515348d860a86a28a088114159c24c534bb3245584a9231564ecc11726a8428d527617e575410ed2822e23545d91d4ecb1a9a0ea1aaa894d50c60d392cd3f)))))
(br 84
(br 161
(br 80 (k 5 11 0x768979212924f4bd13a27a31c2f8ab14d1022eca713a13a29d551122a8648ab10e4285d8871563b495) (br 157 (k 6 12 0x2923443249ba421923b45e8d10bf1a25592306a91232c2f4bb06f0ae3b432c8f13c3b43b10e518478cb17653af611e2745589714e34432c76a425984889d1962242b44a92311e2fc870b325cc7) (k 8 16 0xfc318372d648c6490624616c2387912a638598d51222043881c57b16628c831bc5144a90d156204948a51aa4381192915612a5186483c92f1461564f4258765ac264635ec564648952d62645598e418bd8631aa324688c723c254cb1fc4a45e8ab0468812b43898e25c5183188307e20438838886a3ae58468815c45e9292fc2944888d10e48c948528ab2e46391e17a704bf93d14618c949964483c89510e52cac93d29a21a355412740f24388f0b620c6589094d081194438965382d64fc872e2534ae88e88d254a2ab22aa4a46482794d51c21cc5ad69084aa962ba9793d0d510621c7694512a2745fcb58ab16b20c9197629c2b45d96632446c9097521a65b7e17610ea584b9cb05363c29d8348425d2f64c5f)))
(br 182
(br 144 (k 4 8 0xbb25e2244a88da8a5d4aa929) (br 134 (k 7 12 0x224498b319616717a4488521c2f44c8852fc1aa1e451929544711672b248c9b94511d0875fc8da82183504a49376049490214e2ec4c8bd1162cc6585e8c71da17a5cd3f13f176475552462148708d2a2194408bd1325d49c97e4884e95510a508638b31da2344c8a11962fc95) (k 8 16 0x12918225e4f4b1aea5c4988204ed14225e2fd290ed4f54515929648cb389714e11a244b39466a8204870fe1143d9550b2254328438be2465044095512a50821d872aa264086274871321fd830bb1923b4a689b9aa554514c395526e8d8c611a65ca793d14d11a508cb24c1e45d850926254b359cc711d1832aaa59471061291aaac94b1765cd23181182284ac85946aa822854b173246252624a294224563534ad84391d27a2e22649513d1992144aaca4c41125cc4c90e174534a8a3a4c4d55ac5049884884c83a1b49889487695a544b990e1e4d514d5553914727a61caa9410cb24cb9a369f8609312821722ac5983f8bb2ca2cc5c8b2a9a3b4a309314e2eca597f14658c870f26a8568ed13a174be85f2a21412fa5c49b87d3b455554156638b32b230443860a3a23a544991da4a93d1750c117a3b52f51549)))
(br 189
(br 145 (k 7 16 0x2ca5e4c29372a2528550ed0aa3055517d30651c9b93b376a297e56451c474b2b46a58b29551aa21ca085c8d512a076518768fa66d4921aba85d82317e26e2ec9fb4666c098c712615930a6453f28241ad610629c4788b0c91765cc9d89d8ad0ca3557529618ca35fc5145042f87d146ae8518933452f) (br 73 (k 7 13 0x6889528a46c948792422c647476a5e15b24218ca5a822c64742f983142978aa91b4a4770c712251c5d86330629c4844291d12a17447956272174ad8a59aa474869650f25552923446c638b990e14a3b4a086318e2ecab0a396346ca592f4a53d0a12425ac324509762643183f90d102264cb11e29ca3) (br 89 (k 7 13 0x12f132134318458ae13259c6088b1ab11a5749793d165390a34742fc608992b44883c93d0c62ac9497f2aa254354ad2744ec9491d0c617e5188312206f3543c90210a28c3783b1065285f2ec2445c8bb04e4747689097f05a4a43c902264a7) (br 49 (k 6 10 0x17f0956849f84a9595dcdf8978bf0bf2ac5d8b3b761d89798f11ec584485e9711fc979962fe5d49794714152c17e224cb28260c3ba765189e97f0a297131c9ea5e2ce22c658a492927a32d6346c83) (k 8 17 0x13d16717a544c1a72116b58ba99330656c3788b2d6a082ec378ed5d44c89b8bb68d3b2522722ac258bb0ae9789d91d01608c5c4952524bcad83b15525e4846492917e474569da1731020ed3b25221c890fe3b8354592ea0aa1dc428650ae5683d83d9aa5d88682ba725f8d10bd2e4a703b0ee2044687f1da4a4294949722e6344c914e4748f0478a512c4c88688110a64c3f98304622c6f32c594948ba93d0b927aaea8e4bc2fca3ace02f08e6387917e2aa4f4cb5ac22c5c8cb08b08e254a08b925e558770dead84487f07f15c9786f13d2a2474a795568c5d8438a10892ac3b86f346ad9461424fcad93d23a544c395513d27e5fd2913d0638f612d674bd630a72425ac458cb17e25e21a524a8ab6514a364c4fc8e97f2b646ca09a75cc83)))))
(br 196 (br 144 (k 6 11 0x2ec648cb5349e94512f24c1b4b30bd2ea5c435428cae97a5c54725eb585c49346c514be9291aa342294659660ac59cb88b329d3b) (br 134 (k 7 14 0x27e3445445e9372d68e9230615041c4458a1166474ed13914a48c4e899139184408aa891a8a2154105510a2944e9a25f8c08d1183142a693716b132564c29752b6344508ed4e4790b98d117eb591b0bd1a22ed5b17f14658d2321c5e4b28a89392fc6aa5226e28495) (br 159 (k 8 15 0x574b58a0ab259c948bc9652d6544234b292952c5e4919372aa6155947423a4a4a6ac60ee20d7362c15c4398f28e22c3045d9b3132918cb17d17e1e4439232b24184c87912a1a440966538a08d3ab24a43c9832962cc614aa9592964a5c114b12a554559452524684a8d128a22c5088125232c5394649828cd52ca2944986a80eb02be94510a14e2cc648bf1451545291614e24c558b317c508953b446c48c598b95042145da5214a264428558bf11c8701f0c24a8792742cc3189329a62c2858328e25251d1b2a21da17a295475ad3d) (k 8 18 0x2ca5141c8551da182204528529760ca18c418c1282554a28fe3b4bf055106439291aa2544ed3d09d12a144534bb09621c3f89e8439412849304188f13a5f8d527a1e44a9662ca3184e93d2e69dace2a25149e9290871aa254658a319217c428c192922d711420f22143d863b065c41dc2f9aa23c43ace2c646cb9897b0621c214528d514b2a28e842a5eb88b295127a28a60c9e89314aa38d5574475291fc15c598d515a2e43541e8f61aa2cc4692621c4752929c2fc6593d2ce1b456929274d105110268c252c9859544488a10bf11613d5aca320c1fc509371da182a28c194b17e94ac62e6194354b89731fc768a531cbd)))) (br 89 (k 6 12 0x12213d211711323c89508d1722046a9410c614a1544a8632823554d08d342474a486f14a9d8a78bf282205292ec2643c94d1aa5244a93a0cb20449879132254a7) (br 145 (k 6 12 0x4a48e95527211a316264a52aa3544a86594d13225e68c639aa112528872f44a49c9a2ae8a391d2e25546e4b8b164dca2a9231a51cbb9552c6264a096b2964a50d11d2e251ca58a599130e5c56b1594e53f) (k 8 15 0x2365144a9a304623c298a092f56c8e8a096b19231c4392910d56cbb09532c5389f93d17117d2cad3a520f62f4c7a5e2aaad85e9a915a3449e9af11d316979555ac2e49b9292ee5fc6585e88709e08c3d8cb2ec61cba97129e56cbb94e9d8a396723a50424cc7a5e08ead88b1412b64c445ad617a1ec4383d863242448a71169db265184c9390bb2764e444929354264a50d528e4a4ac8a52aa2549e89e8a51224c45c5372aa51d6731c0566a93b252294648bf93d2aa8e9a22fa20c4c9592ba614aa8ac9474a42953712a5150d11d2ce63ca39375256308f10e1645c8ad1672420ec9f93b0951dc4397615627e9d8872246042e94d12e23c2b88b11d1eca707f1561ec5c49c8b3a7e58ca2a8e4f44fc4a97127a1fcb1a3a4189094723a1a22649099226e53cad94711a638a724d73)))))))
(br 161
(br 63 (br 49 (k 7 15 0x4844890d1a21962349e82b82f0e612cbf1721d43449e95a0be20c448d52ac2e4990c2a1a5649495d1854849eada23a3444a95529a27486899156484910c70811325f8ad27aa0aa217625c558871462fc2a2408971373162ac9157452c1d8bd2ea364478cb09d07a19cbf08f076559a22ba5a45a55917e4f45249d0d11225598e1122e4488408912750d0b9112534344ab1221a228d2f48525) (k 8 16 0x5c89c8911766a9452362c6354929b7236a48448ab1220462ac398532ec618b9196272494bf43462c5587311e4bc60c5089115a1bc6b0a62525349297e32cd10bb04b2aaa5a421a22b45e8bf1962ec5649e8bf1292aa3458f08e17c9784a92f1461ac178cb17ec18e632e58ca391b252504b98929852e61b50d12a4189b89794714128e2fd375749486c8bd040a4a28c5d97e86a4611211eb58ab24a03a1943e9731120da8689520c21c3293d1a23984485e8b90ca86a461daf61562829e8991723445290d0911a22952111d12a514a4965055aca51c4c88e92aba9290911722245bd5d35658cc28d14bc2f44089115a3444bcb5ad2ac84782f8831aa344a695632494a424f5510ab12121a48c751731a24f49092951420c5d92a294a108309d17a23a63c7307317c2d24f55913a4a42b45d1424195630a5cc9e92114a618568bb106274172ae9854bc61c2850d56523494c7)) (br 56 (k 7 12 0x17e4e4948a30c1474968488d525a2b43a896b164e9450b311d4a4d9068aea2ec36431c8929e345590cb17623a195290d52e653d410cb18691a962465ec6388929e4b49543451c9d8418c7102a08598830de21c9d9aa166948868368c150431929224554a39b227a514b694b3b5210ab1da1d49b8d506b1962ccd11511a28688e88e8c71a2484c1a8a2b26a925192948438ad0ea4345d8c71591424348348d3f) (br 49 (k 8 19 0x14529e6749295120451c468a31925fc439392962549109108930a4f4851aa5954116336e1cc3589728261450422497b0a65c871512825f93d31c564419410c23b46c89917225c2242b8731da20cab14610621c558892fc544aa8378ed5bca28d5172598b48b90992fc6a95931d491250c7604252ac84c8891662ad4b27a5b55107524a23aa899114653c598c72453f15117a156638c184e8bb17ac8889156c284a85d8b31465e8c753c28cc0925176124224b6861176275510a3176545412fd0d13d17612e4484a89732e28c910bd2e22243a8a68bb102929452522825345faaa5c8768b93543824dcbd1aa2045c992908a38c189519631c5689710e244c91021666a84a4391aa1962cc47922b883a891434a485c8ab17e10a2045194517e2b4204ab2ccd908e97e21c658bd224d1) (k 8 17 0x929473222445d9392e617a53c448b917629c23c53939252494bf43423c52cb18ab29c2fc398a3156c087d3444bd2113d0a7124284538fa14e2ec51c559292fc5ca1a13b2ec12c5e98314e1762aca351caaa421460ea2847d3457b09e8a72ec5f92f1371222fcaa8518a517e29cbb4844e830ca1172868ad0790910b24e87d15a6896611213a324918c12723b4a69452fc5645a4c79231aaa7876a8a978950ad12a3244e8a114a25d3d0ab0ab10e4e9a21a21e44184e97511217a2e459a4a1acc997e25476a1a1062ac3388714a12a2948911e12a324ed12e9098e14e1551556945531a0925354554429c5d93d192928751c1302768a10d51da4849b8d10c33241d46a93924ac185d82acd129ea5b1e948568871865cc1e4928891225f8c89892b26045cc5faaa5fd0d0c117a2e43a8a115a17e539a209524a418753062842d8470be30cc748d3f))))
(br 168 (br 56 (k 8 16 0x1aa5a45288a9922d65cc5f9632b2a389ea222aa21c619452e64f5411111aa514ac9a324a17e4a4a28d54749e85ad672b24f4c74fc5149f94f2726e4918a58b98b315652cc991b24662d8529ea083588712a51c254bb27265c65a3a1aa264aaa52868658d521a4a45584893f1564a45997e3244744745c8ea2fc4fcb98c71aa2e4ab1af13a94b161aa4544bd1d2ce5cc86aea688a393127a4bc4bd1b2761aa4945d97f11128251547252c58508871a54fc9893d25e28e4bd1b20d21) (br 63 (br 144 (k 6 11 0x11b17232cb588318e2ac534618a32ce61c4c49e8338bb2e2c5a965148d9375cc46cb59751aa494948bb2aa5cda3) (br 104 (k 6 11 0x165391924a4c69552fe2e25f46a92f27a4a464a3a17e24c298a32d62521aa4a58b10451c9793d2525551d292b181f8ab13d4744389318eb9873) (k 8 17 0x4c49c8ad92f59c9496b16b16733e5198729614294b461462e46a8b38ab2f641947296684c592958c24a294272bb96f2c69b9292fc194b18b91aa284ad08131a58ca5b0a9186a93722a4949897528259ca5ae62c69e8ca8812ca5c48e8b593923a4f56317d2c62ba5b4b1a6e2c6a2a46a48458bb28e5bcb584c947252b195b125262c887316310e254b5ab234a254439471965ac272ad9472365acc316514a0c632c2c932b1a5e1472d69197b2e656c49861d472d6316619732b62aaea2229e8d196b32e4f48d8bd93d196224b49472b64e49b95558c534b5911282b9ace2c644461cb58872c69195b524c70bf1861465e86a95922a2b2be85f8c75ac8d835a96a388da8a2ce46c5cca595958ca686a9590a314a35525147535234dc30a6f54b23648c9ba8214d2c6918928c32465554b4a455431d410c726eb996b56d0d))) (br 144 (k 6 12 0x9e89314e5cc2f48893d2ba684ca9552ea4bd6b09316651cb98928951049e8688910ce126648bb62caaa9629a28a535472e217a124528a294d51cb8b423253b) (br 134 (k 7 16 0x167236454559b328a58c46d251061a21aa224508d1236298518b30ea55a72296514d99594fc0a6294518a695951c2e2ba976555372d653cb194b1733122ecb59554fd2314b1253125345e8aa254365451325d45fcbc9912ce4945e8b888924aba8994e51d2b624a1b2129bd155274ae9650d12ba29c5e8d55645349c9632fd29) (k 8 19 0x25c4587513d11646c648812523545c8aa25e2842b43b937166284559762fc911b216315a48c831372cc2b4488d6274294494a68811564a49d9370d662c9d07b14a1acad8ab0e64497e2b62da56d2f21c284ba91129a4a858ca7a229e8b196b16330e5acaa97326e4a8a691b23a5cd451392ba5355b59cc715d0891b25f98d0aa254a28a2ab223ab393d16712614a1ac4e94512653d5927a6385089527a4a48e93b2961e45c8992cd3f1232b231c559670a34bc31c518bf192a28648a34a49e8a59670b3112979290675149e8c96840ea4e5792aa494564a29252fe5549e894a969f863ace8e823a2fc4894e224a317231c5742f87927a598638ab1461e4935d4d1))))) (k 8 18 0x2b42494f25264c508bf2b25548a89528a222564949734f4284a688123a5ac534a29592aa56d390b89152ba9799523a564a6a6e19221ca68b19812b2508b1a229eace1424bc408bb11247431c618b3156166a3843a5248c4c8ca9752845d46a959142224811752455d2f44e4a294d14d13a2e5671424a42555914512a2853d0d528a4dc4084095b4a44f44e4ad474b30d509528a60891091272c897a9f88e8769154e448d9113f2723883b9453024fcc8939284474811591022fd29434324769112aa4a521)))))
(br 145
(br 101
(k 8 14 0x2fc378c71191122b51d1192c2294b8a9254c5045e88cae22948ea5e29a17c3888711d4645f9255cc1525e94928229488a9e24210d1fcb8aea4bca48569531420f624da12926393f4dc59431d2f2ae43423c9f8a74dc4dc2948e95527e1322850d1c42b45f8990c70ee694909450ea4dd2f1fd5112f15a5d464921464ed0a89432a6435310fe2422ec2144caaa4e43a9514dc17a5185f9431fd254a428ca08c92365bc5f96318b32e1ad2f13e1c4a78768752b2504a48991371763450d46515)
(br 155 (br 151 (k 6 11 0x23a15a30cb797a4646885bcbd1a28a8638a93b45d85d92113a6dc498d60fa51cb6943262286544a296b29e55d490d90c6474474bd48450c3d9a21762648a89d31cbf) (br 144 (k 8 15 0x574a29712aa2fa5256115d28a464aa97129c564318790ca5f438941312124b097e15e3045e8a70a53461ac608a105e9522348c94e1825f97611624c5d8b887527e2ec4986b17a5785e87f284c9053a8633ab896d474ed0a5232234a08ed1420a496e234bd276538bf16f14a3b4509922825e555143146294aaa3a6c8324a914a0c62869d8c72ec146458b7364344b985f86b0ec5bcc591b2fe0d65cd7b22c5ccb885d97aa994ea38508a918b286648a890d3542ec3a8b70d10c631c5fa8615e29d6155529) (k 8 18 0x2dc4c88b0911524745284688125218ca892515e5da1a2722949286c91a07d21a8a93112521a9496e5b4294a92f425445863252454474a49766384e915232364d1171171554292434bb14222c618bd3b42f43e90d1424751510d3642dc3d88d0bb2a622cad0ea4742246a87523247448a1a23a2b4488c12a4a714922a434578c114e478a88910fa2a4d28a72da5e47682789115e29d4326212a50c244548988f65d85da2a6383e86b16e0fa8a8a715222a638bb5242e45788a9222a45d91d434bf0bb1951326a91d22a1725245090d143292244bc87d21a5f8a08a498b21aa88ee1762723988b15a05322a62cb71dd5305fa8edb97a28654c116254299452e21165c55329c49a8e54946ba8b894310d17ad18a70ae2bc18c4aaa64fc12c1391e4b189554c5f94e1ad4711e0c58af5445e4bba869285386b1826a89caaa9485b8bb23a0411121ad510ad17ea197a14a24cd136559))) (br 71 (k 5 8 0xd12b2544648c318e1165fc35886a5218e8a97e17229c6082193b2fc4842744497e948518d14554f) (br 161 (br 83 (k 8 14 0xb72fc21c54555584688688bf1aa9488689f17315a27c8d1a2928768a3322354b08bf971484aca3213e1cc5184889f2344a8d11062828c8528b91223544f8c117a768a913f17e3449ca52ab89090d27e5544f8bf0b9276574b88b71a24fc4ca322ea15c4a9551222f8ad0ad2aa5c43a8a124a2342e43c8d911a4f906a785d8570f217c358d10761aa46cae81da1a3452505f24a2b46ac7f15203313c548d10ed8f0358d116f2e298a422549f0ad2b22a4869210890ca1d4209292ec2d85f54d47) (br 95 (k 8 18 0xae9210d62e45796f08d2de2b86717628c5b85da4a2aa64c2f89917a19c98835a4ac788e8ed09d11a5da5e10d2ec5e8730bb21a4944347363d4f0af1763b42955107f252c581f2362dc4a52505297115e5d85ccbbb264c42fac24a48db1e2aa2b4a389ca523b41b25792963d570af0bb0e6d1a9e2785d86b17a534448d931a1b22ed5511b21a474a2a324a42f42244ea522ed2508923a274b74fc274514b92324c432e51cb88ae13a17b264a4928a689115a4a44a8a914d0be144948a93244747688c89515a4953f252438548951fc529761ccc7) (k 7 15 0x4c8891b22050d2345846a94f1b251c4a45c8d914227e1845c8a12ecaf08d2522e49f0a12522e44f87f1da638a39772de2e45284730c27c3b44f92d51d310af0ea3645bc9f10d28a9fa329085785789d1426c8ca97f2ec2b4578c306a21c63a4a29e4351956464cc397f0172ee1d8c998705e10d4f0e617aab88697f0bd55d7b08c8909192e45e8d617a0ecbb4fca3054a7e31ca78bd23a5c4a396f0c71454c48e9473b52f))) (k 8 17 0x2ec544c488e254689970bd2da5642ed3f2344842545e8ea2ecb70b293b1324a5511892ba28ca98a8a425ba621552e21e4a388b15a27cb74943b44c9151b234460a3210e2f44c88e95529ea882428e94f2c6554a59da2fe5f4a8976548a895729e2f4a38851321fc8aa821521fc8a89f8a953d2909514a1ec4846ca3a53cb71214b44344c96329231e2144c92914f24221cbb2a4388a392921a254b74c44c4a488d2ae344388aa90d4fc2445d89f8d15543892f262a78b09970a3292b994f26214629c5294f434b74943645b91515e2b45189890d0f62dc430ad29c2a43487b2422bc5188d21a5d88e965262504648989411313164a8b93b49286893b4557f464bf)))))
(br 151 (k 7 13 0xa52523b4a086b0ab4c42ac24a3226210e568a515e64949063906464b18d10d65c83f8871861261c44d8a92725086b05b51518624cad15298854a32524cb0688bd1acb18d918622a1f4448731868c86c8573261cc35a625f8688c91da1cc6c8548ad1dc1dc6583b8d124c5fac628e1965e8c730d37) (br 95 (k 8 15 0x3889b1524a44e92521a21a4c4928af99b29c5494113ab99194fcb186087b0b2444274a913643465cad8bd494b1a8e19623c434688a91692be94a7e28e3644d8c913a12d6716731c4f4928af89910224a6cace68c4a4af98e3243645295f4fc8313f14e2993b50c4f45251510d50459cc18a74ec9f8928bd21a29cd399b2d657c8c90626e57cc792915f4fd431cc11a8693108d26456c389192bc244af95b27e444b916e324948868af1924645ba2a2b452852941274c3) (br 144 (k 8 17 0x17a51ca984389343464ca9a4a4649893b0631822a45588ea7e4c4a089f8a92ce638a991d0c118e2a56723c5b8488a89562dc508af1412be4c4c926c27a59d4710d474a08648952824d8aa91e6c89284b2be4ec5041d8c1ace1cc9daf60e62bc5b8bd2ce10d530ed12254d3f29d4315117a30c649451b24f459cbc9451451865e4515613b4524aaa7a8e89295d2a24f43b86b35629d3b09b19231c18c5b8c90c936453a8630d474dc26c539962f65a46394519661529) (k 8 16 0x324639552c623256cb18c126230d390c324a32d1d22a54c32d3b22231a5546487696f29a50c61a3a16e4345e8c728630d470e618e66cb890d2c655488a620d650c6c94719629d3b10d2aa3245e8a10d914e2f461a8e21a514a6a3a1da31ca3a7654c8886c8a722250d315d49525214e50c17a2a4cb0ee5541cca74ec19231d4347431d110c119619630c19629c528b75dd43474ad96b2a618d30e5dd4316e474a99394a432c1c8c74453f0ab2aa316554b38c1126538c316e17a29c6889505d2aa5044a8a717aa996750d470c91a2282282b59a724c524cb94128e2ba69c9358c2745095b156504a393b17a32cc34dd3d)))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 139 closedC2_1 (br 137 closedC2_2 closedC2_3))
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 118), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 115))
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 238 (Nat.lor rootC3.1 (Nat.shiftLeft 1 140), rootC3.2) :=
(br 139
(br 98 (k 7 17 0x548993824344a91d10e654468a48e32aeb382a4b32c69784c92f17248c52c8ea722962cc9f8952ba5657115d2ca2e455cb295923a4dd2f0c725e4fc5790e255612445fc5c8968b710e1e45d8af1922e4bea764dc8993f0e316e2e459a7a435311130ba32c3c88924635c2348f12f0f25d8e318e2dc4f4b313d0f64bccd95235521) (br 106 (k 7 13 0xb688d276a588996717152d2d0c9172a688791311a324638134412e4594a689d9922cc44c9d91f2e463ae21764fc8f93b166276a495718ec09021922ac5d89784d2e4710831662e425464a5e16e2ec5c84c96f1725f53f26e89a6229a2a4b494911a2b521) (k 8 18 0x4489116e2464c46c92d25652c534659362349d89889f11e204ad11d13e5588e8512dcc9121122276474c915e548558bb16e3022749d92d1362425fcab1212dcc913215613e578908ab23a6045b85b8ee4a85b9322cc32c6485d89b20438959274856144ac9c91d1060e2264ab961292568811220f2264489962ba4e44e446ae24f460c9da422042ac9132424c478ab12232c2acc921a6c85493b12e38c4f4909232964ec6b9562764f44f5212bc38c9b8c192b4ec2ccd92921022a4d72ec26c57824d3713e568891326589b8d91ae4f44bd2121a5b90a1761c42b88f1222bc5588125e1564c8b315d2564e45349793b484ad1d57517210255c2048d292364558991962c22e4a58793024eca493a0ab1b2248b706a1225489925427c5788916e244558bb12b16e5493d21565)))
(br 145
(br 144 (k 7 13 0x2ac468bf1462bc282c19792da534a48b694d2924a93b0c90f229a4589f1024ec752b426e35caf292156324952765485394918e25e324a095228c28cb595f262584248518d7224a48af9372a50d2766289b8d70c557c2549d89d98ea692b09f18e2544293b324d5) (br 99 (k 7 13 0x9d88325650c154a715632c2b4468ab1c4408910bb2ae1ec378ab93f0f6524378d22ac6585688714e2725240dc3187e1351f1968a8c52fc4f8568cb13e24c27462b5a2544dca19762ae2a46589f1769582b4991720ca2b44a8c5172b094152432c499574fd2f) (br 134 (k 8 16 0x47cab94109129c18caf2622a2524b284c863314b91b213115e628811b2658a68d51566546b97932e53cb29712ec314bb8b930c2a21d45d8d92e42444fcbb3142ec4f996282282548a783b89f4fc6c8a725650cb909932c53c6c8cb13e5d946c18ab8d711a50457430941614264549572545c85513f2ba1a4428418694c48f88d186628a192b454bf0cb1863145f8bb23a196264a78772ba47d2b5d4534535512625041b22455123a5242ee2bd51186474bf5d537) (k 8 17 0xb28b2abe2a49d91f15d17e274898b08ad10e4a8a88a32ba548618e31521aa50cb927d571411026748f88f8c52623555710e1b24f94e1152c2594be8651aa5c84f842946548bb35c2a4254a74dc29c5d89b88714e459410bb1865049f0ad13a214a58ab10e4dc38c9ba861f4478950952825f89d94d156754369721264dc5c8872c22baa0861314a952444c3246189927c1021c48e9921461c4a097e5488d8ae8a95dc2a4a726e1924bcae9890a91021854d186475852542e45692b11629c5d8bb84f9922ec53895186a585d9571574ac579434bc504c0a266a8538478e30853244bc992a4214458e32964bd1d3153f))))
(br 137 (k 7 14 0x15238c6a93f2620ea26c568b91aa3152b1212d632c9f9572ee4f89098f122264548b92ae0b99521e4324878d746c398e3484b72caa685b86b8a09aa2e45f895262315572a21666546299616656d2d1b22be27c599672b2264988584b793e658af8b91aa5844dcd395f10ed987b55c2e44e88d19257cd94ad2f) (br 149 (br 157 (k 8 15 0xe621c719311662824c4a79590a91664c5a72dc69c9789786b14e32d5f29e638be96f2c65fc53cb9862879122ce90f5d58716f286b385c8812621aa204244950c7122268b36b45c4228810ca2a25d4ac99243d8155c5f4718b91aa59455c3c89113a254b788115729eb8a62091176598979c14c44a84a8911923545b17132d51059922286a8ab20b95446a8a32b2a4a2a28661caf93f17f33a3146a92f55c2a2c38b726ea496713f2a2614b0a828e8c185f8c32cc2ec9509930656c9c8e21762e4c195b0abace2cd6520438cb89611912ae2046197e98859ab20e328c598a74852d) (k 8 21 0x594a48634c32de408910d9544324a893f12d1c44884b96718e29259d1f0c72ce2a231d7f4fcc360c50cad96718e18e4e4c391b4fc5d48d84488717e228568c50d72a4b793710215a2a469172a485684e8bf15a4dcc318a6584f8810c313a2044f8c6144614a58b91463a8653655f5042444095d0d52de2b4628790e62e44b92110212e204d75242e48a9b216730c5fa3e32c2048d9150952423545053909a1e51f19609f32c9095923eca8ea55c2446186116708910a3248f9213545249d28c50c574a1aca584a891a23e13627cb1b822ae23e484d50ad1aa2149d28da70cb18e3544fccc97d2b6184354ad912a491f654871590b317e28ccb1630b32c61eda755c31c5c8a314b32615cad9372de598cb28604d30ec1ac2a4859a3e4c8b793923a50490827c249675042746a8c51864dd492ae428a896110a5946489d2422fc2b45192a6c82ecd718a50ccb57d2f)) (br 135 (k 7 15 0xbf25e0a22b4d917216e1ec428d708f1c62e4b898a5484a91b1aa4dc2fc518c335a26e29c59a5a9d8244caac22dc8d84ecb48811662dc9787746cad04711e2548d8b729e27ca91c625e4ec4bca93554d48427cab8b70915342dca8a6e4850d) (k 8 17 0x1321c6548ad2422424a8354a6a426548a9653242a4598bf2e43244fc6392208e32c568d5484988614628d54842ce52c8aa722750d16522a63a8218e1aa2aca48811b232456ad68e9860d52ca30cd39415349e94f2b25fc31cb494311d0c25f4ad272a485f9411672922cc9ca9616f17e634c1a826554d2b24c53f0a917e32c6c8751aa342254c90751862553d18a90a7629e5643c8a935a504534a19ad5746b54932e5ac26e31cc91ae90a5e26e16c4e49ea9e0910915d53b306272afa9a2762ca5854d2b65452f08723e504658a093722a53c50462b5a2552f5745843553b13b19660c648d74bc9ea7e08d16e1249e8c71aa18e15e618b75345d44a8a78a7afe9e8cb4ec2dc57a5e648534c927a276bf92f0b30f23647518e25e3646496d2ba50c9b93d2542a4b49aa568979ae90821d751ae484a0a1a8d89f))))))
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 238 (Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1 (Nat.shiftLeft 1 161), (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2) :=
(br 85
(br 141 (k 7 15 0xa689b29e31c8f88ea7217a4ec8a94d574a986b852a824ec15e635610fe8e95b0b31b2675470d910a2bcad852a8e2850d0bd1823245394d2ee5144dcbb88728a4a4a68c930cbf8d714d51d1f0c31aa98a4223e534c1844975282534b09ad32aa391d1412fe594cb8a71ae282654aaa8e2766854f57412a1fc9c96e5dc4746c8a52aa254b2a8ea98aa8c330e534b49294fd3d) (br 77 (k 0 0 0x0) (br 91 (k 0 0 0x0) (br 145 (k 8 17 0x14e30c568d7151102638c917a14131638d1f10a1064741328e81f8af10a2a48322c2048a8c78d95448e85d94123a9b8c6868868c18c911510aa088a30cbd0a7102214318a91ae2f53f10d1651161f4438952ee1fc408c932a5e98e5f8648d91aa22c618bd17e1aa5385c45d9865046a8b7a3a51c6105f94e31c504a895d0fa31d730a50c65d4d92342a2b09472f24746c8a39515255317b13f2ee4389b8852fc2145088723c5fc2f8bd11a538c743430c5f8951aa0fe38a284a0a924ed3708d17e5384f8852f60dc9490e7184dcafa8a15e6aa6290898850a3e38cbb8bf03517e14247c4f91a2e4a713135c2f44f8a717eab86352c2ec648869b70be4ecbf17b47c21a5f8a90bf47c572a617e5244f8bd55cbb93f0bd23e30c448ad26223c870c917e1029089f35ca3) (k 8 16 0x6fc868bd0ae2545dc94a4252c434648bd0650763245e91617a2fd3f1211922f42f53f17ec390e282474949ae252504438a691d2822cc458bd1063a98e27e2f49094d17f142535870472962fcbba6e55c12a2cc9088322cc730c5049c815cb910e25238c8e99127263cbf1828689694917e5644a90d0954dc9497a1821c4548e31322342b8969491426049514e598a0a7a0ae2847188d1866d4868c096b166234488a11823a85e92a292084228c314e2fca52521926aa420aa4744688714a2549e92109911210e458908a510e254bd1d4c751c19cdb94726e12a51c5497a28c5344dc3558d17f2b6a294d27a5689b9ad2ee534529291aaa38638a92ee64a4228263c6a97f28e594b195523a28c549395253b)))))
(br 91
(br 137
(k 7 14 0x2e45f92127a4345153110f46c4b53713d12121a9891b26eb685f93f10f4848691b27ac18648bb18311b21a5c46b9b127a2ed5f4846aca98bb4dc2cc868bb2ae98a8208b324518bb13e29e27cb30d509b30667c9f08b152224d709b2ec61c5fa9e1ae225374840c110a2845eabe53ca593e2ed0d4a4224398d721e4dc5d86b90f54c5149b9532c659cb30ad2a24c46b9634fd2f)
(br 141 (k 8 15 0x9d8714e4a691d0c91ae1663f8a921e12a2cd730e326e5ccaf01d94726c448a721a28429c50966294d91372ee2625049494729c294608a12ccbd0790c618218c548c918e719314ed211391c62568e95329a4c49d89881f1c65389d80f89b57c95b0e1664ec9598327eb980c69d95f4844d8c34dd670b30732565e83986f4ec294b495536453c9d86f6bcb28a68aa8bd272a79673064ed7313b12a2845484ec53aa6598a9951182284254b31ae5e92b43d3d) (br 87 (k 0 0 0x0) (br 135 (k 7 14 0x8e9531521360ea304224950da2a45994e18cb6a4225a0cca58b312a35c5f89089514230444a5e5e8458bd2ae4bc5bc3f92f14629cb30a113e47459a8a0bd1129794d2e454a7a2a6574a48aba3a5349ca1a1163049085b1761164846a8e619c354b793d172598274c18b95842ed451ac514619872fc2cc509610d62ec4f8b796d2765742a4609972a22845d89f5149d0d927a4ec6b9722ca61ccb8d72a26aa5e4352b) (br 165 (k 5 10 0x13e354868b2a8256465c8e8d52ae5849ea5229e35cbf93f2e2594ac99760c6746a89d1725952f) (br 185 (k 6 14 0x3063648e93b1612a25d4ac91d1aa31c9ea42066474b3993316554b2a5a18e4f4a08d514127a60ca39653169695d10d17e51c9d8c32bab79392c6af829c4f55f15151d1d17aab93f) (br 175 (br 179 (k 4 7 0x35496915272574504c192f2761461fd5361c4bd3f) (k 8 17 0x584a09872524fc5548e8c72de5749c8c1282435751290d2114628bd2822a48e8e312a2828697e2524343888a9496b49c8c13121828e941564504d099705a4ecc19471412c25b52912a15263a42242574ab81708e32e142564438fe2ecd70871162e44c8ad1531834f44729c314608a511a2b4bf0bd13e2e4b089496130ec18d5095172354c3a7662c1d43f8d723a4bc90aa65188a92911d4f43046aa420ae31c4a93b06d12c6b07311a274508bb1466b8a60e625255cb08c15645752f242115274568a512a5f9861425649e8bf18327a4a9c6248a388a8a1272ba8c111d2e2184b28c12fc9888e8c1a5a4c4a48d54844ec989492ca4fcb19754bc7d0991462de594d517251c2645e8c5152948528a90a92e42a49d12a2ca45451a1a5f8c38b917e27465c6289f1aa454aaa520ad15215c4e97e4fd611412ca4746ca1a358948969721cc4f4948b928e4f890a1a21a4a93613e4f41883f09a4a45490d38c63)) (k 7 15 0x16f2a64fc4a52f11514125a2aa4b5470674ed4f1532ce4f494aae12d4848689513618c0c4238c7166434e316d25a1e44aa9e2aaab8b629235428c6b93d5546d4a991d22a9689d9292a6ab8de4fc5d4628d92925749ea5ec384e8d917a60c9484544c8b313a4a4d95542cc5ca5a25a2ca9da9e2ca2526c92d17a4355727e4bcbf))))))))
(br 97
(br 99 (k 7 19 0xaf89d1162cc22c7108e524418528b313a2552d0bb12229227c968a548497a4616623d1b0872762cca385b30e11c474ac88b0c6419371212564dd2f11525e4888f246534204648690c22445992a1662545c93a16623ca547c21c8f83c92a1943a94512f28e61ca885c90654c9193e294bd) (br 155 (k 7 17 0xdf92f1410662943f8b90c65ac4349096b11c5f9160dc28451d2127252c978bf2cc304a59214fc4749691f17217e4b56929a2725248e92d17225ab494d1fc2f4a690d17e28e59c4589d09d17c238e31fc5d88f5ac23c5d8b34ec56490847b3e59d530bd9664ec5da5e87829432c6483711a434af17615a4787f17a908bf25e9189f90d04128a276a0856a462da8e8a08bd21aa389d94736e4fd5f4851b) (br 171 (k 6 11 0x54c4387914a10e10e718cb2ce4f85f8ad14212a27c518bf21c8b11f2469f8a388b31e4fca990f2cc14a2fc5e8911729588f1662564398a09528cc389f16643c28c4f8a112a24647d3f21c8d) (br 179 (k 6 13 0x7188113e2f4868a113a28c11ccb8e319c2fc3384715d57c9693151ca98a395311d2b2534b98ad2a67194921a0ce95a1e0fe19c878a5166262a69772a64ec38c8e9391391c65355f51d1b) (br 67 (k 8 15 0x112518bf1421224fc4284495e3241a49193b10a2ec4ea563645092a1822844a8bf06d07618caf43446ca28af146284bd0a12621fc718468a317f4fd2b14d0b64746c8a493d25a478bd43c5a4469290fe5bc5da5e4f84e850a1a09a214d5252262524868cb97f27c2f83c8bb1aa4a48689f13a959062824ecb990f0be27215e9089d2b28680b85f13a28423a567188694913a14246d2b2528f82f4ad252274bf51c2745094717e2422fce31464bc2b47192108f10627891a7e8f8bf88f17a4fc8f93d46d77) (k 8 20 0x1aa4b49896d2c25449d9152aa2b232e4c52127a2525945740f8752f4a487f0bd2921fc071ac9693b1c6af8268bd15a2945997e0d227c5e87f21a2749481c446a424bc830bd12a4341a49d14a2bcbf0bf38ca9a462de20c4f93927a21a01ccb85b0be2fce343c2421e49ea562bcdb8908832ba5948693b15e4acb316527671a3621e4b49183b23638c38c8d9552b25952b47c5cca096127a47457c86aba5bc594b79410e2644319952524ed5110a4b4354b2a6212a2cc5f8ba8bf2a217c968c68a89483f8b363c4552b0b9102274719168f89e8e321a8788f8a51c62bc4189f29a09f20c71a420a34a4418952be4ec2797e9188f85f27611647c378e32945782f86f2cc4ea362b8629310e34f48a9590ad17a2cc5293b2fc244a48810ca2745c8bd21a878578ad14a2f417c5f85f94a90a4614d21eb09294bc18c5e87518a2945949d8e315e4ad3d46c67))))))
(br 79
(br 137 (k 7 16 0x9689b15a5fcbb90d262504b79571552425bcb58634a44fc2a4578432de2f55748c584b18bd2ee48c87a5e32629a9f96b0cb1662f55725e43c570cb0a15bcab8a092d0feae8a916f29a60d3f0a131e32c3f92d1412525ea421292f44fc979292e4578a0921252e19062824a465a960ae17a2e4a58fe55d2335c2ec528ad25e28a4fc97ace2cc67) (br 135 (k 6 14 0x2a62ccb295717a4b4a395d0b31727194921a0962a4468b90bd29e2e4a390623c2b45c9c6918908950b905a2658708d21c51851aae958a98c392133a4f46c9494ad2f) (br 145 (k 8 20 0x1222bc648bd10219638c6b87128e18cabaa618e4684a46a8ad29e38d4714e35c38c2ec5e8e351cbc8538d76142be38d9551432c9588f2944a4319aa25832ce303f2ee1425dc658e307ea79292f661c2f42a8d52a4a7175182354638bb0c925271a8e17a32cc399f3261aa5d54f2a25dc9f94735d5305686b364478a71aa2bc6391a908b904b1c61ac38c5c8d52a4468cb0cb14e1c62582a91a17f4ac65a7e438d707511238c578c917a32d5752c23c6582b88f2be64cab87f21c214968bd15e2524b45c8571aa2bc6b51cbb81fc6c99332c448750651924c4b91522bcd728c514cb96f0c91b22f54718e28e2a4d705e9212dea394f18e32c32c638af17a5acd74c52f) (k 8 19 0x17f0d729661c6a96f2ce5849e8e306c1c66594925a364331461222a4569211825bc868671ae318648650e665c324e32ae35c4b13d1465fc60ca72aa27252c8e93d242b38d7167302354b295518d2ca32db331d410c09612aac388b1c632c318c08a917a6b89c93f2de6747198e55d2915525a2422e4638bd1155846048e98d27a4c58b25a4a4454a48608e3316ae92d67c4849e8e3172b789e8e3146ababe27a4a4a09492ae4b4718d50aeaaa55c96b264c4284bfa2ac3a8e0bd1b265c5c9425946389face524a08658d717219d4b4bc544718598bd17628c7f09b32e08cc78de13665c5b0a32ce18c484a09292ce2da9e22aab92f0631aa2a49489497a2e42924d8e3196638608c70d703e4d8470ae5bcc38e312a2ec2549e9871cca72aeaf8c39492ae4a4378bd19615c978b36bd53))))
(br 67
(br 151 (k 7 19 0x4d9450922948f83d2d235c6a8791225bc294bb17e15a6085287d2261ae59c608bb192a28b293b23e2bc899aa10635cb38b287d48c5091315e47c9d13b2be5349fa525486489d10f2262bc8f9aa4a8308419465a42ec2b44087d106518af1822a4204a151428c65895a3e44d292f42be6b88d0bf26217a35d930ea2352325a0f22745284e8a51d41f4e3a762a51f14110626c198cb59cc7) (br 157 (k 8 17 0x17111a354549212522f45fce398e5844749e89eac2595670c515a61c718908a90d561c30435ae65d8a317a0ba2ecbf95f2ce0cc4597331c1a4ae8bd2aa4b44b4b29c65fa8e1822ce14e5f8a31968e896aca2aa6bcd555c484639312ca2fcbb84a8c71c62a231c5242bc53a42718a3474988ae8e333e524b0831c469c6ba8a3594bba8e1650962f46591d0e31961cc5bc9514528d754ad5748c2526b46a9a331e908518d528a32c25465aaa58d2b17a2c619c6491d0fa2aa2fc4a8990ce18c528b648c1ccb78670c648dc72fe6385f8af146484475292e62aa6aa8e1c629a90aee8f8bb9472ce57c47c6595d2f45fc9892128e2f4174b9a3e63a3617e176554a888d27a2fd2b292292a38bd0bf1464f45e91d55d0f) (br 145 (k 8 19 0x52c2fd131761c6294a08d71462ed490d711f2a255c6b97e2842eca88a118a518a495114e2b48f9290850d2264c091d08d28a568a755c968cb1462948b0350c22342ec3085d861196b0902274954ac254ba95d2ee1c68e8bb94a32a5d49f9452be18a508d923454452929505210a88852a45049091a1062bca50a114e2bc2bc528a330e3198a0a92bc508508a932e4698217e2bc18c908511421c4408bf294cb09510232c6c976868608bb1522942ec5292118422c26895234c70a90c221e60498a1a14ea28c70891523045088a46c21a348a35dc31c314228a5146484baa8e25231d57504bd) (k 8 17 0x259870c65bcae92130613a60c71a92182508ac95d27a594bd1b52525b48e90d1aa5954104694123a3541aa3c8060ba4343c9060cd83146b99551b52ca4552d0992825cca68908a308e2bcb99396d42ea594ab9554ac294d29751829ca1a1923043052b19331cd50bf10629a9093d25694a3e2d22bc484bd89b15e319670628bd2824e4458531c65389b06331c94abe08638cd997b13618c3145d4ad1aa2544c89d14a2f4c761d1b05f94947c8d8bd0a92362944a8d917a5948ea7a4b50f))))
(br 145 (br 83 (k 0 0 0x0) (br 165 (k 0 0 0x0) (br 49 (k 8 17 0x152214648bd05693a3385c8b68bd70c7f14a15c4344e8b921e15a29487a3e0ad0bc5283e1bf10a2a4db99f326b795f10d2a24a45caf62b90612121a14a71af61823245e8b925e339530ae578578868b92522742b49786c86715e5f9975ec831c65d8484948a92ba5244e8b921a5f894a3e14a1761bd7b15e00fb0661d2b58412c5d8bd4a45944890d0ae4bc549722395328c274528398ae0dc3648f8ad11e38c23c5717e0dc3395e09123a5286f21a1fc5e92f32c2546c8cb15e2f4bb4dc4fca895317617e3145d8d511f0fe5449486f2a45ca5617e1a46288312223c968af1521026aa4228e1cc5d95312a0de254328a9132578cb2f4d705e8452a4528658a5172c485ca8247407e51426a3e4349f91a29232c5e89d9521164345d9472952109d23e2343a83a91d23e3f8734bcc7) (k 7 14 0x8323e22c428d70991ae4b4b917a0925443993f2ae5284589117a2e4978830bd2a25489d31c508978bd09d142bd85e97335c9f8c70e318e2fc31ca91fc2a48f2ec44c478bf17620c35ca132c0dc2b8d71aa26412a20c4594a35c5e98a0ae254628830b62ec6b91a5785f88d15e15e5c8948852a4488978bf2424342ec2788b2145785c8bf1762395351ca3)))) (k 6 12 0x2fc899532be2924850f1360c91662fc9b23e32c5ea5617e2425952b2a643d470cb17a1fc5d8578964ec26c5f8c12422422849d91321ebd8b0996598968892264ed534dc9f8c7)))))))
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 238 (Nat.lor ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).1 (Nat.shiftLeft 1 98), ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).2) :=
(br 145
(br 137 (k 7 16 0x43c32c5fa562825146495f2a24848792f0a32829589094b2be624a8a7e256304578c91551922bccb0bd2623eaae2aa5449793f146bb90e08f17a24ca51922825449882b8a9324aa95e2562f45297e1525c4d599d2520de24cbd2ed3708d1464fc958cb17e092284658bf1322e4bd13f0d517a448bb0bb1465f850a56548648991522849535c38c478a50489125cc9895e26e2f4988652ed17) (br 155 (k 8 19 0x1613425e4c496d2aa142a488d15312635c4687722e0f2234499174ec584bd19618d28a8e97f28e2f46b9122c21aca39171262f4a799222e51c5d90d30451c6b85b43a8933124a9452824349497630422c4997a5085788b11e1222ec3b8e324c3e84796d15e35cc90bb06a23635d610d6214bd2a4254958af1162245089117328a4748d97f2ea1c44348e92a1e4cb11d09a524448a123ca50a511a0a11526b8652364749329d2104793f1160c622cbd2a41ec3f88f1752721c489294538c10a514e304428318c10d623c23ca5262cf88b26412a528c930cbf11d1422a412a474508b9076528a92ec2f4ce91f1765f83585ea92484a98cb2bd2f) (br 152 (k 7 14 0x2c232c5095729229e30cb78871dc514a492d0a755c4b4ab8af12657cd71960f6504b89292ba8f94f2f451ca78d525431c538d7117324a386f0a11462145397a17a12623c5095e28c538c11ec4b4a394522e6a8c348426447ca7953196518b915e32a2f45089915e46c9518e978a292917a29c4592f0771ae2bc9088f12a648c71822ecbf) (br 134 (k 8 18 0x1652ae5ccdb9492f60c629ea0a7e27e5fc4398728e27eaba3e0d65385089932c58c879732be0f653ccb89fa8ebfa5628214128a30cbd4ac30ccb13f17663ca48cb32e1fc4987738ca78388c12e218ca28c323a5042f6a091d67410aa08991aa5146089532258d1f1412be515495fc574a297133e24c8e949282ab8a28584a495728c5849557428cc35ad4b0d729e144a48624548a117aa79495042f5290b88b69615fcbd4ac3045092b0c147461861abe65a4214a0891ae5e8850ba548792a262452ca48a58bd544cf9912524c8b08570d61ec8e86329229c468bb304bf14b0c62fc5d8c31612e2214a290f14e53c65a4257575) (br 143 (k 7 17 0x2fc504978912a4608a7172252122b69a52f428c458b92962ae4e4a923a2445385c8a90a92da62461b0e32c6b89c84b0ee20c4588d172244c714ea0852d292764bc32d4128429c4197511652c6a88d1722843792f3052b0490f222c478e312a2a45746386114251cab96d10aa085f87d18e22cc15241725497b05e32c4e4bd97a172b88950a91472d621cab86f5046097e10e2f44aa969f8a48cb92b52d17) (k 8 20 0x910ca2944c89515218643ce30c31761943f8872522e42a44c8871422e46b0a50c2234239210de30ce30a488525a7185288715215cc4a525fa8e2525445286517a1cc6186a9971495d4a29290e625e4a4a88ae10ca58cb17e21c15c4a88751ca30c31c61465d4d697e15c65916ab83988d0de2a4438a48b90ea1ec4688728c5f9ae11a284284951163051707325e1ec488bb0bb09e2642245d90e658e317e04b12f1dc2990e2440f61e43f97a1dc830d517a244bb2a45c98e0b652c105412421521e44a921284484c118f30a304d28a387954448494b12a7850989342104b892d18252d570bd14215c4a8a921ca7))))))
(br 139
(br 89 (k 7 13 0x25e4dc458b927a2a42344293b0b95c4658e21374744dd2f11d2724ec468bd11d2764bc5d8bd6453d24456c9b85e8b94f53108b0922924c47190a11d1aa2ecb08e220ca90750e21fc1fc418ae2f4429224a825c194712649e8a913d29648a2625e4745848d99615c468470932f4528a948432c5b8498b70cb1262dc3344cc1) (br 137 (k 7 15 0x2943a8c90468439426489e8c91aa4fc911065785086a9455d45c92b27e5fc4c9ae0e22645c8c12621fc4996e28a47c948a293726226c658af1ae36a1a2ec2844b4a593f4849790d09114a4dc47a7a27a9892a30232c6b8c91763124a50d2ea6c4c88b914526e214194994c448832444a52195212f44bc9485c9834f424c9b2562ca4fc9e95517a52c9b97625ca9) (br 113 (k 7 15 0xaa89319218221c9e8b90f24d89906d2be868a512e1322c2554612924f4214a113b1429092a1824849e81153d26e174a987912a0c2304488792649095212658423e4dc9309a488612945c98e12a594a488718e05521c649522342a4a29392922e49694a062174a48a4a421e45281fca50820cc6488d12248495152509761160b2434bd86912b0629e81291b27e21d1d244254228692846092119227e4dc484439924c4608a12eccb) (br 169 (k 8 16 0x1671762e42ec5ca7a2a45650d1632725c451cc12620f66644aa5a9b93b0d50f2324468b70661042e8990951766b85d88d132194549491724b49b12e958959831362bc2542b8c72ec6099618e12112a528971822f45099617c23c2156107b2843289135c08cc59730be25c6584d8b71822a46b98e21e2ec648528e22e632ca1182478648bb196294214910ba4e44c871195370951322845ba622ca4fca49811424c42844c56111226c95434930c7172284244878b916e31822ca11242445d8c916f176244af1822365099623c5fc4d88f56c136234c10b715235c4d93d1a125a564a5975236508f21aa46c5092a2365852f4ac254284930af2f45b86589b1422dd211492ae2922be26c4f5f52f4c45b4948cb1421122a45091b28e4fc952b6514a493143453) (br 73 (k 7 17 0x4343c8912622845b86b12e46c328a496b3162849695b23c21a4a4478af18e5489916e284d707921a5249e8a1182658d488d32e15e25c529b73529e87747c26c3293108e94a254608a92362844d86591e2dc2a4aa98916e35cc74f44844b87916e284478c115215c7709518e35c508b7235731210e23045b83c8bb2b63246b8af17a328a10a91421dd1f0d723e4fcad91b11f2b694a1ac189b8711421424684b23e4c563) (k 8 19 0xc723e02c448d727a1dc1dc9693632c32c8f94a27a1dc6591b2bc5088f9592925548686b8970be30a8fa9612a17a5089713625e63a5646c7b14718e4348f85e92f0ee14226ccb116254a38c74ac6f10d27e4f44493111e2b6638a113627a23c509ae23e9585799623e28e26d2b1bc4f45c89711e294658ae12d27a35d4b23632c958f6b98ad8ac92f29252c118950bd172554a292f31d2b0a12fe9885c8a51420fc37a3e17225ac60c9136658c71674345c49695510d1722a54b47c294488cb11a264458974ac26216e42a9214a2ec5c8c118e4c52d08f4ec8fac631957))))))
(br 137
(k 8 16 0xb289f89690d5dcb595722c21c498891370be5148687330628c8514a5e8959661324c4a084488b236908af9772625045da1a242554b59662ae3552b4a44a86b82853d29ec18224bd236214458b30d72aa968fe38c5546b8aa8fe38d4117625426c7193d2e212e61cbb95b2a24f56b12129e2ec9f8b34b457d3117746c19216c87a9e17a09c5490d4dc598cb842a7a2cc4d8e3192ab8878b32aa8da5249aa615e28cb69652f25d40d4248912ba9e92933a142214a789109157591093106184448a512214642a8210621c488a1145264214ae8914f42dc9f95d2fc9ba6213232c578710b94c4a088317624c4acc1122598948a31721225455316635412e28d41176244429a11822852b09314215ca88b927a9f95226e2fc594319ab2365a41243895f3426c48fa6e9e92d2552f)
(br 143
(br 157 (k 8 21 0x594a28a713d5fcc99472ea4bc38c9e91d2562723224749793d244c094a0f6538b92622ccc713923a55455491155604a28a11822fe52cae91b4c53f0a12f46446490f2ee304a3830c6a88d674c292b5d425443a364c4978bb8c32ea9e8878c92b65654548458c548af0baa8a24452cb99aa5180a6519527184c891152638438318c90ce04c5e8330a61cc4788b2fc508959211163045e99617e538af139142252458951472624e44897a3464f4ba9454845154928c7b11d196196379772962fcb193718e9784a8c90e306f28ca913714215c3b97315e29cbd1371526392609525e4749c92651c5c8a32cd7b) (br 97 (k 7 14 0x7727e0f25288d8a514621e2bc8d8a54a497a4208248451a8211e4fc8e89510d28222d2125e2f44f47192f12b474a094a09ca3a694cba1a2f4a39464884344393f1d44342497a17a23638d6d16728e38d2b2aaa08958351222bc39885092978a38e310e52c9793d0772152928456cac94711a244508a31c646c51c50a561424a9920f21845287f1220921d42f9464a44ac8b147434b911d2822565544792e1dc1dc27a5e2e4b3) (k 8 16 0x15e194638a10a1152254638f61bc31c3b8952924846b8c11521521dc4a92118e295931424983194b1322e4948a10b697b2ae9593914b1572969586f2e453cab94b514bd12a5189889317e1822e49898e1962fc4a8a918e3052b58c20c8e8a912b11a608988a91222f43794b29225493242598ca96927a46c2fcb9921326bd8cb93d2e629c4f0b5ae627a538be92928a5fa7e0161945e97317e2544ba562fa6ac959932fe14c2f80f9124f4c70bf12e2a463898ac64ac6308b1324c46086d12a4842546a8a90412da46cb9a1a242a495e0910fa5288d31ce306332e22443c648830a20da4886486d1aa29cb9864a422444d12b0de4295228425a4f50f2524583283da8a1149e9292f4a313d0c61944b94f17e4ac2e4c70970de2e4948a114b0de18ca285317e10e5145fb065e89528c28c9e8c117e4c56309497d17d4ac4bab658cb34bd47)))
(br 135 (br 134 (k 6 11 0x5248d8b894528e8e85cca896e60c618a5a6e51c8da7216651c719530b729e518bf2a22f4c0a520c62cc5e8c32724dd2b) (k 8 15 0x4b4948489523044ec429a13025149692912f2a21cc318b730246c598a754cbd0b327647496a920a723a9d88d93b1264384d88b17e2ccb70b32ce46c718a130d210b71365242457314251c244c31c628e654a493b14e2849509513b12611e184528b74746192d5244ec5b92928e4bc4d830d7328e4894925a909661862ccbf92d13246ca38509512c62fc618b34a41322444a96658c618bf0b34852f2f40c6264948bd11d1aa2361745ea4223c9e8894ec484a48bd4bc931c654a6e1761ac9b89516614e2345986b2e42421cc6b16629c609aa3061465f8bd1662ecc302aaa22a42e2909aa4389086a9662ba52d5717a2844eccd8a13122f48715717a2ccc34a44dc1a4429aa46c2ec428691822a21fc6096e484618912cc4dc6b8bb0ae5245c8b18d70a655ca491b106438a12a4514ae9652da4e44c99d0c326e54c59a9228a9489d949484bd4bd2b)) (br 141 (k 8 17 0x5991d18629e475651961215d4d28c74ec324aa8bea76594b391d1ae32c5b0a71ae5744ec24d2f28e638549532cc5042ccbf89353c488d71969092e2ca27e31c618b311d5954729e18327e5a4a0aca979062c66e4be96538a5dc6098927216e9f98310eb98488c910e38c9e8a993b4a4a08618b715e31c59c9d93916e59a5e1ae90a6223a504978a91862cc254978a928435ca38a70e62cc51cc313d54c4bc53841947166358538b718643afa095284438c70d629c5b95357cbd0528771162cc2856710e6189b14e6589f8b35cd2b1472d657c4854112127e1e4b38952a2b68504bd356658a39551512624a8c90b725e27a4a8bd262b385d0f22de5e4a894f27a2cc22c53a8e5fd214ec4ac8e8990f225416e6497f0ee2cc5e8c74ed734dc4dc638d715328a54495961474584a792b2be4dd47061a7e4dc4aca29212d24dd47262b38c79655d50d) (br 134 (k 7 17 0xbd10a518c717e2fa5ccbf85e9510f63554b4c4284318e31661c460a422961dc52cbe97a4e46d45f54b55d290c70c62cca99710ee4a45e85092917ab0939504304a295128e59490a3a2ae47428c2ecda86910abf95732e35c5f81b0912ea10450b0626228a4c55714271a8e58c871962ca2f4988d5147584909392ea122254254bd22420c3b83b8971965183b90e25422c4b88717a2543bac22a25f57528452ca38d52ea54c9c9292e4c3) (br 142 (k 8 16 0x594a99632c254451c538732a6ab8b98b9a7e2e628c54ac264cab85488312a31c34851ac255d4721c5984a56331255cb98a39492ae1c44c94627a54c730590412a2648429324a8609631c625c59c9931c2fc7188d13b2ca31c399325996e2ae54cb2845089182a489496552c524ab9612a61ed37163392594a29490b70e65941d9822a6624ac96d4848513b28a524af9530770fe18e4d8830f62ec4388911a24421c3187b2a4c11a41c46489912e28c598c132d2f091051912528128d525a1462ec488250e64285188532c950cb2ccc3) (br 148 (k 8 16 0x2a653cc78c7a8e5bc5157f27255c574c184c8a32cc639211210ee514be9715fc9c8af8dc89b0b29e94b55c504448a5312264bd0349325096e2ae2ba27a58c519591aaab96f27e9d8830a514214e52ca29551ae3062845e88e224a3106a390e1321e457d6d10654c2094111229458c3f86b1061061e43a9462ec439420892a66255d14a515210b90bf4ec1445f89b182ab8a11065486593b31c25c518a50c10752a2be93155c658bd0428bd264908c12dcb34bc2fc3b89714232c4845194a0d221c2c8750a52245c8550f24e44297a2ccc3) (k 7 13 0x29c529530c615225c5f9c62de5eca8a9e1c6a38718a313623438c4687189525c4d992276608a12dc4b4328bd18e35431ca2aea58431cb089688d4ed3f08311a09a6aabe4381a88d27a2cca995f14937aa38cf97b14a2f69f95f0a1292a38b3584c30b70d1ade57cad9861942f4c71462dea98598a92be182a49aa186584a994931e52d4517515231cb08c110e16631c43b3a51430d8f5b52f))))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_4 : ClosedState 238 (Nat.lor (((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).1, Nat.lor ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).2 (Nat.shiftLeft 1 98)).1 (Nat.shiftLeft 1 91), (((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).1, Nat.lor ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).2 (Nat.shiftLeft 1 98)).2) :=
(br 137
(br 139 (br 155 (k 7 11 0x2545292f26212a3549892f0a11321d4529d31cc22c4a8bd1720aa35424d3165c4cb4e25665c908c12aa44a5a0894b46090d2625341ed792561ae2e4b49211823253d5cc4844f49796925a4357509713a234bc93d12b17696a8a17618c458b3294d9) (br 165 (k 6 14 0x5c4b182ed712e658d652aa2ae35caa9454a42e46a8bb2ea6142ecbaa8a55463cc48d528a554cba5255d2b09d1722f53f16119714a5c9554f44b4b290d24c4a521) (k 8 18 0x484968969832ea48494a8a1312cabd9454f44b4b08b292d13630456a9a0e66dc498c94f52f13d02e0e622cc59971761762983b07c2ecb099711c71a7e0e625e5549e93f60c49aae25255d2b183336584cf98d2b2534959551c63366ac5fccb82f17238c38d5f4f4a2aa63362be4c52f256b185c88910d13a358531761dc57ce34fc6bd571bc2f46c8bf84154cdc9292d64bc4acb6aae152082a99571bc4c4948891362b46b92d57c9089792b2a62e4718bb0b326c5289515214a2f44487f16626cab8a912a3784aabe9e8aa86d15e21c398b30ce2ec6dcc4955316238cbabe24d3f61c5a49f9572aa0930f64fc359ae0e669c348d529a64a5a0d51c69fa422be55d2b5cc4f490838b5610a2a45349092a718ab8a927a17c4e87324c444909ab0f61721d4568af8e63f89312b434bd08689d2145287536497))) (br 151 (k 8 17 0x44485152284d7097142568508952ec5449494543c14caf8891ae1dc8783b90f26235d290d922a2b42b844875142609512ae4c5370d72ce15c4b95f05e1fc49a3613e224238d70f660cb954c35c5444ca1e24c608c488d2a22544d8b093d26e25c9316d35e27c4b85f2ce4dc7f0ae65ca782b98f2b5532cc5f4949632da564a09310b91ae2ec9891b2b254c8a94f2cec7828452845544b08b0a7a1765ecb3a621672f5411512f665cb0a1e27a4c45085d846afaca2c6564a795109f0a317627c2357c3044f8508b92f5414444c44c4359452643d8a517628c2945e8a312e21e4dccb8d615cb33642cc298a326226e5b4c39cb21e59cd197b316366644c3b564c46b0f6aba56039b066482f8771521cc18ccd983282959630a917a5d8de24c1521b44a8bd24c5d89e8b91122b44b4448aa03315a5e90a1d446c951ac2ec5e8731aa2545357c29a264649695ecc192b2fd3f) (br 136 (k 7 13 0x13d2525452b1ae60c5544b89f256a789e8bb29e24cb998904d17a989212a29f87189b17627a4a9831832ae15c8b0950ae2ec3545c92b0d63045d93e2fd3f0a11ae46c4a84f87d355210750a614a5c9310a109f1aec2a5246c4a97aaf84c86f0d717e5983e8890662e4bd15f1ae52c9693f1aa9091b0b8a9e55c6a9554a577) (br 148 (k 8 15 0x13d25a6bca78770c11aa3f89307f0b20bc9b8931aaaa85714b1261266a89713215c9f0a32ae27c5489311a264509ae082224b693d2822621545d951514508989612be2ed1515117627ca51852be0aa1d4d717643c52aba5e8a59512da1822e5712aa2966b8bb0d92aa57c6b8bb4dc98a1a1c625c648bf17613d31ea28d514a8786c9852824346b8a7a8a3555f0a533a355374846acc08a2a9e4dc5b47194b2624f4a290f55c3645748d9612da4f44f9416144c48da2a21aaa8719312aaab8d557d2b) (k 8 20 0x1ae1ae5ed731552be6c85999d2e226e24c5d8572365c4cea9e57cb38e3089182214528e361426eb998f17638c54d8308717a365515142a426c6095e634d5484ab8da88695317b55c9f95563446cb5aca4f53111b2c64f43a8a509d2ca214c590d2c2354bf8b091b1fd830d51b22f4bb1c61ab1b25d82f15f6349e9512e62e257cb1a6e38d534ac27c578bd14a2e45097531a30e38c5ca7a4541129f92113f126458358730bf60c498bb2f55f4b413235cbc8a10991426097a21e17210a1d4c114b05e2fd77624b30b32a25e51b27a34a74cdb9771832da59d5f17e27e3025cca7abe634a8a822be4fca987195360d2d173282a58d58a514f46c71a7a9085c87512a59c9b91b0852caae84a89f1423045da1a0d733a43496a6e599214c54d)))))
(br 135
(br 134 (k 6 12 0x618b30d91822fc90a3a534364508c145c51c6ca36136544b08d72922fc3051717a46d390d70908b3364359571869b8529572aa5fa5214a354aa8bd2ae4e49b89b94510e2549c8c145d2b) (br 149 (br 97 (k 5 12 0xad0c91aa4dc952422522848893e10a22c4bc60cd3a965cc9b9532423f96f12a598c589516615cbf) (k 8 19 0x4e89509d2422545e97625c2e44e8ad13d5543e8953164584a93603306e55c4c97a1dc3f91725e2ec60c2e85e8570fe3eb161ae2f43f82794e5089e8d555473187272514a58952aa2ea4f49098315a1cc9787705e2ec3d9ae19235c4a8891323049b18c2546a93b22e1724d86c8d517a2fc2f53b1552ca3543fa2e39ae611635c9784b13653c1522f445a3626c4bc8889b12a1161fcbf2744bc949112a25bcd518d6309513e2f44e8aa8a513a27c4a89914214a11cbd136a98b693d14255455caa8a117aafa522522e43e94914213a264950c927c2fcbd4bc284aa8538bd57d3b28c2544e8bf1722223646a8a12ae1512722e49499362cb193d2924dcaba5e2c6304c99734ec6b09513a1424852926e2a4608254bd0d931e3a8368411b294a5e17a36460a2e3f8908a5132254a485293d30a554b6a5217a3653b29cb3)) (k 8 20 0x25a364ac83b897955185611731263243d8951ae508c113b12f0eea48a72a424c6099706ca2e3546b1172922645092a598a28512364a42964bca51262cca28952846097a25a4749497e14e26c8b8a11ae14e4746a85e8c91422ec2f4a51ae399475cc29c3b8a390a2546a8a508b26d531291421b25289515214e304b992d354b34844eca98bc8ad12a285211121ecc316323624cbc8c10c125e5453711b2526b8a389718646c4a8469722a46c8c12cc4bc618951523642e42545486d2849793712f5445f97aae8684b31ae17332e4dca38609a1124b312630d1b13b1832ee65c9da364dc26cc186b14e2248e95f26e4ec598ea13b23a4295f61465d451af23a57ca51cc2a43588d98512a5148e94b26e4a4af9ae2ba420a554c6186b92d2422cc544a295f4ec73172a482597318265cb78630d624c4d95502eb164dc5e89b8bd296b989312a2a4d71372da27c2a46c8d6254b345d3d)))
(br 139
(br 89 (k 7 12 0x4acd69632ae60ca493f0b911a2a4718c709346d3d27608e1aa318d71261724343b0a14dd4b09f29654c4694523a1ae51c8e9854dc988d513126e2846b4841247189f21a2143684349e8e2484a90050624dc2383f97a4344f8e328495) (br 113 (k 7 16 0x23a554a285c8774e49d8b993b3022ea474aa89f1952aa4aac29e84a93b05092ab087913b25a185714dc21d310991721c43083255508e26c528b90a54453d1712aa9b87d21a4c4c70a38c9152474952764dca490d2626a8958b98ee2ae534a49524ec17d590a91725543a84d91d21d3d3044b4a2850a765b4a489d8369420aa1d4c118e9e8568c74c521) (k 8 17 0x6a9672c60532cea991b2c6978398531872be2ad7f0fe0fe0a626d110c65844ab1659c22c4689b1830fe2b49f86b1cc548955cc54c54c4d98b11a4741195649a7a2628683590d0ea4544a88a93a2c262ca586b35c2848a84f4bf93162d2d18512a5546a9151212eab6a9224224257ca3a922c2969ae1d1132cc8509314543d8d592129665c398bb18257d4926c5fc49a76a984a8a50d751c5d4268793321ec4289b0ee2746392627a5644343b8bd6142f43584f0fe3a8a51cd7312d0d95c4a48a12625cc1eca49731822849b58d370bb0f62749784a8d513a22c2587b1dc31c9785db6e2849b13b29227610e2546b9392b24ed711c425c4e96f2aa1726b8990fe3649d8bb444988c105c9374f4ac87b1761ae324a49471822ec9b03059725e61c189764dc3f8eea98c627a5ec8d9572de4dccd87b2762be1362353d2b24dc13cb98d71fd531cd2b)))
(br 141
(br 134 (k 5 11 0x988a128e1c48e838c8ea5635c9890e5042f45044d8bd1664dc6ca8e26e364b092b474a68548d535d21) (br 155 (k 7 15 0x5095132e5ac3c88514a29a2cc952421363043a8a114a4743594d25e27e474aa8c924c618afac66c89e89f92b4745ac508d727a1345286b2be4ad415cc12a454b392f0a712a51c3b97a3255d0c327a1426491d17133a67c35967186a3854879192a895f4853b) (k 8 17 0x15113654c3b8d70e628e336279532cc618949112725449f90e2c24fc8e9452229084e4319c622c9f9530e648461abe1ae30c58c279662a6574a395f4854115f14227e30caf8a12546caaa5cc35cb186b13631c5aca98952cc6186387713621ce30c1a8e4fc62c6393f276718deace19238cb6955276a78d716c30cbd9832a658c2cc468a11366b8e312b2c64ec9f96f1c6d78de1c654c97859a9e4ec5043989328e54ca797a4b84848e96638c5385996b2764854f2c64ad730d718e2544e55d1730fe24c53a4211d36eb997d12661cd194f0af2524742cc4a86710e0cc1196f35d7734e1aeb59834fc2cc35c5eb2e4fd472ad3d1152ca5acaf8c327e4ec438718b31895944a4b5a7e51495a7a12a1532f46394112a57d2b16913624caf96353c2bcd785b35d2f0952761824acd548531)))
(br 157
(br 175 (k 7 15 0x518c32aa2c630cc09c3336d797f26e59c5fc9b9b351c58c618570e631c9b97617a214398c32ce2526cd472de5f9530bf17222c4e8951aa1d44386a99d10e1ac5326e19c594a98db9163994e06b18613a214871322ec278a359caa8a11111322e43e8c32621921341d86f1861cc87176638a71552a4e3) (k 8 16 0x5c4484b394118e515752ca58c5c498aae5fc524b29ab0ae9782b8c30c318e3b8b32de132474cd98725e9f9c70772deab9472fe3788889d1c625e19c618ad2ccce8aea6259429251d11252595551672de4fcb29312aa53d412fc475730bf2522ce634bf85297d2e24a56117553d210a5141092428a09572fe5848d12a10a58c4b4f430c3b8a12de1cc59a5e9b8b291526e2ca54c468c712a5cc8e8538458d51dca903a9464f4b909923a5044747d2ca6c96622a12a36454aea22aa48b788d264a11472ae2fa4dc3245514228e2ccc29b22a57527e22a2641ec718d5186a394927ec193d554264ae8750aa1146a9552924f4909734c551))
(br 151
(br 89 (k 7 18 0x2ae5146a8c732a2a4318bd0750c64fcab8de2642645e9470fe4a4198b6326644b29672ae58c970971aa1dc4c88508e12c388a914235ca307f0c70e615c3fb36278988c10ae2922a49d0e65f81fca3b062f49094523a1aa584c28c2a8a4752952c17a4f4ce8a53645745097b2ea5bd572929b86a8b912e1cc908a90b91b23a8bd11a13a234509850ea294ce8d54a541) (k 8 17 0x16127a284b694513e5746b84f9492222a4b90952224e84e5113541ac4f8d71cc15c5c8bd25253c27c5489d1aa4a54717b2964c4a89972daab85eacec98c189e85f84e13dab04613a046af8b94fca587b07b55c25c5f84b0951aecb87b15c1dc5f8fed18264118a361c2645e92912930615c238632625bd872aea586c9572ce9b84f96f0460bcab83e8de1dc3d94712952c9b9ae2ce4c44c89f17231c364bb1424daa610a35c5844c92a2a435c2644f8d7152294b91765e8648bb10a10a514214bf1765e8951521762a4d528c35c4d8a631d630d515a2844687512a31c55c378c72de2145d87f10e2541d44a95752c9b8ee2fcc3))
(br 163 (br 97 (k 6 12 0x5184f9112545684d0a309a1743a88d15a274b907526e26e368b92520f24f9421761ac4e8971111424fcaa92a31c869c60e23244a4449721128692115a2944a97e1420ea1fc458ad4844b89497e254b3) (br 113 (k 6 14 0x2be2625150d11d2b24f56526e48448498955524474518a509a55c6392117e1662341e4c713a2fcb91323051109d18e1f4aa92117e13a648639722cc29cc14b41d421c909292aa1d4c12222cca1) (br 89 (k 7 15 0x22221418d8b26e35c2b84297a13e2744b8a93542342b88b26e31cb28854f452c1984b13622cb98318990ea6b8970a511636450857132214bd075354a3129092234ba8d905a15c638ad14a2a450a421ae4b44290d13a284154308852f46a92a2222a450529132096468518ad1321c4468c1124304548990b48e89486f146264468a915cbf) (k 8 15 0x1ec3189f0954b4548a12223645e83a8c91292e26a89b25c18c4a9210bd132c49572fe65c2549b2f63786c8258c9144364888b923a4c84b8a5132324bd2fc2748694b0330b969cc5b3617a4a4a292121aa088886d1422545491a2ea5245c86b25a4f84a90d13e324909511526ab061323243245c43f8ea2a42a4870b917e29cbd1ec3549689d10d17aa59b730e10d254278a917a62ccdb962229fb06b982f8bd1ae0be2f40b0a913e1322ed730cc5445494b13e66c4588e1aa324368951bc4b8538a118e2544d8ba94b12d22226c755c44dd290d72f45309f27a304908bb12a1b24a4888b912d4dcd718d53)))) (br 193 (k 8 17 0xc28c721a594b09392aa17225c4c8a513a59c1bc5289913a5183597b1cc5bca98a7296274338bf1c62645092a2820bc5d86308a2fc3597a08738c9089531d11161222282428ce9812b25448696d694584a0aaa3548a8ae93d33a294869554e52912917a434518d70bf10d12a27ce33160d24349489f1ae0cc631763f8c712922231c730ce2925042546385b0952cc9089b25c4a4cbb0e2ba25c7198513625461d2157d5353c4e42145d8952de355111112fa504c39814a40d6254b78bb17a31d1157d3f) (br 169 (k 8 17 0x4d0de32e1bd6330e3f83f98f08e08c178532422421fc735bca58399760663645e8750952421fc1b43c8b90ea519162ec4f85091d1893165ccc3a7a132518e6538c790d15225244454a7a2222645092a12a354889467181f83a89529c318bb18e2649b0aa96f4e4ba949155292ac92110d2b25bc88a822b294a9e2da5244853d22a2425c5412964a53705309d28c6a8950b309529c570a32be718b393127a52d6f0868ae29c51a3a14e74ccb9372a25b4af9154a557) (k 8 18 0x888c11322144a8a914212a2845489f1410a209ec795706d9b0850d24746392d22227c4b08721a2849e8bf1cc284bb0b91924c49e86492a3045490d18c4445e96523a23acd86b8b929e2fc178bb1890d73644289b17e2f52910d2ca52488a3a3188889538ca307912e2945d89d13117a5c93d2822fc9b8c29552225046aa522962225bc5d9752aa4d9b72528e84e9411414a48e84a8a929e6a8949312ca234a08bf14e4744b28c6384a8bb1522842a44294b17e28c4b38d6316527a2f41fc569371aea084ca3a26e2fc4392113f282868bd18ecd8474bf2421b25050d27a0d83f87328cb1ae614243459c8692d1b23051d22a17e294238530d238c448aa8a522a508c74a4c3))))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_5 : ClosedState 238 ((((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).1, Nat.lor ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).2 (Nat.shiftLeft 1 98)).1, Nat.lor (((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).1, Nat.lor ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 140)).2 (Nat.shiftLeft 1 161)).2 (Nat.shiftLeft 1 98)).2 (Nat.shiftLeft 1 91)) :=
(br 84
(br 168
(br 106 (k 6 12 0x9d8c92e69095729a1769782cd732ce2e51b2522ae4ed0f14714d5045392926e242638b923626e2e50f43428c4f8e30f621c91843923172a497309714e2e4638b34ed2b) (br 74 (k 7 12 0xc657c4385123a4bc18c4391a2ac95828c499c62464e48e91e46c5589d3244ac9b886aae2424ac8ea764bc4345b13a2ac4bc4bd1313a474af2fc2cc97895a4603e89129a3d86f1069191b1dc4dc9795f24220c8691d12121a4fc9c92f29a6052324cc7) (k 8 15 0x13711e44c9e8c79570fa4ad5510218e2fc559210a122628c7d0612745e8958c90d56109f0c721c318bd2b4172ab93b05d1664998f1c443c9496526ea686383d88d48c4f8b311b22643c9b91d27a55c9313717e56c979232569d86550f23a4ac56a920c244c51828d2f22626e4bc5cd135348110f10e4844594911b29e7045c9492045d27a2b4bd0ab9372524994712b0b646c29ca3a3a2ac4995f27e9d895a92aa8aa3022eca68a310618c2cc4393907b24628d574bc0fa9593923a4bc878a31669d8a48831721669d8b62ac4e44e89910e23c4191323a5788d86316623c9183d8e310e27e2769095725e9191b1dc244919266384ac3c9391321341a84092f236b384c8b2419370831020d4b90570421e42285906211629aa28bb1847d2f4a5)))
(br 182
(br 74 (k 7 14 0x4987718e26425e3b97e27246c9193f1aa1322b46b90d1aa2cc6393955c4e5711c446c8b8c727a47c18459c8f8e331c9e92623464a4227a4749086497610e1bca998e2cc9102285d4849792b13a2423245592b25e1ecbb15e2cca1) (br 106 (k 7 14 0xa084b92314e1c64f95f4ac51d370568e30ee18d1f0b99170c68fa7e18e2e60fc7188551cafa564a44990e18248ca09572ce0c15246495710e428524918af22eb08912829b8578b18c115e4391724624d1f4bc43c948439450c652430a5612312f3225c51f10a959922cc4bc21a2b54d2523b9725182cec09024bcc88f223e1c4164b8a8a2524bc9b91f45c4a4a0a5627e1925793716660845d2f2e64ac9b9292ed13) (br 170 (k 7 15 0x1172564e49b80ca3e142a48b893915b2964dcae97112b27e18eba8a0a3a9188d96b2ea47438c558bf17248c388911922da8e17231d1747c4a48e88794b0ee24cb39132be4a4c11712455703b98e184558d717228c5f85f9370d643c8b92b2743c87d52455) (br 66 (br 95 (k 7 14 0x4354d2f2604a492923a29a5248e8632526082b91d11a908712820aa47c6b8ca97f1021f4c10e25045047192932a10d3048e91a43c15c38a7a43a8e1760bc3f8332ce2cc2cd3722647c4a49e91f1212929b8ae32a5846488d2752f1291021c4a08bd24228ca4871a3e0ccab) (k 8 16 0x44cca92f26e23a2cc878bb14ea993d06b10624ca98b315e4c8598990c621c5785d23448c434ab929102959131424f418c3b91e4f88d91f16627c419562ae242949412ce614ca9751174bc2ac9495723a4bd3d12315655c5da6e1c62749e91728a4a41c6b399d55d2b0ab2424bc4c88107108a25e5793d08724655b0a8f8498871411c69196125e474284a095923a4f52b594c912b13645c8e92114247c9b93d13d21e53c8e93723c4e85095608f0be4093d046244389412461225048d1422acbb35c11646cd72e251c24c419292ec35c9f08328e21ca70ad1225188995730a29c8f9470bb4dc256a09372528691b0ec1e46b87f0f622c4983c8bb10e15c10456926539021824dc408332acbd)) (k 8 18 0x27c9792310e45c48c649a12e24a4598bf55c45d650a311a3248dae62c2304b38a12f422e52c978ae28431c4124222e5c42ac4992f22ec59210642f463863a5ec2a3e4e451c918bf1565dc45d2f24223647ca591329a51d730ab55d3708709191723443a3e272304419612421f45097a958b09392ee55c9b85c8bd2728b96b2be18227c5ea5e54d490ad11a52452494a420d49c871046b420e4a39890e2b0a7a22621c9b91b2424f45344f818b626446dd712c245c434435b919235c639172c249aae22e48cba92f2821264bc8b9214dc60c24d4110f256324c10c105b51c979170c4909028f8be83e96113a2b4be8bf0841c84f9535c54913926e4bc5acb993729247d211820fa2fc539c11725e425c8d91725e24c89ac212615ca48ba304812f455)))))
(br 175
(k 8 17 0xd71aa5544488b15538c5085e93f2ae605291672b22548ea2e2722e45e8d72925148e92143c25490a365045344a86335e2f4488a12c21ae2fd210bf0fe978a70c733233235c71a922a648cbd45c14e4ed2117a4bd1b4dc2c655c5bcc19652e6a28d7183484b3a7e53c45ca69453326749489490d55d3712914238c574614a7a424fc9f2caa091b17518910253c60cc298d2baa096321eb289f93732643d574bd131652e629654c4a96511d5ccd70c73322f4a496b2b618d37149252719570a691723a4e49495723c5842a8a52e471a1e50425e8b93f06ba2e234a08875ccb286344d3d0871322fc528c11674ec4f8ab8a713d22e4749d8bf59c3e8a48bf27a6b8949652828690a129282869650a314e2b48123617215c5d85911231c4ecb397e27ca52f428c439652361467186b13a304538bb12a2e45e9425552b)
(br 189
(br 74 (k 8 16 0x474a694912626e4ad0d1660692143f8baa3a44ca690d144554b294d23a21a4dc4993b2569089d1842145287b13729e9d8ab24423c958872b25544991321a388498ab35c24ca994f2ba2148993d2e20e327a4dc47a7626cab87193f28c8f88e95648853c24cab1464ad3b14725e2b49ea3e9099215e4eca490d27a5348991f28e2760fe91a4210a4848f95613a9797e1262ac434a490635c5689d8691593124ac97a7a4347123e16647c4186f29a0bb48c418ee2ac9131c25646c24c6b9170de2ad213245388715e2cca1) (br 106 (k 8 18 0x48c47c41947484438a588f11f10e8e89189322e4195e27646c8b92129e4749b9560ee54c9b04293b21c3ba564bc45d13042a564f8878ab25e45c9f9490d726e43c595174342e221d7325e1414bc4daca898a492325245c0d21aca72469da565d897897a7e46c59c439172525d5210ab12633a59c7194b4ec979574dc5cc3d8632fa24c9d92313b11e48ca31568f89788b9230b220c850ad0ee48d1f0d22ec9da566483591f11f4bc8988d1062ca2bca491f10d23e4988b1bc5589b9710c64aca39292765d8a32cc4fc4f92b2e20f626c71a2e4eca485388d11e38c419130c64bc2686f22e2cd1f0469370c25049494d44c27ca094923e978792bc5597227604d2c62cc49a3e22e11d3b4bc4bc319530ee4ec59893564c7) (br 82 (k 7 17 0x13f21c4ac51aae4844ac5da6e0fa55c9b9792aa2bc9f90d2421c623843c9491f2149088315e43a8e11e4fc908af0a628c4a457976176878b34ec4a44396322648c5245996758448c9b8b34852f08303a4ec4e51f2ac0cc459670fe12c3186112226e48c498572265788b91329e4bc2147d27a4dcbb13e2ac15c408a388720c518ab2fcbd1172a61265e42395b1bc9185586f21c2cc48c9484f25e4ac598ab1641a4949765f85e8931e4c7) (br 170 (k 7 13 0x2e252c59c8baae4e49b91b18316126e47d1744ca98508c923a27d2b27a142a489f939252144a68898e345ca089592314e2fc598c94eca48518b314122652c3043108b32451a4645c2e4488c718217e4fc488c71826489a8f8ab08f93d1ac4f42290e2ce38d1314135c48845c5d09a27a439230f263831d1f2a64ecc924c55) (br 66 (br 95 (k 7 14 0x176524b19412e64fc878c0843a922c29488694d2924a4c10e20f632446a425052311f21e24252ca09730a643ca493d21c5984a4a094547c47a469d8648bd0fe2644d83b90e25220c5193b15c23459489a7e654a493a97822ca093b47cab) (k 8 20 0x23e4dc568918b343c8b84797611e12c409530e22cc2089b17627647c97a1e288598de20c26c3595316644c978af264282478a10a110623a2ec8f2bc1dcb323444c2b881113246478a127c16648c7197113c8f85d10e27cab13d12345ca795d2a64ac56ca992f29e4ad8f1472f22aca993d2ceb989192b4ec1748e941146204c8a3e29e38c9491f2764bc514ac8ab26e8e897a7a0af4ecac9451370ae8d89f21e4bc9191348438c5d8c093e26d2b61444c4398f25e1c64ec1c69d94d332514ce9af4dd170bb1c627c9e85723695aea0e347ca391b27a1061f450a56b29922824ac21c6b13a24cb384f887156274a121e14225e4dc9194124c559766b8318bb0de14e4385387f0c68d89f07d0ee5c46b9470630d62b4498832525d8568bb1ae47c9583310e51c4194e27c20c9791315a518ae1461bc3d88b12613b23e2b4a32a60d62b49329c8113723e0ba9e88714624c1993b2acbd)) (k 8 15 0xbe8be9234bc4595322e2464dc898d7161324a78b324c31c9f92115754c9e92b28eb98bc90d2c6304434908c11925c43da8e03a979171568f83492f1926449c91d1712421922fd614dc2cc8f9290b327eb085f91f3252b11f1592c2b385d9262ad3d4ec31c8f8ab2a627c95a920ae1ec2b44194614e1922ac6b8831f4348ad22c20c8991f1ae22c9d8ad24c1a46b87d27cbd0870d23243245e92627c4bcab9736245cc9d96753435c5188729a2ba535a12844dc9597f2262e4c10bf312304a6a422aea98358871172f49d9732ae15715e485172d62ce45d2f44c25e4ed572e625e5dc8bade56d375841564e51f12f2b25c49d91f23a95a9215a2ee6242ac9da9646d612e630a2e6c48bf0e2585214f445))))))
(br 74 (k 6 11 0x9e89197321a23a54ca38855c47114f2724743587f11d15e5d8b312f05a45c5598e488a792321a4dc3248b8c2a9a29a97a3e21a474ac91725e4f49b8bf2bd210a31564bc2142ea4226e44c9588d0f65d90d15e2cca1) (br 106 (k 8 15 0x8994529a4349fa2e47428cba8c918252c5392b48c9b8958b324644c504c92146386391b2ce4749c90f1234dc54c9b89918221d130c91662ac63aae498538d72362cc9b91710e1e4ac94b09b15a27c3b91b1410c64a49089086f4dd2310e26e8ba2657859cb993931c2bc6395a29c5cc5692112e4ac4e4b318e38d1729e24c2cc6b84f11e17420c9f8c721c518b92ac4a4318af14e45c55857917156648c118e91a3e22e52ca38c10c247c5853f11321a3054d2b25541ac95a7224565) (br 82 (k 7 16 0x58c4193f21e4842d86115e2c2264428bb1812c25049b93f1c41645d8c22bc90a460c22cc205411674fc90a5e05b15e21c9b9c60ccab0e304b0b60d218c1097d1024752325e244558b347c9089191f24cc709f15624c4345587d2042ec610b2244bd) (br 42 (k 8 20 0x55c55d4f2e61c42e85e93e5e47444ac4f8634f59121a26e4349194f25629e48cbc95b27223d9127a32e4344793f26e2f56113723a4acbaae210d26e899472a656c94a822565e45985596b25e26d4f14f11b17258440a5622646c879392ea8697ac786b8c7192226a99471131262ec6496318e4848d90f28e4f48725621e54c8994f26e46cbd11b27a55ae61c64dc8e8b99792524f49c99121c434c88e32fa8b851975025182bc94b069645231912fa5049ea5e8fa8a6744ac9494d10d2564a4a0b7245c48c648d718e4f4324638c12ea4e49eae64988e84e4a697e29c559822d65c49115d25651cb387150459cb587712645c899290c725645c4ad1d29ab889c9232e2488608c711a1dc49967505b916b12b2826dd2923a4e59d47d55) (br 66 (k 8 18 0x15d2a62fe5f4949712c2958a08af14643c8e9591662f50d0ab4dc4a53d12122e56ca994f12117a45c8d91d21e8684f88110e45c948a395306645cbd4ad8f1372362422f4a791b26e8990f0a117a54d2b27ab989192f17a2fc908049232048e8919171428693d3228f8484ada8e504a992f14517a2442092117444d4f095aae4bc5e93e0bd2e69592f23e57447ce797d0c64bd3d6444dc9195318f4848e93d5e45645e9172ba5345085d8bd22e4dcac95d4ad0d5d41ae26c598bb12653c4f90225612c4993f24228c5713a29e46c5784c90d55cb9aa61c610e8d9532ac156284a5a3e5748e8e326e26e9092b17123a4ac869412425f8538a12564dcbb48d8509f2a645c45c5d863117176115712ea6c4d08c12a6408a11612b29f8608a13224fc2b91323e978b394b25ea689118511b22e15d2b0bd0ae97a7a2c24bc9e94b10d2e64fc8f902564bc89147565) (k 7 11 0x4ac8f8c916f24660c4854f26e9789191f17a558ab8b99574ad531232e648455c6488714b28e45cbd4ac484ab92f4dd6105c4b0a2e2e6a9a262ae4acb991f3aaa589597e5655511f2a64ac569291652e617a5cc308ab0bd610c64853d))))))))))
(br 77
(br 85 (k 6 15 0x10a23a4b4989570b62848113d0fe52cb18551222bc6b93e2624344f9822fa21c2d85f222638909662e431c31c5991728e9b9291171aa4dd310d728e3242ea7a11128e6392a21a31c6b90e8d8bf) (br 139 (br 182 (k 7 17 0x1c435843ae618c27a57ca593724c9589708510e25c3c8910c62652f23a28a4f99635422c418c78c64e44986a93e22623c4f8c90ca274cb2bc2ca38c9f13a234498cb15a2621d44dc8e88f31e4bc9113a26227c4995e6494909d10a1921bc7721a11e38c498810330b65148a9924f9425d8448931926384c8a11aa598ad8b315e4dc4bc59a9615e4dcc918e4f4b9) (br 189 (k 8 19 0x8b0875cc318498a11c6264458a591d1c64e49593d0ee1e44590e28a2045088b2564f99635418c4f89309f2b66595e12611e1943987f27c11e1144993e5080d88f126194af113354c10ad19624c3789f071881444658af06328a4a4408930e623c8793e608a595528a27a5158306f1027182046f13e23c4c58154c20cce96713e63c4995e6481cc931022141d44084509e4549593e50976116184448991aa528648ad18263844c54c8998238d11142226304878e327a182509760832be52cbb0d60de43429ab64dcaf08d09f4ac5292f31cb9) (k 8 18 0x157076274718418890fe1b44788721422c21d7327218cc789789714222ca989113210a18c2a8830ea24c3393e658338409130e6284478479261fc9f3046a86598e5683788d12632c54c9e89d17d0ea38c9795311e1bc4f996234c915a2ca0ba3e88f06f08e43c4793e6084784f22a13e409425d89b835a26226434658bb12a3785144693d44c1bcadaa64f860926578378670e625c4586113231c868951aa224a514b1924bc9e8c11131161fc44cb192b11e608e3444508ae8a12921cc4688f0a124418c4f88f142409763820ec4186f2b625a4bc3595b27caf12d1922345292f31cb9))) (k 8 18 0x102434d912110a29caf9823249683b90f12a3249e8b313d31d1b0950bb2cc9686086d13255c6489514a2b45d4368992cc7744c2ec1dc499671ae21c4c4499370c6568359311492b4c117e1762bc5f92a908438bb126638a886b91a29435c9909d1aa19c5243398226e6392659a5e15a3645d8a11721ae0f93d07718e2d86f0c652c59ca98d758c4a46083f10221c3050d0fa2e450832cc734e61d630c70fa18e2e5634bc3190628255ca59531ae5984bcb910e2b42e4aa9530b90c621c47a7a434c10931c664a1e28a2341d90d22223c5c92b0d508d4ac8691121ca990f11117232c3b8b34bc43c3795110eaba264f8889572ca54c5948794d0fe3554913717e32498a42254484578c117231cb18f608e524968892e64c4868a10bb28c32463a3617e58c51a1e4386a90d1922845c8c70fa1aea986a8318ce35cb314924227286883192878e327d47)))
(br 168
(br 56
(br 137 (k 7 11 0x889291292625d8c908717614228c8b0528952ec5fa422ea2e44c8a519686a460a12ec5988890d1966b8659832be2844a8bb27e6493e2a646c9b8a5222274508bb0b914a4445d8888b914a9f93e09932c5d49e8b928a6c8bf2cd2f) (br 135 (k 7 15 0x1231aa2b4438a512e316444438572be4e46c986272444bf13225254c9b95f0bf13228cafa76322918d51ae4586c95524628420c508d928a6186c9922ec9f15717e32e0ea61cba8a1252c19864ec32a5c49d92a176c592913228d5323a5986a89f23a5145293d16728a4ec23c718ad1b29e94717333a204b898b1b24a53730c5fa422566044a44e9b22646b8b91aa55d0d) (br 141 (k 7 16 0xf222ca29750ab13d2a64fcb097f2aa9d93121a488558870ee6c83a92b09e20c4e87927a204294498a12b46c8991531414bc9e84c9314ecb332c24c4e8832be21c6a8ab15a166604b996722224c4e8ab2644098e28e25c6b9731b231c5599226e3644bc9d8648c35753d156434b9) (br 145 (k 8 18 0xc30fa15a54c5d8a113a3549083f93f0d622252c509724f9ae13b142454a989d1aa38c4392a2e425e52cb913a2642446b9422b4648648c31766c93ea385f88714519630a9793eab8618671aa4442b4339112fc364b90a31965145c83b8872fd5722c254488d70d713e4bd572421f4264409960bb2825f87d2429d98e27224c5e52f12f0f25cd5309d12a28497a5612a32cb686594225630cd94849fa6e2da554458d52ae2a6354aa98e51457ca28ad312244d28d54853108314514a274c31ae35460caf93732c638992ae2ae2acb989914a30c508ba8a152c479372e50d) (k 8 14 0x8893d1462526c86c95a18e4445c8a11b25d86c86c97215a4a557176a98b99370cb17e364b998725231d830c9252274408a11b2254638d557cc30752624749e91509522ace84c9412962558f09f1422e45d46a9215f46185089f10e2742e4599aaa08cb88752d1113723a10e4458512a18632cb7abeab8af9211724c49e91d2524dca29b29785987d14635c354949712c22948a9552be5c84393217625e648a515a1554a4a298621ca107912a28c2b441879242254a293e2644dca2a5e6ca8e22a4f4aa84543c87d674638b08bf142454519451aa4dd555d42e4508ad26412aaaa3a2de2745d84128247425c6c8b9142618d52cd3b)))))
(br 70 (br 137 (k 6 12 0x48c4890d09321a1d44a88715a4bcd913e0ca1d49e845a5622a204b89661ec868d92e41463645d8954ac578dc87512a9099213225452827428957364528952229592125e2ccbf) (br 158 (k 6 12 0xba8c32b24eca9a2246c43c638509754446ca5e19231c9528a4742b4648a115f27e2bc958958a513e6ca3a5043643c91b3425e4ba8a144521) (k 8 20 0x15325e2540ae2fc4c966132255550b91925545b4ec146598638831661dc9d1a72c25b43a8b32be2ae38c4e86318625c4089495f12e274c72fc634d69652da979721ae2445989f2965c41943a81d2ca4e9324844aa220f629c378c31465641543a9651860844e82e9225844089915a324a293e0fa1d452a422761d44c91b15a2fc9536414a1ac488a330c5383b8a709f14e1dc3a895364308911ae1ccbb13a1021cc4e8bb2cc166358a71162042e972508ae9152b22045089d9392545ccab91b12a2fcb30a117f23615e325615cc6946192b15a324ce8bf364142bc8b3514b6a421223243c9a1091264254ac92116c12a25e918eeab8ab0c924cc74dc52c3649fa5231c35c6c8b917e31d6b0b91aa31c71aae5d49b89b8932ea4749c96528a878a985c9751326c84a8a317629c5987510e2645c942958908911b24dc638b946d0d))) (br 137 (k 7 16 0x12943c4a537145057126b288714b43ca094f2ee1772be5e8bf09d09915ccb4dd2309914224449898ace5dc9084890e54c9185e9831324849494527a4c4bb92332c4349486515a28c2848893d21a5c9ae4f861d7b22227c46d6721e21eba83a8951424185f90f2640c62cc6c94f2be32d9717e17e5142fc9532e2ec870ce1dc504a28d921eb385f8951669ba5614632c2ec65a5627cb38a287730a584b390f176b291154d2f) (br 135 (k 7 16 0x25217a4a553272524c39451920f621c648949451323245c9ae2fd230b92be5bc1ec6cace21d2f15f1b20b22f44bcb365c3385730e21cc30959531863552923a5344985e8b92524ad39292868398951c630c438a115f48449977236296a691d29e2ba6e4a48bf09716730e57cd929221ca2a5697a7a17a5cca9893256524364d595315328a265494bd37) (br 141 (k 7 13 0x12b1224443245686b942a28bc8c70f2528d515f1322466acb98d50f651d371374ac31c4e8b314e264c894f4c49512b28e438658871862cc25631c9499653c599234c4284528d1aea15caf88a97532c24cd93569ba5e17d1963652f23a54d3d) (br 145 (k 8 19 0x12a354b193917e38caa8b29611aa38c94a1a2ea32e8888e97d11d22ab0955524988ba8c70bd69c5f94b4e52b0d529251419615c8887b132518bf3562ec2e4d385c8c49291c6254398cb2426aca2b2e4f94e17e2e4c74ac554908aa945242b5a62a784c82d2ca60ca584a8470fa5289d0bf0790b25245f8812e42fc4f89530cd906197227c949450a70b25245c8bf1326b84a8a32421147d2f428c5d8d910e2b44f8c90bd22a325290a311658435972274a10bd0bd2843646b45d942b0929292504a6a1a4e4354aa96516514262d4d2924e53151c2745c89f1860fa2843a88e15c4385298e1dc2bab287528a10e508d90ee12a484aea9e17e53c3b996355312ee978d594914a29cca8d594932a1dc379421965346c84a8a50c919636451282ba97e14e2e21d46484b28a568a514214a2843d86a2926a8328951223246a9453124a4afac2908489491262644e8a694a1261dca14bd37) (k 8 20 0x31c5e8a119706660c564a719631c35c9e86718d630c91722844b86338c6acd198310235c5d8e328c22cb28b90c928c5083e8a10ca654b28c732c8a8659c62945d89c8e32ce11ca594ea98518d90b32962f450b16524b79b30b917a2b44c4d714ea98c751c2444a8791462642b8650b3146364b91060f220cc90b332c20c57c6b1961724a4be96f2cd9715359c2f45686b19219241a8e3061cca98cb31c1345d8732a62cc504d995351c2becb92e2a6525371bc68c2b8b3ac64dc638531961cca98f6978889490e62845e8a3167146324638a10e69797328e4385988115a27c63c908751592e621c54c8689f0f24a87551ca08a524421c4b89f13a15a25297937324cb081524524a28750822e4528310a228a474868b9174d90bd29631c9491512a21c164a592913a2e48a9412cea3955444c3)))))))
(br 175
(br 70 (br 99 (k 6 12 0xc30fa9594f0c34f4538718d52b24bc8b93d122274648c124c0bb17229c3f09aaa9671ae14a5544a98327621c6089595508f294908951828b8ab4f511) (k 8 20 0xc115a2ec918a71c64e48e9290a10f22e44b89d04726e1f4ab96712e21cbf14a15a3547185710e518d714e1b20d628cc31aa29c2146c87194e18c4397622a5041166b9425c87188329e29c9495515536450848d990f26b83e86310e284bb44451c438a10d51b2418853049f15327a1948d8690a24e48e9110e314e46c88942204954ac14aca8d78570e6ba8c59aa2f25b425453a364bc4ed2b4dc2ee48c8712e0de504dca6e2fd130b3a5644d3d4842ec488c92e638c90848488a7e2ae324508a528a4853d12928a304408954bd131151aa51ca58a1106364ab8e30d9172648508d93043547185092a204bb12e958a28892425846088992112e2ac6088112ab9a6e8b8a291d2824e49093711e2844849b9162ac23c5084127c9586b051ca52e625c6ca564dcc314629c6b83c84fa265c84088b2ae4fc8e9450c14dc295210a72ae21c52a56252485132fd0d)) (br 137 (k 8 18 0xa989908a8d714a2489915a508359224f85309f28c9b8229451291420962144c8931224b88727c51852c9e93e46c4dcbba464bcad32c6a825441926514518872522045288f08711524c6a8a52444f4478ad17a25e5148a92314a38c498de508658a10ce4f9761224f494941222284554ba8a12c2454a5a564340ba65d2d296514508529111225e8a293129a6aa2e19c4445089114521a54c8a9ae4b8d911e2d654c6c89190d35c6a8e328c4446b92b1b25d97217927aa589e92f2de1f8ad04f24c2845e8d630e48cbb93732c47821c6593e354bb304594bb8bc87d4bcbf) (br 139 (k 7 14 0x15a25c3588709538c498348ad17a24d370231c624c8f0a51823243e8b90e32844988f2ec65c6385c9550966097f14929665d6324609631c60c52c568c6b18bb246359530b91922145085089515aa98d52467189327c0e628448844a1a5e8d507510627a4ad4b2e40ea5544786b0c622cad0ad2e44989d31c2040d2499422e46a9766b82e8bb27a38c8694b10e20cab) (br 135 (k 6 13 0x59c438e31ae0c621c518bb0730fa1acaaa5259c718a588714b35cc3a4630c28c2e4a48a3182418bb4bd2b11e1864ad0d) (br 141 (k 5 8 0x4345086192928e28e2ac61a6e4ad211371c64ac4394714eb38a78d795329e9589186b4dd2f) (br 145 (k 8 15 0x9f4a4b291d17533a969211611112fa584bf14230a294508c348471a9254c4a429c528e362cd787508325238c6586b0cb146439422526ba9617e524a999709f29662ca71462aa4544a9ae9c92f0c30aa2144a8c4b3e12d2ba958e32923554b16129a32c2b8c317e2fe27ca78d72a6a28a49aa908958872de65d2f4c45bca596517f32e35cb09891865f8e315517e30c6a9314a4ba8948948a1554b291d0a9ac25b4ca9752ca4754b1654c52b4345cc1a8a514e284a685c465a1a31c5e89c8bd2925359f2625f8d599725267c5854729e14e6e425a8a356354cf96b525210be8b913a294bf4bd37) (k 8 19 0xa50f24e4a5894a7a2e44f4ac9a703325c6389506b32e1d45688706e2ec338cb1412525644a8cb21a2b4d718231ac61722b44b8cb83313929c73296a983989d1110d620c6497229459cbd1765189e81997618c258a312e2b44a4648a12e4e30c712a5548a86492d1762f4a310e5ccb285351c51cd796726221a4a48e985262908b29c534a4c52d2aa2b238c96a2a16559c4c44a9371b254c8ea1a10e1ac98a522b28aafe26e31c15c398c75549091511523a86aea22a9c9862ca2a63e95d26229e65c4543e8a321c53c6598e22a9b8a55f432c750b914a2b4439371822eca10a331630c4e55359d2f)))))))
(br 144 (k 6 15 0x1460e24f4c68612841d4ad97929e0ea684c491123656c8f92b2c253cb5a7a5057509190d2a65aca795e4bc8789490f2ea10e978ab2e245d1f13d23e28247c875cd45) (br 134 (k 7 15 0x1551a12ea28447c671029185ca2e2c245cb3a7e182284d0a6e0b914214259d4722ea2850a6e8a95909b893226608b90ab186508898aaad68f8509a10851823189f8d55843aa5646d410d92aa354408b90bb284608aca6e1422fd4127e9481e45f9721844a8930a58b35048d92b25260a72296644a0929126214b28650ea2551d) (br 99 (k 8 20 0x1922644484913d6045544509d14e2cc388b913d244cc861164182ac92306228a4a4a096b2fd7116722e408608710b2282165710f2264264b912a2048b8b30950e635c23923166558a716c474b593731e56c4dca094529e918408c14bc0fc2744c8974bc3c93d2e413c4b96629c54c2c8952e221c4a43d8872e64ad1f0c112229d23145205571dc21c3c8c10ca1d4b28d52ea4bcac97323a2aa9c89793953c55440a822542fc8a91d10e10e9c92f07510e2ad4112a8f93d4442ac9e8c913e29c93) (k 8 17 0x18646c979130b91824dc35c488d52364dc4bc8d91d1224f42c8a113c4a92612a4dcc3156a98a59410d717619c978951029f8c18ab2524fcb2a7a4e49f0b910a5548a85c85c94224660aae14228e284aaa522646ba2222a214d90c31722646c9570ad1922e4cab322c8608bb1721822e5110d70f2164359b2b884391d32e4a45848a91123655c4385f82d8a11141883a8871aa5d54126eae843888b325c427c83165470a322635c538b954c26418cad14e18621c568d50ae29ca313744d2322c176a98a30bb17e10f55c8f8a099d27d5d4bc4dc3b82794726e9789717e619661b2584309111424a8a292310a364b29151115c4ca91d0bf26e58410460a8a948952052b13d1562049589d26e2b41644089515a4744f9b235444c9e8a11b235cc79372e627a226254479b24dcbb23e12f11635c9baba164af3244e43c88112915d4e452ca2a3e56c9ba5e1425953d2e517))))))))
theorem closedC3 : ClosedState 238 rootC3 :=
  (br 140 closedC3_1 (br 161 closedC3_2 (br 98 closedC3_3 (br 91 closedC3_4 closedC3_5))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h122 : c 122 = false := hFq (122, false) (by simp)
    have h129 : c 129 = false := hFq (129, false) (by simp)
    have h131 : c 131 = true := hFq (131, true) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h131) h115)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129)
    exact closedC1 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h122 : c 122 = false := hFq (122, false) (by simp)
    have h129 : c 129 = false := hFq (129, false) (by simp)
    have h131 : c 131 = false := hFq (131, false) (by simp)
    have h132 : c 132 = true := hFq (132, true) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h132) h115)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129) h131)
    exact closedC2 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h122 : c 122 = false := hFq (122, false) (by simp)
    have h129 : c 129 = false := hFq (129, false) (by simp)
    have h131 : c 131 = false := hFq (131, false) (by simp)
    have h132 : c 132 = true := hFq (132, true) (by simp)
    have h115 : c 115 = false := hFq (115, false) (by simp)
    have h118 : c 118 = true := hFq (118, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h132) h118)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129) h131) h115)
    exact closedC3 c hn f1 f2

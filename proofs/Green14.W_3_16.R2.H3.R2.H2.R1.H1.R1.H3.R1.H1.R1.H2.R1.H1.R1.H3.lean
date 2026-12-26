import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 132), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 107))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 115), rootC1.2) :=
(br 158
(br 139 (k 7 14 0x5d94b2aa54c555212f643c33c9b8ab13a2e4908951531725bc5388f8a113a29ca18b9324274a595a2ac54d3930c52ca9861ab62be584878a7272a19769984a8a113653c5dc5688758454c438e63164fc4fd212726393719e324cb) (k 8 19 0x14d12e2722b44b95612a5bc5297615a5ac9c95552c2fc6c9550d919e518518d958c58c3a9990ab14621ccc94d1862845c81593928e57caaa863d94b0d90eab697617621c5c93716e5945bc5bd6b0b619cbf8a361c564a386b17636e265552caa195331ce3099142324564bb95303d96314eaf9831326c8750b3186614c929458c518529532ec6785bca998623c9c8b3325650d92c657cc186713227c328755d42ac538ad2a65342eca58ad30c4f8b7255330c301a12a4e4ad0e32c615a4e430b8a528c914e1550e6294a115514aa98a71925d82a8ac9852f2568651392c6528568710f2594328af9372a6529c663996376534a58c714a2f65e4a39394b4988679531612cc2ca59d4b1762c25654319e30e598a730d3318f14e23ca696f0a50ea60ca696525a4c4c719e324cb09526232c639b6878b78b92a62cc29ca196f43c6d93718e2fd2f))
(br 119
(k 8 18 0x4c4aa8c909d0b2484aaaa21922bc5b8a32962946384dd4149c97931364554a199f31658c9b8bb26249c49c5d9b23251f14127e594b18ad2aa2e65346492114b2e658cae88524297a3e10a296485550ad325370c717616a5ca62678564909a12ca29c4c89d51c3295118531656c5d93929627256a3e2fcc313e53c4b4678a31b220c6385596333653ca48a594310a2fd312ec2864c4ac92d29467965296a385043aa5a1124dca792a214ad1594e4242564bb15a242a386c98524e25452a6e1b25d454ca54c459c28caa8bb52c3ca728f8a08cf07514a285312a248433cb18428952b43a8c714a9ba36718a794916a0ea54c810a32ac16a4e8a98d297898a1e55450cb19212de5549c94f21ea886194f17e25430c4a941284ba93109d12a504aa92117e8d9c64fcdb)
(br 155
(k 8 19 0x15e3642bc538b71720a62645c8e61844ab021ca2544c86496e2d44bc3f88f33d4b163192365270851ca10e264bf18e4bc214a592125e678484a58cf146aa96d51c5a936146274578d918e2542e44a97f0e6194bf15b14615a31c989b27295615a29a47c96946484558b914b3245346c8c92ce8d8954cc2cc6389938a2344a8bf2b22825548b8855f42bc5392151cb685b8bf27e18e15cb347c99a4629424652c5f87d0d2254408b73944fc4996330a1ec408ab0ab12652d1b2443a8b698d30a59c1d57914b4e4909421631a4488a1ade46c2b25a89522e6547283286ea595a1422b4c90651921563251723615a45c558538ad1261ca12cab2d57d25a998a593917e15656d170fe1ca5845f94d0ea52c51a3614b46c8b95a2666499e294cb0d90a10c21cc5c98e18e8d863a461b22362b46794619e46d4b2423a8ac94b13247c6c90a2741b22345195a2444e89f19628495139294e3)
(br 152
(br 108 (k 7 13 0x43c8d8a319e2963a8978cf21e21c9994b16e30d7517e1562fc518af0ce51c3a89f16654c950a307518e2145da3604a0b51f16711e31d0f0c8aaa2ec46d233949982fc55aaa4cc328b325a23c952b438c8f9470ab23e51cc329e23663853c8f96f31ca58b711f18e7188f1562465bc9f91f21e61aba176504879274b4a5) (br 48 (k 7 17 0x16656c53ce30b329e2dc5d847a3e26c2ece332c214aa98628e36ca18e331c504a4871ae22dc598ab0e5176618718990ce29c2ccbb2fc51cc70ab0bf30e57cb190f17654cb992327253d1f05192716630c9111f4e4e357454c87a5a528cf) (k 8 18 0x53caa8af12250ce316a43c2cc558a78b3156a692d15a29e534a992d14f2a6ad97610253cbaa3e15a2842b42b440a361e4a338ccb28e24632cb3861c8d94324e518ab92736ce30e323e2d4b396b51cc7127127584b788725e31c56c8f88f0ca5541f4a314e32e97a362aa568e333c62c4c9330f2584c68db03cac226c2ed795f443c6d93324696829c5d8b94cc2ccb392f266678a594d25e8fb2a29a36c999410cf29ab996113651c52c6d94905c91f29e23c91285790c723626c26c4792226424c538cb28e47c3c96710e4bc51cab98e508eaba85d8b314731c4d8b99611365046344892f142478ca98e10e33c36d7306910e5098d534b51232f2569ca11b082284638991b65a89190f19e36c5db1aaa89a2fc5545c97512a1d439)))
(br 143 (br 145 (k 7 13 0x28c5f8bb1c62da52cb2ab22c613a54cc29762de1ccc74bc64c289651962ec318be92f32ac29790ea998594aa8ac98b6bcc316e31c538639969f827c5b89314a28c398b31862865548b9592ecc70bb2fa56cc885d8bf2de2e25bd655b49d1470bb52cb393338d39) (br 151 (k 6 13 0x1532da58cce9855445c44b8c715a10e31d8328e2acc984397615aa9a921565245c82f8b90e653cb31632423951b1390d22e4909923642e4b894f1ca364b1aea99943) (br 156 (k 7 22 0x5d8b8a96a19671652b29984f88f0920d4268590c25943686508a1a4388791423245d8e50e50519592ca618c9274c28a58519852dea495699afa0ea294558cf1322fc938b707510a2ca20ca4933296528a12ec2e22acc30ea2dc5d852cc32944293a71828ca52aa1652fc618ae9912da6145695516a6655950cc7) (br 159 (k 7 17 0x19252c258b916e364638730b512a29433db313271ccf97e2ca2b464a4e18e16a488ad10649cab0a70ca52c294558952aa2d47297e2a256828c388c90ba729212a2154aa89514a1325a8ad46cc304a9652aa0f46488314a5f8ad09517e5945285448d95a50cb52ac50cc187333e58cc72a62a6484b794b53ccb1492b253c5ccac9215345cca895959533) (k 8 18 0x32c4b8678618a5564c99673061864b94617627c4490f1ca53c43cb89a914f594c18659cabe8b894f1cabaa960ea2845a92a18629c488b90b943cb88e50c321e394525712546c4ce8973021e45e4c690f5d450c3cacaac8538912b65cc4a95959c394ca9753b610f0f6b28e55254b544264618a11c63645c8c587f15630cb1b060f25c4b18bb12230c508990a1186c18d913a4a88b9712a62ea71a960cf1865589d1c63655953465c4e8c31725cc5ccb88e55d4274a58b89635d4c6ab2324544678c311e6a4648a1535210e514643c639832a62a631cc1ab21762ba5b4b2ad257c28c4a9632be564a99c650d470ab17672cdc8a5b061c658ccf4cc2cc718bb146564c290f1650fa2d45d8c328653c71a8e12a2745c8d929656464a66a685a89f1925fc7294708914a274a68e519299a4293955))))) (k 7 14 0x2f87f17e2e4524a50c71b62fca7b362824b4a995a1565bca7ac630a33a524529851765f8b29bf28caca7251c5c4ac8bd97e172908db05698e1d45c8d928e9382b89f29e1425c4aa9b65da4617255c568d918e554a38bf9475045d85da422fe2fc58d410bf534a3a4e8d95f0bb29a48451c4794f1662e5272724b533))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1 (Nat.shiftLeft 1 119), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2) :=
(br 90
(br 143 (k 8 17 0x2cccc98b1260b72aca30670ea22c9d9550891164ecad28e6384ec4194b1429c9750ea484a39312aa27cc512f2e25d4a48772ca4c4245551462965249389d94b554ad0b91422248798a15a49cb392f0ce43cc714a8d8cc9312722848d93b0c513e2dc5294e1952b44785d244bb09112750c9d850c4f9490f22049d8916146526217245c498cf1761762684896b0ca23d3b18a3b89d93929250cbc89d2b4c30439212621d4ab17227c2844f8b90d213c2e9762fa154aa9572ea3162acbe9462ea274c6a622a62dcab96f2c62744aaa24e4664c59692fa2752130d2b) (br 98 (br 178 (k 8 18 0x5dcc195f10e2ee9f85d2e62a62ac5389716e224ba94728c224538870438b187318c3ba36274a10fa6d8448732ea2bc2e8870fa5f83a84513a0e61246d94f1120c4209322a61cca18a72e5510930a588917625c4294215cb70fa1d48b88b8b7aaa4c81a4db2d650c8b8349171864c956a084f8ab09f1a44387d1762e4578bf1a910e2ac5098645c564b497312b2e63a90f186a18558872c62c6619774fc679470519b633c6388f28e0a245ca18b32de46c478c728e4c8a391713e30ca1505270a10a150ca48aa98511244c2ecaa8092925589d4ad39) (k 8 17 0x18626e518af2362622846192149c0e64ec909412aa618af1b629c6708707314223c5187d10eaa8a71662bc7509322e2e4aa8950ea28423c8993124e2ac3489d30c5397627613a49c988a12aa6d93723645d0f1130ce4dc8781113728447a7227646c1dc9cab62e4bc889106678978c3065236296978a20c44dcc292f2721d44113b2264bc4f8ab89713e43c1e8ca2266145185d25e2ec8d90a1f44e97248456c9b92f1562ecc68990412b22bc438214e42643a8bb21eba912a8844c8918e4ac5d8a594924e544d6889176284b90c713118644c959320d337a4294b176714b955547)) (br 103 (k 8 19 0x1222b4aa8a68c29752be9d8a3a8217645c4eca696651cb3a9e909651132fa2cca78c711329e5d9672c25bc568a09652922b48d94d4fc46d3b14d0d61f49da8e938a79472b64ed3907529e23c8996711329e5a49095956cb19410c751c2eca58a59771acb188f0db1a65dc8994b09d53d5b5f52f25a1222649392f08d84191b2056129e3a8939951722049d91b1130ee53cadafa4b49d06da9e14c8996117e275794c42de4bd1715138a17428c7508f11216652c5045192756cb795abe94d46d37) (k 7 16 0x12b10a27c978c72721831229384894e24c24ca51552561cc3b8d317228c5688f2ac8b82749593b0ab60ca6a4e29250c4ea2e618478c70d22544085188f1222b49d16513a4b49894a102274a68b79a62fc9f0899552624082521e23c6396ea386388d88929657cad94f282908a38a317e11b24248947172aa89d947186595434ac2742088916e54d3911329e54c958af95b29634cbb91329e4ad7d28697aa25d899))))
(br 74
(br 97 (k 7 14 0x8e2ac408ca83915627a4095a23c6289693108516e23da105d0e61564f8a716e23cc5102508719132a25e42941c8452b45089f9613149595e2721dca88810a223ca68538c52e25356114d2aca30e31062ec8f93106a14449c3892d22e4ac9d9312445088f98b1c64b4584791762287189eb5220c5847901b2854d18a4e49d) (br 98 (k 8 15 0xa8a4251c939590ab0e6249410ab6d42ae43c8d87b4ec21c4ba5e2c228c578e328e908a39511630e2ce88d92717636d4f226a0aea07b1461b41dc57873146529564dd3d0af14638c21cdb2740ba2bc438692a27182bc2bd1f2e2719171466541104e8830c2349510af2a21cc5b43d2821b41cc611d4ab08a1562bc9792b2c24dc3485908d917164b8aea4c41bc438e30e310e9e8c2529b20f624c558c28251a451c505212625285393f2bc38c6d8b70ba5189d28452c4287f14e4fc4f90f24e08a554558c29550253643eb6a6644285128c99) (k 8 16 0x2f22cc6454126208bac227c811560f62ace34f445c408ab2765e45989d9c69684b87506912246ca511a5688f29a27a164349432a21d45349e9432240e24b49882a488b98752264e4aa8a0b065e41d4ba95529a2442447f11e13a244a715ead9426d8939171264dc9786728e5bc8789f13d0721c42083d13e2641048d065114ad16e22646c938a713d1c605646c2c8e322459976528db0d906a1444c4598a31161dc418510d91661449f16e0a8448ad17636445274bf)))
(br 98
(br 80
(br 178 (k 7 13 0x27c8793f28e0ce1869f84d2e624e54caf8b70b752c1b455aea518268439a90eab086987a16e66c4b90a16e4e9b6958b391b1561321fc2743a86d2aca347c45c5b54b2c25246d8558e328c38caf18e0331a628c4b88736cb585da2e1b6186369c614649cb595695a8215e2ec44d5530a54c264e316731c59c8f94b22645c638ba27539) (k 8 18 0x618ab16f29ccd83b921296aa8979550ba9c90f04ec9592f45cc38a71b6318a79610ce29c5cb3623cbb07b2ee4dc498a71322e436c87139176619462aa2ec3185d86e22c9c8a79213244389091310e23cc314a5783393132a4e96707f10e2a6505832aa56c21c3a93b16e9080bcb718625c4395736c5182acaa95b2824e54b27618325c5b9574ac4ed2144c2646d86389d29259c6d8932d64dc9d8d21fcada361b630c5d8b0a624e41465586dadea08909411569da4e7182bcc311624c55818c71956156618af96e518558bb13e9785593b0c301a1ec5d89f2ae71819c4997528cb593f27612697a56988b392b13b44c274899494bd391914851f0772964acd089d09d0ea59d492c225e0f53907513ada9c508f17234c638a32c20bc318872de59c5ccaf9172829085c9274bc56c3f92f27645d4b5d42ec5ac9087a1a4b395b296192264498a714631c7555547))
(br 100
(k 8 17 0x1b611323c9f16625c6149c96535253c478149614843b9670ab27622c598931865844fd2b26e9e95e21e1f41cc44c9e90e5589713e6c8a596117e53c9794711f30a16565191113256b2a824dc2ec5586523e4bc9ba7a0fa1952129422c598930b31c4108598fa0d64842e84994a5d9721762fc438db15669ccc99f2c23124ac558bb47cbc92f26e09b92f1957d276634528c187f2da5f444d1f236ca85f8db0b247c89861392b2aa21375448992f0d9873156c187f4f4e2a424e49d)
(br 108
(br 170 (k 6 10 0x3493b0e22ac21db5654b2844cb31d41c41c44d5f411cb089f059861264a78bb1512ce4f8ea2c6b28de9132a25049b89f5f485) (k 8 21 0x584a196b2be14a2e24ea8e6149f88711b4dc5853b15326e5a41328d89710e23c639535d427d7d4bc2bc3d88711e2c61149788726e5b8479372fa38c9f0b70751122dca3882156ce84f92f6449914f1c629653d6113244cc887189f256b29372944ec9b92f25642a821461ec4c8b716113f1162646915e2c624ca52ac194558931321b43888515e7184f8990af2ac8993a2965b46b4c4b0a7148b8b34dc44c5d90f187322c4999153312b684c89f25663458cb69853125dd870fea8858cbb28eaca3e1562dc228a99261243b87b0fe25c3888f0894ac4c89d28e2144f8d29792a29ba5e9e89791314f1c427c9d09f1a64bc8d90f2644bc4f90f09da1e5ad612822653d07d38a1d42cd950692560b4a390f31a4eada12f19c5b8518b325e2dc4f90e2de21c31c878b319458c1288721e2cc19cb785d0c42493224ca55d531))
(br 92 (br 93 (k 6 12 0x3f85585592e9e84912f0621fc34c5505d0fe1dc1887a27a44c9092f12e45c9d93e1162bc485272a225cab2240e45457d1650110e21dc2a94a4493a0b21c4524b28351ac2091324217485) (k 8 18 0x1dc4287313b2a6214292c99314bcb292627a5385387f11652c1c49710e528438a724252c5298612e24c538a50e229625c498a74f4718a5aca558978c309325e47c3596e302538698a51324b8288991862945924e126144438c3132339462be28c2d93715657871838897264538a508b0fe61c379862ca23638cbe9a52a6544af91752c979132420a654c9d8c32269e8b24e89784789314e4e8b70e316e34c9794631c578498a72ae484458a52961312924f49093f214a30852ae5bc5387f27438d270852bd2b51c2561ac5288725c5f45991349c4aca393725e12f0c30ce958ab1cd6324e5182e8b30e649caf27c2ccb393b27a296154368a509f1534f44f443a864e93b30c29c989cf0921ac43967236256544a334d0f)) (br 76 (br 99 (k 6 15 0x458b728e5ac4e8690b62fc51850ca082392627a554b98d23a89d2ac528938bf14a20c5b9c628e17e4f4c19474bcd313b43c47ca893721e2fc43c972ca49d1b) (br 78 (k 8 18 0x1471716b4978a98bf27e4dc27c449460b22889389f19ed292f5f4528b193f23e38ca38b88e323630c878ab13e14652c4284f8538c26d94722e3396b0a5b5a04a56b28b890f26e6545c433cb8afa6556d29229e62c3e849186144b59471710321256d0a367438847d9d28e9f8a793f725655445c46d991153146be8bf19123eda9a52ca2de4aca884d2ca388614e443c389a532223ed68c19ad52462cb18b1afa114ca9572726356d4c44dc3f939342644d6898b2a33255c4396f2a643c5b46d8ab1c66cca99a13922de54d3932a6a43896b33295aca1125bc288715453d) (k 8 16 0x9b8cf2b644c8791723638c24c6186187312625e4dc4f1fc4589b92e5281a425ce32fc6188f27c72c4dca59171dc4b86f08993b46c45cad9394bc1cc4e52f4dc750c312e12e44c979b64dc9f2ac4ec4b87325e27a2364bc7526225e4f9560b64f44391e5384493d2ca7445987b0ca29c558338ea1741d43b92f02f2a64dc718772dca390f29436c49ce30531123985b0ee438c28ab30c4bc558679b325e2ad270ee25e5b89794e0ca50cc285d10f0ba0645121c47cec9851126440240c9391942e9991f43083f8b70ee2acc3214a3))) (br 82 (k 8 16 0x178a590e28e23e4ad3b2f22762f2a58d34bd511512c24ac5592f0bb28e31c5652f57d210933725ac4aca58d351c8b92125e276a891350416e51c8b9762f2a58398b72422fc498650af16e2fca18772761d4ab11e34d6f090890a824ecbb1a643cc715f2d654c22e2ad9527445cd2a42b08544c28a321e45c979a69ba7a30657c2be33a9635a55ca381894752d5103d504898e48932822bc898d32c254d3d1832ea2bc9f8bb19d2cea89853026448995915314b44ca18c72b29ea3e21e1c614651c638c227d4149d65) (k 8 14 0x49c8992f274594a30e646c6389c89715f2368789f1c613a584604a59c643c9b89796321e8d94612e6396e2ca44c12e42a5625e4dc8b92110e4f8368438a20ee4dc4f5390da2147507706121c8309795f21c9f28c21c8b95f12707228ca88515f4144832744fca493d2760ea34c4393b4e4c72ac524e293923e4bc168a089caca4f48508f1d42fc2e88f9c64f836c95afa6b4b28bf0bf25e53d3922625e53d3d27457c9387515b1390b4429510ea5588f0ab0632dc2893a398972ec2fc9093d05a2d657cab91720c22c498ea2be33e50489aca5f53909724e22cbb13713a28c7189e91f0e34851321e2422ec87a365b8558e33262745193b24e272504908af89724e55cab13d2751327caf)))))))
(br 170
(br 58 (k 7 16 0x22615c4dc8d93b2cc7911f27e6c92d22e2ac4f8af0c725646c4ad1f12b1b623ca71b208236c398ab14e5e469c3f92b26e46c9f8a7126578a092d364910d91670af484a5a362369595a648d30959131a64ec5588d89356c8b9762b4a391f09b23653cb08db2560fe21c5386d1b65799215655ca08a714634c7198e508968a115113653ca39311c628cb393d31c26247cb314b2b47193d14e4b48b99e36c99) (br 42 (k 7 18 0x4689f47c9592d0c30d2234791790d21762ac438c30d91761cb2a2349108d13e27e135790cf23e1b44f8b71461761cc5f8a312e5344f8b718e47c67abe19e43c4092b26264447c8d29abaa7a0fa30c4ac4b8ab19e46cbb17127663aa25c8a88ab2f223e2ac4988d176638a59672761565452b23e4b4d93241fca38d30b715a57c958db2ec3246182e8a32ec610c922630c9f84d5e4a1) (k 8 17 0x961dc9d8872624dc539171872ec44c9888712629c9091f0ab0a7094a327a6188f93d30e1746984f33c5b85187d2bc6dc5c98b1561742dc5989b1ac6d82987f18623c9b87727646c4ac44ca3aa25e46d91b38228246c9d92d23ed3976578469b2648be84d13e4e44f48f93b2365e4094969466789093d0fe6488d0a311a17633c4f88d5845057d364ad1530d64c48d89893b2a246ca70d31c66188991b33c4dc4f4d316e38c959b24c80f4d315b0520845d0a23244aca58db22e17630ca587f14e36cd313423c8d96118438c9b91f19213445cbb5e4a1)))
(br 186
(br 58 (k 7 16 0x7189789d92f2645598e36c4ecb093d226524a084094e4c44d8b30488b32bc9589334c5dc6384d8322ccd91172565249792d07f15e1dc478a719b12e49c969c66d8978ab31c8f9425d8cf0c73161662a26ca2623c8d84bc90a7a53c8d92218e29c8d8d9234958a692d25614e4ad47284c9) (k 8 18 0x2048d95329253c34c890c729e5e45c949262a385593b0921fc27ca392f156468bd96113e53c8112225e54c52ca99a64b463af22262c28b9669e8a0889890a7a51d792762cd5110f18e54497927163316284449510b934c57a5622e224909512824ed1b29c55cb18578b597e2dc6185b8c3185311423164f42fca38a589755c4995d2c616e30c614c4ac95144c638518c71129385b92b46ce31490814f4a88a71722d2578a30b914257ca493115f30ea389ea1e63a3e28245c9d92d07728e2dc318ab4c426c53b1e2a645ca596b25e53ca391b11328e4bc8da624b57916625e44cc592b0611369888b92f236262878bb13e599a625e47c47c47c2f2ec5988d93b43cc715d12e55ca589795b2f28d92d256649b22a2324a48a127a28e58c639572be43c52c51a568f9590c70e3156a0a4e2a643cad9991c653c38c6c93d4ad2d12b23e31c2fc8d8969a633c639721c644c8d8cf18e6c8c919565))
(br 178 (br 58 (k 7 14 0x3244f89119e264508a0a9a4e42ece310f36c2ec32463a862da644b78d314e51c638d943c8ba5a24e57ca589e95f0fe5d8af16615e2ece347c5cc6788b94914250d4123e5451b12d35e4f4ad9392a234c6c91f04898b1426d8af3252b) (br 82 (k 7 16 0x55cd98870bb5dc21ca0ac629252cab9c654452c649513645194714b0c95042fc8b94752452c8b94732228d4362c34c8994b1b2324a39491f4508a590f15115e5245251b4fc38c52d4910e5452b47c174b58c71c62fc6489f29e132a382444c96128c638bf10e45c4f9475252705315656c49ca3979156a186c94718562c50a5653c18654d4310e51c5085f97910e51d2738d2d) (k 8 15 0x15e1cc9e93925a12738c6d93f25a46ccf1530a21665449689b204c30a71132ec8b89d0e32924fc9699e46c6985383583d0de44c8b97627452c29d8b34d2b2e44ac8b98314e27221ca59c61024e82048991b2ec3f8b7156264db0969c66994208712b2bc59a3e2724f49585089f174af86b0b311e46cdb2ec47ca38bb2a25049c93d25a67992176176959b214624c55855a7a28e43d2d14713e9389ea2e46c14e54c458a34f428651d273224f4959c61c627a958348711329392d244c31491b645c9e8b325a46ccf06915646c438559126384b8a394d49c9685cc8f98b30c4d9134ac8d860451d4b4acb38a394d49c49d2d09f127256488ab2fc8d94615652c52d8b22e33c8991b34c6397225a1161acab18e236598a893a6c83e88519e2444f8a716646c36d2b0b949ca093932465))) (br 82 (br 150 (k 6 11 0x2d2504504bc9b25645e4979992569e9371691864ec939792b24f4e31832de28e5f90f27e4ecb393d0618ab4ecbc8e326eacb4a29e6349b8d927a22585) (br 158 (k 8 18 0xc921e67c5bd6314e126c482b82baa64fc639a72de1c631cb58b92963255f15ebc85595f1c62444082b8af22663857986ac89da922765eca996f27e624b08bf94752c31c5c8c347c5843fa1e9888ba6e2c264445c3f8ab2d6bc88118e5cc598a70c328e52d1f26e9086993f2c61a66648996327eaf9374bc4eca98c328e27e51c6195327658d3122e5252b09f0fe2765d8932822cc5cca08bc8891a65754b45c33256ca09766342c29d8b729630d0f27e9889d8618af5bd1f057cae8d32c65c95b6652f26e2765dcac9372be2762ecc714b4c4e317709d11229c568d91922ed5f16b3064189d98d2d6504a5a622bc52ca0aa24dd2b65429c6395719218e29c69a4256c5eca88c723e1a653a5e132324a99632be25c5bc639762c65186488f16e2cca18c3106908d31a72a647c4ecad19255cb1a5e45d730d34dc4ecb18a310e23c4597b26e45d0f061a3e38c9b9494ad85) (k 7 14 0x2443c8c7132226348450bf1765846114b1d444c4491723656c97a8213f25e2ec111122e4b0aa22c2908564618d31769d8a3a7e4bc49c3a8978b316e31c9d96f24e6c90f23e988a591b0c751d2169446ca497330e22487897aa2276634648c308925ea889d8c32b2a4a3e1462fca89c636585))) (k 7 14 0x4f4a984f29a256244be90225644c9793243c4ac5189e92b2a2484bb02338cc316e1762dc2799e08a5f42cc2388f0bb24e5199e568698c30ba4844082e8611a62cc5c8c311b26ebc9c647ca112f2fa5749689e8e22f25442e9872e436ca116e25a46c958a12f21425e48d93747caf3241144c92b23649c9b85d2fa534d9))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 119)) :=
(br 113
(br 143
(br 99
(br 82 (k 7 12 0xaf95930a5d457d3b171276a883f84ca8634e2dc5f83d5cc5645f98d1b91cace95157c58d4918324657c2dc61b0a284a4aca9c8b199f29229e5cc4995f1462fd5d4c49b8ab97309f2beb78bf94725c308618cb4e457cbb0858bb5cdc90872ae22c8595316e2729b8c31fd3d) (br 98 (k 7 16 0x919632a25d4b39a732a4849d89c99e2164849b8af11e27cb71461762242886c8d214c9d88b1710a61a4cf10b2361ec6c93127a484519711721fcb71264e8499431492a24f47324e22642c398412a24f4b727227a5985b87b30e2e4a313112e2cc5197e4c8458b92162ec9084194727257c9e92114618cb70b7272394309324eca1) (k 8 18 0x730a311aa68751661945f93d04f19e2344c86d1b20d91123a88d09727a4c4b719e2a8c310b27625c13c9c8ce61433c9d8b98229121e5390d94c5130cf28e57c9d88d28ca18aaa422be5f9ca5696516d2ae30c4dc9093d2dc518b68ad11a2dcbb0a30aa21c3085bc49a26485570bb276279ca0e62bcb487f15a1ac8593b2ae264498ea508b78bb322284578a89712be54ca794759ca48a32862fc908898a30872fc90a9a2ce5ac5f85b9492be534508bf1669b8a315e4857d1590bf2ce194a48752be9c8564b3a72918af81909e25c858bb4f5650aa4e88989307a16e30c7f17e28c48c938ca5c4b9)))
(br 103 (k 8 17 0x1122042cc34891156224650af12e21ca38ea2361dc4395712e49c55c3d8811465b8c313918648498893922598af3942442453726249c4c5390a3a4e4c4b88938b315e9cada29252cbc91328e14b52539594d50c315625c5f9270810ee1f44190a15e3a83b8790b70a61e4b322630c579ca4c95506b2726549e93b08a156518a3979292224909512722924e55d17130655c5196315e49c52ca8a6e4842a2224a484a57d335f4e513127646c27c5f8b310a244a31572bd550af33655c752b4524ac9512724ccab88b17e28e58caa88f12620cb714613e58c2f86907a12cb98832ac49c4b90b23613e2ad1310e2267285d13326227ca38970aa95f28e118a62ac459464c98a122214a39272aa2aa4c49b92146c5684c4908273142a885274b9) (br 95 (br 93 (k 6 9 0x2965296907736e13c14cb48c3a962449715f08752c4b94d51c9f09f0ee19c6a86a89f296a3a462265cca59432465acab) (k 8 17 0x318b30b665cb590b0c30461acc192b26e21d4712b2a232c50c659832d642d4f226af86189933251ce197d0870f6af8afa9660c30c3d95f0e624ca686b296b5aae12b5f4a186912a15a2644f83652321caf84b86710e2b5470e54dc5ca964588595f1565b4cf93114f29219c558c322650d3908b51c51c4aa9a2b429630c468a52744589129a224e514b26e534b495d2b26ca4e29a5c42545347d172a38a513d57c5b8ab12b09e44cc195f62c2dc730d52561fc568a5939139264a696e27255a4e518d397d11a264a695f08b18644c870952ac59cab89310e32c4ac8998612255ade14644c1986726e9395e2ae50c50d652ce5342ce484c192e316a58c39832f6484a49694dcae86c94b49d4715526e5343945289d15a4ac90986b58ae8971ca1dc2187b11614649ca693126e262364a594726e5341d9ca1464a8772dd5f09d15a534534af94b2629392109d24e9b94342d1b)) (br 91 (br 108 (k 6 15 0x2fa4c87d2ba5b43c8e514b2b4654af9532fa4e97511a33e574519473724dca505199d4cca385c54b4ad511831912a29595715510a1e42095a274214c50c328e4c84c88506b0ee5288d1020ee32c4088d54cab4f428d4d) (br 101 (k 6 13 0x2965bcd98c32165dcb895329a2fa144558ad14a14a46c998f2169236224999214aca12bc29258d4b08a2969c9132424cc44c3f8ad0a521c812e25344e43d92b284bb) (k 8 16 0x25c4ac9c9592bc5eca59762a22bc558bb13e89825c9994b14c5594610b2944392a05a5445599548428cc189e93121c9083088914c5589508712a3484394a5097111b0fe0c64e88d87f52cba93d09f44c24c4184b8a621406e0ac25a963f899a362aca30e525499087132294b883b8672aca38b28891422145589f2bc4f424c3e94619c9083f8590562644b93e51c9d2e459c9892127a0d69c89529a27246c6289528e16cb989609925c398a527c5683c8a514b2a25349992110216c4a87f2741e497394264399331312668d95e29a284b89766183f8ab0ab2944a8398a50f65d4559130a30f62ac528559394ac872ec26e438a312a25625cb79572661762ad2714a9c8558952962955127421c3f87b15e2be1844492a12328e0fa438ce57c2244a9471914e4908b20a55c49f2747909d31a2be65551242296254a39212ba9393718d4cc989022f24cc9586713e51c25c51c8511a27caf2e4d5))) (br 87 (k 8 18 0x15622c9894933654c4c4a49951564852b27a29254c9d93d13d13a5099315a142264558562a64ec8f5bc2944e57d12a0cc89a4e15a264918950ab3365dc8f2764ad3313b2263649093112725651cb2ad2292bea360ab10e4a92311e15a1749096513a294c327a3644489e9425d8a30871161d45d89728e19c9d843995276618908872562ec4ad2726e558a50899532d623c4a9212aca3849a364486188926e21c528ab2762fa2953105d9b12ac438c34f4d931453caf97b27624653c9daba54c53caf93b2a65ec4f0e627653cb39832a6142294c3187256354529564b82d8ab2f65ac398ce276294559ab0e65dc1d4438a5156665234dc4ecbe89ba464ac558c34cc2464f8d513312110e9d95325cbb0c32424ac9993729a8d9962be22c9d8a30bb07d6ac288252ac8d84289f04a44c48899947276908aa94713e519aa264b9) (k 8 16 0x6a92b1222645287288314aab8a109d1ca25ca38a52ee4596303f8ee2744ac4593b2ee2845292e998448871b22947282141089527a13c9713a4843f966284c509125622c294628ab0ea5642b48b29a9986188b2661fc629ca658264569865c84392b09958c9989d9332c6599470730f61949c8970e2528b183a95a1442c8791024cc4a8959332c64dca51226589d89b8e651c2944c92e06259499921112044408551226a97251828c6f2262544e489a4612a2e452d3b1592864e5230a194b11c6d4b1a761595f4a1a461b8c316f19611c9d9431162b230c478a361c91aee4382f91305d29eb580ea4ccaa921354a19224ad3b0cd94b12250d3b2d62564cca58a5a766189d8c32d62e8a319d2d26cca78519433869d8c321d8712129e44cb593b0cb14630c9da66bb92e1495649893927a48461cb4ac62724acb185f13b02a33a962d217c9751cbb))))))
(br 103
(br 133 (k 6 12 0x6991b25a25a31c4fafe2744c4ac93d22625a5189110a274ad14b29a728b28e52baa78488d514e28c5b87518e2b4274628990c5504a691339527) (br 150 (k 0 0 0x0) (br 141 (k 7 15 0x604ce97514d242674c7a764ccb286a9751474ec728a39214cd4f0c72ea18e584b1a822b472a4e132314aa8ad07915a3545c975132315274c42cc5e435889166568991132964c49098a2e4a885f94b35418e5688b12226422cbf1aa2e45aca098730a1dd1308507618c63879122204174a88ad2e462a422924ed4b5542bca88a318e5e4598a093a4c4504c51aabe85c94b53537) (k 8 15 0x3515e1ca52ca898559c31c9d9720b25b49e93a2d65040b4359b55545c93d314314b194b29a4ecaf9414c45eccd98f24252cb59612625044e456a7a5353308508527a6289d09f2961147295a15a2e4db8991a716e27c6a89b34c264568c528c638af4c452cbc93908915e3545caea132a68ad4cd4713b1b627659c639412bc394aaa960f632c5b88f15a99a9e28e30c5f85fb261565187b11e28e26c9888f1025b83a88511e31c989320a315e2acada7251c56c9894b1ca51c9931431cb91c92ba6d4c293132a504c68752b527))))
(br 147 (br 137 (br 99 (k 7 16 0xaba725a4b19372de48ca99311472425a4a09372bc272294b72fe55cb992326e51d4f1310c636c9b90b2fc54cab8a3a62484a08ab87f29e614a985295d50498932dc86295728e5e45f53139228e132284328a5504909310328a55049887aceb4e176ca85093716e2e54d) (k 8 17 0x9d3a6614338d528e2946c8a39311aa254528b394d282b29850e512a354559532822b439095364c31462822ca56cb6a72262528a98d92b64cca395930c6a98a2e44ac2ec4b84e8da136c89472245942ec2c86710e3494214651c990af26e53c315590fa5286288936a51c42d7525451c36c4a98b11e1dcbb1461761fc479022bcd50a38bb35462a421b22ec3e8671aa15e958ad28e98855ca38b395728e355af1325786a9470c62654f4e40fe61947172a696e0960442c9750db53ca582dc6a8a51b6b28ab1f4332584ae8a20754717b1b223c529762b44ac6354126e2ee5d418aba98d4ad474c431456cc19592caab94126e53c595474e451c5b8c532a2e4568a0956575210ab2ca2243e8a311e2dc4c8b9534bf)) (br 145 (k 7 18 0x14f16729e264af9391c33262ec57d7b51cbf0d531a10e6544e9792da2bc5b4ba8ea2ac598a71865086394f3364e4c51326d82e44c8a518a364bf52c62c468c318b354208d90e51b2629471722945684494714a314988d92ba4c86a8bf1b62b42fc17cdb2ec2fcd929c59c2b96518a1d45d8e51865649083f8bf14e6d98ea18568b71321321d4c51722b22fc9087531c6a8a09592be4845f8d915621417e16539262628d55f537) (k 8 19 0x31c29a6194f16631c21c6a8b318a264bf36c23d3b0a3276594a6a8e1661322cca71462bc264408a12da5d42dac596158c57cd798f2fa5b54b0c534e264b7a9e5b8a58b298b1762bcce8a329e634ba96ea385b9472962fc579860bf15ec19a716f17e0db2de2dcc597ec18a315eb28a08e514f1325a5752caa384e8d517e3142fc518a118a5b8b2a8eafa92958b696f2f2254a094d2ee52c9da6e14a354ba8399465cc5d4568e517ebc8a497b5bc59ca59792debb87299d2ba5f42fcd38a352c5d54f09114229c5786289915eb7a8218e2fc4894b14f18eba899534db2b615e2565f94b29a61a620de2ac2f895a8e1fc568a794926e52c4a8852b24846194d39451c358c32566c88f1462624dca794e0ee69cdc9370f65fcb08af8a32eaa48a092126257c6ca9e28221c9687d24214a5d53129aa38ad2fc5645285295a28c9888f2c651c5f98e85939))) (br 155 (br 99 (k 7 13 0x2dc5f86289f276908a513d2b22fe51ca516e4c44c91318a3950b12113642c3143189b2be5b93b1670b95445f959242314484e51cc51ca795f16629c898bf0ea308b39131365ac55cb58b760c5ac544b59322dd5f4e452a461ca44c5b89312117e24c3a92e2951b) (k 8 18 0xa394b15f5f49e9831332ae694bf8cb32652ca78962a628cc18af28e9c93112b29e25c6c8a3133296a38ce2da554be9310990ce25d7728e14a6989b29653457ccb1aa4f8ad14f14644c5543e98534a59c2aab39ca64c2e4ad2deaf81bd6f2be53c5bcc195f296b6a8e5351b12b09f1aa2e4d307f29653d1b146858a88732c251c4d84d9a332aac8992be2ac354559a90e632d2114f13266cbd9832b2ab86c9132b248451cb91aa294d31470ad13a4a8a38af1a62b52146c5fc9ca66918498ab27228e5dcb593d272698a30b755ca58b797b0e51162ad5f28e98855a422be18a4c8e529a2de2b44a8a31aa1dc3144a9ca2f61ca3655529a28d472dc52a364b411ab493d14a27a534aaa5a4c463ca49613125dcbe99525a2acc197f2b25354b14d1222b452a368585c8a50a508915a3144c8a54e43995e1aa2bc498ad14a2651b48cbf)) (k 7 14 0xaa861a7a2dc2ce484aa92e4f52d16f2ce5ec9e8312c61853107296d18a595592aa0c22ecd9830a1613e5c462d6f2ae42c5f29e5f8d08c54844e4c986121613e2945d90b2fd3148c61c5d95715d4ec594c59672769c8ce8c51c94f4a0a4228248c3098b2c629a9ca628994919f2ce3069d8c324244d1b)))))
(br 109
(br 135 (br 158 (k 7 13 0xbb09d2bc2044699b12a3364e96e1832be61cbb16e2745d44284527264a5a2ae59c4e95b4bc1dc4395118626c6994f12b2ec6583f86525a4c49795b11e34cbf5bc24c509490bb57c9d8cd8b70a2a995503a97612a2ec9d1964084a85f93a114328c54c56113b13a4c4658c517e4bcc7) (br 172 (k 0 0 0x0) (br 149 (k 8 16 0x2cc40b0e274c583596e13a3544a8448c92e25f88156c5545b8518c93544c89d04997e1cc5989b099142439711c957d490bb03590e5b84385d1265f89d93e26c296524979b52da34d1b0da9952fc3893a4c84f96106b2744d8750fa2fcc9544524b29391aaad9313141d44c8b18791665c4408992dc27c57ace19d544b2a722fa26c46c698816e41f462ae2a48498d31962ec6a8610b735a5248d98a1aa52c4095b2925ad754c459cc29314b5331310599a518ab884babe36e5f4598bb544654ad9b50ea53cb08954c49d25a5542ec9796f13f2aa28c599a118a2dd310bf4b4d51570bb0795c4b712d0c52dd3354d0b) (k 8 17 0x53c698c316619453c4c8ea2fc4a8390c216e2644b8a482991b534b19864b4638b09712b64fc5a92d2543a93a1462cc478c716e2fcd50b71aa342518d30a110206c598c314627c4d88f15e56c930d51ca56c9d4cc56c6a95513a13a2d46a88709d16a3559715b49cb30b52fcbb05994b29a2dcab99746c5f848949167534ab84887729a24c3497e4b42ccca9b11226b446cad8af166b68813949d18e678ab8b32fa5b45b8a329e4cc4795b14f2b652452c9cada4e89b18e12619625c3b89b5d4b695b284c5)))) (br 141 (k 8 15 0xb51662dc64987276314aa9410aaa76324578c70e527631cbe98a574b2847a662dd3f0c51715d4ab9672ba5b4a0a5e1762fc6494f18b2da314cf29a4bcaea4e0653423a8268f22044c8bf14d29e1221f4b514e4e8c509916e58c2742d4bb17e314cf18e13a204508b331a58d2727e17e31d5542c6d44e8c527e99a62132112a48ab0a719b15650ca10bf264428af88716e53c21c5b94222450c50c890e62ccbf5252704c89717e1f4648a73142645595725e1c4538c91469faa24cd2b) (br 133 (k 8 16 0x9f12620c458911923543f8a689929c12c4f8791062446a83d2d4ae8a69610c21cc5b93d0b717e5752314e5245743aa620e69698e0c608f27c538d357c23c9906497e224c28a191317e9e89b0e6638698c71324f4b74bc204b78c52ea554b08ad94f2a25b4a693110a4842ec479675bc4fca09315851327a55c4c4a493f2be55cc733c2c6679952ae5342545d8a15842d46498e54c584b38b518e1aa315631ca3253f0bb29a53c25cb71aa998a7a5e32e53c4a96d2c23146385396138a5d4638d558c574a68b322616a5f976988b08e52d258cca96b0e5242af857d4f2b655c2fcb4a92b68af86b18629e1fc5f9a72bea4aca4b40de27cc3132408359a718a1d458c5fabe4845ad311654b4d50bb0de1fd534ad27) (k 8 17 0x5f9770b52dcbc8c728617e2ec2acb70bf2646498a2ae2a65ec4b96e2bc698ab8bf16e2ec58d75282324c74f4ad85d8a095f2ea544b72de4f53305a89f1ca25c5ccce89b2822fc2655125e4f44f5212626382c89f2424bc95895a7a18610c35931264594a12dcc515127a99a7e36a25c4c8a117e17653cc18992c6638d58bf1762823525b93f2562b25fb0669d390d529e4e45589895e284484c556c29e2c64e565274a68b0898a9a4e4ac8a6a9e5d86194f19730a4e46a94129e5d95e99a4e3064f44e95b2c227a5545a9612824e4ad95d4c459c4d88f16e99856caf9512da4f49d07d2fa504989872ba558a88beb165b8b393d0791022d5592ba63a5e27e554af9411732ce2cc5784792e2dd3309716a504bc95b0c516a63a5ea782c93f14d2662fc9f8ac8c7166a7a72574909310bf1312c29f94f25eaf9691630c50e25ac4c98e2ac63561064ac22ac988c54cd4149ccf))))
(br 105
(br 137 (br 139 (k 8 16 0x13625c5289c94d2862945a95624250c9c9aa2e45943595528614a2bc9c9aa29a5ca8e10a594c382b06b1652849795655450ca59552c22fc579729e8a598714a57cac92f09914227d470992fa3289e8750e21a49589e9122642149797d132294a192e157284af2ac5d4aa92114a15651c979572429e8a0aca638529731564cc4cc52a826a8a58c70c72669092f2e25c98a0b552c2bc4fa9a51cbc94127a14c5c8b71651aa322a09610895345653d13d2e5330d52764cc3284b98a18a5aa422824f4578bf16a244ae8b94bccf05d95631c9b89114316612e2bc41ac251c9b8c74f4d9) (br 155 (k 8 15 0xaba5e51ca68d52aa23c2245293e27a2aa584a094748c9898e14a52cbf09f28e294508d517209b2464c8b914a4eca397321628e5653d31c354858918b493951c9890b0a54f4992fcc50af0fa1a43c8aa9321022cc3b84d244262488811324f88d9551323a83a8892fa6a96d27a12e27ca392126646c1cc4d84f04a27cab11e2fc23c558752d457ca584f94b282be8b6a7a55498932628288d52e4cf16d25655442895a824f4614b717e4c431cd697d08f0b32fc98932214c512b30a314488c7294d9) (k 8 14 0x554a68d396713eb88810b91362ed632722823144f4aa9729085c8d517529a2e5a90b95853307716a264d18632668d850844981314678b50c52165044f9554c46c84ed6f13b3645bd0b48c504a18bf1b28d98e2565bcc392317e31cae82245d98a2448dada11e2e49d9434c4be8ae95b2ae2b655c989470cf5b4aea36102224678c52da6a8a395131d410bb28e25cae8a115e29419eb795b2ae558528b52ba2443c9aa14a2841563556d33c9d95d31d391432b651cab8a38cf31c6c8638a10b911e2fc6796357d6f4f52f))) (br 133 (br 149 (k 7 13 0xab242504b193127a2de4f42cc25c399a56ccbba5e27d3714925e18b2646a89e90ac989d9376045d8a49652c24b4989912aa54c5945da7a5b8af93b1492de5449d92d2c2554b5a6e2ec9f43c25c51c9890f3542ee4b4aa95f25c3143085f14a62d6f4dcbf) (k 8 18 0x29ab089d90e2925f97324616118a3545c97e2ec63a8e52c56c298a58ae93b12e31ca58ca504b30a510f2b651ca5b662d45bd772fd2f1332a66644ed312ba31c58459cc72a6a384b8bb16310e2e4478bf12e63a5e9e86c8c527a62c5b86587716eb78bf1a316e14d4b0a326246c46c629312c2a593d2b216a1a43995913e4f4c70b50973164f97e0e65baaa14a56c6a8b916a17e13c4b98e29c5b86289f27a2964c4aaa9a57c9789625e27c37276a388d9532aa5acb093315527ac39592d22b24f40faab9672b65644b4ac94e2252f2622ce8d8518b70d22925a4b98b72b22b655c4f9672b253a5e4c48d90ac98bf1952765645647719614a5fade0612625848d95159cb78294612fc399596050f0ab30631c5b8518b315633ca5a9a5042ccc79a916e5b4a0844aa2979330b7282918a539537)) (br 158 (k 8 16 0x8b9554dc45c65a662fc4dc8b9a52664e45da562662ec5f94314730630c4c9332ee534ba8bd9472c655ca68c54ecaaa6226e54cb08a9965292999930c513e2dc618bf5bc54cb785d17e5d8bb9894e52b61c50c96931153266cd8ae91622e27cb792d2a623c5f97615f176528c30af0ca21d5318a22e2a6b78bb2e45bd374ac658fe26223c6593325a2ec5798b12d4dca994715d26654ca389598a2ba598bf264314a39371b267ab62b25242e86b15e5ec56453949136598b717e2ec958c48a1aa22dc999593324dd951372de2dc9c8b916f4cca98bb09b1764ac4f8b70cf4dc2dc998b354c8561414e5c8ad96754c63831ca52563aaea1760da5c8c717e4ac45c9d9794dc4dc3687f1462cc578852722ed533152f) (k 8 18 0x933164bc8b8c194d37a69c5a8a310a4bd1b16f0c29d9390aa92f1322e53b2ce678978a52b22fcd916d22e5f4b59392a64ec2865ed512764e52f314214528b392d2a6524ac93928d3308d93633c46c308910f22ecbc8b90652ba234489b25f86a8852fa4e45d8ab95d15b26e9d93933c31c5f9792ea5f4ab91b26e6c8ad8bb2865cd474bc1425549d8b92fa5d4c519e46cae94610a4e5334c41cc4d96324630c9d89f1122fc2fd811534e42949d8a3246354578bf56c2648d9755945b49c97d2365a4bb95326252429c3196b2fcb287722e2dcbb137302204469751224ec428bb14a4b4989b22fa29cba8b74cd2b))))
(br 70
(k 0 0 0x0)
(br 103
(br 135 (br 158 (k 6 15 0x314b193125a12e5745da5e25e2ccb917e55cad94b0c918e274a58c54dcb084dd8b10a274b08aa9612ecb78c34ec5bc56c5997247c315374cc2bca585518a2ecb78d9122324cb) (br 155 (k 8 16 0x9f9512962dc5685f2b225e5644c49692759ca70c5132244bf12f18a18a6f4299a768c9b17b30e14cc194915b2969d8ab9512b64b498a5e31654496983564b314b1ca2b2274628b914e458a494b2f60994b4bd8c7262978bf2cd7316316624c2248f94d52cb390b1770fe42cbf0752624b4a315e2a24b44d931159292544b79ad4ec554b188bab628c3fa961ca5b4c595514642cbf2b4648c532c1fc598a32b6544a384c9171261a43f8b3534664c29312aa4fc4c4b19476944c45696d2c25443f85f52c51ca690b19621cbf60c2ae544b7a924c41ca5ac51a9251c6a8a5aa2b6a5e8d84893923e272b591b09d0fa13e4489b0b218438891132324d194b5345646aa5a2a259ca39490b31b2714ca961292394858b0a9a4b55913129a3554b1e533) (k 8 18 0x4cc58ca313b13b2ba4fd0b0d517616665c9f9771368d9461262fa3c96d25e0e6ab8a310e5849389b28ea589391b17626d3356c1ec938a72be30e5743395b2969f96b13f2b65bcb195f2ba2b52f07714e57ca395b25a99ace2de49ca49550b93546289796b27e55c858398a714626d5b2fe2965acc346ca397e2b61e4a584d0971dc298bf15a314cb0ae8d515f342524ba95518a2041dc598a33554b14b11630c5f8d508b186638b94fd0b0c518e5645688713a2e53b1492c62b457cab8abae256d4b08915a56c5aca68b296b262c897e67c4c4b895b52d3f18f2d658cb488b1735d4614baae22e2a5a768d8a488909616c428e51aa62c6591b0ad1762bc498c317913a4e4629311226a8ada36518b94cd1f))) (br 158 (k 6 11 0xa598518a2653713758427c3388310a25cac896aca2b49d12f0765644b45cc8995a324971132764bd5d31c5543a89798e584bb) (br 155 (k 8 18 0x1162f209a1a52712e15616c658c75fcc292d2da1d4ad1aa25e1042e89d2ce5648f92726614616628c9396a2b4458f21664cc5192225e214308ac92e52cc096f54449c308d91024cd4112f07f2ae31c939662965189791b1465ccb7a8244c47cb79575456d04d8b344c5b45996152c5184e9495654d3946144d8b917e52cb69952761d4394518ad1222154125a6481fce38994b44d98b36e4c44ecb089b15a2fcbb92d52c2acac9872ce6384b96917e54431d812968d8c791f2b24ec9688f91655c4c49695931c8d96629a12e5bc9f96118e9894144d55) (br 143 (k 8 20 0x1222e44f8ab2c620c71cbb8e52fe44cb18728b195518e338aa94d1f5a9224a884b87716a22c5949f2ba0b913227c458ab52caeaaa324bf0ac8bf544d48b58c32b2a48e52ba23631cac977172aa95a36a5546591b226a78b19132ce31c9f844d4b2f66044591b29a56caf86caaa5749384e8b52d65d97e2965d4cc97b2ce57cae8c724eb98b18b72ce574a684e8f2292534ae9752aa314bf53c31aaa8bf2b5310d52da574a882ccba9763944b8ae8bb30658d2153c58c5cc5d89753d3118e2962fc488518bf172354558c72cc418bb5252f1732ba2ba5344b9730d66dc9385ecb495f524989462925a4729312c61ca26464aba9792146c46cae94f11b24eb995f62d3b) (k 8 17 0x14e26cb18999872c65746595b0cb2b62b58328ca58aa8c52822aa36462b065f8354b32c659c2ea6c96113a3c86c94d2ba5546285d8d52ccbf53c204488b993f134b7963081354628cd97f0a32b68d96f0a758d751672b6504629635b43555d4bc5cca786a93617e28c5997625a56a4e15a2b6a09510971565dcb384bb0631c31d415542e54d2c22c62b4b08c698318e584a0aaa2c23555d4c4584b294d4cc484ac8b09312ba9f96515f2624fcb4a9a0fe564a68a595f2624fc569731665585d8c915a638baac2a0a4e1ca2d45d8b31672425bc174d78b313aa68d54cca08a696527e5ac2cd4149d4f09d2f658cad9672ba31cb68a79b52a256c429752da575411412da5d49d95d15a98a5e89957)))))
(br 135 (k 8 16 0x13e2b4aa8c316a314498d513f15a60c918d526250d1f0a109117125cd5292958648a515559ca495129a9b8af89729a5bc5a8a5052a9e2de968bb9335445c4b092b524a6aea17615c3d8a529a30c4ec2b8890d21ec4b4a526e5346194ec18b88972464b49596e4a8a496f2461aa9f85299929a4ec60d1f4dd590d916a2ec6384a89717631c388d9192b8898a9a5f8d28a89762dc2ec8f13b2b6535372ba2624dc2cc518bf15a1421a4bb18ac38b731d3d) (k 8 17 0x16e27c9d8a7159226484519512a6534a193b13eb193d1562ba27c4b95f0e519429c7284faaa569230bf29a9885d8a111e21c558528a315a3149f2aa25d3d31c28c638af94d29e5f8c194f2ea5a4448ab2be15a63a768d8a78a79aa2ac2b46c8233324acae8a72dc25c4793e4f4224538d92de1fc5689516a29a4c4478d525cbf11b24629c6a82a84096a194524b718d2464b44b995294ad0368c514a899ca2460a624c8992e29c9f31d3f0a698b27c25c9198b0c228cbf12b29a2ac3f96f2465b89e8971b25644088996a26c6a84b9492a25bc5a81293d12e2dd552fe568528898c525c9193e2461cc529ca638568a518115a3945287328c6486494d2fd1b13d4cd37)))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 115 closedC1_1 (br 119 closedC1_2 closedC1_3))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 147), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 132))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 109), rootC2.2) :=
(br 133
(br 137 (k 8 17 0x9f10225c9893a2b4a087293715a244634972d40ce7287f1925989789513e21c489760d22cc2d8992be22ca781f8a085b2d633a5632456ca994f2b25b4b295a21a0ea2c44e9163564fd2b2a619e54c3a8892b46a96a21a4bca09531aa0f65043390e5d97e284ab8a98bf26e4fc2649f15a33cb18d50591aa30c1cc288d553c3f89f9932fc19c5994f18648c4589717e5685f8531324bc568732c64f93a10d0fe4392f07333c6a9765b833cad1762fc6489b8e52d2594b08729632c25743f0b08a648d9334e2ca4d4b196113e5ba7e10ea98438c31362fc2fc5b8c36cd4d1410feab8a08a0ab22fcb69574bcc7) (br 97 (k 8 18 0x9913e53427d631750c65aca69632965244ca1e29656c028a109718c438ad25417e8798a17e6a859c59c912b62c4bf1661676ecad856936b791b102166284b19aa5a8a318e2ec61c29d9b17e17e28c631ab2ce2dc8714f13e25c3189906734670cad97eb785889f10e18c4fc4389f2ae524a08ce0c6b784394906718ad597e10f60c2849889d06512a3ea9a40ac212e26425c3394e29a53ce18872fc2c44c8a725a729c617e484319a729228cab93f32a5acd54ac5a448c9f2b252ca48bb1492462ec5194e4b413a9a92b2c2574ac8b125a5246497e31d0d) (br 72 (k 8 15 0x16d29a524c690f0b315a16648d0f31a9890d05b0fa29c5ac2b3260fd2b0b794f48c418b32a646c1dc4d88b23630e4b44b91b2cca98ac9a52be595234dc22d0d0a99064dd2b2d456487822c568a716a4e97e54c2fc96a1a14e2fcb1a565d89593721e25629cbf14612329c5190f12e434bb3542fc5885f8b34ac29257cb295732a4b4a713e869920e507a254279661ac5f8588bf38c324a30652ea26c9a8339353062ccbf0bf176b791b14f17e9b8e34c4cf) (br 67 (k 8 16 0x9918a204146628a113eb18d518e0ce33c628a1102574598d518e8786389faba54ca7949302504bc83c9814d44a95a2ec254298c5166132524a085394f2462cd7f2b45fc3793f14e12a274568b313e26c5388b16a678b68d98ad50448cb531ce50bf14b19e4b4ab99503eaf2a68ca9795645ecd19354c4a496a1aa40c3187318a2cc524e553d0f4dc62c6396308917e5da1a29253cbf841a7e166262262ca9872d50f14e1362cc519952be29cd515a21e27c5984194e524434890e25d819c830c229c31864cb32d454cbb2fd2b) (k 7 17 0x1813322cc5853f2d252c3955317d2065fc4f9530c716a27451ade1352554b2d231628cc6a7ea483946485316628c4a99e40c2897f0c096d394a98ad2654116d27e54d2d0950a628429cc58cf0a6728c713f19e2fc458b318e4fa9a13a162264bf10231656c4b99e31c26471875087946678c758c2c6638b119e4f89a8e319e2c44a95a355310b513e31c624a786794925c2a95d3250d14f12a1443944093229c4f8970a321e648d50832fd2b)))))
(br 113
(br 99 (k 8 23 0x5b8af1122fce51412ca1d44293529e4c53908925e2fcbb099136112206a086b59c4e4c097f2b21ac3a88504f19e4bc9b1ca276264c197930d430a08b24bcc5a2626a2643a9794c4ad09b11b2824e4b193b2a65744c94909944c4d95a22c9784c8a688d1168995e1411bc9d88b1320611ca5b8996543943c86110698a6a2ec08e5788993226c518611763a8a70af262618b495d11630c8528453c7391b14613a5644c91b12e26ce50831ca9c8174389430be1fc4288b21c519762fcc5) (br 93 (k 8 18 0x4cc2fc9d0a72921dc4b8e7266508598bf0bf27450aca12e4cc3f8a725429c3b8971ce4cc0b2538e72665690a03b94e4cc9d3543149986f13a2b42f8a09de2c44a88b14115a5f8989411413bc999228985b8951622ac35919256434988b31aa2b44c4a98b12564eca495912235418c588509222243556d10d0ea5fcce9314ad4f13112e1fc48889504598de0d64349882888d284428d515a4584a8ad12221a6a94e578a18811220ea2244889517e4ac9894e1224584587514e6a86a8850d22b43b8830ab434358891220de19cbc91315a2f2a785694e4345941a97d15a4897e11219c2295e4e853cb707389d204378738bf53c519126290e162244538868e70d62443887718a25c8727609d2dc4889714e1aa5e46287121d4f03d102214418588810ce4e89514e60c4893b3bc2144e84e8332444ec868333723944e8912c43395e1fcc3) (br 81 (k 6 13 0x12a4e49a9331062ac5b8599652622bcf30a7262568a5899ac6434b294315a4e49a9623545949c86f1065d45983796e236678264f30eabc88b13640cc5) (br 114 (k 8 23 0x13713112a29c4d8af2dca185389b15e5984c9790d6214538b3136224488af206132899432b44585b4c5a8609a17c5588b12a20cac96d0d62cc20a5a574908ad8ab25e988af13726c2444849aaf262c9889b44cb112319e5343996523629c448790af1c45b91308b1792621cc9194f2ba224a18469162ca20c5588d29c9106711222c468a70c6579132b44c4a18cf1672864c45988b2de378b70af15625c89aba2621bc4c51b1372bc9594e5897e2ee21cc18992762ee60ca68b112a264b712b2ce534589433365f8488b313650d2315e4642fc91931232899862842c4a088b16621c53c6192126626c26c851192624b84293905a204208970fa30c4d93212e26c4c885266508b12dc1bc558892fcc5) (br 87 (k 7 15 0x9532a2149a84c8a096d2b261c7d14d2829893b2667984b56526e4e422c3e86b21a4a9352c45044c98316653c1ac9798b44c9895a27621cb29391321325689c8a49592f20949999529a265852764284883313a264bc8ad254c31b90ce61ca99371411572ce9b93a26a4c44ea7214e264458891672f22cd350991664a8912625697e0ce12c164508a72829c8a78a703390e4ec919864cc9116316e2ac9c8a159429c4595d1d4d5) (k 8 18 0x13256c5889519e2ac6287788329639c5883f89514f2c4998a733c9116e26253c998791422625b8b31a50c312e21c992b24c4598ab106284c511326e226998618b798a33c6aa82b28a490d099605354e41bc4a8670fe2645f8e71de2ac1fca70590ce0ce6a8a78970f219c4c8ab2fc77a262c4598a58732362b655c298830fe19c538ef17ea68a791317e39c7788314e43877842b1a4c93b30c35420c5594e2821fc990d530c914ac4b4a089112a0aa4e53514e042594448950992443a9132fc2dc1ccbf0950aa13c5f86526a438992766195a12a29e61c7d13512a9b9332622c45383f89b2cc1fc5643e889136a78378672649983f89b33c778b3314f3))))))
(br 153
(br 115 (k 5 11 0x988672860732bcc316e3143b83e8c529e564409431531323149a8912fa4e8ab2ccb7937) (br 121 (k 6 13 0x274338a795322c5184dc4593a2c44c8b5146538a994929a28c588b535e59d0f07d12243c284b09192925e4af18a6484b89d15e5842b45887f0ba9632ce315311621fc9d08113a534a493128c57936678bb) (br 135 (k 7 17 0xb72ce53c958c194f1664ecc31761862ea59c1765aafa598324c68c52966f4a795f1f4a48578c32cabe8912de9593a29a4e44089cb7a5244884d8c52568caa60d64e45d93b122224629aa0a254c3e85a92b27c4b8588e518a2cc9c9493245ac3143e853594324588c5534146c789115e5999e35537) (br 165 (k 0 0 0x0) (k 8 17 0x5e455c1994250413119c5308a4e8b30a1434568bc9411ca5d453cab94d16222c5d8b325c584b295a648b50a1176324a795d3544c8a790d1aa5048c9861561f44d88b30e5d48689b8b329e14c3e89b27455ca784493e4e42ac9c98a6a84b987132618ad0509312ac868d505f0660be3546f21a15e63c9785f306558e630cbb2dc15c3399325e17c1c4558ad0791622645f27c4c43289f12a264b30b30be5b8868ab232504bb16136a282534ae9592245684a8ad17c254648992ccaf13713126a7298d2823247d17d15a4dc2ac8c857a6e5992225c1bc238589922b45b8558850fa574ad91912253ce51312ba2645695e12227ca09191fc3245b8c50fa1b4488ad25c9b33c53cac8ab2624e4a085694115659cc916a30c2ecd51671625048c8b526c2824e56529a3945a9311629b853c568995f439491875584558648bb1862bcad94f4642bc4b85198a2d53729c3145d8af0ad13e2045312e232584a733d03)))))
(br 103
(br 173 (k 7 17 0x264338a72cc4394306715a2fc4e4339372cc29c872d426c868811661944a885156314568b528c28c5997613158c579190e24846484c9992d21f4b2921274b084091925ea790d1632ba2643e84ca624654d09b2d24646497b176a18b595d29e4353944c5944e9491612321462bc488bf4dcb52d65750f14317644c2eca18a72c653c2fcbaa5a10e8782389929e57d1327503) (br 183 (k 8 17 0x569a31411464ed6329e39458c5188750c5f84e8bb1463249d89b93929ea18bf0a32362b4648a717e439de26c274518bb0bb25c28c3c9831226bc448a192e2b46490e0ce274518c910e538568b71191de518972861fc9b15e7982fc628ab1e69b9632ce262464e289b96765457d872c29f8b594d30a4fd390b2afa644c39192d24e54314327217c778a693921a50c890a627227cbf0971222c4298891362fc559631f55d16d2622fc8c89c8bf29a4653f0970974dc5f9872d246479a864c8c28c521a2ce60d3f17650c3cc4653715a2ed592c626e9087993712259cb489b89d21aac8ac969322b59434e45e4868bcafa4e4b3a6aa7a262ce31c559430ab13e53d3114f1434644397e05b15e2ac4e86b2c259d3f16b35e61c5fa8653d1340c2fd0f) (br 134 (k 4 8 0x820dc5d9432ba5ac4d89a98d2ba56513) (k 8 17 0x22c968a72c253c638af053a06624cd8538b310ea1a3625a624f313643c28c2988c88750c324bf0e62ae53cb19352822f6c79a72ee292a59432cc3144b8a308514e27c358872cc398ce86928658c2b44b93a28c9b3cc52c4d8bf43d370ab23611252c568bf4dc1122b458b0a2745fa860bf12e2cd1b09711627434a6ea78504a79594dc614cc97b0ca59caca5a8c845850c910fa8d96111b14e2b42448528c64832899122272628c908329c5f93a4383f8972c21ac559367785e4d49671a4574a788917e50c910f31f42056109133a5e4d48f31923283e98b2ba59cd89990a18bb16aa79915e4489a91a9584850b329e2dc5f83e8811062acb518e25cc51372823664649b83a99258c324818ab2c6c08fa26e6148c92228636222448a82b6a9a10a31ccc89b98d35259ca796d204b0831c9ba86574a0a32ac8b093f2d60913029b8c753caea6a1692fa50cb5282282c395d4e513))))
(br 98 (br 173 (k 8 16 0x358b19834dc5984e87d1922564dc992fc1ca2ecb3156284e70ab28648cac86717e2cc634d89753224c4b49596542cca4af253c649de2f253c5a87529c4344e8868832c62746729e13a4dc8b0e717e1cc4e8a107b14e5aa0626e54c66c29881262a796b14f16126e5ad4d6549da1e2065aca326c4ec438991422cc2cc4596a0e63549c8b128c29c5184714252c9d97625626c258e51421924e44594f27e29aa49592742544089d2ece713f2724ed0330c53c4c8c31661322c4b513933e324bb12b29a57c9790d2a629e9c853d392f24e8a792f2ecb70ab0ce1162cc558752d45a4bb3bd13) (br 156 (k 6 10 0x21e5a430c692861365a5591371de29c878c313ab684c88b1ca26eac8a112b1ca2747f1432c64acd495f675410afada674ac8c361c30d49) (br 172 (k 5 11 0x438a798314e9b94b055a26a08ef0ea52450c738c717625c4f9492244dcb1) (br 164 (k 7 13 0x810c9132b487993635a0e4b091b192618c18f30ef3625a46189b504818408a69862c2738d89e6146354619de46416e5a4778a746c8c9611aaa78fad48508c30d21f4584bc9a530e505ad0892063cc3a8811421a45d87d0690fa1e8e56c56d) (br 166 (k 7 14 0x26e21c4099130a58c46c899864341cc6194b5ac50d4f02725630d870ef29ea081c88daf2724c89630891622aca3081362256704d8969634b50b52de54c519c130a30e324e09992362753718758458c4ea56c08cc98108a6142747789f53cb79031413328cb523e85e4991422c4264329c51621d4584d4b4a2087d071112204188898871d4e53322964dcc39a52f20e43899914329e61cb199926e65c7d0ef21a665912756d) (k 8 16 0x4aca59231e6192208408e56c42659909d2f21056912329e5e49b9992866c4b48c317917e2fe2fcc698e898898b08d64ac584a796f46c2eca73cc2ec4c9de348d89690ef30cbc89b03b2ce19cbca260c22d4648994643cc1156112b3bc8c8fad489b8a798e25626c648991043e85fc89abe2fca7a3616657c5587d39c6d4649e62363cc7791310222464857c9f1e63940c8c91f59106b17e27c3bc638de13a62c7299923628c7d5e5810a795f27431c5d8b39432de3bc612243ccaf8c928c5bc3e8b091330e2e8a5b022758d0610a312e46c52d7b2ce448a16c56d)))))) (k 8 17 0x2a62745995d2862ac4584587b1432a62ac7f1462cc4ec773bc8182b49d1aa2ac5997e1922244695d1561162d4559de16313a3b8ad15622cb717513a53c2c8b31de48a2613a50c4586a86a8d613a3554f14f224598c92ba2acbf14621e5e4ae88b2dc871312562cc43c730b313a2243ba1a3541aac296b2064595e07f1dc2bc4a9350fe10a1161fc578a10e62044e92aa6886a76779232061af534c1a2616a21c3988113a419861560de2149689517e1d49da862cc5189d9862bc20c9198314f1862448117e4649da06354a7))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 109)).1 (Nat.shiftLeft 1 113), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 109)).2) :=
(br 97
(br 99
(k 7 15 0x1cc830b22749188512e3942e4d98a10b91423959d0f43f91910b2762ca4ecad0e521626c568d9294214328418551ca568b921d590b4a9a5d4728af14229451d3115a19e1caa69692a62baa3a6a14a2ec9aa820a655c5b8bb15e9ca2614a2f25244c9ca4d42ec678831728c821c4c9352b4c68a50a52ec7f52c174568850ad3425e4a19ca2bd21)
(br 108
(k 8 18 0x2ca44c9a8a6a66102164869390d64ac23c43a2626226c4b90a628338e50e50d61e49aa960ca23c62a264c89892d27207f1e4b786b176318992941f4294869131764786f23e58895898a2647c56ca796d2564c49694129421c588410d2174274a50b123c598994d446c5583588311e438a531447c899392da1132ae53ca98914e49a8995f49692309925a48c44c9a8991595a49d92325ac2866504952bc504528af25a12a2045785793a244870f214a574c79790c628e4794f04d2628fa9625a2cc408a189b30a21a9692a5893539c0b650d1b2462623948713b29a4c44aca79433cc918ab12b2c25349526a5885d93b19548d5929c67c1ac338730f61e40ee20c9514e0b54d1222e8ca8fa0e2558439591221f4538510712ac4a8958438ab08f0ccdca6a254af274164958450fa1bc418ab14128659c419312724384189d07e4aca08ab254c511b09d141262959394d42363b9473142bc95264bf)
(br 114
(br 87 (k 6 13 0x9d92129a4c4a488989597e2543588f1a4528a71562265e44ac989492745587222c53cac89591f4e4ad93512b4b49d9232c429a4d51316225499) (k 8 18 0x9989926a1ec50d2112a10e254c50b309623e458a6a3642c18c4591f2861e4478311661e84d8b309e1cc4594356c2cc4c8a613947c9691313a4a9622f20641696123e524a093126a07f2369890b1212628f9132441141c97d13a4295a07618c9888b292464a19561211362b226c6f23247c3f93a2960c49095a0364648f92a12a5283e91b1652b25f4f308f21c5b4ac95a29e52cb396f0c247c4a94a3c8c684286752c4a93223656cb79230de13a3cc5da562645b4b994b47cb12dc2ac5f4bf94f07f2b4528992ca2c52b0cf2329d8bb0b394d2544aca79312c51b0952422c50b29c1bca488711e1c43483786912b0912628da9220c791231235d4604ac94d14e25a104989590a6488ba15450c968910aa4a84a8552acb115928254c504a7a460a584d47c91156a495a16247ca587115648ca508736611648495314bf))
(br 93
(br 83 (k 4 7 0x14311e21a508812549584a92326a35521) (k 8 18 0x8112226c2749a9191564786709b10222ca3841919136a68ab05929a22c0cc2e9021144d89115a4785c8910ab2947744c5349a88515626c23c34885274488ad4846041bcb9262106274b794a50cb115919f0a24588115a4b44e8b7841ac62c6218559162f21152d1dc9509b08b0ba18c4894a2b44a8fe05512252c588b910aa686310607e1aca59561352c44e44e91b286594f31564b85589112a204568a69622a69a90e14d14c4649894b2927987b0b119cef0428c5484488ad1622946f0ab13613622c9a90e254908fe738428428da1dc458951b930a19c2085d10a9081dca51161752da584ac94d2720e252b0a4a962226594568d513a6e4528438772de232528333724b4b1244af0970f61dc52844c358ad26c4b8a51bc25c7f1750ee478204a5851254528f32624e4204478770810812543ba9a8984a92b0c505ab6885484a112b27215e2092d18314223c5e55b2624b5352ca10260ca52c4b7))
(br 87 (br 98 (k 7 16 0x4789c9562941542c8fa2725a4ac84b15651c679190663cc294198cf1244188c87a4a84187d26222c6d1392822149885d09e19c524a089d1e64e4ca8b208332a294428b20d21c43789710a3688b44c5349189d96107a214bab0a504951992da2547353914a4c4b114f2825e4c282594113a1b41b4208ceb6947484a1) (k 8 16 0x1320cc4b4ad0ce33c438d516d14a5083585909646c4ed2b121272524852622620c43f8691aa9a8164568832b212ccf25418c9d86b09658c9c95b2565289586b0e223c9d8cf0fa2ac2726792a2262fca52445248d8ab01515611e094734d50da1f4b28791a41cc4786b0e22145119c2149ab725081651326a33c3388710a4c93a12d2723e86904b1062b49510a276564a388f096654d5195059242154558559aa214672841bc538ab17e19e5f4558872549111334e5642acc29aa11428456a6ab28358ab2ea16910a2444a98546c358ab285790e44342e886933654a79390771562d24b52b01c9816c5390f30aa4842c8fa0595349d9390924b49161451c9690d272678ad8ab0711046f4c0a5a704be89c94f2fa58c8f82e87d16912e59c674ac5519915698a6a25a1474ac2d91b0664c4f30f325a43491896a3256d3b294b1)) (br 86 (k 7 15 0xa486b17e20c3984d2720d65249c8d22649684c92d2e43c89c90a0cf1de4c4559621e43584c8b726229c738ab66c44c1a4992625256f06b2421d8989410aa19e8d97e1062e52d4d46744092b1065a48996d08308a9687926a52495) (br 121 (k 8 17 0x26c4a92b0e612a1f44c8fe0de53cb285b5fc4b81784b0d626c3f84ba262fe26d1923c28e1fc97282b78a992b11e2a621daf15925c9c97347c23c4d92116252cb287f06f0fe958ab1752ca12e5591b47c0e4cd91b0621fc3991f464e71352262541b48713252c4789a89b1221ac458b32421e40d9391623384591914a23c730a529a4d43999529e29e2acb31fcef0cc98a21421c4b94f44c9093509518a2649096627208c418912c4cf16528621c959350ba89710a399392324a8ba935484a7) (br 72 (k 6 13 0xde23c1cc3384b17e144990f20e2348558872563bca383d8691563887f14e23c9c92a19e21c9092306b10e254508a72925591f14910e51c679392fcd507f10229c29c630690ca39c4191314e22cab0a74eca5) (br 156 (k 6 12 0xbe88b34a44c438a112b0b22c49d92d29454cda84ca9a53cbe99d26614a1e5494d4524598a52662925092d35444cde98114a564998b15942945bc67aca4d444c478a728541) (k 8 18 0x53cd197b2a60de4ec7395710e19cef0ab1312c44a87b33c5642788514a484a708d84ba2650c9099e39c5f8a11aa0278631646f2ee2fcb71351aa0b4a68990c62fca70152ee68cd993313258847d352ea2c4778850d64344a8c51422942545086296529247cb90ca5044eca5164484a720d4711326646c1f8158b30f65fc6f29629e3f8990b10b11bc3f9ce2ac2ae434318b30fa9a8c51aa5f8a714b1622fc1bc508b122c3f8a73bc9d89883f8bf14e2e44aa920fa4c46a9652823142fc5ca924385f9190fa2e4909412626444848693114e999495343bc504a493508a1845297e216898b12649d8b212a0fe19cef14e10b1ce1fc55a6a1546283c8c50aa2697e4184187f06f2ac1142886910a1fc1fcab0f67381e44a8fe1ecb711b2fe2fca712d2b))))))))))
(br 153
(br 108 (k 6 14 0x2c4568671364c42144d9ca61c294e711e25c564988911ce4ac568a52824bc8985989b1125045692f1bcaf14e08f25ea091f21a4c4a683e8f329a25e28c654950ea2262994d2ac5295e39cc5) (br 106 (k 6 12 0x37845819242628b30f2256244469722624e4ad82886311e254579761122e4ab2dc0670fa59491116314af1472dc598b933c2449c931172484a7) (br 103 (k 8 18 0x9d13223e9d88f98b21a4c43e8428973144c91636a4dcae93109558c729562c652c4b9471ca2723944e55b12e52c7315b28e2b44c97b2bd131311ca2bc2a8f3272594a384496328e29cb28a395d30a68c9b91f10315650cb7a624ec909ca4e458ca38e50af12ea6939254b110a15629c32885166264ad244564a39490b14c4a794326e0f62dca583dace68c2b41d9775ec2dc5685b8e515ed28c6898b326c1e6628ad26a15a3ccb293514b1630b219a2623e58891274b9) (k 8 16 0xa695f28e63ca787b1569591f24612a7983382792b296798c589c9492b21ed1f2945344184313a51c8fa2626c979462564342049d22619c4d9761622ac4c9ca09613c3a85c8de1fc4587d06725e2264bdb51ac22c3e9594c41d4971310de4ec9783e95625cb112f095b6a1f4459312ac4c4f312e528249212725648f9231e60a250879883142224b91620a244cad92304b0da4c44b8b92ac2c4f314c1ac5c8b1059162a68fa5b95e0d657c4c92f1063cc5d8a592b25e27498965294588958a49592fa5049526e26e9092f2bce7))))
(br 160
(br 106 (k 7 17 0x44c19c3a8770625947d11626c4a82c94a0a717e9c8a39530b257c9c93b4ac5593a0de19c2689b11e11a2ac4a8a30c50b25ccb094f22650ca50872a618c918ab1bcbf11611e539760ce0e657c6798a26c258751661665182a93111e10e18c478de14a2544b94e5d9022bc22c1e8ef0c211b4ac4c45914612a0f4af12e5b9420e622c519231432be2869c9561ec51c9187b15622c3b84792b29c2741c95e5d8b2898a8e29c4593913912a5f99e28491) (br 103 (k 8 19 0x204558b323229e21c398813cc5f43a8bf11e2cca392a2c611c2bc898ab10650c5f92aca829c558690de1c4bf24221ca38a395e0fa50c559020fa4c9ca4e431c598bf0b3244408b18c71062ac598f3194564488bf1562cc579cab28408a39792c2264b196715e20c3a8ab17e4e47d0b31ca2fd372921562cc2cce396f2645fa629a85d4909592da185470a30fe2bc7788b3cc4eca18c399d2ceb2a7223259c988b317e17e4e4b1a262ac3943e87f1564d9320f626c2d8a391325c4184e98e1ca5588b1664098a1222fc358a31020d21b4750af1434849c8a7143264e50af08958c5b4a18a7102264969ca4a8988554d4ad) (br 99 (k 8 18 0x2962fc4bc8d8de22c2fc176b79432c64e47290e12f17eb7a4642c1ac8b04f21608e5f94ec183d94f3065bc568e50bf0870f65d8ad48c85b2a28e4640c94f2062fe2fd3757c464978a19391ca29d830e542d3b13122615e5f94310621c2de50cb38751032fd651b114a44ccd8bf4d4ad16526a4bc9da720f623c21c9da5e52ca19ca4c84e8a326a2fc598af1162842fcac94b13640c9a869262154ad17f17e274a185f97f1bc458ad0612964bc5f86f51c9c94a15e20c1d49795a4e49939c4bcc990b2c60d26c49891969c2344e96f15ea695f13522646cba86d08312e28c1064386d284af98a0f642c4d47293644c9d16721657c5199b27244ca51843946c93915a4c45186284d8af144518e566c28d6f264b7) (br 98 (br 87 (k 6 13 0x9b0c490851c690da144a126225e28ca6887364b709b12f19cab2760664eca508705a1743a8ab14a1561d452939594ca8978a329a21c9d87512a372529b21c47d0ab14226c8b) (br 77 (k 5 12 0x12a46c8c88f0f31cc558228830ce4b83794f12a5d8a30bb1569789906f0ce2dc558b3116264e7) (br 82 (k 7 13 0xb312e10e3bc5f9760ab1ce5d8b31de28c9d85d96f1de39d9558c4dc408e70bf20c39c5f9764e85d9160e71de2fcbb0de17e17e20c738b32de4e9320b21bca10772762ac3f84f0de2323bc4e8b326450b721de274598a106412a21819236564458311591ce12c4193a40aea1de0d65bc558e712e6c8258830ee5bc9c93a2ec3644e84ea729b83e85d8832741890222d65) (k 8 16 0x14f12e1cc1043491225e28c3f8972846c83986b12b28e4b8979b22ec518de1b21b234931264484518d90e50ca1b440a621a45d9656c44849c88914f1b229ee29b5272a689b991232b28fa2a658c449652324c4bd88c9311f5590890d925c478b312a264558bb2fc458b18670fa22c4ac3088b1561ec6c93a2cc478991427381bca11b22544b88b1662fca39de13228c988a112e09e28d5912b2ce0ce25cb3a9e17c4792f12113cac8e61e61cc259391321641644b899364364a31f457cba94d0d225421c991162ec5597e11625c508bb3bd13)))) (k 8 18 0x1bc5595f0a620c53a624ac29cae8e52caa18778ab0ef5644389744c578898b32561465395a2ca12a448d911926e364819432927283097526a364458a188f21ca39ce12b26e19ca48454d44d4439b22547296e09186514e50d651791b2224952444ac45843956738a487f2262544b96e5685691321625c1c4d4851dad244236b69b20ce14c4591b28e518ca29614cb486c93921c4582295e9a81d457a56ba85692a4c8958af28e4e428c3a8b78ef17653cbc96727250d2d106e983185912f2bc2d90b07528c3888f15a81851a6e17642caf88d9232164384a95628e4aca99231762741dc4a85d90b0dc598ea0b60d235956308a72444ac448ef14f175216818318370fe4389717933a14657c4b8ee18c5d5b951c6453927428e958630951225595e4c94a5f8a1)))))
(br 167
(br 76 (k 7 15 0xa4879059879195350b31d44293909c9431364d4b139444cbd89516259c2cc9b11657822c3a94326e3525a43aa92b28c887d29a172ba9bd0ea9a83187f1665293912b11646c7387525e224af2fc4e4678b716610e26c5989d0d252420c5989b2dc3e9ca6282bc951224c452c978bf0fe274898a52626286d10229cd908d95744c458e713518a62c7397e0790eca191b1ca97833c89a6a39c98a9663923) (br 62 (k 8 16 0x9a85b11626c44c589722be2caa39632dc599390af89512e2ccb710e2163385cd3516ea39392fc62c9c96d16557c598751392da51cbf1226a85c8b317e29a2fc598d54849893931425426d350f313759498879a6a4e49d0851225c8ad89ca4246c958b92c211b2562dc9711e2541bcb1136a68b38b1594c507313633c8d8751162cc5c8c535421c968489162948d8d50c526a534458d54e419cc18c1b2655c60c5a59351c8d9534acbf2bc25e48ca515f2244588d15e25426c8995926220c578b333c594c5122284e51472ca4c44393911a2dc7285b85b8812cea6931314d9) (br 83 (k 7 16 0x51cb29230e52bebc93711b1ca25c9587b2c44e94d2160c65b88185bac642c19c8d9e64e446ca19371e642c2cc9890321c4d9ca236434449372bccf0592b25249c8ac9312424e4a490b244176234b719e408b314226a2cc4c49a9212ec284af272da8b90bf2be4d4b3aca6a85b83d8b72fc799b20ba60ca389b1952be4c5230af3065642e99e484c7) (br 69 (k 7 16 0x59898939294728b10870d22e44a8f32922941bc438a55644295e0f646c96898a462e421d0b05691f2f25949a8488672743c93921c628d187111e2b46295e7397e15e15e3bd2316642cd50870f6244a18f32c64e44c43782d04a2fcb31123141ec438f31225c85f89509521c4d84d85b10e1c426c9d18a254429667286a8b918a6444d9212b640c2c51b2bccf15f147226918298a52967394d0b933cc7) (k 8 19 0x5089b21612e20456c730f6278899214ac5985d92325e25e5b9ce2262be3cc9c9132745794a0730b626c979232be5787b16658823c392561ec488488b12064ac77a261ca9785293112a2b256c73895534c53643bc959932865eca992d2362b646d2f0bb1ca255230f628e1e4af8b942c2cc32a69c6728695851ca9a565b4628912ec3d9ce0ad15e594a3a3618c21c4e8819222cc3a97633618ca9a5642c3d94a1ce4bc918728c63148588f166166534d912a5b97e2564dc3191b1492622cc9c87b08f2ec4b92f24651c85abe2c642c5b9311654ad95354346319131de40c2dd631661123145c8791667989aa7212a2fc489132162cc314598b11224d9ca1221e62449b05916647c9b9492628d95e678a39131672262cca50c529a24639c508730e43a95f2ec678678a51ecc7)))))
(br 174 (br 106 (k 5 14 0x1561bc4b85916e33c598bf0c22942fc48a7216e094af0a716e5d875) (k 8 20 0x7725e48c7385289956c45856c448a716252a722e40d42288d0aa26a29c98939294ad15b2163bcba9350fa13c1544886f2e45388b15a2ac1ec578ab15a22c9aa72518b28989652b4488b90ad29cbb03c891294388af9232622ac539622dce515929622ca389d95e23e59c4c9612b65cc4d9432267289caca15e5bc89a6a2ca4d46d14327216151cca9394d4c28fa10e28c3a8af26a2624c95a0f32de5f5352325c99e2be52c819a11ca1ca52d1f16e4bc394978bf15e9c91313b4d48c98103a9ca4e4ba9195b4214579952ea988568a510a664ba85909a2bcb90af13626268c508850fe4c9190899912ea1fc8cb0a2625949cab250ca51231124842697233c8b07915a2fc7290b10b13621a4e48c93128631a59472ab23c83a8790c62648597e528a18b92426794e6389894d1624d48688988986129444c28a6a1e450ca588331a4e53129a2724d49897e4c89c8e51f4d9)) (br 83 (k 8 19 0x9d17622c5b83b89928e978a39612b6564c296532a534589de2ac5a4aca060a526228c45a8e2b49ba1616e214598b106510a2b4a311615a2543485d0ea2c4328850651ca4dca48855949c931244578428af2e4cf06117e1d4679390ab25646c8589c96e2cc9d1472764bc2e5232ec284af35450c564a390d4bca68a3079286274818bb0992445797e6c8918631de1ec45855852922568779492862acbb1ca40c858338831ca2fc2dc5f9321ec458ab166112236b29220ca1d44c8b715e4c49a95a29a55c4b9591e62448c8d5aca50c25a5654315e0c221c238971222b531394394a192a1474c4569374d4b112f2c621c418911e6484428429372bcb933c286534a3a361ec394ab08d16e4d48694d2ecd91422163941747299e48c58cab95f262564a189932a1761845c89d13242c568e52fca531d79) (k 8 17 0x13a1d4578950c7394b282e8c70c71d45789d2ca2b47285a1461160c45b89798e20c2489713a6284b88330a2bc5697e528798578836c4569720ea11b2ea528b915a5f92215a2fc5b88332a3cc5c83bc6c87d23619cab94313a798c70c713aa398a15b35a19ce29872965ed475d41e65f451dc50f338a31c86b62628b18f35d5494c447c869311b152ca48e50b70ea5bc568899ca6385785694a4c4729b21460f631ca51162e45789b94915e4c45295a5fa6a2325a4348d90a313a418428970cc93a898fa26c614b288726a44c678b718e578458a318e1462fc9a88515e3397219e0ea3298510a3649111326e5bc1e84512a2de2dc578b32864e8a591328e50cc516d29644cc73954d)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 109)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 109)).2 (Nat.shiftLeft 1 113)) :=
(br 119
(br 108
(br 98 (k 6 12 0xb30c91ce8d8b08e713a7984c4b313913a4fc9892b1e6558c914f2ed131592ca51c918a7a824ec958451411ce27c598a31f45395e2de4aca38b30ab2364ac89aca25e6444f8a5a5614eb0a62614a5) (br 82 (k 7 13 0xa08a787b0c64ec7991746c5385191328e5bc51cad96f4b49a91f2044c48b8af03229c4a95610e1e48f8898de29c518a593b51c1bc9693b14e5d90f31c3e8a196722651c958bb2da5749783c8a793715e338a0ade9a87996d12f50c9b92b4b4c9) (k 8 16 0xc90bf166378bb1371e650c4ad4f2642ed171793222fc51cc70870de17e4c95a1762b4598ab0c264a822c40b42bc5f8b31463e85982b8de45c9d282156448678c71664ca9a19e2ec959411225741568992b13ab6a7213928e45c4b9320712644d88913a558eb86b0f326e9689d17e678538969a92724fc9913a6385f8ab27e46cae89d3246516712e27c978c717e2cc439b72561924ac638bb0a32fc9794e2ce584a788d13e2bc598a79132c2104ca95a29c959315044e4599312364ac4f83284121a4c44c51b27614626cf333c28e348a3a621068d93b31c994d42b44887d12b0fac89610c95349c85189929a1e58526242848d3921e13e39c8ba5651c5048d93b0ad23e79879a7230a4d43cc6712e2acb111b2fccf11b25a2bc244b114e26c9a8612ec95)))
(br 143
(br 97 (br 149 (k 7 13 0x4d4a99472922c650ca394d0a687f21cab0d52de5a4b29352a68797360c5bc6a95315630a5b42754d2d2ba93925418a6157d1720fa594ab94d1160872ea58cb288b2ad854d4988be94d4e4b115328e354b294913ea585a8b910a314c2862a7235521) (k 8 15 0xc717f292a58a70c72963289d16313a2b2434ae8b14e451ca99692ba9aae626a2c4a99492b46344e85d8b115e23da72a60c25a46388531aa69494642ac1d84b0f61565d8558650ee26454ccd8b79769a8c1a42b98579672b65dc438cf0bb1aaa39531532fa9a94d61433c4e8b11474849a94b2b51307f2de2bca988b2265cc54c4e93129246457b5628c29c4e85a89d1351022e55727ebe8988988d6565532deb589a93930a09d11e9cae64645694715d30ea49762b25cc9a95d0b995a194b58af5bd3b3cc28c308c72ca18ab18790b114a274614ac87912a28c908b14e4276439392d21e4a599b524ad03c8f32763155916b276574588bb0b113a5684118a9094b5cd43)) (k 8 21 0x7b15e2441ac8694b15aae8a196a2d21744f89521a1aca70cf2ea354b38c70cf276598bb1461ce4fcae9431065fc648b31765d49a9672a631a2b4b4a76a48738cb91915e5d88c992a688c89119e19e28c538b12ed3146c324488d52ba50c5c9350ad192b49312965cc2b49f89727213c4e8c707318e2c4439771225cc31c628b54e45694629a52cb31922eccf0871aa2bc33cc7176a385d9731222b46494754d1314310e564398b9963262524aba362b22b25b4b28ad26a4e94914624259cac90e9b85691923614e4645889910a5ac9893a4d4b91472b2172ab94912112a4597630a19489850c4f2ae1949b9692d4538e28a70ee0fa5bc9bad69c8c28a72b2a49312e6628464529622ba67452a4244cc93cc5244fc87969292c192114b1322c4e70a52922e69094b2ec29c9c89ca4221ca59923552b))
(br 103
(br 121 (k 8 17 0xfa2c44a8c32863142b45391928c2ae504ae8a71869d88c93711328cab94946ca796a0d62824789098b29a50489a86524bb18d2b22e4448c32c250c4b4614b09160e622cb098b29e8d90e2c262cb789a87312e8da261394dc8d96211e2b44c8831865f4c588caf626c8d8a1939232898b68b92b24e4b1274504569392862742e45989b1ac5897629607a584b6a362742c42c4b51329b8568b52b224549075112264264b514d2c51928d651350a70ca44d6b0f22329d94b14b21c4c49b05248f13a5d84daf630eb593b5bc21c5689914e26c7388b16248462d4b2e547) (br 141 (k 7 12 0x4c49a949112292292634b32625a8448ab28c524398911492ac4d85194910e56c589660b22da4dc969192cc89b1a5683f8a30de28250ca7a2613a2c4b906f2de5049b12d29645c45cc2a92292b796527616f2d498a82c68318a322629a4b4b91621622fc519135bd9b2ec2aca191304e92d0bab28b126a214bb18e314c9) (br 157 (k 6 12 0x1944895b1432925848c86a916a393915a21a0672d621c8b24252d4714315a5aca4ade4e86a9c907a2ac8c98e13a1726189b1692c65cd613162ea1225d49524252d471432d2484b5917282464a4ade5d937) (k 8 17 0x29e2c453cb99675bc2b45d96129aad8a58b10a495a35486ab653c5fb360c0ace1c4ac8b1594ada72292292c28b98832c24c4a098a31c6a84a8628f62d2ad961176ac84e8b91aa5052151c584648ab18e2c652ca095950c2d6b1a6a1693525349d4e42d4619632f615a325772729f85589d14652c28d2126229e50cad29a2c6584ac95d18661c2d4a595d0ce50cb1a624bca7837a6a5d89a8b50b53546bcb6ad29c8c956c2244c45d93512e2fc64969232a685da9e1924e4c597b2b69f81ad631922ec9894d50d6f0792864fc0945694319c1645c8830f62b44f88f2741acc710d2e6354a095d2c21ac6384088512a23c5685a95d0b5434c58fa18a23cd788915a1ec2390e2455b16d2c22b4588c518e2654b28c20c274568bf28c2643098e4d8a185ca2e2ea1362b44a8852b2b99192966189789113e50c518672d410c56867504bb51d13))))
(br 163 (br 121 (k 7 17 0xce2bc478a517517914a2849886752c464a32425c8ba9430821b48107f232a48a692b37a69ca79752ca4645d4b288f10243cb9ade54c9c8228670fa50ca6a622e4b114311e26c9585654f2cab08519725383388b1422e4296478950fe518a191325652c989732724e84593b25629a5c95e13a2bce71432e644ca494f14a224bb3142da504b09192ea534bb15a2945c9351612265a48c9392c44d4a1a421193161fca992d2ec7392b52cc9) (br 93 (k 7 14 0x6389d25a282485172ca30653ccc96325a4854d161272484434bf1925d4628409532c6575410909865cd8309516a37650d6918f31658d4b53497a2613a2bc214a09ce1d4504a194945c204a59990e72864b4e49213325ca9a958ba92b286286464c90af13a4b49a96b0c25d443c9c98a4a8a195d484314c595d52d3b) (k 8 19 0x2748687d17261c5a8af1aa27c538869622764acae9752ca174408a19420fa4c45089b10223c9dade262a98a687d2ba5641c9391228684c4a692b5d4c292a15e21a50c95a2e21a9d94a29a4eca7a6a15e2749094d12129a228408b910e45ca6a9229a524a08ad96956490a862b64e49094b48c4349c92115e4aca4a76628c714d17e16cbb95b22e66cac85799b3729185293518a524354ba96b3064e92118e9d8e198309d2ca20caf16528d2b29cc308b07224422c9d102434614b692a2b4534a5a6a0fe46448495a2e4c45194a14a2bc3a9173244f845845a1a2e42bc5c92b0f64d97e25e1ec4f8af29a22e484a68158bf16a29a1944c97317e518af65cc331513))) (br 98 (br 173 (k 8 14 0xa59652922fc52ca69211642765943f8ce5ac2996a1ce2c4af11716a1d45389d2ac12c9f9492d25cca58a487315e21c3a956518b295325e48c0cca992321c2461cca192b14e3a9565345a491a7629a4ac73a9e9c84ec918b32ca9c85fa9217e484a793f2923029c8298652262bc3687717e5249c9564e99229e4e495a1e14a484b08a492130c1cc5185f8a3524899214ac2a6559131532265bcac9492c253ca1986988da9134bc5347392f4e45ccba94929a6548b90f4ecbb) (k 8 16 0x2ec619612d214658c58d0f11b30258c95ad2a18cb8ab15e39c53c519e658c95a7e2862cc2cca79e69b8325790821e6c885a99d08230c52d6118e3484c8ab2ce674b08c70fa28da909914659c648a791b2863e8bf0bf19217e31c695e495b021e630cc68a1362224224bb0bb31c284af5b431c4489914612b22e25c4588129e44cbb1923094a112aca82286264a08c71e60925c8b318622eb08619671e629c5996918e2bc8706f2ea2564349914a504448504bc94a224d48a10fa308bc86b14e504d48a15a4a313f14b15654c9b9754ac5991b0558af13e5d8a322430cc92fcaca922a62bccf89591360459ca6b5221e504a69372462ec958458a113229a50c8b962274ab30eb699d09f1aa504614ce8a31e62ed4326e2fa4dc4dd6d2c55919f52539)) (k 7 14 0xc188c9b715e0f69a939534a794b22e2962c49c92114b6bc4e4a4b3a22654c9a8e729625458a629584892b2721222951915e5a4181434b1a321621ed2b254909494ec15c9c8c1a9232ab0a861364ac9092f25a5245248d94b2264649694a15e44c52b2a214b28a792b2264bc53a6a648a98b322e14a4d4c92fe25aa183791715e53455a264acbf))))))
(br 121
(br 103
(br 155 (br 92 (k 5 11 0x5993b2964d4b390e2365349fa2626a9089a82da962364fc318ac93521625c8f1362cd132424e8b1) (br 77 (k 7 15 0xb796b27e58cb09190fe2b4598969430b353c4c53f2c43642b8970479652f299b4a21c368cc8ccb1e42ce693f2dca48b30b11662244e8a3315590b12720e61e44893e12a534628d21465344489f465670c51023244a8439662b418c2d87f13e2b459a9e23628c9944c1ca22c5b86d564b08c5ada4d521) (k 8 20 0x14928258cb78a713f16627e53d652c4a18288ad2de6145258b16d2c647c1e44e91928c4ba76b382544e8a32626286d29230e22c599572da4b53b2c650d591351169084c84a8b51b2a791916d30616c3e98714647a9608942c9d91b14b30e46c1b85b07a53c4487f31e27c7b0652b24844a94f112458478731122b44b8408971191ed671594851f05689a214458972365385a98b2ae22c365850fe23e5e4b388712a28d1929e0b62044c94f146569212cc07a4cc4f89714629c8913313222c4a861d4d0d66248d92d2d498a322b4b107293314e4e4b12426492230230a52d352c6484d09392c2564302a69393144fc5649f9812449a9212322364fc8c9612425657704aaf8989432724c8264628b31353651b0f62c21f4449350892c29f97342d411a32960c65b83e8b115a4f83f8c50f258c8d8f626a63c439c518a16cb353d13))) (br 143 (k 7 14 0x5d462862963266a68892ae48459c1544a8912b2a79732629c85692129a22cb9a7e1662bc5d8ab96b65c909a94d44e42ecc895932ea696550c4c4a69672e655ca18e52ca8c88c8af1762d4c593b26a29a8985695d26a908539625c89f9470a2644b49490af3144649894f0a24d49d18b2be17cb98a70d626a5249889d122ba9461472d2574b193f4d456973262898a386b2322e49d89d93f1f455ca797b2ba4fd312c51b) (br 137 (k 8 20 0x564228c5166214ba8b53221fc59c908554fc59cb595f29a989351355e44fc3f8b32ce33a5cd3926ab28ac9431ca3151915f12e15a4d98b2162f65d8a19652be5642bcb597312e4d90b09f2c657cac9472ec9d5bc50c578bb14726a568b794727e594b114707d4d4a5a9e0a623c4d8c313e2bc598bb28612e19c5d8af16650cc91352b541135162ae89a8a194760c25440969504b55844fc598b99912c26744886a5610ca3144294d2d658d7b0991225ecb09665b4322428913025b432895364d195d28ea0857ccc9951f459897352604244ae96f5cca5a6a1365b53146c50c2c2a586f18653c6916f28e8c8a194d2ba215210852ba9889914f13f10b176a78c8a9a2994b4d4b9) (k 8 20 0x998a69410a32e6c39334ec46ca586d0ac9624b44591b2965d83c91b16239c4194b2e6618bd94b2362de9694721c5c84a91b0ba2e459ca38c52c45d88726c5cc51d6b23653a9e162534be9592ce5845c9662966044399914713aa69851021caae83c8b129a13ab0afa32259d6f0c52ca1accc85d1625ca8637a1843c8af122604504b39432b468448ae626c59c9999b166ba84c98a4d452c394cc962534a39792fa13a504be8af71c3e95d26a13621c3e8af3145689a857b8e1ca3155915ab384d8a728eb984f99930e5f4b68bc941296604ae9472da728728b13154358452c599470d62c4a197204e8a710a3650b18aa798346d31))))
(br 97
(br 137 (k 8 15 0xa586f0fe2d45d8a309d1320d2a087d2ba5649c8bd94f0995045daf26c8bf93f15926abc95d2821421f46296a4e420ca097353d4705929a6a41685526a2da59d310bf93f12a53d4b2e625c41ac229653c478972e50b1471851761f5352624e51f0b52a620c4ad471b229e5d85d8a09b24ba2e2ba4e49889c9652b253d692821412d62ecacaca10a5bd2b262629190c529a4d48c8bb1622325049703b2361ec5d89588c94d2d28d96120c9d07915a47a8e16b53c594ad1472b24fc9c94f15ab4a3e5789c97d2b25042e4518bb2c252c4189742c5785d8ac93527e15aa195627e50c23d4f15ab78b947c9f) (br 140 (k 7 16 0xb930221e27d4b146092ac8b104f8c51722c4ac953534a484e8e514d2ba39553332a184ac5d9492bc2bcb696919b15ea48b146c4fa768f8c08bc8b12aca79312ea574a48b91461464ad4113b1414ac878275652ba21e4fa861765949595d53d611752c228cb295d16253d9904e8312c4b384193b524988989414ac4d85895909b1625da9ea9a662c22e4ae93118a16a5ac879462ca244b19ab302106274cb99f29e2bc62af65849dab252d47) (br 143 (k 8 22 0x27e2b49a94929a4ac264314a312e2ea10c459763649f07f1622ea256518872422c4772b258c4795e29c55c4c4511912aeba8ab93326a4fd211622662b4909392c65cd590e52ca19495895a9a2725645a93315a90a864e84e4aca9e2b49d94329a2665645693529a358ac94d15a1f4508e7159286534a494e2bcab1332861565689f935286b994f09113a5d91eb78c28a31621dccb8bb2d65d4908baa5613a4843d88b1b22c43f8772ee15c598bb11e0ee5bcac88f2acaf16d2622da5d96e1214acb594f14f256b789a8d930259c5895d614a19595a41b29a92b1594c44849a92b2ca5bae613a28cc196706529ea485d93b5350f54c5946284bace18a5cc738a395329a1e8a713a518428a515a2745a85aa56908b12e41425257d2d22d2bc85a94f2745d49f9353025b4a48b51852de55811e16e418764aad261d671af30e29c2dc478af14e1d851ca494e959462c51b) (br 152 (k 8 15 0x52c4fc579352ac50c22832afa5745293558453c5b4e534a4d55316717628cc1a362fe53c5895d14a5d459cb094f16156452c588a315e1dc5852b14b2ce2c54f31459c9599b2c2baafa2ea4aca797229a575534cc524c797f13e50443c4088b0ce296524a0ace5acb327e2c202c2d89b29a2b252cba8ac9a72cd0f0870e658ca709516221d971751365353308f2c214e438b12ec5f49a87914a2c430e27d612c6879b2a781f56125a5ccb685194e5252b42c5aca09352565cca189a8a32e453c9aaa652d47) (k 8 17 0xb6855a8253426c538ab28c60ca68b92c25883f8a313e302b096d52c504179af09d2c26289a86b13e29ca195729e4e56714d2c233ea09462c2534a189b14e9083f87731e53c4191712e39ca9a962de594a594f27258a6627e2bc5a4969732c429cb796129254c3b85a8a531a5946f1724fc28c5c85cb2e62aea14e9094b51c5cc8b8af26612d0aaa796727e2bcb10a38721f4a31652a6a59b21662846285186b08b2ccb989727428cb919b25a19c1cc559ca5dc4b8a329d0b)))))
(br 108 (k 8 16 0x598ab2964d4518a687d14a39c998ab27211e39c9994621eb394b4dc14a588ab0f228c21ca78794d51f06f22e27210460ca3a6a47c8b96e8983f8a32362944d8529312bc8983f8a9a9a4e4c591b09b28ca5826c5594b2b2438a34c42941c94b4ac8f83499d26e5642364ac4c98b31ab28815b41cc5787f5f42bca391f4e45e53144cb70af10e5ec2cd4b16e7398a18a54c504a186f14e3991b15615a294a984f8e73222943096246d1f0af27223c3145789712a59459a8214f4e4a594710250d1744cbb) (br 100 (k 8 18 0x29e0a617c3788f51c55813c558855050b23e1361f4b78430fe47c5390e23e215210f22c44649b95d14e256574a094725a439131365184ac28c8990a8f97504e54723e899331466284d8a10da5895e23e29c1f4d093723e908398af1365894b39445c5889b26629c5186a47293332e90a3e29a22c4d4b72322ca23c57947504a18314af11e2e51744cbb09b18a2422e44d8a32ec22e4b52b147484438a3292579ce15e504b99431192924ec3149a9721462c489a3617329c9ca6e2ad1f12114128c5d91342cb3) (br 115 (k 6 13 0x26214a14aa39332542d45994f1ca2dc654b594f1669b9332622eca3a9609b16e5a9192c42e445c3e89b09b2552b10e2ccaf) (br 89 (k 6 13 0x8d91f1360fa22ca5913394478a511f13e23c5393a2d42be42c8791b534274b594f14f47d310c59461245da925c84e8bb2261162644a8bb13a8f90216e29c7291713e588af) (br 93 (k 6 11 0x224a38872ca52c5c822c5390e988b294729643d431462662362ad4926214e518a98af16f2a62e44490e28d5947c5345a4bc9592dea186449d0e62ac5a85b95314a2ac5a9429c83789d2fe51cb291b15627d411474c513) (k 8 20 0xa798714e8593926247c51c5c88923247d5909f84ca6e35a960fa46c9594f2e60fa1fc891362841fc8b95326e60ca78b9142a68a0ab24e422ea69312725654708911e27c534c3a9e8589ca3e8982885b1561fc4592a0ab31652d332da5044fc9b07f2de4dc4d84d96f0fe27cafa829583590b11626c4a90f29c12b42c4d947505131592725251f28c13750447a164e48f8c29491412929583098147ca381ac6721e13c3f92a14e0044c939162458328b1594870a30a311619c4292a1441aca39492364c89f1622849b0570b122413c4588ca264082093916227c1c85109218443aca3e96a24620c5594b0fa564588a794129208a6d4a69494ad0b28e4c44c4a496726e4e51f1590992b222c951624d9ca28e12a2844391b4c42c42e5b50b159428cba94951d2b0a0953272a3959262898878950de564898478b922c284ca96a28c558559591166d53347caf))))))))
(br 115
(br 143
(br 141 (k 8 16 0xe52c6594ba8b52d230a296b28b551c464a585a8992fc50a862322e42fd434fc2e4b28c316a5a4b18619924dca30b52be54cb5861943106b195d2f24dcab0671630ce6154717e54c24461a865d8254ab0cf28c50cb496f15657cb296318ac3833c5a9463946293227e51c1dc5d9462b654c9588b1912ea5a4b79430ad9834fd791fc628a199e5f85a85300e54c9f8cf2f250c47a966188c8b519e534b29632ea2ca324ba8d98cf2de50cc31562ecc897e28658cafa96aea921ca5ac9f8b10e52d623d4b16b16d2ba2dce514a5f8ad0c51b231cab0a99732d412a66d4b2de2c4c32ec2d45685a8ad58ca34c456c5198b2e654c1cd6b17314658c558c70b51462e66785f95d21c5291609d10e2acbf19e614c35d4274bc93f2de52421c5caa65cc30ca364535) (br 149 (k 8 15 0x10d14a2742645a8a510e2d6a997e3245c85a9392ca52422c4189966c9a861c5b96b1fc398712fc2649892126a534264288bf242b588707f2d2524d5a86a985f89910e2c42c4d916a17e9c8438b51b29aa1a2ea314a48a526a242314b52e4c307b0c9244998a598617e50c5b89d29621c4095f54c53c2c44e98624430d3514a4e50d0bf0e22142e9212c62c4338c51432da286b29352a64386292157cb92ec2e4b59332422c42745fc9893927e14ca18c516a588be96d262524a9a9634e614c8939484c30ad16e15a5d87d362524bf0bf26224452935364ab) (k 8 13 0xa695314d31c5984b89912a28c5f8f613a2b4518908b358cab13f232274b18a996328d5b1bd1ca13a5a5a72da2fc909b521a534a7a9615618a438d199529a394b98d65d84086113222c484ab0d92e646456a6e232648628ab13a264a51421925c8b595b11618c4c94d1bd31a4e49086b2ac1ac909992e452c569193061062444b9a711e5594f54c2acad98531e61ca790f2e6b798614613a33cc30a62de2941acb91ec33c2e4baac616228c4f8c91861ac3b93a22c912ed33)))
(br 149 (br 144 (k 5 14 0x13a54c2ad8729633e154c91222a652c3997d1726145587f30d4d27250414b30c4d969206a6953282a396d) (br 153 (k 7 13 0x7522e2ac5794a2c22acd083d88329e2dc5993a6185d88319715e6bc3b8ab30c488b915f1722865f43eac254d310ab0ab192baa6a2ae56caf9a31225944f9374e4b10b90f217253d5b12a28257c989531225f445cc39725d8af8d90be558a787730d4b) (br 163 (k 7 16 0xa08bf16a2dc3194d28609b0fe2e54d122394288631b20fe29a6c83911630e53c4d8bf2c5830991162fcd58c28bf26a4b4b15d42d24c8b0a9aa598616a504a585a97e2a6434a18b51d42c4488af23650c46ca786f30ca5a9a5d8589730c2af85c9610bb13653c96b060990ee618d925503) (k 8 18 0x8694f0a114a579170b10fe54ca494f254a58a58b31426485a85696653c5c97e15e2ccb586190d0c3584afa961322062cc4d87d156588bf1721762ac8d90d52c53ca98e515f52c5f9755842646194b5b5312d2092294a996911b362194b087d2d22ac30ca78af2949897e2e45d54b5242cc558bf4e4c504c9ca29446c8693f16621a2cd4f60c9a88184e98626455855aae2ecbf22e22e57ca793552cd914b21e0ce2b4bf0e516a22c2d4990452922ec5a84114454dbd15329e4fc4f8af302535750bf3922ac4b88d9bd1563e8b936261ca79692da17e30c878b515b15661d612d2a68618cb98b294be88dada17e6acba9435854152c0561f4c68af584cc96b2d203a9c89f1725d48c9626286289d15a0f21fc990c31321c42c9222ec1d4558991922b59118514a624e09a921a534b083e98913e4fc52b225888b92d17e53c2fd4126ea593536565)))) (br 155 (k 7 17 0xe519224653c5a899272cf8579532862cc9c9625641fd4b1312721662649c8a699f325032961928d8ab56c2fc4c5032d628c919390b98a31368d9232a61322b46dd1b12a314a99432fe48c58ca360caca8218a1365fc3c8732fc4f8c72de2629194b53cd90b511628c64858ac616a2b451963192a599e29653c9c91915a23256c4a95e48462890972324364ac92140c28c9095948d33) (br 134 (k 7 15 0x628b514660c9c85d983166bf94b27e2b24fca78678832961ad9b11e0fe2cc4786b5fd6517e2fe58d6f08f13a6149683158516218cb2ab2a386492d1352f6524c188b0ee45c9794b58c30cb294926a52ca6a8e08b9865cc55afe5f8314a699930a58496a8e18e2ad7f22e2925bcad96364458cbfa96a1a3615b2fe4bc9f9432626c8438d913e26456519192594c50b52861848d8a32ba2ca5749951d23) (br 140 (k 8 15 0x25a53c979491ca22c8d8b915617248c8d9922465245794f30c206ac8b125e48c8d931123262ba94d12311228630ca68a4903302449592fc4c8b9162b298a16234a2c475132594628ac8589032b2c296553428d5f51c3945c8ab176336264628b117258451ab62b2a384794d1762e4599732822c25bc394c9162a78628e550ca3a0627e1ca818c90a612a30ca317617628e254a326cb99410bb192394a099150d1b33c4bc2acc298b2c2bd8b09760ea1ac62861ac66345d961146325411592c223c558b925e54c98ab62c45f4b2931162564394679471922f66191ea78a49410c511e2ac729630d28f2b0ab21ca5752f50d33) (k 8 18 0x21e58c9693f18e2d618a30cab17631d030c51a754d230c51862641849687d336264bfa8658d1b0ad2c62c6338a31764e42b42b4be90f1022ed832ee5acb98408bb54c314b940c30c9f8d929a1b2534510fa4b41e44883d8c52d4528ad1460b940c218831465d97e27e52cb197f50d1b1431022e44e45c97d3144c9531b291ab623626c408a12da4e48782fd4d2a657c5597618a264919390aba362ec91afe206174c8939246ad89c95d0992c42b45d88d8bb2c451b062da97a8618e23d4f3642e45a8650e639455c4a95b10e1469f89946ca7861a864e450cd194f31e31c5189f2724784794f27e63c6389f26ccf5bc63c6395914d18321e2e4a98bb25ea78c72865ad0329625a5b4318628c71b24ca46a3854cabac22b44e44f95f15d18633d61172b98a994b1722a65bc40d0f27215e3658b29647a9e0b1afa534b09565bc28cb950d33))))))
(br 129
(br 103
(br 137 (br 85 (k 7 15 0xcc9792e62ec9a95d06b2be62cb68b358cb596716712a2ba488c336466caf96b19259d330b1aca2de57d335345644e8d92ca534b08ad19258d3f1c529a324b49411765bc1f4ce96d2f2614a69610ad5bd6350c2b4b38890ad4cd39) (br 141 (k 7 15 0x5ac5d95d14f2c2b485d8b518aaf9431662fc3953f16d27e53c3e9792862cc50c3e99215a66ca197358c4c84e96315a2644a9b218623c4494f15a50c31c9f95d2d44a83e8c315e6a97551d4119d16a2ec728ad27e62c648b32c62e458ca3ab65cd351432c62b49f8e52e650531) (k 8 15 0x5f42591e29a3249c93f28c28c5687f1392fcc314f2cc23c579631ca45c5988330657c9c82325049795f102418c351c355391ca58d6b1ac5949a95f26253453cb194358458ca79722c66a8648e55bc4849893515926250cbe9721065ccaf8b3286b08d52de13a6346a8c927266ca356c22e50c2bc568731864c45996358414d6f27416a4854f2ba564a18a393a5c8448951722ccb19aab58f63062fc598ae92f12e1aa595412860d25f46a8f65a8ad94f1bc4d4d18ac9aa26ab781bc8716627c978b5106d599907b1aab19222324843393107b50c2cc4096a45cb912f0b3172355170de57853d192de51c2c4ad05904a8ae1b48f13e2b457856946298378ad15e28c6b30cbb))) (k 8 18 0x1471730e65f56115a4e443c5ad611612ae5245ac8596a4b4ad2b64e56716329230c298c71721861f4b39a5316505612721866c49695a598da94d2b651c968488bcb364cd9518b236728c550c63cc196125e20c63cc196b2862b659ac618e2f629d6f17558547272a785249a95d10630cb08b78b510e22c38a824b4e515b2924d4a1a1e0750ba2b4b529e4d450c872ec5c9392fc274b792d2765245693f1312de46c9d9ca3245945843593b1565bce50b1156648b794943d6715f2d62ac9d8b916b156b290f29a1761acbb96b25a324585491aa2e4584488ad192394a498b29a9dab618a504588b95ccb31950e623c628358b30fa1cc47a5a30c6485695d25a3253f172354a483592d14d56c2e56f59cbf15d25a534b288716f4ec2d48d8b966c524c591b2de72a862d62ec4cd610a09912eaaf98f46cb788d9612de3145c99259c58a9e1432ae56c4885b0d6d396f1851ca3142c4628d553d8351d19))
(br 99 (k 7 16 0x2c65ac8791b2924dc54cbe96916a2bc9ba7228607953cb98c51468c92116928246c4392f13e0ae5d4b491b29a379631190de5359b1065cc5a4a79730ae1bcb589923662a26a382fc559172c6b28a788da8e9a851c9d4e4504ac8a08b329e2fd3511314a62a6226a294988a711b06113e2955f26a54d4111b53c9da6e6c826d4d26a5aca09532c651c2b427ca48c92a655cacaf209d1366495913e21d414dd0b) (br 137 (k 6 11 0x2ae534b09471722725ed4f27e2ae4fca794128e2ec9f2b61762d646c2b9951aa3782ec3cad25049992e2de55837845a2e61c5598a5789c9533063946491715b29a465650b787f12a4c8c5364bf) (br 140 (k 6 16 0x16a2c45193f2762bc294428b1324729592ca24654c8b9492763145197643c4b89f0b32ce264518ab3061462ed412762c4a98a989f15e63c91a9e9985195b09d2ca2c4ad96118a3549d94d56547) (br 152 (k 8 16 0x732de75c479472722c25f4bc8b112e2e54f04f21629e6541589f89e2d92b13e1bc9190e0ce5ac9a87f09d51c478912722b44f9323364ac338a315b35e26d6f2362821cc4fac2a68958ad27e42c5d89f1392c44395618a364a493329e1672f2a79735644ac4f8ac9751591ca26d7b14726a4b4bb14e47ade34e36e6c96b18a4cc36eb3899ab2a68b5a8eb082149a92b21cb943c51ca992318a69c9f91b0bb11e46c6294e28e2644386b236958b08c52cc5595e13221ca693f2822b6a480a94915a2449509f156528b389f15a15abe92b2365a8959462da584ac94927e56c9c8e531408a2743295d26456c9591b0211ca46cb0a9e5645595327e4e4c5364bf) (k 7 19 0x504a49332ca21ca383392d28e5a4b79411fc584558d92365bcad92d272674a494714229a4ec558b127262a7e1621ec8d8908b92362649753c18a2ed212ca21c6c93e166314b393b10e35421c9d8b387d0563144388e2cc6a8bb162c385889d2ca59c5986aa664b8b593f2762763b95657874d4f33a4e45192d13b524266589852ce14659d7d5350f0990fa2ac2acd517229a1c45896b272484c513f272504559b221cbf))))))
(br 135 (k 8 16 0x1490a65349c91914929a4e49784892f26d4322e0f652c9d93115e50d611652ce62c9c94d2f635e0a6328af12272d7717b29a2bcc5b069b8d50b12e42b4988b123228c9a8d52de2e4578599362b24b4a69472de50c2b26aa3e9d8bf2ec5f4638b094d17659d6f16117626d470e532a694cc97d3021164b44e98e3544886a8ae8d560c638b0ab2a3a321aa31ca594906b2ed1f0b30b52d65345994b2ea2eab393a3545c8ae8b314e12a2c4cd8a72d62ed7d1aa2e5190691765accd8539aa2e51f4cc47cb7a76618bd95d2c22ccd5859ace2ba6d44d96156cb18c71792de57cae9672c656d490c314e26cb196b16156c63a9a13a31c5c8ad2b256caf9490c3172a68639492ba355352768f82b8c516a4eca59490b5936b98a68518c29ca4b5790991b24ed872b25983e9312d62c4a68a333215a2d4588a72d62f2a69222e5334dd0b) (br 114 (k 7 15 0x5e49a93b29e0f2a494113b26a524a0922082504ac8a716a1f44591b15915622c2787f16259c3583f95a4883e93514b5acb09492b253ca09365986c9410762826c4a698d162594910fa9984e9611662acaf89129609726c59a6e26e64cc89614fc5849b92f14f32a4dd3f09d2de4dd4d2969a8a68a794d2c29f8ad94b4d4b6a42898a48a4a7e614a595f2e626a534459734dd1f) (br 100 (k 7 13 0x5f86510a2e64cca592d26c5c85c92d0fa2c5350a3314594be93f2d24dc9d84cc9d18a28d4925a0fa314b92ba8689a8852422925c8c547c2ec2989f07617e2b4429361664884d8d91663e8b394f0f22445d8c714656ca58244bf2b652cd88b96a5351352b652c428c548513) (k 8 21 0x10627420da52662f2a48da8815041d44c54933a644bc94136aae92d18b1225b4364488b54dc46c9f94b524ad96725a47d6514923e48489b0a17246c6a95d0d52ba4d8588b9136869210b91465f89793116e08917e4e93e25e63a262262fcaf93b2e68f8ba9612924344842145aa822eaa6a262d630c9d95f2ae22c9094d2e68fb1a5d8bc8b91aa1f4588c51b215a3146a8628d52746cab61861765f46a96953d0d18e32a4c4b98d90b52624e95d31665c2d46298e18eb084d8a0b2e266c296118ea683e89f18e18e354b5132a5815a21c5c89f122434c596a1844c96f59c1bc4197929656cb4b2e0fab0a7e27e27d4f0a316a17226cc72ed130ab25e2e65255b0d553c21c518c30b51164fa1a538ba9352ca534b58c32ae29aa598727657c9894919b2ce44ca59872bea79972d229a5f4a7b0a2964ed7347d63))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 109 closedC2_1 (br 113 closedC2_2 closedC2_3))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · have h111 : c 111 = false := hFq (111, false) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h116 : c 116 = false := hFq (116, false) (by simp)
    have h124 : c 124 = true := hFq (124, true) (by simp)
    have h102 : c 102 = false := hFq (102, false) (by simp)
    have h104 : c 104 = false := hFq (104, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h107 : c 107 = false := hFq (107, false) (by simp)
    have h132 : c 132 = true := hFq (132, true) (by simp)
    have h126' : c 126 = true := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126') h124) h136) h132)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h111) h120) h116) h102) h104) h107)
    exact closedC1 c hn f1 f2
  · have h111 : c 111 = false := hFq (111, false) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h116 : c 116 = false := hFq (116, false) (by simp)
    have h124 : c 124 = true := hFq (124, true) (by simp)
    have h102 : c 102 = false := hFq (102, false) (by simp)
    have h104 : c 104 = false := hFq (104, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h107 : c 107 = false := hFq (107, false) (by simp)
    have h132 : c 132 = false := hFq (132, false) (by simp)
    have h147 : c 147 = true := hFq (147, true) (by simp)
    have h126' : c 126 = true := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126') h124) h136) h147)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h111) h120) h116) h102) h104) h107) h132)
    exact closedC2 c hn f1 f2

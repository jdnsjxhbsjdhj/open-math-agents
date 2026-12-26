import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 118))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 115), rootC1.2) :=
(br 138
(br 140
(br 145 (k 8 15 0x1610af4ccbf9252764d4638588d526a568628c358c2b46393e26a5d4c99a924a324b197f2fc5144f85715e958588589951d49d8469325386196313e20c6a8d118a31c2c43a8d12765fc4c94e32428c9d98309658c5bc649250ad132a28832924e57f2fc4385fc43861162344a713e31c618ad4ad570cd14e23cd48a892b1221f49c8ea12628c6318a1633165893d272a08ba92127a9a8a88af2f6524b29252e65fcbc8c53242a2594bc94f324468d50ae9652f264ae229c9a8c56540c918a2bc324628915446b18eb79bf2560ad2c4a88d12ca504a74ec2b44a8d5162334959650cd23cbc87d21a314282ab9630792562c49caea3359f26537) (br 154 (k 8 19 0x14f2624ec8f14e2344389d13315a4ec9b9222624ec4e94510e44c44c9158c26c5389d15f1364ccb32629585999d4e407e18c9d8ab2624ccad13b29eb189da1e2ea1742745696128a599314ac2ac5142c87967495a726185153b2c22ac9b9312664accd04b2ae2b212d6128a276514c491325629e334a2ac2878b882886a4882bc45969515393144ac5989b3542449c84ec5388d2665588728a568ba8712c2226b193312a2348788791313b2d644c878ea9885faf24ac8699a0872e2b08ab27251428ccd30c2cc9c98a6c8c717521e5149c8568cd28a2545915b2c666c9d91325643cab96b28a9888d06d15e2544889d314c9) (br 160 (k 8 16 0x2e22926a56f2c6122684b58b19392fc639662ce4c49c8af8a317e564b356c13e12c6a8ad17eb89a927256464a9e2fa4e4a28990bf1664095929c355070b09255f4b19210692122c61862646ab4256c932b42c4379711212c64995b4e41361fcbf18e30c589730bb986ad8ad9ab0812eabca762f21462c457ace238b398d28a704d58af32a1dc928b389348459173276136aba6264a6e18e3243252527a12251521171162136648cd17115e2cc6b17e1262c45faee57c24c9c97d1fd3744c27c6a88113113e648bb8ce2644c4ac8d110a3344c8ad6349c820c5f9453246893d2bcab8568ad95f17ed589f1371dc9e8418bf26e55c4dc5f8775c4c927533) (k 8 17 0x9f15a11e26e4acb3a6262459d392b65157d0b3a8a5bd6b09e93a2649c86286f5bc1bcad8a74dd7115b2f259c5bc8914e4c414e4898a3124ac3897510f20e4ac4e9453344c4a2986314b1212ac8578b893929e5bcad96621e28c4e8ab5f44c8c72b22242644688515e2244e8c7314d50af1a25e4be97518a5249684ea8a31c0de5e56f3466fc0ac3793156c19cad9160b2314af15b15a30c458c718a3ba6e10c514d58a293756c178c714517e5784b8af1aa274c52629589f2660b113e6a8cf8c54dc9c94941cc9))))
(br 98
(br 100 (k 7 17 0x208791371164d8831621645088b92b0c61b4898834e454cac86d08b9361644996228549089a6e4c48395313724622441d392924c4930830f61744c48511722c9b19424c44836a5645c4b8ae2742044a87f0af41c4b85f13a6184589113628a4c42b95e274bf13217e5e877) (k 8 18 0x13b08b26e26d4705e9695842f4990e60e64ecac8992da1243288f2929c92228e4ec9a8bd43c514a49391321949da562561548796906a2442c89d92328a51d3914713328e44d394d417a54c9a8890e25142c96d20447ab226254d4913d26e44c3894909b25e1ac9d9234ac0e4a4a7212644c5913913624cb335431c538538c718f4941a8715c423c4089594926253c47ab229c4d9622bc31cd52852123a2264c486895881086538a116a14e2425848d4d4514909892b228e4dc48921434408a29252264e49e93109128e8692e26e1045f90d1024c8999252724f4989351212a64ec9c96727a8785929cbd1331635149ca3a6c89d))
(br 154
(br 100 (k 6 15 0xa4a6e254255130d52a625e24d3712a44c591510fe29e569631622442fc518570e64bc488ee2e6898b88ad0c6524b191726c15caf0a30ae1cca489f1362bd530572921b457a8a44426e3f91313e24c488bf31d31) (k 8 18 0x5f92f2565a8c71aa27429c958bf1aaa4897a722ae5d4a98a388f2bc30c838bf4846a883a220a74c46a8b3136348b18958d56745f8b311729e2aca99371862cc4ecbf256515315245c4559631220d2b09531612a67052120e4ad591530c61245f9910b25145a9af17a266898d52924ad392c4868b09711314ac9c84384793b1664bc3a939266474ab11a5689b85929e1470e69b8832ea2b429c4a88713e244a391d10655a624ac24439848956514484ac859256408a2883156204712cc4acc99a928a54c87887947113245311632ea9ca1a5e88b8bf23a43c5051314721e44c23c3c95b13e1d48991d2b4474b09112fd310952422448891d10244d79256434cd10d27223a4e48791e4ac26e488932720ab244bd2cc3b9861862fc24c408c229c23c8696115a18c388bf17a30c792d4d9))
(br 77 (br 182 (k 8 16 0x12b126334a89a1081112b88a7939564684848b52b26a8b79533063063794f0f624c578554a294f60c9887b0fc4e49884e97e28c8732429218d3112b0d90e2b89a24e42723a8ab2126a8bd9070af4aca488392b11c2bc97aaa28431ca98af4c4c951c3449c88393d35424cb995315313a1acc72b627c839928b831c419472a6a798b17e4c4649550c59311422cd611b232419c4bcc91422cc4f8873542345f98e958a48d528e23c5595329e4e490a0e2724bd1721e8884c57d102684a49470894ac245111074246c85f8af3251d) (br 168 (k 8 17 0x688ad1266a49c8890891324e5711212e24e450ab2424638a2857a12564909aa0bf26258c7f0a115a28c9294f60c4949887f26ea987b1260d62749883b2bcc917128a0752cc9586b3548684c895242638449212b231ccd20e26e28cbd8c712b5748488389b92125e5188e0b120e3a8990c74bc9c942212aa85799116298992a38898ad25a4f4929552722aa1ac5d4338cd4dc5149298b29e24c3da5e0d651cad94f20e9699218e34427c26e488650c2224af2aa2fcc948453cd49392e258cc28578bf44cc893d425410931122b4d08518af14e2ad4711317e2bc6a907262649094745945991d1aa5c43553d27217e638a096f2a619a2fc58a7a58c1ac3fa569786690714e2ad4744451c8e89692f24a4ac9899229d0f) (br 189 (k 8 20 0x1392ce1d43992129e2745195b14e524879132561262c4474959322acb311125e504899171494dc9084c87912629227a195470f26c95a6685894915a23a6c8990d105e3646688f08f58d110930d21d458959274b514912f28e52587089154408a392f10e5f43a8932741ac599712722544e4bea26524ac90d27a15a9291d42451cb898b23a2d49292b22e8898e272264848409091062264ca820c64bca08ab2a653d112fc1ac898870ea18c4bc8e8970fe21ca314112a3649f12626e53c8992f13e588898a29072264dcb12fcc9) (k 8 15 0x12f13725e4f5a12aa474a388e89691d25e499474e44f48784890f28e4ada1524504498a091d126598ba9391a22248e89531c408c38ab3344e46897e908a392b12f23a504b515a10251c9591d16a6889592f12b23a409532fcd909321a4f4be91d2b223a5f94742456cb187532a3344f9210b343c8e94709e8cd1a25249d15d2922cc2d4de91d344449aa0752cc10cbf0fe63a5623a484958d51492fc9ca0e8885088b0c619c3589320e27c8e9131394ac25c3586310e27c9596225e4ac9c8358711425889f12628e00c3d95328a24c4f8ca554524888b11262b228c898c64e95e06b4dc1cd132fcc9)))) (br 70 (k 8 17 0x8895910662ca7933276484bf0c317a1e4ca91d2d2598648c710235451c2ccc727a355212723652b0d92223346488e9171174e464a422fc4445f93b27295a0e0752f4488d52aa3244f4aa8c94e44f5094dc5649e8cd17e2ccaa91d44c31c578c3112256254559373644c90943413a578c715f27641c8984e95e5f8509552725685645c4912ea1d4224509929094715a2b248c2bcc914230d392c4364648812428e8388812ba5849e9591562ccd50ab1122bcad8cd14e2fc3c8b11b213a364648c72723552b0b1266324a391d2aa4e50744486ada246624b295f30251c2843098e24aa98d523a102264644c917e1929b93d0a78bf13766c44ace28459a4a21a17a4346a92f1422553748c8ea123345c4388bd2c22848e8d515328a1242bd25276354c94844acb18668c312b19a589891aa2fc84a7a24641c958d54e431c838ab14e4e54744551) (br 63 (k 8 18 0x13a2c4998ad16327a554a98b885927256cc59632aaa084997d23d3721e51c334648558cd19227caaa4245c9689693d2a6334568be8cd28e55a6e2fd0712d12a3649b95318e30c5fa1a15a41c4c8d11b22c46189ba5e2c28e8a488113e2844b8c918e88a561b24848e85552f2564745697e2124fa261022844f8c918631c514b09072424444f95f474a996f1312a6554c1841a4a2124e42b45897e1a25548e98e898909111924e42fcb38c72be27450b7e65d2b4bc2544489913a2724245e95a2be54cc58bd1322c489955272518931a1132558d50c91122c4848a10a644c3582fc5e992928a70a117a554448ab14e90a829b8154bd212504878830ad23a3542744f992838c70c9116444588570588ad1065389f222bda5630d4709513a2846a88f19a31c5e8b114e2de1641acba8992aa8488f1624845e4b988f2a69293d21a5f91116328e4352b48d51) (k 8 20 0x8e8488af16625cc091d2644a8811aa44498828c4a8ae2045089706b0ce2f4488bf31c21c839aa6492109110e44c9e8d112a22c8e8a315e10225441907325090ab17e1ac478d518e254408971463344c85f8c713e0e65646a91d1acc90bf28e565090af17e5548686b11e2544b8a34848891223a4f4848811aa1e41944a992484888558c931c6692628a17a5152112b44441c5789f10725627c2d17e648459691320f2ac8bf1929884799a5885f93d20e4946a83a8ad28e54cd692d1624ac6a879092164449a224a444a393b13248c578bf4249d)))))))
(br 88
(br 136
(br 154 (k 7 13 0x31853226254464a70811562e44897e19a2e46a93928e5249e90f1ac2261d5390ab14e27d9d07529a4b495a8e21c7d15722645cb193d0d910e45d0f23c244398d508d3044e4bf09f5345389c90f2664f51709ca265cc9589b1824f45f8ea2c64645f87d122559662b645c978bf2264ac2e645d0f17e56c8992b4f4648a796f2a656c9594d51d31) (br 140 (k 7 20 0x16f1635045585599729e56cbca624e44cc918b927243d3d0d12564f54d1772be53440a5a0a09632ae524a79721f52b21e48c2648b86d1569c86c9c12f24e5311312729694d10f4f41664e42986d2b62be9991724655ca793125a4f4b913d13d4c499ade2c653cab1d5650be8750675949d11e1b29888b93f2a2a684e9334f4968ab25453c8990711e66c9f97f2c643c9c81665c8c14e53d0fa48cd5) (br 70 (k 6 11 0x15b24629c5b4ae8c1117246b285c8b32953912351c4e49094d2662e49e89c93d2663256512a898a3939151192254489474cc9fa0e1662a24e8d12c25344f43f8af1660b34f49d29a3a88114a2552b) (k 8 22 0x5fcb190f1b22fc9c93d2464bc11c4f94d09f14e2fc950b21d4508a54ac28d131aa27a4b45f92f16344c54425439ac22643a8b914a12a2045c93e25d2b57c988ac93f27258ca796d17e54443c3588f0fa8383596317e3244a89ca7a898878d92721b2344668bf4f4324b78951aa89a4216353c3398b0688d52da9ca2643c64a5e14a2045c8d513212a2bc5987506f1666a8508b32e43645995b0b34b4a6b360d85c86a8af3622d54129a17e4f45c82703e36443b0665c8392f21e1729f86493d09d15e22c5a97e21d6704710e2bc430fa1926754718d2b18d2ae4e423c40aea2553126c27c558d50bf19a5b44f8d50d921e9788789f0e621c508b34ac989361b235466aa222627c6a8ab08b21e33457cd189f272b68a9a8e4d84e8c91aa335514b471))))
(br 145 (k 8 15 0xa889518224c998811332444f5390608c3244af0d51a218c9d96f19a244a31ad2421821742c945122265391351b23445253b1265344c95a538c90a328a1464886697129a4cc5bc99ae64f8468a317258c4c8c106510216c19893172568d18b927ca7192a784a9212b25144e4a28c93144c44a9631165149d8a73645153313918a9e83a8810e610c3f8a71612de3244094531429c39a7abf8458a753cbf05394f2bc619451713064ecd915729e0cd234a71aa2e44dca795e27e53d8b10e27c535315452b) (br 139 (k 8 16 0x9e881126558a69224e43229a92d2b211e43c2b2be0ae1bc4b8c31261ad3332e15b3062be9991e65d7308b12223c3986f2729b89b8ab2762445647326627656c9992eb3966272174a29631262543a8810b910221cad0873241924e43a92d33651449a664f4af13d1aa2fe648b91264f84989f27211e998912e655a0e0de22c499630ce4dc9a82e49ba7258c910d112e5689e849a66578cd09a8cd28a9993e898689451725649c90f1aa12627a4fcad88b2bc908cd3149b) (br 160 (k 8 15 0xca95d2c65e4258b912b1375349c96d13925632aca14e4dc4c4bca7e07acf95b22619d2c2ba8b0a7e2ca44c9b95b0d4bcae248444c9fa7226244cad9394ad351310c915ab18a6a564e5451952425b49c895aca15a344208a90ca264d514d167132204ad24227c53c5384ea9a95a8a2da59c9c9431370ea44c50c9c96b2e4acacaaeaa215a12c398c911226460939195256324244988c132a3aaca1993645487119a484ba8d5179352648ab95f4e495a6a19213295939515330930d92ba50c8996b4d44dcba94f2661c4334750c2b895131a3546348389d2264cc6a8b916b26244c9093b266634cd27d3d) (br 154 (br 158 (k 7 12 0xbc93111e2e42fc9b8b311e2e4d915d2d65d49d1aa0392ac4e84e8baa664857d0d90e2114b91aa4f88995b34e55c654a19b72be9f86099732a5e4669574dc9d8a193b1132da5a44eafa2622b653c89ade6683f9723549f58c58c4d8a338a354ab959197286a78279572e6d38a71573226ac534ac9212c65395f1570b318a22c6094ea79074ed0f) (br 153 (k 7 17 0x234bf0b90fe618d519a0e6664389211213545384e87f2f26693e31464cbe82115e484cc93b13f19a569692445ccab95f03f07455c56c4895741ca7a7629e0af53c839572e4754e44ec668ad12a2e4628750761fc618970a624c4e4a2a2615e5f99206318656cc9a9e2da564afaae5152b) (k 8 19 0xa29572be17e5689f0a312e5c81fcb94c44dcd78872be4793919250c53c204b187f1824f83587f13630446a1e34e53c4f992b789b8a32ae5a425c3f88d0ca18c55c468250caae9392e44c5455945a4538c113e17e4eca19922c29c8b7a1ebc8a7937137304619390b9276878c90b926257d2b03fac63244dcb19791924e4a7a7613a4c52b2fd9f08f0da18c5187511a0d4648b1a9e1929b84ec9ba621ad9f35a1432764c49f15d67c30c4d93f286b18c956c43c2443690f26ca18a75e49599a17e58c4d86532a28ca79452728986685f8cd5c4cd9371925b45c455937272515794842a46693718657c5654f2f62e21945c48f10210223d69172488969921722344888f29a5143aa720d629c5c9450a7186878c91224e455ca78bf12244cc89a91725155f0a49574e4ae8cc90f26e1b46aa5a4c571594c5))) (k 8 16 0x5f4b59671674cc1f44798a17228641d6b35450c879212de29c4f8cd1652b66293356421c4b8af0ad12a2a4578b90e60bcbf1464ccc908f2b64c4a190726e262644c29452422e85994320e5156b1aa2ae5bc9b931122ac89899233e644c185d2722424e4485455ac6a89b8bd94f3065852b28aac8488bf324c513729256cc294513720e3783a86f096b584e8a3324d9534584329830ea484b88b892b1926a9851855143045fc5c84b14eac8b58a743c9c8c9314684b894f2b213e2fcc94cd2d15f2ae41cb186c97233455ca795920e878a48791a21b4a289698d1aa58c4c49995712d6b2b53d))))))
(br 98
(br 134
(br 140 (k 6 16 0x2041e8911aa57ca91b2306534afaca1bd34a6e4a6aa2365312720bf1526ca6a0692fc4a8d908e92b1aaa88d92a461a462bc5c81bc91893474ad8d918666921) (br 144 (k 8 14 0x1222a4618a118e286254418912cc538599071872a2488c714e186244a28670e231ca1097365711391362a4968751725282c8510ea13631d3929211a26c509b218e28a0e49c94a24ca953431c408511395345e84d9370d624c1d4af2840d620c4888d2f44d85e9951d45ac1f8a914a26c3a9665c9aa0c32c2958c717e1422fd7114a6242346c8c71864c443d512de2fd4d08318e23cd548c05a24c318bd2bc22d870da94529a5a4610526c491931126a8829c8b18623c44893136234919393651d) (k 8 18 0x17a604a289113a2a4538cd0c30ea0a44896114e5c5650b309613a61ab614e2a4899711862d53112614e43c488c312626ca689d16a4e5250912de06b0bf25653863152988ba5c45bc669131bc29c8104b11607c2046ac8792e59895851262184a72f44fc3288120e2cc9313923452c5a88112641c8789730d1d1452ca2049a9892b214e9884893511a20452c9a84b0de1d4409663c8cd05a53116a9593519a30d1d51c0a4509511514c41262344c92a3354f14d12a3342ca6e12a2ca5449b91a19a17c3f9321512de1fc832a42645493a2d4bf0b530d2308d3124946191314321e084bc9250d212d5455915b2e65f49697921e89a724c46689a86b1362649894919a29625a52c5397a1d49a89a9b230c468a54ac6a90f51c4c43649a96529e5254b18e30c578cd48cb9)))
(br 80 (k 0 0 0x0) (br 169 (k 0 0 0x0) (br 142 (br 108 (k 7 12 0xc326a41c8982e89aa9658c6190745c262b39512329d85293d11a18d430751322d41bc3d86311a608a5152998a385496516a9f8a4ae24e4234e686317a5e42568990726425c31a4a0bd0aa204a71661072264c93d29a548a217a0ee5490727a494468e2a88918919952be1744699d29aa893948545) (br 100 (k 6 14 0x4ccb283b84b2d2a28a50e630c44ca19490e24e48c8a193910a4644989b20e12e1c44289112620ca91164bc899aa4c4af) (br 144 (k 7 16 0xc6534838b893b362534a50a518e28611ca4a7a48c839aa12e29cbd07910a1262e86389b2fc5397b246c38a291320e25c498892721142e93d14a23c44c9c9aa4585990704b12e2e91310a26c4889513d20e4983d84a90654425838861195451332625848394328a29c8f2bc10231c899262da1bca19070464ac3d9522fc1d45489516720e52493075031112499352464795e29cc1) (k 8 18 0x1392c2514488970852042549e8932266a860c958de24c4c53916130a514b790a2443349d8bf2624e44992309c98e12ea289189320c48aca0cd17eab9772be4fc48a6654833448c288815bc4891e2c22fc4a88110a4b54529c9912314e10a4b51916a16a41ca8865d312cc48ca70b506f2b244c4a96629c0e4408a72468cade4794716f0ae2760ee4ed314cc4cc2e8830ae18c2c9510f6548448632561ecb528e6382a8af2fe4d4a88a729648c4487729241c29c5786b1021cc83ac2272464c78999312722d4448991525451331c930af0e6204d288519a4684b4a192b27606c189321d48993d1262264f43d8952a44b44787b11324caf0a9112244244a18b32bd39354c1)))) (k 8 19 0x8b84a9264843a93927a2724842889b0f620c4994e09b3349c8d91022725d4539991b29093d12111a274c32e42665793d2de43c6389d8b927429c4890f2724998221e48448952256084ca9a931a1f44a91721e4e45bcaf1452760a24e89524223cd908d1b23a8c3152a68ad96b12e10c358988a9174254244a919a8b8c199107512ab2a460772ca53cad8b914525a2c854965172919334ac44ca88b30cd2925754d15248ab24c83a84113a4e45c88b90f2a44988b9132724c84a92b13b1632565649d8959651b47b0ea48cb905d0b224ca92bc1cc3791711e4e420c9c93224c13226d2b1454e4a931cd508526e5444d89113508d26aa28d544c5f81c9131221b49d0a28930f6174bf8d544c4e8a6829a6a26c9d97e5489a96513a48ca884e9231b49d8c32e4c9)))))
(br 108
(br 142
(br 85 (k 8 16 0x13e224408a513514726a4f93f0ae5185284321c27c9293d132294cd18b2de2244d498a420d43a82190e204929822a255c998998cd2c65a8c123c2945a9591024849b09d933304468bd24226c3f8b508508607c10c469470824d44b97a136344b51192ce564a382710211c90982a194e30c214688c314a116548408a51529089e9430aa1cc238a94bc4d96612f286428750752feb784f4855f4ac8a4a8a2a2928849452b211e2ccac94554426629cc111a2a4a2a324084492512216662c3346895f4cd1911910a9889944455ca288917a2321d4979251fcbb97f2764fc4b13d14614611a244732ca2ca9f9215bc66cbb95f1433a659498ade4e57334e5153512526a10212c9a8caaee57d43434bf) (br 134 (k 8 20 0x2a25a491890939286468a91854d4286838731072861ec3988929c4193e26a6142989f92541c614a7246518b9a2606514614c712cc244389391360faa29551264942044950724644c2644e48d29c28cb32f450c5496a6889283293910a10a18c8391329650c0f96909626c872a43a89a857c812e644cb5b56212544898fe60c918a19070592461e44591a27e9a94e10a4c49c9352a4bd16627220c1e8910ae48c5143f94329c1ac9f96f2cc22c488852a4991630ea2f44c92316d26257c9a923226bc96a5f841ca31262225389a98324650c48c428b52be2a4992fccd1352ce57c179190ae1fc838b316a23cc3) (br 162 (k 8 21 0x334b499524628e60c99ab232a909410852862d59115752429c549792de1465e89b13e294294c31412d5070909352f222ca30a92cc528b544c2944da4a08306a1643588712625c4d87d10a6489f16630c68a320a94642cc2c85693517a2a4a1919186468899332be48c990a929220c538b306a2945e84d86b2649290215220c4c83512625c4d8c30a92cc9a8e2a89391072564949184c8b35242fc50d13292495391512ce2fcbc949166849193444d4325191194944cca39192c695a8208a4bc5392b16626c6449c9232fc668c9484652aa27a27caf897a264ac28c9a94e26a4f426c529a2464b308d126264838a330c668114bd07f29c6688b1365f8b51cc3344f8710fa2142e88111a264898b18ad136136438991665f82fd632d42cc4c8b530c8f) (k 7 13 0x2d44d90719a27c9a8a88b597e2cc60a2630ca089a8c320e27d170bf15a1cc5a82714605e5989f08124a2d4609350d12423055f21231a8610214c178b19092a25d4908811312c652490a6a2954308d1022cc5282f186b3a761662fc6184c88d13e2b4791351862fc4689f06317e2654330533))))
(br 134 (br 136 (k 7 24 0x2de544c697f135494264bf9394c452cb698b242564aa9952e24c4d593927e26a4e4c78fe56c554ad91929cc186885510a20c3f93508b0b220ca712a264c697e2b256ca589513e1a2388472325985993529a6186196a958a788314e5645a94d132254688c31661324fc558c34c4519391592723344aa42a389292b09317e5988d17289829ca6899186958950e23343f84fa322d523) (k 8 18 0x1c84b12e2a44f8a716664429d0f04b16629c54b2a5142ac53a6e2fa57ca288934a9c8598b518625c3f8a7152958564bea72654aa8a28c35344d83d88315230c5ca5646895848aa230ca389b87f29e51c548ac93f1061fc8794729e4f85142e9065349293729c26e54af65ea4619a30c8c8a316a44c334498c3232b88bf0b521e30c8715651c2fc488488cd1865c89515624a2cc9591310e27c57cb9156a886689116f2fd191130ce2d5391d415224444d5b04b8912e4b48951696c55114b51d2b0910a72045aa4a2561fc9b94f09f10e28c4a93729653a465e8ca95f1392a25e8a917e30c4dcb28710b91862f55148c146b795b12a8c913235350b31522d4618cd12b0a713e424618a11224687117b2a2244328bd21e27c668b52a52327244c99)) (br 132 (k 8 20 0x2224c4928909112e258c245134bc29c4191151c29c5e8569411224bca597e20ca4a462aa2744a8991a224a2848391315a4c4889923889e91122614251c5695d2ca5348893d4bc2f49f9712b22aa90a4615d2e2564b294d27a9791128e5556d23418c558d113e2fc6494d13d222534a4864a4297890a621924f4bd8648bf4bd2526c554c49452da44c889491064f44f94b1792aa20468937192304618ab51ca693b0838c94dc4191345c9f856875122444b188ba6e5349ea5eaf819d3d0ea5343045988f1022945c93e614a28468c155441c4194713e304508a51366483f9631664c4ac93d13d2aa3245f8b32b6a0a2625e2f52550c4fc8b93b2864f4908c309d182595411210e22545c4a693b48c9894108d2461c43b89530c5044e95a45c6089f32519) (br 140 (br 100 (k 7 18 0x2ba29a5453f242514ab95f2b660c1bc3192507710a489455e403b5bc204afab69d91159c276a889a93a2bea293f50c4d4ba88528a988bf840af226e1fc9face4c428256d3728a3b84e93b29a25488a0e618655450812ca4c52309d0b226c459314d49d89d89b8814d4a694624c4b9521362145193e3044dca892327609f30434945274ad) (k 8 24 0x2822ac389391862621a49513b26630c9588713312a2745bc871864ad752fc274959370b7ac65584896312a21c9597e30c104488999565c99a2de4dc668bf172898998954842669091310e28c214958c3122b88c089d1462e25d4d692b2fc2e45fa2632e5b4b999d24a574609452c221c4989b1462ac4a8a92f22fc61a429a9021435ac378608c345c4e44f8a915a29d2310f0da5bc5398f15657c4853b22e4cc9b85f93322e4dd9d09d0e21d49c8ad04f44c9e9210830e24f41e49e933272908912265c89e90f13e4ac9099a24243c9593d0bf2562ac9c8aa44c48982a1a6a4688993327a494538a32463345e43897e21e27c478bf266b785388d1461866689f5842664ad352a22465192522e594c884795b166274928894f44d44783a98b27c3e89714e4688b90f256619722825c42fd3527260c9289c99b12a999172ad11)) (k 8 18 0x1662e4a58599394cca389c9530ee59c87a5e4fc8b9231211534e4bf2b616a2645e41787f1322043e8b50f22e49e85f8cd1929094617259a2625e3241564fd550c643c618bf19a3042244889f14a64aa24cc6943697d13a6e4b095329a29e29c9e8cd10e45c9795343c27c529929aa4a12a554538bf1825045f4458c14e4304649552822febd9174942fc538a39130e24949caa299a0e11a16a4089f19210626c3a8c312e29c27c494711865989983f8a714a2cd830bf14e2952309b26620e4fc9993e204630b330d8b0c312e27c349351021f426c9a87f15527c4b87d0f62055f166b09729585c8c91172a658424453c9595b19a20c518ea18c8b8c32e46485bcb895553c51d2f22e55a6a26531)))))
(br 153 (br 78 (br 170 (k 0 0 0x0) (br 136 (k 8 18 0x2be2e49a8af1823541fc5f9132462f24bca4a6a928a88cd0c5aa259ca4aca19a4fd35464264318a50f20590a24f41a96524abc95731629457a26232304a714f24a354b327c254408d513229a354be96d0632ea53452abe0b31674f43a94b2fab896d2be5c83c9672ea2e4ac9324683d8a70ea2645285299d57c508fe52412a1d45c96667457d670fa2e65c4d395f0fa55d6505998b18b306a79592b6b2a5a0c72cc4f99d19b62c27c630d11d43444b93f14e304669590c62b24fcc360d250af35519061972525354ac17e8994910753c544a78bf18e30c6089519a8c8638c32be4647f0668b29832fc4aa322358b075092264164929490ee418970f624a25cc314f24a67c5f8ae91a578a559c2bc3f942648388a71663542c2a691a4d41ac9596133a4d4468a141d47) (k 7 12 0x2289919a1d49e8408990d26a82fc66871234688a910a10a4b4990a93557111315125a334a28c2254334568c726e2fc770951612d6495231450c25e483a82c588bace102244a08c2b1aa19921a759c6156118327e4dc598bf514a180eca09612ae50c4a9590bf3355f4d52b))) (br 83 (k 8 15 0x2ca1fc4848106510a2bc40a8a4f54127219a5e4598304bf2ae2a5392569a8b287f1434ac5a93524a2b24ec5f92d4643348c8669515d42453f25a2d4344599322d2544ac8931022729a98b24260956152152668b69512862acc116a156344158668b6951156608b559ca1aae4789c94105497e2bc59a32a2a3a2842e483971256334a683b8991251561e42ac7f2fd5115e2cc5a8c10bf1022244c96527a4b46885f88112a5644c89e8bf334969512c28e8929990cd0f627d614ac2fc488654e5191392924649e9791af334958528b911a5f8b34d511) (k 8 19 0x4c4b88af1525645993d2ca3524e4c696515b3065acaf8b31a23354527aa088997119a3253503ba6e91861907182354b68a49694d45a95f19a4641a45793514a3345a8b32324f8b29352321944f8a516a22656c8c8891221fc318a516a6a931119262559072a69c8b689f08511a2324d47d1a25793114a30cc91bb0a64c5474441865146a8c709e2a4952824e43046a9450d114ade89faca2d53d0d11522d41028b8ab28e13c2b4c43049c919494594148972722a24e53114a1ac5a82344d5911314e41944c875344528b50572721bc4b8551825498e18e2b48f28a0ea6a9662f21aa598a90b305c1fca89572322a4598a291765daf08d0964e4598b513110218ea89524788c94532e324b099f2ee3b93e1671520ea4f8b53542243c93916a45c4a8d523caf44d1d))) (br 158 (br 78 (k 8 22 0x29e59c1d4a88892ea0c489a561e48b92324a11e1eca515f22e4f8478a71172be1fc9f292668928310b225e60c91891953372aeaaa18e5297e12e2cc8794722e6184acca95512a618b91252464ac5c8c35742543499a2d4a10b30f23345588321e1d45c83a8b921e156af8fe12f5649282cb120624bc8b8a7246164479251250f2ac8a13348d34427c5992f22e23c57c9192f2ca5c56d2a2494544ac8d50ca4948912f1a4c114f24a4ac5551718114a23cbc97e30c43c4192f2c651c9599a0aa0d6478b30bf2aa468c31170d61646a8b3524c14d469c898a91724b49189f9111aa23c599132764b49188d2fe22e4ec9198b2862ccb91231432a2468af1721a4a927c334618c125a1728b9432761665f45c8690f25c4ae8d54d454a1e2da664d298730243cc48388c32e43c8498790d2224d52b51915f2822ca8892d27e27c9293b22e4649b8a19372822355512d2be41c46a8e2b509) (k 8 17 0x13714a4443a8ab1421cc4843f9192e22aca088894a5c8a18a92225a8294ad2324d4468a12424442344d44c4928452b6b884796a11e59c9096526a2324d4512345084641f8854fcab444b93344ec91879222214a99371372461d48891a2d454c9b91922420c2c95526a4ec234889562225297211620c439525f84794923a564908b596329e1ec4992316321e60c43a2211e18445865126224ac8851314444d43088b1261941c8855f4ab1310f243c4fc448ab444429724dd1908512648ca93041722a54724a0b2344528a388d2ac60a3a4d4bd)) (k 8 17 0x1464b4558752422943c9092222a44741d48e99b2769590f22210624ca08992a4b312a156204529112d41e44c52d0830a34b4a69392625944aa124749589c8610ab4744c88e9234255109f27243c4183a87d12127e86a460953444c8852aa5151d0854ac8d17507d2ea214a315e1e41e4989392e4564a584f9370ba90a1228a4c4aa8a1a128e95228a2e496a6a5e84f86d0fe48c52856a3a2349a84d96f16f1072563aae22ac468990552d51110d484cd13123a2744749a9524b4c1)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1 (Nat.shiftLeft 1 106), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2) :=
(br 136
(br 113
(br 89 (k 7 17 0x608d11470ce4745709d2ce43c7712e2b24d44997f0ee25c6f2122e42347790d11628eb38a3aae13a4b8952ac2049c8b10fe28cb192d09710228c3a89b0fe19c3b9570a23c892a121625e88513a4f822c4e90f11a62d5f27622a275350d10de3044088d12a2144e92d21e8c89092f49517) (br 96 (k 8 18 0x459491265644d90908b1365449a8b14b44d51d15728e17c59d210bd1a225a41c2f96f28e7788d21d3b1352762be9e89ea4a2ce4f51945c0da2f4b111a17a4d48ba42998af89d11718c5e9350b213a26c508851121bc4e45c89b4f4a79de1f41deab86722e92a5e15111a508d10fa2549a83089127a2544596d2a24749aa0e1de61c508551222353b11e23a4b4234929192be9d89b226499330b92a24f44d93523a4b421c4888c8ef2423e8d11722853b24a20e25a435474ccab0b914726c929352ee978bb9072ce4644d8ef1dcaf) (br 100 (k 7 16 0x26c3191715f1124b46d12e10e26c3e91724444c8389522e62c8c92d2745088c93b26a164509462324cc959132aa4bc44c8ca2e12d44c19c3c83f22e1b496a5e485711791121f45892108d1621f4909229d84892d2841fc4d93b2321d4a310a5c83187f2664ec5e45887d2424553504990a4d42e8b12824844889c84f85d29e969214ec2741fd4f4bcef07d12215c3f93b29e4cc3389720e45c26c8b9351de22c2ca4228d25139464ab) (br 94 (k 8 16 0x2849e91510618c468be95125a2841f5150d65c831a722244e42395d2aa484cb91524a22e4949987d41c3bc9c883933454a89212847f13d0ce21c4488b91520e22ca88fe28e53c8692527a23a1bc8792b4e44f5153bc51c908790b25a43a9152349110a22e0ce28e55c43aa22249113522a4e48b0b92424b4852ac3bcb390710e2342c895a722a22444ad391212549696222a6884588308325a19c45a0e0fa2c442967116559725789589c90d12245422a5086d1224185f0ca1a22c48a8fa4382b89e88733a588954d43445091a0792ee508811fca3) (k 8 20 0x11311928c4653d22e59446426c97953474a390f256969692ba09b5749d13b12a23c4b8839564bc5ec8b9364b52116b27a4ac8a89b1060cc3f8632320d61f41dc9e8ef27226c4483d0fa4886d12f2ae51c1996b12d256779191d420c635c44b8c597907e32e0fc8793325c4f425c50a564ccb5a8e1424543195d2a24244887d23283abe2be2bc4ac3b9af1de4b8778470ee4bca787d20e318908630b125e484849223988c9469d84d82c86d54c1444db2a1dc4186312e12e4648983e8a141d5f0b12421f4508779552448c84898728c4685b4ec428f613e22c42915135164508979153bc4ec97a4a4642669084b88b2a258a0e558369412722344b89122a424a490709b11a41d6d2425ec928969132aa4949e8b1a2a4e53512d464214aa92526a22cc3963232424ab45cb9)))))
(br 138
(br 146 (k 6 16 0xac87f2822c655cb790f256918ab2ee1574f4b79671665052f2a652427a9589ea5e25ea088f1712d2524438ab11e54c9694128454c979a27782e8971de66c5992b29241c9b12f45c9993b) (br 149 (k 8 22 0x848e87d10e3244489113a0ea2245099d0a10752d41ecac84b14253cb90a321d470408b53062143e8a10e6224224df94f16a519ae1dd2315927262c5ca5e10e2d45183e93a2e4c33bc172448c313a2cc8d0b94d41ecc180d90e4d8448612123244089d07911225c848a31922755f08913a2d47107512f0d621ca38a32f41424f8bd25e25c619727783d98310e4d93513428c30c4f97514617a5c9de1c42e49b0d714667469d4719216a2e52f0ce93e9182344d92f2e45a8c91e4750dc25ec589b14625c4f44d43e89b0e2a881ecbd19212e2f48b2245b47514f4cc43c324588a329e43c5a8af5bc2bd834ec16d29258d9729e4f83888511a1f4a795e919ae59c63091a924e49e94f35e62c8395712e31c2c4979364ecd1) (br 119 (k 8 20 0x2e44889d12d11c4b45c95e1ac4d86892d2843e8a4a6a17230c418911a2224839390b318614630ca11a218624d2112113a2d45884f8c32cc6ba6aa7a1e15e2ac618b517a34417a285515046394908911a214cb8a30a32d45e97310624c27c41a9e43c0fe1ec9f07f2f45a86f12620d4715630c688c74f523057126504b492d19757c24cb48c72ae0c21fccb8911a2bd9535c49198312315660c2187f2726ad6303296626c2d6a092d2c641863b0e48d471631863446395709d1862e45906b14613a688b11362e56707f12e2c4b34f52f) (k 8 22 0x8793b59cab89f18e48c1cc4e8c717a2e41622e47f23aa889c91717a484348428ab2a25c91a5985085084d0b1614a48312423c8b310a21e5188f12e1421549c80e8891662144b972474bd18e2442f46390f54445ca38890ba1e45789314228c63848893112285332345a9ae2a6484c595715323a2cc688b91591595c4c691d2ac8b89c89f2ae56c6b8ad8d745ca9ada9986883389d0ea166588910d124c1145993e18d4f4bc9b10f09b0e22d44689d2cc45c5e89313abc88b9472765242e86918e2344986116a6ba6a1367046b8bd09b16a50446a7a674b69510509712ba6749f1561924d858aa29682e44d8b535d3509b2425ec3e88d0b4b024f44889d4d4508a0aa655d1715b12127aa38c31ae8785c8b123a3125a4a48c90b91ae5253d4d4b388d4ec524ac93d18e2342044e89312e3244d88f14f60c24464a424f5354cd07))))
(br 88 (br 163 (k 8 18 0x24625c5188b9662742c69f91d2f628275d2f2424d85c89b182154ad8d72922745a95d4d44d4a78b32ea5744d56933660ca58438a31a224d0f28230e24c4385b0bd5a43794b4bc4849783b2922ac358578930ce27c518af94932e1fc518d615e2d43f8a31266ba7a918b38a9a721b426d211392762acd113b2725a8b30890720f459c6b89b4e44a9211669ea3a77933141172324b48b522e4fc1b4558a1102969331160b90ae2749f15626c60cb590f296474c29612924f4bd9334847f05c8814b5510b915e2ac4d94b29221e2d4a48c91822ac2bc458ab26c1ec4b8531365caf225a2d4498c1136544d74d42ce2bcb506495b10e585352ce21e52d3d484509de8389696d2ba2742d422c358bd155350268bd16a2949f11210e518488a516a2bc2445a88728cd708b0f64844f942778b78a313e3445cc3a8cdb06019a726d2b) (br 168 (k 8 16 0x14925a4f44a8b30af2560aa2cc814ec2bd2315620e2664649f9070ce3188715627ea9843a5e4d84e84e80932aa4824a4219727e958b313625e2ac5790e59c90aba7789c9494d44bca586b27635c9092314225e4e49a8a153c484a58a10ef2ae25c509210d69d84d8974bc1c4aba4659d2b121282182484304d72f29a89d2ca26a26d2d41c4b44ea32648919351230164fd4f07b24622c4f95713321e0fe919ae9e9071353164bcb393f136958bf92b33221e4aca993b2924891925e4e4694a992f27613640a5a27255c95a6a1ae5244d53b1023d89d87321e4b44095748c792e44d459cc39571ae598c10550f25d43889516630458cae8c12465fc87a9e56cef03c8872bc5749707d15e48c4b8f628c509350a10c2388b34acbd) (br 153 (k 8 21 0x48896a7a54c5589d18235c305072562b636e27cbfa9e5648e8398791261bc5a8b30ea45cd70c91264bcb391d44c6a43a99b2ae9584b83f1a245c59c8ba4213e6dcb09594b44e4611222741ae18427d614b4b495d13a898feaf8499172764f4a484ecd71a944ca49924749c89c99d16695a6a1122d43f86d2ae26c599650ce5dc4e9692724b44b8ca9592d24e44b89d5f42cc5789512e2746086ba5a4d51707d2ce23c8e93904b92611c2d99b22e6b89e91d13a4b4b34ec4ec5991707d11e8395616a45c578932724eca78ab48d19) (k 8 19 0xe243c5188f16625cb92921ae48c479071795b46894b4b4b18a791711e3441bc499669c86891d272634348c257435c1c83ca722ac4b92f1632f49113a17d0ea41c8993f10e318931562ae25a9f8ab54c5b44a8d11732ea344c092d2965052145c21c4ad5716709d1fc9722e2ea2444e98d2dabe9411132a658d2d4bc9b11d27228c5f48794b24257c6b2462762769092323c1fc9188f15e2544b84883116a12223c4b90f16a4753b0911c311e254af21e918d62ae5bcad87f2d660ca98b510e5185a86f0f64d89335c25c559572ba58c9f93906b4bcb994b21eb389789313a474b33bc4741a4b5302244908bd13b22e35c559725753510f2d64eca093514948c8b826d351ae5248b9232d45c85c88721e25cb38d722627e55cba8c116a8b9234e42e44f95921e13e9d8d74b519)))) (br 153 (k 8 18 0x13d0fa2942a89b1863048e85e83d34a2946192214a30c5e912246435390ab14b18648c978ab494c90c110a2444b4a98d726c2cc4d9672b635c46a1a41d6d09b16656c3491d1ae524524b490d23a35c9127225e35c4a9929a8ac91d09724235e25c9f122a795706b26a14c4d83c93517a234af14a276599ae56c23cad86b0a10d24b4ad9660fe31c598a512a224d743464abe2b253ca595b0d739641c57a7616a918c315634464a32142224104328892f4648ab8ae2d43385e8b3b8666c55d5f26a9794b44c44c5645c49127c30c558c102ca325249a8c125497883917182899921921fc9a917292a38619134ac9d) (k 7 14 0xaf0fe234910ab122344619421566085984a8d13bc958af4b42bc5a8558911862d4a10a11561220c49b304692a208e26c5090710714a28c509861562544f98221e0c42292b1a220c2ac9b2d4890af0a13125d4bc96a30c48848aa23c93512322e51c9792b12522e4d83bd2f0f21fc8b9235d49a8838a118e1421ac4a98229459aa2a48564b50aa5fc558919a21a519)))))
(br 134
(br 154 (k 6 13 0xd487d23a4e4a086392318a5488f88718627c59462a322b653c839190931662ac1ad412925948c9c63154b09f44cc11510fa1e44085487947c4893329623248cc518244cb9) (br 145 (k 8 18 0x2a46086b0f2151464ae92d28e3bc5a88c9865185786b15628c28cc31820d628c28ca93447786b8c726e8c926156604638b915950431c8e96315630d1925a3f81f8ab1470d254caa9371a253d7933252430cef17f26e8c8a49192541d44c8bd1192a25554f2ae50468a961a25544aa3e998a595914730652d2b26e5d4614b9b222b252c9286327eb092d14b30417a9599b2965248791d29a1ae2e415c28cd69ae2944195e30ccb8778571ae142c48a54b46386b94f1de336625512925753751c2e42894710215e8ea6690831c9506112b2964dca913f584a32b22a24aca6a428c98a0bd25a52435d4117d2929b8a485aa828c9462ac508d109f11a23c9994917d2565657f1565ac3145c9372d6144b09332922aca1119344c494148515) (k 8 17 0xa989b1662cea08b3a32054aa24e4c1122908d12262ac54c3895f10e50c484af93f0c65591909315112a558ef2f44b8a51462325a82f44a9561dcb30a30f24249f38c52c5184985e94638c778954fc998a58a32824fc49907256256638710ab0e24ac1e44488727e2d49595250cd10a59121c4958e3286608ef51c1221c54725610a12e2ac578b34251906b12a5342255128e609868f807c51a7e4cc62c9f8a312e43c718ef22641d5323214727e49495a3e242838b30854649998650cc5)))
(br 132
(br 113 (k 7 13 0xaa2048a97911f1365183e8952ea4841943889524212841871232309152ac2ac529662244644d8a995f27651c9086313655855966608ac95f2a625c51cb31464841847b3144dc5288113e2ac688bc9411524ec4f99716626e8c8c54844649c9570de2a490a2659d17) (br 98 (br 145 (k 8 19 0x296254908358ee5bc4e4649252aa24a614be96d2ea514aa88f336b785e97512a23c9322a9b83294f0a90ae1ec5d44a87535d2b106a388ca2e04a8932f5510e245c1ec8b9828f84e8a90951e42696b1771ae60ca58c64bc3782e66b92f2ae51d8309d0c6a58c224c55cac86bb4e62c18c6b87512a2a45ea3e256654a48bd494a989798928e5548aa6e14f2e64749906b494a395f17a4ec47b224882b93b13253cab8630ee1324649289c93f18cd711e24c5f46b973122624309594dd61052a56172a295523a08512a6b83b08e1fc2f88305726e5cc3a8de24d47484a304b2c62945784892123c5e8baa2a51c51c9082f19255c448b913211665c8a8b796155c774ac5645e89525e1721d44e8af17aa8a3e6185e8a918214a929192424dc47c498990c62946091e4acc7) (k 8 17 0x25c3b90711e25a454a89592324948f8a3242498339570ee25c18c4a8af27e2f4968c88712962542fb0651d1f17128a484a393b0c927657a0e1161ac428952ccc313927e55ca39430be1465845e864a425245993928a1668a86b51514aa3a6e14655c598711514ac9b92d1128f8ab8b318e898578b30bd484608518831669291d12d26e242598ca95e0ee2241b9468f8b29250c91c460a26498329572da5144c9852c258c9c85ca2a1371dc2986484a8ee11a2e915272594af12e958119372ee59cba96b13712625c325212941924b9372e44e4a58c926e5785c92d26e2fa3e26e12e8f9490a52e49296661a5e2c223e8e9651224e44dd49232272244244318d741ca49191ac6083d89c91926e1c46f0ba3245292a18e4dc5989b2de5948c94544c52c9b88e9222cc60896945226b289b2c2978bd864a8a2f6aa8d38a5312969492760ca9791d4842ccb396145517)) (br 138 (k 8 20 0xb91664dc378ab0991462341c4931635e42cc638c30b91d52b09284f8a313644a56b48638b3256186238b93662bc9c8958c32c62e57d15d167585470c31560d626d7d3253715d5055115129e51cac89d05caa28f859a2629e51489ad21971a2166ca939172214751631362ccab4dc51ca78b317296ada15e1bc558648b944c2244196727295abe0c9504b089b96758c1bc4389f3224b4a09652b25854715911257d2b50c224618b98bd30e5044ac9692f50d1f0af0c9564a98c71862ac9da0e8e8a08d71412723a89c95f079272a88fe2a22344c94711915a2ad1f11f28e5852b30c0b935c2ca6e4acc913711a5e89294f256344558a792b1392563a88f8fe51cb915e2f58304c8c91ae2445e94623c638ab56431c575471a22fa2ac688712829b92b03e86b29e3f88d5b4afa5e9181ac8f93b16655ca0a5e52517) (br 161 (k 6 14 0x25a51cb598e11a5783f92d1123783a92d24a18c2e4a387f32e3046489d10e4dc5f166344ab14d28e5449285e97f12a31c6b8a32251d) (br 140 (k 7 12 0x51895166156304568518950e22b4930fe15a1464987f5acc314d26e5049c95727e1562cc4e84b8ab2254b0b315635d2145c2b45791d28a2ac2bc3c941182ac8a091d28aa58c18af1062ac4a84095a4dc23c379771594dcc31652ae52ca89723522e4d128d23) (br 168 (k 8 16 0x17515e324be820cc78fea596b2562965acb6a822821661e89bac65ac688b197d1a246a72296a485f4a0ae2112504bb99129e345470ab0ab344c90891a218cb68bd58c344318894ad450c936666cb19590ad52d2513917d58cbca9a1921dc568631720e253c5688313a1dcaf14d0fe1c4c30c331c19ca38b5906558b98751321c455817cab11e6385149929a2acc317aac8a68224ab11e24c638a515a5343c8aa1562f4aa8af172548715d44e41321ec5c9466ba96918568ab0bd5ecb183b92307ea59451970c35f4a5a5e2e2a08568a5156598598c714b4bca28bd2821562cc1743f24c5c4558bd2fe28c892a421c4984b89510e2acc31ae186598af1c51d) (k 8 13 0x899372ea1062245e8a68d6175230911722748997128e5ac6494d4bc184488e08c9322164b2926182554ac8a32ca184894e41566389f9132f45c8c90ab15e2cc5c90717d13a44d2f5c54513f29a1fc9084989929a0c2254d49561fc8ba3a17a1fc3c8af18e146244c9975255230ab1465b45e44e8c15348ea5e23a1e443859a5e45c908a68bda3a4842345197a2cc9313a312484919650c710e2bc598ab2464e83abe85193f1262bc59853c4ea9a47431c9b9911a24757b4bc8bace2ca53ca593715618e5145593748c2bca68c715652d89494a9)))))))
(br 140
(br 139
(br 113 (k 8 16 0xfa3049a89f9750971749a88b4743443e89d136648b914d25a514ca96906f2c44690e07118226c3388310e1fc4b8851168ea7a192214c0961254534534c948412a22cab18123e4cca28de12a2a4378995f44841e49992119d3509912c654ba96928a23e4eca296d0ca2ac9509512e2145594d28a3453d16a8e90f2cc1f44e4a28352d22049a8409351f44d96223a5c49a8a9302514a086b4f45985145892162c9693d06b0721fc5a9665c80d4549622e462d213249f) (br 98 (k 7 13 0xb11370de8991f15215244c3588996158c83096962514b0a3a0ca47c2799216211a2c53d2662a44e89088116215260c588de52c2c4378811ec9b35cab8609712c238228a4d53d32a26e87962484594898bb9211628f8a58a2a7a8e9372b62b9660f62424b82e93d26a4d86091d0de4f4909666385c8c913a2bcc3) (k 8 17 0x9707d28a23c568d716648c55a761ae1ae2bcc91022cd67055172204378c914b25a4fca0a3a4847505723a2e44b89f1822542b44fa0e44c27cd71160c12262cc6b8ea22c6f10f0b92ccbc8d74d42e4a28ad1ae91a7a12a162344beafe52c25c3d8ab15e2cc618d12341824695b2966ac3c8951625c53509f1ae4d43d9714b46c44d8879a25c4349413022242c4a91829e93a24230c2644b97235c214648871325584b8ad10a254b3097156514a914b1524f44a8d108725a6486b9824e8648c11721e49e89513d2e22d437923192254ab1ae31c890c90ea48c9c8b909759c5ac1d8530de4d47b06f1925149a89c9672422b45c8a91824795606a4f425cc7a722e49a8ad2cc2745987f11221cd72c51f)))
(br 145
(br 99 (k 6 11 0x6127218a6087115a3441bc4e8d716f2761ae6093924c4f84489d2d427cad1e424c2c87d04e956204618ad47c628c12545349e9391924ac4f8ab22a2b521) (br 107 (k 8 17 0xf231453caf9511ed4b22a1262753d11518a3042b9392a24cc4e86f15211e1ec388608fa3bc930b5264264b92c40fa2145498a2b4504c113d0a93148a8b923d21095abe1029f8a88b112128a155d70892a2af93f60c4844084091511aa885c91510a2d48f085132578908bb9622d42c5154dc6b15f15a314588588315443c8fe28a2a45a9372fe5349c81d85329a31495a7e10a45405ad68f8485510811e4188b113a1062745889913922a5451f2bc2745896a3d82f8569832a4908891622bc4540e95115206c4c8428a9484c524ca30c129e55c5c8ab8b50f20752ca5f57f2c45c9214cc13a2249d96209a274c286310a20c5496a4845ca7a2a22561ac1d49d8f21b4a32c62bc1cc2563c9464ec588af53c1e55704cc49a76af9573242e4b54549f) (k 8 16 0x15a58c2bc8a86b14f272d385c8c1654c1a3e52c9d8a094d35a524a8895152304514a48590752a23bc62abe2a234434a9a9e88a8752f2314999614844842049089d45424a999de2da5051f324504a694526a2a44a8518791925881fc4589d2ac5489315e2d461a7a2665845e41fcb10d623877484ad0c918a484ac8b11512422a210a90a2a1510f6589591ad0b21dc3a98ab795e30d2b4dc2e4688ab2a23046194b04796a544418c518616a185c11828e8c199212aa789f0a92c23445c8b113e9583a899192544628b929e2c29586294d08e3723045ab2e24cc312b27c770c916f4ac6a427551266314588c125623d594dd57)))
(br 142 (br 97 (k 6 15 0x778971921260e49a8790fe214a093919212a31c438993162245598212a10e518ad15905a1d4c585d146254448c910e4987f5ad1f12d0d65644a8a320e324c5) (br 157 (k 7 16 0x23cb787d25628ca18b31563246b8598a192b166409820ba16667cb59822865a9354f45fc9e8531ab2d613cab9664fc2cc16c953bc27c5a83396615e23c3d9670ce16c4b8b33bcb14cc28c1e4398af102306634a28fa2244b96214625c3887d0f62cc559451830ee2cc408a30811464b96a264d112a286214c915f099624cf82e883b3e55855966609c60af41c9992b1c628a4b42c8c11020f6298a58a2a7a838e308115f38cb324cc5) (k 8 18 0xd10ea5446093d2fe1411523049e90eb389e9512724b84e4a88418b316a1d4689822144aa7a106544a355c5045182a4c112a4483445a93d5ccbb96708b1122d4ef0d10ce598ad2c4224b98ef27a324428952ce28ce34fc53415258a3e59cb795127a2cea0a862ee5449f8da89709f10a25d732d259d57286998b59412725a48994b26a2d4ac9450811570f63a83316a19c4ba663244ac3a85d16625425454992a884083322622c878a88a912e2d4638a28ef2a21f8754cc930812964d44c8970fa324438b338c21c839671075441bc608631061b44588512a7180a9672ae09cbe89b1664e4a286f0fe2de4f46489ca8213ce350c11e2ccb114316a5a4bf89b55c4986718e99956af8c5))) (br 97 (k 6 13 0x2d4a294115a4e452c498ad12a4e430a664541845198a22a47c3e92109d102628953249e8878992ee26e8f83c8b3102264c516a5c8438af132324325330fa12a4f44f9812663249d2562e4c1) (br 85 (k 7 14 0x21ca6aee69c27cbba9e52cb78ef27e1924e46084e93d10e9f94b08f2da4f44aa66ab827c9e8a916a5c89095922a21ca589528664a0e2d6504178592ae41c9f93710611e20cd58e32c648458d3745424c4e8b113623c23c2c97712a71a6626e1622b44e9155c490a7aaf82757125a484254c91824e431c5c8c945438c568c90be31c479074cc3048a88d12a274598ad4f53b) (k 8 17 0x598c918e35c1ac4c863071102648b51070db9632e4630f22cc638fe1ae58c9d50c324598b52261661f49d4ac5648a8b890f1ae5ca7a0f255c6089313a28a6384989d28a0e8608929989c9151162a4a18389bf2d6194409412ee20c9589503f2cc3e92e27a2e22c4b91928388738c28c648b91710d72d641c4988f1f425c838c19391ecb91390d66c4c907d2ccb10972b621c9b8a78b124c63a421522ea154349624848a89087b1ae5ca7a12e1cca78cd9663562545893d2745dc838c70ce30431cd715a2b641ca589511a649261de4e4648f69984c8a91724842e22c4b92c2b18908af8b219c43a7213a12d2b26e146254608a9324e304e88f29e41c9995e38c57c66d3729e1ae1852b28c638ac8d70fa1ae1e44b88d0652a52113a166234639022722040e50f304933153b))))))
(br 138
(br 104
(br 145 (k 6 13 0x14217a5844c9254dc4f47706f0c62f44c99713a5dc264771265188f8af126274b18b991f51cab0b527a2b44792113a6389596126e4f44187711e11e2c4ab18e13a24c5889904f3125e4b085d242558c73bc71) (br 139 (k 6 10 0x378e30c706713a2b4558590ba59a6e24251463a0e0f613a2bcc91022820debd96d4bc3243a87f37a28ebda420f22d4a08691721662b65fc6f07e21c3da8e9e8b39214949b) (br 151 (k 8 18 0x9115e2cc3bc358b312e24cb110223a20c5788e89329e598ad5e42be43d991a92c24ac4d8ef0911de515695940dd4f264204205791324489b8a12e20d61681f90f0e21361c57d2caa284d93b24a53ca183386529e1d44387110650c8f95628c91056a3e2bc5892b474c90588a3106a38589925c85448fa8a163514cc8a31624485511f2861365595f0fe28c2c42f86b15a1b4578578ee5a5453241060ea2c2d4872a38388832be26ca18b1324b950424c57c7790f34a0d228c878911e451d7d5a4a294109b9432be5154112b4741a4a294323a57c7f32420c26c589925ca422fa58c58d3716321e9e89babe44c5a45c8c90c92da378631261722e21ea7a0d665d1306f4ac9b08712e1ac4992d17d14228257c552c42f4a28b110e5a8b90a312225c4384391f08728c11c972c45c8b50b94b4ab17525a2d4c73bd39) (k 7 17 0x5e8fa2645a85a9120fa2245f0c926c4183a95e1361d45a98e26641c3889b1664f41f44d947266a992617d06e2bc4c9624b41d5210439212f664d471fcb785a8478b224431c5a9121a53d05d38c648488830ea1c4478591872c257cbb85887151c4ca5a83858963132324a4838aae3122a22f907166a3a3e1c647d332ac31c879071511624847116624d3b))))
(br 144 (br 80 (k 8 15 0x29e2148f92b2ea5e4184ba9792d2a893909710a15a2bc8709730c25c2142893e1864389acb8910671861c624c4f8c32f41c44f9434ec30c4d8af162438f25041fc429510f225c289690c915aa18af13915d5f4a38ad47d6b05128e1a44697d18e4e4a084786b11a2763b89c88d0eebe9414dcac8208c30ee4bc5e5372722b46385129215a4e4ab3bc2eaa896f2ba6749e9391390a22bc9d87718e628b14ad230c09792d22e4649234dc4f4a293741c5054917511a61c23c588810f24daf60f60f22444791f21e618588812f2b88c731517) (br 100 (k 7 14 0x10a2b46284d92523e50c47c6298615c4fb2e09b28657c7191f564790a18c547d6b13b25e1862bcc51c62ac1062b4afa864ac62a0e44d1d1071452926455f09c91a214838b90af11625c839626291f45c30c998ab2a645c574a894f18645c9785c8ad2ad1f12f23e20e4bc8b8ab675372262262bc459472764bc2c4488af2ac62a869a89a87f11a24c568579352a26b8ab0d71620ee35c911062345689f4ad23) (br 88 (k 8 16 0x44c4b87927218cce8b593933a9d84888b13e1f4338b306e26c47d3911e558a389b11f0c62444d9564dd2f08f28e0f622c2b88f28c65cbf94929e33aa393e2ad2308115e63cb592313d2729a8c0a3e8b89c86328a5648e9490d726a2e42e5372864ad3b1592720b2578b91664ed2f0a22764ac9b9471372de51c4dc3e88f29e14c9d92651a462462ce26c3f88135c5243e8b92cd17314544a789712f2cc31427d1723a83850c632a29588e93944c1743485c87f2864d4838ad1e43a85c8750932b4598a613e48c3487912638a7a1ae4ec558b30e22b49786b0a62042b46288113e8b92316129e474838b922eb4989674bd) (k 8 15 0x14716644c6b9510d70fa1e4189511225e89c95318c2b4af86330c16619cc313662836863276718488e32ac25c2383a8f221e4ec3f8692cc468ad12b1c64f8468390c670c5d4578e328cab4bc27a4dd5f09627a6acc3a6a2bc43c578d72f626c9c98a8b84793928e15e35c1e48510222c479462de1ac9593e2b44f4428ad11e3884f91a07b1ae3a8a89391161e46317a0c635cad0bd2be45c4193e3f86b87b11a1e4b588f07917a17a31946204c51472ad23)))) (br 100 (k 8 15 0xa889b27656c9a93329e2ae0be2e4df8e356435cbe9622d6644ad9675451f09d94627c5788f9625642c438c51abe9aa8630a2e4bc8850aa59d371350fe1dc468b93060bea1a5e49454ca18d723e13e5ec27caf8874d4639434bc55c4991f4751309b18e2ac4f8c51532ea1628fa2e4946042a86128213645cc09412e43149d91721e26ca10c516d23e8b94127649571114a191d12322e1720a48d13227c5581ac9593b0d75c4c52265894113b2be1fd431b41e496858c57923244a0a5e1862e43c899156ac8b12862761363c85898a38d2b0c71ae89a6a9c8ab8c09432565c44dd415d45c44891f282ac89d92b1361721ec2b55135c6291f2c44b49d88395938c9c81ec9a89d8c6314b14ac5451f47447c9593b2be51cab89d8d715631695991282ba8c094156428c3c93712619c3f89f23e2acb148c57c5093b26a0de2242b8ab20e9b91f13523e4392545d49) (k 8 19 0xd723e5043f9751411c6ac805445a862f4d394925660c28e8f89b2ac9d96244c27c12d0b2559de5446289618a1062b4bc8e31868f92b2269aa5e0421e48f8b095f34225ab59532f69e8c494525e5b44b26a4951704787514214235a7a12b22c4d48f2c44dd2f13723e2f45dc23a6a2be35cef0d71fc11c2b9832d64ecaf88f2561624d47788f23e5ac9d9ae3194617a2645dc779475642b48ba7a4bcc30a12a258ca388d08928e5e4509a317a1fc8792f0ee1d44c9773bc9283295714260c9aa564f8a39352ee20cab89a8a89ab2c62bca39de284b12ad23))))
(br 104
(br 113 (k 8 17 0xfe2b43092f08712622c1889507d23e4953924419c4589b15a2552108b12a544969212f45444d89789b2fe184319121f44c9820c90c21d444a860d4478ef0a4a424fc8b23e4f4a896212645c4784f4479174e4a496208e26c8b95f2869796a1564bc5a854c929432be4f44bc4992d5e47916a1a44c8e20830931e53925a5145cc4b8c39492b2505212c420c25cab0ee5a9de0de28e1bc672ee25c4c87726caf07915a2c43d8890930fa1345f42883c92b25e24c3e88f484b121c4b87707b26c2425584c92d2f43b8fe4eca30590d22644bc498ad14a2ac609252862649b0a51fcb3) (br 143 (k 8 16 0x962ae564b19492c45984a8930ee2ccaf0fe24a52cbe9672ea5dc878f20930d612c893040e4309230b31565045183a494296638652821dc8789109625c519121563fb1229a25e2b45987e3042e8ab08711e588558c103131c890188990ba48c930ea1824f49689715224c5888f2ac264a38ab0ba2c43a9663885199b0de2c45e8b310711e2ccbb9560d631c558b351c7f5442a4a289125a2bc5a86b18e24c2ae24d3f189141312b98912aaa39561522d4aa8bd1474b41fc4489513218c968a515a638be8a92a2244c39492aa55a5e156554b187704c8ab24cc748cef09730e4f4638b189112e1fc8f12d41c598a892d16625c8385192d0a641c870d6a398f0a316231ca39871124b42bcbd88910e31c6b1471561746396633262c969592de515494bd43) (k 8 18 0x4945a8a50ce4b45782d52f276494b322651c59c5fc5cd672a69c8519872e61bc8795318d0710fa2552116a5592f50ca28778a92b21ecb39411362864b4a34ac2d48b87b1263bc3bc9d9732ad071662765f45295328652491891975292a293908715626c529120e243c9507b11648c294569131462cd391844bc918879672cc6f51328611e25644c4795e2cc26c9da86908f211e50c8984791312cc181e92b524388518af0eaa096a9e8498672da3bc5a897a2650c95a6627615c1e99508f2a4a28978a915e23c358630ae25c9d825887132254448612ad430479522ce9089092f1364ed4313b2cd3d25a10e15c28c2e87b32248c4d95e2cd2b12d10e1bc4989092d2ad07544b1)))
(br 144 (br 113 (k 7 13 0x2725249791320e4987b22e0e25ec28c8716115e315072262a65453d17b29641c9a93d5a42444fab2166348b399b0c6504b489a913585392f42264984a93513624d2f27625650cb308f10e51c1249b1072d24f5352a2559821de50c368950ef5244589712f28c59ca894d22e184ad07d1222549684887d2c24d50712d524aa8319072aa11620c6115aa895609b50caa982314c9) (br 88 (br 137 (k 5 10 0x17908f33e5e55327213e3046b8b31364d51716b2c2534af8731661ae4b45797d0ea3049f1de24d33) (k 8 16 0x6b07a0d64b89b22e1843a89509b12a1fc4ec8b981194a909b0591342e82e8d22543a9820ad4e4349351525e8cb8d72ce50427d0f10f12659c5595152c45d332765986b8a910e30455860a72a18a39231462cc4b8a693b2ce2cc4b92f524a186296115627cb989b2a21412e6a88c5266a19927781ec4d90e2f41c5ad0ef13661ca18baa9a6fc968b096952427c4d887564790c50e22cca517514b246cb89d89d89f2a4918e20c134e48c5a4a5a8ed69675845f4d692d31a35aca94552452aa20c5332524792fa29422cb7a469e8409430fa2cc26c52a8e99a5612a5ac3e99528215250c55959292a88388472f66dc439690ea6644a8b388f12aa49434f42acb38af1262824d5a91362f6074b3a9222e4ad610a39355844b4bb98333a59ca59432a62ad49544c907d2c212a1f4a992b5a4ac8a92f44d4a28c925a24ca887331507)) (k 7 15 0x13e5fc5e9392ce2bc59826cd7282608912264bca38c91072264ac3792f0932b24bc8b89791769ca48ba05912228c7b0a69de4bc899260911361749d95e25d175ec1ec979491de4ec24ca491322ca1a7227a0af2a2584b9a7a2f4d708314635c3b8c74ad231952d230c22c9d8778a530c4ba5645c4d89a92d41c4ec6b4bf92f29a2949da5641d5126650c8999225e22641d5909352444c4aa7220e1dc898812564bc8b87b2a444cb3304c5))) (br 100 (br 160 (k 6 12 0x52c518ad2a241c244a88a51821ac519122ce5447f2261de47ca889c92d12210224c5593554489936226569622566c4bc96723e24c568a18a1b02359550ad11224d134cc28c559350970c228cb11432444d95109b304e3) (br 164 (k 8 17 0x4d87d2ce0fa59c4d86b0f24ed391522b460c3594327e8394525a20e48c9d8d7152246969454ac4ecb193f25a32220e26c44af254ca196716925e54d390d72a4ef14627e3046b8a925a50cb4a56a38969671de2a42b4588a9204c889c8a9156a88a592325e4ac4c8448ab16261539244428958893051f12b16226ca1873302584779391021261a4458a30ca47c4a89b0b115e26c51102548328c312f0a52462bda50e652d2b13650c8f8c48ef2e626ca1a725a49110a6280c660c4489b2c49f22e1173aa4b45196723e588c54e4204778558a34e46d09b27e45c4a8254d8962558a313b1626284a84d87f10e2544195628c154288b131551244a288509b304e3) (k 7 17 0xa51462bc9a8778a915ec08bf8a318a2545496212a38cb383c93564444aa230454ca88a926609b11221c3287d0c23c95104a8632a24fcab06226c528a3244609c631252cdca3e3154318b1462b4628c114d29638d330af18245d1f44c2bc7188932247c584bc8a954447c448e330525))) (k 8 17 0x348950ae2f42244d9170c2254b117112a5343d84a80d1365898a1561744bcc509305518627c498f22f40d2ccba84392f00d136598ab38c5f40e96a2d621c0986b2a651c26c2396b27615c319c6315430370a24ec4f8c30c52464f4878e31ac43a4a25e26cb68b99632b252ca998a50c4d45a52f286998e344c544558478b32a220c6b8af5cc9287725e11e2244c92548c878718934d44bc379572e61dc55c37a2e16224c3a95e1122cc3b92d31cc51868f88385e8ab0aa4488b9362b22453515950c4fc3584d2d61592f6269352d69e8ba95f4ad4706ba7a1d45e9351662da6ad2b54445cb388b8a91128992b15731644c932729985884189195635c3b89187724c89844975356589522b22d4489493561dd350b10ea31c2c54713235c578b331e5dd4332a8f8a383388f26c26c3890e4f44e44c86b1061dc4d95e272264b338d41)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 136), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).2) :=
(br 97
(br 119
(br 138 (k 8 19 0x17e1dd311d227c4ac4f94221e5983f8979472a243cb114227c24c8389f0fe3995b54c4f4aa9592a64b49a9312d613e4ad2f2b65dc5544899125e1624a88907d04111a439420ae59a8e1622fc2392f55c51cb98bf34e6544c93d21e5f45e4ba89517e9a92525a8393a0ae2cc459571462fc4bcab92b1dc2c45fa0e1622443384113215c958892ae41cbd12b18cb90b513a13a498770f61fc5c8b331c4e49a89f13a474969551871491d24f4aa8cb93d6ed4748c598274c716221d2f2ac31c8f) (k 8 18 0x1532462bcb98598bf52460ca9973262254a395513b2fa9592f4248c89192516f11e2cca5232a88a593b2464649592f04794aa889292f256849120c72cc559823025242cc87a7618c4bc5f90f292b388c92b25e6bc5faae31c839721722ac188810813042cc9d0c113a484918a690f20e65c2b9574ac9792a2ae41cb089d2e6484a795b2569a84ed0706e59c3394a09f92f58c3390f08f12147487b0e4ac870ae27e4645c89d1824e49092b41c2768e8b5a724ac274609392568392f55d3d0b310226a4c4a48b32b22649d0f20de1ac4993125643c518af13a284b51354841fc9582f12225641c4c4ac92a16a5093a276224a09632e62844a8230fe55ade17a2ce4f41f5231d2b99312b6285530ab2ca18c4c8a50ce5ca8e58877))
(br 140 (br 88 (k 7 13 0x43c9e843923594244ae9332569a8ba96505f93b36e64a6a48c4ed2b13523a2cc4092b4cc2664798514d11e6c97525a2744cc969771b2614a489592a48d65545611231330b25d441cc925a274b191d25425c9d9072c29a88e96a558958c913327a43c968c94d4b9) (k 8 17 0x7918e3343353516a19a32c52ca88cd5c49f0398af0fe25cad86b0b25f8cb32465c6393f4ac66c4b9070b319a4f88f10d20e9c8c924c8e8a793f20e304918cb1352e22c660c9a8638b515eb8aba29a4eca497d16ac69512442762fc83972878b38b512654432c32d711264fa664749ca7a12243c5f90719220e518b893512a12243cbf10f0c621c9a89f302254b50cd17e4784a93513f21e5f86310e28c4aca099529a17cc996713b43cb52042fc8393312a468838bf0fa64ac220e4e45c49d16a2cc4b89f26a26a2ceb0a762e24e49e90f18741d172e42d44f8b32562ee48c99a9e25c4e4a691d41d0d09f12e4ec15c4896727258c8e87f2cc192ab91d2fe5f8872acd9)) (br 154 (br 73 (k 6 14 0x6394721a554878cb9330be6cc7d0ee21e0b47489922e4cca791e1fc274a584baaa58c9c90f0ce1dca390d11e31c3a4988a393a4344793956cb3) (br 108 (k 8 17 0x3a4aa8530ee26643c970b52721544686b2de2628793316f24a60c2a8e90ee4bc4b87f53c4cc6493956c28c64aee5f8bb89289730e5dc98a9658c999472a627e494b19532665dd5b1472622654f32c4ccb695b276484a792f23a08f2aaad8b0a8e9885e9332ee45d2505724a5ccad8b095b25e8b8fe598bb8928aa56c3188d29e4cd0d157276282274aa8b90aa996ae97311aa385343593a2e59932e2ae2fc3bade16a4cca894d07f2cc51d4f1721ac5f8774352b) (k 8 16 0x879730b995615cad92b2de54c65a8e1666397713312258cada2e0790d623d7117e17e4944a87f29e6484c8cd0b31323358317e9584eca78b9324a38a79491664ecc48c91729585591717e18d314541e48798117e66423c598692945a95d11a1462fc41ca386b18c23483a2e5c85c88d1660e4c14f49d0b927e3242ad3911727e51c4e53318c6fc4391a1725a45592d09912221c458815442ad3305596f484a890f23a2c84091d2b65b4a48d6bc88799b1154748b91e27653c9789d92f58c5cca78b0966a385cd491968ea7a1962a22ac5993d1962d54725a12214c5f86b196649d22e645cad8ab91723a9e83883384732ca9a8e9884b8a312a41ca487d1ad3a425e51cc913214b51c4b9574c45993a1322349d86b1310fe22c3397e41cb94acb1))) (br 168 (br 56 (k 7 15 0x4f44790710d0128652352512a2122cc5c8a113b1561885f8b911a2845912a9e93a13a2563344e85d164878c912b61423c4e84f8ab12a4343b8cb11e41c4e8c9155550871921925584397a275253644844e95d1924b48e8a386712e20e9d94a3a4b1) (k 8 17 0x2bc3c95b0d62aa1ac6394f196a38c59552c241ca092511527e1942cca52762e652ca99414942cc2e4658bf16635a5e18e91a7a18329648c55a4a11e52a661664cc529021328693a146274558558ca1322f45584790d15622c4b8b243c6492a0532e44e88f156529b21962945989513b2c251c409212b64cd070a11d22bc5989710e29a2748a887594528954acb110716653431cad8b093341c3ba762f4930cb0c919c6387714b19231cbe92d60c9c8be95512d2aab391518e6bd2b2d62aa4f4b189f19232c95a461562f61cd2b2a609d62cb08b31321723b95310e2c254c9709d17e4cc588872ad6716110e5bc74aee1152cc4998e97852ca9a7a13265cbe9490ae9585e899162162b08ce2a65dc8743c4cc31c5c8bd22a524aa86c8ab434b30b112e2cc5bc810652aa4e499a1a3a4cb51c7f)) (k 7 13 0x51c878b09262c651c8e9622c651c87909274b311d2422969c92309d43cbf17323a2724744b88723c3649d12a658c597319a5749c93d22a29a2bc5c4ab17a14a5d4558af13d54d172aa43d21147475070b12ea2548a8ab844ace6746584b9662844ecb88d95545293a29e4cc839470d630218c529554ec5e9722760dc3c8a531d2b16511227428c8e94b29e2fc909331722ac4e9b221d0d)))))
(br 94
(br 119
(br 113
(br 138 (k 6 13 0x5187917e1069e844899142c390e15cbb8af8bf55c154378b931c4f4498d91662be96925262878439590ce31c5f8a314e958af) (br 96 (k 6 12 0x132197226358959066387b0959626b4bb94130654c83843a76538b310726a4f44888d24a1121f45986c91a2852f0912c4ab) (br 150 (k 6 13 0xa321e0fe3d8518874bc5989f0af14e14e4a8450ca2249293d34431c578a31025c84f9921392846489e875172aa9350ca4946d09794f17e5584a98d066174978872264f86488915e4bcd11024f42764bcab2e485) (br 156 (k 6 15 0x16d2ce55c63875172aa95928e1729e84a93d2b24bca893521a44d1d1a72b64f52b13b25e5f4aaa6215628e5449a89506229c8392b28cd910f2562840ce31d512562bc9890755491) (k 8 18 0x4f4d790724a29c9885f2e62fc4c42943e8b32ae17c3789f51c95a1e10621a4f5472ee29c8389293b17e4bc8752c494839132562ae5a52f61c3248e85989f23a1f4a50b312628c7512a192474856644bc4bc2fc8990714e53429d2b21a4286d55c4ad0f23a14627a4d52b14713552d2f09f4744f49795920e44c8691d66479154ae8378a38ab21cab8930432a64949593b0fe2aca713b0d621e9291341d6309f27621c5f8a387f12258d2f19c4349e8932e643c4183e91d21aa38a393b21c4ac9294e14a1cc5390f0de494b317e09f1064395714e518878a72563f8058ab1b21642095f1472ce1e8a3aba18e062a098d2ba898338c74f454ca393b4748685188717e31c578a595f0f621c5795717e28c6392a3520ae418a12952b0a31662ac5795d0ce31d2524551)))))
(br 88 (k 8 14 0x35ca69230552b28a93116a4741e45992226a35c5392326256c584839314546095117ea98919530ea12f68c9f97359c598e91532c651cc593b1151b23a4bf89516a2452327ea784b8a707516a3a53d0b351c16421a2a9882c91526a3a460a0e558958bc8f24c4599a50da12e6c84685e55124457895a723d89c9512ac22468895a6a25e2ac25c9f10711a3a9b2ba8838630d60f6284a39314ac1aca38a38a39463d8bf4bc4bc3e98b14f31695835a7a918a392315e41cab454b9) (br 138 (k 8 18 0xa386f10628c5f91d09f2c260c6884190e2c224c4492e21226217c43ad2555472ac25cb186714f332584b193e0f627c358a351cb909517e224aa853c4b8ab0fe1bd6b10e1acc19422d45c98e17e31c494a7b1627d531552c254c408baa6a8386b8c78ac98351c4f9631aea083f98308351cb189f4bc1721254727231c53c4395f25e19c0c45398e2a653c6389155435af22c657c8e9ae9e84f4a71ae1124f46b98e92a4625e17d1ac508a328e2c657ca793933628d23147246978bf2e421ca388d16a29c5c98e958c785712e21c929d331656c9a89310251c4c4958398d748cb383984713e41c4b94613c2b8bf2e50f) (br 108 (k 8 22 0x5744395f29e62c9c8749552ae59c5f9390ae35c4b9d3316879352624bc21c498d744c53d3b2b63165fcb397312243c6b8bc92f28ea788e8bf1468386ba2656c35c16a959355342ce20c3d8672565392f1222fc51a4a0de59ac2408b192f30659cbf96f2a62a227c3789309514a1bc4f8932cc1d8c589334653ccb8834fc1bc49a765bc2cc4a8832e64754715c2fcc58af9230ae41851ce95cc870bf2aa1fc9c8c10be87b2a2235230e64c4830c11124c49d93e538424951a222424d3b14e54c972ac29451cc5a9e12e4bc9d9474ac27a4887d12e989071122aa3a4af8a32c213e2142b8a34c4a991315728e0fe51ca30ae978f614a1548489c89f4f45d44ba6229c9f95602f0ce544ae83593e2ac5194e28e0e6214a735d232e4614aa93124a24a8387b13e1251465cc498ab0ca224aca3a28e5848d0bf4c5232b644d0d) (k 7 15 0x2962fe3d9831562e415ca58ab1729f90f17354c9d8c70c72a624c418ab13e4eca08a989f15313e449410ca4fcb0a1a4e52315521a8e85589da9e4d4b090f4c45844389f4ac0825b4ac94f48c8e85727e2625546b93926a4fd5b07f1392ce4b4b08529253a48913e16a0e644982558a988d13b24a4491d2724ac2549d8571566098e12e43c4e4a8a461122344b95626a29454d091350c49f2e53d)))))
(br 154
(br 138 (k 8 17 0xa093b29e27645cb08ab2c4a98bf0638bf1c655d4f346978878631732b65c539132276276bb848893484a085cab64cc5586b10e2fcb09175e42c49d8bf18e204d741c38c638ae8632a228cad98317e2be718c74ec12e28c9d97225463a8e1c64c4a38c74bd2b02f17e474539532b64ac6b8e311a1465e45f88b95f2426b83f88b2cc2acaf1311661663a8712c42fc4b89f0912cc8d2e425e51c5391717e0ae1c44696637e6249992f22ebc9722564ec9791711a254e31e53d) (br 83 (k 7 14 0x474608a78ab2aa9c83c8592e4554e91471ae5acaa89993b3a4294aa9210d635c60a3a9e82d52d172868254d906221e53cc499727e2acc111d1d22e453c9f89536455b3254caea6232e4b4638b518212e27c5f91d1629d8874ac13e1f4598ab2aa5c86110220e58895a722645548e8d721a1024352b3648d12b2624e4b192d12d1b2868c713320e4e44e4b11324b46caa61c64ac871390b2184748d92ac7f) (br 113 (k 8 17 0x11744cad92b16623a0f50d08714632419cc08b919247453c8e9a5164358f229e4bc8b88b92f18e36a262a21f45f8c713e1b44ac1c9512e5551664352d27a0a341c4bc8794f28e28c838f220e23a43c1021e487972ce84596f29e45d131f4599622261d455907325211312565545290d12a256458b315611a154868471165188717e0d628c868711662344585c9311661e45f08d25e1c45890d1661062cc5f11c5f85192521a43aae1fc1e42a99711a1fc89a2e6c84396d3024743c8988a39071621d48ea7225e44c8e9311549311a20e21c469312642c44088b11a558cb16631cc1) (k 8 17 0x29e20486a2621a4eca988141c504749561131d2868ab2cc3a53d13127a2765f8cb0b32a63a48112b25e11cad93b28e0e255cb30908b30e6489ae25a35d0712b2624ccab94712141c28e4ed212624b4d71ec154ad87920e44c44d2d2728b9722622fc839391d25596212b122598489461540824842353d15f29620ca392f0d75852b27c8984b91328c27a494898a545c4088b12e5997210e29635cb08e929e1062546b88729622c248e951c9f2268683d85312644d5313b0d622c25cb516628c868b92fc19c2f87f27e0bc55cbe92521aa78970950e621ca793b25e19cbf2acd9))))
(br 152 (k 0 0 0x0) (br 90 (k 0 0 0x0) (br 168 (br 56 (k 8 19 0xd64744185530a4949c93d2263c889925244294a3843c959532e64eca385c8a39422cc86b4a528654b44cc4e55d1121841e82690d1121420c44491307907921c2b8b34f486b0a529224841ac3e8b321e53caba4a7188687d1662e44f8ab139226264598ab2ba10e9e8899532462ad8525428c598c491d2da52c51c91a7e264438932728693d17e2ac89aaa12f2aa43c9190e1666ba4a6c8959750ea28c8991d0c21e4b10ab8649ae20c9f0af0ae59c7b13b167272ce96138c13248981037276554c598121c5f98e2045542585c95527224c8792b0a119620c3592b21d6711d2560b921e2a94625643aae11227c7192b061196508bc95517e5c98e9e859971192554cb95d25653c408499410d635c2ac610f29195349515) (br 63 (k 8 23 0x1cc4b8c921a6b86710e38c4f4359752aa454c722643c4345293d29e122498b14cc504b392d30a1c69990f22aa98bb8b122a584638ba8b14f48683a8914cc54c4386b21a1121948694f75c8a84c8a52fc4088a92b17e63977196af89e91525a4e4d38d72a65dd0f48c53c2fcaa92d0f62c4a095f48cab0b59130f62fcb92a60ca558558ae87d2a62fc5896112625c408ab21c5746c88d10e3a43a8b10ca2244a8931422949292b0d6142204528528811c64992b2cc6759c38c25c5c93316289aee172494554509221cc438bf1322944f4929331d2499090cb17e4945bc5f95f4ad1531d2f0a1146454598418a5a464bc3124bd150cab092d2e41342e95925e2aa4389714b1061aca72666389696b2a62ea3d8871324746146112e2ac4993912237e4e4d943547) (k 8 17 0x226304209230d94f4de8718c91b22ac91aba2722644f42cce3162608588ab14e1f4d4959161154d909f1561023649e8ab29d090c12724242e4328a110e2c52b1b244c4ac918e90aa2245c8908f229d0d1d5750d71d228c5f89927a21a559130e92824e402c5f8ab1231324e455921254d929c20c9e86b0ce24c5f8a712f2264ec53845584558398830ce1ac3d8ab2e46082c8b909f0de508608d923a52c90a26648638b4a4227c9d82c9812da6c90d2264f49538d5515d2c6564cb8931390d62c43c89514222465b0642438cb30e321e54d1d18948435c308911121e4aa9390d6918284aa8578d748c978f616629c9f0cb1061ac3089117e12e5398e27a13e29ca795d2fa28459a76718814ad150b329644c2cc67459aea554ae95338c5390915512e14e31c718ab2e654c508890c24253d06111254d4145525))) (br 175 (br 70 (k 8 18 0x4f474913064aa60e22543996127a2149f1722acd90358bf484a695d1d23046c92b1611564a96218e44c8390d27a17e29a3e89f21a6c9c62664ac5893d0c720e1844493d2544f48510d1562e42ac48c5190722625c4c8c92565f8d71a22e4851532465745592a6cb0a1472424e444c919462fd0d1720fe434ab11d16645c978ab27a28259c2ac87a3a51c53cb38bf4acd938d551b71061ac9d9210c74cc9186390923a6b84f93b0a62ac8e9662b259ca793323a31ce304b9621ac9092f1062cc5f88110e166364b49590872ce9e93329e7185c8553022aac3850a121ecc74ac28cb38b117e2ac299a31ae51cb08559411672c2555474842e4a387b10e2052b41d15) (k 8 17 0x41c6b8752aa2c29592f06b17e28d2315b22625cc2a2e256294898a30d62fc598e625648c8e90223a554a596312b4e50d1631164345f9560da5544f50f192214b38ab19715659d1718e2ee59c638ab4744e46c95d1222b24e4438509722944289131c8b89ea269790d15525e21c408891322545288512259d2b38c4f435c9e8912cc8988b9132561b44290d17e2cc5593912271a660f65648393910222c368d92a62ac1cc9e93925a4a9622c620cad94f26625cc48848911726391d0972fc51853cb193e60c4888507509e0b48e8912ac378932cc474ba95929e4cc664c697527263963122718a396127a2824f45f89714622e559592c22059911727a43cbc98b2c2968e316127a8e8c741c1926b9af29e27a51ca7aaa48c978b317e25e4088e92f13928e53d5531c59ce34ad15)) (k 8 18 0x27c71a1e47434455a7216238cc12121c6364999391564244f4ad94f21e908b941c364718c10e318225c5098e9589992f27a4e4848651b2898559592264ac91a1a1924f49c90d14d2424f49c8f222e484979391561561646ba7a6c8958a72464e5092544f4242504999723444094e09329c4f8ab3641ac649692c2564a68c113d2cce321a4289e88e92a2b25a4a68f222638cc91072262661d489a3a2e4868518d709f4ed2b364344ae8ab20e31c8990d12a9cb0a07917e9590d22662cbe96f17254c2fc5c9134bc5583c8449422cc558559b2609172462b21566ca424e555)))))))
(br 100
(br 108
(k 8 19 0xa09332a24748988b2620b225e26ca523a4d49888c91325614a4884d8f26584d9467188b95f26a56ca996728e53c8992b0fa11618c9b12b29e38c839172764cc9f8ce86f1c602cb982127e53d5d13125e17d2a64bc8ba624aa6a2949f1464e8338731c61f43589793635c4987795722e53c959070e635c4d93e609550951350b24751920e4544c4b393b29e4ad2f1571ae918918e328cbf1470a32424bca79552244a8a39a7055484b993f2462ce8c93111924a47415ca784748c909062324749289291d164893bc4c4a3892a5e4fc2144b9de4d82c96b2624ec7192525e1c60461bc419de495571350fe26c48d1913f494872fcab)
(br 113
(br 95 (k 6 16 0x779312ae06a1f49287796711a5e4928e65289a8cd25a256554b89350d49287d07d1de588472621ac3bc254359310ee4387f08e15c338c71bd2f17212a12a9d8470fe13c998670c65588b) (br 96 (k 7 13 0x3bc41c8c92226420e29e7791910a36824cb10ba484631f44b459492a32214aa9122625041d49d89e20e3794207d26245c5546f0be3193626a4589895d25a2d644d412a61a44689322e10a4d98e2f24c422c8993345c3d92f142464cb) (br 88 (k 8 17 0x968cd2d24e4908790310c619626c9887d14d5449d08d3343c89786d0c62ac4c4ef2323aaca11632c468359191de4e8a498b19659c0b67788b2323e9224a8668ef09d2723e8a129427ca597322656cb692b23210e1bc3397723245d5d1070a6a88bb9192262ac8b9162ba46460c3683e95b164358658a323a58c9794f44c8ca5a29241c4d86512a1f4a79194e41544395b29e2ac3986d11624c8c841c3d8671e443829062124528ab26c5184d88b2e4cd5e41b42289d8871f4a684595628c4e8cb4c535) (br 92 (k 8 18 0x9683c88b8fa9a89b0ca5941fca79332a65d49d9654c49591913b49456c8c92b17928e98895aca2624acb8aaa2944652552c4ec4c84d4990aeab84e92545c265474bc41c9a81eca091941cc586b142194aa95757c334989392aa4c8929191554d51744c494a893522a2849da420e64644d95314718c0fc8c90725eaf8359252624653b13126a44caa8650ba4c857d2f2324844bca99212e64d8971ec55caa95308d1421cc4d99a4845b44d95f4bd1731c1dca395109e17c1542b93b30e57ca3a5e22c3f88393b2622a2194528e220e3f91927ca3036a6a25a594ba88b0ae19c9da6226a8c92509694f214b09512924549295526a9086886d0850fe77a5e2a2494979311314644587f28cab) (k 8 14 0x25a4543f917242122104438cd09119a4e46311d3224a93610e48421c518a55e4485554d445c554318a5116485354941fc48863075344bd88b87d13613628c994d53104990a4d42e9412422449c88e88909d0ec1a44f93552c17ca795323a21c4892a494909574ec4e4ba96926258c9689885b2422458709d2ce21ccb91d262a395707f10a4b4574bcef14b28219c34444a0e55c55d832de5444b4a89391220ae4ecaf96733498a66312524a09331675749c92d45d19)))))
(br 138 (k 8 22 0x1061dcaf97d27641c9994124a1512be978a326c9a84d4952be234508d10cb22e5f4978af9264d9621162624d4a7a5e2ae9197e22e41c9d89f09f26232d531ae2464bc5189b2fc7310f30610c99857ade54c4d45796711a51c3f8af9369782244687f33e1443a4aa84b2fa55c3d8be95525c6b14243c664a396f1424189b4ac11a6b97914229ebe95341c15ca795725e1dc1dd071362249914f0ca18c2395120e20e4e84488d13ab79534ec9f08d1653a45092f27225e4ed6f3163162fcbb95352492a462a62822844d8a9a921d22c4af41c4c44495f2aa524579ae495172e42121c48308e2642643d93525e4e8979121124ac978d613b1324f91725c53c4f9070c645c9b17e24cc70bf2464ec4185089b2a61429c87125a27251c9696b2f655ca4a2e28e5a4a997d18e27d3327613a54c5c45449da9274a6a838a898312e58c8498b2465248b9072664ed251412fa17e9a9672da4cc9d9174c4ab) (br 170 (k 0 0 0x0) (br 88 (br 85 (k 6 13 0x464a789709523253c3f97e26c4ec9092d41c46462c54cb298307e4da0e4c4b984a8911352a64ec4da0e0e226d572fd3302542549f93359c748a126c96a0e5cc5cc4d897935242a489087512a594a689d182839de4c547) (k 8 17 0x1de5f44b9612ce958a4a462824fc3aa322ea59491913534968659732c244c5242c95341c4b4a794920ebca6a2565349685f92b32a4a89195713e41d650bf19627c2c94a13625c4a8cb17e9aa6629e5e4b997f2ce53426c6698d4c45cca58e914248ca68931364c4ef20e2be3bc8b9752ca41c668bc8ef4d498ac254c96a8e25e1fc4f8a114626c6581fc9f4cc18c4584d93e5cca48c49392e64fc9da0e33e9995d262a98e619151c9695314a5bc9992f08b0489ae518a517e9189092312e4b45289fb5603eb784d89092d2465fc4d96f2c235a8e0e2594bc8a529e26d330d70d620ead9572de2424fc9c96b25aa387e2561de1acada8e4cc35ca54ec9f1a92725242bcd71d251c458a545cb9)) (k 7 16 0x13e634a394925e4acaf8989172be5442ac8b86f4bc9b1711a25749591a0bf2ac468b91d22544f8c095f13653c4f8b92625dc91aca16713e5ad654b49da3225e2a69693f2e648c898a78cb1494ec89a32928929532764645f8ab0cb45c1ec5589f0da8388b86685315e5c56f2a62c8978af24a464ad9072763045f8d6296a3a6a2da26caf8748d111a2ce41c8ba261a24bc1891726caf0d112a09c1f95f28e2325941f450936839312ac93))))))
(br 92
(br 95 (k 5 12 0x10727622c6c8b29152664bc9106348c6b87913a4ac5290f) (br 104 (k 6 13 0x14a3345795f12e28c8c92d22a08e43c2b8af0ce9789c95f27628c4691925613228c6348c29487a2e2424f49687794926214e25c8b9368a89e94926229c2424c4752924d83e931115164ef51cab) (br 107 (br 139 (k 6 12 0x9695d27258c1f4751950f2524b19074544f5190e229424457c9693f0c623a6a07330e58c9f86b2764f90f2cc4d49091511a48caf) (br 145 (k 6 15 0x122204448af11a2ca28c4088908a62c51caf11e2351513d046364d488d32623ca518b14611223cef11a11a3bd4f0730570fe5186708d2bd2b2323a81fca38a51b245423c3895e2346360c13e8a9614ec4b499) (k 8 19 0xab84b921544544908654f4a38578ea4b415cbf96726260ca783694e15eb7a2a294a981c57d19a08a1ec268895942e8b18af0fa07c38a6a2943345f466a2a4d44645952b1652fe455ab3269993f1ac54c9f9331512c64fc968cd4d452a2662c18c1989107914a6fc8387b1fcad8b194112e4845289692b56caba262329f87795703e12c4b8a8ac21ec9f90751c3f19928e574d28a10fa1c47791914114a89838a664d410c598a38f62383988f1122bc1f1d43bc9a9413361ec2943e89103e2a2294cb92e318a08ef03e464a79351d4594ab9412b64851319b2d61244783c85d112464ac9510792a24642687d1cca788f18d331351224ad3f0b30d63bc3d8488890f21ec1e4a897f32e358c61331fc3d82d81f15e4fc99ade3aa8eca89689092b2be464484669020f64b92d11e9a82d89710223c2bc710f215e4f4239492625fca7ade8a8a54ec062488cd2649f))) (br 102 (k 8 15 0x9195107b24695840a0e4c42ce8b85707b1461ac3185713ea38ab90f28e53851c4da5a524a893b2668389193b11a08431a56156264a4a628a8af94726220e23c558a70ce968a795722e59c89a5e25e9584f43694926241d1716b2ac318969314544c42990711e046174298a71b4751fc4cc9192b2356523227638caf92f14945c8989f95b29e44c9111732e5245cc53a7a1ac4d8bc8a72cc11cad9c713229ca793b4c5470752924649d9311321c64f48a94925e464988f62928ba1e0a730218ca3a7626c5192f16657cd79074ad35) (k 8 17 0x21e4ac3bc9594a2565b5152322622749c88b28c4889b0ea0fe0bc238959de38c3589b12b136839191471c61f42398b1361c68388f23231816c3c85d2565388c92e0aa4fc4b82293a0d8630572a638c5988f294839154ec4ec978a7915276595310e3166958a79390b34aca3aae2664ac74a0e3a93e0d622a53a4610f2e665c8ca6a1f4529070fe23c4c41d51913d11e2b96623489a2e29e51c749311572ce4e4a38a3aea3a89d93f1d258c2cc8ba3212214e3bca7a8e98a6a27e11a3bd350e209b51c719311553d0778e90431165988f4f44ec8b8b9a8e4e531454ab)))))
(br 95
(br 85 (k 7 15 0x484b584a8912629794b2764fc60c3f8d11853069d88b2964fc871511b24cc3bc4594922a4c53b2465388c93b266364918919311a2b2877a6a27a8aaae25a4cc9da0e0911b222a5d4908489b22cace3044ec9f8871223049a95723c5984e53d2422768a8e3182a482548a9de3044bc719152769aa622fe38cc28cb923364b28911391c69a8954641d44088b2ce27a6092d03b4ec3fa0e8e89d) (k 8 14 0x5a8489390e64788b15d32a4d44d53d2ce4544f4ab877ade4545446c92d2624543444a8e62b8969152a22355b43c9d1390a64c48e8d72ce3bd530a52de2449583587327224495abe1024c55738c44c6c9492621534546c90227a4c4e31150591a2255672ae0fe454ab90219655c3986b0e23bc9a9c6958bc87d1d216ca486b1364c49aa1e0b244c9883e9130e62ca4d4992ae294489c6345391311de1ac4d4408cb0e626271a560fe584358e95dcab8de9783f8cb11622a538bb95714e53c409311dea98ab91e21e5dc3186727523))
(br 104
(br 140 (k 6 13 0x2d22cc9c8d904b93327e6c93913a559172ba0965f4918792de27487822c3ca725049e95d21e27475256b28359310fa43c9581e90f4b44e92a1331b226c8783d22e48d6f0964acb5) (k 8 16 0x9525a54c4bc8989716624c9d0e623c8b8a79470aa41cab14719a23c4e8e314a09245c4397d27e4bca38ea0ce4bc9f95728e25e51d6d2f68e8438978b35ed0f0e32a651c8e8a387f0ce2cd0f08735e1cc5595d2c629c2548a853a8e3389792d4756d4c42a62d53913a898a388a821d6f51c9d0e69593622e4cc57c4e8d92725352b27a02229c9c89d13913a4c8ab07d11e2acd911223a4e44496d1956508f08f32c5989708b13ab68898cb08f2da718a112e2cc4b0ce224a50ab0ea23c51c839132562243aa424a91a22a3649590f1c621e4e88f09d14211c1786b2ee23d231150a693d4ac9d09d26254c3c9c65785288b15e48c8a8a38e313b0da454528b2438670e32764994e27a29c4f52122a48c8389d9392ce4bc9e93151c4f44495929212c3488392f2628a85253b25e9083a9b28e84e891907454592acef))
(br 101 (br 113 (k 8 16 0x3894926a58452d3d15f0ea614b985926a9684a88b0450f2a5a4208e61c4c8790e24d52b2622262544e49599529a1d47d1534c444c2c94f16927254ca59131f49593118c47821c44c8e93d33a4ac6cabe23d351c4242a795b26627221d1314223c18ca989910e989364f84689f1364d44d49e9312ce53d474bc4f49c8988cd21e2444e89c9332924bc878cab282d90f25e4e44e94a2545e4c093d2920fa9c9af21e4c447a6a1164d447913235171992f24d42c99b10e5ac479331491494e5172624ad19) (k 8 20 0x3c8d930e3a4988be865072694a48790790fa3354d13f2565446c90e4f92f1131472269092d45c1b44b4a48693348b88b9b208722e4b53511565039042124538531661ec45c9b0fe5d43192d25429c8c9330f645cb508e8712969a96d2ca1ec3799b0ea4fc999171d222e898b991726698aa615f1f49a93d0d65e49889e95f29a1687493125e1f83e9972645aca897308d48c3a4bf94911d6f04754c3a4ad9632262c69793f0cb95311c98a8e5dc8713f2be4bc87ace25a28e5f42c95327d071332b659c7495325a48c988b0947136bf89a89f23287a2e4e8338b30ae1ec439391162748788b89b4bc538e629e12221c2386757c8784a93f29246465c4a84b24253c3789f2665244c93f54c5248787f29c274a99832ca5bc574969390d65bd5f22a4393148cb3815caf89f4cc3d92116b29a4fc908632b6bf94b2462324d498a1e2ca23427ca123266cc696711643d612720d74cc899152722355345c8f)) (br 96 (br 113 (k 7 16 0x2be26a57d472ca61c0d8891161bc23837a5e26c19c3787d11a164164bc93111e9a89124c28e4acbb8ef1bc2589c93b23a51ca788d12a4996606e1e411ca5a6a1122544798710e52d3b13623226c2d88c92a4994e1854e4ab95d1072327788c91a0da13621d2f2324cc1b50711725e2344091919c5b49896323a52c41cef06d234755941f4598318ea11e2e65e48ba32525391472624bd1d4d4ab) (k 8 21 0x4994b2ae43c9083589b12615c23a6621e0de59cd729e262464a790f4d415b08c3193e2bcef11a9d83d97319a534b295b12622c9d89da6a43c57c4993f08156c459672264d90715e58d1719734e23262ccb96d2621ec872ae45c99a4613d24c3d9731730f644c9f15e13e318a794127e4cc8b8cb87922e5cc9f84706311647a7a29a45ca5a6226a54457a264d88b8af0ea468409312264bc4d9dea98b30870550f619cef20e20e4d448c839de478b311a1f44d93a04729c5bc40a0e08f05a104b3a7a4c4a38d93bc5cc8d06f10e234478631513bc1b5070332c6204a388f19c23c409192a22248393e382234465670fa51c5cc812621125cc3188d20e368eab28b391d20e20e4e49887d23a3658b1070da1f49891926c464979311b251cef2d43bc8395113654c68c1197313645c3eac64741de2c84727aa38ab91728e66c8e9734c5351572762344d8ef133276474a71170ae1d4468ef14ec59472ccab)) (br 140 (k 7 16 0x26629cb192321e4ac6b8cc95d22e48c41c9d1172762763e8a30e22cc539c62764cc9f94f20e1b266491a3a558b21b21e46d13d27e364b795b29e55c998b32560de6b8ad8b320e1664b49d11d20e4b4e34ec58c8789d1632b641cd793b38c99a2e2ae4fca78910e320e8e9569a88e8438fa08621e29c228f23a8911325844ccc586f0b643c4d48e94d2968994f2c24b4631070da1f4488632acb5) (br 152 (k 7 15 0x43ca097922653c6b89d94f5244f4718c610e35ca31322ac53ca484c8a325e959131f42763990f29a23c3e8ab08f1d43f94e2c22acbe87f0f2524b315308f274ae92f29a4fc54c9789e83792f2b644c59a6a4b51718125aa68f213a2fe5ccb39532ba55c438a72ac4aca9a9a6c88b88f1560da21c6b94b12f19d7b2649b) (k 8 16 0x8f22e51c4ccb193f06b11e47445c9789f2cc968f223a4cc909b24d8a716f22a2ac48879136594b68538a50e2164479b2468979232fe19c2ccbaa3a2ea3a891a2aa889f90f22e28e1d4af92122e4cc58c8eb46718bc94753c51d5b4d403e4f8750da4fc5392314210e26c8b8328750b60aa1d5352464f91e2ccd714b2ce54c5588f14e4ec5844e8710fe1a44c8718b2968af9872a24b52109f1221d451d4b1b22ac46890aa29988b92121e5244f43589b0e24fd1d13d13d57cc795727e2768791723c23c399532de45cd74d5070b191d24235cab8838550fa2844d9212aea993e27a58c9a8d71b22cd1716723a28d2f44c0f64bc9b142276598b5147132364979231362349a8711422cc9d14e14a57c978711424d45989f38d2b)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 100), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).2) :=
(br 142
(br 99
(br 113 (k 8 17 0x20ca391f04a0e4ef1121fc164448d10f22148d1310d64d8428970fea98a988d2964841ac4681726217d3b24a44c4d43f88d22622a4495f45c63098841843144af8988822a8d791727241ca09094945e4485430cd11c334368792a21446b10208e5ac832249f1472266348a88310a224484488839431fd3905550420c8b9474c44c49c84c4412a257c2543988910a57c5127cad0912d24b4a094a5e857c2346b24a12a23565112439821dc1648f9310d60e60d425c6b2629d89c90930225c31941294bf) (k 8 15 0x51c8c8668953bc8984a91315112e52d3124a9c84a8773160fe4941f8773bd2307d12a22454454a2626c9f18624a3444d94a2ac0c4218791065ac9187b05b17e2048b86110648cad14a14a1f4c30cd08e2864648385f2963e8978ad20c1340ce4888712cbf2ac51c9196719a44c97887087254344564c183d48ca08ee0fa2f41ec338992464a94a2120bc45c77a32344839564984686b0611023184a9861a20c49c88525a07c60956077156779392862346894a44a3e2d22046895313622e16caf88317e48c6318624269c2a9411af4c4144488c9a0e5e8c327c12cb488b8cd25a838838d110e2fd1f2ac11a438c31530412345e93e26c4ec51ca1a3e5591213e4c48989b24d15))
(br 113
(br 95
(k 7 13 0x792640a4388ef12a468488ef0f25883f8ef162528338c10b22644d4a89312424b895097232514b398712a5884b8851222c44487d2953b0a32d660c9d86c8791161221fc5894a438de07e12c3f9431434bc9d83885b2a60be494aa8831125e88111919a4a84294a22a2c4bb95523e4590e28cab)
(br 101
(k 8 15 0x428428d928ca888b1152a210a2049b1b2979090a5a0e44c1fc4394312ea99210a31431b442a8e4c451ccb84309e1ac3fa5e4f83644592109a455351368b82b8610ad28c4c4635210a524a41c555212444291527c47c9693525622a22aba8a1a5a4393f0b592b262a387f2ee4fa5e2be4d5172f42543b9170fe25c4d87b31426c4a8a512d2428b89a8a515328671cbf8da4f8a1887232594254a51212624cc979690965443d98a4884d452a5a22c13514a969511b24389127e9789a90714a194449211224f9465884387b14325e205352620fa4c45cc2786b2542b87b22c2343884710a26c448459352624cc8fa2e12c9795a264c1)
(br 79
(br 59 (k 0 0 0x0) (br 94 (k 7 14 0x12b28a2a623420c9890f484ac8ca9432a60bb2e0d6254ef2fe25e1f4428571121fc458908ad07228c4488224451c488332e652cd78ef0fe3588321c07d286b193f24452c3e9b25544b43f8891b2245411592c25549a96d30e4b52141c4d48988aa6249517) (br 88 (k 7 17 0x12cab0861ac3483592e096458989261211164e4871262e628c12c8b10e3c86a2041c46504915a204398690e21949b0ab22e57c969531f42043e87788709b20e224cd14632aca2ee364668651361f44646c8cd2928b9475140d44d8870972861943489310e224388b21f44894a0f62a65a43e9221cc95) (k 8 19 0x41c8b94924a4bc43c9788511628c928ef2ee276254a886329a5946694b242838af82386b224b984597f07e51a8e2c2594188952a20824ed2114152c9750c28c50c4a9091c4408668ef504494978cd585790cd26a3bc3bc979172864d4a6844913256534b792f22e454314840942a89911225e28d4922a2545ac8b91529a908a2aa887887a2e51c43c8b92e0a9a2e52c4b99565c1709b12e51c2f4c43344c87112a604a08288630ce2042187f14712e178af8410c6334bf93f25e61c4594708c2449093f1474bc1fc1b96b11651c61ca3a424fc978464482144484308c3388725408c3789127e18c1a86703e5fc9b50c25450ca89150ef25444a420890fe20c77a4226d410230c62924d8ef06a1b44a922aa84896f22e4bc9291910e0864a8fa12e51c22c9f8861fc4bcc595105c07c2f12225e4c8ef4c4ab))))
(br 81 (br 59 (k 2 3 0x4eca6891) (br 151 (k 7 16 0x12d2860e25588316512652c4192b0f64e450cab11a2f8419431364ac2149886d2862ac568be239670a51062b40ecaf9771b26b4468a508d3064897a2c42249290226228a44c9c93134492aea2c20943f88108107e2c46caf24942722864947111a568b13444489a891242418f2286484a491f1212aa5254730e968308a180d2621548126c87) (k 8 19 0x3344286d1123641c46c84f0a62045288d1a25941c48914326cb104e44d0c25ac8328626a17c2992d11620cad2f43649f85f15a1fc4b8872ce4c42824e4bd16225c4389a88f8c54e44688910e2a24d415a9654d071354c54724c1b4314970be4243142f8ad2ce52c1b4344b110231497262498a88b114730e1e4968a19075449293114928e5bcbba6a1a24248d2b42042c919224874ec164ba91528a4ecb093124a10a11228241c8495130e47c42483b6e51c4721c3444084710a21c6f0b1112458b598717c9fa862aa20c458931022944a88391f0be22c9f88f93f20c528951c5351431161bca588312a15c0952cec0a768389c94b47c17d3f4640ec5e88510222c2c81192e5dc849351552724d422a64d2d2120bd5f41c8f8831fcab))) (br 74 (k 6 13 0x5924250c669512120ce4b4848c19092ea1b4a292d6546686a4544288497525a214334488851de439671362a22448492125c27e4ec4492233442a0e25a57ca893513662c4384da0ea4aa627225a4e51f19a52569) (k 8 20 0x9b0ef2d62722440d84d11210d5f28e14a59429448a724c43b1652623449b50c4c4a391945c224408a51222aa5d49681f086238c14ec10677a3e1431c43f91f16f28e61c5f135232418a18d126d4b0911822aa22c339093442949b06720c42ab20fe2443391718b1de294928a892526a634a592d112a48a88c12965253913514a214b19151b24e4339176ac611632a23049696b2aa122c38a48591821c49a94351c57d1754c194428c117a5242c8a512210a1028f925085262244239de27ad2978194838448821fd4314311721230931097104278319312d270c309670fa604811152622b4d126ca28a284d8914bc25d3b3bc50c779072aa1f53548407c4384ca6a57c244af933464184a995f22e23e3f88388126441c4394a2a2644b287f24cad11708e2140c241c4394710a694472049b3341846c8258610d224c4d88108b04624c7d0710231f4354d4488a2935194b1))))))
(br 85
(br 73 (k 6 13 0x4d44d44295a35a644339592ce45c4aa3212a4485484495915c4c4d93bc5949c92112a838519070822243e8951523bc6c88c85f09e15c3187f22e254194a90870fe77906c588b88112a464988d922a4cc9b) (br 108 (k 8 15 0xb39330a332e5acc59194c49285192f22e19c608970c210e3689904b9471fc51d432324486685d232224ac88c8388bd28c568a51524385652311c48c4395919c2a51720d1f14714a264428288b12424382c8b38861229784ba42448ac89193110e9095720cef12f2a64c49f9572de1525fc428352de18d471de4d84282311232e2145e9192be50c7790618228c2c8e61551621343f896182a98919832a65bc2f87f0ca4585e91226c870731161fc0762585903e4389b19cbf) (br 88 (k 8 16 0x23e0d43295a9a98b09f14603692e388653444880e8a998b5449d9128a85493927e4b44888c95122a2a4312545149a8630fe2042e86520e26a4643f92220e6086aca90da514968b49828f821c7f15e41c48a2a0ce1fc449434ccbf1530fe4cc9f98b25e2fc8b89093925a18c3e96712a2f2594ba92125a4fcb394312aa8818443a8662c3fa2a8391926c50c41c4b8872543287f04d887254a2a8e0ca8f85bcb3943594d287f26a2c22549889b51c4e49aa3e4889a89520e29250d47484ef) (k 8 18 0x1b4918a896b2624649194645c978b59ad2aa424a58a509a21c42426881604b2883909544545312b4554438a525a2a4259452fe20e51818445a12569a214a12e9789910a2447d16b20e20e5144b1465f8a087789514a59428c344d294a18c4a8312ca22d5112328250c97ade488b4891214464c122412c21c408d10ca2444c85696722e41a3e25a4d49095110227c2645f12d1532424b85f102264489a220d0716726250ca995f10925a47d072fc5a450c488b493e839360d119d50caaaa262c579170a197337e5254722e286c5a724b49d85e8950ae41c4b94708724651c7f12f50d1f22515))))
(br 176 (k 8 19 0x14722e4644b9130ae24a15f55ca39de2ca2245e97d2f25549791744c9f1862264e49795109e4947795e2464eca488d08d6f44849d8ef20eba8cd1171463bca188b12e30c4ec989431462e660c458a31ae1ac870d745c9f0a311a194cb51c9683191925a45ca893b4cc4cc2a4519750210ce224cd19496aca09a8aa19c9112e1a44987f25426c4f8931121c4998a328e0d4668950ef19a55c548389130924aca19412a2335331811a259d471954512f0ca4ecb297529250c688838431262443f92a0c621c5fcb488d0924a8791224094515106322e2449519a5949d9450ca2caa9a66399622ae4ec619172ce3bc978bf2421de55c97a5650c5ac48879126272b292d12b126a296f1452c4730970651e419626c4986590728e909332462a92213645c239231171364bc4b9962fca9204c5) (br 169 (br 57 (k 8 17 0x4bc4bc9194626c988fe0fe35c918861de146154468ef44c4d9260fa14c898891465e8cb12f22621c658bd304618378978972b49d89b2fc4fc9a84a89b14d02e26c9325e8987f0bf2861fc388cb29a4ed3111706d14a3050712f2ca4ec8ba626c9621864ec9189312d0a220e6c9090bd12a4d45244b96f644c69a52449094a0c65b428931276524a183c92d0a2525652c4c513115f1322f45683b9268983793b50c26c988b12864fa2a22e2b44f8ef0669ae32c5f8c549533) (k 8 18 0x12127225ea188aae645c364899091a2504a19de4cc1c4a09332863452528e13b24a44d6726a26c6b9430bf22641cc094124252443c4688e0866049d9072423e9432a420ea187d1863049f056a6219615a69d311dea38d91511de364d395f30644c632762ea36441c438cd15a51cba8d91956522e2420d450c2e91729a5d4a49b251d4503128e304ba94525a4a9622be2645e8bf2ce24c6198b22e5e49d8a189f17e898ab94727645d3145448c8988b97732c5f943077949534a19070e25898a0b1254428c522a17e60c4f93b17a2b5254cc81)) (br 57 (k 7 15 0xc66643289b13e2be48c9d8e22f25454112b22e44d2112f24244c20ca32f41c43187f1461bc4b89b2fc464529352be45c4f98619a2864ec9591314a22e329b24b436962282564544588a517e669390b10b15445f8cd36442a662aa15444c418932944d84a89b42496851913136908851022c4c50ad2aa55c5888b0c660468897a2652515) (br 170 (k 0 0 0x0) (br 64 (k 8 23 0xa09130a34844ec2385d2a421cb38d729a50432943292484968aa0d44a87792b2de59cb583e865a5ebb88d22650c9d89187b2564ec8b88b8cac0821cb9af226c89a824841bc4385512328cbf15711a27c3e89930c50c2e92b22e0ba0d49a9432e64ad7529a588215252863bc8991712625cbd36429a2f45f94619628c7f12a2245685bca312a2fcb114b0d127eab9262fa48cb19091a25252f0b11de4d49192f30c4d49796f29659cb197b17a35d1747c3342c4d917a13624c4f9811621675444312511427c58893154a906125647c854cc22468868a122a25ecca93511a345410c30ad1125051f0d929a50450443a7e588d114126a3444292117a2b5914ad4714330659cb498124218c51c6b8cd12e22cb1b2252428cbf87111a4d43194347c0c25652f11689a2a22617ec09210c317e4642489515205624c9092d53438962214c5) (k 8 20 0x5514a1645e9464d43f8529672a42f44387d4248a8cd11918621c578671ae2fc6546b92b15725e21c8aa92919672be0f88aa1e24a47c1fc54a5e57c9d89313630c47c618af4641dd0922a3882998127e1863f91310932230c8998a19a998890892128a8c226a3bc548498ef15e27c4a9350da2a51922a2c64546c9754e445c8a8d927214626c8a8952b5492c428c464412f25448984acbc9133646686d2c430cb99791392e65e5132569988c9570ef0da45cc317a4d4a88b990911652ca8a468f8ab913455410b12be4ecb39330fe45c15e494b391724d091122ce24c4a86313250c9d9172be8a9a22863649192f256454899174844fcb497f32a4d458c8a8d94e45446b8c342455c9a9512d2a08b98bf8d12ce5a50912f2fe48ca594d4845cc4f8c32462bc308cd0d91a28489b2424d59130a1322f5414ad47)))))))))
(br 161
(k 0 0 0x0)
(br 139
(br 138
(br 175 (k 7 15 0x1352de54c2ac638408d12f2554605212724257516f1262044a95532e126638af4bcbf85888d18121248452446909116bfb0a0deb99ae2a6504aa8a499a25c4a93512f31ce34dcab8269411a22f49a9211355f4aa96f09305312e2e4c319a2f6554749569b8668ab1d20f24e4a494148462aa655d07) (br 98 (k 6 13 0x4bc4993112e12626a4ed2125e5146514211a292449232741dc418d70d22844c92f0e91166189b2e44a8498e92722bc22c9b23e136514408b90fe6b82b996588c08b92b214c8389914232cbd) (br 154 (k 7 14 0x1632ba564719453024845f46394709915a624cea82575731415e45ad5b15b1635142de31d7313655c2b4a284747c65a8e1ae9da622b655c658e328a28a38c6699147c9c88f82ab3232ce95242de2deac941524ae8c99711c65049096d56c574ada8e4ecaba0e2d265c9d9852da5e4a489d8c309a5e46b99756c4eca48770af156ba9d22425050725e51537) (k 8 15 0x2aa4cc284638ad2e29c83c97f2ea15e554b89951722c4b997d3a4848b997d2e22b4a29552429ca6e18e4dcaa85797d3125649ca428389b90725a4cc578308872ee514ab89b9752b641d531073a4484408ab2ae3a49c9455c425a55939564b10e319628aad8bfaa61c64e4ba8e952456ca9a0e4f85c8b12ba56ca38ba8a29212aa9ca6e424ac91a037aa69b9591d29784987195327c18c4989f21e20d2525e24224c4c8cd25e9b8a093924251c979372e44e44a92105d2de254a38cd2aa485372ac56c6b8792ea196274688498410543ca6e588a38ab2c655c554a99392c61e53713a425075ec9b))))
(br 116 (k 7 12 0x398c725e234af9350893426351f13b14a26e5b4aa85717a30cb929a204c508d13a1144a8b125a0ab2724b4b115e9a899831c4e90a505850c71392823f88d12d15658a6a8f89c89c8ca5344b49893a2c44098a8c85c8ab15e1210be9b8cb102274274408b9136ad98a46525) (br 132 (k 8 16 0x2aa514a0889a5a21c15a2a53725a62450a422825b4549214c462c9897912a8c8a98a515f2aa41c9c92d14a4386f08b0a512a514458771062b952464cb14d2a64fc9c92d14a254ac8a0a424f8a385914228e4396f3224c42a63089f28e9095618e38c2549089715e3a89d13715630c5dca088731a5e44c4a093a4fd4509d15a234954645284bcb38719711a24e91a1564857f1452425f4b384d1561fc4a8b391319652c3c895274bcaaa15e2746594a54a3e23256c5e8a928e41c5283588314225c9788388b30c4d9721224c49792d2744bc9097d17d2724c55d1945541a42b94a484e33142946b8cb13e2ac8993109f0ca27426ea595630d190bd314d9) (br 113 (k 8 14 0x15c458690fa2765ac2b89aa669081c48908b1123a81849b1161c44b84b9729a9622ce2c4a099521c0d49509a8913349089884d2b248483136262164a084e859254439212ac334909331363644889504512a29a484999ab0b21aafe5884e89687d15719a564ada4a4858b0b12724ecac98d2424cd312e49f09f12e26c6283189f48418c9513f3065acad83185511a244448711bcab88714525a2a49888726c5fc4388926a1944e8951224f96265866921131272334ac9a11343349d07d26a4c48f972254c7) (br 108 (k 7 14 0xa691f2b65ac4a9771712828984e84389d2543896213a2c4399372b42543788115a3143392e24c28a4944293a2b46089a9622962a45889085516221460895204cb12115a30458a0e4f89b83889532c8389312e6184a92109526a418448954dcab) (k 8 17 0xa595915e13a5fcb12424e424ca599511a2bc909851562e4851313626d4ca8ab1624a889849276334b3858a7215e5d44c4a093abe84ed612ce5ad595142c45d458983172585714b4282cd9712c22540fa8985920e30c9311311325a7046135632cb10cd15a2e45789b2c20ea52c9d8cd24c908838b92764e4b09626ba6a13328241c4395633419a5688d16211a1dd851524a8b909d19a5f4908ab24627eac8918b399124258c4289534458caca7e5b54d1310cb3444fc98b02ab85888b2ae58cbe89b95d11690a72a28b89a90c326e304458b91410e22545c95666896991157514668ab2c4515391592b6534a29374853547c9289691f26644c1842b86d51444c9d06922635c25c571865c8950650fa12e3689a94d1352c253539244b114510235c3489c857a8a5889d2a4c5))))))
(br 132
(br 98 (k 8 19 0x14525a4ec9d2a62e466c3f88b2c262c5f86b0b914a47c458470ee2bc8d0951a45d49085f22a22c57aa69b85188d11f2a61963fa6e0fe3983a93126e4548f8452a6484b935c4c49b91f2961372626b91f2a651a8e12f12b60c7704713a25e3b9570be35897897a565848306110a2449086d0830d63b9ae25e5bc95841898922284468418ca274d70370ca2e2544908650ea53cb989c95122ad58bd35c28c8a92f1dc4bd1f4dcaf03b93a0ca2748b32c7b0cb0aa95d2643d88d1425bc5793b1752de4845f91614665cb69552541fcbc8a12de0fe529b22e2285151191252fc5652f47d370bf08b32214a14c5faf2454b28bc961262544b292b1ac22c238531968f946ab84889d0fe264508b923ea3986095242494509ae1cc2a4bb8d71dc35c3b8a622a2a422a51cc59652bc468bd0ee6b8d620c93) (br 108 (k 7 16 0x2f4b894d2829b88728a05713253cb1a6e2944394532a258618568a12e647ca7aee27c47cd71dc1f44393128e35d531210b093f514529554dc574aa89915a5351f2346943b8632d654c468a295326e24424559494988e21472a2a291529a37e5e4a38a5142618ab1260c6624a388122a27c4ea56af84a88723e2822c21cc9b89d2341dcc32fc498908cb12a0c6398658909269b89d2b430c6093e0232e6ab82c88111647d372ad19) (br 138 (k 7 14 0x2aa4e4a292f31614716f2825147111a978bc94f30a2649cab28f85086b8a78c6274ab9551a2a2939494a985f88d12a071126b88f2284234568d119711a2ac68b12284a0a5e9b8c895915a4ac9b84f891102564712ea2de4e49798b1420c62e29ca3e4dc8d5b45bc5098b04913b2fc9798e30267c488d118b2f235c97ae29babe2be55c59449951514ba95905f95953d412762824e40da6b8bf2f2255754dd19) (k 8 17 0x554ae8b2a723062e2568af3224bc1c8b90e22845c4c892f275450498cb264638571062acb584e8c7186264438b6a9a4684185595d07715a20571282498e2316196528638a52f41c4af156ac8a085acb186131cab09929a2acc310e10234421c7f1564e97e52d510812b252c6588b26e26e32c7b10e31c174294bb88b1465f8872ac18c438aa8a524a6389506b0f2184368af0fe60c4c898951282318cb2fc4589795906928221dc114217c4a97f2ac9d13728235ca784a88d29e5b4cda5e2bc4c4b69510772049b9462ac932a427432a9b96f18e2b495131272b28c38af2b24fcc58c709517e9ba9a1a26c4c89312a229a5444c941564a586b95926e1415648b3265449313732e5447f51519))))
(br 138
(br 85 (k 7 13 0x488bd1260ae21ca38fe2c62c6ab95929e5ad1916b18e21c318954d4112274588813a419d1f07126a16222cb8a3e09a09a2b8318b10dd971a21e95512f2a61ccc715f2a61c49292f2324385e49289d23e22cb1ae6555572fc184978638ea24c3f8439632725dcab9454d455c9ca3229e57c53d2f11921c5d49989d25e4d44d445963515572fc83) (br 169 (k 6 12 0x2b4b885c4468ea4bc2349930c638af0554264c51fc99a6e18a22d570cd8a894674c5788b4dc928c631c4397e06328e18a4eae24d44c8b79471422c44f9d22f4438628bd494cb) (br 99 (k 6 12 0x1647495f1ae3125d48c8e614213a2fc5ea3e0ea275470ae0ea35c3f83f9423990e1ec2248c89d0fe61851c7f25a2743a44e9450c64ec5e8ad35c9f0892be27c93) (br 155 (br 73 (k 6 12 0x15e2f8bd0790a61fc4089d27613a2043595a1221e45889a9391b4484448ae274af12a2f4d704a97b1424bc9d98618c77) (k 8 17 0x17c2c8952aa57c9d83a93b2be2547b17a162484631a22da57c9d89d9552be4d45688d18a2c4d707f0ae134aa93b1dc65aea0651ac5c83188d0ae30c908be2924e4908b11651623d9ae18a18c771e44642846d1a22c42446884723e2b4658b118c5049791930c9d11f0f62c46682b83aa3e19c2ea504991423b9861621a44c85889d1427492117a659162a25eca79630811dc3385893a0ee4a84e88128a57c659320b691a2e4289415d426454565151234791352be464628e914549467cba84128234477274a31212ea32c8b15513a0ee568951622be0fc23413481282ba93b1350e60fc3b93b132314468f20d63149d28c09c1f867232314af9166197e272344589411864d4af8a396f1322745c4710822ba53caa95128ea08a1062ade22c619332fc0b45c85505522c448792c5750852be5cc172bb8aaabeb785c88d51c194ad07b172bf8aaa722852109d26a11a4d49918a2f4af8c34bcaf)) (br 92 (k 8 16 0x9996b1460b247d4f2760a08792049d8b128c314348b111a5788335c458b28b10be5045796f51c654c19732f6464318a09451955445e9a755c3f84706b34e20d470772ea51c3fa560d6214408968ee27418d4535c51c5888fa564642f40acaf863514d72bc7b1410a325e14622caa97e4c97b27625e3a45f95f27623e26aa0adeab83f8470ce53d4730c5542655729e1dc508a88e915e494959470711021dc4e88d4ec5e89c9492322926699314225653c8c83888d57c6324a2f59935c9f) (k 7 16 0x47c4d43c92f2bc544aa96326a5f93b09f0ae30c5faae2e255455d2f30e58c464cb96d4d47492b276438588d12b2a38b189d15e3065fc494cca6658c554579865f8748992c64cc979964ec4d49c8d12aa43c344b1a5e5ac9d95f21c5549987497f24a5c45e87313aa78b5a1e4ec484a88a889d2927495557cd715511a5ac2c4b895f19a2f46285187119a1241bb022742f5551191aeb58d15445546883d8c3126d3ac6ab8a086296d4ac6895551d45))))))
(br 116 (k 8 20 0x6689d26a26258ccc843962a282c97130a4fc254b10b130a334caa8aa889b8ad16228a9aa6628a4d458939314294b889113a304638ab0c3156158468b90621822c9060ab1645cb421565e8a5a9228a334608bd13a2e6296514259125fcab3bc5249b9391829a8418508530d620c5e8d713a4985f9de4d48c86387309d23241956998989351352444294525a2742745c8370914e4a294a6289f494a389b85729e31c6b8531060b94d4a996d25a534a285c85f106a38998911374d4a6945294c513e2ad21) (br 98 (k 8 16 0x4085799610224d3f17229e5bca2a3e2e247c6c8ac8b123ea29392424cc13a13a244a695f565512424cc2c45f9211210c2468d92ea2b2544b795f2744d6b46544893928a484af9350b10be11c8b07f0c65144597ecb8408b12662565d4409611624d4549455653f0912422a4d189d23e49a6e262184488bf08b27e5dc658bf2a41b4ba88b14b30cb9162ab84c87b296234589210e62fc3649c9211212665d45f8d91521b24845f89ad68588914fd371020f64e84889910a10a2a81f1392423d85888311a0c64e4a29211ecaf2e4d7) (br 143 (k 8 13 0xd115e29626e296b18ea6645649890a2fe4dcc12a218219463a72b28ab8559954dc6392a2d65b4c89711a20b14dc63863b2a4a8988a8aae4e4db8d726eb2a9a2e24c458845aae3045bd6b12b08d334b78a918219a5bc638ab24c2ae5c56f5ad8108715629a9b9b24e535135312162ac94b1792e6c18a88d108522420c9326407ca58d108e2fc5c9632ac5b4589511792a22c55734e4dc0ac3d8b11262ac63842a6e689c35344cca59632ca534559372ae63d7f1370be52c2acd94e545) (br 108 (k 8 17 0x24a4d4ab93b2563bcaf8bc88724a544ae96535c3e94d1654c426a4898115f10e5f8c116232e4cca69512be55c6b14d1f481049a662fc2fc588b095f54432c5fa669f85194d27e2fd4f1612ea5acb19510a32a22fc35ca890eaf94f5dc334d38730f652c438b12d60ae2a4519964ac5f8a89312f2cbaaea283a86688b0ca204568c116224c5faae1452bec58bf0fa4c41f44f9311267790eb78a09311122544688b0413164c4cf89aa425185c597266618908c1162334779269b828d370912ae20c438ef4c4ab) (k 7 14 0x334b895f056534cb8b79372722446896b0d72ae4dc56a9ab28b587115a1741c42eab21a22b4988d70a32a5650cd1525ac6883593712651a9aa28af8872545c4669250ee2543bc9f88313e3583b8691861645fcab94b28a4d46b12abc84a9454c415220c2699a6b84a9310ee2ae31c3b93e4841cc9093712a53c77853106568a289d2bc5592612653c544b2abe5c427d3b0ea12a2aca2a6e1962fd572c533))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 115)).2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 100)) :=
(br 77
(k 0 0 0x0)
(br 94
(br 139
(br 132 (k 8 18 0x1452b652c9f8448a16444a8bfa4226e30c4f8d7364474ce95326e48c979670971862acd90d715632235c4094126e48c97a2a468cb226af89b89318e3a45283d8cb0d25098126210623483883850a721953718e54d470b914231cd714726241d5d0c48b308d5acb918e54c54cb1a5e8a8618c7262195451132c635c57496a8e17491898a8a31c52aca09114a2cd210532720cc978cb0d620c3488d09130251c28921294c75642646391f474c514510e2846b8ab10a0ab2844284589710256926142484ba95923a145594ac91d19631c558a15ec890891265286b8912e657c908908654dc09c578510ba294458d72e435c2e91305d172509215148e98a27ca9) (br 116 (k 7 11 0x2bc9695f504cb8b093d2769a8458d2a6e44c44c8d09313e26e4ed472729a8558552a4d90a69526545349ca6a2b65ecb48a92cea3a3e27623422d5527231c31caa9395348798a0b24f46b890b1230a24c9ea6a1ae5ec27c5285c93d166559374d4d911f1122cc9e98a928b1) (br 138 (k 8 20 0x9b9451fc15c991565649e835c87a7a56447d2f1c6264b91571c61c64753d25e51438c9d8d72c2515593648384749884732e234c88cb26e26eae91f51c9d8408b91b24ec6b97756c4dcad8af2baa29594842e4d793719635c83a8209a5dc3c9792f647c6c9632ae9c89b8b092d4f44dc419072349a92f18716138c6b9392ea504234a09350f29b90736426a6b8b38ab142504ba8b391a55420429aa64d50706c8b35d4364489612344f54115e4d53748420e4dd2d2c61421e44989112d4f4b33455f08d0d262c3586187114215e1c4508d6ac89926a4bc30c5789709725e298e3132988968cb13243c47c9a9231ae9c9372c48e84084b88930e072b98812be48cb91311662448f96213913721e4b9729a91d4842424c44ca5e47451d371372045c8d7364c5) (k 8 17 0x2642a8a91221fc9c86598a4b46ac579750ab28abc96926a2c21e4b99531561569e89a89313e1e4e341c38d130810e61a45694d2729884f57519622c2c4998d720432c8398e2aca94844f49c87326a314409250c514a494c31ae27c3144f8d7226a993105527a29457c9098a1fc4c4bf90724a4f88d38c4d49888924a13120ca283b1c6262978b147c1c611c8fa6a28a2944293148492966559b22ca2c49e838c690f228246ad2264494b093322659463a7223e11f1325992538c898d73642cc719410e341c38d131692422649c8719133653557c41c568891625498227236438c6c83c8672c64b438c19d3d2c620cab1fd5f23e2bcd1))))
(br 173
(k 0 0 0x0)
(br 142
(br 132
(br 98 (k 7 15 0x26428d4515e2a429c4988908930d0d18e28a4ec9192f2da146434528c71521e444a5650c9e85494b2e64f5250c714e2a631d2f21a1121e4c30a70ca1cc978c748d6118425624a5453f0892c249923286868918cb17e17e48ca931c9116118e12652c61a7a54c839431472c2544c494343521) (br 138 (k 7 13 0x613861bc4996b1b2344a095313b20e1f4514ac868a8e246282b7844a8a51d5147c21c5184b0ad2c2254254a89415d497a8e2fc2822fc63565432ac1044b8a70da5d45685392315a3084a8631472462fc4495a20e2543e92b27c9112314e27c9931c4bca18b39731a241ca195f246a293b2820d71fcac8ef1c351425e95a8650483ac231e59c639512b25149193b5e481) (br 108 (k 7 13 0x27a1665296b1a21023442b51f27a468b886128251c689733bc1ae41c778d14f440abe13ea181470964189d94e2fd431669e83794528e17e5b4a18474fc204b694b11a50d2f2468f829c778fe18d252ac08e5589f12f31627c8909f1f424a27d43246538409212466b8a189290283aa614e27c4294527e28e264a28fe4942ac409252d651d431473bd0d) (br 83 (k 7 17 0x408891824845483c88728a15c458a913e0d6639ae10252c4187b276b38b319709359cbf96d16d2424e4a09671a23f89f89fa46504a91de868ab07d10d3bc584429792a5070ab2de27c6392b21a4ed4307f11a24c2ac3d893276688639523053d1071a23bc9e8c714b0a901f106408d1434871431024b49e9412ac6082a98b2f25b46089314118e514a948d1f) (k 8 19 0xce20c5689715616524a8685f96b10e5592217e224488810b25bc638ad2ea4c8979a22462aca593d28e4e46953f2d66343c97514525e48c449a212e1fc868410f231cba93231a154912342ac568409412243c8910552eaa8ada0de1fc5186392634421cb888128228c688438930fe28c68a8e5584a8850d627a59c911461e44c9862e2544c59450c72b251d2d4bcef1250f632c408c711651c9e83087b27a51c608852ac2349ea5e24a4e49596d0bf2ceb993d0ab28e20452a9614b2ac294c75c42da918ab5047f12f2460f221c9e8ab224568a324ca90a917e234258bb8c74bc4f497a8e1de2945f8a328e4bca29251fd43)))))
(br 104
(br 161 (br 151 (k 6 14 0x8f8d9121514578a39651325646592d1592bc449c61af21e32c5988938ca29591af28a909311bc08e0bcbc99710619cac96728ea892d2424c4ab) (k 8 19 0xd921a2b44849c92d0e2718830470b128c4189722a658af8ef0a661c4485186511c1c444a1a25c4195e0560fcb08cb0865cc4185a88b0ea4344681f196a994e0a50961bc9caa6584a38c386b14a22a29483941132364c394711a518a738d3b08727a54ca393b12515f12c528778e316620c5a93351d4110d2be908a5a62092584489510a548417e8a9450871c641c5f8a714a908b56242049f8713642fcc4a4a28e13c3790710629c40982448244449c606ccb8bf2ee20c3393f23e25c378a713b1060891449d88d2c40fa24883027364a31152a69e88a8654844aa8e16620c3f8bf24229c18c909b252a720a71062244091625c928a505717e18ca314d1654e44a8388955449292206338c4189716629cb50b10d22244a94514a2452115516a594a893d2661648f8b310629cc1564ab)) (br 119 (k 8 17 0x1591b249483807c4b9413643f89322a4b5451312822c56107d2724b45044c961204988ca1cc50424c2d49ca464ed4506526211cc58730ea4ec5e4409672623d8aa926a994e27a4cc8a8b09452ee9197e28e47c919892bc4b4272978a390f1e45652d21c9f8aa90f226495070a315324c9992b12d4ec3f94e1065149d83315f2a64ec932e6579c616a244a092d25e48c5cc91a7a4c42c48a8831268392511f15e29c3a89112e2549287d1245448a9232821c4b08238912c24ec9f8b112a2fd0724a25e5acb393f25a55c4f4918b125e4b5512828f83d89117e1247d2241c4448690b50d24c42ca5a5441549c8b513d22434922ac89d93f2a225c50423ace56411aa286d22a2d452aaa122234246438a52b40c49f91229c4ba3e2ae2fc0f89714692931364ab) (k 8 18 0x8f96733a294328bf0d92042bc5f92527a4ad2310d1221943c8a30be4993b0cd92f1c65dd1f0432fcab0a31962fcb08ab24a5548691f2564ec54c8795f276bb8608910e6434294499564ed5715c4bc9186b1062fcaf92b19615620c658bf5dc102184248a52ac25ace338528bf9150c2a28a28e3266156598cb43428a2c48a946184bf8b34ad470a30930ceb381a93d25c25c998bb95925a9795614665ca585fa1e15cbbaa614a5385286c861514b09531312a6978519262ad470a392632c998bf16628a21cac8d925619caa93d4bc25ca390d1c641cab57c7f11321a4ac4344acb988684a2ac65594b093d0c12541bc918730f2434608751122544caaa1c6224ba8a7494134868890b21c448c650e3156164398aa1854507920e44c48955256434608b38a312e264588b295517e839132566c81822b44721c5990738d5f0d91564f49c83ca1a0da1949c93d21ab285989715a29c2aaaa1824e4955b48d)))
(br 108
(br 113 (br 131 (k 6 12 0xfa4893b04890ea08b10aa97351c3f94b4844e4459430fa1e49085686b2b220c9f18a2be504a583315a27c57d4724c5d4a0a765189d89d91a1fca7) (br 83 (k 6 15 0x12b1550f2a184590d10250caa9414fc484a895343c9c8ac84927a2b4a993b16a1cc5f8ab065143276438bf214519de10e20c4f8931022562c43e90d0a44fc1147915627c428b22248d09f25643c7f) (k 8 17 0xb31162e652c418b30b3112558be24c4c45985888525e778a31164f8989412aa61c4c4bc90d65c30e1f4a99162254308329657c4ec4fb0e5041bd1f286518978892c625e28c38a8665c4fcb12ac27cb311c16cbf92f12125e2342cd4310a21e16223b0e166b993e11a2449795523e4845a4aa96d2a224c4f8851225995620c671210be4bcb29391412429e8498914c48f88908d26a418d397b2ca4c412d6b126224418a561cbb8aa93d1de1f44885586d27a55431a6a1ec449590d628e418a527c57c17d731392d652cbd97347c1c411c2994152c90b0e5dc484a89551211e44589f1f451c9a98f2ee1e489906518588378851024d4ab1161162c44c8ad61cbf21c2444488314a1fc1b8930931064bc3f8ce1162943983c8751f44187f18a24ca307f1392ca4fc932cc434438b51320e4568a32fd67))) (br 134 (k 8 17 0x48c3189712616624c4b8c31ac2e630d252464d48709712314c598c19234ac539462aa494a98a314e11210c2b8a71350ea244928ce28cab06f2462649a9971666197e44c4fc959431451b14ac2ae95a4623e50c89879186534a592b49457c559232a623447cb59255e53554430ca29431a94d4bcae21350e251d510aa12648cb2b1a53431a2a94b21e5c49290a48ab2126122ac9670c314e8384b8c314c328619671ac106604b897541c3294644c224618559225fa7214537ea383595112e2fc599862aa13e5555f48c57cc38a72de41d432f210a50c6294d0cc97932e5fc22427b42aa94d51d330bc8afa8aba8c14e5210b31861acb38d713e54c919130a70a72acb38b39865f86185454726a919674ad31) (br 85 (k 8 22 0xa90fe19c4b8a71664844bc30c978a502b1123bc438c325eab89747c3f84ba6637821c588a31864bd1f04f2e69290214e3bc930a71de4e4999770ef1529f92f2be918448bf0ad48c2c444b2a312094450599262949791f13f48d3d13d2ce4bd252861de17c4188727e2942394314d5c4538b30d221425c538bf2f228c5990222a4f4b1564152234539624953902f94652c5886197e0ce29c6193b49541143485450b31de0de5944297e224608234a58a927e48ca18932be59c83123047234448b38fe15cbf0731265dc9d9673bc8713f1164c4568692b2224409692a21fc4684289f88b2049897e11a2d43f9623049094e14a504988458bc9624fc608412b24c4a71352465649f951262224ef0b10715ccbf9671de1fcb351d6f0a8a8662c929552c64fc21cb99124c411c98951085204608498812c45d46088d08e5452129c0960b25acc5973262438ae10a204a72fd53) (br 169 (k 7 15 0x4843897907154462a7a25e2fd130d72d22a25ed41272928b9a861861bc5dcef18a57c3bc5f89f2626b84f8a730e24c928ef262c5829a661de9793b1212622943bd2f09635c3bc5288705929c3e93ea184b8a30fe65cb387b06116228c9344c730a328230c21c539592825f8d720e484b68b9907242a189094144c81) (k 8 16 0x17b07a0c43f8a927a2565ac9e96228e5dcb588914ab98bb99125e2ae4bd2b07149435d3d48c62448c44b2a12e8987d132af8b38c32ae41c9d8b196720e9583f94b1869291350451c7793323e28258cb593d302589132869c88392b22650c9794b48459cbf8891914ac8391328649446899851a462469782a8a50a748c14e2a89714ac8a5614630c499690a914648d2f494a19132bea882f8a517e41c9d85f8d727630d250b1a464ed2b226a08ac90737a664bc9432269090227c4e4ab89da825642342349719c2fc1e85f8ad11a1942c8b11124b8d70b114a21c5387d0a71fc468aa17e4849e8b111a338435444ec9e895ab24e4a094312357c8991f22c73)))))
(br 96 (k 8 18 0x1351251125489912112a2250d0e6204568af88115a4f4b38ab2cc898918279562545987320e2b424a5589912a434578928ab1c4548b51252aa434638b51522aa31c6b226a09128f8118cb1864cc498a38950955a450c898d7126a99022a45641c4b391f11a598a92acb10164988fa2c4ac83915a2ac5982489308e458c712f10e1649089096632c6392a12a32c639329a84489919631c17c83a7618e978b307d10e2aa4d42729a96221c8b2ad4304720e21c568c70d215641c658c722421c494ab19631c31c69166a0899234e3183266434a891f143564ca98927a13d2ce47c9327210a50c9a9074842142153b1ac214b292526a868812a4a7) (br 144 (k 8 17 0x14514e24cba90f38c4b87311a09338c898951848a8910731c65a44f44f4af8c551c91b3244c18a839330c54f48995e248bc9450fe1135e4488614d42624cd351c61fd590911151fcba92b5a4254711a45e4d488d2da5644e48a88d32a3a82bd3915a489121ae44c979310899072865642491515444c839432d2328ad1431ae41cac91354c8108794308e4c44f48396127221e2bc96a86a393b1774bd3510717e629c63c88686b8c74ac518cb06b41ca18518970cb1ec8990d0cb14631d2311324d510918bf31c45a7a21a4ac6fc6550d2825e4b5907514988bc9b728667442845262aa863a6a21a4ac4188692650c8390f3141ec4992328a22c5790710e43d3d29c4ec64cb393d34644c930628af2ceb09731552ea98943256a392f4cc5584ec1995e5342489199511a1c4a6aa2226226a29330971161e4c50ca4082a9350fa4c4ab2c4a9) (k 7 14 0x2a21fca19134e4658a7173226505151ae2d49686291529a2b4454459231a42d4a686514e5492d0518cb1ae24c7125a152a68969792b5532042449e8a9a7226a5a4538b523e27248ca693f3bc5f92d1a44d45a9525585796710e1c47795112214611c4c8599220f6b398a29c9a848848a864d4388992d4e3))))))
(k 8 21 0x1e48a8b914a2d45593d1423044489315e0a112a8a8651122bc32d0912612618a53449a1212f5049ea2a2ca7224a28490915079212454258fe22a4d4bd9970fe2f8ef11532c454908a88b90bc5444c90912a29454490b7e3f97e2bd2b0ab1b20962c49111222c6585f1323bc2049890d0e91b22988b156df8a50b10aa2841783b0e2036264388cb5dc4249e9211b22c4459bf1fc3d8d62bc5445443f83b2acb68af1de32d331263383a8378fe17c978af0a116228c9785f65c4243f8b122a658ef13d13d5bc748518e94bcd3a3e238338d928208e19c6ca2a18a2c45c8e919653d210ba9610ca2e4c53020fe164358a88ab15e3144747d0951c21e2450d2620fe24d090bf30a584bc8a12be49465a2a4843a4b113528a2ac9e88917e5ecaf9b24388f8a51422ac9989311f21c4f826a315392826ca2a13708e5b51f12b2de51c4998a32d0955c2da848b910d2622e4999153bcc7))))
(br 139
(br 140 (br 143 (k 8 17 0x930ca55c4692118227a3342e4baa421d221c9e9215c5411732b658c438b1945594a09712c4524be9450d62e45a96513d1d2485714d44c4b88b28b90ea1fc4b8e929664c5c5572c4a08478d92125a4524ab09d5f46385a8932fa5686397d27eb1a9a15a242574568952c53d0a69214dc55d7d0b137660ca499f2b2b1a6a4889b8910fe484628ab8911824c8d91710b2484c28b928a265410ab27a2e46295719727e4a9451451164fc932c4574568752fa31c4a9452429aa7226652c2542e87f16241d592fa19a19a4d43d15a6044d49fa82a284986b1662b43f94b31d1d) (br 101 (k 7 14 0x6c93d13d2b4bf90f15913d55c9f89fafe4d44e44092126a23a6053f65c4e4bf9074cd4513532e2be594a598336417c5a93915a5fc8e8b14cd6117127210f4d53d0b112227a234bd92311e338472721dcd915913222c9c8ae15a5fc9ca669b89e8d92d24845355906c89d2b24588516a4956109d19a4f4579255f44f46697f27ca28588892b55b) (br 131 (k 6 9 0x514558b91213324753527226a4e8409590b112e4989f13a5fd330931022d4579631352fa9c85895915e4f51d31447411e589265f4d9) (k 8 17 0x162a289d1725f423a68449a7614520579364ac8b893921e4745595f11d52d3d145132314c784b8930fe2bc4ea8200e1d4e9962565330b92725842045c85d3144b4c69752741629c858a3a14b0e69a89d5e4d91611353642923c97d2b29995f5941822ac6c91d4d458899ab231d3d5cc4cc6c8b124224a5c8999572ba4fc9d18e26a23c314c597d36463ac627a3a44084e8cd27a534d9132296494748752fab193e13a2c455d8d27a58cad56c4e42c44896712a878494a48911d29a891a9a162a08ae9452460732cc4e8ab2e29a877282bc9b21822ca48cac8ae94d28a564dd967276458631652b274c9c966588a68af2922b42c4a685893b12659a1e57d352829e89294d09d1625353d0b91626c89f97d2b2604848d958c4d45788d2fa56ab61d24f4488812c251459c498cd166589594cd37)))) (br 154 (k 8 18 0x47c9b8d90ad5cc1d947272554234c885d0ea2aa5343c97517251ca515e2c29c98a1260914e465937364aa86c92127255447c5331427d3d4945885588b15e2764c44095d2ae524488932b42b43187f27c3a42a9211312b626248497a6e274ab898941242b09225889e9ab19a1dc6289913e5d4d916102e17c468988989572e44e8c728aad85a8469812c22d5730aa9b8ad97b28a4844e99616515aba874aae5151f0b10ea2449d85ca42504a2a0ea3811ccb8ab15a9883b9712c22c26c8b0a8e4ec56ca399a0ee28e989411b2ba92f4dc5bc2983b2b66642b5471492463657525e55ca295947d6317527a0d62c55713129251ccb2461952f64ec66a622e4978a2a429ba1e13e2444c9570a097d15631cabae6484bca3e2be5cc598a296947c658992eaa4a728a8364ab2c22fa585312720cd2ac60a4a272264cb0ac92f2624fcb19552fa524ab27251463a3e2c24849c9451264ec8a8c541d1d) (br 98 (k 7 18 0x1c48f2b614c658b9102292205652f653451d212624b44c8b108920e2424e49189121e23c2248390f24240823436859246175390b31d24c4a98cb23e48c3188f245592c51513912241c9e85549e89509e488baa424794713a23e5249694513a22447cb31424c84e961262b28b942441cb098f2b22044e4658994c48f8a497125e1743c93d27248424c4b96a27a56498921121514b33644844989114a3644c8b09212cc244654251d) (k 8 16 0x15d2725d4ca9550cd20e254ba9555342845c85c8a1514b289d1b226e6353d09d122484409651b2a6a122c42ae9c89b9451b25cd650b90f219c41c319221d559454554908ac9621025bc8f8ab11f1565889f3651d0a69b251caa8b30479232fa9b8d906b1411722ac1185312e31c4797d4dd074544544544985313a1ac9ca0e8486c9612a65f4a38653165545990911527e08f2944c88113e6ca0e8e8908b12660d6054408492823343a8932fa8a86c96115a5cc9b815447a6e25e584aa9492b6a0a2a28e0f26c97f474b31fd5f))))
(br 173
(k 0 0 0x0)
(br 142
(br 96 (k 7 16 0xaa895175156554a89251022548691a2d423c568851161d423cab15e8c84c88d0710764f4469230ba4bca38a3966484ab2a641cd90952ce234838b305b1661ec4688b17316a1c49a8872ce19c8391eb0804b1169fa3e4eca3a0e0e251cb388d23e5995626251ca489da0ea996226a2760cc87a7a51c6c8638772cc1dc3c889132524b390711a4245344c8b511a2cd0d1190b64f44c87526a24652c928752d4c747c93) (br 132 (k 8 17 0x31c25863a4618e1b4468611164082acc715ea38489832564f44bd672962462aca2a8e3f84689124c254408991221322049592f31e1d41d5791665544988f3bc2cc2cc959532be638fe8a8869552465149785191a51c18e4ac9728e3f84794d1660fe23c9924c55c3b8791464bcc396708912a639de5282e88110d20e204751672ca5d4408ca5244ac4f88f156af8478b894d2aa4f48d2be32ca52da464d909303597d132a39811712be265392461321d459ca38752453f43448c388d911214423444ae248425cb888513215c47d0712d4509123c124378550ea0ce51c328fe1e425425c278ca23c28ca592f11e4e4890f230823c3c9323887789d8bf09e1fc8f9711464784b90728e1de5f82a92a86922484a513f23e12e25490a8a51c8696627e1942888f02515f0ca4682d0ea0a24ec3a91e584912bcc5) (br 108 (br 85 (k 7 14 0x4585912e59c2348711911611cc3823322234b696712ec191e2be5445cca289a8cd2441fcb394a2d442a7a12225c3384887f59c59ccd10a2d5192cc2649787f1024ec2c43a8731462144489955c15c4084896711e5887f21cbf) (br 169 (k 6 11 0x13d24623c528b104b12227ca390d1914945507722c9f8c59232764fc2042653528257c438972d457ca89351354c4b12fc5f4299452b25549296d0c52424f440a8e4ed07) (k 8 19 0x2ce58ca898727e0d661c9f9672a2438439875ac9d95f1c50b22645a8b111a2a255ca4a3e43d0714d28248cb99c124227629a165990cd4859107155415412e2cb32294b8a3e2765544c89d95513e38a0e0e2624668652429e8a6a4a5240c624c4794a2cc164710c20ce164928a689925e25ca594a0b24fcb520441ca38b3147665213142d62149c9210cab38a4aae51c51c4092129283abe20e24c18c8389d9515d49c8711946688511227c2c43e83f0c625c4382cb82114a496a1662d4c54645ccaf89791912f27695aae256a3a6aa28a38772ce25c15ca388512e2e89f88512e4689589f90a10e1d4913344083b83f8630fc3988d0c52722444088564441c9c9235c49893227c13e25627c498aa48c99ae227e9896a242242a38772cd0d))) (br 76 (k 7 15 0x7788f0e6314b98412a632c2ae628ab1de5f8ad25612a1c459cef14128a18c1c4a087218e9181d5513341248510728a246639261465ac558971fd1f1571de59cd395112a31a334ba89525a2665a95612e4cc83951514b1091aa22a2999070b520e408a31072ca4cc338972c2144429810672664fc8f895204a8a8a0ae57c4b8b52662cd0d31519) (k 8 14 0xa39152824bc5294513b2661264cc7307e2ac3bcb390e2764b8b38b351d3d08925a524b087793d2e6584a4956838e288d112254da97507d15a25d15151292a2a561de10c458b98ef29a438ad2ce09a28c4b8931970e64cc8f10f4e56102b98a32c9a8ef54c5d4388ba89716651d351de15a0da5f89255a6219a2d4d08b499b04316a17e8fa7e1fc99ad60ae5455f24613323e524cd12a4e57d08120e55c12a9d9572464ac296b29312460f49c8f25d466aa20ca16a254cb92e32c918ef0b511e2346683f55d3358455c8391f27e23e48c9f93b0e29e93308d27a2b438846a6a4cccd51519)))))
(br 88 (k 8 18 0x23ca08c52ae23ea393b0810da234308b515f0930d6234139330de3389c9992ea2b82b8592fe58c5688d55c4f48723c21c5a9571461461ac5a91f51c371731965dc5cc448ad55ca7ad67483387f0872ae5f8358b92c24f4a79372561e5351966c8468c51754e42fcd929e5445454126a1964acbb90e0fa3144ac6b196a3a424c422ca88458f20ce364a8a7e22a11cbf95d2a24f44991f58c11c2b91515d29aa894513d15f0ae628af9c34549089e98213d15c792ee18a19d3f22c5449f8a689127a5dc2baca4aa720791fc498ef26609c5e4749155dc23c1388e254ad033b2e1349fa5634e4e4568a326657c5599706e24c5f89c92b12b2045f89515d5715f1872ee23c5f8ef5449f8b99b21321d45688112a2ac5349c8ad2eea2a3e0c24e43592631a5c53d21d19) (br 82 (k 7 16 0x5441944088f16a13323e668b51b22b9220f24d45a93b1569c8a68cd1024e46c8378629b22fd574ac4f8498ce0ea32c9996d1de2aa3644f8ad2724cd350cb5352114d13251c668372565144dc4993f4cc4dd210ce2750d25a31c2040dc6388f264a48572964ac604408af15631c2ac51ab2388bb95715631c8d08105e534469b257c4e49087512223cab99111612132c488ee1512aa254a2aaeb298a51d09) (br 154 (k 8 17 0x2322e48684c89f1215bc27d0d1963a8458b921a54447c8c88fa7e524b983b196b195511513e54c868eaca93b10d2823643651523224aae8578ab484724cd9594fc4943b8b515e2323343795927ab092f58c3a45dc3b98125e8a832881282584748558751262ea8c88f2828a93124ab195a16a234908ab13224a47c6094d4349e8ad554604b194529a454aa92512f2ea204b08af94d2b25045aa1a494e918215f2c65159746457a569b89f96f26224c9e88f8cb256464a0a2a48443cd911924232c454909252326ac3b9b228a364aa94110d5c49c90f47d7721c154a088d0e22045589f0b526225662858c56a6e29aa29391751322b4b904397e23cab47c27c5593915a99a322fa564b08a31812faba8b19392e45bc2e29b97d544a98959393149989b8910ee53c933a42545c8cb0c21468f85198a504d9455570ab2724ac5a8b913e1721564b4958b94544f8fe3042aca59591193045c93a24cc7) (br 160 (k 8 18 0x5d49b8752aa2d6514aaa1a4949e89b9711026148692527a53c65a2a17251d211214cc4ac5f87712b28e9093327a4e4d911f3425d4908e909f2e4668a693a3644acb99752424cc6c9252045d4968204b929e43515266364991fc5d4869251d24cc9e9211c445463887102604469250bf29eb5892a7e58c1dc8f9ab2662c602cd997b13f1d233aee63c27e5aca5a3e2349e90e2e64cc1084e82153c9b98e568488af1b22ae458c711511631c994e453c4993e2e653c6ca568c8a288528e594ca9552e25342e5191d22aa30474947256868ba94521a51d3316b13e58ca7a7a4843a4ba90925a1724884e8c74aca386392113e51d332056d1712d66349c93d28a2049290d1712724cca596b091434969251fca38488ad0d60d65bca3a3e4f4299260ad30223cb58872aa5c49ca422b22e519454ef) (k 8 17 0x16b4c4a481b93f0ea5acc51723bc1fc6c88d3a45444884110e19c5f8391510bf3347f15526622c8d18a4e41cc8f8a111a2ac868cb3651518232e0d6a389f12a4e4235150bf15626e4694714223c38abe19b19613c399220be51ca111e274c5424544869850c745424c8aac628a584594dfa6e31d2b13327d1913729e584438c117e2ac1fc499330ea244d29d21223045789d0ab12a304d90d91162bcc546419c439190ee24c63a421824644ea4a1d25d4498c115e2844e88c87717e6ca122562aaa38871d23bc988c10a28b515624cc717f2b29b9571bf256126ab89f963256584b5315190c598526e2c68c8a31fc4985f9b28492d2654d))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 115 closedC1_1 (br 106 closedC1_2 (br 136 closedC1_3 (br 100 closedC1_4 closedC1_5))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have h129 : c 129 = true := hFq (129, true) (by simp)
  have h118 : c 118 = false := hFq (118, false) (by simp)
  have h126' : c 126 = false := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h129)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h118)
  exact closedC1 c hn f1 f2

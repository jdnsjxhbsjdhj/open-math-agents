import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 137), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133))
set_option maxHeartbeats 0 in
theorem closedC1 : ClosedState 238 rootC1 :=
(br 102 (k 8 17 0x11d1110f2af9291652de55c889364fc5489c8691524a4a1896a6e55cb30ad93618c4091f2862a4b512d142628ab82e92e41434460a6e27e55c9baa223a5855f18a20a444bb92d1650425492928a4e49b0a92724a42a4608630fe3b8530ca5cc629ae53c448488a116a3443b8971125192625650c9f89b2ae27e474af9671ae1ae5ac3295250cc11461365a93e14a4dc8e89891d2fa5c48294f26e2e254cb09515e48a9431e49082b9214a45945294522a46c829212524e42143b85712a5d52d1264484f8931122524e8953045049c92914516546c9894f2724a49316a254908a52a4b7) (br 104 (k 8 17 0x1352424e43488508d1354a49d28a2ca25a1d49ca6a26a1b54507513a2348526426a4c87f126548488751521fc24c968750b4184489022524e94a2ca5f44d92113a5142f88510e1d439c4289b09b2cc1bc329524c89694523e13a4e43b89111d1128f92d544484428ea12247c4c92926abe94a5f96704189b15222447ca32b60de5994a1ac1e4548a310e1ec299262ae4b4428932522a44b54527cb512d05d55c889770aa10a4742a9521944388897e2d4c11451022d4888be9514d44284088d59c174b288125a4449a93e61cbb) (br 96 (br 79 (k 7 14 0x26d1d29654c5097729a4e429a8e89b2a62dc5a4aa94b2bd212562ee9688e88e9534ac9688e88e9534ac968b6256419292862724c4a192d52d570ab82f2ee4d9852965844747688d29a55ca5a5622435ca594528654d2105d2a252c9a8674b55f1572e652ca195108e4acb395f26a2dd4f) (k 8 17 0x23e9b92b1122bc514a88794d45a49b95d2429484191f2524d45a863222222234319611164ac339370a92ae214772cc18c888670f621c9b04b28423a8883d8632624a4ed11226caf264a688e88b13532e2bc298ae56c5d8a691d256ab8969573064ac4b4508a91fc398cb9361662a41f57ca789f8a122246ca79052424d49492d0a925a1164d87357c470a69764143595f2720aa4c4349425149a89a92b17666cbba5a9b83c8850fe57c2347310e26cbf2dc2742a44393611a5845149a8a2935274828ee5982b91123e4dcd711f17d2a247c6710e53c35c9f85b23e53c438ae26caf12129a55c9686928a4d4474d788e94555c9689d26a9b96d2dc93)) (br 107 (k 8 16 0x14524255c2544e91125a0af57cc186622455c578b525a294af98311d3f0af46c0fe4989d14a4b45a8b34dc5448891f08528a469350af26a4a44dc8f8fe1549d11f26e54c2a96a11d264a68a096b15728258cb594b1dc2d8ed0832bca9aa2262505932a42cc9f91130657c398812ae5b97e0f24e48f84c92211d2525785d26a5486d10205e2949c89105d1325486d10245496ae60a8926504379522dc5315923a1a44885a8b7204578a994114a16c348af0665486d2fcc5) (br 79 (k 0 0 0x0) (br 95 (k 8 17 0x18a5144d89513920a3125ac82aa24a4a912b23e438505932c24ac948959292421981d13528aa888f92926a444a893a314ed1972de2d40ce4187382596525a4796610a254139466283c89d12e1dc368952344e4a98ed2564c48e8959312824d59309ba6a3b5512a439c5793611f07939c4b95221c7f26411126a5ed1f4fc448aba5646c62c7392b0ee264829532be9b9210e72a6624b48894b426e3f8994e447c0fcb32f64ac2a48d92125622296866c983b87f12a12d39ca688516a47c8e9212042744c9992d22145a92118a488891d412a224a9a724a44dd211321365aafa528448628be12c39c968c50e72a4b30e625a25a25cc096518a398b32be22a01cc7a9e3f8958528e657c17b0626cb7) (k 8 17 0x931da2b23b46d12a12a52821c930873b439ca5136548528ed136508498768af11a2b854841136439462042520ae21c8f13614c930a90a6529760f21ce4e8a516a4b42952912d1292827383c8a31023287386517c28c968b52a60bc499364c8af0792362d48a92d09d16a53c8d91525a4a929284b706f2ca2a44787f3024b4238a514308e56c579850d6739a90ce6ec264a996e2fa57c9a94130e5fca294b26e28a19c5b9152143f89f9574b457a5647cb3)))))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 115), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 143), rootC2.2) :=
(br 99
(br 136
(k 8 19 0x23c5f8978f510e4e49588b2848a8438c922a5d8a38c32c652c438a10be5589c8ab27e16a21c559390f21025c56d3d45049793f5544e42cd2b454648e20ee574ac8ac85fb06418b318621c4fc1664a94f1d45cc874ac2d4b490d1821dc478a113218223d8314921a5552914a2ac2acb352c2fc9c9832821ac959494cc4351349c5f49f98716a3446089597b2d6454b1a925742cc388971a21e4a68a093f08e5546894a9c84391312e1b43c8c132494a6a17e49cb98871272662049a8bf2ec5984a92b1326b4a6aa24bc25e2644aa664a49392b30426468a7232519)
(br 147 (k 8 22 0x2d4959512d64fc2849688f2862ac65a9629e5ccae9b33266fccf8b998b29e64d2b26e52c9997e27e52c0caa58a10ea61850c9d25a4fc4188b17e23ced1ac3d41c93326e52c25a262a260caa854460a862ac5a4a1ad64dd5906b29212a264b514a2ec5596b0770d62acb318f2d65454352c544a59553165249597e28699a3a56c2acb592116b1922fd9505f956484a08c960c2ac9098652c3188e9211165043196618618c3a8ab24232417c7f196a18a087b0fe35a8e1922d4c486197309c84322a574ba87525a5f4c988b196555a75accb93f31e438b307f0830fe398c316612a30c3e8b356ca485a8c113a56c4aa6655a6a13a4b43c95b26e51c1acb30e64842cca08c92b660c9ba265b42fc5489aa264853913f0b30d6a591314f4844847a8872b252cb286b63ca394150d29) (br 154 (k 8 21 0x25c5d8b3175294908a9099952274b193f0d24b4618831da46420c9b992a685493f2b23248708b25e2744395618a948a49892325148a8528a29632665f92f4e44cca29151025c5131190f29085d8a522a484c91214a4534cc8ab30229a9f853c9f999302998c54848ab56308b591314a6acc983194530e0ad2f2564fc4fc8996b25e16a24c598908b529451093192318608eab88149790d24e4a48d11131265c4a90c31821fc5f88f11625c3989d2662cc3187b126768598ad1d44acb38609211332fa514472bac88ad29e524c953444c9c881242948ee122454484688c10d118225ab20962ac9088aa921d4490910fe304388998529371a2908c113712d59143266565491e422c9689528a48459ca2a3a3b46294d4642048992116a9483a96b2e218ca1823b4e5ec1e45f976454439211510bf15ca48ad0e221ca532595) (br 140 (k 7 14 0x2ccb1a565ccad87a8bf2429c92d26e50c2fa0a46192650c958a6ab229250c4c8a926618a53d390f52da9092d3b4594569153252f1bf2ce5c4a693725e29a5a4a895914929a565630c910e9f92f4ac59ca88558d14bd330c33062de58c9992d4bca695950d1d06189d0e6959592861a25bc9c8a89714cca79432924ad2f0a29394ac4ac8e8ed2cc318730ab0023b464a6612cbf5041565f8a92864bd29) (br 161 (k 8 23 0x51c8e8c315613231871282242bc8628b293325a54495a5e1da90a922564b49f9214a46488e92d282112344b51762a427464899152478970ea3d45982d4388d62544b8c10862845285b0a62cc331860c62ccab18a16a1ac898568c50d616c528a1256658328f51861ac8f0c310e1ac9705b0ce11c31956c18898b31860cd6b0cb0d6a38b589b93f1ea4ad1d0c998f52c84a821425f43d45599763d291210ce18c55a8e1aafe2925c4869452524ac9c9411372720469492b282bf8658a51662ac6ec8494d2b6344b7933252a494129e30695a5e2124a44a50d1928983b4b5a5e2043b547252908c207510218c648a28c92a462a5221261c9696f50425c358b315614a344b19992da5eca29592b42ac658d153c95a5e09718c5a8950fe0c62a4c914a12a294ab51c2a2564508750e2489991591eaa08c55ad69) (br 98 (k 8 16 0x950c12824bc9491d10218c899522265089d0a10ea2d44e9210f22521d4810c11527691d06089510e8e89ba52cb85a8870ea3b45d89d194204c68ed0ea11350476b2aa78c49131063b43a8b30a21521a44a879534a3ae64984bcac9292fe1dd632e644ca3808c4b94f32e3b97324c21c409330c644cd584085d1dcbf83185d0b20f44c4690ca244a7926548278ed0ba102cb93f2e603603625cb899b0e6978398570664aa5644c1344081b32a184a38692fcb314f2e65aca392b08f25224ca396a50932132474a688694714921a50a7234a1542c8713125a4a49750a3a1a5d4a4a72489450550b20ed1024b4792729785992b0ea2fd474842fc2fc3b88121c3c93a08e1ec3f89d0fa12e10c5987e1260f64e9750b332224cbf8595149c93211e44c872a4a5) (br 168 (br 56 (k 7 12 0x9332a1ec559731863125549c9452122a5750a94cc454295891132d65d45293f424549022d62249584f12b25e438488872fc274cc86132a898a393727e5d495afe36a4b44897552c990ab13a2e22ac5d4908b55148694a28a0942291525e2543c947265590a528a21c548990bf8310aaa29950d145496a8222a2fc548a551cc9) (k 8 15 0x3d44492d15a424a2939292126274508c117e15a20c9586a32c4e4aa91518499115182266a689910e24cc90870618614ac9bae6256c982a89d4cc14a2fd2f12689a820bf264024c914aa38b58b5a8e52ca08aca660ea21ca39634ac2243c9590aa305712922924b4a29092942fca58870be5590d4744e428aa69313564c9b32d62044c4959492424ccc914d2da554b594b2924c41a2b897d29a9990d09912a2fc5ad3310e9f85984b10e95a3a2662b6534b58a29a24ad2f081106514258ab0fe1ec3190e10e20c3f9452ca2048e94d1a234e86840aba89a822825cc17cc913229420ca68408f2294b351ca9)) (k 8 17 0x1063245683b17e4745049cb0616620c2fcc9534304ba94d2fe5584389d2fe4c8a497f2d221a5250906516a1e452a724857d113266484474a094719223aa6ad2226bf8a292f2d64e4bf9215f40708328e5cc599330c944c5592912911e2ec448814845f15529a3d4c094125226451c94aba484264328f54e4490b525210e174c90f25084983d8b3254768f50ca2ba2a9410b32744349b894aba505090852525942d651c59ace2849504b0c651c59843b525fa7e1263247a87aa5244d2112915a1949f9410ba9c8898ab17e0e22acb300e1265a44e88700ebe94ac483d8930b30a5106254931dcd58a085f5fc44c6489318c2549784091d5a44fdab2fe5589c9651712929787a881192898bf4a57b))))))))
(br 134
(br 104 (k 8 17 0xd091d1352443a84695d2264e4a28a307d11a2448522a2a49909d09d5444289914b2a49311123a28ca51561561c43197b24e1d4369292a25d52111d15928a624959210ba4dc9c91a2224ac398ac8d928a8e913252938528b310928ab28528550c62cd1d22616644d41252548d091113a58cb589c8690f22a5751271462a4c488d14a444a2a3a9a97e1262b23c9351522944e49a95128a2648a8a528c25c3384ba9649d130a52b22452113f2962a24d45288f14eb18872264acbf32c2144b89113a2fc538388ea26a4e43387517e25c53a220e628c3195651c16449c8526a4e48894a24c4e4a391d2a4b5) (br 101 (k 7 13 0x2a44c94727e5d49489fb0608b27eb390e2525f4a396b06d4e4ba851a9aa58948bb48428ca888d24e8985995122a2d41fc3da9630630c575290a71b44590e17151c4086310e14230c4b8a94a5214ac2649f89114e2225d86192b2264a49a8a72d4654c18992945949392b183474898c99135049a9292a4bf) (br 98 (k 8 17 0x1351da4749492b1751324a89c89913a528548ac88112a4e49694a09229669ca91b28e852ca928630d4105d11a285292425d8289290ea5d4408990a92ba2048716d28e53d6b11d26a2d21dc94935292ac94729eb189529615226458c9b8ee0a658c4aa9e498428992ea0e63694b1522ec2342596b0a652d4f12aa194e44c4a48a89a929664b28a18339b14ac24d471392562352952c2a44283b52b51c24ca18a94a52105104c88d1da11a265c351c1e4488691528e9354ac9528244cb31712ca544524b8a8e4b43129694b0ba214b4a824d458cc392926e13a14e468731662944c8959870a618d514fc26e4d4a095227e4d4cb9b2a289f94928a36494a42a686c8ed16a14a51c898b30c65492903195122630c4590e2cc994e42644a92116630c214488b515229d4713a12b58c3184e98644d355d4bf) (br 95 (k 8 14 0x14513f256889410910f2444a4a6a4a44d42542354b28242434922a688a9452560ca244234ab14e21d51166146938349450ca2143b4ac945252939152749911d11d2224a8810a3256484a293727210e2ac448815b48d1652721221e49c993444a48a392b28a8e89949c274a483487f1669c94525a9a94a2a25cc5444cad65dca489f9552925149b9772d68e9471394a4544b89492724a5352c65a84285534230a21489b124dc2aca4955242514b28264528c4a724ad6d1892c6265515354708116b62452cc4aa24dca284186310e60ca494549c898c185294b28aa6a568e8769cb16a0ca5945aafa2aa64d495044ac898a29a12f22742b8a51daa684fc459462cc534c095128a5d5632ad351352fa124b28b54a4a9) (k 8 17 0x2f86b15629c29649ca190e23a204baa6a548b314214d5445a88f11d2522ec4ea4e50c3f83f88d29a1d44c8a50ed13a51d433121161dd3707514a2ac4ca4e4b42cc328bb0ab1da5a8a54d49511d12a4b452c9492d23a5ad271412e64744aa8624e50cb392b1229a8968c49752825344a96726a1949d2ec5588b21c56c3f96711213523ac789d2ce3186c98310258c49c89142458c094d09e5cc614a88710fa2344889912a13cb9a960fea18d62ea1fc9697129a4dc8e89492d49c1249c9111da29448a6a3b94629a4a4a889c89c8a1534a5484c3)))))
(br 149
(br 148 (k 8 18 0x8715914e458438c92762c43f89d9392ba4fcbf3061526883c8c89521625f91625c21c2fd390f24fc8782595914e45906b18bf95b29a63c6086285751c888f51396449a86294d1024449c8ca8f2ac8399b32c65f8608aca8e2dab1939232978ae85509625c538b108d1820aa3446592e29ca952cb30c91962d432c53b061632cc438da976978b189d88516a304d156432c599593065942ccc118b25e53d6952c16252cb31769f8ac8f51da4d53950c2d44b879099142234d38574e4274c10e62c64e43246094732e1d49c9113123d58318a13a16626450982ac8599392fc8b30c534599592fa2b25f57129612e2856902b94b1025996d27618261aba3d521) (br 162 (br 57 (k 7 16 0x4542649d18214d2d24e8a11323e8258b31a219c5d91a1fc0e29d90232625c9f8a514e16a22c4b9a22ec8715915145441c9f8bb27650ca697514d0c3264468bb30468a3a29461c8c887276564838b895920e4ec939335ccbd94f2869a92a2b23645a452959292365751a72b264c9f93341c9c97e27e61cbe8d914a544a493909ca9a204ed29e908cc97d2d24e4ac8a883889d6342a9592ce30461a7627661cc19652d2a184a89953d2f) (br 50 (k 7 13 0x438811161b42644399625c2644394e10e204bb1912965d42644e9954bc64d3b17f11a3644ecbf9525d85f8c9276314c889522c3142a4ca97f32c588b560c4b8c60b519620ca725e27629453976a184a86311a2c4648ed32a0ee2554d1754d5330a693a25c25cb123a2045a89914a3640da41cd393959cba8a522cc3) (br 156 (k 0 0 0x0) (br 78 (k 8 17 0xee25e2ea4bd8306612c5289920c6897314d14a2ec658d14cc204c313b16a264a69661825a48c8d9192192bd84716a2646b13529a6fcc588c8b89754d45fd2714d53cc314d0a22fc3786707e264b306585f8510d666cd394718c8b1fc2846886b1924b8bb2c450c53883176106d383e8bb17e0a158c939864bc19943106658b521c4646c86124e2925a44d51911932a49c9997e2ec59962322304188832d253c9389a93328620c18cca88553cbb12e26630c4196925e49cbf32495) (k 8 16 0x2421ac428bf0e2164648ad0b51662344586c8c9152214970c312a2d43b4648b51522149760c630cb16a286ca97308312ec199b34e17e20c6599b34e9a850c67086979410610da484c321c30c358950a516a41cbf0a12f6544548d92fe18683a8212e22c3f8a951c10c4189719630d2f2642c46592117e32641c8b14324261cc98bf19d0f62b52f54450c538979832ba6fc3251516a4d4ac8a19356c422c991b20f85388b2f61dac62c6484b99074fd3b))))) (k 7 15 0x654a897119210e5a8990ea18a2d4ad8939190d256462b06a08c48bf32650d4727630e5d4998a8a3223288a9a28651cca9852822d4b68a93b4574a188d16a2321a4768b1254458889a22a4f50b328249c5f88727651c5d55116a4bd35175064932674389755449991117528e5444393b4d515)))
(br 104
(br 85 (k 8 20 0x6c98b1021b42c65284113262cb98fe14a1fc7b07f11e0c223c3286d12c3b0471b2234308811320fc14c3086d14d252d1896254889161022744486d12a9f84c93929a2222a4469463188717313f0fe02c11ad6398549412222a25d48883d84323223c2759c0ec5485318c29c888d91529f9274cc504349592424444849f93314693896a861261462794106d11a2245f87d1469f8652a422c318491522664541195911524e4fc469350712a5730762f8b98872fc9d2c42c43389512e2a45295109328619c871220c226aa898b08e26618d2712616224ca917c4fc5a4889124a424ca941c5396a2224d4488a70931cc468c793550c072444998e64a4a397e14512250c548932669a8892529081d8bf4bcc106d0ea2345288106106107e468a922c4e81d4911160ea2748d1cc18c388971822a45f4ba9a14d494a4211623449c4088d2861c49d26a1ea549620ce14a4889d16a2a41d41d87d0664b8bf4bcb3) (br 155 (k 8 16 0x2262b21255b2865dc399630930922144787308f0f22c43916acc83a8992262124e49aa5e23c9092228a2321c41b4a92c45ec9d9394bd4109d0e626a44c1c8711624989123a28e474994541fc4c8930a623c1fc3184b1432964795a22426aa6845a524ec22d1327e588cc88b1022742154122a26a4545c4a511a4780ae5494a4a4772cc4ec898a52a224cb528c214ba85484e9224c83b92f0a65cd3b0a58f64ed4d252076264c5864939132b186918c13c318ba8319324e4b59b70925349494614d5ac949168985a9652722522659914d11a0ee214529392649122a598a689691924eb589a8c12a22c53b1cc4e4a6a665f89c94d13b1150ca259622444c8b50991465d4908a508d1461e49a9b32c4a583c8b11325496616216616ca88570f21945a9522042c4a887515a469261620ba304a6a6a4ec731392a2998a58a304662c4d4258a51cc3f94750ca7) (br 148 (k 8 17 0x7d0ba234258bf0f610a6489928c274524b106f264b31212ba4e51311327212e978a324c1263d59f23ac48a293917e2ccb19592422224e4b1a269a82c4a6a8a1d49a89f93553c9785a42cc3ab06588bf1824bcacab610a29c8395917e2cc8e8c126a9da3225a0ee5245f9b356c5a4909394ec444ac88111a0e4d98bf0962fe9d9410b4a22a596619b56cbb983282272a7a269385a8a912e2825f41d93b09e5a49c9211092a42149c96a5185a85a8c15eca709d09d2c45f49d8750922a49c9325989a9214fd43) (br 162 (br 89 (k 7 15 0x28611e24c9794311a15213a2d49311a2157118c15a4e4d913a29c1cc4089d14e468bf97b15a4e4b14ec1b44094323249c4691d07223c2049686718221452aca06c50c8e913162294732724c88c9471262c44e83994e5054d) (k 8 18 0x931154d48c88d24e50c22632446a6a49ca196225e4844b8b1049a2652c9787b12e4e88f2a44744c88f3042044b89326a5a85048a951594bd8a8a9a53c9a8a89632f64ed2f03927ea182987112618410a4393b2045289711a65824c3187f13b12e2948f324a913234a5c43788713523c274a092d1323693913525e4e43699909d49d1517527e22c26952588d897123a3644382a8a51522c57510a2b460cb18933329c96a518049350a54e4b8975163306a689914d13221c6482048b2c45a86489928c630ba8a318222c9c94d4d49395144c41cd9993226398a693b0e60c636ea68fe4fd332fc2042a88713210e2044792610e2d4589391321622044c8a51cd3b2960731025f8b10b1464b49514cc60c28c46899076bd93f50ca7)) (k 8 17 0x286524b38b8a6a4444d4a08992765651913b1524454b0a710e4ecaca1e0aa3d4588588794d4aa9111928a852a1223a10aa69591211663d45297b36623a8c9522ba5fc9095929aa88a69112b29c82b99334247418c9da9e21c4ec454b336e58ccdab69a8c19392962724d4b35044e4a491d1752424e53514b5054311d1112ea3053511d0925a5434cc2a4a1933212192574ac92f4641547a85f9922c51522207b534a49a70518f6232325151335057113b21e20e9f90e9a93ab7927)))))
(br 144
(br 148 (k 7 17 0x5f8aa8ae96d286658bb1ea2fc55a1214243cb491328e20ca193b304154b69474fc3149a88528a4fc509132f64ec4fc9a9895bca487a8c916d2155914b2b2b483b84911241d5d20430c508811593322046192765c5f8f50c524e5a4549352ba9d8a58c51ea899432cc2cc5157f3263065349ba2641c8b) (br 85 (k 7 15 0x4d4318b31021467693309a93329a4a8a893527623c9f89f96720c9995215223cb32941fc2a44789fa765994b0c60fe2a53325a5888494d2ce2246c8971161fc408838a51da4e4389272842cc5f86d20e4b4a19626185388912230c508619621422944290201f27650d3525e4cc589525d8931452de554194b11ea29a24ced13311e24d351190a75bc428f52cc4dc9a96f29a1862cc2cc711525253b22cc1) (k 8 19 0x5891514e1ec438a50c51965ec8111959c3296d2a21822c460c5897318a32a9a2a25645457d4bc9c8ac99510e2ba1949797729e9a87692f534544608f51192a22ba544812cd3b50c2764bcaca124b451ca693b1954b18f0e65c4bd94310e60cac927296898d29892324c4a18a68770c63d4234a8b262946ac5f95128c2a26287130c5b4a894d50c5b5334ec5ec1465d5711755356b0a894f1461b5932729d8b39190f24e4a68b3aea4ed3310e29e21cbb95529a63c6186350d351832e210e5dc4b459a9a60d4324e52c15c519092a229a60d7f2722de2f67aa869da8a478324b59194d49784fd6b2e62b2a186654b2ce18c4647aa869786088b18a30c548b30c5205475c430cc99431595441863245498242430459a865455d1472f62b2a19514d48aa764e537)))
(br 89 (br 164 (k 8 18 0x13914a4b48a97d28a14a204a29525442ad351354a45149494d17b1565944b654474768a513a0f2294418810c612a55952b484c8a6a6a4a41586328c8889c94b2224a52703196b0511e42442c9716142743497e6289a94530a3641e40ccbf176cb84c8d949ca511d2c652c949351290aa9382e92712e23c6330c4a4a289d0f21ac618b396b08f2a23cb2e498ee23a4bcac93b12d2b2574ba94d2ca4a915143276595351332a229a4d49d1352ac84afa11513a3047719628c254519624d45a48a93518255ade09d222304ab664146c19392eaa289694d3122fc8892f4a51909523a664be93512e28ca28d917632c2445887908f2741a4558b112a1e4418a32fc6c8bb14b162244338791465bccb18c52823c4b8a32c48e8a697d28a18c9314a2a8768cb13a364499352a4ad) (br 159 (k 8 16 0x18a4d42044c88a232264848f20c55043116a32c3b4b893509d26ab184eab61ea5cc5883bab62b25bc4eac6bf84a8bf1191da4d44d4aca662947353454450a86a28a593128a5549985fb723665acac94309e4642a4a191929c1d5af5c450caab2a17e574a896716a6b4628a19592ceb8a6a056272a593328628653a9a2e62ecba93350537035a9628c4449a9591468c8f50a91622742c44b1021ccbf4a419c4e8910a508a3984d4468990ba4457b24e0622446722c0e43e8910ea19c114428610da16c4c8910e615c1221cc4e8e23397e6094b14e2d4ab) (k 8 16 0xd925a5449b91928a0362d46589d266568a39152a250499aea1b2464878f550c888468b510226e3c92d13a464a08d914450c879152a22a2304938c54dc2863c9371824e83b87915a2944988d16225a4546ca32b89391d4624568a3162266b79371192ee5bc7a8ad13a5f49ba862ce56464439a8a9ca761865746095127232c5b430a8a14e32c9d1a74dd4d0732325642b46c91610c9688c93a0da11e9389d2a43644b8b512226e4ec5892f12a2d49d30c244a289d13705222c3488f234548ba9671270ea0d496a6e2445156f2665888c8070ea0ed2f14e6095612d2765f8588b5102ac85f91129a49c9b94344d29))) (br 84 (br 159 (k 8 17 0x29a2949a88b2a24ec21cbb28626a4ec4594e32c5d4dc89517e51c839711190caa68a6a6a30651c8397526aad82fc3ba9a4d4d39070772e629c2585320e4085194726a41c1d87710e14c634ec29c274951624ed330b126aa1a8a1065945a87d0c493958ca182f88714e24ca1b065889c94d29e50c7aa9610e28c28d3b2965fa521462fca08a598b0a62fc1f86326650d4d05b0de18c7685f12616228ca72646fd294dc5349c84904915c348630b64ec238348811da11c8b10e04710e4ccbf2ec4985887d2662fc419822d4ab) (br 154 (k 8 18 0x17d11618c9d9431632d650c9da1e0c69984990726650c4688393323c324254c12a20a3324ba951151116528b15bc50d0715b26650c898ba8c517e4cc6323d4d0eb90222c8724e19b29a204838c159ca1a76a288794511a0f625c2c5071da17e5449983d8eeb79ab2fa29d4d0434ec439272743245d94d2b650c9d9274dc5d42184b0834e47689105d0c25bc348630da25ea291a274938a6927076998139a7145096244a324e11a29418c2f8866c97609e24ca193335649cc116a558a18c918a43c9389312726e56ca18771ea8989d9072fd29) (k 7 15 0xad93314b30664c9997b2869d884a820f6424a1a3a15d504848a19332aa21297ade4e818c589472822128e95d28c5c4a592650c998999655353704a84094a27652c53476a72b18c586360c93893a665f8c12ac3247688394b272518531194cca18438ab2764cca1a5e20e4bca88831263064dca5ac627660d431828ea8a30249ca192f16a2763043b94b28653c838bf25ea283197b43d29))) (k 8 17 0x26620c22a22c3990e1fc419861ec1e43f8bf07b32a604c91b24fca312e17e2c4408510b50e61ec872ec5389d95914e5ecb391313b192518d395b10e4ed150a729a4ed3323c50c9d86c88d14a998b11922768a8a71992a26047a8409810e23d43c8750d23d83494d0ea2c49113b19251ca89794545393abe8bd91918a3244e8a885191314466463286292545151432e69fae222a9d85191328656c69d3f535370b51632cea491919211659c568c895925e59c399762787b14e69c2047a9b11820a2234278a750c8388e8a516214451aeab88a49670f61a48a9a728664c648d94ec23c4b89d15a28c5f8c338a184608608c095d0f6e299213a58a9aa282f84384584707618c4188727424496962294bf03092728a3648b08b22a49c50c4b87318c1cc5f8a311649c4b8e24e8b38d9162969862220be41cc32d4ab))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1 (Nat.shiftLeft 1 135), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2) :=
(br 134
(k 8 19 0x24e4546c8c316e2a416e3651332256444ca78a7196344345591862d42dc618d1365752044e41f8a9294294b78a198a286364bb08d1466190e2562d4439130532dc2dc2e8f215152c898a34e4751792b2362564a88b55d4c487107110e52c4e83516d3141dc4d89f16e3a88d36410e28cb08792d4469a2b88529510a25644e8d928a11a364a90914c54d11516a364a78c312a4c4b38a716e19657c908a5aca5c4a50ea29e30ca1967146344a5a6a2ea4c54d51c2aa4d4a91422ae284aa9352ec2b6a386b24e4ac8996a2a653ca693526213aa58a394b25a9098a22432c628b52724b4848b30c5484c30ab9392965192125644cb29351352725a9a29484a9132961e44893926a0f244ca789329650ca38b7484a492714b4a450c28d351022245089592129620d2928e256284a393525224cb330ced)
(br 148
(br 104 (k 7 15 0x428752220d60a4ac9132122126c440a8a4d48d0850ea4e4990992a4908248651321144ecc1aaa2ba58424a6a099272a29650ca1d46d14505d07d1548b07d13244c3284c84b136a2969274a92c427c299131712564d48983e88b1244796627652ca98871325398213e41c4392b06b44c59844cb3196938e49873324b4b695928a2da9c9362a4b50711630fe27c7d11e2ca4b4a29621d4c9) (br 144 (k 7 16 0x2a4588c93163142a45898b0a116262c54b4e1161d45889f304a70931422a451c4994d324519361711e48486184d30426c6286198962d4741c5985b8588a132c648d399316e26cbd98a16126aafa4e1661629a9450d7a6a648c554d1325e0ae1450da554ac84127d1317654c618b31131130f24f8816644bca69612aa84a961af2c221411c508a912e2ec618cb3154f25e9d86089c9530c910a54d4d13b574a598a6645c4a992f2fa5649d94b5152b) (k 8 19 0x2c621c3c8a32a628a9e92f0c12c64f464cbda0e272514a587f24e28ca983f96e898a293927629c4d860aa620c182a997b41c1ac9388326220e658b70930da41cc944c9f4d46184d49d12e2c64d4cb94f316316588772b24f41ac850f24e4b713518a16e4c861942608658c529c13621c4586088911a4f4588b718d531a33564c4c196329e1321fc971422dc4389b44c29c899065486084e8a91824c4cb0a120c5a8bb1131423055327d2b0c516a3b49e9390b26b44296908d16e2eca90b116e2ec61aba18a1523047693d196898b10f24e89d96d2ca2d426444ccb17630c58a8a1e4810c516a5149c8e62ba51427447ab62568982a83c85323c4e98251c314c354c5184d89596d1632a6ab92f5144bc4daaa1621e44b4ada5e62a921822d49e87313a1022c4bb14b18a5ecae9871ac3149394b256898c34d4b3)))
(br 71
(br 136 (k 6 12 0x2e230c31230cc09823649ca320c914626c58aa64f4c5a5a0c91822c56b4c429c4d8cb2bea58b30c129e15c3f8d918652ca489d2c24d527) (br 157 (k 8 18 0x5492716f30628c35a4229a54457c53aa6514324a88b1344628849511591da5fcc13d4544408a5192424a48358a7212afac227217f30e628c91614d4324bfa8a9089095f3565fd5909d2fe5153d145272c1a3227a232c184f8b313229c62aa626a57cb5ac2968a68c94c4312688a91662a23046197d55c48435b565fca4a4ea18908c50a6564a194b1465f44549685881731460aa614e61ca88a313e18c6599308e5eca986189f182424a884f8c92fa5949ea32265435bc27c4b4609592da325532c21324b4d117d40d8353c29254d270648c554ca2a5a4c55b06b28a35630c9ca3256cc18819832ba4f4a2a5a52d07) (k 8 21 0xa7186254598b15d4c28a507918a26427c6187f30464a5a1869c8818c31461a21461dd9309f1620eca28b52be28d031441bb18a818c35bc750c30c32be2d462a06bd8988a30d9192465a7179356af83d8630a924ccdace1264c4ab94d2be9eac61754b48a93d06314624c969151552ce1544f8c357da309f1264daa624228c4f8c50ac97133669cc11b226c5a8c51964995f09f2422a4608b518a364af84f95f1822d46c8c55bd530d61fd131191b2184118c30f2274ab8a70962924e5451210ce1e49689d084046244548d916a65c9f16607f39629d610bab2ea289625a464359452de2ccc31545e49c95728a29d5917d28a65cb28c31675ec2b44e8b5182234528398b51965393e096184468c540d6b0d906d1e45486489b2be294548d11fc538c51822ca96aa6a185d46ca7a1fc4996703689128a29ca99821922cc618c52a6a8a422754b24e9a889)))
(br 78
(br 154 (br 183 (k 7 11 0x629472c255ca49710c52262e26643e8eaa793b17916b18ab88b18f529e5d4a28d950c53c628d927a50d3b464a5831825c3ba2a244b3077192518870a68912cc5c46286d44c44d5308321d670c91632266c8b695f2925c54550d2f) (br 169 (k 6 11 0x4d94320e25e44ca68872ae2ae5cca786d20e21dd324c1f4218439590f22a49b2be2ccbb0bb10e26c458950e64545452d14653947) (br 162 (k 7 17 0x4bce199320658cb99591922b2e08a923222a664a89592ae51ca592f2349386088d0c21621c428881164688a396112b2865e42898226cc911325e57ca95c459cba8c50c22eabc8ba95f2d65cd5128e226254c104a8b318c56434849684a39792c418c4bd7108d2c441c952a54d14b14620c4d8a92d61825e5430c314626c7f0c529c4990e22a5e4ac95128e52d3b) (k 8 17 0x2ae50ca7947226464464ac8694545552d2ba2ce65c8197725a574899550571764ad4f15d50ca38c62b250cbc919179232565151134b45e4818c1226325510a8ae644ca19570fc44c9792716716668c89a5650c6357c4f4838a72b2524629790fa55457c9796314e5ad4324e4382eca192b4b49e92f0c52be19297977544ac96d28ea68a18b128e29cac91925a9d85a94318a1c49e89e96d1542049114a10e32a6491912f28e52cd90712221f4488b10ea5aaea1753325c4464b12266252b29649c6448994d24e4eca5af212a36489891684a3aba2223d49789793b524b898911325e29cd90952a440c458553255112f2760ea57c5893d25e21c9da3212a0aa588c316e314c94557d)))) (br 147 (k 6 12 0xac91108a947132a48a52a625e4b5112cc548ed1532c26fcae8ca95d50cce8a107d286648ac9da2be2b254c5094952c96a223152b) (k 8 18 0x13b14550ca589b08d2860bc1f84716e1bc4f4589112de51cad86f286608bb54c8a8c513d0652ae324cb112226364628c954c3d9522322be144438b12aa2044c91956428c8ca221622944b8a9324d10a5222454304548b51b28994318a818b49890a2887294a8ab21d46145257512aa68688a93245d4ac8f546432c688c90b1515150d11925343250714a32c5384a9450ea294b30b128a5086c9691ea2b2a2a321322dc508cb1a26742dcc918a8aa761ea5b4b08a1961574ed16d14a2d4224f525e4542c4ac86194b192be8b68a759c5446c8752cc30c599429e88186316d2ba4547d0a70c62ecb3142a48ba94f4642a65c4a796d382574ac9495d452a9a88a5631257ca196d186454538bb1363143b4a6a9229a2c48a8a5182166618a718a818d4989292464584a78528ed644af859a7a3153b3162a65345899529e88a562d226c8c8c914f28e465113452d)))
(br 64 (br 162 (k 8 14 0x8188316f1761326e4af9715b4b30c30a19a230c5d95f2cc64ace16a18a2c4359591da24cb316e8985ac61a9225a29464a42658294768a90c6265510ce152b1a562a2424538a518a2b22b4b112121256c8392b152768c195b0ee27ca186296125e50c4b8a917656d2b3253b0589912a63b4b88a7a429691512149c324569652ae265310cb2a626d2f51c24c2a8872762ec5a92d22a0539662866488713b2c64bc4398a2eca90d14549689786295219c9696ab08cc8b32c24c4a89491a72f24ed2d2b213e5a84593b10e5495a2325c4568b55d535) (br 152 (k 0 0 0x0) (br 169 (k 7 15 0x26a2544388512f12a24c538872d4548a116d28e29c3b90325617525a574ed4842cc539490a91161c4871890ba1c4538ea25a49c8392b2969da6a0a7364a48872762c44ca2a6283187312e22a0bea386284129257d3526c27ca5897ade4acc195b44c27c9d9091da51d073245649a8a716f28e2b24447109f49c3196a2221b4b893b112064bc95d2d25645a96222a1365687d10a424c934425cb993b2fe50c958528ad16a4ac9da0e49cc3) (k 8 20 0x162206a89491ab25a30c4b4b119618a64a4221249d4b2b21524248c8549095942c42ccc316a2dc689ea31e40c599671275249da5a979150791b232ea78a916a4bc8a92b29255c5ac2a8b35444bc5b4ac95725aa1b563aa50ccc915234938a494f1992be4ac9696d12118a59c5a92b286a788a97b256a48c618a1c45a8a2b88649492b2062a423c86725a58d4324e4386aca1a4258caca769a8649732ee1965cd3b13549c5b4b38f52b2524849834bc4c857c83a6a5644ca2aa3852c6c94f2ba959792ce4643648aa5e1b257c43a6a4b511)))) (br 57 (k 8 16 0x27621c3489311a26c3185b87f0fa1043b88d1362849f0a70de5986c91526a0aa4b4bb12e0ea24c1d42e91510e5884d9351b244c498992dc8b11527216e1bca511a14a244a8899086b784a8911150f2244b116e2764c94e1221dc4d88d1da5d96613b2d65c496a4224c8a8ca9150764ed3540cc509f1164b42f8c51832de50c9596e1af29e59c9f1350b88c64a95f25e4d9766485a8a516e2428394f28640c41ca792f5bc3f8931766188a98313e2224eca711510e60cb79272d42945889f1350deb785889729cb309b13e649a22564e45888a9492724244c8d894d20e19c5a92d2c425c4accb13e40cc94ec1620c4338974ac5189b0c62648985647693222a5896619230d034bc32c4592d2e20da18665c65b3219d1513913e5a844c908da32c54446a2a64a6a25a2d4849511395bc5382492125a2425288d1929a87f34545) (k 8 17 0x2920c4658991212569d890a8e2922a4af9030cb29220c959a22724bca48aeaf229662a761a249c9795d276a3aca182324978a9a761327249c861d431864e53b4ac314b192d16230d0353451c4a89322630ca994b09c8592c6468a516a1a4304a9192a184598a10629d311631764b4368c112b34e55c618618bb16234539234528c51432562ec60992438b38cb2865e45d8c52a218a29c5d8b1484ba9390cb1a12ea59c909d51623d5190b12a64ac62a7229cc125aa68968a312e0ee9094b4ed350c91462944c8a19092925344acc91324f84c93940ced)))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1 (Nat.shiftLeft 1 131), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2) :=
(br 144
(br 148 (k 8 18 0x51c2991326611e2ac4485d8a717c198478ab24cc385d8cb425930af28e19228c5584f1ea2ed4328a4ac84afa28a192478f518a2aca10cb11a50c2e86d12b26650c4fc4991a0f24fcb109b1265d98a2243149f95227e4b44b4c52fa174584ac95d21225c968a3214c915f187574be8713123d4a12041d4448af10a29c21c4985d1961962fc478550b24fc8d2a42bc3a99213914726654d551b43a96268844c999533045485586d28e57caeafa6a41ac3e8810b13445da8a214224588a91921c425c38947266beaaa06d10a6086081b43ea861c4af85d2124aca9102be9a90cc61c4787108d196a28448711761e4851ea50850cc7aaa16229cc7a6a11a4d4589a21ec7a8ea4f8a293d05518a1fcc889b13e2345588151c4249f93d2ba305370a718a28c5ec5197e32c4f0c10c1152628ca30c3156d16d2d2554278b7a6e64ca7a261ea5b4af9451ab44cbd88309715e6193f4ac8b) (br 142 (k 8 18 0xc395152c60d472924542e23d543226968628bc8c951c89a6a286564a48c508108115e194a536427c238bf0bb2863146529a548819131462bca19a213d50cc992b22630c3e88d305450ea14626a5149697e27c26c4089513e14e27c549823142444b4812be61a864782f88b18222424c5d94318628c6304d8bb294548a757c17e315550c14f4519351d53709a9225b41f41f93728e26a4888221c478a709f2e61f4bb1022545289f96b10640cbf12e1223049a98626cab) (br 163 (k 7 12 0x5c46c8a90a93045f8c91350c61ecc308188b152b894620626a18a4d464abe288254c317e306514a318319250ca918c3242c49aaa63a9022ba214609492be5849e88193928a1d4a9a6a3294d0912b211a22cb126a26a6883188b2062a41649f8a94d4c1054d3927a4dcaaa6a534544ac95f26a2397e26cab) (k 8 16 0xb6a864fc464648711446ac6ad4f2de234bd92d2a24fd5f0c927e69c4f8cb2065448990e10318a344304af903124b3a860712aa305712b22eaa6a660d65ecb38b3b0e66466cc152c5aca594d34e59cafaa222c324af94d0912e257c4f96b18915e57ca689210e18c5f50c17cb596f12d534a8a66b091e196314608bf13e15c184549510eaca8c396f57c30c5489b0c118629cbc959655431732be29e50c814fc9989c8c31920c2244ae8e6a6aa6182664b897930e57cac8be94b29a24cc395f54ca78468af0d24e4528a91a21522be2c45491a60a8623231e5bd43146564a9a7ea28a99432f653c9e89f943464aa8184a50c503514e369152c45445285dac22bcc913d35e2bc1d4a730454ae211a4f4529bf32e54c5484984b29c53cc317650d5f4dc18cb989f1521c44783186915220c479592341f4458131623a8234750d2564589a2254408a50812e614654caaa7e11e9b97e1822949c88b30cab))))
(br 104
(br 140 (k 8 17 0xa19812d64ccab8479814e48a88aa2604f14e654ab89d50c89afa4b43045486127212644c2a49d25a454999622054514313f2869c9335041d49a94d1b21629c92d4445e4c19350c950ca097d2268e89a8a094d274ac91d13f2862c640d67272504ac85f90327e564a71414cd454ec4543c8a1a820fa6489a9821922ac58ab20fa2bc3b91d15a3051308110a5ec9c89a96b2f64ec8f2665fa6e25a53419565162182644ab88d1622a49f9594d415e305350de2045f849935226c88b494326aac94951529) (br 138 (k 6 11 0x25651489896a824e49b88e99225654c4ac9c9535447f26612d15e5d42b4488a732c5585186b2fd4916a2762ac104b515a226489454e42f223d6f1412be1644795154c2fd3732535) (br 136 (k 6 12 0x608a599314e9691d11e2ac9c9290c2abe3d4aa91d2345a86498927e30494949129156554478a54e45b44797914a204558b51932264fd294b535) (k 8 17 0x1465d43c9572b23254315914652d3f04c95551c9f9350c12acb0a5a2961924d453a5a06d2ac408d95f464cb190314e50d454ec2062a4b187d26a50d454ac234a58ab17512a1e44996a3245544d48f2fd3725215650cb394511e13f57c5197b286325371434b428c558a39832761944dcaf9455c44ec35a7e5fa52848b12662da2049c94116a4dc9a95f1932a24dd3309c8c128a9a94d0c11fd2d23a0fe234a595f0a58af4acb795b2ae23494894a66c58d61522bc648c116a2524b51d07529a5bcb88a78752fa30457a6657c9b94b2a608152c28c43aa6cea6a3e89c9530a932c578a2a5a5bc998958cb2660fe2a4c19335844e57d2a6a08b08c91822bcb7a3ab38968b116a4e4999692522345dcc188d1cc5a4e1873252418c189a8c128a419372bc2b48e8b525229a4a4318be92914c41b1e5195350d13))))
(br 129 (br 98 (k 7 14 0x324578b12e254c9b92d0c92aa4e496a8e2f24ecc4854c5aabe9c84e9929a89693f28627e50c54abe2b24b454ae225a3a85349a959584264b28a6ace5654512d15b182ac8a94dd3b464a58ed1352865644ec458650e624ca58b514a2a54515e14e514a19592de47a3a0c64ac4d88b2a63b48e825d3523a23a4b49c89693923a3a8ca60c4e95e28513) (br 97 (k 7 15 0x21ca89333165544eca392b0810fa1d4ac8c915446a6a1474d4c497b2a228e9689a84a8bf16a544b3ac295a224244b42a2234578ab584a2a762da57c9aa568e8319570ee4f488855a6a2f22043e96715612a654c28af13a14cd19332b62b69aac226a264998d95153b0a332e674d78930932b228cad93d2bea093b4dd19) (br 100 (k 7 15 0x27e4d45487d1622ba454294548b1222454454468a92322c4af0af1065548997e9988a8af13e1f4a4935286958aa94d12a3524cca8a6a55c574a69412b28c85f8852aa254588774445550958426a57460cbf29a99ade4e8588a907715a898a52965640fa2854f2f64ac448cd8589130da66c959155d4a393b2963295e25a45428cc58c5a2a4ac6b2aa26cbf4dc44d53) (k 8 19 0x28225a2acb28632829d88d13256411a9a8994cc1629a8af16a2644a92d27e888a92122f226a52ccb96d2c26acaa9832b6968478a69830c639a668989696128a14e1ad4d17922a59d590611594f413216d7d0de565370a90de9ca822766bc0d61d4ad0f22a458af29a89a8912262c25352d2a24e46ca228c8538810a61ac5e5451551352cea2a7e1361944092d32e89a3a26622a474b993f60c0fe60d6123a5b4a888ea8a2a56726e9583a89d25a4dc21c4e8bf13e286558ab93925a244b12b213a24c3587d17e4e48d03e92d26e6049e9594d53b4644c90925609516a4f8a709d2da2be2353510eb792d15d13d2929a95f2ca4e45952d29655a2251c50c8994b12626a52d6f1832aa2fc438a72ad1d2a66087b)))) (br 84 (k 8 17 0xbc87d2863d45f8b58771da5749b93d0bf1da534ae93d4a49c8a69455242549e8a3352314658bf1292da6093b12913d5753309511a28c28cbf0c51022fc51ace0f6504518775d5450ab1461465fa729aa321ea2d45594308729629d450bf1263253716730652c5588312651d3d25228a58c554a1a6e31418ca3a7629217c9ea529f84988d1465449d93f2c2182314c99432ea146a5a8a9aa3a12a173286a29024a49ba5615a1545f88113e54424cb79514748c89b9432a652ca8abe4e418c99951192a68aa9612a24649c89d2a6438658c52a650c5553316a4e52909c99b56c2b9832662524e4a587f37e6acc193332c5ecaf09b9332aec99390af13e4e48b1f43243e8ad1622d4a98c193332c314af59c3244e9370cb204a14ad13) (br 79 (k 8 18 0x13925a28a998932e64f4274478ab27a468751452b25f4a894b1454cc9c87544c889531532b622cac8ab1264ec2748314e4f5290898735145594747424c9993d1594ecc5875132444a39092a627a2c4c58771122852905395651c50d291268ea7e266544a394523a1cc4e48891d59c4a4389452844fcb39612ea5449694b356a1a5628a2846097d11e54cd912b12d306564998b12ea545192121824ad130b10f24746c90910a408528a32ba5448f04188f454a58a593311a11cc587d2a22263056114250d2b23a4257d0b10fe24ca39332564249faa61422ba9995513f2764f4a4a5a4252932415a5851518252c4ed2d23222a2264649d182475451130fa59ca59112a226644ca2a5a244a99022262721f47905d0ca1d43c88d27a60a5211a26ca89090b98d64f4c1a324753f0318ad2c42945917625257c4d8bb1063e8a14accb) (k 8 14 0x14b14a2446093d22227a4ec5f8b54542fc8e8a291316211499a2aac857c9d2ba2ac8a82c88f3325f8438a70ba628cc8bb2861b46292d2c42ce44c9da2a2c49109315a2de3a89e9624444ec899672fa644cc832999226248579955748d30519065266544544338791466742ec3cace16262a2a18627e51995113222275614b42fc2ed112261868e9826482fcc91624cc564b29511533253b0ab95f5643e9494d45644c89a96a122528c90b50bf26460a8a2ea58c618af4dd1d09b13a26a5787d14225d130bf186524999350c31364d430c7d0c326a40ac210e29c5089718626d534442be314df8cb2c413a589374ec30c9d95f1ab28a9c9494d414a4d4538618992056115e30451c9a939182a985088513a2fd2944414e2946589b26a31460a8a1821f5370a74a51d1bf066294509ab0950e65f8ad15e1ad1322d2b))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).1 (Nat.shiftLeft 1 129), (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).2) :=
(br 98
(br 140 (k 8 15 0x11a25c3046488b2bc5483f8af12e26cb10c10caa6e23ca296217e6aca918c3242bc3335231c5f8a21b24e4909451211862fcc908b0e614c479620c2644baaaea68408691620a918c2883513ab098929ab8855ca697532a4853725a3a88a9450c112a5f939242272484a715e10a274a2a9a122484a696715e618a913708f4d44097d22a5949c92d07d13f2cc8a86d11aa29622d64e48a83589512e378a289d182ac8a2965204990970ee64a7625a5646096f1b21325646ca8a0d951450c9d92d28a4794e22623ca91132865786513325a24c3d93531d1d) (br 137 (k 8 13 0x1822a4868a516f192484a28a921a5789b8c18730ae958c193624cb315317132e1fca897e4ac14ab49891921925e4994b44689994f16217e25440899325151530c72da514ac8b21b42c4a29652a5394bc564c48c91534e4244a694a11e5a8418a52a414cae8548950a2ba87518212e2a4528c1184274a284e99243451539234af0a91222c44dc9c91a1524e497a5626c499660a21d4488529391524998e9a8528ab9552ce534b308d2bc4c44d93528a59c8f09b05d29419c3c8c106a4c98e2621acd59832de24c9aa1a50d1d) (br 134 (k 7 17 0x1ac4887912a12a528c30612ba31c4889b0b528a364c32d22d23644a88528a3b48d1452954714d37a5144dc598753645a85f94d4e4ba8a94d4694d89432d2584a686344a9325a4a910a18651c51cb396930e538a93645a85f8d90a95a4a5a8a2d655c2fc3bb72654b894d3025a449a622869aa3a1224e440879152294514b495911a1d4619391b24c54d02528a30c529891b22a498a3a24d2102897508d4dca3a6a484a9a2a26a4852d) (br 142 (k 8 16 0xfc4bc4a932276264a709712629cb508516a484a91632764cc9697f1365cc25e5f95729627e4b57f1365cd4909909929c29ca914a2d52b0b3132584188a516a26d431210aa364264a708b12a2fc9f92d29430cac89313629c5f8d92d4730a50ee214468b50a532252ca192129c618ca11a24c528a92922d4af51420c4cccb9772fe5bca58571dca382e92e2962d4a193626620c4d97e0991cc3d83b8bf26ca194a26655ca595f0ea534a493128e4998e11a2a452957106077584ab96629c14a096598a759d3b13650c8f) (br 159 (k 0 0 0x0) (br 138 (k 7 12 0xa293926654ca38408772625c44a85149d2d450a5e28a25e54c9d90227253c8f0631364bc2887311e4ec5245a932b896211a2a64aca49372c40d4538710d92346ac46962b88cf95925654ca79374ed3514727624c4b8a108528e644c19712762764dc3694725e4e95e264c9) (k 8 18 0x851262a57109326a53c5fabe08b2c42c4c314a4b53b13b14a2c43a89997e30c234116ba87925a5884d9920ee26c26c41a9e9a88e2e24c4a285532a3642c464a6a1dab086490a1c4311591920ea4ed35174810752e22949d81fca785314a5898620c498970ed2e21d425c5294525a9d850c9d89b4dca29394d4b31422da4b44094514a2722c535126538e62725142fc548a53243642a44d88b15e50d5f1372869da6a328c592f2fe59c4d858a865cc2845392d1620392a4539391624b4655154d15318650ca29390a111a2a46749c8a996f5743c93725a514b108d08629ca19530532a65bca1a9e5154d15328a50c9b94a9d8549752a650c9993916105a18ca985f93714ed3a9e9a91e0fe25c4d85d0b22ea9c8a79392e25485985926e1d43c8598a92942cd3524cc7)))))))
(br 97
(br 140 (k 8 14 0x22a1d49a8d795b28211c47abe1325244747528ab388e9d302f1d4db9451112aead97e0eea782c2bc95756c114998af1622543a8ab59c69c9c82b88b55cc397706ca8a1d44eace59859cbf0ee1022b6d78532ce2ce5fac2a7a762be11e3f86b14d146564930bbaea5649eab613a122274a2a661225885e4c5aee5d4ac973366518d89354f5411592c257d3b4dc2749b95b12a59cab8a289d0fa2248704089d192234ab90e4d4ad13528a13c2c88b26e5781e42543f91d122568af59cbf14d2761320ce15c9d15e25ccb8c757c4cc4b88b0995143aace27659cd397b2be4ccdf9974dcb329e0ba3246394516625c3e94f1dd2b) (br 63 (k 7 14 0x2be4548711526e274ad21a0a513ab384e8a290d24227488aa231627486abe4c52b02328a484dd91109d1ac15a358592629591526a978a09310a5484868359212564353529a9b97e0fa5448689911d18e568a68b3a5e5b4a31dc62c9089a92114a3b4ac90921a4e4a6a6e5fc8f) (k 8 16 0x27a2844888f2945b4a7aaa10228a9984a96128ab993b06b26652cb997f2765f92b4749b8a38af12221c5293711e868a284894a2246c8c112b1825151d484514568771022742b49e8775ccad90d06b0674eca785986b0c619c3787715e9995b21a5f84b86c9212da1b457a8a4442842cd1114a4e8ad8b30d657c8e80fa8e86a5622254c3594f2b613317e9086b2fe4244cc4ccb34753b23c2aa4eca3a422428a93313b28e11c5789594706e14c238af1668a90d11e5355f4dc8d0790fa21c478810ea3646484793b05765ca38de88f276a7898a56318d78c90fa468978be93116695a222ee11e318ab28e4eca59592a626e2becb9ab1264cc23c998c11dc57cb793b2665fa9e2c21dc51ca7a66b9a4229e2fc4553725a868598d9262434ac99717e1025142f86b0ea28a51d2b5cc3b88f47535)))
(br 100
(br 87 (k 8 12 0x3089911a2fc4d8bf86317e2c4a913b2624650905705e51c418979261ad2106116b25e5449911a2c51504726653c2f8518930fa11c6b1124ac28c3597e26a51c51c3aa422a4459360d611c68915112504958319352fc574dc4bc518872a24ac0c226c9a8a35154121206d2fea78a793e2252d1452860b12b2a187d4d45449990925a17c3da768c89d88d28e4bc4bc2ca6a322224a792b26a4d8a14545f4a896f22a5542fc5515526a468c093525a44ca8a320fa4b4a795522a22a4bc969a22849b4449d) (br 95 (k 8 17 0x11923a2644cc9791d1465484646092a2a4b1073222474a508d0fe4bca495123a2c44189913b2423b48e95213a16c4387329421c4548892d274a988108b1cc56ca326623ace26c274ad888a7e4bc4ec5ec3f9933165e4ada3226d3726a2664ec4693503a8854dcb29152ae56c998a29654ec9aa322ca15129232a8a4d463a3a5684388d2f628a3f9351352b44549787910203e204328c6232bc936484b11ac4bc9d9112424248e89912125a2764e91d5b4bd88892d2b6475350468d12746382a9090c21c44286a1fc4d94a25e28c4d88b23a42490952aa89d8a695722a9a83f9325b44283888999118e3048ea6a5684583c9352224d8ad2c418c4c88724231c8e9092a531) (k 8 20 0x9a854c5092f2049b23a2944643191d1fc284a189b0fe4389707f0da1e424c851151091324ec811940d65fcab94f44c3f9790ee4549d27c26c4089912a21c544a694522a1dc9595726226ca79370359369784387925a9aa260c621c4d4af87f25627c4a9831ac50c8993126d1d03f13e1dc408991361364a83b90e8c98e1321ec1f83d8ed0fe26250c90a3a2748c91312a4d8a8833132254989371362849312b28625626c0507b0ae1fc5d106438328a19530ca4d8771260c6194a9877126a584189344c0ee9992b2ae52c848792749f0830fe0c24d8993064ec1540bc9b1424083b89b09b4649093b4dca32a422ca78a7937484888a1a322a42245088b0d62a44e89b44c5148a87925a584909692220da1e49088b22a332aba2622a194a28a92224d93e5884e8a11521ec3985092d1322748891d2321ac9303592d2fe4651311a62c3b95521244444c258870c652c548a12226395327cc1)))
(br 96
(br 136 (k 7 12 0x9895111e17e6c939063a262746c92b18c2742cc57a5e06d28e4cc9a9568e92b2344f45897511a26421cc587d2ce6956f25a04c94f26a57d6f4cc9693923c27cc715129e27a1743690a1662fd351672fe5cc24ca786562d3f2ad19) (br 140 (k 8 13 0x24ca68ab09f26e2ad4313d242604ac8598ab17c8f0af10e2a4558fa26e55c1aca68872da5241d0ab12629d931592f22f21f49d1564588f2c41eca694f0b127423ca19811222fcab13d2ae56ca78c093a2ad7d0b111a2ba3e8ab122604aba6e3a8428ab13a5944fc9093926656d350ca9212da4f5351d44d4ab86f1690deb78b494d25a9b8ac8752ac4e96232a594969329d8899592ce10a2a4a492d26ab08c596717e2a4498b31326393f0b311a584a199917d09624c7515914e2fd352ad1d) (br 142 (k 7 18 0x4d4438910752ce4289088525e24c2648d1525984284b15227e9a97e29c0d22cc4f8512ae2653314e524bf82586f14e9d92d26a09913e55d3327629d4313327650c9a8ac89929a52c52444ced50d5f1492aa544acaceb789d96f14e2fcbf9332ac8f0a485d28e568ab1222e20ba17c8513210e20c3d889254a90ad13e2ac498754d4c7) (k 8 16 0x9794d2a21332f2b08c72a623454c638ab14e0e62c455a9e4f54315310e18e29d335cc584a197931214e548751b29ba6a30a27a2965844995353cb9a6a4bca38364548a70a92c53525a4f53718e4a8979af25629c51c088ab2c25b42e9521564eca3b0a2ba5348d12a4286c85f86b5344484e53518e4dc755542aa5487313a194a88364aca422b23656109f2b224c598910f64ac9693a25aa989c9792aa2dea183d8612de1d4af09d08f2de4cc579625fa9e11624ca687b0c22344acbc8a92cc3a8d908f1165fa6e9a8468992124b424c398b14dc274b598309626e3b8671322a4438832fc1ac3296f2bd2f09f08e1543895931d13))))
(br 104
(br 90 (k 6 14 0x8f21a2ac1ac4bc9311e4b455855af6888a287d11e5889591321a474be92d29428c9d8b30f24ac358958c629c4d896a1a2c4364ac8a50b357d1350c4348993b17515624c639132d24e45d0f22c4a9) (br 88 (k 7 15 0x9c9192e20ca54d111412b25244c98112a124ba91114a4e88887f0ea1544e8f228a2ac3e94712625c8985589309d0e63587d11e4d8be83c92d594655414651505519527a1754112613a899520de1f4458a296d25eac92d0f245521) (br 99 (k 7 15 0x9b95513650cac94d2124349084d97f27a2fd1d11d2322142a87129a2745fc2192d0f22144e9325985588994311e5ac1fcab474274992b40fc3186f2aa21c2a8690f608a2144a9552661743c92b21a51c8e9325482a9430fe26c166154959332a43f89b50450c9c92d434a3853d472724b42cca3ab29084f4a392128a0c44b8552a4484c39810624885fa124b51d2944644d88c96629511) (k 8 16 0x22a4bc5184e945286a09590a32b28c88510d23a5485199b0ea4bc9b0ad13a564474b094515a2144789d26c4ccaf9572724f48ea3223a549261522321cc4790a10a2b44e8ea55444c9910d1321cc488751028e91a2ae5bc4e93910213629a54a8211e364488a947428d0d09693943459c278a32664792f12f2769ba42528bd8752724544bc9d14a234479194442a49784744688b2942486d1b25d44b94522a2a5212ac424a28d914526459c5286b484aa88122a29a1324b4a6966484359154bc4349685192b0ce1a45d2b21152ac8988686cab24c89992b21a489022a24f4a692d1121d44d87f21a52a8222a264598528a71b226435a8a1023169f840a6652c9d8b32fe14a2a49f8815ccab06b11a57c2b8578a51529991e2965f42954d2c2564a085494151490a1a8e88a91312a12f0ea4e49691515623c9912a2949b12f2aa4cc4289d14a4748d0d911a4ac4c91d2724b519444bf))))
(br 99 (br 84 (k 8 15 0x772be20c5584726626208e2b52f29615651cbe8769412aea8a7a28e4c57f50c4c44096f16660c9997f2fc57cb387b13e0b44182c857106438a289f0ca2d43c93205a17eaf9671570f61dcb388321c1945a94128e254474544a5a8251dcb2644fa1a9584989f0d21672ae4ac8e8832ee4389f20414c9589b2665cc26c9a8332564394a1264c4a1898aae5dca79372a62868482189d10a594a18c49a126e0eca186f2a2a69554bc1e51d265131a729e26c5f95127251c12a3c8655892e2a885288f1062cc1098317e84a3a17e23c4f88706a25e389391370891543c893254286849472a2a28599870be429da08e2cca38ab1451122951d2041ec2f98709226e44c768af922a8a6a9082288717e2144ac439024f4306be86f0950aa1e5331434f449a3a23a1544989d4d519) (br 140 (k 6 10 0x13226a26e4a97f29a4f4a195621c4f85593706510e1749927a099b4e40889474a68488ab13a1dc3093d4d4ad) (k 8 17 0x910f22721e4489260f224c4889d264244398891022743186b1065f89f0bf1065584c84514a2447695a2225449896f2424742fc2382f2f61ac6bc9307d1025e4a39310792621f49353d2f0b30d64c44bc5a86b2de8990d25a25a434a51da28e285214dc27c1849906b25e4385085f0e6224238770d627c2842f90e0e61424389f08ecd83613e2943a86b10e1f4988f6959361323b4a388f13e2944555f26e14a5048a9472564749b04789b1322049794a5f8408a50ad23a204988a54cca59732fe26c4842749b4dc509563f89892d27a53c2cc4d95307f29443a5e434559471da28a2145993116a0aa2d4598a50d44c57f27a8e8a087f23a958408b32561e4489130a623c1c43f94227d2150c21c4f91d15a2962b54915615a8a92116a57421cb18a51662be3394d1560c456a7214a16a14aac9211e45685291d15a1a4a28ba8bf4554920535))) (br 82 (k 8 15 0x5594d14e4ec5187313710a2057912f26e4acb312f112aa815d3b1752048f0ed0754d420ca917d16a264a690925a2122c45489915aa280d94129a4cd372cc28c4d49692f274424448e6aa89096f26e12ca992d10e26a3a91e898a896727612a2041fca92ac2a44c8a89551fc5a93514ea2a3a0f22444693913925abc84489912aaa8418772262548f1668882cc548ae59c20ca70961fc29c3f8852822d4a28549454d484a3a2724dd2111326e2824d9354b50d) (br 88 (k 8 16 0xac8910de2043a96d0af27627654a8a2e62a42394f2729a8164aca5e4ac4e4a294f0ab15e15659abe2725145644c93957d3b234504a988f2624d82c9592764bc4ac9799d4e5354542da4845485787527215d352664785e49ca6a26c264a92cc2a49b9354c5131212725645bc9b99d2ae4e51511513a2a457a8a26e2764ac9e96b0963989b1561221ac4d88b1750e60c4b2a6e44c4cd4f23cbca6a2b62a43f88a96129a1d5951991529ea828c8ba88d16d27e9a8af94f266504b489929226c55c4696525e53cb397d4ac989354542ac4d58132a4c52d0912622ac59a7212a2729a8992d511) (br 90 (k 5 6 0x22656c1d49b15223a0c2358adaf613656c519524cc99) (br 86 (k 7 17 0x16512a4d4598311121661b41a90912a215450359492f24d545132329310b32924c49a95605e1529993523c2543a8870912ac23c25ad627408a4b4a894927e5e4a712a1fc448750850eaa090225a55c9f85995b0d69b93329e4ad3546422c1384b146132274b310e23a3b49aa62898979312a22826851d12f2562764cc4892f2ac9c8408b326e4bc8d4d515) (k 8 18 0x2b61fc234aa9222544bc988650ae254ab2664ac1fc4a94e156254389660a74ac9daf623a4ec9b92f21a0ab26c1a966af8a89152aa0f243410871222214811352aa43445883119276539b2424768af8ed224444ab94d27645446476a5a4d45790e13d26aa888125a12d1128886c98128a4ecb699714e4cd354644644693508129e4d52f26e1d49da2a4244550d1da558a693b2660ea2448990910e3f8448e215e1c4438810feaf8a088910210a88a324c93a0fe26a12d4513a25e474c184b1065ac4d44584b57c3f0da9712a67684790d2569a83f9023185191d116146538632669d84d94b10654c4ac9aa7e09b0a6538830ae4088995f25e5544693d2764248c93527415c9d91e4389f84b0ae3b415d3b26a1025cd3308e8814d476a424349b82049b90a4d44aa325589593112f13aa68ed0952628693b07f14e06c1fc57d4513323c5d08528a2540fc4a87f22652c42a6286a3a33e53519264a9)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 238 (Nat.lor ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).2 (Nat.shiftLeft 1 129)).1 (Nat.shiftLeft 1 137), ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).2 (Nat.shiftLeft 1 129)).2) :=
(br 134
(br 95 (k 8 16 0xd25c49ca5a3b48a9451410ba5644e4be9512944555f4ac4445294549c8e8a689918b2e68e92917b18e63ca991125a4e42dc468a58af2722a4c54a55704f26e32c398b7166af8949531111325349494608d0aa3184c8a528caf53c1524252910e2944694d07b15e20c5495f11a4a52b23ac18ae152264a594d252544a9939222252455350b523a444264949529889b85789914a0ea4d4439512c2252a9abe0ee1cc5289a88d22a59a6ecd82084d25228c1d87b26a1dc549536dc5ac639062b89c81a8a326247463a6e2524e5531212725285eb78bb96b23a29a4d49484b234264a30c529a0be12ca91325b8e7815272534a514d14d4dca285285313a26d4b076a6a4a42243d84b0e63144c8952dc4b4a565c4d49489b94a20d6f57c52c2a4ca9972729a8b695526257d2949c7f) (br 101 (k 7 17 0x9d2722d46291d0a998921222c4f8a30864d9512862cd311512525ad2d1294ac5cc9a92b12125a50cb794a23a4a4689852c25149692b2d44849682652d2426892b11e59abe2624ac3193511523a2a49892b2d42342a43faa650c9598ab389a92911628c4386b0fe57d27) (br 104 (k 7 17 0x4a49084c8af12e11ca98ae23465c9488d13e22c0dab65fc234234949835fc9a8d62da4d44884f12d5fc27d5324c294a29510aa4ac5488d22a1d4a691d252ab89c9512865152709925229a2045449a91511a2957128a4984d44328ab7a6e13249c948848a91151112749912e1ac584ad96d1524d4932ccc709309713a2bc60c3c92927c4d48a91d24c7528a26a2525149f0c624c8112726a514498590a21d496939294b5) (k 8 17 0x959b13121d45a8312a22642d44e86c9755c535034a5a25a9092b4a450c9b9574745044e97529a2ce4695724e1b21e49388112e3283593614c8b13524e234529532d21d44c8ed29a284950792821a48a9390ed0da254a109ba3a55cba9393643b41a87690e08b2ce4394a5495e129242b79310ce0ce4995b0d6282474b48b7272296949151691435044b8d914a96aae03e1b4769bf28a5c4b782d9991221bc5781f0ce5bd974dc2a44095326a2952714132e60c56d4d2ea2a6ab8af9532ae0de3886b4dc93a565980d42ce958a12724dca513913a2242b884939265291394448e96e4d44e49584994a4dc35826c4c97b16e9593124e888b194b24e2dc889871122652923a4d4b512b11149c9b8888c509518a4d52726e5b84d52707e5bc9b94a16b23a5b8912a23149a9572c24996605a1748499513e2dc9a8a292133e4a44b9891451a51d084a524ac8e93212721c49c9916e52952638a3))))
(br 144
(br 142 (k 8 14 0x5495114a5b4969c126a314988b096f09214a2cd7d0a51a23a8b750c2944f84f8920d625c2fc81584304cc92d2d294a6618a3d4b09312a29583d4c1ac25146c85b8a914634235a6a5bc988b08a29615c4d394d2de4c54b159159152a6931296958358811a2306b78b705d1922b23244f8a21d4c74cd670930bf16e31ca91022b250cc50c518228c5112b1164f42cc9e899b2e2fda72f6af82fcbcaaa624b493d0c517e31c95a963a89e8bd95f554b09434a537) (br 148 (k 8 16 0xc12f258431d552b20ca23c418af2c2c38a6943296152769832b218a31c810b110964ca985789f182d485eb78448b10cb18a31ca91062fc2564595e1962fcb79462b8658c7075304508638a91622855514b14b2f65354526a5642a5393149315929665cb497713525a5a54d14d1a4769712c215e305434cc52c958a7953312554ac96927a608c29554245552d0d116e1521a254c96a9a648688a93126085998aa18c38b736e1cc52ce097924c5989588b0b71acc2b7e554c1afe30a5e4714bca6a25a234b7933162aa92b5855f15507f0d65bc7b17d2f25bc651551ea2bc999592fa24ccc8b14e49a8af8652aaa18428891ea5556106b2725a4af9614ad371371ea314bc9592da296b09392862a6584a18518c518e2bb2e3321949a93d2c25b4554b098750c50cae8d653dab1432ee4f4a789e99929e314b0abec18aa9392861da4d5994cd27) (br 154 (k 8 16 0x6288f28654c408490c2304344608a9a86124b5af22d650c25460aa649cd913d16f1b24555d2da5f51919b09f19213c6388114acc8628c115e3d86c8811928a8aa96732636e64d371672de4cc4cd4f5d42ce4cca796f5dd43296318aa94b28629e3143888d16216260a6e2f2638eab889104f2da5645b57112218a454304588c569d5316b2a25c4a1a9622a584d589f34e52cdf86b49c8716b2c22c2a188f27a52c9b8608caad62daa28a195128aa584593d2e61ea3454354cb08459512e69bade14313e5bc5494b304ba8ca8a2a9e5bd6119f0fe5bd3727a352704bc8d92e669d5365c5aca58c12ea4dcdf92613e324288bf1671662fcac95124e4549688d204644579a72ea362249615bd3357c50cb391904baaa22cb5a9e27a4cc658bf19254496ac22be2ea544ae92d1cd530b10fa5b454c58a72564372609751752621688c8930fe479512a453c61514314465432962e6314479432aa4b54f31d4d) (k 6 10 0x5d44f89509513ed494f15f25a2550914a5a4232585432a62a6b389993d53c8f12b29e25a52ca7a122cc528b12b22a545))))
(br 104
(br 179
(br 155 (k 6 17 0x14a2d42d4ae848902274b31463b8ac95d2ca2a4468b123a4d4b894d31a2f8d58b50ca22c2795e16a2cc6388b15eb782f8a31fc2bc9c9512869995f) (br 99 (k 7 16 0x318439451928e88112f1c43a84088b2322321dc608912964394d0ea4e53508729a3f89a8751021c44b860c9996927c48807c3c8853243a92e3581189913e41a8613a2e2535191111c40e48e85d12613a8c911264238552cc2744289f12e22c438930fe5283891126a5a8a696b06112611c2f9922941745285f21c2744cc8c9392a69791d264a9) (br 87 (k 6 14 0x28c4c8930a34d460cbf84717c418a512d25e13e498b312b0c224c3c87b14629a418498be1d428cb14d421c3d94a0f2324ae9194449d) (k 8 20 0x1164648a93312a2043c93a424608968c90b22643c9152725882c88128a4e4b50568870ea2344c8a52224e8731022665a8ee2d21dc4088d126126548c12221cc8309954c574458a294326a9693922a0fe2044d49d0792724248e8850272a64ba8622cad18227250cb507f1261264cc9d2a4cb1a123a20c2a8a50970fe24452a9a21c549390e622a26a1e4248550da4e48a87310225c6b2c42744995b1965a9462a60ea5344f8239334d4b10998b89812bab694b0f2245352344c86c9592ae5048ca220ee1844988b2945648e85516a2945149587510a1246c9512ca55c8e96f2224bd1916f05b25ca986350c4748d07914622c4b89f09757cb788a96f1d4a9a6a40809c219ab2c24d45f32e25c5443093908d15f13e9a89951533096a825349c93512ea18a1ade2225bd531ccb3))))
(br 161 (k 8 20 0x51463d2d26623a63c529412c24cd5f159192204b2a5e4dc13225452a3a3d4a69192ae52c3047aa52132304528791b2199415f421c3194d26e2fa61cb799712d55d1d1371eaa0aa22124a46c8c11d452c3f93313715f5146c98110e258bb94f26e52c331812e23046388729a4dc9488c89d2c663c6c899a9e56cb793725e5ac6489494f5b5455f45bc6394d2964a49b8ea4e53512d2662a2938b12d65849b95f0c138a5345653327226e96a6aae8cb94d2de4dca097d26a4a553) (br 89 (br 155 (k 6 14 0xc985129a49d6b12f256534a992955c59446abe3324a49695f122454a08948b15748e8a894b00e1bcac94d2529a88492912911a2a40dacab892627a544ac94d2525749a89a886b784643b88513223449ae24ad33) (br 147 (k 6 13 0x18c3a95f08105a654b287516a56d2913916a88852d412b65152b25e2b615c3589f0ea2da56d2918e9a8ab965272444ac8ab9165445aca895914a1d4889350711221dc5149c95722ca8b062b8a298b56d53) (k 8 17 0x18e6248c95112d282454a29512b24988c95112e24d3312d266564464510ea5456b15914a5e4a69615bc2c48488a92d5955b12d1090812349cafa14d31c40aa2a98289af22a4f4ac96b2de56c6395115b2de654639391d4a988c92d5353506f18e54c2b9bf2f61ac454a88c714a2344095356d2b16b3065444654114518ea694b15122a998468a912d266a5aba2b22645891522231c408b6a522da4a44585730696aa6102514cb8c72a2464548c495129a1455326695aae27a1d4a08a09452a29989993d2820cc4991d25a5454b13d282464b794d28a2a4ac8a09150ea2348893d14128a40a5e27a1ad4b2529a8a297927a544be94b5744bc9a8c195b316b083587a95d4cc458a92ae94a5625212e2b88b2b625a05c4f82f06e15c9354d5f))) (br 62 (k 8 14 0x979632de5f4459291192be4dc57d2d53449c9b92952c2bc648a518e2a4518d69cb0fc40a9e1322946089988b1b2548a307915258ae216a2a4d68251752962bc999272be9a89696f2c2534428d927226a5a8c14455d09f14631c6089c9155f5530432e65a48484c91d25e638458a904e8f24545495727cb11460f24746c8a92d422c4998209b1922944cca593e2d49d2bd9d12f0aba564cd4d0cb87f4acb8a960b12342f8a924ea98458a918e54c5184908b26631c5f4dd8b) (k 7 14 0x504ac8129595144dc4248e8d95444592d2944b48e9ea29a3a91511513916a3054515f2d6092c494d1829b88898910294a6a16a564534c788724e5c4afa6a18e88aba28251457d3513e26e15c9a95f4a45290922a25e4e4a6935545530a0a6a5c428c6d2721e4474999292be2964cc9a95f574b507130427c979832f65ccad94b2ae17cbf95e25e55cb78a58a32de4bc638af71c60cad8cb2ae5bc27c5a8c115a4ac51a4ebf8959272e24bc5f62c6b)))))
(br 99
(br 154 (k 8 21 0xc109d27a18423c4a95109e4b4c10550e24c41a96b454c90a518a2744f8ad1962a42f854a964645646ad5b22254d2b0ad0d61062b418cdf8b51ad671152324e4b195511956cbf4bc4aca582989c90622d5b0d6938548b50b52a6968a28a94bc5ac6492f2ee16aad86b49cb785f91918a2d515654870632a2514b086125e1c451496a8626c4b4a296f22a26c8f1154c44b48895113308e5e498a2a304b717e294274a588122a2943048e8a510234ab213e21c498b71665e44e96d179182584a1a5a3c8654a08a08810c21c44a9925649ea2a1e496a321d73564084c5452a2648872a57117916e46410e4e87d514ae8609524b49c8648b72b22945481b04332e06ce5b4e0cca992f26e53c99a562724445282ea8ab68296695392948c89f15248a9a15228a4e8c50ea1521c84f25616a4e45496149c49ca592b4dd29) (br 174 (br 136 (k 6 13 0x4a5271262f226c7a95513228426424ca112a608948654e4b712b136464266274b71229382652b296b39662fc0934e4aa887304c389b12a4f4968c4969136554a793d25a4c59502996e204c389b4a4b5) (k 8 20 0x5841a9192624cc424a99312d64ccaca6e2124c49695b25652c23c418a11660be1a42096e1aace2a21161dcb70724b42d4548b7655271432325fc12c3197f2e69384c95b2ae12c43aee152214848932b6a985a96525a33262c4cafe2feb59452f667cbb9732a61d45d4cc945232264b28752664243d4b0a5aab95b15105518a968752ca56cbface2c24b4c495126649ca9a56c18989533125ec8c937256b890216a5942d5ad07d05a2081d9552fa1145a83e9452722a48484ae085a94d2724245141bc4eaae534850b51b55900c8632d48911924e1544c84ad85112428498c093918220c2c84526426ca110e2a4c51a44f41289907612c424248aa082212508de09986b284bf96e448ea2b654c9596f0a92f25b4368b517ea78249331425a49684e8a2a324acb317e2d45483aa12ab96120529)) (br 149 (k 8 18 0x1632ce2324b4a598729e2b84cd193266248a9452723266bd5734661ca58d649c59cd585729e978ca86b2661064cc4f86b11c5f83a95911121d6714149c16665493b2e111232474658a927c5b8548b755c949274cc3311532a4a4a28994bdb30a510623a4dc8a93928a3594b0ae53cad89ba524cc2940984313e32c5995b29637e2cca59974dc9992709f136a7836cd8438992c658458d4d2661525453909996e3152d1870d64b48a9334744b48e94d4444549c88aab628a56c42ac6978d59110b759c2dcc553c28488888ae606cbf97b10e56d2760c3d45495122a304a28b698922a9797f07715221c9791159c1dd4f13e28a1ea4444a94549ca784595114a2b46294f15249d9715c2a452927137252d592f1fc5149c8d798953c9792756d53) (br 179 (br 136 (k 5 9 0x2ccb887f29a47417c5986b23a1922daa094f1322c25051d4cc4c4998a14e4b70b313a3d4a694127227d19) (br 142 (k 7 14 0x5fccc9ab2c252c259690c928616e2645855118a50d4522a978628c915a50c4f88a8810c518228ae21825e43f94b2aa314a18ea16a0d48a836a5a28652cb09591e4609329988b14328a45460893232314548628c115a1443ab2a324266e094b22a4b423ca19125649917b5353712f0a9624544d394d2962965347765d31) (k 8 15 0x5acc58930fe154418c918b19211cba94f0d65b8b59530f560cada862d24e4598a5314704ba98518532aaa8b5a5a3d45a4caada50d3317533213a60d452da5447a87a9654dc4394d056a8a45462a728c88a8c52da50d310b50b514f2844b96e2b44643b8cb2b61c42247f16a24c6290e2e260ca90ad3524645ec849512321960d40769c1d8848ad0c2448149310ba2845683b16ea681a4b7232254988a894554d592644cc4b88712616c18a4985b10e65812cb71520ea398c505b36a499665288c8c10e624c264224428431cc988ad12a1cb3362a2c19551d4a294d1acb714a10611ca93252f))) (k 8 17 0x21253c4e88aaaa4dca28a189b152544be8b753410a1e44a932424425451524f42a53913d2722a4aa93718f2ae96a9a1325c4a2ab2528438530b625c5482b0b7104224990a50ae25c0d82f1cc1e49889b0a62621c4c109910e548a524cc90f52aa2a49b90913d14f1324252d2725ecb695124c584498c527a53cb68ab96105e27c4e4aba8a93b0656d410490c21e4369392122845bcad89b2d460856cb521c4b4c789913a56423c628509ad30a5a9361fc459260de24c4084127c2fcc914f28a3d45a8a118a264265850a118a51458484862595710b518a4247a8b699d2fe55c2142b90913a184b4b2e1fcada8a4096e33a3046493908131425c2e899145142264932725b952948b68b32ae65c988499362da4bd510fe0b21b498a7252c504e09af35662c3f93129e2ea4bca09970fe7a95549d11)))))
(br 149
(br 79 (k 8 18 0x274c48a915b1192fa5849d3564cca992715357ca7a6a29e534a593d16a4d41fd5326228511157474224418a12ae1dca7a52102164178888ed1f4224a10992b260c4394d09756c2dc569da16e4495307b24e1cd9d1423b8449364c40cc96983142454b10a887d4d45f445902454164408951d74d4468998733048e86d22a55d45252359923661ec57cb99272ae53d6114d51453d2912933e57c59d3305ec19530a90920e23042cabe20456927262284285291fccb) (br 89 (k 8 21 0x1351974bca685729655cad9270991974bc9395712725e4549a89a86e294deafa4e89a92d1165349c89384360cbf96735656d530972a64ccaf8549390d656d2f4a412cc98b112a264199c308b3664a44e4d9b3e0cce19271bc3186715e66cbd94b04b1162bcab8d61022643386f15e9989b4dc454a589b2522a69794512925eab9270510ea264a692910264cbd95b27222a4bca692957c4f4a288d13256d2760c9b8948b52c61bc3b94b2b655d332fc07c264be9392c262462ace57c2964e5290ed22a1e4549393365ed2f09949caf8a29932f6c18ae2ce63c9395f3069999611612928a2148d0b72640ee26433ab62dc444949351ac8b0430d6264832744d466c979112749b89392d06b4dc94abe28a4a45faae2be49d531ccc1) (k 8 17 0x4a4d98631352524e8b106325cab8364a294a2989394f3664dc3195326c11c0d96718a26c4a43181b2be2c26acc39a522262caf91560c6b3244d4948c51121dc1dc990a6608a795123226c528ad18a57c2c44c93115a2b8118630f64a47f32c2ae9495f26e5782644e88655c9b8070b713a3f8ab95f2529897e0ae55c939390de24e57c7f1364cc0dc4681b9892649703710a52c68c42a6606f2ae4ccae93926a948a526e628318b113222c43937304af1272ae4bc40822935272a98319330ae9b89ca522e2534ab95f3564cc94a625f89991d26a14c3b8509923645f85680d9822a64a4bf22cb72a40f24542c88d1ec5144486913a1042b87d2624589b07f16a14ca988b0811424e98a17b0ee2d44487f1ac5883f9160be22c6530453c999272ae56ca98a689b0e66acbd95326622d3713a4c4bf13526e2fc6289d2bc95)))
(br 154 (br 79 (k 8 19 0x13d29e8c8692b252c5493917125a26623527272b08ca95934e5c4398932662d6474ac9991593322a543296af94f16227293a8a0ee194398930fea985e4a68872a4968ac8b12c25149694d10e8c93a0d622ccf9312ba52c9e8cb97d2aa57cb094b27a938ad893106a7a5225a454244b894d0f61dc938ad0f24542448a91e0f240953564514514468810f224496a865ec23c6093315aa7a324e411e4e44e95324e318812a45b4a292726624e4cc1c84f2cc518939391264cca94a4cb0c79592e64e97509d2eaa58304b6a8654c694b89af09d152a186088f234a9abe2ea464948a9a86a7a8a14a2a4235452e25344f4a5a3a5bc9895354450cb095314b29a50c8c96116154d6706d28a65430458a52252a6a9e968499332a6274438a797d16e54d753128a8588458871621524dabe4a4544ba9152525153349cc9) (br 84 (k 7 16 0xfe2860cca888b0c24bca9ade0d91545b4baa8a5bd3315352c1fd2716317b4dc2b99328657c7696f29e2a2a58ae8eb92f514b7a66b893908d2a20dc5147696d2a6478910914dc4643493a1a5296b78931190f65b48f1552a252c9d26e2446353429a52d5d16a50ccc8ca8a336654c57cc89631da52d4d24ea29394a42044187b0664a44589d1432724bcaf07914a22c2a92928c87) (br 74 (k 8 18 0x9d0da2d43c88c98a24428a47446a321e4c108d0f66c84546084713a26c359652f65b94332413a4f446ab21228c8489193141625e4cc95d2ea50c9e91125a8c89b8f2608358531821165f88f14a594c91442c430428ca294f6bc4f13a1b231464a2a17e364628c11ec0da2fc4445693a648c50b108d1623248f0f6274c1145710bf22a244544988c524e2cc9e94329627a50ca589e94b6fc7f0d60c26641ed4b22a49862b569b84b87b1662442044e84eabe2454b16b2ea365155bc30422c5b992166294d92861824b4a893d655531d426c458ad14a2d452cb294316a5790e0608a315ea295d1330b21a43c95d1463db8a2454d) (k 7 16 0x458ad10227a1a42b9610ba3149314a25a69cd795122a1821d85f9b2bc84683b2222de4553d4645148a94b28628ab09371af3465543593749c9eab22ea26c658b688d304234529156945653d14126e22ad293d2a63ab2a0722b4349192822864b4ac87928a604629623645bc9b8d90e6274c15c49c8a29391792324e49126ea682a8c134e08cae8a9a4e4e45a83926e27222c938b713d29)))) (br 98 (k 7 12 0xb733e5552f27249ca195705d13a1621e48f0de2dc9314503e25ca69392520c65b4c2886b795b0a69415549c95709d122454948ed30623c5704f0ae5d48a89b24e4bd5b0378731169497d2a24549c82182f13a2940e62195b26d2f5bcbf) (k 8 15 0x15223ca884788d0d2294109150aaaf84d8551b21cd2f1412da515270a90da10c3189912212925a588d91223981c89126e4547713927a554b68a88a955c4a496abec18ae25a22cbd89b24e4e41dc0f8430b62052f56c3644c88108f1529881794b0ea3129ca52b78ab93126e50ca893d1521321e44689112a11a2444a89960cb784685889960cb7886132244468ee12d274934bc15c5549d12a3d4988c1a4e27246a222da154b085489912627456484aaac282a8771622fc1dc9f5145aa52608a2897129212b693925a13c8a8378a91024a49694355c444548ad0ee9395f1112522042643b88d1cc378972ae2224bd5f60c4e49889888f2721429495230a5b4409391394bc8a91a4988a93913166ca185ac249292a42f5bccb))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_6 : ClosedState 238 (((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).2 (Nat.shiftLeft 1 129)).1, Nat.lor ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 143)).2 (Nat.shiftLeft 1 135)).2 (Nat.shiftLeft 1 131)).2 (Nat.shiftLeft 1 129)).2 (Nat.shiftLeft 1 137)) :=
(br 147
(br 134
(br 148 (k 7 13 0x512d49c94f1562ca618b717618a4c4b089d2aa2d42cc519550ab8d1112584252d454aba26a2c2265bd0d2314c0a5aa58af8c19112ae54d5d2c250c0a23b4b52aa4d5395641b44e4b4a8e2ec4b45a8bb32cab9371811593025a8a917d5a46045a89928e96a965f85f8b315218a30d851a255521) (br 154 (k 7 20 0x292314618688a9156518da88d32a294518c316665cd68d933e21c544558d92fa5d85d97553c9b82acbb1b529e32c31a8e57d5317527221c5da565f86389f2a622c3646894617e332d48d96545444d8b988f11630d5b61caa85d83f89b166a984386d56cab06b37e53c598ba81f8f221d5b57d591730d9152518ac8d922253c4789b2b62cc2a5cb2ac30ca994f57d4b) (br 136 (k 8 15 0x14f10616a594319963446c8bb0399832a6364bb09d176618ab21c5448e95529225a2244c8598c31325aca498eba92a1762ac5b8509861470fe4c85289916aac996518294518b52f611a4e4bf8ab2cc61a8e2721dc988b32ec28ccb97f0e64b4988c31fc4fc9c93107f1766582185317657d4f54c0425a48e9732b231cb32a616a61857cd295123a5645d9662ca364ae8bb5cd3f0c327e53ca987f176988218bb0fe0fe52a729597e13a5245296510a3645a92d11e53c56cc591d15315656d3f2622d65dca9a5ad385089d1592ee5b4990f229ed28d90c72ea62d65061af22242d4d94b44fc5645a85a9b2a8a3a2e628c4ea92c18ba83d12a31c4f97f15623cad95357d4b) (br 142 (k 8 15 0x1612cc4f84f8c72f661d7f19628e1b2565552aea28ba8b31965653f0a316672cca95f2ae4fcd58bb4dc514d19491512ea5a4a3a7e5542a24fca494534e2ecb35cc57ca49961764fd3752c57c9b8b713e2ec5d4ac87510e57c9f89f1762be5649f8c713e2ed8320ca58d599334e28ac193f17527e4dcabb6213255d952cc484ba94b26e514544a39452646c986958438a318614a1cc5f46c98a2d4518d10a330c5f45a8c312a3186887d0c627c638a31864c87560c10c5d85d8ce1769f95615527e9097565543) (k 7 15 0x14b25a544b4a8a5244ac4195d2b65dc27c5585988b196254c30ab28d7f12b2e654caaac22a252caf8cb2fe28c41aae1b25744e97f262545430b316a2fcae9451469c8aa83f2562a24e4488792924c84e95652ab218352ca78ca98b0da1fc5585305353c95aa60fe0fca792b20c18c908a90d62545589d0550a92748331c31ca18751422d4a98b73144c45a95128a5249c8449212722ac5297e6185a8c50910f21d59513e30c5fd5f32ced)))))
(br 136
(br 149 (k 8 18 0x2cc3194b30253c419752664645444c919564655411752827a96d22a1669a8ac97d2a24b4d39870b726c3b8a086d2723a8ba95912a56c3989d1624c85284f06e5cc5b85713eaf83b5491652d221caf8ed16a4b49a9624e4274a495d26a57d4b1f42543a85110e57c32c811151ea4e94210e1662dcd397e564458969692053154c2cc20c3cab262c2cd4b17e14a1f86488917e13ea59391d41d4564564950fe16a4cc3f97e9883c9424c84c89d13e294618659424398e1834cc418398811322ba59452a9623a4b441b163e8a484aa9651c5a8658d916a3444d4968a2af8658a58b12b24e84a8e64c84c9591761acc72cd61) (br 89 (k 8 16 0x2aa5d49796103eac22d45244f8b52745244d8c32ae3448f2642741dc9798226a6882ea4cc97abea9983296be8ea1864d426d2f12a2dc5249f8479491360d9330851361c4458a62ba69cacb7e5f95625a4e45a8968f52721565a9a225a296aa9850d24d45a982296524c3139565291bf0e26542395f15d2da2641c8b525a4087a95d16a9488f12925e57ca58a313e13e28c4797508f52c6323232a57c9793f5ad8b32c32c5a827c178e6555530aa95b54c8c97d2924e84e8792ba638639331412626449fb722b6ca9832323a82dc458732a613c6397eaf813aa986709e5254713529299852ab61061cc4584f0710ce4cc4c8a52fcad8b71864a8338bf0e22aa1c43395b22c2449c95b26cb10431b2a589f2ad730951761ac27252d5b344156ad94b3062964b5294fc60c2fcab2b25f4948af8ab2525554b5257f) (k 8 15 0x15308f18c364a98ea0fe584ad88f21c2ec2d549162558ad8832962b64d8a306308f29e2eca32963224e52932c0d651c631361cc418ab4fc9f1830be22cad8831923043c84594611627c558830ad96a2ad4f26c4cc4cc518a556c8c8264a31062a6399295542645a8b12e652c998d60d6754418a304b0aa458ad98b0e61d44193353cbf91e5f81e49693911e4c899abe11e1ac4c95f584194cc9334a414c3994f2b65cc998a3272294bf0a306b21c998a52d4609966882e8473062ac4a96b2960a618c6183c9422942191e15651c218990ee22cc188f10611e154989354cc264106aa8b216a26c5d8c94c435ae62624fd7f2fc2942987f13e15c4c9970bf51c27c2992f53c56414d530d652d7308317627d3332cc7)))
(br 140
(br 144 (k 4 7 0x16111e2048a8a188f266648ed0c91da50d2f) (k 8 18 0xbf1663062743d97f5647a9151da4f43d450c9685496d274ed2b297831c6185534a2ac6c92d2f697977187564584bb97327a5fc5f9374ed1d02a45f9825649ea8a3d450c6896d4b5291592ae4ec6c88b2862a54114927a53c969610b74bca885b8914743a8a095f1661ea2fe5645fa3a57c7692f60d6b1432c2564518ab1660ae314af959132584c4a525cd5b1292c232476865afe306475734ed3f1452d22c24dcc3aca57c324968b72fe5d49b8a4aae5149f97e18a286a88850a1a66a2ab227e594a78b294f2be589432b2a085995f35656c5f4a089d1da2c26845b89d2cd8313f18245476ab20ee2541cc4e9665f8c98c30ed565374ed2b0d11462fc478cb26e1fc31669cb5a6e12263c3b8cb15227c638c55cd330a918a2f66ccc59612fe5f8b995f17e30c874ac314de9591ea63cb5a862ca18228c4297f5149693f0c367c10a648ed4f455c59875162515334a55d))
(br 138
(br 154 (k 7 14 0xbf1a211a26c6b0b74845d4419c727c27c3985d85f92f11e39aa64cc511662b253cbc94933a2665ec5992b12b5657525e318688989212f22dc519922ae6c88e8911a21062c45b847b46484c91213655f1d423c5a8478d129222ca289b28c418c315713e31c65c4c43b86b26c6284e853136d3ab657c16498868ab631cbf5cc54c5a8b12fa5145f45889b16a6287d4ac870c729e26c2c8ce94f0d113abaa924dc5f896937364ab15913d5ad3b) (k 8 17 0x2aca282c9451024cc6597f2ba2c20f24e9314ac4f899975262544af9532fa5542cc9531c2ac989612aa156618cb18a58ab2146264aa95f30631428c830652ea274be989242554688c72fc659922563065ed652ae574b592115927a2ae5654524223c55afa1a22cc90a6e54d3b0c92ca4b4658b09452a2688ac96615662cbea4297827c55a665446593b07f3965d4909332b21866fc9e93331c9d84c93d2c2484ac9332aea28a2a6e958ac8618b325a6394526e4ec55a928e80b5372ca6549d94530658455c359752d6638b998f306306b0957276a494f0ab13232c688b113e13e17e28c3aa8e4c45d96636a2c42fc398a31765986399623d8b14718e5ac5d94553c192ba8b111628d3754d41))
(br 173 (k 0 0 0x0) (br 142 (br 149 (k 8 14 0x264648c58b310e314a1a961491162a499899296628288992ccbf0353626544a83d14b286524c797d6344ec851435d5211430294855917f27e5d4328730830d62cc4f8c350c10a3046b2ae16aac8628cb1863054b0b507e1fc628592ae1863297e4c8bf95732652c6e42a465c5d93e30d8350c870c125a5ec5949f96928e4f57f28655d3b514264a389f15a0fa1d4afa661161d4548b703eafe5d45149694127e5d4a5b664c9661322945244c966618c499932a5245949fab227eb696115927a484a092d51d4331c0c332e2cc2cd333155925a5044cc4cc61ab2cd8b494b1d42dcba9592ca4f42ecb313d1b2484b487f28299abe32630c9e9734ed37) (br 154 (k 6 10 0x2cc909912b25d4584ba8350b21f4ac9492ac564a4a8a28a55cac9bf3562ec30c9e8b357c2ed4b0c325a23c5188b4ed37) (br 159 (k 6 13 0x2d62765545594614665883096b063065ad8b18b2aa15a598431a25fc4d9562fe32c968b72aaa28bf9772961d52950c5ac17c5da8615551c5d8a594362cab5cc2ad37) (k 8 18 0x4a4664aa9452d64f4b689d946bf9831864cc5fcac88727635e2fc59a8a4f4aa860d7f2ea5846186c8a9112584bf2ad730c11762a252cc70a308611c2f89e187564b68bc8bb1a27a8c61d45b4324b59512aa438756545acb997730e14a2344a8911525989b0c323cab1451732ee23d614ec514ca9912fa3d4664b686718651d554a54316932a57cb081c87b152608b59452e65ec2ccab32a1d4655435d44ec8b4dc5444d8b31562ec514b289f106648c30b718a6646094507ab2a314a296d34aa886499d5552116534a5b4594ce99764c609992f64b42dcbe9951a25b5872aa97831c448953465546897330465cb99611a2c3ab213e2cc242b08c32ca9486c94525a3045dd510be16168cbd89915127c628cc94525a638ab26c5f42f8639772da2ad512cc2cc4384f5cc3b8b28c72fd830bb57d4b0cb1610ab28e5546598261d731870ab18223c9494530e90865a5ea19374ed49)))) (br 154 (k 8 13 0x999450bb4ec2c4871331ac55855aaa4f4304cb8314c4584398c71951b22047509f2a66bcb693d4ec19c9c97512a27c36454a8e559662f25d4a893f2be2cc4ccd79474ec57ca3a6211631d5527a6584f84f99f584a98b716128a30ca98a996e5d86196151c15c9988f2be16e638ea10628c5d94b26611c478a9936558b099335e5b4584c0a66624a5a52a785595f0629512ec45a761664ec3b89b15f1fc9e9975ac2ac3f99727a0a62dc62855976325535d537) (k 8 16 0xc1192564518b10811869594f1660f527a574be83f2fe638a597f29e5654557c3045f85f9922cc60c598a52aaa98b11d450cba94516608a304b109f18e4f4338c313627a5d4bf97e769562865249c8ab2a62d650d3713f30e3b4528d928e5b46249588b1454e476951575590cb17e54ca1861953286c183d8bf51c999929d8a195518e2a6166344639b9192a199728a4ed593123d421c26cc5983187296a2a9e145312524a996960c9da8676a5e26e5b47697f27a0aa0ae1adaf0724cc50cbfada13e284618f6aa8c596d1665fc9d98310630ca1a8a162234c51453721522845b8c30eea78bf06b106204628c316e18a2c4b30af93d2bac186552c2fd3b19d8714330e4eca48f52c23623049c9614f4790c39592927695f1854f451cafa8a4dd3f1371ea55460d393121964dd3b22d29))))))))
(br 134
(br 144 (k 8 16 0xa517622ca88bf1872a653c9fb5214319612c598c3285590a796d2ea549454e42cc1fc48885284548d10532860b4b48a2ab21d4a52a614a2cc5b8c30b303e54c4692218c448629510c654c314ba8a8a9ec495276a8e17631431d4728a14a27c2fc358d12bc5dae615928a3646895f18ec18e6183544ba8a88d12243c85b8a5096714469451a25d5590a92ea27c689b2a18ac8691a208d254a28c514a548549b259844861092364c31452ea30d374746c4ae98114212e21c29c8d1531860b4a108b2a4c511234529) (br 95 (br 97 (k 7 14 0x3a94d22c94a8e12a9b87709528e5a84895e1224e4a50d90a5296a38408d64684e8692724546c89911514526e57ca38c52fa4546b22cb718912a4a53505f0ea1942c99912a2248a88a92d08d11217c3a915274990952947f) (br 89 (k 8 19 0x3d06631c4a8910561e45b8810552e24a4264c78662d85b88118c1e46f0ce1520b44e84d8912342b867096294af09927e514c984b04108e4a4b888116ea985488d0961d5b322c31cc58acb265cc830ed32a5946c8b53222824fd2d22a0664fd7332611105a2041993726c18c2591a1165b85788b16e94a8e358488811da1da20c458572a44d9111391393b4a89650ae254a291a0ea52826d8b07236462c6c8a914a2344a8ae5b89693f312454a29950c25ec184a997f3145048e9293125486289130e6544a8b48455148a91a2d23144c95311a31654c4a9162a4b714513a4b4338af10652a8e0f24a4348a912a18ea591525a4e452c8a9390e425a244a588d07a3b45a9151ac282cf94d2962bb162724fc3095323a5046d57d8312915224460cb894a364bb) (br 57 (k 7 14 0x15f2224e4a695712a2d4244aca6a4a42744489112a4684587529a4a40ee60c9d15c468468891fcb71350aa564c494529457c5a8c50b70f654c5705e1b24e44487716a244438d61fc4e4c187b2ed7314129a4e4948d929e0d64689b0d926a1fc4d86612c83) (k 8 15 0x3648a92d28a13a294a39295a451c42868899152a289d14d23ab09291294e48a91a11a5b49ca220c54b4469150af2fa1e4d591525ab38c99153564b415a9e0d22344a8a957c2ec21c4c8a5306a29155cc2345795f0990d22bc528688769521848705e1dca70910910be23aab98f21c289292ed631ec2a45d8ac8772d2a28d922a2ae1aca38990ce3d89f80307655c5d95f0fe14a2ec7b58c1224e4a502fa9e5a4af94718e4d8ae96914a51cba88125237a214a7947132a28b49294e4a960c330ed13a1d44489115e0f628ad391a122528548a51fc4b08d1161525b4458b096e235470ae1322a4658872963f89b87f08d21cbb1392fa15caf9470d60661ac2b90e2648315f3123143797d02d0ca1dc4e8750de5a8af14d26a2744d8c195e282204578891292b29f90e5d8535673562ec7f58c63)))) (br 74 (k 7 17 0x11d1421224545d89d16a2bc5090e2944685b8a52a628446ad20d23b45288314e29629d1d25a534991671062bc5395314a264a91352862dc5487b2c61522844f89920c1da2a4628350c24c9666382c93518a1fc5087714a2bc348b3069514c489aa5a4544b45294d23a4c98615e0e24c8a68994443f88d0a70a72342d44e8af32a534468a914e9a98a27c69c2a8810ba27ca99112ecd9) (br 67 (k 8 21 0x2a4c592d2fa282c784092d13ac185349f9521da1843885d26a1e446a725d8af12e0d22ec35911132284c71a213a658578578cb58c3f8c623a4441ac4f93510632c5d87f5cc7312d38a58cca96526228aa68af98f4746253550c2ec9c8d11964d488aa61da2943b4b516d4449a94d08b15e2845289f15b15e688bf98eaf83986d06d0ae2d4cb13e344638bb55c624ae8af1a231cb188ea869f8cb9352e650c9f95751429c578b5455590af096136314b389912e57c4f8d115e3186892d2861ac3d8af0c62524e43b87f25a15c31996298c752c1da2744304713aad91123a2ec9a89715e1394a48e93515e32c8a88357cc3) (k 8 15 0x4885f2fe4d45384e96528a4684e8a725225c428a889d2346c98a2ec5f49f95716a0c62d45798a1da59cb89292ae5da8631c2bc4c8770fe618658a52ce55ca78631764a4a68d108d29a345351111a2286468428b52c62a28e8c5252d78ca8b559c2749c8812224a45a8a55a458d374fc20c9a9391768a82f87712e2d41dc4c87f12e2d427c5d8d112ea98c631c2045a9112ca16a4c8a909f16a295690a70ee0ee18c993649685288d1524a58709b11a18a4c888a7e4ddb12cc27e4a4cb94f2be318b28ed2724a4b48a696957ca7b0612d4352c79)))))
(br 136
(br 148 (k 6 13 0x6a45b9592625b48c82fc3a8c72ccb1865266c289988d4d42c6a594f2747a8b497b27e2dc3882cce095b5741d8552a64cd352d45347a95d0aa1942cc4f8d116e5a8a5a6a53d39) (br 99 (k 8 21 0xcb17e29a1d44889d17e32c4f88e20c1ecab88907e5343a88b0ee25c4f87307510e25c4f93926a5a8d11062fc19c428f50e229a29ab38f527a4bcab96e2fc2ecaf87510e1ccb513ec58d626c2748a8bb0ea264418a398b2e652ca98cb10e08c458979762947f07f12f2ec4fc1d4b68694cc618d65b81ac3c93f1cc4388326ca10cb0d652cb99531762fc4e43d93f2c617ea996d26c61830c9511625c53c8a92f27225e4a88b27e3b84a9470f61ac9b2dc52caea6a9883c93d1224549a89c83c8338ed0b656547264359360f206c2b9472660c4a491514a4b4254c111513a4b439933264295392dc0fc488990993049c8d1464b3) (br 176 (k 8 18 0x538618e620c60c5398123a4549f91616a2bcd10cb29a21c4193e2d25246c89913f28ec585a88315e29d6709f17613a1ccc593629cb113f11926a1542486116a4090e4bc594618b552c7d08526a2bc5d8bf18b3443442fd6731627e534b389f86660c735cc29c5d90628e21cb894d23226a535812b21572a24d51522cc313f0bb17e998830a48772a24b4b70fe20c5888713213245986408d614a27c4d45289518625aa696211a6884289f14a6c86589f1a22d49915931625a5449a94d59c5c4afaae4bc18cc09594fc69cbf8a72e62922644a8a73a65c5572ce56497aa63988a84510a1a4488512b226651cc185130c5d89f0bf2646589a88d3441964c94a1b24d4a48792d42442441a8c61e4b1204b3) (br 169 (br 78 (k 7 14 0x18c26a538e62dc18c8b18627a234a88f514a2dc9a8b21b22642c84089516d2be27c4aa5a1861a4d389913e8a8f52dc1e46c8b728e3d45a9361ea2c4a68a52345b4a49993129a9661321e4b88d495d2544388aa925346446093329a524c4a6a3e84d88d2b21864a88715f22ca1) (k 8 16 0x12d1753222fc438a16745a4c49c10a52e25f89513322a4d49c8fac085288d13e2dc5387d1426458b1351161161e4c49392669e85f895116c8a622725349683f13213629cbf86c8855353d10e08512a294255332cc6897e0e257c294bb14e26a3e8a15d41622dc5389b26443ab2ab83045989f2dc43899169112264a88b71314549c8fe60c16e224a73064d44c44c98326a8ab0e2a22d49a931272a085f88d1852d25b4ba8f52bea88528b51625d48a8bf2dc9aa66b38c897511a4cc2c4649890530ae5c48b2dc5c56d1314d54f15114210a544d89664e460a5e31652c989491b22844bc5d87d2621151a22cc8b1765f55f1424d8c316a112504a49592625744c8b506331212e5a986364b70f516a454488998ed2ca6d4ba8f522ab38a1544468439314d481)) (k 6 12 0xa887526a26aa68b684b0c64f4324a126a2d23eabe1ea4d45a93d2ae57d6714d2ce4d54f0712ce2cc5a85a8871924d88d1491669aa962da2bec48b333225e57cabab2192a895d29e2da53d352d226515)))))
(br 138
(br 142 (k 7 13 0x242167166c496918aa893506b16660cac9215245d4cb8c52be3244d93515f1663453d06c93b2cc58533132a389e8b08af27690899525370af2ce2d2a89590bb0cab18ca9871214dc30cc386551d7f0c325e58c6049e9b2524acaae2b2234b495108516a2fc9b9492b24cac2a289a87d306314b3857cab83710a26c968b7264689662ae5644c92d4ccc7) (br 154 (k 8 20 0x544989b933211a53cb38693024c4d90c518658cab96d464a48d593d11a4ccb38649ab27a63ab229e31d3917308b28e524630c50fa288b187d186524a383c9623449d0c918a1f4544a4902163166bab0253d370c52ae13a64afa26e2b4a49591922c228a8a232674628309615cc598c331d711530972c45b8af2621024bc989b229e5b4cc995464344568b14e4750cb2c625c4d8af17e30c3594513a1022749518e1f4564639812e26d4ba99128a9893d14927a4e44f4ba93954cb1abe23231c68a5e232324be93928a0f666c831192b220cc493958c6244f84915a5649c95f54d6721c58c248c916334664c648c327a9b8b18d9514ac827cc92b2a98a294f4e53b) (k 8 14 0x1661aca289d29e57c8c8ac85f93a28a26e515212042049b89d03f2324e4bb2cc1bccb081344b109d2b24dca284e90e264254a797526e51457a4226217e20c6189715a1844caa2274c7153344c90c528a5846aca8ae657c19c628ad0b52a6598cb13e4e85f9732be6385793314e2fc688b30691962342c8618b311a4c93a2d2514b08afa924085f96d0c34dcb094511ab282ccc313253c5a85999627c274a296109d57c81564b113d0ac95712a4ca8a2ea25e5d4bf33e9b8568a10fe638658a7ace4c42b45089730c314658a6a98a285f87f186639062d24c4b687f2a655c46a6664a8e2322044c95d292312264a4aa65f4a289c88d292465650b993925ea28b697354c2fe59c4c8ad2e6a994515e4e4b156459c5095d27a1cc70c55c5092f58cc99735141dc459c32e62bcb39634dc4844f95b12f10d533253b)))
(br 140
(br 148 (k 6 13 0x15d2fe2c4a18ab97f05fd5d3148e98250d593223d4314be8b132a5a4ac91d26a15d4d47a8a9322ab89a8b150d331590d65a4ae85f8bb316bf9332860c32c65f8aeab2ab85fa9ea292f) (br 99 (k 7 14 0x1824d4978c92422fc4844889789113e5942459518a258b28c25fc1a4768c913a5645f92f242b88a22861cc6184d8970832b454897a866484181f2d212c9f5342b45486117d2b2b481993f15a3b84b0790c230e218cb92f0fe199690a606d430e6122274c321c1f4b68912b228a1fc54859aea15a30c870ad166ac82b9331522243f97f15a5fa3a1222745493915a1ec50c875043069c87f4bc99) (br 162 (k 8 19 0x18a254d085f8c30ca1ccc916e0b712a398d153418c32899182be9332b23060c42a8a707f1062044c93a1cc2ec2ec538af17e344329061cc6190e2c5411612e627c9c84fb2a1cc6199b30e32a66c4f8654b168430d5b5353518331a15e1dc588ca29c4d481282654306c68bfaca2058704e8bf166204bb14310e1ec3294eb184c9411665649c97f56d3b0b717e5a43055917f13a58463c5da9a2ea13a56cac98f58c3997321c58a8216e29c32c45ac62ce0e65cd4d23a59a769f86c8a9092274c091d0b30e69d88107317e2744085d8c30812fdc1184594b18c32b6bf8a197d16653430430c9d86197e50c614d59117f2baac97555c182d38c317e16230d4117317e30c5488eb36a68359650e62cc5f8b10b49625045f94e56c274588c15653b4dc1324187316230c2c4d399b2b69aa9e30e2e63253f1594dd21) (k 7 17 0x8e8b115f504264568a190a324ba96d29e3643ea5a1b218a9d8954fc9795916d25e908cf8b12ea2ce67d630811da3243e8c517e2c45989930c524a69412b22e6a895b4fc9787a94d4e4908969691b22a4a09394cd3714125e314ac97518111a2fc2c5412b2998628598954d4a6a5a5a430c398b30632b258cada7e4cc97a6e29e286b89412a23b4ac9835f49d))))
(br 78
(k 0 0 0x0)
(br 173
(k 0 0 0x0)
(br 142
(br 148 (k 7 14 0xa19372c657c51d590a918e30c59a9618a2a4c2a6630a51c628f50b31eaa59330a916e26c4f8892d41d4628b53056906b10e164648a185994e4cc4b8550bb324578c108b10e5498a27c5a4f548461cac96905a90230c4bac617f36abd9332869f8bf94327a61c5c54b55c30c9794d51d45) (br 155 (k 8 17 0x27e564908a292d15aa38b5086344cb8b084b29655c9d8d129c28a3044c93f29c319971cc51ccb92f1a262c5f8ae132638b39212f652c31cb09692b22d42ba8e0665db262ae534ba89907527690819a7e24227e2b8ab94b27e3043327659ae618255c5f8af93d28a584cfa4228e5d4bf9574b42645994d15ea598618631c5985d8650992964f52f13657c7f14eb18ac94524258cb48ac93d2421b26644a92d28a58cb4921315972ce28256427aba92d3025a56107b2d24b49eaae2e65d54d57d33) (br 99 (k 8 20 0x4c8871f4408471362b4358c514d0f61f45d8cb18a27a32d5706b07b2b25c45118a2dcab84a8b72643a89a8b715255d9759c5a4ab94d64c2a25d55727e52d9b0bf0352b2cd94b27ec582eca90d628e5a4ac98b27e3244fa9a5d5834cc0872a44b89915ac187b0961324fc59d8314d12eaf8b74cd630a908b13651ca09335341da5054914426c750c112a1e43a8812dc2d43c8968ae28a0d54705732e25c419520ee4d89799b2dc564a69571522dd33264b30b31612fa51c648534b094a3252113f514608c210e3b4658a516628a4d8754f425c4386b1061a8af8992ce5fc4f8350a5945182484648c20d4336cd430ad16a0fc4c8970c10ea0ea5149912e29a264978912947f03f1922dc528754d4c3) (br 162 (br 50 (k 6 11 0x2dc428bf1a231420c9786337a27c4cda9276548a09bd27627c534b294b04315e22c62ac2504851732a25d41fca38a3ae652d61484c91572763149793d13518a4f4a5b02132315412426c8584a5a5e55d49) (k 8 18 0x5c4ac8992d22a22d4bd93509610e3b9695d458c60cc98a7544bdafe0b21a4548d90a901f3246cb2a192364acb06a18bd9872869d8a09332e65ec2145496314ebf8648d9292565434fc32cb488d10e3245f85f90a30c5a8b494b25c114428ad18a564648d90b326c5949514a2d4bb14b17e59c2a9631362ec7f1672b25a461d4b65d2f0675512c217e2557525e525951972b252cc599b5fc468a8a76ab8569511b210a314a916a25e30cb98952c260cac9322c29da8e3364d4b09992d25445842d4418a518632c2f89714ea1b0619212a61cb4a9a1829d8995ec2fc648648c10be5d87f32ec98968632d24f45fa6615113259cacb0613e2945b9211325654d26630611c4d87d1661a57518129a5c4a495950d3f1bf1b25d4ac93d19516e59c3085fb66234c9b364eca1aae1062cc69cc396716e9d8ba9930951763045a89961d431691329f9574bc73)) (k 7 11 0x4685a8872c6b494307714b12a3255104494157cabad2998a59470b32545283d0b312a042296548cb3158d0a398a2cc529871164ec850a928e244cc88525e50cacaea9086495126a4ec3249084b57cc486484b17e624baaae2c62d4a88b19121e4649495fc55ca49515a52d)))))
(br 148 (k 7 13 0x999424f4284538cb18e2fc4d8a91025989f89f949186c39530c115228e6055315e53c54c768af1b1214468c158428454a72ae8468c11421422a8750a115216e2bc4b8a12b26488d2141da2bca9182aea9a628409331861b4548d11621622845b4be8ed29651ca9a864e53d3d45649f89f8772fe2fea7881276524a9ada0c38c520c61a9a53cb693957545) (br 166 (k 8 14 0x18a32c27d491314e426c628baa924e54f0c916e50c1045bace5b4a8a76079294508b11821b210c428c11312ecb34bc53c2c442a5e3644bcb9ab24e431427c4188b15e608a51532ce344610632a62ece482994f08d20da92a460ca5a7232a8a28654c3c83f9591544b8c31431362cc61a8e1761765298330a5142a4c1b4e53c20c4d8a928a30c528bf51cc907b10a25c5b89f10621c54cb38651662544f85995226c9118616e30c5f8a295127e10e4a952648c13b4c7) (k 8 15 0xa485c5694b4124648a18ed2155d0628515c5612be2fe2cc5c52d1865847a81ac59ae25ccaf96115c57cb08ca9b8648bf26e2b2574b082255d18ab88a209b17e294c91d4c70d91864f4a9864afe5845d4b08bd8851da2342b95118a304b0ae231a8a2e257c3b52d2b213e2e22dca894e2b25c4b6a9e27a5b4be8f52b2b38a895d15f2c22b9832922ba628f5205531a117f61c4092d18a2bca39613262925653f5143249694715134a9e94508129259cac8b9a7a51cd58651ea4b464d535fd374ec2ccc494911218a468baaa60ee30c5984b2a62721fc7531c2045644396728e5c4c706b4dc2b2639395b4f50c12ea584418871615249c8ce8852ea584c905110e27652d530c92a6304b132ab88a996726e52d595152f)))))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 143 closedC2_1 (br 135 closedC2_2 (br 131 closedC2_3 (br 129 closedC2_4 (br 137 closedC2_5 closedC2_6)))))
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 118), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122))
set_option maxHeartbeats 0 in
private theorem closedC3_1 : ClosedState 238 (Nat.lor rootC3.1 (Nat.shiftLeft 1 136), rootC3.2) :=
(br 77
(br 175 (k 8 19 0xa595b35260cbf9550c112a8495914b28e909570e331629e2ccc5af654c5eccb9572a68e8a118b09f316475535542e47195758d2f0bf29e1b2564478b922e1ac9789359c2e44b91d1b231c1bc8bb0624cb31672ae25ca14cc28c59a1e27a2d4a78b318232c4394110629aaa8a9a3a29e5f4b09512de19c38d932a608e5b4a78cb58c5451d4bc52cb394110e32c598bf48452c9e8932ce4744b9832ae99a2606d2ce5a9550ab2e262cc18e3304518cb21e2fc13e6087d1b24e4304b09961ce8990f17e8e8c741c36438c4f8cb0de5cc49a3a41ca49531ce266898b943419c4587f08b23a204488be8b30d66384e2d40d625c2398e13211cb38731662c44587f0fc2cc39b360d83c8b5162318a10c716a1d4508cb0a100c518658c116a43c6a8c620c8726655c304978de2aa2cc508d91962542e46393222c58883832a8e4cc3996f0fa32c6327d2b) (br 168 (k 7 17 0x638bf0b92262bc658bf1d427cb08a314a14a5f8d518e438638b91824c84cd0714e31c31c9313d2262652f17ea986381b1aa2cc31871973434a785c8c12aa354a9a0e43c52ca0a5e1823546390ea389286328251c209131464e4978b1095922424d513217220e53cb7899102318ad85989553c670a5474419532fc4989681ec7529220c9d0791aa27c9129a2644384993d17e2943189910e9795331ce714710e39cab) (k 8 19 0x17f2e2b98ab29e39cbe90f1662fc2aa608b13225e46c8cb21e28ea98e718e8e8484e71562fe43c5ca2e92886887a3a4553914710621cab84988356c638719472b6659132963645f94f4c447443a8217243c5049c947262264b30bf05e6586553124aa791713d1b232c8e8c117e66cc6a26978518cb2de21c178639a710e4f8a596f18c378419831421d49784684c90910232ca127c3046351c2c45989d1b258c3f8b389d16a2cc4398e29e2cc3188336666cbf39d2b0a512a534588c133614a2c4630c11b23546390e43c2c4638a393d14718c9890921e5c9ce24c39c5c9830c75345faa618e19c5f8338350d631d7d03d17c7187d11d29e4848993d0630de1ec8993d126c18ea182294518d518e1625f89321d2f13d18e26645498aa62fc908e72ac1663544e8a515641cc72264840e4449752962745790918e6590f45d6d)))
(br 152
(k 0 0 0x0)
(br 90
(k 0 0 0x0)
(br 70
(br 175 (k 8 21 0xd524631c5c8458c72aa4bc528529622e49197e13e1cc6399622e5d48e90938c1a48e8910b21c4588aa91d2a21655906d34a5d4b910a5984387d0b22547183e94a554918aa996354608c709d2aa25c9197228453c554c108e32c9f0bf13e354a30830832fc3549715712e3781985712e2646593e4ecb34ac51c478a111232c5f8d90c14749f8b907919653c9089510e59c518bf0b3112264508a51b220c4389524214a4e44a8991665f9ce9584853315728e9fa46868a990d1aa11e4343184188921a4988b1c65789d162132434b306f13e4845fca993f25e5551732c4ac5992f09f256aa86522e282424d51b25c82cd3313a54ca58a31161b22543e91d10213a599854bc4b97e898438cb1622fc52c9e89f12e7393b0b127627628e4f893162608cb12b31d1d29e45d07) (br 182 (k 8 22 0x15d0cb23c1288512215e214b31420ab17e304d9172c281cc558bf3649c8c70ea214624da99910a608b321211232ca110930a364559992e5752ca1224e48b923354304378bf16614229ce70bf27a4841e451a8e27a4e5235c41ce52c4a88b21e294b794f30e25cbf28e32c25c5f94621e27c918a328eb88c62e23322c84487712a27c849c64e46a8c721c554186508c11665c85c8572ae29cbea722aa6c91d4ed2b13b22a4249c93317228e25caa8d50e75c43a8cc8d521c2e4b08d94ed2b0d91962bc6a89d45d0706c9752e65545445ca82a385f8a716630c4393939c1461e4a512a8e8609852829082acb924291a1a1962fc2449589714a32c6312f1aa32cb594109712a39c8395b60c9090e18254c59ae245d13) (br 146 (k 6 11 0x434388d29711564f48a98508f156508b222a304488af0d518254c978591d4408aa91307522627c91a664f5711565c969) (k 8 17 0x811b2284294908c12724246caea5f46a840895052b286387922a284608d50c11594ecb89721824c8d961430c979470991b2c286c92a4744bcbe98b23a2fa474996e42ca5c8d516718e38cbea9629ea3ae22ae4bc9c8954ed550c717e2765c89993b364194424951b24cac211e2cc508ab08f10e2ac919216649d9810b886b11e5c8b3181242608a15d431c6c88f1421843c8950ea48460b0a15e2ac3a9390912948e90912a28460aaa0621842a87912a484d54f42ccab93f1390c2204bf09913e564d90772e221cac8c706310e7398614a6fcae985282186a78c151c2644a8c1474154608cc895264504559332e2332a59472e5230d94850d0a312e2ca14eb185c8d5182ac9ce1aa674b2941296425470d9182354538b918e9d8558ba95512a424c312216238ccb18e304b091547459c6398b4cd0713d2c26144a88114b266484848999b212f27aaa865304e712154d13))))
(br 63 (br 175 (k 8 21 0x4186b14255444d2f2662f25cd391462ac599152460c62cc4b83f0ce1ac838e712b22639d2f14f146918ab3641ac958650a11164ad0710722648d0d2a625e2724cc1b4aa91741c43a5a214a8915256718cd8311c625c5543589928e969211620de9788691313e43893246518328a522a4ac4086f1264347196620e434918b12acbd08306b10e448a506b0ca2949987186b25e9590706522a2949711e5c8ab15113a4ac5c9666382c8991725546390d14a52ca985893d14a23c8991d4cc28c9e8b10e321c5dc6f4bc31cab1091725dd232fc38c978c70711d4ae8952122242b975132194518969212122042448489f1d4a117e5944e84f8a112312a4cc9693a1cca996223c1bcc18c72cccb) (k 8 16 0x2c65c46c8659a708f31d3d2924342e44f84fa465fd3327232e31c2f45885734e30d234ac8982fc4c9132e4b08d52a617244ca98d53ae66c254438992fc41ace23a1664745f8872c689939292bb8998a51660ca4543a89d1862945997221c4c98e9785884c97225c2c44a8a50ee6185f88331c5085fa6654c89812e31d4b14a58d2b0a3132898a14bc6a9ce071922364a788f29654c52ca7b2e29c91a7a0f652cb79630872de618a70a113a69d234ac27c539ce8785f91d19631c5593925a18e2ac588cb17e4e5330bf10e22ccb89713e9594f41c28411c2c8830d6554508a514e2cc9d1551b259c739991862ccb90a714b25e21cb086b55453437966638b3975121306a79731322ca52c619b95648e8a48b924699941272868d51392664b46a8ab41d47)) (br 106 (k 5 11 0x21227a41d5d1024341e48492d5c4558b30a525a2cc5592113a11e2cd0930c438c7) (br 146 (k 6 11 0xd62f4c184307b22612e43c5fb064e9151560ca2945585598e1d44381e97a4885284524221c3c84397a25ca110214624c5588703d2b254c558912f4d9) (br 138 (k 5 10 0xab9c620438ccb12e2465f85f887166638e70cb28e83893) (k 8 17 0x5c8bf11d41c6589d0bf44c20c559070911062ad391071866591359c2449689192d2748f0c31721c62c45ca7a44cb313d25e4ac3387912e2e4a10951264cc4c9130f22845c88993a4850d10d15618632c3131a0ce23c5990d2641145e8c71225b49090d1e4308a995f1422e41d4508af922ae92331a848478c71661d4508bf16236454c5589093b25e48c83a121566c8b15744c92d255851472724ac5185912e4245082c93918e2fc4c8f224639caf87928e1628789f1564e91d0bd172154bb88b15617e4b9070518cb434b68931564e89585511631c4ca12284750588a124231c791322264acb88990f22c44093a52aea13a31c9e8b90bf1b27385c8e721a5044389530c31c5c96121a5b54709d19b584ad94710e9d82fcb91962f42fcc705c94b4aca0a1a1724e473a7a9183a93d2ce53c3b8b31062844b89914a2726384f87913217e898a52752f08694a8e84ac9d20e184559614b555)))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_2 : ClosedState 238 (Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 136)).1 (Nat.shiftLeft 1 144), (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 136)).2) :=
(br 84
(br 96
(br 98 (k 6 10 0xe30bf14e2bc2591e11e4743d91722445c3d9361ce23a3d88b2562564d9aa284154168e310618e524868a74742044740d94e3547191743c93) (br 146 (k 6 10 0x2ac3e8d4a9a5045f854cbd29a0f62f50f1974ac56a5e0bf18e29dc311e2b4559ad4ec564648bd1562048789f15a2e24e49d9374d517) (k 8 17 0x21e29c61ca991707d192408e344c6385e88d05932456a6e11a43d1f16d10f32abc88d4f429c5844189f2264dcb883589f2f444c9b8fa2264dd691833259509ca7654c1c44f97ab685391708722e38c8f91e192584baa6eac86a28e10e38c8ba2621e29cac96d0b21c456a6e47c450771362ac719131411025689f1592c238d2b12f22628e8f8738e34ad4d13729e4ec68455afe5b450471a565c53d15328657c50cb8ac244c204a0a568e8b694d29250c959374341eca689f10e4f48f863a6e27a24ce308723c4f49d93723a5584acd494d0faa3a1ac290a10a21c9d86d10f192ca89f2a24d44dd5921247443ca385991728e38d951364ec8e88791d246868a79351664cc43a2619243d1f60c5c46495927228628651d0d2261dd1d11a28541031c6b27c7188b16728e50c869362842c4b34acd5)))
(br 99
(br 132 (k 7 12 0x28648c27c91a561c41ec869415ac24c4f91e1474f45f8c926e7389b87d28647c9588a2862442cc4d97f4348e8475592e25244344fb2e48c9da566a86486aa3a2463543d92f2761e52b15a4a848891a3a4f44494d13e52845cb99232948e95f1060f22244897a24cc5) (br 168 (br 60 (k 6 19 0x43459cc895b29e4f43594320c9b88e91e174468ad09b14e164478933143e86494d1aa20c4991d15a4a83b85917e5293513721a53d25) (br 33 (k 8 20 0x5289f0ba1c45692b0c620462852b2a3549a9250c52b65cc9a9252ce5e4b689226a4943144a96d30a4958d11e2946116d18a2547190d26a4941c4b383912a53d3d0ad4dda511d21a4942045291d12a16575092b488693d26e4ac8e8a79452fa51c869732464dc95b9e0e24d44a92514311e2949589f1922b4b5a8ae48b392b26e5cc56b6226e4ac4ac7724a2f4a981c8950e20853d694b4ade14d654a793524a5b42349a8a694a4942949513b15a6246499d2b20fa8e96d17a12b4a14a0fa27d0d23a53492b1a3225b43d8c4b3659c1748e90218a3e8568e20462949512b1ce4f4869230ad53c4ac52a8e4dc5b5d58712b2da24a4dd5917a2866485291d12526a3146a8950b2ba8495a533) (k 7 15 0x4689128248c48ca09754f4a688105d32e21c3590d2f25249ea3a10614e5e8933141c4a48ad0610b22441099711e23aa998f6546292a0d511e4891d13e52821c9d92f24653d2b0e32864bcaf93d27c4f4a1a3a28639cb599225e53c918a70c25685c48e8c90ba2b48d0e254c4753d14f32a5e4c18bc9591345e95327ad2adea28b88ad27a38c4f8c923a9a925))) (br 60 (k 8 18 0x9510a26e57d0d13d2be43462925246c08568c52724d46489521ab6857c86a9a5c45f53d26a12f24a4ecafa562be4f93518b3061ec5e992ac84089f0b63244a93d18a4d56d15a2a89d98115a2da5e5350c915a4a85a11a24c4787b1952b22b22d90a15a3249506b2724dc64a6a3482e86313648c3784292b2be4f88d14910a2089a9a12da4ac438e23e84f94a14e56450c9da564d51d0a51c64945689a95930a5b45689a9711854b09514a314a492516d0e25e53516d32a2da5e5350595345b19527a5c49a94d52c714b896d26a26a30b7a2a8498a19aa2b21043e98a2763253513e2fe2b4958c54945286a92b2ce174529352b28eaea27650c9b94723a18a4953d09f192475350511020b2294d4b22a6b4a0c659c4949d9435244ed5913b18a5b54d11d2b22869d89e9c64942521587) (k 7 13 0x1362cc7194317a434918a70770f62f44389b30629439c9194965d2b12b10a11c3544688510229c331174949f13726a49411c418ab12527ca7a866484f84489f2a64bc8ba8a16b1c56d246568a094514565c4f8a515328e6244f9794f4918aca1a45d1d))))
(br 95 (k 7 14 0x28a5dcb78e303c90f10f224648bba72718c39371bd2f14e434a98a092b1165dc5e88714e53d2311d28224626c99a5622c3c90926e4f49c8a09132464dc29c3ca56868a093711627659c869412468e91e7388f852a8228639c999231164192519204650486923474ab) (br 100 (k 8 22 0x60c3d89110a584298a113614223e3796b29e50cafa5e18ca993b12644c7392303c86f4bc9d92313b0f254d250930d68991f2041e49291314247c8483c9390ad136a393b1424388b13b24ce309b1c645c4ac8b95b494534979352264aca794709126a1ec811f428e4592517a45c849422be5dc4d8718632d64d54728a54c43c248590fa284849cea193e4dc4ccb989b1422ce4387722e1224e4a79332764bca1a4a0f61e4429131172de56c7715a9b8504a391720c4994f0f68f818c3d8ee2c257c5e94f12e6289311f2266a8ae57827d4f2ce1fc20d2512526a53d1f26e26a3542a88514714710aa19c312e3198126cab) (br 98 (k 7 19 0x1261ac7183587708b28e4e48f87714a254368cb893214d521a22e4ec9185f23c7192212639ca191308e48c8684991e38c831592a25149a9892868e88788322e22c4341bd4723a4e49d837a5e45ca506d12a2943e89b11e24410c3fa5e1aa38cc397545cb108310a38c868810589c620486922499660a51c69788b1390ee4bc8f88f23a4992328c1ce0fc8109523c8e83d88109123cb10e71231ce419372f4a7) (k 8 19 0x27a27c9585383b1ce5fc719232668687188722e59ca791f2ac9b881097ada204ad11328613e204518415349c84f90d27a24c50c739560d659c559435447110d25e50c958a18e72264f8fa246624a08e727a27ca70710fa878b389326e45c318610be2bc5395a2e64349b88115614314e4f87195a4584093d26e2ad0914721a4dc8f9130a617c358a70fa54c27c4395a5790a28e29c21caf22e4dc8488f95622a8a21e13e10c57a5e1169d91711f10655a4a23e13e50c50c8f95e545470830f624c9d94e45c51c568498ad29d3705d2466f48795107d14e2a9020fa4dc7392513e55a6a0ae29e39ca315e24c4b88127a0e250ca78632ac51c9591f25e54c578a64dca5))))))
(br 108
(br 96 (k 8 15 0x1141a86510e21e4788e89f11e3c89b95d2621a454d1d2b44dc6489f28e4748116d14727220c648190d227c56ac24684388f90223c2acad11a11e29c4d89f09313e4684695a1a851d1f08217a1dc4995a11e2b43e9662844f8ea5257521a08e5fc21a4dcab18c2b44389f13319630c5f91e24c2b8810712da0e4408a121a47cab2345389b8a687b0c64088707623c559360e21d4648558a12344d8a7614850a109f29a4ad4314e50418c5593710e4d9170a70d2324558ad4d525) (br 94 (k 8 19 0x8692b15a4f427c6b1061262b45582f21a20c9589f0ea43c4b8a51462d62948b2cc898a293d21a4948988313d09620c4f87d1922b5610954c40d64f8bf21e2b44ac868ea54c8993d12b0934dc8985589313e20c3e88a28e4ac65514928e2a884091314a2245883294721e54ca708116239c20c5194a5585690f28e4385886b15a29459a5e14e1a4358830f24ac4490d27c44c9c88716243c45947256224418ad14a1ce20cab06b27c630831621062fc871812624eca9956166574be93d2a64bc9f1c543047c8b2a227a49440ac2558790bf0962b4558a712e2da5c53d4dc39c4e4a722628e9895154c19c4188113e324a193951535) (k 8 15 0x288a74dd2311d136978b695f0b21e51714514e21c8b93e1460e64242c87721c4f95a22e22e508ad14a59814c9aa721612a64dd3d43c8e843cb092a9583c84a89b91eaf88923e08923c8f91a528518cb11e1dc294428ab11e28c3b91a509860cb5141953122647c9b88f93524a284398254518974aca79626184d89f25650c9b843893194ad021d4329e22484a3e57ca89370c0aa657c9b2acc90a712e0d21f4a28a729a2c84b12b10e48d0f1561565144ad7514e8e87388f1361560b4bf9530872762ac8f92b21e50c950a71561a438a8aba9354e45344588715325e4d8971670ee1aca288d12e4c48f94626e28cab32427622c918a721ca988f08b27617c4d49d9232a64cd370e647c1fc8714e28cab2b4bf)))
(br 100
(br 98 (k 8 24 0x358591121f42285d11a09c2388107e14c2b9230f61132624597525a1943392f0f64d8978952464ecbf12e0fa17e358cb23e514c308b22e38c258b109730c7389b2844289313b2264ac6a8e308b24626c3181ec9693b38c4b97a30d470a48a12d665c8493547c398cb17e194718ee5182e86b19653cb082f92325e1e47717e1362fc45d672765ccaf92307525e2f49d82a8738bf35a428738924e55d1472a22f49192f276a29354dc651420972b61e4458592922842447388507e51c9787b1264da6e14d4bca38831262d63191747c4bc9d9470aea1899935135244468670da22c9b8bd8650da22c2ea2e28513354af) (br 77 (k 8 20 0xd505a21c658e303087732c8988b8c38670ee4bc16c3587f2e620d174c4af851d5325e5dd431424f860d2f28e50c38c8992528a3545091a0c63b90e1424995a0a4916378a10c12be06c3287921c3f87b25e0739473544490f1c64d47907d0cb1c61f49a8d50f6a992226a4c4c127cb118328e57c739530f618c39c8b098a5e57ca18a12b44a87728c53cd793128651c2ce6a4d59972de45c21885116504a99ce24c9787b4dc504a987d26a37a458a10ee4bc39c9789314d5449aa4a32211c5088b9375ec9aa2606b27c3a97725e51c45a866a95e0c61ac584a291328c1acaf15329a1464aa5e31cbf04540fa86185473062668b8bf2be2be51c2442c44087d23a17ecaaa657d4314232a45c4d5692fe988a392526a57c57d4312526a10ab497f4c4636b44cc3092d212524af917604ab) (br 70 (k 8 16 0x8993524a48c5f8849252261aa3c89a88f9c644c9298225c8708718e4940fe9b94f10e31c92ace26a8f98624c2544b91f0568810e6458791826587d12211625c1fc1fc7312e9588723e618932c42049286322624a39c898d61622b43547186d21d430c347ca31451160ea9b94f0922048f838c87102518cb22e5088991724a15f28e58444ae2a189294210e2848b9820c632cc30fa4f84987d28e35222489a3e4ec48c738930f60ee32c5f8892be50c574dc5088b8a194720c8f8a89671421d477354af) (br 63 (k 7 15 0x1889712608e21ca30cb17a4f8910fa26e354b109f24651c184ad162508494a48fa24a9888484f8d50ea2044d285ad0770b12fce707919651c488e322ab584391d05597d47cb08cb2564dd472a60f218e184a2ad617ea994d1629782545897e4dce750c2c42ac929371164b4a3a861164b51f11f26e23a51c9baa298a6a1ce2f4488931562840c2568c31622fc518954ad5f) (k 8 21 0x20c8f96717e57c2443e8bf2be9b88f9852c2224c71462762fc6390e0912541bccb0d620c8a8871471062ac3595f31c9f09f1624aca28bd1022244a87317e0e653cb097515e224359451aa65ca328e4dc639ce1962fc4a89717a2ac25c608a79532bc5fa2613e2ad250ad87332c719130b110224c638bd17e254568ab4dd310831222543784b2a64ec5f93704d0c21943a887162244578c12661aca39ce31c2f49794d0961c643c898835ac32d5327c38c638bf2be4dcab50c354499450cb17e588950932b430c1493128c2fc5687d25a17e6b45689a55a3e29e54c24c61c499752bd371562a254d251130659626245e8ab17e25c4a8ad4dd310c128232c418878a313e4395f0bf1462548794739c38c5f98e4dd431872862d24c4a2a8e4dc51c9ba2e8f8c69a8a1)))))
(br 132
(br 96 (k 8 16 0x5593707525e3892b09f17f45c979361dc4dccb9470d638c9585689f2565fc7114229c4dca383d8a12ac9b15f26e5b45b54127611e24c50c9ba1a1ac6313b11e2056723451c4784786b2264f92b0ad1422a64f8e22da104ae943234755d407c1a9530fa26e31c4f88ea823192b1022a61564887d25e4ac4089f26c50caf89f25628e5f49b9752fe48cb092b4348d35445c9192f16628447c8986f28648c9790d25a4745992b18e6a8a713723a5d4978a124cc5) (br 80 (k 7 14 0xad20c57c41835654ba94a13e20cba92a2be20c2aca894325627c450daa2827c9506a2cc4287113645ccb11a14557ca397515f0e62be1d5370b34349e8ab23e23c8d30c1445390d1c60f647c41897136294578a711a38d4722e24cc5) (k 8 19 0x47431859186234658658e2214a68a188e8c31fc5389329a2862ac6186388f1663f8a70c32144a89b126c295a25627c9e8958b31fc2cc214419894f40899521a534a52f42946189593d18654c71a8e3aa8e88697f17a5b44998527a4747188f0e328c4bc8b96629c8510d1c630c5e89592325e1dca316624c53ac22561860fc2589b926598ea92f27a474a51c4c50a695a27c8e92b08f23e618a315e12318e26d2b28e5aca191321a29638ca1a3a629aa27a44c428c712a2e2504b6897941167584d893d09a228b68ea2543c91a12a234409710615144744a86925e504bf10a32d4309e86312227c8e91e20c8990d1960872b49584392b14e1d4c996731c59ccb116a189b29417e5583594118e39ca99131964bc9f0a51165144f85684a86522cb3abe3f97a27650c434418650d626c71a8e21a8e88f9471470f615c9188323449946362124a531489)))
(br 80
(br 56 (k 6 11 0x4387530c558bf9532a2608c515d28e4b42f4928a518635460922348a30928a52f432cc10b111e25c738a5126628d50d52a627c8794710e23cc30a51aa2c46188b8b121e628368a309a2545689f22a294bd5e479) (k 8 17 0x13b14e24c618512a6434719170d522e1d4368f227a5848b885182448578d514614a21a658a4946378408d530c7384093b2465245894ea38428910d61c61ac4191311e1dca30b22861ac458bc94924ca743c25c4bc919490a26582f4972ce2243b94629a434a3852a9253a5629a14eb488127a2b4718258871ce1021cc4babe348ab12f28e584569452ea454af9121022c4398e31372462c4598de21a2f47193e1eccb125032244718491120e643ca38e72c452917126628d51fc0e64343e85125e355251121aa4288715614a18427c8b95e21a608408850ce0fe2c4870e6569960ea294408933149b10d0062940f8c311e2c45986289114a21c599aa2ac10e22cc30750ee27c8698d24a608438c31aa173136928e32c260ab23486580c8770c55b43e8693043f8612248d))
(br 96 (br 98 (k 7 23 0x6511e22c8e88108111e4885913928e9185725e2fc1ec459430d65849d91723a51c9e87727247c1dc1dc75162235371c64341d4588851122348f0a39aa474478468a38da1dc4187b4bc9b15324659c4dce722e26e48c458e711f45d390e3474932bc638478751aa1bc15c8e9391621bc3a8811642488e8e33064e447a9226cb309b8812442889b11e2764e44191f13721a8791d1372461cc8f90d0cb9021d4770574f45924ca7) (br 154 (k 8 15 0x9d88724626c5f95f18614e4f8ba95111626c4fa8e13717a3683d34a4b57115317a544b586d1373aa694adae29886189f33a5c56d1850e32f45892d11728e4b45893623426cbc93d0c61c62cc568a74c48f89b85988d28e47d771374ed0f08f2a634a98a3a34ad222e354718438e344c2762ccbba9e1744da6e1ce53c4fa8647c1c44c4489692c44684f825995156174912d21d4592c2b88b69612868eab210e4ec878a594321e4ec8b9794941dc234559aa38c23c539475048796947d39) (k 8 16 0x9e174a49591c65583a93d0d22cc2c87910e5e47113d0e631c57c979262ac9b1412d6584194412b22be134c88412b2434791564689b8e728e21c5e88788f27c4742ad592fe388a715f08f2b2224398c727c5593627a4749d82332a50ca08a195d564474ac8711e45591a28e28e15c478b20e45e8c597d11e44ca992b27c51c2ac4297f2a64f8458590d2568e229c0af5b4c49122ce4749b9412562ccac88e9a13121e56d6645657d234234acaa23aaea1224ec7188b25e2ac6384187918e4f92b0b111e244348791c44bc498851061ec6384996627c5593626e4ac8f90d06b0ee27c910fa2264344999521e2444f87d156b48ceab2468a693d25a47450cb10e24ac21c4787d102125491562cd5135443c2ac8789ca961262ad3745c9584495326e3552f08d2ee5c4348ad25627c5654d13915a4ac53a7621e4ad2f50c27c9598d09b25ea694154525))) (br 106 (k 6 13 0x2764d4ae93d22e1c61e49d88b2861244dc5923e9c8288670f647c71a8e27a4e4a494347425c1a84b13624c3f8612cc4bc8f8b328e48ca3) (br 98 (k 8 19 0xe24d44693d1362a22a2ba89da7a27696a5614a51c979170fa4d50f1172ce24651d3d4e432c39c29d3728644d0f23a4c55309711d1464991738c43c4091e1835245e8792b229c4b4c08e72be48c2ea50d3b2bea48968730f2aca562e24ec8b8313022f4ce9c50926b43e84992330245d8914525a6043e9175241f47943c4f4c093504b0b21f422c5e93b072164730f212628c9793b38d751371c60ca59c9d8e3164af4e46d06f12a5143286d07a12a5345787d23a2c8a68f21c41249d8e309b8e62bc7184911e458da94d07a3ca72308459172b254448d3d2da4d44dc195892b215e0622a82d0ca0f4495845647198d2baa68b087323e4ac498448794dc7184b87908b17a9b89b94738caf1712da6d4ce91d29a0b24dc1cb1acc9354e491) (br 94 (k 7 17 0x26e4d4718094910fe5d56928a2ea5e42c24dd1528aa186ac488612d28fa6a9c95113727a54c2493132a5b4da8912e22f21c4b8ab229e52ca9a7220454c4b93721e28654d391942721c5371028a8f22865d40fe6751522c4b8af07f15638c579221e489) (k 8 17 0x25e4ac7191f0a99452048f83d92b28619447da711f60c52ca286330e1857129a244e351c5148f8afa5e23ca9ace1c61c661c2d95350c9194f23e5389582892b48c5693528e2f21449a951112b89954dc5649e9691831374d438c9b8f213e1bc8926c1e49c83791f2263893d2c24687188d3320f2624cc88d2b24e53514a4888e88b28e244474ac9394d44d89f2bd1712b1024c4478e30469390c220439977514718791871bd2f2a614a22c9d8af10e29d2308d0922544dcaf89b95e1fc9a8b211f26e4587311229c4395a474ab0a713650c5284a89b11629425a564d4e72fc43c918731ce51c5589c93d12a51ca288a88f15a1e452aea4b5370b31021ccba9674ac14ca28712c22243c93d09522a514ad0814ac47c52922474454ba96128e0f25689108f1121e53d0814ad5f2342944a98d0aa6142548e931454ac87d11a1c45249593114a3caa20bf23e23c7913712214cb09315648e9394d4c3))))))))))
set_option maxHeartbeats 0 in
private theorem closedC3_3 : ClosedState 238 ((rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 136)).1, Nat.lor (rootC3.1, Nat.lor rootC3.2 (Nat.shiftLeft 1 136)).2 (Nat.shiftLeft 1 144)) :=
(br 132
(br 98
(br 139 (k 7 17 0xd511a324978978aa89547c8393d15527a8e92244c2aa6b4cc85d28e5c48e91a2a44988f3042265e82b93d24c4a88f4c4294a386f2846c44c92f0575c4c08a10a51425793117a304cb0bd23e2546a89925e1e44bc47972246122b889b0c26049794a638978b88cb4dca489786f4c42a44888d1aa4a8c113d44cb3) (br 157 (k 6 14 0x358af8911522be4a8c159c5383287b0932bc53a962fc51c515671c629c638b317e29257c5196f28a97a560a62cc719cb12e2562fc5998623452a7a14e254638cfa6e4c4c894b48cad943) (k 8 18 0x4fcaa9610a32ae554b08b34ac9e852cc89225848911f28a648489391c632d5313250c2a45e94b27a5a430c578b30278bf2d2b3957514639374c430c6586f19219c9b96328458c5085d0f62bc5f86f1224acc10d51721424c49699207b2fa28498997306a28b91aa95a262be59ca58a29ad1662a56118214a544548c111a24d3d095152524a2a3e50d1d4bc2844f4488651aa2550707f20e2566444aa3e868528a28d50ea294c0a5647d1d06b23a2e4b30c7132224dd853256514618b30de3549b8c10990ea50d1d4bd4714e14617e5292f11a354358a286f3266ecb998319623c7b17130c4984888f32e57cb788b1262b8978a28c355c4a8cb17e4357714f32e30cdd97308d1aa2ea2b87f057142618b94ad4712b21a4c45c98e17a284969390b9312584a7a623044c4bd9262fca70498771321fc63a5e5c42943988f11629cbf4dd23)))
(br 161
(br 143 (k 6 12 0x8694d13f5dc17e969752aa17e5bc5c8bd4f50718e2b24f45385e88712a1aa968c118e4f4ab51ca293716f32217cdf8a128a27a2fc958c11bd2f) (k 8 18 0xa88a385687514aa08a084957d3d12b2a65149c951564b38a28a512a0ea4ec890f273895a5e27631c4d8a712b2ae4fd592960890da2144db0a23431c5585d2a53d0e72964b52f30459c9c8c713e52c9f92d0ad28231c6093b25a7182586313606612ca593e9592f324654258e327a2945049c96f13f0b7b26afa7a4ec718a72ac2a49c8a8a8a62cb789f95f1672c262c8f28a9e8c739c3052f2fc504408c115e54c514a89534bc5399628e4ac5142bcc911d0c616cc717a4c458c4e8c928a4ad2f0ba92f136274c714ea390e0634ac6e49517a28461ca9941564988a79af0fe50495a5e4f84a94710626c5e8d518e15a214448991b23551d11d26e2de59453a76234bf2b255a2a1412fc658c10bf4c4474608b914118e26c538b3172305474ac9ba1a53456ca98af95329e2b6a693e65c52ca093f2ae4dd312b217a26c504988a29410e6354872b432c489672d612c358b358c4fa5e55513))
(br 84
(br 143 (br 189 (k 7 15 0x5193d14a63448c5f91d5c414e2cc55b363554106aa462ac8b93d60432421cc387f0ee2645f84726e979170c117a1acc18518bd0f6264c198726e3052f22e0e89359c4f4408578ab51c9b89b8ab1aa2e51738c2f45c82acc9166429492aa254a1) (k 8 18 0x2aa2fcc297527a2964e42f9554744f42a8648d528c528429552b4304a70c914658c638418810b21c4609722ccab51c52c3c89ca3a564898850912aa9e94545c3245388b1811572c64ac9b8a722cbf18e3052314d27a244408c14bc5cc6492325e614b292a0a308a648bd1725544a9422ce45c5f94b2262725bc5590729aa085c9421412722e4a497512252c638c148c28c568a71662e463a8e45c31c24c6490e27e5594d17a2c6644ab94f0be51cb391729644d71514550ab0519451025954123a6489b97f27a514408418ab192204569165e8a68e327a5049797e4289589cab26ac0752f11e24c919170871822148b8911721e4af1c630218c5c97128c1bc499662fa38ca586488d10a23ca32acd50a12556d)) (k 8 16 0x2cc5e8c912a2843c85987918eb88c10b31422f4488c127a27c41a5e156304538c717e07128a115612da52460a721554eca08a728e4bc528b313f18e4bcbf03131222e2ac853053d21a8e85986a8bf0bf1669b89b84d96359c5d4a1166a0852a7a97a2631613e3562094610e62c4f9021f45144d88308727c4f4b395f4ec59cb0a5e63828e4bcc72766a88514e60829460a5e5f85293b2cc3046a8c70f2282282638c4982438ab8a314718e21c5e8851824fabe2fd0d0d513d28a4dc60a5e2fc59a269582e43f9830ee5188714e2de5f8a79470f66398b25e1725085445c8772ae2845145c94e14e354a34ac4789518e2be5fc5fca595f4741bc639410c69597e868458e728229c5e486949282428a6939282cf8a50bf21a524b08ad14267c951221472bc3d8a118e24d2f4dd23))
(br 77 (k 8 17 0xbf06f30a57cca8b90cb28465d6116350417ebd853c3caf665db90ad2baca8874c4c1a5e56424c6094d26e21c658bf0c10b939cb2a621aa30427d6317e1463045f89330a254c94bd130b914b19660d130b92961d44a8a528e9e8899711423042bcad8a532d370a10ea58d2f0a10af32c5593d0ad12a6382e93930432c9e9672ca1ec6084198e2ad310751423043546093d2c6898cb4bd7b0a12624bc38c9c90727c4a84f9562ea564b885ca622c29798e25e44c3889f1562ccd50af0f665ada8b88a947434294978b08c10a54f4968429671023546497951c5fa0e4351d13d18e474ab831879192564598c712a4f4336264c7262304868a514e43a8e18218e4f8b317e1bc27c608b929625c5f8b30de0de2cc4f8bf172cd83613e51c5c8c6978ac89527a21c518898c114a978cb1ed2b) (br 168 (br 70 (k 7 15 0x9f1462aa254c32b2354598a717228a4dc4a9912b29d84a8b318e29c528d91aa2e42e42e45fa725154143428c4a94b141674c585c94209927e5f8952968685782a8d925450a6e918648952c21922564a863ae28384ca1a8e8b083e8bf18e62d2328a14a2551d15f102624ca96d0f26b424d234dd2f27a17e2cc5c45f86f1b21ecac8b34ad13) (br 56 (k 7 18 0xb395917e17e1e42e55f0499662e5374bc2044a88728e4ed3115614b504658d91323546387912a21c988ab2a6868ab87710e32c638bf2961f430ca131618632ca5a1a23c254508d90934bd3712f4c5230bf166244b796122a5543648128a19627c598c31aab886c89d8813242ac6489514a5f8cb41c364658994351d27a1662e4146378872fc2fc989453242e4ba8a517e4ac5997150513) (k 8 21 0x28e5d4a493919657c324568bf172285370c91722ac51d0d142504c89832628a9672b238c5f486879292514bf9370875bcd594b0a718e524d595f29e5bca294b14f2e660cd38cb18657c63ac24e45f93748c4dc9c90d5052b0a528e5dc7384c8a51262853707d0d625c498a11972cca382e48315a17e4c887137655311472ce0f49b89bb2e2fa4dc791372beb79634ad154bc51c8a88717e1ed0727a1462fc918b3a5e14e30c5994551c5050d27228e4e50727a8e85f8b913e39c27ca0b1a28a694b29950e717ea695513e988598a517e2e44f9074ad13))) (br 152 (k 0 0 0x0) (br 70 (br 175 (k 7 16 0x4389726e59c508c70c118e4f85ca265d4504608b951c5545ca764f42c2204a38954ec868638a52b252c4a8a31024345f8c14ac2945f8950da3053d4742bc649c133220455971182182364b38af1928ea2e1724f4608bf0bf26e4ad1513745c2051d4bc2ae21d3923a27e8694511e2c2434ae9451023044a92f4dd23) (k 8 20 0x6a94b28e5144991322a1721c44891522630457a5e2569185787922620e47c5f9468685188517e594868b910d172a291d2044a8498a3a564dc8a8e710d2564fc2fca3296919592a622a8e9135c462c838a32aa54c638e32264e48a88a9394348e8324448b328c3c9135c4ca8718c732a6653d12a3a841c5190d17e284baa564748a8418a325627c9c89523a1462845686b1aa4ac8e98623a6081f891106638a751c898e70911423046396b0af17e8999522a2c22fc60b322552f0a119223c608c710d13a30463a5628a23c5ccaf2fc53a464386088112a31caa88314e38c5c8b316b28e21c2fc608b94e4ba93727aa08514ab9152725f8a312a434514a0a6e918a59412ea564a39391072725d4a3961282204ad27a2551d2ac2244a89d3025c441c9e9722841643c92f0b931c4f91332517)) (k 8 18 0x554969692de22655486a8a26e32c618bf2462924b49e9394ac8b10d17a2f25ec86975454c294910210a614ba8d525e4f54b14d27ab4afa14b47439c61a8e45d671131962fc8e92b38c32444cad0ad1325c8ab11527a27a4a94521a388958cb29e48c8988993d4bc916444345548693718e918839452728e89ba2e44d710a39714e4479552a653c8689691d0c3204a5949272959136042e459caa8cb18e2fc5545290717e8ea5644c4793716722a97a821022aca392b21a48c2ac7397225638ca68ab28a504979924dc27c3a94128a2464dcad32ca1))))))))
(br 108
(br 138
(br 60 (k 7 15 0x618b52e21545c84d48f9332465d4c59172765c95309b1325d5372c450823cb10cb1865089a9432a64bc51c9121ac484da4aac847c9594f4bcb985696f44cac89a93728e5fc4dc5f88732a978b926c928ac92f10e4dc9da8630d31) (br 69 (k 8 16 0x2729595322e44c59ca4a6e5042ae4ed2b21a17e4ed59226226a091a1494dca28bf2a61561568b9611724ec8e92b21a2564749dab246ada4c4204a093928e2b25cccca8a292564ada1a11f28aa488691f5652b16d0e24ecb88694dc9884a89719228c4988744d350a31221d48792b14229c568b3132474a389f10e4d8478950ca224ac8988b117a55c479460ce57c8e91f08e5f86489b14e2c457c869612622c4cb8632fc6590e10e41c11e5189b20e1acb90833246593e44d43) (br 51 (k 8 22 0xa393723a4bc8685ac73a5e56489a6a17e2e455936256284a092f26e44d5f16709b21c318cb0d6254898bf25e27c9ba8616626c5c95f24639cd398b1024dc4793b21e156438658612542e44d89f4bc899222562fc43c7128218627c538ab23439c559364b84f8a115613e23c65a8625e2cc659362b24690a29226a524b92ce5640ccab13729e50c8f08f17e1acaa92f10e2543b8478b11722ad591c4324a109919250c5c902112032584188c915a27c8d08d26a2d83a959062475691371dd4105915a0b48e8950d211e4d89a9612e232c2ac658c95645f8e226a5244a8712045092e29257c4697123a23aa090aba81d4632824ec434b69550fa4748d0e71564d89588d1624948984dd352f42c4cb0b119627cc905d10e6192228e0c25847119625e2cc659361924748d21587) (k 8 18 0x23e5388f25639c8988993125e9b855a2e1622048784f88126c46ada22625e504e722e21c41c9591760c41d4757c59cb590725e27d4306315a2aca18a112617e21c9b0751722264ac3889b1962e53510717e4bc9b8a750c6d2d4204a089795f11ab689791350c850b93166a4a193523a5b42b5492b235a4d44d4868953165b5610ee5c45c5591c41745f9252da21c4a90216244c23458ab220430c64a3aa084482115a5c4658c912b11a589491020ad22446a825185e8952144bc5c8bf12a352514b696126a5889b94f28e54c4786b10e435710a712626c4f85586b2e4658c91122b41f49552411e5244a8ab2c5590951722e69a97f16b25ea1a6211250c9192f2b21ac898871622aa468448b92722f43a8ad0f54106489311a29c4d89f16632cad10d2be204bd2145842f5672fa43c39d2f10d21c2f42f4611922049522612a4d49785c8ab24aac8a18ab1929884090d1954d42049b0f44950f0ac9158c55))))
(br 134 (br 145 (k 7 18 0x519572be23452cbd12a30c60895925152304488ab1325348e8c591d1225188712a538234318c34ac8791d04ca3a5c4b190f1574ac29c558a917a2654f14429cc12fc3045385397e658928954dc2743c88e94617ea58950c60c3584a88cb1ce51caf8fe1ce184aa8992c243c5c89f2a49ba920e2604a29512f66443187f28e4dd31) (k 8 20 0x30c215311121e4408559772be54c5393510e2042353f21e4cc6593224429ca390f0d61e48385386b0f2b384297e608a90a311d146558839372b6564548ab24c2ac29cbd13a2fc9b85fa9a2848e9ce09f11d2625f8871469a9869284898704730a32c32c3592eab9611575348e8c11070f220c5384c9960f24c4b9182a385f9872c226ea690723a11a4d58306313e1d45089116a41c2348392aa398614e2f4ad93116a534c18c317f0c2262544c30ee2349510710629c17a4955931251c989723c91d07f14e0c24c4bd1861362a4468c34749a97e73a560c14d44a94d0a911a4fc2e45493512a55a8e14917e10ec08c14d4509868f85188d10e4c44949a8b52628e89318232d13)) (br 142 (br 85 (k 7 16 0x1ce2145388f11a24a47c9896f05e2145187f1c44484d4b88e2494408b488d1160e22ba3e5489a91f14e2049908714e47c1b44683527654ca2a6a194b11431ad332214c28595049c95129211a50ca09494d4544aa8a1a6a2662fc9b4c45442588b14e21c4da4a11a50ca496d12322ec594747cc10c19672962a51f1621120fe224871465f89b32460c4b88924651c23e515350fe5984687f1ce28c428892fcc3) (k 8 17 0xb114e47c469131362cc2644393b1625f85ad1f2762fc3f9862be45c26c469252fc839351171268994307727a45c538cb22628c2d4518972ce43c9d9862fc5491e25e524658752e22649d97b2be5b49a8a0a2650c8154ca38b89352b250445ca51321944d53908b89f264428a52cc1161dc8722e2a23989f2b450cb50ad08f0ca6149a8a91024684084583128c4b87f1525c41c42196a2149913909913625d2f2a623e919625f87388d0aa214a08891851364d48f943272524ad12b30a524409622265d4bc8b1302504a93246245292513d065292588bf192af8b51791025253530d45)) (br 161 (k 5 12 0x4d89f13528243ce70bd2aa43c4f88f1964dc5394d54c5593b) (br 77 (k 5 9 0x539071462fc8985f89a89344c9ba5e1464bc5394d1662fce708789f316978cb11e438ab) (br 84 (k 6 12 0xab13b1748b86b22629c4ec9189f95129c8b89192f14e58c879024dc4dcab2f420c4ac9f13a2ac9b9922cc21c47c31851a5e4ecc91532acbf) (k 8 17 0xab17e1dc978e70bf14e2ac2f4baa7a9b88707713e2fc438bba465344194943c39cb490f17e2a6a08cb44c2e44f94912632d07155166304648b917e2045642b9a110e8783b8bf1064dc5588748c711532c64fc8791726e30c5589794147c4f89b96f4ac5048996112222ea590f10226226222883292a88618871ce45d81083192204a48dead21e8a88bd25630227cb192b1d4648ad5d445ca590f0c225643cb0aea368fe2262fc45c9d8ab5843c83a89d2565541a56117a664911992de18c0f44897a21c55aa213b2b2aa8c94c4710b0a825e45cd3117911f43c95b421ce4c4bc873a8241820479524564899774cc6a4ca8832924c4bc9370832f22cca4a1e4cc2cc5c95344d5117329e1e4b192b192524568a78c92564dd51059a1e4ac64ac2256a0aea2a8489590da146a994b4e535)))))))
(br 100
(br 152
(br 98 (k 6 10 0xa3a461025ac8fa264ec8b94312d26a54438c3e97a24c4085088121444c7189b27228440922928718b115e2051d) (br 150 (k 5 14 0x13b13b1828e92516b28e919372262a62c45f8a323a21c4f8e729626e89a864fc8f917) (br 142 (k 7 13 0x27645c58cab8bf27645c8f95613650ce318e2bc21cc48a997d31238c588e227639c810bf1862bc588f21c631c2544d95726a5589915e48aa22561c4229512d22b41f44893b2c25545509115e9288530423e5584c86d38c6389d8ab0da7044ec558c15256534a49539) (k 8 16 0x6596716239cad85c9572fe2ad4717e44c62c388871462e45fa5e2b2322a38bf28244c0745089d22e97af62ae6b4b19672ba1225744e850881136255b90b24c84f8a11460e705e32cb39463897a2bc0c64185c9951624d8af1965242f53751c5593b54439cc88a32a21ce54d591171622b4a9947276b59131690a315e5e89b14529e65c1fd692648ba5e9a85acb983289b2ac19626d672d6b7a8e55c9b85f87f0ae38c9c8658e318e4f91354c2fc5c8a39462bc5ac2a937096dc89b4bc4dc97a76a18979171175a45798d28a4e4a489793329a13e32c5f83d15e5349193928a304bd292a88a997f12f27e27caba264e4a4a8626e44ca48578ab15a20ca894923e1fd694d525))))
(br 156 (br 138 (k 8 15 0x25a53c878e727611a4ec73a6625e1dc658e34dc928488b12769585192b13e18e2e4be97916d4dc39caca4a26e38c8392b1372da39d2f28e3faa208b12a2fd3724a4bc959361aa1b44a8c70c759c5c91a3588398125620e4dc8d12a5b44d85189713e26448c92937244c093b10725551137276a4aaa4d44d45e8912a215a20c4d9352a25f9490711224a8a48bf136254459352c431c5ac588af9672ca5e88b12a1621a95651ca290e15e254d59510bea0e31ca39510f2ba8a994926a21c959624fa861622bc4595b2ae5a438cb88c7674244adaf221ea48588b88c712a46ada2d65dc588bf50d1f) (br 150 (k 7 16 0xa393725627e51ca495b2961ac639552562e231c6aa3e9a84b8c30fe184499531722562e48f92328c8b8bd0a3246354af3142f4b091d50c4744487550426c4f8991431366b4deaf22b29289a8610e25248e9a5246594aa9255440c4089991995e4da8a6a921461543144d97254d3516723e50cba94d0892863144daf26a9623c85890f25653c8e94324a56424c5e87524a27c4491d1c44ac8792526cc1) (k 8 20 0x161304a884f89718a1443097a2244d45e93b0bd11232c870ab17a2bc1893528c28ca98ab27621c2a41c44487a5e88f9652c29ab7a4886a9712c22c20f44497a2c62bc439521521223c8e226a50c8f9825440946588333a544b389f15626c188550ab21e45c8f952225bd13522e43ca1aeaac89d9171592e26f42ac9dbaa58422c2517a0c4a331a0fa15428c8f87711450c6286218a5e82a9590fe2344d9432ca59c189221843164dd232b2a88f25c818c8b9595845793b2aa31254c9d8bd0d2a0a8a17f0995dd472a617e9d8c71812a2584cc8c10b15d4d284695712a5445f9491495e45d49f8af50d3518a839450bc9493546389a8a48ad354a911a18e146a394b372a184889515228c4c98a5151f08d2865e4b08bc95318e584910870b610ca887908a354a18a191f13628c1fcbf2aca90ad0a926a315610c70f22b55128aa4a4a8e94d))) (br 160 (br 142 (k 8 18 0x4d42fc359672d619c73a7e1ce9594b26648c38caaa8e22a51c549452da8f8569452f25544896d08d11345448aa20be1ac838af18e44c5f9520d541c718e724a55ca59361ce214a28a28a962c9697926a48c26c2c8a926a929131452f64d4918c347da721ca18aa9490b115a3046454717e32c73a861822fca993f0e31963045fa862bd2d1434cc22cc08e31aa26a9689aaa295abe26a51c488489572965549f9511512f228c2c49a8d510a51cbb96b50c9fa5a83923123286928b494525a564488a911225aa1a3e5587186a8c1322b68892a22f657cb7a56494244468a950d3b) (br 150 (k 7 14 0x751723543f892913302565151820d6614b889313e284a88518a10b9524c293b05c93689a2aaf91f0e71634bc1b4388c11648a949246162184c29791025a4ae8558b91626a8354b90ea388c117a8fa6a13e4bc9291328e47c38cc595315b10e54d132562e251d1f60543) (k 8 15 0x5096729e38cc29550a115e57cbd0e74ec1d4439590312442e44f951102468c287b12627c43936898518ad26e2e489a862ce39c9b95b0bf2aa27c8992f50d3314515a27457c839732ea524ad8d626e51caca869a85892f28a2449aa4629e514459570ab2c448cbf06a986ac85789d4bc53ccda261622fc4bcbd50d1f0ac8632e25348391f27626a50cb898d1526a4c15a42ac15e204910d244cc6a868a8c299b2aa63417a1951531ad689a8bd1c42f4a116317917a0c2b19131ac1d4a16f42f4898898d6d48cd897b5a4ac6184e9ceacaa20aa5c49a955286634508839711421643093a2465548989b2864ed152e45349b86318e2f44f8ab2a644c15e2f4a9a262b654c5492f16726e21d151564daf617e5e4898711562f25d4aa9852e22845593a2a639c2f5554555151525))) (br 138 (k 7 15 0x2ea0bf31655a862864ac50c6b14347c7f13326a13ea192b26c22e4d91f26ab889a9250f226c2e89909d1251942e89928c1e44c89d2ea4a84a8c589d1ac51d43204494838c597e50c6111d2864949bacea895915f23a26c8b8a39370965aca989b935116558839374ed430738a30d68388719619641c26c7f45c5f91d276b38a188b21e59c2ea3e5889b95124645c27c9b276254a1) (k 8 17 0x12a584ad88526e4aca892f0c528e545230ab1622e451c7f1614d41749a858996304638ab4dd17079162162cb85c87d12a24653cb59024bd351828f94312f12e18ca98ab22e5ec4d8319171172a49d98a276a18bd9431972aa4fca19522e5690f20f250d2d09b1530f2664bc9594d4a187196135235426c6f5352863ead24b4c10c50c72ae958cb06194b1f45ca6a28a2745fa5ea8a4a31a254de93f24a50cb392f1bd4ac60c60d2f27612f04aa89554942c51f5145142fc5889b26a2644a95631c6aad223e41c448629c66245f8af13231ca98585352861546d4b43149594315e5ac50d2d1524281f4589432562fc1ea6a1149288512b0fa214b28a88854949a95526c5689295518e3545ec8f92f17e57c852a44bc4f89309b25e2bc4f87915a9293507d554553051d)))))
(br 152
(br 88 (k 8 17 0xde1cc9b85097d30e59ca389d10e978b397b15928e9aa2e11621c518cb14e4dc558af0a31662443c895881172c58acb422bd510a3ac20e64c8ad2569a97a10e39c4eca1a7226c2044e9872762e49a9734acbf09b92b12b26e3fa6a4ecc30952c227c4099d0b78b523e094c68c5524b284d8a706a1e426c12873174268ad0fa06724c9798ab4855304524b686512a2fc32c4a8bf276a18c31472ce7148b88b166254b098a9c897957092584cc95913269438c4086726a628629220ca1653912aa889791f09f28e4bccb0ad25e5649c9868aa3a27648cca96726e26ca291323a30425c5149b94d0af1964f53914747c618e72563395116a44c5244aa3a628a388713e10e4fc9da3a314898e750d2d) (br 96 (k 8 17 0x2f4919553122e4ae90d1021792929295928e1221d43e89915a8e89591322e51c52c558bf0f26248e8e24f58111713f29654d1310d4dd692ba9a8638ad1024ec5593f2d654ca392f1251c49a8ab96b25e54c4fa2624a27c89a1aa185f8932262262ad3729e2f64e4a888516f12638c8724a574a6a5e10e54c4f8ab12b2ca2ad0d51c4e4b39372264bc51c40a3a25e44cc09472b64dd352ba4b51726c32c5c49b04085d0d6739172265985f94e27e51c9195d2b247c8b89ba269688e89143447c9193d25e434358899170ba32a2789690d22e44c992da598a993d26e5648f94e10a22c4888e88f21a3495e23e434a124cc5) (k 8 17 0x14639c918a111321a48c9110222c18e2fd152645584c8c717e48d3b0c716638cb39371862fc898e713d2564bc9ba462ac31c3d8ab186524918a2a1aa38fe17e44c27d472561ce48c5f8b8ad651c89a1a13a92a6a2b255c718a718e2ac27c4c96b28e45455a1a44d4307525e52c9e89917e44c9b06b1ce45cc494313b1ce45c4b89b8a324631c53a723c90d12322e434a89990aa604b498d2ba48823d2316a26e23d0d1666185192d23e44c8b92f264c5)))
(br 96
(br 160 (br 150 (k 6 11 0x47c8e9612f24e42acb92a612525e4ecb92a60c254d1d50c44c2ac5089d4944ac92ab24749caa212623c838475432a2898a1a4a26a918c62a613e41cb892b23a54d131534949b) (br 134 (k 6 12 0xd527e234ce95104e4a92aa5ed471868f89ca564944746191f12b51c918a88b4abe2da56d3509b1c64aca19252463190e54d4b09588310a548af93906d2d263442a3a5597e2ae26aa99872ce4dd13) (br 146 (k 7 13 0x13d3164ac9ba464bca98b494b44c4749b19d2f22cc8f9592562b258ca593f4744f4a58a5887292618e760421cac91f0c714e4ac48d531ce5fa7237a4dc8f92f5a5351531ce41c6192317e0630d648c9f1aa30d711562964f42ad4f0bf246a992f2a4154619632a64745492f5644ac5c9592ee4dca992309ba461bc438e72fd39544474539532b638cb794f26e47d43) (k 8 17 0x8d17b35a57c469553321a55904492b26d491070ee54c44c8f88f9132258d27a0be5253511a2b4a90593562343b89e9a706671cce92b10a2564fc8b12b2ce51c9191f5ec9a8428318ee6ac2ac1b4d59aa21489624a90558710a92246191a26a4cc8991f1dc4cd535657517b15627c4d8438c7156174188692346bcbd9892da47c2caea13e22444c598ba26654ca39366a87516a35e164a491f4d56904533a27a554c6b322b45549e83d31ad491315327a165593221d5511471671712d4a896d0b2664548a89834d5070b526a664548d547d39)))) (br 134 (k 6 15 0x1aa4aca695112b30c3d91f28e09f24aa994d23e51c7915629229c718d52862ac6191f29a5549592507115247ca6877186234329552564956721c11a49444a3a534bf) (br 146 (k 8 20 0x1361aa15c719262342a4a71962a65c46a88f27c60cc89792b61a41b5592ea47c4dcc527a1f94308d19627c32c6389b0de29c5109a92322e4f85387e3a8148912f57313524624639d830c52e218a1f8eada8a187511a1224744693b22e39d4b2b42f247c56a6a6182bcc317a47c9b93b0c30c6354718bd0b32f6354918e70f630c53a7626d4b17123e4fc9194317a9e8d62ac4ec4f8a725648c4d95b1692b64ecb092b0e352d3511d2462a55113b50c8704eca195b306569ce24639c4ecc728638c8714e26c112474549060e42247511f29e6043e89b152474a1b6a4ec524ad2acbf) (k 8 16 0x27a4bc478930c31121f46317e29c51c719530e324c9793626e23c5c87393d29c5f98a2b228e8390f26e13631c4c8e31962cc8389b8af1aa5244795d2c4c517a28e52d3545c0e295a462462bc6a85788f14e48cb11721322d458959172978bf07b18e24ca18c51c51f13f17e19c9694b2be15651c8714331638cbe9992da5445c4488e32922cc38c419491662e875354d284786b166524b683495328ea196a2925a45994315a2456512f0e62a49185c4e314e498598931710f4d50ea234c54f454c2294929643c57d4309f51c114b69990ee3885911730629cd68b52da3a8a91612da5d47185f9592e654c9f91e1c654c5594750d351672ae54c9f95f2da4f426c6588b11e2bd171ce62a0e04698a2a49a98e15e20c599a924652c8783a8c71662c44c98a3225253535428e6294b38c4b4a59b90de5c54347d1d))))
(br 134 (k 7 15 0x54c6a8ab91f1aa25cab18a25647cc197527e2d4c31ce1aa2f48a95312b1aa5192517324a5dc8395b27e50c5197939c7906b06b0e25e8d52ea29e57cad9ce30c30c559832a692a9617a2ac8a8c32fc30caf91f0bd28645430d1f2565185491f1864ac5a8e72fd411410912e21066a8489861ac3ca3e4cd47) (br 138 (k 8 18 0xb118e2fc504bc8bc93741c4695b3225542c52b57c20c3a9772a6354a389f18ea18a997314625cc49412f22fcac9af18e22e2c4d390f28a31c71a3e2462649da562a64ec539571aa27ca38c750d3507111a18643cb113245c0c6618770a645c4f8c741c9583088f90f2a22ce354a8ab2714c4937362684b10b111aa08b2cc8558b10f22448392b16724a22c2453728e0b34bc31c919672b2958aca4a3faa22b6244bc9912b22b62824b8831325e448a3e4ad3511f0ea0e27187f1062b411c3e8830ae224bf08912247c598a72d6588a883c89128c29cab92b2c49f50cbd16d28e5d48f9352564ec1e49d89954412e23c5692b1669a88f86313e104958a38fe51986091a6a4ecab09711e57c1687f1126197e31d49) (k 8 17 0x5194b12b2fe28ca598318c4f89b95621e48d530ab4ec3544685d45c43c8f8bd11f1662346389f45c9d82f50f15627e8f8a89531cea0845a762964ac53a46518c49592ae5ecb882a9591362e8538c721e45cc091f48c51a7a48819cbda764dca986195313e919170e721e5a49d96722e48c27cac9232c61553d1c31aa62cbe92311726630c9d9231b58124454cac90710f2a65dc5dd372c655d23544790bd0aa494628629121744c8264919174d44d8890ca494628168890d226c6a8ab0a226461286b083f92b1aa26c6286293545c38c518a726a3544c94347c47c4ad0f2769196224aa0856cbc99d1c69a9250e323e1f41a8a31862f44798a24618c9d91711e1aa11e48c8b98aaf84790713e56c95a6a26c39c2898b27647d432c46746293d2aa26a354478aa92e26dcf246594ac9255447909b12b2b650d3512312b20ca18d51862ac4fac22be50d412d52d))))))))
theorem closedC3 : ClosedState 238 rootC3 :=
  (br 136 closedC3_1 (br 144 closedC3_2 closedC3_3))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = true := hFq (121, true) (by simp)
    have h134 : c 134 = true := hFq (134, true) (by simp)
    have h128 : c 128 = true := hFq (128, true) (by simp)
    have h137 : c 137 = true := hFq (137, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h121) h134) h128) h137)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133)
    exact closedC1 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = true := hFq (128, true) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h128) h115)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130)
    exact closedC2 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = false := hFq (121, false) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h122 : c 122 = false := hFq (122, false) (by simp)
    have h129 : c 129 = true := hFq (129, true) (by simp)
    have h118 : c 118 = true := hFq (118, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h129) h118)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122)
    exact closedC3 c hn f1 f2

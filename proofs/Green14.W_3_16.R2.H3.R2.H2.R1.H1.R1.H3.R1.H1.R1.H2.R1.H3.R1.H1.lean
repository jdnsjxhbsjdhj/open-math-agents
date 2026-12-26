import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 134), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 128))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor rootC1.1 (Nat.shiftLeft 1 104), rootC1.2) :=
(br 93
(br 94 (k 7 14 0x26e4cc538552624b45a88e8b512d28c539332969a89991714e47ca1989242445690d5146204968b50a316a4b53528629c5088505516a1d4508a725a514428b2ac84987f11315c4682c83902a06a064468b549498aea1663548f85991f5d45a86714e8e93313522e4dc8f8b51470ae2445a94629ca5853a664857903922643c5093309f0ae2ac53a865158d4e41e44889f2262841cc488a113ea19170e213e1e45391a18c89) (br 85 (k 7 15 0x274448711522441c44882789323c1b4c594e11d6718f2f64443a8a18a951421c2d86f11e274368a94fc9697e14e08a4fc4991a27e9491148415211c1d83f21cad88128c2220fc9697e28423e24c9ba3a63cd097b23c47c2b91d11a5389f48c28e8892d2322a4b38c093f28e4b488a4227d3313f25a0ed17) (br 106 (k 8 16 0x21e4dc9a854a5223a48d5114726e48c52d292662464cc8c9290f22521e4c15948524229e4d45952924226e44c60a4651c9992633a12c3588f23243c2384888923210c59d3f0871e45cab208d0de45c9ba725049f829926898468b928e2452104789323a51c3f95245cb304726e26e51c438ad9354e4474ac95146494a1e0f29085484790e11c46a7e518b38ad9474e456cbd94627250c1ed37484b192329c99a3e08f12629d351121c44d94312911228c4991f26a898449824852d) (k 8 17 0x4384381e2b62cea792907c56cab8a115253c2b94b0a62cc5b1511bc2342d49aa529b8a39751132a43c91926a28c8e88987508d1221461ba6e51c338de14244cb38a90f255c5b05b21d1f0b5a724b4a289a9192524b49895b4dca383c88728ea5a2e23e0fc9894711752c4e94f26a998625252fa2843a89b8ac97b2328fae64cc21c8b91e17c31a462ea4fc4c4ad9af25a444948a1a96ab82d83b9361ac238872ae2aeadace11313a94894a5a50c428a143c24c4496f21e684a78a72862844842082b4a5230a923225a4fd87054a263782091952c878ab95930e48c8793f05652d2923a8b8888332b613c3b83da9e2ee5948f12645c909234cc9f))))
(br 143
(br 83 (k 8 20 0x5a8928450ea214a18b52f4888b91512ce69c214a189e1dc0b469c368790ae4741691a1a4cc84e9991fc9908516a5e83c92d0ee1fc4c86d1123041d51910a2347b15123a2f49a8572323988188127209a4e92d18225a13c4649a959282494911823f96711d13a294b38551123983f8f65582a91d0ee2643482446510a359250a65497e112172214268a1112244810fe10a2443f93244448c9587b20621e4e43c86b132598d5234234428b52f44994625a4d4a889d12250c50ce70959510f24c8f614c5287308d14a59cab07925256426a6a8932568c8218949751a43c952294b511610a2ac444a694526a139354a09522256711624cc121c564c09452a22441a49487911229a4cca085fb162f4949455448d1261724a45f87b2b221c608690c124c3c9521662ac608932a22a25348d17e5151914a44521) (br 95 (k 8 15 0x2724749489a8610ca3d87386510a4dc4386b0ee5485497514a152194ba83d17a59452b1610ab886d28c51c738a30da5ec1b41197b2a24dc8f10e1f4ab08d10228c3488509128e304338812ac5743088d28e52966172084429252224a44387f152122514a088d2522a4ac95630655c158a088f12e234a91221221bca39290fa444b30fe0ae19446877122518ab05587f28a1955108d2a488b324c8318328492d2564428e71524c8732222229994a4e8488a523a25c3b89d0a523a5189088e8870ca2e4949824e43c91a1d45a8a089117a25c264428550ea2045e8b510e1fc6b09b90310e51c7f0ea55a8607f0f64684686539c5a8a28a193f4e49992128e4a4a512e2143595244489) (br 85 (k 7 16 0x4f25221c5a8a30a324c6689d0a32342f4ac8a31fc2d421c1c8cd2521a44c8fa2e53507f13a2d4ac8a31728c84881c4872225d49b9432d48b8971264d48c8cd0fe478949392220fe4e49495105d2a24d4b48a52a49313a2e4354469511374640ce464b49b729a604a28970da3097f2223fa42264b3) (k 8 17 0x23c5488913a126528528991030e22942a911274b911a1fc564c685525a4448e8aca422141e45a89683bab61fca28b54d4931725e8ac86910a2a2908a11461421a4948c13548c8a908d19a2a28e8a329453c9f93725223a55ca09372526844e4968c1265510992721a46a91d11d24a1a49a8d50a10e5412525485489728a2d49686d10a13916a489110d23cab22825649c92911d2ae1e49baa211d2b23494506a2d49a8949510d252952668bc88d312184a692919a2445281486a8912a4ba9455452112d26a1aa53473959484a7a324982a4a186d36ea0917135286544b58934a48887384510a2a44d44892622e51ca68f2445590ac9470ee1c49a932444a319a08a5293a59933))))
(br 153 (br 73 (k 5 12 0x13513e53c4194b0d61dc2a43c8852425382f89109627ca78a91564dc668632d420cbd) (br 78 (k 7 15 0x2464d43b9570baa224d4831522be55cb387905709120c1397e2a4a70e62ae4d451ca99354b410a96a521350a629c3baa62351103f899114cd0f65281389110248c5a92d03f4aca187919a2944293e2ca4d49f94114d40c1d4929352324fc338aface51d1109722e264419031526689f16a558a1) (k 8 18 0x2a250cab88d1521dc2945a8a90ae2ad9f12e0d64754b03b8971525f8b53349080f8210ee40c1d85486920c4d45489111a204418750d64d8409350754441b432a5a3d84d4a987b2a43a88d15c3043f88d0ae448968551125b4a19392060fe54ca692525215446945214a88912941fc9693109911a428b52f41943047f14a2346f4928b9182488bd2ac634bc96509f1220fc6a8a117a6082d4bd172a88608b513e1552d04f85510a2840f982182968bd11aab8949ad2ca5448890316a11a5e8494a959c96a8e1520aa4749c9432a22a44896a2e4154468b92f41fc5e88d1524c8f21351822a62f8230aa2947f232234548428a516a304489191521ac3f2fc464418611721545288d1222f4ab52c4acb393728e50ca8903122206544a19722843164c4b690a154a88448f21aa5d4a385c9790f24291a5e86a9471224dc3549b30454919484a7))) (br 148 (br 73 (k 6 13 0x9691914726c2cca5a6e2a24d48b8a58971ce0ae88a720851824c8694b49085289d2421a4428ab8a1304548a796a4fa2628c538558a70c614e4dcb52f646523) (k 8 17 0x15b27e45c9b88719a44c5181593e2263345f94a11a11a51c3f8a962c558aa9321b4264468ab4fc879ce1130d65989f11326251c738548bf14a20c4f8e752c9faba3344fcab88d1026090a1822d4a11472625bcab89a94f22e8c8a5a7e48cb6a2229e4646dc609530f668439ca88bf0c650c8c8a12d4429021660d43d8359470722ac388ca0fe28c8526426444cb32962ac5a9170b35942d49f0f652a5a272544469251470c255c8888523a2344e94a1ce274608852225a8971520e71fc1e86a8a907a5c8739110c61ec1e8812d4a313913a26423c772421a4888889650ca214338428ee45cc127c53c5f8a926e45cab2245ecab9191892f6a39532ca4b4908bf08d1722d469ca39652fc4fa9e2965945f9214dc53ca192125a4dd230b518207e39d5d0b31423045a8835448e89a911182295390b930e5844296d17e445214aca7)) (k 8 21 0x5b4a084e8bf0fe2cc3c9590f62855117a4d44d4c116a182214ab8e72a4116468790851122943284911a2e4bd08d445210a51365049088b1522d455c528a9214234909592f54515f2222225641594a0be5643c8550c25e8b31823265444e8a51112d49086a9824d8b6a6a9685c8c117a234438a50b908d172294a297a305212221362d4a1a5a8185a8a517a5941664d44c89b28c4394317e968a90490d23547388d15226d2143c58ca69252722645149c937156a085a97a2a64d5111992a22f4529532f24e52d0971222343c88917a4e45749ca224b456d7728a2a52146c1ac498c10c1256354ac93222c8192115129e2f4888928bd11650c54a9a5e49b91a0bd23)))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 104)).1 (Nat.shiftLeft 1 96), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 104)).2) :=
(br 148
(br 144 (k 7 16 0x21e4dca088125a444ae89b9472f6d494b1724745b44d87f1262da889490fa1448e8cd12b11f63c5b91d29216e888aa27c96aaa27e13f26e9191d5248990f06d1524ad1f25a6a85b8a712627c3b8d722226c5995b26e43d05) (br 130 (k 8 17 0x2722fc6194b0a114b1dca983489a8ee54c7917e5386189f2dc1bcd994b32e2dc65cbf16d2b6db85b49a94e2dc2a24d4a58a129c5ba9e16ea193e54d570b72b615e2ac2dd4f2fc19a2bcbf35e28441a869f85b9110ab2aa5f441a9e50ca5a8e18626c539a32a61762fa9f9a30bb54d570c6286126548bb9992a26dc770c62aaa9aca9b88885b9512dac08692ba2fe2dc319a328e0d21062da574c0a66a7a7e5f8ab8d52ee594a38234932222fc57a7e6b83182a8d71762fc55a7e9b88b0a129e2dca393714ea1a4628665c6294f2224d49b9850af22224c47456cb08bf6055733615355c318b34dd3944c56c44c4da624d454d3717611a4d49b8bb16e5f84f89c95b1125393511326c9b92616e474b69372aa428b889b2c22dc5c4209516144c56d0b7136554b69372a6ab9421b32fac095116b2c62d69b96d13735aa898f2f698aca51d0f) (br 102 (k 8 17 0x2da0e49585f26617ea189b07317222c4e8830f630c4f8a113644843c9b93622c4f8831124991f15721e2a42b93323e2246a4a889b2f24c48fa22328598b91360ee27c6186a2222a85ca3e52429e4444093e264265650f649a6a13a21c2e87f0f61064d88b1720ba2e49590f0ae2043980bc7722c524b281092d112a091d26c21c3f8630562142f84582b0be4c85113525a4093a5b82b94f2c216c879232262244d8a924c8f89b90f13a13a2d240a9e0a21bc9b2c22822e4a98a085110a4984585f26a6541589312d2049d2dcb31426288f88508b18627c5089b0bf2744995d23e13a24d3526555) (br 95 (k 8 18 0x1525445789b05f2146291115715eaa89991326e25a8785c93154421c26ca894e1fc452fa14e0ee4c4b69490b68783e8ed13a235512fa26a20cae93110e0961f43d89b2ba4b4a586d29d65112328df8c4aca43caa83f8694b49895d21436a104348b321465498aca47c47ca485b09aa895d2724b4c50ed0852044e8b90da5a9322464cca985f14b2a62cc2fa6a554204348ed1664285c82f8d221e4cc855943182b06931267ca59352aa27e5988116a8889a8d498a2d4428a09025b41ca5a05b21c349110c513a5549a8852964ac5fc959352669f93712343c7706b26e15cb32644449c8a092b1491124ac4289d2053318f1310da1da2daa643d9f2264d83683b21e4dc43cbb9371dc10e2247707613c3692b1cc25636936538b4869172234274468ed112554224aa93f2155715526aa484e8850fe524b32265496e2da15c2d8a904e1942f95126a2ca51d3f0690da2052323e2ccab) (br 137 (k 8 16 0x4449a8bb126504204bb95d53c2dcb488d0b71762cc4994f314aa8a096950d570772864d4a8a6e2b650c24d4f38623e53d9b0b713e53ccb8d72ee2aaab8a78d70d52aaab91d6d45443f09f1aa5546b52c26c6286a8b524c5d8224c516a0d22d4228d5285811550ca2ed1f4dd390d532a4c462804cb317654c2cc4389916a27c3b8b59aa382aaa7258498aae4d456cab94f26a2b653cbb47d0f0a11660ba408af16e4444c81f89b0d648c314992224d4ae8a191126ac088231257426c50c2322ec187b28217929e9a95d112355950b76a4690991261ec579552ee0d2574851952a61ecb51f52d) (k 8 18 0x29c3f86926a24c4686326e2ec26aab895a221c12222dcb92d66a4b191d6d44449f90f26e475512922a8348b70fe2ec2a8d718d1232dc8e8d70aa4986291a2924c9022a24b4ad9370d54ad470d70f6284a989915104a1b49f85512b1eca9a6a9889a8c794362cc091d09f23a314770be26a6b84f88911a18a5bc5b2dc27c9891d1ae9f8c08c317d26ab2a6e16a55c9893551c5946a93508363c4645489f11a354768d70991da27cb726a9586ba8e2ca32e0adb313a1fc539474dd3318f27e58cbb9472fe62c4d49f9972aa51cc5a5610a2242b92d27ea18bb48c4e4a386a94729cb283294907e6fc3b8b2aee51d3743c6b13128e2322a46a93530226a4f8d48a118a578b70af18a8b8c30a913e47498a7e1fc2a498a8e958538b72ee51c314d3afe62c20c3da2e16e959ae2ac5849693f0d516e2bc4f93f2ca958c350c87))))))
(br 143
(br 144 (k 7 17 0x145226354a489b87722659caa8851aa4e41dc5395532a2f44291246419c3b88117a464464851aad092611a1722145faaa29c328bd1193556b09fa8a5246a9da2aa654768c28ed194554a88952243b4bf1852562e4428952b6c58e58b931257459d510bd5c4ca8ed515470910810ca29c5d8b908a465452d217a1f45396d156096524b4a862fc329da5544aa9a2924e45c84492a62cca9850ca21511) (br 140 (k 7 15 0x1dc5389334263cb49110af1565942acb591b0f2ada6a186544a090328a95845cb326e1ac448c317629c514534a28bb14e2f94f64c24c3c8b59322cc468c30352d50f051222264619162742045a91118611644461ad6534594a691115e3c89d14f292534468812665dace4a89c9450969755249c96729e50ca2a6a5745749c8952a2888ae96510a4d4a2a8231e4dc9c85d8a94d4a88b32acbf) (br 136 (k 6 13 0xda1dc5e8951862741b44e8ab17a1e45c8bf08717615e49a6a2da1a4438ed11244c6510a28e4cc9a8bb17e48c598a11324a91a1562fc3289914e2844a91b2462a233455a662147f) (k 8 17 0x2bc878a112629c2d4538ca18a2345a94522e1daa39124ac26443cb694f5e44491d0d51472bc53844986b392a0fe0ee3289aa9e26e474439170b34d4bb07b11620c15c6a99b16710e3548324caf44c0f6b69451720d629c4496b4744743d8b50b92341dc8e86b11ab39da5342a4198a729a112a89565f830c4c8ab12a8e8b91126686a9511022d4578c30be1ac264498c31dc224408ed18a328548932d21862ec538931dc2ac5a945195391872d60beb98654d44d4578c518129d2b0769aa2f44c86b95b11622e22cb3887224a792617a24c628b90bd10e578a113a5d89b86a86917a3b46516d2a255c33a9e59a262922d48993f1661722bc8d11d1795a44694910a548998a92f61247f0451722bced0b98831024689a8850ca548c091d28a594aa8b3544ab2fc4742a4514c898526e554a4a3a29e559262e41ac4984510a31499142224284c333541))))
(br 118
(br 144 (k 8 17 0xee5a46a55d2f22244fc9997b1115b54923a312664bc8710b72865e46915222251c5496d5743c94d614988444b985714eaf97b1372e650c3b8879335a4911692ba4dd950b595332e51d3729a48c998a193321e2f457d110ee5a4911692c2ca95162c26cbc94117e2ba5342eb3a0b21c42e8820b45e8b982d1224fcb0912b684ccbd95f4e4c49792da53491a62828a09512f613e44caf8ab15c438a107709b5cc5995e2822661ad6710e2862cc2b8770794dd7715f4750314e2864744dd231314cd493541b44095317a1dc26c9baf226e11257ca38bb17a4dc2b13716626c932a42eca59432be51ca992b15e9c89584995243c4ad3963c1dc9b89b8772a22fd2352545) (br 136 (k 7 16 0x2ca4c95d29a27e2d4a394b2e452c4f82fd81172244b509f9671672b6a388714e2dd052562d51b23a9c9490b9272172474bf077414a4a662560c623a6a44494b10a41513256468b548c534c696d17e44c8192309b0fe46c8196d59531) (br 156 (k 7 14 0x831662ea2b8934fc2dc5989113e24c0b4b78931aab38a588d50d0f09f2ae2dc498774cc16a5bcbf2665d5370bf14b2662fd4d2a61aa30c4f8ab94e26503061186504a997a959051371376cc3096705a1ec348598912f451c59834889122264a72bc4392b46c21d17) (k 8 16 0x5394317d312958a191d2ce51c9f8771665cc998b88632ae9593752c10a634af1421364d426d531171576b45eaf218a55cceaa24c84c84f89b16e2f5351e40fa244af1425ca2616614e5149b2262562cc999133143f81cd331362cc9b9492265b8999451725597e0a11363c93715115717ea29321352ca5149948c61a0a26648c57c44a5628626a26d0329229c9b8a593513a4dc558a710a5252308516e9597e17d1125fca498b2869195b2ce10a314a39451129590e46c17c418bf13e24c24d5f29e2a230695ace126bb8508bf4dc2fcaf89591b29e2fdb71120d2274428a91122fc43b0e26a136af94f59cbbb0218a18aa89430c517e4dd1d2b65a428a2fcb912698aae28a2a49895126a5ea2617a1a44d8891514d4b498126615e46c2bca91128990341541))))
(br 98
(br 106 (k 8 15 0x1310af14e9591922e2ec2850f10f3022343192b1061fc1a4189ad08324c50899b02538549761662a44c846899464508f20ee23a4aca717635c8752c46c46d8122e17629c579224742a4108492925c44089905d10226575296988104368b9ace52d3113728652d1d4649516526660424c598af28e9c84494d2864ccb6937474b0850cb996129a5049ba3a6551908123a2444c90f0ee2853114d14317652c579334c4aea468285c89917d24c968ab92d5048789aa7228513) (br 76 (br 160 (k 7 15 0x319432460d22cc419231269f95709309322e18d4b2d629c8d90e2d264417cb3a7e256d6859d1916b48c59aae26a474aea92312256624c8a625b4a29514b4bf16b266594268398511745ac3193309a4288909191755c4d54913510a969021361ac3b9160fe1743d8ab936274458932a422e4d49ba9255c918832e45099a0bf35a8c898aca1a45089f94f2e621c5091d46d050d709b1522cd9b2ce1664b45caa228513) (k 8 19 0xa985c9692a61ed571450c61e4b196923656c9f94b226349470b48695943d92617e48ca595340c2e444c7b15725a44c81aa62353914517252ca784525a1222e47b0b928a46a32312524b691b262236de8a59232564c44c44994b0f467c14ea5a0624c24ca59030f5b563415c3f89316e4e4cd16a5142564d4c8ad254457c8799f2ae07aa88cd081893545674c56514510a2ae4d4a29022ca0f4428cd4c45ac4c5032369ca668e8a110304084d544a716e21e1349f8879435949b8548b719a594d49994cd1d22610f226ab8a886f2fa24c6b8b340d390951522cc18d3317d2be2a49a8bf1ec5dc4687b266488a18b59a52964e4a181a27250d5f26e8e91b4644e48989b28505)) (k 8 14 0x168bf2262bc2148993a29a11626c3ba724a83989b26e0d23689528414e21c8b89b19aa085a54112a4282e444a8245c879190a99414d44594e255490892965246693512a4652d204464b89410d22249c88d15e14e1e4468b38954c466aca1363344488d15ea8a3a2821040744488d17e8e90f3121449f84aa462664c4919132bc50a0a26e4cca38cd2a235c898c089d05a2442a4578bb1ec9aa3207b262464b4b129c8a3844a6e20c0dca723244d411672364dc5245b8891365a4cd15126e48d1311b1525240f62ec598f22a5311412b68ca6a0ee16e44c98889aaea0a0a4089c9031490425049c8894fc8d92315f0a914e14e818af35c2dab39a327e9ba661521a42545cd45122215195951d1052a24cca389aa2e47408445c9c88b89b2ec6b8af2442dc1494b13a2bc44a8a1660944287920a8ea3226e0e48c96d112474a591724644d4123493)))
(br 93 (k 8 18 0x1312824845c8a113a2322ce1dd5b2862e24d4b38d553ca388c9212924b45082b98529e5e8d528e9b82f49c921142445052aca715334e5bcbb92129e08e881282234b7464509492424b5370a115e51c8888291128e908de4d88e91908925a4648106f2a4bf0d517a2244d8ad8d527226d5329a11a48455d512928c93509b4741dca89651473549aa5a2fd0f1972ae51c4f9191a330650c2794753c9b8414bc89d12a594dba6e3b88888501d10a5486d2665fa461422744c44496708d08e4fc96b0e1bc8786a92d11a24d3726c4d44443b93f282a588c94b4dcbf9668b85b97d15717a624a9a6248c888b690f29650c8293725a4849caaa2a643c9b94130227e644b0a724449689d4d448c988b72422f447454c8e92d48482912a28908812224d4b914b08761c6a96716155c3550f14128a2a6504a28d54c51729e2242a2bc91726a2824d5394b459ccb97729a4452156d13) (br 153 (br 78 (k 8 19 0x444bc88928a544988af97f28629c4c92b29a51c9692332e1314ad1113450c9b8c655410657ca2a3232e07c27d5f0e62ac4191b56c2dd4f0930772dc9b065cc090315653a329b8b59570a740d434142a42a448c4d4349971ac7755c2d49a8348b904d0ae4ac59d3f1ac774445949a9194b44dc828cb83b2aa538a09110ee5547f07727e6b48287f0422a44685720c9914526a2149884d87f11ab488888d4644b46d07f2a4ab2fc2144984493e40c548429024146b4409054c40d23587f1062ac2e52b1368899a17e16e30c0b1122a495) (br 73 (br 83 (k 7 14 0x12a4d8b717a0f669cbb8d52d650457ca891926d3709b97f0acc5a962ac65cb584883a17c4144649089526c5e882921246474a95b4508484919521645e91d11d5543eaa228e9aa061224845a8a112a1511aa255190d21ec5ba961514642b8891351528292105d35c3486b1364185fc5ba9e0d49a8a948c9f131057474bb92116d2a246c41481a422854129a2324d45c54f0d629a9b88e86926a4642f89f15d4b0bb8b74dd2305720c77) (k 8 15 0x4845a8831560ce2ac9099712a0d21e42d93e5b90306f12a8b87705b1565c49a94725a20a55cc186911a4fc334ab2be5b87753c4c45a49a81f16e1f4a38990ee358548770a92965249c8892dc1dc5f2542548882d1361cc408554390d2bc8d509a4644643e89b2aaa8a420f22543685311713ea599b0632962d8892462ca204a9334d70572822a4414a114124247444846d312f24b49094929a9f84a9691025344686368c8b93609b29e28a8c96e6b88183099a11a909562d537)) (br 95 (k 7 13 0x4087f04e4ac204548851e44a8771395540722bc3d83b2a41dc7f11125a4ac5489526c3303b0f62bc2a44195f29e1ed191122b82d434a5608c829430a88390d2398890890ba1a4158531b43389526c2048e85728a414328691110ee0e45c8570d2e08b39510f210a3686926c2a8d65b82f95116e1fc9a8c691d06721434ace10619c26c8526a818a493513516e46413ace1364d5031b4ab) (br 74 (k 6 11 0xf62224d5532ee046488ab87f26a26d6b2aa16720a9889107324652cb0ad6555650bd0bd594250d517a1364f8b72241ccb589886b28e9b923296354aa82997a15c61) (k 8 18 0x2ca07cbc95f12b51c474bc98507f354a88b565c244244a28d5085812aa23a4d4988a11222321941f9312ae4f83489aa220d2134812622625e83f89f264831352725445c86926226a5e83f9323d8f22ac1545e8b29391325b87715b5b41eca08a898d20615c9128a1032fa4d488ace204c795631a1e4398ab94b1dc2b8892dc1025f45b8552be268890911121dc429031b49f17913e504d514b1aa57a3216e2146a8af17a4dc558b286aabe4dc3b09a9514e45494154c20ca98b71dd1b155112504a883d89f16e2f4b588157c204a88b70af17aafa861b71dca98cc8a9112b28bd4dd1d0c0a32554a68a928a4d4988a116e1521546a8ab0fe2dd3748d050ab16e56cb68af2064dc1fc3597a28e2f48e94d2f226e2dc5ea0a13e1ac9695d29a5e5852142068eaaa2be5e428448aa228227d1935521))))) (k 7 14 0x514a689ca6e26e9a9530952922be8896559c5045e889272444bb9454842cc6aa5a132594a083f8af09e65c29aa65f89094326a4c4a49570bf1364d52d0bf5950f13125a4d488a061321e441849952126bd8828a79111e4aa91629e5050348c5a4b689a9322f459c5f94b06e135311031024b46a8bd10ea085c8c6a6221c5ba425152b)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 104)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 104)).2 (Nat.shiftLeft 1 96)) :=
(br 136
(br 80 (k 7 19 0x9917213e4988f9332ec29c48cac8f661c488a328231253c9c85520a1aca08831222cd47121266244a0a3e1531e4505471262665a4ed57c7f04d1da2544cc7685b114294768731724f8a884494e2544b49ca265a8b32dc2ec8f8b92422248d18b24a2948191b2661024e87723e2ec4c8908891da2748282a89d1722449caa22548d0ed12a4cc4f8739312ce45c7729e2cc5d96e6189b04f92b26c388b508e154af93317230ccd) (br 92 (br 102 (k 5 11 0x598790e626c4b88b09110625c8f87111623c992061ec4949a87b2da0ee2ae9487b10640c47a665cc9f) (br 94 (k 6 16 0x3a84534a2945b91b30a11aaa898af2634448538b714629438a4227c266504b691a47c9f8630e24289111726246c388912265b4ed) (k 8 22 0xaf1ce25c14d3512325609a12c732362644496e16e8c8ab9550924ac4783f1ce2662943e8892dc4c8738994d48c86207e14a2986924a10a0f4494258851cc318a32dc2dc4289991f5d5190a51ce114348ed16d2aa2aa4953f2348c862ae82104e8a307a4d49924a214910b708916e529191221d44ca722ce47d2106710a25c5a93509726a5289b0a529c20c318a70770ae25c5394b1655055d1364c49c8b53b5031560550ea54ca09252ac4c8a092505295157d3325247d2116a0fa1343a9330a510a5b52116a5d8891da408ba9190f65cc478a391f1ce40c479462fc5545185323253c51c912364ccae91f0da2945f88c96a7684f8a323e22c488545192925048186d2d48911923e2fcaa8a526a9c88c94b2ec2a25d8b3484c311723647c53827c710f62345394a464494538712324cc9a93924415c9c91b1124cc8f8768a328227c948a71568c9352d44285389f27e47c48925484d7))) (br 76 (br 102 (k 7 14 0x7725659c9f95b29e25c3996e27c5589986b13322e6189f1562624d41d44b9234ac26a414a79131dc9197e294b74a41a43b8e713616e5a85843987f0da26cd710623c3ba662944e92613a25435828c9a8fe0ac4a8391565f8851262d51f) (br 97 (k 6 12 0x8c8b70fe40c20c9f88f1ac8291715126a53c2d4388a511a9f93325a23c8b85a86d10a4e42145aa662728b9129489993f08110e28c489595449c8951591461c44cc9f8bd0da448952d51f) (k 8 22 0x26c3b90a2243193527247c488ed1590e748c5284522629e3b489a7e5048d855a662661ac5294b1022ee505031fc44ca99414d44cc3b92328247c8d97514141473a322964cc2cc558590ca40c829472448d0ed0562943484524644c988a796132e3b4899314fca091b26614116e3b9032623f8988a59c92144c57520a8c8328592da554948630d246aba25620c5583593512e2052928e2cd2d2742cc819232824acac92912214125c438c64d45b89990322651c949365a8ae8b725a2143b45989b08d91d4e48994729217e9995117713e948a51025b9352d4d712607d0ca294ed13120a51c8191b29c8f84a9bd14a9a88d0ed1051da1e97511a4885b87b12647c9a96a21457ca893515126a53c4984288914a5ba6618c388b54b4bd))) (k 8 18 0x8f1da20c598828fe1061a48d0bb4d44cc4cc952da2948292511925620c59aa24d49d0a494122e4cca58bb29e8c8999471765249c95114a9a96a1661dc12c892be0f24684e44a8aa9a82cc3f8e72061d48d0aa26c2cc3b92b4644489897b23e5b4a883a8e720a8caba4e81c8891ce29c5d84f1662944d96a5f8b287b1122d4d71260aa49444cb5133414494919332561262ed4717e22444cc297524a5051f1fc4e452c8994726215cbb94107529e414b31563f895a662fd5f1411411464cc4f92622e1dc999769a8518bf11323e2fc52c3eaa21a88991f1462fc250c217e1cc148490e2614751334145843a94717615482817645c99af23e8bf4d4792be2148d2f41e4498a394f2ae2748d87929230c5f82c8c313a29439c79146a88b547ccd))))
(br 140
(br 92
(br 144 (k 6 18 0x302524ac95113723650ca88a9256c68bf1ae2249998514515e524739762dcaf85446185f8c350d1f2662dd151151122ec5f8e748c504a28d70812ec9194b29257d4d) (br 95 (k 8 18 0x14d092132224850aa3b49a8618ed35a26494a2a4e45d8a88e70e72dc3d8c34c45443a91505d26a2143927230c610a316e2645109d1862ea4d4468852649104690609c518c31ce0ba2148a83a8b510a4c55926a2664d4c31ce2346340c558769451561442e89909928a4d47689d1841445b8994e41321eca0a2a5149ca6210a264a4846aba17417b2cea08991ce9a9714e49116a3681545d9292145a4189572645d42a8795442e94d1591765349a8551125454503a8852064c95717629cb5204102a69490d2654989590b18813b45389d21e9a92916e129204ba90a2d4a9) (k 8 18 0xa92be184488428488830f66284e88518a2a8bb1aaab85389f0aa184488a928a4e5492a2282544618d50d518648cc540c15e948ed14520629c57a462149b85583f47c174a896b2b212c918ab1032d2409310da2822bc8196a252428a09392a22c653c9a9290a7a524d44591f60cbaa4643c95857a628a9aa10a2444598923e26a4a56512b23e2d442a8222a48c8186d10a2643a9aa262144b731425c7387711529a244a894113a22c94a3e22a40c8fa56619462621dca492b1154a48183a96e2344284e88d0f628cc51ce13e2bc4d8204a68768a5a5251876ab2a89520ea46cb49512564cc948610e28a93935479)))
(br 84
(br 106 (k 8 19 0x4dcc296730652c829412461021ac3ca6626e47c919052661ac2089b0e70d6448710f232899828aea4681e5332b22a287ad223e4ccab93722e5349a96d11729641451a824c53918126648c87a4221e50499891a0a20a264328a32962bd310251124a49897560440d590a1ac245c9a94d14b20a28cc09a90daa084c97d4c5390990de4145d4428872864cc98935131414810b314e39c694c69051a44094d185693144b84e4218795842494121e10223a4a51f0b650ca092325652499aa246cb5) (br 98 (br 73 (k 7 13 0x879511542742b966252144a69391370f648d3126a5944d44dd4b5647915922e2ec4789b1ae22ea592313546c871390d21ec5045385d29a29e5a53926a8d83d91d1762bd3301ec9929ab286923a91a0a09922c8791d2664a8ad8a597329e9183792347c8781dc4886b14e1e41dc538914743d932096144a88ba328828ed23ca3) (k 8 17 0x1849890f1162bc348ce97526a2744591b21e409052520f25749888520a2ce41443a3628a4e8a089118328223c41a9221c65d5706b90623c48a063584149aa361e4a88f611b0f24a4e710e10e6b93608626246c9a8c2274429050ca1a40ec4e8d72b2194348ed1e42743c8a09590ba474a28950caa48a0891214174b09232a220448a0635891935065184768429023d810a5d4810ca1ac790f62828d9365388d89b91f4749a92915128a45d5908314e2823488f122a58538912368288b88f14e144952cc52ca28a59512725151d0f629e4dd4919128a12b4743daa256d0310328a2448523e2465f4459632922154128c99)) (k 8 17 0xc25749c89aa824844e55111d13a4c461529145262244352c254415c4e88f2528289516a26a5648e86912a2d44291f3b4991412362829c92108d292a8905252738348af20621c7389b8e70128895f41d47c9484e873903415512ac594a489891d11a584a48ab4cc449211da50448d5114946c7396e2ae5449c91715109d26a5449315e48455a662ca5445187910e5245795916a9485b85510a28203a2dd4b1494e4a89211232bced14526a5445aa3e2a29497e6b95b)))
(br 106 (k 5 14 0xf2126409410e2a589b11213e2bc4990e16626ca30a3296618a712a1590f25183494b12a564a723a62905) (br 98 (br 90 (k 6 12 0x45c359862dc2dc8512623a47c949592a25044dca0aae45cb314618628c28d2323a8188e90316923ab887691d25a40c408c228c95) (br 91 (k 6 11 0x1512865249693923a1414c4de88d28a1ae2cc2043c915114930c30f2414e725a2521e4969411a49d12d09d25a4094528247485) (k 8 22 0x7391f2362724d4948310925043486110a2749694517126a50496a625754b15130a5fc48d371ce43cb385d1da11b2624888520c3d97e25a5743588191513a47cae867245591231231ac7687687f4e45747393a828a087f2062061dcc49412741846b4a488f5045649889b12620c828610ea1944289d39c9125a17e1142e9592ea4b42d15926a275451330ca19ca2a3a4088a88f1ce2149692a1314b448881a2a0ee2344b4851492444d44289d25a3c85d52c2344788312d2069884548da824291d04693a4549c935244bf11d2724a82b2ae97534257c9a9394dc5944ea36829662b640c8f92926243c1ec6184125247c498ac8770de3b4879491262348f87b1864894154447c18445967504a892925621e98a2a20a4d4b19314e44aca590f2724dc4991f10a8e8988ac9415ac8ea8a4b4a3))) (k 8 16 0x4549a88d10a39ca088a9352ca26aa0ab24144ac8f9c32665ac204e19052d602a8a1024d4738fa0f25a46907915e40c288a291521448cac9291152144515928a3489b96b2ae6349495d50496a620ee4dc438e70fe0fe3a83aa0a4884545b8810b7102948b38b711a9a97e23e4383e89f10211f204bf28c2dc94a0a618cb92920a2064155125a4d4a285d4b2a6626263c8d9732aea892d26a514b711e6b85144e48aa825446123a26647c8e88e9290ea2d8ed16e082504852044744d9221da2744887696e6b84393310256ca595125228c28c2dc7545447428c4e9152045b9292244a98624cb5)))))
(br 144
(br 92
(br 93 (k 6 13 0x8f8e728e4a44fccb90f26252491853544a18899362ac1ce534a895624a2041a95218c4d8c59332922e651d3f3325297e08d2f63b90f13e14cc3) (k 8 18 0x2725a4a888126216ea987713348c35c5f87709f2dd590371461e42bc9984726cb58418d748ca98773542fc998b710328e30299abe2868f86a88d1dd412520e7342554d288128a548a19510f230c458a30ce35ca51450c625cb694332a5c46542287520446a8211a4e4af88515e15650c3183494113e5b88d2f5150af2da56c2e84589f11aaa9490c327e524a894a45529224a68a490323e19c544a68e71522bc5b91a0ce2bc409151564e4a8a5223e5dca88e70ee40ca51792561dca28312822041dd152a222a3c88914108951c8a83b9160ee5196e1845d4a69512b228ea283494106a5352517529a204852a4bd15509a4a41645984f39c8f82e92909e27c4a48d9ce47c8d17b23e4547713322a4a4a887706d0622a45192939c1ecaf26cd504597a1e49488913e1164ac50549252614b735ca7))
(br 80
(br 102 (k 2 3 0x24c828c3) (br 77 (k 0 0 0x0) (br 106 (k 6 13 0x23e29c4dc770d215627c712562345843d9331262442091f2e61fc3b85843f88d0ee53aa2548439370ed57ca88771511c4c3) (k 8 19 0x11f17639c39d6112d0e620c8188b0d21ac4b8ab13e448539532822249c8e713e9582495524a2e24949126212b20c2494d5644dc5cd472d648d4901508a1f44081695529441449225510492a2534768ac98d22a3b41d06b0f61cc258a987308a1ed6116624c5307313e2ac249130d644abe2be20cb089b8e713e26e51a56106414998ee3882d22255f082524ed13929243ca392345439c4f8a7137246a49762c250c4489f256998998930a3a72524a0a2a2a96e147256124a08774e4a88892340649887d1762dc4f8c0959176248ab0a31061124e44694e82849905154a907511f29a25650c2eca51ce154854a4454af9430c258495a7212507e1242e91511e369050c218124a3697522a544bb08128c890529514a44a4b09432ec711292a646c4dcba96722a21c4f89494625c57a5650c25cb32dcc3))))
(br 102 (k 5 15 0xee2a29b95b28622c739132562fc8d8ab2e640c598a28a52521fc9585287f2fd1f) (br 106 (k 6 16 0x1951f2c254ca59972464cca190f0914dc294579132c25448796623e1c4218790771ce47ca38332bc9509195e538579471ce4d857826b1e2b27395526615f4cd610810822465391324c389730ee0fe4accba3e2ecbd) (br 93 (k 6 13 0x17524644c39c5049293f2ea8f91310c39c429752b2474a488733a254768f21ce10e1ed470ab0ae29d331592525051f2265781d91308639c5789b8e747ca38c491d0ed2b643c5453744c4dc73a3e3e88791f29cbd) (br 95 (k 8 14 0x49462c3d97a514468aa94510a39c5ea820ab29442a521391e48d8a28a2aa25dd4d0bd125544a2a8223e204348e720a215291fc544828812524744389b15523e494429450832d60aa1ec8125c1848912b24612cac9450e72821ec30a3e5197a2924a4518e72dca714716e2f45643194d47c5dca395326e4a44a8c5a5617a214af94d12aba8f20bd2ee34882945504a991d0472353f0ab10e1e4a288e96d2941ed490308792824b97aa88a38be8390ee4cc479061ec0ee599470771eca513626628e3787d0f65581ec890d21f44b97a23e2f4a72bced) (k 8 19 0x30650424caf08b46ca392b2922824948e95114a998810770ca24d2906929c514429250810d219492ac2524bc8a29412b244850c95906174604a285d29c44ccb92b2c25345244b94551c488fa2ea1a88918921e26e62d4128e1060f44884315eac94913f28e2442a695877534a4aea1265cc3f91b256a290a26e5d4a69432d644c50c89ac2286958a7159292514a090a2a85591310a0fe35c7712613e48ca39432566244987b20c1ec9b8b728e4494a08929d053b41945283e94e26e554a596b2b629ca99671dca18be94729a2041a44f95f0aa7694314eb08928ed14a95a660fa1fc358650538f62947388d2245652b1510af1ae65c932921561ec3583d8ee0fa35d2b3b453a9a28e154518a708924c28e25c8915628c6b8a749429c44aaaa0a3e5e89b)))))))
(br 150
(k 0 0 0x0)
(br 92
(br 148
(br 102 (k 7 13 0x13513a28c22c9b1ae11f1dc4d88f1026282f9252921542887385506252492aa220445c879512664e427e4288b2724c8988512a25198a0d225d1502b22a4c492851274b71251390aa494511020ea5451526224a1dc9d1424f8ab) (br 95 (k 7 14 0xa22742ac2193f13a5b46111524a144309391dc2745b8852ba2d4a90512722941883d0c212e1445b85711a14e4d44e96528215d1f15e39ca916aa885b87b1ce30c3b44c95d26a368a94c4292534a52ae39c5748526a152574b508d45481) (br 137 (k 6 13 0x5b90f282544458a52722045a8a90a11462bc918994542ecc292b1121e45a90f1412e29c8a790f14219d1535452c549391312566a4a095e2824c51723e4dcd7) (k 8 17 0x4e45088513a2943d88b94924647c47c9c937544d721e1da2ec6297115e2148a82186b0ea2cca13545746444d98d2d2b68768a12b6958aba6226a26a618b7136878b595b11f0f62bd2b21e9c82849594748c4295b21e8a8619471063161aca392b10a284478958bf8c0a56aea7e29d231ce1ae53c738811124d4314d49972564d473a728f8449511473569c93543d8328c35cd887126218a3594114611228c549352d42ec5388908914e23ca78551ec558a50ed234524539ae314314738c31424e8ad9430d62cc9b83c89f4ac1e4628992845784b8c30a61ad492d5510b50bb4fcb18a78990f64ac9b93f22e58ce709f11a25ca38ed16e28caf0d52aa4d48baae9c8628b513a55c53cc594711e29cbda462f62a45c4a0aca51c2d454aae958628429592462646b93a1ce2d4a88a913f1521cea894159435d574ac6b5754b))))
(br 152 (br 102 (k 6 9 0x9914128e2ac99a060ee26e4d93310223c4d4b28a09352ca22c991465b98a0e213e2fd031332142643883f2662dc428ea2849d) (br 95 (k 6 10 0x9110f16e3c96b27224a26426448a821e53314117a0d61dca38bd4d44d42dc9929d150992661a4a38a927428c55c81a5644c20c9a88111e26c790af1862dc9d3b448cbb) (k 8 16 0x1da4cc9180594526614e354508bd0b32a4a28b73142143a933274274a29da1da9ca5628e4944e4929373b4548bb5cc23c738b726e52c574a88bb2b252c4fa464fc3b4594a289b9652ec29cab9da919151dc52c6a93f2722145b8618631ae35457c6b8833151513f0d54e41545b85b96722d153b42143a94d2823b49d0d51da2f41d4371066044d45516e5381bc29c3d9aa628b713e54a5608b2643d8ed15b27218c9f9aa40c9b90f26ca309d26a2044f8bb1ce2ea144a68811253b4998e295323645c4cc76a4a9c88516532a5d48193509113e4d44ba2e2e61dd0f0a131a654b297526a43ca34541544289c94b0ba21420ca31ae2bcc52a4bd1e40a65789297a35455c3b90f0d721e55d7345414635c5b89d1da454ad8d628459c358a320c1ec5b88b11e1ac5331456ccb95329a4d4578ed0e722e1745488d8d66a89d26c4544f8a12ed13))) (br 102 (k 5 8 0x1ce2861b51f1421ce45c8a86286285a45d1f142ac85b84b8bf1568f89f1ce9a949) (br 95 (k 7 15 0x7388f0c62645b8891362ec17613c3c95524a2947691a26c449522d418c548a513622418c738a528626c5aae20822d44d932308818a315e2f44c82a8c213625cbe96316323647c5189b0c25389286117a448769765483a8991362a4b550430c2ac8d13226c2343b94e2a42344d8a92b21dcb897622491) (br 137 (k 7 16 0x1062845b889071142528e711a4d42f412c5993524a2b9222d42449a8a314a5484c8bd14a43cb38a316e35cabab645c504578411461aa264529128f8a188d9431bc5b8ab8d554c43c488d512e35d3545411a26d710a62e24f8a52a2284bb) (br 81 (k 8 15 0x10614e3b97a16e144ac8bb2844d4768a740ca08388d514a5349a82593514e4889916a35c8183789911230c20d812822dc5293f56c564c68a729656c55c5d4a086325c5b8a72f457c4597530653c53853a82819da9583e8b513218455d4f10312e35c6046b14e488a89752b62bca2aa628429ca3925136879414545ccab9670c535c38643cb9a8e23c2f1ce29c1d43087113230c55c379220bd18639c91142a6835ced2ce2f635cb3a2a27e5487385d53d411dc55c0ac830de25d2b06309926e5cd511510ba0f63b445952a08a52251f) (k 7 15 0x9a87b14a14a5489f11514a6b8b51761da494c694721e4548f88f8a518ab88bb1c46a84d84d86224a43c6b93e45c1dc418890ea2cc1dc9f90f22e4f97a4885981eca529c4f8b7176508879432b65bcb393328e224a08a697d17d2a45a8e70e74dc40c9b8e75d4314418b74fd2b0b31761dc9593345c50c354528891573b52b17613e285170ed20639cac88924a354a39171762882dc5298a20629c5b9da22415e768bb45d710d52b651c691e54b)))))))
(br 102 (k 8 16 0x4183514a22c3d93227c15c3487b11628c528b3314314b091228216644c210b72644c44c8ba29e4c4309410d226218465c188613224c59d1741e4348b726444c87ac2b292626e5442644096a35c4cc5996e126554329050c22d48909923a1462045994f17e62531315491050490d2b089918a1065944f8b716a48c499174fc2dc4e8c543ce712525614a2d49a8b28ba4955106516a494a792b50487a3e1264d47387f25623a8f88284caaa494674c08990d247c5a925145414e44144e9390422acaa83304924a4e4b5266314a1) (br 95 (k 8 17 0x6283127e2744d4b08c53b49989a9ae1da2825547693a21c4496e2342ec4482513a528878c38ca4dcaa83e8b723a1e8255241f4204a523a2b22948ea7e8f89284483d13a1947d0d711e1dc164c684a25ca50ed31a1744c91d5045945385d23a625312bc5fca19812264dc4691d0b52ca4d4919314fc829ce0d22dcc09652de4dc6b9570a51021021e8ab9471ce5b9252fa9f8418d70d62dc4d46916524a4288296532a1a4c094113f2ae51d312bd3315724a898be9512828f8308812aa4145293509b10e294a390a14a4742158147d0f5a4564494a49052fa24a5258d0e727e5256121e6845247387387aa89023020b434a822bc4fcbd95106931440840a4a98aba10e15c3e84c83d47c578b51ce2aa0f65642b86516a8f91d1ce288958b522653c9f8e728e43c358739552c644c878a2b088e8b52fa494348b750539) (br 107 (k 7 12 0x22e47c9b92327222e21c3592b0eea58a09650715745292b2724dc8f9462962bc8b9572568988998727e48c4d5331231464dcac91324c504b495d26226652cae94155c52aca07d5454907d2625796e2a2524628b726652cb5) (br 91 (k 0 0 0x0) (br 98 (k 8 17 0x388812824c4519052ca1ec8e856489905174a696115923a4149339c0f48295923a4fc8f8a090f23e4388e8f66a88f89303129c4c49d16a4c88f94b21e0ee0945913a5285192b22622612657aae51c24c529314dc20c898899662ed1706b2a623e24c4ac4189b264529464153f1511ce524ca86914a0d220452949604b093143d5d03115128c5988114a2621e4a396f29e578348992824c44095714a21d130b31652ae26c9b91d226988348cd85921ca1102878a58b31021ac55c5294615e1a45288147c82a7eb488e8711aa2942749915732e50ca992b28e1265791752d3308294b1eca991d0bb39c5747383d2b624caf1472ba1ad6118106939c4c88e88b2ba2643486d24a604415045743d86d0ba2d41a4438b51aac096d28539) (k 6 11 0x8713653c5396529247c58d931370a74cc8faa210e2244793712647c8e847c5991d5447943c1cea792327e47c4d92b05523a5245295752c1ac348448970d229c8329221426c7686b2c22847156455c8787944cb5)))))))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 104 closedC1_1 (br 96 closedC1_2 closedC1_3))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 132))
set_option maxHeartbeats 0 in
private theorem closedC2_1 : ClosedState 238 (Nat.lor rootC2.1 (Nat.shiftLeft 1 151), rootC2.2) :=
(k 0 0 0x0)
set_option maxHeartbeats 0 in
private theorem closedC2_2 : ClosedState 238 (Nat.lor (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1 (Nat.shiftLeft 1 119), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2).1 (Nat.shiftLeft 1 134), (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1 (Nat.shiftLeft 1 119), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2).2) :=
(br 106
(br 136
(br 113 (k 7 15 0x8d95129251c8b9230b311f24e5244195128cbd1e452cb4921214a093112723e2dc57895296484898791692849884a8792ce52c438b313645c57859a3e22645d3919c0791865785708f11a15cab52cab8555210ee1e44aa4646c30c4aa2e44c833042ac579132be4c48b92714b13ea891b08928e504929310ae24e90923141272578a391b2465398228e2542b8af2ee28e15c57a821dc9292326228e28527153262504a398313e8b98629491) (k 8 17 0x229632ba284308912a22d4609490ca584a5848895182448449492a61562845c94b2cc2f4a305321d270950c628c5a8b310a2e48c88c9824845248c94103b29625451a720b2564bba4e3068e84892112a242528a31fc28c4a9210772cead9266183e8af146254254c11422e4538519952ca21c14620d392cab39832b24941562543c8b514e31ae59714e54b173306a0912a38ae8ab14e16a172acaa23045054b48c1862ac30c8916a504254488a1186a391315e9c95745d1f11323e08329e57d391662949088993922e5b8af1e42243f8c324e45c8991f21444c49c518754848f88b91312722e9c94923e484791273626045593f23e224852e40f213627cada8e4e433620d3918e898d722427c4386b9272b647d2111254ca730529))
(br 142 (k 6 13 0x21e47c4c5592864cc9c9131292e62bc126184a685148c3b98a908b508512324e718a72524cc6046388726e5049c8b322e4a4998af2a519) (br 154 (k 7 16 0x14b2e64b44b43b94f05112a29d81181132d08c207d2641c83b91f5d4a5aa20912c225420877166265172a611a5b98a22e4b4a586292d30289a822a643c254c510f12352ce3226988a48990992a26053125a16e27d134a428c5592312a1e448c8b8c338c3f8a711724629635d330d721e8f929305190a492325a5449c94650448891a262268f93329630444c3c8b706d4a49888994f1162dc4c9826284d85e92d1325449c8b528c488ab29cb9) (br 139 (k 7 14 0x28e254ab913071895122a386f2268f8598b70b31522bd811226287194718a48c8d9330870ba2aa8216e5244c8b322622671a621822dc5094108923e1dd131364c4b90a917235c5046b91225a4c49994138d190890fe61c4291907f1125a4a906b93620c8f8b30993022dcc5062aa630c8730427c2dc938b313622ca90b94b4304598c51362e44586f25a18a1bcb74e457a2694915) (br 148 (br 96 (k 7 17 0x5990f11f1662bcb0986314718bf8551862e4878e323e2bc6285088513253a4617a1ec3b90f18a50c9b8b315e29c4d8e32dc24e43c6388796e548a10fa26c2a44c98a38c8f8f224e2ac8f8c30af0c347c96a8e2dc870a10ce234aa8b918a35c4f8bd9552b635d2721e14b0ce4fca192738c628a70ee8fa421532ee1421545e8d757cc385e92d2a68796e21e628e31431ae5048785098a2bc71a4647d13) (br 140 (k 5 7 0x18e2ae1a4428af0b74b4b90ab07a21e5b8c71275a4a9) (br 144 (k 7 14 0x184c089f21e49c1fc4fc9325a10a628820d219caa89f21e49c2343f8850c7314415848f8578932b23143c89196e7182bc719492265b89385510a27c919863b89c8c724e4d8718508e36048993907930244cc716649c0de614d710e6049c98a43c8f95221e4e49f8898a398a4e45395e31650c8990f4b45ac628d724ea4835c6290f48c6189ca263b85393647cb9) (k 8 15 0x27c48c328a516ec0931087574b48628b343c5448fa7227e38c49c538b7246154bd23e23e48cc516628e2f4aa89f24e2c28791f60ca31251252a28f88d24e65431c578b732ac69231391166048795157448c878b731a08443c52aba2ba509611c44fc2f5514c55909318a1e4d598724e22c878bb96b0c250445a728985b8750d629c3b9550af35c4b4a38bd1429384492d43c8f89b08915627c8f88fa1e2f257cb8957286968a7a7226d4b0b71860b71e54f1360629425c48f8f2389310daac83b98514a1ac4d8891520f21fc448a927c224aa90f1ae4c52344cb9)))) (k 8 15 0x43d4f1752a22a45aa8e44c9986297d32a5e43b8e30c515e2a4952261c651c53a821e4c122a22a3144546387712229d831152c2af88a956534454af8c529aa48b98c70c735caa90f13e38c5b85389306f35c8785094931c544b757c55952152534584998e329a5387906f0c62dc3c8a9314c11471425443f862cd721e628a48c52660a65194d15e538104a10ab1fca482b8af14d21e2f86b8a324e2dc968a662ae622a5acbf95529a3b9729086b9630c126614b2d4998c71826ba3e242504468a726627c4ca2a38d19))))))
(br 97
(br 142 (k 7 14 0x49c48cb893929a28c43a3e4cc49c919330a08628f8a311627c5b99a594948b291f24e524504a393316e9f88f83b9611022ec9394a28257c4a9612e266a8a4e4909d23062acb594713938c438ac9492824d49c81f96a1594e4518a52a2b1a3e1465248c8e348c5e4a887711249c3f8cd85e9121fd391c64c8e9242888c5) (br 136 (br 145 (k 7 14 0x494a09510a51322ac4e95d10a30498a4e1565044f9714843052d19913e1949393f1251465649faa237e29e5641244e94f2a2aaa8e4fd2d12d29252c498891a51261843f94a2e52108913e6049889d2322ba594aa8d6484c14a4b18a08b513a46448851caeac624caa89d0952aa24c51caaab20ae1dc8ca963a4914fd1f) (br 139 (k 6 13 0x9a896a8e4e4244509392544e44195909aa5a27c48939254e31730bd0c2694aa87f2f24944ea9656d1f0aaa5a5a49c83f8893024e48712d14a4e5594a447ce9) (br 143 (k 8 17 0xe3092438a88e331c574c29555acad94916b2921bcad8378378ab3056316b2b25448c93a55449a7e5c4524498a309332a908e324a555411274d4524a096d15d49c948bb927194719552e22ca544594ac9510fe2945449d5cc2ac5796b14a7192912929260c9faaa5c48ca9614d1565cc44ace2d2575470ac8e92baa398e2b224c4a86118231c771830eea595158c830af16b38c3f85798228452c5188717224e1c6bb92aaa848857ace2e451a6a17a2ee2d65e92212256c931465aa7227e20ca58154b1b1e274d398e2da15e31dc303b386b599315124ab195b09c8a1146304bd2e25357312118e49ce351c5acad9275dcbb) (k 8 15 0x18d2da584a798f2e65fc5cc9a94d5dcaa8b29352724841465e8e92da554a69835d42ada15ac4fcc692d16a3a44a93954c10631c890a65345ccb08bd13f2ba4849c912b595351c224524508312fa2249110a3040ae5d4232922f4484e95344d4be8b517a284908952ad5b0b90d656cac8870bf29e56d552a628c51c1c9592da4f83a4a52ca4484186d2a229e4649d2420aa4d4c12ec9ca5213a294598ab2b610a5d55309109113a294598ab51c9695b14954d55095095274528ab2ec12aad8a5a52908b98b328e1824b5534e4e3)))) (br 139 (k 8 17 0x2844689916e47c4e83289293928e2043e8552243b84e8912728fa962664b49c8a128e1dc3f8e311f1c64085d0b713a5d49a932668bb0990c2634449312ca274951232b63344e4e30954cc3352914b13a2bca688f90e4a4669828c82bc832ba604ba8910ea4e46683b9472aa96830452a8e4949c85088b15e294934a45244a4a597314a1d54719a26a4885e9294e51f1491470ea22c498cd4a4488b0a6a8a9d21764d46292d09913ea684544f8fe294299d2274b9) (k 8 19 0x7b13a5b45e84e9511ac3b91512d2ba4fca889d2fc4a49a8c54c42e8b595122a5245293312d06925aa3896a1e555290a50d224c3a9512b2a68b69492e65bca89151422e2b594d2ea5ca4228e2520fc478470ae1dc3f83b95e2dce313a47c43ca3955087ade112cb9474a451c9490f32e8f90e1321142e93113a2a62644b44293a5b9353344a92130412a2ea334969324d4b512212212215c90a8e214a51450b2254b712729665ca096f2e251c22cc086d10a14296926948a196525a52419c3b88913e22c4185f8a13342144f9213022fe3f9729496307726e0eeb8a6a8a85444996a3348a83688b0fe31c31cc3aa25241569f92914aa39062b24549a93f2451f3a426eac9973025944cd351152624cca294112615e24c4cc5c98753d7127c2829b95910e2a252c2ac579068f93358d19))))
(br 94
(br 142
(br 116 (k 7 12 0x2aa5945392523e12524e2ecb490f51c8f8b49530e214e59d4113f21e49d4723e54a8a1252c254a724a45249198d29a16e48d452b21d4ba85b85b90f0ea4cc9497e0ea28c428ee22448c3b89f09915e448e2b886445bd81554ac8991352b28f91309f2469391b444d9) (br 136 (k 8 15 0x2dcab0ee35c54448889126928498ab2b2264a72921322ac6a455ad22ce2b248aa214e61c578538ac8a728d231762cc08e518851222cc538892b2559b28f8518bf1661462cc5f8890b3146a896e08331c51a3e1ae2dc8f976898718c696910a0aa244c6ab25d5470872e62ed3f0bb23e1350f2518631665d4aaa8e2e659d3f5ac2d46c93f48d270872d63645a859959176b99410a3122254ab0b71c62444f8bb2ae4fca091f44c224a39530ab2a659c71ad29395f4e41244c8831222bcb38932262d654c44cb6a7249c91aa238d1b) (br 74 (k 0 0 0x0) (br 148 (k 6 11 0x11326631a2acbf2c215e4fc5656b266b48ac95134a2fd39092931286554c6ab24cc4e49995728645d131312264cc9c8af27e0c4938ab2fcd9) (br 152 (k 6 12 0x2ac538af1432463c86b27e4cc8d891917176898879572664fc9b8ee28c16a21c53a4625c5191304b9252d2348110a628c044298a90d21bc3987b0c45396e2acbf) (k 8 17 0x29a50c9a844d3f5d4c689f8b551427c3883532210e51cb389b93531ac0a7e49c910a98bf4dc1c446889515711272a62de2244b97e28a2d5590e32c6518a29355c428c27e51c5190a0f5252b209a2141a92726a4c922a485185196e1465589f1472b22ac4f8a397e24e5184b91744c914e450c29c8d94324a8793f23e49c24c3385535a23ecb8e315e0e21343a85513219c4b90215e4882d5431274fc47cb3a6a3cab21761dc6b93527e43c7195f10f1524944b8498e30b52661acaa9323896e0931225796b286918b344c2724b96b2be20c106534a1a8e69d230d38a625c3ba3e04e5645596749c24c5149f98f0ee8f855a4e7194609e20c9f86b0fe51c3d84487b2a45942dd870f65c43f83518a4c8b314625c28cab03fa465c449cab2441e43b8910470ee5185a8de16a3189189388351c2b8a72ac512fd51))))))
(br 161
(k 0 0 0x0)
(br 136
(br 143 (k 7 11 0x18724e56c31c518c1a8229c3da962821fc638531aeb9846828c6f4e4930c116a29660c234932c6448e30b910a3044889398310a3045cd4b1ec4e54151cab159059ae61eca0a8e2aa60cb18971562ccb994152d171591991824a49294134a4687194152d23) (br 141 (k 6 12 0x9314e57cb68bba9e2be55455a7e49c9189f8a716e5cc418bf246b78938b31ae45c5b89909514e2bc4c88a24416e2ac2aa722149391aad86c9350ea60c3391724e20c488afa4658ce3) (br 145 (k 8 20 0x3a88333654c228b713e10657c4c89f08a4285096a304554b08aca9a54c2b2224565512be5c4b093e54c254ca87d2be5c43185185592a2655515932a5c4450422e428c4493ea3a5a5bc53caf87512254c2459728e0ee2fcb196122e5c4af9534b454ca396149d3103305512a184429ae2ac48a7e2c6332a38a3a4e469b224a54c609412a2262296554a887d262584b895f1424f83f8a1182a99414b436460896953114468a89491562355549ce313f2620e954c4f9591612e213e224a38e32954b27e96844d2530529) (br 137 (k 7 13 0x2622644892510a3044b460a2e49c5449695b14f296225270748895447196f2ae098ad85b24c584989972e6544ab94f09694b1829295b1c6bb96e13e2b22d444ab68b9761061d47195f1714d44d45ca7249438c4c88930445caf97726242a521352629692515126257c96a7e0ae2ea224bb93516a9c8990730d62e64987b35c5d88d2dc57cb09592a660cb795b2524949893545cd9) (k 8 15 0xe316a29c4e44888328c234b598e296366534319765d45645da9e29c328890a11223040ae51d4b29e304ac9b21d2538890e9122634cd96716a4e452c158748992d494a5a28eba8c17555327c38c4f8b510a4b4538b925230659c9c8d70c1a5ad095917e6c8399821020fe28d832b217627c4487f72c2f88d02ec44a963d88d13e4888516a3054704689f09f2ec9110a1225a8c15acab1530652cc608ab0892c254d4b1352da4c4b08a9a9613e4d4bc93129613e1cc3765d2d1472d65e44495930a0cab39314e43649693908912d272ac92a24a4d4b08b0a8e56d4b2ec49451d2d1123049ca520792b6564d90c221cb38c110a4d4a083045bace4c4255591229c8968d918259c5646c96756d2738d17)))))
(br 116 (k 7 17 0x1661e4294a91352829c8b51472c21e4214c114a4949c8a39352aa1c45093928249a5229a5649484a49a9ae24e4a5471294e458c349532ae564a694b25249c96902b089f0a213511a2149f1662543e9826c8968a92661529c84a9822851f) (br 92 (k 5 9 0x12244c9c8ab2822b225c8985089f1222bd9711313e4547b0e63b84f88109113e45439a822ac89) (br 96 (k 7 14 0x24a1f42888123e0911323b8b70e21f4598530ca6c89287d22460c039632a61943f857a3e16e4b49886510a4d44c9c61022645ad390ab1129483f8892ca5051f52c870a093111226aad8c2a525d859a3e3641524e4b70e620c2b8b510e2444c9c6898578b713e1322ec578870f627cd90af10e1bc611120c259413e59c3b8af264d94c495) (k 8 18 0x2186724e454a298d1632961e4c69751271769a8a9a5a1772bea29532966c4968af92329651d8d1c5611372a655cc69152c251cc892231a4544a8672362e6714c291524a0aaac867236c88a396f2be52cc692d2ea15219c8d82d2eac09451591595d4af94b135226254af09f12a3391b24430ac2624a6a721662ac2a4438ab12e2a652c615844f89a8551391321561088521c2e85785d1323c922a48a28b2ab233648d131350f627ca383988321c55c3caea28e57c9192d29aac8a9a26b08309272b23145d91316671a6210a11a51c5d8ab1842ac8106716638ccc8af2269884e4b69412b24c4af2a529)))))))
(br 161 (k 0 0 0x0) (br 136 (br 141 (k 6 11 0x48c9689092325a5f88994f24248cd71530c644c598931329c8b79552a24d48988b1ae4e42fcb54744d4265392b6474e3) (br 139 (k 6 10 0x4d49193127244c428bb1322262265d84a8872aa44c504a99192ed4b1131b24a5393042e45a92912a2ec9a9410954e4d7) (k 8 20 0x12111a2d44c9251311822d40f8a308e2344c41e4608b54fc5c88d54cd72961122e4ad92116a24c24cb8aa69c8b99390de2d45fa3a13e2e252d3529a4c422449a72948182bba7257c3389f23a718a693911d12cc193f13f2e6a789693f13f52c3a8508debb97625a3a45a89908b27e484c112615e524254a11327186392114230446a522aa2e45a8af1324fc469211266c8528530a564c9096f2ba52c9f8a892124a948b51c62965bcae9512522144488d2422624a4b99722d49f9b20a662cb98991d2254c709d2a2624a98544ae8558d93063a5932fc4a8e318e3825c4b295352d2d29a0ae14ca78930ee1f45a89928e5444a8c74fca0aaa3a8a795528e104b988923228e2321ec7929e48489895304a08e327c0a63d86b1260ae1acbb84687916a214329321565c8c10ab14624c609650c151c5ca5a4c4d912d2aa494908a5182949ae2a2214cc8a71121945645583394e24cb518e2545292147523))) (br 96 (k 8 15 0xa38e926a4cc4f8cd22626660451cae9572729291314721e4291221e2cc179330ce27c3c8ab2266c83391314243c5998a38c1a4718d91761764285503b95328e2ed4b2265a52512d31412a4e8bb14738c254c54d438c5d8ab18aa09021b23a48c92504327244c748c513a9a8890c5316364438b310f24a51c9c95526a748ab98b37e57cc495330e48d134a42f24a4bb18aa08899c6468628791b2274438951751b29886c953282136a5889246898a389538c99) (br 98 (k 7 15 0xf611a3590f28e4e88916a0be21c3a9592c24b8a991d2644744749b84b26a1dc46a7226e9488113912d4a49a9455847111d21e1443a95915e48cba84b8bb13a718b290f252b0a6208106662446a520d6234992845cc9c88109715e1b442a822461eca12625c895) (k 8 17 0x52c878749232664e5852260a651cb293910a2857313921e8c88912d1131d4468a91124745a9352ec4c84c8b509d0ee14c949b2294224528852e4565190b51352648c94523a132144a914ab089295328e4dc4491514b1124dc3ca924cc4949a9153a41729a91d2668c89a90f2661d42a8b91322a4494529875a44585ca2a949021764a48a97526625226a4a55923a204baac2464b389b12a9885288d12622c8d8851722d48aa826b85c8e91953122653517911b16a9988512a8e8a50e92b62945c91517f21e1724484e936475290999262665cd491590fa224299293645cae24088993313526c4a5194c435c529251262a48d82249ca5a52515504cd))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_3 : ClosedState 238 ((Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1 (Nat.shiftLeft 1 119), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2).1, Nat.lor (Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1 (Nat.shiftLeft 1 119), (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2).2 (Nat.shiftLeft 1 134)) :=
(br 136
(br 97
(br 91
(br 93 (k 7 16 0xa79191121443895927a1e44a86d1151192c2358532042c48a8712b24f43c84e94a1150f4388a504650a520d615c12a4f46b0de3041d93a2049f04f1021ac1f86f08d1122048c9625181f88125214c449260d6306519211924f473) (k 8 19 0x52c929472c648c48c5915d4c421460863126598a51512b21e5550650d62cc8c85f82f0f622c8c94d2e462cc9102292508524a39972fc5985f9792da4c4c92b214929aa89592325c8a15742cc5094f3049e85192327a9686a83c8bf4949e92d12507952c4293d0764849f08528c4b49914a352294a1224264519211924f429926948b293b2fa524a985708b2fc5089514914a919191311315bcc595351c464608950d29e89a8988c131654d472049c8609812422924d4449390d2304551393222fc598598a35946508b17e484508b3295291292a24849c9192e4b10a493d1622248e92503d62d4705353c644c992d1262529286b14f5249c93d48c24c24cb31120ec2998b54c28c4583715518c298a995715c988b09231724d4a898327a55c6b4ad15))
(br 51
(br 179 (k 6 12 0x6a91d29227a1945893516a5853124a13a2e2c19352fa53458a9e242262554c19652a2a789d232b585892127262ca888f131139242a39c6a5927) (br 139 (k 6 12 0x20c718b124229a4a49e93161ccd98f1312f649490b1624e584928328894f5730e32ca2e6a394d0e32465344c44498b246a3962b18938119cf51cc7a9628e5f53b) (k 8 19 0x5649284988313a9e93115127a4c5870530d260c3f98f0b6a58a58b11264d4918608891623565ca7ab18719215ac4d44e9392623043c89f17e1c6419151512ba5ec299c32d69d9872462f21c658ac6a789192d1794f44846085c8a21f427cbd142264e30b522a4945c492aaa2856111513d30652cbd13a4ecd55cc4e49691509e2e66aca4ac62520d24e8bd14a2d44e498ad65f8b888913e244598a522a908929292e24845f87b0fe224aea9616a4e45ecbc8ae9155ac988b329694962c58909a726263c5845f8b152cc188a8e325a224a4ac65ac13a2d44fa7ab9822cae96b2624b4b18aaae6a398313d4ad8721c5644c5871625cc524c394d2625fd4f1292ea53cb295130651d4b0be9a32c4454d1a622248cad613a2e4589154ac524959474ed27)))
(br 139 (k 8 17 0x2ce304c09392aa2ccac8b91850ae55436887162948ac9af1af3169493d5245cc968532c238c4896707914a2ccb39594f5251872e6524a684957321c4c4b10e32724a52112a1591c64a45caaa6ecb69314f451caa959252292928950e32b24b4b796d08713a2c57904b17267cac8955553d54d232322aa49cc588a8bb2b2a494d27a292304c091929a2ea4d4950834f42042249912a284418beaba562aa5645296f30626a60ca4aae1424b5531551422c498935454564a696715938c2e49895d32256491a92182454449732ce92a8eb18a98b31722944387f13e35426a354a9aba67c9d0b116a2cc304b914a355810bb5b42e46a9673165cc58a8e1322c44859915728e65c2959933e3043c93a9496352c2d4aa92d112294648b92ba292224599192a62e4b106d2922248c85326a2563469a8c127cbb07d14227caa8d551d3b) (br 67 (k 8 17 0x2ea4a4928bc8b10ca9e8a4ac608f1aa5bd390bf2de38c908df95d6bc9a97f2729489a85897f1ac38c8f1292fe5cc9caaa9ea961554a42744a86d13e0da27ca4af2252aaa7a9d84f48c88903d1322c4d784f3065a8d50b12f450a768f8959ab0fe5aca98d59232aa5ac989534a40dc588a309d0fe6a8c2a528f8c196b45427460ca11492e65e44792554ce349c5549693d1311024b4a4a465ac4549498b14232238cac96f524498479a32569eaa6c384e96b182544a993912d2465549496b296988274b0a5238d250e32f21c65649096f554c58968e349427c6a89d15955432a7ab98518a10a32422749ea5213a13a1163592a11c488890d52844285086d12610c4c8852f4e347d4713127a4b44f45893538c1aa2745a9852929a8bf2c24c56b0bf27a324b493918b47c4f52124a2725cc909355ac27c5089d28e4957752c1aa2243fad660d270588b52aa534b2a4e52c9692554d67) (br 43 (br 147 (k 7 15 0x89106528991821c645425a52ab24a847c94a7638ca99552621bca792b0fe5884189d18314967ccb87185d8e35cccbaee47a9629a5545c92911f252528834845649094711e2f42ec448b92428a8304a7883112a59214a49f) (k 8 16 0xb685e9621724645a89d12a988ac8e34a4448d394d1722f49484a9511822d5594e42e4d189c98569c5344a93926a4f98353c304ae92d13d1aa27a5546a94f60d5106b3221824b53d2b294a7631e958c197954c2c43288912554cca98327a4ec2d44e8bb0a54957705aa7a224718990bb1ec2f48331e2f8d194d3662f4a984195d272948e327d4b09d27a2d48a92b2fc274648a506b1c61c64a8532423e8588b508517c8906b0791621f4718b917c4a47f1265d8718891321c65544c92a07b2c4278792425c87184aaaa4ec3f94a458379731262e4484a783327a2544707d2421d8b894d1321325a8c5925112a593b1ac9f0b509d5ac918e306317a2d49116117a38c529324183182b08912a2d84a89108c2944089d5cc298968e30e3244832fd47)) (br 73 (k 0 0 0x0) (br 147 (k 8 17 0x14c3c8588d62f414c949572d65cc3594728c4a8b312b2aa22a4ac6a8fa1ac3889525214b1ac5e9292ec71827967122494b98e19532525254b2cc7f0652522eca692523247c3789895369c4a4a58b0929296284bb2429d91e22a4a44e4b997724645498b4e5ac2f42584313a18c3592951c454948e316628c4f07e5f88a91937e4ac0ecb988f2ec9f12914a4944854b17620c4c80ecbb16b23e5cc9595713a418de14b2429494d2324944d51f058a3e52c5da7638638cb99232a63791e2422545d96727c2f4598a523213c9283f2fc3711f18307620d6b24651c718284949470a6518b91125644a8b354c2724c54f2fe59ca582d85324620cbd91f51cb58fe2a64acc196b1461462443d87e52414c5187b2465ad472fc5ac3f9231c654c60c4645da7638c919531bcb394b23c48c5197b0fe2cca595317668c9596727c47) (k 8 19 0x1fc198b11462fc2244e93107628c5fb5616c5e4519311151c620d6f16f262cda462cc2f44885b12a144e98630f638c4faa612a584588419c60c660c4487f162d5ac60362fc4f8630a61ec5da761462c427ce30b12ec2fc494e312d24a224aab02176262305811725e8a994b2424549c8c6b88c287f14a274b094f11513a518bf0a32c4524aaaa62724b5911511aa2fc3f8a533220c4f9491995ac6092d484a5a522a60fe58cb7a9ec1b1625a57418c5e9532c408c4594d17e3045e87b10616ce359c5c49c8bd2761461fc6a9a727629655cc3a529e89c8c107f14a4ecd52c6c28dd8a517620c9185eac61062f94b38d1f))))))))
(br 106
(br 91 (br 138 (k 7 14 0xb32a64d4ac8d72721634d52b0a71664849aa7a28e45c9e9394c44e42cd531ae58c62d2312135e48c2344595b22e6ba7a2721165394f26a2345898b13e25ca9a5628e45c4ba625c8519bb166494ad89596d2469c8a39174c4a1) (k 8 17 0x574b68c110e5d42a93114a554598a78a32aa484428aa9313042769094b0d65c84288910e08228c968c113e224b916a2953d29c2cc4389712618421c8b8614e45388912a13e1544398257418c5289f12e24c3c87126a5a8ba9190f26345a93a12a554bc91b26a4749085c88912a46c6149086316646cafa764d49c98b53c69c198448d712a54c631892722e45389ea422744394695919544304358b513a172aa8a32b6126274b30c133229c3287b1461554f4498a313a2d4b2951376574c5a46a784e8b529e5a4b0a62a396227a46428539296142608a58a306b11a22451b2e0ac4394e27a4d41ec3292b24616615d3d484b2859982574b10a30b323225cb10f24e8908ad86d1ae4c48c89e9190ca104b314e224b117a13a2cc279a124a4c4a124d29)) (br 89 (k 7 15 0x4f4a58752321449d83f8b107f4f49297a0ce57c3a8a714b4c48c8af8bd262464b1276368539192d44289d13b11e12ca9895162274c112d2321b4a588c9212c45088516a2746089295527254c3423044e975162a991b1069e9211bc5549489f16a31a2e0e3284a388516a48493) (br 81 (k 8 15 0x1212722244c4aa89627449c4c42686321c8c8af9292244793e0c6918989471692b22847925212224c588951422a61d45083911a1442c49112727a08e1451f25624e918f2baa721621428a88f8b123a54c9189512b29e50a7227252d295442044a92313926250a5a5e841868a7a52c4b450af228e54c298d72e24b448ca14e42848f8930c648c892325a84a4d70751ae1aec58aa98f24e35d730d63f88f8b10ee49c6f07f1122f29e89e889114988989bb0d648d1518b30e4b44ac3297a938a595725649c49c9883d30e918ee25a2f49727cb9) (br 107 (k 5 16 0x184c792d2624a43694f2d6214a987f12d27a214a9a7621c49854c9493d4e4428a725a4848a8b916a4b917) (br 83 (k 8 17 0x17216c48c608334a40d85127616a2e44888f13d2529093b1cc4a815448abe2549d92730e1fc1f44689d4a4398d62464d4b58b18962d4224bd20c4a44491f18d0d25a49c9590aa10a27c4148427a5649ca463586098d3325449c89f09d8730925096723e0ea4ec5d4844849e8851acb912a12a2845c97a24260c4548b08912a0faaa98213e718972c47b07b06913a1b42d90654c4f93b16b2724a43d8452a614c4f87f2761cc4297a2ba544939552a627c509152ce1ac5ac9c89f2324196a242244b121c4ec96836a720a64491909710261c9e8872f44a92111621493) (k 8 15 0x4f4ad84a871893246a8922256584b393d11e2852109528e4a44793d0955449d15b0974843f8b195b12e1fd1512922a1e42693a6885086d0630f61749e99912527aa89222145e44ac870914f51508325a344a593d4a4244718971265897a14f2564c53d162484a384b91727a07e2b8959172421ec48962458a39393025546749723222c3f8d60d61b49886743f87b38c9104726208e0ca4ac4361c1ac718fe45a460d6564a792124624249ca787f2468a93b2a6399722461cc48c49af218c418498a110e20c358b14e45cc499511028c8959312e4b506b25a4f4a988f0c62740961049894f25649d232c4c1))))))
(br 100
(br 95 (k 7 16 0x4749482995b0f62c4178fa13a2c4e905351c9d8bb2ce17632a5b49d8872ce0f62344889531621cb389b364528bb1cc58ae610a10c3588728e22c4a8b90652ea2e44a9850f6244b108b2ea2545e8b92641f43994a9184a88b2b6494988bd0911272ee458bd17225652a4625ce3) (br 107 (k 4 9 0x1322541acb18b114229423c9326c4b91f) (br 93 (k 8 16 0xb70b753cb29252922a25347493529e4a82dce92b69e853ca4a521cc9283998b07f0ecbc8b24f425a254b72762924a5270aea9e584a493d0ae1ed473a4631270a545c2244a8410691ec4f44a9365b8a612527a4b4b728e26c5dc1988c8d906e27c2f4bb8ee4f53b2ae57c3a49096e39ae60de25a4949e91712a3b85f15313a1d257c9093b2dc485171cc2945891724226a51c9e9310e64a8ae3064c49088b8a113e2c53b23e479260d624262ca59972a61bc35a8e27a54ccf9870d64ac470c5975292bb89d25a61c771192b651c9a86092d13a254ad9472564c45286b4f4b589a89d1363044d48f2c45ad2145ce3) (k 8 15 0x69136294328f207d254988a524419c4ec9192708a458328f2478bc88f2623641e4a4855294b2a5208a624cc8911472529a8a39292925287184d126465511b226249ca88989750ae54ca48914d438c4a53d2948f0918d60d611c1ac9197321c7b07f0f64992a4e81d8284a796725451cb3a9612a244328772629e9c61b23a5292f44f45895112b4e49092d0e60e90e65749693a26ca52e44a42542aa462f4509820d22da2e46b15d2da2e4e915d26a5d43ca622622e4a98b29812ba142a993952c524b295d25a749214a42743c8591d20ca25646c7d112255632421211823a96530a1e52309b1421ac9e9311810f24a48b12e499620fa4c43d95310e4ec9a84da5223a46c4d9352629e84992923654c26c498fa58921364b7))))
(br 94
(br 92 (k 8 20 0x454448a513e11a1944549f1322246b8528992fc7f079112454cd92d12d1122fc3f9492ba5289921463cbb89f2442148a85b97722a45c970fe0d92964e4792362242245b8bf295231222985f91511227a52977142264488b122e11214e48caa9312562453d1624f9c624625a38c9196723e5286f22e5dc2245392e244468488430ea29c9f08d13e14e4b83a9551ae48ab21b22044886b8914f45d08511a27c2153b2621b225c42a5a7485388514a12e14c7191511a3d87f1225f8e6236264718a51422349689e94b12d2968b86724e51c468990821c61049392225c3293e11a27c4b8e92dcb30752aa0aa8a88a85504e2c527272244244dd88e1dc47c3a8771bc2cc5880e92714a1b448841252194470e638c1ec238e32ae10c10d231dc56c9595f25c9f0919532b64542994e4e44b89f2dca3) (br 113 (br 139 (k 7 15 0x6c86c8552ce1f42ce3f92d30e238770e656c4190e0f620d3d14d26a25654c4987710659c968d14f49513912a5889c852b024c45349a92a2f23644893114a9e84a939182589762922349c85292d12619c468c14f4564609352548d82f8c12c4b3) (k 8 19 0x3686092562cb396b10656c2844889695b1229c94618c2725392d12a20c318a52fc4c49685d8a312292813a7a0ae19d5b11d1224a84d49504e1b44f44a8fe15c418731620c64b44196330e29c4a8572b6a38672ee55d4f1392ba554555290438fe19c518854954b19f07b0cc5884b05712a2ec41aae2445186309110618c398a721c12a3444c8b11222843e94961cabaa69593e24a14c339792aa22419c9f1661122cc4f92d214a89390b10ae21c910a725a5183d9391464b414d5313e1cc2142f8551223397704c9591625397715caba9e47c8d9260a11b220c398c121c4689313910e2348e92a0aa344608a99470873443f8c155498a7a29e4f4a483a89927a3647930a24cb129628e5dc5249590e28e4ac9c92a2aa4c4254d11229e83e8cba8e10e51c51d5127241a962aa254b127c12c3087f03e19c3e9310672644187314a244318b12fd23)) (br 141 (k 7 20 0x12313b2462d4e911a4746884e54f15f36621c9a84b0ce304988d74ec418b794d30e5440f624d1d2c6a98b184e53caf93148c4ec9887b30e59c4c8832fc8b8c38c12b61122d42b88d35c9889593104e56cbf15b2944c96e29e57c989172ccd903387924cad87f12e18c5f856d172ccb10a51062cc688c111225c554a89311532ba2ccaaa5a7489d8a513225c418b32fc24c24d3512e58a521ae2cd1f) (br 148 (k 8 18 0x9e85531a4e4b489293126a4e42844f9230ee2aa2a0fa5b493969169554da9311572d29285fa6a24a28e4988317e2cc6704529e51c4c8d9262204468890bb1262cc449621665f85987310a2fc6745451b0e0992961f4438bf162aa83c94b2a64ad2526a2da5653908926a4ac1044b97e25656d594555112326a60c588bb16620c162124b31124f85896d2b24c8b4942608574adab24ec4ecbf1552b2694a69d22b6224ae8d11825c42a9550831a2224a54f52d) (br 57 (k 8 20 0x16c4a86524a5e45b48e86255c5988e97929e254aa95b4ecac8598954d45644c91d2d2c392706512a55c9ab322ae35c4a8932b649c294af91d26a4ec3e895aae56c939b25a88e9592b6664b38b324a2ea9587d24e126264b483d2924ac29a6a2851512b1225dcc29550ea45cac92329222aad93d0ca474264498a112256d994e424c438810a21c421c9f14a23a1b2475392b2689491232562d4e90b528424653c9392b26a6c88e93d2b22851507d1155ec508934e47915449c49d4d27213e6d4ac85f8e92b26d4c896d3654f14f2b659c9a91d454928aa8b32be1043886d11235cc0843845176224368610e2112b68d905a154e92721a2aca7a968b795d33e5b49398327661cc58519152846b84b427c96a9a5d9d225a92874a9259c4ec9a915025ae24b4ad9d235c599674f551) (k 6 19 0x28c369750ae3a49385316652c4891d2d2126244688c14d4a68749692da59c5994d0d91269a8b124ea793b0bf0c629c5d8b31821af2cea89154d49da9222a49c8bab62b23a4ad8a3316454364969351b52b))))))
(br 91
(br 96 (k 8 15 0x13a4ac3e8bb0951122743d88708629c9b0b91026b84d49298f0ee5544e93660c2b8aa87b13e22427c7912a5d84e8951322c44f8a58bf2924e58b51c2244a82286913e1b84312b27abe95308912a26c2553d46d6318c10e2245393a2344f44e92a0591721d41194e4f81189d12a5089e89e8435bca384f8a11324c4a48af9711024c4a4aca29251c50a4a9489e85390a14229c4f899554b91552ee4a4a89492be8d8d62b22c49e84289913a2c57508d13e29c3e84c95927a48475162aa894a4a2548b48c1145c99b2a62624c82093d2422149f09f29608a46c9d88d2a65f8952741162343e89b4a4c589508d0fa1d48baa60d622d1b2c42764d44c96227c4e84c87d116214b90b12be484b186b3368d95329cb3) (br 93 (k 6 14 0x15b2ee24c9d95304498311a1ec50a5645c9d9534a49684b4119730d25088d1cc1cc40827c4d8e67483a4b08e6b992109e91d1e43e9351021acb509f09b2b6499626c89d) (br 107 (k 7 18 0x22c4088d1322d43992510e4c42e4aa88b23a4b4928b52627491b1252561cc4d8934842425c88d07725626c458b306b136294b508508b294b936449a7a2545085288109b14e204b51262e42e49c93d28cb11352ee45c918e91b22545093103f1422c448c5885894e2847522e5ca2a0ea2e44c8599230ae5292522a2725245094d27a49448d871393465bcab9772b660d512a62a60cc5298b2b6969460d626c5388d22a28c4489322d29) (br 73 (k 0 0 0x0) (br 80 (k 0 0 0x0) (br 95 (k 8 18 0x29269c18d470ee1b25ec9593b2a21b213458aea5248b0ae0b210c468d19164ec7312b0d222a2148d11228e2ca134a49291491a48b0e64e8358750a621c8e96a2c4a70851124ac3a5293161eca59471625284592b2961dc1994f14e4c84c87b2541a45889e9472921a49d12a2641d4428b112a2947b0d99774ec5bc9d92b2ae56c56d774f4735cc25c1d20bd4718c25c3e88910a2944a8f60fa564c58412921a4684d49590d20f4c59b21121ec4088d13625cb90750fa62c524e92d40ccae92d0592564749495d2aa4b53d2947354c26a26ab29314549e83b84c8735945386614a2648d0272321d25289522a3d91d28c4b49886918b2625d4d905195311619c9d2644a82791b0ce29e5f4b0834a762548d91627653c8d95325cb111b24a4b490885294b3) (k 8 14 0x25a4d4748a58a52b23a44727214a51c2d831272bb9150810fa2948c88c93a0364d84092e5884d91922a25c3e93e13a4b44b89c93568413c369a126c25c3798722e0dea398314e59aa62242aa908969a72ee45ce913d2be564bb83e93e46cb304689b27a27a4e8973a49c93554c7312d22a5542a24b48a9d22562944488514e9094b12b27658a9e0ca58c3c97506f0f61cc3b91a45429c4289d5e41ec3b8510e21ac5389f11a29e1ac3d8a61b5554f4554328854c523)))))))
(br 73 (k 4 5 0x8c88117315c2041e48f22a6b89d) (br 81 (k 6 15 0x62c8f9211c62249c88a88116a258a592922a54cb188a88b49c4c85a8470e30791c612c8c8ca1ec448b50fc4790e25c9f12704e2d48a89914e21d23139122454d7) (br 89 (k 6 12 0x56cab89494954caa93b3060a135caa89d2e43044e93514a4ecbb023176584a99312c646c9d89718c1148a852c9ea5249c4106f38c4d9190a993b45c93827147544bb15306913611e9e9212b2949824f8bf) (br 145 (k 8 17 0x1552ba4549e89e8a51c64c51724e12a2aa0f45292b36451c9ea2a0f661cbe98523a4f4318e31e42d86908f22a5a8b29272aa459a22561eca988f29e22c449822564c44791f2920f64c4a9a7a1ac1ec3e8812921ac524438954f56509f11e1d44a88b0d6aa8b511507f35c4f8990ea244b90a114a36421c950f211e19c3c91b2d4d129c60c3486514a2541d4188692e44093b0a70d230452a5229e3064a43f94f51c48b2e2525345349da924c52712906622d7709136e22c8e93124e12a4c45a8d24ac22c9593d134870950231c61acc797722c5286145a8d21162d49e89a4ac8718cbf) (k 8 20 0x361fc9f11e25c6b868860a8e0bc5f93614a2044e93909d22e9d94704713a2544d93e5d82a88b22a30411c3391e54c6bac60c61f44e86b1162969895b16b08e2d63d88929c8f89b06b1364d4ad8450ea29434454c7512124e4a93523d1712e25629c1d45387d07d294aa8f61221ec5393622e4a49e9551ac51c2e43e8a545cbb12a12e52ca986722e2ec53ca592b1814d49e8aa87d2fa114d389930a45c8c93523a9c96914f2964ad2111d242328f226266419d2b13110e54cbb96b0ce51d5d274d127ce3))))))))))
(br 116
(br 100 (br 139 (k 6 11 0x4e4c512a56c9088e9392421265245e91d49450a522c43042462f52517229496a522c44a93e0e658c1143491d11256c5896e254d7) (k 8 18 0x5149b89ca7a14a2ecc51372365891f05b1321dc4e8bb14210c23c4c8a52369d8408a113a4f82249f27610a0a23049f14a14a274b29365d85f8b71364b54718c5883c8bb18a2e4428bf10e2944b49711e10a4d8a618a3344e92d28a19a514bfabe2ba23a27d2d4ec1843c9ab30eb582855d27a204669610f24e4274428bd1425149ea5a3464945084e8f226d5154c8d853c8c8b70ce35d3b2be47c2c4b28970ea2145284b9ae3144789f56c2c45092523e46c6b60c9304e9452ec668851362565844b57710e49c2e45292b32e234338872eeaf93e2a606a4f89b23a1b44c8b28c519a4e4989262845e92109f2ca16553cb696154d2d2dd134a416e508731ae2945f8990bd10a2646b8a524c5bc3c89f14a05729a595451422de3352511a1124b45c93e2144b45c97e295292748e8608a52724745f9621311652a24b4a9a522644691d12a4e49096e23c5898a47d23)) (br 71 (k 0 0 0x0) (br 168 (k 0 0 0x0) (br 94 (k 7 14 0x6c92513b28e494a2a9225a2a55914727665c5f8cba6e49489892a8a2252909f1751b29c9451391395d44294515cb191b17923e5642ccbf11323e48c7711223e548918a9176225452057109d93716e25c519292fc2a4b49394f53109f12e2ec1263151b2a4b111b24a0f24ec8d92711b4948113e3044c4b291b25a1269c84195b30a2dc298d916660a521025ccae93909892e5749c8b92dc5498a12e13e8e8b52c517) (k 8 15 0x652422d49285994a60c474b09312429e95b1651662d49193927a3648ea2a13226e4aca58aa8a5292ae91525a4e88b4a45344c8a51621162844b8918430f658891921294d92e41dc449252564545c88a86725a9484aca9a5249455c92a3a52c9d94d5c424a8e93d14a2e44e8e22ca1662652923a9889b92d484cd02651519a5749684092d19ab285991a24a45438aa6948908772a6528908a686b16651c594a3ac2409290712c64b43096154d1d0b52c4c512512d29254c598468891164f8a11369486291927618ca39552c4c1)))))
(br 140
(br 139 (k 8 17 0x514a593b12611e38d3d24e0731a218d3d2b4116958929265483589a88b4ac4d4732765c8c11830964dca48ab8855ac1fd2b16b0ee2b64858324ca597635c2c456c5489711a4742a4814dc5e4b28931662349d121256398458850e656cb903997218cc08d69812b29b9450c956c2146ca969e8b293708518226c468b1292a58669312d626c598d724c95a521ae5ac35d832ecb710628a55c564ab8bba8abc8589372cc55c9d84e9655154b2621925349b9490b13069593d24e718348b13320cd21498a5624c96a526181a4b3106344b982d8991524f44392138c1a25953d0ee4b471a522c4d5) (br 142 (k 7 19 0x1522b4219730e649c2a45895f2ec4d8d717e38c2543246b9622cc544689732ee5bc6b8c92522cd5f3542721626654d292564c38ac8cd1922a88b14917e2ec429c64a53710e2ce3549495128a9388f95758c5acc29492f62526bc4c894a4eab84592925a9ba7657cc30991922a45f8c09451769e8a29514a46c85f9291765645e4cb9291763246c9811ae9ea6e5b913) (k 8 18 0xc11c63649a92d1262621b2c295b1765448d94f2564d453c4f9574b456c9e89a92d44c22444d4f46c9b9265b8c69612e2614b295d10227c4c85d8b92562651f0e324c969861622ec5148d92d176c993d17930624c5d8b90851722ec9f16211654460885264c34ec26e5948a8a30c653d6b2be21c9594b12b29616c9f0ee2265ac9b93d2e655c648b91824b4b70c116a11a5389d0a7166172304c347d3b0a71664b44984d56b31657c958a7854ae25ac324b5a62584a88c159456cb895726e9696e47c2dc428a91321e49693d11b28a4d4968c92a2264934ec27c9e89312d13a24c7910e22a24c9694661a526a891)))
(br 165
(k 0 0 0x0)
(br 138
(br 97 (k 7 15 0x17f2d6514a114f24c5e9391472a655c2742dc4e88128a5087f17a95a2e4dc2f49c95517e8e85d4ac93926a2f52b27a17a8e9432d69891f0b5937524959430751aa24661c958c38855249b9514a44a5172848fa4226257c7186b3064f4908909372564c52913210a4b493842a8e25a2845b9352525253903f0ea5cc2c54926a9091f48c5249882cc5d8b711e508bd2c42c4a4a7a60c4f52145cb9) (br 106 (k 8 18 0x4d4b09472723142244f8a397f272a89872f4ab85083c9353145ea2633261c4e88b4ac9b851c3497a13e2f4599472c24ac89a524748ba6247c0daaf89f16e61454ca295f1225dc8989e8912eeac8d716e5e8a89450a72869194716e55c44c5ea5a47d3522e13e13eac8508971162dcab9622a627c7191724660d2b157162284a2a264dd290b70ee47c4ac719134a438d174c4b908b14544c9393714745ca195913928e0eaa18b748c2ba4e47518a45cb8ae6246142b992647d2108ea7a23a59caba2648c4f4be96b28e48d512622e221c56d392d4948a886b12726255d132e44a45e9624841345448e93113220cbd2424a45092d10a2522d45445c9292be20c718b51432f22b45c8e31791c644d1d1e44c8912f42ae514ad8b51f4478ee2149f0bd0b11422f5272ee1dd2328c2d420c5184d0d22651d0bd4a42f42c51d2524849f08fa7a4852329cd1) (k 8 18 0x2ae2242755315d48c2852b26e26e5146b8bb0d2284b093d256988a98cd1622463144c95319a948669752c62c49a9394ac9293104ac569624c4cd4dc4d53d3642624e4cd27a28466cc195327213a285232c4b91291292925649330626eb58731472b24f49aa469089594726a4e49b89a93712a408a4939102c88be9351265944c88726e988988b32c45086c8b32922b49e89c87b26258cb12e44ac4a9231632925ac9190624654ca28e62e45949a9892924c4bb1626885c8b13064ac68a522524e4a18a196714e4b4aa93d2920de399291451870de71898a264a55f28e4f8a28a490230e29ce348c5249ea2e17e2b259c9a92d1492729193e58c8b82041e8bf59cb88b8a7a2e24f456ab225a124c08914e5530b327a45c49a6e226949b20c62624089b9134a4b1474bd)))
(br 97 (k 7 12 0x23e4b4a285faa22a29485912911e31459c934844a8a28851490e210498a5a24c1e4948cd24211ca527c4b44283587d4a4988992dc5245285b059116498a49792ca4284495110a8f95a13917e9b91f27a2ca12a9e88f8911349b91e23e5c448ca1a7218a4e55108b91e2f4b538c47c4a823c7f0b6255390a523e4eccd139514c906723e2e29c88b276544a2a522625249b92912911e57c919171374ec93484b1) (br 106 (k 8 17 0x1610c52b260c8b23644c55caca8a2269c95108d93710e9d9171550a74a4b74845a857c9d8952ce4d5512d25d44ed610912721a48f96938c5ac898cba365448f8b093b26e47ca88c69371462cca99552262764dd3923e544a91e5291370b31161b43c89715a0d2d7835c488ca62a769096208611e499130a9226948a69c64b4428a893107b54c3994315a6b8628358a91ae4c42a53b2c4b723e648a389194328e9c8b528a4b4908c90b52c45492904f95225c8f83496a13e20c3d97a538244968a716a0ee2d44893e48cbd2522e244c9b8972462d49892928a29c48c18a3e484b128cd1) (br 100 (br 93 (k 7 16 0x351b2294628588d92b2584908951523681cc9897a2c49d850d3d22638d212ae0a650c9e93b2d24c44d8b713e6caea13e0da26c9106525258858a621624c489952c38928c523e4a45882c49a929664d905889b0a6294d910aba8aa51423c4d8c39c62525e91315724e5249e8ee27a55cbb86b19d2ae3d9474ec2765ac7726259c8f9261364a49c921152254b70932422f54554448455c948b72da59ca1a26524988908bf12a2c23894a26d2d) (br 143 (k 0 0 0x0) (k 8 17 0x22451cb2a724841749ca8a22e1ec3387112a1224d88f24c24e919530d211e498a2a529d83683e89b294d90cd10a484a883c8651364ec4996224209c3f8730e2544a48478732425288524a6c95a22e1b44c48989e92a28659c2a9134e49128a2144c52905915a24c398770fa4c4949b25e8a88590d64c49d94712e11e44c4996211e48cd92a42c44488b0f60ec2488f0fe1cc3585cd170e64d92335c2a43587d1324c44d8989a127a48537089aa251c9e87d286a98569430fa35c22c54aca12e12e668a95142a440897254b111b07915268c9b97910a51cc587d54c5949688530e27aab96b262514af9970d689a5210a36450c98a26276545210970c2588409312524c98a5b84894910a2549689917a2945b4488a925a2f48128a4a49d8719470f61b246ca90a398317a1fd43121364ad16327246c7183188b364b148c4c49084d98746c50d531134a422c58c6b13251c4a98a1524ec94845897364b12dcbf))) (br 94 (br 104 (k 8 17 0x5a93923e2c43f945252518bf0a70fe15a1f43b9b22c62d42649aaa24b49c8950439224b45a87f0a725a5d87318728e1bc4887316a51a862da4949e96744ce30718954e54512727a9493e1b24a42549f0de1b254c7b16209513e2c47b25a5d9634ec49421c9116a4b45ac339250ee4b47b14716a418a19531cca284c84f8830ce5a8b129c5dc9394728a2c48d97e0f62c4a348c1cc3488316a1252624f4e31e4a28951622d62c44a8730a620c5693b2ed17) (k 8 17 0x16645c5a93705f96a16a13e28cb388714ec3aa27189899927222654c51aa24ec4c4af88346c2365445f95258a524b427c4c91317e4ec2b49293d13e13eb88bf1c43085f83889915a3c9222ce2ccac8b10ac97e2cc588bb50c1122445d8930931fc6baa25a4b1a4a286899022aa4c48f8a396324ea1849caf9715445d5314f427c4c89c8991262b49116a2ecb10850820f65889113d2a2564ce9710fe2045894e4391309110a08d1223d85a8c64b5232fce30852a2144c187b2a61262ea328a92ca1fc5a96210a2b4aface14e59c3196644c0c224cc397721c50d132925b85b97f31e61ca19b732e59cbf46c54c9288d88728e234548a54f44943893d2aa20c719311665f83a8bf2ca5885b8a89574e4b592d23e4c5134a424c4487715a4f4236b293916a0971322b4b31c68b96215a2ccbf4dcd9)) (k 7 13 0x10a4ec8d84dd5927614d564c89755c4811374842d43b8994c459440947252364d196b1db1b2b984493918a5145d8499b22d553165252364ba94706c99f0724dc9caa6cc89daae22cb313118ab196212a224364d71763165e49889093b35c5d902124a9))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_4 : ClosedState 238 (Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).1 (Nat.shiftLeft 1 96), ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).2) :=
(br 95
(br 85 (k 8 14 0x242468990591062249092906a548a188722c50c15c830909122344ca3a14e5f4369252ecd91470fe06a20ca91292348519706723a639571761164847f44428ab295723a4a418c4086711624a2e48d2a62ec8e89288b5551127213a14422492a72264428aaa5213a265312420c64cca985c84191e21c5397601d5242c88947481365271272ce38c598a58a5a7e135631273225546c921282a18b497323a50cb18a48e32229983294352c5ccb39331b2938b38e30b318e2e44594155539242b583568e8670b22e4a3a822aa9491148d1f) (br 145 (k 6 13 0x444871891b24a4888d212728e438231eca98b91472bc21c1a84b1723f8958a70b243c8e91f3145484186392725626e6c8c643c2146597623a20c3195e1724c88114704b15e2eca588521c949212a48d) (k 8 17 0x4acb183482743c8f8a71c62ae574a884b272548af09d10f10625634853286214a91162bc8d0a90871523b8891b244438c9f8d92224cc1dca19491164453919c55c3194328e5aca988b1431325389494914e594a388b2224d8429528e8948d90ee444458b30770b20ee4cc1a4b344419c4293516a5cca5a62504624a09534a49d0892520c606c49c42911166a38ce4d84e82d1572521b54310e38ca394e2ca54a56166444ab8990ee15c3f89495238c166445332ae38c264c492929e1ec9b8b31c655c4daa62a52b44c5bc1d9653060f63f8770ae0fa2744d88d14c51ccb95129a5a4b092112724a1a490a922a44842b91d215430992524ac594bb84595513a1f55326c1ac7708b2ee54c7f11a598228872ea1b44c91d2ae1ec5489b0ae4851343cb7)))
(br 137
(br 139 (k 7 15 0x56d5f2d24dc57c629354fc4dc9f91d2d25146c8cc9813524fc6c89ba8acba6613620c719730992a65152b49c534629972de664b88c2961574aa8b194d32e4acb89554d447d3705517a5a4a5937032c9885b296ae9372d2a6b2e5545a46c9554d53315f2a652c5a49aaaa93a521aa57ccb8b50812bac09992ea36498856cbb0c660c658b995b30614c328892be5b88d4fc2ea6044e8932e65a43187b16e5a8948d51765d4b497152c9f88d4cd11) (br 145 (k 7 13 0x5449311a1269492117a22227e4993a2446c8949251522f44994213a2ec9588b17a1b2264a132c494329112964842222653f1dc878948448b950c4a4a194128a468a194113254aae2aa57408aa29431964a4328d5484484a69974445fc94a629393e23a23a224bfabe58c8f8a09290bb1c61dca908d25262aae17619c3d8634dcaf) (br 169 (k 8 15 0x12129612c598af94b38cad83b9291c61fc9b83f9528e89b04b3561dc598a2b0656c4da1e25260ca68a294227413a948da05a504a917a5d82b83f13660ca294f27e1762425fc9a91d132bb86312526aa79291dc2d42a4b494b2869292b252ab8c195b1765a4948af9735552712926a55d0f27c5a4ab9710e627e1cd8d2522ae4fcbf93e15226c2f9292eca790f1c61123142eca78be2cc4f8e30b993117c4790f55c5706c96931a5548ea9628a132354b492514113e2ed2952d5729e2e659ca2a1e3b85d8d926a58caa90f23a1572ed294dc93) (br 91 (k 8 18 0x1112521164d4338a923452c0f8a11526a85c88b17a26d410930fe02c4684508e1aa5c86506528a4848926a3361cc4288912160c5045795537e60c631352aa4a4349264d8428570c62f4398db8fe29e26c9326a5993e22208e4dd8d25215e3e8c500483511a5791116a314530ab92631a624948da22c46936126264468a92cc4a4e34746d49a8d923a484a294343c49c7189b09b0762cc2593e47407e21d1d1c6af8aa8929552a2624b98a96049a89085a1662f4b98aa2e42cc4f8a91112643643ba528e84d8b891d26a505732ec3314d2822e65051d4dc554a894d0b30d94a5352b6584aba1ebb8ab9272420ee53cbf95552c9a8a095529e49cafae61321665444487b3644a4af80fa965155747424cb694b29a18c3d85526a2f4c09512c2484a283189f2b64d94343d6b) (k 7 13 0x65c4793f26a2b660c578999361262246311e112168cb1322825a488812c3f92b65c2a44e8892f2ada9643c8759c5049498309f94528222c892621945755c5cc9088928a4c44844c4c48d5242a6a5643caa98306b2aa55c6589b262948659314d527)))))
(br 144
(br 98 (k 6 12 0x4894e26c509310a1234284408a725225246a4609129c948a11522ec8789193f26646c658598ae2bc43c4d91b29d5323e4982c8e323a49c598a388923a4e429c50a1e2cd4915e4acb7) (br 146 (k 7 16 0x1492e6664c2ab621eb083496112743da91752a2584912622ce5e4a59b92de46c4c4e59b93065bc999675244c5615f4a281e4b391b54cb796165421e9c93325647c5d8792625457115113650c9899515b28e2f52710f24ea985b93315e47c9395221e46c8f8488c32156917f28e43cca91f5254d0912fe29aa38a6a5647d110871862dcb992b14947c5a49b86b10e47c95a8654541) (br 106 (k 7 16 0xa994d28224487855a4615248ca093128447438cb395d2b65f446a722a2575291331562dc9f91d0f25451b09114e574a391d2a295923282888a995d29a0ee5e47908d16e9c85b953096504a90930ae5cc3b89b87723431a46578988690021544f91d15f1864084f91d2a450853c718ce2ec2a49f15f2c28ea46a48ca94908f14e2852715224d1f) (br 66 (k 8 17 0x2dc5488d13621c4f84d93743c26c5498b24e152ae88914f5852b11f25643c48c8f89ba1ea48b88515847d1892a663c8f85097323e6c88891f5a45a50f04118927e204bb26e47c48d0f524444a4aba5856d10f13e26cb08b49124891d1472e647c9b96928246c2ba18ca096e21c618a94ac878949330692a4b48fa1b247c878108bb252114b8a9a2d288824c579862ac7d282b688892b2964a48788d8af58493a3a11123a504692f253491614988a38831474748d8209a12e220c5c51d4ac1dc958658bb1424ad97126918959230ee28e504a98931565e8af14717a17a475270eeb991208927c24c8d89f2bc4dc8792b23649c38caf8af0421a4408a98bb2f45589311ac4893af2b995228e5dccb88f47c2ec8788795d6848e91f52545) (k 8 15 0x1c43e89b14725627ca11a91562849191b0b71429591a2f42cc538bd0fa23c9589b05313651c4092b2345511b25611a918ca10e2ac4985788b09649c9590f2353911b2461143292b15f312504a98452f41dc4f8b71365784d92b17a23a8785905b9b21a43b84f95e2a84d8af1957322448c48c4fa821ecb689193728e4e44f95e13e5e92725613e43c2ac4f9530fa5e88e94327227caf63ca919714e53c6583f942063204368a11525d8a9951286878664caa1e4dc9389c95327e4dc9388a8ea92272504574b896751d1f)))))
(br 165 (br 53 (k 8 18 0x2e659ca18d92b629c9b89f071a221c64dd290e3222c191d30c26c53abe4c44a4279310831426193f09f1326595b14ea389b91d1292cc59c2789f12960c8e98626a544948e324eaf94743c2225049498b3665b4b721e0a14448e88949c2f46c82597f2ae218949832c25049c8bd50cb18a18b930622243899a4e31c8316624e4cc6305306626c6c8319a71124f829d8f2ae5982f58f2ca55d431390b2474599c65b85e97f1725949c85c889122284419b261abe24a5345a89293115f504a10a6931444991122a46b4d299d3322f4ab91d26294a8e9585e8b514e58c21c1b4599422da4ac948712824e43f8b351cc315e24d1f1652da55c9484186711a1dc29c3b93f2dabfac211a194418a750c4484e8a115e11a21c5789d30c43c9338c24c24d9714e8f8ab9352822a44fca38b90ee55d290a3a525d8d90c51524d458caa86510a2d46a93126a3152915f26a55ca19b2538c091f172364c34ad23) (br 60 (br 152 (k 6 11 0x2ae5fca18cd9712be314a18e353ca385b871a8e5fd2726e28648c318439322dc2da48d816d429ac094717a5453518a16e1ec438c54e52b) (k 8 16 0x4ac5345b9271264cc2e495a469a95519711a5a45557f2d65cca1a3a1949284389f1322dc44865943106b98a994314349c9992526c49cafa9ea48ad9371952aea388123a0fa0b4b48691420ba6345b88d2e4958cb9852565a51d3642844d54911a35426cce8c6a92234579722865247189315e8eaa224e1c68791d22e47c53492a5623a5344294914316e45d250da2925c4a1a6a6c88784f88552458c8b8b52d2c692b23a24a234b9205814a45cc998872fe56cb395f29e2dc2645d9292aa51c264508a718e5248738c5543d87f1962344a4a493338d231551324942ddc90991832be48d4d664534aaa52958b99471232b64cc5d97b2be658ba84daca2844c9554ad1723e888b99431c6494a68a9a5251c4941f8b497b18a234a9ae651c23ab89494dd171531572c650c418418cb45d9f1b330654c43ae6958bd9250cb0f6a38a747d39)) (k 8 17 0x2aa4fc6c89f26256cc18a72be24a574a88bb1472aa574a498123a94945262718428bd2522843b84f87732cc316b29a16e30d29262a18495432b651c50c5b8931c630d390e30c668cbf89316e30d2943c57c939472ae2ec4a4a09491422a45048e94ec78989292821d88785e9762bc618ee13a24c6318e2525fc5d8468650a631c5387715f1b25b450afeb084e8a72aa2ec94894b46284639c66584686510629c4490f24e5fc4c4a089123a57c878c738d4348c284b38b39c618e50c938445275acc309f94129a514928d922249caaae612913a638cb2ce718509292da5049c986a38aa9971b24452347c58cb989328a4d43140389326a24e5249f89f87118a49ae618a49d2332c31c889970ee48c658ab30a8fa2e16e5946593f28a58418ca91865545d85086109645c26cb5143282928c526a1712fe234409316048e911544aa83545b8c327e989555752906315f2c65151716e38cb98c34e52b))) (k 8 18 0x173183474a693f19631e26c718468c31c665a8e24a2f43b89343cab88e96b2e61dc658c3286938498e30e315b2bcc321e19629c618ab0e3156b893f51d1f0691324748d9270bb12638ccb09328e2bc65a3e8b8a29572e25f4a69632e62e645c658e316eaf91f28629a61a5614e1322445388951ca691d11d07a4d87708d0eea88a19630c624c6191b2ae56c92a1e29a614b98c30c62925dca6a8693893a2e1732bc5a89914e5251f36458c8e94d0cb16a5148da2e27250cbfa4e28e514b194327230d2b4c44fcbe9550930fe2345b8cb0c638d5f2e64c45243d8651365cc618630ab1864c4e349c49c92a2e22e51c31d8314e27220cc39c658c4e4c34ac4ac4fcb29250865dc3294d0ee4ac7194949d1f44463c4d8892ba444444658a757cb19431c630c26a2d44d8b7152af8a731e9c8ad8931c62725cc7196951c524ad92b11261a3e4c541)))))
set_option maxHeartbeats 0 in
private theorem closedC2_5 : ClosedState 238 (Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).2 (Nat.shiftLeft 1 96)).1 (Nat.shiftLeft 1 108), (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).2 (Nat.shiftLeft 1 96)).2) :=
(br 144
(br 84 (k 8 19 0x1272260a32a6958931ae312534348a727cbd11a12357cca8b729a35c5e849d472b25345f2925f8234bb1ae27c5e8b316e5242ac508b31762dd7f11325651c9187d23a23444cb717ec28499491271429193708d2922cc5b88ea28408ab1ae146204498bf15635c35c5393e15628c3d9531ae27d4521e5e8b311d10e4fcb722c2fc5b82bab2204b084684b10e2ac6ba3e54c8983ea4647435c2f88329224c21c8e9972922acbf1661165d48996ea28aa15624c95854cd70f65b90f23a2cd1b2144b85187b12e22443c5388927c2ed8310223e43c8d90e3061ec4f8bb2ac6a415cab0fa21e49c5793e1541445088d90f5dcb712b0bf06aca94554d4d49454ca39391392347392b21e2562ac5f45796d0faca87b2ec95) (br 80 (k 7 15 0x1fc0f8b71061ec4688113148c48c5103c8fe2bc9987311e2cc1ac2786726c4cc8787b03a86b4ac5393e5b893534104479560fa6648a8af2a265416a5223e20c3093128a28c2ac51a464a42ac5189f21e4ac494c388e938959370ee1d4438ab14523e1d54725246825cb317624e9482191b51cb730c1ec2092712614c618a88530fe598af0af26ccb) (k 8 17 0x16126229e5f4959372628a91129a4e453c8891b10e43c89953246535751231ae27c89a8a1ce21c1a44394e2cc22c4495627c19c918e717654c27e2bce726e598b095311248cab12b24639c439462b24cc4a90f16628e15c338424f8c62361469c92515629e2248799515f4ad590834c45144393106b0824c4519150ea3e88912a44d231c44aca394915e4e4ac9134a543051ae25b4444e0979564d48518bca220d41296d12b2221e5593523a8d49594949882296124a1ce44c558671ae29c498959231944b902a2aa213e30c27c7f09f17614e20c5589f2cea28890ea2fa444a6a4a9f88a9250ee224ac89193f50c958d498d24a454a30730522248888714629a9194e3c848ca689f5143a8955452711314e27c5347922212621c298a3946388518a70512ea4cc949111cc248650d716622c5d8930bb28c7109f25221c6915625c8507b26618c4b8ab1132560f42286510a88945224b7)))
(br 81
(br 137
(k 7 18 0x5110a274b888b12221c658a115e2548889f9512be4ac3d83b8d755c9385a8bf24e1fccb2645c84393126a49c2ec419652624ac452f432c5a9672be25c5e85488d2524c46ba464989387f12726a59ca79ab2b69589315735c35c5a8a111a26cbb23a24e4a449c8a95b4acaa82744c8a935caaaca1522848891a4755f03895735c8e8a15acb71111450a29314556320c29e545352aa47c928a928649c5c91124457c9a8b523e44498a3a24ce7)
(br 143
(k 7 13 0xe74e4c395511d26a53c9492b50c4692309d17248cae9294642744694d0ea2e4658c308d23a514a6a5611523252c6ba9251c50cc3a52b890224e24eb593512e48ca38a38b317a5c44fc458a91329c9230b89722cd1939c8e9221962e45e8c311a48c4a45a91d2728ca2210e1fc32d2711a2a4a1)
(br 147 (br 78 (k 6 15 0x15c3588f23220c2284c8892225b8ab1110821c4c319612316a1bc4186308a0ea39cb72e4538cb0e72fc438ee25608732c2b85328e2fca49864082984929a18ca48b517e2ac95) (br 159 (k 8 15 0xca254494888a12621e9290b9262ae850949262428a1929085292b291d2a639c468f22da2e49884c9550754c45c91d11220cb50c454caf96b10a2d4da9352aa5b45508f0be1dc5f92b0950832ac5b88d14c51ca98e728443ab22321dc6b92b0e70ee23c83147252a48a68a6a8a2344889515b2e692b1629a50d2314e14e4643b90e1ce2f439cbb11a5946192310e8889491124a14ecd88889535c2fd1d2724ac23c5f8d723a4ac796044ac4ac61929604a160c56c5b8c311d29a21c61abe28567) (k 8 15 0xa38c2a6a284b684a8bd0b71022f42295504a2843d69427c5e85e931222b28a10a110e4c48ea4a2a4264aa850a4a614288c28ca06b1a0c317e5645e88a1525643511a26459c9299111a32a8a12a604c29650ca4c4548b95740caae841895a6a39c8e88eaaa0ea39c5b883124b5095a9aa286205e23c418658d70ee2b8a70712549c93114d2e6174ab93916b33e56cac9676253512b13559cc887107128648c9aa964a5550de9a514e5e438991204624b681e8a91f495a9a2354511128e5642dca94945504197a2e42f44fb1616e51c8708128e254a124617a4c49180f45096eb4af60e723a5a86225253439c6b92b09917a4fa6217a488a1664254508bb1722f41d4aa8bd10e2a88e95507a1888d54479))) (br 71 (k 0 0 0x0) (br 145 (br 138 (k 5 9 0x58caa8b92e21ce234c89552e25f95d09f10635c928a18c217650a921725d43e9712c224519) (br 162 (k 8 20 0x12b29e1444ac7311d256a18958292e6234658958cb1c42fc958771525c8ba09432c5d8b52842f4388d71724ac4185f0a20c64e89309d2344aca797112b17663cdc86a4753519717e2e42889d3422f52507d13a234389c134231a32c3524a1862744689917d8714229a2741a94307718c50c7115e5aaea17e274388a117a17a9589914d24aab95f64465c6b85f8cb28632e6445397f1b750ca955c5d4db95313e31292a9e24a5d450cbaaa25853f0bb2854909910a18450c57a964d531) (k 8 19 0x2f2524989291062ac6589310e50c618bd17e12654c9594e32e15c558bf17624c5945c877126538c353c474474579492ea9a824d934642ec8d152ab8cd96323a5443598b2de5fcbd95313e7383888317e2f46191d2c2654494c396332a9493151c50c959551430e22358b12b0ee29d1d13553c4742399b2d62c29a8a891d11a24454885144ae94d3128c86b8cb18639c5391d12b30266ca791d1c4aa88d24a888a88bd286186288a15242565c87d2be55429c5592953c4c91d1252865248c8a897f256594928bd2ba24aa494d2045445a9354a58107d122654a187111a46435c958a716a65529132b088c853a5653c73a22a58a38e717e2342045f9352aa0944ac5f96a32c1c4b286526a4ca3a14e2ca27c770be4ad4f12b32e55ca7822aca29c288e70631522fc48a3a23412a1449588d544aea3224a50c3191d1252aaa88a15244d4a192b11a94b0211a1c439cbb1722f51160d3f))) (k 8 18 0x11512e6b48e96503caca47446a9623a2eca58bd5cc9f8889ad2e661ca588d60ca18ae9ad0aa30e2649d2ea1e45554522a29a2f44c8c08bb4e44a44b87926aa5aae13aa7aa64645445a97516d52cca8baa2a3022149a93122a285650a914246854a3aaf84194310a58cc29650fe45425c3e80b00e35cad88910632c32c6b873106b9b3659c6ac5987f1350661fc5b9ae25cb38cb18c2443187f2ea4e46596116ec18658b317522a4e4658de25c6b84ea9616e11c52c4a9ae25c65abe22a25cc3a9ea983f8b91222042189d12e0fe18c989110631120f45a97225c4a9ae3365cc3d847306418e584522a4fc5d996a393e0be454a18388630fe1942f8ae22a2be5448e88e5f93f09d10a52c468892ce11c6c48a97e14c2f8b51425b84a92e13f59c8e9531dcc3))))))
(br 95
(br 136 (k 8 21 0x1660d21644488d10a2e45a8550f25b8bd0f620c2a64b9862ae57c57c8e9972fea38af2629185da2647c1d4c087d13225429c4ca564748f92909d16a16a95a3216655c3b89911a5bc2b91310e2ac5396e9f81c8552324c4a88d71561fc538bb0c32562caa8929165474929021764c42644793123a2545d9ce1325b8c31dc554a892b2a64fc6197a9384e84a91d2524689592315624e4ea3226c0650ea44c9d24a59859172226264bb9271122acbd2dd3305a9ce30c4a84a84aa3251d1f1552a61562653f49d39) (br 152 (k 7 17 0x50c20c3398617aa98aca7e0fe1ac3d83d9566b9391762da50cb195114e20c54c359672e25fc2b8c61fc9385a8a713249cbd1762e41ec4b8570bd18728e4593f50c2f49f8774cc26c5a897165274ac8e60850ee39c992ccb70b50b216a1649d1722321fc5b8b913a4b98695821c3d8c32d4538368790d24ac318772745c89393309513a2ac7f26439c8b48c2bc738598851162643d92b12e26cb726616a4949fa3a2ed13) (br 48 (k 7 15 0x8c88c91221c9a88d252264a289a9190c6b18a291624a9f8a287d1122345d89524612e22c9a88d30d2b08b24630d0f22612e2644685c92721e264a2b0e2325845a8a906a2149294d15430c8a89928a4585c8f21524645e8b512a21444c55ac22344c9454fc81) (br 40 (k 8 18 0x2ac898c303312530c9188d14d0fa2c93a0ca2ac990b50b50fa4c87518623c7709d0fa2d4b312300a6749c89908227466c9586326e59ccc8ba9235e4aa8959235144e94d154928b52a40f21f4990ea2ac5497a0a712529a1f8aa1142489287506ac087d15711653492846a4e1164ac2290f24e5349294e1564d97211a0ab24622caf979234352a429cbf86f1721ec618b31565e8b507706a1743282cc3d96a2f42685d0caa287d26423e6b8bb21e30c8e8275530ee2e4114a295f0ca2d45e8329329390f5442644e89b08a21571524152a88548b94d44695d2e24544c8b523a9483c8750da274a488523a4a41745389b13a534878855c48a95146481) (br 140 (k 6 14 0xb085510a4a45395122a2544e8a692b2be48c2c95126625c21c3493525226e59923274468b930c174a68a923a49ca88429232744a9562924a4b092b23a544524a8a4e454e7) (k 8 18 0x29c5485a87b0caa287d07528a2d4e70458411723d83289916a0aa9a8b924a738972f44d4a297f0665944a8bd1132fe49ce721c1362744d4738571362745518c3289523a4682a8439232743f88b11a23c4b87d24a0fe25c9a85d135254929664745c98626654cc087f17627e18c459250ea5c91d08f0b629c3987f0a90825d8a389526a494a5a7e1ae4cc3389d0feb3854925475272ac4acb694b0d22a4168590ba2f4194991721722a45ea4a57426c468a91761342c8549a94944c91d2e24284e8991522e4b50b51728aa5228e23a18c5da6a1ae2ec8e8fe08a2d4b914723a2a25a88b3022145d9521472f44e85488b17a1149290e0ce22c5c89d30d0f0a923a1fc6b90f0ab12e2cc5a89d13229a1144e89916a2554310ab8a3e26c4fc9191d0992fe59d4526a23a2f5250ab1721e45389b1522758149d49))))))
(br 137
(br 115 (k 6 12 0x6a1d44447d18326c4ac928a12224c4a292e2242225449b12e2845488895e468810990ee25c2442c8750830ca318a92bc25c4c96e5e893) (br 145 (k 6 10 0x2a41ec912222624444494f2e48e83888715e2445c88d04124e2f4a792b252548a89250f6514989425d84449891d2e64c8a10550e235cb52562eccb) (br 139 (k 6 15 0x2dc5c84ea8a2ecb092727e0bd1725ad352c24fc9b922256264418892c2296929420b524a515530f62ecab87f1374d42ed2725626655d1d4c44fc4e92717316a58d3111a4cd1118524a5845796326a26a55d330bb49d29) (k 8 18 0xb892b17657c4d8b909d0971523d89b13213a57c4c91aa8843c958b288795f5ad9d3622aa35d25132a88a20f69881dcd71762e44b87b1161a4454ab94324ec489588b286124998930d225c4c87d2344d48a89313229e26c4695f33a26495aa2288a1262948c489295524e4a577176888948b3262214c295f2561f44491116a2a42a4bb4744443a8baa6e262444971292a45089b08b0fe6acc195b0b22243a97a2225849aaaa13a57c4c96115f17a2d45ca624a41bd1135c52c9a98328656d0f07f0ca2cc548b5474234548bd2ec1444a4c297103d5849910a2345488922216329e2bd292e2254bb0571ae2ec298950d712aac8af9372c69883e997262584a7a52444bd035c632644a8a117626a2a29b8972d4cb24d53))))
(br 74
(br 101 (k 7 14 0x8f91b23218c19c4189722e4f893048a2222e4f89b2bc938a707726a5cc45cb324e29c3f89b1064c89587724e4645448c91b24647c87127164388938871061ec9192b1364c8671192c648caa89b24cb51192a218c4d9761550a6544710fe234a1) (br 94 (k 8 17 0xf66543385d15122a408b08c20ba988918e721e27c25c5988b13e9582cc4fa5648d610af2ea48c8f89f1661660d4409530c295a863191114f2e257c4ad6729647c5843b89baa6ac8c094b4c44fc3987726a16622c3998639c53cb38871ce24c618771322d51b0bb2964ac5a93748c98aa228e4548d92311621c558ca86147ca9a86388239392625ac1b90f0752621953712e0ca4d517081186184930b69513024084522221ca712b21e50c5986b8790d6224878772449f1fc48c318e710e10607c1891b30c224a495127e0ce45ca593f0f29589f8b392b27e52c44a224193e2a21d4a193723e06320c8f8ca224ab07b0e61dc4492b29d27) (k 8 22 0x8b8612aa0842494d22249c388a195114d2a2959271511c430ada0712324aca690208e26c2d60439ca889f08726a5445588a1ec1548b9351263c82d5640822c961272445311230fe1c41c4ab22e24ca111a14e10e1ec8c9561424988d2a417c8d90f23e2324fca59ce1064b93714d092554ac9312323a859c2985f10a8f87126e13e244b32ac4649883511f444af18117526e5c4a496128e4d4635950c21145514d3064e43885913e51c6912728eac8d095911b0b21c4694c454c7394716647d110bb28e4c4888b09952925c4c0931222a685a10247c50c4093106f49c8316611e48c9f2ac0e4a888910214c49c8f0e22228f90e5a85585d2361c44694261899)))
(br 67 (k 8 18 0x9a8a72a20765fcbb07713265c5a8578a74649a8bb32c17a224a49610c357c830bb14e55ccb50c2ec2f45b85329c3b8538bb32d270bd2b65cc3b8d743c1fc9a8b089111a4645a9765cc2bc5d9962dd1706321e2344b89115e1dc5084699629c4c8d717a2a51f0bb3322ac4e8b70d713a8796326c1ac539110ee18c5b89318623c4d84c84c96a5cc5087713624c539961862dc3184c8a919663c5b97729aa1a4e22a464928bd24e24c284c31ae87852cbb2b624c318b708d1766592745c4444084e8972d45788b0ee284444b18a92925e8cb47d670a70ee1062a49b07732c2f42996116e2ec5385493635d0f0531222ec3b88f0531262eccb1128b8458578711561044491114e5e8cb47d59) (br 60 (br 172 (k 8 20 0x16a5e8621b42f56315f14258ca8a8620c4a45c5352628a8418b71ce51d3f0a71ce5cc989111732ae39826d470e606cb5a8654c4acaf9970ee59ca98c62be29c8d19d22260c9594d2be5b8a995729a26e5ccb735c23c5c8730c616a4742b87b0fe5b88d1065d8cb0892221aeab8b717613e5397a9384dd2928613e2651d28e45416e1744689d1322f53524a1321325b89d145510710fe25626d432a61cc5d8a18368770a65d96e264a10bb1422f44c9228789b91524e27e5ec9381cc9f15e2ecd711e32d531bd17a35c4b88f1962bc5d9062962f46b88926e23c57853176b1a2e1ae45432d7313722413a29c488b51769b8a1292879261ae32d1f) (k 8 20 0x13a27c368a987b1269883d92912e0fcc19231af45c45cb389724e39c6b11130e48c359531dc4649593307b1fc4cc9126205a57c8b8e26b81982312526a5c42389395524a888a10fe4194e1122565dc509272621c4b387520d430471062865d4929112a61f87126c5448c95f16a26c4442b86b12e39c4d8775c4464af9352aa948c89992ca4c46909b24e11c99923106a18c62ea09b0c61c428aea245350490da1447523416c3585f0ee14c5fca395549c8b89491735c16c2993708629c878d70eea98208a108643c238a71712ea36a865b97213e524b68711021ec4988308126649c2b8218ee0e24cc9b11129c2a25d53522e1d48d2e429c958712a21fc5b88312610ab88ba8b510a409425d84889917618c4189f28613e24a1fc9895f35ca1a4606b14e5cca193e2ec48a4e45c8f89893516e2221fc4293f2e216e4b8994a52b1125e89a9251321849891f1422ec408930932d4cb)) (br 87 (k 6 17 0x930fa20c3a86330a22432961093464910cb126888b714213e4644993109f32c319350a750d230bd1868f89b) (br 78 (k 7 16 0x7b2ca5dc45c5a8471710f4ac8490d21172cc938a70fe8884d5192e60843ba6224a0fc18c4724427c4b89b2861fc4487b2dc1365443a8e21142a8211422442dc99965444a291a5c88f8e71662222d457cb68650ea2144993f2665996e4dcc30d70aa1c48889916a48c3d89714247c468c324e29ccb) (k 8 20 0x14232ca186321e1ec8f9670bb16611c8f85f45c9b8c309b16650c2dc264b339c498498b530c2f44c893186918508bd1862d45b85e8a11321947f0b51321f48e88d0f62dca910d510bd25630c469230a908e32c618228751f44688927c2ec3e88d1ce2145b94e16a0ec258cb17a4184985094e1422e4538652442dcbb1521884f8710da30c20418c93935544989112462465e8931423a8cb13229c3285091717a23a284418a70ca488612ec50c3189322e2cc545352be5483e9f848c9a82d0c645c8c87b0ee4888311a22427c8c89129c2cc4695f16e4d8ac81d2c21dc3e8831262145397a22226c5b877126224b08a72d448c2444989294329291aa20691262cc910c2235612a455))))))))))
set_option maxHeartbeats 0 in
private theorem closedC2_6 : ClosedState 238 ((((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).2 (Nat.shiftLeft 1 96)).1, Nat.lor (((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).1, Nat.lor ((rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).1, Nat.lor (rootC2.1, Nat.lor rootC2.2 (Nat.shiftLeft 1 151)).2 (Nat.shiftLeft 1 119)).2 (Nat.shiftLeft 1 96)).2 (Nat.shiftLeft 1 108)) :=
(br 136
(br 144
(k 8 17 0x6397313f11657d2b23e24c898a68491162bd390a68a749c578d21762bc7913312618c388c315e4484ac899232ec544c315e1861e4578bb2a2529aa0ae27ca7893a8e38c12a53c7188710647d471264fd5929a5a40e4ca8ab14a494a58d597757cb6895ac2448af92b1122d22e65f49f2ee28c27c7514f11251c5587557d754e4a097a1124a438c5d89f2569384689598d4a4a4aa22922cc218af2361b4b70c30d21b4469490c21e44cc9395f2e65844a48d2944d8a697114a929961d41842dc5b529094ca8d2a4a2540e4a487114949438c38d691d42dc895d4bd03e8a5113266218af23628e26cb891b0ee10a1dc4a8690fa958a51e4b7354a1)
(br 156
(br 72 (br 141 (k 6 16 0x24e29c2d4ab1c62bc618578ab0ea294bd2320af31645ca995f554368579aa11220c5988712e2bc144389190d61e4349670be224b514e26c6aaea4a8b9) (br 143 (k 6 12 0x30c354579751862acb91322fa2245d4b3a7e294458b59460aea7e22c890d51949995b2ac5cccd95b51c2d46186588b2b6519ce938ba8af29631c2f8cb0c76a45c8a31ce1d519) (k 8 18 0x14a14a638e316a1161ec138671ae1cc4197a1592945a8478a532cc315f2b6564b38af8ab17a2a85e8ce4f8a985d8b55cc66cb9ace564738831c63c86b83187b13e2ac13e1dcd51326b97232c5e8658bd06222cc328c2ac6a8bb1ce30c464539835ac8705186326638cbd14e32c5994117314e2d45c9596fc6a85d8cb17a2d4988658388a324e5e8aa1aa29453916a98598a511a28c28ca69191722952717329ea989730c54c57cb98b518e20c6588b12e29c4caea1322945a86b52c598c30b5186439ce9585f52715625c578b309b0be2acb51552562bcd50b513622c5296315e3556707f2c64388d17516a2e65b4da9551c6254529973324fca3a4e4c5591972f65cca98b30d517533654c6a97715eafa66a58b38b946517))) (k 8 19 0x308351060742887117a0a20c40ce2888307216aea0f4368750731663365449f0e72a65d4a793f0ce5b9191530ea21c73898875296638b386b126bd8b995311221c4acbd18e5b8b39314651723a13e35c209bf23a37e1ae8e835947694aaaa24c451c51da52aa4c45645f8b70c654c1f4fc1ae9995519d270e72aa2ac8c8a547c58c8b8b71ce29e2621ed4d2ba5541c45baea2f49546cb50bb11e27c1ec9498335c538bd18d2fa16b0c654cbe9aaba8a7aaaac83488d14a39cb597e4cc0661ccb686329e25c999aa55434a1b42283311a25c4daaa29449ca88972666aaa60fe6fc258d71aa5545ccaf94b14e26d5327c0c458c298731065d8c717e18e1d4a694a73a5624e1dc5f8c747c1d4c694d2aa5648f8d745c20c448c70a99512be20d2b22e47c2244191714e47d4b1e46186b89f9511e4538c30c330657d2b0ab23235ca38c347ca30c713657ca39332325f96a46cb9))
(br 168 (br 72 (br 153 (k 6 13 0x9b1c6332594928bd1aa1644ca5624c91818c5a8bb17a9595314729e918931e40af2acbb95f13e18c3a85992b18e32cb54646a92a16a172cc86535232cb496512a29513) (k 8 23 0x5d95b2b252c32aa629ca788c95f14e54cab14d16a7386595523a2e4c31550bd14ca586529e47413e5e94f11a31c99197336354c18a705315e53c5da262d4a597229e35d1948c44ca6873ad253c56c598d72ce24635d132e5250d524a5942e49912517a28c528b51aa29a7385723a5943c89913e1cea994f2de17a3555f564172938cb2de59cafa322ba5cccc91908e354638cb06313a19cb314e2e62d45c89f14e2cce70a30c72642d4c2a322f5230419231ce5c848cb51466151930d3f4ac2d45e8d70a317a4c8718b9aa6ac8b929e2fe29c5a8bd2da17a20c2ec5a9cb33264d275cc2d46aabe316574d697337266cd495f13a29c52d25125614590598a314e2f5752ca6649915316652c6a8c71ce20c20c519865ca5617a32c7194b27e2ca5e45193225629c3554b2e5231272468da8e11a5945a8d52b24744391917922629e44caf93f5648e8619234654b2d246d41)) (br 90 (k 8 14 0xa322618cd68931362ac5b889875256a984d87108219ce70d72e652c899992925545dc39a4e0f248cb084087917e5856908c8bf59da54cc6649994b28e5552b47456ca38398e70f26ad2b12b1534fc8cb0aac8b394b14e11e7393315617e6189984d2a657c58c5989739c106389869585392b12760c20c358a513a1e46389952c464bf48c49c3787b17e26c9493344c8d97225632c6a95512620449cb389f0e624c872462aa624b489b44c49c408a324626646c9394d30c899720a318654ca3a4e26ca086a89b1721c4618354658bb1720b43b8f21444a87149d75564a1) (k 7 16 0x7b1361d4319591062b21d4aa8418e714e9391b1ac44c9583a8de24e1fc4786b13618ca589f8ee44ce70c707518e7394a0ce1d454c188ee4ccb72fc1144695524e27c918a311e464a78a517e618248510c218c3887b0b219c4185792328e2665ac3c93f0e72a644c3ca565f89993f2565643c89f31c296a39132362569faaa3a85f8958cb1f44acb186386310632d652943a8ca4c80c8870fa1662045649530ca1))) (br 90 (br 91 (k 6 14 0x2924c48e953254438bb95f09a2621cc6f2a68984fd2715e10c0f9462ac254bf1532662fc8992b2f41cc4998e0e646c989132561312ba4f97528e6a80c9b72364ccba98650981) (br 140 (k 7 14 0x13e1d440893840986518b397e18e27c6184f8c312b13e29c6bace4389589d2b25acaf9171332ce4ad9319617c9524448c4889493f5dc3486393e4c86188f9772be48c752ce474474ac8b3a7e959335d45649891d1962fc5cc2ac8b8d747c2391b23a22e9893324569) (k 8 15 0xc19232264ac284619672e644c9593127435c48c1f0aa4acaa8316c42fc51831112274aa94d6042eca58991952f2ac94f14b0ae57c8989912b2265ca9a554911552268d81d45597213e30ca1132644d081e54f30a2fc24461a8ebc8d2895ab25e5810410aa2e42845caaa2ce285b152430c6589915927ebc9673524ccc4a3aba8518bb18614e28c73a3e44c658a789f28e4cc0e46923a614449222fc45c6b8ab08731c5e89f133133226a791d30a2249131231ad2129256899171130822fc4aa661728d85791712b46cb19815ecc48d8a4e2621322fd131472828d97b31249d691771463062442091b24e13e45cd4b3654d2b18125654c4896924e998959132668e8a11332d252d495d49b))) (k 7 15 0x13f0d239c65c71a4e1b43f8289312d2224ca8ca234aa8a512b0e22144488d252554a103f14a5c84d94112b1ce49c1644f92a48c998c08952625d4acaca8c83f89b11a5095525229a2bc919330ca49c4395514a4c99618627c538b315614e2ac438891943a8a52aa16e0eaaa8452ca5c89931c1a44cc7f2522345b8b29190624a52b06306a1443a88d554988638392824ac0c4248de4642942348c8ee7381888b2665b8c32e4bf)))))
(br 144
(br 80
(br 101 (k 7 19 0x29c618a313e2cc5d82e8712a627c4a98d08a2948a8248d25e838c2497a57d2714b24a8f8368af8d238c4da8224e0e42685d0d24945287184b2144d83787b12a27c2e8851263ca9a28e30ca98bb17a0d21e4499531767189f2c224a21c34936b49230c313e27e54c4f8b09769191f524034ae94d1610fe26c938618fa0a726e469271365290a3021a4389612b21f5150428f22944182d31529) (br 97 (k 8 18 0x4a94713e22c8784594721e338af08d18a4545786290f2b28f83391515e47c6284924e43d810d507247c7d14a948a38592be21c9490f14721e5ba9246c3149194324e43ca388b22457c918690fa584a290f28e2ac2ac5984915f505590bb16ea48b098d34a49c6288916b2c2454c69b55646948a8926243e87105a1a5291b4504a88528e249c0f54d0a89412345d8772c246d6918a17a51c438770da1244296914a49c9488d2242f4289410c549ca69155246115127e6148f9751aa2e6718b31271125457d02491a22459a2a50431442a9a2822822148914129a34ad248c91) (br 106 (k 6 14 0x1261d491246604a481294a4c494848c499525187913629e18448825ab24c4b88772bc2ccc09492ea2564dc998b32269f8af23628e256358959c6294524770b4a9a1dca492a3c85384b1472564f90f2a4b7) (k 8 17 0x4907d2621251514d16e5c4c694a1d41d4b893119d292a88cd9a508a1d52716e5352503d22a4a4ba8e22522525d8b31562462ac2ac7192b11d270e21a4448c20ea1c449c6906904ace88909258420c938a31661c525075534a08a50890a311227c34a4eb492226e534d694512214ea989316e2ac3e952152504948a72865dc4b83c94a2344d8518a72820f2a48892520f2528428912352308d2a62f44aca0a3e46c879230190be244a92924a42460642488152420c489524a434a3c94a234bb1122825c494887226579ce12928c4d88915214d34620d2322619cbb24c524514ac8bb0e25254104905a2bcaea524c457c2894925229243c8d8ee2549890a2561241dc4aa9a0ba0f44286d4a4792dcc5))))
(br 143
(k 8 14 0x488bd24e0565d53f16d14e8d94b0c717e50c5e94550422c6aa5214e22c258631661ec2fc5991b286a08ac94f2ba94a5618a23c498972b235459a1e16924eb592b04918a2f4538269290f229d2b60c5045786928a494214928af2344b8d538c31c2fc428d229c2fc8d06b355430790f65d44588517a234a30b311628c318a189112e2ea564a29465e8a187d4a4e751c294949411aa1451aaa692939c39c4494f1c60f6504158e70be488c1895236236a18b331c2949294315e22c2c97e12a1ecc18b3355470a3166354a78bf35cab)
(br 87
(k 8 17 0x2ee294c08e714e47453ca09192521dcd707393711638c9316107b124459372525288731421c538469952ea5146288f12a28e4384a8852acbb04b1ce8e8254429561a4d72fc4f8a29b11512be51c94949534066348c5252b087394917b2be2446b8d2ba97a09314127c488bb4fc8e8b9a6e08912e4f91d1aa4dc4386a9730a512a354412dc5fabe2c24a44393748c4a45f8b713e2f4e744c534a387388929448ca390e0c625c3c873a3a21c4192324c48c3e8210ae1ec7393714e1ce5049b8a71c6535392a610648c349ae5e8a391d1120d650c8988224c7196e2cd1b)
(br 164
(k 8 20 0xab0a2224b987927e5447187196e2a24fcbb15310e3d8c50690fa2245f8d48890fa428ca98d2946297a0fa042b494e57c3145f8ad95316e16e2ad6923228e73aea1c613e2dd432a6c393f5342b657cae8c7354629514a451cbb96d27e39ca88c195f28ebf9394744dcb99832ee0c6a785e88351c7186b8d527c2ac638bd18a534ba8c4a8e51432a174a697510a35c4f9024dca091d5b4624949a907e5cc999830aa4756b09f23a314428d528aafa7e1895d435d4d23a2da314e297d32a534948bf54c6a84f8c718a4756b0d530eaf8f217a35c1a85d1455d4a38d55442fc5391d14714a4f9169184a96907a24651cc510a4944f8628872d628654d2526e0f6a2894a4617a5342dcde8bf1ae314bb87b4949b8f2c385e9255450f)
(br 115
(br 141 (k 6 13 0xa094d20c3d9470a654c4992326e27e5049194d2a265c4e4468a551c23c499732469b87715f0fe51c20c8e94136651d434acc7143246224638a515644cbd0a728631cb7) (br 135 (k 6 13 0x5394f22650cc38590821c44a87909c94529622c871262565998a1162243b93915129e51d4518a5e86a92b252534bb) (br 137 (k 5 8 0x4a43f98308626c49c9b9ab10a5f8948c52ce354354b396e8e8ba83c9063549f) (br 145 (k 7 15 0x5292723a18e29d4726e2fc29c5e8498a73146385d97e2a247493a8e0be5cc4f91d34650c9b8bf14624c1f4fc11c448870ee23c9b8930a71aa294a388f126628a314d28e5f829d2b18e27c489292f45512918a54cb596f17651c2da1c4a50ba254c28d52ea47426aa23c85e91d09488d10e9591d2fc4789314627c8b) (k 8 18 0x1290121444683d90e0c70e2184870c61bc408a53144582a8c728e22c408a72f414a6448c8f2234bb09f0fe3145e83f06117a2ec4384fca398ec186623a50418446a8e3dae614e5143082541984b51c5397e10e29cc198a35463820c4a81b0c6c19762b251c948528c24da8617a1dc3189113e26c23459ca59730a64dc948f253cbb54c0d52a29488b234a684d94f2be22ca50a71162fcb72cc57c948ab2e64dc354a386a93f53c9b8c629a314314550a512a634628318c729a3152b2da2455130e0a526c5e8ab0aa5f88f27ea18d48c518e2fc534ba88d54431c4f81687e204790958bd50c2f49486d17d2e61b462a8ec18aa0a6459061765f42a87b28a13ccb94717a3544794693893)))))
(br 94 (br 98 (k 6 9 0xa790f12e28c718a723624e52cb988d9455045188d8a717e5ac948f643d4707714649c538a88912ea46c7b191362a084987b342504585795cd23) (br 146 (k 7 16 0x2ea54c9b99533a5f466ca5937145545591432b61f45f8892f254cc58ac93f2f256d7d15152d270830f24e50f10f33a5151b2660f61065645393e11687855a362b6938b710f2365a4ad8b4b16a993353435c674be8ce97d27ca998116e9581e94544d41) (k 8 19 0x458b097328e2fc1287d5449c96915f2a651c4cd771a921e4ac8d9395cc4ac458d730e56c9c94b26654c8d9696057d04fc9cb02545292e66b4d0ada11b2fe2588510f5a45189189f29e2dc9c90f1dc5a455923123092184a985f8d721487b524e47d53420c5645e58f1559518b12b2d6634bc9612ee50d3f06f1ae29a419612be53c57c53c212da634504bc9612b23894aa88879612568d9390dba5649c918a385f123282428a520caf8389792c253c43c9594aa88878a99ae8db1e18925615640a7e2864ad1b17e16e27c4995f25610215cc595f27e45895a3642b02a299d12b29e5cca195b3222fe99895a8e29e4cca1ac22261acb992b0870aa27c418ab11633654d2b67cb5ab24dc27c4986917328e4593723608348c958cd84193e44c6bae64dc5551575))) (k 6 12 0x23616443c8dabe4dc624a08872be918878b323a5040cca995f26e306879ae5b8ab14f16e21c464b094f2664dd2321e5d89f9510ee574a29372da5044fcb08792d65bc999372ec718928b746cc7)))))))
(br 140
(br 92 (k 7 17 0x3d8b718645c9c89d28229250c5b96927257c8baae28629c8b8b72bc48c639411865951f0a496518e35446a4647c2d4488629351aa9ca2e15e5b87391f22eac8f22a252c4c87b14e1869393916e43c3021ec9393117691aae4ac4fc458d50a093f0be1f8a0b066185d43d94b14115cd714e91a3e57c1d4409350da5c49894123e2464d4c313a7385391f2723145b8e72bca30579411862dc9895f4542acb68812a412e274c32d4bf) (br 84 (k 8 17 0x26a46c878e71462fc0fa5b51710f475392462ba2dc8b8ae90a1aa498e71c418a9494326a16652448c350e25b40e82d10aba96504b21e27c5194f16a4cca49750e2ae84f97722e46c9595f23a2964fc9991b5a46348b90f14b30a2d52929aaeac24086b8e326e43c48d1b18a564534948c717e1aa4a4169ae1ae0b45fb021f424c6a96531649ca59494749589485129a5b8ee2465349487118e234c085d16e27e4a5590cf9392fc09494b025d45955931448cb698d23658c2c90f12b27e8e92a7386291b2bd5113f11a2bc4089924616a4f81e9672364e4a58552a223a5444986315e50cac8a589715e8b92331450c9a8a72ae48c0f89315e5d90e09327e2143d98a47c738b328c1a40688f8bb0f66382b8bb051214309564a9221c558cb995928627e2145b97e4d4b294b0b39353565fcc296510a354ac8a323a73a3e17e1a4639650a317e58cb50aa3142d4ab8c717ea8a4646d41) (k 8 19 0x9b96b3224a4b088e9711229993f1352669892713327e20455a3e46c48c5b8c70f635447c638cb1e4348b69025344ac9b90f26618a12ca69272cec88a5ac22ac9189f244a4aea2d25c49495f24613e409770e22465dc4f92216a564ba9650312ca988b28d216a31c912755d0d505a2d627d4d16e4a425623c438bf32c4989f1562bc49d4916e8e95915f29a69465a6223a39cac8658e7204638b30ab13e5a92225639c879370e716e3a8bf0b72d42fc5dca48a317e4c44f96a39c2bc51aca91929275510d50ab2361a4a886591d1c4d494d11717e52c8ea625a83a8af16643cb38e713e2ac519229c89591f19621e2d46a8c7196948ba8af05a1f43489148d15)))
(br 74
(k 0 0 0x0)
(br 84
(br 148 (br 156 (k 7 17 0x54d272664ac1e4a98c50874aca393f2864dc9395908d18a5f9ce1ae4dc39c418d718e1ac518b73129593324e28e39c5f92724a4cc958c25e8a98610ee53cb193f05529654c4b95d27e738458d718a52cac8bf43c4fcab8b31c622d175845791f0bf1252862ac5b4e329ea38e70bd0d628c8fa564cd41) (br 174 (k 7 14 0x15504a55c958af0e247c314a08a10693545848f98516ac6b02654234428c713a3142a26a86a98a2085787123e554ab94d18a5c8c0b2a358a898523e65c718c49814ac51d2715143c4ac8f92710250443c9591f58c39d5152ca31a50aa274314409572c2554a5a664dc554ab95b2c2624b693723ea095144c2945b85116a5542355118130a47ce48b92921320d58d2a20f45a9025f8c093f18a49ca390f17654559) (br 180 (k 7 14 0x43c4593f17a17e15639c358d50ee938af26644d510bf23e39c5c8bd0bd49447c5e91d29444c6b8bd23e5a88796117a44c5a90a16a6290256444c578b5106234684c09892c223e9290f2f44e8850bb05d90f6945a8b2214c528435c8e8afac65442053314d2ae39c8e92547d41) (k 8 19 0x2a89328e25c4094d0b72e463412b3a6041041e89d05a2d43e94212548cbf94327e4dc998b724ea486b9472bc4dc93893246474a19ce1c651c4d8d70c09422343b8e74aca18b594d15e5845854911a39c494cfb0250d231552d69390e0c717a4d449c9a96eaf81844687717643d2b1c65dca192748c2bcb099d23aa38d62be5acbe8508b70ee54c6b95b12639d0f0d70ee9185c8b72b657c8787b2a62846a8d74ac5acc195b1ae54c7189f28e286554a48e749c50d231612c653cc099d0b71aa21c3e9424752b52ca30a50a52046294116a18a102528b90a55245043d97a172294a096e25c770b9302106528bb26a624358c52bc2e45a91d39cbf0b525635c5f9611832d65dda518a494878c486130a2049a8c524a23a43c6292555d9d10f16a4d462b0226a604b698516a3144d4bf39d130c516a18a1acce97a1ce6746aa8618a5085ad4f26e6153508799d13aa598149559)))) (k 6 14 0x5295917a24a5dc5f87b1aa5b8939830ee468ab04f8d72f45584da8e388612363162dca985127e184738b588b29e39ca686b0f68f8af236a091708d0d511ac885793e544a086b92517a27e22d1f0d72be958c528c91))
(br 156 (br 95 (k 6 17 0x7b10623c3b8a71462dc5e9ce2568a8ab1862d44ac3c92517a30c558c22bc39c47d2b16ea086187924a45531) (br 81 (k 7 14 0xb58c306d0c650c9884891e30c4189f39c5e83b83b96a264a689b0c317a488694bd2e20ea14e2ccbd11226d4749430d150772a635c4d88b4a50f1270510f64544c8972824c4b70c212e49c8a9862e659c4f97d2c657ca5aae9586b8c51561562f4618618993063b92b1270d624e4fce7156a686a8c3322a392216a3145288911650c95a828f8af) (k 8 17 0x3021dc9297516a3145295313545c878228a52f48f8314959170aa738d513723e578b514e1aa1dc5a87517a2562f46b87722e318af27c910b712e6345a8a51432524944193e43c4d460cb9a4e43c5cc4faae3b88a9351ce54c3b8d724a43ca18a712e294bd15ea8835ca3a2a2d4da94d4c460c4f8d726e135286739370f655c8ba5628655d0f0e72868f8c305512e4a4449572922bc9b9330f651c39c6287145c8f8c32d455c5b90f2ea2525e91f08f8b526ab88510af14e1ec638bd39c4acab8af33a2f4ac90f27c9107b0a62ea1acb990f2867394915ea89311e54b))) (br 148 (k 8 19 0x6048f8918d51dc2645789f3021d44188123ea69430e72864d8892ae1421864fc538d72463b89b1574ac57852473aa22bc4daba24e3144dad2518638830a30ea4788108122e47d691e457c999270790d61a43193126a49d6921e23e45c4f8af35c62a2612e26c19c9589b2464c97e0a59231e4a78a30992fc8791312b21e0e24cd2313e39ca48ee0622643095e2855114111f34a6143486b2aa54471142ae93a2ae2bc5095f28e50c5245094349c5e8b30bd28e8789b1474ac1c4a48af17a2a250c50c3b8af2926a8f2ac8a085b9421421dcb18bb2464dcaf12b35c29e4f88114222448c3090f4944c97a898919491861562245389716e5e8468ab2bc988988ab1022f4992fd15) (k 7 17 0x57c738771470f62dc51cb994126a354c994539cab95917a958959472e258caf95d2869189592516e45c62495a2a5345644e85116e5a54b1e41dc4d8a714935c2cc4089917f29a3b88a93f296534a297a9585443189f53c9594348ca30bd2e615e39d351324acd296518a26c4ac7391b2f649ca19691761322bcaf91735c6296a2dc2d4369330b72bc9d1412be14c95a2a898898491322ac578959230ea2bc6193a25644c918c32d4bf))))))))
theorem closedC2 : ClosedState 238 rootC2 :=
  (br 151 closedC2_1 (br 119 (br 134 closedC2_2 closedC2_3) (br 96 closedC2_4 (br 108 closedC2_5 closedC2_6))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = true := hFq (121, true) (by simp)
    have h134 : c 134 = true := hFq (134, true) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h121) h134)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h128)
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
    have h132 : c 132 = false := hFq (132, false) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129) h131) h132)
    exact closedC2 c hn f1 f2

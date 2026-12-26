import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 128), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 137))
set_option maxHeartbeats 0 in
theorem closedC1 : ClosedState 238 rootC1 :=
(br 141
(br 130 (k 8 16 0x235510d71822ac5f8c31d91425ba9a15630c5091154c24c53a8229e2bcb38bf2a62f6284a49112a62cca757c5346b8912a629a504a9a9e1362ccb095f2cebba7e12a56c368b32be17e504af18a524a2a8e2ee56ca38af2ce2d62bca397e35ca98608c317e29c578469772b654d3f28e9ca4211e30ca49530ee66c24c558b709e1dca494e2825449f851c950da1dc3795e19a2549f8772ce2dc61941444bf08f186ada665945144c8bf1225046b8cd15115215226ca7122122668c494d16e5e4c50a91392444e4b58995045948e98b282194b39712dc55ae6498c309107b334408a51322dc2dcb989b132628c32840feaf89b2a217e26c4299a18c6b86689316626c5087731451433462aca2846b9412dc2cc3b9511422dcc352537) (br 144 (k 7 14 0x1fc3c8911362dca98a12ee126688c30952565142a4578c0956514608b72fc2728f8793442843a95d28a6191a26e224b38608b7186554a28528934fcaf0b31ae1ae3042955528a9b8c3524a9a3a147514b48a714223e618d72a67692d) (br 102 (k 6 15 0x23e28a5485d0b5152a48851612a64aca51650d6ad665cbea922921ac504a89492ce49a624cc95a3a4e4294968931665948e93f26247c1ec529672ee21c498690ae1ac5ba7230ca08248b752511) (br 95 (k 8 18 0x19f06910a12a578c316e1e44cc629370fe2142dca993a25659c9f81c8912bd5108d33e1fcd68693aa34448a722c60dc2888508a345452954d26210a2448a8b50a73145545a8550d2514a915d28a2143a915112b28af862a8e2dc624a891518a2d45b9029682aa548b551c628a72bc4b4b198b525410618a52664fca995529a544a093a4e42cc4e8953045a8558b313913a534989332825b8c3165544574688912725457509c89557c8fb223f84389d16a1ec348ab14a2a6574a88911321ec8128212b51c9f966132256538973449b09d09d534a08952aa0aa5b4ae8914e48d4445442bca6a66504aa94529226254caa85452b2aa4c51128a2bca4a7e14a2a41dc4296f312a4852b3e2d4d69754dd1d) (k 7 20 0x9993713729a2744984995e57c4187b09922211ca730457c4798615224cae8c316e2444289d182204a288d13751c57cb9aa628a1043ba3a628be9612d65343b9552e6272514b98b74ac4445592b16e12651cc398a35d3f2a615e8e93121c524474b513a0ee1fcc312614e2143c8a128e2d44095316e264c511118622254c2dd2b1114fd67262474875d4a08d1)))))
(br 129
(br 102 (k 7 17 0x143045514328a916a1d44285a8751121fc2cc448a323e4996717e1521fc4d9332be558c34745645498938a50caa88528e4dcb89b10854cc564a38692422a52b25a5287d1472a2474a49312da2acac8690710b21a43fa5630d11) (br 104 (k 7 18 0x812724b44993711d564558a50e70aa1325294614a4e44992d26e9085295324253c8e84489d1322ad5f10e28a47c8e89c91d4848d1390a54b44891d2424d84fc90933294a985f52b26648457d45474474a2963256a09525f84394726e4cc4e86b25a28c248ab06b50c8f8590f224c5496a23a2d4c1) (br 97 (k 7 16 0x1d45289124221c9c8c10d29452944c84a9822748a91a34a2c65a93713a454294ba8b50a5122455492044684b88728e13e28c6b0872963888d0ee4c89c87710e47cc14d451c438e714712e39c328710fa21cab0a62543589f1660aa25c278312662044a88b0390d29092d0e71464e94a3f8a69390992745a8a38b513a8f9530771ce2bc518a54b42d4578a111a28d150b5474c5) (br 98 (k 8 18 0x1222543d94b18912a2a8a313a2a2565471894d4b29450ba8692722d4a2a6a4c8b489a8ed28a5753923461cb99373364d4b28228930f62644692a2a2264508930930aeb289c91a5184088d09d1da2a54d2fd1f2a61462945a8e72562c2534248c68672640f45293523e3064d4a312614314e4ca9654aa223407a4c88d30457c9593312b59c58d4b0932662bc8515912658c2a8af2d5454741663b9470ce29c498e70a31361dc5f89329e50cbb953565150a994533e53c1ca6a4c4264811822852d) (k 8 20 0xd2969211450661fc0cc409714b4851372da53cb191f05d29a5644c9394d442830885234910a50921a44d434922136444968ed0c6454790a51da564891370d254c4ac7385192d2a69b831a3e3f9322821d4d09772e2214ca9552d657c7695d22a444c491a4e8558571da1a4214a2a824d42ce554ba97f2a611a1ad6928a2ad332622a20aaba94b0af04e2d64393359c98a7e8e8ba93112a214b09450970ee1a44391d0a739c76a9a14a53c55d3128a60439c9c93728a19a6a27ea0a5615639c8e95326e90952272184529530f24dc7389c85915423839c991224d89a8e72561543c95311d294a92d429c22c9313e2841a4b895f13251cb29a92d2262888931690a88af61ca19774fcafa3a22296a962ac21c4a86b92629c5348e94314e55ace15254c1ac5393624423a9a9652221944288e93254c8d29a1364b4889565f8234ed26227c4ad1d484c1)))))
(br 143
(br 144 (k 7 18 0x149286564669551a2514a883487b1ae344458998b3176a894318628a17e254958a52d621468a7e2eca19332aa10a114618d116d554ae9955a45b5392341a46089328a50c6b9daa689f8a495d0aec487b1ce2b65f4b592d2ba524aaada5643a99512b2b25dc689551825b4328bb50d29) (br 102 (k 7 17 0xab15218a284558ba214248548690de344338d714618a564cb97328a9b93302e952524ab25626e4ccc347450ca895513f2ce60c95a8a6c430caaa66266292548c53622e88528e529390b31864e4ab93f093182628a308114a4e45a9552a52907f28259511) (br 95 (br 84 (k 8 17 0xe75553507715e304baa9a50412cb186b2d2306cb8b5b4e11c9b8a084751c12c2d84717673a7e2e669cc797b2ca51ca092b5149984696528a1ce5b4c4a9a4cc53499945474275410742bc468e728214a2442a9410745049aa66be84ccba9631372e6a29814d44d425652b125145149a8830f66242b902a68b58990d6204aa92b28a5a4998a295716a4cd7533e8e8ce93523a534c489a91d0bad897d28aa0aa22725146085143488132e5f48d39c514554429455048e9324a449) (k 8 18 0x1110f29c84caea594aa94525a3048a88893a11126436969252204448a294d2721b4948ab304224bc93931213ac2955182594304c8a8aa89152344a807c438a50d22a24687f0f228a4ac3fab21549493a2b24a43c8da11a2649994904196d2fa564551a2505392445643f84caea155150a323a4a434473a72302295111112b265451975186164552d41ac3b89d14564c5984e9390f2a883b84695164c7f12a154c14d4234ba9491da16a618a505286923a3c85388722a4283084123a28c5996a0ee59c4093a4c8ae9750b31464c8664994cc2642488d45439c5289903a9c8852442548e87b0ee3b436969304c5)) (br 172 (k 7 14 0x13928a454770af14e28d4f13912a356474a18bb2e6439ce17128c4a85996a23c5088729e29e22a9594e4c89c98d28a528b98b3146264508c694a2224d4a896a2562864d4b55145041dca08e74d51530c28ca089510e264408b514e6b8529290f22724a4bd8792ea4d48896a2864d43c8910ba4e488976214d1) (k 8 16 0x2ac328b50a12aa2d4c30a526a51ca08b593528e538c331429cab92b2b6688b696b1a255c529762f2504a48b195b2da5a5391121a23044b8af26a26ab795714a9594751424c1dc4c98214a24cad88d0be23c60976344344548bb11e55a7e17656c9594715e8a84c84c96a2744744e87f26a305430bb2a4654a383a8a94d43b49931424c2a4288852b617c479760765385d92b14e608ab0ca0ee17665c958a2971312b998113a9a98622567254534a2820c474418990cad99975cd5706528a53c2f8b351c514b195725a24c3b94e23a294b485483d8331323b8935cc2344cb0e14a56c2f8a728e9bace1da3124caea0772224749911208731e315471cec18888510c523c358b511a2924e4628775156730c2944386d0ee0cc20c4709329aba9ae26a29cba9511292a22a4b50fe15629cbb344a3)))))
(br 149
(br 102 (k 7 15 0x359712dca297d2b24a456cb29450e24e4ac94a26654cb894b14a514a389b94b18a948a28b3296294a3aca428c32820c52424e4a51822a4519421661a45185925218221cc39671462945a93e30c4c427cadab25ccc19470d24a4254a98692529983489d304a096e888544af87f15f1a46196d444518891ad36258488a8214a2dca0a724dd2d) (br 104 (k 7 16 0xa29692524e45489a9391e42143cab211a4d44f9462225285292d4844d43d93928a28a4d4b32422ca514a905d1322421397113919ca293f08a28a2649d2942642949b2be2a43c975214888af9512822ca505692724d52d2fc514ad89727e1392a69a86307526c5193e2a4224389392222149694a5a89685a89b10a1bc9693e484c1) (br 96 (k 7 18 0x11d2d227ca38af4fc0a121c831691520849484186918a4b43d8a110a6a4949325384e89f09f23a3c96613e5789688715e284c352c684b89110392ba30c5115f2725943e9351370c650cd498927e8e89fa8a4c84f94518611227c3b95e29a5084f8670ee28454a964692a15e54c4284695d27e26a9ca222ba4dcb2a5205f214888949351364448d3b41cc598a691d0735948525226a594224951668896e26a5152d2fc254a28a726e4b521) (br 97 (k 7 17 0x2944c8a11121ce27c5d462932284448c08ed222ae93a18a13a284c39023b48e9111114d4b50690a1265330a122212e284889371ce528a091115e10e2fc3a93514a7396a9c8a093529a1c4438950b32d25a93908927239caf3025943ba8a29e4dcaf85a94a14621c4a9652eac48a8941332594891512da0d2a09655a44dd394b4514a895d2a61fc09a65c3b9329a9654541123b49c844877184a294a4b5210992ca50c9a93327248529) (br 79 (k 0 0 0x0) (br 98 (k 8 22 0x54cb291d65c9f9290a733e564a58c4a72514a50bf13a26c4591a13a4ccba94522a12a21c3587911a4096e1522d48e94519716e2443caca4548509511a26a454be89530e5142a44a98728aab90e10e096234b49292721a43c8551ad4b09517d0f24a4a916a0e64e4a58470f610c1a46b1350ea4a4b49592fa15426551356ab835a7e1fc8711a296514a52fc1364a4bf14e2a618c5fa962544a49c88b12a4689a945272564a52cc4fc9c8598a51365f8a291d2545a8a289510a1e48a8b52524096e738408b52a2454a08ed0852643b45a94626c4544a48112a5b8a90792ce4cca588112a2dca5284284458751350de4749491a2521c4a88a118d4e4a294a12a5b95e0b62fc3494509d3124e4a5102284b485b8a316a214b49395052d) (k 8 17 0x889352821e41fc889ce2a22244a88d22ac484389b29654426a4c88915e3b54517310e2bc3aa2aac8468ba8132620d2a289522a222254892dd690994a447434945151222ac8908791510f22548e9594442e88522494839cc4a5a4a41649aa8a4c84a93528a2cd3906912a0fe274468951e491057a7231a2249c8af4857d2944442c8812b239c2a92912d28a3b4ae92906d1acb793310e2949b0968a52142d8a287310a224e712a5b96a2a2594d59332fa254a28a516516a2549a8949351832721244c856175b101d0d2264b29291e45b8264258831e44aafa738a99291312ca5ec7928a4283d8870de544be8a091d2fa4d4990792fa544a52bca9)))))))
(br 138 (k 4 8 0xab9490552ce35cbf15717e2bc469350eea0921) (br 142 (k 7 14 0x6b0f625c9f84b8991523b83b96126a2d427eaa93133426cc18832fc214538b52a6a59ae18a5044684f9ae4d44b95116e0d62dc504852fd671531a52d2628a98a716a334aa90533eaf9674dca189f9572fe2ae2ecbf94e26c10624d5712e6b8418a718a30d432bc26a5a8852da1dc688c126229a4a94b0b51a22446086933511) (k 8 17 0x53d5f2ce35cd296d2961422accd1761ec5f95328230c64c538ab1394d46fcbbab62dca19371391371762dd571432bca498a30c304aa8a516a2a42945d87b1371ac418ee18a2825a53f2bc07c5a8612a6a484e44eada888a390527e9a97e10a24c6089b9412dc4f94314726e314a10b0a7e305490772c62945b46096e2d51133413c628bf2a64d469c9a9572862ae5dc3b8d11863349f1aea794726ea5a5229e57c9f86baa630c17e54cc196157c9505297e3046b85a8d118235d7909712a23c6b8d25b4cd07152c30c5b8c10c33141825a43d98a05314e55c3b96e554136c19915b55314f2a66197e157286628bf1ae54c9b94752d2908118650c55cad9431ae30ca9a961ae30cbf4d430c55c6b9433341dc9f97ea0a5a27e17c419670ee29c51cbb9672fc50cc316716e2ec619712522849bb023344dca990513e332299672b6186a19511295b5491a22da27ca18c31a251c508c14b521)))))))
def rootC2 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 134)) (Nat.shiftLeft 1 128))
set_option maxHeartbeats 0 in
theorem closedC2 : ClosedState 238 rootC2 :=
(br 144
(br 155
(br 145
(k 8 17 0x8d0462a43d8950950952fcd715123c48849c319922521b49999a192544528999562dc5197e1da4a43647692924cd74fc538999511824646a83e8a10ad14a3996e2662ea3c8bc989544bb0a11524786097e182284469893425245248e99d1426c8bf1490f267c304a711e2fced5cc3569493532e5d45f91b5ac2662dc6cab25445dc5f8a35553f0bb2923b49f929266db8ee51c6fcc399714a50cb796b16e24e51cc103f3563b4588d50572326082c55126a50c6a8c124e3b49489ed18a30d50c111a2f48e96e5ac9f8ee33428cb79812763d45391e4585f8a12f262ccb86094e22c558c496117d17e46454989524baae62f2304648cd5bc5e8649791aa2f41fca28a50c62244697eaf8538ab2be334d90bf0c9514bf9492be7683f87b1561f4509750cd5249c96f2be355330412663046b8cd05757c978d551d03)
(br 156
(br 148 (k 4 7 0xf56645f8c91b22a6364c11530d665d3f) (br 163 (k 6 13 0xf51b22f4458a726215c6a8bb8bbafa574608d5192818bc9b3262574aca663561cb2666048d0c2cb8ab2dc518469731bd5f4c698b2ba2c2a295926228d5f) (k 8 19 0x14312665c5b92f10f23a6045b8cd0b332e35c53a3630c11ca298b23a4bca9aea2ec24caf97d16e608648a311a30c8792f2a61ea2544988d28a564559822aa4bc3b9413462cd1b1974fd5b14123a2348792f16628d6f3645044bca593f23649ca094536450c9395f1525e82a5750ce57c9799927e46c3c8911827a850c50ca2992ba8a98a70ee6094b40c43c5b8bd0b767457d612320a954c5288d122664a093f236928ba92f5741dc468f55155b0c124e1615d4cc8c12f4498608934c4a2854877182574af860aee4c4a2a06bc8be95d2ee4c4a2a922824bc538bf145184acade768aa8a1abe474284588bf1aa3646488e95f1aa3247968c62cbb84b0ee8184d8c917ea985889b232324324819195d5990950d92b239d2717a17a4645dcdb9192062b8651dc5dcb396b2ea26c7a9792be40d5330469ca0a3652533)))
(br 68
(br 148 (k 5 8 0x4fc2e8711820e22145d87913b136608f52a43d4648538c343c8b) (br 118 (k 7 15 0x4cc6194b27e14e2dc619191dc17e29ca91471564fd43186a984d93b16e30c6dc2dc61aea57d792669386b8d91520c317ea995b6b40cab387a9622f4618bf5ac4786c95f2363d493a7ea084683d162244928ad0772a6608609595bca593f58443c938a096118250c6496f28e56cac85f865236bca7627e5bcac94b28e56cf50b11522f4cca06a285f8a913657c5b8648ab16ea385b8bd1521e4a5a665bc2a4a19414fd49) (br 163 (k 7 11 0x26652cb9899abe0d62ec258ab50c192304bf23635c630a8b822dc2587611a1362aca19922a4668c140c0a92dc5694e33414c878d72063344b146458928bb162584568c107f1ce3349b17e35c554cf9412c229cac97718b39e67c524c5b965dd5150d53) (br 153 (k 7 17 0x50895152334618608ab152254478a76ac1265388f1532862ea3043b93f2a627e57dc7286a89250bf0a119a2fd9d564810d90775643592a738608a12362a65383c91b14e568bf2f40a92aa5598230c6645897a334f51531362ac57d5514e24c928548d919a1dc6489309630d590bd1592a61843797e33461a828189f9952f2554cd9a123616b31659ca58ee465592a22a265c1887954d49) (k 8 16 0xa31522f4478618d716e2f43b84d8ab6ac7f0d71463346492665c494aa9610425146b8408933045288d29c24c25cd71561ac1165286b1525b89b1420d6254468930ee284c11462365acaa8a5116668cb986bc86087708d554ac8a90c120630c2dc4697a19a54aa20ee40cbea8a52c9fab614a464978a320623c4685b88d146538c15bc26c508a928a49ca585e955152564a294b56c54c538650d62ac3243d927204548a09492be4bc73887b46316325530f464d455444bd6f0bd4fcbb1ab27e39c5d8bd2061262ec515034ec12c9f9b31925f445a362f24bd5318b17a24c24da108b2dc648ae1822a612c52a062045e8a92f2ba8c994b11661c9789d90357c40c5493f28c2a55352428c648548bd02ab38c499917a32481aa64fc57cbb56cb1)))))
(br 57 (br 222 (k 7 14 0xaa82ad0315139d5915b2a28c85d8930390ea2c8568bd1855e4790a9aa25e54914e3d4a113b28a5448189da923022f4bb08f27e56cb585e97657cc08934ccc9095095304518cd19230c334a08c91941425d953182324335030a71565243892a22c9b050982254528a088b30c5d9ea1762543c84a94e2ac648a34645e9b21921c42ac53982294304d589322d29) (k 8 19 0x4991918622c3645296e25c54ca895b1512ec9f9461825845d8a107f16e3d4bb9b21ea2b458a922a249cb588b0ee56c998bb464a714125e14e4d4558cd1822dc544f52326c89791b2b64fca49da6b8a48d923222c4cc8c89314e7391e26612e505030ab26a2dcc10ab0952c45d9812666497e1824fc2dcf50c91825f87a9169485b9272be0cac28a0a3228a5ac9d8b724e50457c81953182ac93f12732457c792322ee0a657cc58bf54ca291b2d6bc9da14629c6b85891e2362f4608b73b45d93f56c59cb09ab1ea1b2284a99ce4ec9f86c8d716239c5391b17e3d4bd0ab11e1fcd984988f57c2a629c15b5a29447b0e8185d4988a118624d3b2a645aa215a40c2843f94e23c23c9f90357c23c648d916e2ad270ad1b22c4818c319223c4aa329989f95118235c45a52d389b)) (br 46 (br 211 (k 8 16 0x9988515a24e35c911162541da1d4710d21da9394210a2546b88d19a1662da514592942b257c9998524a5d453aa21822ec668b70b349d4128462c3e87105b89324e208518e2b997a6c81825dae61aa55440d330941545085397a768611470ee294504b71730ee5d8a71670fa1c4bd364a90c315a2944b85d9270fe4c4a316e15b266364569521fc8f1ae648a08468c9152a885b8d9156354618c94cc24c7a9da8c8a596b1514ccaa95b1924bc0e4538e7302cb8544c694b1cec28ca3d529) (k 8 15 0x8b0ad2664889b12a102354504608ed0c115a2455119a2c869284494aa86097619d28ad4846c2b8ad2b25397a768612a419a54a921da8c85e8479562a45b8508af95b2665243f91e1824d97664822c5589311a29d512921762cc2b893156a3859ab6282494548938821c4be94909514a304348c92921c5851945cc3496728a27e5155b11b25e5fc2849f91b5d454cac88209314ec58aea894907d11e25c52895292292cba663b8504ad986254254c1176514a49ea156324518b70f21f4468a9464d91412da524648b6afe2da9782cc60ad62da97b2e2922d656d8519435c6a8e719a3049b1ea29529)) (k 8 18 0x2948c8b71522be2a45ba8e12a05709619c9714622d612326c85293b316514ac8ad2322a4ed0651b2354518851ce2a4608a14a4214948b58fe43cbb0a11863046488d12a15c548598bd28c5b84ba660c30d62348c87f0ae599331522765ac9996e768bf93f2765ac999763b8819bf2b62be6fc2b95b3645093308e8d92be5443d4712b64ccce9892c45699a18622c51981276648d513f1423644ec431221924fc9d8672b64a8b32ec8f08b0c9614608f50c08fe146939620fe49ced2524645b9ae11628c568d90a11525d8119822965acb70ad1b235c599191aa2f23648c9828d8608b70bb54d330b1082284ac8f515a26a6091940ca7))))))
(br 140
(br 147 (k 7 17 0x14e35ccb8b31ce1ce35cb70b630c9187a8c318229c318a18a92cc355672ec648418a710e35c4d8be98b13635c892c21e44684f8bb1432dcb59232c426c60992192548598952c235cae96d2ce57c5ac48d8b34259c52d5f2c454af26c86b8c9079365150f52ea22ced17d16b50c5b8c92b24ed33) (k 8 19 0x5148a8ed11620c2dc5497e3246a88f0bf1461461d8a70c11da23c6a93e6b85f9611b26ac498a881f11e59cd72de0c92fc4889f1661926c88f50c5146c8c12a291a06282254618a91663b4a88b38ed1925fc5fa7648d1b0b49312b25f45a442ab66094309e1022c42c49d8850c223481ab623c6719225cb78c316e2fc2dc498af17e63c9d94146d3315f0bf4eca28d522a30c504a498b2b2544478a18bb11a254a48b111e6a84a8b128623d5f0ee30d33054aa230c6c97f13662cb9a367383197b2763245d9151563b446cb78ab1aa39c8a96613e20c598ad1da16627cd922a3242c45f93135a2ecab09722a324998833554309f0ee2cc8a8931b21661b230459aeed693b13b1565dab632e2c45f8630f227c5985793b11b364c135d2f))
(br 146
(br 108 (k 8 16 0x15310e51c9997619c9f91b16e40c54cc589f0b2144348830b724e6181889f2ec50427c619032ac30d1b16e508a38ab20615c9392f2a614a5d95221e1dc5b852a3624e2ac24d1b584bd2cc27e999732064bc4d8b99772b650497959206c58a094725e4ed6f08115222c5593f20611e21c548c91164d8504a11525fcb317a2bd5350c2a439d1b0472ac39822527206b085b8a9a4e26c9d93310f2863988f1562864cc4793b19c548af2eca709b1922bc5b8a9961236324538af16e508979510fa1fc5b92711b1dca197a40cd7) (k 8 14 0x1522ac40c5792f50c3b89792735c49c5087122210320c358af50c5997a152324b70c91562f45990325e46cc313f11e0aa40c4790f2a4559112fc23c9f96f16e26ca985588f08111e549112fc8d8934cc6a86a93f2662dc0f9470ce5cc1ea9393b10f26d4317a13f3545796621e2e64ec2a481324888671ce5f9760e62dc408a19273123b46d11a30e1b48d9511845848d90335c478d507930e25c5190f1162fc2b6878bf46c2ecad91b3545988f2a42245d90321e4cc488bf444a7))
(br 122 (br 152 (k 7 15 0xa89611364d4a2850879152938bf20648c5b85f4bd17b17a11c5d5a92a42c8668d55241cc538bd87929240c9f9272056b0cd24c584b71552b62a6bc9690d55243c8458ab2a235caf92716ed38a495548d472c40ee544d51221cc478311421e427c3c9431451622ad4749c29d232ec2ec9c85495310225c9b11e2ac12c5e88149c2a4af97e2721fc4d8aaaa62fc9fab616262c93a8699835d692b22ec478c326a5845594928a4e4ed) (br 164 (k 8 22 0x35c5e84888f2cc5d8568812fc544c095f21e166354ad8a34bc7f0492d62b4a3893072122624ba9bd2fc4f8bb0f22246a93621e2464a448c3995a309752dc1fc5d99124627e2dc2a86b2461fc5391b2141fc5d93f2669c8ad13313356c51c998911625f9432f450c5d9292462ccd50b1334a912311b13e2c4459ae12e17cb38730d627c918d711e1f4c48a90da1749c885112668948ab13e25c4a83f91e224358830ee334c32826c8a38890fe17e1fd232b65049990f0b321e35c498a71762663f92324511) (br 161 (k 8 19 0x2f4a98b310213659c599592ac5f85596115e30c478b316e204a10528bf2ac5b88f2a423c999231361ce544bf17a22427c578bd15a2a4488938d526c9d9230e64cc5f8ab30423ca12ec1827687114a2eaa383986b89b28e6a88f09f2ea29435d5b28eb092308f246aa826cd526613e47ad23c94504092712a334998bb16e4d86191e4484589b0fa2765f8590e20f21c44d83619a1c4478d527c49c4a8cd11e449232a4b10cd17617e49c669331aa5889795119a354a94a4136588af04908a2c440c4088b5acab09515e1b45587f0af2a44cc9b28e21e599232ec4b89f88b2661622a49c88b2cccd0608a91422ac2f9661764d9232be43cb70972664fc978b730cd9) (k 7 17 0xb49391b226c5b8938b71cc5649c8d92065588f1391626a88d93f1032362a5510bd2824fc81a8e1565044792726a176176bd991085364a90790ee2143aad25649cace59929055947304948999762dc26c528b721e144668a928a13e50487962162355292062ecb306ca36514a390f1564a48194ead80a127c4998223c669b216e1e4918b312f2f4b10751122dc91a526b8948bb21e4bc9f88f1232664a4569612c48885898240cbf)))) (br 84 (k 7 12 0x15a21c49c8f25e26d430d52cc39cbf0a73aa2f4498b30a62462f4a497e2061248793658859ca2a9623cc387927608717e2acbb4bc81ab628a2fc5992310f1030f64d9a714507f122598bf4e49196220c49c9d97916248c2bcad1362f256c2e93924649d452a653a8e19a3245f89f8a723c5e8648bd2a210cad8551826a89193f35256c938932ad33) (br 100 (k 7 14 0x2a225487933115284b990312f27e4cc5d92716e22c22caf091a924ec5791e2f42bca386a9454548350c2bc9a8a312e1fca889b1822be51c9990f4545b88193b16e2bcb115118265c3b8af2ecbf12f206734ca87b16e49c40cca92754415e9793b12f24e919da2862f4a292f12656c9d903454d7) (k 8 15 0x17534a23c4f8d5065654498ed0c217e4cca38a38531512fc5688b1fc2bc354e993337a35c4f8d24d8b752440c9989790326c538af8a31365a57511628e9f8998ed49c5ba722d22dc5d88f18614e35c4b87313e4e4388bb186a989b1e422c4b8a30e629c9c84bc9c9472c49999a2ec6185885d91e51c28e39d5919a408ed58451ca98591da40c9193313322a1fd3929226c5b9560911a4999511866a94210328ea98b99aa24e57c9998b1475849d8bc87504a5853523a0e729aa386aa663b5591a4a282c45f8bb17935424e4aa8aa38a18d54cc5f449c913b53907b12f276598d71361cc5ec26d790bd2ec4985d92f56cac84d893176a38738bb1422543b88312626cac8e64e5611e4c1)))))))
(br 129
(br 136
(k 8 20 0xc317a4d46b9472721ae28e35c7f0e29183b46c8bd14e35c918bf4f4a085395317e4fd331235ec9d8a48c90c317a4f499a7e29e54c538bd17e3250f4d5250c128e43ca7851d0f1824f5352464fc9ca6217e5442c4539351f425c539671b2479310812620d44f84d97f2fc6488f18609d11e20c4a8588ce15cbf2fec58972ac2825f4c198f2ca2c42f8930f6b399d0d62b253c29eb386b12a18cc12fc6495f5bc304a893d2724c46c8c931623c6ba4611e2ccb19511511b232447ade5a49c8d74ec544918bf58519)
(br 140
(br 97 (k 7 15 0x1251162fcad89d07926a5645f89d26465cbe9352b61bc1748f3644d4b69454f40ee6c9660fe2fc479562b4588af8d50ba324239371824f428c648c13645886a8bf2fe59c3bb569d9830b10c926e2c44b97e1624a87718227d33) (br 100 (k 7 14 0x5788712e09a18c48c4e4a2951246b293b4544c4558af0fe4e4918872c42a43795f2ce18c338691022c4c52fc4ecb78d528a50c9c855cb594f2de9d93116f50d151432764546a8811624e4c51b26b8a88630af09519d331461dc9b09b1b23545889d15a1220fa315c313a304569ae4cc13a064988550fe1143498a0371fc6283587f2b64d9625f84b89d1622fca585f2ad37) (br 95 (k 8 17 0x24639c39c4187388d2ac578634cc4d4468e72462a22441b8694cc5795a4e458c4c49a93a0fe23a4084e87f20ca7136276524309152624d49c9466284189b04712220c564a08570beb789897f2749b8352ac5788d03a9564c426a5593b2464dca74f4b089d98306720c19c418950c2538731362bcc530426c234ab06089d1ac2989b29c0fa3049d11e244c510e548a68ab13a514b8915282474af8388ad182998504a69822be53499afa9b855d3128213a16c9d9450c6998a796728a5044e53b12d6b04e87323c1fcd39632ee1ccab08126e5dca79ae2bc2b41d8530911822ac3f8734dca70ab2d6ab88748cb1) (br 98 (br 87 (k 5 9 0x1152862462456f15206511e22c4a89b2c450c3b9526a89d) (k 8 19 0x2d24d4468a58d94ec929230690f62b61eca79ce24a39d7f09133254432a7a3021e49a867165157544910fe04210c609522629c8a88810f61cc204c28651520fafe26a309321652a4918ca8c25749c93d2c419c2e87d1392c44c91a9b8a88e72c24549c83e87f1224c88d09b9525843387324c8f03d83910220c770c229e4dd3511a5349293a1aa2741325f45894e22c4956f0a70b649a9e12239c2388b22a15c4e86f2de53d5f03913a2442785f0d61bc3384e858a9e53a862b24f45649aa961822a4bb8811ce4f45888d14d6641323b84b27a23491544264a88544489321a446aca11c58aba0d229e0fc9136423c588d53662444f4588915f5394dcb31430c113a26e6c9150b11024544789d1b44594e6b848c309314e4548b28b30c24c49d0489322a44c48f13a4986b961354654488a723a4c4ab85386d1ae1f418c9111613258423d5d1773129c93148d372c4a3)) (k 8 15 0x55c8e95f30a2a44ea7614e29a4ec6b95f1366cccb9029b85684b11a9185457d13513a2c49189b2ac35c6dc2a8733025047385994b0ae5e4919565382b9232fa4e4b14dc12a4e9aa9e8af91d1354e4274b28730ae1665588d0730ae29a409629b85991d2721262cc9a88d4dd3b1351794dc4e85893d2be5bc9f3162ad2336453cb783708e1bcab85713e2b45789b0ee2fa48c9884f8a7a6228629e5d4550912f227c5ad4311d6f2aca7073aba26cc28a91652825893d16f2b626c1e4be9232041f85724c5595f4dd33)))))
(br 96 (k 7 17 0x6513a2c49ea623542447a9314e42c46493d2725f8c313e13a2ac548ab92f2fc66cc489f2ca4d49e9ae1621b44a97116528e544a93024d42043997e58c29cab4dc24ca88650e64f45f95f11a10629cab09f1ea4dcd54e41e49a85517a2c44089d13e2acd948ca084d8b3162354504a98d5554538a92c22b209626c598bf14e558c509f1562cca08851366aa7a09928648c4f9532b24cc810a70ea55a628e95b) (br 100 (k 8 17 0x25e54d4914a1534dc30cd54e454c9893709b14a9c9751e44082e8a506f26c4184089b2fc579521524e89c8c315e24c4b8408912e24ea66081244a18bf17a524204a913f17e17e2f5374e4ed0b08a130c21c4b8671464d8831ae6c82fca1a620a90f226c529463544e8c31da928d943ca39450c519a62cb789d28a0ae19c4e83989d26a5581b9462ca3643f8a513a2b42b45289d09d28cbf1dd3728e0d54e44e83886689d28a98962364d748c1dc879330af0c6515432b60fe26c6243d92f2bcad8a320c618a79531565142bd330fe5f8a295735d15) (br 108 (br 97 (k 6 15 0xda27c2b8470ee28c3f91513b2b65ecbb92f2ce1221dcc50fe2de1ac3f97712e4bd0f28a28a1fd1d22a5988d04112217a388be959072584368bd3142745e8a54d43144d4a532e2f4978612a68796d2be23537) (k 8 19 0x4e42345387f2ac29d5308e9332ad1524643c28c4b8a70428911123895618c5486b8630e22a4518ab54d250a510a1f44888909312235c710c62a45549a8d72be918a88b32864d4a992f43d371672764bc4ec9793e50c478a50712ac366a896126a2ac52a6e2ca2744fa1e5148e8b122a6684085113614c274b29912764bc3911e13c518a11ae2c21ce584408a14dca707b0e727e5455325e14f16635c4daa24e4978a34dc0ce73851a5e1ec2443d869053204448a95649d294184388a91264f44188912228cbd08b0661a42049317a1022945e96626a1ce2f53d2924e52f43c4f4a39392921162045288d28e0fc2b8b294711a4eca79269b84c89a8931dc668d70772944e9469185393314635c9f8a90ab94e2a45189954d1d0bd454c5)) (k 7 14 0x5e9450cd28a4d89d1862fc51ca98a3a922641fc4b95713a23c4097e2a65f42c94515628e9c82c879102a88992f4618d188f14754c9d98a8a8998548bf1565248a93320423c4d8cd1ae49a3a14e2fc388998a72ae5fc2fc408ab2f428c4399a548a78cd11624c244bf151116204a78bf19ab08af31523))))))
(br 94
(br 136 (k 8 20 0x30e28ca788b13e5dcb39570de57c4b8988aa9310fe4952729c4549888514a29c8993f2fc1bc9891317e25cd71410890a72b25e43e8ed112878a12764cd250bb1462849f97926a2f2564448a14944ba26524604b68b131a4d53117e1164cc5fa2a4084c94126a24e50428cb49223b4509591129293122a5247a8988651ea27e224a597928256c7693144c5faa64f56109f0ca244448f5159192989151252622da2dca897e4fd331252da1b25b92726291956192454a985f9334fca48a89495b4a38a496e1ae50435c5b8a55ec3994917e17e64a6a26a4f44d4aa8ed12615e5449e8c31664fc9a8f29c94913927a56c9a949266488bf3d41162dc499674d45294f2be166938939623b45f89744d1b) (br 108 (br 137 (k 8 19 0x3e8951521fc1c4a997906227a2547928c2ae575394bc21e5055347459c5983b8bb15297927146166475531614d449c304be98935256d352ca54c8ea7215229e9791d504594588b330a4bcb39530c54d46085d49193d0e2a88b11829c91d09925e475414dc6524a1ae25ea98b329e13239c2e94f24e24e5e4d72e66149188318a9a8224b983d2baa9a4a47453c49cc89434549188927e5dc8e8b0a4aac849cd891526e6444fc9b92516e49d6106d2c24dd4f2cc25c5490631444a82408c594127a204218c1116494254aa8c50c52ec5b8d74d415c3789916222c4b8d754c7315f18a49c264548a52dc0bc5995f0de20c4995e32a1a49e94108d14a5b8951522824bc7396712657a6a11624e3b8979672bc398e754d1b) (br 155 (k 8 18 0x8e94107a65c9987f2b627e304890811f42244995223a52842895122194498a92ec618971510aa4bcad89511d0f24fca8a4622ca3054ace1dc5b565162396a08a0a3a16223a3ba463565049e86921e234a78a088d49c91a6a102214608608ee43cb38349b7272929415740ab116ac8a5474518629272c25052554ca716706b2be9392311d26a5049395d24a48c9f8a52dc68c9a87127e47492927246558559a526a4bc9312e6b8939450b724ea095f27a28e57c628a88812dd4908b24e282764d487169cb0a6a1862c4bf86089912e2c44e51b102979272b28784594725e29c4b89e8711744bd4f2ca21eac893a7227e584979272a656442a829289781d8532ce8d8a19272ac32881474b3) (k 8 15 0x24625e4e4a888923a2dc939ae116454b391d29c4749f9662b24cc979491492a24fc4286b95d2725c45b8a750ca7a46455450d754c8783b8a5282156a88528952e69a83794714a1fd270a52dc48c0d83787b0c62b82f0c12a2504588852cc2342e93910a224215272ac5b9ae12a504588b09470baa988524e30448c2e8c14d4a746c24c4f84088516103a1c44fa4e5589711d246564a590f24e24e48c54c55a6647422c1e9a523a11635d532ba28aa227652c9386158454c8e93511b49d4129c4bc1fc5189726a49d6106906d10a504499021c424c1fc498571dc939228d8979270e2244ab2cc2a4918d71662922cc4b8a7116224b7aa250443c6b85d91d24e2ac3999727a4bc6baa25055350d25))) (br 100 (k 8 19 0x4d4449271822a4358990ee1ae4f4af0d72365b8a30ab2fc499131610f21252fc459522dc4949395d0791322549387f116a98e6284124398a912a44c4c88986b91620c528a92bc9b8a11262dd1b061286224c887d2c24f465314142929231270a927e9b94544c559432ec2fc518ab2864d46ba2a1464bc608ab2d2182b0854a8a0aa25455a2a0a88c528c9e97635c5f95b12e2bc2bc2645f89730e58c458af44d151391522ec42a4aa98608b710a1822bd450a10ca2549e9760bf4dcc50bb0bb18a26a9baea215254fd310450852ba4fc651021763492f0d72ac4e46b8bf16e1fc328ab1023b5610931762149ea8a1761e453c5b9230d61dca910a9289d8932962fcad9432464950f020c912bc4a8991522045093716e24d1b1813122145699928a28454d3145549) (k 8 21 0x2664dc17e558d70e635451a7251448d0f23a266354628ab4543b4408792662861fc2094f166938ad8ed1022a5130911522264dca1ad68eaa61522048e96b24e3b4a39334fc2acad93329e2aa598d715b29e5446b9af1ce5cc9f85393354d3d15115249c468691221662449e9da12235cb10b32be2c53f4dc544768539810c622c618b34dc5882b8d52b61bca3a5e16651c9ea362869aa1e2aa62cab96b36e22c5895f0c626e6b883063106a18509431069f93548c4f49b9591ae2c4c793f4742a65753d26a51443d5b0b32d656ca9962898508abab64f45b84989515a5882dc992b27689993716e14e26e57d330dea9a3a1322ac5495927a918a393d43d3108911a5e45095b25e342588a28652a24dc548812f24bcb09313b42253d1271622344c8a90b31629f93509926a89844a7a8d85393327a8ea8260925))))
(br 89
(br 164
(br 135 (k 7 19 0x244668a11022c46188d9430b14dc4093b4744ecb08b103b0de264588c346ca18814bc39c6191b1260ee22c3c8a71362145489313e2dc511530fe3b43d48ea8604fac2ad9434bc810a712250a4a4542144c84d9422c42eca917e162494cd0a91021e42e8664c516e30c5fa4aa89154a4a289793728e19a5145f824855146334b110a94a621623d49291b17e264768c314e2ed11) (k 8 14 0x508a51621524d45b8f51622f2204a88b12de51d373340a64889514a2dc4c98a0fe61c254eb93b0ee5fcb3a6e618408b113f19a6b89728e29c2949a8c318a14e2946a8b717e54a4a1625153d4a44ec56c498ee29c2c4a894d2ca515691512822b4428910ba9e84ed512de13b2c46a8ad10a9ea6e2765449b96513b29e1bc9aad2afa3229e51c9d9290da2dc498a722a2144ec4899a888b28d927a4a4a29370b126e29457c4098a2646186b93d18a94a360851861fcab2a618a4fc25ca395294931494244b48d91862ec6b8338d915d1b29b8c312e4a46ba362fc2963b5371aa2ad394652f))
(br 159
(br 136 (k 6 12 0x16e4e4609551762d653c4e9732722ed312ce36428ea997d14a2ed2505297d2a62ecd914219a9893905d8c12fa35d5149d1304f2a249caa85b8a9a6a49c588bf1da8994709b14a284588bf0d74a4275354f51b) (br 146 (k 7 14 0x3141489b3221063148114214a27c618a992f14f24e9a855952c484d8bb15225e11ca789b314812444bc8995b1da5dc739472fe5bd8308114f3145d8851522de54d9118d24e18a1eaad9272ca51c76922b08c48bb13e30c7692706d2dca15043145d89f2262823145d95205924e4f45117652849cab09260ca14e42b65b8c30e23149a8bb9522862a52f26e94931) (k 8 18 0x5b8bb2aa504b38548c51762c454c9c8b2ad6949414dc2c46545908a254a8a7a0710de2953d126554156b3a62978468a92d2544a294d1822529c92706ca72284b6aaa51c54c588ab14714f24c9391d1423d42545888b14224c529af1363145b9b29c86b8c517724e51c578d717e156b29822c5294f4a084c8853122845acd48ed29e2853913523a35653c8e92611e1949a91d30e53d9715126a5155b16b23a9e97f14123a4d49e9972d6939b29ba3632e60cad85892626e49c5d4b0a6a47447437883296295391421372c260cad96e1225c4d586d15260d35504cd06d2722a64dc9b12753c544c09654f4c50811370ce3149314215c4e4b12ec2745753d26a474a795904d8a129e6c8939533d4634978f53b4ada8216e24c264498a14dc314d54e4c109c8a11022a4b14c513)))
(br 154 (br 136 (k 7 12 0x12928e988f506d1472d248a4a0cd18219a948bb4c46c8a389f16e204528a717692a4e56c2dc7388f29656c9c84e8992a229e33435a4e35c5fa522fa57ca9a7a2ed130c115115357c9488d12689850448a8e5453d2324551b) (br 140 (k 6 12 0xaf82a4608d95143153927aa784a46296f53d4b14b4dc4e52f27611a3d4a69392d21da3149e9414bc9d8c097528a156234474dd1b) (k 8 18 0x8d8988af1ce628cd09726e102488a793a09149c9c8aa93746c949152ac3025855325e5285290f0824549f05314e44c494a88912824bcb08ac9292822553d53c5044a8ba1222553912923653c978ad8e725e53cb8893ab24e49115b2ce53c7393728644cb892f204a51326284f84f9376648d87106d13e4c87388b1321049b92922646ca51525b89286526e2548d96d19a29e4c89b96f09f27223d0f2b626e8d9222361044ca82454c30951452c24a44094a27cbb3644c4ac96f2b64a42bc39c9493d4c47aa960ba2444a92f0b739c4f84f8993d45da4e24e39c4689f1262ecb796725e9c84e8f528a51c9e93727613a26e54d8929a13eac84e95527a4dd2f3640d649ca98c489b2a66ca262fc5442e8c308e9ba524e50f15613a2e6a08792764a435c498b708e2bd131531861da2dc619474e4f5185302504bc96d28a5cc548992c24ed3746cc1))) (br 136 (k 6 13 0x57c8993b10f0bb23644c4c8f52da4549b2a2948aa8bb04ca828993b1869386697522614a30c5da4e4ed2516914f4a427caf8ab0da668c30c312a264b3a2a4e45d893a264ed31) (br 152 (k 6 13 0x18256c5d96515e0bf28a63c6096227c6a9ce24e53ca392f1762fc61897881284768ada768a8a891312f1629c8a722a8e925) (k 8 19 0xa894321e1dc8989726e39c6a88793b24a5945798a2843d45099a28e454c78a52ca264204c58a523a7a8e7276588898e71324dc2ac3b89913e5387389f1225d8a39620a93d4ad90f27650c9b9da13229c619471023b48e95d27239c5b4578589ce1fd1316d2964dcb28e72760fe2bc4d98a50d3d4a44dc9493b2de56c9e8ed1132be49d1b28ea09821822c4314b0aa2594b68c30b14f463c9c9291911365d8cd2c22844f873986928a18812764a450d374744f48e8174b8a6e5952916531665c7aa9653c1249d8c78f5474aa94f4e52f282272544ac89914e3d4272554b68488b1272b298d2825e537474a382a4bb14230c30cc50a518a1b46193a1472caa88f292a4e5148a86692910229458951186272314a693b28230d250a898a1bc6b8c34f51b12f28a4dca79390911021dc5797639c39c9398a10229426c259823b40fc2b88f1da5d96213629e26cc512e35c9944cd9))))))
(br 154
(br 79 (k 8 19 0x51449ca895328a5d53115d1ea6048890f5540dcbe84e8910e65594524e4c44f498a1eb383587928a5e494ab62224cca793f25e56c4f494a324d8ac94513627a5392f27614e4f52321ea189e8af2722b44f5192226b89e8e72322a457857a524451312926649c59c4f5432b63991310f24e3b44cca722622643c9326c4442491313d2268c8591bf14e49c889132649c8ed09e88d126538a509d28a4a439a4e26cd922a6b96e11a264919451264543e89d2262a41ce8995b2864ccc11562b4cd11e1ea2aca289b2524bc4e4a1a1e4449184991115e4f4948b392a898488999252045492915628a1ac4bc929532049493621e49c8f3643e97612e4549788721e494468265271da50c5d88723cc3) (br 84 (br 108 (k 7 15 0xa09511164989d13211b10e29c9494f0964994314a5783292f2462e29491928c43c8c9390f52325389511311e2544d92639c1024d94312a5288c9565d8b391b11313729eb3a5e22cc490f16726e5b42c9a92f2554a491960413221e40871122898bc92329e9baa2648649712b65149792910248c20cab1ea50ccd07710221cb7) (k 8 18 0x10f276226b495d2722b64c49b93f2a6a88518ae8929552b2289495441b48116b11321eb49810da9898a27614a28c4d8693147389316e4e4cd062b023d4a395b1563ae2dc2ac498b748ca99271362a2234a997924639d3723656c2dd13286948ad8cd29e50c24c5b8bb0ca3d5134e42bc4dca3a3629c999432aea098228a0712824ea662264dc8da522824bc9b9da13a30246c558552da246bc8538b717e26c9193a9993106b26e23529304534b48c113752c53c6093b0a72824ca661812828d97d1829c98a8c88c88712e59c8d92716307e524a78932ce1a5370ed2528993313923621e59c9391315e5d8ed0d2c48a88a4a6e50c989130a89732264a52526250caf2aea989191b22628a54ca395b2324cc7693955c4dc918af1312fa5bd2523246d494bcc9)) (k 8 19 0x53c899691764543c8a51ae11e2fc6b91b091524b495911b464568811272a64bd3122626e24cb081ac910da4646ba2250d5d08b23622289a720932d25649da2a524a3939266a299218a1b41cc55992204888988c92262bc889391e49907398929a2bc97a7a3d49d94b09316e30c8da6609d11a24ccd8c34cd4509d2fa54cc09372322b6a29234c456c9e93313d28e2bcaa8d72268d84d8b711329653c98a324ea221432b654cbb22651c44cc54e4c1081292264ac89312209d2c24995e07a584a511313643c888529131266288f2ec558a493712f46446c938d7444628478ab1132862ac812225d99208124c43c1ccbc8c52725648791124c9392331254c1ec9929c29c4449924624caf13a608a189721e4bc9391b1190ee3053730cd9)))
(br 84 (br 164 (br 140 (k 8 18 0x17e24c6a86c9332d258cab98a2ec7694b0f20fa46c5b8f511b6044594d1335a45fae21da0c22ac7d1761da568929393642fc6c8a795731e9991b0bb3525b52f1450a257c97ace50cc9123035204754948ca2b4649aa15f1364bcd51754942ec538d91f4594928811ce264610a2474c554446c949371ce32a5cc9d96924c8e89987d23a3b49792328614e3b49b252578a312f08712e28c8f3245d8b70ab11e5a49b94516907b15e5441b5db0ec9911b2d2a697e5883593b01a0844396f0a2204928348e713624c9909313621ca195e34623ca307b16224c578771464bcc91370ee1545196b29a204928e713210e538891562a2272999625f84789184927658cdb96725e52d372ec9113713e26e8d92f2962964cc4dcbb1562c45b9b235541) (br 100 (k 7 15 0x2449d8a11510aa2043d92f28a294a316e1392acaf9451da4cc284949452be5d91e1762443f92f16e1a45893b07e1224297e1b717e9b89994351450c9b8cd4a5310a88bf4a46283c95109712628c5689b09b28659c668f297a6e878478ad12e2dc5d8b3a9e12e18a50c9fa5e21c50c4793914f2ba9488b43c9b17910221e5bd5115d4a41545796f28e4a4c51692727697e928ad86b1065c42b8498d921c4b8c487f12665cb985317e57c62a6e2dd1b) (k 8 16 0xaf8870b729c4e49b97f1ea5f8a292343c54c879374743d45b8c511b2fc294ad94306516e1dc5297e16e668878a78a1112294c518b236554988c51258912321e29e24653da5314668b72b61a543c73a6e46c9916d23a4c44dcbb132194d55442c4629511514cc154668bf10a878668b717629c6a8bf0c283d20432aa292941574204428ed081334a88bb1aa17643c9f93325e355315152911d26e24a12c538e71290c50f0a748c4744742589b2ec9c8911462a21fc5193211e5284d95b2ce23c8e84091b295253144dc8e9430fa43c9189198a20ccd10f15121e4a4cd0652ea21ca72dcd9))) (br 152 (k 6 15 0x4e4a897327624c4dc9c98a27454497a525043d45f95911e59c559a90b154cb49a713e2ce24d2f474a28a98a281113aa885b8d526e6089b89baa256c508c13142dc2dcaf2c513) (k 8 16 0x918bf2ae2463b48d9ea246898ab96714249c544b28d51429283292524e2fd371530a148c9392f2ec4dc5f93b24e50cb115525e46c939433b4c907724e2dca694713e4bc1dcadaa618a102294499222dd370aaa5e55c9b85553729e3d51b29a26e91a8a0b724689a3a15144c5886507726e14626ca78a88ed1369ba4e4792f06496e8d84189b13710e2bd1b1622dc979232ad391a730249c7a8a894348c17623c578b74e43254513a8995b29eac9b20acaa68985092518a2c444c939252aa2265096e9b8928b753c3145b51d05096e5644bced2b689982a084189b33250413c5f94121cad8978ad97e614a8a8e2dc674a29231513b45889c99a2845d85895b354f518135e112112b2a3a29e6047a8518c11dc5b8bf48ca08cb9410f548d274dd29))) (k 7 17 0x6c89b2e6244589391ce5445443588311e2dcf51514949883b4aaa22494d71972222c460a9e2524c45888f16e44439c5ba4a99866883129106334529ae494ad8c34bc0d6112279612ae6c89ca222da57c93955286284928ad3346a89c83b22253c4e5732863d4c11971ae4447a8cd15a4188891e4cc5da461424e4284ab92f56cb78b99391129e850893951504ed2461324749c93d0a1272989232c448cb78d711e584668af44513)))))))
def rootC3 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 100), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 147))
set_option maxHeartbeats 0 in
theorem closedC3 : ClosedState 238 rootC3 :=
(br 97
(br 99
(br 93 (k 7 15 0x2044d8168a889e9783f0aea6a28c3a8918810be218851452c64ec16aa22d664c8b47c378ef0851021363bc9312e28d030632be28e175632c24eca1825c9ea3e2f8a31365dc37a3605d27624d1f21a40c3786b1de2924944ed1b2524349b1465c919) (br 128 (k 7 12 0x12311e28c2dc4d8b315e28c6a4a588baf656a6a21a15e3eaca11e22e48c8115e1fc4caaa1230be8f9430690da478a59811354548184c91f14208a478c2568308ad18228458c8fa5625cb71150821548f943206518af53c0d2409031261c43e8995641b42e8ad0fe14c3d8b716329625c5195b50c2bc454a389b26a868790fa2045192d40d45) (k 8 20 0x28e4bc95a1a4842cc578578b325656c4590a085102ac8b94951715f15e23c1845089b11eb19231468d85c92d09945c8c82643290609920d632328d88d88c9392342dc2dd512644b8712423fa3e4ec8184684288d22e5988f1360a228c4088f81526a5091b15e3054506d10a264304b723e28c578db564284b98772ea22c908b3146434929291361821549589b1661bd8111e246434bf9550aa5245245693d22e8f9035b43045689b1162146909aa4617c3793f22e4bc1bc2f9172525a42dc2f86f6052b12f26c16c3d92b11617d1f09923c182508ad26a214be8d2a78ea26a5c45b92b126144578c109b5644b9211fd15)))
(br 81
(br 129 (k 8 18 0x909231214d4aa87f123232a292512123210e2652d0870e61ec4c8912c2464af12d12224c4c88d0fe918645154fd0d1212461fc569720234ec4996f46c1943b8db1164b44346d95d2424548108095b24a45433a1a1956f2361624b48d8ac9452365388d93529a5043f4fc9188a8bb14e4048d8fe4d95f04112245461d0d12111a2ea2c49d96522a2350d0e65386515a2e4584a89332a615a2855b17236d3f2362764fc589192b25843989089f9192428a8934348d8de0f2434588a10d61cc4b42c51b1b490933202194af41c1cc839212321d45388a94525a4fd0d17246cbf) (br 109 (k 7 18 0xeb193314e07611ccf85356cb38ad90d2324844a4ac91959c7f2862ec2784389911a54429c439961943985288088091651d0d232202464a723c3ca9e22a9f82843692929c544a3ac60da5b43a8914fc298a996f2422943389c96527a404404a50e6184229290ca2152327647943081122194398de838a286f15e4fc4342b83b15eb38488a10a627a38996294328e283f2ce2de5391e0a624c3793f41d1b) (k 8 19 0x808670990c2514a38551722452d0bf1261fc8b0772de23cad89b14e332184c092959c4a44893b332a3ac60da18452d4712217e53d154fc2b6a79432ec4646586503b12616c3d8ee0ee234bf0fe2e452817223d732b6194658438a768d3b2462322fd5310c11e4645f9251323aa5a0cb1429d8929292925349c8328751962dd3b52c8b0a10a5119644b14fd1f15e0751628f97f25a162578489470e6594ae8588a14553f07729e5d49697627647c40893176a18488b913291a0e1951764548f95f2d22e5352465044fcaf98123e23c3683289b22c5ca7624a1fc5c8a117629c58a8a2951b1190fe4fc8a89b11e244a185d88f1221ac5394706232c8c92947c5c847ca19761ac4d88f27e8382e47f17626a8f84651f06d2ec42a764fd1b1552024fc5d92922a2aa455070a711e4649f9491968f8aaa36236928b914a868479d309619626c5f89308f17eb393f0d69191b22d21)))
(br 96 (k 8 19 0x26640c4b84b93f266508b70432465985095e2ec7786d843a323bc8184390324c4b87796e122598ad045a5a524a08971260fe5d94723218d5549aa420ea9eac2408538a10821070de4ec80b3a2c64ec8086f584a496523e0de58c9d8ce96127657457a0e47c48c5d94b2763bc4ec5da0e47c5565415e20c5983e92e1025685684b10232ca745c8fab29a88c9230b322e11a20b02246b68838db246aca2a2de5f4a594927e5748c93b22a29614e918ef23eaca4a9486d8228752328b8ef20e16e2b424a455292c2ac8fe22a2845691616629c8f92f26654c8395925c22c598a71de41caf23c36c4889715e08a2e8ad22a40436a8a20e4848f88d11e11e41c5088715a6d8af0af22a1d45691625a4d49792b40c464a19070be234568569b623c508af03b11a1cc588bb2ce8188b23e9d82b5350ba5041fc284cb11e2bcdb14ea2a360fa23c8087791b1022361d45786b23cad16e2cc65) (br 93 (br 141 (k 7 15 0x6d8a51422044344088712228457a860db2bcbf852a3210e9e94e2524ac40c4988714e294489292bc91a0e26a21a5095f2524ac498b114a8f8a087f08747c919162fe484948819160fcb786326c03510e8693d25e578a510d50c2c42e8870a14345c8a547c8185c8a51424f49791f29c5fc459290c64da8a2324f457c528af04388336c8694ea18508a708510657a0e2324849e89094254c588a547c4bc819070be18c9b08722d3b) (br 143 (k 6 15 0x1150ba18c5c861302404124a285d0c629c409422944d4ef03d90724ca493b1022dc778b992329c29ca510c5884898110d484779014b4a88529350764a4408b708116ea5877a661948b) (br 145 (k 7 14 0x50c958ab9212061dc5b88383b19c9b09b14a284ab94e1260ec4a4ad8a51b6ca88708b16e2c4488a54ac9e8c50872ae1245b94e54c4f12d1262dca18329472ce2e49487726c244408b729c50d6f1fc5649e94529e1fc5b867242136a88a09212a65447510d1364049094116210224453ae24388688314e41c398b924219c969511450ca54cdb5352f) (k 8 14 0x458a51012ca5456b2be1fcbf88a94518a2e4a88974bc4bc5c8870af10a2e44095710e22d451ac43418cbf9570ce3783bade05f0fe409211724352b0c5a1a172544a29494ac10c3f92d2052f26c53c5789b10e29a4ec4389b4bc58c2e8490fe4cc509022e4a709d89dafa4d4b90af16e26c408b101890281858a5e4a51929650c4ec909872524b42e45285792d51c508b125e49503434ef12d0e636c90935256242554ba9350b115e29d2d0af29a5c49796950c4b53b25627640c1549a84d8af2c52d1424ad5b0b10ce2844bcd893b3024854f0a12bd1543422a1d43bc168550fa4d96229c61c578410aa32a53c99a2a50a52252314ba94d14a2ea294a69350670d24b49794d4cc6350353c4b50d2e507)))) (br 141 (k 7 16 0x504629470b122a314958c6819431150f61ccab92f2fe50c24cb110e26645ca38fe2065542791529c29c8f36c3148c93d21a1624a4bf95727a042454314554cc3f8998c50aa1fc834ac8b13525259c1d85311525e8190d18a25e51c869030691fc244b118a21a1444389320d2b0a127a12214cdb29c4354351455486965282464b09671b650c948a1a7a0910e68388311e588c526622d3b) (k 8 21 0x15a24c494628854f4468599160fe59ca18bf14353c9e92f0fa958958c50c52b245aa64ec2c6ab92d24a2141751515b2de4a4359530910fe04c599160964a44595358d330589b61624586b4ec8f08f2762845394f12b32a5750128622a36d2914a22a0b32353b25254d6f27e868a295d28248448963162162284489591570b1266174ad94918a2149ca7658d6f2fa1624649282b09624d530e62565bc314a9ab294a2e4fc869de17e36c9d84b26a2022646532a1625742599946459ca78aaa424b44c84fcb695914e53d2f1191662644886b2561953b45464c488ef13219cbf93f25e4ad474344fcb595b11631477933276a991740c2861ec9d92b4a42a69d96f25212c215192424785b96325a5eca39431260d6958aa865126778a5434314b589a92b0a70f648435893132245150ca2fd0d40d07))))))
(br 92
(br 172 (k 8 17 0x4345288510d162928bf26a41c5393313510f20e50c9791f0c726a2955d1f443c4b4879225384e8914944d49484892d21e5452513514a274209612a253a4623e9997645c2ec2e8652862442a9491433625a453c918e22448512f292529750811222c43b94f29217617659cc70ce91a4a27625c4ec9a92220424d2324a2c51712924a1624943884913231c48a4645c7ba1a598518b113a276999370ef10e6b428d3518ea789912d28a879432922765d4498a712221c094589464b41f44893a31c4085d88109d18e97a1e9289a97117126a48c87a4a2464b5474341b4598969392764dca5a6620463a2e8189990d13210a9e8a89633024352910d26a25c2a8a510a8f840c9aaa2204488b149421ab193d23e4a44f8588912be10a949230a50ba1bc3693e29c114918a740d512ec4a44289f15113e4b87f1222ec869ee2528b84d8a31761b4a293307d40c4349f84d18a1b4912750b) (br 157 (br 93 (k 8 15 0x9688514a4349a92107b10a2047ba160be8f828437881162488650ee21c4848693e10a3145894a21a42c879291ee2169b869cb2a0642d07143206434979213bc1547ba3ea78fa08746c7b85525a0924e84f88110e3e88d92109221c3e92210e2068d92321647c86a8a21a2849190b5541061ec4390708aa893d0492422447d4d42743e9511425294e2062064f5213125a4244a48a120631c48c979032d233b0e149242819235d4594af0308a10de1f4c72062bd1b25a9288395527a1022450f23e32248ca492948485887907246818969230c514a8790b2cd33) (k 7 14 0x2045747798e31431c8692524221a2745787b89b31c58a36294a32562c22b4a190713e2421ec778910e64d8a792321e484929464dc4849a96508a21e9991712d21e4e48693322e5892512b11724227c9b25a6295e31d0304f0da2064849287715a5189f09d2663dcb710a33d0b1252061ec3784526623c18a8194e43445ccf0529624b4908818a8aaa4cc3b90f2e64f4a728c4349090f31cb3)) (br 167 (br 133 (k 8 16 0x28e4cc204b70de0ee244568a524a5889909a8aa40c1284517e2645694e21a16e9485387714a2dc9308512e4344a52128c5f9ee33c3dc478b721e1cc4349993d24a56c4350318b35a9094625c2fc9f87716e4d8cf2741945288503287b27d9f1261262944d88551c1ec489712be1b44294309314a2796d1890cf246185355d40e2a888126a1450321a2a8228b10fa1624f96917328625c1f82d48467890a1a4f49493a25651ca18a726e5149e8b33dcbb) (k 8 19 0x18e4fca894d2c23bc2650d09f2e615453951146264ab90f1de838b092145c264a494522e2bc3284a51725e629212465944fc869652a2484f716226a2942a9812424a4928d39832a20e2094288812cc5847baa60fa5852328687976958ad1392ba5445dc3d9a716e9589294d2e2a485da4614d2b65c4958852ea2947b2860af14e3d86716e5989924677825a2bc298814a44e8cf14a12627496a9a10a5d452a1e778919465949fa0e9985393320e574639532f2524a29393125f4b290d1332ea584a98b09331465ec1fabe26c484afa1a1444c90f51c594d69890c717621ccc86d35a9696108748486a4624a434a38a38bb4842c45d87d18e2bc838a220e4355f12324a0c21955121d3512d45d03)) (k 8 20 0x4fc8689a8bb21e4348f89f5e46796b42c778218730c65849e92f1365ac918930814351b1233064e49685293921e434870a5162b5a0624626c958a896b25a4bc284aa95b2d643c9b91f48c9598e25627a5ac539672924dc4b89142cb3206434990f71421f4244b093d1367784d9474342444090f1624344348d8af1224ca562c26448693921e4bc4c8c540d5d09316e1443d8bb1812a256c9c92d14aa49612864f49185d87ba52858528470e619e5449695f4bc52495a522a65ccad95d2928794716648cef12340d331392ba47c8d90d07d0aa2c44e8d888119e42c5d9472ae1f44e81513e18a2756921aca89110321647d7d1472957113d16659c958871422446289d1231462c42889f1420c49f92b12e2748f91b28e529490a50c70c22c8a1162c482ed1b13e524858a116f21646ce49a96542bc5990b1423144e89f5c52954525))))
(br 87
(br 167
(br 109 (k 8 16 0x18e274a0896a1a2c450d1927e1322c49289794126e26e4ec3e84913a1a4a524a4d5210a32824951929c26a26a53a4256c8c93f24a4d8b093d1624044e4224de89d4944b96507d2152907d10a46496a762c62a64999734e25a25c8193d2724954711913a4ac9697505e2c53b26c5d8608bb14a244b343c4e44cca98990fa9484ea5a2a65ad251811321f49d8498b09752e29993f2c68ca5650c539de11e4dc4dd0d256256a086389b21a5bc434a711e2062ae4ec81b2a4ac4f4d443c5993b27e50d3d0b30854f43987d4a517) (br 129 (k 8 23 0x13b1de12cbd9331165ac194a093b16d18a14ea38730630ae4bc5f95f28e809334841cc9da0e0ae1222ea665212a61a419434af25253525e8a88085727619c9790745d371331321ec5389b09326e2c45385532a2b5350a751c8c94d21e50545019424941176378851531f49b0592b6504488a387d0aa1a4249362eca717e22a54c8089332650d170454ac95b27243c969193165f4a7282514a3126232454bf25645c6d1252fe54c468870e613654c234a751c4c9de2a64943789315a28c9f2744b44ec96a6e43c5a4bfa560a7126634aa89b4845052d26a0f650d2b51c9783c939166464a38caa6a4ac0a45d96716251d2f0712ba166978bea6a12e0a4ae9192c4b9b6214e5758118b15d1769da428a84d48a87b316518930a69124589a92b1152424b48b04925a4f92f26c4ac9795d2fd014340f45089d12b2fc378b310f22e2645184c8a32fc9ba023bcc7) (k 8 17 0xbd98311629c508a318a2c23153b1ee4849793726a18e26e654574ab9394a452a2e22a31c2451726614263cc196b2a65348b94114a4cc573dc9f88b92922a4844b88b945244c54ac1cc22cef14e2cc435192861664352d0b484394ea1a0e484978f724a1162525984550d13a15312e59a5287876c448c54a4b292d24a544458495531168c9432c6484ef4ac4849593508928a4849b89d26a2593d04893b0921ccef26a0a64649296e4845f88b54c978cf4ccbb)))
(br 162 (br 141 (k 8 17 0x17122a5747b9652661626c45f8934a44a4b8a821621f49a8350d25aca093626413628cb122a2d25748a93714e2fc4ec9693528c6d434a18a08990b89354cc5cd291f42744b87910a5684285894a1621bc1f88727457c4388b244504992fc4f4568a196914c0d4a0897162498a329c4544eca092514627499a6e54c64c99860941494bf23cdb1a724a1f4be96525a46427450a52252122538afa669a89593726aa090d0a72822149d9430e6274a99250a0b2a2744fd534cc1cc2784b88510ea985893a94860a7a6d83e95b0d614c4993514e504459367783887f1b624c1e467aba27424c6789d454c708b2822842e9251732565acb3961286464b89252c44344acc496b2ba29c9fa6a2755b13226e4d49592f45456ca09350ad2c24ed372e20995a41a8834ad4715325e1f49692531503) (br 123 (k 6 13 0x8c90d21e282158a096b22c5aca08aa3144bc9aa6621a464b88c110f116b48b303e5ac284529195049e8a190d1065049ba7629cbb) (k 8 16 0x13a194ad93707b1254dc5fd3f4ac998c705d08a2c44042789d264539330c754d2f13314e2024cd372b6a38508912d6524958afa6629d3513b2be2645f9350aa28e12c978529655a4594528b15744ca5611629c9aa2a26e4acc49792a608a624b899545525434534b090d2be2a249486a760a52ca60424aba5454146454c3d8b710d1f44c8b98db13650d6b2323124352d0ad11e36c8093d17346496a660fa3142648090329a2eca19364cc57c4889318a24a5749919e39666cc594319e4ed332cc4785d88f2062b49f89b21a53a5e1661f4478598992e223c58a7617126cbe8b888513a284499761425982ed8716e54c9c8b15752b0c530a2b48c8c11421b656cb98598f659c1f88b16e95a6629d2912d24a0352d25cc80a065389f51d0f1572ba4fc598654bb16614c56a6629c524b594327a29c9992d4ec4e49e93b206a383689489d0ca215852822f221e9493d5751912d1b62c492a1a4d4ef))) (br 89 (k 6 13 0x132504929171411152568b93d1de33c5d88195317633c654dc504368a31325fc454a712222a244bb19e8688a8cba6629c628ef2824952909911a0f26d83887b3144d8ad10a478c7) (br 109 (k 8 15 0x1d91925e274248ad2c228640c868630a68b84c9150ba2b4584568891168184488d30650ca38a64cc4344346f11222c3c9468d9291330c612228c4944496f0e65cc35a6e8d91e2324fca192f28e4844d43e92525e24a4e96129c56ca190d18e4f44787345c949360451324e89993d0a55bcb107d2a2274508d88530fa4589e96f1421f4691625d9430bb28621c3187d29c1492325548f2721944e87310a99a2e51cef06f0d62c49796b22e4b4274a492913d5748b8b12d677a1e03f2fe21ea99872864fc318d625218d5b10d2d25049297651d2b) (br 81 (k 6 12 0x12528e24a2ba4948d4342b4650e626e274909192822646d16f28e4f84189b0ca5448b08c93a2c4b08a72de998c710d282214b592506f31c31c8b0c709d1945aca08c711543455242c084e88f2d622c9114a4cd1b) (br 93 (k 8 16 0x1748a86526a1f45042144887d2a61ec4ad5f2364dd2516929c9984e93316929c6d40c304489210c5504a38350d48631369e92925643481a4a2c24a464cd785089d1cc8190f54c1944ea7a998509411821821743d91226c4894e778588a523224449453a524cc5749b89b8fa26d1b0a510626c1f4a08a714226cef21a4ac8091513714e7b85291b2d64cc53a1e398418259de0fa4884891b26c998851948b0c52de404969211ee40c4848196920e33d5d09d0c62444d8731bc5cc4d9371de58c81881a825ac8b04d8ef40c948734949f) (k 8 19 0x242244358b115d1064544888d0d633c8b2862824544198e15a4ac9290712b5fc494778b094e08a2947b2564688b83f15a282b093312c5bc999671de2424947787d0924eaa60c641c1f55d25649449435096504a9a1a26a4545889114a0d43e92522e5051b18e2a61ac8b9072365744c89094e162484c5282132505511174042741a81f1325fcb4a8e11524a8694727c274c726c9b8779930d65fc4845fd15434a996b1150923bc3bcbfaa22a254c8a8d68d93322d03)))))))
(br 96
(k 0 0 0x0)
(br 157
(br 82
(br 78 (br 88 (k 7 12 0x17621c46c4d88745c20c5d93e22e26c4f9b61961a41c85511a27c4f48c9032a22c8ce26646c1dc9b1de22e1f49291b36c8f1030de27c229460cb16417c3385901497d0b26d8cf1de478d20aa4888188b903494478ef2322322c8db1f5851171650de45d4d2322ca9293912b08e26c52c818024e41c8fa19e26ca186d89f08e26c9c8e640c690a311e27c6d8bb1061bc910492350d) (k 8 14 0x6145189589230a26c8903da060940943f19e3492f0a713620c6d8a084a1886d8670f61dc4d8870890d220c1291629e0ee8f8ef1f443457c3e94f2064ac8b0a325e19cdb5044108707e1bca78a70fa08a26c2385514f2421bc3e8a72c2869412240de2159506f0fa29c819332920d88390f06f2660da7a514a08d28089283d9250ca53c44a1a5241954314648853c5d9530db14ec489b40ca082c8154bc2243c88f09240c310311712ec81852c5dae2a0882055524176b8a4a4642243c96d1030921e59524a909220cb1e4a0945404c5)) (k 8 17 0x9f89b1061c43b94f20243c8389f0de40c22c6da1a2024dc9a8a58b143433ca495d21a4050f1211624948c95b2661950309127a1e440c4588f0d69093f21e859662361bc21432a3247cad1192ba2020f4248914cc3e94124a2b23dc8591f2d64644649a9011ee4ac8591f1bc4d4ae8628921447d13d26a5742a87112292a6e29e29292933163026909011b64bc7792313725628a91a321ee5d50f20e398428cf0de29c1443e8490ca2789113613629cb387d03e8671063151f136329370e62ea31455d6304914229c3e83e99e99871cc2a7a29c833bc124929672168191626657c57ca39065bc9790714e21c879b628d1b0710731163a8a29b12924d4a0a0208b504389252724d4b08678710723dc3a83bcaea3648c958a12c2c0aca37a4d49c9250e2284b112429e2c42495d1125648b07529c91434bb))
(br 99 (k 7 19 0x5aca790f22e4a445c9594f454a390313213245ccf05d08a2642195127e22c6552b24a15745ca794311e28c3c95915a504928850612b25144550d264cf2cc44822c929664acb70fa19e3bc8d848c8c8c2544908a353c9784092129e40c9791b50446c8192f08b0fab892149446c2dc2493a43c3988503b8fa2dc428c22fe59ca787d2ae19c8691b22c5194225a30a929211250aa3a892a2a574214565251164189f224bb) (br 81 (k 8 18 0xa795928a1ac568928b72ce53cb328e0c2154a28db13a102194ad101292264b340c6584d50d22a40c2452142c8d88094727e1624e8a79752c25449c9454643291515328a1944e8a4967175454a2976928808372a219c434b34842743b8b30b12a6524b089914526a1665dade81841935135454909034fd0b0db25a21a51d0341c59cb98cb2a64fc319071168d8de13a4b4489151615d41d4588671962cc218b70d642c8b10116e48c8c92d1124c88a8cb28a2ec5c48a93930a5244e4a4b0e574a2a065389fa3687809cbb0f223621d211162b42041d85321e17643c6f2cccf12513a23422ca095a48453c918db2c62168788d2cc8f) (br 93 (br 83 (k 7 13 0x13524242c1cc9aa8a25e4549a85f21e18c458ef46c0aa1dcb192d08b1de58c91ab642c7522a868d197b25248c0ea1dec086324446c94ac250480a1a24a4bc6286322a9088392321a5b81387732c9d07d0ba1de4d4550ea23653cc386f21e318908832ba4d48691627c89) (br 146 (k 7 17 0x43867454b2a0648c488484a4a1a13a19c869570e62cca4a164a46f09085508a61c3885340c40c7716619d6f0910921941025147d5d42146727c55c45845a420ea524b313e2324552333c55c819de2ca46481915242504ad94330e2cd2f10325e3bc90a5a27a434659672062ca1f49496f3bc10c3a97320632c8b28e18d1b) (k 8 18 0x19f20256ca29a72ee584bf8ef1512024342ea4b4a2a1a919190a63bd0f23619e3bc8190706726a4bc81b0e5d4878318ef0ce8d86795b1033bc3bc8d8cf59c65c3b8630fa40cba95125246d0f22d5d1290870a619cb32a60870be4e8409ab13e64c3b949434a9a0619e6543a92110f5846297348c2dcae8329472ba1550d2062060e6339de4bc3bccf0c51222c444886865092338810852429693e3e88a9210ca1f419c508b10fa54c40c4f8a61589081249d40c5998a12154c9789788140c59a9237a9e2ce4acb896d2921de13a1dc4084920658c95a1a5c4a48fa0fa1bc31959112204b895d292328851c124640c8583788914246c7787d484a48b895d292565655d446c4349191b50c809595544648d84e91923654c2b2162563bc2e87791b25e5749588a11618cb88ca214832eaa282749ea4252495890a464bc8391b31541))) (k 7 13 0x21c408630e643c40c8797d252494908921bc3d8b78b6202494819410ef21a1bc9790f1142444186f14f1de458c096f2960dc8112422c9291e14345c4091b0430e61dc4385f102459962162868d8b994327e20c9190b14346d0d08f3bccf2c4214a49412e210c5c44094922c5bca890128210e43c8d8ef16c1b840c7786b2048b29c6795a11e1bc4ac85a1e3bcb7)))))
(k 8 17 0x85202574ba8a690b4d4a488c9410e22828092508b2c247c2c95d124124a887a18a464911944647794120242c614a48ef2e2229351cc50c2893d10e1b64dc8195f23e458cf0710ca266238a88e629c9e91924a1744d49597124a17439a8277a362c646c1c8a70515e4458929632365885514f24a0b49143448c418ba93523e4f8a707d13e8688c8452821c44292f2cc33ca187314e27c8592e264999ee23c5c46d99329247c9a91b0b30fe818bb07727a27c928990bb27e40c9a91f236b88e25045249121a0aa46c3787311e1664d4712c48094624a4e41066786b09f06a1c88a23c5c48698116424a4fc7793333c690f71b640c53c3b8db07e494bb1670024e4348492c44948d9392062364fc6d9032c499ae2a095113d14e5049990b10b47d011031621945f91b1031b629a194929762c50d2164889e8278bb2446791b10d202859615249d))))))
def rootC4 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 107), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 104))
set_option maxHeartbeats 0 in
private theorem closedC4_1 : ClosedState 238 (Nat.lor rootC4.1 (Nat.shiftLeft 1 108), rootC4.2) :=
(br 100
(br 134 (k 6 16 0x4eca39812164bc969394cca795d22e29c6294d10b26628c8989696327e22c938898ca916c0a6a2261c4352721561b45783d24e2aa5d43f2ee2a8a71b12f24fcba8712723292217e2dc459810c24e4ae91714e5348d) (br 99 (k 6 11 0x55c1bca3a8249c4fca39612825d5170ad4245d49a8a30b326a49d1330c4dc8486193b2ba42497a3e26a9392d42ca6903) (br 85 (k 8 16 0x23c4cc9c95e4fc8b06925c1bc4988b06b26a22ca893918a4b94a1160a64246188b5445b48b8712e61053908b912104a1a82256aa92227e0e24b95a30a5844fc939572a24e4c8aca5544fc849910e63590a14a3224284288b1cc0b41984112210a5293525c25c368730a25787988993f2946287322e28245c779092bc6b4f442496895a7e29c2144d497151322858a54cc8b8b6909286938a08a512b1262451721257a5e15a1e630c9692e438458af13f24e448ad22e42cbf0670e214c47c488ad24e848c30850e60e61c43a8854ccc88c32123b80f9630be4ac478bf15e13c9f9160a530c3a8ad13f0ce4dc9593325a459e627ca3) (k 8 19 0x4f4aa95a2bc4b88d15717e43c5989b10a234518468bf49c8b93360426c978851663e89e8b725e28c594ad5b428c778892440f347c5293525a45d3f0a53025849694d0a51ceb2a6642c878a79172668189985314e42473913216938818e72161467994d25a1de44d2f27a27a2344f9031662444d8a314f212aa92d6142b4598910910fa42aca14e1ad2b43688d0bf2262352760429c914d42fc578a310a27c53909314732761464f44e4e293d2944284896d2562fa9c854487ade4e53d6144f49c8a789993f2c23cd410a314a10438a722725aca0a7a9589f9390f242d27594504a791f27e27e29d2725e9a8ca9b85f92f15e24e5d4978628a50f25d497aa25bc22ec295333a2a6c8a7225e15e2dd331869a95544c2b45b8af14a4ec244579130911744284588531444c798732764e53745c244449394b49a8a09090f697a7a24e4bc4589b3bc8f))))
(br 98
(br 82 (br 152 (k 7 13 0x4dc478bb1412568992f0fe18e4dc45953186504b08c22a619422c9b0ee4ac990630fe2ec23c3f88b40c125390870e71de25c9f95634c40cc717154c4ad6118458c6395301b20653c184315e4b885d2653d13b06916c4390b0cb0d239c8595627c2de8990321643cc70f310b2ac6386958575) (br 156 (k 8 16 0x5048932221c3b8a08af2be21cc8b1623c2c84c88f0fe21c4591f12f2be5651729e43c8198e28e4bcad9412ae53c2544f842146188af98530e2be4ad171e621ca78b29b88b99126e10e624559a91176c44c9590825c40c420899545850d30d6564c4b4a0c62ac0c49921e132d298938a704c88c495f0521a5592a22488f91714722ee89592a66242d4f4564174d09813825648b0fe22625cb19594cc5184493d15643d2b11349c5b4c49a133a0fa065c11172b223c63b520a32260c48b12e27a638b221c2d12b24e56ca88e4b3a5b44cc3cd2728cd48876d565) (k 8 16 0x14e39c578671465cc1dcb986f1029995718e0ce8788989b0c32c644cb891f2f23f93313328c610c327e4cc4bc8f8959134fca79de39c8792e1de43c58d6122625e47c8988984596e28d332ac639762ca56cb785196f17625d3325658c63a061765e4b09912b245c4389994f0ef25e28ca991331e42d2b5d422c8989713355d3d2da14644c44c958b0b2ab18a98832761645195e1372568990b5952750447c8788f10231c9789788726e59431c8f8a7186764591335e4b092e23e44c4392f08b1332865848114e5588998e5d8519132f223ca98c740d51))) (br 76 (br 91 (k 6 14 0xf324e5347310e26e2e62123bd373524c486a560c22263295626ca30ab26245cca90913713711e89a6611f2663084f27e27e58c98893052429464584dc398898bf21a51a5622c7f21e17e4bd0b) (k 8 21 0x21a31c4b84587b20627c5b4c30e63bc799464ec408ab84b88b47c4fd2726645c4fcba8939752fa5b4bc931504594b691f22e4c53911f544650b2a4e266cb9513521e645ca99654e4aa9122aa5b4b89532ca2ca604b6aa2655850890ea24c7786b0e227e13c7787e0952b14326e4acaa8939631a6b686392b1de39c8f90b24e988848c710a105511532669ca5e5345942893725e184408198612da63cbc93926e1ac4acd4b5a47c979311953d0632620b42788f91611625e29807943224958ea0c74bc8f8279164284f418a5e49c9889389726e12e0f83111627d2b16f2ea1c44ad130ea18e27c9ca5e699de07524e3b81483104a0b48b13e7994625e44c12450424a4e2041e8e62fa47c2f88f13d32a4253f22c10a9890929a5192a0c64243284f18e06e4591721639cbf2ac4bc8494127a25e4f57914f4c41fc8f09725e49c204248e52124fc3092a5584d9031461ec5598e434a7)) (br 68 (k 8 15 0x778a31964cc7985190b2fc9f10e2ec4081442794d23c7989b2162fc4bc5f93e21c49c7988729a5e49791f05a4cc47c1082d0f305a42443a263bd3721a5196e11315e9790b24e0862da4acd32ea4fc6113d2824ac7394d2163cc4ac8594d27a47c1acf31bc4f49c8c29989e93f28222655c4f95f27e50c518b597e958a18959571d49f88113b17d0e21d4954cc51a3e4589b93f24e634b292b2ea15eb685d88b10a59c4088717ea684589ba265d49f93b2da9e83696510a194578899a62da47c3093d09417eb296727aa1a728b85f8be9532ea6449b9552668989988531e56cb79270b621c5b53745c4fc16d272b24dc4a88725e778368650b7961256695335949ba7a2a64fcb78af17625e638d593f2f24cca18ea07a1cc5d4753bd51424ab) (br 74 (k 8 15 0x8711e434458bb17e21a20cbe9131090a7212998e61861de1cc7394e316849762fa4249c81dc95a3e23d330bea7223d3f22c4249993f24e08458d4d2823a95611e45c458558551062ec3a8798ba23c932bc13c9387310a4f84793721a1d42fc8693e39c4dc8995e21c1bc1493f15e2ae64c8688522c1ce9993f1861bd310bb15e215392122c630c9f9090e412e4584f2de49c8b83d0de3a956388869630b61141cca313621c3a8b788f1960e6614392da5a48688b91327e49c1dc8f1962144fc519832262fc7287226d7d14309639c998799131460ac1a8cb17b196a1a823a9563081463cc9f10e0bf27c438ae9b89990b0c317e3bc898414e4a8a1a2c889833a4e4fc3089722e2f61cc3089b08a5d83796126e2c25049b94d60401a5593712449ca08558675843cc591763494e1f481) (k 8 16 0x478c72562ec6189b0c72ac1042c93111e25c390150c25048b899ab2408738ef1e613e4f4b395b2762dd1709713e2ac3b8f327a8f90e18e27c58d3d072a1629c45c7789f13669afa1d52f0411864e48f9a92564249887990e4bc5d8ba12e12cca8752ca0c21d4348811ac3988311e2b222e6c430a72504a8881139594425851940120955521a4c43aa5606b21223c30881594988834f45943988112620c3588f2dc2ea262265943a9330630ee8488b0bea2649c459860a222cb72061860ca5e484a6e4349e8c71644241289313e4e4ca96529a1f42ca3cc3b90324e104ca9864ac2a8298771864dc4fa121f4510771764ac751c4a3)))))
(br 86
(br 99 (k 8 15 0x42c819131962cca783f87b27a0af11a9b90332c4785787f2cc96a2e0af44c5190b10b1464484392d29e45c7922c40ca708912d26239477a121444d49892d14617e5f49e8a325a449160a55b44dc9fa7a27aa084f5134ec598cb45c539560528f22ac4da5e49c2ca4b88b2de2ac9397e2ba55c9393b22e212234728650da4fc4b8672ac4245593514a2169891728e4587f44c4d4a38bf24e44c8ba064c89892d25e2644c49696725e264870d62fc8b93d20628c9f) (br 71 (k 7 16 0x9f87f15e9e91325e10a2264587f21e858ab10e2ae1fc9f99e28c489030a311621c24c51a0624e858af2fc9d89988b09528622d0b13d25a8b8bc9de0570da4cc6f1332f68489ea2e1467789533c21e3bc85a6a21c728852dcbb) (br 85 (k 8 19 0x2998327663ca984a83911a1d4aaa122562ae4c4d398f27261c9993b47c8b1432be54c958ae96d2ca22c4bd2b1caa092d09695310e44c2889625e18a7a8b84bc5b116244388388934ec4bcab97913c24e8486d1168989793d226519de25e2944e48489514e22d1f24e4c44bc4989111613c0c86b0e2959ce21218c4a821c9a89547c8b42c45c8f9352160944a8898570f645c848950e2215270ea5993f13f1264bc3588d14a21c368278331121bc538630da1ec4988707289e21c8527e348529325b85052727e28c4589393224e2823788b13239c8f89b94321247c9e88b45d2b12713222d0b2fc4d49e8950a523e2be4cc79a7e4b88485128ccb) (k 8 18 0x164428f312642c438459572e68984489326a26cbb13313624ccb12e2fc53ca09331de45c5191315e24c7989e96524e44c469550871364bc550af4d44ace52dc818278b32c64f47984b89144c28c998b30f21fc4d8971d45549a8a324c468899332dc4390332c45c5b91319e5f8c987f22e1bc2443f86f49c42828c5e4468a312e0de439221a44f44391725a3c94a12e08a9693513d26a8f91733ccb0e511f27a5643c84f22c3949aa7e2b242c43a1e49c9796e1ce44c57c4ac9a9328183789321222d0b1465f8ca0a650c798a32664ec4ccaf10a5bc9f90f059a7a1661cc8592715e8992f2dc1644f8792de28c22c4687908b11a9593b0752a2504519091162351316e5787f21614a4ac9d90b11a24c5ba1e658578a316642cbf15d37))))
(br 82
(br 99 (k 8 19 0x15318618653d1f13234c19c6593125a54c6b11f326574988970930aea188f83d09e25c9694f32c50caf9a61362cca18618b347ca992d26eac8f21a6439270a71765ac9ba5e14e2cc5d93915310e16ca79392d62cc5da5a1661fc4388b27650c4eca19969b89e97525e8fa2e21e174968a193123e53c4da5e14e69c9893712d43cd324e7787705989b4ecb58cb2e654cab94706f1664386b1464dc4ecb1a2e49ca8a062be4dc4383089921e5743c8c359c938559512ba224a0a5e23d0b13526242c9d8cb1750c25444c95d26254c8ba7a11e2bc6593f28e286939175844fc2e855d6b17650539135282b283b86b23e28249c2d94622c22cbb2246589391eb98658b30ee1275cd410995445949ab520ee0c5911175856908510e1bc1bc8b0932bc45c234af1166585e4818594f457857ac25988f4dd13) (br 155 (k 8 20 0x28c584a08411564c485022c43841764d4a2e4c444cab13e9c84ed1740c43c2b93b0b22046988789f126488988f228c0de2049723e28214c8f94645cab08981893d11e244208ab4e4c0a2e43caf32c938878879171fc4d8ab25e2bc3bca31612ce2b659c858fe4cc978968d3256504a31844ccb286115e17cd89512c61fcb689991f2da2564f4af0fe898a788923e43c8725e2b21f4a09462da98a7223e53cb190f1a62b29c96f25622e54c2655716143c9cb4a22e136b7885a825449caca4c48510f1464ac99b0214656c5592b2162164d4ac9312723cd1349cb7) (br 71 (k 6 14 0x3cc8b88987b1560ba57489a2e5790f20642c45c9692712722e24e5a48b8564b445d9712632ec785e2625a4a790f24e4b4c5a166192f0d32de1fc578e721e4bc858ae8850fe0bc4583f92742d1310e5b8ef) (br 64 (k 8 15 0xc31964cc9792b2ca29e61c6196f0fac48b296d2bac08a195d1caa08d191f2d632c8b94113d2d632c8b941165c11732ae2868793f05d8971461e9654cc5acb69172665d52b15f0622eca7a5e25639493a82c884d88990b1e63f88b91625653c9987514f282ac845a862c65646587b1168b9764484ad7b23e1ce6144711723e658659651324d5a91431362ea54d2b1430cb1669589b0442ec998b791319634c95877976b184b8be4bc0625d8d309e22c4b8b30453d64454c0be4589557c4182994614644cac88b2dc65912558614dd93b28eaf8b727e2de25c30c9510a39a25c7908a58c2ec3393319628c57c77a269a89f8b721e1e6998c19331e64fcb59871ce44cc34f42ec858ef5052b08b03587a6643b90a21e5d46997605f2de27d3d2862554104f9132de99889a8295a2e12a4fcb195d1ca17628230d1329e9a87949d61) (k 8 17 0x23e62c8b0d621c3184b88b1172a6298631dc4183bc8b25422c4e4690d621c4194e077106358a70a721c850a70de14e13c37ac20ee29c1dc37ac2308ce2264ec73857c95a26999460958d32244684489e20c21433a265d816c4f0c6578ad91f0ee4ccd890b22c0ca4c8e71e60f61944588991f1161791220ca311717642c4d8a70ef224872dc58c29c4d90a2442548b1061bc3525a4b79314e4a999147cc30531122bcc596f2a630c8f8999310ee4ac898d315e7988991f25634c4386145c8599616e10a42c488991173bc979a649cb3)))))
(br 95 (k 8 16 0x1664c4478488868c22829395622c49c2cc579ce45d2b21e1165b4a694128e27c968a08aeaf615631d3549ca88a992725e4dd0f42c43cc091722625e959a618e49c47a060f61a49b87d09243415c12869302b283388b07a0c41ec2d0a32342e86910b27a47c89857a6e2b90d4d45b88a16e53c28cab21a2a651c358d4a7a5049f8ab16b21a24455a561e51713727e27e9c87949c504a190f146256739174b428c6990311e27e5bcab0d31461164fc96a82574a8aca3a8b492d2ae40c989271273524bc4998e2628686392723e4bc3d8c328c5b86901b9165449390b2ad35194434619270f656c4788482795e5589896d302458578a339c4fd1721e0fe43d0b13e1164ac8589f0fa45c3488f40c95) (br 91 (k 8 18 0xef104bc93111327a05c7788b0278a32244d92f2624f4598a210e28c3c93117d17d2726d5650d35549892f105531cc5f4aa8d30aa8d30ce2086b0c2848419412f23493113f1a64c435a7a1129788493d1065e4988da8412f24c4510520f4a32ac504d4899887352535812041e4459512628685194726e22e6a53924e27221ca8b0213f24e1de9694621c368fa1392824b4a995d30221c8b07a348b78f20fa104518872fa2fa6449e88121a1f5a911a429311944c44493d13d2629b89b91a20486841113093b5222d3125e0b422c1e93d25e348ca6553516724e54c5ecd49912729593323e28ce5) (br 87 (k 6 16 0x1d49a89522e559410f627e5044a9a9266082c28b31dc2ac3b87b4f5131ce43c7988b91334c478778458a992f1163b93d44cc7) (br 99 (k 8 18 0x16721644c4bca093925a729310372762268192712e22c44c45927605351431a654c9d89b29e44c751672624f485167173276b694f1164f45d0c327e4bc7790328c4f88f90d26e10a5544d9662e60ad432a21de2cc4d9a61a65449f86921a224459392ca6a48489a89a92f1264496510645c5bc8b96526acb89ab523a8d497d05a104b28c0a6a544e506522e1bc9392f13d4c43948b9272a247c4f215130498ea23e4688516512727e54c498571d44c4851dc4188f95526a22c1e96f10a25e6988d106779465589e96711726e43c9896b136a182e93530c5188b8a340ca7) (k 8 16 0x9b2ae5cca785325e4f45cc9e89b266518848873064cc9ea1e21e4589997514644d0d10925e4c41d44d92222c42c4a93b2269395640c26a554b990f10e6150b0ef2064f91715712e26e4b50f2664ac5b4438850ea4bd17216a988b89787744c3bc9a93113125e42a7a27cab34c49c4ec3384726a254a314e24e7388990327e0fc5cc398951330fa50ce747c49c49d4f09724e1cc9593309e87966a984a90d1ca478698810cf11e47c5984d25c4fc9a91f22c394cb86b1b42128f90a4ac4d45991f2c626625c1596321436a7a24e20433c4783b92b4fc8b2544c48f8b290a27c7281793124e424a692a519566188d)))))))))
set_option maxHeartbeats 0 in
private theorem closedC4_2 : ClosedState 238 (Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 108)).1 (Nat.shiftLeft 1 93), (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 108)).2) :=
(br 92
(br 82
(br 66 (k 8 17 0x124a89560fc4bc8c84945c2047783f29e4ec8b81dcab07e2763bd4f5cc96a420a61ec3b92108d05f31c691210b22481f9572c61249088230e60c9595714e154698492c6108a117434c2e9650d3117174b287e544558631023584592b1a60ba1644594e0ee4b42ca2e08e34cb782394f0ba1643391f4849684214e5948121c4b4879510ab0469994608e0d21759915606411ca791f1991aab181894f10e1052d4840d253c188592261ac31916082724d3124664a1051b62064438c1b02b284a2a253cb189daba6941569eae64b422c8c84507e45c248c744c4cc458d6082124318ba28c89) (k 8 16 0x979171a622c4ec8597911618c8ba66106164408891462fc93a920774cca988b0813153107b1162245190d2629688b8379172346184114622c44c5190217c2842288106422c518193159908b1861644cc379192864d49593b07e89835a5e21e23e43c49986518bf5444ec5588b18645c62b022ca1fc3787707e07e2b4459172aea785590f0de188a30a112f2aea784186f0c4518518970b253d510443584ec4588719c228a318111610219c1faa22a829845146044208ba4484488b13315618c45b326041bc8b89d9160fe13c2d8451162ac89484690f442c8995115f22e1fcef26608a17e1bc438b18871fcb985b6346306722e1bc2283391744c8783d91308c3591639c26621c5d0aa1a643cb1a2e22c1ec9794f17e18c439811648d04191a45c57c8986b22c628d211245c5f88708d17e21c591c449))
(br 98 (k 8 13 0x4b8338da3bc6388b06212618c8b8979210827386b2bc0c445c4b8e710e3b8438d522c3195614e44c17487933226849032a251845c6b1162560da8b9092a2899210690a224caf10e1aa4cc8190f10e5194f22425c3b8870d62766b4be9652b2524544c09652ae18c4baaa3683388f0de13c8b89593109ed888ba5e2a96b04395625c34c5d20627a464438d521e524818e71810d522e20c55a42aa8da5390209328c538e71712c253445ca6aaa0da0ce34c392ac498af4841dc288ab424a1) (br 106 (k 8 16 0x908b197b0ee4c52f24e21a4849590924e22d3305524e6189985f86d122214469164251312d2aa5745f91324224236e8984b2da9ea2e26653c8790306f22645c4582d91710a0a61ec8b86317491087af224c0c86f2c616c8d4f424c3186d08b88b4f438839215650bf07b11a81aa257881042a5a2428488b12d14331e21d3d11f29e4ed2145c4bc4b4ac92f21220c4590e25a30d1743ca713b0c62ae43c8711610921c9722e22e4ec3d83125e538879030d6174899171164084382e92e24c1ec4383185d25c49226469662e221c4292d0c325e5390926608130c42842921425131270634cc5f95f40ca3) (br 154 (k 7 15 0x12f21617c139571ce4ec204cf0811420cc4985d0d653c468de24e57c5f96b21633c8b0810e22843488993d2b42841c8cf0522e9862a221cb28ad0c639c458af2be266204478c311667822c890e7204550cf1246649798109e1ac438bf2344513b21622c559130ad4cc538958a10722445faca09435) (br 42 (k 7 13 0x10325616c228e709130ca68738af19e2e8458cf0964ec3f88ba5619e51caba628989592d11a2bc42c968e722e5597e10f2ea58d2b25a1ce08a1c4ad424a31631ce53c679514bc2ac6348127a30630c458891141dc8d089986234524a893d226558d628424457893072224898ba2660e4938e711222625e409565188b8890922442e86910219e30c5453b15722e958aea628987394f19e5452f13b28e43c9686194721e4c47392d424a355485) (br 178 (k 7 17 0xc658c84860c48942618818c3216424cf0ab19e40c6b12b1ce5748c90322e2129686921c2ac7390319e06f2446998321623c4b8a71862e8873025455924e1561832aca890b28e174104c199e9992b24e8988989715125a24c4390339c3bc479132aca3) (br 170 (k 7 17 0x899490494bc908206a7ac617444c5592b2bc9688f90b1a64ac4685d3124b42345594231240a120620621a43595611449131312212468490ba48a7a21e57422869286156124488a148444c90a5e0d23bcca90d29a96af225627a44c6796b50c9d92f11f0d64bc9094f08a12428c358720a88494f226be8ab8a70d64bc40ce72355109315a39c538a310914e0d6348a32ac89) (k 8 19 0x10923230c878e70e72be2e94f2ae42c1a445cc308a17467a2628c3bc2acaf0810ba39c55a1234d2f1572c6212558b89ce9588185699e2ac5c4459092be4ec55ae6908439170cf5c4ca8414b4234bd881ac625644c2088721ea685586990eae9591331261ac4395f2325648992f11a25e4ccab25aa98538e727633c5bc9684721ca79192b249c5c49585d23289b0e09109208455ccc8ba9e895a42d089a29256428c908ad29e21c979495e49687218616430c0c6998e611c8694f5f442c898cf212a68a792110f25e4cce706f1262cc4bc870d622c4799e2288982aca308a1bc358621564cc5189e95954c908e62568694f20429c3788729e22c8d54422c4986314614618c3495631c89))))))))
(br 80
(br 99 (k 8 16 0x22e4e42768b95728658c458a387f42c12c4995747d211de4c426c3790f1de42d2f13b1de51c4597108b12661d1744c234389171123bc13c449171de09e1c4611ca215210850a08ce28228297a12cd88b8c51161bc7788553442c979ca898c3927282594b793b28cab04b216424c193b26a07129a45867212898a084b8c24b4294a094f2f29a95510a4252108525a094ba9350725b49896528cc313b21e424978849210ea4d51310a1093143083aa6a39442a160fe5049690f594db) (br 85 (br 109 (k 7 14 0x5849c953076594b79430a088b23c57aae24e5bc0a9391ca139212bea66978579972ca56ca192f39c968a707126228c4792125a57c4e52f25621258c8995712d4bd410710ee57c479160c6538ab88b2aa44ca09392be10a62935594ef) (br 81 (k 6 12 0x23cad899a5e4eca991f1412724f49992b09e26697a122667289d98625a44c56c939cf12744d09113072204c33bc14ca993107249ca08911863bce7) (br 74 (k 7 15 0x8b88984347cb08af11a084408b085f1d429c3488d1021b47b0611094ac71039242244850912121865551727648445cc39332ae9e91305516e39c42c89a3e2161541f8b71ce058be1164ec1b95e18a45ca69211d344ca189087528644d1f2f27788e0af16e212978a495727650da14ac4bc998e70731224acb693b45c61a7abd847d1330a2345295b3063bc1dcc51994f539) (k 8 16 0x2924e52b25a25a54caaa7a2ae29c698e525a1124b49e97b2ba8493342c5f49593139c62ca985390947cef0be9094bcab84ed6947c9e8ae8c30da214489091b518a50497a4e2bce713b13323e57c57a7a8b89c8b70629914ed1f3bc1840f4308d22ba2bc910339161d41d45786915a1c4969220a61d49e87a5281e86991f15e22c2241e94ab698a1ce45c998ad42455ce513d2105f1572662451f14323e2b4ef15e33a5fcab92f126224398b70aa2722142883927a1543a8ce3b8b192f24e4c45d4c59612ba5f49c9654cc4c4e51b40ce0ce155b51d49e8c511f14a0ce1e86d594154892044e4998ef0d330c5a416c2f9121543984788d15a848c320447c578ef0af0ad23d1712655c8b0cc2665794314315e5bc8f1312ca4acef1692761846186f26a2d24d48bac64cd1f0a1a1226a314c5a822fa4d4ae96f2e64e5334bc5bc7293325e5055713d13)))) (br 71 (k 8 16 0x12255c4b50b26a43c978a985b20653c9d98f29a48457ade5844cc53cc793b55c8592f0610de4ec4892d2122ba55cb793b126b092f43d3106f2c2504458af10926254cb49552e24e4ab93b28297a2625e43cb29de2422549c8191221224285510f2de9684a8850aa134214289213154d10f18d27a968d315712e34c9390f2263bd5301912114636cc512a2142a9275853b12d24e4cc60c968ef43d1730c36cb795724e4bc5345549a8c325a2542be53485a9eb092725e98a1e2ae58469a2625e778a99412be09e8994f45cb7) (br 64 (k 8 14 0x9e42cab8cb15f0725b89318628c628db0a52862b44595529e3bc3689e90a9085ec5bd6511a1490f4b18a218943c5d214254618e71544c41b82e8730e52aa53ca492b214db1d4154468b72250911314a6d4629355a43941e8950ea0ea45cae99925e2249e8aa25e26a4bd690890ee1d44f48518a9089529439469a621b61fc398cb0cb2545b8e513123e614c485b8c32164a88f91239436c7289a29a256aa86f1ca3a8aa29a66430c938db0db14644d2b594739410ea34c8542553) (k 8 15 0x12b11a4249894f1065cc53c4cc84a5622d0f19b2ae5bc97a261464ac9786f12b50424c95aca7785192f0e54248b95708b2444acc195729a26655c7128624245ccb03728c9339c4247791328229253ca09332624d579242146266146cd9855e4184031354843f1332ea575710850ee1643482d1ca2f21dc9a8c510a9896d5344ac2786f29a484631211ca5943956d45cb7133106214938912e222cc189593325a122518849b605718c9a92a8788f9de2864843b8b745cc3)))))
(br 72
(br 86 (k 8 15 0xc4579b630c3bc378c193b21612b23eb2862a88b2a5a27a0f440a12558408730a2224ac88485711e2055515e1ce2ac6c55122e4b457acaa98a8853b0a36c5791a2925f41c9653522ac54c558cb32a554c4a629a83888f25a29c848778be8a72ac65af201b08e558aa9794d53d0732249518321621c5f8db25e0de4240489c8a24c4168695f413c4388b2342663792d08d22c4e4c34d436c3790a27a45c8488b2540c45593911222c5bc9a92d26254cbe83955460c6d95502a54c5590a27a22c9523c5513322e29c968951161161bc4286b03536a34a7a1160c422c34b62504234ab204a5) (br 82 (br 134 (k 6 13 0xad94f25647c4c4d28d526a4b4a4a1623e51cef0850ba1d4a8965564518e714f3062ac7392722e5f8458af2ca4d460ca893b0d54cc458c35cd13) (br 106 (k 8 18 0xb19212a250c9989514e10e4ac8b0a395f25e9d8ab2aeb992d0632561065e4a49164cc4ecc340c2be4bcab8af2662ac6f0ab0de28e579330fe458c344c40cc993913331ed892f0aa21c459490552ba63c439031164ac90a820325acd899725e96a2e1864cca790b18356453c85975183625952ba0d630c248a79891862a8812a25744112d31e5bcdd89690e98a1e2be06616d0312f12660d1314e45c45c879412620542f97b1961ac4c4358bf282208a793321e32c7111319645c53c9a9410f446833156b18aa13327654d1725e0b28790b10b2424f52b1a121654d314b4484978951850aa054af93347c40d795440d621c7714e10b4c43505d0ae1a4318ab2548b18420649d4122e29c1648b8611332160cc498872e62ac30ac62a8859030850625047712aa88879331564bc858a722e14e1bc5f90322e95a5a0d644c5589522c89) (k 7 14 0xde20c518c302d0d62141bc778be11230c83146318bf04911f30ccc917254538578750d2154c589510e4589091719621c5189993b18645ca88ee22c45c459662de3585985990a28c750a30a32f61ad3d2421660cc3586a308308cb22e1d495165146254b782f0d61d4538612ac81))) (k 7 16 0x9894924e2124c53327a30c458bc8751124e4aa88b1864f49aa2645c1515b4aa92d4244582b8c32f24bcc7887116878a188b2c62ad1729c184558c30ea4d421216cc30ea878a728c8183f8431124f4678c31160ea2fd170bf40c9b0db19e22e43c8b1172c65389e9172acaf)))
(br 68
(br 86
(br 99 (k 6 11 0x15108fa2e9088b90f0d6978bf14117e858a322625a4e4a89410aa43842453a3e4d49692711f11642c358538869d8a305f07e21c425a111728655c2b26a1b437a265588990f23249cdb) (k 8 15 0x169812c24e42162a86d5441ac369ca4b45046f0850e20f41c447c5f90b5f45505a06221613c5524247c168ea2948b08b1ca4b4394999532de1b44281686b6c4311332824b52145c1a4218e514a1164294e316524968951164cc084348952141e8428210bf234a49ca848218a725a1341e8552121ca4d436c551441a49688508b15475075082564848692ca168979851ca3bc9a91a1161bc3689592d2c639499a2e2b242450caba3e8588492b3bc4e4c083590a4d4b71332561bc4390b15644c779b6a98e60ea0da2ac468750c49685110a0f419c5792d1ca2143a86a5392f221d17075156458aa11649c349a92aa4e4b69592425942d1852aa4f41681121e3bd0923c54c2c89a88a5547289514f22e5041a5352aa22e728954840b50908b85b08a1a4a52aa4241a49091709a15653909394310ea0de19c4848f9ca14e19c691b481))
(br 98
(br 132 (k 7 21 0x2ea4f495a825aca99552a24bc4b9a92720f623d7d113282544d51511de0aa4cc95a824bc36c8b9aa1ec49c4b91e3a8458631133066d90a0721a4428752543942588512a57c57cd50fe51c25c184428952be8983087311e6d9de043a7247cd543ca308b0db1aa1dc1c8510c61ac8508b25443c6d9330c610e398ef11312a559465b88b8ef2561161a42890a25422624c4512a5b95e0e621c8793d11e31c9b) (br 81 (k 5 10 0x8a58c4790d0e6184558af87312a31c559330730ce584bb91328e21a979273bd41) (br 87 (k 6 12 0x5121e478952dc12a2dc3685b0f61a46ac4996b04a29a2e0a61b439c779171a48b0de558299130de2424588c849434a5) (br 75 (k 5 8 0x6996b0931544a80f84f11e09223c428de3a87287235439c9b) (br 77 (k 6 10 0x1752420de24c5b1ca34c4bc1cc6388f25e908958bf49d0b06f22e2161d49d89318e52a0610e4bc4588f0e618e528d343c2dc3990d19640ce7) (k 8 19 0x18445c858314f4ac82f87f13308a50c610e75cd2103f2a24ec438d306607e248a88d327621c458330d310e2c87f0b44a81d0ea15441aa60ce40c4f487a2e36a1fc498b0939155330433024e44bc3f93b30e2722aa26a0845c6b12a44c8b12f10ea89aa21e0f618c8c9271de21644c6f5043f88792730e4e447cafac68b845c6590b4848786b1192e689916638b28ef2a244c9c8978a787f11661c5f9512162a8ef50473897a32868378868d32fa5d49ea5e22c9388c92b13d31e56c9ca5e61c93a2603f102909b1302256584a4a4e858939ce1b639c3785d52f11649d411ca34d6b08f0a613c37897a1a48456c9d98b21a4848b25625625422c4789549c97a1625e24e5651f39d331132864f4b595f2a6594d593b13b2569388f93b27a908279632be50cc391f2562562548b4cc1ec959193944849986b0ee21cd345cab))))))
(br 71 (k 0 0 0x0) (br 82 (br 134 (k 6 17 0x14915d26aa092d2b225a4bcae9272fc5e49d96d25a54c9c91f1a6524ac92b17e8b8ac9de28c5b4ac9792ca55cb092b2725449a842c8b0ef25e5053b06f1163aae6898e7) (br 99 (k 7 13 0x2143387b12d12f62ca495f50c4bc9311f45c4b4a889310e878a310f146484cb13b14757c5391730e5cc879390850aa29d2d2328185f8bd8932be1bcaba5e43c1546a8a74b4484978bf10e8fa1624254c939471162328b89d90b10e2fc8b8e51161fd8b12f2326a4b083f8de22c66c558bf30e47d1710513) (br 106 (k 7 15 0x4ec3113310a9685518f22c20c4ed332861794cc189532c64ac9c92d4bc16c8787f1161164b4218c24a8a197e8b89d90f17e51caf88b0de17e17e1246f2ba4389c83127653c9985fa328ba060924f497885062256998979511560ce4a88729c2544186f1565648b42c57493861d3d45c40c518931569984cce48ce1544908b845c55859214b6975276a08c2188b1a7222d13) (k 8 19 0x6722e22e4388792a4649388588744c518b789526650c5191915d44d510a3232c095915928639ca78ef14729e50c22a2e276564a195d1ce3bd73484504078cb0a650c1962dc6b2863788d06622e50d490cb0ee9984846993d45c438fe2b20cc32c6b07527620d1322c1844394328d5310b10e2fc2fd1324e39c1dc5bc898b6378af1532564bcad96517e57c9684082e2724b469b3a39d1712b23e45c7384f15e23e58c9393926a584a19190af24ea08699b745d1312a458a08750631161a49510e20ca71792161de42d4113323e4e49e98745c2188591334ca883ba5a11347c2a8e709e2424d493933584c590b22c22c3481dc2f154af2dc25e8990b1ce49c5051712d1a60cc2786b4cc0b613c979592424b4770c62042487795e1ac5309682d184578de388b08ef15e0a60de30a422a2484485b51dc1a6319831ac8514312644c938a09133064ad3328cab)))) (k 7 15 0x1632ea554a892d0631b6ac88b90323e13b2da58d3d584c089693b1b64bc9386d26619c8f9632069c9131a456c999752c245ca08ab21625e5245f9a132245c9c90f1249688591729e4b48515522e4e48786110a8f88f9752de42ca393344d09)))))
(br 86 (br 54 (k 6 11 0x5a4a89551ca4844ec998be9652264cd61242c082ac752a2554728a49512aa3944cce08e5242c08820c9351351352425553d1a455531) (k 8 18 0xc455921131134564390ea14a064d894f2425543a97d0722264f4be8c759411e15ca490e2563bc3a84124e6d89561c6713d0be43c4ac8793b2ca49c9991f2c2615810ab0d6528aaa62458aa94f2ba5049d91f1331340c49d83929e064114ca83129e0653d2424655912123216c2c83129221e0c44854f4f4a55441c4a789ea4247c989491612a62ac188731534f58503529e0e4954241149a8338630ee5281dca56c40a4d881888645c193923324ccc29b129e4d4584d29992dab99412aa908c28ab08a21c3b8590310c61ccb090a53c9a95554436c3392a0e65544785918e2e665463955714678228591160a82d4241ccaf8151564846148986b1566542c8952949a8228a511628c4988f26aa88222aa4d421c5195126ab28720e224c9e83502a23c349091343d13b15660c97897a3e564424558c344c738998db40c256b08352322144c48488f2be47c3f845242262654851358d1590692b24d44d594e5)) (br 98 (k 8 14 0x22630c9393322e2161dc8b90e1de6d89591323e14c4791610e4989788591721c6d843c728d321a439210e63794e10e1546d9950ee23c40c6d88f9213022ac412625392e25e3542d86911721c358aca424d88790310f30c218d50830b610c7296e19c1dc8695127a1ca15495a660e610c729862561a49e841242395172ac3949890d0611ce434ab29c950770871ac4344d86b1a69788b97b0590ee4386b484485130ab0b75443a97506a10e5d4868ab0b23392a1861ec8b88313622c44c7391721e6583a92f0b231c16c4849e88221822916a78778e722e4650d1244c4a091711706153c6586591729e1253d254868a990d19646513117316544638b493129286a5e2a8b49510be20c3886128244c2a92f0c4a5) (br 54 (k 0 0 0x0) (br 74 (k 7 17 0x5f10f18639c77861a26a89170ef1969e830c21931282624b0943242664249174f4a8aa60c216cab1490aa1249796d34a8686188309224247c398490c2555510ea29c8b84bcaa96d206a082cc318c2214a722e312644208492c650453a42664104538ea5446711721e1dc5b4aa8730b632c3b8922be5b4b985b15f47c50caa92f43d51424d5) (br 48 (k 6 11 0x5f0b72ca32c7713616e18c1488f90e2346b0772a64344d97b0c72a6434870d69784649792b11945c9996614c5d4358871dd130c303d11321e21852518a785384f2662ccbd8cb0d52f632da916521) (k 8 16 0x104a48518c6188e71132b225c2a8a332c3bc2c8710d54bd4f10b1ce5583889b4341ac4385f12e1dc4343f89b06e14c2d89709b06e14c5506238821c8b88b23e8994f21e6589098d2a24bcd28e534e53c26c5390e1ac8690a28c7508b0b621c0b91f26a28c4d88508b26614c2d8a32cc15622c41a2621e4bca305590a9081dc5388308313621573484ac92f12f21e26c4f0d447c9988313611620c46a2613c51af61883596f0b64aca385f21639c074468971ce0843aa3e1668788788796621c3b8a312e1e84385f11626c878aa65885963103196124a185916619c419171510b2458a721c22ca98b19661dc22c638a71361d422c7385b12e2c89223e45cc490a5452153d3d0959330a610a4589593345d130ab28c30c8b8851de43ca784588336228c314f565))))))))))
set_option maxHeartbeats 0 in
private theorem closedC4_3 : ClosedState 238 ((rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 108)).1, Nat.lor (rootC4.1, Nat.lor rootC4.2 (Nat.shiftLeft 1 108)).2 (Nat.shiftLeft 1 93)) :=
(br 105
(br 98
(br 95
(k 6 14 0x959131463cc8190b2de25c9f10e2bc2065790d12b0ce2bc85a825bc5194a22e19c3d8f322656c3592b12e42c31c4583122e3cc8185711e42c9f1130ca1ec4990f11331c3b9464c873)
(br 92 (br 129 (k 5 14 0xb59192ae54caf90b21e5e4a393722e16b2f21884922e2e85292b0f62848b8af44c30d21) (br 75 (k 7 13 0x30e5e48c83d96b0de4ed5708b2949f92126614613ca68008d60bcab03f8831169f947242618978b79130be23c4f4529592aa20d2f55c30c97a428584385d14a22c538a327e4849d89da261126dc2282d1022944249f97914e6dd3d4bcef) (k 8 16 0x9995113229c3f91718e2bc8583293102a594156424930f630c391992a240831c2c9261248483b88599320c20881264508af1744ac8793b14d2ca4c8ab27e54422e848ab2a29e8a8ab24389f88102b062478418278ef27e558c7264424a115e898264ab12b27651cc30c31564fc4c855893132959513cc16b4fca88a395f15613d134acef12b2764cc9881883f10e4eca8986879462fa524aa840831112a88959172761ec31d13216b785249f9511020d226440ade45d7d2ad2f2149085388f2324c46388b0639794bc879de12623cb78a4a5e859130872422f2654a888127a978284b789e1ac4386d1021f445a2625e484a693142cab17910e798858b990f3264647990b4f4ac92130c73))) (br 87 (k 7 15 0x13c8492b36e504638af9132765acef0de45c799562763bc094958971de3ccab2060d24e43790931c1a50d27c4fca889e8310aa4349d8ab1e69c89b9492328194a0a6154988ef2420dc59499a2e3cc51c348a39171de485092664f831c298ab45c4b94a508a7) (br 83 (k 7 13 0x10b22e56421c85863a629e88b88b9952623bc9f21e978458472420c49790d10e2064841889f25e43449294204464c711e2149883990b12623c988850ef22e558d618e1bc3084f12b0d65acad93b3bc21499a2e1412d29b93142d2f13d06b286398f30fe23c870931e631ca326423c6388114a07f1029584587f08f21440a7a438ab85326231c9e8408a543c8b8ef4bc584559091863944083a8ab10236a4211e30c778c728ca1) (br 81 (k 7 13 0x4fc3e86107d2b61854118f2424acada1222c4dcb787d18e0574bc9f12f09e4ed3f264424b19332725bca11472ca5ac9996f13f31631c1887f264a514730c28456c9c8a54bc28657c1f956959de1564e45298114746459c5590d4acf308f18631d0f) (br 82 (k 7 15 0x4f89b0ca1844acb594126640c908909862064f90223c21c308c31e68688590f2064643bc89a822c221e4656545c5bccd96b09940c779131fcc71331564c4c792b27e4345b48989f95321e958c308f156999314f44cd5911311256ca39334843bc9c95960445c4491909f96530e58c909811944f48114226447a6e819161562662ac810432826589b9422de4bc27c40aae25e44d2142c26e20519256485030a13bc97) (k 8 17 0x4583315126e30c4589e0de27c4c47b1c41047d04f25e478278970fa19c478731ac4cc3488532255c9589993f26e9d91908b13e0821ad375ac56ca88348ea1b43989c92e979120de1a41983509e06c4387308f10e564348c70e6359022722124849cab659456c1b09f1164ad3328422c3584f9592de9b8209330d65bc9b84f4ac988448852925649e8264a49594f4aa8b496f5055713d4cd2f09f1424bd2142c284989392d62d63265ad1309e21ca19214ac25c509a506b13d214d284992e4c941272979de27a4ac2c6849590d2105131262ca58c24c3ba6619c4bd3f1ac4384e56531c9089093f08524c8b45c154988858e61de4fc8b90b21cf3)))))))
(br 133 (br 92 (k 8 18 0x4c9132122125086d25e4cc558978bf18624c4bc5f89318629c1221b45385f57c9b84893d0d60948997eb287f19424c5087f1544cc3f8c31161f42a87b0e22840a8a70d2124a525c54cb58932c65646193b21218624d2b2623324dc5b8a53125645587995721e9593110f256c98d61474f49d8770a54c48683795f21e2be24d3d4ac8708f15634abf96f07f16e13c9ba564c51309d96316e1a4ac96b64c4cc8692d5bc6dcb59332de4344ccb7b2a528899592c62a2b5aaa9790a2a25b4898aa99926a58d3d16f2ae5b4b1a5a4c44c49794e484a98cc9532be694be92d29a2e257c969310aa4855512b595090b307e29c3787f0a718e878f35ac4d48492127a618e62624ac2655f08f21e26e55ca713b25655cc317430c528529595bcaf90e26e57ca997e48503) (k 8 18 0x5743c84fa6e524449a721a1126048186b21a96827d3d25a1ad3115f48444c3588b0890d657c9094e5588793725a1d45587d26644ccb2562a64348792f3022ca54c9592f1730ba69cb296131c504ac92f4344bc9b956428cb13125a2646392140cb316f25e1fc4790d1962242564296f147574f3081302574b793210229c478891165596e18e5444f4a892e40c64c4893d13d25e25d5122654d7911313d25696921206a084c4c71122928693d28e54d5d2fc5444ec44c8f58443cab92d31c5590d30c10a3269b9314bc9088489890e2124c513242558899332426587725615644c1e41e489a6e4f8504848974dc999a74bc294ae88743c25a4c425d332ba9e89e83390f4ac99a5e25e9094e08e4ac0a69b87d27c878fe5983f8892264bc204968ab0e513e1fc584b28e543ca98e6c983998f15654c8793125eae89693128e23c424498a0a564c52f5bcb707915631c968b090e256908908a524cb791330ca1)) (br 137 (k 0 0 0x0) (br 95 (k 0 0 0x0) (br 153 (k 8 16 0x908c32c61392de2bc4e5774f4909814dc4fc4286f2de5592f21a10222c9d8ab2424bca115d2de2dc528470ba224434224a54bcc09212e426e4088508528e4784595630c5790d0ab15e5082e84f11e28c9085195e5c9e61962cc4785b88f2844889925e18537a57c448b725e28c852e458c5c94d142264b5a6e8785b8bf85293f15e2e9431795743f82ea5e6049097216e5649786526e32c5789d86b12f15e28c544979173025290a4d4b943c4b89892b0be25c4dc9fa7a48423c908a12dc3c8cb3cc93) (br 134 (k 0 0 0x0) (br 163 (k 7 18 0x1e49896b31c4086b2564845793719621c24c3f8c310e4ac5794212b594c18892760d622c872425c83787f1962bc1fcb796b3465049ba567989c943103564ba92109b9963ccaf143276204c316e4ac2422bccb116394428871862dc959422064ec9f95d13b21c909728b8428a11091e650c449612d655cba98116345c9095d2e4478c73bc31d2f) (k 8 18 0x4c4658b71e645c9089708190f4e44287996e2d64ec4995e25d370b723c174978458cb50caf8bf9371965ac2e8612c25d49692111925ea1a2e13e20427c4993b2865ad1708122e61a0625e7798e10e4849f86b0c73bc7995616e30c2aca692d2aa1d4ba96116127ea18ae92d2429da2e26e23c264528b30ec57859ab65ac9588b196818b68ab2624ecb19032ae30c478af3cca112f2863cc818450f317422e43d092763cc8192f64431c458ab2242dc6189920613245c451552f2424ac8ba0925dc9689792b66484b2208a1bc5b8ab225850f32322568b8b195b2ae84aca29a22457cb58f312b45c26479a06b28ca2d62341895d112544908912ca2065dc9d931242124454d456c508810d88ba2043f9650c44495112f1e643c8b96f0422563587f0b619c4584287f26a5ac79a0625c49294b9))))))))
(br 114
(br 98 (br 64 (k 7 18 0x9595707226c4c46d1321ce45c4ec9394d12a39c8b90b0e624c61ab247c564479374c4850972fa2849888722c36cc71550fa22c22cc307324254427c9587311e13c8b4cc55c979372262824ac3ea66858a995b28625c988c32424ace712118123254caa93b1334849b92b10e458c745cab0618aa064348a08909ce5543187f21e45d3715922e43d1923e4c439c8789922e47c4393122cb7) (k 8 16 0x818570e623c638ce94d2924fc999192064dc6394644c49c9795117925e5446526e5544e4a689f95512ed488b4ac4dc3ea3229a22c63895a26858959431864bce707510a4fc3596725e31d172ac4aca688725e47c8586d89525e9b8849172ac4dc8788f15642c4a91f256458ba95b27e4bc8f9370ae5196e16e2bc9792109b99631d0f28e24e26c6d90f11625c25c6648494d49c97a6e8585193747c0c221c459964bd1713725610457a062ae57ca995527642c979272622624e49988712622c8b84293236d2b44ca12b22a251c4b91f1464ac49c2785199e2762149398e1cc9992b1ce54c4795e21c4c89f8752ca50c4fc56d2726e4bca8a7248433c9795b16b5448c97929a4c89393722c1bc4e49b92b28c1a4a68550fa564af0ac8261548b4cc31c9389511658cb29792425340f45244c9161ad3342c25c959ce0d6094d58b6955242464cb2560d21d4b29632da1ec2b89315e2869591631d172ac89)) (br 80 (k 7 19 0x1470a71ce28c87a3e42c2b44993f14640c578e71cc5bc399032164088f0a314e42cab15725a49c4bcaaa2648429d4722e4c41122b52f0ab9161d4308730ee65c4189916624cb9a262ba2949c8a71268b8a321e8f98e10639c8789b9211ce47c7f0e71b65191715e24cb7) (br 82 (k 7 14 0xc340c9092f16e39c19640c5788f1024853708b1ce5592f1269984592715116624cab88b44c908558c732c2645592709721e2ad2b30c4dcb742c5f8858cb1124c43a89a9792be1669786189317315ab4a262e64bc90a2e43cc717e2a24bc438a313e1ec9d91714e13929c4b8610ea42c8c9962165b8bf4dd1f) (br 68 (k 7 16 0x14e28c6d88b26645c469531262a65745708b21240c349021334243791714e42c4b9560db21e658e713221e4cc9591714e2347320654caf11e25e4d4a892d1351b649d1324229c8b91913524229c9789947cc709314647c4592b20636cbf) (k 8 19 0xa71cc1e88f98619647c209090e447c1ac4991f2263984f22c4dc8f8db0a713cae98e2562dcac91909a4288596d40c5048c8cf2aa22c639690d24249088c890aaa40d512da5f58d0a323e36c6792711728242c93ab221633c8f9275b41348f8cf1a5651130b649c9b8a710e42c42c599270b4cc86d933216ca88589723436c8997e11629c468bf10b34219c4b88b2aca988248440c3f90b2a630c498b317e22639c5f9172ac39244128858a70c323e5244b8c70c30d221c4288b18e2888114e11f22e51cc712228e4087213e144255947906b12b30a1029786b0da5f509302254554410b711631c55853afa256614aa92d60422c63a121289c8c72a62ac8f87044ac7109551081105650d224499)))))
(br 99
(br 133
(br 97 (k 7 13 0xb69590f24249d85ed634c486913085142354568a54842949d8558974b4a496f55c484b18ac94d55c695472aa28e58cb79574d49880aca712e58cb7a768f8a895914a4b44c49694e0360c48f85d2a234a968969612de545594ec6da1e29a2ac9d8a393b48527) (br 132 (k 8 22 0x5748797314e1743b8892ce27c6589b10e48447c9b91309e2644f8899531843695636c51ca093725a2acc919122627c648898da5045644586d2424b95a2624dcb492d11f484648bf0cb136226484a092d08d05f2241e9425589b92d324ad0c912613cb91555512d1262cc648658ab25a59ca394124e36c36cc91d56509711f25e9089b94949c292484899315bc9394213d12e12632a264c84492715619c4997e1426049392129c29243c9713e1544c44f91649cb931449c5f88d2424b4899310f2204d5) (br 83 (k 8 18 0x8524e4b49889d92725a4c4ad0612922ea1accc8d55744dca1aa214a2acdb9510ad332aeab212e19662c35aba9d83984f21e57424cba83110a2ad8b58c51c9d9632862e623c8792e21e2f22653740d2d12d2ea1cc328852aa2c68f8ba96b2aaa385dccba764d4b38ad3323145c90325a51c6b4c53d163126264294a19595e4599492625a41e45996925c3244c8ad14a10a2c64d8a89663cb262ee2cc3590d09f0e6434448a49552624349b1663caba26a2cc98a4e978c3957082564b193110d10a21a4dd574bc40c9694111614c9ba4e6d8c392715d1722141e442b0a328214a51724483995526a568af81faee5b45c8afa7612e2ae58d5d2f209761c9d8852c6af95547c58c2799f3165dc5dd792ba505474f521) (br 160 (k 7 16 0x19119626c64c4d9321ac498ae855224458429432ca32649caf932598558b312664c4497e13e23c4b844d7b32a174b290d26e2c6938c2156458a88528c222c2ac3a89f2fc8911a64890821aae5bc9389bb0e22c96861c3f92157c97966508a395f25a4c49b89ba4e2a25946f07f264ad1272de4dc988449751364f44b8672429789394a2fcc5) (br 69 (k 7 16 0x21c628b326210e2944293125a1753d1562b40ea12454c1f49ca88612fc6d8326afa6e2daa88bf30258ca190f26a17e2beac97717b2ae28e50c4969457cb19432ee42886b02968a198110a4f4b191f28e184c9a6221a47c899311632a6234ab8db13628459a9a29a4b4afa8e93ad6484544558a11661a45d455ada2aa4d4a694727689852ab21925f8b195313b55c44cac8a551d211492764346d8a3a26535270ab22624e50cc095a35460ca14c55d) (k 8 14 0x10e2ac628a507f2e42de5548994d2864dd5715a40c6709325e6bc5542eada49c2b4db0b3092294b69632069e8b19554345d4429952e2535314b42ac338851662e456aa212e4b41592f26240c214c09512e4508c512725e0fc2149391355c3284b92d0de2fc932cc64ca89272c64f45f9362624d44486518a284db5ac20644c224abb0e58c55c498b310e508ad19c5948697b24e51ca4903131226434a491f2ca49cb312f0e65089f1270e6594a487f2b4790ad2aa6649a8af91f2265552f5455d))))))
(br 143 (br 101 (k 6 11 0x2722be315092da1562b48493f48418a278735644f4ba93f2424dd3b0a530e21c498b30af3142949c95a27625cae84b95d27c8b022e4488113ca115a18a2aa5ec9f9432ba8b93e3550944c1ed0f) (br 97 (k 7 13 0x9e87b28e27c2d95907eb581ac1f96f5ac418973368983bc7710220c604a89721555b44586d14a50a762a25fcb59630ad1aa2e5592421922846a8ad28c4ecb186ad5104e58c0b44c9635ad0f22e2ac9f90950ca708322e02b10645a2625c7f) (k 8 17 0x3a86d322484308a993f24e4e49794635421c44942628c915a14a19428c4b82b0e6498ab8b79815444b9270610a312e3aa126293229a2bca992f0ad2b25544e5212a65356314361c19c4989c99950d3f45c224558ad09f2c614a558ad1668b8d61fc49c528c789bb0e2e62fc449352ba938ca2624f4a683493127d571270a51323282334e55c49c84897314438ab97310921c2ac5724d5315d2726044e49e97f62c4f42e4653025356b0811922b4528484a6ac654d6d2ac59a2e26e5a4ae84c93d2aa4c43088512eab89b817172b185f805926518b580d1de55c1586124e45c28c28d8701a9bb16a391627e5ec448a897b2aa60c579932deb58e197b2ba27c5093f0ca2e4558ad1668b8ae8890a50c225ca8886abab68a19212bac18c791712e5ac24d8326ebd93f22d3b))) (br 83 (k 8 19 0x16620c4b8b8a8e10a51cb185696f505211a329e5d51918a4e49a94917f2ce584a38a32de988b68cb29e4649a9592624844c48c959141484b389692102e11d6f4ec518b68c526a544ac919262262ab9b6a18a89412421d4a692d2b21665045b4c7a9e2a258c5798a9d9310c789f06f11e5fd4f4eca08cb51d3713b1b6938c593b31a2b4618658ac98b294cd8991862de5656b17313e1365fc57b165ad3903d97510a32c24ade9d9092ba4fca1a7a155156a18b312d18620cd79472864ed032be3162c2564628cb4ec4587327e2ac599434dcb1a428b83d8cb8630565286b0992ea5642150334a06b2aa3544729e98830a6a61815c4c8a50ba53c8ba761730a650d170f62ca4c49a95a8193622caf81ac4ba624d49684f0570ce2bcba9492ba4ec4994345c284519aa658a89632724c45198a5ad0f0214d2a5a4fc9c935232878ab2427792f) (k 8 19 0x1172324bc1cc9f15e3541949d85c96b14214c2c92e15435889294264bf09c92709330e4dd6b2a64593b28c5acc98a989926e4c4b69592c655cb58438894256f04c92617c4246b25c22c5356b2129c8389850994245bd211593022944ca32a88534204a68d62fd2727a2828caca558c0852a324c49c96b137112848c08578871262ac1b4b99424842ad432769ca2e43ccb065a4213c5f8879392c61fc32c3495916f2c6464939212944d84f99f12151ca12bc484b917e8b84d87b2650308b1264bcb789e8a12628484996524e4c8558611325f90314643cdb))))
(br 133
(k 0 0 0x0)
(br 87
(br 98 (br 92 (k 8 15 0xa25d49e88b24239c8b84583f0de1a445cb78b7b06144551332125184f9261fc47c349333061041ec3788b25c478848c18ba0a62c8209b70f655c8b24c3544985d1090badb87f28c8506d14613c4dca89092e261c1748baaa9589995929a8c8fa0aa4cc9886914625c3f8458a34aca144c39c9d8cf03da7657c679160f623d1708b1465384986796505a27c8b0f611e8b91222e55451ca98e72be45c9991348444c939192421ec539463e84f8192850304510d23e51c8c9672b2525332f24c45385188b2aa124a882e9129e8a112706628c4f91744cf3) (br 80 (k 8 17 0x7315622c9982992f14644c4588995324e8bb622aa0b4cc9912fa295411132fa6a844c4a9412943328992f1462556d2621e8978ab12a22ca781785d6a44cc2ea623685194f1160ba5249eb62428db92725628c4b89b07312e65827d6d11e27252a060de45c8189b14622c8509724e40c518378ea206554559272720e622c7388f16ea7ada36a421464bc9081b92f0cb2568987f10a105170641aa4bc79a9e0e63688523e14a23c2e8d50ab4845186594744c8b5a44bc908a3082214a704581e88507e4e4ab9332629e88944c49c9c88511f16e51c9b88f3bc8794626c4e423c55a2e43c2dc879172721e89732d09) (br 100 (k 8 16 0x27249c525030a312622c29c4592e40c750208b223c4bc898bf272248251f424e28d4127225e248e207e32c5189f95311632c878ef1363cc518e624e25c7443d03127c4cc908311b4504999273cc24213c8b3bc2dc0f436a721de9387145cab0f32565b4a694916d30a0f436a72868659131162ca4e47d0690e23691e0ce1eca88bf22628c44cb591925639a064481642487344c28cf31aa1162a250537322464aa89b961206908d50571aa1aa298f328d9525e2aa5e48c85d16f1aad49950f32564cc289c92729e899a5e348af96927255460c892320a29092f1f445c5949c86a9a955423c358a31261653d44c8789b42485) (k 8 17 0x24e5bc6581584f12656c9d93f45c4d8e71de43c24c378cb1161ec27c27d3921e4fd1740c24cb587b11643c778e72061961d5531cc28c9083e89f5044a88b2761261f56b0bf1de738b1a2e14645c2794115727c47c8c91724e4587787d29a0b4528af91f22c27c9396f0da0fc848279dedb8622541d4278a52822fa6d47798912e4588492ac1a2636e25ca098312a36e674958295914e51732c504b791723227a54c9f92b19127e8ba3e23e938939594ccf32ac4ec998771163cc3bc9d8162661f8818f31462fc49c558799de0887129422c5bc3985121e6589b1e65b8b68f32ae40c9323c45c534b695909222cba83694622e5f9e63bc5bc9593b27e59ca99472661bc0f5410ab08a3bcd88ab9b12daa08a52721b43113319e1144cc228aa2941696d2b2a884944d0d)))) (br 103 (k 8 19 0x299350621b427917146898998390d6624572761b63ccab86d1192ba505b105a2c25247911326a9ca1a40c4d4c187d2821260ea65a2e22cab1330850fa4248b956488519091272644cc4d8b345c878598498a316f146359331411464243f8970f665a2643c4fcb793313343ca79b6398e72b427a49c9993b12625c1dc93956898891ce43c43c22d332265f49394940c49cf31610ee26e4fc5592622e59898a0626279aaa0f64cc7989f95b28e1ec9b93324e8988b59427c4884f12e1bc44c98a062427984493d26612e24489a062267981f4a894f12e3cc630f322d552145512127a0ba44c4c9030d622c6d12629e40c4587d1562c22fa40c49a662b5131544844586a2ba2b49e8991ce43d2f4d4b91332c653c3b83593b14622d030831461dd1315626c2762ccb6a2e1dca78c888b94748499a062760bc3e86b0ee898f204285d2448ca064bc3e8ab049a7a465132e4d5) (br 83 (k 7 17 0x51c8b93927a47c879270e64ec28c8b91f28e14651c8f92f4d452a1a24e39c7790f22e4786d8913544d43cd211464345a4b79652b64ccb592b16612a4ac9988d1122493b09123c4ecb08952668694a1226a8998ad1924fc799b66582e8690b228c45c2cc6b25e484519ce1661cc40c2383f09615c8b87b0de358a11331263cc5092b0f6224a311f4bc9910322e4fc9d9331324bca891a20628c4c88d25e242248351269a84692713343c498ef354b9) (br 143 (k 8 21 0x4287d0f615d10a4e42494a5b89789987d15c24828975154469720e22342489914a5f89504504f0ae49c9f85b21222cbf133172214db9922122f63d9332dca30b722e4849989517e9590f0a1116142484999564345f8c597d10a10a8b84ba6614a5bc4b8a3434c916f09211625c22c9397d4d4552ea27e4cc9593d1223024ac2eaaa484852e4f314d1834ccad95f28e2dc5195327643c1f43a95d075146508a512a5585587515a2344a8e6658244ab21a07d60c245352ca0c6164c593b15620c15c892fa65c852e44a84b90d10a528ae9652721ec3a93d3544fc3984b8b713e5949d9351325c95a26e0c94dc59a2e9989e8ef12a4845f8a34ac2942dc4c89517e5589715a1cc25c428990bf4342244b8911212157d2325c9e61aa69c1d95912a2fc9ba1e498ad88b10d17215cb787322e5f8b703d96e2fca31170c9122294ad89311654c87a664acb30d50d527c878c9256434cb0a313210a32d0d3cc7f) (k 8 21 0x26e51c4fc4b83f15a6146a8751575ac5ac95a8e4ec97b064d44bc9d8ad21a25cb307511e2ac3c92128e28cf31ce1e62cc5589c95d11e434a52ea8b8518a78754dc6a88f08514a4ecb343c60c909172261b614431aca22e528731832324ec8992b1466aa061ce664ad95110315a4648992208cab8c989720644ca89214ac164879832ae9d89d9e625e28cab15311a15628c879031e62353d22c28c879031e655c891032122ac55ca3a263cc2647388988b11c55946b288992f1ce4f49690f08906a39c9690f27a48a6a27e55cae9472762764649593728e81848a1e6a9722424f4649170f21ac9a8ad12a3544e48b97b2b64bcae87306d116254ab9832ac95a2643cb7)))))
(br 103
(br 106 (k 6 15 0x1122fc3c87d0bf24e204c30989432044587907d2cc5f8b7112878909130c25e4a48b31122fd030b316e224ef14727e4cc5e45b9a904b4bc5f8a3a4ea091927a3bc4590f2066289b) (k 8 17 0x3287907a0b422840a6a40c2143a93513e599311812da4c44ec4091e2264fcbc93d13b1de0e68f927204ab30c1cc369191ce0c659c4fd3327639d3703927a4c447986538aa9b73422acaf86527e49c47cb08b313699a1214e5b46143293d11e1647390f4241545b8bf11616e5b46508b1b629d0d0410c25b49f95623c890998e615c9c92717e5bc1849a86d2ac913244c86d8ef11643443489a664244644b9812724849389f9590fa185331371214cc938b297d4fd0913f29a4e4be90d2de36cef1165590f0184ab4fcb597b21a5bc7997e13109e424328950c2558208314344bc8493d13d30c8693110d27a4c5133bc4cc3284311629c5f8b6a1a7984593143c9910d17e09f09e2dc32a664fd131b643c184504aa93d424424b71e622c6d90f2145399240cc5))
(br 98
(br 129 (k 7 17 0x12707a18427cbf14212657c24c9892727c3f90f2e41f4798392562be4ac288f30fa4f83e84b08a1742be5bc9f0f323243ca988f24c8909b9121d4c91492f244c909310892769e8aa1c43094a36d3308f24e2143f84987d24e4ec4b9534fc1450f17b07a3549c949087972429922544fca98552565b4a38b924224c3d942618185330e62145449d88795f0fe27c8b0932d64ec3d8c3214b92644ec798c90990da1ec7997223ca7) (br 135 (k 7 19 0x27a2642090a1544a8c596324e5b4a69421f4544508670da2944a87d3540e42283f0a2154368189810da2e82785737a21c368848510da3985612cb903983d192428a50fa1b46a86306d0c60c6999315ac4a8d616c28411cb922c2624acaa9512e53b1311424e49391e26c18c9889e86a942524479922324fc9924e0ae21c30ca99372125083296d07d2f25b5372624c96e6d84991f2564dc3a85093711e1d46d992224cb) (br 119 (k 8 18 0x17230c21c278a116e4e4c58990c32e460cb5a6e848cd93d28e988b59770ab50ca69532b251c2ac5642d97330cf347c2ac9094116f31651d2b11f186cf86744c4e44ad5127a51c53a5e2624f4d29532ca57cc089ea7227e6dc9c92f2b6a088b1435ac5b49881b89f2de2945cad62722a2be93d2b611f30255aa60da0ba42972848b294712b6054144c5388493f14227c24c9916e29c56c5b8a74bcdb0219565cc9f827cab2e61561564c8a150d1f30c01a458b9951272284c398629c4f45ad1328e5849ba62504f358c21a4c85ac989413064852b1632424c4a694127e22d132ac50cb49732624dc9586b0fe5bca393e14119c4593f14e27e4e49b89929229d1f28e7992f16f1860bc3f84c94e1124dd5b36d27) (br 121 (k 8 14 0x4195f2621cc56ca99592de5590d19327261c8f8a6b6a56426d312de9b89c96f51c564989513024e41fcb7a8e26e61cac9733465445249e93731608cada668f85595133246498a26b184287727a67c4593b08b5ac999410b29931f4528a68853625c9690a50fa4dc5ca264ed2b12b36207c264a11262544dc8695513713630da5215311531422c66a48693b262b59592829ca7e0c262c508a09912923163593222619c4d87f11e464c307f32236c8b08f2565389593716126e1c4cc89927cb18959370aa30d6f4cc0fc538c32da4c49d89b88927e9c8a997b27662c9ba925651f1852b25bc9f88f51d27) (br 147 (k 6 13 0x1162e6ba9912f29994328e5f4a98d297d10a2845ca6226e5ac5cab211656cb18b2aa64bc9f8c088514a648b294223e4cc58d5b28e4ca7217230c4a8a10b705ca8eb18c312b26e5053f2154d) (k 8 18 0x3fabe13c2f88f19624c5596b2de2d657cb7a8e2b65ec658459712f6b58ad88b36e32c32daf57c27cac9c50ce5d4afa762b24ecad94d0e43544f47c4e49e8b915b2b2ba93b15f232505514bc4c49e99331e50c9c9470675ac5ad3313723e424868711321ccb58b91564f85b88b26654c438ab1312a650c4c56b1734cd1f16b13ea3abe2b651c27cc49475442dcac947694338a88a893d5aca395b10d2a251d414e4694af97d232544a0a66978b993128e10c0fa10c9f2ce13c4f52f25699adeb189989f0e632c8687f23e6ac2d93b13b4ac30c4b93b12118915f5f52f1864ecab15f435931592129c8d192132a2769597925eb78a992f2be47c4f4b29550ab4aca68c309e9474ac9769430c58cab0ab2624bc3996e47d931652ee30c8f94729a9cb3e1864ec4191f0a1132424be9773329c89792b10e30d6f19c64c6954d2723761fcc98972deaf9534dd3f))))))
(br 83 (k 8 15 0x10a4d4659651121d45943c89510a10e36c7399649cad0b326640c9589321e0e621c5548d1422b48499226439c8f8959333248796e9b8428db1e614c6486503327643c228c92b48f07526623444a1a2564cc4acc8a7625e4cc739271de4ecb316525a4849d88783f10630c3140c47c598ef0f640c9392b3cc24c9f92727643c8191613f40c938b72be3bc1ec618873cc4c84b93f206224739221664cc818f32f251c5f44c881276a88891162662cc9583fa062567988b5948519439c9d89388925625c459e627e818189270311028184083130c4c8ca26643c818b1aca224914d4b91550f60c42d89fa7663c1ec848b192d27e9d90e16e424999661021b44898f1266584384728649c6d8b33bcd5) (br 143 (br 68 (k 8 22 0x4244c852855212354ab10e2a65bc4c9b71530fa109473522124b92710a328a396f10a26e3289790924299b8a10a13e938f606b0a21942e8851aa2e6cb8fa22c9112f28e116be83988557c25c5d5092424bd2b3bc7389a8a507b1562429393522caa8999952ea6049a899aa24c9e615d2724248b2b62ac5349a95d27251d2727e4cc4fc195c317b2be2ac1c8232b6999e64acb70d52ea61c2ac2da7e3cc7392b2fc0ae4987730a19c3f8328b913529a93a262fc738b18610ee22c9f8b915a2dc2e4559271272b4af8528c225cf31ce9995d3241f45293b0d527e998998a512a73824509116212564af8912867395a6590f) (br 63 (k 7 15 0xbf2662a64cc898a68990ee2786127239cc30811922b4619e63062cc4345f87326e324599e61868989e8e717e1662fd0d10226644c93972458ac98307e18c779471ce4f4898b31ed6b0c91e61ce1f4c308b1923b8599131e65687390f1e65fab614a57cb58971922fc25c5f8a52a22cc4f9652e486a5626e15c4591312e5bc8787304395a44c4b90d0e2324c32562cccb) (k 8 18 0xa888b19f56c658c59a526e428972f6186b789c8cb5dc30c4c95b51c1dc5c8ad10d1943aa761925ac4f97728e4bc3e83996f10a5c8428b9aba5b85288516d2dc2f932b184588510d2d6559991354bc5dc6a92f3244fc4895b2d622c4b9862dc2dc5585b9394bd7d26e998408ab14a1843e88b0289432e48698627c5f9ce4ac4f45284532a5544dc9115114a5549590a27e0441c9492664ac574c1a323e8b295513d2148b04291656c1dcad9424acb70529724343a93707b0aa428868c2648bb87d2b244cbd92b2fcf317317728e25d132562b6354509092565b8959861321142d88b1551731cc42a264ac4649e8a12264acb70471ce61ac6778568569022de154188852a222cb902b35429a0e4b91aab582046108b174de8970791aa25c45b224e53b1964dd0f))) (k 7 16 0x73254648850ca264528989191164fca99aa19642454cc32b44d465c1b0a25c8508951aa5b8cf85c8752de26447a6e2ac9d8a38ab15b4ec1229d8ad12e4aca0937196dd8a396e9fa2610f26223c9ea76264a68618d532444ccf96f3064dca98e71351444790f12b2ea4c4489130fe4c8b09132622b69ea765ca0611e4645748b08a51c2f8990a112a5b87f1927989f89f1221321c44789f0365c84f96e43d2f))))))))))
theorem closedC4 : ClosedState 238 rootC4 :=
  (br 108 closedC4_1 (br 93 closedC4_2 closedC4_3))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl | rfl | rfl
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = true := hFq (121, true) (by simp)
    have h134 : c 134 = true := hFq (134, true) (by simp)
    have h128 : c 128 = true := hFq (128, true) (by simp)
    have h137 : c 137 = false := hFq (137, false) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC1.1 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h121) h134) h128)
    have f2 : Fact 238 c false 0 rootC1.2 := by
      dsimp only [rootC1]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h137)
    exact closedC1 c hn f1 f2
  · have h111 : c 111 = true := hFq (111, true) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h117 : c 117 = true := hFq (117, true) (by simp)
    have h133 : c 133 = false := hFq (133, false) (by simp)
    have h121 : c 121 = true := hFq (121, true) (by simp)
    have h134 : c 134 = false := hFq (134, false) (by simp)
    have h128 : c 128 = false := hFq (128, false) (by simp)
    have h130 : c 130 = true := hFq (130, true) (by simp)
    have h126' : c 126 = false := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC2.1 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h121) h130)
    have f2 : Fact 238 c false 0 rootC2.2 := by
      dsimp only [rootC2]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h134) h128)
    exact closedC2 c hn f1 f2
  · have h111 : c 111 = false := hFq (111, false) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h116 : c 116 = true := hFq (116, true) (by simp)
    have h130 : c 130 = false := hFq (130, false) (by simp)
    have h124 : c 124 = false := hFq (124, false) (by simp)
    have h115 : c 115 = true := hFq (115, true) (by simp)
    have h100 : c 100 = true := hFq (100, true) (by simp)
    have h102 : c 102 = false := hFq (102, false) (by simp)
    have h107 : c 107 = false := hFq (107, false) (by simp)
    have h147 : c 147 = false := hFq (147, false) (by simp)
    have h126' : c 126 = true := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC3.1 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126') h116) h115) h100)
    have f2 : Fact 238 c false 0 rootC3.2 := by
      dsimp only [rootC3]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h111) h120) h130) h124) h102) h107) h147)
    exact closedC3 c hn f1 f2
  · have h111 : c 111 = false := hFq (111, false) (by simp)
    have h120 : c 120 = false := hFq (120, false) (by simp)
    have h116 : c 116 = false := hFq (116, false) (by simp)
    have h124 : c 124 = true := hFq (124, true) (by simp)
    have h102 : c 102 = false := hFq (102, false) (by simp)
    have h104 : c 104 = false := hFq (104, false) (by simp)
    have h136 : c 136 = true := hFq (136, true) (by simp)
    have h107 : c 107 = true := hFq (107, true) (by simp)
    have h126' : c 126 = true := by simpa [h111] using h126
    have f1 : Fact 238 c true 0 rootC4.1 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126') h124) h136) h107)
    have f2 : Fact 238 c false 0 rootC4.2 := by
      dsimp only [rootC4]
      exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h111) h120) h116) h102) h104)
    exact closedC4 c hn f1 f2

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 132), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 121)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 122)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 131)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 118))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).1 (Nat.shiftLeft 1 148), (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).2) :=
(br 137
(br 91 (br 100 (k 6 12 0x889ab30638c5d8af93713115c889160fa4ac988bb1c62e4628468c526d1714f22e6042e43ba5a4452109b222638a9) (k 8 17 0x1dc308639571c431d1106d0b255c638a0a5625e8893a0e21444598a0fe4bcaf94f2825e8b085e87f1dc35c1e8c52bc718958851833425d92d2ae4d81687115e0f424cbb27c57c3d88b1761ae5742491a03e44455c8d26c8d9122be21c5546baae4ac57ca7a222a645c2b84d8870d696897931444498da4e98222225e60caf93e13e1dc52a2e13629451965282868bd09b2a64ac4ac428bd225151310a2504448909311161664ac3188b19c9b14a6281e43186f1b42b87722a53c5984108928c4286294a3f85187f2be14a3051710a7197230a2ecb296125645c97852ccfac262c4eaae2ba21aa086111b0d622e4bc6f21ec78791410b210a24c2f08522e282aeb02ab8a290d2ba144ab94f2860c2614498855856522445c584ae97a214214579c65c8a088b10a0c21e4184c5aca0bc932cca9)) (br 139 (k 7 19 0x29410e1a4428c713e3a9762643446488f9112742f88b11e264598af0429761b44585d2d627c638792222cc4489926d6d08895d0d22148915d10a23c5788892d344bb0bb2225ac4c85515e5eabe2724346b8c713a2ec4c89584c9721e4b58c12cc528bd314154438d71822cc638578958692744389f1925d8c51232ca5749b8c511216631c448c564c3f8be2ca2f426c8913a1fc8b2a44b458d1f2221762949c9411722da9691127ce3) (br 151 (k 7 14 0x13715929eb689b94f57c1f54319326e43c4992513726c5046086084955c8f8af22213e31c4c9360965648795712654ada23e53c4c4bd3143049891114d26e6894f57d5d07715243c5ec548c52beab83095f2224c4388c52866b8d49bf24a6383443710a43c5b4c59872ba96a6ea986b8c726e136314438a913e54caf8af55c50457c9b8c5564bd15f4452b) (k 8 15 0x6b9892c25b4192265a915218a224969162723244d81fb024b462b4e25abb8e34dca785e8710ab9821c48d2423150f13711618a2245d9aeaf8494a90de35cb685ec49aae8794f2862864ac324718a1aee438968af172444a5943242324959ae19d5f27c2e4bd8af28628c648c509f1521a488a5612b1a23a8909921522bac387f28c47c0eca997a15c958d12ed371370da0fa20cd18b91325e85ea421469589d1852425849584994355c5492527cd70ce256344ab9371924345785c88910d28a624718a0aee24a6b93e2bc5dc8f94f26e5d9523b86489913e3045e8ab8552a653c958bd28623e9888fb2617ca931d23))))
(br 144
(br 134 (k 7 13 0x18a53caf94313e35c2dc5cb022c263c3487d1a22b2a697a2aa51caf8a1972344344a51ae1e52d1371ae56c65ca38e31a2624afa5a5850f1610de16e2a44f88d12c4b87b17f29ea985c8a757c918644a70ea1f4688b911a314bd4ac182718a894f1c6314ca8a329a498b914d2b61262a4718ae8e32ecaaad6558b58c130d1f) (br 149 (k 8 14 0x31497883083304d48c32463440871146397b31430c4f8a521e598ac8c119218627c4395f1665da5e9d85c95114e344c28688bd6751101b25e30c3993b29e5bc43ca58c3182c2a3e0a93222e46297a24650d3b14347c53c53cc293b57430d5b2b2bd83e95929650ca79915c5450bb14e38c51d610d110635c2f8b718e2cc344a70b313e2dc688c138c43cb78c1192344a7a968887194318e3446198f2de8faaa12e294518a706227c718a89432be9d8137635612a4c88d12f51d) (k 8 18 0x9d8b5a5a46c53ca588d94729ead88792f564a18b891128e614bc97f2d61922e4689512f65e4a38b3186878bf8731ae38d4157418e3456b29656c8888714b22246cbb95b0b318eb595630c8baaa3121cca195518953d4d12f19256c294b895b50d2d47c4d819cbd96b4ec2a4628752f46b8538d114f1a25ea1e0d72f4598e345c614bf9892a21264bc31487b0a5e57b47c54ca38ce8b31c68b94318515e2f5692825651d09318a45c61aaa18253c6483151725e2bc608c92dcaf9434b537)))
(br 172
(br 136 (k 6 12 0x12f11631c30ca51ae31625c5397a16626c978870b318e5b55534421c51c2dd4b554c10a397b25e4eca78e31ae2ccb708f5452512514e304639551663451f) (br 96 (k 7 13 0x65caf94326e43c18a918c323e50c2244696157d2b05d88951c878570fe24c52c689432568f8a395728618a50cb0a964ecaf93712b47c5ecad95f2da5e46b93743c6b09323e50c47c9d9656145d4bc1bcad8711a228635c68a964ec35ca1abe27657cb19692a630c3b96f2caaa89d98524a35c296a38c507e2ac61aaa5b496a3e0be2dcb695f43c87) (k 8 14 0x1471c62cc4c8a19d733652c54d3719b57d571372be5fcab9552f650d3b06b25e4ac86a3e13a1b4458c091f2a44c8c943c25ecf8b312f25c6184392f24c434b48992be12f4dc4e95f55c4fca587748caf0872fe1dc5592f18610e4bcc70a925e4dc559668f88f88f16656c7197122a53c9b95d4ed510afaae5549d88692b1864ec928bb25a3250f15525a4fc868a58a18c328e868d691ac216657c448a71760bb21c598a51461462ec9b8a510e9795e2be5549b8b34ec6d44f8691762243197a24a4bc9d8a38932725ac55aaa1bc14e4392f50c2fea393b17129a435375451f13b26e51c9691f09d91f2ecc915f1064ac8f8770d2224bd16624a2f4bc9374bd0f1512be4345e943031a862ca47c2ecc92ae1b4a9112518c748cd1)))
(br 151
(br 143 (k 7 12 0xc697b2da5c428c37a6251c2a4c122214a26e5acd58c9222c292d29e6389b85d85eaa2ae92d34465c2ec618a5166628a91a28b8a89851823448893129e2e250c688a95146551d1712765bc5449daca52ca7860c1249c97b3256d30aae9435052b) (br 141 (k 6 15 0x18ea78b321e13a6b85bcaf93f29e1cca996e30c648a51532ca2dc6294130657c418c32bc1cc418c322a2cc57899131314bd13129e22451ca98c31668aa229593b) (br 139 (k 6 13 0x2722ba2cc6895318258435cc795eb28d595b55c3045485b87363c6897a22a5b5110bb0bd5a42f657563504af9531652561755b2d635c88a621662e2a594d33a50537) (k 8 17 0xa309918225cb308510e688c509f0c5166928b894f176a2a9618a2a54105b93a0c4608bb0b708325ca91862a665c6b8a52cc688c38b318a2a4182274b315d2a4b721463aca28e1530b2b693e31c6755108311a688b485b8a318651d7b52c2dc518c32a69b85785757d570d12da31435c5d889504a184494322a1062eca913126e5a4c551c2a412e549530e627c890850fa21c398b3304b72f42e46295f09f1522385b0c34dc1f44e8c53242a4988ee0b64dc5bca517659a761862f45985789b316bd8830598251aeae859a9e3056d09d5442e45e95318e34429e6b9315755f1690bd1a2cb9510c114f2ec44abaa5a221763144995315d1a2314474ce92d2ae65c689661ad3715d18a30a2a4aea6e65c989ae2a25c4689312b6594584adaae1a22cc5c8891ae8886297a12e574688b69872e2ab84b86296e5e93b51454c5e8448bb445254ad0f))))
(br 141 (k 0 0 0x0) (br 81 (br 193 (k 8 15 0x17124a5843793f29e57c688ad9530c23449f8c315f215650a910e56c4c89f18657c22a2ecb72be30c6109f0c66897a17a1123245e96e30d1114329e50450ca794118a4ba7617a34449853cbd2ca4b421c539a28693b0772a214e344bd22235d2b43c594888d10d757431620c579ae25a55c53a863450d0b728e35c88a569184388d0b926430c770650de25c6b8ae95514438c9d97227e6495214e24c4187517b30a4fc48d2b184bd12315622453853a862bcd12222cd1f) (k 8 16 0x54cb295127614f16e2e55d2a65e8a9a2217a21c888630f64ec9b9a221a27e538b70af17221e57cabaa625a2bc9f1414fcd7286918ad9692e230c5c8b321a18421cd10b728250c918c359427c308c91a22ccaf19721e5449b857a463b8439431722dc1d45b8aea621e4c51762866897a1662f46889b19757d114ac3445e8ab93f13f2f258c3695d2624acd748c2821b50d09715e3243f9a22f41e491a56a389194730c53c2644687d0f22e4bd0d638c68a762cd1f)) (br 60 (k 8 15 0xb30ca45c5c8bd05527624ca98b35ec4ac1884997a5b95f21a1c62cc86a862fe53c9191730223a57c92892aa61c62244ca1a2b68baae2869693b13b28647c30cc19172864eca9aaa1722bc4c91f43456c8fa5ab88e227e54c30d1f15b30e554b88d723e594448bd4ac54c6b895a4647c47caa9715949d85c97a2a629e50c95a46126b293723e4ec2e4bd6943d1231861725e93b15443c3d8a38d716e47d2b13b3522244f88a5c49d5441b4b28c904dae2624a88b309b4948faaa4b511) (k 8 18 0x8930a1dc27c4c8bb38ca18a397f26257c57c5e93135d5d12313e2dcb28d12228793b26e1a92de624cf97f55c29cab8ce9a92aebf9850af1522620acb743450c718c92ae8eabe0bd02a2cccdaae6184b8b315e2144c8bb18a114548548af1c624638cb709f1ec114c355c30656caf92365d8f09d0b62bcaa92513172c2289b4454726e95827457a464ec2ae614498d748c3193b2a4a1a3e2ba5949c8618b30eeab85e8af12e2e44d84daaa2cd111392ae57ccb8a09ae2aeada1a0e29b91f45c55ca19852ca4345e8a190d1c6594ae9572225b8b295d22255d530b730c26c5487195318626c88945262bf8d70bd16e3146887198f06614c4d95709f17a61af657d9751c126ad8d70afaae1dc6ba568793b1832c624cc78972ae35c3445e8a707663cb193f0bb32e95a8e06b0c6b18e34ec61a3e18f2ae5946084732e628888af5546b8879392ae56c478d74342a51f45c87))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 ((Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 106), rootC1.2).2 (Nat.shiftLeft 1 148)) :=
(br 136
(br 143 (k 7 16 0xa310e38cbb4ac244608b90b9634a78590c122453d794e459c4a95d113504b8aaa18e8a82ac9d8790c24a83096725e5d43c97a22a2745385e8c30358832f4531c619579052488b30a70d62ec3c8af0ab2ccb91920872ec448c91552e662c3a8a54845d4418c9057294c709312e408b91663894908114e2c659d490ab28214a9798e2cc2f4978e3192495211fd51) (br 137 (k 6 12 0x554af92127e4e48d1b333654caf93f14152c9b24a2725049888d2b65bcc188b0bb2564949194f2726892109b14a2562be5c8b6aca4f8909232ca5b8989632e659cab8ab88326d3945ce3) (br 146 (k 7 16 0x29c978d728c618b313b25a51ca4a2a13e21c1852138c16e30c419673361c430c59ae610ea581e9152f5470872ce55cb48d754c62c418c71ae454b38b328e97aa23361ec6888316627c35caa8b313e55ca7aa628e979361ae29c4584e89f1ae29d151c631c1d4aa871159296a79570bd2f262cb988f1ae9f85d89d18e0bd2ec519ae978e35452312f28e29e51c5996e4c50f) (br 152 (k 7 13 0x12b19b4bcaa8a329643c48c9595512d2b62cd4b21e13e17228cb72461fc8784f85c8a32dc918910fe43d5529c97a8e14e3448789f1862bc48887a9621e2444d9467185b8958b32da17631c4987f57c6b8bd0c91765ba5e1ae3244e85b85b9724d89128d15) (br 113 (k 7 17 0xc59971862944b8871472be325671471862bd1d1664542741c55130a4e48e8378a713a524c107b2be21c288a30de55c0e48e8b2448318a312e1ac4a84a8a332453c259724f84f8812a2185210a512e1921f46092a8b84293b12e3048b9665b84a88927612a0e49084d0eaba88531a274608590da5046884a88b1722cc2cc8ba820ea90aba4548d) (br 138 (k 6 12 0x1cc538b70c61921dc5389f1662f4344598d726cad88d28c2ec2f45d9ae31cb385b87d2e235c91a8e4ec5b4b316318353c5d9532a22daaf8aba469c91d4bc18621c9f17662c5389112f14e4eca48911862ec2c93a2cd59) (k 8 18 0x296aa81ac8e92a2f42c2ae91d324b713f2be1acac92f31c2445789b10e2f4d71722cc3043a8870f220431c4f8254472e657c37b162f4890a31f408e1ec5785f1a2aa8579865ccc58e22822aa16e5197f1f48d0298c5a4272c9797f18e53c8d20c21c21c6888e1464bc28cb722e3e86b13e4d84889b1822e45786f17a45c438c735c27c8b93b2cd47147106344598d722e22e2545987713e5449b13906f13e30d5128e1171551ae45c8760ca995126d5d25aad84744083324614c3d949254458aa95f2469088714b0b65c81d45c9461f4890c71222e4b68d105f1122546389110e345552342746b8518d71723042d8332dc578c713e4d84393b13e62c5984f8912422e468aaa13e4d89d8530ea27c5e87d10e48c48c3e9821ccb72eca7)))))))
(br 139
(br 138
(k 7 13 0x3149590d4b4a493b12b28e55c469732924ecad10d2824eca489d89712d13655d2b3246b96e2f44e4a28d12a62dcaf10d1023444c89717a2b51f0c52be504ab9532b64ec314b885e9612dab48d12ae2ae34454c688c957d3917b2d29d95b4ac69cd085d1a25a4a28b327250425cad8af1562cd3b4dc204cb9312ca3445155727656c9694147d2f)
(br 113
(br 137 (k 7 14 0xa914a26c2be4fc3b93726c27e21c9b2ca23d190a53152d0771025141dca50ce274294aaac614a3788747c2b44ac6292315a295410951829c89c95f4fc4fc48c9f93a294a6af22aa2245289528a48c48c96a722b426c468952462a43a8b9a72bcaae16d2aea0931594b71160fe2aa4349896e13f57ccd8834642e43f8a51062a45d8ee2324ac9685496e20c4b4c92149f) (br 144 (k 7 15 0x16e2b4598ab12e0f6314a08975142b4559532822451d2625343143249f989584a69714642cc5589f15a5e4ad86285d4dc4a84fd5b29a8ca5a26e1cc4f86292d2d648d195245745688315623c4b8b33124b4a491929a4fc314a297f2d65248c94d4ed1f) (br 74 (k 8 17 0x2a620cbd9832be4ac9d847d392be5148c8b2a564ec8709d0812947b15703d8ee1a49115d1c49695f10211e4e8ad30c2346244dc648a92ae4657121a38881137272524ab88913a4ec549825b89b96b0ce25ca384b96e5985b851d2b2762cc8527c2042dc4d9823444dcbf9690ab152315191129d8388912be314528ad12e30c5b8a4aa65a4690a911257c5250d29a474bc85587d1669b8ca98928a244bc9651471922dd690248508714a204b691913630c1c4b712316e3245293e3b8558b32da1a230c690c32da464c089912e344608ee2051f11f18917147d3711f1523442a54d4644090d23575) (k 7 17 0x5284e84ea5a5953123a4642944689115a2a52b0aa8baa8a4c49c9474ad1f1311925142446493a1745048e9492945682e9653360ee5288915a2da7612e16c4294918226c5284b8a54344ac4495228a1049d88114a4345494923a4c44d8548b62c6b98ee5b84488f12225c4c90d1161dcc31392564b49d8c697921e2624ecbc98d2a4c91862b49f))))
(br 143 (br 98 (k 7 15 0x22651c9088683b8330eac191321c4e4919312263189083c85d242c19232263d83780ed370de0e20fc988a920c6b8c6152304a59410de919210a944cbb08728e2ecbe89d113294c712b2e62745281dc5cae65792e0ca1dc4bc4882ea4248cc91720f26042e8b924225632a6492a0951dc3898111e485972825289d30c4bc958548c351c528aa8f250452c8ca4244cb3) (k 8 16 0x5692b13a51c6484e8b3204869391b5132274598224d488f52cad90e176274578b344c52cc98b32265352f50417259464a8225648b2229a65c435396042cc3f8598c913a166318af0f617625c5790eb38a093910a3044e89189196b0964e8c92ec4b8438950ba5acb995e12a344619232ac27412c4ead64e4b352c21c2e88119255c1344ea9227658c4b8ad9412ae3786884713a64a9a272524a69574752f14929a1862acbb4851914a10e2f4a08d119225c558b916609e1acc19411669785d2421663249794724630651cb99235f42264dcb594929a58d2f27431c8992311e448be09e1fc4bd37096074a581188344c274af0be25c5aca5991272294b359c4dc558c712e274c192b0a48ab52d232e60ae2acb34eca9)) (br 98 (br 163 (k 7 17 0xb08b70be14c4d8911ae1ec918c303e26e624b286917a4e48691a4c420cb19530be35c4d8b359c30c5cc6b89b0832622f4c32a6b390e2b647451414aa095525a1e5752ae65d2b03890d1825987b1ae26d3752c48c5e9730ba5eccb8c313625a324d09890ca5844b5454c521) (k 8 18 0xde14b274bf8a52dc4b8254a58f625c5f4a492f0de4c43a8a51224d8608910ee29aa612222c5789912e1721746b30c21c4b8b18de1e422ca512a41857460a964c523131087ace4bc4e49f9412aa52486ac6319190af11e1bc1fd6b20c4ac2744686d17a264548b7052304aea96919ae197264348a91732d61361fcb72545289691921a3c96625e2f462cc28612aa5ccaf2be4b42745789693915e21497882b691907b17a0ea1f45e9721572a65acb31364c8b74c4504869310952625d89b05f31c9144c1bcb98c904b2944b49f92f28ab584d8af099136be8be8ba28a4b4ab9922942596b44c23c908648bd2ea4bcb584d8af2ea4bc6f44d530a0a5e4dc868a992f1525acb894144c5c4a090f4842aa4358f2420f2254aaad6294572cc11c2e8a294129422c4889d12a2244c8b913b28a4b4a517a9b8b330d5b)) (k 8 16 0x15d2f61748692b18627e2f2275311855048cb022ea59c57d2f11a464a58c896128230caa9312a69582a49788d2324ac6f2d6294af5941d46b9370b91922be584bf967192a296b17f4fc1945988f535190791122b44a89d09d0ee21c4fb5222658ca58a5175106294b590eb39369689b89b96b25e25e4dc95abe468a28d726254c20c3b86f44cb59372a4bd1212fe4bc2992b30664c618b193f282484958ad1868ca920470e621e4dc239668ca7611a4dc4acd72a626c598969932a64dc6b89b166b38c592d13659cad85a54121a5548e95325a31e2bc4e9650f2b0a561669b93b52c4b4868a90e22bc9c8d70bd25ab188d167106124e198654c8712d2921372452330620c618b348547)))))
(br 142
(br 138
(k 7 14 0x27c4b4af95720c4ec631451a217a5c4a4abe2923455728c5bc9699128a55c3145b9455c4a8ab21663244c8b718a16e564244ac8b7102b48d12be5e8a29592e2585570d12a29da5e2b25445b8a318a46c919c6286544246628814ac59c6298e2825987116717a4ec919433451f0931664e46889b28654c9686294517a3445d52316647ca328252537)
(br 143
(br 151 (k 7 15 0x5e44e43aa325442cd430bd0a18bd564a696f2ae464d10a32466841c943244254bb9472ae2e2a58618b331a2bd7d2de5155116d2866544c84d1666084483f246264619471592ae12e30d972440fca398262a920c51a25e54928e544304a88a89a2b188c94d4ed670d5ade48c20c5d8c762ca395719128663c0d66188751d6d2ce32e35ca396f2c659ca1ab218e28c5c4bb12328e52c6098aa285f4a38c55b4a296f0beae25bd5714309a315595252b) (br 179 (k 7 13 0x2b49597f08918e6287107b3063143f94625a4e44b86d10228c689c612a18aca8719464989594705f10651c328892f45989f92b16631c5d4b1b5643c1dca483b8e34fc63ad6a88959411825cc4356b464c316b27e3245c5790c90f612a60a8a4ac44844a92504a58608c7256628238c918a504958bd0c52822f4b98d125625c870bd3064ac4dcbd8c7302b18c62324dc3b89709652cbd84b94917a4fca318a498b32a53b) (br 186 (k 7 14 0xea5442245dc598c733aa8a762fe0a22442244897630c608b30bb9a2304a918ea38770c30ee5dc305474dc15cc786314e31c9ba468685d8c71522f4378630c712e23248ce31766180f8bb1231322eca951c5c4518224a315118c258750e2aa9634ed2b) (br 172 (k 8 15 0x528ad10a2246b89918e0e26182c6a18c71a2a38631c6438c793f10e61c638598c760c4acd09412a214e50c7189718f30c59ae65e5472ee08e30c338d714e918419191861a43887f14e38c25c6383515229c952ad7f0bb21a3445e8a70752922ec688bd5ec1bd2b04995a5cc2ed2b11229263c1d8c91fc244498e3315470850ea18c4a9371ae2f46495610e2644b94717a4acc31665185d8c10a33440fcc717a17a17a1ac719515049293729a8685d8c117a38c928c55242f4c18634ac28c4a8410e22bc598c918212b2545e8b33144e4d694d21a5ad5130c77) (k 8 16 0x28e4ec4897113f122a496313b122648811562b45c41dcc3434264489572c65e817c71992554449a22cc514b1a5604e21ca899731e25c5e8b32ae2560ee4b8b32aec181922f4d737e69c9b8e34fc38c4b8c62cc60c5e8b330cab1a72562fe539570ab34e21aab8d15ac2ae9597f27eb7895ac691860cd18a724a5353f0bd2f6554688b5aa2a49a71661665ed374ec26e5ccabaf663caa9950504598e35acb19553146882c8d129a50429cb68ab2a2bf9529f92b51d4b)))))
(br 113 (k 8 17 0x14b2b21bc2b99714e50c9f8289211763441f9430ea1822ccc551c5b82d85996e61cb39552f6314a193f1552ceaf8484b095f51d374ec5bca889d9834fc254608b316ea38a5a6ea48c39492965046099727e29c9d82042388310a2cc45889304648c51a2a3a5a24a554a49190791512823054b36e484b70c116e2b4b992129c4ac9d8a9a86494ac97f08915a294558930354344f8498a70f62044faa65b84c98aa38a98a72fe51c5fc52d0d5d4acabe2aa1e4959750632924ec5b8c54853748c524bc9511a21ec8692b1732763457514116e4e4a48932e64949d90e16e14ea192b12330229aa4a8e4ec1d4aa9714dd2146c51cb38ad14e28c9b87128a464908a38c51822cc9b9194b50f) (br 168 (br 93 (k 8 18 0x568790c229c21c3b8ad13e4880c4b71224bc4f95234428e30ca9a86554b095f1911a25e8618b72e257d7309513e21c18c64ad21dd7515309f34464a8a578a998b35e50c35ceaa962865cc92a7e57c2bd4752461c51857abe4bcd78b30ee4fd3b13b0b72922bc9294b2ea54c7d09215e5d4c4abe4fc3b85e85798a9784197727e152204a70a72bc27d3b50c4785192f24a50c478952562562565249797a50c8935d230a314e1dc598d70911ae928928b328a4bc932324ed0f) (k 8 17 0x2e654ca18a318e1ec688af16616628cb713616e2246885ba7624c57a460af4ac929812768d86898116e2cc4f92312a24c9093b43c25c5a5531325eca593f16e0ae5bca9aae29c21c5b93f12e55cb9a761662d86b44cac252420c3b8a9166379590652245b97a14a1ec2cc3193b0f6bd83c8714345f4b083b85710e1e85194e50c5c4b0a1a6949113b0fa1dc489925784bd6f32e1412f49d99751c6384496e16e5382dc57a561262bd190bd494d70b70912bc47847a7629d4348c26c3b9731262725ccaa89329250c950538771365cc9189324464a422be2f52f2768d81dc49a1a4ec8c92143cc5)) (br 93 (k 7 13 0xf60e4379522dc618a184310e20c4f84f96613e2f4c32bc50c2f4af8faa48a985eb6a2ce5b5434b457c9b8c328628627c2194e2cd3b0b98d74344e4a290d18e29217a50d5321a31ca71a29b8da92d13b0ea5b84187b17a31cc515295a462762cca6859893494418b08d14350f) (k 8 19 0x8692b19707b2769190f6345845187b13e43c9faf223643c3d91212654c4586911b0f6256a593b18446c958952764498204b48ca994312a6388d9532cc4ac58487941246c689192521abc8408851671842698211628c559125b89b89090d06e2252304d2423451b163236a492d1fc21c348c710a1d45b8af0830b748457a3628c9b15f25e5a46f4af85552ca289d9492aa2924bc9d9522aa5849693b3252112f18e29ca18b727654c2dcb330415254cc18831865245995e4b430cbd5044bc29d4b28a0572bc638a514e28a554a913b3252113b16e6084c8c71522f5410b09732f66246097d2da5049f9574ac564ab96114ea1a1a2c235d2513b17a5e4a49550b7a5631ca99495641d44c85f0fe24d2f4dd2309526e4ac62421c499370a21d49b3029092f2768d89289b921276b088943cc5))))))
(br 151
(br 138
(br 104 (k 7 16 0x970ee24c9d8c90932b625c4f94f1562ccb488326eb88d99631754dc2e46389317a8d9531063f83f93757c4e4b286310e2ca18d7b15710eaf8598b926e2ec4f8851021a443a562ac8d93625627c918b3b225dc2ec559372769285991316d2a2208594c49683493b26e544b493918f5b49292d32a5689b9672762ac4b9728c82f459b1e58c9d92d17947c4dd1313623e324c792328e1fc51d6359543) (br 89 (k 6 16 0x4dc468619592766286284f14624c89aa60b250c4088d2f45949591f09e51cc7047c57aa24dcc18ea286314a89612644c45da761134c49c9912c22565444b89f11a084628413225844caba5e8988c511b1fc5daa6504b9) (br 99 (k 7 19 0xea2ac439412ae4ec54c9725a2764f84b89315627cbd08718b2be4ecbb13e12d286358c32dc5593a26c1bc359130fe20c4d89312e2f4c518f1672f64c4c197126e25c43a3e55c2ed3b13b2744983f89d27c4d84488713654cab24435c4dc3992310630c4b893156ab855a3e28654d2d2766481c48327625c4f89b17a2ac99) (k 8 16 0xc322648c6b8324418792744c831176132204618b72156511215a2dc448750af2e420cc355c2ec4c45d8ee57d3b12526e306bc9611722644484916b1764c42888113228c2ed371fc20c46abe0fe2ec5193712d26e58ca8a3e26e28c4f86b0fe2ed231232d6a3a8611b1ac4396b06b1062ec9894614615c468c312e51cb91b3264898893142bc428a312e2a21b44b8852243496e1122e4c8851ac22c259cac93b57c4c8af9230acb225848d50c9889193129e26259c9b861a8e2c25652328c6e45849888328e5188511a25cb91120fa20c2c8989612e4ac9326282888108517627c892dd2b0b3ab21744092316e4dcbd84c89118a8994354cbd))))
(br 98
(br 150 (k 5 11 0x306464ac8b88511362743184d8972e451c879324ecb30b717651cb29232825849098e242584bd) (br 146 (k 8 14 0x5796708325ccd90f12644c8f86b8af0a595e438a227e44c25c5295d4ac2949b90f246a8890a3e3189092b0d69d84992327629e48d1f31c234278930ea4ec8985189b12e2bca397247c4acab93b2a4b31432a609c8f9131613529194f16124c15c4b891891a6e3b85f1062c651d1f2265182884112e2624984994f2fa594b09591e45c43085109310e4dc3b8da4883685306a3495206d2ba5f45941e9472c253d71244598b711a0ee594b094f0724b9720ba2ec498b7224bd) (br 162 (k 8 18 0x35c0bc63a46324b094321e10e16658cd993212c618c916e0c255c9d971584448988833042a4524378c326463a46169292c18c346d2b0b318e2ec578b710e324574a915f26c26c95a8253d130a92ce21c4e8af1632ec21c5b8a51062cc4e8af30c4845293b15e4b887a362820fa2245e8932865e4b0a7615e2f4598c755c30c8d921525370b90a92922561f4bd12621e4ac43c71292ca9325f4108c94c5510d72725c44c8c92923045748d967242324b8b2e0c317a5248daa20ba325310971862cc5eca88b35bc59d3b5042ec6146488730d4b1311ae2a4578a517631d234ac1861865289318e2ed5116723625c61a823048911b2260cc4c8a3296262544cb9772ae31d2353d1f0af3060d62dc6b8c3236484bd2e209aab84397116626c87a622e24c46b8b31232ec62ca5067224a7a3e2fa5649091f4dd47) (k 8 18 0x618a92b22dc51ca08630e6564a7a92122504438970b729e5795f17a56d3b0d72c616635cada9e1661525045994721431c5b8b35245ea5629258c9da6e8d8a49a715231c418a7a8e5bc54cb79b533a33a52541182b295712b2a25bc4acca8770b71aea89765ad3114112b2be1fcd0893132a48a50890ea295472ae9ba4627656ca59512ae26e16e9597a2762765853126e9c8498852862f4d094731e90a1e262544dd9a31664dc9086ba3652c6346b95128213b504592c6272208599821c4648b395116b1aeac99548418e21c910e23046552119232b0a0af2862cc618c729431c5997618615e25c388bb18e2f48715713d7d0950362f461a9614a2a463a46958504a88c104b2461bc6b8974aca917a10e234c72244c4b188d29217a13c4188d0e2be8988c712a56452a46a7a3e2b659457c31c4991b2faad8c28a315e2cd1f5042dc9591f4c513))))
(br 143 (br 140 (k 7 13 0x3f15a2724c828887132648c118319708eab8bb0a326e21cacace688b28d713a50cb88ad1a25045da922b65c431cbb2b235cb794b2a290863c5c8b32722ec58c9bace524d10491822aca198e1765c4a19792965acaca429692b) (br 161 (k 7 15 0xc294f10e51c53cbb0ab0d713c2acb92241d4bc9bb0e2244a8834a9e6549698531c2acba9470bb17b0a628c8718e2ad713445ac918bb146132504408351466147f0c12e21ae5c45e8c10cac2891951172569522cc638a392316668a9229a53c968b32f616631d370d752c5ec598a094d2e2325853221922ecb5a9e26e688fe9084ec918631ae5ecbb14a2dea48a5a422464ecb88c75152b) (br 150 (k 0 0 0x0) (br 182 (k 8 14 0xcb96b1022d6638411664c45ac988e20ca254438a317214658ca78b59595249588717c504b588d9632562cc5f25c504c18a30a321c5cace5485e83a995047132324c71662a4152638b3734ad052cc30632de91976958d48488c131c60cb8a569c94f23428c6189313a1fc988a586089304954459ca91465e85488134e1fcb884b21c5597613a2cc61cbb2961462ec388a90c6918408c12ce1662a551524aeb2e126282ae8a344d45151282113505a72ca53c2e45d8a35254d) (br 168 (k 8 19 0x2ca344d49950919526852b12b163256a78ac87f1a2c297915b4dc344c89312f291a7232e614a78239912ce53d470d730a345a91a308e1cca7ae24ad2117731a20c438c71ae2045999325627221c6392b1aeb28518b918e4ac5989d25cb389b98d16b48cad94b1fd491672b616f2eead9676cc9189d86392164c9194a5ad410a796546ca396314714928e5bc8714730d2b1b31a253cbc893292ab8b393b1761a2b18c98bd2b258daf0d155d370bd2923445587f48c59c46db324612b4ec91976a0a8a32631c378ab1862cc654acac60a26846499b1952caa396352c2f49b96f29269ccaa46928ab9932c6594296cb8992b66146884c4c714a3422bcb195b34452d97244a0aba1866143584723664ca09872c6b38c2852a8259cc394b4854d) (k 7 16 0xa49590b31062acc191310e48cacade58c35c9589bac6a294f0a59375c4b19390bd176505452569d86b8832464dca5a4a13a24ca795927658c5c4a7889923564b1a4acd890931282684928c38c720c28c9c8af12649444c4721d67)))))) (k 8 15 0x5e8871ae5049f8ae8ac97d2f4969430bd12d0cc428936bc8317d2d220c9686093f2b25c44b4af0de8cb361ae64ca6abe28620c5e8a98ee29a4849694b5dc1312b45997a484969ae25a50ca9a6e4ed0f292152464a98c327657cb6a5615e52caf8a595f26e2dd49137276a282dd4928a2f4d785e9a129269d4b26e928578c92b260d191191490d69295316511a63d4f15e262244af88314629626253c5197a54cafa9216e1bc5c98710657a562925143a8ab24a53449a6e17a27c6386b05e9ae31c41a56a1a4628630a4acaf93115a6b8b326e2ca54c9b8b324c4c49b94316657d3b43d5118716e30ca994b2864dc2dc549490ea63d2109306baf64fc831311ae1d44fa56918968b343d47))))
(br 144
(br 113 (k 8 20 0x1d48c9130899191d4868868750de24c5589f0fa2e456af252455486aa2314b70af0a92aa8685589f1728c94e4ac32e30457a865441d4308c926213e18c4a87f29a2ad4332e544b718aa78558b7152302504acaba14e2dd4d1410a763d0d14d14e1d45ba624ac5041d4aa9534c4932922ea5241a21ed2b574a2a761791922b45c96e968c793b15230cc551c31454a1e0af0c968c95aa250c24c618b73142b4538c6af2604a38ea28e4ec3a8458a91533124a8b915abc8930fa4c4ab0548c9254568a3926276524ab51410a2554955537) (br 163 (k 8 15 0xa695113b2445785797211627c9682ad43304488fe0c2544458a31550b94b4ce93b2926096e068aa24fcaa98d534a489d8bd2f2575812a418e2dcbd95325a554d712d29235ca996150c1a22bc9694e2a231ab08652f66ba1a18e2f657c2f4328ad31cd74dc35c4186b8a72dca492d17a2aa1248d1529597627e1462e46488322c638a915d312514868c71524b45105ca1a31c4a95d0c90f22e52d1d42343a9a128226e518490152a4538b91312b2a28b094f5749697a14514e959314ecc5) (k 8 17 0x1a22a4cd9532f663c4dc932561dc35c5188d2863442499d2f450cba97721e4fcafa7612a4ac8c8491a21f54919d2564c4a489594f2be2561c9522ee66ca986b8ab5f46498921e53d612d61245ccd792b2de43ca4a86ae89b8a994f31e584b793f2bc63c1e9a515e286ba97a5250d14f34e5dca193f1264dc4fcafa92aa89f89f91965c4fc57a864ed4d0d71525cc6481d48f66c1dc638a71732bcaf8b097a958a193731e988b09431ae2e54907b2b211e24c4190f1ae5cc71095a7657c499922f45ca8a1412bc528a72be2be2f4634afae643ca91725250d12b2864dca0973554c5)))
(br 137
(k 8 18 0x55cae92b1392ba9f8a795713f24ac892257c2bc638b72be2be54c63ae64653109913e49427c6b8b5a6e5bca7a8657c2b42f8991221dd5308f16e2744f84f92d0ee24c4e891132ae98e2862c26944c96d18a58d4f2de122265372be8684e9831762446295f4ac31c8c8bd3451529a262344af9531262b45c8950548ee24caf0851262b57718a61c338bb1410932245c84989f2ae594a918a1522ec6087543457c8a8989975944f8caaae9596e18a1bc5d8b72569b9c629a2b44c4c79460ee578628bb1c6306305250a697f1125ed411825ea7e302504449150910e35042f444a6e5485e9652965acab9253143052d0890c6a1a1a17660ca19a204e274528990ea18a1d4398ad18ca188331d1f)
(br 81
(br 138 (k 7 13 0x4f8ab0c647c47d4314913754455aea2442a2af98a26e29c991411022b420c538a62acc188694708250c9b932244bd10d18a2645e84cb062746488691f17a4085e8c213217a2644e8af54430ac20c523e2143b9ae48a560ee18cd1) (br 143 (k 8 19 0x4fc8692b10d2564fca715d21a4ad4713a15a35c524408d7574aa90d1492aa204a29430ae35c86b1e28e514548632321721d4d70bd09a554a74ad7509521a2f42f4a690d24a48ab22ca5ac524b29452321543c90d5d4274612b213218c9588d0991562344284953f5dca91472562acbd2459116d2325345c80e8ab15a5657d17652c535512761ae2ec9d9773522b4a693f2ae27e8c94b5242ec379474ac534bf8a72ae51c61830cab56418c9f8a714725629431891315834342b29b83f8aca6e4acab8ee29cbd50452c204b924a5645d8a71410a1a76494409765354907f2ae4dc538ca8ab12a4b45d53714e5d8af18686b0231e12229a54a9246435c5c8631524652b0d728e4ac8ca96988a898f2762ec378b915626e23c538572344ec9b8c61262e45d90d464d1) (br 163 (k 7 13 0x2ea5e95f2924b45484292b07e5cc9693f20c4994f07f27e24c969ae14533e5043cafe17a2dca585baa2cb84a9452b29b84a9511512bca187f20ca785f16126215e24c951322be549ae6284acb90991522540dc5d8fe5e92d10d17a17a5484a932628af0951ae1fc29860c8b2f64fc9597213a254549125b89b97324a1043e8a789526e2f4b71222bc6286524ca7) (k 8 17 0x14f2324c48784f9550d62564fca7a76a49a1106534022344a716e5e8a793f2aa2926b92626e6acaa95327e53c6b98314e1d42449888b21a6549ba9230656460c5391604e14ca291930629c9f9529d88c98730635c2550d14e578929192620aa2243c891434930868b74ac4e45da6e1521e4309256542e454a825642b2434ab9254aca18531064897a21a2c2564a5a5653c498b093b12252cac88f2ee3b85544ca5624c4893f286538a099726255c184a08c92ec5d45c90d2625046b17a29cb70792c2244ca89906b14e2e4448da21a4c43a92d1322bc4992a21e57c4c4af93f1921e4932a4d7594c5))))
(br 165 (br 53 (k 7 16 0xb292d0b729a57ca889313e6b85395150c4b4a18631868f83b8c292d47c4f94318131618ca1aba5e85b8b0983282514aa99563c2c2514bd1325056525a232594ae838d7f32a96abe43c2dc29caa99716e6289895f16e71aae15e2a45e85496f2ec6186347d2b13121a4b4499190c615255c5392d0a92a23d8634ac4eca68bd1762bc4785e8af24c31a3e50cd10d72565f454471b2a5fc24c464499ae50cbf99747c35c958bd55d49) (k 8 18 0x1392761824c4c529a55c554ab92b2a243ce31570c314e2b93f47c4b48f85ba8623e6b9190c610619c4e8750c650d2b0a6a1a4c43192b18421e959311ae17635c578c347c7765457ca69431a246413e2dd771062ac2aca72aec189593f276b788c8a92924fc6892b37e18c6199730e55d1f0c50f627c3387f51d7f04c8e318a18d2b2762ea314a294d28e9c9190812ea46436a1a468a393110f0f62dca38634ad530750552ea5e94d27657c4b4aa94329255ca992b1612a24ac4992d2ae2bd0d38c2dc1489517a30cc50c515a4344f8e312d4ad4714715e11e3d8632ae2924fcc347c55c8f94734479)) (br 74 (br 186 (k 8 17 0x6311638c538b70d737219c4093706347d0d09118a2ba61486ac20ce1bd314ac1e4318c52f4434aa92b29216e6a4bb9d7232634a29892b2a790f1312aa514868bb95752431c324b72ee256515570991ae87aca628638710c113b31c5e9515242a4578630af09c37a562e64649592d4351f03c9551a132a9b90f0af47cc1a56434e31dc2ec718718c61c447c18aa25543c8811472a25855d161102304aaa1a4689596110d2ae524a2aa21762dc5e8489560f22444c8ab0ea6ba8e147292534a88990ee8689b94714e1d52b38d53) (k 8 16 0x30446454b062f43f90d2c21c6b28608d11d424c9687f274434959193142048f96528e4acb68bd2baa88304a70ce15e584b725a2564347187112b2a54703d8911a2548a70af3023451947c1ae1bc9118629c5b9a10b727e6098a0de18c8c8b70c11a214ebc87215a38c958d12323a84893a1824acc50d57f12b12b2ae43c9f88f1892ae30c4c90f434e329e1762f46b86315e15e618548d118235c478d994e2bc318ae17abb86f47c4342f4b290d544b09b512b04928a525730a91acc1232628ee0922aa5e5470a93228f8c50a9544574958c52c2176689514e40c62652b29a314b6a324348d09915250c558bb05b95669ca787f0a711a2a49938c2a4389952922445e98a28a5e4b690d54553)) (k 7 15 0x1765248a8548c713a1fc3b8d717647cad10d25650c4589918627c0fc4c8c3464830c715a1d438c9922a4348f0ab8c549422c6189f2921fc62a2a27e86871862a1a4ec9c88d2aa495610c50c50624549589954c27c319370ee31caf89914a8693f5445254d24418c5851523e5542bc8a89f14a2dc5da1a4fca992d1c415e57ca68ad4dc1a441a8e2724b4c90649392565488b0ea224a38ad10627cc709f2f4d1))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 100), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).1 (Nat.shiftLeft 1 139), (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 100), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).2) :=
(br 138
(br 143 (k 6 12 0xab96926e978568e325eac84e8aead625456a7a15928a55c4391627438c4e83f887254bb1322f41869786311659ca0972628ab) (br 155 (k 7 15 0xd095f1223425dc5d4bfb1230c30d5528e56cafa8215a2145ecd696d3422acc284589b17357d412844885b8c52f45d0f208513a2b48e85d1424d9a23022ac5b9692ba4b49888d0ab1ad0ba5b88d5c426c468b7474474204489312e2274469762f4574b89312dd671811862f4468c516e9e8a125456ca08568ee17625c578b397118a4d8568af0ae65aa609d1764e4558971a226c9358c6246c9970fe2e44b8ad15e4b4958cb30d2f) (br 152 (k 8 16 0x51c5c4b695f16ea99450c51962f44d8628bd16ebd95f50438caf84d97664c399631060b4a297d15e2f49f0959471ae5b83889110a5f48d98a31a604d689f1862bea08c515b27630ccb96d18a6b4af8d6ae8c48c50d620c2dcd71965e84787185783f88515e2b45d10ea982bd5327c9b3453d0bb18a2dca28c98c728a4f49f0ad0ee32c628b70cb15f2ec628bd1562dc2ec2ed2b2ce5cc5e8cb4453d11ea98ba87f2e632cc32540cc3f9630aa64c388c50c512e1bc7710615d2ae5a4c39631069593635c1ccb48c332d2f) (k 8 19 0x1574bc8d8b38c597f11e654d08a12825755f15d2feb686256d16b2dcadaae4ec6289c98112a2149da3a2b68d9c62364741b2ad96925a5048da5e6b8578bb12f17656d7b15b11e1dca289d0832ec5e98a6584e8af23a54c5c8d72522fa59c6ba7a15e5c44a8bb4e4365450d91422e42e4b39532f43165e8b931c2844a91d25e54ca38832ec618d71592ce474948d709515e5c45e91109a55d391c654c27ccf8af09a15a2859123a35d3d2355f12f2a65544a8ba8662aa30c2395303508e54c5d8662740d4b94447045c90218625c25c468ba2f42045e90e35a61430c3698e2044e80889d444951632224ec9e8774bca10952362e44388515e2344e88b0e66b96e0de564578a127a4bc1a497a725145b4ba95f2723445b4254b710a564658ad0b7222b388e0de344438408e650aa61422dc8d8ad1725156308323a1cd7326c13aac84d25210e2f42489d13927aac9951724a5811220ae275713152b))))
(br 98
(br 142
(k 7 16 0x7f25a4a8b710a264578478651de272194278472c69b92b2a42f4a294726e58c619851c63091914713d10e9d92f31e0a917652ccb2544dcbd2ae2c226c5eb2248871959065a561ad4b26e0ca23c418c314b2ae32c870ba2a6c6a7aa08a59c52a65545ec3789731a43c238bd0cb52c1e95f28e2e652d3b28ab08a38659472521642098606215c208208910b2294cb24c32ce34dd21)
(br 150 (k 7 14 0x25cb70b71862542149b1161244b8ea12a1c44508f116274255a528212a5d94a1765e82987f25e1e43e89912a25e1e43e8990e3226264457144bc1888b22621c2844d83111e4a9412944a45d9371264c4bd4e426e23c9488725c1849093b22c4e9410c3306504ce8ce8833061ac772bc1d44284d89d1424a9761425e9962422e44acaf16e16d504ba8a10d6584909311dc30c2dc529771dca992a2f523) (br 158 (br 156 (k 8 16 0x5d88d17a2e45488988f2e624c6195323638ca109517a23eae9451735d412a5e89b15248b4225e6e4348751452365ea6208f15238d751534c4abb02296694ab9451570d257ca294b5dcc186b98119655ca2aa623e55d2f04b8ef28e8d8830d716e094d2972262a297a30c2e44b86f1262dc5e8479522ea684916645cccc9452ae52c5541aca116e5145294b645855f4554be94525e2ae38c528750e314a2a49168455c47ac22f423c3698d605590bd1960f45483a8bd196d08368c36044bcae8bd58529) (br 176 (k 7 18 0xc185324ca98e309327646c718492b2b989496b1c62faaa959604ab85282113a35c4c4850a510a3484dc7188f142428570e21146b15713625c41a5e1b21244e86525e1dc0a89114a21c42aba1422745043c86f0d22ae97952368488a110a30c52a420de24c5d95909230c4292a14a2842497a658aa97d0be99631854d7d38c55483045895284ad8cb2fa619591552824dc4a92108f236a98909c69d8af8ef25626c9d95b55c47) (br 186 (k 8 15 0x910572bc5b8658971363a8488af2345082889b1450ca5487912f1869884a85d91e4bc5e8a91c6508ba25e1945485492b1c6c088d92f1861d4a286d4c47109b15238cae94b2ae1ab2de9b91330646c0b46591b10e20ca91c61c65b8bd17c52cab87126246c51c8d9911c61885088532c9325ea085049123214438c4994225e554a2a620de2145086911e0ae24caf1ab302284d709128208b10623435913284d4a56645991b459ca98a116e514899372f57d) (k 8 15 0x47c4691b08d164978a912a25e2e48c89524465c9785d09d1c6ac8910ae185a115332a5acaa97d4c4332aa95930a1b24ed1b05d8a932cd3aba52d4115d2da30c24d412769083c97d25e142458509522542dc4997a22628460ca9ad62262847196e35c4d88e242284244508548da6157d08b1763a83297a6585b87f0af12a4d85b8631221fc4588f12e2ae4d85711c4844c4909762845e99624838cbb0922e44588d8932bc5487188b0988a12dc3f92e1425488e08a2ec25e1e57d05a5485d92a658e223e52c4ad571ad4bc8d84691b2a63926952f64415212a2a4855541285c8850be47c478e3695810a116e25c1c65146925e5485c87910a5e830c8f2553109b11e38cc28418c32e62b651cc2ade2f51b296a08c094b16d38a615412365152117589)))) (br 174 (k 8 18 0x26e5149d95706250455d2332232cba9190b396f30232c4c92338c8d8b0865a9648cb895951455c55d59246505290a925246c32a7225628238d6d2e62722764ac50a8ab389496b52d1f0b08e313a48a321862649ca624386588f8d712c5783591a2322bc468a515c32c9d0a91422e447caf1ae26c11c870d6306ab8cb20c2769b8473224e465855c8f91952c1d89e21c21c1ad572764dcef30c4dc4a4af8ef256d59392ae2be2b69590ea9a5e0926240f937236234a995525608a51c8f92f11a045712c216e6447195912f19113aac9422f5450a94649892a17a0ca235811b248cb987189b1262f4549231962b62bc4d89e17a4a90a2462dca38bd05088d186c08a53422f5291475644912f2828c8718c31962a44bc618928f84ec754c521) (br 170 (k 8 16 0x2464e49b8a906d1522ae56c9d25246c1c43693912b1c654a3e43855ca39375844dd392ea59cc89810c2244790a50ae2ec5b8948af2b655d2b11f27214cb795b2a64ad730949524da261522fe26cba8bf939252a9a26988ac8af2a65fcb08508932c230ccb1832de5149b9290a914a658a99375ac5057544c5fcb0a6212e5ac658af1868fa42137242528b72564c48d89d1892264849b93b28a2364ac9d94556c4c54754c2ee3b91f15c5841b5212e20c43c93923495) (k 8 16 0xb089c9b12c65c5372ae46418638c94b0a55cdc89b0a517a5c45485e9428f8a595b082152b085146430d3121c2e4528af13615c56d410b718d1dc5c8a530c26c718b71722a51923e2da98a4218615c5dc8785a1765c49885d91b11e618718ae2e84b8bb0fe26ebb94a2f455c5e8d90625c42846d234951632464fcab8aba526342ec6c957126ad8719573125c4b68b947c2ec5b8612822620cc1886d2fa2f4528b70b70ca274595fc690af2ae26c3bd2123e66c4a8bd235131971634dc989130b91295046149bae22ae98a5626c4ad614bc4ac988b385e96725e9898328e26295aae4ed53))))))
(br 82
(br 119 (k 8 16 0x43c54c3c8c32d69b91313e0fa284578652c214258c9b12144c514da9554ac2841e5611552225752b15925e284908c34dd290ac8954ad470951261dc9d97d1b72e44745c9a92fa12a2caf226c19c3f89b1062e5674f4bb11b28a5d49689b15a0d22149d91123cb388e891236164165370fa0fa958a12541bc4b85488e2e24dc590fa3c8958a91564385684a87910a9691109b0ee20cbb2e6899c60de1fc3b87d09328446c569532265e424c8f0fa4ac5095e28a4bc948790951c61dc56a7a23c9f08f12a28221c8e82c92f5e490a7a559b214544c9789923a31638c3891d28a6744c92a07a4747916b10e38cb192f041a422542143c87f26e7198623a44cbb1132e615c558bb26e578ba2d658c978ad89d96338cc311d2425d91311c474b18b19c615625e8e97644c24c9b8ab2bd7b47c2bc4985493e26c3989697d122534c28a91e49d) (k 8 17 0xd11161dc9488328e2821743188f1061e41e48993e47c1a49e89526e1e43e98e2ace30931c621c074c717a1dc9589f1fc27a4192b1c61f44a83f90e2140ab47c8312a2a83e8612824849ba8e5d88f85113220ca087927423c659412ae444508508ab23a10e1e450926948a397630268c5599d2c65cd371752e62649e8ad44c1bc4f81b0c651d2b0791c64dc8993a4d825d130cb1361d447a6e12a1fc618a28c32ba222ad9574a4b58b094128e8e8aa87d14225488894981222468cb15928254a562e659caa8cb1525041643e8a10ea2449513d0c2244794dc2a44d92d22212667cb994115a65a267189789525a474aa8a981f9c651c38caea5a56c498af17a2ba284cb1869e851c61a5a32c548af17a9b85e98f44cbb0a09521fc4d8cb11113e2442c8f24e84b87d15a2bc4784445687d23a9594527c2b46189e97920c5584a91e3f8cb3655f))
(br 186
(br 108 (k 8 18 0x9892309517a1ac5d8a14dc2f45d8650ea30d2b08135c20c478ad11d1c6254164284954f49f14d28a5786188711624c478d715a0ea46c9588f2bc10225435a564fabe4684794b24208f23abc8654f4988a992f2422a69e93135c4bc498978952acbb0e316d2c22b45e9112ba4ec9889d94723a5055925e9594b0718ba17a3c8b38e32426042342acbd082175110e3534954f49f14d2564b49891307d5144f95e778488534e32c223c950239020c44f891121122418a693d0ca4c4951ae5584a9451ae23c4849193e24256c399311ae48cab07f0422146913d1ae1ae5591d28a3895a14b14b2de4854d25a3a96115657a320ee1c6284ad0811c64f8ab0909261a42687f14229a474a09452424f8990990762851b28e11a24c8e83887d27c3b89938c0f2959472f238c8991920448450956428a3887222464bc9310a118651c9892f5348992d1d4b7) (br 113 (br 38 (k 6 11 0x8c9810b7152b988da76186ab83c89312e30c5ba222325fcaf90f2aea685b8c1474574368a91941b42c8ad0f226e46b1a11a3446589b1de14231c499824640da4c4690ee1f44d89911a5b830c5b863a7a5093b2ec75) (br 58 (k 7 14 0x25a4acc79572762849883686186d2849d98e25a4c4a099612d57c9889089311e4f4a113227a0dc3188f262264c71966091909709705930a4dc4c85312a25d55284062264c10aa4ac4289b88524655c95a261e48d0358372d65089b0fa1dc48cac94d254692dc484198c30692dc2a83191110a3bc4a8c710e16e284438d226e469365d82624d8b7232908479311061221a48c89322c4d82b9a22853d09b2321263bc888a11322dc6d254ab) (k 8 17 0x2be54ca386d28a4e48e89d8651825149696d14d2c230519254888ab85d93927c4dd5311a8985b847a7655c508a289088f1224c4396542e8790bb32a175110cc9191b4af8b99810424ec8d92b28a5484ec509762765ccad34454c618b733eabafa2222e6304618ab0ee27c889224ecb695753406c3989b16e4ec65a3a2421fc608d093b2aea2967145032174478a10a12ce4ac2d654da8398bb13e2b43c8a90ba55c8d0c10b713eca8ab0ba888a39830bb1564653b1968e8ab859534952821572acc08cb176262312b9952444244568c10a9164644ae9811acab91125455d451953d))) (k 8 15 0x13631cb08b090a54caa88892d2aa4c4c689a2aa24c3b92d2562224b49b0930ae23224c419132624795e142254478832ac7528a0952ba5f46194232c1fc498cb15d1de44c359369b89893b23a5f54514515e1d45719710624c8987908d0b23445086f1363a94513b1522849523c2a44d8488a116e3a94531c0fc358898c3126136398c711e1d5812621962ce30c4f97f0d6bc9314ec6509d8b72543284891e20c09e24c6191e9b9569e8554359792ce3453d30654c194409361561d49e8af0d630c5084894115e1949b2469b8d086188331618c329672622853d4ad47)))
(br 170
(br 143 (k 7 18 0x2264848e97622c60c909132e622caf14136a5c4bc95a254304478950c21e4429211212845c8389210992e4489911fc4984988727650461959242126ad963296558d712b156474898b92ec252898c314b2b64ac8997660caf1132f64e9de32e48cb997d1a21dcd488993f38c23c6b8bb0c112248456cbb1ae4189910a13a514af2344dc5592913a25638c2ec55b6e2a88989d515411632ce4ec6387f08e174658bb474a9) (br 113 (k 8 17 0x2144c8951b511a3a8968752b65bca38cb0f2ac92912b2a65149c8968adaa62356723a4a4a0a6e28a27c2689d2822da5e4b791a13e1325e5572d654cb72be13631c9c89f09b31aa28851451825ec5d99654c2dd114a455ca0911272958469414dc3bcad89b1160cc2b89f97128a4fa5a8984d98d0ea30c7796f28e2645c49b96b2be54c888948b9952ad8ab96d31ab7a26988a092327e36a4a4a289b5ec7784694123a9b83a97128e98a4212a46c5cc8d85655c1fc5588528a2548323a2ba3444a83c89112a4f91d2822f25fcb584a92b444b78b397f5cca28fe2ae6646893f28a2544991d26e5cc8d57c2aca397325a4dc31a254379471724f88d1b42b64ad2d0c3156ab97357c24c5d91b2e62ac830559a92829d877474ef181156156ab97327610a5dc9da8a2e65349d9571964a9412a454cc58c311157c8e88884107512a1e4988a957c8e8462f65bcaf8ef0eea08852dd3d) (br 148 (k 7 15 0x18215c6388508f15e2a49b0b713e505850198af156114750b70ea30d5728a1ae3bd2d4f4584579112a62a69e8c34c4305370a10ea30ccb0b1a823bca69450a99524d8a0b0a13632c61454a260761bc89977196358791572c2a08a68d125a444658ea5153d15b1864dc63c8996e17d16e4f9dea58b692d5649d12b2622262ba1544f0724c4b68919632da2be5b55318695a224dc664278c1942226af868ada9681e43e93e4745f4a932cbb) (k 8 15 0x54cc49372364c451c578cb2be4ecac96f2fa13e2dc3a84d8c12551107310630d1b4ac234b99893062564eca68cb2be6197755c5344d8ef3124444a8cb13e488164872261361cc20c238c32be3595719644c7550424258ca08c34c4c194b14129a6ecbf985312898a5a562822dc9c86194d2822bc419422be574778a08c3226988bd95f1a54e4a5a568881994113e47460c4a9526594501195b2261d49b14b256778579a92dd2d085126306548b70b715252d1d4ed3d12129620c4adb30c727647431d2b60c5fc499373562bc8e85acb095e474ef54c4dd2351cbb))))
(br 162 (br 108 (k 8 17 0xbd12e4a48991f26e4844f49b91f2ec4ac4f98625e084c48610e2584af0e30ad1ae9b8b09214f427a23cb19234dc6b8feaf8388d72565045093723e2964849b9612624bca98498610e24c44ea7a5589e850a424bc4ac9f30413eb583e8ab4a4bd22625657c209772a64bc4989595924211e9e94b27c254978a12acbb09d12654c8985748d17a1f44e8ca579de2ee3044e99b11613aa091d1132426b88f11a2c623c9f04092112aa589d07123a2744a9314f4ab0cb13b29a4a89e8952acbb1610fa1c44e95e8c8388ad1424844849884089f25697ade51c2849085d13a2be4c44e8715f4ac91d4f444c5087d1c610226e90a3a10e0fa949471c64c90a13a2b42f4458ab15a2742f4a997f62c411372526143e9131c6af8569211561f51d154b7) (br 78 (k 8 18 0x1370d147c948398d725a47c65a5e38c4a456c47a7652c5647189f1a220d2b0ca9e88c98f045246234778a595f1de26c499832b6505571412f657c2bc9b32c5b44d98516e96a5230a6e4cd8be95b0825354104154c4ac8d38c4c4654948c130a9688d4f42e25e45045693d5b4a91de8fa262324f45fca38e355c468778d71962b93b23e25e4f4ac92b0de5786593226244c9d8898ef2361061f4688a10825652b17d32a989c630a5e44b8d12564c477a5225a4c54703691a15c3b99547c5511923e4c4be88d2ba11f2968c87f136234411a12fa4c53d1948715b1c623e9e860c8faae4ed5911f5c44ec27aabab22aeb891f65459cab9592964b49794726219648d1f53495) (br 113 (k 8 17 0x1522ec3045d8b71522b4584c896d23e344be85930a2a8a98a91951312d23e0ec37953484674b08b911a2b66dc8ea6e47c2dc54ca91722351306521c4cb1a12e26c4f8b90b72faa988d23e1825344a85689f4756711d08d2a6898c2bc9590d12322544297d2b24ac5ec8c8bcb1210413eb388f2a64651d2b29d8b695d27255c8ca3e182254e2931242332b080a8491821744aab296a7a0b75b42355f2fa5046e58d19d3225c4bc9411364accb15f2da2dd2d15747c58c9595b226ac83293118247c9688d4f463cce91f48529) (k 8 13 0x194344af15231c559690484af12e284ef1562a4485191842a44754b2324ed3d07715254c909412b630a8f8c791f33a5ac304345692a697a6227223e608a14f52913131e18e1ac318952ce5646b86b95b296c18a584096318c5648f17225c9489e9566185095948d1f1fc4dc9d8778931a22ac4a8a923a8f85c94b306a38968a993f44cbc8908934dc9584993925e03a48c899522e4558958a911a50a3e23e2bc5589310621c4d92b51c61163246504c29532b614244c918bf9962c648d8f4ac22630cef09311a578ab1528f86195316f2c648c9595b23e54d134c5290af15626c5c88f16e19631c688bd2842dcb082b88f30495060ace18654c8f08f19650a764e42844997b22652d1f4f4bb)))) (br 74 (br 194 (k 8 15 0x2ae4b49d8cb0113225e49c9211825b8a993f2b64ec498592ac1a45588328431c2d94b2a611c4ec7792d2be4448f1360b22dcab1425d8d709b0c30da1ac3496e16e1a4a11192b224c2c87d1425583c89111925a5585b9425d8ea2d226ca99832265644ac9b8428c1464e308f1ae4ac4985910a3443049112b302214a685b8fe1cc659429e93a12625c6b97f156444574ab88325e2ba9d94b0d12b53d13a36e18d484c08d136e07cab1328ca3e32252cb091b2b248c9094d0bb4dc618438910632c65351f1421534f4a591f35c2849593b2ec4acb89612b25349093e778534e311e29a07cab464d9) (k 8 17 0x27e4ec9591126256ca38ac9b2274604605b71b260c2ec6c95f2da90860537306083604c5afe5849daba26e4ed4b1732968f8558a912638c8f8958e36dcc1aae0ae30cb98bd1b220d1b15d2366dc5d8b70bd1362dc3f93e5dc1943f91b2da56ca597730d1115d302624ab8d70bd0624ec5fcb78fe30d3708ca7e55d1f5653d0d908d1422751f28e22651c8d94b1472d654ca5865584d098114b08e32d1f13a9e85495f36e43c8d8a395b2ba5d85e8ad15632c619193648fa6236e57cb09a11a12c28c9812629b93b5341a22ac9f26e69c658ce94d22217a60c41888a56a38908a10ba3044e9114f4bb12b14244ca68ab26e26e5347f0a10c10ea2e9232dc4d89e8c129a8c9c62762acc59312965dc4f498aa6534534534e31fc2ad193644f44e97726e18e2ad1924632d1f4b416e2ac2e89f1961960f4bb2ae1de5b51f4f51d)) (br 143 (k 6 10 0xe32525e42b45594b4f48e92d29a29a38c55d911a24745d11d30658ca092f22635c470c31061f4474408719061f491132246156498c1132578a0847186204608ab27519) (k 8 17 0x12b4dc8c89092f12d464b187f2a625a9b93b53420d5d04393624c2c8bd08f08e4f8b71561865088c89b34e32c44c5b982116508ef1a24ea7a11b2aebe94d0be6044ec8e8d62222dc7911d2a62ce46c9597923a164508d14f48712b2ae48c9dab226e584ac98327e29a4fc9d91d4f5210a696d26e9691125648448495a7a899c61c63045b8559ae0d73bd210d72825a49f9671c630cada3632c0a12dcbc8ef0e29e87915d2d6474b693f296564ad8ef2c290a6e14252c4b87187f22246c7794b1743ca5616e12235cbc95625c4ea3213a899b237a674bd94119656448d210ef33a30c968cb52c2dc4d91d0a15fd3d1412965e426c5e97f2da2dcb1a9a4f51309713629632c278d92221b26044bc9f1169e94225e4dc3591d2da44c7d4ad29)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 100), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1 (Nat.shiftLeft 1 100), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2).2 (Nat.shiftLeft 1 139)) :=
(br 136
(br 119
(br 143 (k 8 15 0x2c656c5344a8b909d52d572ce2422549596331e6382186113a2bc870e312a13a52c2f8a52844f44e9722422944e93d172638bd0932422845c89d2965d84e8931a24945c95ea389709318e3644b8b917627430ca595e9d87195518625417494973272a39510c313a2944aa7e28eb1857a3628e5f4a08974ec2bc3a87f0364e44f45c8950c115e1fc4c89d17c2755715c21c1d94113218c9d92ea58c481b1861fc2395b12663c504619251262524384751c46c9d98e25c6ba42558958ab0970fe2ed851a228e55c899510b930a5457d12a6953d0c71566149ea4a4752f) (br 113 (br 85 (k 0 0 0x0) (br 141 (k 6 9 0x22612a9591d2ce0761e41c93d282bb8a093127a282304478b931c528278c712a0a612c4e9a70de5297e9d95b) (k 8 18 0x9d15712a2749d89930c4385c8b28752544e87714b1821d451c6f1861cc992dc64c4a8870ee17252c908777649282dc950ee4946b08e20c4847d27c29420c9f1860ee9d85288333e10621d7557c688528bb09910e4f85babe25c27c5289d4ec7d6742fcc194127257c2545c95710617c5f87f0ee13e7044c9250b65ba9617290b161a220c13e2744c8750ee5b8c352c4386c97527a2444e9652fd310912ca4b43a8b288317654c20c2296f2ae254c352c29e2dcc2a524b43aa425084a84727a56c3b92b17259c438bf0b91422949283388714259c9c93152c959868789304b09526c1643697108e1ecbc8a153c104ba89959c2f29e94b28229662c3ea5613228446a524c55f0851422969089d12a495771530d65dc508771362564e49e92a2ae54c5b97229653c3b9764f82c9292824c45cd2512d2ee25d4f24d13))) (br 93 (k 7 16 0xb19470bd0ab5854b2760ee2dc639253063164942acb28370ee1f483172b18639470955e55353c54c418c32c6254ba95b28e98854c4aa6256d3d0c309d17e23973058c61aa24bc4c53d2749496e25e2fc5287f12127657c2dc2f2844d98e9588f09d0e62e44f95309f17a2840b29e93a12617a5089b4a4b704f0ee23cc386f0934bc4fc9786f1365b98e8985c8a512611c4ec7713d2525d4399212dd0f) (br 108 (k 7 19 0x924748d0762521cc1f4752642fc3989b25c17e234592ba1b457436aca4e81643c91317e4e985242928948851325e8cb843aa617a929470ca4ec1d44e95524a25c93106578951131065286b87d24a4c46089b16e27a57ca88b710a504c59312aa2952b21e09d2544ad0f2763189495b0d62dc2dd0f1362bc932c620c9f0c123c1ccaf8bf1062a64749492135c5b93b13f14a13d2ea58c438754c49292113e4d8bf4bcab) (k 8 16 0x584594b1a622c254c4789f2625ed131550f62dca69951a115e54d3b14a8d8624a99ad23651cb70af30c60d3b13e2a60f654d5f27698a561a25743f91b08322625cbea6228eb38b394a9782c8d115e44c4793b256928608ab15e2964f4368a596524a55d8b27e4c44f53b14213e594b592b2762950f08315614c328b927a2945fa5e61830c52a5e46c878969550da3caa617230446c9694f2a29783595f25e594b744c10aae8b71ae5f4b69650d74f46193113b4944f426c5baa660d1b1250d727254454c928651ae4f86710e5782a897939082284b093d25cb744c2f50f24d29)))))
(br 143
(k 7 15 0x1472462549788a9551552645d8aa8872844a98e4845e89d8928b9276909231ae2264f42ec5293d17e22ab89214bc6b98e1424a8958bb0b9494bd0ab28e5cc5dc5592f48c53c30c5f96b4bc9e8978bf1c6b398e27a21c5d8a11161724f4bd12a958bb8a695d24aa392f4847f11511d27628c9527a4bc4f4498c32264bc2345c90659c554188612262543c932638e2a88d1)
(br 137
(k 8 17 0x11a31c3288f0e226c688154cea9e908534318871269f89f2be0d69589b11a14a4944989f344554cf9312a222c4d8b8951136638a789311a68a524e8a789e8954bc4bc43ada13eaf8928958aa88314263aa23885f95326c5d44f89b0e657c4e84f84f93a27e4bcc74f42aa53d2b2429496e5d84acb8823b0e24259c9c9255ccbc8255212962fc92aee5b82644a88d2a2638d148c48ca09852ca4a4989251722944c56729e2ca24aa9a563455715511a2464b4951163455f38c59c9f8c113629415ca99ab2462952b12a4bc214578a31322348d8a52f4d9)
(br 146
(k 8 18 0x1064691d2ca11a35c4187f3664f84f8c70c74fcab96730ca993d0508b913aa5a5e13a31c6b8ab0831722f45097513e35ca32a61765bcb08d913a1965e46b96f574a9a5e5342f45d92f13e31c6ca7e1472f471a96918438bb2e229a4bd210c322ca386b83e8a14a45c97a4750f07d0ae08b1d4b90330fa664268a1274638508c70a14545c49d1b23b8518a989327e58c91a522e4559ae0ab3649089d2fc4849d93d18e48c518bf38cb71a22a62ec4bccd9632dc1cc9f88722c688b188327c4b49792b0bf25e6891d43c9b)
(br 152 (k 8 15 0x13a5f4ba94b18e54c28c638bb10e718a9a5e1722ac5f8e346ca384ac4f94b574a992f48c2f4a38d743c2ec4291b13a1632de51c61a2a5c85e8bb1f446c950bb37236427a55d872ce53d151152547708da2a254d71b912a22a5e97e2ba264b88a10fa23623643879246639c65b831c3b8bb05daba3046392a5b8518732c217e2ec4a8b9344ba8b198e9786b9572ce66c4a86c89522a59c630bb58c9f065caf95b0fe4aa9e2fca08458951a259c4bcb74f43445f88b4a46c8e346c2ec6546c8bb13e9589343c9b) (br 158 (br 141 (k 6 12 0x12638ca997d2e621c2fc9597321e4a8a79670c75f45f90f2e638cd111612e61c3590f1b2136398bf18624c2fc909411552ba5ed4f38cb70931c61d42ac9522a17317e4e8e331c54ca094f2ce364878932f551) (br 135 (k 6 14 0xe308b13a1d5c10a162c26ca88d92beb38d70a511e2845c8650ea13eaf9470bb28e4ec5291a09551c4b8d726c5ba4208f2564689b0e32e45f9a21ae2845d8cb17e2e4bd) (k 8 15 0x14618ca384a9471fc254638bd27e2dc9f0ee55c6d46d5830e606d2f12913e1dcc38c72a255c9798618613665418d5f13f2ba34447594a88688b91961dc4d94a0d660c55c9da5a54431c4e95313eaf9734542dc2c85b89f2745e9b20d62943d8c717e21c608b71651462dd4715155ce359c2fc4189505318225443a761063043886b12a4f87196714a304a38bf1fc60caf875242164428bf1822a657c4e92a5b8bd9732a628c54c2543b8452522e46387360cb715327c9b14130a4844a8254d79c658c9f18618e254aba76a8aaa1c61862bc4ec492342aa8a8bb0a31c64a8bd2dc21c5b93622a4ec7189f09d124388c31152a630c4b89f17a214b712c2ec12a7196e1a22945d88a9892b65457d2829784fa8e3f94213628c8a94718e4a4d7))) (br 77 (k 6 10 0x11c4e9732a6304508a311b17210e2fc9d0e631c58c518639764a96e13a16e58c5d98e0fa1769c92123a68a5e1b235c3194729658c9f) (br 91 (k 7 15 0x28c908d908d0fa4e8d70d709e28c388a121435c35c9494638d1509095d4a48d85fa2a2524fc455512748b0a3a5246ca983b8d71d44a4b091b364454519765e82461d4774bc908b931c51c57c969994745094f30a4e40aa5b4c29652ba1887715d0871541e942a887511b18628c2be9c9c68a93f0552764545087506b1425183f82f0e32464f98e5d8aa85710e0f64ec3a8870be1dd5127495) (br 70 (k 7 16 0x508488751462ec4bc484e33649caea3224e46c9b5594146688970ee31c4f94b0c714a254a088727657c254c117e28ce302b94635c28c9f12a6c84a84a89f15c2541e45fa8e4387709513e2844e98e5daaa13e28c1dc5287318e5d8cc8bd3651d0c71762bc6b8bd12a284b38a30831552e25f95f1ae31c5e89f4a42ecc58952a66445e96723a9785c8a117a172554751769c82544f8a115e2e55523a13e255514ed15) (k 8 14 0x5185192a14630d1d22a7188e9151424a4aa8731721dc284c72ec2eca98752aa474d908728e36453ce313a0fa1c621ca1294274752ca2ce13e30c4e8a325246c35c5f9732d2b6a8e1ae5cc91a728a83991b1c68e8618a5242176294c709d1464a8949c72ce35c9f0b28908d727ca09a748cb18e3296a793955458c2ed391292ce2ca9691d52c27c508aa9ae52c8e94f48c27c27d1513a3649491d0a313a1a48e99b28220d831151424b49091d13a28c41ae6a386c96712310e58ca9a2a4752f57c7f))))))))))
(br 142
(br 143
(br 119 (k 8 15 0x1731c60a24f442ac61ac24c5e8a515e58c8716f1225a4c094329a504254a18af15a21c63af64ac38c2a4bb15a2bd674ec23c4289e9511fc498a512218a5444895e618594aa9a2544548a08d11652aa5a49f94d3025054718608e9d90e2ee534aa9510864dc4b86395124c428a89772ec9514329a4945686d28a0aa30cb58a521c28e4994517654415c49ad25fc95564ab1632ca69c948bcafa50c8c83889123250cbe9296442944b8bd15a04625cc196b316559433452f) (k 8 17 0x5e8952c65cc9b8c705f12a5448c92638c6c86c8d718a38c314548559651b2314a360c1021c4d296d544514df97726e5d8559c63146cab21b23146ba96918aa9732d652cb68719571c420c4a8b1a8a4a4638a59732eca912927a38cc551c18c6c8c51c61290ee4986b156364718c760c60cb9894a8e38d4b4ec2948c8bb1266183442e897106638e318a18e498578ad18e2725ecb793708f31c65823c91182604a0976548c54ec544409190970fa20c5698e978b189914a1acc18932762ec8c986b389d84c8ad2f428c528ad28e55cd11862a2a086183728e28c978d11b212a5d90217b2ae314b496d30651943045ad2a38518c50c525ca3a7614655cc34a41ec5486b18620c20c61976638688388638c35bc9d96312e568a308b24651c3b8d118e19630c9195a28d7f38d2b))
(br 135 (k 8 15 0xad18a1024b9ae24421cab92915712e2dd5330a28a4a5470bf46c6b85484f8ad17e6c94707f11e59cbb09f15a30c9693938d4308125228e38c488bf186a18b394346d252322ae4a496896aee5aca38bd97517e9d84c8e31594a430881605373bc3bc6b8730bf1de27c5295f2966c8bd1961de24cc394716e32d3b13b16e2f4548bb28e14a30c4785e93e6c89d94725a7786592d0bf17625465a4671a862a65ccb49472863642a4cb8ef2da5652917f2965bc949472f53748454c43947286154329252321364a53715f10e19648c9b92527a5692938cd1) (br 145 (k 8 15 0x28c5d97f2aa454628289a93aa2a4608d14bcab85b95f14508ea395515728e0c65498512a62ac217a1e4978aaa8e4553715509f2ecab98e2a22ca544b71652a26383e97f1a250ca88d908b31430a8e4dce308f2f2564aa9250bf0ee554479735bcd385552b2f2a384655913b12b286b2a96719370ab2aa5bc564e31850bf38c329571ae9591b26e2822ac8d9372f4d91190e25644a88f23638ca099126e62a7e0a31962ec548c71a223c628e349463c6c8cb2862deab95f0c52ae4bcd728e28a3649695f38d2b071915254ac8d11154bd3754c27c9681c90a2443289527e31428e31cce955544af8528a930a14a398b731454cb98a32b257caa8a53644b49d9611222549f8c538d2b1261b21dcca8bd0a512b5146b959282604ba8d90c5555474dd21) (br 141 (k 8 18 0x2aa4846584989d88f1266189d8c32fc7789b94310e186958911432a65e893031aa64acaf93728620c5f9de578614908954f416c618852fc4845f88d12a1c461a562824dc4a9321265796e15e4d86b9652c64ec979531362a63bc9d86326e3d8cb12119626c932a4c5167186194b796b14310616e558c514aa3855a6e13216e61a562862be4a4ab276352a689e85f16e4ec3081892b17e0444cb221054125e15a704c887d544388913bc17e4c8911061064984194a1223bc4985914a5597a25e24c5e92124a25e5e492956409b210a32c628d915e2449e93728215e688ab4541aca389b24a4ac6589312b2be31cc31992ca2046c9512822865549f89b28e20451d37484454b298e1b22b52b2dc28e214638874ac778d1294e3) (br 149 (br 113 (k 7 15 0x6127a304488811461692448a8b499f27e1dd51182302304a2961614950950bb27e504a9ace50d211430b62ec519a21831463985d30a484264529de62860860b0a344518518bf1023045290ab28239a128e344b286289528c304b713e2b450cb29692aa565154b42446095115124a504609021864ec94a426c8a18c507d0b230c9d8c559c2543f9190a33149727e4dccb) (br 98 (k 7 15 0x1064f4b083b95714721d3b14b30a4845497d4bc544c30bb0772ae518d707f1462ecb7136051544a984c8872a6454953326144ec97a421b258541514730c30ca2425f4b1a7630e978909851525043d12151418c6c8a29574ecc992f2c6b78af8c313b0c630c6551c8aa6e0b2144a88545612ca164545470825041465b4b0aa268418859082604a08ca548bd1530d610a5785e84128c4d82e8cb0ca548a548529) (k 8 18 0xb49652b212a1942e87911a2b43888154432c978bd17e6889109b8771065e97318622a968a88730c32764645ba8a186638578bd0c24553708717e57c2947318627c5b86189f31c4759c584358c328258c3193b2a617eaf89795f04754d6714125257c96a8e10e4645f8831364b46198e18618c21ca28c72522bc9b1de5ba8616e22a3445792d19665cb7a6e51c5943b8b726e32d2912d0c22445498eaa8409531452a6b395f0e6136254b70bd1066385e8531064b49d840a86a38a286593628e18c3993e24252a523e9761de10c2b8771361f455c3f96e4bc6193b11524a4084d8991473066448ca825442f49d92f485450aca2a594a89452aa644614bf9455046c45ea4249430c1f44686d15e388411326089094a9485148c9852524f4aaa823040fcbf8bd28a4ec94a4224228ca28ef2c697839921196464c34dcd9))) (k 6 9 0x1a22729b96d27a322544688af8d126e5e89b86b18616e4dd434ec50c8ca5a5d8a189126e1265b452a426c89d92d0bb14a30c610a924a50d510bf1524885b951484c5))))))
(br 145
(br 144
(br 148 (k 7 15 0x5c8a914231c9f88b11e3145588709f2a253496a8e28a31cc39770a965ca894315515e294d918a2aa61c6b8a528a17e21ce298aaf8548a518a234a894b2c287a265745ecbf96d2be3045b4c793b1822b253c60a86a286b8af97128254c6b9b231cb68cb04f97109f2dca58771ae6c97b196b0aaa9581088d14a126584b688d08a6cc5295f214608508a51562de57c6c9432a2674cb55537) (br 113 (k 7 18 0x16e364ad0c11852b49511918329e51c752141d45b8cb8c7226a793121e51d4d0ab10e32c9d88c9611964ed8328e68454ca088318662c5587b08a16e234559265c46593b5442eca788b12a21c9b85b93151cd9514226b998f001262604ac89894724c9bb1a28213e5348d27e53c9b8b73643645cc5cae265551196aa8638a0a7e21c878bf95d2e613e2623194150d474b424c4388b04514224c1fccb2a4c5) (k 8 18 0xab0f660c9794b0b757ca994f18f276b889ba82226675590a28bf1561d46296e53c5048c9892762acaf9594dc1948c94125e54c41aeeae8bb858571072505375542343b85596e5554d1830f64ac4dc9586b1aea09592e21421940c4490a2584408215742ac108a113e0f2145712c2655550d712a4c452a9a2264c4114328a511a5dc4904a96d2d620c32892ce8351431524c45c43521eba8a18cea82364b5995092aa8a18a557443c958830425756114314a2fc65a9a5d8b88d499118f4c5890956744dc54846ab2294b886a13b25618c9512b232ac8a517a248bb84955453cd49915745bc5b9432ee60caf887262b098aa892d19d0c6142a292d2aa0f62844a8654c48d83e94526211a2555515535d370d933a514969550ba94525a5548317e988509550670953649d97e54c63a6e5d865c5f8a50be35cbda6e6442bc6c8bd4c42e4a98a917a63c254508b9674c8aba26e254248a9236aa92d31547)))
(br 104
(br 138 (k 6 11 0x1c61d49b9132a60ba27cc0856b6a514408755c4948958c70d227cbb9530af13a898959530ea4a4718e2a185156505797e254519374ac898c591b11f2261c53727649415e2b435aae23d395c519) (br 113 (k 7 14 0x549510ee4dc6749d1510ee9c8c48ab13e8c92d0ab1521562a4489b715c614a2abe28e1c44e906294871432de4dc9d8aa8950ea2ed392be5b4968f223e24c2b44f98e32c9b89889898e2be9b92953462d251512b24a49296d25a3884985693e2ecaf8ab95f0ea9f894a6e4685d96528a4951944c594495a90a910a1e4cb9530711a42ec8d2caaf82586111a4186d10f28e4646712521e62c5dc3199647c62c4197223e20cbb1dd4b) (k 8 17 0x16513e234494a1a5e43caf832cd490e44cafaee14223ca192b2762fcc70af156564a291325e9b85145c8469250c61c42b9064b52b07b14568419c832be28a4953b0712bc9697e4dd47063aca4944ac9ba7626e658b917a156508d085713b2bea291a25a32cb28c726e1592ae31d2b2621dca79371962ee4dc6388744c31c4fcb295d5dcbf2a418c4f8a31764ec4dc3193b1dc28c439424693a26221c494a795344c62c89a6e49a52332244b284510a5749583c8cb2561044589518e2941b4871565482bc43a9a2a2565850af10a5354515a8c85c9711224ac3b88f0a31ec4386d23427e23c1b88728c4e89281087b2ca23ca31dc21c3b87b28a4dc4c42bd2570497af61716845789782b13f2bcaa8e2a889c87715a0635749fa9a2b22bca5a8a8c89488f06e11e638bd234930a92320f2554a28979471262ac4395226e4bd43137464af2ed1f)))
(br 149
(br 99 (k 8 17 0x750f617a4185155727e57c4b2a609d1528f8991c622a6043a9423b8d714a22a2be5549f937182469530831822046b95350c594ae87525a4555713a5849505ea4a4b47909113227c5b8770a138c5d8790a98acaca4649c8390d24b43b8b28ea718418bd1ae1dc4c8ad454955d41fc4f89d0a12ec5c87927e0ae2c64c4b69570a510ea294f47c2ec50a2a3b8d74bc454454b71ae15222c4f89793f22a27c431765088a83996e22c4f97a22a96a262321c64a48a8ee1a42a4bb14a4ec9687f0e622c5e8488950d212f47cbb0fe2f408a3f89526447c4b48f9761fca51ecbf) (br 79 (k 8 15 0x28c948c322a28417a989551425d89f92d2fe28c8789d17221e275291ac55492889b5600e52d5f29e7182b4519b22849491509d11a28c1548788d1466c8b92524546b0a795f52c3d87338d870a316329654c9293f1dc1dd2914220c4b4b290f38c5151521c2dc428831822bc65846a26564514949554542bc46828a322323b82348a8a5932358a32dcd91292e2264af9650b0aa29f89f9712ca4a8b28992e2a58568a91960ee2dc214a92855938d5709513a4bc2a45710e2e42e45192d08d08e4a45b85714228c5c9761522dc968b932e1523488d2746b12d2aa51413a364c5afea58a295111a4a8b938d4707f16e154658af88524a25455caf96105092a28d651cc1ac289192be154928c12044945e8c116e1462a95f4a4d90319512aa44d450b914244d29454d7) (br 94 (k 8 16 0x328c51021222545297e2eca989782312a0cc578548be14c6586588b22a4bc2f88e2fd3715311a2a45bc4bc408a92de5d9154dc770990fe6b86283585f0fa948bb2b2254a98811060ca454948b902c95117262b162263ea6e0f62bc3989112a32cd718c454b08c114210a2543f8631460ad0f45fa2a264458519b24083c88b22a2ca4a44289b97e5183b95a22a5082846b0be4540dc3ba5e35c1645697e3f851976398a894112d0821443e88b2264c49911a284214c092d0ea35c62a2a2b4b92dc5045b84aa8e152948a99d9322244604248cb2846ba2a25e1945fc549434a51f0410ee2ec518bf0411322946531487) (br 84 (k 8 16 0xa399b1969496f06333632c8f8428712fc5788b28214618c949474dc35c5d44dcbf296ae8949471572961dca392f5747b194c50992822149784505723e1e44384bcacaae4dc771ec418a089283310a6291f11625e2349284691f51c8314a10a28294857a6e47c632fc55c4dc8b23e2544187f1ae2fccb274464c792f2825cca19312762043f91f16523e274418a08810fe4389883595e2ba8e0a228e4a49d83b98a3192f4dcbb0770d2214af88b16f0ee0544284d0d2438a19292fe6045148d06128a5951f276a393711f13108706e2553b23ea38a107f4dcbb0bf2262ea314898c60be1dd5730e659c610a4c46059511a10a4ec5082b92a5d84e8692622842645f8952be55c9290e3164dca99571dc5943b94524a4dc7f38cb7) (br 74 (k 8 15 0x1dcb89652264bca98a51322845688c91513a3143144647732c15c6c89d14a5f85f83a8ee13a54c7b28d5715128a3144c4a2afe1fc5445088122a46850aa610a28421450931584a9946a389c87d1b262c9d83646327614545051272aa838cc3284364af92f5bc5ccac92f51c2443994708b2b47188113a1022446a4ab86b5445689d62450a2a9b89b842877147102b08c526e318358750821fc4095a3044e8a119621cd71371511424e83a82a94615c1a4438771824e97610a07707a21ca1274c50608c32643c8a98692741dc3484e8690b60eca11ec1d42fc9d0772ec8708d26e1dc7f38cb7) (k 8 13 0x15a15a32c3a8c530c2144e97e2bc5183a871ae20af5645f98a15a2843a8af13a468b893b464770578b944cac85c91315e2b5190b915a5d44091a2b83c8a515e2522e43588328c1ec4283f0c62b4488a295e11a5445790e2e4bf51c2e2aa96d1452aa51c51c3f85f18c508658775d43d9461721f4238c519615e3147b1c68983f97e9b8628af25215e1e44c8a087f13a644289722341c4ba8299190fe454b92623b9460c61f43f877159314949150b928c204ba99110a1dc644c18c528e1fc870e23221fcb9264364ad2fc28c8a89915a27ec182646293155c1543e89f90a1dc8d0d25046b44cb7))))))
(br 159 (br 99 (k 7 15 0x2645e8bb0ea16e2ec7713754c4a4968f20762ecdd8ad2862868c90e34e1c64e88f14a494504aca762ec9688b0ad25222c2a4af976438ab17a5f82045b87d14a4984c87109930227c3996e508c5a5a13a13a21c49aa2282284928e30b62824e492926594a92868f8504a1961274718a12ed130bf28e57d2f) (br 79 (k 7 13 0x1e4a58578d928e38c6594315133a4b4244af1063c8578cb1764382dcd9176518388ab2ca50c658bb4bd250b71961412ba5444a93a2ad4b0d715650d2f0b72ec2dc4a9452ae71a321322e4264409770c62e4770ce0a24b4119412aa0ee18ca9063214b71b72ee57cbb10e35d13) (br 94 (k 7 12 0x35c5b8b91562ec2ac418bb4bc5186299618a5c4bf0b70951411945e52d24a6c83298a2e51315717e534145512f23042ecac8d920465ca78b888d29651822ab218a5fa5217e558b947c4e44a8a08c5514a685445ba8257ca6a2649537) (k 8 18 0x17e4ec8716e2aa51457d591569b84584c88b10a1343490e4ec11a284832bc254ab19615e2ac204658af156284d72de11a5544e81397744c92a6e15a4389b8a512a6048c88f1dc9313b10e11c559372ed1f17710266c4ed4b1962865d8a78a324ca98504558af11a4383b88724c21cbb47c9ba520d64644a44786924a6b81a51f24a9b91b06b13a32c52c898ca0d232c77125464931292a65848c88f2364398a17e1742d84b1161ac3c91308f27611e4095d0950d62321b88b24cab8ee11c2fc3c9131769b84c8630b6494c588c9262ec5596e718534bfa8a4e49485597f12671846c4eb362dc5946317716e6246295160c60ca311f15a38c9d9652c2a5a4aa388c9250771965d8ab16e51d2f)))) (br 99 (k 8 16 0x8a8a51632e64ecaba4a2dcb685088f1ae20d432be28658cafa3205145434845869274528a884087e4b49d87738c5d8268a525a1c64545d8ee2f43490e0ca38c3f8bd0772761341147f2641543b88d09257c47c2495f11a4894a3d82b9565f88a96525a24c5d85d8d726e5ac1ecbf14a468529372d62a4b691922a0a13768f9372ec770a51765ca5e0f621c2b89914a27411e5d87f1c65144e95215a8c8059552324c4b714529a4e43a89d8390da24c3a8e20725147191930415481234951431431261dc6b94721ca784388aa5a5644f8c08bd22a55cac9474dc6b92a4c421cb789f0e225a1dc2b9c612a504928c116e11a2f45b87514a58492a52454931152863987197711627c478c4aaa5e427d4353c50c53d4d2aa142554319295dd3744c53ca189f35e11c9b8d74bd53) (k 8 17 0x5cca78a88b921e55ca194f25e6b8628d70d650c4395732c11a3146314a4a4bf04b2ae2dc5187717254435c4bd4536452d29176988b693117e5dc5cca79472ec528328ab94753c468248519025fa5217e1fc21cab97728c979560d62fc2945187518a52c631565ca3e24a11a6c8a518a2a228c5c9610d22549c9310d9534534db8cb0c53025ac5297ea0aea1b21042c8c512a2be51ab21ae0ec5f8a094d14d2e214a24da35445056d1dd2f4dc4546286512f0fa2549b8470ca21cbb15a5bc284518870ca0cab78a627c454948579c12625d8b911509f0da2bc948815e46c98b2345484a95911544c5c8cb96d115302ba9135dc4541b87f15e2ed2f4dc7709322a5dcab8629310fe3b8949154dccb28e15a1fc8d88124a2bc4f94312a2ac194438d929e9485789519644cc535d53))))))
(br 149
(br 97 (k 8 16 0x3144b89d16e1e4418a511f0572763b8a399723e2842f8cb0eec194613a25c28c870ea294584da8972aa57c8d0b913a3f8c29315142345b8af3053d14522a4943b9370770fe5c88706d12e274928590b90e21cc850ee5b84b8c52bcbf0870d616e25c439422e436421d3f2ae3b83187f32c9f08b1723144c8831372944f85c92f0fe27c5d83f8bb2947708324a1643088514a1dc4589f1325783b8872728f820427440a964393707716e3043989910617651c4f13e21c2ec4fb9e979427785b95f27654ca3847c62aba978658a546c314a38a505094a9e8a3aaa32c40ac211627c408cb3052109f27a6044b86088325e4392106d13225c528ee28e11c4b8a547cc7) (br 151 (br 138 (k 7 14 0x3d88d10210ea18af1ae31428c5a4ce9712a2204994c43142dc3988718a174991c14e43152512508310e3f8bb644989420b931e1dcbd19615e2f4d90812741bc439472ec9f15107f28620c4685508311ac88d72e24c4bd07717a54d571534ecc70bb10627c31d651960de2bc1143d8852745c9361c4d1) (br 98 (k 8 17 0x15c2a86b0ca1f42343587d0844188714a264484ce9610b2264852720ee20c3e8a51590ba504991724c45f49099d2149ca8a1422bc468a50924e4a0a7a49464ca993706b51c1dc4297e35c5d8af0a30d64b82589b1320ee4187d1945080d9650fa25c4c93a2fa4948d89d17d142ab8b096d2a6a389d9134dc7b08317623e20ca30ee226514b18d72a626d1b12510a06c5093a439522b650c50c8997e54c60cc397b10a2be8987b0ee10a2743b8ae264a396e13a44ca18832ecef) (k 8 19 0x10621c25c751465142fc2a4b7214304ae8d70fa1de15cbd95133a28c4186890a332684ae99d14650a4a2fa28ccd95319b2965f450ade51d4555c49410c43aa650c55c8305116e2149f16124a26e4d9a25786387b0e62fc51a760431061ec9b95228c5f9961523444c9612ba12e3bc6394750ca51130a31364ed312860aa2f4e79251430e644c7d1361de594e792506621e44caf8fadb96e2be2dc4f85095f14a27cbd15f17e9d98e36a29e5194331e54d470a527a49444d9d3169b8ce9965d8638970fe1bcab84bb063bc2e4c194b0de65c438770a551c51cbb13a5182587f3061829e94b282a1a3e2f660c609a90bd0ca9e84c8c108a194544408c12f45ec508a397b64cb18b1a263bd4104d89f50d4b51427c578bd29410c6095d15e28c5ec208570bb2a22c95d3bc27cbd494d9))) (br 157 (k 8 17 0x5558728647c544b097b51c514594b713e56c4549f94723e3bc6295515d2aaaf90f0991961b45f21c26e92981196454a889f2ca204795642a4628578c555c4c4b726e5042ec5b8a089f2caadac228e4dd2508b082234438af2be124659829e8514a8aaa4c46291f22a364594bb1162bc3143147184e0ee43c8fa8a5187311f306494a384288d24a0c25942894a7183d8e64383e8c50a31165bc548f626e286178e3504a396e5f84dc4fac23045446294351428c468af1b227c5295357521) (br 163 (k 8 16 0x484c98532866cc718584ae98122a1e492b0e4f44949ea6e55c55cb49712c26054b54c54caa8d92864f47198150422c4e89b14634455c550ea1422f4c509b142928ab89945428cd981b0609251325f8a338c0fe35ca336606c514ae9251323bc63921146284e31ed9b1692de64cbd94b1c65749e87193d46c4f5432c2a08ab9811612ae238af54c870810ae4544e9811552da45492a860fa3021f49b1ae27a25d432aea984e9832861aca98d728c21c3e8b713d3022ec9094224a20cd938c9f) (k 8 17 0x4f4d90b626c5d8b896f1ae504638b09435b4779130b62825a477b0ea78b6aae2e25bcc388743c274418e32862845e81e9312864f4ad93905561c9719d2e22e2aa8c155c6b8c705eab24c489a2aaf8604b693d1e4438a08b2a8a1fc504555212ca28289b0ea785096315d1dea594f2725150f16d3565c44845853d272455814dc52c1ec2d9c6296b7aae17e2e44e9b909f282484388c16144d8c19572363165f5855745bca184fac6574abaaa2ba1f446ca1b0a17226c509a70f64e444d5728222c63aaa3a8a18a32ae564ae8bd1541b44f498aa65942149d0d9264574cb942504234908af07133a429162624842153d2f4c50c71023064e45091359450c988a12264f8aa93154d1557cb7)))))
(br 137
(br 144 (k 6 11 0x31d5531635c46c4b98a30e2fc578bb26e11654454abe152c28509b929a12638c8790a30e2fcaf8d7296a0a8a28a2f4968a989b714288a117725ace98a5b843d5318e2dc1dc4395318e5d8a990f38c9f) (br 104 (k 7 12 0x15731e25a50d7122a3621c45d8c72720d64c4a1a4a2869691509b10e1ec548930ea2ca56c6392528a50caf97677a5e1964dc21c38a2a31c4544d87b10e63cb28c71de5d85d8bd15e1f4a889b09b1523bca109b18e4dd3124c2bc5c86589b0ee2f45092629625c25d711425dcad8b938c5d8c727d53) (br 119 (k 8 15 0x31c428c51360b60fa4b8872bc5d89e8c129e15221cab9c62f4498bb0a115e1523d88511e1024e89b09b172718c114b1825daa64f8b09412d2494544a69690711724f4508a2936ab8aaac2af8c292d2725843053d18a8789e9612be65cbb85718a8d8b595314532660dc31422a65c43645d87914260c4757c514a98752724944b4a98511426293d43c314bc9711535949e8b099d08110a23a82c384e8a913225a2a44c9c65fa9e13e26c304a087709e284ab84948126c549c61ec284c38af1365da961b21e4aa89f07d22c6385f09f10c4f4629ab1ac5da865b8b489d27a27a2744c8ea4b42fcbd91b2145843eae217226c5e89e8ca58450cb491f2158515727a10a2859723e15235c639390e22142144d96e498508bd3642a66389f2ed4514114d3366a4b8aa25845094a25a35c9e9311511411522f4a8b0656cbf176284c518f37a214cc88314323eb898518a29a1423154f27a6157d4952f) (k 7 14 0x5b925584514a18d926ea781b88d1761d46c8b71dc8a8a796524a24a398a512545416e3b8470be1bc9e92f26e5d94212e5049898a1422626297212e1f4508989764f82829e8730ded789b0990e60a249b0e29a5844549f2f650c17a2844992e5ba9e09b1261dc6ba5a9785e8a52aa2aa718bb4dcc7))))
(br 135 (k 8 17 0x14716e27c32cc293d4bc6b86b93121c364bf0a114a5445196d0933143646284993729e4b9aea983c82645086716e27c3c88730c4dcc093b2ca574a2aa653d4b0a515224a294610e31866084389f1c630ca594528e98a7a0e30fe294c32fcef12d29a2947194505096d2d21d4c114b28e4ec968cb0c31964eca994ab094d4f45b49e8b588533a56c278650c33bc5492f17a174c5061142214a54dc6449e91b17e146314cda762964f49d91b30d1f48429e2745c8bd176296a98268a113a2e45d8bd51c9f17e0a3196af86d4ec2a25d95f2420f626c4389f0faa98bf4bcd1) (br 141 (k 8 14 0x35c5044d8b731cad94f16b12647cc195b0ab4ecef18629a304638a12c251ca0aa628e5dc618638ef2d659461ad254d3f0ef0ba2acd69533441de4fc399434ec594a88ef2be282a187b0d158cab13128e4ec4ec2d8d927e719632dc6197e27e514514629551812763154f17729a32cbe9534fd3d2be3264f4579832be1b2a18af94f1ae24c3d95632660ca29434ecef0af182534498529452a25344996b0f6558a29514ec32cc347d210a298e3449f8208c512e1e45153116118a1ae314afa9ea99a33bcc18778bd183196499632a69e8779630ab2ba21c9e98f19627a344c71de49a3e30d2f) (br 138 (k 0 0 0x0) (br 143 (br 97 (k 6 13 0x4689913a4e4408f232255cae98510e5954b04e887156c2a5e11a3044e8b912f2ac9c8a54f44bc2ec558a19422953d31c518bf15b26e4bc6293b32232d21) (br 151 (k 7 11 0xc99633064eca185494b272a292d16d099142504c502494d132508815441f4a89a214124aa89832da63aba2da534a884397b50c296a292d28662a4215b35c6284089d2ca31cbb13b0de27a55b064e452c8305588728e6893d50cef) (k 8 14 0xab951242214aa85f9211465444194f2c63d89b8872962fcb1b36242306428ae96d29e63ca88e31911c6264ef5554106baba25c6387f2860931c6439573bd650a317e4844859312d1dead87787785665c63c7793921d430548634f45f8d10af14614618c5d16b2c6cd8363361069f8ef11c3453919b29e34435c388c528c90926468908c51de64c31cc98d129a5b496b3660c66c629511dea58bb9912da3146399b58c7b1512ae574b692d14a5144b4c893152c52cad96d28621c9c8c52fc50d4f1434f54151c2bc51c63a725145949eafe4944c49f8e313d4842d690b4a628ac94532252caa8d12422bd511250da594294508ab2ec4c8c713d2ca5ac43921272499de2aa504484ab50d3b))) (k 8 17 0x508ab0d713c3c8b70ab2b627c2dc9dabe15cbb08130a1145c93a0862841d87f2b62ecc507721c4ecab8bd1b24942f436af215625c4d9ae10e2f4548bb11a294c514c1c4a6862a6e55c9896527a0d124242877185264484b8a5a5143152527a9d84cad62be4ecd596b1411a235ca6a7a34692b061422a426c2998e19462857099272314969a53225a47718d2766149b8aba9a5b49e92d1e44e48754c9313d1571614f5831c133a61427d4f2d2a592d20c1c4508bb9512c22fc32aca0ca4f43fa8a2764dd250b08d15944f8d88c15146746393b26e61d255c43144b94b1062843155b35c61c6295124aa3a8610a20c2e45d98a0b91063142484513e4293a16e274a692616529a4dc5294525a0da3058d2723b943284c3))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1 (Nat.shiftLeft 1 97), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2) :=
(br 136
(br 119
(br 143
(br 135 (k 5 9 0x4f4488951422d652ce30891c62745c89514b55c5725626258c9e93b17a4ac87) (br 142 (k 5 10 0x14725e38cb192b27659c3b8558330f2638578bb0fe21c454a08a51326392b0ee2ccbd) (br 93 (k 7 13 0x15b14a284948931c623c2bc4a8b620c38c158832b61c612c9d85c94a3b82ad4b2bc4f45292b1c63fa2e27a0be2ac3d86f27a484e318b2ca4545095b2fe9589522e5cd4715122a4a49281709608e13c4689e92a284ab1722d64ec9e92f27428449877294c7) (k 8 18 0xb989d9c613a28c4f47f2e41fccc98b31c38cb586322a11251d255c44f425463a8e2ce67cdb89e93a24d3b2b62caa5aaa25e39e21d3d04e9cf0c74fc97a4a4549e912b185c8a313f11e0ca1fc7193b5f4a09552ac25432b3617a5454b0a10990aa2e5551412aa2b2ad92f454594e413a65d8b2d2664254529c64a44c4a493f29ab889f96710e6ac2857d2829c8948ae9294f42645089d2ceabaaa2ee5f49e8c70c72e655c3ba7e27a214b4a8e2d251d2f58c51c948770af18121c5ac9ca52448810b89122aa2545288e4e82f9210aa2842844c90e0fc3b85594710e2b9c6a590612a1842549d1120de1fc28444a522746394a14a5e8a593d14714211c5296f2ae22ccd8770ae7191513a4ecaf1570ee31c8b97207710e948b928d2b))))
(br 135 (k 7 19 0x54c572fa2e410e23d2512a24a655cd1723695514a256224be8c120c4ad4914b24a45ca98ae97f24a55c9893b4ac9e88b8ab9532c25c4cea8e294479852da4e49d92d08f1462953d22451c934a44c44a88717e4849485f91d2424a56b048a7a21c5094927214298a9639a294ba9492628b8b188732e2a6ab94b262959c614a14c4a93d05924ab98969492622544709527a4c451ca59790d64c47f13b23d1708d14a29654c519422624f4952dcbb) (br 151 (k 7 14 0x14a16e2ac528a30850da294a14949693d2722d261c749250e94f4a08518ab18e18e504969723fa2a17d2d22fc574b88bf4ad2509894224444951454969491474f49d16b2b65dc9d91d11d2765dc4911d12b23a5454927a17a9885096b16d8716b2ee58c3a43994a18e1cc9d22e4187494912a4c44a43b97713a9292d52c14c1647485522a4489527a0b222450a2e559762d61424b492b4656c9314717e5f567) (br 139 (k 7 14 0xa585b2e62f4558e585f3047484297220c2e4be94b28e55460a522969087192922a5d4a08a59151822bc9489909d15e2648a92a27a5caaa2b25cccd8428a512a2054b28474a56173454a38e31d24f4284c28a531a52caaa42a48b085c8bd2ca5542d92b1062ac4aa7a0b666c41ace3a531) (br 159 (k 6 13 0x1310a130e31c544aea8e2949e93b262948b88632aa31c748b915e30615c4889518e284578b71462e5471734ecbb) (k 8 18 0x28c5f899274638b917a4a42f4638b906f10a494e309d18294b7a4545944c8bf12a14a61c4a88518210612ac394b5a4ad9c614a9495318e13e5cc2e96509922a4ec9490a5caaa0a50332eca88b6969275552e62e654ca896149428d152ca1462248a8952424ec5e85288a9322f49d8921789491514615e454458a32762549d66ca1071aea22a2444a9972f69e83289552d310b91062849d8c706317628443a2a7488a9292aa1fcc89411313167189d11515e38d9b0af09d102508e310e3a415c43929172aa874a7aa584e91d12220c5785788e38c458872fc274438a15cc2bc2747186513e5a43f80b54c5f8948aa9535442f8a117138c2f47488a94243a8ec38749151822544e82a84fa4a4f42258752cb984e91d2fcb732e14a284b993b28e66c4588709922a38cb190663ade15e27c9e85093d22424a9497138cb98e914b1462645e9311d2a988e8910de4f4448e94ed57))))))
(br 91 (br 95 (k 5 12 0x6244e82707a2344a49e98924a3483588d0b243c7f0a51324a85ec9889d0b243ca4915264528952cc29521) (br 113 (k 7 16 0x991722843584fa4221c684550632425a4a492317611217c60aaa4b4684b2a3a4a84091d2920de15c30897254a50a58551ac1d8970e6252296aa8b22b225aae272624604a4a466bc2043b8852ce4384c88aaea25c9545c254bf94b09710a2544394b55c21ca389d17224c4f8950691424b97314a8b8b193b2ce75cd7a369e83f8c114221c2e5154c4294598b918221c969a115555c1ec5c95748d25) (k 8 17 0x3640a82505919c2a88d0d222a408aa8d915e60885132102114258891712764a48d04525e4543c8c70f6224454979672349d10a22a12c4488128c234429325c84f8c70c70aa27c4c89090a24863b3659ca10c11831421fc198690572049d1324a8428529575541b49288111a294a111b22e2646086b0850c61043688d2e4d908d0ae25e3f8d94544a8408c10d611a294a112a129284438471d2639763b8aa89514a0fe06a2142b8991ad290aa89928e4e8b90851821acc188b13a9284f89d10a1323b85321e529b20d62e44f89509d1fc4c85c9b28a8a584c8970731722951718746cd959c4949d95514a254264398a394d23a4b44c93124a878408b914a3a490a2e6c9395ccb3))) (br 152 (k 0 0 0x0) (br 168 (br 56 (k 8 17 0x2847488121e1142b9751b226420450975132d688d0639c6614448bb1d2528578631061dc4390f1210d622c5990f13231d292ce55c6caaa1b28e85797511a26425cc28a3a4259c9f83b9662742642ec4f31ca50bf13252c5182e8b90b21143b8a5087116ba8aa25631cda8af1321645d8a11b2274955544ec598d94751f1211724bc638c398525e5ecbb95324246c87897aae25e47c9091b2bc55d1d4ec13a4bcc72a655cab09321d3d18312e15432846a522ac24c978bb25660c7194b27a246558638b34a4a509f0ee5dcad92112621c599422ce25c6385c88904ab888127525) (br 63 (k 8 15 0x11532e3a458c5992931cc58872ee2365f4bbab62d2b389c9292b631c4acad89cace47431c9e96758d2f069d2f31c45a46252524979235dd1f0e313a46c9c91f25217a2649491f4ac59c5f89d29220c658992529783194d13a524a58e319c1ac718bf21d0f09f17a2648a8bb09f17252d290c712a274518d613a11c9496712a55452835a4a3a4bf0450b21945e85c97313a8a88aa5222a4a487a4a2ba4e5492cc264c385c89d17ccf85314a2565984592108e534b29251562544e88a8651724ac4e8950a62943598ec585f92b46c62cbf94d2da4952947d47) (k 8 16 0x294b996725e56c5d85d8a12364a89d8e31764a44aac25b42fc4185309d2cc638ad8830a62a8438e91323649555438c4a9611662ec4c8bd4745c44a8508b35849c9af2760a112aa38b9272aa8e945420c3d8bb18e28c4c8a116712e5346386c8891568e8a68c71670f2364488b31565e51d5d4a50c70ab27e474638aa26446c308a11b24aaaa1222847484e8ca2ba4aaca1022f451d5d2828aa3e11b2846c89d91b25e43c3389f16631c5acbb92f21e55cb39215d4a511b21e3069593f5545ccaa91b2ba12f2c655d2b47d154f438c38ca98a656c5a46395b17e25cb393d22a9789f92f2b65dcb18c747c51cce9710bb4bd0f12f25214c5751f11e2fc31ce348d25))) (k 8 18 0x22e46c6c92f06d2f222459c508b329a45c409062ec8789ea424751f1d223a584518992b24849c8b31429589091725e2ec3648b95b2f252cac85d23a53490a3e48c304718b91322852b21412627c6c9171429e86c8b922e4744094d1944bc9586d255650a12d24e42e49597147c7195323a3a4156664b91420911124e91d142b98954f5151412b652c5c8a098e4845f88d8c712a3645c8ab95d0b32fd2923a59ca58ae95b1822ec4aa7248460c8b88b90aa0a563a555)))))
(br 139
(br 140
(k 8 15 0x5689c8fe28a21cbb1c62749e83a8d921ad884a8639452b4878b94842b648545584b88b093b24638ca293927ab28c68891b221a2745998a2ce48545121172718a592117221a174ac94511e2e45d98aad82149d172304748b08b929a3a50d59459462a7a2562ec2cd1f06b28a484b90872743a4c69452b62244e95a24271902a08a284ac9d95e26e116ac92f27655a3e23e55cbe85ba969e8498bb16e718af94521a5845044a8612cc5b98a0f21c4a08978870ba5586092a31c1849d88f36a5044388d514489791593225053d2b51d0b31de1fc558b28c726e434578ab28a21c9d1750ea5c44895a2566849190d2fa514b908f874a82ac86116e2e4c506092a12ac187908b11e3143c89d2cc558b938c99)
(br 119
(br 148 (k 8 19 0xfe27c4e8ab96f0bb2aa2750d26e5b8bd8bd28a5944490229a23e4093916e438a511f11f534959551e42bc3687513a28a5549c8e22046145e88a9396040c42c8550da2344e8a12aa388a5937204554b0a9a3c8b094b09594247c558bd4e4a294d21c5fcc999d2f2534b095b3055915d0da274428ac89f14a5e8adaae2ca2943f89d2ba21cbc9392ae5b4ad8932ee8f8b094d2ba142585532be5ecad92b4dc65c95a629788f88530a2f4528ab16509f1562e5410f22948914717a4bc598af16e27cc14f447c978a691f52d21) (br 142 (k 8 17 0x498ba95728a51c9789320424c9128222a23c9797625a22aa492b38c4bc558aa9454ec66d2b12b2b2a0a3e1572564eca4a825853d0e925e1e4524a29412e625e254399269d92b13d2c24bc564979452565249e9412c24490d2ec4b420c499672541744aa7a7194a0d64ec958a9a7a4bca083592b4545049b9452568f97a27a2544c8e916e4344788f957276554a28868969324bd6127a388528309d22654109511e11e434af0e92fe5048793d29497957244c519d1565147494129253521) (br 94 (k 8 15 0x1372961224c4d689a2961dc958af10d2444a881142528791612762c2a29391674c4584958a10810aa9689110d1429cab215e5848693113e2854d0570ca28e5349892a2046b12d2c64ac29450852a6e2ad1f4bc244448f21411262943c82383b0d63988359c50448855a761dcc98732568f9314f4bb0992622444a832a7a4b4244988b314a8694506712621ca11726284e47928a2ac51c40895a8a5d49526e4c456c959310ad15654ccb879204514409415644c49b9ad0f249a5e0752443c8b94f515) (br 166 (k 7 14 0x5643a8812422cc5c9410951822e4b29322fe5c4aa9472e652cb194a0aa294418850f2102509260a62b49d0c10ca2045c8ad2c2276908a5921060b0a8fa8209e2421e4a112a5297623e2b49c92d0ea234ac84c8a292d26e8f88121a4a92138c2543288f1d21643c8b91262742343f8511d224c7189d2953d) (k 8 20 0x8685092a2ae1244887938c2dcc510d2ca554958c54b4a488f95728e16e2845792d2a6958959531569c92f4545fcae9572c22048692f09d102132284284d29024a92f4b44dc11850a5e2754515d28a4bc51cc50d9a5e8fa4218a4bcd893723e224749814f44b42e89d14b21a47ca397505d2eaa292a244254255613022e53d12b1263149e9d2b294a22a4bc3f8bb0d62245549e92f176608b91d231423c568891821887192f112126508c516e25e5c8e909e8af4ac9b92f6645915b0a14dc27d2b25e368aa8c11720d65d8c51c64557113d29656ca28a595b4bcaaa4226e868568428b91ac4395508687f52cac89110e628e311f454134e18b712656d2f26452c5c92b12b5148685c9532c215a4854521a5d8e31372a68a90208347c9e8ab1452aa4f52128e38c16711257cb28c5524c2a7a28a314ba93d484868ba30a4dcc688327a4acb284598a434e929541)))))
(br 91 (br 113 (k 8 15 0x2744487114a314132205490fe5c43893957c5bc4b4aab025c5230811324742843127e9b86288e8892043b8ce9671550be1acc70c61823b8c509188d2524e43b8409530eeb69423150d564870a393957c9f93b30e5cc2d93710d0ea2246387f07525c25c4f8770feb294a03e25c214990b33051d0612aea692a0b90e2ae8c103b8b312eaa89f1b4a68bf9572f62eab294d0610e2535612825283494510a234a991b137166628b914a3052923a9e8568554a4a36a092916729a47494a7a4c521) (k 8 18 0x1ac3c8e9182254498b909328a3142948e88d1262bc629766c86c8c513b27aa0a2a2fe1e48a99d25a4e43695515e25e54ca59322952909f21a4b43a8c522a2ca51caa89d86d1b22153d18aa083d87f0d22044c84c86d102428ac9232ca0548688908d27c4c86390e5089195e948578d918a8e83a4b29322e41e4a10b91425288682950d0924748daca03e0cc9b83b23a9e98a0d22340fc6c87511a1e41e4c52644589f0af10227c4584f0bc528628891fd2907f2a60bc8692930e4dc364238c547498a2a2521534f44a9150a54a53706b21a3142042787913e2952927aa583a881182504438a512a919763ba5629a1e45283c8e929a12b28ec49455041d2609454749e84ac4f49593e264509d2529b20e9242a084a8e9242504a50d92421e474a3a628234c08c52829ba2a0fe594ab90f25e52c2aec39471590aa55d4b1ac45452c3590d3646149e94b4b5374a4b3)) (br 98 (br 82 (k 8 18 0x2ea5041952f12f0c22644f12203125a4f4710b2074194b29750ae5c4aa91b0b2488b292d165524a11e40f24a53712f47d210531962ba47d372361724f47113d2c2908958af504e911d25215e25c4885756409612479174a08ae9910b211d2924792b5c4e90b911d1225848f17132c8fa424583b84191f1969e8968c24742889124226e4ac908509210ae4e45ca7a5645d12114232c4c89113c20caf855147484e92f48683c90d12e2bc47838c5911e1d47112b26e5c4a496107f2729e8a4a1a4883f9610f64bcc1a421222c28697a0751c451c8f9323a43a44790d1852aa3a59127a07a43caaac24892147427a4742499111d27a4791b21a4885852b09947ca290d285652545c45e9910c21c44ac9e8ba93d2c21a8490e20926c8992544dcb892b3221c4e916f2e660c979712b24a52119127a5845e8610e2122908ad99117a23a659392ca748658478e24845e96525486b4a504b3) (br 142 (k 7 12 0xba3641142c94114421a3a85111a23c91242ac8cb93712e14c2f83889147d4708f24c1ac748498fe26423c86ae24bc4a83a88511a254748868952444a49eac23887493d04aac2434911843644c90d08d31274a8208e3a49b9552925646c8cb484b3) (k 8 16 0x8689090d2ec4344348f2bc22c9d1211d22e4c490d2cc1d432c958875042352112f31206d48d3933651c4ac8689d11e4dc8d0ea5084ac3a942274d91230f224c9792103908f48caf2ec2469087927a274978972e4274959470ea5049083a97259a521264bc45830831262524791892b2194e912a1473a4979724c84194726e244918cb08b12212221c4b89952c4a83b43417c8f90d1151234aca485323e5d8a392e248ba989272194174a087746c948254770be9b8931211762549c9311d22451f2bc25c1e45d2460ce1749789112e22c992e41d2164488488ea15c9708525625c459321fc4a89b84b1061fc4288b11a2547487925248559042932272a0886922484932ccbd))) (br 175 (k 8 14 0x122529590ad2b2474488b94542949d17617a4bd291291722644288a96f27a2645c9412b44e8d62ce4f4ad8bb1264b49483485d1022ec478d69b8aa84c8a52544790d14921a439310b0871172504a54f4e309d25214a46c8691515a274948fe0bd08c1f88715e5d894850a965044a45d85d4e436494b3617627c568c613a2723990d59c6b141141434a289527e23a6e44a9572ca12ab9a7a7188a92915e3649e88a93d2b6b98ad0ad07f2ed2b09317325caa8c714271a6e468cb) (k 8 15 0xe313a51425451d45364949151152b648c9c9452522aa4747196522a51456c91a52c8894b022ea6544295b2ca55452cb293f2aab98e3504514aa94d2525c45554b4851f1712ca2cab98651712242249d1a917227459cba9594dcbb14526e5c4d922a58471838a52868ba8e317648ca58d925e25e2bc4384397a254cb9555142aa4345cb3e2853922a2aa5c4a0a3a2aa514a0a529588f895252142a289d0a12ca5d41087111d3221c8b295b32aa0945252a38428b92522b64acbd13a51490afa1221c4a0ab24553d))))))
(br 173
(k 0 0 0x0)
(br 142
(br 96
(br 91 (k 6 14 0x868811dca381e9324dc9e89316723631c909c606f2ce4349093d1372da4f4554368630c221c3b9674ac7515517646c4991a21a52c4351b2564c9c64a84991b11626426449a524f44689509d84f0de2651b38cb3) (br 140 (k 6 12 0x246564ba89da564fcad0c72ac514868c72760d63f92f2cc3a8a295715647cd91671162ce8693f26e12a4ac879662ace304998e43d3d) (k 8 17 0xc72f47189b93d4845845d8bd1b247c8510243422c4f90d1b2166a593725227e4ac9ba423a55512b08255ca388706b10e1b21ac8911f3a4755942bc5c42488111e5685692127e4dc638b338c51c718af2ca4f48697627c950c708e23c4684a91b18e4acb3046a462ccb991b27e2461ad372bc4349f95631e12c2e8810de51c2489f8ab38c59886886912388a394911e15a2f43a966166558991fd1f0e324210d51cab90623c9788692517a5789586710e6149793d21e32c4793e0fe5ac4088793e23c4c9666c821c579474ac8da5223e17a2048710623c51c9b8bd2bc38c9b88f23e5586c89527a23c9f2ed430bb19620c9491b25e4dc4784f49521a514428e20bb11e4f49509522c5e91a05510a4190f12a32c4793e1764a44793727a38cab0e308d17643d3d2b55f)))
(br 108
(br 94 (k 8 18 0x57c8792e28eb388711f25e4acb326e12e17c9b887224358358cb90f0f259c9b8732cc578ab1125f8428972421e4448531222643589f14a10a2443c84b8912ac194a513e598a08ab0ca21e4b96720c1d4528a30bf1462889129a13e28c528921121ac5f932a88398651561ac4393709112e264bf57c7f121102282514579511944c8911751d21d4890bf11255c9e84895e24cb392b1324186b0911dc4f91a1124fca292914526e624a192928e958a1a4628e21c5fa3607f1464c893112494a0aa221a24c4b87314a4bcc8857b4a4dc2cc8d90a25e26e5c40892f2a651883236294992440930e625c89146184469d20d417c5f8b30e622485484c5) (k 8 16 0x1d228c408258752dc4183a4cb10623c8793e16e224aa8aa94b2ca5152b07115e1d41dc91a3e9b9290770ea2aa48d7116e4a4a2b221940fc3988d057a8a329550ab07a3aaa2868979670964dc3a49792b51c2ac3286d1c41d4a094510a0821c43aa3643cb72cc23451c7f077224518cb16711a2044b87489723c3b8cb4842823a49088120c55d2325e43c6588f27c1949b8e325612b51c9b8fe2ce28e5347f27a485512ae5983087708b26e2651b21e14c264719125b94a4645244b93d1512e2518af14a24a2343882d0ea264519221462143f85191a43c3a820c398490f21dc479d252a420de4aca992326e11a2449295e2dc9091b12b2ce21ca38ce8251062243a8912bc1ac1aca39431c4b722d0d1192561dc3989103103a0e62fc978411d2524450850ca20ca286b4349912512f2364dc910c2504504e911b484a52ccc5))
(br 116
(br 138 (k 7 14 0x24c9d8b716930a5e4ba96d23e968a192d28eac89187716e46c4dc97a5a55c49ac20f21b45b93b5c446848d2d18e1de4ac4489192f0c62ac8111ab09911841264c881171166265932762349116b28e46c918a311a2e228c46922174c5) (k 8 16 0x16f2be4ecc194513b15e69c9593f10e8d92f1a724a584918a0871122514650953022643894112217c264a09210e22443a93b2cd1b51c12c3988f12a1bc578a32462dc48c478c683d46c915944f4c88c50e2484b882f8af13e224a088313b15e21c3a8a3122568b704726e20c5b94a28a122b298a146524418910612f44f8c74f52b06b2be4dc388b718a9188f2ec10aac8c793f534a4844ae22864ec6393d2924fc3092b132515411220f2214b395712b27638822481604c889b96728e51495a822ca524c893d24432c5f947256256ab89750ca508d2ca24a3bc751122ea4aca293b1592aea188d504bd0732b24ac2bc288712e227651d3729227647a823224ac913151f))
(br 76 (br 98 (k 8 16 0x13c4dc79092224328610490c20ce13c9111e7784788306a19424a1a22c1844592a10e51c918bf1470cb0be2fca0a3e096a989111f4dc9497a1850a2329612561ac4888b0612a2124214912521d4774341643a8772545845f84548f96b0ca9b90d1dc8784890e779462560e225c95953564a381e4911162143888692b21e2157107911e15c8792b464bf28a21e3591b13723e19c51c4997121412c8f8732b224c974bc4a9660952cc779511232363bd4121a25a1264a49698512a3c90d1c4b7) (k 8 15 0x2143b8ef1662561947790f296124ba92a0ca20c388f22aa23c6384ec7919646c879c624c6350d4a425c514c72ea21a28a2b8971c425c2550d16631d430771660c21c4969751024a841a5e0f21945594715e519de8f89185244a8751121852b1de4dcaf15124c658a69411412243889107192a1ac498890ca1d44bc2b93f092a2aa28f84bc730ce22c2246d1592e25843b8f218ea086393707719631c7f25e24c911c33524dc61454ad06b0ee28a50c308ef022528409752b40cc4188d0da1e43089f1462863589b88b47d150af3225044287793718e52852a520c22051522431c3b85991515a97894a1e28c2b48a8a32525847f24cbd)) (br 72 (br 98 (k 8 16 0x1391de4f41dc2324a1b14342696524ac69a50ef214908439211164649d92308b1de869372364bc8d14723e24c6c48f8ef12648d0d25e1061dc9189346cbd0970ae50c6583883b92b17624c8787515c32a6e2ce5c49b90f23e2464dc9c92a10a3a85f86b2350d10d12a4848f28c49410a13a8e12c0b49786b24c0e65e90d2422547513721a51c4b91510a19497873234b30bf03a18c518a8a42434af8308212725e8a889538a6141f92121a27646c91a72128779b530a2d61d45e8af93b46c91a72242254b883f21a1d4710530fe1649e92f49424cab89595124a5f4aa94921a24d4714921a124a8a3e0a5a7657c950771de57cbf0ea71baa2a8959391910ee16585097a3647c9b97a27e3bc959555c46249ea4230a5949e93924ac687a1664ec25c9b9b93424ed0f2462722f5890770e66142685521a38921694a5) (br 82 (k 8 13 0xea4b93b26e2144dccb0ee21a15c3b8bf18e4f51b05712a4dc6387748c878e398b21e59c639de0bd18e58d6b21a48c2ac63a8e1022ac8691a2e259c478ab21a3885992b14727e2cc9b8c738c2ac9b93f08f31cab912a184187713708c6142b8a89671e53d1372aa2ae4dc7725420c3787726e9783798f30651ca33bd1f12325613e434e306f15e9b886871a1e48c5e49ea6e2b813c55839857254bd0de24c7198e21a4845192f1912824eca8890aaa434ef1dcbb) (k 8 18 0x2b95727618c308bb03995621c3598e4ac614329251344a8438650e62ec718b38731162ed3b2422d8494890d62ec8a89291526e2ec632bc19c9b92132c164909262e28c847c4d0ef0da3095113715928252491a3e55c9da2a16648493085464810930ca4945d4428ab8c745438c498b2b884ed1520424caa9514848d0b31560fe18c4949184b10a5689715e448234af1462b4639260fe4dc468438a315e8f88792b0af13e2ac868ae4bc1d4958890f21acc73bc38a31ca890d3bc9188d1dc2ac494778772bc832ec5249e95114314610e27cc72a646c46c3a92f0e655cb326e9584293925670cda9a73124dc46a3e27a12f31c9ba3e0ea31c9b91f4acef454bd))) (br 98 (k 8 21 0x1245b88526e51c498908ae1e41dc8f0ca272194428ea2340ee15c8d87138a4342488691a4e43a92a10e28c9487503a925276a888d2828f9de0c223c4a87522caf07925228c31896a5e24c8790d0922e2458878830620f4d093b0c25c4950c695917e4b42a9571592ae50d851142e9490ef21e12c5f95f252868490b21611841888685121e3892a22d9d02a8e212652424a1a16445a4a28246c5fa72528908950ee4a45f88725e21e0e4a384b126234a30851165b92e1261444a83d8750a25044990a4e49289092d0c217e614a28424e492941294bd) (br 94 (k 7 15 0x2bc5d91507323e2bc4f8f227a294358cb09311a15c559152862eca588a8425689e84590608cb386b167435611844542ce4546121c428bf14aa085d80a91a1844188b1264943a86d0bf21a558b08bf2948117510a27c8684090d0924684f842906a183ba6e0d6434ce9614a521) (k 8 14 0x8e2ac1d42ac248da0b627c498aa2e83184913e24c8d12b13e25424a3c89f2345647193d0f22e9410da388958ef2ae454254a28e20e24542128218e1748a9550ab0c64a91a308959371de25412cc295509508e5b8ef1d43bc3f8c712646838c779372b2124950491d4a08852ed2112112d2540a8751c60ef1510d650d2b5643bcbf16125a31ca9a5e8a9250a316e2c22dd250ef09a28c8f86b1261463aa2a5146d07727631c5d8ab15705a2ac451848112b12f1dc878cb13723c3bc5790d0ef25e43c3890a5f91b08b0ee4fc638ef0b2614555211e4046a188521a48c20d0f25e5d8638b70ee2fc4289585694b18411c778771c47938c4ac9d8813222924fc95947276515411371712046389590d18ea0a862ea48c978778ab06e4a5472ce0ee8689d9252725fc2485b13b33648c9c8c22045594131d5147ca5))))))))
(br 94 (br 98 (k 8 16 0x751422543f8891320fc578bf1960ec2f83a91f15e48449a7e1122849483b0fe1424841d9061942944a86c8650f24a57f2fc1949489d9168f91b1721214344a83b0e61943f8508a30fe6591f0be9b95311c1842253715e15e418a117610a2245092f07f17629457a5615e47c509251061d5770bc2844890d2ae28a584458af252958ae9451392c6435512c21fc978e94dc21a164219461fcbf24224895875093252529963b8a192b06b22c3b91f0a128e1b2104650e6518ba8d923e6d4928652bc87) (br 70 (k 8 17 0x3a99f0da2e4509590e61843c92115925e2e5150a313e21c4dc0ab6a5d84c9573644a4928cb9612ec568ae92f45456490897a2a36431c2bc86b6a5da56418488791322bc869210af252b68e9115252364ab8e9090a521fcc5ada958ee2861642396312243c3b9571574ac25448a6e28a51c9ba524940dc9495f0812522522394510e55c9ba5628a1dc514a09474dd0d454bf0a3a6e0ea1546c84186b2ecb59295745e4b59390ea574869912e6594928e912552d3f0951464fc5d95d272454868e909798ec5a5625202a124449454fc0cc5d8812965d486a56252aeada1164a42b4b8a7e15a2852b1152ba2ac8685c8ab252a397129a239370398ea1645347488920cc750d1f) (k 8 15 0x12c5c97332e69cc70b909517c23a8e52c438418458bb14a27c6709f1721e42545f2a663887024a5e65cb99531dc87a5615a092604264d914a2925d9291dc294258b921a52451a3e9b85692908e15a29462c519ab2922396f1292de365374ac2786c91f1634bc529491652ba5c49090d122bb8ee21cbf11525227ccb0bb0d64a44ac294bf08c2d8db8ab47c4a4908a50a51222b52b17627c672a62ee1ac278cb25654c4f8a321c196339534dc51c0b89f2522e4238928ab1168f88a8871562e45f2a663a8625212a2b45da6e22a27c870230ce08e958cb94d31cbb90613228c568948a50ad14a2385fd0d1d29b8874ac2797e32d5f))) (br 148 (k 8 15 0x3646288d14214626451c9b84738c2b95e294284c10d9102304b70b91592ba67c2286522a4c8c507711f12c879462bcbf09f9632be9584fd2b2aa5b90f12b2c2a381fc850ea2563143a8811964586d0c51965347721c0b624cb719710651c51c26487156718aaa8647c6d0bb0c521c65c5d9c658c8f9771963ba960d22949693710e1dc19c438a526e1dc8d04c88d22a1dc5c8a33649696e1324b46c93114a6297e868508872aa43cab95f26232e57c439650ee55c1a44e87f1022642347508910a2bc199465ba5608f4fc5192b0e30fe16cb70b72c257cb797f2e2aba8627e55ccb0a3a862dc518cb0ee0a528aa19574fc52c5185095f2da65ca1a8e32c5445942491528a32d4355d2b5649f0c51023042fcb798116e23c9f86293f10271a861dc17e5c5470ee6045ed3b15f2aa302a3887276a1a5632c22ca38c50ea25686865aaa9ba4221a2642f88f2a60ea2ec8f8ee1122344c8af8a129479155484c7) (br 166 (k 7 16 0x7195f21e1fc1dc6c95506f282294bb4dc11c4085f86b1066dc8f9163a4a28ac8e94fc9b8bd88313723e458fea384a9371722fc8796e2b20ec1187728220c4795728e32c27e5044390f09516e12d4738c65a1a4f8868ab0c22e4748308530ca2954312f14a24c9f89d234274558b946423250ce395f25a5241d8a526e978e92ec154488a889113a21c25ab27198e1b22fc5b87712623c11e6044fcaf10a365432765048c9c632d21) (br 160 (k 8 16 0x518472b21c64387507536a264a4857314528a38e34dc51c1cc4dc7717e2745298a5b8b195117616e1d4559c610250ca899528a594ac8a18775dd1f0e31062ec50d1f11f2c2518ab0c51ad2aa2448714a14ab88ab2fca5a8e2aa51c9595101f13a6744294715619c9597e9b8529371161dc2e4528772a25d9d28684ec3a8872865d8e30e321a14316e71afea395722a4f8ce86d0fe20447c129320c22e42847725a5249b96b27e978498a1176554469d2294c708695528a314bb15638c434aa92b4fc3152f15d2a2654b98ab11b4ec9f92f5bc5cc5f93717615626e43475102718c551d21) (br 82 (k 8 15 0x3149d8a3aaa4b447ce91462dc2dcaa93b2ae47c1cc9ba922040fe3643b8b72649da8a10247d2d25465c5184086f2fc22c3a8e311c11caa92b28e2ed370ce1c62ec3a88b2dc244ca8b71322147743451c9f97f0b70fe07c4692a0ae418959552924347711e32c9f0750ee2dc4689f95f28e5d91f1320ea2642595111a2a23b8f24bcc705fa8e4ec5d8659b29087194711a1fc1dc3096e1d22341c64a8a351c338b722c1fca58830ee0ea234b895f1d220d3f11e32c9f0490ea2745f8e30831162ec2444598a2b8770ce1421dcb743407f0ee544468f2ac92f31d65) (k 8 15 0x33e5443a8d926e51c4e8968691b24dc718fe1c61d4968732aa2747118a0ee43c3a8c50b22b46096e1c654438d193021e48a8a291a3143154708d14622cb715118a2b46ca6e4a8878a11064ac2a2a28968e20e2254358831fc284c551c204198510b238c5f90f2dc6d4659192a22568f8ee1424acb789584d11e4fd514dd0d16121e2dc968234e31d223c6589c90d5448c96f4fc1dc5bc4651507701750c8c9c6275574ac2341e44389538c3f88310d1c6cba8e4f847846a3e2741c4a29c61124e4c10750f20da275152dc1fc7489d2acc7))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).1 (Nat.shiftLeft 1 71), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).2) :=
(k 0 0 0x0)
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 71)).1 (Nat.shiftLeft 1 94), ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 71)).2) :=
(br 136
(br 70
(br 146 (k 8 15 0x20c5091310f28e4ec9310a28e58c5993d25628c31d1321e5d85088118e2ac9f93b29c4a45cc87a8e0ee4f4b3a5e8f85d96327a4acbb97328e28e8fa2a1423bc44c958a134a0fa128bf224428408851460b31de2054710a87894a462aca70ab0c21e4408852ec1429e94f17e5a4518ef28e1ae4bccba468a96e56c31c918ab27a43c4bc9ea3e23e5c45ca5208a045284408422b64bc29cb91d453c9f94717e4f42cc578558ea31cbb2455d0ab27a29648c8993d47c13d23e4bcb91d4408f2ba8b08638b91ae2ea6954f2e62fc5996723ea393d45551) (br 138 (k 8 16 0x948b32b24e43c9531462fc5e5752ba28258cb49292c2254aea361424bcc69710c253c8d9751232e44e4b88d917214228c5cafa9491d2ba34a6d4644da9a934a9495b2b218e70c8d8b906ba3a62459967172c6877abaa3ac29582c8732ce0e62ccb918e1425ccaf829c4f8d620c7795f17e5ccb917310635cc74ac504c593b2b635c5cc77a568b85796714e2ce5f4b30a98a1504b70a12a6504a79675451b4f45ccb8975172474b49412ba172664b792b28e1cc4acc72369e8adaf22c64ecb995d28231c499671562c665cb997f27a59d795451f) (k 8 18 0x4bc908a88a717644c5bd735049c99914723e22647d210bb36a44c4ecb696f5cd416444ec978ef2a648c89af21222845c84998e45c5189d92135e45c6892f2c65589d8831512be9085989f10646c4395f27619463a5647ca70890a731c4bc318c1122559769e88d8d118e1942aca08a31fc4f4a98ef12244cbe85718e1e4bb0b909d8ef27247cb918e3c92329c6ca9a14e59c3288d8a717631c32a5647d1d11f13d0be27c5b98e2ec224731021d25445082ac509a29e8aa2a6224328813041649e8cc8811d248d4d3649511b1721d24744192122e48cab13e2764744ecaf8ef23a87843a5627c9194e0d9204559761b25cc498bf24253cbc86c8b925e5bc748c11474ac909174f4a691d0ab25e0c4bb8730958bb28e9ea822825ac8ba9a474ef47c85)))
(br 119
(br 138 (br 143 (k 6 14 0xb32821ec8d8871262ec6385195b051ad62ec6895d2364c4ad96928297956262574ad9492828b89793d25658cb489e92b31d47) (br 139 (k 6 15 0xaf95728e2cca081bcb316e22464cb98b31ae51cab1b32d613e4b4af84f54c448ab2e65c82cd5b2fe574a0a369e8be9391322dc509590a62bc3e94710658cb9a562a64f48d9672824c549) (k 8 18 0x35cab95128e4e4a08a384a93e057112af82dac20fe55926ad84f8b312e59c488bda7251d5305f0fe51c5b8a09510a228e558b72041fcc18530c651c5b972b18d19570972aead825c3f95b1a25589f172b184b8c3aba31d5314f15631c9495351c53cba8ba8b957c63a7234e2cc398bea9e31d4117e9889896125a20cbe8bf1120892b63657d35c5acb315323a398ad85725a54c2c95f28e35c3a8cf9972d6146db8ada8257c911470ae428892e454c448b717263a7a2d227c61c639764b459d4727a122344439471a52fa5c4a39025a5632a2928cb87f2d24a42dc54d2f17e9c94116912658ca087b0952baa9a6209312e5996b2a62b65bca78b72a6a091d0b315635d734f4474a08b39832829ea928d868cc98ab95f34628e5c43f8f627d290a70fe5c9460b923697ac60a39465093d13931a51c2faafa7a98aa65cd2b))) (br 146 (k 8 16 0x11d27625e28d2b0b323a5350f043d5127a5b8d72ec1fc4b8a310e24c9f93b29c4ec9792d29a112112da9792924c54705185316644cb992b2ec878a754435cb792b0c196314644ca597629d5128eb090247c54cab9870da20ca59471ae0a114e68ca32762de6bd531ae958a394d10e0b314a9e8971462854b2564c50f13b1ae43d1f12b29e574a696f15716e5dccda96545134a44a4b389723e2a251c51c94aa65089594e638a79631631d227c891a22fc8e8689612a23649e9762e24ec368d74a462cb991d14b4bc4bd3b47cab) (br 148 (k 6 15 0x43d5d2f65acb486b0fa46c9d93f25e5c49589e94d27e8f84485093f27651c8faf258447d4d14727645c87a5a25e51c8b8b923e10a2e4b34f45642fc5197927eaf90f2264b4a693d614a5) (br 143 (k 7 14 0x6144a8a52b251ca894b27225e30aba89517d12a9cb121724fc8b9475dc4fc9d97f2721ae4e57328e4ad4115918e46c9593b28e2964ac9d8cca8ea085c9175dc46c58c5188db0abe8954bd3d10f1761ac2995729651c2e4a39175dc24c5088511735c9ca82a68b794110e28c9e92f27614e07a4a94131d1d) (br 83 (k 7 15 0x792b21f45089e85b27c9d93112d2b65448109e8d70a65b89f2e463868c4f8b32564ec6895b4b4a69491494744749590227656c4ed2b1664e49889f2e50f0ab1d214c4996716625424c5c8e90e9156e18d15d43a4498b3256528be941106bb88e9411569d8418d72562822949d93f25657d1d3651b) (k 8 17 0x16709f14a1944a83991b195254d70ab51d2f08517e20c4491b1ae958a09952a62a651c15ca512a9e8cb92f0fa28cc597509f1462144b93d1d2294b94ad5d10f2262764ad750a51a24bc8992b0d757c74a7a0a34ac899021025e49eac202b92e2245994a5c86b87514a14a8b93f2ad2d29a17e57452cbc895a7a51d2f12b2de51d4113e1462dc5791310a2ac8d8ea2c25bc3087b2364a9534c41d2529410b72765bc4b89f43caf94725e1ae27c3e8a30d71464086ba3695a3a29a52443cbc95f1a22253d26222645c772a212f04722e62c3e8f64b4891425b84a8b31b24f4429ae25653c97852a8e22ea69512924c48e8448a69b25bca39512564756120451c9892b25a534284a531c35c9c94715330620cc2a5a10a35d4926210a35c3a89526232658c529069e8298a1112ad8ca94907b36e126448834f5172acbb))))))
(br 91 (br 138 (k 8 16 0x1f45d88914259caf8978bb28c3f89896730e1fc5d90e146624b18929472620f45daa64084489714212e57d2f0b329251c6b17b28e16653c508530be1dd2f14e518bf2e41ac6b8970990d65f4b305312e51cafab214229c1fc51c6b25ca30a32fd2918e28e1fc8e9492764f4a0851cb358caf83189789712a0f4b354c2cc9346c1ac6b89309f1162ac4989515908512a9eb2e504a49668b81f46ba3a60c518a111d4bc2c2979720ee2be4bccb8faa98d68a32a6584c598317e948c71872f65bc9d9571292ae358cb89f29c6b8bf49523) (br 148 (k 7 15 0x11b2264fc5f89ea5629a1722253d14225e204599591422be5753d4ac2842842b8b917e27c59a261462ba0bc4b8b34f45fa56d294a4c453ca58c1172284448af1af12e9d8a78a71ae55c9eaa651c4f42b9772b252c27a2cd2f0ae958a792b14e6ba1e0da0a354c43a5635d231232fc5dca792f44d25) (br 93 (k 7 12 0x2844389f10a4c4364a884288215c4f55f44c4b4929232564c4a70929410fe0cc2a9426b853843ade24c1252846ba5627e49497a26a886b93151c1d236415ca692d44ca526249442ac24083589294d0412ea21c498794f42b89f44ca398e24a1d44489188145c428d913129cab) (br 83 (k 8 15 0x2ba294928532962fcb1ade28c28c599730a557c3f89c87513e55c449722549fa7a08952cb995f17e0d91164f4b310a2fc51972a38a088e8d754c22cb695f1515049f89f2e44c4a08e92ac4b4a391d2a20e635c5299d4ac57d31365230550f221435c929230b3276959b2204a38929471462ba58ca5939262494b89476243b8528b310a2844484482253d2ba959231d24ec969b22da2cd4754c51c9e8b31314ac9f2e50f09f9c12ce68d5313b28e43cb316724c06c61ca78e657d2b0d94c51b) (k 7 15 0x2362ac5f8b9624cb92f09f27a2648e91b4ac28c5589f4c45e5130518b92b25848e8812369597924624689b0a1d214c518890ee44cbc8ae8891465348997246c44ca69792de46d851563a86b9792a216628c898932144484493b25e43c8983f85988b0fe3e8771124f83a8a393e519720852261d48e92e0d61dc8e87d17e44ca32de408ab4941721fc409d228c54c7492523a0e92e48ea8e43c559172365e423a1dc851569e9662c24949e91b44ca5))))) (br 175 (k 7 16 0x9910635c45ca69311721f4448830d64f84b9132948d8ab0a50cb1172045285710e28d5313e25e2544f88914a638ab2ec524359531423a498846d4721c9e8e096721e1949889584b18eb19470b925a3a498a464f8ab29c1f4a797911330a2563e8bf2946b9314a428cb38c72366248b93933628e5249f29e2ce18e59d4f4bc59d530a32c64bca9a6217e27c6b8a728e6246397309f45c559534f515) (br 85 (k 5 8 0x17351c5992925e28e8d87497323a25e20c4bc928a72faa4a3e91953) (k 8 19 0x4949e96713e4749584c8832524748a8518b34f49294929ec184188723a23e4556709f0ca22a47cc29324955d12531d631773165f51311d24a454c58958959632843da3e29c6f49089f22a14265cd391f4ac5394153c1d4518a724a534378979b214e35ca0a2a5c83648e9154bd612360f647cbba529183c8a512615c319a715d2824bcd38572e44bca0a364a428c508c0a2a294564b896d13e25e475612de638a4897aba504a596d2e427c52a5217e18c5192f0ae50446c51a3a25e5a42b98923a8ab062cc28c598b90ea194229410ae294c696d18eb9a5623e534e91731ae67cb78bf0a31d22cc9f3121148e8bb0ae21c3a48e97331c2fc6c94923e23ea5a5e43c15c9784185716695a5292a8e23a62cb383e967166364d286b96d574a488d8c72fe59caea2aa390f0871ae2cc5250f0aca8e35cc18874a44985998b28e59c8a95b4bd251491422e4a597712632e9788719631c6ba7a44d53))))))
(br 139
(br 98
(br 89 (k 8 14 0x468468bb15e1c87492b27a258a50d91722565f49914a1324a90d1bc2944a88d23a5b8b088986525e4c8e90979321d4579721d222c898748a2ada1323a4264ef0c49707927a434935f44bc3495313722620a52988338611b21d410a20d2f2b222c594e90ef2b217c5ba264c8a98d9062154168570da1d4469262954114123a11b282748b9095644471969088989b94b0392549089951c4ac9f8869394dc90ab21160bc418772944dc8687795b25e4dc868f20b49091324c91) (br 73 (k 8 19 0x6588f923132474229310822242e90e2e658cc28411ae4c51312a0d651c209311221313bd1f05944c2442442e89089122c8912a11a3e9ae1dc6343b9a913d0e910617c3ba428e84bd3143c1e4a5272658b095b10632c898af0832a4bb15c44c8f83c85330212cba8a99412eaa38351220590ba6b91f03712217a729e89916328e21a084949374e44dc65812265610450d708aa98992242448d15b3525042a95d0890f24dc6b8978d610835c8686b2c6b980ba260d61ec3fa6e1993b2a45b80ba9e91221a0de1d51314c3e94a6388e9470be35c2a4358e914a4488e8d71766c89911d1321543687511a364410852524745846c85d1d23c89494a23a17643cbd83648c2e8a286ba3a289529089d88b21e5ccb38770be25c214749390fa578d94c465) (br 145 (k 7 18 0x9591f0baca8150fa2343d8a50a10be21c9b87b22c21a4887510d252878548a11ec2243286b21ccb1212822264343b86510a5482343b8a387f4347b284bb13b16d05a1942e975116234529595042e4548a52e64dd612621ae908458a5262244249592c22ea908de2541949089121caf074a62584a085c8992623a4578d612a3a490a6e17c2e41843c8d616c5d8af35c4c45089510e2bc254528f622c364bb44cb7) (br 65 (k 7 13 0x1162944388d17d1224c50d0ef14a35d1b25206b244958e90f6174b90a52422264ac7788d9224392e15c25c4884892127a2262261c92e5485d11f33614c958298752c20d44c83311a2586d5131ae0d635c871bca131c14c8991f0ee4f421c3d9120ca4a4af12a1740f68693d2525283d9425d8878bb2565ac1c89711f2b22583c8511224a4a506b10e4345287b236508458438a931c2951b5cccb) (k 8 19 0x25222c258af2360ae1dc2585d11a18e458870f60f622ca10bb2dcd712e1ae2dc234488952ecef04b23a0ae3a44290e05e25c438a12b256c8b085122254bb32c59c458c713218e2241d87b0a622c22c9915e294b70a532c31c116578c70961fc439526b81751f14a9c8bb12b01083f0ea438cb31c458a997325a1fc9b8871966b83a8a096527a958868b90be14c6fc971ecb713926e0d459c9b93d2dc434ce85d2ea2547b2eca103f0a6254358a904b12a2643d9960ea58c2e96b25c17cc789712a5789e89709565cb71769889f93116b11656cac8a506b5cca0a7a26418ea09314dc5d49c8994344e4c487f13231c2648b0965c922176674564a912a25c528ac95b5d47496b48513)))))
(br 84
(k 8 14 0x1de564a28cb15628a5241dcb2a622848692621a0de4bca49b314a9592120c4849892f14b2564bd6704528452a2610615c9b8b292b1424c47908315a1144288914a438a994924620d2151c59c499130d71961ac3b9130770d644c571429b81a4daa8a44ca08a531c20ca693114255a7a0f647444ccd91d15c4083e93b2ac2250d0bb0e921a29a51c77ae64f495a82116204979233042044ecab1410fe5c90ab28224650aa2349f86b8ee27e9e8638ef06e58c5d94127e4185789c96d2ca1144291211a4bcc78892b25693d44c504bd8ab94d52caca46a282fe4f48318e10265863972a08aca4217658c899de52a3e1762044493912b5048f85d92f27e988c10932261ac8f9412625753d13d23e24c434c112f2260f495a622048511f0a588547c890ce98935c48d1f14230447d314ac2ca2ec8f9534c41548f8cb28490a7aa288783f88920447d2129529)
(br 91
(br 138 (k 7 19 0xecb78978a621ca389509f0fe21c2189e97512a4ac3d88b3123bc5796f086298ee1614bcacac61ac6b82983592f2243b8ad27a12a2b49e82b48121a3ba6e2b252460d8b1592ce62c35ac64f4d724c30694893276172234348a14f44ec9b89327a5242849eab23c84b89926e4a9661422765bcab947145204cb95f564434d72824dd23) (br 148 (k 7 13 0x18243c5d90d2825fc898a094b13e22654ca59122ed2b0891829e89593d3220f4869411021666089593d4c452c1f4918b90732245da560c22243a88113e2ec49a2642aca0a11022cc4ba564f452c608870891821f5132f21de44c55881172988608894f49090aa28448af35665c204a09211423b8284a685d10a5d93d1b27788e9212cca5) (k 8 19 0x8e94105989713e51d410a216660855a429e8559470b30d61f455aca2e5312462623bc59a1a2d64844f4b30fa1dc568568f227a505854dc1fc5c88b25e4f45689f07f15a27c732469585687313224c4090d2f2898908269825042b43e91b0ee988ac95d28e95898a1a44c4dca690d10d5e4c195d25a44d850c1282614448a38811825052b226b28ea16658c9192b0872422cd6b055a6257c8692326e9f85ac4089312eb297944c264868b911a1f4448a9a7a2c648ca3a6e3bc4f4a09661829589e92b15a564c18c1242505131142148693d0d22342ccad10e44c4345987d24c4085c8b32ac555142e44082f0860e61f4b19de1724ac9b8e91de504b30ad44ca51132621de1844394a27c2250d1021de294b290d262558208890f20792be594358ea5089b87b0fe21c5946ca265283593e1261acc7025aa62544c44a9de304ab4f414c9e9671de15a4c49e8231de59c9351cbb)))
(br 119 (br 138 (k 7 17 0x59c9e85092b35e5e46cab22b64986b1060774c50d083126504689314a45c8978b90e64acd708309658c68c2e87924c1f44a87707724cb193e081122498a12b4bb16121a4c4584a294125252559137262584ab95b12923a2b4a2aa6564a0a5e1ae5049891f4f4ab15909107d11a5f42f82b15c2543e9564988d9065789493923e2b2978a389f09f4c4499590c29e88f93727a28e4dc55881244509312544dc4bcbe95909624c5311b23a5653d1acb3) (br 148 (k 7 16 0x21e2ec5589f1262564e4a98a696f2ae57c4c8af1395f4a996b44c2ecbe96b27217495a962c2304988b30d11311664b8ab126bea7a13d23e2ccc13222055959456495842a7a24ca08c117d21e2e531039176214418a093125c2343e9265789887d23e558418ab12613e52c438971562a942282204608a12cd4514d2f247c499411322ecc096109f1261fc5588712e264a114d10a2ac810a12cca5) (br 143 (k 7 14 0x52cb194a2b424caf09325c12e2b4409b22945d8931425983288125e2846b93128225e25cb98e61424c4a09669b8a58a512a2ae3043053926e5788e92e141126565732cd0d0578b3514529722ca1f4408951422347494105f2f6574ad9571cca589e8a525a504830285914bc468951d225a2ec2b52f20c98ac62ccab) (br 108 (k 8 18 0xa50d715e194869312ec4349886b8bb12a3d85d8de5589887f25c4f46148d8852ca515411a20ea1f53108514a15a1ac52a8a12a8d8ae262868811450ea1745288514114a2446895a4c42ec578d1254ab13e49874856afa21aac8254ac93e2b4bb0ad0ca6844a85d8d1564529561d24349885711d2ac4092e21e0be9d84f8ad0ee0f215a3a9ae26287ab662c3591b24c2946891d0be244868d7256b98e627a514b1886a3a13e1d2b1a624ac8d9061722ac8d88d8d728e5656125a6041ac4b965122a08ac89f1d26084ec40965474a585291d4bc9694552415c5d9470a0a5e59c358e624d3714b1d2524a3879149182254ac9454dc48a1a1261fc418ab12e27c4887912a51412a2443486f346b297528a504a9a7a9896627a1ae58d4b2ae15a12e9ea5e21a55cb19411221cc5c897132988578b91021bc564974ad13) (k 7 14 0xa6949081156a593b0498a10c2a685654d3123c97d28252d371692ba52cc18b32c216624c689414dc54d134bc0d6b39613220ee585131631a297a620f24bc2984f8af44cb1a5615b2a662c59a6e0ae1eca9a624ac2bc5985326e35832963102112868f2a386089f1661bc448a50c11121121845689319452a8a2f26144a8a52ce09135c9307f126304b34dc12a68c9889883308e14c56ab60ed532ad3d))))) (br 70 (k 8 15 0x18f32a5d4869812ca4ac2ca28235d234acad93751c1062cc448a1282b289528a9e8b094123a4341dc58cdca8a9b88311d28a504c78814ac5144b8184a0a6e4ac4895e43440a266c84c8c49752724889c8428991b20b432881156ba89c9232966749f8248652b42a92b1b2a2a820ad16624cbb4851f0d121e48c4087528263424c6c92b21a1d48e91f214372c889915b2a6a08af0a110224ccb83388129a6896b4bc908249214f5454a40de564b586b23a6c915252124b9894a1a1764f49489c93d454b28810bb18e505632e60f612c408e654c18e2bd2948d2b13d0611026c9150811223c8e92821ad371371724343a93d12a20c218ad94d2824f44f4a11372bcbb12e27c5045c89f1a22045086893d5152944d5f) (k 7 15 0x951b22ec299672e622c4b8c713d2ce0ae0cd972fe0465fcc70a10ae5d8ac8c7176b18988bb07e9197320ca9848c731262b45c898a522464f45ca2a2624f41f42e86b242265290f2638918570a64f449824c95284bb35c09325445929284748b90d6264528974dc5d4a28c10f64f42484512a2564bca98d92fe4dc9e95a0e620c3e967294194b088514a24c5d93e0ca2144992e898ab))))))
(br 143
(br 145 (k 8 18 0x55cab10e4ac5ecb683f95a664c715718e286534baa6e4ad0d13f21e52c3a45392f1322945194b5944349bad655c2b49b8c70c22245e4308ad112bd9520fe23454ada408b694325610e5582a98ec889597305e18c6155906308b564b89525d44dc5bcb594d32a8692b50c564da9390d65bca69952eab6a821462fcc79632e264463c2083c849132449730ab17e144a586714e258a30c2a18a294d504594b593924a3165b4b79790ab29a1dcbcb2e2b5590a518a494dea969f8b2991165102639951573264bd4522a1522348691512a13231c5286aba8ac9712da56a56346254518bf0bf31c6f44ca1a15a264b28a32ae644b1a8aa4aa224a22ce690d2e64ac2685588692b15e35c3586f50c8d1650c26345954b12556431c55a865b497952608448d917e51c9b8538a284b0ca4ac514ac85543551234d1) (br 151 (k 7 15 0x614a69492ce244ac96b18b644b68c513b1262244896b18e167322494bc8d917e4f545252b1aa23045b425cb28d750c629510cba8a5bc3b98511a6892918528e30a3d8c507b18a194249911a2a2a56a58ac96b14d2864a49c9492965acd118a3052d12925a52c205a328658c28cbc92532e5b4599492862da4094b5642acac947157292b593b17b156a19a22c650c598d130537) (br 157 (k 7 16 0xbf2964a49e8689512523a46398304bace5bc9b8b884b93759c5dcb3aca2eea88e6b984296f21e51c48855a6e31ca8868947292594a893932243c438c6b1855966778624639822924f54114927a5155115113f58c958c6296504b392926e5195218e2829b92931443ca49772ca31ca392917328e61ca487494917e535372ad43) (k 8 16 0x29c548c160c779631632a2344630d12e618234435a724aca0a861023444acb98a620ca3030a564fc2e6314a31593125a54b50418ca586b34460a8a2a229658d4528649462a521de58ca88a914a14aa198e09e5049f89fac6282328b49412246884090f3325ec9c92d18218aa593d27ea28b69892d252458cd12829b89e8d11de9485398e498b28a50c2254a88569464f4688bf0c726e2fc418b31fc2d25cc304689512ea86aca2548a91a22a2ec9c8931023442cc9ea6e1731aea196321cd484985f08e2ec3a83f1b221ca30ba937286a09913a4ef07f14a24c195510be548de9731a22145449516627a244b98d126e518e908d17e296a888128a4a4b493728230428ca897b10e68a1a16b2d2564a09de2a43162cd4b2b2a8a7e22a3bc5496524a5454951cab))))
(br 145
(br 138 (k 7 17 0x1121846c8911a257c22c489492b25ec544518bb16e5ecb785db0e55c53a8629260c7d0a32ae29cc18ce8b72b2a3a8a36e61ca39590eea98539751b26b90213e2b41849517e638a084a95f256ba8d1145102674bc8d14bd37) (br 108 (k 8 16 0x594b788d3022ca6086524246ca084c88d30a3142ecd754c54c8d8a295f1fc594a396e24262a922ca544484ac8611226289087f0ca0d42a8c51a228e0c521caf97706622d7320c28e1fcab146314318a38ab2ca5446286313228cb72fd4343427c558bf2a635c17e5255130230427ca9a1e514978fe17e2de4ec9f91b11235c3bb02184c886b9825b8489530c235cc54941dc468a30aa494a88a50a71ae55c484c5286328a894329235c294628d155c7309f14929651c299570b622c2345b8c51ec4f94e2ae3baa61021d23a8c50d13024fd251531825c4a18c5514694519450a317e2bc538b72ae122234355d41e4c8975265514352b13f13f11aa68d28e95244fc28cbd92f515711530b72949f99d18a524b88b999715a29462a8a908911a225e3a49f85d57f0c2234979a11a2a292113f13f4846095f18a345595bca08a091b2c6514a48a4b6e1a2604a094d5ec57c5294518a958a094918a58d5351d37) (br 98 (k 8 14 0x4dc6b92b24a5144ad0d1252a6a589590d32a2c2155992724b44294550454ca295933a10a2a5614844941d85f0aca565044188e2868d95326e2562fc5298e488638b714e224b883094b5242fd6d06132a2de4fcb99712a628e20c39a5ed28b99592e2a2a56042194548ca94b2644acd08893224850d5841cc5b8a715231cac91b0a92362dc4987314e2943d09310e28c46a8a928ce91b4e55105b87728ea486395725a1ccb9a5649451c92a1a1ae55c29d2b10d2e631c612362a631c55cc894b435612724955104934a6341ac7323625625e67c6591b2a4c724565) (br 93 (k 8 15 0x791a22042f86b31e31c338868d115a31c230b728c5646396120c54cb297b2725248694524a6b8908518e954c5d49092527e5050d0a90de1ec5289f16e24250c4a94e638929615152b1492b22c2a283d90d1a228ca71752722a4469450a7156119ae24d370d121e4fc345250538c7434b09061a2434878538875cccb1450b705e32ca98c705b8c729ccb84751c28c63a7ea18c396f12a12465d732da1222a440ac24fd0d4ac494ba97914e24c868551751712ea1d4ad21a4e48935d51) (k 8 15 0x15a1021357510d594928419252862ac1e441893286579120f24343088713e50412485264204868368792fc515210bf26e4944a94328cd104b10a2ac418531430f6308870ab2042b48692107b63c6389f3a4214a28a504620c4f9320d650c45883156608fe28a28c9b879116494528850e90e9234218bf1461e47f12b2642240852113f25660a1a10a3049b8e90e9182db87f2ac35c5f93724a8d96e2b210d26e3d89f17e329411824844ac9f8aa282104b28a992b242408c1214a9)))))
(br 135
(br 148 (k 5 14 0x2a63bca396d051875276c28931474944eca9ae24bc4bcd118248462a6e1a214a534a2a423bd3d) (br 98 (k 6 14 0x17133a6244c90d12f312264868a23a2112a38a9a5a5142d252cb3849042515a10a22d257d894f45150d2a29081f44485310632c5992614a2ec5195321c91) (k 8 15 0x14662ca184f9a264486883166043a8ea19772960b351c398b74e4908a4a5e4ed510e90b71de4bd451a207335c978a52ce2ccaca6e51c4eca39372a232a7a2b2524b29251de2865242b2a19122a52112512a6a410640ae62b4c114928a4b48d9212724ec9b9a21522dc4f85f8a35142fc8d8611a29c93b02dc4f8a351d432960e62dd392be4ecbb242a883d8a52a22a61e4b716624c6881c8692b21443f8a287f3a4688e6152328b491b31259c548a9982345374f4a70392a21221f45692127c0a261d3d4ec4992d1214bc4b421c55c96b0a3454325e30a34497893494810ef0b324cbf96728e10618c4947798f17e5ba8657c3a4468c39471d218c77a869d92f46c3a4bd94b1122fca485f9795c40a556575484608908c10bb4bc6f17130a2a69292114a49a6e12e3444889f0b71d2a984c9470ea494608b589118251c9092652537434d9)))
(br 149
(br 91 (br 96 (k 6 12 0xa927e2343e8af2be254204bb13d252365530952862042ec2085513e2bd2913210a264d918c4a4b289b85b2769e89f11a2647313b0e64f429c9089f21a54ca38e9364b3) (br 144 (k 7 14 0x5281b0e60c42149e8228550fa54430a8a3144104915a148b695915a27d4913d25212a314528628a64b54727e11a978108a52ea14e4dc3189f12a25ca390a0a61dc118a289f12a6b95aa98569d733a5d44386b0a70bf294628971cd7322457c35ca98a49b231463a8e1121764fc7318e9e9d21d222494894841102428948bf294a9) (k 8 18 0xc726e2860d62952917631821c3c9292a69e8a1a5e398b392d14e6b4c88a329614e9482cd2f1468a932163286948a71465483992d3026b49e83997674857c7318e0d6624b08952be1dc8aa5e4a4c894b0ad1321ac5cc4b96359ca193d2964485191b18e54aa21662fc11a448a186b0a914a318a351cbb06d28e2149293b14724aa48428bd8bf112a489b95f5641e43a8855957103d14a01a164468a714a5243583d0d42a849132a89b225e494a284c8b224aec80a56528ad484cac2225290b30821f4564d90520a618c3a86b0612544c912525152042a6948bb1121129e85d8855d4548a9844a8e54452d295142c64285531428c2b454a7a52c1cc2a92d28a1d4e91841d4a28a50a517e51459a8e28c46c8682aa8aa892920541))) (br 79 (k 7 15 0x48458c518771122ccd91294545d8949151692de504a596754c31cb09452a652c3bcaf8de97ab215254c5393d16616650c12ccb87b2a62cca71512a628cc38a715250c37976868358b324a28cb096d2be50d2922a252454654b291525a505431ae54cc751c20c4b8a18911434bc20c7489157c7f07d0a2504488e93bc51c639292a4a5) (br 151 (k 8 17 0x22a4a4778bb1462a61fc8d8c72522245daa236414728c6b9de1b2b690209228c3e91b0d62bc910529222cc74a423044846c8a91a25c458c9e96f5648a85997b51d3707f176276e28831515655f0790c21d220cef0fe0e62646592e16320c3997e12e2be31c8313712e51c3faa65484195e1221d43f8bb18a2beb388aa6e0ae2ec7328c7b0bf2520fe5d85d8d72da2947795a2a65783f8bb28c2944b9572b251c518d72a6122564c552c286ac91557c87) (k 8 16 0x409151de18e6292919d24a2b4748812ce25c5788e1455442f8aca4a8688a8a70f6b98ac94908b21a46d7530e5bcab8e586316118e6292914aa088aae64b5430b984594314ca71dea98b39431523143c8e91152521f4749022441644c8d10a70a641a1a518544948cb2ae57c5f8a71de3444894a2863a4ab9672ca6847791520411cb985330e4b43192916128ca2a8e1a72be5bc5f98314e484c50a71b2b38e90ef306364ab8e931e378b38a51de3a4810e92ce57c62937252a38f62cd3b))))
(br 165 (k 0 0 0x0) (br 141 (br 148 (k 4 9 0x1690c52a6a392f27e514b2a7a27e2fd25) (br 138 (k 5 9 0x24cb99672d277a7a4ec0f2204b72ea2ac2dca08d14f416651cb70f65fa6e1a251c34477a7a54d2f) (k 8 18 0x908d721a1f45688910e2fc3a48691a17e234499535a4a08c38d72ce2dc3a45ba4a27e2fc345674ecef1632a25b4a48a48e95a48692551c294498b716728e9dabe2a22a6af8e90ef2a29ea5e2ea2fc9094130a494504b19494f4242244b3126a3a6e0ab16e6454327e2349095121a2e6344a885f96e1fd250a524a9b81525ba82544688b4ace15614a24ce288754cd39834fc1529da6e9e8a0858c429972ac3f86b18e2989093d17e4fc6b8870f62a49290614a3a4e994921a5a5530b70c112a1e47488d4f4298651a2598548b70d121a5245b9b32429b95324d4729c57c778912d61b22443584b8af17e31cb192518318ea19061ae264528c6a38b18630a6042244b58c717e51d3b1ec3bcb38c7196514a892127e2c2514b395f4dc928b393f24232cafaa61614dc2988951c930a92a62cc7492128e4f40f690a6e9784dc991b2504234498a5112585212dcc5))) (k 8 18 0x1531a72c254d5116b15654c359222521acb39a218e2ecc589eb264eca995952435c5b8748de1f44186514627c688a28c72760cc6b13f38a5ad8350c2ea18462891544b08b08d94a42a6a393b1971222cc568ab2e2214c893b332514d90c728a364b28c28c72c2489473154908a98e514748d92529ead214a16e4c8e90bb146294811b2112364528bb344a39494b428ca98b332e52454ca497616658ca18bb1225ad15143272524d3a8e1ae2cc2cc3b8c23152914529a2145f89118a2b255c30939286948b0891455711d10fe4b49d89d83f8d968c5d89c96b076c58fa59c2ec338bf12e4a54334537)))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 71)).1, Nat.lor ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 106)).2 (Nat.shiftLeft 1 100)).2 (Nat.shiftLeft 1 97)).2 (Nat.shiftLeft 1 71)).2 (Nat.shiftLeft 1 94)) :=
(br 136
(br 96
(br 74 (k 7 15 0x5e4a493112b24629c598a98ef166508932746391b11b0ae31c3784991b23a438d715e0935bc1ec9d8a725e8d89f0ce2888d4f44e4c2949112204a98a4850967166a98660aa2041c8890b21d47b13b3425945387b0318ea1643d8bb57c59a3a2340c4448a595f4e49088d0a70ea594a692d0be2bc59863136a79de2be1ec2885d8a12341ec3f87516624246a2e53c51c9591d11a8da7a29a54caf9771530aebc88d14f2721d53d44ce3) (br 146 (k 7 16 0xa992f21e5244849d89f2462de4ed2b1566c84e8a12c61cc438c5a4653c4ac97a262fd290a12422ac6b976166484578ab1367186c8e321e44c2e258cb38d71021cc498d648448d1327c44cc797724663b2e2ca234c597318e4a45789b13e58c35d5314210e15c21c9e8c713e2ad6309f17e59a5e0ae52c948a79c613e2cc50aee4bc5fa262a614721ca78bf2749585743cef) (br 178 (k 7 16 0x9e8bf13d0c6458810e32de4f4b988751ca984ad3d12638c949471662fc4f4438e34751b0ef27a2fc4c49593d2cc49a1e25a4744993d0ab13a4a4ef2922ed2f15728e21c1ea462561c62ec498718ee1f45090e8b8948b327c2cc4752b2ce4c44993d04e92952c409851294c4718448e30b643d3d1ac224558af11a2742ec6c8d71122288121c75) (br 186 (k 8 16 0x45ccc94911a226a6a7a204a384d88d1324f4b913d1763bcab0a711a28448d471664ace30ab1c62051d04109a0c4224399130ae2ac5c9321de4ec96917246134559472f2288908890ee3bc4d8ab23a3641acbb0d91232e48b8ab18e288aaaa87789914e27c448bb1b231c2ec408c713b14e718a99b2908408e31422bc5d90e0b22accb98111a3645d8af2422cd170a12824eca5887262918a98811262ec43a1e32e2ac8e92d1769789096d29a2bc4c9391532422bd7929618e2bc5c8b34f44f8d944c75) (br 194 (k 6 13 0xbf25e10e2fc4bd2128247496a561b250471a265242cc878ab17638c578719421124988993e08b166538bb15e24c718498ae2ac4a49f1a53d0591422244f877857a564394f1291c645d2104744c3649487526555) (k 8 18 0x351712522520c4368e35e4c884d5f44a4ca9792825fd4d1950b2c4890929142d2890913114534898e32520da1853d1791b21b212c508452e4209294848d23a0ef21c5048e9312fc8993229621c5f93d08713e62c358b38d70d666d5d1b42ac2291718e57c36ae21de44c9595f4848e84d8a131625246d5d14d27e51d7106d1562852106713645c2b9211dc242364358b92344285393a4f89494724227c4986131c5115416c2694b3364ec8d9231632ce54ca795f1de03a6e4b49314a44b46caf2302126278a10d69ea261121ae48d9f21c44c4494f0c193f44c438ceb886c89185715e718ab18e4a438c8791b1de52c918a593d2ee5051367d2108710f4f51d1d44ac7198d2f24843e84d0e326549))))))
(br 107
(k 8 18 0x2145989f1de25e5049885d9312828b88719710eae92527e44ca688b9972244bc9594912551d5320445c1d9730a654448d151664f4539560e60e621cc1a2a48c898af46c1b41b5550fa1461d4468aa0de43c598ab24627c57a4a25e2ccc3851ac648c8da2a9480f85b0e91462152323609f1d44695324a2145bca794d24a08e2842888d57d0f08b0a25dc2acb346d3d0908da2463bc4088d1545745c4ae913554408468310a22a9120d52912f1560e913e8b8ab25e5984f8538662fc978471562cca30a30756549491748d152e444c9788512f2263a9230af93127a58c6f0b64bc504a785522a4a44bd252629188a92f112584b392127a8b93e14648c3695625613e4f4448a2538538978a748c8991a07a1e41e4a794d2041c4989134a48d8ab09192f46c474d494f29a44c810892ac85264d9)
(br 95
(k 8 16 0x1048d28224a4a46904513a23429c5187b1023f83d2e42e49490f1b24742c82c9470fe5193244c4ac5591b08a0b22e48e9b210c4c49292f1612522944e91d04e14a2752f4aca311503d22a5c86908e84b14618453877554a50591464e89891d09619c9ca36718aa92910a4f42596513a60c9793944cef12b342554928b08ef21e7485912b2aa0b27189d8ef25e2564a440a1e0f4d923a085364718a0a923bc9c91d454899321651de949132365247194a598428ab24a21e2565bc8790a4a4811292aa3a43f8b3295211131c62949085393245495)
(br 108
(br 76 (k 0 0 0x0) (br 93 (k 7 14 0x928572be534539132f247426c0a652c9f9463e92108129657ce90929c658494a262ac2ac24ac58b24a453c948fa9784744d8813a490a1e7789793b0e918cb181ccef08e5181fcce9251025e47494e9181bc4487f0ee5192327a7193e12125a1cca68e31f517) (br 137 (k 6 10 0x5949789f961544505212522529882044d8a55952d06b2629e897a4a2e229ea98533562a657c8b1662826acc183f95f1de458b31d555) (br 139 (k 5 8 0x1652521acc283d94114a9689da2a25651c598852ca1c61dc448b32953d097a2a38c9e8ab12e21531) (k 8 18 0x4541d8908ef0ae4c4748b30d64b9730b314e4fc778e30d62d8448af13a21438c3c92e1662042cce91121dc2d94a1e828c40aa624222446a762a61d21d55727ed98a618328cb98732762caa98b995322c3a4a98ba8a70ae258468aa1d49f1532ea59825c429460d65bcd795f276908a889d3a55d02513a26c4f8599892942aa5ab880cc6cc9f28229d4708b1465941a8810e32944287557c7f1212624a4b28949510b353cb0a4a2c25bc9ea82454484a9abe10a4549e8731661662b8a08b327a4c49594b51cef4bc29c4d88d1de5343bcd79731569e93115f4bd1b12b12d14e25cd09293bc26c3a4a70fe25655496845a7ab993125e398ba85114a28e2283a94b2763bc9889da564f8a586b2769796687865c96ae24a45552130622c22d310989411fc9f95730622c6b0be24214662c98a565389087738d23)))))
(br 92 (k 7 15 0x5744595f29e11c750792944ad4913e1de1e4b88d697125e8989593e25e48c7792b2252909f0d61dc3188913a2644d8959311852ea26c751544ac9c84f13a1e4a514f49427c4b816c7524a2947f4f41fc3d8573422244d89e89f2564a48b9252765c4a391a5252138c2349e8a7a5e22e9d91b045c978ea7489f54c1fc3a9c648d15) (br 82 (k 7 12 0x1ec4e92923638c8b815a2612a1bc438718ee4f4544a792944c55aaa59c2ec4a87b13a25226c89aaa59c3bc899c62389793d0a645c918ca94f29a4fc8ba2612e2044a84690e12e21c2044aa5a4ed172360ee21d230890ea4f415a26718b18ae89b29e204e323648c38cef4a4a10871125744a8b39de0c626d1311309b3226152f4a499) (br 78 (k 7 15 0xa78872462543bc45c988ef1d49292351c1fc3b89708e24a1b4c599b44c4a44693b0751a4259662e657c9b24695848c97893254358c586f1368997608e75cd18a3ac64ec5c42599134e53c4386aca3a7659a562c657cbd97345c919133a41ec7186b136246a38af93d1d24bc8b874a4612a62d132ec48c40845292156aa85104a1a44f4951648909522622a0fc6b1d212c9f14722e4bc8987911227c99) (k 8 16 0x14722e4ac918a68b993f25e9ea260b2484408692ca26450454c9894f5941fc9c9795541fc8989b0d29e8da242308b394f29a28e21cbb88d65c3c89686b0f24acbb04fa26224438a091b246c29211132421b451090a7a51c9d91a525551542cca792317644c1b438a7a534308ba82d2a63bc899212925342ec34a7a4b4551230ea4392a718ab92b2ba0fe234aeaaa0f22621447795957c5506d4952913d10e3369d84daa651c4ec9496616657c0dcd192b3bd2f03f92f2cc5d84393d11a54c9d9c624d171672be51c4e49492f28e3a87195f0964f4a992f4ad1b07710e4bc928e948d15))))))))
(br 82
(k 8 19 0xa62e45992314926e4bca593d4741fc348af13a264598b903d9de13a1a4e31322cc5cac2388e90b913a3a438c4b8af3bc4d85c9162cd410ef2263a5210750a61fc3386115e1dc3bc3bc8988d25e0fe1dcaeaca4a97626ca104085d0f248cb197618a0bc5da5618a2ac314bb14110e1444087488758c908c623a0a69793d1723a4b98e67782bc3b8af9025d8ad44c1e4309412924f44b8ab11d21c184a08872262923143ca564747703f9291e43e93e0f25348e94910e409c632e26e5749e9d25041291318a599b21321342d96f27a5cc5089693d2e63989495f27a32e3997313a9583989b26e1c4b88a91321444091d12d1023065092a5044382691d0a10a125537282ba84687f10e25426c269722a53d38c1364f40d9a5086398bb0908b913ecb8994b5130b909d18a0e5972ccc7)
(br 142 (k 8 18 0x13b28e13c3d8429992924349c941136438ab0752aa4b4a4a421662ad3d1972564f43987709527a27cc987724cb1840895156719760e258c498e30fa4dc0c44592115e24c5589f1024290d0aa2cd290598e92322248693e38c55852ca2a564fc9b87125210a52438b026445254113710e608e3264d922a11a2bc4b88c93725e31c9929613225c4d9d227228a1124aca290d272ac9c65541a44cac23a49e8e21321120ec9b18e1ae29863853252465632e624c2144692925a1a49e86c93b2924dc1e89b1264c9c62364347188d2cc749821b24544348aace11231c4988d1c69e94b1d2a089489313b15e5259d11a1d424c6388d0ea6084591b0ee6c86c9663a5213142ac8c94127a2a61e4a293d13e525210812561c46c9412368a84844986b364b18812ec7183a8892822764f4969c64845d98e5688692b1022a64f49318e58c24c579654a4a9) (br 148 (br 138 (k 6 9 0x2ec6b9412c6132322b297d15e55c584b8a729586c92b262584a0a6e1662aea28638711325c53912b2462cc6b93943559) (br 98 (br 144 (k 5 9 0x5097f12e26cc491b0a1236a092f024cd91669e9452265548d) (k 8 17 0x2ca64ca298526e4b4aa84ea4628aaf84c92d1ae59450aa62ca142604504b2a5ab1a720e32aa36553139262b2ad61162bc428b6a722e2304a99314ad570a10aa5746c9571de2cc304a08ef1662a655c9c8cb96695a1a2aa5acaba262262ba869551ad4b53752c44ca58c12c25542aad893915725ab08ab896b02644aa9612845e4a292d2aa60aa63025848695d182b2ab230a2ca988b695f2f24c5130931de9b8988b293a31c364509790d2ae98551435a9b9654b52f15721e2cc5789323625c52c671131266b8428c09310a222cb911a224248c11d4174ac8d90b322638c6baca348719131660d21244293928422c891b230238b320c61244b88b3022aaa089582494227452d411a46c8716144e4594879a9161124aa897272468508491824e4750b90ea18e448b288d2744b8718c71124e44b9420eaba0f624c718968c092d4e4c70d90ba52caf92d2aa55d411653d)) (k 8 14 0x12d21a55ca993f2725644bcc49394ac6086b92b31232e4ad2f3224fd3103d1422fea08ae83a9e852c9c9412625c486aca13a0621b44e9213041b4c70a11ae2244c87113a09e6093e9687189f2963bc5992b06b1264b4a693d31d575544f44e91312638c57c4998e2be1720ac4e8c12be408692626c8a68b94b41dc498e307705d4f4a58871d457c4998e13a96aaa2a8498718ef21c4dc778432c628449a5e2cc1124f471899554c792b12313e24ca687d296ab85db02898aa89f2be26c4098f1669089593d26e2ac898899662264bc908fa28252c9793d0972caa294721e5c8a29852c638c4bda116113e4ac9eabe1f4bb36485))) (br 76 (k 8 17 0x2ccb09232721365858911a18e24c3bcc15942044494513a1d431c4b94510a26c3898a11a26c4e487226609c63861c6898b38a14344bd3710d26e54c434609372bea28c55243a860860a8e969b209d38c2842346729262a2a1de35c8d8c70970be2844d87f07631d1314b25622c898c748c44c5bd6d1de5989308711648c498c71d2a38a98ab26e3a48992d0812be5749f96d2de6149b94751444cc10b3236629b22721deb3863a8a2b44fc24c628630d6918d91454ac3146caca899c625e31c9b8d9455411592ea22660859c9794b2de3b8b88e92c2614a495a21a3bc9b8b30ea608e33654d) (br 166 (k 7 17 0x8d9650a13325b4a39762ea4849d88117262c4f4cc96513d57cc598255ce31751c65149f90d0ad28a38d3727a6c84e9572e65943049b913152704b698d232514b295f17262ce30d726e3a4b696527a6c85d9491d24dc3bcb98e9594718ad20541) (k 8 20 0x26e2965743a8c10da31257cabaaa08a2a457921276594bb4f42ec499131662de10c918d70fe5c8ae92316624cc723612b48c60a1a126304508891ae26c77a8e11625c218c113a19c0f95323631c498d71532ec2fa36837226664908bb64d3d31451c9b9631552b45fc358872422ec3089d0e22365bca393f24262b022d248c9f9632aa5848daca51431c5683047513ec096524c59c5484d232236604bf96f09a2ecde9692ea2a53d0c54853b2ae718718bb22610e26e21473156ba8898871823a497aca1c62ac6293f050aca48456a26a285585daca24c35ca38bb3153d3644ec7195313b112174979614dcb889ca1a8a8a59371de292908958598772b25d56528e2562eab29471d44dcb294725610a684af97544d4514528e5252d3642b460860aca114869c613b26226c77983166978b945481)))))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 106 (br 148 closedC1_1 closedC1_2) (br 100 (br 139 closedC1_3 closedC1_4) (br 97 closedC1_5 (br 71 closedC1_6 (br 94 closedC1_7 closedC1_8)))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have h131 : c 131 = false := hFq (131, false) (by simp)
  have h132 : c 132 = true := hFq (132, true) (by simp)
  have h115 : c 115 = false := hFq (115, false) (by simp)
  have h118 : c 118 = false := hFq (118, false) (by simp)
  have h126' : c 126 = false := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h111) h117) h132)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h126') h120) h133) h121) h130) h128) h122) h129) h131) h115) h118)
  exact closedC1 c hn f1 f2

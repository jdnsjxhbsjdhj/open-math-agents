import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Lane-parallel `reject3` branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4`.
Adapted from merged W(3, 15)/W(3, 17) lane-parallel `reject3` certificates. -/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4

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


def rootC1 : Nat × Nat := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 126)) (Nat.shiftLeft 1 124)) (Nat.shiftLeft 1 136), Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (Nat.shiftLeft 1 127)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 125)) (Nat.shiftLeft 1 111)) (Nat.shiftLeft 1 120)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 102)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 147))
set_option maxHeartbeats 0 in
private theorem closedC1_1 : ClosedState 238 (Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).1 (Nat.shiftLeft 1 119), (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).2) :=
(br 90
(br 143 (k 8 15 0x5e42dcc312e2942943987923c4a8618fa2441e44c8ac8a50f22085189d14a1cda912218631cb909126a51c9d84c86931418429165644a8b0a329310670cf25e4e4bb0ea2a21d44e85c89d714650d50c31569f92f55c276618a11163549118b25e4fc4fca395f25eab89c8518ab18662c3a8d64ec8d8ca1862ec57922cb8c592f26a46c9d8950fa13e1486194718e534abaf2c28ee3224e49d89c92f28e5b852daf30627e56ca893b46ccf14727648c4ed3912f26a2645acae9594e4529566389d9572724d4bb13b27252c9f92228e46c1463295727e9c891354890812a21e4ab8bb1222425c8a10ab04d2449a8812362e490b5218e2ec4089a91b10251cc6b5223613c5198308717663912c28979af1220ee025352426a43c939674ad) (br 103 (br 178 (k 5 12 0x2b650c9f97f1e619c3cc970b933a614a19616f456caab5231c5b939) (k 8 16 0xd393931e296af88d94b29e3ccb189d8b192636c6185d9a63baee0ad28c464d30d525e4c48c8ceb389c92f1932961a43ea364c45d96e25e8b8698b08ad14b5553f089156a093b0d32be4ec4d49d8ee25c2ecc71bd2c6484b746c53c5985999b31a674ad13e28631cb394108db0a6754f58c61c639af1a6282a788d97eaaa5e2ea27c9d98529a8c93954456cc18772ce15618aa592e27e6644b86b156518aa93929e50c3397629627652cbb156638d38ae93f584a18a18bb2fd310bf1e65843cd4d0ee5fc1123094b17227e5fc7994b17f1e652d9532e4b8b09635dd351972c22ed310ad1760973cc5699d31abba768d89898718e59ca795d27e8c8ba8c52328bade15d28cba83fac60d55749c9a635e0ce6995f1ac34cb095b172b58c71412c217e07eb0a6245c8c93952c584ae88717223c2b44c98e3cc8ca76262634588278931a65c823c3585d2e4912ed47)) (br 98 (k 8 16 0x4ec6d8f30de5f48691b25e2b2504a59632463cc2ac86a720962747991b5dc8711b0960f4a98919e664c2aca9a722724bcac92106b4c455cc32ecb709c9125556714124648497a2e13a5a46389f92b3325e44e8c75344854121a4bc22c5885c94129a95a6226248ca099d4e54712e0d62cc4a8b11952864ec9593930253446d0d0fa448be9210215643e8979626057913225e2ac8d8f324627c328c698728e5552b2e55113f2365bc588a897254c2e4a69412d2624588fa20c5099d0873025dd8519d282918588d3132554ce8a109d4ad392f264565) (k 8 16 0x2c26043590d2322cc465591192b26184b8b718e1dca50a51195e4ac89d93925ea188f21a4486395f12e1dc3cc559121864849590a274b914f0461ac868ab15a2fc27c478a51263b8c324452ca995f1b64bc8d93b049a764bc3a8a517eab8498c312f276ba8db19c434568a11571e623cc3136294af96e25657c8c92f45d5b15d2ea274a78ba8b910a2054d09d2728b84495113a53c3a895a2e5282391711714a5f9193cc4d49888314d2ae508c71125b83a90d22e58c9f09f27623c798b757c97a8e0ce294af9171122fc4889b11e2ba3cc958958b7146a58af2ae4e44bc2acb98412c2aa89f25655c4353934c4645287511226c4897625c50c3e85d9192742dc9a8bb4349c97ea884d9192ee50c2bc5d88b2741162093f28620c8113526252d0d07f1162bc52cab96b0721e65da1a5f830cbb0c213e20c9d2ba264d351cb1))))
(br 76
(br 99 (k 8 17 0x6793d14238c4784790d0d24c45093628255ca793b27e284af0c313523ea58b49192e65aca584b1162ba9f9574ec4c4428b91422949b0af11626ca186f0bf18a4992f19e3aa8e0ee53c9e8e32622364bc9d93126a4389b1311b21e46986707625e4396b0b622c43450936b18c314b142314458bf186a390614128e9194f13d4bc47c4e8c56042ca544b598a18a8f84da5eb685f93d18a98a7227a47c6199108250c5986c84e94b15633c9fa3e5048d8d48b332250c4e87189d2865c88f4d4650a59662ac19c8b0672de4d8af1d48c89e87912f26a46c449b234e30c3a93f0fe2251f294ad) (br 105 (k 8 16 0x8715e2148b8a518626a30c9896210e1ac6d8cf0ae25c4f91731425c518851b22cc578b15f42cc8f0b32fa4bc55c8c94d2f250c9d93d19e4bd170752fa2cc488b115e4b8772ac25c558244458970ee5184394a5f84645f8971d452c4388b12e629622bce31573325749e8492a26842793525e06721cab89d1621865444bad61628ba561c64ac1cd350cf262428b1244b90d91c621cb38ab0c510a5044ba5e4c421ca8a762aab88a892f0ab1b238d414ad1b) (br 87 (k 6 12 0x57c4e4ba9121c64e5470570f624c9722e12e544558e32ba4e48da6a10e51c8684f22e46c950958ab38ca504ea3e43410ab780738c55cae962618b9) (br 108 (k 7 14 0x6706725ebc89713125612c418ab14a458bc95123e4bca7a365b88d8f32c64c4a58a30974f4b308b13615c3f87b10e25c559171552624e4978a793a4ac55a7e2ea274329852ca1f5570ab16e4bd1b2fc07510a5ac9d156518868ab25c28c5889510a5dc4d4a08ad29e5b87546ccf) (k 8 16 0x22e5348f93d2621c61ac5592e46cb709f0972ac9c96b36c1bc9e94b2cc5949c8a507616c5c88b11716613e2cc8b156a585588b12e11625ca693553c9ca7e1b62dc978308f32c45349898a8d97e1e64649a85589729e9f8b28b58ad1229a8b8a625351b22e678988851562e4528569192564f49a83594717e56d3f1c6a5813ca52ae214558fe618958958ab52c4c497a3625c21c6049c94b2a62ac428fa27a988a514126238c97897a36bc96e2cc2cc5589887546c16c5587b2d651c4393a26c4884889708a10e629626785c87919e08a314b58a527433ca3a320b7282628790ce9192b06792226c559412ba9f86292f19e25618a54ca8941256dd96e8d97e17e1ac5b9430b921a5ac3389192b06721d6f116628812ce0ee8f86296d0f6244b10bf33c10a294aa922147214ae8b123e798869a32ba505390988328a52629e93a20458a569f8ab30ca3)))))
(br 139
(br 105 (k 7 17 0x13a2aca68b928e18a504b09b22965553d1971aa51c6c8c52de1b2ae85bc9e98a5f446885142274a389e8791226aa7217e4ac9e90d1b2604aea82918b194125655d1919e2ce50caa9412722ae694a38bcaea194aa8a39552ba4e4d518a2ae2ea51d611aa4e5994f5210d52ae3149c9551b24352f) (k 8 21 0x9c9472f24345885693b2862cd1f0b72862ccb097923e3145ca7a23e2749593d2c2434d90b32422fc8c92b0a52765d46792b3642ac798b312a5d43487314a2965949597e1e64acb08b2a72504d92deab92e18a62ca59392fa58455cb794b19e56ca3959272534b497d27460cb093b316554beaea58ca08ae95716f2ea338598b8953166a59592744584294d21a554b296f0ce27462a7227a54c5d5692aa9da3e31631456cbe8c52a6a08a9a7a27aaa8629533322fa5554d2c62745094f2d2ab8628a14e52b2322324f419c86aba3163143389d27a9ca5e5d8ad9532824649589d8d518a664c59412725f43649ea562d25545693d47c8caae0e647cc18c31765342ed4729e15a3646a8b957460cad8d52c20f62ad5f186ab8b497d32625ca392319d2cea994f4e42c46c8c515d4e43656929a9d91909e8d94e4b095b29e4eca396923295ade2ca51c919670ad18aaa94f1211aaa08a08d52b6958b958caf))
(br 97
(br 99 (k 7 12 0x2762ac5d4bca422cc569352624e42cc5c89c883146b98458ab2b420c478a51563f8a114d27e1ac418871c311620d3b24d1f1391350852764095a26a5b49893910a5c4a10a126a2b498972294e30989191192142aa764d461460d352aaa689a85514a3244eca12acbb0b30f22ac47c4d4792325684289b2aa2cc464ad2e4cf) (br 93 (k 8 18 0x29a36c3cd832e22c250ca795b28227aa586f4ec2a25845094d2aa9d93d2ca54d2b13b2a61c6a0871aaa9885c86b2f26944788530a595191852624f4a5a3e29e574bc94109d1c624d3114b27a53d2b09a93b085484a0aa24c45349d89885152c8691613e26cd31dd771872625c48c92b1792624e4aea9a4ec5d4b090d13b35661c529bd2a2464909412725955916d38a5dcae8aea7661c5682386733d9b52c356b994b13b29a4e449a6227695ade19e2742288f2de4ec9c9a6a38588a89395cc3784791f23238c98ae208e7988f8a79951e6cd8409611e655ca78ce27247c909952e21a4a0ab2a589584e9712c229a9590d1e6a79535ecb7) (br 105 (k 7 11 0xb79872464645e4cc9392de1154711955c2722acc890d4d4b28b78671724aca52c44acc389c8a14fc418558b49552fa1722ad954ac2e46755c204d38612722bc588a594d272cba8e59cc513930e1dc338b0ace1625845c83caaa5054716114635420c9d15627c62a42464cf) (br 87 (k 7 12 0x16729e2464f4aa9224aca08958b711629e1fd231b90ee5590a26a2944f51f15aae89187b10a27a354588e34ac0accb92b2ac4ac9e9b62764d49896127e53c0ec4795a2764d453c9193b2c44c4c519d670c52d24d49896b17e1c653c42a56a3ade07e2dc8f87711f13d162d7aba4e44fc9c91f2624642143f89d0f679b0e1261e4488ad14a1b64e8d52fc22c4a9410d514aae8719970fe1ac8509e0fe2c4772ad57) (k 8 16 0x4d4b29392b4628d510a306338428628833164ac4783761d472ae2b24ecb987196b276ab8ab8b747c4e48689e9612dab88d5276534434b09871422f89a95aa388f95b30651cab8f31062b44f4b0969694316bb8b72b64ec4ecb88f3256354b089151d4b1352ca4f455855b4653d394fc8b0628b108cc791f09d33c2e4628b116c508429532ce5dca38799952ca588c50229624086288f33c4d90e0b90fe33c4088f197354ae90d2c2a3833c6d24623cba8c559c670a696259c67d1f2dc2c4ba8ee0da2dc958852722ea62c62c3f8ab2963b87996e8f84d86712a6784895323e23c64422a6a5945296216e1c4528b10c22149c99f19e284164798ce2fcc54fca3)))))
(br 160 (br 62 (k 7 18 0x2dca693f2ae594594a58971e612ea793b25e644bca3628e25c9193954c34c18891965644429793026a8b286a8712145f8a5324408908d311627c5789c92e3225e44f8af5342722bcd68da644bcaca2ba528810e22542bc9138c46c40895122324cf15f3224c4ab8cf27652c2dcbc94b12e2545295538c46c5b8af12e5549193954cae9b2236554959391562bca1) (br 55 (k 8 16 0x1512ae10a34cab2a62a62c246cab57c2425453d1c656d3b19f2f64bc13da70c929a2365348c8ce2dd5713b29a464a992119e38cc71cc484529351a62a22a6ba93d55c91136142214aa8c52ae295470972ca4ac9d89aad2554ad84ecbd92b2942945692218aacaa214a34c63a4251c664a386c95b46c6550d2ca2423cc62afaabb921c64ac5d9350bf19e4eca78c72b68d969242242ab89096528e4649599235451c2152b0d22549d95726262b020bb10a4489b0e226a224911661772ea57cbb16315a4ec9109d8e32be54c559766c94729431c5287f1162444b8bb16650aba1b2254568b31361c4488cf14725e5ecb297612233d3f0c926a51cb298e2a2484a38d52caab84f87134d39) (br 69 (k 8 16 0xbf2bc4f89b11b2ea468910c715626c578912b42c29e95b2be2dca50ab28431d470c728e4349195917e2be34c4fc419232be2fcaf2ee25c730b718e4845d91b2942dc31c358b31cc448638bb12e5290221a12b29e428bf28e23c868d514a5792332431c51c8910e4ac4b8af284c509b0a64ec5687f0c95845584d4228d23145f85111a16448a6218a53cbb9474ac52c9f9310772962fd2b2768d9b21b228455881147294338529761462ac4389f11a3645697e31ce3) (k 8 16 0xba87712a2ae3d8a791912e4989115f51c9585d8ab1c64acb71211264acbf0a510e34c598c735411e19c3f8d312e16c349122fc4a821c4527e19c2888f12e1b24a8691cc2ac50c5f87f0f619c959764ec2dca58d92544788712e5298a11e25cb68b31560932cc8689b28e1dc9109d89724c5594a11e1cc5d8bf085087244ab1660ee246a593f29419c973642144899e14a33c798db16620c43885314c90b723634c339571b52be3cd4712e1562943385d96e24c1b4528bb31ce30b718e25c31c5b89721c16e2aca19765298a2cca1)))) (br 69 (br 181 (k 7 17 0xd913a2cc6484e95b4846a8bf1a636c5545f93911b23ea58d34c4324ad89d1aa34c5f9314ac5b48c95b1aa9d8af91f13a5cd3d13915e4aca88d31b64f418a718bf3061bc6d91b1a64b92361c1b62fd5723e12e2fcd91a628d770770a5172698d91362b45f8c90b92ba2fc9c86487758caf51c55c9893927631e1bcbba4634c47c364ad14631447caf2acc7) (k 8 24 0x1762a24d49fac226a5d4579aa15e2fc4393538c2ecaa8a5abe2bc6c8e31e64ed2b17f2e6624cf99329657ce99bf2564fcce87f2ca5344fd5b1c65e51b12b4642cca193b13d17e1fc6c94b4fc1ccc095e918ba91b13d10e60d3b2325946c8c1a4638cc70af2be31c8c9232764ad4708f13b26a53ca195a2144c4719422722dca393b21a4d42dc4da626c85289a88514a61d3123227a57c50966698ab93f28e5c8a396526a43421cab18746c5b89093523628c5795a0ca594c194714748c5b9725f818c52d471424ec4491912e1bcad1472ec2b4448bb29a2e44996e1125cc50850a465598e0ce27c518852ca224528a13555d)) (k 8 16 0x2d257c8c92f09b2aa61cb712f2ee61c95af629a2e4799612764355713b21a32e908cf2322aa9588697927aab96525c2fc164aa9765742c51911904eadabb8d92ae9d94d15b4acb2a3612e3649c95d4fc1445b9470d22e455d212322ae4bc55d3d19e4fccb8e328e9d96b2461724649d8cf32e5349094327e5951b31c51cb28890af156698a51e625c1ec468ab10e25c4f84f92325e51ca52fc9c8a394b2362fc578972dc51c5288313e4e45dc5c94727226a4c4ab89aa725797e2dcb10b90b727265c9d9852bc3a8b347c4d48d90d1560aa28e1849c8ab4d4a3172194428971aa6789797314623cb28e314a6c8628cf0e32761d46792e2cc5b49d92f2f246486895a9a3551b0db2ae2726a89b2364ec65cad89093b2c6a38aa91b276484a6a7e4e4c512128e4d4ae92316e2748691b1725895e16e2da5552b19e0ee2144ba5e4e4d953c7d)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_2 : ClosedState 238 (Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).2 (Nat.shiftLeft 1 119)).1 (Nat.shiftLeft 1 139), ((Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).2 (Nat.shiftLeft 1 119)).2) :=
(br 121
(br 93 (k 8 17 0xc52aa21a555ab2f61b2ae8314de97ea589f14b1ca27cc395550cb78b797514a2ac5c85b8bf52d3d0baaf664c2b55714748c254568b92a6aa94b0ab98b12a4e95528e56c72a8658c54cbd95b2fa52c5a96315551d414841562145c9935742b40c57b1565d5572aa48c5ec91a865f4c39692c68f8628bf13a6a4b79651ca5a4bd95505589d224b1a864f4314369552ee33a1fcb49551bc434a19932aed78bf53ca38b188f2ee5ecb793d13d51d2111f1b22c655c8f8cb0cb27d6f48d39) (k 8 20 0xb518a26c7295b23e1ca5589f1b22b62fc618a08c352cb70c993921a2e51f12616a1cccb0930fe558648a387f35623cc515f25607e1fce9a9e23cd90b125653cb552c0f49e88523e23e214c31ca32c9f22c13a4acbf16e57c4e55727e18627c484b09af28626c9597e2ac59a7a2a62d49e8c92f632c5f89e8c92d62fcbdaae8f8b29752ba30c958959371962cd392826c92e16f28e9c8558528b11563656f1669e8314c58bf0b632c4e8b38732465acb193f2ac30d6f4e45c8ae89706e30c4e8b911662c5596b28e54cab8558d90ab55d5f4f51f0c313a2a62e4d78ab2ae5e53f2be51c9195b09727248c6496f0aa962658c34f4a0a42464554c08d92de4644f43146c855986b794f21a9c9414acaf))
(br 129
(br 153 (k 8 19 0x13a2c2274b79562c22d47289e8ad2c22c27287767d4b0ab08f1360fc5a98a55d7313d2320f6cf8558c913e4ed3f25cb38a693d27e51cb795e1ca5849b8ab1861f49f8791222c4564a68c18912325749e89f0e6584558c92c459837976578d913915e27c5a8bb25ccb2b629a50c8c87f0551b2ba9411762b24bcb59732745653f15e0ee5cc628ad2322bc504a59212725349d5f460cb39210bd8b55cd4d0ab12632c5d8af18a9eade3322bcc39212fa4644ec9eb060d92b464a82b08244bf9392d45d84895e6a85d8478af18a5fc5da7a2ba4f5212e4cf) (br 151 (k 6 13 0x54c34d37173122aa8bb09f276554638cf14f664a98b1574574569552d64e4b98d3162ab8aa98b2ae564a995f4fc5f4274699552ba33c34c4da7e9eaf2171554588a12ae4fd6f) (br 140 (k 5 15 0x559631262945889117e2bcb497d2da5349f94118d0ad4fd3d) (br 155 (k 7 14 0x3287f09b15e2fc9f0c7354498458af0d35b4a50bf1365884d9320fe31cdd97317e24ca596f27ea68b913f2be5ecb792129655452c52cc531c2bc5589f1425bc4095516d14234cb997f17e5bcb115a65a7a13b13b2966298e14f2b254cb292132627caf16a2da54cdd8a798f23c9096f0af27cb115a65a8e2c654c2fccb86f27e6594b14b51c2cca795315a15a2c469a8e9e8a3963504d9) (k 8 18 0x12e1bc4589b1862e457857aaa54c9c8af97f2ae24ca08912724e8ad15329e55c63cbf9431a655cbaaaa15750c5784f94332d5f2ec27427c62972584b116b29a53c53d4133258461c568912aa18a69a96678bf97530e55cb58c51575cc2bcb08b113a2e4b5abe18e30cc78b097933d4b14d302564ae96933a9c89e95d2aa27a2944e8a116a13a4f45a99e6a8b189d54d4118d34269ca698516252d3b51c294c38cf1722b43c8558c32965c4c395f0ea2b46793a24433c6395318653caf0c30ce55c6794f18e274bb1472b2584488b516d5a4ba8bb4ed6f04e8af2fa2fc448c915aa08568b52aa3245d8af30d5b)))))
(br 108 (k 8 17 0x1471ca2bc1647296228e4fc59943296528958bf3142bc6295d29650c9f8cf12f4cc59c4387712b2bcc28cf5bcab08b27e25c978c588511a6144c85286b18ab295630c578b71662fcc70b139a2ce2cc3294318a4c8a516e4ac9785592b6749d21a18e2ecbc94313732c2445d96613a4185d9790b250c31c5799618e5988305f96f26650d3928e20c2cd2b195650c71125e4a18c310e51c5d8971061662ac408552b24e891083264850af1322fc638aca6e62a7a10630c559392da244244599910fa4c8b086718e2e64ad372944acb085782393f15e2cd6118e52aea17620c4b88727e4bc5785593a5f463b2a27a5f44f45d97d186274af0af156638bf31541) (br 103 (br 151 (k 6 13 0x15626c5cc4d98a3549f8b51764ec2d4aa9735648c8b906a897176a084e8d521a615394cc574ba8d515d1aa2e49f93b5553d) (k 8 18 0x2ecb79471755846c4b913f5f45fcbd963376172b08b08ab352a585c8b516e5e42e44185f13a628b88b94357353415e628b70bb2d452c4b9471762dc2090216a104910aeac651c995042dcb597f09917f2e458a862fe354b318a9e8368729470ac0d22fce518b51c628a6a3219351c629614f47b07f232a18a38628af39451ca198112e5f5191475049ea662fe50cbd94b4fc5fcc9ac62dd3709b0fa5647289114b3164e8851aa1661f45f9732d42ac3589715e26cc51592ca674b386b18a554bf8aa95931221a2aa3e8eeb597b0d526c164b5a96b785894316e1322c58533aa382ac4e899296628b3053564aa8aa9229e817cc51221222645894b59c5994309712250cce8574dc6a82c93a2865750d0b32863553d4cd391431aa31426cc713b2e427c4da6e1ca25c9c859a9a4fc2c45a95d1aa3154b2822964e44ba6e998408b093a2cc4dcc589b922174228488d52e5552da5d452cc54f521)) (br 153 (k 8 17 0xd44095909e0aa5643e96a2cc19c17c9c96322ca50559861064e4b50ee2cc9d13b1421fc3d84084b32c4e85d17514a3544e8cb2446186a8911021fc1fc472fe25e465af26c244b30a11dcbb12f156274488598448b31061f4a68912042f84893d2ac8687a14a58c8689113a2acbb2c44dc9e865092484ac9391321024ac529562cc4f4a397214a26c2c88316f21a2ac4c87b30c26cb31422b2484b92742942744090d1562cc3b8de1222949f10d15655d2f2ec5bc868419593142749c8c526e2e48694a5892e12e27c5289c87b12e20cc32de13c1dcb51721564e4c18368a51aca389714129a214a11726295d0971ca4ac9e85589721a4f5392c42b25f4a6ade58c2e4619a719625655daf0bc2ac4e95716632c5c8ee5d95e0ee294a38b52be30215e9c9591649f92f0530ee2cc3d88b27c5749c90d1370a54343089d2d4b117f0ee11c5a8b110213a5090d2ecb7) (br 98 (k 8 17 0x5cccc89d1aa35265c5fa8259ca193b30a1725b5232de04a484c39412de58d372322ae464b88d52ea5bca0a5632e274bf89917e2c452cb796b2ce58d3709916252c5fa9a485391572e252c958bd93f081186c596f5545d8b597b25651c9094116f2725c45f96b52c5bc57abe18e2bc4e5992de4bd575b42ac978b796b26ea592b272272204cc92b05e2c44b96f2324bd57294554428af28e28e0c8b12ae1b127c5cc0f42a8ab614a50ab0ea58a72ac83f84727e4bc448ab96f27e5784198e5ca7a1792326c4a3a9a4f4b18a09592aa9183f8bf4ac2bc4f44513e58cbe8ab246ab8a58b928228658d371063953f13f2de2bc359730c73547249f12e2861ac3798f27e31c579560e216627c27c5998e6a45a8ba27452ca18972ae2ac5989f4f49906109b9a11563094a2145c45d2841f4448711421591c4d48a12acb14e565) (k 8 17 0x2d616c4d92b0451872d2b288b232534909550c2658a192b0561844b8308972be9b9022ae4fcac9230b733a5bd392424e89195529a594b915517232e276554a1ac215e5c96348cb78b0941142958b6a725d8c714b15e32e5fcb793e55c484ba9572de2462dc6b0b7284a1a8e28e27cc98bf0b355d2b02c9591d4448a110a2866641a8b30b2166165a52e2528558c31422dc578b2aae2ccd54e41acbc96f0af13e22c3592210e2dc81166166b08ab12133262c9c8810bf2f64649c98725e55c4ba862cc9d2aa2422ae4bc5995e52c294bf2e42ac4885596e2745c8af1b1172088b7a5e554a12ec1fc598b725625ca1830aca0fe27c5996f2748c92f2720d64e43f89f94b28459a6e17e12ea392b2e417c578bf28615e28e0cab22ba4e4a196f1124881fc5996f2744fc5b5394dca51d432a9b8de95d242114b909713e5589085e5371024889c97b2c2205591d5552c53d)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_3 : ClosedState 238 (((Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).2 (Nat.shiftLeft 1 119)).1, Nat.lor ((Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).1, Nat.lor (Nat.lor rootC1.1 (Nat.shiftLeft 1 137), rootC1.2).2 (Nat.shiftLeft 1 119)).2 (Nat.shiftLeft 1 139)) :=
(br 143
(br 121
(br 93 (k 7 13 0x33c9c9991224d49194713e34e48c9caae2f6664ab93d2a621c919352dc5ecab89f11e26a54cb723615623c598a395321a658b9236ae91627233c4f84f27611232c478c561c5ecaa9432764e4a992e51c5d4af92112e51d5715726a5b96a28e2e4a993109f27a51ca9b0a50c4d49d98715625d1b0872aa5f49a94329e54cc398f5bcc3) (br 141 (k 8 19 0x2b46495f16a2e4264eb9a337e5ec5998710e56cd386dd5f2aa56c5aa8e5f86045caba36e57cbd92e1cccf0c30fe2544b8ae8ca5b86296f15a12a5f8a887712a55c5a8c995533c6c8c52642de54cc98a399b34e2dca9957554ad97e2b4c31550cf2fa555b30ad5dd5d4fc2746c9791865d44d4aa85c8ad2e630d5d4fc22cb99632ba11639a9a988a89692aa13c6187716616a5fca695132e438ae8b52d6a38b595f12257459d9716b2d257c57d5d51caf4ec2e4b793f0cf5449896b18712e4fc6283997e5bcb51169b8b78bf1792d2a89552ae336544af8a38af33c439874ed4f) (br 171 (k 7 19 0x2162dc6c8c917e27225c3f95b2ba15654cad9862fd3f15d142294648930ea3645a8c52de2245b83d8d2b224e86495543420c918ab0429566189916e2fce30ab1b2314619534c453c618bf0ab2724355b4fc364648498bf2de1ed554f4af) (k 8 16 0x25c648c31623146792321617e17ecd8b387717518a64cb52ba8594f15529e22d7b19317e2dcb3ab63522b45f996be89d8628b92ba1dc648cf5cc658bd95528e50cc18aa977286658ab2e65f89d8ab2b65444e49912222c8910b10b2dc4eccf17ea7a1a2865642ac215796945cc588d59312e6cb93b2ee51d5d1692aa5cd4f54c2d4368c50fe61c499a515622c65a6e0a628c358c50fe5dc6593715d0ae5d413a4b98619c5549b946314558cb2b65f85f93532632cc19b32464ec53da318b2465ecad8ab0918b926a7195b0f62ac4c8ceb385749f95554cb58c39af0f69d8c393b57c9727a57ade2725acae8e326e16e628b919206d1164dc53c9c98a5b8a317232467a7e2b622c59931246484a88719532622645986597129a48c9893f2b62ac670ab1dd6727a196434db96927256c91a8e29e0e49c97d08e48c5a8ab13222cb72bd63))))
(br 133 (br 101 (k 6 13 0x394ba89112e224484c52d428c569864f454c6aa9e17709e4fcb389f2d651ac612e634c197f2c6184aa84f0e62947298e2de484c39511992d24ecaa84118a57c919312d4bb) (k 8 17 0x26e1caa593227e1f4634aa87d4dc4fca58ad26e2148716e5a8c309109dace1f4c38a32ac5548698653c2446194f0ab1929ba964b85b8ad1662f24382ac4e9663944496a2e44fcaa8530ee2ccc38aa83d2e62da5f4988b552cad30cc702e5350d25349093166425c398b71ec1dca194b12e48853c5b95f2d4989631bc35e20c4b8912faa597730cbb0850ea294c385b9874f4a78ad26e3647293b09b9791ca5745449b9551b2394772642794614655419c4399f4c49b83f8ab1863949f22c2645c8c5116b189b8e51b24bd5707933224c3397913113e2955d1ca2d64f4988b717e1d4628b78e527652ada0ea29472b0617226e39aae15518a4d44285c9570d224c7309f28e18c9a9512956b1592624d45faba458a593127629451cc09992de274909512ae4ecad1ca4d4c331ce3)) (br 153 (k 8 15 0x2a252c1bc4e9aa32cab95f17613a1462e4ab1972ea2745da762d62ac5697d32c4ecbb88b17632cc325c4ec728ee19625c568a889d2ad371670cb39659cc325e13518a53c2ad671322e49f2ae4bc3babe10a1cc25c9c96711a57cab4dcaf14b061244278ad0a5962398b915e1722bc3d8ee2964ec579b32fa2625d49aabe15e57c57cad61c970af1961eca59672f629a4c49e87294d13e25c73156af8a6b1e9b8728cb11b2762b4a35dccf0ad27232c4f8bb18627228c4f8cb1944d49e95129a4dc2b45dabe3d94b09715657c9b94b55cb7) (br 97 (k 8 20 0x9712227cbbade12e2b45d84b8652dc3f8ba95514a2d6b798ea58a697f31a2ac306558bb5545754b55c21cc385b07710e16cab1c30b64b8b70f616e1424f97615660cb585da9eb78918528508a561c35ad65bccd8bb31c04b2644194d31c394da95130e5fc9e9652ce9189e9652da394a695151c51c488c733d4b4e453427cd59930560fda72de25c3d8ab3165dc62cbb15d2462bcbe95554c2e248d5729a555471671ca31e5d8728a531c12cc385305632c5587f2fc51cde96d2dc2e44b8ab19667a969883b8bb2e616c0fcb3891196394158bb0b6a58bf82d96d176a59872d66387b4ec544db9670bb5a4678ae99d2aa544c730e2ba5acbb8ae9972de63cb384885d2ceb5a9629661cbbaae98a361565ac9d8c70c72ecbb85683095d5a45d82e90d4ecc897d46d35) (br 69 (k 8 17 0x8a5f90d0c72aa4d48693957446d4f14b14b2c4264c514a32c2e416cc197312ee7957056638b898d2aa3946296319617e2e4c729ea99261624e45d93714f27a51c9b8992bc658438bf15e28e5c89e8530c22ec24c850ad2e4a531d231370af176ab94b0871762ba9897932a63cbf9512be4f4bb89ca6e53d230b68a512255c52d635c457c578cb2e258c278855e4ce8bb0a527255cceaba53d4727c58c339a733e52c4e8d90ee61cbc95d13715e28cbf17f11e19c4f8972ecab) (k 8 17 0x5b99b2725acb79230cb24661d3b0872a648c979470392721643d89f2dcbb0cf1ca2746c8a51722ec97a3617b2a652cb730e2be2accb11e25c0ecc391b33c13c9c97b2a627cbf1231562dc338a39855b4278b29222ca2dc9c93b0ea294d50770c65f85889f2ce5a4cf2bc51c468bf2ae46ca589119e728b396316e52c5f9b20e64e4b78c3a7648ca584b0f655c978978e52428da9e3e8c709f2464dc9c9550a32965587b13729a4c49a8972aa2bcbda360ca4d4578ab0af254bd86336427c2bca304e15616e2c4a32aa25472a960732bc498bf0e55ec5b8ad46ccf0e509f2ce194a38e50cf58ca994646c2fca98e519e27d4f3142e4ae83faa6654d398f27234e2b44493948c678728a515a14a118ba84e939714728ca16e54d5712c544575352ae4c4544429574bd1b0e527228c21c2593914a5545787518ab68578a528e53412c1d8af57461d1b60d3b31c99))))))
(br 103
(br 151
(br 90 (br 129 (k 6 12 0xb49391635ac3d8a79752d22e51b1552b236ca18c727651c2ec58c2fcbb61ccb86d87b27e2accb9731dc638baa8e9aade2ee5bca78b91412b24e49714151d33) (k 8 19 0xb793f18e13a5c8639470834d4728bb0c74e42dc9b93f18eb984094121acb9121ca172575351474c46503d89f17646d471664dc5b97e0e51668d9670992e4558b718e2a259cb49332ba6648d89f2822ec5baea8c8569632be50caa8bf0be31c2987726e2f2714868d318e50c1ad3f4d45e4298bf27650d191852d2122224acaba9c8bc8bb0815545543c95e2ea5e459cbc8b30f257ab20d32369b94311b25c3396724446458c69a6e26e25c3aa362747d54459c578b333a1043489130a5e4b784ba362825749ca1a9985d85689915e1f4b756cdb0831721723287d0ee0b9122aa95a26e5f94f14318e564b3979332ae8278d31372c44e85b8f21dc1d43c94f09a1dc8709f9b625c4195d2663e84e8d526e48869869ade2ec4b9729a85d8492a213a438ad0311a421c9908721a58cae95556425cae8891f459c4e9224dc63a8209d8ee5d8a318e0f2569630d517227ccb84e95a58d3f4c50b)) (br 62 (k 8 17 0x9c98535a674ca91913928e40c5c89d4d4a1825c8d9675548caa22f658c555395b41d45bca38972aab683a8bf93a25c4a8229472aa5ca6a46498af22aa1dc9f8b71922a24294713f19251c51d1b25c5549f99926a4346648693513558ce34e45544c88917e364598c940d410270b636c2aa9d9632f636c6aa0625c206365552823948ca36a78b99631032c6c296f322434c69392e25653303090e1dca38699950d3204551220ee21c5b97f1892362bd6333233246ca1a622449c9474d4c28a38a8aaa464c28850850831a6245552325797210a6c8449aa3955d) (br 153 (k 7 14 0x5789728e2b45895d2fa6144d4e510a15e50420c56b52394a39391223484f96315e34ca388509f2fa34ca398a5c8518d327227c665030970852e4498ad09e5046c8ee26a26c6c8b912e34c4346a8b91c634d772dc578d48850ca3145447716e1b22b434c5590d25caf61c4654714c2ec4c8d50953b26a48c8e52c42ac8d9661ca5c4aeb2a1764e4b895d1a461) (br 76 (k 8 17 0x2e220c4b97520651cad8a395f2b628e21d63504b58a09792b68d8b989f0d95fc1b23a86113eaa97510aae8d78852fa314a38952e29c8729550c507634ca19851045551b0e50ab31c51d1b25cd29311472e6554ad8598952e61d4aa8c512ea786297b505391315bc14c3b8d91662deba8bf15a194464329ca2ea98abab686988927219c26caf0ca51c4a8bf16e2725a4d493d2e25043682792a6143295a27434c5595516f29e56da911e464e50531372364d89d17e21c4e4b7314691370ee1342089884126e6c8810e226e46cae9392a29a8578b32baba827c599514d46530a2ba2ba5bd6d06d15a5b55526a7288524423640d6328e147544be95d15a229551471122ba9e8ae947122aa89d2624284e8b187b27ca386394f13eaa931314b9) (k 6 14 0x46c2cc638b728e2c9190510d25d49a86510a448de9313522fc819472ea4fc9127220638c9c87312a2ccd51b21392ea2ecd89a937a9a89b8350aa2255507504a4299213b21a46cbdada2a25548db2a4c4c5)))))
(br 155
(br 153 (k 8 17 0x1432a25dca58972be12e3646a84db3a5f42d423c9116643498a9a2e65dd512964f53904f96660c3b95f1731ec31498830b565ec9b58c584579192ca5644c48514329a4c5392a22a24e4be94d52ce513903c889244b511b2b25785a87288aa68b751c26c3b9472e42bc9886592e15e10a6145a922b184e89e8c52c44a8cb16e2cc2442989f1a65a88694d27a53c5995e18a98a7230a4e4278651222862ccb509116a16657aca4f4ad14d2824f49c829b0a1946299218a5943145a8af53434c57a624842cc579212ca429510d315e544a194f29a4c539394db0972822dc1844c95f59c5044f98a4c41bcc29670a6296395512fe58c569410c50a651c6a9510e52a23159d4e5650588b914c51cc28911f42c41c8b92f26d4c505894b3949ca62a683785315a4e53d38c564b298527a13e2cc658558b134c4d8d95fc57cbc94121a3149e9922c25cc488af96113650ca694b2caa887d3950b) (br 144 (k 7 14 0x2da244bc89d11e3145b462b022d64f53904b8b90f631d5518a718638c517918a32c3997b2c6215812720c5192214192b689125d511550d224547185410b107b13f2c26589f1592b46b18115a245430871026284b91b11b2aa9f89f887122564a19b6798d18b3091172c59590cb2aa6cd5f0af2b2286314db8bf15a1dc9736c52c4f9a6a884394b18a104ac8691724e4104af9e624c658af51cb5) (br 152 (k 6 12 0x62ccaaaa50cb690b28e52c28e46d4d5e49f84b8c6995554a18aaa7e4e423c564b19552445ac9f0729592f6b59832e69c9a62f24d4aa96351c59cb58ad2b218a57cbc94b26a9fa165a8858b50d9286634a6b0251d41) (br 156 (k 0 0 0x0) (br 140 (k 6 14 0x2ca18a2454d2d62ca12a31472a364fc7994b53c27c3989731a46ca58a59e62b43cd8729e2d261479ab209f09ea38db0e625c36c3099331e2cca59e6a696a18a38c6983ccdb9932daa88e328e8d8c9a7e35541) (k 8 16 0x162654aa8e514b2aa488b912a1e62cca38b116e5b45c8910532ac4aaa22d214c7188704f18ea38488ab0d272a9a30e434af9550e5122a6ad60892f2aa8799551696f47d1722445a4d295f286b284889751c5e54b0db0695ac154349430915ace52aa0f2694cc8b91cab08584bc9e61f5691a90b31b6798e5122b28b48f351d4d14b0ee2e44e9bd16e1d418c598798ad36c69b2aa896a30a30a9d9772de324b28b693b3022983e88518a2644e85318e7187f0d916d3022987f3cc2d44889d1921b62e45882989b1622d9e625c3f8798e509d5bce317937e21c9faca0ee31d47534a5a9e12a35ab68569c651c2cc8696d2f261c348953062da5e4d30ad0bf2f21f46292e184e315551d930b321a4d4a38ab2c60e6364aa8d524426a578c517e2ccc90db1322fc3b8c5332364db842966798d188f2862cc2449710a0822446c897264ad60541))))))
(br 167
(br 140 (k 5 10 0x5d45a8c51e65bcc39470e51762baa38bb9611ca59c395475449e88d88f2ea5f42a8910bb12eac93d36d33) (br 141 (k 7 14 0xad122a88c915516a6a5472b6534534438baaa29f8af86f0ee2d42b45d49d3362e45a92e18a4353f14b2be3365c57730acb8a098e5bcc38d48971932d6614c497f5545455f09d18a2c45c95f38c7998751d3b1512e61a4908971c630a2644b8af0fa38cb730e51d33) (br 153 (k 8 17 0x5a8af1b64d40de214628932e44787d3243282c87d0ee23c5896f1b6488e31432c238c579af2b44ec9aa7213e2d430cbb15a1b632cb99712dec184d97118632c628d930e328719221c69c8728869762cc5684789710a5c85689716a2e46506715a2cc4c8b532626a6749c94b5bc3e847972488eebb89a83694b20619623c773946a84186728632ca59612b2b88ae84d57b5f4a5a7258d6709d27e20c4b87f16a2ec25c5d8af1361943485dac24343e9b61650a219c5795a20ce32dc26a2e45a89d2e66a96f2c219611c339c62dd47) (k 7 13 0x2e46485d9aa2b43d96d2c231c2ec2ec7b0ca18a6385d95b36a65c3d8d54e49fad227650c20c5995b17642cd5172af8a18cb296554598af94b4ec9c8b78c52aa2a26389136c4d4a58d542cb51352c24e45c4b69395a4d3863a9613b2bca385c98e7193f13d26a306584cca7e34e50cbb42cc30b50b536caa8c508110626c4a84b95e30c5f89f122122274ad38c27430c5a9553025649110317e204e335541))))
(br 163
(br 121 (k 6 13 0x52c4888f15a2e44e860d6115e15e58c5d9725a8a5a8228227e6bcc795f2d2ad83b94127e5acaeaaa0c31229f8d195d2eaa0a425b45ac8688916a9da3628259c52d3f27298919) (br 113 (k 8 18 0x9a8a59554c427418a4d54b4c4b4951232bc8a58752ca32c2e53b29a3945695b1225b48caba4e49089a8190c246c3b9030f20b61bc3d8630ee698729310aa534c28952442549b0cb1365b84c89b2c24c4ad07b1365d425c4e963136244d32e432ccc8d32362ba31498a3257a6613a46c81891075264ae89089d1391a66a84386b0f632cae8832041dc9c9325b88c92113134c4843ba365f88d9351222542444c931554ad5042e41e53313e32c4cc9a88693a8d8e193113b4ccad84c89115a4cd1b2bc46c46c9d9312e4264af31cc3) (br 129 (k 8 18 0xb594b08f13e2ec2e8812e4534ae9222c25a4a5a764e45e4a58d08ad0ad2c29eaaa314c313513d354aaa822ce58c6396b0b909930e3b862a7a2b42d4c702507eb0a9630e5acb085ca7eaa85d43b9b531a5a8ad1b231c57891132555412729884e8ad11e1625045a8c91f4578b095f30a29a18caf9612ca4d5735bc4eca58c31432ec5acb393b2964c4ad16124cb90b915e0c257c5c94b11261447355331bd122504ac8ac8cb18a2ec578b9354b78b7aba4c4b693d46415e264c196b61461cb58c0a822d4ae9692b4614aa87d2d2ad9970b52d22aaa095f5846044c8b11611f46844896a2e5431552ba5e434c5d8812e42b4a596930c5e4d48d48cb16aaa975505212da2c21812864c8c52325b4891692c2464b54ed1b) (k 8 17 0x2d45049e95561cd395b1972d65844d8b716b13e1ec4d8fe56d670c50c7265710b917e2dc618d39a31ac4d84dab62e65553b4fc5bcb99874e45345e49f1462bc488b90c72ce584d3858879122aa862879162b49862ba72c4f96310226c628a598e4f54148427c4d8bb04b9352f253498ae64e82388918a2745b8af1366a8618b707d2d458ca19312c56116b3025c45dd4d13559cae943262136b1972998a59512821145c85caba27e354a096d1ca4cd314642c43193f1721fcad89d16a50c13a9f9850c6604229430acb08c70f20b51226184b8b94fc5d45a8c5505211192da1622aa584b52daae84d8c718ab5a7628657cb08794cd1b))))
(br 153 (k 7 12 0x27620c659410850c910a3149d1962d4579b62c212257d5d2de858a099310657c57c732062ba2ac5c9a610b13e2e4589a640d771263b8ba87512a1b61725dc48ae24f82e48f2861b21225aa625684888f18a1a4504489871262c4611721734d48c90d29a3e9924b8a08d30af2c246c26c5ca16569930a3324b7) (br 140 (k 5 13 0x1872ba1f43797d27a56c568574990fab88b889957ca08ad96123630ca894129a9d8c9) (br 144 (k 8 15 0xc88a88ad2c2aa8c893926a5a4b096f2a2a184b88712234c8f18a34a0eecb86d97e2ee34cc1877554b0848aea2de544b08acaea58c58cc18d334aaaabe0891e627c354910ba5c8b14d57929a0b79e664d672c65fccb9432a235259cbf96366452ccb8bf0b9544b09a6ca85f89d10a52c6649709f1ca2b4ca94631c644bc995097162214bcad227ac18d189aaf252c5693d244f30e52361a43b8c713d2c227c97272699862be534a89591bb17e18a2d456aa2355552722fa326744c69224e46a8be8d52964e55956d41) (br 141 (k 8 19 0x2ca21a2aa60c799b52fe65d6f0e52aa2c4648faca89115b62c2ea554912c2d485a8d32e430c588b91222b4cb8a5afe1b2274588b92e65fc26c5c9a63b8c95dc5fca196114314323c3b97f6cccb8912ee12250c5c84eb52b284eaa24b8a58545bd1f45c95d1b634cb718e056aba5c55f15f2eeb08699c51225c5550c3364a08b71a73065542b5412be28269cae8af1a65bab631d310618b518eaa96115f1a65fc439772965c4b494d2a230c2d5615bd3b) (k 8 18 0xd30a3122aa8b721a2aa5c86510a364728d510b2de5f4b18d92ea66c799711715544293921a2c65f4ad98330e5cc574f313d2c62ad5f15b27a2546c8912bab8af24c8264ad19620c578d52c217e40c569392c21ca354355c506b2064ec4d9a6a58c38d52c22e55521c394cc8f309f34c578ee2165e4b89390c50c52fc3b8652ea32aa58e55649e85caba3323cd610ab2c22e55525c20c6a8b919930655469a166398610e18e16c6288727c488bf17317f14c658bf36c32c478bb8ee818c18d327657cb38db0ce2dd5b06a89f2fc274af9350ea194ad42cb516315631cb08b0af262c6a8df8d315662c6a96156c364972aa31a5841c8611b216a58486ab63555d15540d41)))))))))
(br 99
(br 159 (k 8 18 0x4094314a51c9b9550ea2b49885294713e28e27d5d5042e427c418b91362acc325e14a1cc5a84e8a101513e5a8528bf26475123112264979ca2e50b13126e48c3a8a894a3942a242ca38bf12e4f883131106a58a3a72a08379232724c4858751590aa4c48593e25e1ac859565a98a2b2584aa89d17e5745788d0af352286528bf26422c590a509b50c478c53945b89c89c94a12c3b8992466185f89d15e31483364d329e116184618458c33529089925e4c416a59d5d13a5bc26c9ea424dc978aa93d13d136979372de24630c9e9612829082fc9795764cb7b52348a88ad1aa5bc4e96109e93a2fc5aa464bd5909d1552b49e8750c298a161024649e8a12165bc4f49791b2322ae55420d41654690671065549c89093953c42cb2a8224625e4649e8e626c53c4dade40ab22aa4e531314db) (br 151 (br 90 (k 6 13 0x2ec4f999136274578d30f2264528b90a5262684508b913e20c628d351c4d45749aae62aa544bf2621362aa34cab8e52a24c9b62e50b) (br 167 (k 7 17 0x50c4789b14a2845989d91b24c318598ad0872945b424ca50d22bd1b0c65ac30e5d93d4ec6f09d9833142cc499b24c89e9512ba1946296b11221424c6110e40c61c8195d0ea27cb883a8a5282cd97655c4dcab9411571425753d0bb9372e64cb069d85b49914718a2dcbe9555051b38c2b45d8aa89b1544e8af0b195d1769e9595e418a2ed6d17115e27559544db) (k 8 15 0x1aa18a3554716e27441939050c4d5512ecae9554f4654a195d2aa6c94740c24c4e45d8a52dc5f9c62ba26c325511c642cdb0ad1564ec2b44ec4ec872ecaaa7a0bf10ebc93d3642bcdb13934c27c4389326e59cb58db276718ab93b0ab574648bb42ca38de1514e41fcad28e28e4e8b915114a2628d89e95717eb598a2f2504528555391064ec4f85293b2753d2ba2de1a4d48ae8d497317e3a9414e45cce53641b22fd1b2baa39a618a0b4308a39752d25e46914a2e4698448a32e634d6b18327a2de23cad1725444dc2589b2a2b589c8c55053b0b918a294988508a515aae8e51552621d47290a8d9c610e314728ab8d217e4f4a52622e419cc894108f54428254455c8f1630ce5547287a568869312aa5faba71a162a24e4ae88593527a4c4328752b4558931032a2284569362744f4a88a110a1d45d47293a24caf36c99))) (br 155 (k 8 16 0x604c794b1ca15e38c5f92615e6d8ab16e27a534b289f1ca54c6da3242c64cc293d2fa654aa98117227c5ccb19651b2aba4628e58c8d9574c442c5585c94d1564f8648ad1722acbf09f0a136c6c9472bc34c2ad391b632aab84d96f27628655cd32169186da364cad614217e18c338af51c5b890a7228e4f851c5f9b2818628af36c2dc5289b0c22c6398af036c9931e5787f17e818628bf13e484a6a72718c793142d411412aa2945453b14729a5b94b0ca8c214c45a421322dc3955748c32476cb986288f1bc6586151c4ec65aa681822c9e93924250422c350e55e4238dc98309e6545a4b19572364e4af16e509c616e4e4408a1314db53c4ec2044787f0aa2849893e1964ecb586b2ac5bc8c91b14f30e1d45593913ea89b62e4306a3a060e514a2b44f8b9544a393142cb5) (br 133 (k 6 11 0x2f22943798718657434c6187510e294aea7a34252cd19874eca0854cd3a9658cc3852cbf13e21d412865bd231632ea724a09871232e21423149f34d31) (br 129 (k 6 13 0x28253c9d8b493b33668cae8a8aaa11e24c6189f504bb13927a628e313b1c626c5d8c50c32825aca196a13e6585a9734e53114b33e5fcb598719331e554c3a9e31e2bc4394316a9a890a828d85b5312ba50519) (k 8 19 0xa593d0de12c4d91913d29a26ccd95d15e545792d64d44ecb58bf46c214529232a6614b29552d258ca8935236306484485392360ca9aaba136294579212fe46d6b22c4c4ac89194b26a2ae2949ab3e4f8298bb12312e0c65289923c19c288870c66ec299932d637ade5fc18c1584311e5ac4595e0a5434d396546cc316330e4ec2ba544658d3921196c3a7622d23236a785f88b13e30c27c26cc995748c9a93923613646db926427248cc784f2bca785297ec1a8224655ca899b28616c9a86c94b46c26c8d9352323655d0af5ac5749d96b22c1bc9185b8af2722364c5b92642849c8af19f1422bd230992362bcb760d411232361732844093e5a85088314a4d49089b1391365bcb29233645a8b930cd3))))))
(br 151
(br 91 (k 8 20 0xb885a8b913226610e264b921a589062e21aa5055b1329c8ab10d156364285b92be4e45a93d4ac1ec55cb890d42c6a93e1b22e2508b993d2660ed7b0a10ab2d52b13e5d8c18db9b9306a88c787720cab89f1461a62ae4f8635e45682fc4195f46c4f95753c9982bc9ea9e28c27d332145b4b49312365549ab4a2ae216694c795734ca983b95329eb185f8d30d324628cb695919d4713e2b46caba1a655c5449a9472aedc8559a5136ae94f0992b62ad334e451c8d8a786c8ee0ec1cc518a114a2ad2b0cb95646caf89f14237a8209e26c228610ee0ee55a665d9c62f255c338bf1aa58c9c94f1391569991b15a2a23545f8b12b24c48596a1622d4859711566985a88313e34c2650b1c64cc4286a8e35742ac971f45c46a8bf1324d88c92b27a13e0f43c9aa2b45595e29e204568b513e3364cc309425c4234508468a10fe184770be558b10ab0852665a4a1162579766d8c9) (br 87 (k 8 17 0xb91462249b8b35aca08d509b16a5bc5ca661362249c9472662561ec56c3d87318c7297e4345741a8552665c962272224289192621a4508a395b0de2d450a822e49e8ac93d13d25ca89474ccc503a91b2cc368e516f294588529566c8868d528e1660a6ab95b28e999761764ecb389b0bb2b6b18bc96746c34c8d8732ba51c4ec869472ec509671632fa634c384faa262a820931629596f2062de55cae94746c504318952ac244428d513e26a3554f2e458c4d95723621cac8398d92361c5412de628fa2761f4a08b391b29eab87728e998b78d326a28e34c319872d6ae91b1792de61c9c95d2d62ad0305910e1ac4489d26a2fcb913e4c9c632425c819391565742722fd370ae25cd315f3244c4698b309d2722b46988512a4ca7a10d136284910a61f42744b9a62ce6aa662365bc264568e555ce30b11ca2ea5f4599872be53d331552fa5bc9e953156434972ecdb) (br 113 (k 7 13 0x20624442c9f1ca2ac518d913527a544aa84aca34e45f46c8912aa34c51a0610e34c28c4f97126281af20fe1644889f0d336454c8189f28d5d2644ac988d90611b28d8bb94728c574a39571462064f9a6a084186306364caf97f1b65acc193d2f20b215a5c49d28e36c7295d46d4f0c50e62946d8558a5256434ae9552446c8a388d8e528ea796f1bcbb) (k 8 16 0x172244af8732164346a8d90972fa28e42d371032e48d84e91b2f62f62cc4f87b2ae2749f91b25c81af211e3645caba4c8488a517b1cc3650327255c27c85afa2ec1d4598991b28d8aea1a18a18c4d8a313e1f410e23ca50a228c4f87d244d550442c419370a5162a385d89d11e314e515d0bb51c8593e13e42c9b8859323544e8792ccb515532653c8195d12e2ae4dc4babe11e4c8ab1410992747284489b0fa1fc4989d1325a98a2ee274ab83aae20ae574a09711cc559762ae2a2574699375044b86987f0ee25c4d9329e86983a97116a5d8699710c657c4caeead85a90d2fa4dc4d87742cdb))))
(br 95
(br 155 (br 90 (k 7 16 0xa598b13255c4f91b0af13a184a190d2b20eec088b14332a604971874e4db18127227c5b87f2ee48cd307d1e622c57a8e40c2548d88d9260972dc4d88b0f624cdb09d34c8188d8951590fa6044d9b651c60c3f94734c819622325043cd4727254499262628a389f31a09e958b905513e4ac6d8f315a0fa1b6504bca6214c9a92e9f8ac95552d0b) (br 160 (k 7 15 0x489472d246c6a99526a0c2294398911aa0af14a244970e62c9035e451c4481a95a25c698995549884a88b1321ccab89f27213e25c48c9934c6489c8971a66d85587d27e2643f93913928cf331455c7984acd31963cd930bc9c681a7a28e55c578972722462dc4e8591221d4d315632c54c4e899126818c936464cbd8cb1b63262555130248d0b) (k 8 16 0x1232624d42ac5b8ab8af27e918b913eaa88d846d4b27a48c859c64c5471352ca51c9e93116527a1d45292e2464d49889728cf316d12e194ab84b95e0a68d86c94729632a8591b34c2624e87d18a1a65e53d2166d88d8c513d236519e615e2ac18a5589f52c6fd1b09087f27226523296364a39a609f55c9c8989552424e4c527a34cdb01f1aa85916b584c9392425ec48d570f622c484a695f0e65acb7a3652c8188189186f23625c458ea26a25c992be1669e8d389f1ca20646d7915a4e41543c8911620d43e8d52720de0d44f8910fa72aaa71881860c8b394c536c858d69a316551cbe95f14b14a3153f06f27ea695927a4d4729393cd4f))) (br 129 (k 6 11 0x1351352724aca789c92b2c53d2ee13955c958972ee28c55c4b971272554648cb54caf9b225653c2acbc8fe1cc56c458d919c5a8be91925646c4f95f25cc5) (br 109 (k 6 11 0x11b2ba4e4ac8d313955c2649715611e2449892b13948c5c55f15716e34cb14f44c48d8ab0d310e2629c91b55c4c48d89f11b2d4b716f27a13a5f48c9a927a959392624b98a16a2742d4c98ad16e4d4478d325d0b) (k 8 19 0xaea8e54cc392b2c44d8d51562dc568568651924d49582955d29a54d471565184792125c5bc22c2d96f1364acc31831ca4e49584c8292ba2e5230a50fa2b662ca69a32325845a93a4c465cb951c2744c87514a1cd3d2c4a084592b23632eab95b072a36504e599727223c6aa8e25cc509c88f21a46c264bb95712e4352b30c5843b94310e55c8695d48c2564e96e6c8b894712e37225c830c51624349f0991725844f8b88b91329e94116e9185289f13a4f4b08972829082385712e504658b74ad0b34c3944c8b529a57c4acab8af156918a195529a9085b8b52ae8d872965236262bc8aab4621a46cd188f2f25dcb50b52642bc8dabaa386194f25615e264a79629e8be8b79391465cd0d0732ac2fa5bc9e9474ac55a4654c254a398734a55cb7a362aa46c9e8b14c4c503f94655456cb78a32ea554b52821562e4a08a5941275310dba8234a5a96f29e2ad2b42cf3))))
(br 109 (k 7 12 0x1570ce46c7988f09912a4f84386713617caa8f32d425c858c532c4cc2f90b0b529a4f88f34c6a84fc55d0b2c64848d8af2d427a4c94d13d242958ad4cda50a7a7a26434cb10992da4fc988a113f2625a98a0ab1964ccaf38d39) (br 121 (k 7 15 0x23638a4e9311313644b84d8a31b22da5649e90b1c655c6c8e6236c089fa7218a51cc986ca7e23c9c99232d4102114d64c5093f16d27a5654b1652960949e8a593d2ae8c9cd2be649352722965b4528670e655c33aa88bc94764ca5a3648c9a9b2a786ad511425044d85589b28e6949ca4629664cc395746426ca394b11e6951b091a7e57c8599625cb5) (k 8 17 0x3644797f29e51c4f89095712e2ee2be535473268d94b04a92146ca693912e3786c8610de28c28c378af12e51c4f9576042bc4b86132c6a8a38a31b255d3950432c59cbe9a54ac5689e8a32b20964f46649f57c27c1192b51c65a9a1962bcab4cc27a52c55a6646c4f4af939236518a7939364579327189c94b36261461ca0a8e1852150b0d916a4cc6aa7e2ac58caa98b0b116a2f8b90b56949fabe27e6c4af8d9142354999a529614226451c57a669c979164604a589992b10a6e4c38a5306a387192b2662c45aa7227261cb187b2562d42d4d787310a9195e26a554d894134a2665cc5a9a328258c42a8eaf8ce0b530a2c5332321cc578d28998f611e458cb57c5e49a8a113d1cc578b11164c93e698c9))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_4 : ClosedState 238 (Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).1 (Nat.shiftLeft 1 92), (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).2) :=
(br 72
(br 88 (k 6 14 0x51c438ab23e0fa2bccf11b15e47ce72161761f4539a60fa1b50310b15b28e47c8d90b2062066791639c47ca392b29e42c7d0718af0faa789714f1c64ec6995b2460211f5a1575551544c933) (br 78 (k 7 16 0x8711630c69833c0ca964f4699031345f8730e20bc9815d49793d2060e8b22063bc2b440cc09321f4cf0531de28cd314434c8f8b323443ca486992f19e23e1c4858a729e664bf10b1a62883cc8728e52c97af2ba86a19e0de1de2788d53c551030a62b49b96726610333c5d8ef0ef47c99b4a4b48694d0ef23e42c1eccf5d43bc6787b0ce13c3983bc4589e1cc65264b5) (br 38 (k 7 16 0x69a9a19c4c8ad06523643c39d972063bc698ad21c9797d0ef0e71de43c9999e34c5c4a592f13634db517443c8588f9974bca786990e2163cca697d36a34c5d4d4534ca90a2060e72b4b999e34c3e8818871a629c8592f19e2e8698cf16b25e1a638c87554ac90a1558d18d186534c49950971de29c428ca154a98ba9352ed3d) (k 8 15 0x2fc5694f13e23446c5587d20633c5695e1b4234369a625e42c8194b14634c550ab07714eb19471a614e1dcbf94729e77877a1e1562ec4f8af33cd50a39c653c8510f07342cd392310f1c65d89f10f2163bd4f0cf13e3262fd0b24647c15c679de38cc31710a5ae2da9594cc29c858531162165ac998e334c47cef23433c858f307719e34c3386a8cf1575746b1472065191619e19cab853116998aa1c64cc30c4b93321e29cd31031de1aa5383990b1de29cd34d46516f09e53419e5c4cab42064249325744bc298c314e42c5c4bc9951021bc9983f0ee33d0f0cf15653c619de6a90a9e8b5))))
(br 192
(br 88 (k 7 15 0x22c2486788153c29c4e8bf0d32ba554568da15a4085d0fa1de58424881a162bc738bf23e33c42c10961274450cf09219e458678811a63e8aa9a8778190971b43e88193707a1f42688b12e3bc991462bcc515d266314618e715d1866949a8c514e2ec248021f4a5) (br 38 (k 7 15 0x5d4778bb23e574998c316328e47d732c226c5686790b2061f41f4510ef15626c9b9a62ec4b8b718e628e288108a234a68ab8b718e47caeaaa6558d07791f0844685908518a1299126e4e8274c52ba26abc86297932a5758d09d18a2d4c688d0044d46a8c502518a18a1a4248ca1143e8592741646a8c52142118d29e574ba9020d629c1146a90a38c568c711f16e6546797108a4e8c50f321634c2d47315540c4d4569552ba2340107a2888159c87) (k 8 19 0xbb26e47c63801175584999952e21e630cb89952c20b230c319715d43cc4187d02225c819325f8b887d02518e1bc398830fa4c80128c34c9687d21c1a453c3e8cf52c194188870fa0fa2dc512fc5189587f28e10e46d1f20642c264cf0190fe2360d4c308733d4d16446cca95a9a85d8ad25a34c998a30bf17619ea38a326e818338cf28e2ecef2d46b4b090a21e31c678851021de5c42dc9d2aa2044b93213a6186992b1de39c4dd0b2d42ec7993712e274698b74cc43c5d8c706988f2d4810428670fa0b43f9950a26346394f2044e93218e0841e8578a21750da31c8158429c40adab38c688f2aa34c8586d35a2c25e4da9951aa714c69552141e8328c68a24e830c3693a2156714a0090e0da31c9b98d10f3063bc2d457aaa5b438c79877ada554311f42143cc538ba31c6544e94d0b51a629c5d03d214190ca4c9466295d)))
(br 216 (k 8 18 0x14d27a2745d82e9750da4f4111422044295d12b326134518bb17e5744e96a142214028a993f27aae96d3545682c8651c620424cc70c31025d88b1a621e42cb38e72ba34c998aa29c2dc2fc4186f234235a50f321e47c419336545d84fc9e8af93e0ee878bb2fc690f31062063cc399631a46347d2649d0c71a611f1ce1a5591745249d0e725e29c4dd2d2baca90a0e42685f52f0422fc568651461f423e4ac1286994925e2e89d2644d2d42567795f2662361f4429ce4dc5d5490c307a1b4408995b42649f89d13e3bc5785e4851021b4a7179102264e718e0ef29654cd327e2bc2bd751753d05314e1746186198d13e4e86d0ab2e640c7182e86f13e2ad4d1f41c63bc7996f2da3e8a229427c34c20c3d174818a70f307a428c7264a30a7aea2065bc528bb2ce34e8790d5240f45390317671410ada5f52f31443cca97d0cf0ee30c48c858c31462eccc91f1c63bc9594e5b53d35431) (br 228 (br 36 (k 8 17 0x59c6988789f35413c9690a53c5f97511a05d0224d4798851aa3e88d08d0fa29c2e842933176044b52eac689a29455c578a398e43c858cf0ef0e234c6a85d88516e1b4388d62fc6791623e2bc468e719e9983482dd552661c66a8cf2ba31c8529d3d1591e622c978d508b29629e97b2a2d44bc710c732a044328878c31c4a50da09f1c69794d1f4c507b1e61442786b18a20621ca514d03440cb51032922069a84527a535a514d4b416e0f6618d62fc2565a8f30ce2dc871a46f47d07d2f23ccda92f18a114a494d21443c9690d25e4f46954910e34a5e443949214a68618b70712942285107d10a0452f31427c9586717e36a3e96ac693a256554a783d0cf21e2bcd311e2ba23c3f8872949a8878bb26a39c4f8af2663685d15d0a514ec69332343bc46935274b1) (k 6 14 0x5c4654ae8a111a9e84095d2145698d162274a684285d97526615458b1a26643c919894f4af98a2be21eae8b1312534baa6a2e22749a9032ea284ae8bb15a204b5)) (br 36 (k 7 14 0x20c2286d0ca2146a85110e9e84c851314588858ef0fa044288b501110a294c506f1566b4ba87f13227c478a52c43d13a2f25cc4f93f17325e4cd3d0991e621e3cd3d0e21f59510a54ca683e89909a5a843c7110a14a2e91930e23643c778f30de1de43cd311e2066d49914a5887d3158d) (br 24 (k 8 17 0x1144c8458d22ea3bc7386917431c459331545387785d14e1a61de51b2a428af12f14e33c53cae9de1a628c468ef14e2950f0bf1c633d0b354264154ad2069a89988114630c568a712b214bc87d31a1c8b510f26618e58cda9471c64cd0306193eb785f89787b1a4bb12f2164b49b9330fa5bc5d820cb79322ec9985d92f1a42aaeac6831c539532ae584ac833c32aea34cdaa5e28d031de2ecb5067ac62eca995f1c60a74f5612fa9a85d8f334a4293a36a34cca8c71762ea9a89590a3545745d8850ef3542145d46a8d69785d4f44d14d26624c6a8c718d1de31c9d085264408af87110a20433cc697134c578ba2da66c499371de42c638e30c30ef19c998e313e18e4fc858e6b78ad93d07a634b089ba6646cb790a0a73cc858e318e5d90328cc5) (k 8 16 0x3e86d15d0a21553d0a315e2ec1c44c93a15e57c978aa568778cf09d07a3e95d17615a1342e98d0222fc99142204b510a2c629c698b71de5fca390f19e2ea5844d17e0cf0a6998ef06310a33c02971142618a74f4d508589d10a3cc95b1a5849f9a507a5b41c64cc79b1a09d5d56109d14eb69460854cca785d08a24653cbc99510a31cd69322ea0144c845714b694d14e13a2148c8ba85d51ca9b1a9e98a2f25b46988f06313e57c678af1ce6947109a1f4508ca8a10fa7146d0e70ab0e25b47d052284368811540aab097d29a5d43ea6a574b1)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_5 : ClosedState 238 (Nat.lor ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).2 (Nat.shiftLeft 1 92)).1 (Nat.shiftLeft 1 97), ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).2 (Nat.shiftLeft 1 92)).2) :=
(br 119
(br 135 (k 8 17 0xb388511e4fc4e8d189d2da5354b14b2b25d8ba9672b22fca592314b2762ec26c9194f2748118723d6f0852aa4d45a98e30253c328bf14e6a8a193b0510e214e4084892a12a42b2a2ea61cca95727653ca50d88db1325e49f37a644a7a6a564534ae8d32b21a6918a328652c8f0d32961cc4587f1462ec23c4e8952962ecb12ba2f21ccc98bb26a1944a8a56645d49a83f8b794e24cc394a30e5895d1e5610bf3723065e4c794728648c4394e25434c3d8db24628c4284a8a71b634c519595bca59026a8b784c9c91aa4654b27213a2648c88529c5d98e9e97d16f175346574579634ec459193325f4c596b14b3064ec438a5afa2de5d4a589d2ae6aa563cd1f) (br 145 (k 7 15 0x4f46a8c50d512a14a718a392b29c5aa5a0722c45aaba2b6124a38b118a5849d90d1aa2ad630d516247ca089ca8e314584868c51aa2ad6328c35451d1f29e29e5a8439470b51471324ea3e31458946a586a9610ce1dc438b10b12964ed4704b2b6629a610a5545a89c8e327a4386a8a528cc7) (k 8 14 0x6c4be94d0926045ac9dade29a555391872962ac4ecb0963332ab98329a53cbb1a330e69c5c4baac654caa93909b18a19c5d84c8851623145d96ea58aa84e95e31a3154b0992c64e47989d2765894d55c554a58c52c65849c96b4fd3d14b28654c9684c8f335a4d4a68628b135a5349ab465aca793a13d18a60c5f90e4ec4294b3554718d1e65dc4394f18d1574f419c9a9b614a20cb12ec36c5f8b12d62ecb78aa8b118a9c8dca5a579c627e5acb79472ae27e1765893d29628cab15715e5ad5314b1562bcd50a38be95554c5dca388716e9595e26a5545548518a5d85298e7186393d1c627a2ac5d93f116a58b393f2d62bd194ec5544f855a722741f4ac98b33254d5712b27a2753f3cd1f)))
(br 135
(br 106 (k 8 15 0x678bf12e0fc4388b16a34c5285a8d35e455c858cb14e17622cb18af33c50c5f8cb1760fca54f408658ccf2362ec578db0e414cab92b10b2fc23c3392b12a20c4ad0b2666d85384588710624cbf33c9d1972c61b62ec438c2196528190622de2144f8bb10614e14e4190e28c20c959a62cc21cdb27459cab8b710e33ca38cb2aa10e4ec1197517636c529a66290212e2043e88f16a3726644893910206b2dc63a1608218c18cb72ce998c536c4f44f499a8627a4e52b34ca1) (br 99 (k 8 17 0x4988f2de63420c7394f15a42c6c96f47ca38b794723e53c2744789b08a24c539751ca2958d05991f1360fca52aa6cab221634c34ca194e47c2cc738d323eba8cf29a2f662c9d96f29a1a426ca598b2164ecb0a069a84286d1a6115554f440c5991f27626a5e4428308812d46c99e3588195510a1ac5d98d1ca5e447c2ccb09790c26786b1765a82d48f9064e44d85da0634c9d0b323e508858af16e274d921c47c144ad14a13d2325688f0ca294819021364c8a128c2ecdb) (br 141 (k 8 16 0x2c4a58ab94b59c50cb093f2962c4e70b134c5f860cb094d076a193b16709e63ce729eb78cb13f29a32c16a2b4589960765f8a75bccf14227e2b45b98b2c626c5384a94b2d62fd4f27609716ea6863276286539960ca12e2dc2dc9d2fc53c6289d16e5989194f32cdb0b32762d658ccb89d29c4b94b2ee678b38a70e62149d9a6858aa94d2ba29a574cd9622dc2dd7514f0b129e9da3228c568628b11712ba53c1914d16653c9fba627e63d6b2fc53c6c99652c2d69f93b2962e25acc098f2965345997e58c2fcaa98f0c652cad33c2d61f49aaaa4fca48ca96d2cea589a95a29a8c96f39d1f12b2de50c29a61cbf91f5249d91927e574b086595d2de25d4f5d42c4cb94d2c214e4ac478b11a6a1b062c2524a78f312b2c2b58b1246b38bf96711e12e2dcb336d33) (br 78 (br 190 (k 8 19 0x2b4ba8730ce28cbb9872564389f13f25c21ca694e13628c5688312e2cc25c2444790e4a83194927e1222dc874d42cc4d98a6d81225f89b0b2d88a794b65459ca694b4d452c8518a7984296f2466984384b9622cc538a18b1159162bc9e613e2c49193f2b2699b22d658cac8bb2722da3624e42f89b10e58cdea8660c59a9612e5aca49432c658425ca71365e53f33c1b6184478af0fe1a49196a2141e44f85989f36c678f325c2cc5bcb1a563cc6996e19e4ac33c799675d4428990d91466294e998b593327229a53c5d9393cd1f) (br 183 (k 8 18 0x4d4d1973316162564b997652c3390b1a726c2e29d84db165aca70729221cc3393d15a29453ace1ac21ca485396b10e28c9f4ac5c4ac96d29a29a53c4da7a42cbf05d97b16260cb3a862ce29c4386313e40cab97e2dc25a58c4396726a5b4b5a865252b34c29a664bc94b4d46284893617152c9197e2464ecb8a5618a4d42ea6287f12a40cb38971bd2ea2448197e26d4f2d658c2fca4a568581d8d789126c958670d6999b610e51c26c3187b30659ccd96b29c02c439772b261cb585b28e26c1d97e6791f) (k 8 13 0x2e653ccaab231a4acdb16721636cc193358c51cd596313328ed292b52c51c3956330e55ccaada1621c448ccc94d1e4308c694b2ae4fc61c6559931a17e1c44b8851a66cb4a628654f4394b38b530e5dc918395592ee48c5ab2e64c2045089d9ca3365a8a394f3325e45f8d917917e204628d9395ad0b5751332da36a5d4309a54f4a38bb16d2ea2ec5f9a65289d90b28627e53cbc94d28e818a38cf14e4ec20c53895b2a17ed494755c970353364ec529472ed35))) (br 71 (k 8 16 0xb32ea12a314a516a0a70fa26ca194622c52c999ca2ecb10d329e19c4594229a4f4268408e516a2ec42c492c4314a68b52859903510a29c5746131a2b42b43e90b2c42cc4396a3c86d90b1ad14ac684d15a28e2fc4a9572662b4b1604092184498bf26607a1992a1f44d8a78710330e24a8bf3142c44a94a6c84f8a527616a254790a52765552d13b0f23647287297e28c29a3943193d3060f21445aae616aa7a8e6585099b27653853976818569ab29e32c9683193613652c8f973246d190339c394a78932162ecdb0a32ce42cba9591b624650c3d9032ae36cbf34d6f) (k 7 14 0xbb36e5d4658ad16725616a48c9daba5f425c4a8e553533053a9e2d44d5430b516e65a8e2060d46983f94a2550b0851422944cc528678a52c45683909a42ccb10b27e52c4393b4ad8d09b14e5d4b38aa9672965b4baa8e4ac634a68954cc8584593310a10a6990b14a2ec5d49f84312e5a8c213325636cb50625d4b6b32628c498d2ea0ba25450975664328610f3294214588c52de294214a18fe1e633c4fa0669831452b32254bb4f425cb3))))))
(br 143
(br 121 (k 8 16 0x1632d664c5d95b11955cb993f1630b71ce8dace12a2dc4188daae39c998a78732663093f13f2669c8aa9752ecb10cc94d2aa53cbb18b4e454caba664fd3d1332924fc9c95d1332ce5b4a493f2baba93d09d17d59c9c8aa9892da4fc739332ea4e53d66c5118712e54c5589d2664e42844e90e5cc2ac9f92b272274b99532662664acb99352aa4e58328c53428c4e495554ae9623e8c397327229e4e458c5d9733a64e4ab2babe89c8bb1872144e457933162629c6106314b997d27ea98a9aaaac84e49d12e2d62ac6289d12ea984b93f55c2aa9f8a69551324d4ab95360442c9f89d14a4b8aa99129e1455d46cbf) (br 133 (k 7 12 0x1562c45f8d55744b863aaa9f825c409a73541944f96d34e2645d8d531d4b155177146ae9830bf52c4b85894b2ec638bb8a718e56a360f251c4895518722c569630b719e25c56a3614a2b48d98e7185b8d52c617e29c518ad46c7183987f16e4ac6c8a712b28c2ac53d1b0f24bafa48ccb) (br 115 (k 8 16 0x11927a2c6a58a595516a518439764fc2aa4ac62afa2464ac871322ec8102d4ad336998d91064ac4ac6c83126a10d631760bb162998bf146459562de2ac4b85693906b10a4e48b14b2ea18cb395319e72a66478ae96329a2c459c3f89716a28c48aa62d629a488a9b762dec59a752c25c4293f2922ea2d64b88527eaa97d1761222645085d8b12a60f2b896a2054b4ac1262d43c96229c518a508f196264264c68930e52c4b51461ca2c4a52443648314b2924d4a993f2d69597e27e394a68c54640f2268499622ecad46c25c3c92b0a51562c5330a546c1ac4391b162294bb38c29421c7f1b22ec214529c64fc28c498d946cc7) (k 8 17 0x911b22949d89916328e132ab95e33c1dcb787f13a10648c51caa9356e4af0af1325b8b199e2765bcc71471761dcb796713a1fc1025d96e14a364498a131c67a96358d79351062445693911919eab82bc3b10a998510971325545b8ad14218e2644094aa58a993315d2c652c9e9a510231d3b171214288cf2aaac8f227658cab9532562764b8ab94929e23258c9597d0fee18ad30e8d8b798e1aa55c9c9190c548d3d05d96e53c16c5d98e0a2d88508ad24c574508fa2363942dcd88a21662b4930fa408cf1aaa582744098a1e456ab2438b595514a11e2959d2322645584c88b122274ac87d26a678d98bb2324cc8d96e588398ab09313222ca38ab5ac1985ad5525cb9848cb592b15657ade33c22c9584c8ad5ac534a795d5f48ca3605731e18c6592e51c558568a393a354cf52cbf))))
(br 115 (br 145 (k 6 14 0x628451b221a46c3295517e25469c9c9752aa3644a95e31c14ea39462c450c5989b17e4ac5696a3149905897623c14355d1b09110a868c736453cba8c538c364718c72ea3142b54f4f487) (br 141 (k 8 17 0x5d8af1b65549a8b78e331ead97f13550c5fd2b14d2aa4ac798a71322945797e1a752c2643c89114a2b4bf1b611e574b7a662382444c88b0996f4c88ad2fc314db0c417e458db16f2ec54c5f96350c538589974ac7302283b0ce264a199e2b42f8bb2665a82152b1063cc278af05897e32e584538bf5e45784c86514a12228c4789b2a64d4b88a5394b0ade6c8379550592fc2145295e2b4639c631e364a99492ee5acd79612ea5753359c664508b51ca5d4146264b08ad2d44284a9552ea2649a89b162a58af18a11624c4c8ad14629d031712d61ca2b4554b118a5f8a094b584a1ade678c716126a554869b22a659c574d294e2baa192b4cd3f) (k 7 19 0x4b8cf17632e56cb38a712a2acaf1752c22b632c5d8af54d4f0cb4fc2fca394f2b652c2ac5894714b162a7a6617e3949e8d94fd2b14618f56c52cb7b165cca381786b28e6accd9bd10a62c584812d62ec39896956538ad9671022ce5c4ab15e4e4b30ad16a54c6c86c8a71362d49c9332ad3f13f10e4f42bcb08a717615e534aba6655a56818c7))) (br 103 (br 163 (k 5 10 0x6294d2c24345183b8ad13b53c4e84cd4f0a6a6658ca58ad32d6118e818d5) (br 159 (k 8 15 0x5a88512a1326c93d04d11e365712c63544f44a89b2c629c9d0539aa62c2d4488ab0f21566caaa16a32c3b8d309d29ccb88758c830bf84f12e74cbf1791b21746297f2c6a189b19629c9f18e14e0e625453885274244c6879083274b50a72aa6395a12e5cc4646285d1622e25549110b2360c40c48db360b6b98ab2b49c89f29c21c25cad887316a584a8c526a8588b2ae30e25c4595723c2b44584589514e1f49d1465583994f16a1c4628b11551555fca59222fa524aa98d1462d44c8b12b51b2fc1ca5187915e26a2b4b111e12223c23cb396115a438972d42c4c532d0308512e3143144ba064cc55c4f93314614656ac2162314429354342c4479a313625c51a362bcf3) (k 8 15 0x568b1296b38718950eeab8ae98727227ca70a72de32c5f4ae94d5845342e8b318b166a58b097b16631c6f12e9da062fc2ccb08ad9551aa1dcb091625c1dccb88330e5d8818bb332ae8b997529661c4f479ace25d33103176b18b187312e53a16312364b889d14e504b18e315b2f238caa8c5162728274bf0e61af282859791b222d0315e574f315710e61cbb0a715e1cc4b8bb10b2aa4ecb59621b238c5894d282162568ab9813ccbf6445f49695d0e35bc4b8599772aa2de9d96b12e2ba2b46528285a9631d1b))) (k 8 18 0x8f13a4ac3146ab4e0912d44b95518a5757115560c274959322825644f8308975f44a8c526a2b425c6991e354db0d50d528c4b9962ac14a538972a627aab81ca4e47f2c21f4a711625c630a213219c9a90e06227c9c8b109f3642644f98a2b2584a089742c8f1350a311e54c630a23147316f0ce584a984395e28c24429c9d0ca6c84ac48ace29d0b2ad030ab14b4f42c4554c52fa818b38951060c45b89718a15a294588c55842c2564a196b25caea1a0ee55a1679840c5393a0e45acb88972c2634bc9e62e22d4bc95a5542b4b58f32c4554a097515542c6d98a132244b897d2aa26a20d0b3651b14b31e4f4d194f10e5545549a8d18992e2c7a1634c2aaa79731762d49a90b40c50c8d93b2e651c6c94f4fcc7))))))
set_option maxHeartbeats 0 in
private theorem closedC1_6 : ClosedState 238 (((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).2 (Nat.shiftLeft 1 92)).1, Nat.lor ((Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).1, Nat.lor (Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1 (Nat.shiftLeft 1 152), (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2).2 (Nat.shiftLeft 1 92)).2 (Nat.shiftLeft 1 97)) :=
(br 87
(br 108
(br 98 (k 7 13 0xab11e3bc918a988f0e703311e4586f2ac4f9e632c39ca986b21e31c5588f27216308a094028e60ab22c2d8a72ec9c92a21e9794a1e61cc9989517e3bc5393a15625c2a67991b196a784784989f3cd3310f1de146798ab27471) (br 119 (k 7 16 0x26a27c2c47389d1561cc4dc9c89b1c60f44a84c8a312a2747d14e34d230912e25e4539352561cd1b21e5f8a393923e43c9d9351a624629c8f9472944e49d236638b713b26a5ec5589f27221aa795d1591620bc5594a29cbb) (k 8 19 0x528b72722fc21cae9530bf2ac8b13a1625544689117e3e8228c716e294990bb1464dcbea662ba32c2a9392663943e87295a1765acab94a2744c88f8bf31c1ca2acbf0a727255cbb18e9784595936a234a096130253cbea6e9189d8d325e2cc3a8bf11f25e278c70b726a5545891f17e5da3614a27656d5d2664e45d8aa91f26e59c568bb18e25c4e9392ba67a1e0e64cc4a8b114e4345544a8e50bb26e1cc71ade5f85285288b62cc707315f2a65544d4ad14a5d85d99e2dc63a3618e2cc47a1e25ce70a72461667390f09521e24c7391b2b439c23c718558e347c499165882c49c8a558c395330972fa5549faa62ac5385d8a543ccb1a62644e847c972720aa28cb089d0ea26c9a8ad1762cd1b33cf3)))
(br 98
(br 24 (k 0 0 0x0) (br 80 (k 6 11 0x8f0da47cb11aa28c1a43694e16e39cb513d14a2c46a87389d0da5387193720643c9e8e71629985189e9aa53c5891624632c818e72d539) (br 192 (k 7 12 0x1032aa5a9331531e62ad390b51ca0f49c90d1743684b8950de29c1bc538e366c39c8189b0a726638c0f5bc5f88b1d45283b95531a21c13cb507a1b4b68719372c65bc53c71aaa5b43683d31a9c8fa20639c5a8bf0fe22c694ab8672de2fc5d11b25632c778e30a71de2d47186f1363387991f28e38c5597e3a84f9331161de3cc951b449) (k 8 22 0x13640c4b84988d9b540c4396f2da3e8a796d0e439c558672de25c498b68fa3881cce312a26c658d31e640c29e4b89b21e3782289514a17d2c68187512e3bc8fab21ca51c8795712e5f9162ea15919e8196f0e725c7508312e3694e0bf19e46c8f92b534868ef0cf0ba1dc4189b17e32cbe8ef254b50e321a4dc4dc8785d0ea56443c9711b0568196f53438ca787390f27e1bc5395b2deca88f96aaab922489b8e30753945548788f84a90324c8b53c57cc688f8f321e6e4d49912a6254b196f13b136255a51caa686d06b1964ac33c7992abe90d4cc3cc9593d14a0e42094e19e43c7283d17d2ce3954f2da5ac5349994f0340824dc978ef5647573454cb196f2ce64487887b6a16f53d551b55b45b4c898d2666643d16d1b47d0e715647cc69a92de644a989591f21e39c4aaaa5f4868739551de34c492d539))))
(br 88 (br 93 (k 7 14 0x11f28e57c9191b19643c1dc8d90f36c678798cb1c643c8196315319e48c818e71de43d590e323e51c46c5f2fa4e448c8791f5743a97e25621c3896310333c9c90f4b43bc8d90f28e47c489264588f87395717ccb8ab947302244b190332e2988f92d22c25a658931b619e60cab94712236c818a639c9527223e39ca50e739533) (k 8 19 0x2465749689594d04253cb0aae29e8d8a791b0de55c5748b154554818aaa9aba89c94a1de604959034d472840c5288b48c5392f10326a25440c8b12f25a4e4a74ac87a7a2563cc4b90f51c5a85587d13a26455c9c94f0ab25e958e55bc8d84fce887512a4e47d14a2ba534a71ca79a3e13734a21c1bc338911b621d350e3394a709d2564c84c92b2dc5ac99826d031324cc9d21a2ac3991b2d4d317b07a136604a78e7122aa84d8970972547293914f2ea29c4a89746cf304d9332720f44b9194dd0f1190fa5744e8831ca0972aaac86726a1572369a89d1224cc7d38c1f43b98112e2749c93d26e87a3e28e53c4587d03b1161f49a91b29c5aa066784a90d28e5549a8b515527e8d8bf2461792668d89f28e40d370ba9352ceb18a516e14f5bc52a720e64dc5b91946c9983e93313354c4a8ab3cc538b547c51c1e49a8b51b68181cc67b2a2949a95527647d370cf27629c918d305647d1b43ccb)) (br 158 (br 106 (k 5 9 0x1b62fc458cf0999572aa8f88b19e7189188b3bc67c3389119647c5541592f28222c538b338ca1) (k 8 16 0x4ec2094f26622c5b89999617e1cd5308f8cb22c87832d0f1c64e443cb59390c4a731c51c9793319907f3cc878bf47c40c798e710e5389f91f21e3cc9999e5683cd7526a43c16431c3d94a2b45f94e13614ca690f14e214228d314a9993a0bf21e818730e316633c498731642489f90f0921153527221424616c698558e34ac25c71a8e43c1c5392fc21422d0f2722acc716e529550c72061b42fc358932f2528950a518e36c678950cf1032f6638f21b59913f21e4e95a4c89c88f2062ac4b49c9031563789792329c3bcda90311e3cc559a61164e49988f14e2ac9f99643c38cad19e16f5d49a867a8243c43c529034cc2946989790319e7194e20638c678b31a64c939274910e72ae4ec9992b1e64e48785296327222c9a9550ab3cc5390f27e36c8199627240c5589d0a743cd30672764b49c80c92d2729188b0cb11a1b46d94e14e4e91f31ca1)) (br 28 (k 8 18 0x26633c778558cf12a14e20c5586f1c6464698bf40c2824cc6f10e21e23c7989510e539761c64cc958bf2d653c3ea724e83d8a38bb2ba23d351c623453c5f91f26e4cc6588f1c6be87285517e24cd293917617e3cc33ca74d49d2b446c4d4cb2ea3544286a8db0ea32c7d15d18e8f86a8b31961aa6da6607a274779411ca4bc4297617628c728f310e2147394e06f32a4bc778e32aa4d4538d32eca391f0db32c6a92223e38c4bcbb1662143b85398e266d087293a635392841b4318c712a23c9998d0cb13e4cc8f94220638c9a86d96f12a51cbf16e21e4e4c710a1b11229a92d16e2147d0878974d44a8798bf16634c6387b36c4288d29c43cb897d0b79192557527234d3327479) (br 78 (k 8 18 0x47c5a93319e0d2144718438cf1b6698bf40c6b44ac528b51034cda54e446c7993521e40c678db15719ea093310f26a5d4798a515921e47c36cf311e2c86a92a2b4a72ec34c639471032de2061a5750f62de1f53510a678db99312a5bcdb27216631c2d87b1750d234c2d8e333d871031c623e4fcab93928e5f8c706715a31c5991f04d8692542293525e47c9c88533ca707991f236244cf1f54f13b2ce1dc9c9370d326eb784793713727253c91a1e26c95a8e2fc77877a3e5a88f90f2062de4dc9c9a523e46cb514d2fa144b783492eba84b88534d331e40bc568590f21b63cc818cf10f31c43c978a30f223e38c8197e1de47c8d90f31d351d49c81cc5b8c727271863a3e4cca51031224bc7791f18e1d44786391f2b45f8692d4429321c61662d4d31e640c638bb06d8d32d47988520631c5d8aa18e1f43514f2664b447c4a96a2ec72a722663944a8b51c62ac6a9221e4a1) (k 8 17 0x678ef0db1962fc8f88d91f19640c5587d03a354cf2d471819c7990329c5a8b313311629c38ca49b53cc8193f21e6594a26618e36c22c8c94f10e36c2916726e53c9c9662066588333c5f91f10305b29c358b509188317e29ce332c22c4f849a8e47cc729443c738f320631c4bc678e70da28c108ae91671871a3e19ea384aa662764cc8f8a391f266d284595b28e47d5508d99e47cb5634ad1e42545390f20628c6d83e8a321e1b65a9aa4bc504b691b27229c5a91f31c2de4b53314e32cbb28446c9a8e331a23647cb515643446cb789b0f62cc4984f21e47c294a306720658c9c91b12633c5a9b66387993928e12e3cd1f04f206568b52fc99)))))))
(br 77
(br 153
(k 8 15 0x588a310b36c48c8d9c61ca48c8d8b113e658d505291e2d42c4b397146c59d3714d2c25dcb88ba97114aa382888114e91a0611e25c4885189d27a14e5d9592dcb393709514e394478b3a6e659e62cc2042845a8b314619c47893274194b5a6e05112e5a9966d85a8bb0498d917651c6d91e2722153727c26e46cc513a2ec5a94e69a1e12e4fcae9371ca4e4364729391322c4b718b1812eaa394f27e6283f89d14625c4295a12a5d8a59ab0b712eba84885d354538c516f10a3146a92d2829f8798c529a6344f8d54dd0b0bb1a62961cc4289512e628ad07b1e61661ecb728625ca38a70b7166629392745ac628d99bf15914d4d19529a6052d4dd0f0b72de69c5189714e524b593b2862b63cd3f0e517625cb88f353c5347296f29258d3746ccf)
(br 90
(k 8 16 0xa188b25619c4ad0f10f2fc2dc21ccc937302434559ce4a8d30d30db65c499630ca9ce36d551f42562cc9f90f2362ac339ce34c990db25e28c46cb71a65085b84883b0d22846290d39c539761325c4b192f2b248cba89b92f5ac1325aca68a734c9d8c71762dc958d53bc52cb893921e2649b8ef256738ad88f1ce2ec4e84c87931c2c4cb40d470990c25544b8b109720652c4893a43454cba96321a274c51aa14646c5d85d96e58c5084884b42b9815349da6e16223c5f89716e8da1e65813ccb18d2ea654d786514e51c611372fe4fc8784110a14a2144fb1a3a85693a12f13e9b94315a18a2aa4dc209412a651c7507f26e3149f0792b5032642364fca590f0d636c6132216e24c4c8610ce27c528751e4a131d0b)
(br 160
(br 80 (k 6 16 0x1aa274698c718a2ec38c438751ca264558a31b6147216638a51ca32c9b93f0c71ca6d92b1e65b8294e311628c498b30932ece70750d32b651c958a32ec6d9de30891) (br 72 (k 6 11 0x1d4738458a38ca27c4687d2fc538799371ca24ca38b78ab17651c5399e4e88d8bb354658728e70a72ec4e8b3116264ad) (k 8 18 0x5d8979472160541aaea14e23640c85895146658b31d429c308538e32064ec9590b062658d34f438c978950ea6a8cf09a09fa1651c6d92f1aa4acb70bb1ca6393a2b638c4e8e51a651c31ca3a160d318e33c958c253c9ba363cc2144e8ad90b46c698739e69f98a1ca1d46593d1ce2dc5d88b3321ca4d4c688b1cec086f2b44fc5592b0a727e2fc4f8ab2544fcf321632c698e312b1e61d49d14713e18a2ec6b0ef254a50b71ce21c6589519e1e633c4e8cb1bcad10306727646c69a5e42c53cb797b3bc34c658e74ac2ec718371a61d41d53551c46c7193725640c4a9ca0e62942552329e42c2ec8d9c634c4fc518bb14e798bf314678c26c86396725e2ac34c63b224f49a8bf2ea07f11616c9586385b0e74aca38c25f8ea1661cc558ca08b1464b4a597e2ac950b70c72165f94a28e1b69f9231a619e31c718831a64ad1b043a7e7998a0ca2943a8cf2b499)))
(br 167 (br 76 (k 7 14 0x43c8d8e314322c3f85892f2a62dca58b326a0f22443396f2ea4bc9593f39c8597e21a1cc8d92f33c18a5549bac614e194528c5276ba9471474b4574a59370c539ca38e348c4ec538c51ce36d0f07517e29c508a527643cef2364fcc7) (k 8 17 0x15b12a29c8d8b71c6216246236554b326a778e72fc52c22c1b0e62dc9c897106678a991b0a733c599031c639cad11b26e528438539032c646c7190a1fc1d44f4a51962546117e6289a8c094727a79895848a7a6d89c88117e6a8798db14228e4f4528a71663650f17e6283f8852de46c978970a72b4a38f32726793a1622145f8a103c96e2c4598bf0c512e2dc9590f39cd916f2461962b50317ea388d9c6162314574c88853cccf3946acad93d28e3bc718cf1830ce21a51d2b12e43ce70cb1ca354628bf35e1c64bc8d87712e28438c778e729a33c568a1554174818bf25e9a8d52442945b8c526a354a396f216958de25e4f446c6290d3644e8bf122354a72ec31eba94915d1764e477a5e2fc2942796329a6d4bc8bf18a36448ce327c6a89a8e51aa314db19e46c3bcb18bb14e51c8791b22cc7)) (br 174 (k 8 19 0x31e27c7193927e3bc698f31063945b8918ef16e39c9f83ca1e6c84bc4fd0b1c6638b720423638c6c88a1a62fc4688112e528cf06727e33c750e3206729621b21143a83946ca1e39ccb12f2de62ca493f12327e2949f07536c43ccf10f19e3949f9b225e0845293f19e0643958d204c716e2ecad1aa1c62dc7397912629c558752162fc33c698b717e19e3645f8ea05533c3bcd317e9a8718e716e2fca52c432c859423547d1031662dc3290f0d917e518a510a27238c7390f1de2f24f45e49ea1e3bd350e321639c878ef126aa8b596315a54c9c8678b18cf1b62b52f1c654c77a6a2159914b0ca284524a58d90d95c4a55d4554508a517e364738ef4fc42caa97f17e3bc9f90f21a33d1b31c28c6787714e19e2ac6515a2149113d09a33c7188313e28c6d8ab0c714a43c679662fc589a64c86789736e3ccbb863a3639c818588b995b1ca6348114a1f4a18bf14321633cc70bf1ca31d1b43c8b) (br 181 (br 76 (k 8 14 0x27cd308315a31d1b058a7a38c62a4636c51d0f0a721e42c698ab14a25a34ca19352de1ce42c878d32fcb10f316f1b6538e314725e4dc9f96f33c7398a25a39c39d4b2cc4f48594721e0f234c06cbaa1e54c9fade21636c41947604c71841d4738f31a628c4bc7191b0ab1c634cd9146628978e72cc36cce87f25e58c9f8978a348c48c698db43cc71cc2545190b1e62ac9e94b1c631c508b314a428a68c73224ac979232fa38c43ca38c71c65f48b27e1a622c5f92d0ef4bc9587987b14e31c9597d2da6450f55539) (k 8 16 0x4dc9693f0a318a2aa43c9686ad086914727e314c70db1c63149d087a5a21a3bc9589bab659d1b6044f4b192f27e42c738e318e2861624ac4e8c734c7188789f39c9fade2ce4dc73b02398b78e71de3cc6988587790f19634c9db6e5bd3f16f1ce34c638e327e8d92e21629220c4e8e51e45189e8e71b2628912142c49f89790f256aa8d51ca9c85193d13a17e11a53461364488d52ec56c4287312e18e2fc9da9648c33c8d9931e68585f99312e3cc3cd1b2564e53f0cb15a314698bb18e48c2c46d8ad17e2ec95a1639c5f4b09372724fd5b43c27c778e71e64dc8592b51c8b)) (k 8 18 0x21e3cc2ec950652749a8ad11b27e4bca516d26a2545f88329a088ba8bf18a27e5286221a1564a84511b27e528c20d528e36c799031764e90f0bb2b491079b522344184d0da1f4528468a534c3a846c7d0da2349a84528c43c3f86d0ce2dc399bd394394528d311a21e3a89229a43c5f43692a28c3a88796327e564a3903394912c443c4288b0ea2542888710f2367985b9c621e46c7989b9662dc4299e1de48c4f9472065f86c8b33025bc1887d0ca2dc4a88511b1b63cc46ccf11b1e65bc818db43cc508b14a364bf28c5b44795315652c71879a3628e38c6c8655d49a85994a6989f91b1ad2fa0626443a9ad2fae2ac62da4dd4d16314218135a124651421441884d0a5a8e39c8da9a62aea23642ca68752062853517b21a5284199154cc708188a1d46789514a5680d24d4cf1d45688524499)))))))
(br 82
(br 119
(br 90 (k 5 8 0x598bf1422de4ec174b110a28c2446993b2ed470aea324ad1f) (br 99 (k 6 12 0x276584538bf29e52c5196f16b34c8d84b453a4619c878278852966993b29ea38a08a710f2363588d9462fcbb) (br 93 (k 7 16 0x43c4b51b18b14317e7183189332a4ec5596310236456cb346c1ce18aa797b58c584714ac34cab85fa3651c6f5048f83b89d23253c34c9589d19c4ecadab250c0ac488ab13a2b25752f23e43cb0a7a2b243c9692a2fca70a11b223e39c799592ba4b4e312a2ac868a594f1622cc8f89d46c8b) (k 8 15 0x29c264ab2e214e4f88308114e19c29c9f26e9191b0d52364dc4c91913e878b187725e51c698978ab1e69e8868518558c20f44f8d352c4b8559572de25c1bc4b9a639c59932b5886855ade1cc4b94e30225646c14e51c615d450cb7a7a6c84189f0e219c8d93f28c3649795727e46c975045d44e8e329625d4f3144f45587192e4bc19c6c92f13e43c3593a16f21e1f4329322c4a30a1354ae96e1371664888313e2365acad9790d64f4a70e323625cc513712219c3f8972c44649694f27e52c8784b8718be5e4538731ac29c398a592d53c628b146c5593a29638c52c558e34f451c978e326e4b49f8ada36bc846cc55043995d28cbf))))
(br 115
(br 98 (k 7 16 0x12f29e2ac438a094215638c8d9320a7254a792f0aa21c4bca09230d622c438638671564ac19d614f4869431841886592b14e25c718c711611619d3d21a4e4b6999284bb0bb0aa12c3f87315f14e2e8478c74bc2ac22cbb13e4a81283d2de25c3393d34a04aba8d196f0441743126419cb793f2e25046349fac211e2ac8d86391b19c1943589511e29c55adeba8c26c8b1) (br 108 (k 6 13 0x60caf8f311f12323ecf9030539e616243903564a196f0b5a464ad2d38c33e58c45a72644ab12b2662c691a360f240c5586908b1564c84c92f20657c2ed0f23e5988d91e6387d) (k 8 16 0x46c9b85a94f0228f94711e12a23e3982f86f21e8d90d2ec47ca594f10e22c568ab0fa7196717512e2ec2ec8704a0c44587916a53879895a3e51c2925057525a2048697659c2ac968871762d4a714b30653c5b8792ce2ace318423c518bb09f90f4d59508b1532365d8a714723e5a88d90f31622c5d8a716a3aabe0d617c9194f13e1bcb78b093f232518a711f2d48710f05b0e29990d3ccb11531612a69192b12b2a629d1f21e04f2c6c18e30612724cc9190f22ca09462ad3d14f28e14e2cc29ca792d166308b12ec0b6394bb13e1e4599032d44c84c83e89938c5d85a89914138c5d8c25193d2fc21c9191b13222c5587f0990a31264583594b19627c2cc8b4f43093938c47c0c421c6f4f40ce598c22ac1ac5a91f1162aca12ecc7)))
(br 121 (k 8 14 0x4e44388f09721a1ca5394b29e4d4cb0a729e4ccc50c525a42ca39391b521a48c9c8e2a924d49911b53c28c6289d27a27a4d4baad61a61f443aba2c45d46293d1caa7a7e5f8bb13d10e25c7189f2a62362724fd3d2da0de28c3e88b26e4f88d93729cc50bb1ca54c538ab26e4fccb1352da4fc4b93905383993a1f44ba365ec9f9ca27c4dc8d87328c29c559531625d97e8f84cc9e8cb3145185b87f18a23c4e9a60a72ae0c55913a24cbb17e16d1265245d98a34c47c4395b0e648c538b88bb216a797e8d89d84e43997eb5834d3313a13a3656d272969354dd0f) (br 113 (br 143 (k 7 15 0x4e4b18b72562e6524cd98746c394b19352ae4ec9c88d8bf26aa78d513a3147d18e0c70c752c358a31372924d51b0ad5749c97e29e6293210e4dc4b8c517655c2725c4b195f171654a79751e44998e2ac8b0518b13141e4cb26e2ae1acae8630812ac4c8792dd33) (k 8 16 0x3062645f87929e4e44b44653b14652ca0a0628262c438a0a9640c434919324ed0b1af2d655c569471a628658cd396f30662c4cae615a27d4b0ad0c2394cf8bb27229c29ca5ad691858ca595a51d0b2362ee31caf89927262c6985383f13231cae94b46c46caea162ac29c3589923642c29cab08713a53c488c752c4f44e8751322ad4140c1bc5383994f14e2ec8190e2ac40cae93929e4c8665f857ce533e27c9c852c8115667cbb18e17e1bc2be1e45987d1324e8b118a4099f17133ea7a3613e51c95a165ba5e17e31260cbb9872768d90b24628e58c9c8d316e314ca93228e58c9cad625e524b19672b2a085f8978992d64ed1b2169a88191b30e58cb593b11653c9c9334b537)) (br 129 (k 8 17 0x1245d8990599492b45a94159c2ecbb8731a61e45988f28252d4308710a2d64ed3d272a789d92d25e264a789cace29e21c6994b23c5186c9670d910e3c8a318a25aa190b32d4709695913e859391b23153708f16218a9b95d1432c65241e496a162ec4ec5daba5ac4bcb3824ca1a162b4b789d96f0f6364a7574b59372640f6598c5176a78296564c1ae621d0b2d45198e0b511e52c5198e28e9b8398a39590d650c4f88f16a52ca798e28e9b8c665a1e13a62c4393f2560ba94b2643892331d0f1352da505372a653c6ccae88f2a62aca78a78a71569f852cab94f2650f4f448c9b895a16236658bb56cbf) (br 105 (k 8 19 0xab25613a29c5d95d13e2cc29cae84e9622ecc18c610e4acae91b264bf0658a717e4f98e27a6642c46385b0fe2756313b2562749b91b13217c4385b18417eb69232e25d48593b60467cbb0bb276264b890a4e4292c68bb09110e50c4c8638914ec2843c8308cb10a638b717e2444589942c29c388a11062dc658bf2ed3d11b2c442c6589786b29c42cad86b1962dc8f3655d09b8c52c4ac8bb0d925642c9f06b19628cc71232e213a3149c9325fad616e2845f8b117527621c9693726a4fc5892b42c2fc60cc090b2769a93705faeab5a8e5a859ca72564e48d85b92b4fca494711e12b18c4f88f0be1f89915d2924fc5889f28e9d9374cd0f) (k 7 15 0xc22365d83d8911b22b65646c89553c9e91e27a28c4a85d99d0d22b4750fa29c5a92e12e4dc6c8bb27c29e4b94712b15a4f44b94e54c4f93747c5583b89723628c43c6a9472ec5597e27e51c5697327a2fc27625ce49590a63c8bf156538b531c4ac6394717625431cab26643cb7)))))))
(br 106
(k 8 16 0x858cb1de19e42c6f0f627c42cab26636c5f48f8cf1b65d8308730ee1c63bc6988b18148c1889f13f1a65ac28d0f2464ac558e621e47c559231b69c94e2964f44191f1264fc8790b53c4f4bf9475042b68d90b05f86b0c65393316b2564ccdb43c4cd1f15733cbb274508ae91f25e1ec918bb1961a62849792323e2ec65aea29e2ec630bb25e4ccdb0631b6778ab0d31de36c5d8778db02a208698ab0ba32c6dae62163bc6d81a90e10e4b97ed0829c328a78cb11e1dc5fa166788587d0ee4ac5d83b8a703a56cbf13e6d8ef1d443c5f91b13f21e24c4f885a56698ef1561061acad89f1de6d86d9420cf13c9c8108ea20453c9687797d154350d21f559274b5)
(br 101
(br 90 (k 8 16 0x14b09514e54d2b26e1264ac4797e2b42ec998532ce32a17657d5b2825249f9334ac2b6458ad8cf2864a97e2b51b15310e47c9b88f2362e299a460b191f1664fcc1a362ac9b84391b1565e4ad33c4fcc095d09e2ec20ccf2fd0b0ad0fe48ca788697e2ee53cb99631632869b8539374cc4fc9b8b117e8599e6d856861c53a3659c4ba9e232a38588bb03a8971b62c51b33cbf40c29c3785f86794b30e29c3b24c4089f8d08e60c61bc5f8db29ab394b2ee2ec4ac9194d39cb107912a46c4088589710b12e4cd1b1026d88c89999e2fcb14dc0f239c7717e05e2fc538e746c8c93723d0f) (k 8 16 0x771ce1c66d4d92c619e25a23ce72b251c3381a82f8671ce478c22de28c8f8671b251c534cc39c5f8cf0e717e8d90d22c1cc468e329c14c6c87f0bf19e43c6c91628c14cb585f0ee4ac14c169633647d11b0ee48ca707188111e07a34c5f8faae846c8791613738c679b2a78aaaa8a98e726e0cf40c738db22c574698bf29e3e8558d31261f45743e8ea53a6a21640c40c858f32a6398818a7266272604539330151e6ca9795f48f15643423c86873873b2a27d332ec950a71463945588f94f1c629627c498952ece70bb13e4f447a1e508399672962049e8db1ce2ac1bc5f93d1b225c6783b26a2ac550731622ec1c41e8550a222c589814d4d2817e29cab24607c8f8f321e6c87310b2065e45d962be88125453c6c8ab11629c43c7391a4d44d49f8e721e51c8f94f26613429c998ab1c6234d90b433c81394ad))
(br 105
(br 90 (k 8 15 0x2ac4785894313a4647793b11e2ac2fcae8851761665dc5d88513a87a360bf46c879632ee4ed0307717317e58ca19771570c6204238874bd0304e94e14e21c4f89d2fd0f0b11762fcef5bccf02cd7f4dcb389b88f43c4dc1849d83c9750d629c9d16287ae64ac5dc194bc93f31a29c771372a65988684f90e22cbb9620a62c42485126e19413e0d4872b25048f1764e97e85821467939206a68c09551de58c81a6a16227ca594324646477885a561de4ad3b5bc3bc5d88f206a9a8e1622725387911e13219c538b12961743c8599371261e51933d33) (k 7 17 0x23c3c86108f2ec3d8ab0bf04713e2ac8694e574b114208b184b790311e21c2163cc8d92b504bb156284588aa1815745d96b10f2ba25c5d8aa284a0aaa2cc28c538610791b627c469664cc5588190f17e2364ddcd0e328e36d790b32344f86d10f0ab29c958f32ba458a5a66588a13944c8778a588f27a574bf02c9321cc478c089eaf211a2ac8b073042539664e8539ca4cc6514d2fa43c4383d0e31565f4a117639485))
(br 93
(br 108 (k 7 11 0x1ce54c58c7513e1de38c73aaa4d420c5f83a8bab587988f5744b4478590ee234368831550ea23c8b1bc38c738298392f212ebe90d255330bf10a56410a558e311a539330e70a25049a88f12a29c8b0cf17e38c73b321162c4468530e719e46d350b4ad) (br 103 (k 7 16 0x8d8771064d41cc2b8e715623c3b9160ba85d184951669985f8611661d4206588b312625c5d4589550bea78ba0ae2043a90a13447cab8ef1662064bc3994325a51c77ade4783d9565a84a88f1e62e24bcba88b26a2accc93327a1deb78a592f09e36c4a9330e626652c9d92f0b64d4878ef5bc418eeab885885a5e47c47c458f628c870ef51c9d11b2aa4cc428bc81f8770d21b64cc96ab251c9d2d4ad) (k 8 18 0x1e64b45390f2822ac458930a723643c28c7991b3bc81a6a0ee1cc5194111621c9509f1260b49190f12a42c818e315621c3a8af84788b1d4558871bc7996202d0ee0bc2d90b27a4d55508b254ad0931661cc8f9472161ec5689f21a23c4e96a16a14438d572360ea4b8a71562824b4a789d27a2c455c56d4112e29d2f1492965551b16a7788713508f17e3bc4b8875bc5a8458204b991e998ef46c12a4ad3326a2d453c684bc9950aa2c45694912a9989a8952f64792ecb85a8ef2ba46d5743c2c458cef26a2c64acab11654c8190f10f2ae5bcad95329e2cd330a106f2deaa94114e4cce339cdb)))
(br 80 (k 0 0 0x0) (br 95 (br 90 (k 7 17 0x9d0e653c498b346d0317526e604b59392ba20c7790336c13a46c2d8672ce29c4bae63bcb595b2861b621c538ad12a2c44e88f40d6f14f09343c1a4a98a71d425c5396213e25a46c1d11b166684611629b8878490ca21c9b94d1372de4fc438ce30224c4c95a4e8a597726e8686d96712e162274878ad11e818b387526e5988333d0b11b10e1cc418931ce8f947) (br 76 (k 7 14 0x37a53c9a8e72061de46c7383886243c478209953726043c83c89616aaa1ce25c25ce320622cb10e312e1ec1e90d1164f85989f1165584ac6790b20651c9f871b162f89c88b2ea4b49f99926abb9461e640c5898117714e53c1685988b185750fa1249d10310b21e46cad1b63cc364d2999302164ab8819ad4f43c93a1ce38c5588b16653c9a8b788711b10e2c82588b1d49d5d465) (br 86 (k 7 15 0xb63025754f23606a274558db29c2c46d87322c1b2a78b105122c538538ab1162c4150d914646c5388b1629a92a14b27e36d791e651ca49890a71c647c558719b21c62ac4585516f08e25c878411161cd992c55d31a0de0e4678a716251c1c648c6d91629c39c918db28233c5382acaada11629d2d3942340d42a86f11a738cf0e315622c6da7a0db11a539622964e453c5388b2542543796f21e4fc168a72c4ae8355f555) (k 8 14 0xa088b0de1a44384fc8194e558598ab0b327a7992b12d14e878959464f8d68d927a4fc5fc9790f23ecc9a528e12b1e66954b09f2de3653f5f447ca39b12ae6949e8f362455c9591b1de47d814d45cc9187194643c46c7990f64c458558871b614c478a328251d810cf23636c4347187710e51c8b52d750a71162acad93f21e47c28c5386f12621c4689f15679828d1f25648c798379370a26b43489310e2351b38c24cad8f3029d1b4dc9592325e7190f36ce506109540c40c730ea2365d45d422c2a9750b42cc2a8e35f5550e7256434878ef4d54f08b26a40c87aba12a2ac7194e0e336c4988f8e311e2ac3c8a38be24c8b0bc9890d6798db10e1b69b855c5d0cf0ea8d8f338c3ccab29ce50e313e51c9c84a8ce24c206a69352723e8cf8731770be4a8e50e33024e481a9e0955f41691e1d48b274b1)))) (br 90 (k 8 17 0x4e96342c418a710b15710e36cb346c9f89711b14e8183c93309e26e62c8d93342c478970aa22c18c4c88d83d8c65988314e6d8e70a740c23c5589b83a1b624cb88ab10a26e5bc8197d0744d0aa2ea20c478551844a8be8878c211e2ac39c4783a3ab420ea23ca686916f2064c93a32ae612a1fc3089d14b12a99829d1b26e458970a708711e4bd1b12e51caba065bc2645984ca1640c419b639c2c4aa92f28e77a9e14e2cc2365c4ba95d1066da1e2364cc5889d25a25a1753f21e8194723e12636cb789f28e77a322ba0d236c739030991ce40d555f4634968e55e49a85389528247c87859ab20a212a29d0f206d2881a5a3941e41882d09a50535274ad) (k 8 17 0x558831e610622c878f30ab1e61d471aea2642ac4ca6a4e8338a723218c9e82b11e4d40e8b59752664d4551062b4a309f32e2064bc338e71e647c41a9e2b622ca391f1564bc22c559032764bc3790609a57c238631461e656497955174a738c16c5591b0e355411d6d1370b65e41508d8352da2c8416b446caaa6a0352047189d2b23795a728728e310b1e6a084a9191c63e89b8d90e628c8b10b26626a5186d9331b24ab0227a38c728ab8729351e54f21e8193904d09d1f45389e91925446c818208ab26e43cb98a30e32062e87712a5385587f2e62548b394b102b03a0ee4d49b9b22ac0743398126a1249d0ab1a125a6049d2ba3323bcab9a51636043ccb38a33649e95d4d4652644dc5590a2366048195d2b4b3)))))))))))
set_option maxHeartbeats 0 in
private theorem closedC1_7 : ClosedState 238 (Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).1 (Nat.shiftLeft 1 157), ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).2) :=
(br 97
(br 139 (k 8 19 0x1aa574bf94d13a2e49c92d2de50c8d89593334ca784293909a184698d08aaa962e49c84d2ec588c525624610648d4f2e652d2112d1aa52c34d6f33c5bca58a5966314a1843d6125a69c8b1552862ac5891934c274a98b1091941162b392b5bcc98c52bc4ac908aa92b2ae5849092a4644b48c86253cbb4f455c2d8b32aa64ca389198a2a643455c5895d2424f4ab2ecb9ab62de27a64c5393a67cd397f17f58c64cc799f17258c8b0532725a4959632bca1a3e778b79af2da51cd49412fe564628b32aa2de5554b2e22b22ccba9554b45c4a59a748453cc394b1aa554a485bd4f51c56ace2ea53c5d8d90b633cc386295e26d5b16114e5fc4d94713d2ce2c4c594b0fa29c599232ae33c9fa9e15e354a993f29e26d5b46503) (br 119 (br 149 (k 7 18 0x654b58850d61f4cd89d2464e4908af21e53c5353f0a108e19c8f94f16b0ce8793f16b27e644a092121e69b4e2de5ec6993f18127287aee25a5546a8b7aea4848c8d791925a5555b1551b70624d45883e89110a20caf2ace316f18a1552ec96b465ad3d55c1bcc59612324fcb98b499d2c22c29e98327ed18d52de53d47) (br 135 (k 7 14 0xae96f0ca2d4568b118b1aa2bca732e13a5ccb58b50ca2e4568bb51c6142de23c4c953172275714f45698e2d63142d6ac95516252d1f2860c50c558457ae214e2bc951629e86d94b1629ca462ee29ca39852925349e96b1592c66a863aa68c9570db17734a31c5d8b89632b255ca7ade9e89a9a351d2d) (k 8 20 0x4b45645396734e2eeada9e2b469ce89771aa24ca38b112a14ca784f98a9e8bf9a52ee64ca38ab147434b591958c4348c8aea8e9f8b89550a1aa24f93f2721aa2c54734c4f45b4aa9432424f45795d29ea395b22c1842c664d711564653d0648831aa50cb18b34f4569392744398e142274a597514a18a59c8694129e5ac4f97f27231caf38c11e4fcb190611e4fc4394b15610a2e45293a284c91630874fc4e95a2d62ac639531e627257456a7e0312e259caca7a27e544b595d5a56f2bc5cc3b95d15e2e660d7730a31c31c31d4b62cd391628e54c638a707727a27a639775bc13c144c72dea59768f957))) (br 143 (br 113 (k 8 18 0x4ac3995332c59c489e60c51622ec489773ccb58ee232a38bb8398bb2fe23c6590e1dc91ade2a2244428bb2ba3021f4ae8932c42b4ae8c287d68c2b4b35a41f4a3981176244d7a328d8d79812a22ec91a6619d37248cbb8ab21c58d471212d25dc204438551aa07e5d85d0650561756b0f239485855996a592e1e621c6588ca1a2da5fc3b96b19648d6f2bc1e632c910ca11e194774cc9f0b112e15651c4391b1664e83b96910a5ac869470c51222cd1b2665799e17620c604909722845cc23d4b23621a52cae94d21448c24c5296f52c909ca15a1e42e84f0f62845caaab8823ca591b1ca3c824ca1959172aa97511b2967290e1422e52161c554438e526a4859d07913246c418e5464c7) (k 8 15 0x135272574a58aea7a16a2e49e93f4644649e8b69332724f49fab252cae8a38a72965c8a59591512e4b583d96b20c358a30a329cc762c14e28c5354b30650c58a322b51b0a321e31c9f82990f2746285fc298a32ea5a49f97743d8b191242242c2890891176a789095a8d85a94f2e631c51a1a2364344f85588313e4fc95ad25bc2b4a78b10b528e6a96f13e87996858ba8b526a2145d45893d5749983793f12e2725449a94d12e4e84acb389729c2bae60f22e44e93515a13a176c394e25c21c274a7196c7a1eb78364a7876274288970650ee25ca32de10e5b4aa95128e25c5396223253c5bc4b95d2bd671514851b0af29e4fc959510952da18a5254d162544aca3207717658c9f5cd0d0cd9b72c65bd6716f5dc3145886b1761665782b12e1f50f54cf3)) (br 135 (k 8 20 0x5bca997b14262cac8b32aa1aa0a4ac8711852aea899113620cc98b336c29ca38a12ea54cf353cb88a98b799e34d431710db5bcd29961762cc6c8af155316638db02c4bf94e51cacb0ea19612e632d2326a2b22cc7245997f2ae1aca1a7a51c658cf0cb28612e29c6994b51d1b153292584314818f365c354518b12b24b49e94e62ca3a668c8588bb94929a28c254c18a35442da5fc6c9a3176aba7a5ad6118b33a17663c43aea26a6c8b09a713258c5c850b0e9e84f55730e53cb58a327d6f13d1466a8aa9611426444e8d51b22bc4f83397115e27c6a9610a305613ec594d2aa55c5d85d9aa316694832a6c39774f4d313d30227ccb09f09715e324c39762c413e5d8672de176176355a325d3d36d2b) (k 7 20 0x9d27a51c4f52d2424fc5748c85d1962bcb09552921dc86886a9e23252c4d9912422ccf314634c9fa362862e24f5212924d446d3f42c46cac8c38de25ca58a711b2cc464c595724225c5549a9192b6a39614f50312d2ba61c509551590e5574aaa86464868ab95e2965d43c8e52422951b26a21a23ca191b2ba4d490a165ac6988ca0619e62c5989e88f10e5444d98b1668c8d91871212a28d9c6a793f1b66392b)))))
(br 92
(br 113 (k 8 15 0x1211de33cc525e24646c5689f24233cc709114615e5546794d2422949aa3e2064bc4389719e24269c1d8c52aa59cac8873544b46292109e2145293aa78fa19e29646c978978b11064d4cf34c4bcca9352bc58c5794612327c4d8ef28e46c24c3d90326a4dc8d9462b4c711f25e18e4694d0ca5d447d3514aae89a89a98e2946284f9472362bc9589117458a9e4c82142ec90aba2364bc438af354ef13a61c26a214419126444f46a8f32bc4e99e28e3bc858aa8418bb2de2ea5e4d427c49a4228cc729c29c8c91b2463cc2746793510a2bc488909193545da3e51d33) (br 121 (k 8 22 0x630d621c4584129e4643b8af0aa214aa8a31620ca294b30851224d4ba8b129623247c589668793f0a71622cc47c4895d27a53c43c8c9552ea46ca72ecef26e10e124c08b113d2ae43ca59032cc2da4653d28614e1465cccb8af28eac93d18d1121dc4596b26653cb6b021251f11b3bcbb3142d4ba8af2862c240ca1a464d48d84f45a8c528e52cad8855ac4848d8bb162ae9de6985d8ae93d2ce4fc5bc9e94f20655d192962c261caa8aaa9e5751b21c46c4dcaa95d26aa58428b52ec6b0539032bca586993755448897176274b111f2962a24f4b698510a34d37484cf) (br 119 (k 8 21 0xd38b109e1ac5691916a4f45acb18b329c56ca886389732613c4489d28658ca988696356c8f8912d44343d89f15662ca74bc524968379210ba52c8513d3022c55512d16325a448b127a274cf06b25e5542e8af3151714b1352c45a91743c31c4b8c514f2ecae86795f2c22ac9ba4212e31c6284b9772eca9a962aa2bc9a8cf13229c6296217652c53c9b94b1362745888733d6f05a8a715657c9794b1625d82d49b97313a8c88716259a3e8d821cc716a314a589d16246c314588b32ad231171625bc3e95123e2645a84b8a70ba21425d4f16325a4bd1714f12f2a624d5516b5cc8798a5da562424ac278bb21e12122c2aca716f2464bd4b0932362ec558cf0912644592e2156b0b11761629193517118e5dcb792146c46d0f574554bd967296574909572c216258c4390f256b78604ac8912964395719d2325895d1374854745cd3) (br 105 (k 8 16 0x2de50d2f187266294629462c44bcb99913162de54c28c58955286355235749a92d09110e4b4249572de8b8176574a756d334f428c2364bc9eadec38b10cf25e314314aaa7a8b85895b0ee28ca3ad69b8c08911762d458851ad61228b85896113d162124c088916a439170a424c539512d656c5a8992bd2b1511aa5bc5393524214e51d2d04792f29c5249959c33c90ab60bb28e4f48b95121ca58b146422c8d8ab2460991aa43ca1a8e8b8b54dc4dc604aa96d2ea0a4b5a1e2d4a3a56818b989799e4846385d94d26a4f4c891b11b33c9090d18e26e4bc958a32425ab0e21a4fca38974cd0b) (k 8 15 0xb31764643584790f48c858909232324dc9f19228c43c9313729e20c4f54715a27c2149a93a0624bc3391b28e28cc510e15a27d0b26430e21ea194a15e6295514326e604a58c51434854745c26a5250b18a464b50b123e2322444e92f2662c45bca89192664da3650c4b44d9432ba4cc9a8978d51665d49989b464214564b50de8f9762ce18e43c8688317647d2f13752c52d210b312f4342ac45a6e13a1564b85b18e53b0e17630e29c9b96f5cc55d4308b1762c44e966a78ab9672c24345aa668589790f10f266274c505515eaa9350ab15e6a8a18a715659d6f2c214e2cc998c52362c51940ccf)))))
(br 87
(br 119 (k 8 19 0x23cc99630b12a6614429550e63e88b14f2824d4baa1a2c2464a78d91191b24d94146c8b8ab8b111e46c2c4439162ce2c44e8fa504ab08c87d22e8f8d92cc5745bc9590f4f4429b61aa2367189e92d23645cd934c4ac9b9192aa2baa387310a28e36ca8879354a096a11212c4f80b32222e46cd316623e46c389c643c3cca490d1c6484a7855a569c83e93925646c48ca893d11b2cc908e353c5a8e627a34c3cc8b16a1f44f4c91424298a11f31447c9c88792a294b115516669c8f9614f4585212362c24848c95b27a4ac2c46d88f21abb88f88f88358c8791b45c4354722c46c9692111b45c3d89593d21a6483252b36ca72ec0f49e91915627251c879a614a47ce30e31511c6908d946cc7) (br 121 (k 8 18 0x22c8d89f16223c998a712b1752b24a96b1464f4998a708b2664f8931332c4c516a2a62eca384b8bb2c64cce314e2b254462a1a2be43458c999c654cb114d24258ca78870b110e8693e658990972de29c2ed1b16743429c3b93a6489e8bb28e2325649ea5a4849f85d9191512329988688ca6653ce32d24fd1f15f33651c9093f14928e13c488bb16221c5195d0b491929e57d77644cf8a3a428fa3618a62c5991b27e1cd0333c2cc5d8c51a661cab84e9192aa2cc9a94929eb08bb94712213a4b919146574588db46d0f) (br 113 (k 8 19 0x4f4a78cd8d326a57c8c98e574a08992924ac1b65689f10614e554cf1a6354284db9763143152b4bc34ca0819c4ca9e2324854131d370a48b11aa62c6d97659ca79632aa4dc628ad1470b13764bd5518a2cc29ea399130636c97941434998a3a326782948514f1b64bc41a1a464c746c484aa93d2a21a655c2e95909e10a264a7242a393948c27c58861cb39230e6b794d236658b306588714a24cb59235bcc519e2a2564a692316f46c57c9189a8a13062ac6a88d14a244a3ac646c678b35747d18e1222144b93906d13a1743c8a327a46cc72564c8a78b3236264339230ee09e65daf4cd1f) (k 8 16 0xb52ba4e44289d077244465611632661dc598ad13316228d1925e8d8c715922e2149793d12e9b84c95325a0e62c4cb16118e3548da322c256ca896b14e1766aa563025645a45196b51c565511174f4264978a10f2256b593d22e39a6e6989b95927a5742ec6290f13718a46c4caa25745aa5e21e2424642988327aa38bb45c1bc4c8a10932aa2642b42b49926a9e94e1a6114378b32d62d45398a639330d50d54cc8d8b10c509d132244b34f45599e8184a89711912e679391761624aca795311e64c9c8bb1aaad95d0c91aa31cab95d2564dd3d0974cc59c588d32b633c33d190c90fa22c4c8d3282354ad8b54dd0310f09732c8695718e2aa2d4a78b12069b84dc42865922678ad176b796716725a28233cb18cb4353346cdb))))
(br 82
(br 119 (br 99 (k 7 18 0x1565991b11b08707a2249914e718a894b16b23e5582cc25ca747ca0a361bcc91a627a38c464c69752e6434a787b2ae38c6f0afa86614ba8c5232434ab89729c5a8a594f23229e978e346cb781ec2e86b22c2789316a8f9761262424f4ce86948c9693723253d4713d2c24b48f81eb3a09c349192962ec26c5d92346d0f) (br 90 (k 6 13 0x7e464bb8930ba55c484448b121a166ad8a12de5d96726e45c5744acae88f5bc9ba8e2ce564b58b31362acd5) (k 8 17 0x2e896b4a58c9a9171625649791b08b22e8f98b11b23e2c24f4a713e38cb316b11658c419171710f238c8c92f26e26ea893e2a65448d9372b68788b8a08a09174f49a91b174544a38a12b62cc9789d2369088b93d2b6574869192364bcb12ecd327e2a252c45c9709e92f4ac7312b0611e62461cc959a64588b8871564fc5391f21e4b9b212e2a68b8a721a19c53c8b9414ac29cb996929645c87a3e2964bc53c978932865d54114b5248ba360c245c5588f91746d212ec45c5390d27a2cc398971c621ca793a628b091727a2244e8448ba104274e30850822743c8a12cc489aa2de3cca98732ba50497844a360ee5bcab8730be25c5395623e25c5391b13a53c3989091b2844f0550f622c8d92d10446c5d14125a5bca398343446c5095d21a588918ab2ae46c47c434ad98b2c25393d13e5d9664fcc9))) (br 139 (k 7 14 0x4dcb78ab96f26e584a716f2c24644e89331c724c512f25a55ca993718a26eb79b22de4b48c8b693d4dd4709d2361aa4bc9f4cc2cc629190c51b230e25a6156f2f69ea6e25ea18464878299434dc3791b27ea396713d0c559c29ade6993340cad91f) (br 143 (k 7 14 0x43c4b89e8bb0a656c558e52d20f2244598b191b2ec4bb0e53937058ca70aa23c31d0f26e44887a565a8a385d4a496746cc193f29c4f95353c43c4b93727e54c8684b858a1a29225c90a3654cbb13714f2924dc429392ba32c8694e27cb33cc6d4a196f0651222b45887913a0a6194774cc3e8ae9352a22e61d4ae8a32f61cad393521a9c88d93d2a2628438890259830b61784a23cad31ce3) (br 135 (k 8 20 0x13712e2d45194927a1aa4f46396f13e25d2d11e46cae9330c50d51746c89d2461e4638598c546455ca4863aa2978b788c9375b4baab24d446cb127223251c6387d11e50c9b82c4bb15142d952d424ca38bb2461615445194727c63ad61762c44782ed6f16254d2f26aae8b08b797f2b624d1928e999a61624d44496f1762d4ae96b1912325c4a39492d25649c9350932b268cc587b1669b8c594326a166968a1ab252d4f0b33465ecb69852461accb935316ae8b51465acc740c2ecc58a98c94b4598628bb2665b4968d346c1a64e856cbba66b09534f41966852d1324d46291b4dcf3) (k 8 17 0x282184ae95f0a70f21d4378892645b4af97153c2645392d59c30e57d4f12d3425654351c59c62a322424bc9e8a118a34c48cab1661663244f54753ca08b54dc2eca78a894127a2749b8d329c29cb48a084a3083189b14e23c992722825d49b8b30572ea51cac98b26e53a5a2828c8a78c514652ca89753065045385d8872ba54449a5e8d89c90d10e26430e538d32f62653d2324dca5a467193f0a49515745bd2d02f25a544c58258bf8de4f8bb1929e8a08bb1922650d16a34a5a49693523613e434a496a22c57c4f93d2fe6048196f2ae43464a829b8ac8a5abaa393f08b4850b)))))
(br 139 (k 7 18 0x9b8c714746c4bc629912ea4ac5bc2c55d4f4999a615a2ac4b8d31622c22746796f1563542acba95d24243c4e96f0ca264428d534d3d16a21a21ad38571025fc4782c4b514213a5d9a6a38b096f2a66bc2cd0f14e48c558d516aad9de296484244c19662425d82969b96f27c9f89751c2b44c87913a15a5553728614e53ca195951cc726656d03) (br 99 (k 8 17 0x648cf55442c9f9ca19638c6d98a0d620446ce50d24349a8850ef2166a88593d046434778728d52743bc6c95127a42c8d1b66489693d10f20642c4f4969390d4791810d23643386d88d046364ae8cf1e4851512363643c8656144843c93d05a9a8879ca568818db0db2746c98a5388c8ab10b2365bc43cb31422b431485ae2394558a59510e64e4878a70192b4395710db2ac41232b688d8ef1c642c3c8db0d91b64d4368e52b44dc8d8ef216558d24c8568d91761a4a3848c8d8d31a48ca1e42c6d916132132a88db10f13e4349095d42cb5) (k 8 18 0x14e5844589989714e969190bb16a574b303b91e25c4f53716142c8d9960a72c2a88cb93725e2ec4fad651c9e8539474cc29d5d34c32c698b512e29e27c5acd32da6289bab61a632c62a7a1a627c32c974ccdb0ad0a74dca792f1663224ccf327e2862ec9e859a6625e65c598a733e5bc7193d2ce52d4f12d282314a7a7e2964d496a6e858db15b1963246291b29622ca386297728e8c8bb0970fa51d332ba8799e1b65045593f23629c22c598a71371625bcd90971b69799e0ea1844c89112e3646791b21e2741f42a91b15d2ee4dc4b9665894734c5bca58d321e22c4bc4f46f25622c8792e21e5bc3395d51c4bc4f94e5d88d92b2c24dcc595528e2844794112125e29cbb1aa264558b32d4ef)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_8 : ClosedState 238 (Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).2 (Nat.shiftLeft 1 157)).1 (Nat.shiftLeft 1 97), (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).2 (Nat.shiftLeft 1 157)).2) :=
(br 172
(br 144
(k 7 14 0x14713e42cc78f317e33c59cc28e54cc31ca593f0c728e5bc5794127ea78969392de8b9de31652c56cb495509e42c54cb592e31632cd7a965f8858f333a634d295a2aa39c56a9e2fa2ec38c5d8ab554d28a516a27462a722a616eb994b18517d30e7194f15d52ce707189d0822b49516a56cba8bc97530a2d4e714a79a668f903)
(br 145
(br 85 (k 6 15 0x8c8a193f544b795b28227e27a52c86b0e2864f59559456c7715b15e58c9e8d345c2b4ae8b92722c4a718e1a6859571332861762bc8727a15e16c4eace3bc338a738c2ecb997f0478c513e555172c62ec59a7a31d03) (br 139 (k 7 14 0x4d97b18e3565ec9997656c6589e95b1968f8ab93f18a18e6945da7a8c89f9550c55050d1332ce16259d7b1766986285bc9c93a3153d0af47c274a18af56cef0999391a64d95513e14cbd8aa93356c53cbb0c5102194cb18e2fe2c431d472c63945d8c546503) (k 8 18 0x9d544c685a88a4f42e88f87721e3bc5a9390ba488c51752664b41f4c52aa5c8d90728c51de4fc6c90d504d298528655452c2d4aa89d50d3910d0da2e43287915a274d283c96a2c655c9f8591a636c7798a2fe4fc6296329655452ca189d4e57d1ca228c28651a63bcba85d98a40c7289c8ef19634c8c9032d45d11f232302b0838c8f9025e49d1b727e5c89f9412165a8d914327a4fc418d92aa2e4c51ca2324345fc718d918aa19550c6aa232c2ecd91721e53d13d13a968e51145fcb39612de3648590d286394aa8818ad1c627e3bc911b2275415f59509d0f22d45c85a84e9b24b45444e8e51e59515510b2d4728c512a0e242cd917432c718791b2274428c51725d4c08e521a2f65749f9031de56d1911f15a2444e8b51ca59cb7a725557d5c487)))
(br 150 (br 134 (k 5 12 0x488b10a715e24412a8e4fc2bc539962e4698cf1b229626cb18f331651c638e32e656d0b) (k 8 20 0x3887905119e43cb79224e42444e8790791cc9c95a2e429c478b318e38c5e49d11728e34c598e32e48516205f86713e39d3f0e74cca38a3939122478b340c31c4597b17632c1ac5f8d316632c6343c4cc878cb2f213a1c4bb8d2b5e34a2ac48af2478ab94f2ccf31c6528b390311e2ac718b390f2e6624bf95729e5e40e21449108a4e85d96f0bb294ab1c6ca92a2725bc8b87915a36c488b91c621e1550355433c998bb18e51c1666d8d319629c32c9f97328e5fccf43c719aa0b940cd28c728e3264cdaf16626656cab8c728ec58bb1c6858528b514652c698bf16227e4cc588bb2ac694b495115b1e63025d4ce8e553d331332062440f4148915953d0b112a34c6d86b2ed531670d62ccc70bf18e2ec21c5c8a719e879aa38d191472ca5e45394f2de5549e88c8bb2962d4aa9a61b653c176545533cd0f19e38cef)) (br 156 (k 8 15 0x5cc558b997655c9f93d09d31c274488d916210e77a1e1912744785da1a1e42ac5d98e7389f85181f43892a554b11222d45bca52ac2943899112a314a78b527458cb98a3176294c289113a869e62fa2448686797d43c6a98b16b3bc434cb52c31420c6297631668ca396b29e554af09d14a364aa8bb31c29a5f5a52ca5554b38c614588c52de1965ac738d90ab162628a50b119eb294b38c1626ac6594316a53d7d27a798a799127a6150f10f3062acd51732861e633d1f45d33) (br 143 (br 153 (br 113 (k 7 14 0x42848ad62acb794b09f0f24b8b714f0ba2c4254a59496dc6bcb593d2e252c1f99954c2445c86b06222c4e93e23c0e43d8b12dcbb0b314a2aca58628a52ec2743584f0f22445294b27c3ccb73641e45887716659ca984e8792ca3154918112e2ec658b7464af) (k 8 17 0x12e30a11e464691a530aa69951191b25288c8a30ee32d630d912e418d296530a524a791927a32d0f0cf0ab19e328452e21546149507129422cad94b31a2de4a93a2962ca2965c46795d1e4c2a925a95a0aa2ac3d8b70b90ba2441747b1460398392ac1889128c5b8ee29d8f0a68b127aa194b0ee8b88b0228a52d6b88b722ea99767382e54f0b1614174d88490b9176b284d18aa48ad9530910ca25d9d2f2336878614bb12e2c43cb0ea885c829cb794a254bb1969e82e8a89462d4ba8b10911462744f95715e5585a8af1765d4bc84930254453c9d18a16a5e4a889d18a2285789d12e37a614ba8f2604a8aca18a2e4588baa985c89d30225cba8bb0aa654588589c1292654bc92a6142e4a88b13157d464f3)) (k 8 17 0x2d6574a58a19ce43ca78ef16f1ce43c528cf21a19e25cb90f27981e45c9e60f212856c3c9e631ca589ac685297509229e43c358ad0ad28c57879965134915e443c2fce71de4e8c50d928e28c4e90f18a45c274419ce2d632c58895143554629e632e3ccb78c731645c738ee3065bc6598b1ce5ad4f1dea68739b72166bc5396f34e55c43d4d14f1e654ccbaea33242c42c972861ce50cd79535759d16932e50ca597f435510e713a32c8697d2a63146a9751de8c88588c93f15eab8738f32a6878a390f27e4b83694f18a2a68791906d18a53c9d0e32d6578cc9bd232b186a9a70e665455c65448979216c2b92a897608a5443c853cb919627e43c570879b24fc8310b5242ac7195e528d887921e31c2e442b3255c58d8727e2bd650e33555d1512c643ca48cb30e5acaa8af5bd3d)) (k 8 17 0x14b3945d8b117214f2b672a7e51c16653c6295314a72947176738b395b09d1623145395e32c50c658b094e2c45c8bb53c50c5d8a719656c40c538811762c460561172a78718511465745ca8e679e61660d233c48936144458812ca2ecba8288cf2fa5c8ca98537e5c41acb9aea634c08b95842cc50c6311e14e16a274c58b32ce679022e4d507b1261625d89b16636cb3aa68784e95d2ca12a6c4b10b130a5c8790e519e51c51cb389710a56d8d1431e643c5998d6f45cc5384d13a296adaea6045cac227e6044e96321e2b41c85d4c08bb274659225843264fca48a196556c9d1e45cafa27e25c738931362ccb390f54c282559cb3765ec50443caf0af28231473ace658bb18f27e12230e654bcac25950f19118a6157150c40c628c793f3ccb8ab632632cb78b930a12a314c2ae2b9a7a8b90b))))))
(br 167
(br 133
(k 8 18 0x354628ce3cc5b9431b60f2534aa8b9286314bd88b2d46c93d26a4348d89a89929a18a5dc4a8872aea48438439575844c96f204524b91aa0bf5bc5d98136c354cb1471aa9e8f3236878e304a8bf2742d9630bf2e4274bb21a22c2362742795d2fc4289f11643d3f2564f44fc9194310e3546c96305f90f12e1ccb51b28d99652c21c5252b1625c4a193d13d12ea596323671a3e18a5c4b79630d51764d4aa9414f45a96927e1622fca593f46ca485555d17232e59d4b0ae8e54fc568f32c6172244909769a8aa96327e5753d47ccf)
(br 159
(br 119 (k 6 14 0x489990af136538b116f2962d45798a9195b1e60e22e41fcbb96f34e5ad492424e4a68ad8db2725bcb508b2bc3145c962958cf) (k 8 20 0xb588f94127aa596f13629c45c8c9930c748cb785c8c193612c488bf52d4326656c45c9e8b111648cb09962ca60c4351f2b616a61cce97114a394a89552b69c9334ac5a4b29832ba2c4a48b38772a266c4295507315e2fa5b9555bc1fd5d46c9c8ba95d272458a99962b660c579773b25c42e44e9692aa59d1f2964cc6c8851ce2fa9ca5623616b2fc7f1162f2554959891722942bd512c4969170e715b2a24ac45a3e45c9c98a4cd0d10f2ba4e445cad89b266b78b92969e9e626632c56c438cb25a5bc4d8bb95726626d1b2967999e296364538cb0d513a29caf2d61ce998879670a7116578a12d65552d2724d42b448872aa2584a092d0e74cd192360fa0f346c6a84c94d162878589ce2e4c514d1ce5544090f36432c799714cd2b40c2365054b1ce13239c58aa260c9c95b2665bc2c439c53a6656d19064ade5449a8ab8a7244909a91391262c440c4b9232fcad8cb14e14e7395e9e8918a731cdb))
(br 55
(br 103 (k 6 14 0x2ce4345c8bb27a2fc2e4869ce3545ace347c2e4458b29552c4598bf21a5d45791f10d2665248f9413cd1b18e23651ca09670b32de3cd3d17e818ef) (br 121 (k 7 16 0xb095315e1cc8c99321e38cb790d2360c5256a496b23251c55d352aa8f8ef11916326654c7397b2d65790f10f40c4cd1b0e720643c8d90e3bd670e710e464a98719192bc47c4b56f1192e465a1e25a25a245531c62e5330a98bb4cc628d92724d5034f438ca98489513028d8ef1ce40cbf) (k 8 18 0x4f48189a98f28e2668c94115126624d7d10223ca993d2de31c2ca2e53d21a4ac08a5d96527aa188685db4e3640ac4d9bb1b614c458c720623c65a7a2de31d4321d2339c4b43193926a5ec998cb29a1762c4a6a321722ec9ca5625a29cc997326632ca697b0b1196535192d62e295a06272126535331332c45d84394d46426c3f89326a20c628bb2321224646a9395c4a6a7a6da1e266266a996b28e2fc4e4b18bb23651c5102d0a227c4782047292a3645c8b12dc5fa9a19658ca188b0bf2de8d90e17312edf93d12b37e2e4a18cb0a659c9ea1e27a50c5b87b16a24c428a7122274909192ec5cc9e85bca112229458cb789e5d90f1812545fae22c614c4788b2b632c8739d1f0db2322ca50c589552421722c54714d2aa594b09531512d290ae243d2b0c748cef)))
(br 185
(k 8 18 0x5d83389f0f623c4f5533ccb58db1963023bc6da3252c52cc99630c714e5d96f2a62d62eca9a1e16c45855cbb2de13a2dc2883f13233d632d60c76ac31c5db0e544312b8965554b184b8b72ae39c5d8d50990e727ab89675ad3952ca99c656c4e4b585383d8e70ee22ca992a2f22de6ecb5a7aba81296f19e50c3d88f2c4bb17e79a3e21a1ec639631365ec8c8cb21e3bc3bc538d919646452c6c91656c6291f3cd171170661c64d8db2d625a45c6293d16b39c658db43c58cbb48c0a22dcbb2b622cb78c98d92ae27a5347397652ce3119172144a696f0512fa5bcdb43ca38b39210db21e2de9e89b25a4ca469982849916665469c508672a6798878b317251cbf93907931d1713918e2b4aaa4236445ca38d911731c5da464d439cc793529a33d330b118e29c3e8b332a3cc5d94d17729a51c5389516254cc5a2e19e36cc78e718f2ee39c6dae251d3328218e2545d8b113e45d2346503)
(br 42
(br 119 (k 7 15 0x9d3021aa2fc5098a272534b10b10b12d4a0a962b65dc7196f28e38a654ba9492a62e5710baab620ca3a9a5d89e939162314534a3a5650c90a2e17624ca68db2a24e4a58b126a3143146a8b90e75ac589351a721d2b43c45c9e8b128e162b189694325622ec99812ba878ad91727a1aa5f49596143c968ad8b12d54b48c69cb890f176638cf) (br 109 (k 6 13 0x2ec62840a7a2321ccad88b27a2bda710d13a4ac9984e8c52ba4f5ad2fab885da062c4a6826cb38bf0bb4b49c90e2c49a86329a29a8c85d9351621ce999554ad0f) (br 129 (k 8 18 0x9154cd19ab3165049a93313348c5d4628a98b143c9a93312318a4e49a9332ec7b02315730e39c67b164582594126a22c6a8c71b2a585c8af1223645d8cf56c39c6289f14b12227d1718e0f25542ec87b16969390e74849a84ba664d86a97526a31445cd92922bcbf0c52aa1cc6a90f19e364cb18b29a5e4a389e9472d633ca591b59c3e88b9471aa505231471aa5f4a98af13e62c6589714725a6784e8b139d334642ce17ca393a4cc2fcb90b12662ec6c94d43d2b) (br 135 (k 7 14 0xae8bb0af18e5748f0bb4b44193926a2869989a8832721161eca59674cc2ce54c4590e91a3e27a27a2c5334641ec4e44e9062c2554b39362e52b16f27a658b38bf1964cc9c823ccd97632c5e52d22e9e94b2361474ccdb98113327a9694b464f3) (br 113 (k 7 18 0x2396f3062ce66cc38cf11655d632d651c4f44592b54c29a5ad5719e50c970e72a650c9584087b2c450c9a9472a6439760e72a650d3d2ce638be8cf4cc18c6387f52c4f454cb58c397630e99a3e2fc29a4e5330d952c1cc4188b26639d1f4acf31552ce5d4b68bb2a2524db96f28652c2c53314121a47ccf11f31d1b0672de2bcab94315715e8f91b28e0fe214c08bb2ea3944e98e2aa26c508af2de31c8f8e565523) (k 8 15 0x1352a24e52b2b62fa458ba93d0772e254d332de5d8a493917e176b784b8bf2e44e4ae9952aa5250d14a5ad4b15d2c6484b794b31c20c578bf23e25c31c1e53d50c6596f45c4cc9e9c53022e44cc8f8d90f2168bb1411b24b49e85a8ad16226cbb0bb1b26389595e438b78b132e31cab95d2aa4848c93d2861164651f45d2315b232434a393917e50c22c6596b2a62329e8aa96f11e4d44a95730e4e4bb47c45c5bd572969583c8d916256ca584189d15e958cb17633c4d4a69812f24e48c8a996266c9ea3e998a48b12de47c5d4869172563652d18719e4b53346cf3))))))
(br 29
(br 129 (k 7 15 0x51c9c8b384d8f354c6ad471968796b2422cc2b4538b111651c5d86a8c719cb58cb48c62c56c9c8bb1e62cce719e99862cd69512d28786dace46c46c7d18b1b613a2ece709533d3328210e39c5987294718e478bf48d1913319626c4387d1421b221c5d8971266745085ca1e0fc2e4508ee26c5f9ce51d2b) (k 8 17 0x9f15e46c9989e89188724246d1f31c31c868bf23e4f49c99e56c504b197527a2eab896f15b19e4f4b196f45c8f86588b2de2ec918674cc5bc9718b2d62644d88f09b2c68b93923e638af39c4b454c478cb1167396713910e59c32c6c89d2ae22c41a7a8f88f89f11e19639caf1068b89c96f11619c4fa5616222eb3a3623e2bcae9392fcf30d93925bcb393915326647c4789d172464b11431164cca996d17232d3d0bb10a274c995d23e524364458b90ca98b254bb1969e84d95313a9c9e63550f0af2b654cb785d91943c7183e8a52421e4438bf4ac21eb598b16256c5a92b48cef05a85f48c488c712e2bc09d1aa26458a4624c9c9194f50f058a3248c8692b13e50cab8bb0ee29c71a6646cdb))
(br 16 (br 119 (k 5 10 0x12d2864e4958a393925a5a82c4a898328e5bd2b11943cbb04592d1b69195e10e484c7) (br 109 (k 5 11 0x8b0e631c579032e260c9986329a1022c454ca6a661624b4a6a3225a55c63a7a2ed0f) (k 8 20 0xa588b2ae29c5f93d0e625c578c72725e4b78cb12d2a24f429c364b88be4849e9765bc1b22f98e2b65793348c5ac9585ca6622c5b8b58bb10622c5b98e32d1f1571ce5ac998b72de2ae2dcbb07930a194728a531c5789985997728e4e90d18e5c4b594923e4ad1b0169ce46c638af0672fe554b78c715e51c7284189131632c958e528e2bcaba3e43a467189694b22e2fc5d4658872ce4f45fa3e15e20c5b8a710e59ca58bf22e5051b05f91f46c2a64e4e728e29c3389f4cd2b3cc5b42788b16629c998b3955116968599530b32dca696b14e8f91914b1622e42e4a9a3e5452b1961533265bca891723216c4da7a4b46596b2964e4f343c21e354368ce5ac4385d96b15b51cb1a424e429c91a6614231c5d8f34b46586285a8af1ce29c5d89b1729991b11b1364cc5d8cb4b5191711764ccbb8d910e48ca68a885d933126be881172739474ad03))) (br 119 (k 6 11 0x969472d63cca193909b4ac36c9c92d13651cb515b30e1ce5b94314d24220cb28b155c4844f490aae8b89e9431722c48ca1e5d86d891a1e38cb795e10e484c7) (br 109 (k 6 13 0x132274628b51ca2b69590327218ca682ecc18791222c55129a176998ba89b196264489490bb4ac9694d4641a45d8851aa4b49c93312210a3549694b3064e48c9332dcab8cb4f50f) (br 129 (k 6 11 0x2723cd2d0cb43c6286a8cf2425c4a5a6622e32c5d8b918a35443a462d6638a390f17623c6585d8b12a251c5a8e548c628a38a7176176678e74cd1906329a21c314348930bb2a22056126617e5c9ce51d2b) (k 8 18 0xb785298e25a1a4bc9412b6868ad8af4644644c88b4cc2ec539572b62fcc08b11b29585943c8e52c626d43272296176ad9394acb78cb45c23c9e8b908f1169996f0b311623ce496f31d1f16b1ce1ca55c3fa6613e52c739762bc2ec9c8909ca294a998e25a16259d471765dc9990d2e25ac8f9492568d95b12b28e3948f88db3a61c3f95b0bf1ca1742bcc285798a394875c4528a194130e55c5893315e2fc27a39c8b28251cad8b626c8d9323552338c4f452c9ea5a11e59c459ce2964e4a1a2e1ce55c27a9997654cb596f15315e6595b47c5f84b5331728d87389f14914e56cb78a4a3e8d8c389c9ce27d334acf308f8c714e48ca59332ec4644894b2724d96b12d0ce2e4a593908723e2dc5396117252cbb0b38b1544a98b91b24da5632c1e4a88b116f4f48b88c98b2ea11e5d8bf2d632c8da5a23e9c9e63550f)))))))))))
(br 119
(br 139 (k 6 20 0x5c4b48a7282534a99651a659c91955272524588c515725a5044a99d16f162524c52729594324221a194a194b2e616e2965d89c95e9588ca468f8b99411a64b4cf) (br 145 (k 8 18 0x528831b6144438950a559c31c9c9663542d65c8b318e16159c8c90e1a756c4a8bc9a731643a8e5392b05c8850ca0fe24c328a713e4e44193a14a2e4d31164c8ad8d30d317228c2f1162bc8708794b27e4c85554b1f424a5634e5450d31461c8c95516b15e4ac5acdc92b54c6388b1aa6653d16b15e31c6a9991164acaaa7e51c5946e4c72ba1cc6aa728f84c8b92962048696227a3225fc9ea3e16227c9e8c511f5fd670ee5ac274a891f2ce1cca70a731cab) (br 135 (k 6 14 0x28652c9e89e847caa96e29c594b111f2ea5849ea6a27a2dc4991f14e5ad49286b78a88db2ca50d811972de354a18a32ee68d4b4ac52c79951302574a393d46436c958a394e6052d) (br 149 (k 8 17 0x3e93d09f3145086293d5fca18a58db07612611c48a7a27a11d435dc7184c8b110e2acbf8ee5ac3386289c95e38c5d8274968bb5dcb59a627a34cab29c3144b49c8e32bc5d84e8c50d62e25da965b97316f0472de6bd6b30654c5584994312a63c61cb794e28c5f4ba8a72e25bd7716f2dca997616e22c5c4be94d1ce2dd8336654d4b0a727a20cc195315657a3e27a2ca5dd4b2b634eb789c9a72b65bca5b46272a08ce91f27ab5a7e2ee56cca9650604409c62daa987d5342bcb993f264db18132a554b594927eba8a689693f156ad951484694cc9392a627269ccc96113254cb14f557) (k 7 12 0x1562745685695e10214c4a96f15a5d85190d13a194b3a722b61acb5a7e4646c4614578c2976a99552de9e84d4c897652c2749c93f13f52cad1731943ccbb87396b27e28cbb98a16526a254419761ad991169ea8628651c3a2a38ab04589e738b70a116e31620cb14e45dca38558470fe50d5716e9a9761652b45c84e8850a25d8a531c27a20c9a9160cc2d89c9352ec21cab2bce3)))))
(br 143
(br 113 (k 8 20 0x5c86f0f22545884394912a434b294717d15a5bd3546c5ac5251b286a58798b12562aca58870a510e8d9b20e21564188510e2b44a8b591b0de21c3b12207122c4289503730e1d82e8b11bd9b0fe14936e54d33272b784a84a89d484511392dea589a93d2961622545583990e95a865d82385d1aa5dc378872962965354714b22c0de5da664f8729a32924d42185b28e336394418cb1b25cd3305289f25412a799023642543d8832c4439765b83e94b26a24ca191b11b21c4f88da8e59cab88d933394cf05d1321e49e8f30661ac679670de54c4f47985b06646c5c48d8b107233c6f5dc46cbb89e9492fe2de654bfb065448da563224ac3797719620caeaa64383b8991331bc29a4ac428cb54c832dc2649a921272a395e2ae5741165c850899614852aa2942b44e96721666cb993d4d4284568a54e4c7) (br 121 (k 7 15 0x61cba8bb2de43c5e48692a534a195115330e5352116f14a364484ba8aa97d0912ed851dca18a383887b0ee28c2e88b484b390d5cc27c27543306594ad4d452466c6596f21ecb9734fc65c27c538ca1ce29d7317327e0b132e518910ca1ac658b52e6b39834344ea72286574519672e61b167c5193f21e2322e264c9d146c59724e42dc5793321eb78d899b13a1965b818a2542989e5d9ce43cb795554d3d) (br 133 (k 6 13 0x2ecca8652d6524ad95d15a2faa183b9a94fca58d29352ba172275990bb2aeb99552969e81ccad0b721e958438ab4f4cb) (br 115 (br 158 (k 7 12 0x34a11cb295d29628c568cb16b28617629cad0a30c659c9f93a48d6f0b314632c6c8bb2de57413c958ab2955308714a2421622cd4b2de4e854cbb24629ca59465c85696b1652da418b28b299b2ad9927252c5996f0ad0ba28c52c8748cc7) (k 8 18 0x2ca5dc8793f2ba1dc9985196f2464cc4ea722568c8b897d2a61cc6589ca4643c638a695b2ba29c265332325c4a3a3610a4fca6899a7245d2b59c65cc29532924645bca695b16259c5f53546caa8a48811224d4d08d92e62c454cc896712a464adb0245caa93f4ac91aea2de5344653f10e2c4aa92b10d18e9c94760c314b88868fa5543144ca862aaa88ba98b524604c897f04267cc684cb0e3622d54960c524bf87d12614c658b717f43d530ab03e5244587f2868b868c55b225c45c973122256a49534fcb58c4a4651c22c5189d17331cb785897314632d0d4e54b0ab14e28c236535332a65549f9392963b8cb0dbaa6322544a59551555dd432d6322544a9a664fc685394ad21)) (k 3 4 0xa58cb18115a8d933)))))
(br 113 (k 6 13 0x14312259ca594927a3944f44c91b15e524c716e464694439711325248c84295d2665256728e132214a5afe21a51d6f0c72964345799e25a50c459472b627a29c62a3252421c8c9412964851b3cce7) (br 149 (k 8 17 0x12d26614a9e85893d1721f44d85892310e59c3194eb78a69552a24d454d67286c089e94912218a26c5189f15e24c4390b60409e09e5087d07a2544cca89975fc5c4ca88126cb75bcdb11b2861b227c53ade6581f4ba8b798325a254be93a1625c94e2461ec19c9f15e43a0619620c9e83fade3542745197716e4f9a312640d4b12137e5acba8a70a75fc54cbfa4640c634c193d24661ca08a990d15646c695332bd6713d1b227a3652327243499a7e26a554a18c529267c554b098312668d4b14318a214544d1a9640d650872ce1fc6298b14e694a98bf9433166c4d195352c528a98a53642cca995e9e8b39711b626a53454c579b62c45cb0299a1e738a49412ca2925049c89cb3e578a68c51b250caa88543c65c6ca960e65bc439a627d17) (k 8 16 0x5bc658d2a6636c63cf32a6878d38e721e31ca98b340c29640cc7176172694638bb206c5a1619625a52c4195b1962dd0b16651c81a420a30f6878b71ce36c2e48190b21c26c9c87710651d5b0a716e21c31cb38af14e21ce72b6598cb156918c9967162604799530b314e8182c50f1962ccbf8c746c5d85da2e33e274c78db0e62cc9f89e9831b62ce5249e95357460cb38a1a5a54d8143c5d8a492d1628ba6617636c5986d91b3165fc4f8d328e99859a7a4fc65a468c8ad8671922ec6797f2322bc544a38bb2fe2ac578cf4d44fc659512e251c59a4618a59c6c8cf1664fca1a2e4e44fc6789f13328625a51d1729c658b33cc858918c536d0d)))))))
set_option maxHeartbeats 0 in
private theorem closedC1_9 : ClosedState 238 ((((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).2 (Nat.shiftLeft 1 157)).1, Nat.lor (((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).1, Nat.lor ((rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).1, Nat.lor (rootC1.1, Nat.lor rootC1.2 (Nat.shiftLeft 1 137)).2 (Nat.shiftLeft 1 152)).2 (Nat.shiftLeft 1 157)).2 (Nat.shiftLeft 1 97)) :=
(br 92
(br 167
(br 99 (k 8 16 0x16a60c8b89b16b0b52ec2ecc513a598ef09694b2865d96518a43c5f91728e47d1b1872ae52c2eca3843b0e55ca588b09089961cb594b4f455455487242136a39de4dd2315d13717e33c5552f0b7484ad0872ec41a3617e15a2a225a9646c28e554a99632ae438bf0bf48c9a9168f9c61570f610eb293a2bca39551212d62ec8d943296594a491925e628598af13a464cf15131652c8d8ab92f13646c5d09d0cf1c646c508b3136d388921c38c528932aa46c4d97e4c82089d2323249b8932e22ca2fc19cb589d0f64f8c945c27c878ad17e46ca396b0f64c8484b7a7a45c8d91933ca712326e2fc979212d503) (br 90 (k 7 16 0x173286176274b326a4fc4bc8d93f43499845a6e2b24cd0322e13e21c8b8af24643c45c45d2129a27c8689089d2464397622e564a489940c0ee5d8ad2e225c8199e15f50cab9832a623e9190319e4fc5797e7384e96518a17e2744b90d286294bb13624229c3489d112214a58bf14a26c578d54ac919de2364ac8f90f24639c9f820885032604af1762326793509928e43c4f90b20633c8d89191b1de5d97e4ccf3) (br 78 (br 98 (k 7 13 0x14e04e8f9171de42c2bc5d87d0a66541f44988a71847ca59665649e88193314e24cbb0a71262ccef13642c1bc3e9c6978f30e30fe46c878e70cf1c6064c08af1cc5243f90f11e26c4f91752c4ac978e32ec33ca68ef10a2ec738958e72862eca5b023cc0c84228487) (k 8 18 0x1571ce51c9b92f12f23e52cbb27e26c39c50d2b40c52d0b21e0e614e55c3490f2ec9594b206798818ef16e42c27a5d88b2561cc99903296799920999512ea908b34f43e890a164349b92d0b31c68f8ef1e6678798b9a062062841090e19247cb10b15e42ecab8e72662c4718c094b2a21622ecc94ac450b892b28e8d89b0cf27e858e71372967982648d9c645c6784892d0922e223a7a818249b11791c4970488671168191f0fe1ce206798e613624c8b90325c25a4dc778e62ce4d50312e6789192b27a47c73992438b31956513f21a256ba89f9475c45d51917611e4648fa7a4d413e29c4b88921a3ccbb27a26c4c9de12620c9688729225c3185397640c51c9e8f3264e31730aa24c25a1bd170ce21c5397626ce717526a43c3993d09b3bc738319030f60a62c4f308921cbb324a513f25a46c5349e992294a48a125e48485)) (br 93 (k 8 18 0xa243c484978450aa5c4aa8a51bc9189ea2e29c24ca194722e56c4b4a89552ca8d93d3bc858529512aa22e52c458b148c2a91b2664d4f30e714748cab85294e14c8b8ef0af14229c7789f21638c40c718718ef60cb89171752f15f11f45ca68b192f29646c8b9de42c534e348452c4bc9592110252ca1a4638c8584294328e0648d9173027990e6288f9232361ce7190b1433cc3cc8f91b45c4589587f25a1a47792f21622c4ac9794b2861fc8785321640c459229a8a38ef2ae39c858af98721648ca191b3cc18c4687791b1a4a713d45ca52fc2fc448c52864f49989f20613e48d1f1166a84b95123626c9090328e39c7991911b13326a46cf32324b4554e71de37840d351de10e6a8578971364291625a4bc5791912f2068d8b145ccf) (k 8 15 0x29c5884b11e16229c9b12b13e24cb305885625c4385b05346c4d842916718459572924f48d8b33bc4cc7385bca6a7e3990305393323e58a7a0e62140c98121cf30512324dc4d91710e2aa4d4b293d2cc45caa93f21a47c29cba90d2324394911f14e4ccaea7a4d4f312b12b1368d921021076599de64858845a3e4d446c4f4448854cc9a9e639c8b85991927e4d49791b1c68199e28e4f44d87f11222c2444b8e71167190315127a51c8792f23e0894ac9f90f2067981a92b2062c4914d4bf10315f13340caea5e03b1f499857d2f2924cd1b27a8f88d89195927a719de26e4f48191733cd5)))))
(br 153 (k 8 16 0x9096315b2be27a5d42ea3e14a2bc4e8550d6249812425d94716310a52c294558a324222cbb09d16e2bc248ab2429190338c858538af91711e5d85d29623e464a396223e2ec9f946798578f330a314a886518515a2445d92d2ea0b44657d17d11f176ba8e31752f26e10a38c629431362b4c296108b13a2cc7192d4dd210f323e25cb133c2c413c5d94929c4dc9f96e464478af19e48433cc08ae88f16e4dc2c45ba2e528978cf2d4baa1e09725eb3891a6e5250b0b726e719a625e2dc518cf1651f4229230bb16e4dd0b28e2324dd0305da7a52c9b91f43cd5) (br 139 (k 8 17 0x28647cb18af2b6314a59211de4dc9f94708695327a4bccc849286484bb13d0ca2d4910c295d10a244aa89ba8e2d5532de03d10a2ecca9851225553d16a2dd2343cd319330e5ecae89f2ae2ec4b4abb4e2b62ed6f12f2864b42fd950c71ce33c852ca315990231a62ec5989792d32a429650bf13e2ec5985db4a0beb2b62554310bb1622aa4b4b788b33c9115b2ce2cc59c9fa46314a1a324842c46382588b1222ac62a7a51cada6e8189194b26e48447c5aa7e554578919212965ec5d93f049376594428b713a4fc9b9572aa9e9a617652c5b8b115729a2ed992c61a640d81314f3) (br 174 (k 7 13 0xa894a3cc878a70ab4fcba8d529633a43cb388310f33e59d952ca1566a85a8f31a68c8b2855ace26c8197939a28e2c5194fc2fc6990f1aa4fc31c518b117e354ef2063cc2146384384918e528719aa53a7a918918a521e47c738a194914a214e30cf2ea818b198521e40c1244294723e33d191855247d0e718e2ec52433d0f21a699032d52f1471c62145a8bb1471c6978cf20647d21) (br 90 (k 7 16 0x14b28e40c628518c50ad8af36e0ecbf4fc2fc568a88bf3ccb78664a595136e678a315631d3f42c5da3e33a594c290d14321a9f84290b4dc40c638ef27e8c95548c04b9552fcf347c818ad8ef19e47c56c5f923206bea6e9084e94718a1565d862a4625c58cba95521a5249f8639a6858a49552964650f14326e3148695539c81a5e1a662ca38c715a19e2fc4d98b1462cc63a1e54c24455a0639c778488ef2a239d0d10f25e3bc9b9474652d) (br 83 (k 8 19 0x5cca893715633c4dc294a493f2ea5543142c42c42c81a6e8786295f2ae4fcef10d28e4fc629750778bb58c3bc859031569f84290f2de194818429951461ac31162315514f52329a13f594679550ab0ca43c5bc4b8bb354779222c455c4f90f1ce58c2ad034dc86a5a1632466dce318a28e206ad95f19e2ac79a6e90822d0b1a52ea594429553cd1f0c71612324bc67a1e38c7388c9213cc4849b8f32461e6524a1b164bc1b44895526e4b4919211463cd0b40c48c8f93f5bc55839ca8a865d46a95521a464a490f21647c79847c87a7a43439c87a869186aa5a5d8678bb10319e9791924239c558ef23e3cc5792ec387792112f116484318c51662741764f52f29a484d342c7389b94934a604a19211de5bc4b9191ce718c596f2864dc9f91f10a2ac878e71de918429212ca554628878bb30e2144ba862161a659cad957216a89434f4f31732aa2e62fcb393f2b6194d29654b48c855a463cc9090f40d6b) (k 6 12 0x1551e643c858d29652aa9e93f0bf2a252c7790f1a64fd1913727e3cc878ef48c5b4799232ae5d48593f29a908af8bf27e48c879194b443d03)))))))
(br 129
(br 149 (k 7 16 0x1263243c8871622a22b4bf1331665945a8a75f44c83d92f2a24cc5984e87314e57ca68b33145fc4596516656cbf4dc5d4a494d2724cc3e8c196b484b388d86f2922852f1aa21c5345889909d2aa314568a51322cc2344c8b35fc3f15518a1f4670632d65c4498afb2a29c5c4438fa2641f44c97560d2f2de5f9c626e27c9987323638c3d88727e51ccb0bf16646cf3) (br 140 (k 7 16 0x394a396f19259c3e8cf1aa2cc32cc716729a51c6a8cb18e29d0f14746c2753f15318b17e1cd170c531c6a8b38db2a22fd4123619635439d514fd230bd89f2c669cbba1e57c918bf04498a1ec649ce19629cc723611e2b4638c91ca2d46a87d36d371531261766d8b30c913a36c5d9ce33d33) (br 155 (k 8 17 0x23623caa89e93f23623ca11ca3243146495529c5649093d18a46c484d49922d254c614c5a7a9c9621652c4648d513e879511512aa5f84f8e503e99529a45c9b316bd88bab62cc32a9094d22e1e49785695b29c484b332419c298aaa7a22c5697e7386a8931321645088d92f09b4f4a716607a154398931362d45f92f236284c531c1f4654af99230629cda91b2be658bf92126a4bc9c95516d3125644985531c2b4cb1aa9e9b628e36c87a661b6162658a116610e26c6d98e30669c6595b4845fcb194746c998aa8db2a62fcc18c54bce3) (k 7 20 0xc51362ce26c5d8c52fc56cb88c528e5545d8931ce5044c9871b61365f93526647848d652ea4d4b688b89926a4e88b89728e4bc73976554508a51330e65ac5b4499362745d8f33142c4488bb2be3cc4189708b14a5f87326636ccb54c24436c6797624c33c9d14a3144846d9426a8598cf18a5ac5384987915a2345389926c5b4ae98919e5648785536c0a51aa908a7314569966387396b28e29c2ec58899122176539b61764d8af92d4cce3))))
(br 121 (br 141 (k 7 20 0x589670c525653891a7e2643794712d2ce8b89fa3e4cc1e45289916a2dc649491b259c6d91721e2ce2dc9195b4fc2fc14a5f9492ae9f8d93028f80e89519236cb7a660bb98157d332925049f99e3985f90d23229c378db16d6445292329247c4348c92d19e1bc539491b69997626633c9f92b12326636d6721448c6d8cf1671b6534529494cd5d) (br 113 (k 7 15 0x9593908758c48cac8fa2562945695d12213d331162baa38b593d29248c19c27a662be1bc2c5332929589593322ca398a2be22c2dc1c84f30e3797610e48cc38930872ba55c919471f44c97e17e16cb39572664e49a94915b10a2dccb96515a3644e5334ace71551833145b8a389914e26caea4622cb18bb3bc26628e4588547ccf) (br 71 (k 7 16 0x1ecad8bf2464fc4d45f98718330e32d332d255491ade22c5249f9352ce45ca3aa627e54c9a94716f23e25aada2e17656d2326636d0d0db16247c5b8e716f3225d4878a721a54439d334b4a0a3205d8c906e29c4493f32c6285da3e9184713313229ce717e36c5ecb789530a1ccaa8a510a32e5bc9fa3e2aa9c89a89a99f2ec9c8e722c294628e713922d3311f2de4e49954d3d) (k 8 17 0xaa90f27e2fc3e93523216d5744c95926a524b496f15914a9fa3e23213c3d8e74cc2fc9685b8db4cd2b14128e4b4ab86c8c54fc1623652d45c9c9351671672fc5084a9393152b0db2569989a93d2722ec2f87b0bb2b46ca3e1b21424e51718a4cc4ccb496f27e8f89996d4ad530ad0bb0aa59c3d8734d45ad3916f4fc45cef28223e282b69333229585894129a8cafa16239c5b917141464778738951b25347791928e604998535192da5447d26a278779762cd612745bcb18c52b617d1169fa3e15b25a544779472c6a095d27e918324bf12a18a324509550730f619c2846496e2aa3e2ca56cb791723e589474ac998db07b1764d4b196716716236d3333d0d)))) (br 113 (br 119 (k 7 13 0x2a651c76c4c88955c5b8588a12ec2843888513e51c1a4529472246a8388d90588bf534a89652247d314354588992fe5c455d2b1761325ba3631c1d4448db2e221c2d89b14e2646388b1852ce5d4c98852ba5fcb892d46d23) (br 145 (k 7 17 0x28e31c39a8255c8d8c194130e56cbf97128e214ac8c74bcae93319b25a13c9083144dafe2dcb58a713231c459ce4bc2ccb38c51711b629c568d939c4c8cb4cd3d09917656cb7a5613e1bc3a95713656c6d91b2660c71b62fd2116b256265572364cc73045aaa26c5085086f354628b32153712f2562646396f28e26659cc588b18e51c4c96b4f51f) (k 8 16 0x1672d63065ec4f96b1f4278c709f09624c31d6b08355c8b08711655cbb0b34bc2be32c4996b58c4856f1712d62fcb494d19657c7d116264a3a561765542dd3529a24c978a392b2d24bd2154c2dc959750c659ca992f13229a54cc999b25623c2843c92b2dc97abe998544a095a3545bcbf96367ca3836c508b734eaa9630c717e25a2fd6f2b6b58116aa99e2fc628c709ea3a4225a314a48aa8e69786385f9472b657caea5e25a544a6a66868908bf0ea534cf9472be1b629c2145d87564d2f1329586056915516eb885dabe116a489909918e2fc35452949574908bb4bc59c2dcc98bb2ba4bd5f24299a3e8d8e7))) (k 8 17 0x16e6c92122e2b25049b890890a6e594a4a3627c1d96651c5544a8b72422c42cc4a99116e48458a3627c869762b629cc089d10a31413e2946498a9583153d0f62749b92b4cc2a229cb28a11664e85f92f434a38a89632564846c89597151c2fc2743a89b0c653a5e17e13616e4594122ea9a7a9184ea665d9ce13a1f47285513d2fc428b716f1162cc2b4a72ec6385f9391aa2dc4f49c8931662ba4acd516e9984992315d12e9993d0ad9231329e97e2dcb11192562cc7386f17e17e464a497d2c24597631d0f1792aa5744b9392c64345543d96716611687a7a2dc5d9de1664647792321e2de4b4878bb2c64fc29c932c42ec5b92b26e2d49f8a70d521a97a6631d1b36c4e44ccaea3629c6393d32c32c5389307d192998b325e19629c498649668c84a8b50ee5744294125e868bb22e6791f)))))
theorem closedC1 : ClosedState 238 rootC1 :=
  (br 137 (br 119 closedC1_1 (br 139 closedC1_2 closedC1_3)) (br 152 (br 92 closedC1_4 (br 97 closedC1_5 closedC1_6)) (br 157 closedC1_7 (br 97 closedC1_8 closedC1_9))))

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4

open OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro c hred hblue h110 h127 h112 h125 h126 hF
  have hn := not_goal hred hblue
  rcases hF with ⟨F, hFmem, hFq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  subst hFmem
  have h111 : c 111 = false := hFq (111, false) (by simp)
  have h120 : c 120 = false := hFq (120, false) (by simp)
  have h116 : c 116 = false := hFq (116, false) (by simp)
  have h124 : c 124 = true := hFq (124, true) (by simp)
  have h102 : c 102 = false := hFq (102, false) (by simp)
  have h104 : c 104 = false := hFq (104, false) (by simp)
  have h136 : c 136 = true := hFq (136, true) (by simp)
  have h107 : c 107 = false := hFq (107, false) (by simp)
  have h132 : c 132 = false := hFq (132, false) (by simp)
  have h147 : c 147 = false := hFq (147, false) (by simp)
  have h126' : c 126 = true := by simpa [h111] using h126
  have f1 : Fact 238 c true 0 rootC1.1 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h110) h126') h124) h136)
  have f2 : Fact 238 c false 0 rootC1.2 := by
    dsimp only [rootC1]
    exact (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit (fact_bit fact_zero h127) h112) h125) h111) h120) h116) h102) h104) h107) h132) h147)
  exact closedC1 c hn f1 f2

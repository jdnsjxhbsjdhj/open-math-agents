import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 21744 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
-- Each lane has 279 usable bits and 281 padding bits. For red triples
-- it suffices to mask once after gathering all differences. To use
-- an unmasked shift we check the padding on the source, including
-- the previous lane when a left shift crosses a lane boundary.
lemma right_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma left_bit {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let near := Nat.shiftRight r d
  let far := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land near far)
                   (Nat.shiftLeft (Nat.land r far) d))
          (Nat.shiftLeft (Nat.land r near) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rw [show Nat.add d d = 2 * d from (two_mul d).symm] at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := right_bit hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := right_bit hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := left_bit hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := right_bit hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := left_bit hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := right_bit hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
def forceBlue17 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma forceBlue17_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (forceBlue17 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def twoBlue17At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
lemma twoBlue17At_sub {M u b d i} (h : Bit (twoBlue17At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => twoBlue17At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc twoBlue17At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
-- Split cells in order of decreasing frequency. A short index
-- names the most common cells. The last 8 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x2120a04069ef0204861fc0e7b09c46e80789a0f0b090b1f6f90a3f426240abb839057ac01e81e008e03a177c06c321f71bf1e0e916b89da20193b1def3140884af1343c9f47f3c39c62d672bad8c33708a4427c15b71ba3042b31b6e017369cc8b1c8ec90de3d36074ea1535d604f272705e36443459ae41f0f46ab820a7d22d4220f16e4221998a27465a18aac839b14a8702b309a69b5a9f542df22930e2d52328958601fa606e4d6814868cf2528d52c43cb48f6924f1d4bc675e9019c9d58ad9825b2591d5ec95e19574bb32164e4bf24971405d5c9615aca3536534c063aaca0b32d1b8be9731984a6a736a94ae625930d4c695f2b8deb4

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 120 i then Nat.add i (Nat.mul 8 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 120 (indexOf a) then 12 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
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


lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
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
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- After each propagation pass, repack the lanes that have not closed yet.
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x30000140000000000000000000000000000000, 0x24bf9be00800000000000000000000000000000) :=
  (br 115
(br 177
(br 117
(br 217
(br 159
(k 6 10 0x8d5a07a8546c0608ee49f453984600c7c4d39e22134632ac546c44121680c8cbe4c07a769a10cf4b5151b1104b68168f882bb236091ca86051f47)
(br 175
(k 8 12 0x4349075161ea6780e979b6ae89221a2c3d58cfec00f3c279d489e65e6bada139998cfdc0aa939e176d08ec512188ee92075b6aea412998aa439827a3ada17c79708c15029e80ade20ad4843892d41cbdc16a0e2a8a5cbb998d11fb129ccb30092e92222e3b40a97a98c1c2da90103d40d2f52d4a65e67dc121cb31737c7f79e0445da63c22a7981103d514dfd4634780adeafe60541cca1ebb2da3631d74b31fab8b3151b28aee0a02a775db3011d1d9494347)
(k 7 12 0x474b4389154bc155b6ac0f03c94138f9552d0d241109c24218f88f8b207a8d27b5989132cc8c1725d0246062a447a108e3ef68693620457446125b40fb8960956022488ec45307c12115d0988c9ce411082d34a082da2e4499912496905ddc6c340383ec403c4896f6170f5571dc33230d51b2f517032d)))
(br 173
(k 6 10 0x172b8a677270182e1301d880fd34b18433d0a97ee82a02aba2212a085d11129e8917f9731712a04c48b81791152f02a8205d11453d01f5d458707244115d176319)
(br 195
(k 7 11 0x8c94174901d150708ccc11ef8b86617c702e16c6559a45e558541cab331cc222e36b61767a3a27b875049fd5b12282231b77c59a28eb180e8dad8f706661041c2cbfcaac944103d31b31b11036b2ab731702f5ab172241715413d8175d2c82e06c65e32608697b07041257b3b998e617439bfc9b5f46237a2031269a0cef8dfab1b41172d)
(br 184
(k 7 12 0x228cc5e0cc3127392b866065a02815ab01c6766038066637520280c0547a1062661a4445f1d6c6303c540311f4512bec3831450f4624a4e0312f5b31531888381881d53662a66106ac2be501f5615f2b98021fb81ee3641a910f644107111719)
(br 74
(k 7 11 0x18cf60e05a39726605e8822395680232b2318fc19950e9885e070043f63a1da020e2d99d683dbe8380464540228f66b616256221c928b892b10556c631907050727dbb0a8ddb3051ba5b054703a021282b6801190724a0a2e299985a168650456ad864545b5883ea1f11905075f3)
(k 6 10 0x10646dd0d3baf6096a6a1cf036aaf6da1573c457b4711c050aa9686a208cf68603ecc56c4029e91246378aa4556c1c03a1fa4a73015494306c0c456c5cb103d445030d5d945ad5b33))))))
(br 152
(br 154
(k 7 11 0x153701a2b8a9ba4892073843ea070300e2aae1389e6060c5246d0973c0d041301848d224c18e869481885807c21a5a06a0c0e0ec1c2f0c60c342c2fd0b4bc03354039e988ad9f08c80e5735784e12fd05eab32b8250d0b15312b41fb150191ee623cac8f0745535b)
(br 109
(k 7 11 0xad0b03a425b15537307ca5412940f9fd95818191f3545a4b9081c880556c3c4240ac05b54a823a2d8642948454490fec9a080b09b420e2a0ad988326063f6221ae019fd9867e2563e4383b1f1a541003211f910bf40501958ef4a260140b1f145b7b8bff823294c2fd052b18c3f27d0287d8f65431fb3701b6d0fd88800c5a7cdb84a56e081605433d4b)
(br 190
(br 98
(k 8 11 0x154c2c50f68241b474091b9725c36068a2a0980c82c30da2a099e8e8131b474bd494412ac040345e50035d451170c031d04993cf11a09fd9484e1f09c86261fd8ed3fbbb0bec0d3fb0467f7774e5d89876063a2444a26218f836069a11694036444b563ea183ea01156d0540d8aa284dbb1b4048b225ee82420044c06055bc4244384980908fe90fbe0097b681fdbb4885ea1f1452f74119)
(k 6 10 0x52824150cdc8970651c7c824ab501fa3e0847d55ae6a61f98f6290911e94ed17ea0216c24ab7fa2a1f404adb40c4f54a6d2f5250c4091507a12da294265ea53937327))
(br 199
(k 7 13 0x1761508caaf628f457626269540c7314cdc7fa9707c4fa7605fba26fc2558ee5a1a05b04eea50dc9c046d4046411002ca6e8604fbd1a5370321410222a4b0ddec2f55aa955a17aa1821b5058ca08014529805e191954c100a2a5922cf1109f36a650028a82298fd9b8197b8053b74b4f9035502159054a4047d652988b68557b20801411904137651f408ddc08117d650b4347)
(br 208
(k 7 11 0x1115210fa9ba155703f51dd01ba295a98a6772f456cd6c1432814440f9dda583ea2fd0147ecdd0c1fb20c3f7125587e80d2b12b041f100a3e26e5da5a1948d22f9c380a43350dc777d299dee80987c34114301a6818f3c2c3437434108a16b94f8a63e63a43262993e1121bfa8dd05298fa8552ca5ad42b53bb6d)
(k 7 10 0x106108a62ea5d6c9fb45aad8422aae6e8541bbb85fb66495b05083165fded40464497082befa5a799ba59248284f96e884440137654313cc0a022ca024f338414bd4051953e53efa07d4141597baa41d9f1f90742036a0457cc9f273536d))))))
(br 92
(br 89
(br 190
(k 6 8 0xa81b569215206776224d2407a93898f6065a2382e8680c546c15635b0068aa08884e3e238e8a5110321)
(br 80
(k 6 9 0x216e814d113b6805298931f398700c1ea6f1e0dc9c090d569263446e5ef026d032f00409cfb9cc46e9e07607625687ee1b035b33)
(br 157
(k 4 5 0x270927e3c773304c21414f)
(k 8 12 0x1978cc4e10a78b10b4bc660606db48e01454ec0197e1ee80088b6a3c032f244ae9e421ec0c1f0190bfdac83681978cc1b8186d1b099f0dcda32978cc9c06998826e0fa8c49d3c02a0612da8f036123681978cc13198dc108093e624e9eb200d543b9684821938f0dc2709204da065e1f462ee2d8a9980289cf862661043cdc0e405ffc624e9f520dc9c21e4e7e3c49868069ee06c08fcbcb10356ccc01e273e1fe209b805d5274f1f10f3))))
(br 159
(k 7 10 0x363965f0c44619d803917b09c9f50787885a030f31b09032128e003862201849540d43ccd2120463601bd9ad6c981bcf90e8b2b05478f09cfa064244097b812da061e62a8060f100c3cc243d80cd6b4acbc09cd65c3b5507d427970644e033b094f)
(br 166
(br 47
(k 7 10 0x1081d219300ff0d30c0c2410818321326472f0c75a4ba4c742e8e8483d10c994b0e0f95418c7c987aa125ee960e29457ce0484e7c07a1e212410d374f05303eca057cc193b20477310d33)
(k 7 11 0x74ac845200444618184813265e0361241370621ee2b114f03d4a61f4360462662fe86f50f727b2fb0e0747a7fa3187a3b260c47c4bdd2c499e9865ee15a788838374f06e9e0086e9eff6b20e409932f27948632fd83e18b5424bdd2c1f04c383eb8421b9aa231f600ff9361818563a431e0029303811f9787e5b330533e354bdd2c2916c542b6187484441f8707e5))
(br 173
(k 7 11 0x182d0355007211f02b521902a9e0721031d0150a47c847f4190a432973fd0329e9f61662a423a1e62c40c1f210cefa080607992e0c8fe803b18cc89fe803908c877ed0f8cc0f7d04105226ac303090331f490cc0c4f03908332b2cc1c64743c40088e3e008c53d042984c9c320309d7)
(br 180
(k 8 12 0xb4251e16864bc084c49d3c1bbd88ec321061d6bdae8842f197fb0243d84b691c214f0f3590a2122b64e3cc300c6e821681faba0a81849784b849049d3ca43d886ac618da4e0600cd6b4543d84904641c1d2a82b1e0c978429e568279ad81f68423213c5e075f243a3c2d2f27d49580bc65048403d04845564130540d1e0533515e110a78031510464bca4108c81f52c90d586d2793842194115ab6210c8f82f0453edb4291d031507e5)
(k 5 8 0x5298810fa828cd7cc368791e0afa1381b8a829a81e1a9e0783d414848b649150507))))))
(br 112
(br 154
(k 6 10 0xad0b1030cf28ae1e2760129ee1aad0fb12320d8bd47e1de501c621e21602ac31d81d88bfe6900c256d34038fa8c4150f00d41190b23ea31290fb25)
(br 100
(k 6 10 0xec42208ee261fa0bed04123fa5b8180fa69085609dbe487f82d0d1d84601e49a80347ca5cd477ca0d836b60d4b81f52fb3bb30941f4d211f30f)
(br 190
(k 6 9 0x6a84adee002b66a0a868ec7cc3c233b47c1202f641f8eb935cc0a8f8639323bb7d8704d1555054870b02f5c874d2304d151d438b14d23b7046160ba16460d84eb8095b4d3d4b)
(br 199
(k 7 10 0x10d940b4b17a8410ff104fce4ad0040ed41a813ba86208ec651c2102c040912934355a04f74128c66e8242860f4012141179809310f4012141131909a1feb703930322541398dd03556d)
(k 7 11 0x26c4570284a01435b064a1899d8231f20882264a320153fd051f3948f74731c8aa73b51552c094bb6f91d211cf243db4dd0160a0473e2b05dda708c6c05816fb0e3a0e8e405b503a0296da02837771195a318fcc0ff2d982c3ee805058f892c051f8c4e425b52906e9a0dc6c4b1b81a081887d42c730e4b1d21938f)))))
(br 97
(br 151
(br 110
(k 6 10 0x518641613d4644c270a58f470b825c5ec9941c4c3d4b51380fe71f150da4f3fb23c9e32839d9872e06058da3d03f016d0ff3902c1fce03c02da3d6541)
(k 7 12 0x1c80627bffaff8ca01c446604153189e6227d08fc89e008896722ed09eee28d0406862587a8f8632fb598a85b87a7815311e8892c3c4ec1102b8b119307a932fe88838222e0acc4652d4c7b418888fca782218c623f119304411471ce4c1c07f87edcc5c1db3fa1e3e62d4c4453f942583843a0b98b83e69e1e6160fc89ebfe2ed249fa5da79898962ffa78f805d7fc4381b33b034d))
(br 175
(k 7 11 0x2e3112c070b88809314f0cd0ec3e513cbfe07c8e0e1781324243cc2c0300c543e13c062a278faff80b8f0341e042886b4a685ea2fd07a8662fd01425c58387aec82eca2785a8162cac9e27affbff9a417813125)
(k 8 12 0x5588c4303053198fc8ff52415328c57415198180ad481f29d82212e0764298892c663f225866e637b87cc1a0fc9da7879807ca16033151f997118d2219a5fe411a7ef284135105a6ac4c36c08563f213e488c0c94290a89240b18960fb305415b303d3e3963e53b00a2e02af980317039d8c6b30cd660bb18798685817124494f507632acc90321c39c921cb5c95f30ff01ea261ea0c982a0fcd5a799a84f0309c7c01b68da0e4f1ca2a0d1741b32519)))
(br 157
(k 7 11 0x1d81b4449e9a0da32dfb83d47f50c95048410888aa118f097108ffac8153f740492442760862e82094d0721212d548710e86da231fba3f63241c664f10432a187882709d73b1ca228f27ee827c90489cb690888dc37c98877ce20e4922429e13d6ab60d8b286422e9a2945c06d7ec1c440cce40b3e820ff9620d8ffa68929f4107b1ffe1ad4f2513)
(br 110
(k 7 9 0x726a8fc8ca0bdae888233294822e1be5053c08ea93c3fcbd4932fd8211ff1709ec63447fc5dfe40307a8474f4fa087fc4859350d53d4528be8828528f88e47462ee7c333d410ac3fb1cd294a46411781)
(k 7 11 0x3245212ad3505cbe644902c6073b02e5e01b18684f410bd473891ce045c842c313657cc2267f4bc93630d01fe8207fa045c84170cf244b6310484ec0087cd7743c49f0f66a0dabea2242021d82b37011707b0135ade507c27090242e960483b0703d0c65011773104bf94f50cc7e435094fd7))))))))
(br 159
(br 152
(br 163
(k 7 11 0x7d3b5708e965680cdc1dcfd464e147ae2b37ad0216d110acdc0ed43f0a57c1317d852237614819c808573f0ea7e1a290ae7e5a2bab56c0725e61c8fa93ab4fc110acddfd4602a608827233d9b8ea10c044c47519385a7b0026e42fba21ecdc2255010a19b97f483f9b90beaf9a212938237f0fc437f6fb3e88dd81a7b03429a1230365)
(br 91
(k 7 12 0x40e7059457039357b031f8061aa65ea8c1ec0cd6040ef7b1f60c9ab7fa894628dbfcffc7b752f012d1f424484e40457de08b20f30fe9080652ca1a86abb01c098d4cec0bf46dfe4d0d0420286298a65f629beab81b351dc240d6c292d8533f630376b63008c6865198d6dbfc06288eac66fd10e3c1cbadfb8373fdb508e441fb0b366bd870f90b601773dc7d853116d4d05)
(br 199
(k 6 9 0x3701e087f63d33c4575155b530e4461146c461a023d286213b0bebb3d00c8e46b6ca35994377d066d4a60c67f67fe5e8ffdd41bb594c56be4168065ef42750ad482313a301)
(br 73
(k 7 11 0x219d853575b0dcfe606eb69a561b8c76621d4565f411122a26e860a14cec164850c392d6507ec60a2b594ad53014a6aeb6dfa0725a5b5310c609c9695ab6ca169d572679342f9bbe99e1ca6872270883fe5f377daf92b51808090fc38911f230ea4e4508cea453f35fd16c49430b4920aacbe85b1f09c8cfcdbfc2d18c376c87c545ff3c634788be6e0c71e2bfa3e234d0535)
(k 7 10 0x558d922cfc30144080485942757e9cd4d344408afa1e622bfcac822fe298397d0104efa01052d0ec1b290a9ec0c240066b0d5b53022863e94d6d9410d2d54149650c441402242ca2b90206a6760f8852d25306343376b05938f)))))
(br 117
(br 163
(k 7 10 0x6c3e079a4d5fe1f550469e20faa84607be0926b43052d8033543a84047fc55072aa0a8fa38922d0c246221f52414cb5f4e4ca3e03ede5d23cb5aa8ff9f8392959494033cdc80f1099580a00b2802728a3e5c8f28aaa0294cbb029e8018020b16720b695948c0115117f)
(br 91
(k 7 11 0x269c8013911050271105530228d84aec4b0f5c100a9a2daa85b0f5072860a22c67a25e849a7f07fd3fe3f1343fe0a1b1342dc58fff1b19185b0901f45006e4154443dc9cbb80a0148a971e0e6ec0aa6014328a3e008191fbc86d14240152e94aa2f5947f8b23257b)
(br 73
(k 7 11 0x4e68a287968a2bf82bb90274f1632505772458f0150f430f7b20a05515e43d6503d4530fc7c5b20a726a3e1780abca2c7aa839052ec0fd958288abb08a560b0ea6568391f13503d40bb222c8a22b187a959e8f223de43f23f64781ef28a0d80aa219d91511)
(k 8 11 0x1602b181fa2bc9b2790fb0c6aa0aa2690c6460fc16e6f6ca6f8240f5018ff7ff023d8543fc0ec3d4e4493d88d94fc090f60f509811ec73268a87f87b1da6879633d919f97b978053b8e79e02bdaa8cf531343602a88a88818dcb563606d8d344432a1822033c8157fb268db596676aa036322a125e0d13d1318d342f456ac018ff81f56c6362203ccb1053441ea3baa4f60a365a7f09356d))))
(br 112
(br 197
(k 7 10 0x9a0623a8c9a266e03ff46a71340d841f8ff836a705b4e27470a0b44d1c8c09bca7806352794e1481b087fa1feb0cb8c346279846d278ee588fd4037f129610f300aee368aa68d81502b56610f31b4709)
(br 182
(k 7 10 0x27812c25f656a8c68a28489812ab5b0022ab6c78f29f9e03743051308537055b01fdd109014266e5f67a0f30ba21e56c2b8f050dc852390afba26887f85370513346ec4d00ac6026c7a30afe06461b87e2fb47ac8231308f857d1fd113c3e61b43f46ecab0028a346148dfc374d0321)
(br 167
(k 5 8 0xfe51a487d804278589e0a13c14bcc3c41787d886bf264be8a329bb0240c64b083e6794f0513)
(k 8 13 0x1e43ec0250c9ac2086ed3c3c04e48125aa79482811a18475b760f71565c02a1848233c87d84f1f346ec141cab4f21f621d2f7613c57ce931f0482cfbc781e7903d0c43a5c8c8522cbcc798f1f04828788048da59e49e07daac1843d0c2d054fd09e3ff1e26a07efa1f6010c7021bd982c7ad863433c80fb43e91e40fb433515a393c87d83d642148c7fc120585e1eb26490a46fba24986c4fadbb06e8e0473e8e938f0523e3f91c28f2936100d9f794f051351))))
(br 157
(br 92
(k 6 9 0xb65906e56bb6af49f460b087a81909024794d61278785207f6ff8185372a87e67d47984241fcb8521a8f00f793f1f54f05)
(k 7 10 0xf7b23d9c8f63dec8f6727e0a479bc791ef6423d55ece4fc3ec10a9422721e10c7fcbdc1108c2f6ca13d82c90e4a43ec17ea78be0ffd907ac24f390f1921fd3ca764630127e61fcd53ca4e4142109e1e61b28c1252215fb044214fad651312c1c83c5940f02ec83ec44148844464aa8650a4150c45b63c02d1844b70798487e0887a87b8229ac22a8f6ca0a4dc631105851fb))
(k 7 12 0x463b09f3ec62c83652c9090cac614afd8c9610d00d18b2053288c4f29ad03ef6470a6ac002f217b958fa387b004d47c22c2089787b0103c34769efe2893d4eb1da78ca0101f61f7d7af603020982a221e6a0761e2a0037901357b2f0945)))))
(br 171
(br 117
(br 98
(br 165
(k 7 12 0x8306d2c32418a72a1e4bcc40341eacfe11e440f0041c6c24664c24838ab1b2f224051b1385ef26202f471f30695d4c5b1a8122e0b2a10e3b4b5903c4b07ab00eda1386d07454709195d104363fc291801fa43fc0fb0ca57543406e2c7e5b2450023e72a315303)
(br 186
(k 7 11 0x3c481f8382d39761fec95e947f037b46c7f4181858b663818bc791c838be17a819bc48201e38bd58060bfb47e00e860ce47680e760a0395c2cc6c4118695c5f60985c46fa03a0c14170385)
(k 7 12 0x20ca57f16c05b11628e6a05636165e8504c0b3f08f36fb1f89bf9262f8984839e81ea0df6806b26883326120680f5074b00c06ac65558721603694f29e200e923965046f238d340e841357526be0023756061baa0e4042db4b294a161ee2e81b7ac046c6427a45b0badf4b59041df233f072f203831a2ba93098917)))
(br 110
(k 7 11 0xa527268270f9052a39f82898b2ab197b156262e13b04558c8b8170d258a956098bdcda722702e1f21e89828b2ab197b41054f6aa0177c1ee1c141a00c54d5347b1ec7fc60868f61f11f3539fdc1876c981c663606bbe5dc886c285c998de08542ee4c6403dd8d81f4a277b7f23)
(br 112
(k 6 7 0x4812963306f0442c18131b7f0cd0f8246028bec5588a1236b60333d1b09bd1501f60f390097d87258280f7330377)
(br 94
(k 6 9 0x1193ab814c7fdbe7e46f215c2991bc8f3be7e1a833cb563e0c23f6ed054349c1379054f632121943455868d81ee248044c46f20480d1bab1917)
(k 8 13 0x11d3ab8b6773d906460a14a9a3e5385b953553e3f636127a2951c474d27c2ea3c899e3d16c267fa0a8681fb1cb6a7e1c6c242eb68ff476aa4e308e1304367dfc4b12f9c53031ec46f208faa7b6d2755001afda68a6fec20ae4c07ca9bc8651c11cae1c960ad1f9c30bd8546407160327f50502fa5ec25bd87ad2819e700e974a7a3e03fd15351b162da0da382a3cbd978876d01aee36b6ba0274382b6bb825e88d9e898969300e11d74bf7d7af619836bf2bd15190945)))))
(br 112
(br 87
(k 7 13 0x2104992ab411441abba6852c90a202ee123bbf828fe03d190a0387202310b57146463694b244080bb82d38015fd0a4431f61b8093e846839e2bfa0ceec820274451415fd4ffc7d869126f1cd652ae526ab81f31ba1c7fd760d73c468272048fe4603ac4da520d405dc146c0361619ca91bf8469a6bb54d76abb877921206014bf22128a68092901e20b92213b79)
(br 197
(k 7 12 0x10a3323a3084469b4e118dc9a0600d2e560f90425eecf1b0f21a9e2008ae791f90339783064d41b8090d084fb353489e33830da707b847234b4106c0be414541781bb8081f2450321a820d82fdad8dcb89e6103d70a42a184be6072e0a4661c830d0f30b03f40143cc6d6c1519114c2072a0a83bad8d87c82ac9034d09)
(br 175
(k 6 8 0x589402a8e0a972a255134e0f69c7e8c790d4d34e034d055ae0a808258cc34c4a2160ae2a36039509)
(k 8 12 0xca0507a3f1091904d0b4b03144653b7903323a326844d3829e4323e1b9340c231e4843281c4b01356789722068200912190b064ee1994ca848621d82d5c251dcd2190f2555c0cd04952a521a1a81712953f05e9605e960f773128c5203dbe4fea32119017f5df0466a04c4b7c254d40b89a7570d71b0929c5fa4b4904d934b2269c8c1426a89460aa685e1276f20ecca176cf4b0195350ec166515c85019589032fb))))
(br 152
(br 92
(k 8 12 0x14c1b30ea8061b131117c7b031823f60113370663233c67c4ef86818f54a3e02714cad7cfc46101371a4c2221f4d14c830f6b22b35470212b003be52220e404608f88a64c8e6e5e14cdccd04471ed84004d52ca7263da7c53028f672da4e0965ee33cf14c537b6d035509cfa02e780f3275b0fbc21c808c85283384540c13958365b0c9aa385b1b0dc0d84053b3c15b0d14c9c32708293553033309)
(br 77
(br 195
(k 6 9 0x1bd8c2423f1a6ac184843f41f123830220620c0d84660457420d280c8cbd34bb006466e14c2cc2908188bf8e119018a6733309)
(k 8 11 0xf654cae55808f08c80c262c0fd42c0aaf060bcca61530ca4a29841376527392946e3552d4c20c7ecdd940c14d84312f0b12e0d5f04195f49a722154c16ae0b906610245c3f40b858997a891a9842e460a7e08a1453093033700c44e47d29c7e958222f428122e018122e00ce6145fbe65a9084190440db4152f428111b0440c5d640e4844413be9340656d70213911d56101))
(br 87
(k 6 11 0x24ae3085c14e10e12b0fd9bd484a370fe6e5292819460927391cd5f041842e160a7e3b83f9786e2e723206efe070a02088ff26519fd840def85f37a3850fe20f09281fb5337330d)
(br 67
(k 8 12 0x1b70485b2700272824a7300d2910b282a0a53110840c454156c39384315b05890c8aa1949c02720aab809cdd6ddc06c256c54140119354717c061557c074226806aa2a28c8437258798ab350a60e4c08a7da0db48e825e02434321883d2f30356f8494e13b4030d53373303e0a106562206089aaae0c56c6a25c482809e1191514aae03c110652a301222019fa80919892b0117)
(k 7 9 0x327a1c94edc24055b89d5413a9b981a0302872069fa87382ca00cac0d2717e81a39c1530a62a05e08c25b60d99cc20919fab9b81b8e4d42bbe8b82817a11f8187a4fd4e435948517e8567d0b0c4853f395311)))))
(br 157
(k 8 13 0x4f0345c410987e88a00fb4f7917134901a1e06b29089e278320e1dc4c342420827240986bba680da7e0818a786bbafa89c2311e4847f05c246432868ca0e0fb01cc5823f6269040532464251427827041492442f2048a42e0a1085c641c0723140828cc24ffcb214bf86899d87b20c48650d2100e8220d59fc64e107892ca079956205d24960e325086e319f25828c23f8889a22576f6fe9e2580abb182f629319f41391325)
(br 92
(k 7 11 0xff61a014f704f3690809a85628bc80090ef8e707b9ed3c3cd651c03d7c543d9a80d5811c1cea8d90898131f1beb808267603fdae1a068f8278d91c844c871bbd85bf8073f17483649888570f3bd150575c22ef48770888a8f2df5e81ea5215d70104f54fb078e480705198ba5f11153b03c52619a1f2403878bd85954bf8d70deb290b09)
(k 8 12 0x1392173b05f32f897afd6120bd193ed77f0b0cf17a313ca75fb2487fd4f9f7f2507e7ae7b0ca4276104c49ea28f64ca924b01fe5fab3925076494f84a72661fcbf672491125858381362079070f51e5f62cab518da36c381ebaa368f6174fe90ff204464b17c2f8b959b8462c1b64cf22207ba53dbe4e42128c125e0889611bb042bea17ac3eb838e62e74a79882f01d566a2328f54a4377b0392b371706e1392d18eb0e4d41fe22377f216501))))))
(br 165
(br 152
(br 175
(br 186
(k 7 14 0x398731ff3511e0aad510661a050120b8cd1e0137d71460a25f6d995ae6fee718adab17d1fb45d09c0c24d73c768055ae6138c1270f88f984fb296ea035470ba5d981fe3048a1971423f6015ded731d09c198484e3a5206a5e7828f037354d00c2437ea38ed98a517986b98074cf042c063681d0d334d6fb2b0130e0023bda188691e0a22270745)
(k 8 11 0x11445331149c55268882219dc9462687f866e651d9e7807b3768ed389a1d06f461da70663e11d51660e0a198676a050bd0a0deaccf87a42ac445ee0e0f83a4a66621a1b886e608a0efa1b80f420a00ccce60141c44c42c3ef080408a161a666201d0d0b310083d580ac0e8bc2fa0382cc4e1478628e1708f35110c5141c16cc242902e493580bb8dfab53e95a032385cc42c8f0c4bb8f0631ff4e1aeca3862490c6cc376b17054b))
(br 179
(br 67
(k 6 10 0x441c19331fd461fe249219a7a10372299bf906921043feac3443124da171d4b2cc0d85ae864eb10712161c6be2b4513d9818487f7eb03ea0e6a55a48350d2f53)
(k 7 12 0x8655db89d543d0915419097302e860d0cd5c00d823ea176a0509d4cdc0497a96a0fa838580907050920ea6223d8440600e0c03ab4100d5400f8c341f01a98aa5305ebe6ef6fe2b8ae320cc11076d03094501401024ded401858091f5573308caa36a08252ee4a700b2155c7e69c498595d2d24325984e8a057c6234e1c6da2212209b42e854b031d))
(br 167
(k 7 9 0xfa860e17ad40e622b21213bd838085eb7e9385e9893822869888838d518d980e936a518bd450903a62927497a635667c22858ce11651cd42e3e80c17c88ac88af602f9b311310d0705)
(k 7 10 0x9fa14c04bc432c82e07010aaea08e4e8a0e3a8b82a48074a20e8fc868383a0acba071d49533b1ec03b50220e925a8dcb54b6b05f5a5701a980c28b51f523c2e621abd231b5e12840769e84961601873228fa95c1141f1fb4754cec27ca582208be8385e2cc185e830e8fa86ea13d92eb47b57b501f57f7679dfa85e01c5edf75a578b530121))))
(br 167
(br 117
(br 199
(k 6 9 0x2085d319652c4420a581f61b567f3842388a111b0ff89011275d4885d274701e03c587ec440170a28db6803db43f63622732ccb2ab455f09)
(k 7 12 0x24142284b843c0f0f2b50f73d825cc0f7036ba122200f1fb1b1110cf52c5c09d74be0187f8e809c1514bcc2e1892bd80f9f9892c608a3ebab28e104fcc6d7dab03ec1e9880fb318f53f321c315fd0c63d5f4ae3a96188188d888365d4501b1d315cc7a9f987322afe873315cc7abe8fe39acab8a2b3b1090707f0d0f02418929b20745abe133))
(br 112
(k 6 10 0x2f4b65a846410190e137a04adb940416eba12b61f474120740c2d476847d7e40101c14bcc3c4ec1f01d0dbd4125)
(br 92
(k 7 10 0x4b1d00e0a0f708481f068785d2c8482807a0d581e259a8e871aed98051b593841f5612bea201c240304de96c5a87bf2810aca0aac03a58e88b0f501eac2f116fea6ab212be023f866038688e0057c1d2c7403828cc790071f570d99657c44b35b093b)
(k 7 11 0x7901e9c7e4313b69c11538fc819da8090f8c5838fc8499301e2e072f901e2e2583bc988789d87e20f51c23f3160ac5c9e33310226a03a583303f681e07350d1fb09e62022fc47ece101f63e20f8c5838fc8bf25b10989d8e11f92ff841ab09515f39c470b93cc41745a79807b8afa402daf6ec83303f69880e331f90ff25))))
(br 117
(br 187
(k 7 11 0x17cb83e1384ae8837912c148c1f838cc9fa1b40405074917e45ea479f82423252f7b03e8e3f418aa1e47e4f60ea9a4cb8aa1f212c74fe0e915720224c191c28138f981256ba0246cd9013b23e62295aeb68532b14c29ec8a63e62995bfb853d96b6d8f01a9f9d92b47cccc14d14259157424d40dab075b)
(k 7 11 0x2e04579092f0148c076229803110e83f8fdbe8b91ff65f67e47f0f3230fb0a6063d92c8c16140136456fa0ea0c07ab0d0363a04947451d0f33948d2c079d980027fada363b5612b61551c73171240f2f502f4fd01891e4fc7b2982d8822b52a4cc1b028489e62381eb403d7882a595a6c9cd5c0705530ab2f70703d1b4b172cd06ab330d5b31))
(br 197
(k 8 13 0x78120a2481e8608e9c2f737ca0d688223278185ba707b8211d11c8d2f940427818a2460188c0342b78806b27ee0487fc0908c121ff9fb6f128ad882108e8964603a46b601a14235b9fb6f1006294287cac8428ecba8878821a70743dc2391a5f2812b50d90ff4f0f0231f5292d99806428e87a0edd91a587985851d391819cb8e87b8e5a707ba09280f029b40ce313c42406c257ec0d6c4f214d)
(k 8 12 0x94b10809b10bc0e5225884bcc3c4010041d81848062f70064d2ec401298f01405a78adc0a0089e21626db8120adf79e008076e051341a970f84d5d2a8487980a3fe6a5a8ec0d2500706a300c361217120492c4b04a393c06a1c090696a1fedf62bb985998ead809d725d24461181ef2f0a028054b0100a3e099f78f03ef20743dc02c49424b491f8507c1ee4b03aba2f09290f10331d0f728c1ee0751d2ca30e868f8892af5c36e1a68d8330b1d095b51)))))
(br 174
(br 117
(br 123
(k 6 11 0x10cf47c24ddaa87e18d84ed10e7e6b243b1838c8326fb19fe1401e2bf21b4a2feebbd071909125551423c28b223b18c8920358d0605cc30eb23282550320e6120ca57f852325)
(br 163
(k 8 12 0x2887c5b0fe5626223fb940b6112432128acfa723e3ca4c458c2fd1fc5fa05d0d38117f01b0d7f1d130752c5b184340886817434e1287c45498889892bd4b6309c08a283a99e89e25381808d3819aa0c00cb987910d12f0206a86441ad3d4377c4dfc07cc9cd4a109915fc0693c1a9826532f52c530e4ca1a3e20bf624650d6b0acb91f302cf465092cb1e65f21f983fe8b03d7195e6858c8c1f61c9772259242b53457704b1d2500ca62458c7a9e24b1117)
(br 167
(k 7 10 0x13d8811392595c0d84d8896160e2301d0d6101abfa5702f9314b0b070058e86b08d2258621a160f0e062161a0697b81ac246c60f98631f203f4a964a05de91dc481fb0b0d4b0b2363d091117)
(k 8 12 0x24a58fcc00c47a68409025140ba4a5bb81fa0c42d0692a629809356d106049a9e9dd1c2e87e927a230709286119281fe3120c7e3f6222f12058a182dbf51cb1044314b0b073d03d43d4311c87610b6301895a382b1f8f124314b0441f15c3a28385a98d94b114244b552e48b1e27d144b0483e8912e8655bf42ea5824a128aa9aa387a15897777203c051585dc4ab450c2587e897d24a186840b0d174836114d25bec493f034d283b311175b))))
(br 167
(br 123
(k 7 10 0x3d02e3e50a0a484a31807632e80d6656441aa085f3872c4d51c4aa08344f13d1eb58c249849430869bd18379193c95fc4c1f23821c7c2f7d8d062383e0e0dc2d3d048707886f2afe3c80ebf213c347910f12b25e602dbc3514acafcef827590c21e70e0dd3c79070f1bd0945)
(br 195
(k 7 12 0x94d4c63a249868c257f18cfe1d10b1263236483a2e06031450b4a85d8c42858632afe14a4a2610e16577346148390b631fd81f4e6f13c18b18b85f30b423a3e0b32cb49287fe455c858b32ac604c5cb918c4d868c4f0c29612216c30ec64380ca40bc90c6162e3a13c2fd20bc492a0bc087fa08b085d3f58e0d044abf83a691702e7601cfb0e1792143d616952909)
(k 8 13 0x748026a52c904c15808e8b8fe0ec74625fa18a58178302e023b420596603bf9e89e05839482556e848e1b1dae92a062e131256b242e18f54179dc97e8c6290ba5831b08c60e05af9c3858e882f024a6a31b242e76263e6b84b00898b81a839e85e24352909590a3b90ed38230321c2282960391687292f40b5bc9090d43b1fc940e7a058d5c22d81cf4d712c3b180e02fa457358b02e1ca42884946b603c6bc43b7f307c9136f)))
(br 157
(k 7 10 0x96448af612a521222bd84a9f9e78769e1dd881227af99f2af6bb1263a8c27ae984775f510ee1a9a0ba7d0f73e26ce556c13c77121fc3f44aafc89eff1252254fcc4aaec4ad848ee290a42e984275d440ee487f4f292526b7895371453c30a087f374f257b13)
(k 8 11 0x4279483b290129e0339114308c3e1285c0e1404a8803630240e4f890b09e60204a8bb84b5a808c24f4319212dab093c01c4dbc0709510b2902c097709a063b9343f948584de8362182564096f51b10940e92de8128ed481cb5afec4a881a07434591fc35ac1da1511f0d72364de81c2dc8cf8907e8a920127b3f30926a0441ecc0d0ceb3fb9127e08cfd842e06ad43f822131fec789070b290eec20fccc2ee14ddcb34301c2e171212025dc7741c480e17a1035b95))))
(br 117
(k 7 11 0x7f0607d88706a2288621448c060c0fc49dc2e77623982e22089ec0416409ac97b28b807651cc05ec7301c447b1cc722e0317d2022020459402b20f52e245cec640c49409453d0ee6a3b2706fd47650381d07230ad3f398988d8c2497e8a13f30917110c41ea2832620e774b5b)
(br 157
(k 5 8 0x3a4a320210945d946435040ec356c3b0a57c642419032bea2257b)
(br 167
(br 87
(br 195
(k 7 10 0x24211d2c89637630442e1fca4cc37bf98e4c173b0f107f61198f9462e649d66a809484eb828a7a82e3d81204d474c905d74240dc5c06ad46be0025a87dc58fc807290cc3ef640457ec1c51909ed842eca0ad3e5923d3125)
(k 8 12 0x2e026a02ca42556630c21725558861b80d1bd835493f80e2507db185b318be25351d0cdfc0e24005cc5c11404d41c80909b81ff17002f6158b82f3ff026fa8edca32b45f8c7c648a75cc906a8652be12b25084a7a51e480e4f304ac61290216527a51e482207897c4a7a1cc2c4a4607de4f484a129e8b7926b162d886c60c56f24ec470ec47ad63017c60398c6b023a0377f30b651d8397f3017f216f))
(k 8 12 0x1dad8426112c5c041712c2c10e382e76be0accc96244b12c0c121cc064222084c406095b6f0e601cf52c330f10b07488a090837d07a4445c093d09f257c1599992c209cac7c199ea0928680e3e8228107650120e14afa881ed8435f40d070220e520663a061484ad8582bade4884ec0d024a109606098be9013aa6a17c44095b0d291061d0d0f8611d3f81909be5f2580f12f377b0145))
(k 6 8 0x110681117eb79d8de033080311170121fac981ac2024345c442ca40884837e9d8c2170b11035b)))))))))
(br 123
(br 100
(br 102
(br 106
(k 6 9 0x38d0022e46878008b96a382e263750da46c2ffb55ae021a70f75141f8c6a6413087ba0083c64e7511f7f0012f75f0d237321219c2a7e20579e64014b4641f6701172b)
(k 7 11 0x42ce51006020046c06ce511f30ac158493724060af9cb20d85632022e05e6411edc299f89584ee84711dfeec95bdc51017c8cdb8b80807ba2f928f987803c7f4a737c3cacbdc2fb0ca9c00909358637ca4a00f012b1290464250423202150ca4272be8e4593b5c6021ece362e0982a099ae56022e09e181c68060853469dd0052fb056f4a68e1351c927))
(br 92
(k 6 10 0x138d21359c4d05270abaa09d9cc637243f8ae3406e35fc3cc332d8642ce060a8b10539c5ee6591c27aa021e013d517bbf809685f056eb482a0031ad7c34fb03c26690f16737)
(br 87
(k 6 9 0x15a6506878bc12a085c859c0977c2567212ac5c07f9faa244f50cc7e4346b818dc05fcb4ad144078fa92a18b10c8821a4a5a4c82799c9264dc18b9c3c749cfaa726537250569)
(k 7 11 0x109fc37c6ccbb76717086ce648a8ce5fa2fa8082e0841bed17153147264be33a08211e8b854c47f03fc6fb17c8a8b8795820808b13f1569881ee2a2ee60959c056648c4a01fe3fa3606fe085740847f4ad041faac8310ff2503c7f21011b172d33d2612909542120a0c0684a42b2862e0b819588350494b443dd69))))
(br 106
(br 157
(br 160
(k 6 10 0x186a24f302097c9087a4a51196508461c6a884207a89928cb2ace09abc5887c8c2264a69ca82802e1e680ff34bed1c328fd81f39b5e1217aa80a1fb97d81f56a87d9bfc63cfdf61dd)
(k 7 12 0x6e83082ee9395e1877461130533ce1ab03c2647f47e282ca5a168643d4308c23205e243e64439e645c276113050d2504a5a228b54503f42387e95f7e28b024281704f9c4f221fa57daeccc8327387c84c9416c426644362e04aad74228fac2323087d87a842be87d807dafccc684715e8e3f61f613ba07a8e07c81f3322e34df586446ea38197d614505ad))
(br 152
(k 8 11 0x14c324187d6543670fae9e1132d6066644f6a022b59ced01531501402092ca421702a189820dac14ac14c9d5c170adac145402f48bf40167e7a4052fd0e404ac672b9947ed0d541f47d473528808161950c844317670ae160034eae00938575b6a48842cea62a3f9ba1fc8c1f58f5147374a28361087a62e0a7e4280a037f09c194184e8361132562e0212029823f8e784e955a15940a1a1a605cffe4c7e5eee9c95809293206665f5d27705856275304a2b1705152d)
(br 167
(k 8 12 0x5cca30a29622637422d699a861eaca02f6b32271f44fb119ce685f395aa2808095f05ccb9ae632d956205d650c7f01034861767132f0044092b3400896c55b1a2e5889484204d532ffba158031a11a284f38d1709e71a422a2c4d50600b085c143c1705dfc6f8b9fe346fa798ff26458ca560feac685e8d55e3fefe460b8af23bfa2848084ca283e00b8c8e35fc2e2a338122e008ae0f07c46031a11c240b23457fb12d)
(k 7 12 0x56ac4560aac51c15d791e7e0060c2a5f8601e8362426e835df4ae2701c291808050100f1ff6797d8561fb8fdd4309c06b103f1172b0ff0d0c1b996e81fe1908120d80cac5c059c1ce1461ee8d9ae2b1384808ae2708d1e8505151541f80814ac0fc5ccfdcbec730e6bee76f96b81b0139cfdcae3c0fd8783d0f470f111baa2b134351cd))))
(br 109
(br 102
(br 110
(k 7 11 0xa360e07c6411f6921ea064b5ae020e034b5940d0024232fa371a00886e56701f22189c580f9e76d0535c865590c27bb2842087553cc21d7012d1b8d3903e617e8c7479c150553dc021625a5f8d2b00d0a8094f7b1051f33d1b0f)
(br 105
(k 6 9 0x57321e12a7e239870ac3d0c02f750f92d5307aea1e3607818020ad8806349d43e4b430ba96e39a18732b0f011979)
(k 8 11 0xc04852a02836038d006deea600d9c591d4fc446aac425f202321e0043e46207b380232f25606c21d5085b59c0781edace023443f21674d021678d9502f197903c1495155f1cc018027e2cf1a07e2cf1a72338cf1a02ba849768fd9c043c24a34eace0bd123f6701792b4301fce15815e48303c1f7f41958da990335e832341f01aff9095b38083619c1e67f919082f21b5d2b75b1)))
(br 110
(br 117
(k 7 11 0xd9580c8d95b08348cc9887391b3d0371600539878b0321e3e6560145a362389d2819d250c328f1a3e1a464196bc690e43b680f91b8d2b10cf5041520c1fd2f0cc810f2d0bc5464458f52c6f70f0599)
(k 7 11 0x4840f304256cb05a43ae3fa7e239467078b484ac6c0f1af0228c84361fe5a3e40bac1e28facb4739ea08ca739e8054b19c5cc89802878f9a1caa2bc325a0782cc821042365a087ae361ea831a0290c2587f4f5042d0dee1e0b3226d20020e0b190161f20a064041305391b47a02cca5815e1330862d10c547c3f12180ff2b1b418d95))
(br 96
(k 7 12 0x2dc7e20119032eaf20ce738fa1f93f1012b8d0063165a1e32738295ba808d812b0fd0f2d0ac0715ec82587e839882b4d880fa1fa1f163d6901ed23d132443fe1320c272a24427a6d2cf5a03eb417fc84041e5602934190295ba872884ac64109f810c5c8a1cb58d2bad9515)
(k 7 11 0xea2aa18411e814052071aaa2b2b8609a56b40a80210406c4070781f6a2d43d40454ac0108456b63407aab56b1ad20c90c19218a80f1901e322a4b8021e25e35e50cac03cfc42fc5bc8932f9119097573))))
(br 110
(br 102
(k 7 12 0x140e0669c35d94b41337c265afa071a0da09c696839942fa83828ca1a5b4833d056fd00e0a0c404eb0a8192d0107021bd2d658d7d2705a308ac61bb058b185b40103e415ae07d8b469061afddf1f373829e83f5472a8021a6f5be0a56da4e03203be0c49c0600c4e2601deb284e03064568bbd0644c04b634e4219f45ef76d1015ce30d38f994e038d0f)
(br 117
(k 7 12 0x365630a1cf41eb288e1980a72da1fe4e01f2a5bb03e454340f54a360ceec4cc25a151921c4e0b32218148d056948dd10f08ddf1b2ee949546e88320bf7c6c0f02d2c5968850506c7a8d39694b44c8c0b4e49c30878da739e9382813274355)
(k 7 10 0x1e44977025a1761a012d11a4f7008ca3fcc68396918990e0f90342707828980a2721c4e7a1249a34dfdd03f9f05135569002321180e03cfcc8285602a44f4bb2384c8ce406816326a81c80c5dd819695634091990de12d3395)))
(br 102
(k 8 12 0x792349c11c0fc3792f40753275102f4723191505f5113aa9bad23747ea6a075787a1906430079180c68c82a0aa9ca81807a6a181f0a21f29af21e936c4689e5350cac01f28e9a5515271842d0010f157913c691ba8ba03194a3ba289323c9197b84eda1f230f7422adf762c1162f757f41a62f748610f165645db8c9f888b4e6b80f9756d274709c190704eaa022aa1b08d1a701e32697901f2eadd273d09)
(k 8 11 0x4fa3428bc89c548d0a93e168ae34041bf165a158d950317c4fa7a9f774018a84fc982c3ca8871e62f7453e88a729c062e1d841b3d0272d2306c4e0abce9824cfc14d4168087e0b0fbb3eea01da47900ad22d06cbf21f3e1e2458d18b4705eb12b039e8c211c04bc79138d21398c383cfef80e11856d11b9f0058407a1e79e238747bd190902705152340b78c8c8d9515a303d0e01fbf3e0cc95879f3f11902b0f9870ce2c7a3611dd4471d40569df9f270999))))))
(br 121
(br 159
(br 111
(k 8 12 0x1d9221bcfc86ebf0a032a28ceb0a9d808c842ad0be760b1224208c399121bb078c280b281104f3ffc2808396d006150f359466b7814cd3b9509ee21655680b17cec4f11c2b290b2a19012f131625888d84d45e036b466bea1b28290aa8cb1633502a638d13e4520e4958d84cd0fe9a6269e1a588057d05e1a5fa17eb193e73427e587c54ec643c0c9482308ca908233a8852fcd650149c8890b34120de8c218523950c808ee19b12d)
(br 91
(k 8 12 0x10c0451ec42723cd518aa03f34ab86b10432fb47c99183f430fdc261e9f7216944322882cd60c9794e66939699a510c878081ea7052d2f203e47b9a4e7e00f3f72fb09dc80f5881e9f6e33d73d57350c24271a41eb100869390a20a1e86078010f431949d3e7342a80a26ca28dc8053f01e86078167e0a72014fcc70d65750ec1c9f4fc16540e4343c658c5104ee43f950345a3203c344f67a1b49487a09e7e1e86a502c865e61382fd0f432fbc125)
(br 99
(k 7 12 0x4d0c0f3098043d6b99e7f54784cad0cdc04e468e864783c54b101e1e28f09a18158089939ba8807fc69b8221309168c802cd0555a4299e3d5500a267e866e10d1d5e132a0f28ea20c8153546805194f0f0f2a27e0f256a25e61e201e71213f9d44fe3c538083f8527a189dc8790c8a8135e4228f9a861441f28e2d265549c1e4042b1a1550e148c0fe3c1535470975)
(br 95
(k 8 13 0x1e792346e4e15e5f61e00855e410a388521374693a88f2ad32c6a168ff82d0ffdd8273cbecad8f10cf2ad1308eaf0f00b42078a87fc17dbfedd84de41bc51c244713ad51b905b1a008aa870a168020fe5d0e159401e2af31a2e67d1aa5004791e65d0dbec099286c2a8ba8390566ea3ad01085ad01151681aa8a387e2daf0595004260148b7f1318fe23fa290252f626a568a4d90a98ec664631a96e5e09a786878a3892d19)
(k 5 6 0x19a1a50cdc5686529794fb90b41e3293ab4854325)))))
(br 171
(br 155
(br 157
(k 4 6 0x578521901303a60a34ddcd3290f61)
(br 167
(k 6 9 0x259a3b4770202f5ba80f90ea2e3da91f00aea0b2a4048e2407f6a5d60e06dd43a917ac7cbd17848343c5400c2d5c2c8f80e17e9c818084a0fcc8011b0d0f21)
(k 7 11 0x170d09e060e4ac7c3dc2535c0c2405894240dc04370b2b04617a2077a2a5840b9c9a63f262644b4a270490d357589f0915203160b95f680494e2fb4171247f4778b3539034172b0240103c95722f177a36464181a1e309582e41b0c58830a64617810f7313344605c47ca9f2b00087b91c49dc11538b390375)))
(br 111
(br 165
(k 7 10 0xbf20273c5c1fc4143ef42f87b82b5303d16079586deba822227541ee460b837453309044093703145e133008e7f5b6a995ca874f59980f4e1d89ce107958952b1287c88c1584b17d6211d423952f70940f7538657546c34d32546c950f90919)
(k 8 12 0x851c8985facd07242263275083d59527dc6917525704a33544c113548e54a43546f7d2251899c208a1596548428c521f3d683078112144d94873434942544484894a80f0d191869c1f310a19d78d13cd04c09c6dc82b01fae2642329e00f8b214e5d410868c806c690a0e57542291a232a0c22316ea1ee3584fb3ff210423275146167ffd651821d785a10ffd460ffcea36a30b3ba14d44c8c3b9a2370bb92246bf5948c81c8b88845af37950901))
(br 151
(k 7 12 0x1a27721b9381a3ef585ebd07fe37d62632172ae2e46e3e1b8444c64053c14c6ca52395051a798dcaab80f2301c1e3e322a08c644a8daf84e0fdd46d23493885950cbd23d1ca7c5f1fd691b0d31d3e390e41cdf03fedea46270a58e0bd46d8fd63b9301191325)
(k 7 11 0xb92557c0ca910d892506c4e02260d807dc886c4817c09446c8d270114c0a28868aba80de24d46c4e4f384ae0348d4454891484f3ae4cfd40dc1b0f90917204cf549b899af0f9238906e6a0493faca40405e348a75990a34627278a3e10be43cac340d28822eab908e1e3d450915191f))))
(br 165
(br 111
(k 7 11 0x2750a10129e383407b85e6a6030a0a79e1a532a1d21bc204808c80681a5e6232a0341e71202de81eeeb62009532a527083dc63f58bc2401fac143464c4006c4acea67af4090177a1a5675310ec4a0b8631a2d4c4ac4688aea3610e387f1b33b1fd0d190f)
(br 99
(k 7 10 0xd2314a46d30f00f7902dc80fa901d45d4c46b508467e004467f2b0a0780695dca881d07404fe5484013f981f25101f20efe61200867c23f20cf844c9441c14341705ebc4eb2884811e3386547e51c1b8fe875e35b874ac373abf981145045d42443014170fd0c444ac8d0485c1d751fd0d0f19)
(k 7 11 0x64b9310bdcbb90f00f0d1b0192b078680fa35ca8cb97c0bf6a032a79068a20dc860d2b68ca9f85375074872aab0a239e406cad961a00b7a1e12989e426e402868361e4c43446a88fe878036a4c414add4224040a144051cc43aa78875b3990ea3679090f19b123)))
(br 174
(k 8 13 0xe008583c21ba86a8f9b3486289a2ca0226d6026ea8613c7544a189b58fc28860dd0d940dd940468b2a1c28598882c26326203452321e0600f34031e426e40720c5c41a9b0ba81224865d51c04844878a88fdc80c21299a92a65da65646ea7e03b1fd69e68c82fd04e984a5e9486dc8c2308c80d19171a6c24c8bbb8698b9581d4dd43c3a8c8991702f32ea06c5cad3a84f32ee2909d369b1)
(k 7 12 0x7418c5f9a7626008ca011d86812e6869881aad0669fde786f5822fa4810d011b1d9789812ad1f190ec219de69a4194bc943e568010d2f2b44692ab4bc4c0c6484005f56848cfe0c033b750011160401892b3119b1)))))
(br 117
(br 109
(br 155
(k 8 11 0x2d0b4647e85021ae95b7c1b09675b0b6190643440b4e98285b3f24cbb060d8496b08415c8058b992b11c6717a080781e8bd9a50599250f41ea39bc8688941fb4b2d3d1b09133342d11030c1a0dcb342db38825d0ee460c44ac0c79014a53c96ef8060fc145a720198a68a1791720f117da68984d4f4b46c24048282b0516d0879d115a0a160c3d0b6040d904353206c46a7da086a7b879320066b1699a16988bdf1b5b0b4121aa66844d41836723)
(k 8 13 0xecc83dc4603e57402272560f665b09133ca19d6c4c5587c91a3a564a622d98c0257556b6ce5585f20acbe496cf662a1e00f3f3090703c541509564b30f64c4c9f890e251b0f909eb2d0052d251244915034f2832d23850672f01f5b670f05a1d0621a671fb9006ecd6c3d9c6f753cd06c0346cbc650a55a0cb44454ac16ad85a2a68868b7f3dc352f1b726a86410a0307aa5a0012d831ff05f5b311d2b112303))
(br 97
(k 7 13 0x2214dfdc1e4d1a61054ce1e04a330f676397c3b84a93c6c226139261502a638ebeaa184ac610f1921500f56fd03e4833838cdcc6747155b0735b270f47315c3d68b61321cac958cc416c1c662a1e3e3205cc0a78b2cfcc35490940c8c02273424a12c7cc0fb07cd94013ca8d091aa9a42b0cb278e6a983dc8c1771696298a64b956b23550532b28a48a64b233f1585)
(br 111
(k 5 8 0x68aab40668d2d23cf8316d5a158b48d84119682a235585)
(br 155
(k 6 9 0x2b48484687e68870521958250a3e19c0af2852303c325b16cb4090130f9210c24872b770561)
(k 7 12 0xd974251cc20b42a4a12c31d3d0aa83f4f1258a8099841f23616cd47716e27ac1f34f46832d238523407a183d050910c951c1fa1843472585234689e439e5868a34f165c387cc29185b550c60aa707ef463603ce63f72fb5ea18c64d51ad918359308e0236028259fb97d84d0da407d399a771b5b0902d2303f343463008c9920fe1c1ec60a18ce4669fb8c6265b0f432561dd)))))
(br 112
(br 159
(k 6 11 0xe6131969e1316c421e0642885cb064a2cf1972a3665c2958a2265e0beebc4211f8cce084d5456c3c2907fc8e17a423ff764882a0fb48829211ffbdcb853f23)
(k 7 11 0x699485b511a6a29aee120b8615b0c2ee4d0f495a4244ec42d8acc43b80832290b0f030e62e13c5c23618014f0a48c5cac08f0c419193c5cacc458e1805864348c58958663fa9e2e1e06ce005cc513792c3c068d80d259f94ee70a4605c8c21450ce160a6d40409a2e120dbd33878120a73e0c4211a369e2317312b0315))
(br 97
(k 7 11 0x330545c167170e4a279269987266345c4b196c64a0957f16763171311a2a0fc4ac331517733101659a7c8069885b1b382645eacac1f60b8fe8a8782a398fc28ded312c4b9505c4b311b1521)
(k 8 12 0x2b1844cd26184c211ca2203fd4f9f1a5610898c8180f0311cc2184561e060dfd50f90300081908a87c68c86703e45b4ddd033990a1f3091c428f929fca80961693714222310461187818008ae04c44bd798c3c7d9c088c46a888781869db97c3c7c54588783d3111a3e4a1ea0623f961629f2622ac7d621eb62f6713024128489886ce216901580e010ab9988f8c8463f08dce141ba64ac1b73219517)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1030020100040000000000000000000000000000, 0x249609e48000000000000000000000000000000) :=
  (br 155
(br 133
(br 171
(k 8 12 0x2f40b3f5f170494ffcf1086a4124e8424abc14bd0fdad32210b4ff171a67ee698a53d0fdcf1a20fb0f02e9a3f9772f091306449a4a6832120880234e920bb66a26c0e0b162fbcb89b059913bf17eae5f83853df8382bac84e7184d7e780b57bf0fd131360a028ae46d49c85803ace7a4c9c1ae9c2c02d3cc9de02aea4d36fd24468387e5483abc141fa605816448163a720786af8023f27211f)
(br 105
(k 7 10 0xaf6f710549feb89f83d1307cc50171af03e207714044c0101c9dc405628d78e6297c8fe9cd83e57b780205004013fd3f25cd51f00d787eac1174041fa02abdbcdbdc42c0fbe98265d0bf2c1f7af6f19)
(k 8 12 0x3bc3ee7787de6c27c038f89380e0336e201464010055e7ea71c984ff5764d184f5036023f5d19f7107a3f0234f120205bf0b6f13013cd6980805190141d13f9a1e078285b7af882701c066c3467c2ccd038cb7b8a081e5f9740571108ef27af071056b30c262a70c84c371c53f31572113157211c73140fd640414be74e6c2761a4e0c1b17881405178cd8a21ac442f1c59b186260a7eaf1a2e210af80a24d3df91a3f5f87dc0aaf4ff6f0b1f)))
(br 189
(br 166
(br 105
(k 7 12 0x35abc2bd3ec4c066a288143fd2e80cd42bb040f6d7f308b1f4ba883edc0b5ee20bdaefc5100ce35e03ebc1fd516d0b75d2bdbcdc4af03ef1d2fcb32331cbc0515e2f3903cbe625e231ce45d4fd1d71db)
(br 70
(k 7 10 0x6d8ef1b97888231f18e818990339512054101e3ea050e41e07bffaff883c617b9afee1fded1d5f100c5a889b63a3ee0747c4c135be83c2f2d3105a420453f5b636c443a5ad6737e0fb83c0a0140c05130269a410fc0b96ffa9ea17d82f419707dd7cbf0a47dc0f8c6b0e7044980d79872290e43cfccd05d171)
(br 112
(k 4 6 0x1647f20b48c6bbf071de4603dc7c0675bf01)
(br 98
(k 6 8 0x7dc97ef1d03093d11a2bf9f2026699a1e1f7d50d568b5e692b880e008fb80e7d14ad7b601dac425a721f4042f2d31bf)
(k 7 11 0x6b26e68322f13117e9fe27fd7a85f9040d8d758bda1aefc2518a2602e3a22fcae0097cae81d5f4d17c46374a5eff151435df904bfa117e06c63a52e356dc7ad77e144057c134792b8f181096918deab51fa86a21c16f717e3a68b88d60eda9fa853292fcb7075406cdb9f171077b41d455f0067a710e91839710edf8080f2bed634af29744bded3125bb)))))
(k 7 11 0x1b37e3346b04eced8785f20994c3f6bc17e025e2ee5117e5e231efc0401770706a6b570685f11d06867df2bac5f11d516b2f10f150145c7bd7e0200da8012f8875e9c8b8f783501bf07c531d420a3201fb84a8c4c3f6c07ba908c502839b66dbfa87f2db110fbf2d))
(br 112
(br 166
(k 8 13 0x282a1e00c032f9cb175d67c892fcb47300c048e8ff79a838717504859711f03ef2609032f4bd1d4fe41f8dac9798288b4e46c151d1240dac3f17e36b22f88be2be60ff1c4ff342f29574fd10e6a0185a36d617e076e5f82875343ab887f37e0311c70036b00e2cb46bd10fe46b2902236b37e3883aba031f72f9011c4061cc6c030546daf8c0187e9ac01bfda28070532c748cb51cef4736b1b5d01503e30e86b2d054d01efaa0fa9a3aa9b9f17e36b20fa806d60e3f9117d)
(k 7 12 0x1d9c35a7e822732f9d3002060d0759fcd2df1d9e0cc31ff85e6731cc1c9c711f17c42eb597889faae3581809d4540be697e0e5f9fc842ea5a1e17c49c01878fb8035dbf3543127831ac3a93b980fd7ae80c7dc67bf9b0243aae83a9a461d574074dbf2d77059019b002d60045e6c01d10f1a64591ed968be24d3ab9816f36b2e212139b6fa3575122677103bf05))
(br 105
(br 217
(k 6 9 0x17e15cb5741fcdf8c8afc72bc64152e9b6bf5936c2e5a5e26064540101544322897e32ba15c2c17ab8c9fe84e77808058b1e8dc7ebd65c43893852bf578089725017662ebf2d03)
(br 203
(k 7 11 0x5f81d516d8591f0af1f9b972f1d30bc57e3203fdc3590fe72cbc43f90fe70c3b5e265f8160e92978818028bc47c020585e3367fab219cbc40c4fb0e811ef09e183206d7e53ed861d5113ed865edbcb26c9b778223eeb228c5eb360567af71)
(br 210
(k 7 12 0x1fd39afc7161986be60d19c5a0c99fa41abf75e0e8ce0cace18e238d7af980ecf88871a5736b15ee2bf0bf5919245c70c51168ecfd8e238d797e5e20e34ae6bfe90743f07c54bc5ad7ee6c0f071250f151685157ac82f101151685f78af1f03366ea06c8c06af294365e5a2e0141b5e2bc46178815c66d9c578bc4c2f232ddb)
(k 7 11 0xbf1687e0ee9cd8bf00222dad7005166ed42d004bf2fd7ce5cd30fbe19ae6ddcc30e7a6d61cdac25ef09cea012f1509425175f8d7b65a1e00433daedcd8593a8066d44698343c548696d782828bad085797898af00e18c82f5fb32c3f2f28e1b6c132965c021b8fd7b8ac9361f3a8a22f011525c3f6b2d0b))))
(br 98
(br 203
(k 8 13 0x244bc40b04d3fb93368985f0b1f71960e12e6f78e8181340c040303dc4cb4ea7ee0e8422281a68a7031f264990da999f8f71f922836d38789d7444cfec130eb0c0edfc915a3be1d5241f09968ed250391971d41fd909d41f908994f2e5a4cb949a06377e1c869f2bacd83e0fc88059b755900f05670a8050b590e4053bc066c1e7e4338543c167f24f93d43943c55ff5a63579cd51bd1cd71)
(br 217
(k 7 14 0xb47c0dfe591b508985e991fc9fc4093b72e3a1ba91c7b64da1a72d01e1f5d098adf80522f166cc30b17455c4007343ee2e0965c3ff631d0a42ae20720b66c1c07142d0f00e5250a482df8182e02d575dc50434a03ae878a14905bf26d0627d7dc2c59057175)
(k 7 11 0x1de0e023213ea507bf2dc519c35cd8ea0e2a0d77e0e878a7c1c9b25399687807579685fa8ba8e20c87efd642a4fcbe59c5b360a07f4b160fe6efc01388a88224839d52a4d7367f7e5a04c4bd2f78e80083a4df8182e0c80e0ae206d741b990143f9ba5bf750b)))
(k 7 11 0xe818cd1b713340a608168f897ebeb3202160d6021605af55705a0129bb82f5670eacb7106a02062a0183b7e5a1e00839838f2f885b5e0bce018062a0740d7e5a2fcb5dc01db8032d1d0b2bcbe20a9a0740cef02c4dc40fcbb4e48a0a8e8067571bfc5))))))
(br 115
(br 171
(br 133
(br 111
(k 6 8 0x3ec1fa0e3b9de2f0d3b1bca957022c567070b09b05111025e3e26905ec724526840d670141eb5bb863cd938c79145c5350701)
(br 87
(k 8 12 0x1d859ba655c03dba64442a4fc08dba641c2c76088dc1199018f3012059be29c691110340ef8c9d25343b97df9cc72488c79848afbf385f70bc526444409781a929b1eede61645c4937a4401d15f50bc40781edd7dcfd401125343ecfdc488799238e379b1ea426d289a8e9111d232e0387e27390174aae4c9789fd87e0b0387b87e80747027e3b7a702e44a7378cfef594d491f13a813b1bd521629c2c2fa8bcd24176c02a48ee3e20bc42c0ab2020df3223d110145e2265249c7c1b09075d)
(k 7 11 0x8b111446b0b3640e9a3e05729d221e61662eb88f323e932e01c142aaf80e451e81107271f57002362b84978070500ab216e5e2178200a02df60fcac99c1c7d25744c87980f70700807671706757244a2220eaabe038351daeeb8557fd1a4b707af75f0919)))
(br 112
(k 8 12 0x400b59429707110f1f40e17a936d60231c04fdc1f936df45bafc8385d890c80ef87e15f9df4b70702f9bfb3587b85ea01b5dd9cb6e031e00c041fdb29c07034d03b015d7511052ed6e0fd0d6020fe4040e5f6038b76b1143f4063d742f0381403df563c3535dca72de5c2bd387e8521c889f847abb58a84dcf87faa22fa15cde72e2103c7f12fb0536f1e1488b58092e44a3c81116b070b)
(br 105
(br 111
(k 7 10 0x1dc0d67f1e741a86b8f1600797c7355f0072f18b026283e39a8d21481cd4375c04053bb1405e04d4d2be1abbc010fdc345d34ec6f0af821bdad3a0f661349efc6039bedc0f75e5cd63b812f0b)
(k 7 11 0x3cdaf226b8fe46c7302c4e8389aee1b4a09aff66a268b8d8ee11275d0ec2e06b4877b62f102c7f2750ec48828f45d17970fdc0b02aef1edd482f10d8ff41b8f76f301eeb75f71522e3602f6e94fdc3b868dbe32705c6d74bc4c009a86f071a8173a03414169da1e30140702868173a36015b401173b19))
(br 98
(br 210
(k 7 10 0x811ced8286f7bb07b8581eee7070a20a008584a1e6c8e41c053641e3f5be412878a26d878285e1fa3c5e8e170fc0549db0b0c4d64bb1c2717d416840519084ff6445e2ab83ea80e07ea4216053f9b)
(br 203
(k 7 11 0x2d60188f53d1d250f0e553818a84ff393f0e4042c12c78fc1c9a808281e03cc4079ac0808249a829de1e1a1fca5c261367216427e0bd4192f33506d03358f704a0b45ec8033d318113224c040cd4428a26b483cf8806348982742069079d5f01c1410af8d83e13470f71063e1557c3e321557c8401cd7bc4c2900800c89a83819fd8039aa94072204e92be0355978f1)
(br 196
(k 7 11 0x4a07f9e878ae1286804143f0083ee45db0b0228f985805a10700749a1014eebdd7d406b386b5d14942921e22828d9db0b3d08a0e679341da84040c14508ed7d472160068fda1490f2f79f108a7a2f9d4bdc3f970141617d6465ea40baf87a2601d74495f09a391fa02c0507495f597a18f1)
(k 8 10 0x533ea6226cfdae7400b586b49250f076ed491f89fe250d0e4041403c3410dfd836060e521b2360e320380a0d03cb91e1fb580603cb9ff81e38c0c1d7685267c40140429071f9fd800ab8fc6dbc4911d46c3ff2ccbd489a2e8985d494700e03afa80b36922997a18f104ad61c8586b0fd0502c6f10f150256b0f0e51e0a1a0166c6b0fd49fe72167e38d1e3525481a4206e3c0ca42f519076f))))
(br 189
(br 77
(k 7 11 0x1283edea54858c57d1b6df207fa74f5363f53ecf8ef130263f70fa6b169495fd40701ca20a3b878803ec8e4175c1f3040f3fa038e81339db0b4ff00f3a10276ba01c3535dc3f0034ff12d78a3f4340e0a07407662f1ac1d3bdb0b8f)
(k 7 12 0x947d11db64afea2b8fc773bc2f043915c2f6cbec15c2dbdc050742f54473992c78760308cfdb64dd280a7291db60ea78839c13f50b0164203072fb00f3a0183a9e20b7e5211d3f50b13c45503b682c7803aa8161902c84757c07028b71d0b034ff22d3a62cd837234c875be4253d139f))
(br 196
(br 77
(k 8 13 0x18a3ab58753f1045398f94a73133f1e319c6089accbd4832130d8008184cd4d67f607f9c13c597c70d40302eba27c609a3816250940c1e81afcbd08739281aee1e17b6c2c6d8680414ec6baec2cbb15c7cce60a03bd92f0bc11760b935147cce6094d413472845e95ddf42fb8983a1f030062f30500ddc39ade5c260381b5f3803a3f5243c05e8524760a01d4476eeba08e1b4201e3869493b4d0fc285f4066a026c8c40bd4647f1f2274507c59f1)
(k 6 9 0x7a12a942e5ee1e248be4ae1e8685ee390bdd14041445052bea008f8c985ee17980b04bc0ef047dc1f345170769a609495f6c2c13a9e3fc13aeb16a41f73f977))
(k 6 8 0x3bc4c3c010d3269a02c4cab8a92059f83bc7b6c19067551d54291d310740b9923d2e058caa91e2f0357)))))))
(br 179
(br 105
(k 8 11 0x7dc409cec4cc71904e364e87e6f30502602336ee2b20be3632aa00ddba94fd36c131527434bc0553f55c0ae204cbf423ad65523671195d0053d3b19c2c0d6d5c419dbb140a764e058ec0b1d9d75fedea1c7acdc0b017821a83b8d4b78de27b874540b0341fa76be058bf78e2dcdced342a41dbc2edba7c55c6741a8ba5f421393e2201e3cc7ff6e02e840717e39fe85e17df985f835fedea015349f1b24c138bb73702bd6350f43f403f58d5bcc812fcf0103)
(br 111
(br 154
(k 7 9 0x2dbc05d49fa89c31250d63f5139d89a09ef53c6079d8e9286823e7edd3e4710bef3e4ddb9db581f69b250b7228ec49d6de178227457d87f837671f322689db78f09dd9111f97103f22a07e4f6749407bdc9128a2286fe33d9d0b07)
(br 112
(k 5 6 0x1c443c0733c04145bb1cde0e4795c896b010b)
(br 98
(k 7 11 0x16010160f124191fe973b0d00e162a13a0f3e20380a0342418dfe18f8e9e74349d0784d1b38838a9a96a068f81b3a4d8081ec989a5ee0e9b05e070da0f3eb3f1ee3f207dfa4138a9fd81b2f0205e16022a9341d171c3b0eebdc25a10455fd4d117c74e26ebdd433e6dea128160583f29c6a40a8d8ae5fd4d0045f3d1285de3151d0f16f)
(k 7 11 0x1bd41e213adea0f1e3993889b4f9374d06d54b71382741783c76f2e1392e011ddbcf983d4d0f4943c4749d03abe20262bc7cfcec7b8fc80580c98162a8a138160505c3b9e03021b45f19f322b7a80b8fa96fbb))))
(br 99
(k 7 10 0x4cceb5adc1c06a4954942ceb8aa8e2a87b876bb7e6538ff49929c3b6e925501d6fa95d9727552099c4311c6fcc070fd4957092de264ba26715905055c701038662a838a8c81fa592493a421a220ba55074704d55070f7b9)
(br 165
(k 7 9 0x1a3b521026a0d895d049331d5f10aa0e320455c57490229fa0e82ebcc5503c53f492aee2038550733195f0747a2ca043d6fbb05e257e50044e03d3f4d43b54b7ae8880757138a9496f15cc35915d242f95d9d3313)
(k 7 11 0x9a550649f36db780a36e5c021703767288a3feb9e7cc4d0f16db78452f102d260444178b886407493305fca02c06040280e320085c088827db0399826f45b4445702a681dbfe93d4d292078908e8ba0ddb6495d174110f11b90a38922644484bb4e7a54974b2128761a4d82f05240280802ba1b6c74eb20ba3bd65493677b692178a7cc0713a8e4a1e2a92111e36f13)))))
(br 167
(br 134
(k 7 11 0x4d84508a76be0fbb509ca213af9b24a0a1a19cde0be6d4e17a047ced417818130310b3813376f391f108a9bb507c4c34513e66c2c09026bed360dc135d09d73959010b22c80966ce47b7c894a03348ea056dc715d93010c67f611697a4e9811bedbd9c350071602c4c0642df362207ecc1b22dc564188d86d11715d0023671030902408af83ec0d91032ff07)
(br 188
(k 6 9 0x1383c4ece60f883e2ce19831c467c7c406741c2c8b8038913d5bcb3821641f16f9d00e233202165c97e40901b4801af868036901a105)
(br 98
(k 7 12 0xfe3da17f87e85f44f4ec9662ff2f5073301325fe1fa66b509ee2f8bd9076701f117e381f57f1b507019d01f51f4429d13abe1ee27bf4ec82f3322604bcd9c1c3e978fe4b21fc81c1b592f3010b0b20192823b788f9cc8680f9acd808aa408a50f9bffda8bd57d454ec8254cc597ad7983812009bc0da437af8de1a00cd4d25901a105)
(k 7 11 0x17f97983998ce378bfc067401868d202378060e5ea33d520e5e60a05fe71073301f107671bc5fe033a04382de3b0bcc6fc1672dc5933979808580e03bff81a01a10506700dbce83b0bcd4e5967c10bba11025e5e75fa1f714217979ac87c6dc042c378de1a01a1052f95d))))
(br 151
(k 7 11 0xedb5037476739c509acf3a134769ce2b38580f1f5054e085b14fd4e4ec009d9d4268c101c5670cf01033ac186280819dc080bcee7dc1670b0623ea314fd4e4edbeec00b58765e62e9d406ee00c042ee401e746f4085b38670d0342f3539a40c060c038359d24178cd8178a385a6c1b5f6719d0611dbe6c071bcbc42c7cfc47999c3e7e3589439c5013b11)
(br 139
(br 165
(k 7 10 0x6cc7394c761acc48c731cfcf94b215c4574bc4c09954ba8e4484c6c8c008340fb05d4f183a13095cb4e00a0cce7f78e0628ad491245bcc360f964891783f385ebad64d8cf3a0f154fc449d3989f0f00858029d075771)
(k 7 13 0x49004018914e6d8f29fbc340c0d02f04014e80216927487f74ec4838160d2f900f3afe202d3a152891f0b4eafa83a48920297c81f490493fd1f1265cbe42cfc449d573bc0e4046f07e90025ff873624aa41f008019b0170f11f345970958207d141c03a280c5f49ca5dc30bc567))
(br 187
(k 4 4 0x124ec7c6f2b876471f15)
(k 8 13 0x15c034d2eceb381759099660d6812ffa518a4d2ffb7591f0e304f9c1cd4e2c883f79f4d5f70669b32246a448d487989a22c88f9817fe3b1d38f831e3d38d93eb198b52de3a06761acae1e07988c408cc7574ec549b26c0c2caa57dc35548e82467dea434489825ff6e02cbfe95647ca700684076a705bc0fffaf641d03fc6c791a9245a4340cec2ec66bee9a170274d050b85726998bfd7dc4c133640e9a060638a5fe3ece07d80342009bc51c54b5b1402d14cc0b81573b1549)))))))
(br 139
(br 105
(br 171
(br 166
(k 7 10 0x3d0beae17d5c04252898a551b0747c1c643d0e80ed4cb80e3f2ffc907e7a128be280e03cef47ee5e01c3e5fe1fa03bae0e879b6b6ea78c4c27eaf8de1e61be2996224617f8dcbd06f070ad4948e8ae291bc542917a2f35e3013d03)
(k 7 11 0x362306e0a7703a27c640948064bd4e4df14045b8790277079e8d3031d0740798ee98070519515f03c09a96f5dcfe4136fa0a45a6c3dcc1dc0cff66a09d79e90214afa0e0a44c461a1e2e01826b7649a6073604e95922e08c521fde3a4a0a93f71bf4c4ca454b4c4cd35705db))
(br 167
(k 6 9 0x19205808cf83b8e5805c1d6403e2c7bb7982a13c78d670cbc658c41c0a32c620e16e613a620e1555)
(br 165
(k 8 12 0x2aed8f87594e5af8be1b1f98be398fd982f9fb94f0d543cc4e97b4c4fb0086f3a270fac8d3c31baa87f2db36d42c70d9787f214ede9e589996460f8bcae1480b296f301657290fd136029d139781ab7899f981fefb34f130ca50f2dce30885f78cd8f945b98360d9782205e4e385e595799489e5b881294ce80113867d612a7d9e852eb09d9f79f4fb7134c08ce801070f6d0a4cc744caa0581796270f4c7699fe83d0b8b01ef03)
(br 162
(k 6 11 0x5704a0e52007a61fcd7de87f201929495e02f2f901bd0de06d7a606e2e9e2af0cf2c0d07433ebd30329e3034cb018388898372955)
(k 8 11 0x1f80113deb174c13005c4db6f00a02004bd640f73880735036f290029fa1c4fc13dba932c03e2897a4bd9c3bed81c020ee5f233c306c5929975f30b2253f1dc04efdbe936cdb3ff1b6b2129f8f82905078e38a02d7a736099961f38d8a02e20bfa46ade3bcaa021f802266db2ccd0171592a43516a35ef1fcdb88ef35036f2907ee20c5cb3f7101e386daa72dc40652098c713cb00cc11fe58520dc4f1405bcc3fd5780cde0112e9ee81071c35f93fcbe92f670b)))))
(br 145
(br 103
(k 7 10 0x1a600f296f6ff18e1ecf360110978c4ca5bc45a46042974a65bc1297c8bccccd5128cdcb09cf88b38582072d56fc4ae07b3c185e9780936339be44304a72cc7154a406ec01ca72c442c2c949ac63e59be4465c398f87761b25396221e03c6f3553f96523787c29cb8f96b0078d1894cc83e34d5cc729cbc33315)
(k 6 8 0x465a3303f3602282ce1615e04454888222160a6043cb45cd301f673303dbe6c0fb38582933152de4d8a4cc4c0f829cb1d3373074d3910a41a6b6f07d7a29330f155f1))
(br 120
(k 7 10 0x1bc2e251be64d6e60b9f82e6f088171f07e3c1f8fa8899cd012ff2d08db7128185c296b03e07c1e64bfcb6748b03a1303054e09681c8b783a220423e7e28ef4395708d576b072ddc6811927fe07f8e353d7046489822571f3f2d2ff0b)
(br 110
(br 154
(k 6 9 0x2903fb2ce0aa52623205214e989f597a290f9d07c0fb8cd9f80740ca44ca50a40c3c343f31187c3787c559fb6b1ca55270fe1813a52aceb881302dbc4e18954310f9d290315)
(k 8 13 0x2ae226099540ce7264078b73899190598e281518a02167731bb810260611af88824997c4c7e238ab881f9898e82a8aaf8420431e7928e62b25544c6289af505c4209e813557101e2a03c542c04ca75c299b011d039f15e3e274d7ce57957140fc795e2792e21681fbce09e48e21dc503916f0059f9020e5abe033163540838467e3e0982ccd8794a0a6184c2c7c139cc7c37cfa3d44c1c1f0d6de1f0f4e8ab88130aa44f4098566c3def1d0311))
(k 8 11 0x629cc582e8a05a1fa8a01c4e8b8b22336bd413338657471c50067a1d38dd826712bc0e7dbc2d0285a7702aedc80f1f01ede39998e804d05a63a1f33c32bd58a058058b96034268e5ca0ae9185cf2a080889956d4994e8093818ba2a9757c9ff3fe97c0bdaf4502ae0fe59b3e408388e59ce00b2d03760f9961f0b04c6b3a220aabe2a89ce87c890b22f1f14fb04dce291543cf1f2ccf0c07ce93666b93986619de8476187836f289ce888397ab977277115)))))
(br 127
(br 165
(br 154
(k 7 12 0x34c7693a32bf666095c574915c647c13e66c645f00ebe4e07e589247fa472c7d5d442bb3873530e6d6ae76275ac9d2f901d5c0eb7de878681f0d0beed627daf04cb07572743887d64d70c0a70ff658e8fe83a3e060f83a061a1b3de0e324a0c44ab74f904bb257072729)
(k 7 11 0x6b1f10a53ef1fe28a7d8ee4e288a40473e98aea24486c884a6b628521624849edb328851179d807530f0d9126da61b2880ec747f40c320583d5ca49d0821dbd0f0d9f6f03eeee0d97dc06160f8ae461de0429b7270fb9))
(br 145
(k 7 10 0x78de0d690a20294b78055114b3802e5dc81e5fe1cc9cd61ac7704cf4e6c0bee1d1f707b7948580144e669f6f074344c19e986f5f5101306a3a9e292de520cd7c19afae8ee9103dbc0fb8e99a7886a0966af1f3b)
(br 120
(k 6 11 0xd7c35a414161ac6c3d3983ee3abe1d83f53b1f71f0be260d8050d5f4103ad602b483a0b1f7039f6f075aca48f8340682e98bc358282dcc056907433805441a8202f2c4db71f1f72ff)
(k 8 12 0x286a44510be1a51bb0136f132d7c3441519f6f0a2821fb934c28c780fe8194803ed028657e7dbc290a42c33a480744c0c7d40a533a01b24032919331a6cf032883bd31f00a5232ce2ce052e226078f7607944032914427220840ca20194cfb78084e898181a40c3cece705016ee041a442261d80ad206be1d8fb7834e48cb0329191cc34ec8283f200dac7dc3cec04daca40f94988d20a0fa8c401b59d81f6b290f9d330d25))))
(br 151
(br 120
(k 7 11 0x581a3fa2a84a55975f1d0d21685808be1685838885567002ee9d17c2cb403834b4c716aa80641d3d4010d06cfcb45c4c47ad4550107154012d7700217cf41cb42c0ceb1362d7700e7f3a57ae87e81fdb9742c39f39757c0ed7dcba171ad64c8167a73111f2ff)
(k 7 12 0x5b8172d7702e5a1638e28a202ceaa33ede6283a1605816349cc5c0851716f1105b6e16e685a4d77144bd1c864b42ee44d8df02cb4975f0701e079d0d1d03013019bfc0309ef838fca4bee20985c01e395e7ee376388778e85c3c344d8782c7100cd401b8e3ce808cd1900e6c031483aed9b0f02d1d030b05ce217c745794b8b780371c79d071125))
(br 111
(br 171
(br 165
(k 4 7 0xb913a0f05e388f0b811d83)
(k 8 12 0x690cd1daf3497cdc95e60c19a6042045c1d1fa81e627aacd7cf4bfc2c4881e62ade075c1d8f999baf5e2e0dc5cafac082803f4d4f6f43da41ede82f53bdeb175c2f42c11053d5f2ff01091a423c141e1a11a7a05813783a0c0909ee120e0ed96226f18e9ee3b090daf1d25049a6c14814e83b486f0d02c1f704d7f49426bc740b03b6e01e7d41fe813d09170d65b9e91b1e0e03805dc3b17b36020a15ea43da326d1a021167fe3a2767d408c59ff9e8576b8d070b2ff4ff))
(br 179
(br 120
(k 5 7 0x1e8b9264eb4897695f274d22faa86d0b1f7110250504a1a6f9d69091d)
(k 8 12 0x16a0ee22751eef052cf8fb84e74bdc41d02d3a2e5a837e98fe87b16d21e89fbc2700fd05696f34caf6f9d13710733c9f26fbc3eee235c4c0b8987ddc4bc3783a1b3a0f43dd7cf06b4247ab7b882b4808480ad989d8f008364cb32cd7c550f7bf3c4407578480d9d2bc9ea1069ee821b260540d0acfda4c7f6a432e7c7a419a63c0f3b0dcf331d27417858fa8aaef27da414088262c65f7822ab2e0d3d6de3499ce8393a0bc7f43b1387c1f79dcfa9157125))
(k 6 9 0x3486816179a5c4971c71c1a73d7c340424711500e51a0d66be1f711a437f7e29de0d07bdebe223a4a39ccf8b690110b1d1f74ff)))
(k 7 12 0x2d0b494459cc570b2d02c7dd44247493004248d05a3a1233294449402c0bb32d094ff170333f3d301f11810bccd9c511495e2971423de3ede0a6bc292f0c5cc270fcc3ea639ffe584e0de5ac8b2af6f69090aa2add9485140f7e28aa4f8267b96223a9a662955d5448caf0a4bc2969011b70b1f709010110d812525f3a13e66c0e1466c65c48079d13292f33157119)))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, false), (143, false), (136, false), (119, false), (133, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x30000140000000000000000000000000000000, 0x24bf9be00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, true), (137, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1030020100040000000000000000000000000000, 0x249609e48000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3.result

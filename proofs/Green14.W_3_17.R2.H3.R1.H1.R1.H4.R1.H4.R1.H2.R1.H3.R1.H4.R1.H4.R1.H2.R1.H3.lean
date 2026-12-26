import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 44808 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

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
-- names the most common cells. The last 11 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x40a2d0f8580df10e0741a28000f41dfd117804208040881c28127d401e40905c3414e80c005b0fc0e081ff0981b902c22753b202280c9c9e2f60d3518ce67cb79e8db09a310aef7985d3ae24e0981eee7dbac48321a279eaf717339ac277eb71bacd1d07d2ed2339f06c0d66120aaed0ead4c83d160e04a6922369d2c771b846e29203082ac1199e1942a5693cb0300d9b0b63173b41702d72b11908830a347ce025124d0233caf5a2426fb5db2bf282f17c7a57085483c1795906b02317542c02f10c8e9428a246a2b229a8b2b2483259e3b33188724b6a9396cd33727cec4c58980faa04395d1e54471dc7eac32904e8524c17174a35d97d668429b14b47053134f6a74d2e514864db2cc6925b9c55ea53f2d14475619bd56a8

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 117 i then Nat.add i (Nat.mul 11 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 117 (indexOf a) then 12 else 8)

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
    trail [3, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

private lemma addFixed {c : ℕ → Bool} {p : ℕ} {b : Bool} {xs : List (ℕ × Bool)}
    (hp : c p = b) (hs : prescribed c xs) : prescribed c ((p, b) :: xs) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hs q h

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0xa0000300000010000000000000000000000000, 0x2000000002042002002080082082002082080000000000000) :=
  (br 181
(br 112
(br 99
(k 6 9 0x25fd7930a69408d2d2f262fbd8a92e0048d56261040c164a118ae2bc480246fe602c3cbe4230e42c843402c34bcc325b7121adeab614d)
(br 123
(k 6 10 0x5ab9a817bb5f4a00b691f9af8b250118d3863fe016ae4a6b5f4a0726a5ee0ce9cbea19a28663f35e08c6a022b87a9fdee2fa4004e42c4e06acc1632435976f015763)
(k 8 14 0x17754f12a2e0a02f397af01db8a354ac7af8a82a2ea789e42a6828aa035343a319482e8a087b0bac5c145f1510a2eb278b82bccf616ea6d5f153f05d1ffa509c7e061b54d4b8293d745c1ce94737b419667ebe2a0e0a955060418da6941187a84d3789f2c6f60171fabf1f5a08d64630f502c46ead22a05c072a4ac780583536d40fbe589d24466d7b050547511eb21448c5f0b758fd29c237501bf0d7c56d5d2d3635e291d6553cdc04e0352994fab)))
(br 148
(k 8 14 0xdc40e4994fc3dc2b55d7d281904a976481859e8ab3f1b1575e0321722173f02e553dac7d0ae7a1e02e7e3681aacf436d6b915956340c34a1f12190ba0320be8a54955036be1e1696159a22b0069a1ee6a1b84d371d9505d7a22b0745702ba26b143a038a3071d15c08ca3ea3946da6ef60a058060b4921c11c0d7c2c0b3197d4c4700c1692b2e617206da260344d85350329217bbfa94fd546d0161da070da315)
(br 94
(k 8 12 0x3a6941b9e9563600e5455baa2a7b5857211baab4a1b9e86c3d4870783f86b0908521b1908e024e9615cac3d19465395295908c926cb8db783586404f425406bd7c14bfa5744574103d401dd0be2fdcacd68754d165eda42cdaa94a62e70c52958f4f370047e0038b272a4995a0d1c501593f704f7534a4a3083ce378e28d36a8614f9c53c51bc47fd0bac7d423519fbf38f58a76a02f6363080157632b15)
(br 175
(k 7 11 0x571505715c3af0c357157b0969e055d01d0babd983ee2327057afc3076546a021722a83af0feb9157b4ac082a014b915352f713cb915af055672ba206174bac7a258020d6f5b0a6942697b8860ed31404a42b868ae516f1448dec546c41a796c35a5ab)
(br 184
(br 76
(k 8 14 0x2bc057b104a4e42f8adc863391042c52ba0b9059b2a0bc43c437f700272b94fd01e3ee00a1801395ca7ea7b8b90f02c84009cae53f644508fb90c0c9cae53f45d09704379cb19163c57ec009cae406e543c2e3405d481766118645d0b014fb0ea16450161f2a005bce4653786f5915b9bb9f302c952eee6cc37dc8e4390950616f63343a172a0608d766f390559a0a8eca8080652bd62382a36ab2e4ac290155f1d95032f70013a93a7e80b27519085d5f02b1d0b256f51)
(br 31
(k 7 11 0x55b7956bd60e9f781b2b06c5c03150b29e2f972b22f938ad78c5053141de5317f2c55ec0e858561b6f02aec18153142e1dea32941c6d56459660e0592806c7b85b1959a82a416682a317446e0a3b2a7399a02c1b14c682017140d3d0329)
(k 7 13 0x5f2d8a128020e1de0824239050ad18c61b314142aa6318540737980fce0a3a528541e0183b43aaa598632b0d97c2cbdc0dd346c08c9d1c13525f42c142af7060087451a6801152f705c2af636ab09c45a7889439630b2b350ac0d85a58c6de104bac411d055d001031720b34270a8020081828eca8970f7dd83620d04411ff01715347a1a6329)))
(k 8 12 0x1661ecbaae022884757010475701071ef002560055d048b1bf6c3dabcace4ba7fe004e43780ab83b18160adc97415955f0af42289056686031128eda1043aae1583b46a207534be0ec2c4859280f89368396f0c808015cb783d0c0d8785b0800af874540b1bd0c5f01db01c3de0160437c595b19c805a083f5f174f06ebe2b72028dc56058514a829180b890f1169605332523cda0280af9560583d2c6b151ef450aca707a581415859271a1b6f5d4f5))))))
(br 205
(br 13
(br 77
(br 99
(k 7 12 0x2f75a9922f716469b1b55f30dd7c40f70008f82918b8188fdaa087c809bbd58133205e0f91eb7f2e8125684696be200c179a76d7abf8229f2be6021e1bc14bea6904cde6d9a2c2135b62a629b24c95f102f19907ad8649e848b822821f3224ab149562b7d81f20286da82e079bb85bc00f383e82109bb28823d097b)
(br 111
(br 83
(k 7 11 0x16ab205f3850f74ed0be61b6b622c53b41f4f968c78fe2f908b5abe21c88a23f08dec77e24c846635eabe6a606f1eb5f3530be60062f0a6d2fbb102f0a6d1eb0f701ebb11f904456a38845c3ebe76b021785ec6018341701c08ad0d00e043f1d76a02f036a0f5b7882e3500c84fa3e035036abe63e703dc0f636d7b)
(k 7 11 0x1ec18b98028e2e02383bd812e36a079c40f9479a94f447409001d15f98117030e401e8b9c1302c0ed47408d7dc138eb1bd6140be7d11fe4bee05f3b7d8b8f8a25a8b50bae147d4c097b0f70bcc1c8fc87c992be601642315f10bac7ff5f50e47e43e5341f53d141))
(k 7 11 0x41c5e057c13ab2ac91073222282ba120b8911d0b8069cc8ad8180f5588171169bd3580b5907ab0a08299c87ec0e222d899595313ab164b10f50c444086c43d57cdd3c2440d6c3591e13a223dbec7c5c1aeca6905e1ea1ef5f6207ac78d7657b373d)))
(br 57
(br 113
(k 7 11 0x285cc1c442b04a545c13302be120dd7cc40c3983862b10621da08c1c06840f0c0acd444348c4dd2a091716401c3af66e40b2d302be121cc1cc40c7401d7805034700c25541b15b040d04fb7f2f2651dcc1e8cc9188835fb90c572458488b7318ae6040c832e40c7c0918846091eb1b13)
(k 8 17 0x636a6d37050dcf40b9e8032b07d041f170390d70b79b8d808d45fb45c06104bc09cdc8cc4942508262061ba984e3ac00e5d702019b8e839032b0bad0411cdcd45f9c1d15e2836392ebc856c50ae040d27688ad299098e81e7d376d054d05623a28130cb28260b6f390da7f2620ac6105540e8b80e04018b9e8c9171b091e47a318659f349c8c6961c9fcc43927d95a17b4d085f231b10f52b8b))
(br 65
(k 8 12 0x16e453c7a018a8361702e03052b02382ac955fc2331150032b15af8302b721e41514298361e13b502537056d0ac378afe188f4790b986560a68822562a16c0c6f2d8985c6cbdc3d11e562b5e6a18d2c1cd69880d0b131410b611ca78962d8bccdeab61234e46c088f83e2e0743dc5101a46621447cbf4504cd0236a3a0b83dc17b5812b055d19aab1b9e82e361286c0bb281701231f0595)
(br 69
(k 7 12 0xa82b006bf6e2e88acd454153d2f710437c304c1fa10c427620fc281318819a8035f0f84f0c5437619ed7804e4474028c6c5053d741d13cb60f7445c5f0321a034741daf501a3afda27c770d7f44540c5b308462f0d4109)
(br 89
(k 7 14 0x3cc0863d25607257d26a2d4540d266639a03d1958630e4743903d1959a8311f3182a04c541b9784e9dfc3331b505e199895f49e70ebc6b1eca8b907308e421016c2634b0a63e05b19895ae81a474045c1d790075b13ab003c8ad8fc8540c20522b60e634109)
(k 8 13 0xbe255956baa604cfe4be05ec4ca591e84922175d8100c82ab0c5866501662ea1626306955937027722c989742ef0903a150902763720ab74c70c1ebc7905c09722bd63af2ab0144382da52d0574ab0eb6a5d2fc0ca8fd826048b9060f4bf02120614c4eac7702474038980d6de4bdc170751ff312085c1bdc86e63875e1b45d56419506b035b1562213018e80522a7e4504133a25de06411709e94f))))))
(br 37
(br 148
(k 8 14 0x4aa6bc895130240e04140980d3c1f0440f108644de406534d44b090305911d1569e05156054d168d81935a78060a3aa61e80a08848380163f247091d05012d67a061f0a65a65048d8b805b5ae4630f8b05a9607849e84201b5a78652d1b5b06c0b28c841516560ae8c15868195551a88885f430341c3e0194904a1bd8d898b919838420a5d8bee6178250dac3f501a737f071443e0b43190315)
(br 112
(k 7 13 0x3986808586c5cc1780d0899b45d166e6122e0a8cc5f6b05c1417cea0aa65b1ac57441ca78d62a0d445091d0591030172704d911d1f71785e0985c048c1405ded7c547c4fab000c7d348c145e918a80b3911c5958045bc5ec5424ad8495b91066ba3f9c89224b880a996809095bd6423450555623334d1b)
(br 76
(br 175
(k 6 10 0xb0220414741c8c8016b4309e093f270429e174e52a09051d91023390504e72b94f04a98b92f0028b09275b01781afdc8461b0915)
(br 171
(k 7 10 0x10805a72fb8580fb93d49dac8e05464bb050a65b7103d3d5ac2d142a8adc80b9103b222e1557ac5fa108e860b21d6bf023a2a1fa83f910d83ad8489e07c1516560f8b816b60129a2d051d39)
(br 172
(br 43
(k 7 12 0x1f48c0087aea4e9fa1cb781f70b17a22460f8cdd81d272168c8407f4e16194fd0fa16de0ae8c841928c2daf9c0b85872de0ae8c0e888462e4e420f8b6173f0e475ad3d416824cc17169e85b049f798e2c029180a4202c4e3ded60750ca12b08c06ed15c422d74ac115b2f)
(k 7 12 0x5ed4843e9180111c12ea4e9fa1cb780b2511c5eec0893a8c843ac129188a09270124e05c9c049f85d3a7e80116e342c61276f1145a42045467e28c2d9a4a158bddb889fa10c68171d2a8432ba34fb016de214f5016de210eb07c565e1da0d81945531e436b63a86c451f156b))
(k 6 9 0xdefe6353902b0ae9c7f342c07c2d746a00a463f2a0b69a36122e0205654193902a793f0046c530a8f8015d2b0ba9))))
(br 166
(k 7 13 0xac0f86c54472b0507c4585974ad8c27d8070ed0d41b8ff0149151903e0a02bb806285fd72951f1ec6c542eb180340859fcba0a562e41ee47d88020d86a4b098d6d3b455a78360577059b5015ec1c048108f5a1805ec4c6c254044c7c1180eb0ed03ac0465240c54458380d56168dad8b92e76d1ec22eb184226a042cba7f052b8f3)
(br 175
(br 22
(k 7 13 0x3f8b9e93c07218a9f84e0640439277f709dba210245764091c8682e064044efee0e432a20847dc393f27d90e43419368551f70103a3ee4e8b22028320541545fc15b981030f44d4a8de3fb51052e52a2a3e1b53eac01965d5d880a92a65a0f8d6b62e48c122a1850c3f27774d1b)
(k 8 12 0x19065bfcb30eb08c0ba18ca88724327e966e605484214327e966e6a259967ce118174319514fb2cc02a9854657ed3fc3910c461901598460b8c84629854653dc2302e15110f8c876a8a48bd735ca54720e846568545505a14fd08dcc04a985d0c3ec0f8122f6a278720aa65b0a14fd01154f707c095312a022a5b5fb2703e0a204140f82b788b8065c6ad3c25968d8791d046723e0aa62ccc2e60493ad83fa18c98c190320c063e1b154ed))
(br 31
(br 208
(k 5 8 0x563e884460f8063a160a0ac2d8c47145520e81859c87d0b1b6a41f5119)
(br 238
(k 5 8 0x2c61110d00b3f0f74a9b6a402a983cb61d03006b6018a807352b01)
(br 253
(k 6 9 0x2043601604051f20403051db51569e07cb46c1a8f80c154c631f78d44f3f04ad81f3f03a32062a45a3c8b3922d8c35052b)
(k 8 12 0x1602d8415856f5cc444a82c844f522d80b139c83e322e07c7de0a3a063980aba0ad74fbc1b16c0c2417950ac366a0203c0d522cc7dc11731cc2dbfc0c81817525da056174673510175203c7dc11731b41e16dfe03c0c0ba95f70640296956c52a6d518d0463903a1632062a87ef0ba3045cd45240e57dce622a907c73110ee3b46a2118e432077602ea40a909bd4415824e41d0503270fb))))
(br 238
(k 5 8 0x250b2ffa54db5202c0b391542a321da028b415091d0300cee0dad8062a28d740b352b01)
(br 208
(k 5 6 0x2b08c7ef0b0505616c6238faa90f6fb1a16721f42c3985d48431d07d3ec1f495119)
(br 253
(k 6 10 0x4405bb84e2f52032633f06494740fbe80521271708c27de685cffcbb0bbd510e319658b85a829684e123a060720e220ac7f342b0f8b8551c8a60a5a090301)
(k 7 11 0x598320202ea419058080ba906416031e6bee0ac04030326a3f58580afb8598e818e602dfe922f444058e81853dd2a80dd80ba932c04a18e818dead02d2c191ca1809395202ea4bb4598fb9cc730b6ff087467351059a7e8b8740c430653f4e6a2921e45616599460f0b5f72cc0f3985b7fc680e8185acccd1111cf2ab02cae8eec05d48426f51032cb1700a5a091d03270fb))))))))))
(br 25
(br 117
(k 8 12 0x22dcc1c5515132f2ab1d1107b810522c155151c16442682801230700097a4e19543ded92c7464548f14e167209d348b110683ad818bf2631cc188087fc741c8f0718111dfe474140c01d6d346c5ca908caaa207bc0c27a91ad453d4a94f9846a2e2027c3a9288b71e6d6175954460a632f0b21639b58591efb921c361f3209c5b0b6116d8c050daac15279343dc440d918727f90e43b42c632f0d3141)
(br 137
(k 5 10 0xaba400559db1d4c6042c9bd7da8f23f606da718a883117011de94f)
(br 57
(k 7 15 0xa63e379ba696a6d1447f2f3481a6d3125096476588e729a1a53211c7a68e9540c1f11c0c06f6ac51f54d319281b97958417307a32046f9a558311c72108061606e3ea9afe5e318061bc78578a9a63860a08f9fc32a9b8969f4c8b9e80197aa85e28cbc2c54d394d14008eb0c07a3316315)
(k 8 12 0x45f4820f4839035d87482f3229e0a807c8fa8da5c2a0764418dac094e492292e63d205555353cfc3dc318a807e4c41f90f5071b95825cc41cac7d41887a93e52ec7161047ec4107042626502305daba4c5d401762636a58f4ac9b9725ccf8019bdc978539bd8810d883ac8730774ba98e180d612642c2abaa2837510640ee40ec885ce453a2ec41f9269d362b20ded5d2ea97313f4faf))))
(br 112
(br 162
(k 6 10 0x1f53db18242fc78a82a0cd2c5dc92d1b00869c4ebac26b4114eb15917dd4dd3c0917ede2811bbd8252317992441092d05)
(k 8 11 0x821a1d4149f649c80804c3585240d9424b99b300a92021e04482a200c260a649c80918fb8027d0e4cc00e652401cc99878c27d215c8221c9254441012373020dea89cc040d00a92b90f9900a7d0f507908e60357f0d3ffd702f10d0d4063fc0d0d406452572c213cdc4907d743e969b8291978a208c72a22e1577a6b04639bd9151156721c91b98882d048473da0a6b0b766130725ce40c4a856221d607c3ac0c028f85b2d1b1313c1b2d06c241b8120b232a35170127))
(br 148
(br 172
(k 8 14 0x127225846a4d38b4479fcbe8290887631fc7f43bd2f0143a3f8058da73ee687346161cc16fde3982f2c439781f7877304b4616116a62632aa8ab0eda30ca1da092f923df45f31b9a1a7f81fd18588b168210eda32a8f58121982704c65f219bea18c6e71e20f873030b85f420b156e609437ef02cab2acd52a2084a187f29739bd03f3f97b2acb405950065e24709cb10e5e0bf342c22d180afa8621b99f7c8b5822024450c0a97e5fc340487c44e4219f7341ba30b19)
(br 187
(k 7 12 0x6ba72c8dc0a87bc08baa614dd4ba3f604825d3d78fa87ee2c04a98123eb2e012bb221ac254cb102745022ed78120736812bb223ea1ad3c2f98ba1f322136a2e8fd968106c63412369708ad69fd20ca5a7a55154571a54a583d1b097b)
(br 247
(k 6 10 0x1525c9cc160942c640c2547286210cd4b0804a188433520562cca058481dd803177b980b0d5f71cc35dc8240eec04869cc6b0c818769781dc9eec306a1430c8a1b94a97956037313)
(k 8 11 0x3ee16e62ac565e05484952f02ee604e685a08684110864e4209cb9d486a0c81cb602b9969a2120607dd6c091515603736ff003735b006862a1da2604a867305b1a02d1c129ee05afb8758187251a09cc73210cd483230b989cf982b110ac0e732f06e0a0e6aa5a5d60cc180ca7e96e44245c838e40b19bb0095f0503464bc0c192e52a4acff97295e72e52adda5e0246d5603731349))))
(br 94
(k 7 13 0x4f1eb17404a7f92c7d44fb50f9db12a379209ffb6c9b5009a71f58b324b4319fc87d417cc883d1ef3a8fae4cbd788b4b8481235b2c3f627fda942025d1c8d96a9832af8b246b5a86e0239531b4b85e6c929a7f482e684935e2a2084c78c6550486e7a0247a1bb24a7d2bf2d1b7b)
(br 31
(br 175
(k 6 10 0x20402c086ed45c012e3569e064b46c0f9682a99561b5b23c540500c36b60140c3e0f4b46c5c01ead3c748f1591)
(br 166
(k 7 10 0x168b61ee1f158069687a91e2a1bee4fe0e6e1a86abee05d487103bfbb65cc15c181c05de9dcfc3584370350149151906e2b250241c090b41202168243b40c07e0c21c32d2e82504141f8b4ba16016e6428e0963)
(br 171
(k 5 8 0xb48305cfc12321e824e40754c1f3705e0c0da983e6ebd65a0905)
(br 172
(k 7 11 0x5e816e208c2c1a3a4a0d8ac3e2e058e41f1925d027b633f00b3fa3398da958d1540fcbc42e8ce692398239a0ed1dd84b21379387d8c605de8850b3907f461f190ed0742e09c5dfbc2c5bc2c42c60122e4e0e86fc117435483a2b8d390024e0891976177a0fe8c7f1f1991)
(k 7 11 0x12a6101ec61602ebee3f6100f7ae622012161ee1386f271fcde095eb0fe7f6094fb0bb13684f2b5239856ba0f974fbc3d8b84837179505c3e13959a81fc107c09a1398566a0ebf607f342b06afd63e2e9ee0d68c391113c5a09016543735179101)))))
(br 175
(k 5 9 0x1569e2560414811e84aa7c086ed45c026ad3c0a064b46d4c27d586d6c8f15)
(br 28
(k 6 10 0xb0acd405015741200882172b520c8821230ca85e9f8d8635d2b19b7a82161a0af047e055251c5fb90ac8e091102b830ed250ba162111a5505cc470825a090535801151903)
(br 70
(k 6 9 0x34143230ad92a0b016c21aee022e6561f0140c0417414c6561f0382305054640c3b4b9174120a6341)
(br 64
(k 6 10 0x296cbc57a02c34bd517700c151b80b5815c1e68069b8ae0c941bd587c5782070b52e0d030ed0dc4ad4811c1736b174120a6341)
(br 52
(k 7 12 0x52d97887da107de8164a82c3405dea8bb80682864b65e21821742731fc2b0b0dbd00f4623888320602254161a174c21695a9775fb054150101295a91826ea2ee06c4406b6d6057079a01a6e2b832507c5782070a72e0d030ed084152e41cdc39ec8254f7707c0911c16b174120a6341)
(k 7 13 0x95b2f10b65a95bd02c95048697aa2ee02a6e2b8f1676c3a878b202f4a4a980486bb83de06a18080d354a87f0d3fbd6ed11d2a009778f66f02bb972564ba051e2a06cb51eb6bee1fc7f1a85d480b08deb987f37158680d0103c35fb05415010093f9a90dd45dc5cd082d6dac01a6e2b8325037561f15e081c2d14e5c1a061da054b9073711c1b0b6b0b4120a6341)))))))))))))
(br 217
(br 13
(br 175
(br 203
(k 8 14 0x4f0a9731618434220780f38b91502b68532da7836988263c540ae2b9cc5271342ada0a5983b404d0f39b4210879cda1b454bdc895dd3ec81dbc20295436440da3f2be2a1cb9c156d05810302540d34138196e881bce0a3e2595445998e42410a787222aba68286bb1258454f1748a9a0a9da23c141245972092e744e29f6208c4e1296d2f205b22afa50095283812b179910b46b09534fab)
(br 143
(k 7 12 0x10e9e0691f9e904ed3268a1ef090f6041c04bc89e57a4c241eac00d6a9450c8968cd17dc472cab0048edd9389788117f2a4079c1d346c006241c720bc1c2f038126639d90f94082bb48384ed639a703)
(br 113
(k 6 11 0x22ed54b5e5c8daaef60bd54093d22d264d0dae63108c2423958fd105ee6315ca56040c031f0016f4197b802520258b5a05932e4123124542b11eb7b1b)
(k 8 13 0x175b7aac6cab4f2bc049541de42d1b02b83d7da85f9cd0570f515cbc6441cb6acab2aebc1b06b2d3d0315f6a1b57e41c95c348a0e5b572201ed42f91ac60e5b029ee0e302af001369e8186c3ef03d5c896803e47e407dbab2d0ae0f5e01e44e3036a0186fa4bbe940db8aac285c40d83051f081070e412f27a1b4b4090028f290779072f23e0a558a414bc828b1e702bd4d883d596800d4b341c0a123726578712d81a577))))
(br 166
(br 163
(k 7 12 0x18a1a520ba042e63fe0a1a522781444bb40d014443e0155d8f340d0547c2b36b1e086b4f15c1f5d1ec7b6fb03e6e58e8f39b4b4149408c2684217321c7f1080a461a524389f6428e182d27de07dea5fb4095f90353ec8918dc431bd80d054d1ff5ff0d2371b034aa0b79cdc16c4050b46c3c056d5707)
(br 213
(k 7 10 0x148237acd03e221c444d487088a41c0f859b7046e8fe6d48166d01e8c2210a0a168d8f8360143cdc81a507290d00a5a31b6a8c0f97684779aab83888077f05eb935283c294c483cb880f557073d01d3c12a6e6fb3c8fc185a957111c3757070525)
(br 143
(k 5 8 0x1c52038181b4d1b98c5da0ae021a935fe24637307110312e95c580607a525)
(br 123
(k 6 10 0x4470955e2452d780da10ff1762f66e01c3706eae9a4af626ae829843100e1da7f308abb197647bf84a2e88a7d84a11608466b85868aec7421ba635e5da5bd)
(k 7 12 0xe5203928a6790d835a19b496ac0324aae669486838768323a4a9af07a30109483d9096ac3e278180d6bec4f6299ec14b5160b6c52a9e6e558790d6eba4319b9e6445f1b484e3020e0538f5c89e9683d9140da8121b9af481d297786e0bef61febc637b37036041e8c1f05d686071b290730701dabe89a77f72f57dc5f0fec8aa1b464252a310d0315)))))
(br 112
(br 178
(br 247
(k 6 10 0x3e2bc5094151fc104aee85088e839a142805293503f3da39cd0301789fc34a51c2f818449c11610ae36f25fcfd41b0f37436cc1588847373146ca41508c7c0ca96d0107)
(br 220
(k 6 10 0xe220392805256f107c2211c1db4470d03f820de594b920ad680ed8392f87c0c1a03da427c90103f9a250b2f115c030893806174205b040b250a901b1074f)
(br 229
(k 7 12 0x3b082c0f8680dfcc07cb42b4d2ed1841dfc07150220e2504411046baca52f30702c967d41f702c944f8083afa877801cd5843c429490b82250b00f0741036de52020683f50107032f1039a56d3240db08783647210a566ae1a07f041b38c6d3f5af70347eadda0e03b6044045f0885d08be250541501074f)
(br 238
(k 7 13 0x9534ac3dd3ec1e15d282b2503b6807610880a4a01d8401bfaf8da22015fc967d4088fb8239a0150494010053ec03a51267ea1e0ebea1de0f8520e3040daf90b1d034c901950665f210b48df934a0148687c9a4bcc6c63090f2f1066098b376940ae7ea0e020d150cc0f691ec9b9237b606dc1416302a06be477b34063e0e8125da220bf27ea020f42018117f30ac7e841c94b4f)
(k 7 13 0x3751c6e9c8421ac2128580e5f08811cd2941cbccda015fc94088380a4ade2047343f50447ac00d3cf8380b2b255f50ef22c0181e469462e6b04933d838d81a15c1c04576c01d848e1a01e0e8206dbca4041058c3f82cd12859788112700e221f3058c04118f58c65e66d0ba10a11112a0816069768182a4b1841501b1074f)))))
(br 172
(k 7 12 0x1112918230508d3c395c88f25cc1cb78a5c97f17a9650d4908deb335c846f094863c5bb43a9080afe015fe3cd3ec0e53f4be59220e699637b092883534e2f4feed236a58ff52d61600f340b11928e6cd08c164a12c2300e4cf846426f9100472d69ea0940c6b185bc2c25e680cff8250b0082b2ffa7da8411928e8882581035fb27)
(k 7 11 0x2a410e0868581c8685d38e63042c340ba95741013af818035f3180b9803209083ff57013083e2849ea1495472dfeae82161a1f4111f75703ee024e1b4ac09509b5043e17525da2a44100868010d3ff57046570d1f70341186a381ac2b373e5)))
(br 94
(br 211
(k 7 12 0x1e8026257ce9c1f22a0062a1ee0d81b2915d106c159506cb6d53409002965a02684dba204daa98154d528790e83d351e520da3e548b478489e27ed94c0db6da4008de4af98594f06f257c4d721804da5f25b2206cb41b950546129b6c6c264c03d4ae2c7a0d6234202404ca1e362b41c0041d04238381d08068920b685f031d157b)
(br 238
(k 8 12 0x15c1c8e610d548e60a55c018e8c8686e87bd5c34208ab980835808c89c1047bc242aaf525da0e83ae611c321a5201044076100d484e1388c040eec15c3d41b6f2ac3612ca0a86c3a2bb682b2a0a86e97240f7ab836de0064e55431506c11ab0450425a41913a582979558f24b4102bb2a70a4340d3d442a87a81cc5958baa5636f14a6519ae9fc6f29238011b954b0828a01b0441071b09036520f8340c6321c555707411589)
(br 220
(k 8 11 0x3981f7570063a321a0bd43570d0ae2ae6020c89c518a6955ea407dd5c46190d0192f10d01032129505201a550abd4f28a911034a41c938181a13812460603765085213c7444a96d19009a1110734e064e14904108681a380e848881557358e5044303f9ca61c0db78691b090d46dc11a5921a425645f20e2a03120a8129e15d8c20b59f7813961195ef44b08212236917a4eca1ef42518a69443104041cd381ca839016d51)
(br 229
(br 178
(k 6 10 0x1b0060721a70f7ba1ec3d484511f7d029351b14a362b210f8522b8a1480e541343c1c4fdd034023e27908af084aef60e2a824381200b7ab8e9a519a9)
(k 7 12 0xae0e473086aa4230c87301052020a4063fdbb78401a38061151d482a0200807533e610432010d002e6088fbd4b7fab8190d0821a0173612ed01b8e869488606072320a78c9faae1a0207dd5c3353ca0948c693eae4111f70521a7feae00e9464030d8031ef3254c648a87bcbe404268365a1597caff9b68c0f57d02abfea555430ea9e0db295215c97351))
(k 7 10 0xe9cc522189c0c13bbd481493827c557a908c39190255c3404290c2ef520749c0c730680dd8061296cbc40340cd59a0fe0808632b0947ddc110450c25c893ec3ee1a27928ea881f15e2956008fe0852111d056223caa58a520e158522304ec99a3914835394763bd9a72845c7b20f4e0e5f41bc50d0389)))))
(br 211
(br 178
(k 7 13 0x2797b88b2f7148372bb61161e5ee12ca846528a0bdd17028f23f5b63c858f28a159309014be6b114d1f2629464025f02402a6af9ac40902c9afa87787fe02444be8617d0c8f390b0245f2025e25286f6c17e5562864a8772c48919bd565f29e05abfc04858795c08c7780fb377425a00f5012b8b1625f2d1bd346c1f142066a006c4da0e20e68a20b25053045507157b)
(k 7 12 0x5d82c5d8082ef400dd882233684e2336ec87c84ebf0085415e50741db770213825574115eef850c0c148082c0618ca4060a4bb4048fb9b4d4450c00df654f600ed401b2f3a2cb4949504e3c8592845ac0147dc9422ae07dc447725bbcd5106422eecab41b1571171a6b02dbcae0dcaed84e0c9c8c50101ab8de165a02dacae8a00c9c6308b5806115709a9))
(br 220
(br 178
(k 7 11 0x47d90390ed23d3e68539a8579a06bee128778a103128070a528af371401444d41f5db640c2b88928e83695b18864a668fe0827a15c972521bc043272055bad6bb00c851c413786d05048887b791ec8b5e19255707)
(k 8 11 0x2ec04177a15c012f7d904fcabb8115f850c0c02c9c5084a55ac50e2aac111f7572ed09c1f757e50032a0034aa1c50fbabddd480b2504a160942391b1276f10c0f57d02c864e420740601270137a25012079a16095050dac2080b4163e30412ed43668883a02afc0285bf986534b6197227b418ef255700c6b1fca9cafa50177a3af2db004015eb3363b401950a411d381d2874bc485a1bb51))
(k 7 11 0x16108090b6b00b63e357510bb5ca0376b0b55cbb445450ce500c05a30adf45755512504a1f70a54f9809769450d5c010b0abaf74d285466a41f4283e03041910f968897683e0f819a86d410fe082a63054571c80a0847012f87c0c2a40432ae2210e1e5e6150741e0797c80864a41c870ac2c54b6844053c87c822b0b7f301c6402cfd4863a075f2589)))))))
(br 25
(br 112
(br 101
(k 6 9 0xa5c900616ea375642f8594a11a481ba922098f8fd001035f951162da6c882f05c887687545966450402e44742a41815585203ba4a70f53a82107a5af37b1)
(k 8 10 0xe9af33114262c349b81ee017924b5e574a498a612c9d28332f90cf2407cbd824199d514bdda5346c5ea957c2f819a86d7b158f6291fc10dd0d1f0ad8c1fa9b5ed7cfc10624040bded7c0c2308cbe419abd68af921a0e2a2041c822041c06805059a0acfe4274925637b004a2c9813a2821264af6560066d072a495ec526f1e059640b4703749a3dec948c230024e231f09472162090a480741094d05))
(br 94
(br 178
(k 6 10 0x1927a1b27b58c61ea13cca421b6f06652454a94a4d7f4b0da7e0098a0e524a91414e286818a808bca280791150227de071b09)
(br 168
(k 7 12 0xc5575d8a529049768ae5e2b8240aaec6ca43422a18226a14976806c541e8c07112f2e4fb76e60366a04976888153c8d94a8817883f225f7a43336ec5e8aec97613d49ce9c5f15f9409bbe104ebe1f09c47768a0246f7a3908ca42f190d03)
(k 8 11 0x1e0ee62209d140c054645e1a044e4a319054a54401ee60e28e688851d922a9c0d6cbc42a8aa9ee03ad8ac4401d1cc252155fc120541c862b912f0d03c3e239481e07c7f8aa15c8ec81e15c8869781de807309480e7f1340eae092f07f6b2f04546ae27a905db4627be8224e05237460f4a5f411275fb07dad45dc4f13c3413cdc34a44f0e6ec731cf951c22a193818138f7886944310f6c13b4d08a8db07bcfe5e427034f511d)))
(br 166
(br 76
(k 6 9 0x3ad0a7a2c2531d2825050abd8f2150541654095053c8b2f45f895915b92ac359f798cfc8201d3441150da7e410b8900e826d08d481ef41102be2a5b0309)
(br 31
(br 117
(k 5 7 0x3b80388b598d6c2f818a8116b154145b6341)
(br 102
(k 5 7 0x1e87a9a8b1f57486e3d8f07a37e9156bc2553a5)
(br 82
(br 178
(k 6 9 0x18c15570e2c2630b0420aab82a161ee7e0a83e432529b94ac75e3340dab838280a2f92c8abd80f6102ca80ddd1350c190729)
(k 7 13 0x520543e4290d01c06b65e20077f3a700f6582e60c81c34042b0285412845448b035f740b040fc2d458c0a695bccdd151586de8c603e544290d18d6cbc42901c35dc068c80815031cf64032fbc0b040fc2d458c0ac842c3f570dbd5fb00b4e046f441a1844064a128473544250574f061290fb2095fac2b145fadfddb34e637109705cc15b786c343b4293180d290541))
(k 4 7 0x2a4f45847d682855ec159513c5915b9))))
(br 40
(k 7 13 0x1ec3d42a1e827eda04ee3f8687a854def41f003aa9f86d24344f52ed89e6e1ec7948122a8fa95db02aaafe2a84d68550955decdc3b97b86e3ea787c82b020d86a48297ad91fc340100602da2a32528140382bd90e4387e1aae5299ac17b1123bbf78237a566a529f8580d070294a482a0a9f80557410963)
(br 43
(k 6 11 0xab0d831bd82801a74f0c61fc1c36f4376d98c049bc0e9c3b695bccdd01c3b40340d0dbb7a1960e06022a31814ac4f18ca67f8b5b0d605594584a81a78577b053741)
(br 163
(k 6 11 0x13c0a0d8120b5a8b23c057b4a89f726e5c965160298d24c10341dfb4b92ca2c0286a4df9800b88fb9ba21431f402177e0355c058755095b202cfeed702028681a7f80963007d10905a7)
(br 208
(k 7 10 0x129cd5382024ffc2b550540e042b0adec12c64780a157b4a80afe00c54243439aa41f5fdc10545702159ec0fa8a48258c379b8aa0dd2b798362305bb8fe561a9fe0882bcd0640c94368f782ea40a818f656e62976d1e158295e95249fcdc369c0186d6c28c341c062a318067b052b2f7)
(k 8 11 0xc54043fd4bb895150062a023763d56c04d4bba7f8030115752ee06c256cbdc288321a5b2f137415b91541efe059cc061586a4de82b6d0120f4604888b2d9056041a06021fea43eb583e0531bf78a544a50380a9a090d7702c190fe0e1a4607c0f5201c4406e6014ac2b838a86808025fbd8c52a2015fc1352048ae09070d77a701401a1b76f4028180805010eadba124de958a16b31ad8360082ab23d6101352d666857a90705772f75fb)))))))
(br 211
(br 178
(k 7 11 0x54152f714a5287b9165ee7e27a94a42682caed83cc69c8029fcd391879932ffa04ccae2581484050f4515cde4097cc3d36e06442c1f81e045417ba68d8220f45090094d1b07c0e20e6894140e978809b136ed84657a1157b)
(k 7 10 0x2ec04177a2b9540f0b599cabb0118a02064538a3a4e86060249c3fa70955fb0b0c2124ede014438d4521105c6024fca1cd1100b963f9de864955c01aa8660fb85be823463348c041088d145191848df72bf6508a3232f15e8863a2155c5e849180c8dda886f1471da5e27950ab83213ca8596f57db12aae8a0c976115709a9))
(br 220
(br 178
(k 7 14 0x1bc142b620f1cbdae4028782b8b3345082c65f07444247b5c94a03c3e52c24c7ad341514078744425e411ae69c5c9f787aeb4b9048780b5f03abb09116b0128206c24455e842fdc83f0b0a849153c1bc12f63783a129a0a07a88109591524491b5165353c03ec43d40483bcc580b25a5db)
(k 7 12 0x134e0f0edbb0b3f057bb0105de84e228be5dabb0143032843fdb4a80f7d2aba28de0fc2c32d603aec22ae1352114147a8b026942fdc8de0cd3848359fcd2a2a78371c99b720d8a7d7334584d8835818a514134a1ac7ac01e6d39f654bc423072a921abfcfee4ed60142af631844255e841ec3d4dd1618e4c55afa5db51))
(k 7 12 0x177a07696601e54303022faa31acae0206c44aa08be9f8061f9f42c9409024be40aa28dc459997c8048db5822ae3d746045acaeaa08bea1a88010b02464005058c0e11016fe6192557a92948b2f71bca47952d782af63ca96548b529ece46ea786f5915b900446029c80b6b3314a051eb6e87a2822053182a0a95d64aa0f070989))))))
(br 112
(k 7 13 0x2a0a8082ada01a06ad6040b0444e8b220a3a5b04f5919af8a818084352609d2413231d4d050a8f89f5609226252d0529a0468a33052fcbe64ddc127a4ab24889688a9ab60d2529a2a360d20e36478469a0a018a833693083e720cda41c33638b2b)
(br 76
(br 175
(k 7 11 0x13c3b40f829569e1e4f4790f82c9bb80fc082809108128a9e0397522a6bc82a98025d5153c025140c22a78af3454d791347c1644740069a122d3d0cd1c41c25346d16089078701c05e427034f5b07c3608c3612b90315)
(br 166
(k 6 9 0x5d0141b59025740f82c9bb80388d480711892840e4a00e5a4a06b645807017b5c916ba5603e5e81acdc85f030915)
(br 211
(br 178
(k 6 10 0x9e090bef20f8289a363c811790f82c9bb807e040c14031153d4c1140c1644740043d62cac59328454d1b5b0da7e2917c231f0315)
(k 8 13 0xef0af40755d662280822e28e93a1f280ac0414b78ee283b50c0bbdbb0a1bb21d980f450b3f030245d9c8059faee3b55ec405b582a0884abd0802da95a910c05c68ca4efde0cc9d3f40fc2c11432721052222792ab80233764ef62955083aa99953c75198aa2c76ec0cc9d3f40fd42c864e4216c3a221e92ab842ab88c04b63a8cd163b772213f4431a1da02c3aca93b780b272100a0e84888955c0102c863a08f2e841595bb5fb1dc45c88e86d3f07c0c54bb5b6b51))
(br 220
(k 8 13 0x7180af4114050f94508083b42b8082ef44b7610ecc07afb81e8a167e0605821978c76ab9b4044bb47e00ddabd081f1595a9054770ea68061258ad926014ac33154d023a7bb0455c0ad394dbc24b6bf6004bd2b0ea683a1258a856e441d4778151d4d1dc3a122ee8562b6d619a16de3e908866685b5876a881b190485f3f0f27a059377003ec81828030527a9822a682803074f911d23c8b0701534ac0731806be08e547c54176ec3c04aed78076f015b89)
(k 7 10 0xbd573f01d57598050f940c0580405bf98064ddc0b5b07c7e2b520443ff03bd0234655045f4fc318880c164a0d9dc2a14de4742bb195a1a883f0f27a0593770143c8293d4c0053414250841d3e44741f43d40b6f8b2b02c059faa84610f5c2afa8095daf006120db780ad852a31589)))))
(br 166
(br 22
(k 7 12 0x13c051346c0a76c096b1b052361f0593770ae263f134be3d0148f02ec88f7f0dd10fbe040cb900cdd134923dbb2a3e29802f609a68d8a80b14ed8090f00c2d1ba16b0020ec6b622cb9db47b08bac60563c5d4388c11574d052b)
(k 7 11 0x6818a809c546f6c1346ddc058a8151b775fb16e243e4a401eb8ef0d074783e7de2a3207c148d87e4ddc0fd688f550fb150237a072b0507c8722c2cae5d2b6303e0a4f06c0a0d83e0b26ee05ad6633d2786d6c6d00a6d4ae8818016ea491f2a3e099ec6c5422f6d1ec22eb18aa1f052b4ed))
(br 31
(k 6 10 0x3e0a1e80e360f82c980027dee3569e08a9a3a0b4740c0680292522841a3a723e0a1dcb46d4c0380cf27a039e53c1f7ed8b46d6c6d0098f02417440c0c86942063e1b15)
(k 8 12 0x9e204148406544147c04eca720e2900ef21b144523e0b260a4ee3607ce45209c7ddc408f89ef23a0aa6022a204809c98d6c0c8089c0cb68060403008f80497c80aa7262b405346c541243b46c9e0289a360f681073d0120e291b07c164ddc135020a3e2ad3c0e5347c154c0186b754510a781347acaa8a061f05911d03db529d583f271c818023596806cd1ac1c529a36b63697236ab83802b30049c0c011f014d6a98125f32650809059f74d1b158f3)))))))
(br 229
(br 37
(br 148
(br 113
(k 5 10 0x1b40be77137b6d024441c09a18f82f658122226361f8a33f112b)
(k 8 13 0x55a781407c4d34132d1b0aa4b049e80e0a023121e10efcbe263726ee0354aa682bc89e2140c0e0b022ac79bf2fa7811e0c0e040979055300b2551a7806535e44c35658440c16447400e22a38b0903f97b5819e8069e0482202c0639839f792968dad8860b014440144dcc860bd110c16028887a7e09aba0223abd62b9759682822120f0205a920a3e0942c168784c446c5c188d851c2806117f4d050667f318b2b))
(br 76
(br 113
(k 6 9 0x221204426d436e5845ec3dd89d56a7e18a547c5ca5c66455102263039fc495801ca42e0204898160a5dc8cc534b17b1b)
(br 123
(k 5 6 0xa68d807c04d534142e5f43d4a73eb782597198660b5d318b)
(k 8 12 0x6d1b409855f50246d0edbf0d4098501013290f828291fbc80171ab4f04a3f4d023566f2d1b12e04bc9e8130130129077904c7c164ddc4f07d7b4d07e0414009750bed1535e414025e47fc0fde515c53d4c09a8c030592a78222781608a2a6bc87c27cb813cb08a28182c88e804e59e80ba21f13c03c7d424f4110ae5d60e1f058103e9a0161e46652d1b1701101e163f2458b0911223093d01379cb51a78310c4a485094d2c4250f2d1b5b)))
(br 112
(k 7 12 0x5e291282ea2948082ada1ccaf661ccbac18e272c24045c2f8953c111d50213d7c23223a0223a9a09e8a045c140c0463a02d24462e9a0b96828f89f561a8462a00e0c5735050234d1708866059cc5ae95811934b8979304dec54393241acfe65c54976f5908c230587a28961182dfcc915334d02226250beb62098954ddcab24ad80549172d1b)
(br 166
(br 13
(k 6 11 0x9e0282d131b026214a4b46c5d026361f2d052ac131b0993770121adb0160dedd8b0865a1078364fb16b31ad809110f826362a2e98c5d052b)
(k 8 12 0x2d8546c1507af21b7700f1b775fb16d0b121f20d8c83e2e95b183e0981f2d0707d4ddc1b1500cac140f82836050144a9ac0a5a3726ee006d6633d2782d6b1b5b1b4951f04c6c541fb1758c03052b4ed0140500535a683b4b46c050263ef0f1620e09876968dc9bb809110db7a773f0aa13494a8f80253142954d591b1507a0e012d19740b581aac611fdac6d6c1fb1758c03052b8f3))
(br 175
(br 22
(k 7 11 0xaaf66010dd57b315c45051a8080a232202e9f9602888173d05d3c63153f0142a054bbc2b8abde58011ffab807ab809850ddc1e040a80a2e3ee0020a15cb055dd0c7c3d05b01cb3ba7d5832d4c191ad3fc0a5a220554ca544149187fe0480e5286ae19010b92d49611b)
(br 31
(k 6 12 0x1569e00a927fe0293d0c1b0d63d69f1200a4602a1968264ddc028f80d5e514351f4d1693d4c741f07283058103e5a362e278012d1b5b18c11bb8f8017b1b15)
(k 8 14 0x2cc32598663fcb30c8758325986794b30c966198ff0eb5f72cc3b4559182e320147246195fb08c17190ed510e4865ca7e832e6598024fd398c9661f659876875811210850c9fa0cb9a8966194fb084109fce43901230cafda7f82a0a46413ec9fa6a321d60c832bf7c202b308c0507c5c2a32a2921483c46b3052423f87c383e1503e6a0a9f8b8cc48171a828aa150046d00e582a220e02e0b961103810241154c7415e404d4d580abb8685a220283ca12d011b57)))
(br 31
(k 7 12 0xf9e5b60fe03720f10829bca785458892a65a37b65c8741b6e82a42920f4a8fdb084b048b801428f8a8c80fc9be2cacaa0b849c82a072987c5d2b6303e520e8441d85030632b1d02d35491f1705)
(br 178
(k 6 8 0xe444520ae8d1d660de520a631c808e6cb0042a52390ba56c6054a41d0307c5c142c1f1467e2e1519)
(br 82
(k 6 9 0x1e210a4a20280918aa0a81d0305813c8156304414ac148083c6c2c27bc80b0200401cb51c0802362e1519)
(br 106
(k 5 7 0xb303c1a9c89f6b10794a7b8085a5536a54050f0b)
(br 46
(k 8 13 0x78fb82e860ea8c2c598fb83ae63985b7f803470060a165da10e8c1173511c67eb0b0846f02878fb83f771961207828b85315828ea184a1c41c45cd3dc052021e211f70fa420f431423a017306a0a078d8c716161541e3ee014445217144750c018eb980e82879cc2c3ec059fbc1403c142f6c7339054643b5bb402ae219290701a3a08bb9f8324a51832020f170290bdb1c8a2321da9f60554c195ff0b65405d18320b01055cdb4008fb8451b0b0f5fb)
(br 214
(k 8 11 0x3f83c3bc9e0b8641b0bdb157521760436523f829070f016ed017b60657fc29950fdb5457ec649c81666066c41e0cb788779569e198020e298d872052ba101456dac0aac011bdb4f70a2323e9c9561bdb0ed0175202c74077729029070f010f25205d4852796d80afb823010cf081f291dea407012cc0701e1032bfe14ca846daa2bf602a2f30c948381f14834740894bb9f836630c9280902c08ac011b174f7017b63ab24e451190ed9f5)
(k 5 7 0xfa8e4209fa0a02460a8c80a9fc087c6302958290f1b0b))))))))))))
(br 117
(k 7 12 0x1b1705c7ea6148fcf2ab208e824c1da2531b290b80e550e819a839808386c0e83818508fc341d040dc9a5c1b155e694a61400f8eb931b071160544cc0a7bc75a683af680cc08aaa841c10b8fd4c9113454078b0a47fc7b4b80f171f23a220be3af21e434c682ab02e0207ef3264d0d02b8217111ba3)
(br 167
(k 8 14 0x7903a78542a839e837135e4bb465a4838286db78db7f37a98087a0881c15f40e8286d4a1e3cb2c22aa0fc468dffc076c28548251bb815496897b48755070aa0e06e8ddec41dc3ace616037507a1e55dd2f0f5a21f13c7af25294cdc08d18154d531b9f02abc9cd7895157b0de9a1b8a93c79a5db0268e9547dde4570042d1c1123456907f124041c7306c2a689314cfdc03ad123d61e05e3d61b423ea9a3600e351b4d498a80e9e00ed1f531ba531)
(br 137
(k 4 7 0x15e4d499e4365ed0554a1236aa5254f1d)
(br 57
(k 8 13 0xf03e7e4379ba983137a34d0dcaa7a0028617c3ea602c0402f8d42c6a23b9631d18b8163f979a40e9088cc4941472d462f060a3980ea301d6165111c132c1f530a2228f9004a3963a08862c7462e0880e1f0d26e23820883ea6288e82241a3178303a6208969371f514cab1d629873631d01d563e444059883ea602e1651631d2ae58561d5a4dc6d15b1d19f8c61b2b46d69373515)
(k 7 11 0x2fa789e2a8e6976c152982b46096955524298aa289ea514aa636620070b4a0dc4454310ea8d3c27da82b2e15811173703c06d998838fa89e3a2784b4aaa0b93c2b467e00e188ea8cae2c039586239038e817839283f070355a5294632b1535af))))))
(br 175
(k 7 13 0x48e83606e0c832d2ef1103f5b7141e68ab1b038a6bc828e8362e5b1fd7a190281ee1b5fe3f44362a6a0eaac4f0a9f805170aca86d050b8091fa18120207dc263c55fb46d0f4365a3caad3cbbf2c62802c7797c47c1fd8925bd5636a61b60c6a3f054a41b0bc7c15351e052531b2d2ef014a6bc828f29e150a65a2ad4c355b4d1b1fb77)
(br 166
(k 7 12 0x1f05278045ac1f294d1b0523e0a1acf42147ca46c290d99a3e0b26ee036521a1131ad8da088d827291f8f803eb23d9107f44bb72c01852ec1a3f9e9ba1b1135031507c22042222b1e4181f030357a226a0a054447e5d632b)
(br 148
(k 7 11 0x7c069f85c2c2846a3a3f0da38928ea40f9f81a5f0f8ba887a1cc557c2edad7ecc0282a6a1cc572d7c2c03a0a6a1a3e061685b823f09a0a3d0a9a836518abfe80579054fc7ec66cb8651b2d2ef11)
(br 112
(k 8 13 0x112b02a163e0a45411050301672293197c2b0434236220742c17271f513341fc13341fc10220ef0af14d43a06dda34455562b0547cbb4ab30411828b8f822b3238061f0b0ed0221c9a95aac11030541b6b318460a0a948fb76af5811023626a5608d58198aaf86a220619a1a16db02c2923a11f4f5006be157423622028547dc6242b01672294d3180e8281af8560aaf40a3b948d889120746a08c04ff9a5e210d085801ad0460a426f271f0eb)
(br 184
(br 76
(k 6 12 0xa4c6024a419a9e3a1b0194b798eec0b4142a060091d03052e412322ebe2e454151d0b82e6a00c2972291bc2f347c1b06d1c05390841e8a5d017932ef0911)
(br 31
(k 6 10 0x3c82a3e520f874b90361696091706c3e2a320a4df76048684445958f9c815bc8684ae581af817031588866c9cb841c28b9699a01c2a68f828151f084459a85914725d2b63)
(k 7 12 0xaa2a02c7c1264c54451f7a0d851171f02abe4a8f81801a69e434cd02f8c7dfbccd01e42237a0a084343342c4e0613a88cd6ed5c808f8049779e8560b8f82889c83e0f8aaa63a1b4fc062a0fab40b83171902a3e1391616451c974ad8c3f0d87905045dc0d96a5cbbd4c790dad800e58f801271b1529)))
(br 211
(k 8 12 0x268ddd8570749d0c03d0c44fc43af54216194b573661a80dd8189500c249cae0f84ebe7e22d5c8b39002ae009c9699a011f8671608d5a28a3570c8064e137752056e405c9cc7c61e98eecab5f24c44240db2a2cb1479e968138f7f18423e13884ae14a44756b4fb1115423014797a562ffbadda2a8829031e8911c84bc98c019695612be0a8b4230082bba2b455c8f80a9fa2837b58d814b493091189)
(k 8 13 0x23885bd2145c0c034a8a58214e6d4815eeecc50e68121e1606519439b527e0af7a6a0d6f5962e03a1ee00e4ec6ef341f08caf4295005b45f0f8eafd82e1e42c463f96ddd8390b11b7813d76c49c43a321910cd0b6f108768019398f8c650f798eec66bf78fbd7c0f6c40d56168d888f23ed6a2148f2009788198c048540c0272c0c362ebe052ee7e1faacd4448b22c8b4f95eb03f5351d66876803e7d47ad1572954d1f89)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0xa0000300000010000000080000000000000000, 0x2002002000002042002002080082082002002000000000000000) :=
  (br 217
(br 37
(br 113
(br 99
(br 89
(k 5 9 0x11ec8265f2349886100667d91eb19c671c6906435c2598c27efb20e02d9c1f033ef59)
(br 65
(k 6 10 0x651deb42c6b43f40f9bf2f92fd54621bc3f849bd7d43f84807956f7f5050129de06434db0253bf67a44ab78d6d306414264cdb3f9ad08c956f0de8edb096906405475c80d29956559)
(k 8 13 0x154be258f81fdd75fb7880713027bf06917159c763487f4fcfb4550647c0bc1d9c762c9fafc08c219165ac11bf8c5671d84626920a7a014a442178c8aa3de56b0867c5154620e3fa0ea0a6b470d676120ca49e8b23776cd67f21fd985e3de3e002923210ae774051241a012923139302692099d8c4bf550abaf3f21257cdc22b57fc5f6a65faa80a0cf082f08dbfcbef6564f43f188756908ed27a04c0c760ab25581e9)))
(br 95
(k 8 12 0x5f0ceb204da5d4be7e02dd4230904dbcc2f3980404bb898285e97985cc02be763f85e12329fcbe08c4c2404290fe1a2608ed223bf7b38ec11848980d38298755021952381fafe1a0091e1c6759823131d808ce3b2f095907166e24a91c05492f05e070511e052f0d2cc052f5f730d6de256d4056f2f1ac6ba108e553d404a114202e22f271ba0fd2647e5fc02918480a6b951303)
(k 7 10 0xb9076500eea561d8ce03308921b8a00834c20e025944c144728d6afe3488f1eb23247ac03e4d8889691ad957f428e9c1c7ef6a5c9ae3c24234395c581797580aa42cd42125e1a0341c3e7e01a0eb20858c870705290c57a0de020e0a0424707811163d16be060040d04838090103050fd1e8b5f130fd)))
(br 123
(k 7 11 0x23c2f08821071bd0e231d034d23c178683a2267056d7cbca7a81a07319794a6ae86f258be49cad34aa8c41cb79946fad591b0e47b1647e43792650e4061b05b484e6131a581791b4ab47f08cceacc62c1cc020d0ebc80c7fc3f0183f7b185c59f14050bcc20d8d21c0232938a78706d1b7838228730f1a698e5be8cb955254f)
(br 143
(br 101
(k 5 9 0x19dfdc03d919ddc39819fdcee59807641c35938f783b0b61084012713)
(br 89
(k 6 9 0x396cbcb58722cb591407b78c41133b5ec8d8162e8d60f790790f69912e4fe31878fccc822088387de44aec735d87eb123d67107d91b09)
(br 77
(k 7 12 0x7c68657f1e635ac791ac0d2c63224ff22267ada4070ed1120f070fd4b21f903351105002f388a481288b8872050300a460fe1f25e208d09e524ca0fb204c4ae20bc4c1ddc1e5ad1c0523451b)
(k 8 12 0x1949903c7bd641ef79004eec05fde9c1189bb98dd4f428c02265c8899c1c633f004630b3b5d0767a1119c398025f962c483888ad0713d900e26ee3615a7256b18448899c1c612158cec15741fc0c0580bb97c80e0281847b20282416eeb20282c02dd82d32121c8140e9c22809dd6841c25a40883b580600838990711050f3d194116b2fcb20a3ab488d390ca22676b2fcb20a4683c46d3b204c4ae20e376260e0c41e5e1182c7e4314fb3b770053123451b4d))))
(br 203
(k 7 12 0x3f2384be41f69918b5d03fb01a7b3ef130241f44f2ba00506265507f626baa69e15a09c4d3ddd5340884c1308a7ba6ae8c5038180c9c40c3b471430668e0b084c4d4440e606e2189a90843ba265a08af2048277945134f0dd85630180357addc7962bf69a88803710427ea033b9a8c275dd132d5303cdfaa9c628a9a40845818f5d0060e10842270cd3f6f6f209134f9105)
(br 213
(br 53
(br 117
(k 6 9 0xa7903de762607bcec1c2243cfc2607872de0c802735a763eba03c34c7670029a17838623e760bc23013b131b00d0f1f17ae238b1c7d9c359a47c0e17879d8d6185243c1f23133d)
(br 77
(k 6 11 0x5309debea4ff7904c238881ef21e81e1a8694afe8382814b88fc4c142ce25e701452f2e2699f88835ee8e43b431751f112078bc621a521aaa4440cc4863524a18819d32913071b)
(k 7 13 0x2901e520e03ca418838de62676ba0a2a96402acc3876550b076161e7a3c994797f902f130f8fe8020f6a0c41cd3294ff0ec31259502907e719c0e3b790503f0a2c954fc3934c1c52044a427d94838ec15e4fb40c47c94188689862760fb3cfb8651319c2388847012907e707e143b11c293907793f71b)))
(k 7 10 0x1307226767a064d6048983c2b4ec247cf63c10e99bc754b0269fe5504ca41419c14f409bc9486f3d044a4fc3d24975827f98a4829bf10b78f8d96825551e88313032ceb321cbc96acd33c8023fe251c4de679133b0aa4a1d8723fa29133f4f))
(br 223
(k 8 13 0x140c0927f8fec7cf63c27f8f896060500cde6850ce3e1281e28d968098281a785fd07458761d84ae849470ec653a8c848073b5d0ec060483898030501a3226550243e64f417cb25440fa880b510ed19c25071dc4af5824a7d8110727895fb0ba658f53aa243b0119c8501d90530e459080949190d2f05d6de61c8725b8a5c8c62c8709f84244c164fe51c11650dfe9208b2968960798c580f030642ef0f0709991b93)
(k 7 11 0x1f113d0d9f8388f9e83e36ce0bf369e9f84bd84b031fc4ff753f044419489826099a81828f23c826dda0ce0ae3c60925e2793ef3f3d1e4dda0fd4de227e52365a1f83dc176c48077a093a8ce030ed0fd3ec131287dc3b01ddaf5d880b3f0432202d844a137167d34f)))))))
(br 13
(br 125
(br 89
(k 5 7 0x19959ec0e85e0f4a02cc4ac941d1b4623d84838982f8de95ff43d7b3b)
(br 93
(k 7 10 0xbc055211eec1bb9978681bcfb615740d070872f3f9035bcaca40d6127a40af83898af0c7a4acb3034bc1c94078487f6078ea32127da2cf48dc34848fe324de166201792ea69093ed09434848af4af8090693f9910f5858646fc93ed5d3b)
(br 77
(k 6 10 0xbfa025643dc1cf4044dc37853a23aa66a0942c22126221204b68fa83958883422f43105b43ddc40e68c5271772d82207415fd05)
(k 7 12 0x761d9b8751d4b6220ea020f7702d6cecf42d8441c0c81e16ee76ba1e8ac98452c87f6660a0441fc8036205807a4ee14239a81c39749db6829b856132768160163a6e5b3b8536aea681b44c745885237f388212bff5a2099838281bec49400bb81cec13a080b1d01ec4979c059281e313b6d053702b29e70ddb574591b5fd4076286eda5e6358440781f26ee153b093d7b))))
(br 180
(br 166
(k 8 12 0xd8f9040f00a1efe609a420ae6028a432a2164142f9d808379d9e8143c2d748d0a4c2de30a582903150ca3b2c8a842079d9b82ca84382985bc870f13ea13982f4c2085854148c07cd40f9abf9b6c11dd8d544c9739f568c8480dd7cc2dc90f890029768766afd600a825da1fa4216028b3ae17c93e7c051774f248cc40b4160a0ec2d857c15b7a1fb1e370d751cf6af43f4148c5d038a40394edc3805590126ada014eea63719c0e2b3204b52c535a5197f)
(br 175
(k 7 11 0x5eaed421e4a452afcd580c22d4c6c2a3f063b94b560d9dc7c309fa804da5dbb9d819a5032022a066a1e8331ea45c08120a0058f0f290860a2d3908c25dc0903c616fc90c5140f118643f694112fec2421891864541c0853d74aa268429e084fb4109f68426b6a5a169ec6a212981e8d10c88c201150fd051d)
(br 112
(k 7 11 0x6cb27f1c8991f7036c2088d4bd6799890f0fe3ee2281fac2478921394290853e246e93ecbb41ca7ef286e6ea7c4808257ef1484272a246208a7278be76c20dd3fc3753afa93c12ae9da853ecbb46f0149642a2074949ea1890b)
(br 148
(k 6 10 0xe67f0071b01c168c7f329b42a0384b980f8d5fac4554642ca8c5401db482e61a9760f460a4202c142082a1d560181d2d1119090f)
(br 220
(k 8 11 0x39864051bc046f08c15cc2c1cc8c040ebf8cf09768014e48d1c3987f6528a07c240a7233ca02c940b3980b257ef390e646521557ac199ae982b4a014444a3a32a21468e42519448d114148d23764bc49f08e534e9e02460ece4079dde80eb7ca88ca42c774768290ed28ddf4c05bb8785203d1d281fd948387c0504888e8cdd8190100a6adfa2081503350ac830b8a31405113502387eafdf14220a06014449474079480782948c84255475983a35010789)
(k 7 10 0x30838023fb02a0919612ed08c45152127233ca2588ca51951154121182a42820a8fe4214301c090335c589051194b08c1f19090c247896f5eb0728e1fd843c1f703e24841a602522a1c849182a28c540f1f09195fb))))))
(br 92
(br 112
(k 5 7 0x1e08a242f82a893e89398080a1103c049c8c5f044be2792a384b16088210525230b)
(k 8 13 0x1569ed604c5716a507f679e94f4b0163fedd1a67f619d3d4be13238f0522c468592cf4094ae3415b38052c3305b5a7846499b47f60a24a9ea13238f10e0b3fb07f29ea13234d05023c148c8e02be870be9ea162b4e01de419b5d58348897c250b6b02d56074b3d00a47dc3e5e52c6c0bed4cfb407cbca7687f62f30bebae6fb799300e9aa76823b18fd0bf627da9ea99af052d0dad63c84652960264605c5a58d8da099182878932d279b41cc45ad1c4fab55))
(br 136
(k 8 12 0x73192248e02806664f4205905472102212320486f47032ea12ca0428e0a11dd424cc9d0c310dc0afe06abd750927cde624e00dfc0d8397c1d1109190125469698d95495051884e308cc01c993dd866055980a02138443b67611b06d896ff07b122332121e0480a028497a37c498938e60ecfd60fd297f01419029a8529a8ec0ebe2a028d84912370e75d6e509de836520531010f5ca08ddb7489198146c29154723)
(br 70
(br 213
(k 8 12 0x4392a662d5d4dc098785090f3c3aea6893ad2e86a08909bc780e6f50263a224c41cd45f026ea12e25a0a156021c88c4e4c014e4fe468dd761c5d0b4d0240901975093b53014de3c89098164a5a7a1bc9da9a810265a120ec3c0b23884473b6b049ed28763c8130202c7acab2fb533ed21cf20564adea1b9f681137158ffd78263c1317f5bd4210580e127da1e42dc4b4548384c136f514bceab711754a2b1ff4d4f)
(br 224
(br 182
(k 5 9 0x32725cd0a1c18a781b87e8631e46119c8290802819c88c031a2f827230308ebe028715)
(k 8 12 0x3888a206138a239230100f8e012ec1087e9ac9c76842700e7f08d1e8c190648f8c0f29bb064ab2f1ba5da5d83808fbb38235106171098fb8080aafb38c2025e765983f550dd8464ea20cea123052f250dac29926403b3cf68db673f50f2e4035123918a20311c1c04888a59e1c5f04e3413dd0545d091f07eb511fab884c474f5bb234471507010063b1502105005ac746d071300b3221110120488904020ed31fa189))
(br 246
(br 185
(k 6 10 0x370060b6f016d21cbd816bea631655039031325954f4058e8f419ba9b80e85f39b5745d1e80b23378f00c2105b88166a5a0a19c063de1440c8d0e419fac4c977b3b74552b0b4f)
(br 182
(k 7 10 0x358fb0300a39031ff0e4231aacc0c1c670084c9d8ff85b086e01792134a184ecad0dc140c557c0513d061bb8b39660e024f403f5fc6d5d4d1fe3c5b0436a3a5a0a6a220996d0739006a2460e80ccf0e05e422705a113)
(br 190
(k 7 11 0x8070247c0c2d9768120e015c42304a7a9a88c480587819d8160f022232f0641f338e1785f7113ed541e161da01d3d53227e83fc6e3120563cc25fb01c2f8ac780fcb5fb38cbb53d40fb976b2c47072f13f41c9182f8dc4059c1cc3acc195483aa2b308c053ec015448cfec4397acc19892cc742f010fd0e439a12713)
(k 7 11 0xa4c25e17247e32e794bc19118da6102444e42f0f83e1211c557c0414bf8c5721f120e17226020fd4d4440784db4610c952bf60f85b0b61711cac2072f09f725113013b056221322c7c2f16cbe0f0107671f708222350bc1c27670be16760022a060bc53d4ec13838f8995b0725d05210140b0935118908487891781d05004011d6b2713a1))))
(br 168
(k 6 10 0x3a855242827420184eec1cc68062a2586a418b1f07890358fb0d47fc0c0a8d5660687073086fd039a88b988f5d0a814150e634391f3d3b)
(k 8 12 0x11cecbd527310453120985e0bc7dc461da4144c3d08a5094278f3212a084a0483c1e25b40ac843f12399a84173002c9c769a8842ac383c12b7120e09eb60e262794c23a7998553d0293e1c9444638985e760e49c11f1847ca02d097928138252f234c9ee3803c77899788132f59876dd821334387a13829c86a8d0a82a09829091b980848d1c1c1e9a8880f3d1f0a95b07138903)))))
(br 59
(br 213
(k 7 11 0x3690864e4520f844872989070da3a21ca46d39071300551369997c471bc4737daaace61c710da3b120e37a5ea2164a13c2f21a85641f0e528f5b42fd1804ae86c7cbe1e1297cc42c2f508be13430bfc6178ff8fb823a7ac48bc1c04ec0323e12ba0c21326364f0be0a6ea567)
(br 224
(br 177
(k 6 11 0x5d019095904cb46c8b0335096912dfe0e36b61a46c9e0e5be2cac1fd646c348d8febf162a0a9bc5b4a2a8b50f061e707210505f657f1537)
(k 7 13 0x3f898a85e3999a242f9d8724a13432cc298907870e43de099080ed0898e689070cc9665b43981e5312015cc5502a89284f1d1311061710693f521ecdc46d23a7ac48382383c480fb8ffb087dc437ef183f0a5e7601c6c4c04569e8721fa1923f232021120139838de263606642e21b052d0df120adc82f0919590e4c41bc1c6c2f05048780f7a39081e1ef5b0c88e09392703))
(br 195
(k 7 10 0x28c132e61e0a5484b683a0486e8c13c24e554090246cb410b9878885e11a425e1da065840f2f990245207b08210f2f89671b45e17f28b30902b98fe39312ccb90cb481943c9132da2f05590bd661e21843471ef2cc3c44a39c93818b91b308cea12703c8e0993ca86f238d97227093904c5e322548f4a06572b231155f01)
(k 7 13 0x18a86005117305a22863a061b47dc1507dd4a150ed8315421cb6d414744c4f024a121e28d8c71f07dd1223dde2c28178fb81f77320dfa177614a183e3ee1db0604d0c0a83d4adb2953e2533761cd0b8b38265f1043a04c6c7ae21e0557c131d18405dd8054d611ff036c38a3689b8ac9d816390c62caa2a9e82b0ec1862069e1d8ac37084ac3b43716ad8878d13c846d0b1d0525))))
(br 213
(br 48
(k 8 12 0xcd3413bc84197559164ccb403f5a6669a07e41f4ed0763e070ec6f0713d193095d05fb38f8760e08c044e4cb51945f83f38ce07850ca72f3269a00e22649947cc957c93fc076f179935a968d80bb502cb4026e3a25aa612816ba4382ce40f85e0e023787501231309933d0ac0984a98710ec563ffa2af4d04c416f50cc095b0cd4dc4b53c2f96859479e85be736a68b47f40244cf6d417cedff401cd44cb49e0241c767a2bafa5)
(k 8 13 0x3b070c2ce3e0be1c0123131b01c56b38f83e43802467626ba02c3c1cc48390123133d93007d7d6b64d7449d6974438897cdc140f00b0f3b0901e0a6e7b1e046668704f5a3304c3d0eba1990ef607ba838da88909b828052ac392a1e7a1587f41320da80bac041f9c1d83c2850828f5ae44c8f59cbcc98da6809d10debc448881c2609b7a80b1ca76b45c43fe9a9e03cf411e5f2f29e3d1b4dc7f43103cf41892958073b0ec3d073ed09af0bf5e1b03901133db5a5))
(br 77
(k 7 10 0x7ddac32b91ccce1e12cf4277ac8cc14845ccf8cc7a04cce134a3de19eac04a99e8f82233a2c7c0bfe8f507135b20da8378f58384ff674b134be6d20f5e4c88338f844c513c706535110d79226b641931b)
(br 84
(k 5 7 0x8b02f4d05210f40984c5cc92645935a4390332612ca198335b4d051b08c1bb915)
(k 8 13 0x276b009ad8f594c6ee44103e64c91b098b0244d1062f44091997cae855a78727b4a23cf49eba27c2415002d6004242b3e3d64e048cc049fc9c97c9721e118ccc62da40d855342ea6a94bcc6523e7ce9a54f0be41e018a812b67a1280c510744c39033ef0020493818123f9fd8983c587e84d2787e80c84c99729a360253c0e594d29a373e025278e5b1fc54f447a989d741b2642495270e47faed2f846125f21fe654c5c8d8671f090f8bbf))))))))))
(br 93
(br 185
(k 6 8 0x3fb6f02ca9996ba70ca0698f25bd642293dac636f0ee16964e0178abe05806e28591958964d1a62c6c0b4f31)
(br 171
(k 7 12 0xe1290044e2a41e9c0f451ef2bc6f02c3c4ec70ff7a0bec42d74e23f084e1380a2a7b9e8020020f6a4ed7291e9c274509f84557c19598228c48f4c32020def41e8037b2ba6192f0363fb62a491c3703d148e00caa7a84b62a4a54bcc531290d)
(br 177
(k 7 10 0x72296fbb05da021a05f4e228f7dd8720c8481eee1fdd384b5345610765da1fc7d869e80d87b0856150046c371402423310d2f0565497c8fec34044f583b71429c84a4ac6e2287f2f0d3d6107)
(k 8 12 0x3da70f59418f25bc12b22f9883108ac2638918dcc2c18f9cf2dfa0eee2f225b7e8acbb4077162463738503808151b12cac1b8092a1e594f518a950f2f1245637310d2904a97868c22f6d2342e9c23e48740697f2ac80d290923d68f17c8a63750b0f01c3618c3bba97891c2d7cc41908c33ca0dc4836bf60346c695f31016d60ca8b946300eeebf129ea0f23fe0de2b09cabd02464c2bee213c240d1180d1b61952384d6ed312f013b))))
(br 89
(br 125
(k 5 7 0x2d882165bc96563ea0886f2b25024ed4c2b8f)
(br 117
(k 7 10 0x7d040db38aa3c2f8740f1c0a9e902be1047c0c8a904346c1c2fcc816c1c44310dc71b00e7a4094c0083daaf8aa7988219c6c551e1a99c1f3bc717c28d7c541f0abfbd3b845f1046c341d3dc1d8d94c3a1acec0cda818816529af81f3f0c5460e362a5380e99d95b3ef)
(k 7 12 0x793d062b23303466a6792b0b29da18ad8acd3358a88a810620e2a22ad9f78de1f1da041a0c434547f4001b90f9d934c34bc0697c98e38d834988669656188b30218ad869312b1020d2f0925f26931c71b1f515a03a595c782b794f)))
(br 101
(br 69
(k 6 10 0xaaf20480d3ad6915e4aa820460a4907c9d7140fe8ff80d37e8ffc88aa2221ca41c5525792b0141ef6f337)
(br 57
(k 6 9 0x1106e3fec53b00d8a1b8ac44fc01013520849c0c7bc37111468e010c94642049786838019e514142382c15040500c9c626e1bc059088c168cb9552b25)
(k 7 11 0xd1f8627616c0cc21e6442a1a0e1d4440e005c40399c8a08553cc0a824bfb5a07e8927f20f96504fc88f5a481f2814fb49984a5b3880325910220abfa158faba82dd6d18be4272ad783ffa227c4e3d62f90355645e53dc3c8dc340715afee3aa2bc8455b0fe5041de281c54140181dd4dc40a3ae4890080ae68a574e068820595888b92b250942b113f1042a0eaa32414377531e9)))
(br 95
(br 69
(k 6 9 0x4cc8bc0900a066a424ec041eee0480c76048896b079dbba99a6265ac460f0f63d63ea0796a6d4f7430537)
(br 65
(k 7 10 0xe0a02a38754f75b0190281896ce08d64ec5409c7bd3dd6c240bd9ddc6716c0c9caa1dc243c06d9c05031500ece4c81e3a7981e07e83e4493f9650520f777900c0922879541f12d3ba805471dce40c8381403c7089013b7709594f7930ea0e1b80aac9dafe828b22c8f5855752c9fc8d80d0a405641e5b790142cb5815dc3b1f8a8da05377b3ed)
(br 57
(k 6 10 0xb25377014dc193145e76079120c97832a631817261e76ee121258a0e35804f2ac823a101070301c5213819f8653f06e7e7da1d5143287ca4c9b388e18425cc24b78523523013b15)
(k 7 11 0x75ad19c9c508183ef430f78d4ec054c990d6891081d08290d2f1328e76b2550365e6e992dd1b14c36ea5213ea6ea8a18c4fac87bd08c669494ca38da01d32320b3125da4483e38ea1ef5b0316c1fa70491915d90658e1a178a1710117e43ddd9c29d6c23157315a2f37eb0bf8c59890b6c2e202016eee23097983e0b890f3b0993))))
(br 99
(br 65
(br 29
(k 6 10 0x2bb85897caff85f2bea0164c4e3d6822a8ad680fe81eb3b0577930349389205ace127412e4ce35a7cec40b3e2869073f15590eaf2046ea0a693145)
(br 53
(k 7 13 0xbf03d6cab21d99c652fcbe42fc24ec3c6232ac87cbb8c703e12288e730ca821e17c98882aa1a00cd301071d40a228e431e1c5c70e43e1104421078683a0a7997e0fe595642c97c872956506b1f8907d9c07d69dbfabb88e1998f080f5b2df855d73301c838097c83eb4651a6135a0389415643431454f7)
(k 7 10 0xec3fa17fc5f6b30203ad80d070ec0d07814116c3fe0762ab20f2200c3b0107022e10669de2f0d2f910a398bc1d65fcd053cc1c20e066700eb2762a0ca3fa7e1cf840f0d074100f02b69ee0b23fa9ee204ccbf2fc051eb0157fcbc1f1481f21fd815f5594107533815b1f5)))
(br 113
(k 7 10 0x375c55ad3788b3020e1d805b38f8b2be7e0280a028097c90eaa59073ed011df992921b8a0ca0c76188fe5667e3e192921a08c34ad0652404be44955324c46b2b74c0d0559079305e610ca1674eb4fc6a1b8a1daf870848bc043b5f124625534c1905590d07e9)
(k 7 11 0x1fdbc41d040d6720e830224afc07b641e0417838611783b383117839d86a03f841c471c0f9d822e10e434fc730d7aead2b76605c234c661e1a0e8216d46308bcec1c0e434fc19670d61e313b1f7793)))
(br 83
(br 113
(k 6 10 0x380ede60cb0e0e7e21cfd8dec0861b5e5f31ac86fb15a8031daf98dd5a41daf811a7ad888eb20e0a0aafe0e04e06e7595f65e9)
(k 7 14 0x3f979b482379bcc07e7369287207369d8b5070396d7ff0ea4b6abea1c816d60f1184ab505f262ffe70a9c7ac7d405a48072f50bfa8317ff5f54284a18a548e0f6b221da09dc4564f70165e08c75da8c70a02fa41eda871e0cb3e20453ded5d406afaa141ee0453ded5643692bd8210338f58768b20f43e74f71100b4f7e7251024af61280e0e42c953dcda3fe3ea3a81ef67da238f60e3b634d))
(k 6 9 0x158a4824092b1bd8add101e8a14d6c9c780e04a44747b03e60526632b17fc1f2091bd4aa29930420ec6829a028240321b460307009a314838fd8dec02a7d5aea1a4ac0705599315)))))))))
(br 229
(br 25
(br 119
(br 101
(k 4 5 0x1b4cd843fa30ae564125)
(k 8 13 0x628238fd9f888455f8868e220e0ff0e226e339e81841c221f6701107675b04439c75a141d046c00979a24f41259cf469ac8e111750339265491b15930f43d0905222024441c06444fc0c8887d9c570c838d887070234232d8f49b86a3f28492ce7a2af606959077b074520122a220e250510e0e0a892160a6e014dc30b38cef605153d0945b670ca2b0a81282b25f832b3025f8560c8aac97bec8222b8a90784573cab407c87df82ba0c393e0f93590d1b4d))
(br 161
(br 101
(k 5 8 0x171ff02b0d3fc50145ec7deee820a178fc05c481677513ef2b25)
(br 99
(k 7 11 0x2d4508bd4807de1b267e256f1c50c52b20a68e9c51267e222a520251ebade90464c258b0052fc257706aff83e4d3dc1762844fdd356c4902e22710905d624902212358ad0ac81a5f3a494c43f011a15f9170f81)
(k 7 12 0x319583f4112f98c20cfc17328b31ea811d112ff49b8a82e268a504244a44a03512222e9a3a05e5d64a12a086342948a1111702ca2116bd02633ef251d9709425170068b97592a08171102ca23ef251d3705033ad8be1612e23565f171f90a848f2612842e3f110970b3109739216f252b8b)))
(br 63
(br 93
(k 7 12 0x39a88351f01170011f3503339561b1a469493d0691eb15370ce520589c0c69185cc25d0c7ac724ea21ce142f9a8183d771c2c26a2e6701aef8f507c273f002bf22e0022ebe0b80c7fcd41c834f4271f670c562399c92d482597c9e87ac25f00d3503633fb00a86949f8012918c0cd431251a40d9a47ac3c1f0167c5)
(br 89
(k 7 10 0x1adfc31d6b2412b1cb812b1cb988c6965601f23e3f6385bc624b9319c33f186817351f3f71b0ac0fb38d8018eb631505c218e4398f93f0e45c441b2244e3ee10fc341857d58e3e15a76709)
(k 7 11 0x2d8cf8a1c8f8d8c7670e40a2e7a1b8f40b8d80f1a8b9e84bd87a093186e3a3186c3f3d5ff18d243f19c593f3d0f41f3258a227e1704929110fb38dc98d22c863752cd6814dc089482e339f9e8df48a83a884030faa29a722229645ebc3788894dc57a29ec018e8de5200eb744032c9bb8b1828629ab185c2185c6e3a3f111597)))
(br 203
(br 111
(k 7 12 0x9605ec329ce9c08a28788a6244913b6752442c19046d455653400c4ac6f60b87bbf05d1c2508d08225e27ee01a0d8d34dc4489d1c6f29052de097308cde02ceb5a455b0c51c036140c311759288549055bca58cbc41480d8c3901646633ef250541611c3b484468446916bc9af32e0041a0ecb016108fbc0c9c2331254f)
(k 7 12 0xf969e528170101f2d3c3f41f0953eac189bc0c1ef0036b271892a7906088380e1f107d2222e2a6e18dec31bd8cbd26e314a65c0f8184bb7819a8058fca5cc4940b0a8c4462c1a4c53e429af0a41f00206c6ff206e9f2448dcddb5e523fe6a318fec18c7a80e7f69f247ad780e15c0d8ed614118fe2bd0859892d280380d380e77274f2b))
(br 245
(br 21
(k 7 14 0x10456095c4811282c81a04460cce2e6e012ea0e3701eeab67a15807b2c0a086218aff90a1eb6360b6039b888424a0a16e046e5c0245cf403b4441c0f96c1d0407978a845c6c00985a6de12a0c6e99b39895c58330f78380b8384e9ee5d64a9e0b6060e16cf4a40dc7c4512d351637072b01a5da3081f0909c7bc3ac6e8697839eb380d0ed0baa4139eb381bc79525a5)
(br 35
(k 5 8 0x20828dc2dc298c2a099705c4a678b00e95254f)
(k 8 13 0x2782909144f0ae963433958a81ba50282e1b09043071101d9c542b0b90711338a82f15052892f6fa5e5590561713b4a4077080d83a48dc359e949e14ba48909052de32435c2cf4ab2024bb40e01ca72c448185ca529850522ba567a701092374b803c34a658a503856303d691bd289e1499c4b4bc2044a4132e658a50385631eb18c0a338a86689095925dd207bd3bc2a124f0121567a5a727033c5d295814e904b164da51b12e69a53731)))
(br 35
(k 6 8 0x18dbc62090174d3700e2f2e0a0145c097b0136b167a00e2eee1592a784b838d4a4071ed2ebfe1ad88b8b5376715)
(br 101
(k 3 4 0xe0386e4e3125)
(k 8 13 0x5d6e2222e19c2e220e6e03dd46f590962e377b029e802771596c0f17029750f2f104aee2b2d9782f07068942b2d88d08d86f812056c1758b82cb81b0d66a7a2e00e22363d5b0901d60d38c5c0381e5e2db171f9090942f1508b84ab636002722ce9b78960d8cda52e6257165585b0707f5340fe8d65e3e4294c98d8ce0f7838293504fb6ce3e39816390dc8cc494ac07852026a068dea70102e024e018a43cbc40925d080685129dc14878685209a72f3da5))))))))
(br 113
(br 99
(k 8 12 0x1f8887c116f100a927a0fc1250cfca444493d0fc98171f9ef49721911c06839a948771f18b7a24bb889f8bf7f568197b49675500e0201c07611486817aa83809a846314a43fdd7ed052921fb0509491a1849433286cfbc98521486804124a50cca308a4367ddeddc10f4c0c868328692c203624ee5e18a6a5d62b892320e378bdc4059c50c18076f4a187df2c03d63eea12eb8114b8808c867e4a41955072e43f6071dc9fec5293f1113)
(k 8 14 0x5c83b2807752b001131d01226cb001650d67070528cfe6501c58b4bdac887592b8b043748b8880094844741cbe01a538a10a009ae8948395cb84d004898a5341911597b072980ebe318440084877b11dc04344c2a888591d2a94823069fc97c12260e0a07c5c1f85889587e8a62f810c9da5d54cfc04852b2e63a4bdace02028be47f5908c7b0069d5c244c588bbfa40506424b1877b55073d))
(br 101
(br 185
(k 6 10 0x5d01d3f75d170c2755ff0bc16dad307aaf8ef63a7f97e1ff19dc71436c7ad92af7f30420b394efa9530422bdbce68c57552b)
(k 7 12 0x206b60b81c7bc2d948010717610028a20cbbc004fd4868a3aa61140d6c5cb98393d5584eb6d636908b8982b1f81ca409ecc020e2e156d6213f709d6c218fd5427e198045d5fd00a8af23aa626ee0ff140b9f802869080a2e3a27461e87e002f25dee20d2d821612bc5066c20047bc216e86ad9a22baa9583855b58847ee2e1faad4c21084bc42f1f73162403275b1367))
(br 89
(br 123
(k 6 12 0x630027212e98220bd3422421f0703e0ebda34d9f441c8f822423a0c5253903584868dbc06d2e0e9a0bc8c7c03b48880e1280769114f75ed1a647a23d82e3f2451d114390ba331)
(k 7 13 0xb63f8fe962e0e4944b18b386b6f2581e62260c5bc42eb07cd4fdcbda1fd2c62261881f0f0f74dacb45c11128116b189686707135b1b03e3a138f23cc88582636b60380f0a01d7b408f647e436261d1100e8884eac7e68c0b00ee603f1871c8e38e60ebda0d89874440e31109d5b88747e68d3dc187644c1f68876145fa33f71709))
(br 99
(br 77
(br 143
(k 6 9 0x4c3d08a49940e684fbd061284cd46392c2818262509445c43d2c6d4052300469d6c68220af26508911550940ed11311840ed11054907)
(k 8 13 0x884922e583389845c414f47904c13d91e4bedbb4853f2907c5f6b907f8c7503f5a17a2402b2de1bc7ad24249e97c0f2488b2c9e38de09895c4c504a62920a6fc250fb90b78f89235ba843a67e12816ce0fc455c2534d9c7bc044c52f2eb1c622e2ce250ae222a8ab1a035e414a41c2a9bc1da67e863ca84923795ac979d31393771436a12c0a1e02e9918175c08f40422ca043a63de0ccd3026205f65e27a53054917))
(k 7 11 0x11cf45c440084c5ddc3f00f3f73b977b383e170441f855f9fa985d6c50cb8e27f814dea3f6ce15f1cb6e1cb086c21180eb61f2f043cbe3286f4070f9fb80bb89c9a5c0103e46473f7022015ff69b789a6560de6a37e5838956c291284a5604685a60f175ed014bfe0f1280a02aff8e21e257715c961e87c8c1f09171bcba255b13164bf772b4d232ac958ce255b554d))
(br 95
(br 77
(k 7 13 0x5fd0180f7ac81eeb6a03d7d5e5de4c0cad64bcb0658707b583da85f1eb2fca7ec3f23aaca4c3a8c2bf25f606acda90a35030517034b58141e1c790112fb2c83828783197da58221f913bc92b20a06b60bed3bc27781828d30f25849770becbe060a9fe1bd64fe5f20772f49596953)
(k 7 10 0x1d45c59165d40f7ac84627759f103eeeba262a8ce03c7c5d4cbbc0ba9c283563a980717013bd03d2c5f2c03f97262607d4c262eee12f60291c2e93a597b42701c4abdab6015ec02bdbb8210d40c14124b172d8985977554d))
(br 111
(br 77
(br 203
(k 7 10 0x57a30665e6653513042a32eb11c87177afeaf588816628893505c1db0a0e1a093130a126140d8c4497788ad801cd434059ab181823ad3a8c23ad19086bba261f7a8c0cb7e422388e42bd62efda3991c3755c4cbac13832ef11b5037a769bb4d406c6518022fb376a8cd44c3f6948fbc084a4ae7ed13dd23dc6165af583fb612eb171153)
(k 6 10 0x2904c22775317f410dbb41a13355306a1a115b15e6a132040fbc1ad888b818ce17d9ed408908112102243036a5d62fe8297177023312b9758bc9852031ba5ece15cdda0ed2ef115b07))
(k 8 12 0x5c81146811d637b04c0e0bf2eb0781170448d016de0b286de9eeeb6a19862a745911d02201c18d474aa569a0455a898ebd83f71758b817d15b19c224285ccfa20bd1958bd1a898440b97da044494c2ad8160893dc5ed40347fc0e37b1948fda22563a9aba001e88380e699c474456c7ec2c91474378de3a290d2b0deb203c2ada6808a9818210d02cd22205c454c228c26a0e05de5f68a23223a0435a450d2baf97))
(k 5 8 0x17d8fd81fb5b4d0eeea1718c2c2a56c4c1d560b8231cbb898392ef531f93))))))))
(br 213
(br 101
(k 6 7 0x767daf2bda0e85c1e434a4ec7fc3f0143d533bc50fcab832af8c3f028e8f22af443379531fb03aba2e9e83353799fb13)
(br 81
(k 5 8 0x170b46c1d000bcd79da98ac14050f83a620b80a5f3b0115)
(br 77
(k 7 9 0xfea619eac670b8f85553035e4fc3c1707e1c6f25a9898be2a822132953006bca9ad44c741417000c99abc888021a978990a09c18ce3789e286f6709c985c7c07d4c610527feea1d4f74e4c3c1bc7c52a693133f1b)
(k 7 12 0x1fa984c7d741fa99543f38899e82e3f2a8391f0fd898d824baa98f40f808113f55012b229ba8bbc32a4812b20a405d400ba8fda7bb744c6c542b04c56098e828099d8263a0aba0fc2a267a0045cbda1fc6202ac8a809152d8fd89865159f812791fb551b4d054ba3d8f))))
(br 201
(k 8 11 0x3e363d004ac3d1585f65188045744030b8ac1ec88970503cf56c560040c57457b40db387a2e0f83e363d1501e7b1e03b79af050acba9805e6a07b8b1ad85c0c2900eb0393c705e206b602cb3712f117035032f0612f123b5815c5ccf43d029011f0023f278e07a1a06b60e616175d9af80eb011f171b2d164450b9882497150340a4343b61970a5740314bc8ff8bb292ec0f14290543f4011c4dd53292d63051d)
(br 197
(br 113
(k 7 11 0x16449755302b1fac87b8276a9a17c0c571e2c88fad532a82f03133d0f43f6288ba41f88aa83f3d374c5019307efda9a26360fd7c5f5300d03c51d9700d2e1d518b247bf836ca01138b)
(k 7 13 0x9b78e82b7ed5d4782bd1056f2c51d02b79af5397052170892ef630fd4456c0c6301ac5530c40157b5131d2d0501f170b62bd95509a681f9488803e02136793c5c707c5c629e4456cb46c0144c5c172dc78361571f622675300a227312c4d6c0507f67eabcb2af1c5c05b0b2dfb455b382f0f2d818e6029844c5cbbcb4f4358b83e008981f2d0623e262e365e83103632b8b))
(br 209
(k 7 10 0x151f110220a3d032ed00c035b0e8aa2a7e06c0c07e7ea062a1d7ed1f781bc710c5415bd1b4760c4c39b0805b99e83f2d1b5f0240903558883a25c243ee023e559b2120eb685b10b996661831f70242a4f3f1317)
(k 8 12 0x3ac5d868b889050521b7601a9e0a86263a03953148e82974ec418b8151f15976804a5c03ee5e2d67a052d1771009968286c5c04c6c54fe0cbbc440d958220c22f5305d7b4f4bbc3bc70af14bb42ac3e12ba0f8ae2c1326a2cc707c5cb65a360af1417134f8305f2a85e2776044b42742360f98a09bb0b49f4201471889c68a7a5a1e58402f189a7977a98ab1322c36be0b5cc61133d170aa9e8b2b7167)))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x822000300000000800000000000000000000000, 0xc0808808880088000000000000000000000000) :=
  (br 117
(br 183
(br 121
(br 110
(k 7 10 0x3081f9d398404dc09da46f6e36b0a9869910d2eadf62c800c99a80135211fd9d0f101f722370034e0f129cebd8a614dff5840fea98de9cb7309a4696997fc8cb828b2dbe6dc3080837c8ffaff83c1e36e6a0040151b714e024efa3096ebee72d3869a7970864e611ed212d)
(br 102
(k 6 9 0x145ec9719722f6661e60c2da5a0f30c25bb20ef0f07d2dd30c25ad60863dac231ddc9e203cdec9a3e94f365b9712320206b123fb5ef13)
(k 8 13 0x7d489b87784c53c8821032034f221df2e5a80d4847f45390a769b80090b49121f7221de0026acb91134d007b46a778ebfa0f7910020fb8e034f232e31e466c590017710da8fece8788002bf3cac15ef3500291350ccd84fa88cbe801851c60232288a7751ede5212d11261010278cbc48083db0e9910d843c489480f010a3267db7691f5ac005acd5261d523caa77d39270047e244071c521cb6e7392148d602b2144e436b4f96dc13c6471ca2290175192ff)))
(br 171
(k 7 11 0xa206545bf4138304edfb9a09a0ca203cc9ca21f60f6837ece8f6a181e62752c1e73ea3124e826f61443ce3cfec271364e96077b34640f6944fb43cf7f2c0f10798272ffe505fe4e1f62a464145f63b49cfee144cd09be9f512840ca8b7ece8cddf4e85fedf915f706e3fa0c8965fe4b8961dfbf238e50952dde5da01d7421ea3ebf9420f2ff0f34f1)
(br 91
(k 7 11 0xca9cf8023f532e2582289bbc65a8cc8cef8f63069f7c3e9388ea43d88f1fd17fdec1e2bd73e2dd3c40f19f6ef190f501a9bcbd788f084dd0dec7f60c825bde587f69e353befe1182d4bb48781ef2d0efc274b0391ed0109139b703f53900a7e81e299b775517d192ff)
(br 81
(k 7 13 0x14b4c2fc8f6adc52d21e03c3dc3a8fec764fd930d27f7e28beb7d8c8d210a5272adf4c2171c0452d23da990f01e290071c7b46644bfc4987d3f536fb0a4b70f70f1fecdf60fec648c0f0a2fa77668c9f8fecf8523778359303da5daa6377c88778080ef250ff36e1523da1de029e20ff6ddf6e01cd19df)
(k 7 10 0x2ff0bfda53a05a4fb2ff931d8788c80f11ed0020ecbec3b93611ed2ff4f8780f536f816e3b7d87d192583e3dc7f4372fb81f8e9db820c807b57bc3c2903d9c0233a64c9244cd38ca75fdac48be899cd7f0a332ff621b04497f4bdf9b)))))
(br 93
(k 7 10 0x21168131f179d303c3f878189907d88a5f169d33fcdc885f10f6e98fe826109bcfe062f887b4ff373a0cfca131768198e1bc290f0f72ed16e320f3f97226740d2024663b3878d2960fbcec2f2f5c58e52079f82ed3ef0071c943efcd97912ff)
(br 83
(k 8 12 0x142fe2d203bc4780b6879cf83a8a6239fa10a77d2fb1972c43cf7cad3283fb3e0a7263e200e4eb4004bec65f7c913fe83f1de3bd80600cfb4f6fa5a018065a1a8b7773f53076dd614e9f276026581877c9e7b793a0180180d0a665f7c0bcd4bec0667d0c84fa1e6fe4bb7c079788168f8a5dbac1e0043bc5ef2dcf35275be01debde9b9e765f625f3d9a0031edc700e79680300712039eb20358400c4b483ec0caf88c23d6799f0f2107f4df4ed37e5c0fe968128080c3bd349f7bcf7dd3)
(br 213
(br 53
(k 7 14 0x31c7e0ea8f6fb2ff290b21ee5dc14d88f3343d4df3e00f0671e146adf62ed2966902079489f190a43c3dcfcbfe5c5d0cd0f79f974d8fe82ed098f8a6e744e928fc2607ec229c4c24899a8267ed6a69d6f18e3f7250340fb73f0eaa6348d2a61ee79132ffcf)
(k 7 13 0x1240f37d92c6fb7d2ffcf03e8c83cfe6f3f0721ee279e18e6a1fd6104ac1144fdf4640f517f9c879bd813109fcfa0c9fd80ca581efa7da4f92ff0f38f0bf5f11fd8798966b0ff3dbc56cf83e8cc4984193fb0f30f50b719079f872261843c1f86751c17d190f32ff0f1066d687acf80794e3807b7d949768327e5fe1be7c7f4379fe7803cbff1c9403cde76f8e7e3487f46ef8fc10f397))
(br 63
(br 223
(br 121
(k 5 6 0x5b84a020e6dc850989404bfc098f89d425017f)
(k 8 11 0x324b3905b3e03e7c3c5beff61fc093e2d1ac2ffbf1add45bbab487895bbedf63583209b75ef819df7f9b03fa1f43d46f07a8feb7dcf81ee216dc851d80b7d8008cbe80297225fe007940119004bc0bcd4ec4add7bf2e002960987a8014b12c3d47f67c06bfd8032e09276de4bbfdb758977fb19024b75b88cf82260ce13a11287780a5ef8f887b2fc3c67c09a65bac0ef2fdf05fbefe25c3fea10c2dd62f19c643c67c6917ef87a84e61067517d1903b2fb012f0048f674b2ff0f3))
(k 8 12 0x176a6c711becfe5da17683dc011fd2500f0d193f9bcff3c4eb8a6c136c27da6d6706107b4bfcfb43bcec3ce3c1843cc3fa03cd44bd616d7103d5361843bc1c47b419450ef2ff0f33b03bc17f879b3db4fc67b785da0c9f97f9487885da1bf4bb64c1fee4eb45687780b887fb3b418a40114976cd83cf7c4882f0eb37edcd5c44897fa7dbe06b7681b4e852ed047b7cd43bdc403dcbfd22077ef809769d8da3505bb4878a7d9e530a7e1b4fc37c043bdc4012ed2597))
(k 8 12 0xfec1817fc285fe1de1e29f203fa078601878c084d8faa5c0bfcb65d7f60c35338ce1f894ce5b0a19cb60c9b04a032e1de9f21a4bfd9e03e0c5fe41e7969be35b7dfe6c3f69287f70b2e0722214b59e0ff8cf0a1e21fd81fd2d03c6153b40696e78cf19e526a250d976fd00f0f10e644bfc61e099f97123e83c47f6b30d0a4bc897f86b3ff18ef3e9c35938df227193fb30f7c0c3dc112490669c05ff3c9b04a0617b7c825974d808778969b13df1f1))))))
(br 114
(br 132
(br 106
(br 146
(k 7 11 0x2edbac0ff14976c337c84c0c343f0939b9fbb2f49c01cd89db838cfce6c4ca713d78c9c040b9387e2df203cc7e29f6f90024a37c9f80683bd9eb4d03c40ba7e9382f39345b7c8973f14f80b7e853cf97a96e4e06b7c876860f3abe443fa3f5d03cc0ba7da582e4207f8cbe3179b1351)
(k 7 10 0x2f50088c670a21e62e4e5d81e601ff4f9b2f6edd61384e1fe0081399b70e30f9512717030098f6d99185ea13b714536b70994fd51032de94510798f983f89788fe2b74fd511727c10796fb0f112e108f887882e8f88789f8d28a204e6e0c513301e67e21ea4c818b93213107365bccc88961c63e6c3c43fcc14b83cc2ecb83ce3dc45bc85b06e205cfc17291f11f343))
(br 97
(k 8 14 0x40980865cd89a88c802dd60bb67cbd6ef00ed27286bae3c61b2e6c274b2f7130300f8e0a88c8961f109dbbc27990304bc193e079cc86860cccd83cd9c079e180a88c81d6653ea232b76eb20cffe13b7789604e9fe7f225898f8cf8130d04d442f509db819e6f05449e640d4f1c21cc8864e38c9eb4608a2064e9627c09dbcc8079cca19381804c101f666471c2796091c127994f19b019cc93e0879a88c8b93227e9392cb76eb1324b0327c0fe9c835f17d99971444e2ecf87151999b190ff)
(k 6 12 0x64d3827a707dd68010ff878853cdaf8bea580ff1f54eddbac01ee3fa0f37d5303d40f7079be80f3518f13f0a29f602ff1d4c34fc545fc37ddf87b0f33f37da70f3362f50fb190862f56eb6b)))
(br 157
(br 171
(k 7 10 0x682f0fbbd06fc8e3a98fa1fe00dc1c7530bb5761fe969e60132eb37c7f73a321a1f6644f6e5e97c18c1091df7d2ed191f62466ccdb8cdbd2f3b03b4df7d0960f3a120ef49f092960fecbefe3a9809c8c6d28c14f103b40f37d851751)
(k 8 12 0xdf079b39322304d7bc34034a63c6637d9c1b829617a1fe024283fcbd3b66db860a9c781e6d38d6f8697828e08c217bc3d5443cd9c14a3c9db0a0ba138d4ed144263e3820fe7c0ffdf0852d516f966cb853131dc5c3cc349956a5c4cd387980ba788fc4ecd9703fc2e1e7be3f887dc217f32ec34079a7da0ef413518db7190428fb8b8972905f7c8c5e0237dfcdf010965207984c3fc2d0b41f776609829fa4cddcf85afea23203edf4616f9ff80461cd2f0de1))
(br 167
(br 97
(k 7 13 0x699e0c0d43bedc6fd0d1f102f1f1c1097839667032dc4b4f30bb66ce117cb80c182969725c8434bc9730596679b19001350de103e25da6703c7531364eaf5cf8c101e5982e1351ed1725c2f0305f2efa0041df2e0089c0d2c6384e0c2267c5e065da00ef48343719b0ff)
(k 8 12 0xcb8421a7e20c9fd8192f512e1eefb3e0a243821a80d3f850fc4d74988697047c42043c40f71fd9305e1fe008f9c8cb8269304cfc4168f994e7e207f97694a2723371a03dac0797e325eb3e0025a9de0fc972d1ed07d9ce00dba7780d939f0f101a1e20c969f8c6a281689c684b19385ae74174282e5312c8dafb7f10d301850d1f10fafe2169f994a1a0c86b35e1539b4b9f8bf803e1358708fea5b7b4c20694bc52898060d2f910011ed9303fc00878f99680f1f101d28011ed970f10fcc1a973f18d49))
(br 172
(br 97
(k 8 13 0xf367712dcfc0199e6d2f06018cb1919e7de6c1e626418976fd0f71bf4234d6dc021de3e202d9b4ed01da5a3fa1ee1f130ccf22061a8061f8802923e29637583ec0b666440c6eb0cb3807c4b70c643565b7589cd84cc8818023f35004965c0309a64077bd9fb9323ff8fe8b3991f18f0f353c720c1310c4a1de020cb380f33ff0081e626dd61fe25c99278b2c3cd0c09c183bd2e14f5c9e21e63213e090612c9c09db93f4672c0107b41999274f10317)
(k 8 13 0x191846119136325eb3e03f3d325cccb53bc2d3f10c203b5fac667c195ef061c916809086a0117bc9c0d0189db87880b6c4fcc1f23216a5f4c07896c7879c691a25b85841f14b83cf4c0fc34061e607ea61a9d07ea61e73e0683cc1f907c83de463465fc07c52e4ecd8ccf81f434667c0b8084cfc784130c10f71f79f84c3c41f98c10f70d4b8cb4c1f7cca5ccc0ccc87ccfc418c8cc1de19c7cf044e440f8e086f993971fd8d5d))
(k 7 13 0x5b9840d5bd9825879b08618f09b1ed61192f50060f9b6b1fd9362768df736030f1083099c66d7e41c66e94fbc20e6cb45ea0fc66e971e4403c5bc63c3ce3446c88a61e614e6c35c6c88321e78e0de27e6530f38f7f0e2260f310626062240c04e6c1e6dd61d81a9e39060f3608b8bb711c43cc89030ffdf67)))))
(br 116
(br 132
(br 154
(k 7 12 0x8269f6b10ce6e9c0197883eeb77c0ff10c3fe061788be785227d94c66ce0103ac41a1c7681d607fa18ff81b58098d21d64fb58d3ef801875d38021ff0f19f0f502f7a30af401bf890ecc974fa9d4429d445c53a7db380e7edfbc17c66cfe47e6a5144c21ea0cde35d87f89404072e1f207c59c06338f99bdf0c71a180c0f23e6fe2ce03b305c0b999082e67a751c18d)
(k 8 12 0x36f1bdf4878d0676661005bac611bdece3cc610692f56fc93e87cbf786f7b33f50def678208d0b97aa888de56761004eb4bd54f760f9aef0e348d0d792fde86024207e41bbd87ca9f629d877642020687d1f307d0f5a7137f104c07e43cc4d1e6fde0f9e183e7823db671a462ee34df07d86f77f9f0bb3f9d903b67c29218d0d1cb1a0eb0105f10f33ecf810efd397a8a1df00401df07e5bdd2413136274e14c4c3ce7dfcaf5d9769f627eaec9f63f2034034e578799f67c0fcc34bd4c301218d5119))
(br 102
(br 167
(k 8 12 0x87aaaf19e9f23f103e5c430bcdc986f73f11f12940f8c383d4fc4df970867f237b8fceac88a203d0d8460c487f13fb23b31c63f5892889f28ef01d689c11fa79868c84630a1c43f3b58cfbf120fe21d66189288cb7f813df0dee7e204d9f55bec19182cf12599850e443bd7d40f037f0c48090912b303fb8fad6f80918008263e3be9228cf8cf1089f08cd091a4687cb7c0eb12e9e60329e61fb823e976c4b69662f50781846918f698437ba18bd77c6f91ab4fa1f20983ac7d1fc5fd40eb4f9c1190d2f)
(br 177
(k 7 10 0x430ef1993e03cd3634649d0fc41fe4dd2c8b589f013513f8f11911b226a85ea7da1e6660ff540f1f12ec4d3778fc62645af1c27c87991a3200e75aca903cc3bc07a19db0c78714e8189e6c10640dfd420c5c24c8a9cd80c170fc460abf44d254c7c57c4d505cfb4a98f0f3df)
(k 7 12 0x13b36d5efcb0bde020181e60397be07f602bde0090b09ced564813bf2493a37b8ed3d7246f70bc45fce04e0f572c2f5cf0d13b92cf011904d079868c8d5195137cd7660bd41edac27e018071e17bcfd4138f17bc5ef1eb5697a8f685e2243e40584119fa912079af79846680f541fe26cfb45c7b4bd40b8f681ff966f17bea4077c02607130e0be4dbe02d63359206098fc9fc908d832f5cf0d196ef)))
(br 97
(br 177
(k 7 12 0x9c1e61ec0dbcb2618069ee13cd81ee56a6e4c032f70998fad0463e29317bb4e3a98710f320e6c29cd83cc71036f300c2fb9bc7d50e2f2d501f2e3361c66e4c1ac1f25dee31e1fe608b97a8bde6382f50ff29b881f88f8b54a78e17c1079a7d8199fa10f5)
(k 8 12 0x342e09c3b42987b9328b0f37d0303d4fd466982cd03d505da061fe0640c5cbd4cd04c5da06013f2aa43be5c06be21f43bc6a1e62e02034bd4221dbcfd41709e736084646f72fc10d05e1a27438197a817e0b7b8062e07f12a66f70b9a84f301939130e1fe86023a11fb81912e5218fdcd53cc2b4fccbd41eabe2025202f8d3797a89b2f5013f30de860799bac6f032f533086061f4fd586022187d0f30130401970f74fb27c0843ce3c692f533a10f551))
(br 92
(k 8 11 0x29c04863f841e60be6293093c786d610dac35e1b585344489f6c392271b4d5673f5f3199f03cc0cba976667f60c86619a8801d52921cf2f50190f03c0e9413a7c424789f0f934a7984e8f0caf88794cb8190a48c7b403c3202525143752ff0dd60f56107e1ea3205ea1a426621c5ef0d2f5184d602dde13984271909ccc00c3c49e9401ea95a21bd08584325eace0a9970f10137b95a26cf21e207b9e75484bd4230060f5790127298d)
(k 8 13 0x13b955a661903233532f703407ab9e0f504480e794b78014d3a801278f00400d287c81f62f8f2917bc1a079919982f230fec346634010cc19670cec4330d0891eb33225ae1c031a3a82f23192ff04c87c1004d42c9f880375d55299e348ce5cd487c17ef067ca19a1cbec2f8121c8781af70cc89973521f06cc9725cd6331eb0fcbf9887c10023fa00b4cb802ea3a9bdc4e671a0bc97790f709f21e5223d60788f303629e72e0bc1e8613e6053a791ed75692ff2949)))))
(br 118
(br 132
(br 106
(k 7 12 0x8c237bd9887290ad2f5879ff21c07ae2ff01430fe377d28f88615f73758c200f1e7967820b82e3e39a1866c61cf833f9107ca1359a640c0fc2e3da3e214cd936860bfd86039e2f44c13e52eecf04bb3947fd32070f6e2df043097aa1852673338c008b8ff87f343990327)
(k 7 11 0x199a50dbac6eb6500c86008fb6f9efe0feb3fbbe37e6c13e3987ca1e31da07d84fbe0fd1ff03f46bdb89f7e641388607893afb81fb8206ca0183d8f894f346686dd61c66121c7b4873ffd7106a6037db700c07da980df4b130eb8617f51dcbdccd0c170c36f061bbc5d4c6607e84399e50327cf2f5))
(br 157
(k 7 11 0x1fcaf89248d132ca32bf987b4b409d963516dc6faf89259a5311a42060202f3617aa240e346098260bf5af8982031ed8d05ea7eb5f106e5ea3db9e5a16782038d4987064548c8bc0c336a6359e02f5a93fb59c6b3e261c05cb4262f58d06ab32f509e7db8063357bccf890ef33c069e22f017f)
(br 167
(k 7 12 0x26c2ca1dfad7c419c68338d0cd0e5eb363da1080287d3166ca0cbca1e2790183c040d287ca02008fee261e35240f05e8093bc827008183d9461338d4517cc32308657d4b32f103ad6e5e00803960bf5dfcc2f987dc32bea2fd9bf0d7432fa8bd844487c39a8023f51fd801e1b37d7f)
(k 8 11 0xcf099430f61b70b70f1f11fc459b082f5b799330ec3edbcc9843f3db40cdbacbd400c7b4bd6b42490e3daea2666cce340279a039b6eb00232ca0c8784883c4fe43b03d723361f4a0bde1e7e217bc3cc70981878b280dd71e1e2df623bedc1e6eb919b338d4511200cbfc6199c9112064c9fc821b0b880226a736320cd0f361682fbe3e2008bd42cf0489030ef2ccbc44e4634013090e2256585fcc5ef43854b7fafa93676c27ea5b97bc10dc6dcb79b61990f7f67))))
(br 121
(br 105
(br 132
(k 8 12 0x1dc790f11f45193b11aa7e3b20c3fc2f3216cd81706ef7de50ff9903f67c0683ac93519f0ec1fe292dd3ea2fa1f60b64c07b9f9be85b371a3207f84c0ef03fe0ca6609f9db89b7d2760ca627dbe4fcc0f333172357e41be819388d0e5d58d8705e640bc6b0db91a0d01fa864e612916f32270307f3e04f2c0d2900dbcf5407dbe9b846c39f88d8713770e5830fb03f634c203ec666407ec6938ba8835a729c619f03f6343e414d3f44c2703c30121)
(br 102
(k 7 14 0xb82edde2fedcbea6a9d9f85e212902d8d0d02e7e64c9fc813bf3e86b7784206c68fb4e52320930d133076faa1ee49ce93a0fd2dc775f963813831a8ff2c53aa29d3e5a07bea9fbc7781fa368292f5c186f3cb6d1beedec4266dcffc5b87baf58fceaa7c807e7643dc07b9f9fbea817d43df553a7e4e94c9a7985b9f909362dcfc85ec3cccc079bd87da707f968c7b74d83b6144908b7337dd5d3)
(br 157
(k 7 11 0x6a8877b10ef3aa7ee0cf54bdc63c886e7da4f82e1e67ee3d8275e067061ee3ea0321a07bdbc1906284bbe140cfb7540191334affcf8517f57d53014db977c184194977813d081e3c280efb76084ddf54bdcfcc14c283fc852146a522e0070baa4fa98a63e20cc343ee98083f830184fd729a8bdbc8e380b9a90817517d372d)
(k 7 9 0xcc9c5ef0d4ee17b78d02e0bc19f987f21dcf8691a663200fc87bea99c683233d32109fb70f1421e05c3d076e032710a0fe4b72c8303bf2c3fe4c2751db27964191b6fb37e3226d3a2e0768040ed85004d75443372129))))
(br 104
(br 132
(k 7 10 0x8d5977d0a2395f6de645dc68090816f18a45cbb05adf213830ff04c13d50dde3eb2e07fcd9d8e51fb87f86f93f9d50c103ff64b5d4ff231604edc5101212dc7f7f10688d53ba9f981f6666a8d50f71bd38d50f78d041dbf2cc96e5fe2de9c7e62d8d91977d19)
(k 8 12 0x4d829b1daf78013b193941e60fccb4ea024201eb73547e2fea33361b4641939624048406978640f98090a494819065363510968089b10e58fbc3cc3fb7d032fa01ada32260f3f013191acd8a7197d2dd126121297f0261ab70a7335ef109fa80ca345c7b7d2444eddd47d0b416ea9aa9da9a354b43c634b701fe061093dabde2fcb12ca07784c0ef0ff17689224dc840c43db9c6b744908978d5ef17016ef))
(br 110
(k 6 13 0x7827017d0b29701210a36e0bfeddfac45884fb6eca1953e4517501093097b769198b8ffaff90eb72dd94149380d080200acc770ba8dbd89f98109480a4b7787d10948616d337f)
(br 132
(k 7 12 0xfcc6f933511f5b4516eb0a2263e852df32e7f0d30c0460c983fc2e3961c321df54791dc9d3807bc9e385cb44c1f982ff932eec5370eea18f265ff2e020fce64019aa2d3f34f97503fdaa14a3dc910ef3f316cbbedb82e130ddf6e5ba665df406baa1e32ec301210fcc29094bfe5c65176eb063f3094077c2ea8bd830ff97b72dd06d507f8182d0f71f99767f22443e27f22693c4fcdd4c1331727)
(k 7 11 0x1b43e5843c348643dcca13bc1e210a69bacb4cc068c805fd4403da40f10f90101e4e009080f270f9650df21ee6613e5952e0421e02330024e21650f701087cc9b28f8a482f10107bf948661986adc3eac5327f16dbba84e04e3ecc9f98270f145b769093aa127543c465bc87e6490f793336504ba48fcc9c1721292f4ea07f8df691179769016ef)))))
(k 7 11 0xcf0635c222cfb3e5ef1923427dde83fa76327e6468a250bf88c82897a99c667c004c1b13f38d03cd9c8d515efdf11b6654b857bdfc005ff84dd6375800a8f097d830f0a3544dde76377b052f16bde271bdc4bb097f91a25c7b4bfcfe4ba485fe7f0e52ff01497d234972ff3f81797fa7685e62ff1eb4921290f6f))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x800022000300080008000000000000000000000000, 0x40000008000080000000000000000000000000) :=
  (br 93
(br 151
(br 77
(k 7 10 0x3e601c290adea06847015fd0235fd2443bc047cc39809226f10300436140f108beabf2f112c22f184914297afaafc448d33fa1e033d6ce5f61c506ce0382380afeb38f993a4fe384b9d0973a3e20d28b5f60d913d0971ea1c41da1ef4b815fd85e3)
(k 7 11 0x2149daed6ed2158fc601c7c5dc850c6bc43f30fad212310ef4f903bc638183bd067d64e87b41b861877f060683bb8fe84eafec281fd4e8087143214042eb67af15ed02bbb8fe8bf5f411c3c4ece04e6b07471d80ce8610f0aeee1a17eae3fa026387021c614450ef034f2877a48fe8092f115a5342f81001629c56442a180623c2f19dc7d57b4211d8015687a283e63b47c39d3d))
(br 61
(k 7 13 0x7c8807c2e1cea287f42c5a5f44e9dd6a7c8314b0c5a23849633806b674753e44e879d4430ff9f58eb0abf020c4847627411d26747b50c3c5123f08421904224a3a180750c7b43e73a03d63da8ed3ae34c387a28df20e8df38a210bd1c1d3b9d05e4217a380f21238f981e013bd7ad30c0eeb3be13a2a184ece3a0e9f583bc320474273f30270f9d34a28c61403da77c8a310ef4baf)
(br 51
(k 8 12 0x7da07d843ad9d4d1be18eac08479d1a424629a9f20471dc307cc1bd1d2e7614b43f41aed29e643bfea68c7e31c2922589792b1691f32d1a400b480f9f0b5a50c3e7ae0fac3e1c961fa00e1d430f19d2c38c3c74fac31f08274718a5c2812cfd4bbf0ce330d0c1c1fa187e978a218965f6e31d039daf03c2d3f1f585a3e60b524bc08f0a9a0fd0030a7ee5ad20f98970a0047cc01858f704e0f47c308a4b670fc0c4b852d9d3d)
(br 171
(br 21
(k 7 12 0xb52c08b076fce1f97785ed9d0eb54fac6915e0e1dcf59763b83177876770c26b489207587b51e7438d7b6749d718e9f58962f115a403c3e47b41b3a1fe3d6861a534268763d6d25f606bad11d5a4b1eb1ff11f0e778c0434d78910fea4917541f9244f4b4af27c8623fa9a2b76c568f6b848a424b0747185639d75)
(k 7 13 0x1a4ffa0e8238bbed70cf674066d36b3a618c785913d2d09ff86355353e41f91a49f3aa05ad3229a096e2c3b59d3d03a115a6d43f4e70471eb1d0960e1d7fd08a3b25838bbce31db5c39d13b5a22845d71e8f5ac5a5345b87ef8f0a0e9344b1e807479db5c32daf9f9))
(k 6 11 0x4d0c41360d7d0c4d71809aaaf47c95fc6ce3a6a818b4d7b5445914d0ef0e71d01d59e313a1ebf06268779d413ac692df232049abe3d6864e9c4811f303a9a1de1883a1f3e385011f5)))))
(br 73
(br 59
(br 121
(k 7 11 0x155241087f84207b08bcfac34114f4190fb0ff1547cedc45116740d0fb022a58fd8bdd572cb7049cb55231f30707d554903d06515d43d2fd55243e41d5551e21ec7b9fbb480822eb9aeb22fd55243e43403d55141f4c48bb61f76f0a1655c120e81f35ed0ef2a481761fe1e3b363d4511)
(br 151
(k 7 13 0x1f5a1419675cc27788be8047cc138771eb2159400b284be9653bc2720d66741ddfac83874307169850102171590cad2fa223eabda428e2857717e0fb7d2c8f9e88850ce7aed41f36f10c79b1f37b18e3e7c65a0ae02831f30ee43870683b8f687ccbace2030a0bbf2c22c38047cc0043ada4e2a97707038e38781f32eb03abcf59edc601d706710f776755)
(br 181
(k 7 10 0x342fd62855012eb005bcc38c05545eb8e0ec04310d1d8501f32302f11d49069bf905e21d6ff23a8abe8607d4bd4432f1076ec6f30c474fd4360c2eb11a7ee5f17ae384dc19f68df7eb43e88bd5bcc12c857d40f99c59427388852f6c27a9c43c5f210fb022a387d8789d47652f11d67)
(br 201
(k 8 13 0x62977d6114623ea9e61f30d7c20d2937f1a22a5aa81a6fc7405f1b7e7eeaa929f210f7e1210ed2122750c1f6087697d650c43d24fdc741778869e63ea5ed0c4757c21c7ac1c4922a18960fb03d14470ffefdefa927eeaa3f608e8bae086c28a960d2fa311d24a7c896008690f874901e968aaa5fa0c4741d3ef0742443b58cc4b12cb717a978f5ec82f5c77f103ac72f5511f51248a199175c454b2fd05ab3c188ae31f34b0334bb59d2d9b)
(br 211
(k 7 10 0x4185de0e3ea0f9af683e6338ea7c87de146802674b5501251d3cc3d9cdf0c43ec1d2fd55253e47c443863aebda25e8807b38e9253e40ca1c96eeaa5fa10c441110d660bd7b5dede0c76108b72f7702f11a18636ebdb063e60f988a3ed2f5044b41c1dd2c851a09cc23a097ca13a2889688a2d2f50f679b)
(k 7 11 0x72a7b8bc4de6728f80bc60c3ad0c13878bc47721e51d6719cec0321e3a2f5bf0963d64707eee071f55f0878fb070ce3a1152cbf10d2e3ec1cfdd54708e9060781e45e11d00fbe03f7efc0f452f53ed1dc08fca1e2f0ff830468fb0e8f9838facd8871f347b8ca4510d2c0f1887e6fa0787732df6bea4a7c8e14909d157c7407cd0d0e4b77552fd4f3))))))
(br 77
(br 136
(k 7 11 0x7e38e6c7f9610ce210dc4442dcbdcf43be6c9d66a5b8a19b0434ef2f150a758889bb70c4d60ffd7c412d2021de3e641810cda587780c12dac1e3e21787c57c10a5cdb89428f918e3e6f6e34eb6707cc05e3f687060fa0ed1fb5d1f3d70428a9601e8e4b1fb10c431fb379afce8f407cf453bc6f30f9ce86b0780b493a69e34eb85)
(br 92
(k 7 10 0x4ef648015769002a16b0021dea1214b04eb0113ac3ac17b87c5d5c53bc2ddd66d933a108fcc66d232258f447124d6023e61ae84df24d979ad447499d044c4a121a242eeb96b3a3db70d71f11eb06f98f14907c75c3e46f9c901690f)
(br 180
(k 6 10 0x8617b3c184db383fe0c3a1783b363dcb03097063d1882ebfc9045dc7831e9781d0f9d8518e6a0c21f94ef1ed00edfe5ee3854eb)
(k 8 12 0x4b1e81e0cc9df367a4b0eb09d7624b34cf4bc19a59881e4b9d0d6d20cda536321343324b48928762125646d8399ce8f43c3aac86ba104e63b675334b0f913a0221e0c7b1a05fe933a2160d3b0e3d0f0cc62df4b00203851fe45dec7670d78d3ac21a48f49b03f43e7ae4dc38f43c3319c6662df4b10fca33879a60217c4de607671ab2dec3519c7cf8d3ac3e4870e3c65f4b07cd3ac9d10e1f6e5f3326cd78507cd3ad749b3d5fd1ed))))
(br 119
(br 180
(k 6 8 0x5e1e8d17e84b1fb12cc4e72087d5dc72f8505f8e03e7474fac2b83da1f3a3397a7582ee39a85e6ed719f582387d92f2c1779f69a8387dd30f5a21f23385cf)
(br 92
(k 7 10 0x3fccedf3c960ea02d22fcfa03c24291c7d01cf5708fc21d4052dac0107147b715cd6023e642adc3d010022fd5e1c7b51da40fb1e8073c11dc47d401dbd5c4bdc16b7ee23ea2f73d1b624b6efef645e63f6678430f6d8ad51c014eb3ed9d0f)
(br 136
(k 6 9 0x8e1e2597e5d7d230d6334307a81d11e147ec1f311dc47c49d61ece1253ac3dbd2585d7ff0f57cdf43a918fadf0f10d76af7e021773c1e97ddeafc6b47b7)
(br 202
(k 7 14 0xf4bc5ae193276c6b97db6ef40f4707a6696234fb59e690f88922ff25a347d6fc5b80f50f67a1eb817e8fb5240457674eb046b2334b1246b2bb492cbf2fd7e45f9ec7febf32254a18fa921e24c6c38175ab9253ac1243bc073cf5fd400fd1d7df5933c62df3307dd71fb02778fdbfaeb8fa8bf5757f4078bf75c19d3bd3ad9e660f73d7423ebb6c3c8fdbea4846a758939e9fe1f1bf2f7)
(k 7 12 0xd301e8e4b2f3046a75a49f6df846dfa49e8275e78383fc4eb196c7b7cf35004fac1f109d0f1d3eb234f6e34eb672f70927ee25b89aebf03c967ee3e22597e80f1c50a1f3432241e1c592fd24042bac85f8fe93e524fb59d3ac5d0963e625ce9fb896e20792c5fa59fb8f886b4b2fd1130e24808ae005ac1e573ed674eb7f505fa1f1710e33a0fa921e570eb4eb2f777)))))
(br 95
(br 231
(k 7 12 0x3c26797b97e0bdd9ccdec0be53ac9f2678fe803e4be47f4fb44ef2f79b006bbf94018d23ff011f548817d80e7a7c800b48fe86632d7884e9f27da1949de9f25ef363d692345ca9d65be7876875b99e679fb808fa81e3b1ca9d6cf7d2dd0e3bf28fbe6cbdd740ca5ef369de5be79be403e69d7227da2f70f45)
(k 7 13 0xd406850ca2f917887c9149c0f993cf8441e786be800e78f980c678fad9487062453ce143c62a49064e4eb3dbe407ad266c0ffcf2f70e27d6005c49d61f5c4447cc2f1f581fd329ed5c65492ebe8b7cf16f9e030ff1f587c183e70a3eabda3e8ea03fa9ab2be83ea278d1fdbf3dab841cd97b87d6cf1f55dd1))
(br 71
(br 92
(br 203
(k 7 9 0x3aa199859016b0ea021bb4078410da75c599d65570b16ed010b203c209d0d2c8417c1afa661a47ad94c90223d6ea023239482110104438ceb3d0c9c5d869764b438759ae27524bc41f6db43470f)
(k 7 12 0x5bb290e0c71005bcc31c72dc023e70a09d7526f33507f807c50d1c3c7cc1c010039f1e2870f80c2143c0f312778f580f0fb0cd2c07ca481f2673bb203e0d0a320112775190863e61e0d31e275d707ddfe81fe06e23eabda4381eae1623e60242279a0c7c108ea7602c233c969e65b9de0c9c3bc4ef0fac694f37b01fae3e20ae669de07b49f6832ceb3d5c6221d5c870f69e92f5))
(br 98
(k 7 11 0x96b12c4e29de1257b4410ef2f004117b03eedf3c62004698749188925fa1787cc1f6872758489238a7781de5e312f77704943d72758ba34a4c38313305f11f54f917eaeafe8774290ad12fd07faf684ef067a60c761de03ccc923a5ee3da008c4bf1941f6df2920778223eabbc221cfff0631063068f7d115cbd4571253bd9e311d0d)
(k 7 12 0x24c3832139a4cec4248cce89de1780faa187f0e289283ae01f2d2931a0cf8407d8785bf0ba83e027da2c4ccbdf2c8d01a1f61fca2f5310840d4903b195d08d1fe118647d525be419f0866e508c33b7c98d3117a86601ae65e4621c84d719ab8214919d77f2862212ba0ace98b210c3ccc07ac81e666207d8310f97080fa8e878c4069f697aa7c80c43e49c350f1f50733df4b)))
(k 7 12 0x79f407eda7410c7676ed5c6b879f4d71909bf0df3a3107e8e118eba747f5640bd95f433d3e4ee6786be8480f0d310fb13b0a0fae0d0abda07f84f74eb77d123476db1080f9210592117b878631a3da13ac8477c2de09d7a65ee07f75c1f7c2fa1deba13ae140380615bcc1fe07e87d61c5de147d57b40f09d7c3e8fd83f6de21f15d33c3f43bc190780fbcf0fd1d45))))))
(br 163
(br 174
(k 8 12 0x2f1f3043c20b4552fd5d2f0873e140ba5fa1de3e607ee1dec34d2bc37cae87797ec29d801afa9b9f0a13cd9e0e1753e40f1f4bf53cc0f17ac1c2a1821cdb3e0c0df28b365fa0bd75f8622877a6c29d83ecd8c61fa0905ea7987ab9be514bf43e8c52ef090c2968f9eb89a0c42f188fda6c285d4dcf0069198a6818a79838ef7e6c3ec55215f40f997e83e736179a7e16a41699a7c0b37d1f32fd0ef1553cd76342fd341c1f30423e63b0ef2fd0ec2d1f39b1129f45850f87)
(br 168
(k 8 12 0x61bf6b3c0bbd7ac23e625143bcb41cc9f89451cf13b25b7fe7717e5d0fea68b41cc0f687978aa4becb57f70d3ac1c0e6765fa770c373afe9683a758e112c3f49d65a26cec48ab8423ef52731523da399ff81ef6ed328ea197e8778f993633c7443448778c43b275a2867d7bf68ec554eb3f74d0ba763b81de4d9d8f9a77842d3cf0861de048754b456b12c3e67c4301f71f30efa909d736bb89007a2cd8e843a2cd87782eb76b8ebf0ceda4bf471d484fc497d889c7e34eb2d85)
(br 180
(k 7 12 0x1f0e9a0e30c10d1c3c753403c1f0c1dd1c3c777e6c774197ea798830bd41e6c0ff03ec1d373c2fc9b16a3edfcf0c1d3ac9b05f0601f9e9f9bc30e954bf40701f9e9f18843a64f8c76f0c571943c742e87c85fb6aa9a05e20ee34eb2d85)
(k 7 10 0x1f3d90fb25875979c218d3bcfa2ff386fc3ec976620dfcd76268b4aa2f5855105e96178bb121e178774eb13e8a168bd47b6162413cd3bc7b42758f6bf988b0b520e17e93ac1fccbf53cc0eee114dea4eb2d00f770ef2a53bc77275bf997e8f980fd08afb365fa2c8770f0903d15343f2d854387))))
(br 173
(br 77
(k 7 12 0x6b81f3a07c59d2c1143d9c7ee2ef3d2742597e807b59d4084b1119ed4bdf644b096873a3d1ed044110f25a2cdb890610822daa7787521af4dd698a212388b361f3a0fc47e39d2f45f6e3834b0640ca7fce833623aa5819b127f912274b0f9068196f126de419a1451118a7e1bb79e0c3f2ef3d03)
(br 61
(k 7 12 0x71204223e626d947143831c408b36e33a4b08c1825dacda047cd7b40d04496bdba2047ad9d4f9274a29a6b8df286b6748410e743c07d0d6a3833ed8194f3a19d4baf1c4451c446c43fc87cd1437ca1d6ce8621887c8343fcd781da3f68a960716508e1e8a873a10ce2ee38b3a5dacd8e87e00b8974d71c76c35d143d1c0d4b9d55)
(k 8 12 0x3f47727988ae200d334f3830ff9f5ce8fa822b8bc8593eb1c55674fdc0188e00ed514fae77a49d0181652c74aa03096aae33a3f601801d78e84b590f89067d6ab3a6581c19dc4bd40f1d4f306507a18ece89617b45eae36b07367da2d66cbdf7c09e61951c8b3a87ce0e071431fb4f308a87cf0600ce27d61956ee210f3cbde0c22a19c4711c4f4711e8ee450fbb5831f55ed043d70ba3f61f707a201e8e8a26d8a8a15d64bb0f479d11d3e0ca2a880f3108e5f0f450fb1d4d)))
(br 193
(br 77
(br 43
(k 7 12 0x869de25809741d52c76bc70eb8469619d8c0111b6e3fe11e13d71064a76dcf784319ec68b74303d9c0203d6ece0380d79747ec0f22802927088a9625975d7974bf61403c48420f6712cf6e30ce67b3022261c1a5641c043663e71d067b15dbcc71afe83b38f683f521888108778791caece3487d0f2fb01e111c33a3908473c88889476711cfa790157454eb)
(k 8 11 0x7c49d258931a1630ed70f066af9de103db3e454b1fb8509674c287e81e719d9b002c7450f612d147c67cfdc2fe8f88dea3f73a9d622b84450fd04327ab157b61c07ea58097e8839d01e4b3396f073b36004ce3e27ae216ee10fd6e1e873a09db7e11f13d00e07e97e80f361f0e224042f71b3a5c281f7449edc6ce1655b3a7b71819ce838cf07b3022261c718383bc04573db8d9c7b41ec3bc04e367e14ebb5))
(br 61
(k 8 14 0x258ed78aeaab218c3c69d7957852400aa884af0f45021c1a481e8aaaf207db14eaa8fd81143bceec6bd745d0874922bc830a1b8811b8b7a8fd8249155adea3f70a08c1f1ed43839d550498322c392cad27c97c11c1aacec081e2589f653fe9dc771157d6141dcffc0ef4f57d4ef872fa18fa3b086bdac39d1f41f0f6e3144b08aeaffed15ed08a22b7ab88dea77863181e8a3b0a2591a25a3c3877808275e1b89c63a4392c3bc61a7592c0ef8783679bb5)
(k 6 10 0xaa925d03f4ba0ef1541edc4ea49741fa021f503b24e977844d87a2888013d7483d1ed3e869553f75d9101c7d1785d2f0ef1541edc3ed07780da85f907d83f403ed7e47f40f0fdb59b09)))
(br 203
(br 33
(br 144
(k 6 11 0x4347571f5a34894b007121f47e389f5ab869bf3fb83f78f58fbcfe2867ea4d89e686618197882fd9b710eb470f)
(br 116
(k 6 8 0x17e8ce5a4e09cbf43393a7cb43c9b0b3365fa0ce7403832d3110c00b09085ea17ab08c865670093a282fd810fad5401a798fdebcf22d08427ad09e7c3959d3e403070f9bdf)
(k 8 13 0x27ae1404086173c3419188425769678182287a681f3609b2fd26c28099d84ec19f086467866140400f086422cdb281803dbb5c70a02671c242570ce661e8e7600fd2fd3da4a3806672706d9387a480d0f3315eb47bc19f0827491651c3dbc5ea84c21fa387cf97e4d1bf7e47550642b97e8ae9fdfad01e1d68b36ca873a0456304cdbd81f5aace8192701f1ad22a187cdef8270908e1e6209f43270f454d0fb)))
(k 7 11 0xd22fd03e3c20f88787ec1161554085d514b12fb096ea58a49678ebcbf41c59d55ee742c43ebc1d55cd62748f7d7470faf4507c4aa5f0fb4d13ae241a76141887ee142fb27422dda2581ed0f47e303af070b388b883e283855f2d))
(k 0 0 0x0)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x20000000000000a0000300000010000000080000000000000000, 0x2002000002042002002080082082002002000000000000000) :=
  (br 37
(br 113
(br 99
(k 7 13 0x27015b20d5918818178fcac83f262762c92c0280df82fb3de95301907064fc4554230276500c07641a45e31080781310b2461967c404ac87e88462fda0bcad0123c34d184611acaf7a1e8348a6a5f62b40e4661002460b7e1890bd801d917c8c4b90683d07d9598b13)
(br 95
(k 7 11 0x59d8f6062640d65cc3b018084c8481af680b2c89ea027601c7fc3580d086ba101524bd32078606321b4ba9380600ade7612020be40c9e02cec1903ad73532a82b828fc32ab861ad7f070d0248083ab80a46120327efe090313)
(br 79
(k 7 11 0x298b206565ed1e0e0d606a309c088b1e97002a3978b5f11c9747de81610eeb098cac0445c4a868244c741d2a84608b984801a3154451c1c090a14c84e8975847d1c502723091d0305)
(k 7 11 0x146ea560b802c502c02127606818096513050055247de984a3d302f33bafd08e8aa61dd1af81f79dd1800975b140c00a8eb4b277a200b4f50d17024ec0d0306442223a0b2e0012eb9725c240c72ac8d33b01afd002760c81e18c932848cafe261f78814707a330c11018e88707a32b8b))))
(br 123
(k 7 11 0x21c308c74aa9a2a402110745d357408d7feb4de018e82e03af97050060bc9cb231c32aa68d84e2e74c54805644b9082e8ce41ec0d658dbc390945492e88063aae0724b2e0b85e4ad24663162e40403d19f8022e0bd54a902f0d05c1a8d19287215eec010d05034f)
(br 143
(br 101
(k 6 9 0x1a0e0c42c374348c0d57013b09c230d09c3f0b611700a0e02ec8d63de08c14340c571ac03d9068fb861012713)
(br 89
(k 6 9 0x32a3cf2d637872d6047b24569311b00b6b078b20fb90ba790f91990078600c2c2e3a08c1a2e263f20ec309dece18119653fdc631d9131b09)
(k 8 11 0x5695a720163fe76c60342217070740bc33b055d00c2601fc6429dc2cec03dcc441c088281e19e806252a8188082cec0503c301f707d9128f256974247ec4c6c0747ec3b095d00c03530710b0254cec070a01929ec780f8d05f2fe3a9e635ac1711ec60696142ee260b8d61197788b8800977b0c4ce73c88838d6063603a6a0ca36e60e220112ef351d17124ca1ccbbdc403b99a85c0721d692e2125ccd58c0da483501230d03052d)))
(br 183
(br 111
(k 7 13 0x3b035073d130353d39d7e41c3d032d04a97ac37445eb112d08e9a2fe9680d1944cb4d79c07e48e5de5a956d13c24743d688093d1308a9a5d15f7f2e04a78ec887a1ec780da420e713d132b4238d5fb574753408e5f95eb812fc1121239e839023d0311c472ef1fb439869779aa5474b6d4019e847111ce5a6a091d01961093b53)
(k 8 12 0x1a21324532648316f1971f9ab1340983b6a3f225f440f1f918b5d0ec0c4fde2c7e091d0645c89ce58427b3ab4f031119685a09dac58f8095f9001075f90fc584c59839163e73a2c733f5f92d811b00f21d3156724702c278eb6c855a7f9a4b514d47109964cb2a09c45732d1fc7f2f113c7e55a267ed60644ea2470042d2c17644388083c58d602d7e4353247a457b7441f278594c886e2320fb5847ad397b5310c2880918add92713093d))
(br 63
(br 213
(k 6 12 0x1ee7eb439d9e8131a6064e55212020f3b3d8f4b84b131d4fc13050341f1321c1f1fb3f1b2d2ac0648732dd1d130da267e058196d135188a0c9e8aeb95d013b4f)
(k 8 12 0x7601e5d6064bac3b4f58c00a5f602f1818d30d13fd14fcf427f9e8d9683b059702c060557b6d3f0730b1ff369d80a061da0fe0cab0267de762a9fb6de82b5e4ea7a1cae9d87a06029e00c1c9d8484b1cc140cb4091a4afad15f5b3e3c603c2c4b234ff8f3d0966fb0041ade492d1b04c118ff804da761e81a7e381b31ea3fbd15d4f03c858ffa784c1fb4d4b4442fc465c134f132bd63ef07e492119acbecdda99352d03051d))
(k 7 13 0xf8fcc5932098fa6ae804dddd5341a813077b4d5d00c70c18df9778fbc34d4449921c28c1cd434844c0d0637ed5eb1f7b88430845f6a77ed6326434d40cb414044131f0442e2d74aa2a81304c063d502ba9e01a9a2288a9b2e2211534bf2297e9b2e4f03079454d1b51eba378451f70df4e1af2094f1305911d))))))
(br 13
(br 125
(k 8 14 0x4c1403f99f51ebd1017860300db43dc33075fac33e5b5053707426ba0384c250da3a260a3f96400dfc721ee72da84a7281f381e03d19540f2a9a84a1c9de1b6829b8058e9d810da8e89ae802a99fd86e532f3007bba99d80c24f5ec0b66a6484819e8032ef0165deb64137a826048095b1ba080bb53f68e81b881d475012ef370176a3a46ad819a8296835855fcba7a034f78602cc4942c97582bac9fcd4744b53032b0153b019e813898aaf83e3b5d098b)
(br 180
(br 146
(k 7 12 0x2645e0a4c8a800d3828aa00c157ac0fc82956ab32065e7086bcb41475fd4417017051d2d06d051d00aa6768a1604f3bd1017352d35cdcbec591ca6e5a420a098aab89e550dca3231b5941d7905390366a004540c278dac78b533b1763f20e9cf9cbb0eb0e6bf283991709)
(br 160
(k 7 10 0x957300a668d007138d730c43de02ac88afe8d0134d1682998fb9089543469780e9d8782f13b0103e64078a792765e459860bbfca6836dfa3462c9e0bb4ec4b86278eae808828e81b213b35310b)
(br 132
(k 6 9 0x5b1a0a31992381f713288621e8144c44048b4aa868203a2664cfa1a34055c05012821cd071d440923576dd1445c14048c03acec054607dcec052507e8bb925e804e61d17310b)
(br 188
(k 7 13 0x734c91c0b4aa8682ae03e642b9769885811c8446223a0589504b31784723a3085041c3f42b81d571887df3216761106edb357130e60aa3c2e91e9859d97817ad8581b3313c5a0aae839222c9e6613cc4deac01b82d9999ffab87301230748239cc83a41310b17)
(br 195
(k 6 10 0xfe2a2bb782a4615c576c2390835d764ab8af1a2540759a9cc3c042f32f230ae862bc68ba2f230f90506c9e2ba8c04cca0acf445751857470ae0b3282b34d33)
(k 8 11 0xd979182402b9202472a0ccde9e0bc6825025e4ec1b41c90b00d9791988461205eb51a2e836b65fc90bc705e6fe279357417fd448c07a285df9642300f378f0431e5a17a60426d2d9ba68ae9e208427ea6d329699821a390805cdcffccc011091d0d1aae11e6e0bae8e68a022e821a76bf28bb920187e979184a6fd03ef112ed1d0742e254103a3fe219f78a9a71891e1e8a21977241d173b0b9ed05))))))
(br 92
(br 175
(k 6 10 0x368054ef4118880400f7101bd234fb2704622e62a80a8b085165a2e15019d5a7b58ae230553430f20a5500a8600e38754c1b151f7)
(k 8 12 0x14710ebcaac2300a6687470708e9ea3100a5bce1753eac5c09eaf2e707110da221d611c2c620f0f46aa60d8b602a3af5807050d9a968b8080583f077a17cb50c0503a0af26d559a888163113d4c0f79e86c2397983b5e0a5a2e09ea60f63c05752d1709c3882969550c051880a4e164aa228cfecda36aacd4169fd9b41c4f458ab352d92d165a2e00a752d3fb05eac0b6d25a909f4606c04050b0f0252fe185988af3d458310b0f2023de254f533b))
(br 70
(br 213
(k 7 11 0x7611909bc78729503c753337023170f11bcf0e07ae047f266ba9a095c4752a4845cb414170261e9a014dc02c24ed4c09848bc780e370030e0f01654a909172d3d04c4a03dc245c0707bcec2e131b4310b258f1742a87b87f20a5d334d102662085c2487024040fd0b531fb4f)
(br 257
(br 89
(k 6 9 0x1b9997405d747c240ec047c03c701c093581ad89600d94fed609c7c245cf40f98807036f2b02e1204818dc032b15)
(k 8 12 0xb9e95a023bf13093d1502e2aa0828119fc846660a6e2085c25004ef0c26ba032fe39c305e1c1e7a9a03a92aff44220a6e1bae80a029b812031504226b60244c0953173d8f0195ac1206b60fee1c1e0d48eea1f09173d00c10819c4dc12b8a0804b98d41c8204932ca062e0a5a11ccc335d0ca1ee0b82f4223334381eba8b84968252b0a173110985c1c2308c940113038f4f))
(br 224
(k 8 13 0x3971c1f71d00add513689e05032502711065b44c04e6b3da26020281d513ef03e2f10e4954415472eb0629e150e4160c0e8a84818758874f082060a0723fed3038d05e073210404131117c1bafe184626062ae61445eda064bc0c0c8759cc30b78c2b63ee0276002a232009452a2884602bd7761061d6061c613425c91cd40411d940446029ca893966010654c1182a35325a1660e03e7137317)
(br 101
(k 6 10 0x2bcc884cc1d84db413110564e063de00c9439838891857750baea1ef090ae0e130dc7bc0c040c8491c23578701ef0eb3981802760ed76e3611710436818e8e75d17250b)
(br 89
(k 6 9 0x9602d6c059aa545dac02c95a49605c2c06de5609882718c45c7c0b017695d558fc89ec24131a57c072fe48be136483a136959325fc5f6515)
(br 95
(k 7 10 0x369db1c47e9d84c5c3b2a84c5407898031500ab205aeade1a6863829b80309d8813322a0181226b611cda6a08c4c245e3c7501c050481ad81e02ca86b7f00c14d41aba9925b2581e5b25a76978b945f34709172d)
(k 7 11 0x47b491f5a135a5648f07f2b21fd99872ca9a084444a0ce34422611a6a220192ad84efad19a090207c87e88f4efad03aea1f610998b968287f6230a30b2508b69625888a7c5025a1bcbeab57517ccbea1cba9fca682bc0fa564118af030bacf4b48237f0515370dc1108c5c13e742816da9a095d)))))))
(br 213
(br 48
(k 7 12 0x102363d01d84a882c1d849c9ec78953321c13a599ae855a90176a41519d85c175da87ec2e263601786b67a9a0ea4e1959096ea1b54484cc10c011f741a902f075b130ca3e2e3609826b60980e1f01173d2d1750e0b154cc53198a629808c5747ec18cf862bb1e105bd41371015563d172d4f)
(k 7 14 0x3d019aff958098b878cd74089982e1e6e0a2543cf43b0b84c6d345f06e0aba1b9ec78132d8dc2397e41c874a824745c141d594122e365a158166e0c47426558dcb45d3c3d087474a813ad19826098b87a1d7454844cc170f370512a1e7a28ea4761705d74217131b4d05f370501e6e7b1e1b88ebf62715e6e5f209aa855510980a55871742c15d1954cd34551fb4f7f5))
(br 59
(br 224
(k 7 12 0xaa21303826da0286c2a06d6c2a26222083acc307bc741ba33b0591b151301012e604f42470eb0246ee60e1cc54640bc124718b9e1815370c53c74260956c6e5a0a061457ac1917e5cc2506288235d090065474730fd60d2a2600ee6310851d0607ca82916651b0c91f98b028bf21f1b092d17)
(br 77
(k 6 9 0x2f8ba4424012662f560ccde226e9e00dc401b8ad8117137000b997783823d8b78bf212060597ac123a2e0a22c0c3983a08bf26f255941f8b2fcb61f09171b)
(k 8 12 0x169a1537458169e2b53516361284a5ea3001170b1721fa029b818e80a32dc805a1574a898ba3d0541316058eab9034fd12704c17458d85d1bdcdfcae09ca8471e0a17474243c0d83716de0181c3b0bb08470310cda164a1b45c4c2f9bc782817e47e62c5c45a0e1874240d898956bc9077861b8e84da40900d86133d11cdc474aa6a3c1455640149e164a058e6a2010e8b916014947425c30313c2a266208894151355)))
(br 77
(k 7 9 0x1806726d03d031b01c713c144cc841474011cc038d89888093d0e46c0a06b600dcc0325410360db9dc85d8d80a3f202461cc04090fd40f8480e75a88c80fc849e83d0920a546c33052717)
(k 8 13 0x22a2ae9e378e4298ddc85b03098b0265f2ba1553c4f5d2e4150720664808f593809231997c866620b87c5b48ca03d3407a6b28d81fc54bedec3908c263cf447a989d740d83987a31eb024be43fcca986f1b06c243e2efc0de0a691bd95346c7f132fe39190de02467a1cc3ee6634dc8bb6f179182a3316b203a061d62507ca639c0427511d170a23205c9dac0e4623eea21193908b65e261040c4111044041317730fd))))))))
(br 1
(br 81
(br 63
(k 7 12 0x2a4951e6f013ebfe2e3f23faffa0f63fa8f175f34d16ba120ac0fcafc7d6ac6e3fa07bc3ed17ab110e4059d8162ec204846621a1b4e5560587246624ba29e2b4018b1f6857c581952771ebe0c23b0f9f9f68061f8f371503ed375f0881d110dd7d1c0e474441f69bafdf8389b8123a2e3a82ba1698742c945f8fa818120e4ae86353ed3bd105)
(br 77
(k 6 9 0xd6360dc88358ba783931358d812b7a8baf446f5af054101747109f68429da07e417211f51fd1bf445380345470828f105b45c87a4331d4b11f95f3d10537)
(br 203
(k 7 11 0x37b06a063ea31003d7fc332f91f591107457424111740b8b1d80215858defee0486b9d382542c5d4402032708cd1089a682ba02c9423d1087a4dcc53c4a8b8087a5bc4f5e06017a663032b150b2160f04a1604939c8762595124123217f5ee65918902370f12a2e1198c12064f7de104ec091386eb20dc84c40d7ec378592aaf04b98821e312f305)
(k 8 10 0x1da7837050482b0dcbe404119b98a7bd856011888200f9cdc14589b83b2eb0ecd40401029726eb21b988af48020098824030b806170106f7e01314f0592fc94bacac821040706066b231032eb37051f50e2189d801a7138c40c689d83ea0c5063eb22060a6e0dd1cc60c65d602bfe1ce642fd0b4c07445455c1a5455bfe8486e1506f2a9e09d100195370d902019b829166f1091f5175ed))))
(br 89
(br 125
(k 6 9 0x5f17c019edaac8a8960ccc4b36a25bd81a12cf6827e1892e18063a5623cb504e3d7c54995b09)
(br 180
(k 7 11 0x311b062c71b12cac7d4259587a2b158f010b0a584923315d4f0f4298f591c8216c7ac8e4191990f5ec07866640e9f8bec93b0b0024613d4ec3a161b6ac645c7e41e8b904110cc4d6c6c3123cf40fd5f1509)
(br 92
(k 4 6 0x422ba9e189584b2d1b)
(br 224
(k 7 12 0x651892c4b8f2b0977e5916c1c04c1ed41f1fb48968d8875d19a781fa05eac235d1f00fb90cd7d8065e25ca0cc81fa2a0785dc949032cab207ec443e5a36120ccac4b3580f0cb6efc3159071b01307b548968872f8ac782f9334f8104ada96d948d7f6b0cade4b47958ca15bf8a86b334f02ea6413d957221cd066408d3fe3c0fd5f1509a7)
(k 7 10 0xb8d78e361b958562c8ac781f203e41ed5225a0cda24e314f0178f6b12d1e560adfcca2a0dccc0ec2d85753c02c5d1c8205d4c2755a08f8820b2ac7e44f64796a7eb026e29fe0fd5f1509a7)))))
(br 101
(br 180
(k 8 12 0x7208f745339c929ec414373314c1311204390fdd15d00a19c0ae8052b491741f917d82df8626ef62a834eb69f241bb78ae1c8c88eb54c140cd3955940ae9d246e67d234cf43914f242111d88285b10cf880507811567ccc9f0287bc3a414dc8594b4298283d3b0100bd34613046720153bc468e0bc50aa664cb4c7bc1bd3816f49b846a75a05a6fd2920b5e0c85615a778626e420dc155db40b8c83d3b14c2a26ae23098f)
(br 92
(k 7 12 0x7605b68ad0b00b6b47249c8430e29c0c8c1408c169cb9535d0230343825050ba704a166201504e95b2d07da8f3d9e82301bff84e05865b4463687feaebc6b0c979f486bab0e68e06699ac471fb3f1153750277524aa815f4c08fe436aa9763e9c8f2d33)
(br 213
(k 7 11 0x5d0b310cd54338100fd5d1be88ba221f20cc3dc3a848123fa1f88a99769c2a8aabe6eabf0c4dc0280aea8215544ac31377f5056ea37810cc338100a2f30157cdd4ba7f34ef6324661ee0282433530f94096952419b4122e0587bcec370ba822b1fd1e92886071b46d111d138f)
(br 224
(k 7 10 0x4608c140c47870aa1715a48dc5a661997e2988ae8052b5f8626ef6248dfa45d1bc786519cc866424f8cc7bcb43e427358ae089099815650104a0a46018ae033300c02123de08c7333570ec01170987a7)
(k 7 12 0x161240da24e43aa8460b311040cc5fa4dcb407e8fa82fb40e89023ea0a32902661ee0cdd46e9987b9ba2fc45d54cba3f6199225d0ba0abe67f202c1733e70adb605ec34e7c0f7819bba80fd6b02415944892a2f021bcf99f484a3dab8d68e2384a178a11c17513307be0c250b6d00c098ff8444a5d65c84a167de17844fda25832e42547c3af0a15713098fa7)))))
(br 77
(br 111
(br 163
(k 6 9 0xd808441ce1a0c13520e8fb4361a0686c218865dec6e2060162b97e3874fbc10869dce25d64a1325dedea068610d8f90570d8f9af0917)
(br 83
(k 6 9 0x1fa1a11437a4be6a389281a166bd6009a86e88020e20db3a2a740b88b8be633641a06843d3062e17846620b23cdfe1fa8fcd781a256d00431510c60d2ef2fe73503)
(k 7 12 0x20411eccbf259cac08210e65f7ce3d6e511c34f41c5f91e818b24785816570243e640598c3ee3407c09dcc6ea198fb51a0ce04337701606c6eb7de086e23503012ea26bf603f594665e63a0d9dc0b858233207a2e3f2062a87da7a361a098223a2591c0d154c0689406d981a6a09171d06a1a172a404ab8d5cc441c2f06c7d4068d84ae21757036cc7ef1274d1e1fa8fc9bfc25e735035b)))
(br 99
(k 7 12 0xbf09248092c24d88554901c902f6aca25892af33ef05b49078fc44bf078f8fd83f6aee4281f5eb41da8668232ad800afda8071f6f11950432999ad6f643f03e0f6a35a096dde042305bc93149451bc42af4a080f188cc2474999798c932f487cad87a4102402395b910cc3209bb812863912cd3011ce3962e91fb530d)
(k 6 12 0x481ad91e479a8d6ca752d4245c0d65f7628f7f32ec85483a3ed40483ad8dddc1b82fb4ff537f4514c09190fe805e4ace98071e379b86823d2c1206b637633d)))
(br 69
(br 95
(k 7 10 0x26d44c048187d40241c0903750853bc4d6c0fd2a82307018ca2d41eb43de84569644ec404899566454029d80a2eb030fa805ac83cec3798bd320a0786553729c962f9d69c4af0dc049d8335a377eb0d4ff53)
(k 8 15 0x1553e02ac83f77e14c5f25f31fb08e0e0d0256b4f5f5a2beb40a8a2a17c82418b8530b2f9dd683e5f650bea0f0d0c4188685831575f52154c943b1b69c0fd902d141b76b234edd0461fa2b0758c514944ef1957cc0f4901fafe572f0921fa2b02d6c55390eb01e16065fd4be61fa155fc465615e9cb2429ea074aed4edaf086d4c437a4470c6d41388cc6bd7c00f469251b79da876038501692590fe5e4931af062421907b6b1829b80e96d8c7ec2556a14db0201e92766e095d))
(k 8 13 0x8eb20a06032952382acec80080c154d142b4ecaa0cb8c24b984c85641434651249559052fc0147ad24655981d90ab5abf1b6c902a98c524192548462b21a00a763149451b1621182d3fab21a15c3e5622a856a6fe23ac8285f084ab03b20c9543594dc20a0410c08bf139115ae8aa05d6063a03d18031d32e8dbced4250570f1d03e701d85909883db4dc1415414dcf41dcfc3f63600239029dbb803dd7cda2a74e0d173d097b))))))
(br 101
(br 119
(k 5 7 0x120d208ac06ad85ba91115d041c104cce6220d3f05e564125)
(br 161
(k 6 9 0x7ef22d80e2a08c340d2503a08286b25c3dcfc12b58c5b4369d828d62a4465c310d07370e60d472a4e41c545dc029bc72a2a9832525c8a0d3f2b)
(br 203
(k 6 10 0x2ddc570d02c0b7f721c168a065940b2b0d0570d030b84f5053b01a711412a3f22e250b5105c042bec84a2becd3872099722819381c842466f2e228239737752b423370531)
(k 8 12 0x1320601c350495172cc7ea6500caebc42505bb163812832206358140b95048b8fa817970ae061b8b637d13b0b86843e987bc472b868185c373fc837028698744ee9c0419802122e0957ac9205c14091efa103270059c88cde5c4b803251f5377502c230d0166e4a0a6200e64232f10073201978768460b08c165e06cca080f782ddc230d3b0182386818320ca7a9ca072f3ba701006bd62840c4a9ea4082503a72f271d4370531c3))))
(br 89
(br 117
(k 7 11 0x36b6065586d040c53bc7e4316c8346c1fb01a360e3ea478721652e3f23fb57a22e02cec1b0303fa0076604310d1b4117c0d65e6cabebfa188d8ae180f993caac7431cd4440e547646d0d3f016e60f05f1fb4f50110c5f01710015f15d1036025e6313b09cff23fb2092215a71841c5cd0c02bf2e324e499190d1753)
(k 7 11 0x10b58d20e4965c074b2b14c412d81f410d262b60e2084a41c33754f1c6c398064a173903f32e6e03a59ba19a583633690e44a5485c070611d18a9244e4954e5cc4ac7d458cb97c0abf9e821030d2c95a94d6420a9839031d976f2584e069b1033357312b63))
(br 81
(br 113
(k 7 12 0x31b440c00b1ff03e9af0fec644601958e70b17584e5909051d011e89b9f8760c35a76475f0917c19158dc6980af81b1a98114fbcdcfc2b1b86ee310ac82b179d789f472b9b8f580e63d206f5e0e3f63a3)
(k 7 12 0x35a08ae068c6c57a042e2fe05a2065601817038306f1f503095c4bacdc08e0c21072b15e0e6bcfbced040701a0f061d8af079101decbacde8c08a3fe3edaf411be44630467db5e6e1bcddd20861606c6268166eda2c9bc211100337208fff4d797593291091d00b429d9f68016f612775ba20fb6b43f945af03baf3ed016dec63890463038310ae27b2eb375305))
(br 69
(k 7 12 0xaa3f617c63f45bb32b8e200d4c0683d1c1807bda1e1c7589201fafea472200e7df4618e1bd8036304a161c95c6435bcc0fab0c0c068180f46f601b885e3aed40580601876c8807a498d9ad886730a0740c1e28c942c030942cbac128161a1da23a1e1b69b95a71688aad30ae766181829b807e894cec04b883882e8a981ad8d153173d)
(br 65
(br 99
(k 7 11 0x2e01a7e822b2dd18590d550762a5b06b81ad22a0e18693100cb608d6466821d8b3b30208cec18a778bd043402cc4eddf0c110330d0741550917f0222831698119554ac1cdf8aa661f88405bf59410450fd27efc3e422b4b5ccc3103c62ee45755b1f5)
(k 7 11 0x94bad04229fc97fc450f92b3180e838880d1d030910d1d170905003ad6301af6830230f9170663f2817b00ce20181a2f0695e700c0587c85c497b0d6d1f50190da31d8e2105c60c571d0363053702d848b8fa8f601884b63ea00c54b61386553d))
(k 8 11 0x299d97eaa1a2aa2810e1a8d64329faac080503154bcc427a1fdc310d59017013108d0218a2bab4962166c484560a6c8aa1aca6e00d33a30346d0b252d4da766b8322139cda7de3a066e00d4cf4408d805f202ee76a60035b4e0d173d092b4de2810fd8c2ac08de2812997eaa120171422b49f9f68d80b2c892027604e120a06014ec06a6553d0ca7e1943417e70550d653fe90beea589fc5f50f5acd687603056337157b)))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0400300000000080000000000000000000000, 0x2042012012490010000000000000000000000000) :=
  (br 125
(br 111
(br 117
(k 7 9 0xcc19afe9fb93282ea05e0401099ae2e5fa2a0021e22f410021e228c3c43ac01131723c5f30bcc1d62f1f9010b02c5887883ac262eeafe208014f117e9628f05afe021e22e0695f353808fc858b11987880bc583c73466d2ea098cd0d4101641e717997d)
(br 87
(k 7 12 0xfc8b67d69a245247fa7e201a0fcf39798ff536b4238081f8929fe85a28565b2d7f02c3b2f05e76f21785fa1d2dcca48812f70765ef1e0744c2e059d97e9febe85b0b21c1605fa3a05804bac5c0117c42cedfac010e42e14ff40f07fb0e3f9ffaf99bb625fa633774d70d0981f89fec3d1803c3cc8b67e20a95e7e2bd607e22f0e1f886975d980a9d8424a1a5e07fbbafad70165)
(br 77
(br 183
(k 8 13 0x3d797d800b28e87e8e92b8b01bbf8697981a134932878f38260b11c053c41bf436cc0d0103e2928b0b3f10104bcd2e1aee17984cdda6a5de09928266901e2ca029e22083c41d60689883325fa328bf42fdd1106bc3297e87b9f8af588d0261a92068250d5fd097a594468ea819fb0347c52400c2c595e068f888d0fb3743e7a594bdf9c00426ee1a8504d96254f700f6d7584c35dd964cc2f397e8858b21c66ca0044a6a850d3f12eb)
(k 7 11 0xdda654f1095bd47387885ea732a789a8181f883928af2bc68cf7b948bce1e26a066e21c7f1b6b1dd1f8b2869780d7f3e8742c32a78825e70be7bdbd40bcbef9c3280801b12f4f135032b1861a2513c40c10868c379cd01865578bf4342370ebf3425039ef6f501b86cddd032f3865e73ef0d25074af5ebcd3f141))
(br 67
(k 8 13 0x2c51a7f0fc434d716f4c8d0d791fc8d0d11e9e23f1854901e222b4d3c63cff40102c429d85fa4a238bc229d9feafeb7a8421d866861295858ff87fa24a683fdd7228766e5fbba038bc372fd0f46e927e2fe00362129043f3150d2f307e2e741134ac0b15490d7ad4d479fec682a1798029ea47d3ac4bc4d01676dea00b2fda7031ff0a9fee99758030facac0fcc34bcc0b49150069a8f3fd8d0030f2f04a167fba6018bc37047035b4d2f31662f0d01992169203c40c378f3fd7f35)
(br 197
(br 37
(k 7 10 0x742c0ec28ca0e02194044c2f19b0a699781d6590d011163fdad6e8d327f8f56ce327f9febc859d81a1301c5d7661951c3e97db8cdd650d0107fa8bad0b17017bf897d8b22497db76a9c45654d07faaed057174e654f116c563fd7f98f03)
(k 7 11 0x1fe5e43c65c3eb00b993eb8503a078ad9dbca682a2b05692530ca2e9b0a7904c128788b9fe9f880ff40534ec9714c3ea0bcec651f987fafe069a7ee9e20062c068ac043ac0553595a425d251617327d605efe2dc6b4e5c17038021fee98022fd73b01a687880e03928252eb0380386d988e035de2e194bc750b05e3f279013b3f1af))
(k 6 9 0x41264fac0fe8fcdbd4412501a826910664fac1d42c7fcee2c035bd40e8201a823da20cc9f581a3fd000a29fbbba7b846b1d0434163fe769a104941feafe80d41004ff5bd40b1ff3b2fd))))))
(br 113
(br 96
(k 7 12 0x4cae83f15d048b8bc0b999ca4743a305c760385c1759fff28980fb170e62e8f6638c1c01d0cef94bc6fd2a41c178ffc3dc993eb03e35e0f72341f0cfc1ff8b817ea83e184a0868a54f9f584c6b86a088d3f30548bd79f9f3b948e6a6bae80bb945e23d60fea0eb8480859cc84cfac27c04fac261ff8133f3b303fb1a890117351321a03979f82e13c45ecc5e015ddd)
(k 7 12 0x174dd2e99849459f580d07130cd04249990a491fe87b8028b2484c28f387e401dd17af3502f970994941330d02e7e619d681fe876a65bf42e821f581ee77ba167e0832e1a034bcd163fd0100d2f31625e677ba08b976fd3f410b9d8d076059f979800504be741a5323d6dd0b3f970162f9979799240b35e1cff57457816ba493f05d3f0b3fd33d3))
(br 117
(k 8 12 0x7da0023d7ae6fd35c0e6c179ae821b3e1ae3d76209e2a362be643860bb872d5cd410d0cd51449ff8342e65f45d808011ed0d0b41304c36c427cffc269e31e1798bed5227d3c44f10f12d0117026b332c040c01518a90f703bb0a3ce2b4bf5be00a78a778662a4047b44f128f9c4c3c447006b4ff45e6ca714a065981d62f301173ff09de0eb09acddba91e01aef1e06808fcac40bc641ff97a8d8e681f95901f90eb51b1330cc0758c80eb3f547998a73f51ed3ff08b01170d2f30b7f)
(br 119
(br 103
(k 7 13 0x3344a374bac4b3a0981f117dea83dc3f8bef54bdc07c756be9c6e066a4681469c2c6a85c68235bfccd9a16fe7ea05a34037f43b110428999f42ce40bf4deaf2356bc0c2f743b8667f0b410a5afd5032b3f)
(br 102
(k 7 11 0x1461d69f01a3f21441bae75b12f2ec15ee82cbc22dd89fe2ba907c456161a5fa6e88243d989ea289ff859f8a7dd12e0b4f5032167fea25e1661e220ce8823fe008bcd634130325f33e235043eb019d064bea422ce8bc2c34bcc510180659bf5a1c3c53a296cc4c6e8dd2f315a89ff834bcdd9f49)
(k 7 12 0x2cc0759985848a68fc4cc419749077a94480c2ca5a3793f0a758d2c39ba1e5e07962ea079d43a92f625980eb3ff51330b3f00f73f14e858079781f3a832e2089f417eb64998697980fbcc882661a0f880c0ffc7e6333f51069625e56169203b9f875442c1fac466561a4a04f1435b3f03798d)))
(br 187
(k 7 11 0x1440c0ff5fbd443ff4b9e49f331cd966435040b86d9835c5f17d7eb07eb286979ae04a7e77e06eb9fe806dfafd83ffb11997c866865e6334344af21f8812878875818128e89ef44c96afcffd440d2f490b)
(k 7 12 0xcdd5128fac598047fc6503124cb0a3fd13412eb9f883a1701c797b9aa19405143280ebd79a80d25124fac529fe892dea248ff4bec0e741364f1c30d071878205e1367e65f3fa1b875f9a0bc2c41194bc194bf0e7bc8a0d79c3303ffb12f65c30fd0d250413f5609ff9241ffd99044f8bb43405945c17d9799242f09e2170d9f65032d))))))
(br 95
(br 175
(br 113
(k 7 13 0x3acf8233f301fafea2f7038487a8da35c3dc65902bee00e1aeefb421b1086ffa41d946501a671f9f987ef61ea32118ca3ff33868bd0db301e21ee1a80d8d32e18cbc34904f487d609387d21d4bccfde340f1657b6d330212f30665f6214945c687b2f3048f7161ea3a6740173a682fdd07a838618fadb5fd412404c36d071b4facbecec2f255b4847b8b6505)
(br 111
(k 7 10 0x19c0d77404ecdfa24a2c0c06af78033522c8c04dd0bccfc4e98b2f2ef0ec92790433b2f33c978897d0977530240d69f9ce33ea2c8c3513c4bbc34042788d76ff449a86d981ff86f382407ffce6a1a4237ec5af787b091fb80ff8bbcbec426a91076d17)
(k 7 11 0x37dd4b317d9677e66228da67a61b48cfafe198198fc97d9fa8dbba1780cda0380eeef26a1ebaa006ce3ff391987e23f9a5a63fc786d8d332fbbd0fc6fcfa7fa2ec7f9917e9eeea62f5665ef3300097db7f9aef9be2f6cc199aaf7bfc83f53f7b8cd57aea39dbe6a19a78cd87a8b87217b87d390f19b3fd09)))
(br 111
(br 171
(k 6 11 0x179338e09224bd97d8277bd8bccfd51d143297908c32f2f40e356d993700d714354f19d45010ca425eb64cacc4f10117)
(br 179
(k 7 10 0x1dc64e5c71866eda13d48d5d8f683acffc075f181d6be60fd71e3f5b3e3d38785853df0bbd3c461a778ad2c8dff9da9e21e23da01e6a67df13a5de9e21d607b4d41bafbb39f88095a264bccf6fe10be80041cd53c5866e379af44f11ed5b3741ea65152f)
(k 7 10 0x45bc50dc6e97e29280eb4c858046ea7f80b6ff0c979978015b0ae2b387fe0b03aecc022e02c3c47e248854bb41785eb7be2d9f89a899351fe435e7004da3da05cc8a9f58ee0ff9a87e21ed4f1176fd03f1b30d4bc013eb0bd9cdc01338a8350d4351ed8eb06a9e21121ed6ffe703da12354f10f12ef011707)))
(br 113
(k 6 9 0x17b289f8b1087a8019f0facce3283cd816421ee32842009b67c3d47f4568f73e1ea0b8fc320840f17b493975c1d94dc1fb681ea160ffc3ac173fdb333)
(k 8 11 0x27cbec0bbf331f48efe0da7e2724f9983f1678f0f5d50bcc1627d1d14031865edb325583f1d95f9ba8e5e61ea6e0181666018033500d9e3c0fb33bd0fc8dbf3e8c8da598336d352fb5f806059f99df4e4ff4152ad196fbf8760fc3c41d62f770f55337c2cef4cc05a788cb7cffcdf010041768087881c9ff8788758033e1ea2e4d83ff0b01f6177a661f664065c93b0f14f19b190fb3205c3ea789d84f1c7030f19b393fd09))))
(br 159
(br 113
(k 8 11 0x19ef4c333802b7f8e81cd43465996bee7e670ef0c6553b64cb5090cff5cc01775caca56b76343664e501d60d353b01a3eb3500f5050dc3075ef061bf8cde59961a9dd977a7e65a5477659f869b7d81ff5f9d16ff350d47ea1c31d1363fcb1721ea6a32cfd7dc639a9f5972bf03f4d4a1a3c307b30125ea6dbec278bc794094abf8e8e58ee10f472cfc518d5fc58e3b8fe26b7a2f5fc487963a03287ba69a82af41ff3eb3b51)
(k 7 12 0x1245a19d7bca3a60ff4fc4d403e180e07fb92e56ff1d3517ddcaa3ba1f8d42f93ae181d65ef01ea5df665e89d2f3cb51d50a27e0f74e9fec6aa82966c3d41f47e76665a88e9fe8b872cd9fecc8485a518d474268ec885fa1f8992769a813fd05))
(br 158
(k 8 13 0x5c0d03d54a0fc59cff71401c5de46abd50fe0f523a5182cb673fd9b01fa875d5b3d1aa87fa1476c17a3232b4ad8d0b43d4ba650d0519432ac4d432cbad459c8c2a70c1c7fe07a974ca0a0d4dfbb61aafb86535c9670d1505a1ea07fae61fa8e45cd45d82fa29fb1da5d89b3fd43c50327c6532c0ae5e2a1cc81ea132bef9686194b20f57f11799fa87582e4fd476a8b38517f07a9180d9c82a0ece03d4e4ffc65050d09)
(br 164
(k 7 12 0x751feb741700f56039faa8161cdd3282d9c81d54fcd90747b4651c9fe848180a7f0ddbd550bcc16345e8487ff7d607a8fe8058d07a97991207a815bd8d1fd13f43da5e6026f4352e82bf8cff8122a555fc2f90e5ba7f1c90f56ff1f91763b9758b6c51ed3ff1f46535050eb0b11b7f27634125e8a8169a97db6cdd7d050fb0d)
(k 7 11 0x8c3f3fd028174fd548d424027c3e4247e6f45e8a816a48c5c01c8752aa0bcca2460b0e02a7e182dfa3f5584ccc48091707ea5d6651f86a17090eb1967e03d5a48ef49cc137e8050a9759187ea326f70c5bcb3f5167a3))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0x800022000300080200000000000000000000000000, 0x4000000800008a000000000000000000000000) :=
  (br 92
(br 71
(br 116
(k 6 8 0xc6776066224181836ec642764c36d7c50f549c3c930eadee937ef29c7bc038d50f5f1274301a87db0ed21)
(br 144
(k 5 7 0xdde07590dc40c6f7a9086a2891455c60a0dbc6842a0ab86f7330eb03ac03c68fc8410769890f)
(br 165
(k 8 12 0x274019880f9d7111a663887a79ea800dc43c7556205de326a87b8ce87f89da67a0754038e207abae0640c0bb4e21e09d3cc0c3c43fc1a43c3c4dc1ef3c1e0e1881eaa7f9f693a5a89df629d0ff032660d36b3a1faa5a1984fb21ef1a42113cd5c3c5aa5da53803ddc1c0667aade206434660bb41fee20eb032f4d50eb0d6243e3c4d3065a43f30781d6069da018aed207cf8788cf0c9984e1faaea01fe06ae10e783887fab8032edc41c9c3c6ad7b8710701c8471357ef1dc2ef0ffbf199d93)
(k 8 12 0xdb9f348db9f19f26d2ffa00dbdc9e604f6e1e0d03fc0e4c3c40f0193bc6554b4b3f541ae064eaecf04f8697f64038697cd584831dd7c83032719006728393f427fb1bdf6c9c3e748d064d58d611bdc8220878842068ceaeb819678e9bde74ec3883ad5c41906ae1b9e6a9ab6207c8aed233dccce4e345bea806b77d3d885f012c403d5271076e418680c7e4c5f2dc0c0e818661ab7839d1951))))
(br 87
(k 7 11 0x6b3b260dc7ec9db0a27c843727e4cd7044ea7e4cfac4fc9d68332fc9b49aa1fb1abaf5e2fcfb825a21c9eb3e27d450e3da044ccc64e34870d3269d0c99d370621f7263f70a03fc7b43788fd80eb431f10fb11a9f348f683acddf0f82578f60fdce9b84301fe869e68e0cb6c99f5878af067ae0fb2dd501e1f62d37cf)
(br 83
(k 7 10 0x934ed1121328695f03bb79ef032bc3b28af8fd8035108a768c84eb78b681f6be07d8439d5f03c49d5f13a9ff5f3de0607d9628700e76bc1a61df442bc81d1d54be3f61087f2e9db00ce2220d25fefa10c4c3a768780d49c44114ed070a326168a21193af03cf)
(br 75
(k 7 10 0x3a9ee7b13b4a3ff5e27db6698d13f8249a79b6c93690f0478bbc9cf8960d64c0743e47fc0c3e76bc7c403cfdc019305dabfac112dc43fd549d13a7eec10187f9bdebc7ec7b1bdd4ae213e069ee7b1ad780308b8807e43d47ec0f9d710ff2089d0f9a52d4ed)
(br 77
(k 7 11 0x3880cbff8d36a9db8236e784ed85051b52100ff435f09f43b54ed0f16a3f90f0fe4852c0c2aea83ff3e7434c693e03b487810da51c4e1e195f14a699a64dffc1f274111d05de061fee36a9da3e263a9425ce8e81a88a1c3d1a03c652f04289082ef1105ff3a9f430f56a34138784e423301b060f5194b03064419aea82ef830ffcfaf)
(k 7 10 0x181e6b8fa80d7c12c9eee21f238b4a7681e065d52ebc1f10be3eb3a13ddd43ab887ca76c08368fa80f5f0301eab9f261a407ca19a57e4c7c4328fab3c0341cdb9e348f8aa87b3eb0f8afc085fd83275b43dab81d6860603ad0caed30c8f885bc19a80f575034cc2ef20cd4455c01ba83a0ff3343cfafd5))))))
(br 87
(br 121
(k 5 7 0x1af1aaa1ab5c1f65a0ff066463b1361bae00d8d5f72d0fb410bfdae3d87d80fb5f72d37)
(br 106
(k 7 11 0xbf13f26498d544034b43ec7c428b1c07d8b4513f71ff41931fb850a52db10fa5bae56841c31a9680d5118e5f0efb261aab57e10e3ff7a352d1f10bee3fe0ff97b06820890a8203c6fc3cb5cbdf5dc10cb73f75f71ff0ff931fbc11543fd978872f1ed18a1fd17b8ff8087d0ff8fa1dbaebf0d933eb0872d078c981a6fc3c64c2d6ad899803c5bdf5d63b621d3b45f10f10f97d9b)
(k 8 14 0x9b26c87ae5fb4c1ef01f66e3f64ed8503f264ed07e7f46f703f30fb2f1d67e4cd41103ed3ea24382069d43de7d609f0d21d7ad05b9ae08f834e4cd53b5d4111ef691a7aa0cf54d56f7d71bde74088cc08a14367c3c40bcfe74c67aa0474e764e6c643e8f68bc0d9f0de743eb24e6cec0fec98aa9f93eb01ac13d8f86ec1210c21a0329e61a7d61380fd0eb431060f047bc7ec2d0bf1ef5507bcb50c7c43ec021371fb2ff18f273e104424f8bfc7bc7edf7041f5fc47bcfac9f9b870f)))
(br 112
(k 7 12 0x9c211deb84e7fb0fb075b7085fec3ecbc2c908d79b9f2a44e0ddd4a99b573308c3ef3c0d4860c03ecdcd4ec2704f7a07fbb569339bbb548373521110f0bf023303f311339b136220697fb81d50fbad01b263352926331107fb03608fe87d96c681e40841232d0fb09c1370726415123332740ed59d7810ead683b56702106471a212da54b)
(br 142
(br 144
(k 6 10 0xfa07e43f6fa5ff521ef0dce353cd8fa01fa35377d7b14e068410fda77b1f9becdd4b2840b6e95f4035ee6c4dbdb6ccc9b9fbf0dde0e10a83273ea52d8d)
(br 165
(k 7 11 0xfb1a178b6421a79c08a9bb28e0cd80de4e6d96744e87f8c13043fe6e4e7c0bbe6c3dea9652a44dea8dcd43c3ac9b01f50f147cd81778380f6c276977bc9687f8f21829d4f31ca0e5de1ff37260423f619cd8c9361e2b69c0cddc403f34f30ff939b035af4d99936fbaa006271ef65075930707ea6c28baed80fd1ff9d5266a4f37b7d37cf)
(k 8 13 0x6620df8bf23b29b8666a8434b7e17f8238f7b4b29bed847108380fd1fc9e76ca547007f8f6d681b3c857dc3ccf8ce4cb40ea6e1e5fe67998ea2fc7bc3e7cd73646aea1ef33cda11c340cdd96744f909a449cf8ce6c49818420ea1f3aa9dd91b7041a669fcf04dea803d593cf3303af2af0031f600cb6bc2d23939f8d1ec1efbf08d3da7cdfc98cf753701fa5e5b98206d21b88e419abd8fcf5c06c180c9f3f39320cd9039d9b6551)))
(br 152
(k 7 10 0x27c660d21e673a3589f1125879f9825d3be80f50f9f12c7d17c4931143cf879682735b2821af5a43e7e747bc11044b417f83ed0c3b3f32f09f5f1bd07a89fbf9d0719f27b83ec1c07fcf83ed7c4b43c9f1441f603544513f92d7dcf21)
(k 7 11 0x1f43e1fa4393fd3363c83e87c8041a97361fe10b370e8213a3ea061f06d71c11f5c0d28210ca88da2a4640cec179ac3e1cdc2101e941fe3046aa2528061f0e5283fd2d7dc0c818330a0ff19e1f66e07fc0c4b85a59d0b7854100c1d1ff01faaf0385a5034031ff0ff832d))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000010000000000000000000000000, 0x2000000002042002002080082082002082080000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000010000000080000000000000000, 0x2002002000002042002002080082082002002000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, false), (95, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x822000300000000800000000000000000000000, 0xc0808808880088000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, true), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x800022000300080008000000000000000000000000, 0x40000008000080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, true), (193, false), (181, false), (205, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000000000000a0000300000010000000080000000000000000, 0x2002000002042002002080082082002002000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0400300000000080000000000000000000000, 0x2042012012490010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x800022000300080200000000000000000000000000, 0x4000000800008a000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3.result

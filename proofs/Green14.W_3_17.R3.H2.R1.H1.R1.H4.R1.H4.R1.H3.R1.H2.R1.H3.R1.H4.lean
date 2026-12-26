import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 125859 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 185 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4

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
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 9 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 279) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [85,194) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3ffffffffffffffffffffffffffe000000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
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
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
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
def choices : Nat := 0x88262a038586825143d82c1b070283020178083c31090987429030fc0a0a157a8642cf8073fe0d007d3f5ef04843f9f62513881f8320db9438237cbbde01e79bb842f2143c5d22a710e9daf6113d1c6eb130b05a2418b7456e7170a5d833750d5b4301c398762f708dd243d1c90c82db68b606ce07427c8ae42c37d9ea21fb59a6443915468de4f32878483c10190884c370945042a9584d46697c92d56ba31b24f44b1d1e463b1915acc4593572a460908bcb8690f8a64b681657e563a2bd7ac9291dcb44c65938ea9b5f2a4f86248974f4c634268dc513e9e48eb350219747051ac4cab730aad3a6a6233986a14bb14da545a9c5606c3f95cd2c0302f16863539995cb2561716c5b339cd76a6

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
    trail [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x1020000500000200000000000000000000000000, 0x2596c8a09240000000000000000000000000000) :=
  (br 119
(br 145
(br 187
(br 83
(k 7 11 0x4125072222c5f56e355dc7589bf516f0906b93eadea77c34f2461115297eea441251502f4939011830dc482f7708c5d48eb5d1783fa0ea4ad89a180f0987d85eaa9b103c0f098fe837aa6a177541e34c5fd62f5134906c2169756b)
(br 99
(k 5 7 0x9a1a249c22f3096d351c54be907de24acc3f920ddc3fc5b461d5dc22a9b7df)
(br 67
(k 8 12 0x1aff60687f8474904c22c93f813d68d6d1d6e93d20ef47023e8551c0a88db83a71130ff2f5013430492fa3df07f4916d1b5c08b3df0f4e22a0bd25aedc0ff2ccec5b17a4a3b482d24d18499d130b79204cbd251c6c07ad89de0d07abb83b5b1d43ff240ff7f0be4730a9dd991e759c8c24b7f12c84391fd0437d72b48ea132f52f0bdcfed310c2a7a778f42125efbd7888615c5086df6349dc265ea1fecbe6df69ef8e47b9bec1f3fb8ee2f7734f71fdce6ffe0fdbeff6732f53fd5b4983)
(k 8 13 0x492f717c18d31311702834d0d0261fe1cc585a3fa0e4943917f4a4a19161dcbd516698103ebbd1f4db9621dba826bff87f8be44a168eb8e76ee16fa42f254983df1d34607f56e0cad3083d43ec0d04f54d6a966761eb07621a4edd44593f2256981186dc1ce0839110947d43f939af987ac1a4b58268be44a0bc73a2763ea9ea16cc2776609861830f836c40f50269ab6ee0423ea9a562683ea76ea1fe08584723fb259e3909eb061f6b61ad3d49d184843d4bd251c1a5acec3f98fe8430d359fa95b3a266f91661151d261496bb799))))
(br 183
(k 8 13 0x30a0d1c41a39081d35a3ef8bd3f997a8832f5851cfdd346a97a82a7ee07236df61cb7983a5b210451a6ad63a9667e3905b3fd838ddf054470f294b7e11345b47a3df0690f6fb37dbcc0f356b03d0dfcbf430a69d28618534e9437f11a6a1aef8c20ff01f6c27ee9a77321285fa1bccbf418bba3f08977c389bccbf44a03ed6c0f6ab0a388330ea85e34bf879ab58099a978bd2f3904c2b078d627d2236947f7061f61a43dfd0e6c070bcb68e128255b470f1f447ef046dc089d4bf45b47a3df19)
(k 8 13 0x4f920d34e93fcc835c1bf86fa7c974432f2f98b9b0fe07d9745f17be0be41f67fcb0b61f62f074d190e94186a645fa19cb2a47a39b88e4cb4d07fb06420b7465a74cc85e5d3a506b7366ad60fa7faee77952ee56a65362fd3fd3f71dc5a994dc59de54bb8d9de0885acb770ffeee5fa17cd9fec19360fd9df2c5a33be7604434110a8943c46f68bf47f991c48d179acdb581a97817b8b487dcd89a8d7f431fd)))
(br 136
(br 122
(br 171
(k 6 10 0x1be1d472dc2607c1a269eedfa038140386ae80e23d7c978fd806a35c8cc75c1064824dba8281a17a083c485bc8839682f0d8a31f1d69008b63907cd41f1d1343)
(br 187
(k 7 12 0xc2388e4340fe95a614d07190471f136810599038688e15e441c66c44f503912439b0dfa890719351de698300a47831a4371febe20d2fffaa0ec487f89a89191df061b345a4edd40bf45b4fd239fca7b82607c81d7e4470c86246c197e9fc8fa8a30fd1cb067d3d07b064f745f78997f110807835b91d7e45c81f34706b73f969d10bb329b0ec365fb123484d0d242fd0e90f9a3c1028a591072d)
(k 7 11 0x7191060a038ca6833162fc9beb33f92cdbe01d1169d8df4705fbe4e81c5b1f0bc87befe5fa235bcc9a04fa4fe873211c6a431f11c1cef1d5a77e6c238fb7c4d23838ca489b044bf524174ecbf5329b0286826574da0807d9bccbc1cba05191fd)))
(br 152
(k 7 10 0x637208e1f73fb12b4ef2f317d04ed4bebb96216276efca41e9f7a0875d30c5f44c81cc41da66a5f5dc114bcc405c41f11aee3b8fd8907ca1f47dc2fd02f2fd497783a9b71d41e03c457583d301d4503006920ea297847068eba8491f40edc7d2f0f6923424e8a245a06a61782fd7f7504f7e9b70660e34239883fd531d5a7a42f5b91df40f90c83ff0f92fd830377a3)
(br 157
(k 7 11 0x131f4905e8d69248fe804fa5247c491fd0b31fd13f5365f49e9990fb069f4cc813e9026d25fa3e9204fa5362ac92d25fa3fafe0b67f23fa4e93a5fa3b84d056e1f245962920084e6c13125a4365fa3e07f8ae13e999030823fa09859a3f68ee5e6989d1adc3e42504d6fd20986cc8b616c84d30f4707f3fd77699a627d2004bc3a34ec45f3fd130d1f45)
(k 7 11 0x323a87ec1f16c1ddd14d116c3a393f903e45b070e47ddc0c03bbbbc77f4a0c4c9913b4ae907a31dc0ee2778be0201915dc469fba2c4c7c3407cd181f3f928c26ee28c1c2dd184c7d241fb0011f13774547027165cb49140f559f480f067100e1fdc3599f68c37be983fd9f106b73a6ef131f0d0f))))
(br 146
(br 122
(k 8 12 0x980f455b01e927a03d14e49b1472e8a6a0868ab60078d1def4bad046e64150b41eb060a85f06248b41ff19a30237a4883d4bd07a41c03cd3721141f21e697d8300a3b8d03d243f5044bc1e8b46e627a8a61b3911c321783d040f03e043ff01ef4d5d5147504d942281cea435b0f0b68a190643d4190712ed21b2fd2f49064450c9a83a01d14d53d4413901e360d65fa407d1bbdcc03a2e3adc68f8362e8cc4422ada1819f1ad8e4228d9ac68c75b1c83245352f1fd)
(br 157
(k 7 11 0x3fa6083d45fa93d20fe83fb061a63e73490bc7f7a438c4a34734ca48662f1fd2f99b1cc3fa125cc3fa5fa07f84d24afa8bf7a665fc16c5a342b1fd050ed1f74b95a1f461a61e23da3098a85ba32082ba732054ac5a0472d047f4330fa422d9f43d1c1597f96c825b8fd5f7a4c1198a8f8d202b0f7d47022be21f7e9a37345)
(k 7 12 0x5e5fafe3a8225e8a0e04514cc2f46864bd4681e6369fd8f8ee3af7b98821907454722c0668c4aee365183e7351a389524a34c875c11f09ab641071cc94410d68ca30353ffa3970fed46051f40ff4daddee98f8748ca688315bd346b67fe0e5183e0f8ffe8df5cd1d143c2f43c3f90397a28328b22828991cd185e8a2a47a6402978fe80f5209f5c47d8f732517)))
(br 187
(k 8 17 0xf8816d1e9b585407fa50c8e152b42fd0f96b1143e2238a82f2fd4cb5a7a9a81f4701c17e8a247dac2f15264410711c7d6b0a8fa7a82a071ac2a3ebfa3a01a027f20685664612e8c20f52f0c25fa6a51854f43e46b03454ba0a9ad84830c25e2a820f3a0983e8e3e87c7c4835b80d0fcafd21f22bccd185e3e861123a68d065b2622f18828351e9826b710e0f1c3ed1a0cf4248b4bf4d43e407a868928921d1cc8a3e90bc7522dbc18389707f48a5e7ea651f6b00e0fb461f28e9fe0eb460e47b711c0f99b33155b)
(k 8 12 0x3a8bc547c42f59a642f1f0d41dac1dd6efe0e97c3ee650c11328895d238137517839a8011784f51fbd4703abea0a9a0eb82471f0261a8eba88e27c9a978380a0eba83a039a9783e1547011f12dc0bc56cbe0bc404d4bc3e40a8ecc85b1d2f8fa1a28136b008356b2f16c2d88abe56d20d8bc050c7f449658d60e00924194ce583217a283ce87519004072f454f5055322385448f5b58388e150bc19656b1f1d2a48601c04072f07dc8e4143455f17)))))
(br 115
(br 159
(br 134
(k 8 14 0x1586e5c1b690082603d65cc369171d32e49b4ab8ed17bf780905d269fb86d3061e3844cef2f04d5c5e8d80429b4a5c1b29d9978b8171f914c2be9bb469a7b89cb8062f05efe3c64dc99a20f326d3f45da41fb9781227df86748a506590487a95a76dc86957e3b30f0d1161e178261a087b46187e985e27d3662b40ff0d8b0121a520afb44d3ea7f4c0f178085227d32e0483c07f6d687f62f12ac2f2bed12e712b2443e4fa4208244c5741a6c3c35a50c3bcd25e3602e19973482fdc30bd997a9813dc5d4ca338b4f49de69830fdf)
(br 133
(k 7 11 0x9503d046909958125a2094669244822d11e9df13a121be0fe5414f323ce36224d5c260f1c45cac946fc882f918f17a0987c982d8148806825f2aa26f9c52a26dc419954101fc98a8c2409489ece81248a0cbf7c8348904132a5ad66f90c69b94ee6c0f8301e9e60797e9be0f6f337c1f8615818a39d4d2f1c44d8f5728da6010c5be7169170d)
(k 8 12 0x9a1702f6604dac2b17692f05e9a17010041795851a44bcae54178fb8b4a18a2008316981b482c888faacc4c07b4bbc269c8d32a26ac89d88692238e586593d43565be35b88fa92a71166441c64571789b6b033bc95134d1a6d217f78d2261e20fbf7d0784488891a1a7a444164645a2216c690b58b251acc73692f170261a46627621a098669b110246766822c8e6e22fe84c9325c0fb692f6d224d334978a3c393b3952b0bc7a8f24cc32f952d433f3)))
(br 167
(br 134
(br 103
(k 6 9 0x1f13ff80d299924c943213aad19bf0ffeb614cc8b6cb190d07c45907e18821ea4b1201a9f23999265124f91c81e61f15d258b14a1a104b61ae207987c40fc32545)
(br 124
(k 6 8 0x2cc12ad96d18b60ec4ab75a1cab64b370613bd23ee2b54c5cbf8b7924b071e239364a1123ea521dc18cb25455b71)
(br 75
(k 7 13 0xa61b0d1ca27ad186848b90d2cc29d9b5c368c4fd3967c6bf2a2b8ad95a2e7a5c42fc868c46f727a89f6f726d984503d7e9a39108e6212c89d23ee2ce3425bf713a4a4f1c71dc1e4f56589fa45d73fd0d8f0342286f58cb0781f46186def36cb6bacf9434a43b81397348197a4dd307989a894fdc325c3d416b5da46ebbbf97a0919e48032e76218571b3b4d21e0fd47f65f74f7970db3e941)
(k 8 12 0x3a6463c52097a5043311424d74b876fe49d9c7866821a0a7d34614fa5041a7a64427ac89d25b46114973be9413f902297e988773b22f4b882da313e2197e9d87f4345715b09f65ba8d3f53f1227da7cec0f00a2c88e58334ca61dbbf4a0bfdef8a606cb80f5105ffc367dc1f95b92e5314dffecd3e441638009486c34cc013aa9a34ec0f34f9864acd6c34cd1431418b60684948b64f516d23ae0d8b609032da3250f9))))
(br 133
(k 8 11 0x7d9fc85b7ff9f7001bf8f004efbe9f26f81c94533b8ee36069497a1d3b8f8cc8072512e640347d7c44a25cc8e83e9f71453e40906cc84e83f292c78c11f4cb8c583699008068492e640d1f1d0340d990f833bf1287cc783f6c112e65c48d23dc823b97ebaef9d96e03bb804009a4bc0fb0f88183610b4cbc2b0f88181aef8eb609b4c3e039786631011d1ca319f5548cc1dbb8023e24b1e1581aee358347c0d077145)
(br 146
(k 7 11 0x234ea261ddfe8c8fb311a75130bc4219d4ed651fa607da30d5b478e9a309b8d9cc9362da6d1e8e16c643b756b0a45b450b3657d190d1f1461e51c68b3932cb289912d1851a7ad29bf47fe59a5e746624159dd943bd197a283815beb48252da3045257d7773)
(br 137
(k 8 12 0xd29e62b10c5e5a7708ac94f54d8622dd1b04b40c08a825e2b629c7d980648a8f0c48e984cb3a30f0b42d0300c1f766ca1c66d662d439916d1ea30b6fad226c5a7f7d77730321e2f091690f114bd929ea07c48a5e0f07c596cc25d64651d38bea466c7c49a2c244670c1eb121e2763c7707da4c190670c190f5899126432b6ca28c5b91190653451928912fb568cc59783807d9dda4c13f7e9152ee366782f1312f1f105e5a17d999e01ea1f69e29d2f07190645ab34d1dc5a0ca085e3e316179929ea07d043e3360f8d98862f2d4501)
(k 7 10 0xd18c481a9dc72c8623a3253d4599b16c255901034d636b30f9038f2cd8189eacb0b663360201a5e2b61d0861f67571b39901f191470023e20f8865d5ac310d1f032ba912081a991285b712b4b72233123b9225b651227119014507)))))
(br 175
(br 134
(k 8 12 0x8f01e440f90da543b0107e483c3070d28c28c3ffa645061ce0c731d3469fa388798fc92a228386907f9929fb06e7860e7069a1ce0d14f4940052a3b838983b93ce4c6cfcc7e43f898261f207f82657991b4a88a4d07c30fcc478bb30d0f22c8b03b368a45ca834a0fb476ee130f9035983489bdb061ee6860b33fd533b2dcb74d08ea65bd29d8c8e223d18d8077b5c66c74c8dba28078ad0fb0fe6ad463a8bda01e7fbaaa607f8f56ed53bcb17ff3b7783df)
(br 146
(k 6 9 0x533ed19cc2d216b0f4ee1872e0e1b39a283651d98eee7161e01a2d959704c6ce603a26a31f39a2966733b43)
(k 8 11 0x63898260209877818044c343c0324400f94360c1c3b0789b3460cec0c00c093a26834d95511062609d88078301c9e6b1b71903e26820ec9ba2ea0cb2a1a40f9644810d04c5e39656dcc4b5acef3a506ee5fd14c17e60ddec7943bc1d48193966cec772f076ef0663be03c940f032182dcb5ac0cb74c86cb71f43451da5b81b585e0cdb93e2efbe37cdf3fd77433b0fe4030cad85e4b2d8d61886efccfb8a2004bcee1a004ee5eb7df2fd0b702b7334dd7)))
(br 171
(br 103
(k 7 12 0x1e5bef9be1f137c3e24d84c7e61f5e64a03cfcc488cf0a380971c44ea19464ea42d61a4bc23be6b9547c409eb8710d04c95542fb388324a7e61f862b42f3f9c713d55a2d930c42635db8e306475b0b66270b1794ab360631cbc0111ddc2db7e12b41a25554d)
(br 191
(br 87
(k 5 7 0x6262aef883e511cc4772ad187c80313238ab36219f9cc8b62d16d36aa05b861e433f373)
(k 8 14 0x1a4b2fd07f3864dcb2cc4b869fc97e9ea4b99081a31987c8dab399ad0a93f94ce19862f99fc8ab32860bddd4e5c56b9540e6c2a8aabeee6549c406958b4d77581a320d3639b7e07943aef8e23e61acc5b323206ab536661fe2dcc4752cefc21b8aaef8311da86be6812f9103472ea908e3f30d330f909b0d35819355a2a8b3a33f3435f859bed1a3cc8e206c0a8cbf3107e61a663e20efc433f3735b37c07c444730f3ab5b7f0c6ff09540c5541a0497388ccfcd0c83bfc1))
(k 8 12 0x1f1113a83e1ed6089577f0c35f09540c1d2ab5ce90b5acfcd0c218fd8e306163660659a189df8471911d366228efcbf2a9fcef883e5034c42b2ad187c85e169f985b8316e6d55cc0f9264550103e5be732f9d28d32df39c0855df0b45b55738310c1e9903c86e67e78e4a03c3e3861566c0c332ca689b7d06a380d2a87c87c2acdb9df8036b5fe080d2a87c87f24de7ea3d40f26af9cc8aae64a0d8d6421280fe99ccfcd1c3c3e20f88efc2556b8180d2387ca64471f4d003ed066227620954bc3e40f178f88e2f73bf5bbd)))
(br 103
(k 7 10 0xb703df1f98575bbf2fc326289eb7e4a03fd321792819c86b032383e24abb162885f2d60f897e8a24d833c2d6060fcc3c551f1251953630d9e9fa2617a1eab62f63f4bd0f54fd572f40cad831250ca7ec7a85f60ff07c56d7c4befe24238953f47204cae1ab616d5efc2664d3f425392641fe195be14d)
(br 191
(br 87
(k 6 9 0x4d30e24134fe77c5f9da2c9a1f24d96dcc7d4315186214f2cc9cd2a5a4da549907ca54bfc0317de64e6952d062a30f94c87e6e6955bc9)
(br 63
(k 7 11 0x867e610ced124d5517ed2974c97ee65a2fe3f41cc7e81861cb9fcc5803e10e88e0fdb95e5d34bf17e5e0f8a1e38c31357ce5c667f2763ea12e533f99113d49d239fc8681f25a1da240cc0a6a7e861dfc489fbf3b04c99574d5b1552ecc30d55fec6fafd4c5fd1c08cc3e47d518cc7c572a8867e6e600c9a1a6b1547e6862da38b64fdbf99c9)
(k 8 11 0x32cc995087164aa6996958ff2f909b6632087164d2d003132ba6d998a3f315eff26640f8b799677e6f935d4088f883e2ae75c30be6756d07c4eb663165cb50cec2d17f8643c90bf8945d98b46b5fe4cc9662d19187be1ddc46616cba19de080689037669a013290f8a6d98bf1f109a430d239497e4323f4e4cc861c49869b66321365f397199fc97e0f8e190f24431cefcb4472681f12fbf07c4756943b33b5b)))
(k 8 11 0x1f9b5afc1f997eafe240f8e182d812a8fe3ad99f9a19d84ab7d80f9093f5131f982dbfb245a86760f88021f13b2542fb4abf8b62cbc31175540bcecfe77c078d8013bdf0aeaa061f20ecaeaa079f9b98fa9297e0bc3eac9bf2689a479908e3e259a68c91f107c6cefced6c0f897e992060b792b357bf1677e760f88c90e2be23eab77faa39a640135db9667615664e601574d0ff03e2bf5b03a0f897bf983e21555c7e6b793121cd2a3e27603e2fec9574d25bd)))))))
(br 159
(br 99
(br 137
(k 8 13 0x589244c442c898596b170f03ca2708957f2c84b5ab8220ecb3598949ab801170fb3315c0233a12af460cc44290f510b60913008932489878c25b0527a95134d4255daf5c33c7ea2667abcb89f1af3c4cae1e15daf840a43e3c3d4168882d13970d6261fae31a541115ca63c5715c3ec0983b5cd5ac0bddfd67e44f513d45f7bf64b9a457119f9c36b96848125b05cae2dcdb58af1e660628a3c77a8f6877959140c0496889d8019a967855245114088bfd6424a35b2d136f)
(br 133
(k 8 15 0x5f290ba1e1a548ba2d28c712fdb711df0fb2a02f3fba9128a656041025217adea40c7d25950024e899485f5245356113ab7111de5e13a5e2063513023076f520b4d5156d444b8982653b70130661934cf4e81898930f9745fade6598093f917ec9e18935b4d3445a0903b7110e5910f9ca636e019267f4b9a89808ef36fb60d6e4a9c471418e23e6a261e30c4c130f1267a9a00812266aae1fc80fbc319f62490308b861fc87d371d6c2fd03b884a07de1882de62481ca8a353089a5dfbe31d3d43f517eca87eacb9b1355facb0183f709455b352f6b)
(k 6 10 0x1464a0d2ef00908fb81206a201497a683c342fdf070114d07868412f346377ccd7cc3018716f2a9285ca35b8532f0343d577c5700d6c1f710b622573f36b5d)))
(br 91
(br 137
(br 160
(k 8 12 0x4d0acfebee288a61f647bf87a8295114a82d79e0d6ac7659136d2159dde998057d215ce9ed183d9d292d0224a04e74a63c269ab5eb8b2165fcd47f1a6ce5459a0b587f59e98fe261588c7807de98ec9735590d26a0d9a70e4c593f9a400ac88c596a1814878af4c3d5306ad62603c3ec13b106c1e1afa4362913350b555fc559564335133843da444ac91e69a09865a1f62cd888b3d2b1103)
(br 174
(k 7 10 0x44591fc04220e2288a1e0ecb4475c450b282356b1268a08ac96b7823cfdeccec351b0b42216b483f3bb302267e98fcfdccf357f592cc8f7fab430ace1149a83faf9b5c5f30d0a504d5ac228acfec0f298f0d434b590c2f71aa2cf82f761a29d843351b2d03)
(k 7 11 0x14819583c1ab5822e68a2189f35b5cb43d2b1108a064305a8a2b119b3b0fe1e1a516450f08b782def07b52220621837b5b5cb444ec0d40d440f6b2742ab98780c0f22b7946551543e46b3f9432ded830aba62aa98cf59479aeaad223caba60b564aad2863586b590391fae8223f5c1b22d650cb443550117)))
(br 133
(br 122
(br 197
(k 7 11 0x3741f60107813573bc265e41914fe1ebfa1341f2f4f305e2692009d89a07a4bf8be28a7ea03d4c228788a5e262092a1a034a114bc13178089293179141336c5dfc3da4933f82986a7a8c21da7a968b8419d9b004690f0539e2634a2877d49785c97131b5b03)
(k 7 11 0x11405620bc5f1c570783ee5400c4c032f3a45c178be3ad8032f09ca81b7497efa080fb4d01893110088607da683fe067b3a1bc64c172f0c40c4d13d40cf41717e3ad8fe3b17f91686098bc0e545497906223960c3f7cb421898433f703ec065ee2e05e2eb78e10c4cb709879e834c4a1826072a2a4bc1e11df49))
(k 8 13 0x55274aa523089d116f1a32d05eb2a6107f22d5524d6c3f9956f1b70923b0189c780f08db8871e218b7519688f4ef85520c439d410133f5158c2073a524e8139d176fd1968db042d3222e0e91f700ed80210b4c88b9fa85e0183c4c130d4fe022f3a04f6cfee07b9c1c7928862915c27aa74d5be2f4637caa2eba114233a0050d5c69108028a2e5a469a2809490c5e3c3402edf1fb22c8b3a1abab715))
(k 8 13 0x63ff8bdcdb2f0448a264a11a2f09d49a88a04f55fb35efa903510771a45a4c7622078452cc18897f8b6079c81eb24a2081ee66a22a6c5908b029ea5e088fa91692a43d3f9ef8323dc354f506d644c0dac1ad6d3b060056411810460cec1a88fd9359691278e06ac88978a32b3f30bc6a0c65e27f60d65c92360886ac89a1801cf48190e0d6dad24018b2862610d655c340f00c2501c9fec1ad81a4b582f0d6b6269286de15c5c5c86d6c562d996b3594786a19f984959c7b7c07c8784917632505fa3f69d668a8008bdc87dc43570d555d)))
(br 103
(br 137
(k 7 10 0x2b1133d161f361261ecf7f09fb129324cb6deb226c7eb2e3333c351b0f0d4d7c20626549ac29165ac3c5cab0c37afe13f64d64149ac3dc2bd0fb0521ee11c21ed214826d72e0f6c43d2b110357)
(k 8 11 0x114948f38504aa03ef4110787dcc82f709a9c21e0bf877e6c03f3d1a9fa079c81e172f5905c220f0a26a19a6c68222d36d04aa5e8abe2d90403cbf407c23f30d02fd0d17c943c0bcbf5145c0f17efaaae9ca6f094d61e03d5cbe171342e1f73202ea3520b584941faa9505ae6c0a833a9511045ad6260a4d61e2e289ac4187d924fec2d0b5ae6cbc0c0f1ae6c499266a1e358540c4c08a689a72b6c943d7c0974cfecd3144d66b365e0d5a4130d4aad21e178d46d97b9504aa2d011745d7))
(k 8 13 0x824a1e019154401ad8035f5458b25e8a8606fb798d5172e342f2d914cc4907eac33616924ec4959017b4845fcf2c2f5fcda423363f996a2a1af8451faa889b3f52d137da136f16c8a677e17d6ec205c4a5e05cbc21af982f96c21f7360890cdf2f2fcb74302287360bafcb35f8fdd0cfed84ec5b97ea6c398b4fec11023d2d24d8d8a6fe4bc168c583515b9fd881e90d96f065fab65b8815baf987316a09fa9fd8a336c207ae17c1a6b924943c6b97e8b817e5b5d577c22d141daf9ac85bb4ac8aa8afe7962dc0f5c0fb15d98de2fcc8762c9f881e92f12fd49435d))))
(br 167
(br 99
(k 7 10 0x3a817a39485e8aaa228ea1c5ac047c389288a1a27546ca38b6c05ac1c28fa41ad67e60368c072501c0387987dc340f17efa2aaae81e22808b38919524165ad1602108596909b58783e78d61a4a469450d21f6496b0f085522cd25ad944b1ae24b345010323ca26b11c2da3b58f847a487a9661247631bcca312908918fa907c49a348ae9e62b8f8c488e41496b072fbf)
(br 137
(k 7 11 0x19e2c978098fbd0125b46518822d010b6a20e96a3cbea44dad84c26cbc1eaae64c93a131e521371fe006f4062f4f903c5e4a8220c24035b0e99e2f592d0b20216494bc7c4030b2d213df3c4c3c9b2f496b)
(br 133
(br 171
(k 7 12 0x3ea349c62faa3ddfc741f50a8b65f940a7943401adb5848cc1fb96cfec510f308447be791ef86fe4aee35803013b86b286a16c7b99e0f87f3fddb357f30efb6068f9fb8169a957ac033bade1878771f107c4eeb630c4bca7351802771a71eed3b6822d85f62ea7a85f6661218a8cca174c4bc5a65fa2d9a6656b005766c342e86aa8559b27a9462acd8258418809542aa32fd2d2f)
(k 7 10 0x996b03c5e4a0b6a417a08b5acbe66c4107ab0cc2169787f6394966d740c0d0fdc3e22d0feb326ad61ff3d46a0f536ce5a32d25090bc358a43ee64650d4fe3587d8086b2f90d65a4a5e129a1781e3287dcc8178bf5763dc358fa85e822d9fda646b2fd750305b46a9148b60f16d94a30a82fbe9912f6b0949))
(k 7 11 0x11420809484a0ea1b3252678bd15545192906716b092d6b6518db45014103f71aa280863461a1dd041a01a9f2b29b891ad24fcc1fc962c0b31ea4b16492106192bf808c367bf8781f1ad37d862a34ee43ee030073c493f0d2f45555d))))
(br 133
(br 122
(k 7 13 0x6a16884c7065ca8d5ecd9a891c7394e50d9b1d4f50643504c75053672c8946914196ce89b190693682e25483ac74997e817c1a6e7ec9b3f70ead2658ff35072a7c864122fd05eeb1ffb70647f8fe66c0c2f1f986d87f7c1a686106948e63e1bc7ec7e67383475b)
(k 8 11 0x2d02f2d150be5a1943c42b32cfa963c3534489689b2f1f980f30f9aaf868528e489c40d4787f8ba2d47e18e27a17c5eba368be3c5bb64a1e0748f2f097c74d03cdb0f3149aaf86854c79fd8a51c05f65f3a9b5d274b4295f122be1fc4c63818fe265f3b1e4a3e226cd46139646744107f64a0bc966e457c2fd1b662913fb8f01f986dc86b3a6201a34ef09d494a2935831ca0198879877832691cfec4da5915b51))
(br 125
(k 7 12 0x68787c42f46b877c0663f21f0d0f6f83e2de75a19eaa1d79eab5e61e1f1250db0c879f9b851c15129b61a09b97840d0aaa96e075d47f2f13e031aabbe5b853b60b6df84dbc5511d42f3ae28f89a841bd0ce345b568c4bc08de8e71a0eaf5620ae9978ca5bbfba9f9866569782a0d75554d)
(k 7 11 0x3cb7df1261d10b583c1ddf1271a5fb860bc3dbe212509eaad3513ec422f0313d406ed8998c1304cee632f9d1f10d67119047ad4db58c3130f0bc3bbe1bc2069042f0f1077dbc002262f0d0bc543c1a80c34210d4beb44a3e22347546cd8eadc03008541dad0fec31f52fd2fdf555d)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1020000500000000000000000000000000000000, 0x259648a09240200000000000000000000000000) :=
  (br 159
(br 127
(br 140
(k 8 11 0x865485f152b2f079152b166cd5c570e5092d17c643f4570dcaebe6ea5c31572d150bcaec6a61acc67095df54c3e9ae342e3618c3f5461795cdeebea1c97ef457792b6916414d34c92d59571645c53698a602a6cafa72e1a965a4bc1b014bc6f16ac952d34d5f0107fc2f869f806a729c0602379978be0c9e4fe6aaec20d57f40fd9a9367a9ea179c95a6311a57c93947e573d2d9d0915c2fa9004ae7a2c80d1a01abe4ad8031ff015f4718be7e1a634d007a62fbf8c2d2a701e113)
(br 134
(k 7 10 0x193685e6586f7e1fb08cb18cb8b11a9a1643d1a720e308caf859a9eb4128d2fb03c378b46e581ea720a002da17a368cc417d19c91a45894c207a347fcffc1301634052340c3df4e903e041310c1bc93b9d01092d)
(br 145
(k 8 12 0x56848b4da0b6642d6c848db0f159ac46ec8e4b66fb456b68b48d2e5deb302005b25951234778056545b43713ada125b36761a8bc4d3549f808cee3832098f03c02b316548a9ef3f032ba2d23cb2da1fb1a4d8d612725e274243d2cae83b2c8c424b427424b44e9e96576340c9a9362d59510209296ac824a9c7fcffcfa2cb5849c898b22d117324d8baf21c975647ec1c371451a9f2992245cc5a342cdcafdafa91b7a45a34066c468d21100c5a7c8018b61796d0447fe1f461018b0be36b48d31195f)
(br 137
(k 7 12 0x8b0822ba370ae261343d45f631c7cac8a70f40c4c1e9d8883d2d31a9ce85308f28a61131d907d5369ab879112b87a1e271e120136d0de8cb42c8fab6574c47927479a32d05c9d1363093f03c631eab86e03f47afeaea6054c6ae220b9b28f57698b0222a0a81efad201e6b07de007366a590f2da095b1351)
(k 7 10 0x4d84611cd681f9fcd58473362c8e5361cd68283107ec256413391e400c4cf472135aba17f42472610724a098263f609d184aeb18313f0b208c5c4e582f790c89b6d0cc4b08511886833b69a0662c250cc6ae8690f0b20e0511395f)))))
(br 115
(br 112
(k 6 9 0x3eb483ea0e9808e2260b4043938898d269809a6711341d702f21ef008a5cbe540c9543133f314ada04e5464ef09a09de0179e1)
(br 157
(k 7 11 0x56fa1681fa5746035a42d3f0b6344c06a09a64ab4958d20b2ae12025b8a0081e823484cac094c926452e91ed909252dd703889f2cb8bc1e24cb52a12172da092fb0253f25f95ad11a3f1307869ca168485a4d0f2555)
(k 7 11 0x4898d301d701fa1fe8b3c6261f679e11c306327857d540e43ec4dae3b60c6d2f098a5692b4e2d70b3860f56d415f551a6f20074c44bc89eb8659360fb4049fa34e349eb86967c99874e72260fc4d2e2815f55250f0f22d1fb314646b97d803960075cb471628c86807b49ae029e602fa36909eb9585fcb35cb5e46185a390f50f552517)))
(br 125
(br 99
(k 7 11 0x1a7ae0218b5c1c2352422266b809982f0f507fe318d6b839ae662a2a8546f2507ec1253ff234aa04cfdbeb430495bdc4698095424f6c8f1d3012a8693fb3d3bb6264a07d584575c3c5d00492552f17)
(k 8 13 0x15ada4310cd7205bc5a1ae027d5c869ae8d1533792511ad70b8669a1a235ae822c87a8a849c532f5c493b2342d3087dcd80134e2ac98a8d45430375f3092de2d4f9590046f2b32d048d1b96a299661169de3ff0d405be6d4734129a88a3506d9543665fc0086a29125d24c5edef35a36c261a553c928797a6f0016f0d0fb07edeb2002aa1a8a051133f6f144bc5b8d794d1746b9c878f2252f1ae9a5d011707))
(br 121
(br 99
(k 7 11 0xfe0938a34fcc132b9ae1a04dbc5709eb92878019d2b87903130e5109287cc310481c69f9b58122f0d30171e11705c27444fc3f090fc490f08b88123c87eb898794abfa2c27e868fbb2951fa2c2409cab882bb3d757bf)
(br 91
(k 8 13 0x9cea0c79159f98570987e6f35a3993bda237b5249407f984469f9826de3fe5a0f4fe4b637bfa487e609ebbc81b581fe04c5ef35a2b8f22606378ac6b89a492878223facc4c2ce78fdd1ee09827afb209b7a49166f6b959820fc4cfcc45ab84c7f3bd72d430e660a18d6ae7e63581535a7a9fba2c8f70b62c944ec79c4e5d961076794fd1e5147ef5c5c078455c1ff2749d8b6b1b24cc5abbe80f7d5184f5cb4594a8138f1eeb95835c0c4f251200f240f04c0e243fc030ec4413089f807aec203c2b09e1ab8ab130e2a9c33b111fb79bf)
(k 6 9 0x2bbf234b29900d6c560b8b2492503d7f321a56933ae821ae2a0611e3f7ae2e2b4fc13d7bf7907)))
(br 113
(br 133
(k 8 13 0x45104956cb082e0f8f791068120c004ec96053e40c81990c3b228caa3de7340045e1c21ab93a2e1a1a5f417010fe53a26d61a5f49da32a93a277e09806c4e750fa43e9fc81b139d6b036030e3e83101170d990d22e4e8989d178721c531e47603139dbf15c1880ce868570d45c04e91fc8992f701ce89b5b085fb9d04e0cd2409470630ce818139d2b10e026cbe8e60ef944e741d8baa9fa92848154fd67400a8c09789d6113b7e0ecf33ad61228c0898026c2de6a20084dacd443b08139d092ddf801c70c2de66a3d4d5719)
(br 145
(k 7 12 0x51146fc2f34ea8c3ce2895693ca8a0928438d2ff1420f784c02a39a1f983d7e528a9ef0084cef009b81faca8fc7bc0e054464018985e648e47e264a0952c87ff78da260625510dc2299368b27f353bc2664a25161fe07f8fe5b40cef3e98c7300c4e7495ac13364139d250b22cafd9fb87e2c1c90b346018b0ff02602da8615a6ca30ac1efb0600659793f13bf09)
(k 7 11 0x5b1951629998a8626d458a6e03b13110d21e6b325f41ea987a269aaf4e0f2d22e13026f2222684e9ed185eec30cf244de43fa2cf4614ce4beab8183fe09b591603208561ae984d5df50c228acec4d573709)))
(br 133
(k 8 11 0x409321faa05e7341705e3c492fde4309fa8b8f2ae3ec0b58488315eb4557e0f33a3c93a1f7e26026f37eae1c984132bdf8bc788d4f9228022546ac226f2a204826b6008682e134115c611706ade07844077e26f2d60e0d404692a5a635012f1a402ae17e5e3b213a237e0bc6040e54810067e2c2e21fb91b029d2043f76792e76c2de645351300407e87eb52033a698541786cd4354d0157001bc84df86b960fd8bf6999d132e27eac2469ca1fb0c33a1fb0999035413f73f595136b19)
(k 7 12 0xda2b8aed6323f026af8a098240b9c2260609888b6ae32a21ac242b1443e6c0f03d8ad60673c3ce7888977907e1fecbbc87b840ca70d4b27edea2260d6121e44d443c5c8f13a0d8f05426d6123f104095cb58690f06c7c58278a348123313515707)))))))
(br 177
(br 115
(br 87
(br 134
(k 7 14 0x5916a7d4675ea4fa8cc7fc37e8b42d37ecfa8cc7fc1c83c03a23f9035bf45b5ea9f206a7d4662b5c41fb2cefe8cebd4fc406b675ccdb9255c41741d6a095a188e654ad234732b3ea3303c0087c65c4e0f8b02601d17681fe1f1a00ebe6c091a0f05e68e1649e61a361f216b5e640fcbcf341a23b8808dfa2343cfc6543955b066650f32743f632d7f295e51a3a765c472e44c1c96f0c8d3daf0f8f)
(k 8 12 0xc518efc31849944e8496f1401d7026064e8098f84b42f808178c89d8ddf7e31906bc1798b4714e8c80eba79857a70fcdc53849a6978b04cfc1f7f2f28c31630dc4417d300cb6891789d7821ef18f4f84d318c441f13c57935c196e4bdcf45325c1fa66b87e8ae3b65c03c92f73da303cca3788bdd4d8dde28897571785f5fede21780cbdcc50a27197af0d0591f3af43132b0c796c916863af707d39fca717972316f104c362c1325d8d94393f88ca7ea22c4cca1f5e008121f13c504c1701d71f1))
(br 99
(k 8 13 0x32b183d1ff3a871313287d89c045fef0344e26189c46cb29b295314704c7d65189c4340f6544d46bcd3328d30f11ed188ec62390f524b90e0d3f6513cc4fa6022543f653be8487c4f1409a88021bae2bf4caf650d39f092887eacad70fd34c874e90ee22bcfdc5b75d30f12643e073fd01fb5b870f81cf68c115183f4af40e98128f2bc7d958c3713b8e5fde6681c17bc81ea3fcad7c985c4e277e03c952f05d96fc4098938a33ed68c51c3e87f8fb5a529bf54662710d55)
(br 75
(k 8 12 0x6e1b87c6b40103f4022e6b8f8c381faacabe4c07db29d45c5387c424dc0f7e0b424a35b05c6e0ff0f85b1e5381c5ab75e07fe4c2e16c7ec3f5916baf082e3725c1f1e07f8de044697b91a8603cd3b3ed93f5b554708fde328cb2a5798808e51746871930ba342fb07af130af952387d8b6417503f5de132ba3097cb32b941f1e03a095a9503dca1ea0789feb965475b2957205efd7451259e1550d031092d0686503ecc5461fb09bf1b25f010998d478a2049707c78cab68e6d5527)
(k 7 12 0x21b5e1ea034b75e3fb8b65ee1f886aaa382db887a91a37953647f695154dc555b47037bf091962d59dfe683e22d0faa35bc570a3a28fd84e8098c24131f2375c43ce9c479ad4a8f28e0986803e4f4c6741a4fc26683e30e5105a1fe8e1883e261b5e1b8811f1ad13e4378f40a38071fcf09071e410d0970f91269f20ff3f13127556d))))
(br 127
(br 99
(k 8 14 0xfb1f887e472f2584b256c9ff8db51c786b0fd03fb61477f06e1ea81bf11d0242c6155b2c68f13e47e2be1fe35855db51c782397e0495b2748931fe12e3fdfc03239086e57bf0f51b3030ec71f2ca3847f615f0bf0243a052c3f458ff6fec2c6038e9af0f523a8e3cc44b6c97e519f5be3c4f505f68f5e1fd92cc21fda3b786e0fc4cd96557bf63090ae6ca38089626098da1876dfc057c23a74f4cb4e8af0f523a7a9a8570f523acb1e280eb0868df9a0547409b7aca58bf8703902af6fd951)
(br 75
(k 8 13 0xeed863b28e19815d907edb6b68f8a368cefc6c8fe721963fc7f5f75547631de189968d1c6d1fdc8d3287991a659716c26ed0f475522ccb7e038398ff3310f16318fc5265b04c680e8739184a75f729d6ca3876547af8f03ec6d9330847039f80efe62039fc0783d79c837a3bf8555cb69d8da2b8386fd6ce48c74e8f5eca2086d8084c7ccc0ffa603b68e20e6e2af82da39ff87fe72155b41a2a81f5e8eca1c28e1f661311f53a32dfabc9d004ca63af15c077e62120eba62a630ec31570ed7c9315c7f2e11af010b68e0913c52d)
(br 87
(br 139
(k 6 9 0x19a11d6cc20d0de8e07db16cc39abe19472660d8b2060fa8becdc917dfc051c2fac8b90f52fbf9e41e3c1721eb1e07f61f21ea120ecd08d5f53f11c8793fb094763)
(k 8 14 0x24cb616e388e3316cb714cd6f11cc607c96aa86343968872d490cc8e16c3e50e5b8a23b788d1318c2d87c96a3aa9fd818134b668021d2bea8027670af896de008963180cc62c6f511c83e21300e2866896de261ca257e7c5fc707e02763e84cc6aeca9f2197540207c40c746f0df273e0780fd9303c7132f892bf007155cfed64630cad651a1cb4c78a17d8ca630f5bf08ec6de122a806d387154263e2a83862c507ec258c30826a45f0f6f79))
(br 93
(k 7 11 0x2d3362d1a6247955940ef283a3d315116c923b0b64b1fb0dcb64b7f10ff0022a9f988dea200426de2f8ed559400ade2a7cac837a8e68a2c55b0038b04cfcc427cb7c6b14a21fef201c2bb20ae6830ec80181db0ff6683e27c83fc1d6d7c3f1062024f91dad8468187c85901870ff2daf0c5b20fdb59de9d10e0f99d3151968a36f8f09)
(k 8 12 0x15e249e45b1cac9fda38329fdaca595e0e0b75e0e0063f311fdaca58720e89639593fb3c91f5e8e1fe0b71c0e62ad8a2c523e2f3428e68cc07fb7a3946bf15d078a5a7f6668cd03c583fb4703bf9880ea20f4c68ecd16e2bc87f65b36cb66c9fdaf81d8e63c008687d7c3fccc1c9963c1c1473dc513ffc7f8ed7dc5f30bc7cc77179a009470e5b5e0fedbc2fb6c98c1c6347e680087c8fb0fca21c04c662a32d0961)))))
(br 139
(br 113
(k 8 11 0x4987f8c66e254fd487490045c0fd51804dd8410e1ea2a3161e8d840102f3834e8554655b56c2a83e52a28b982a02c20a945b7347d05f68e023343f59d0f426fa1551950248ec630802b62dbfd8c6011fb2743f59507abf62f69adbec38c8333286623b28257c734c5048bf06849fa98a311f4256c0d43865477fb01f347c911e5df43fe4c06848b7ae0cc54278a65490c6ae04b5c0443a395d945c0d0a88a391f8824835b478d99)
(br 125
(br 87
(k 7 11 0x29c7e2aed7198703e6bdd7124fed71907cb6da1ea35c04aa8702c96c3fcfc435f407f925ae3f722d8a998551ff8fc7840cee4347c635cc7838c2098c2aa1f8f08615565184653f18ff7f01e2a83d7c4fc4009576d842b4521205b4152058c1f1018700f5f1950d9ae2ab2e98aa35015b47)
(k 8 12 0x870ff6b8687d8429c92bd7ff36cfe5851c3ffa3b685f308a3b5f74f50ca6f470ff1cc03aec22e545b7340350e8a3f602a7e68ffa52087c3528854db475b6d0703f56d07a862b935c046bd2995541c34330e41c546b83c3835cfe61c5c87156f526490ff0fa422f5fed7df34d71c9941c2f74f145eafe8af5c2ae999202cab68f32318022e008620e00c3868ab0f51c4b70e2a09242873f90c41c3e909b50e1fe35e4d1a455b4719))
(k 7 11 0x630901ea097f1862c372bb2c782a4a9b4950e8bee9d3d6113510abb201f13d61cd510528fd8bec348732a3cc8db0feee43d4651597d92c7eb8380e716685b0d4a8f5f46cca8a8d907096544c07f81c655b610620938868c97e154850e07f9242b24ebada3cc8990b6be39bae39004792481c68268736c9e243a3d180f55335a6032bb965258f33)))
(br 103
(k 8 12 0x51830631f18b288c6caae04a7787c58674bc064bc06128f185444c8b298fe1ec58885e26aef20bdfc7e32d4e6e2f8b288255929cea0fb990dcae32ca2e064741d178f88040902ad632ae03d494012a802d62b413657f11aaa130087dc7cc8b81e83c63e8c731506ad32f2645c040fcc942fb0fce64363d55175c0ca1f7c2042021f7af320fd41f7c2320c6646f8903fc319912c98920ff2b4641f252f0a226468ab848d555b79054d3e104a1f995a61a03ae1a61a02208ab78328fd86407eb8caeb321a2555455f)
(k 8 10 0xbc242f3a9983799788701c50ea2f3f507df0a398a32a3554cd7c408fd4643f6292818d5e9c732f01849687ea01fe8edf1a1fa8cce11991cbc30abccfd5bc40b7c692afbc87300455733fb0733fb1f1031ccaa8a4a18802e61224c8e570114c2a06a1faae02d632184bcca32928289fac38c89fef1029d316313ac21918c968c247282e02a309004009d849140e8f88040c9407c43f47a018719d72d37)))))
(br 87
(br 171
(br 115
(br 162
(k 6 8 0x238e431548d2ca088044f1418b18630973bf172d2073b20e264e9942603ae0b40cab0155)
(k 8 13 0x1e1a43d130f93be1c0ce64eb149dd70101fa6ef0082e1f5945f10fc87f4c3c63bf190698db4bebbc17078098cb53cc39cf8fa7a03e7cfac639f79ae0750c1f923b10c1f3fa35c3f4c23d7afdcda400d7c4ed01e4a1899580218a5e022e1125fa617b0c978d3f3157a613d70f049e1898784477c79986348b3a61e3998c857c42ff18c3e3f634c487897dfbc837cb1c806012d063092d430fdda43bf0ff560fcc6ce46be99ae377e34dfc2f761f7c798618e46da41b70c6d56fe1e25f9ae5a1ae5b268b01b7b85afe5f00f33f698fc837863dcbc90f55))
(br 139
(k 7 10 0xd21f11597eab554b02fbd9070fd4392fb4b510bf4904cacaa971fae328e48611d951a392af5c3c4cebdf8490f8ec90eb6a26611cd400c38ca2f891c8b86615a3a18cad7064d42d9ffb5d24732b1b5543c0f22e1c8b23984bdc0f96f2cc312391f15f)
(br 103
(k 7 10 0xf2550f0f8ec8490f89e765441fa8085461258db13ad9d12447558f882a0109bcec8131f1396b0fcc551a5e44c47170ab23ed80954139d1f18f0213ff1f8f0a3c0f1547c47d7c3585c0f7f1ae1e6b2f4901e0fd978852435e2b5cd4341704c3d8a079ae92352f4106b9fceda6cfd45f6d9190045f2f0031e0becbe742f5fd71f15d)
(k 7 13 0x870ff8a02ba015b99ddf85fe47ab1adbd2c09668033b46eb8b2008eb796802348050c011701f13fb3f9d8fe0f8c38e8762fae6f1dade20d46c3e2113b0e7db5608b7dfae85a350b45c189cda4025543003ae3e2be6e05f7e0ef65bc6b19d70e66e00eb851210fc372742446fc8d04c243dbcb42d07ea8d0f6f3840bd16e6fe7ae6f475f79))))
(br 183
(br 127
(br 145
(k 6 9 0x3517a1fa56110bc47e368be345f0e876b286261651c6ccd8bab2761652ebc299e9a477545f0be4222cbc65217ff3ff194164f59484d92f7d165ac3c098de612032f39)
(k 8 13 0xef45944ca0f05f7f0ff9ff8c62fbf8c65efa1d1307f9d2faec681332635fce48d01f16238b5951a4232b680f07ee351c992d7f5515c6b11179521303026c312018133204c398cb42fe3952fe2fb666c132bacae8033d178be0fdc6bf9ce29367f0ca9b1b5640f7f2fb8907fe4dbea58966d2fb26d869c6a91b3f642594d85f2f77f47af026b2af3543e2046a411137f0bbaa7e6207c50ca92f0d60e6311c503a3e218c7c4acaf0f05963cf07ab21dc71365bf))
(br 139
(k 7 10 0x1ca62355963c4387eb2a9604f652a0e054aa96e60983c2e1a61efc8744aac25b08b86cbf8aa7f21f7e0f1fae0bfc1f61a71e5561e07df8875fd181761239137f72ca8d0c20e30c380f09ecb781fdbe8b62abf63f5955133051070a20e19892fb07c32c201fae51a705e3e20675c3e2654448bc3dbc873790ec96a91ab6be24681e21e0797b9166da75f50d71f18737475f)
(k 8 12 0x6501c387d741943f465211c206fe26c12192fb2f97ae8a76517df838caa90375200f55bcb4691582a1ccec2397b81958f894753ae5490c0c8f8eb8ca1dd4df9bd74779090c3e2be6e0c42fc5070068d026a28d0f6f2d254a24e8d21fa89ecb59122fb4a803a74705e7eb7f1e2fc5c2b810077e62b471548f133f53304c1f6b190bcc692544f6407ea5e3e20f954104dbcb75c3f56a9de42044a717ba24bf5c7c42e0bdbc09b7a8839b797c6869a717b813616f04c6d6989d70f5f79)))
(br 165
(br 127
(br 179
(k 7 11 0x222e5a6bc00af8035e69ab8be084febfbc032f8020369ab87289af11044aa01dbec2da33d07a1f33f5011d8f304b1c83d78c60f8cbab8ca009947c4348f6340211d123484754c650071411176357c654698a023a1745b9bc55717f1239afc912c633140574c916c48ba3281fe1fb514b6f3b)
(k 8 10 0x3c80565934580c3b1bcdc2bf143f40eaf7174d5c390f2b0140fd07d54e321682c98011529d7c5922d8a2977b5e0727a35af0aa3e23a063662944723729c07bd1871de4628e98aae1c946bc0c07e814dabf8b2886cb4dca8c350131e29d8881d1f321c1fba23461cde26f319154141aab8e12aaf887f616cde48e818019b2df36963666d740746a5a06b6763796c723688763a74baf8d))
(k 8 12 0x9b5d166fc23454d2ba320740c01088d22e045adbd749b5f370470f0a61f4e375f790cb1e235a4390f03e3b23eca96d44cc2d9a8568d170b66a31959e40fc5fcb68eaa1e00a9c458f9916fe1e078cc447c57ebc2b0021179030fa1fa630575ed232a35545c1e68cfcc4497ba65679af05b71328e6bcd31940339531705ef26398d550f03cca1469c9589036061100c3ce6bc7c4591657a220aba614dc5a45c3c17154971f15965bf05))
(br 189
(br 127
(br 161
(k 6 9 0x6f0bcbe4fe27a8282fbd0961ea5f7faf0bf79e0be3cc2f530f521c5ebe31828690997b7ac85637888570e34978142a8798aaf117f03)
(br 175
(k 6 9 0xaa96cb004be43b1b141080aaa384b04f0812aa5a00e962d2fac8d91917db33600ace2ae80109af9262f8124c2d2f41076472d090fec2d5917db2599b5d6f)
(br 179
(k 7 10 0x318c60458cec5dc903b630f936deba86260f8beba23d7811195fddbc40c4258d3d41b43bf00c034f521aa8f882fdcb48121b7133f72260976569b7cb19563ccaf24c4f243c61afa9c09014fcc3c147013c2c52d17c5fc55d14c289fa85e1f20f8f30226a433b6f01)
(k 7 11 0xd8bf05930c39a15de9febc5495e02220bf7f095f1099bfc74d9fd744cec153182a631f11841d2ff0abcde020895e3e218c3f45fd3572b0bfcf4bab831df9bc246f931130c040626f21fc4c933c889521f100c79826013b2a54c3c80879019d1d0c75269abc7187eaa5a78e3c8e80ec8ad053c8c35f1e008013bc50ecf2deaf5f2f))))
(br 115
(br 162
(k 7 11 0x274c6b2ba07a37563497863110265e239b497bc8262f10bda45c6906c4c6f10253d486c6b37e09802132f04c310117d703cdca0f13d48702319b29ea430684aa9b29b669ca821837226731faf)
(br 155
(k 6 8 0x10135f12f048182f706e185f521789df86334ab8dc26238b63431e98c6a60eb4ca6026e802dd3645e642be253692f17)
(k 8 12 0x2762603f8489bf592ffcba7284c680f8d004c62e0cb1a1f9ac8789d01318b8c9de0bcc5c1e02829e604d0c0101e6375300c681ea46e186300849d8991a0111cdc6c5c1cd7a8829e6099271a1799045e3d48d1571b1ea1fe204074adffc98b2173f102f1e213860fcc3f3345c626be2b21799ae0105f74ecbc709e63ea36be21ba5ef8ea62e1ea1eaa04dde062cdf98e3928ce617baac68d255590f28c26319563cc1124da453a5d644d7c42b98626b237c94335c1f47da7d87dd31944c1ae9ef2e895f125d8f92d23ea4c81c3e8234982c632899caaa25ceca6c9a39f172b)))
(br 139
(k 6 8 0x1f12a9e43c8bc7809ec838aa1581eaa96e62fc5c218262e56971fae1126a551b45e561e0e41c61193044215c3a38b801472246e39178f88747611f15f)
(k 8 13 0x2f475f01fa69870f81b8713cf8405740cf081a8183e2b219c55d02f0347025775c178f8954337e0e0b8ab1f15900c23cc8173b55afc8e12960091ad633ae5f82e3216404594dc685cd4394626559bf1f10d22e01eb9bc3b03486b37e56ba0aab22e2cb5c7c57cdc549785c2f13012ae0497b985f1e4a9440b85e0213d96b05e131f111c5e3c408084c1336405ac675c1b2e66cb1849781146c990ec208848e60f8ca82e03012fd70024246aa40d7ede5a0048408801c72fd71f1234010e68e2dd72f175f79))))
(br 195
(k 8 13 0x7c57c0069f20184b79697de40bc7c57ebc2aa182f1cd7882c52aac8f882813030b4d92fb79783e20a2de7ea5c81f21eae965086ded202b2238b420a7c8b2961684b7c693813d7152112a4acdeaca92fc7f6b8f8d7837849697c07ea1fa35e9e380ebbc8d927a849449cbc13898a71bdbeca769270100fdb1848c6cb7e004144f8a3e2b21a5aeaf02a89aed626d1c9b5d0ba2f9b6f278d0c344e58625104969c34e0a28c7c6500806018d875d1719)
(k 8 14 0x35c260b4143f89eb8780f056b8deac0efc70f31cd402e38f889dfc9f145ffc2ba70d4051f17f17f5c7cebc0f8d49b9ae0335d7efe6b9aebf075f13bcdc0701dd901d7002130f35c7c4171de4bc5f1b82f098fe7e61e32954132be28f88281bc05958abe17ec1f19f0f11317e0e5fbfab93ac8631981efc0700e5f601f157ef3ca73f87aae80e30d7af97e175fedfc2fb0717471bfa70cf2c632d0517))))))
(br 99
(br 96
(br 127
(k 8 13 0x11d47362aec8ba2fb787f82e0b83ec07aa2a9da342ff85f472f5517dbc8fbf8bad166753d51804aa0e83a69519b2c77e0858d545c24a26fc4cd92fe3ebc7f1aefd0e49b84ea425297e3f75a03cc3c43e26b184ea427fe6c93c41ae1365d43fced9481248fa1a11d8cabb20b91a2f0bc589eacb3bad0906f7533f708ea7a1945c47b346b482f336d7fc3f46cb5bf8146db4d3c435b4d7f5b63b0e022cb19b68774d18db6b1f4341d80a3fefeee10d4b25f3fe913c5)
(k 8 13 0x65af01778be5d02899ae6bbc8d75faf234151c314fa71c10ea030e156b401c5475f009b8998698a8e0a0d37101871a6e21a1c2261a05371650776c061f15745c4386d808baf8260b8a3297ebc11ebc55795f02eb8f880fd1711c0fd075945c0409328988e3f308a6e22a3808710bf64b6f227aed63288e0e04c1dac030383a6e00c4c5d743a83f4c4757b29a60bb2b1bbd465785c1703d4e2c04878a299a173b1305bf))
(br 78
(br 195
(br 127
(k 7 13 0x18c261b0090e06b6c04c75fa1fd7ede0131fe1fa7f5f8166430bf81413bf630a33659a36b61cf430d784b87bf1678e17bf8bf64b9b6fa90df4a3787f8de3f621cde1fe3a9bc7ecbc43726d74fd48d0fb23e8c09612117f0e0fdb79caa521c3fcbf378fd9788ba7ea47d18de7283fefc0043fd1cb3cb8b0ca8d531640754bf005bc7eda413d61eb46309616f3)
(k 7 14 0x18ad72e80b70e2fdca9a87f24703af2d0040621d723d4016ff2340c1544598df5dac02e28017905b0e6fae0b40c2d2547cc073f2016542f2d3f90145b4547af1f10ea5997c985e8a0bcea7ea17848d549037905e75936685a935e1598a6575036dea5545549bdf8e1470b68e2d05071e1875d04c76e1b8407ec398e5cdc18613328731b79ab863c375174b30565bf17))
(br 222
(br 201
(k 7 11 0x17e0fd97d14d700b261fe0275c93055b6686b9fc8f99ae6a2e81e0bc81528818e21f118a062a519f902d871f10a88a49513f909226248789f0345bfaf05ad7350b2452d035681d4515ecefcdc049690eba21ebc3f643836741462c3af8b87f1315f4e7f7529c5f1bdbcdfcbc61d385f3d7f590c7c23a83cf4bf1d61dbcd249db327)
(br 171
(k 7 12 0x15ecd11d7f26169b8ba2d170d4d61fcab49324a38785a5d171daea0fbf0511f35691c3cd607df8ba32968bbfd9fb8ba288f98052d2e9fcab437470bcea37bf0b4ba2e3f607e2e2095d2f8a2092d05ef237d761)
(k 7 12 0xbf35c3c3adfd797e6e628b8ba7f04944d96512f149c01d983cd75f9b803511d6febc3ad797cae4e5f8b4ba2e1740cbf370eb7f5e1745b0e2e5f896de4edf61a80f3ad7df85c752eafcde4e7eebf60bc1fae6b9677e6e239af7f5e2e8b86365288babfc5271fb04e2f15131cde13dfbb28be27c52bcbf1f22e85d5e2893bf8ba270908f6654d781eb379d761)))
(br 186
(br 183
(k 6 11 0xf1f8071ac55d03c876bd70bc1303bf08ebf2d18a1fa655d370d40315238c56b96dfd78be43ae8b8de37bf824b38d3285709ae90ebe63c527)
(br 165
(k 6 10 0x1268d014dc02975667e2028b664693155a1fb0e631715e5705e5c3a0bbf9e58ad875f82e2baccb810e1ac8431a3b36234bdc2e468ed385517b327)
(k 8 12 0x2adb047cc9707c9bc8d659df9b8fe005fd6462d3ba903664e5f80fdbfa90b3c73f32b14840195c7e62266fc24af21efdc42acfb287e178cbe2b798fe62d0b474629fbb1c139fa71740a5f7fe1172bcbf0045e3e2f22fd7454acefc14dc051685d16f0bfaaa4095788ebe1f88bf0eba53807660ade62e005bcc5497afc05cb7ff11b0e4685c3d97637f308d6f331d1affe31dbcebc5e9c018bc5c3d597f04cbf1703409ad47b3278b)))
(br 201
(k 7 12 0x5f8060164c3fcd702adb35e42db340c0925b0e3e218a065a2a519f91ae5b49bfaf0350196a89acd71f12cefcdc65afc142fb5f21cc121c14c443d7a897e4cd7849686900c3ae8b85fb7983bc226659963ea0780dfc6c0e8998a57bf8dba8519b0dede6fe5e0bef8475079e85f66f5fb79a4857bfb327)
(br 189
(k 6 11 0x15e373597e4708b7f5e036de64570d78b96847175f08b7e008be7187175d00c470f00d5a471f11740d6ca383e25a2e668c62e37bf051c28e17db38aba18c5c57b3bf2cc5fa96f27)
(k 8 12 0x2881e8e1bdf85a5d1713f49ea2fb174fc49c1b9685a2ebcabc0c6b978dc6f0dd7df97e144cc125a5d17174cfbf379395e0b6befc5d171757e6f273f72fc4e2e8b61cc61440d7e276f0ba06bf956fb5fb1743ceba38d7af2ccdefc5d1707e236b303c0f6f333e485bc9c7ec7f6b8c66fd9015647e61467e4510be08370ff2da39687f2ad238d4d6029743c17969745c76ba83efc011a9ae1e6b03efc5d194b45dfecfdc5d1447cc7f2ad0b40a8e169745c0d9bdd4d72fbf1fb45))))))
(br 186
(br 69
(k 7 11 0x928f5e31c3e7126ba4bc8009575de46e2a4cb0f5e3e203e6038a370026faed60bd5e9201654de02d99bdf8af3aaf8a30ac381c53e280ae863bf238012ff71c3828b8870ff002c618e1e3e4d9519ffb28892fe2c5cd58d10e63bf18dbceeb4028b896b2264340b9661d8e2c87319d8d69212274344e9ac076463166df6610187c527)
(br 33
(br 189
(k 7 11 0x46d781354df808b0cb80e5e3e2f2167025dbf35dacdc538bd7c439f8342fdc3e0ae82061e5cca0f4f721f75c20a2e07ff46876521f14e937e863814385fb1ffb1a3e8f44708bc4d691a1737e86317276cf44b300a9ee1fb07745e24bf178a996c1593127)
(k 8 12 0x5f97e6b87c7042e8f981bc8751f15fd79ae5d0f88d72dbf35dacdcc511a432e02aa70c5d2cc15940561d745bc22e2a95b1a43b2b14a33183fa99d3110ecac5174cb4b315912d1ac515272fcbfaf01401daf5cd438983ae1e3e602927ae06028266b9783dfbc8d659df9b8b33b018eab3004015959bf988a343acb28c2b32ce29380a0195c4e939ac6900c39f988be43ae90e0ae20368c275fb185fb6300c3b281ea2e8172c01e509d610187c51789))
(br 189
(k 7 10 0xaf14e03178f8afde443afd7454acefc14dc538bd7c07439c202ba238c70e166de73e00ec86828b85700e180e690318d0f4e03a030e37b68766fbf59174df1a0fc1aa531364247f305c3b4f5a5e1bcecbf378997e2e00b969dd947b327)
(br 201
(k 7 11 0xba0f9ebe097e0a0287e7ae06f23185a2a24dfd78d659df9b85a5f8038aba5781d7c14a1eac77e0d0061c145c632a9673a3a90e055f8bacc43a752c241759d69f801554391f462c8274eb324b1b28364761c045f153181f6619dc527)
(br 183
(k 7 14 0x21e3454aa04b181587319d863bf17c4126562a349c1785a066213c6801978b4f741fa59cbe2b5c557ec871bd8c0ac398cde7617434d61bcd45d030b8a8de4e378deea32b5cbefd7edbec5fe28bf3117714cb1f22e85e4e120185e2eaf7f1e75d842fb5de55e3593b68d657df8ca2e3657c4b30ff1ac246365054c78a8d273f7)
(k 7 11 0x1549d012758c1f1358c77e206cd4e4f4a579ae6e1770c5c4e2a3589c2f3adf8d6578defcbf3793d28bacff09dbc5a2adf62bc6f7e37938af1bdf94eb327a505c4e2a7ee054030e6b8b654b316b184ede09dbc0595054a76b80c38a72716b1c7b837bf2cc9c53b18b9fb97f8018f9a4de42d371385d13c38bb08af1b8f89ac37bf13b4e599798bede13a02be6b87276d))))))
(br 195
(br 69
(k 8 11 0x1fa9a88716e54d6bdae050ddaed61e40137d717c876b944b6bc7c402e69aeaf490d71b870220ad7951a4eaa96f37bf01943c4d3461514f8a030eba008030e0a2e206fc6d07a9848e6d8abb25e6022b53f46e5d04cc8510ff9df3ebf63645474d636f846fb30e280c388f91ffb2b1440dfd690212c60884c7fe063a3119d2ccf8263a5688d3d0d2b2de6a9d107d4617f352cc5e8d21016f27)
(k 8 12 0x175f97e4e0169c27612751c5a289ac4765939798082d511de6f7e17dbcc3aa8a3cbf8e6c92d64778553aa237997ed7e6c9dbc2e81824a89697ebc511697eba6e0f886f7e0b2a07e6ba27a30ae9fa9b1d4754fdaf2e827755f150d64e5f25417bcd707eae1175d05d7c1f1051b7c21d544ad5f6f165678a4e030e1037e6b092f8229b85efc1425b7859b287adf83ffe9472cd1a59cb29c922f612763))
(k 8 11 0x9c516b8f99783aab17e271db32a4b354e391e66bafd97c979b80fa87d581f13735c1cbde4050044c5f849c4bc5c5f8286abf3717d7e2e288246951e293ac80ec38280a6b8147cf0405cd35c6a6b0f881b0ec39befcdc28b5cfe45fad06bd9d747070041a808d8023a02978ba28476295ea25a5f1467f7132837dfd1e2ae81d57afcdea21ff9ad945fb2fa8ae751d18daf149c3c87c4d63e62882ad68e078bc6eafbfd749)))))
(br 93
(br 96
(k 7 14 0x6608b1e6b07d71e41318cd9b947af1e4d73710e5fe2e43d1ebc7c57c65098f20d472e47387238f885fe0f503e2752ff07a907a50e0986a1828051d1557cc5af17cdb6b4908d5f691731a52902b9db0d78a5e61fa0bcf174c0ed9a344ff5965010129fe315acbcd7226a32a9d8cb23e28bf1fb01f3468f1e36dbc4ced89b586997998bb60255154d92f305e75e99dbb95f8b27)
(br 186
(br 127
(br 189
(k 7 10 0x11f2277042de5c51363e62c8c25a7662277449f74cc4d680a4e849ca2acebff8aa32ab4a54e98808f98de54b4caa0276305ca02153945e6aaa30ff7f11e400e280e3f1311e6b47ccbf21c7e25a6f0ff07f2020a8061cde7647cb155a09991fb32c8e03d563c165bf0462d6078b2021dd98b30309d3103793f9549682a550aa3e20f015f4f9)
(k 7 11 0x11a57954652bf163fd7c46528e343cabef4b23f61fe5698a8d1fb993146296a7c8aa0a4e93b8a0b6953aaa19604c5d913aff64ea7c989798095a3a8cac5b346a7c98a091fb9915b461534d5e4ee280c38b3090fd8139d3109662c5049681b8fd884057c4e80a8e3dbcecc557a6c124caf44c968e9ac7ec358982459b7c682b8a654f949))
(k 6 9 0x3eb8b4be22cca2feb8f8824cd824b6fcdc633141e2f8be1e5fe03150490f5f23476492d4711662a496dfd7826552348d8b4713a02630099d470c3a537ad551f105))
(br 195
(br 51
(br 127
(k 8 12 0x16aab157e6d93b8a1983e302aa13fc817fb3171dd4d9470d9c1c52d2f3010f2267546aa48d5e98ad63629d1d7e5fe5aa6ccc53151a3f232a353fc19aa7171c61a391aa9a72a4b62c043e4ad034d6ca6cab424133a86cd90ed983f23ae3a2c07166415184043aa8802bfc2af055df7f0e77acc6dac8086f39d1305e023645b03667fa2c85e681b30bd6622c3e4d16959019724c0959001e5512057e6e34608271c99274264c1317cbde400c4c742fdf691a2fd15f9ba96f)
(k 6 9 0x2d668519b13a63bf090476f1acd87c57cdc3305b2ff238f8af851091456c152554704b6bc010eb1a0649b355e20554dc7c416e3a4d9aaf1d63455374305))
(br 69
(k 7 11 0x7c57cdc0b65fe3e2be21c7c57e5b5e1688a20554dc7c4410dd54451bbaa1828227516456159d74e1c1f11d4d4af62d483b1a362d89fa0a204650fb4fd2dcc8548887c84d98a28d0052f36fb0bcda48d548d43e7147516aa84b2daf0107507fbc8ff322a6966cdc0be772a3369620552d68f096f27)
(k 8 12 0xb42417edf361643a79bf092d07c57cdc11c7c57c810cc8eb621d44110ea540896714050f041f112602863c8f26f7e125b5e00815c0f78040c31804b4690cc05d417f193fa6aa862082455811f10516c0a4eb6c54cee285e5955136b641708312daf0433e0f1552f3011a5de5516c550515426cc54a36f4d6361a6a99bc51a65b5e69aa8087c946152bfbc2ff0abc061c1b985e461af12f04410026f02172a3cac14b20415a9619b1df024080862a38d2751ed9a9096f27)))
(k 8 12 0x5a5f17de42d2fd7815512ccdfbe23488737a8afe95e7ea3a6b270dc14474025a5faf0bec5b4703e6d75a1bceb5abe0e0789fab0e8f890c1514af0b41e1f1052bcf2579e4b23e6579e45b25ac87f98a8d99270871a7917c43053711a3e616a3afc875e0027e29f71f312c121fe4685abf5929cdef29f20fc4131a7999278b17dae5fbc8be23afcb6bc994d82a44accdfdf7a26ebc7510ccb2eb23a6b27490be6e0de5fe4ca3afcb6bc35d697c1cad238abad238f881d75430545c9))))
(br 165
(br 69
(k 8 12 0x6f2d5786b351e51c2e2bc3c3e2175f07072a63b08d3b1583264619b0d05b87319be6e8c1242e5f3360ba9336b262bc81f5f30d78381bc346f313b0a6627f6b20923a172f91bcee6c1f18207316328d7a581ca4a348d1705ab35b3b9906f4b3b196a617ae49fdac81640574b337c5790b71a1640594721c98296c75e8e4e23803a28571a8e1e11ebc7c43486eaa8e2e16d1c2da3aa938ea2cd36b77a23938ae0f17bf05)
(br 96
(k 7 12 0x9b19d781c0701ebc47124ccfec0ecfe5b28f364e03c0e33af11c45a382e062591d64fec0dcbe3f9d117d651e6c2d8d3012aaf98d1c5f33af2707c44e32df8287f80baf83862a3afd781f98787c51d7e0a0cf6c27d51a8e2f99ed97f2cb1b88e7f34619aae885f33891f4c655d92799)
(br 78
(k 8 15 0x2e98233af1242f924a98ec9c5d05c5111d6ccebc790df47362bc34cc2c9fd81d032c8ee6d2c1dab42c8b207923b1f301e7f2150ec5b032d12d674e6c00acd4de40131d7a39381f8cd8683f33f12e8e201eaa02d39b811fdd0607c869cc661143e8c0f5f979ada38287f81719d78661256642598e82d03578d82d812e96f4c5d2d9245b8d3b04ed3acdfd45f6f365e89a62a2a8c4b54c9b2d8932d34e6c018f9b4d6d3fc65bfc94727136950d07e420f1f897469cda560407c681e212f715a719517f68c34273f5b470599)
(k 8 12 0x1755e0de23364e2eabc519992c158b42b3659472726c5edfa38287f80e3c8923b9b2717c963303d78ba070cc0f5e004aa1a0df365b460a9651c9c2a8685e64fb1567d1c143fc2389ebc578395e9b272f91364e7605c065a17de41c07af0fec18a3bc8960a9651c873796cd89b4703d79388e1f1138934703df8287f85f07017475faf017ba3aa8b84717bf050c6418c5551c4e809543401477440589a30e431c51527997fb53))))
(br 171
(br 69
(br 115
(k 7 11 0xb43e22ea199ad716a88c93aa181e638b341e216e487f87c3c2cdc5f40f1790c99f652d170f8a3873a305ebd5b0b8366ee21f0bc792dde81f12f171ba38f217ad8aa0f07c4bc5c712ceb42ac4cd9b848750f88b4ffcf22cc7fa121790e2c2fc57dcdbf)
(k 8 13 0x8df811ad5ee09251a21c048f44b1cbc5d9a0dea2be5fae81aa31be0c17146ff34b4dc1ccdea2be0047c401178bafc4cc3b05460bef04346f2d8651724cca398a6528e6878846c38787c4871706f8bcdbfc907c417e6df9d96d781e5fd1c4ea38f880bc3c5e51c5e3cd94183544ad2d8d9413656c120d0f10fb581f0f0ea6a559d6b47c42ebe359721a1a8be1e6b8f8e48ad0d0f3ae8e18b721ad60022f2fb0d20800eb97bc8b82fd71f10f15d07))
(br 81
(k 7 10 0x175d66817884969b8662daf02ebacd0b412cd37073cd5f19801cd2daf7f1063399feae85e5acd0b4122fe69b82da3b357c43834bed9ac9334ecb6bdf41242eba123717ebc5b1acbecba33071f)
(br 96
(k 5 8 0x122f9b835cbfc178b475faf0d7ae5d1721a2a8f885d7c1cbf1d43e28e0d05)
(k 8 14 0x44246e199825b5e05a86170defc241f116a382807a34b48d5d09174dc05c3516e3dcd7249fb8b792868ebe1a809cf8f7092ca7ee0cb821b125f892863043410cb8751dfec469ab0c678bafe3dc175f8921d433f72ff17dc46a390a1d7f16be20f890d7e760bfa7ee32ada382e5f65aa61ced079d4077f925b5e05a130e00c0f171b84df84e96e0868c33f9cd9265a16cb63dc0ecd9268d2d1fedfc69ac8742d930f10b4812dbfd9d9fb88d2d07c4ee2c93468dc2d170ca6621d185a1f1735bc947057d))))
(br 127
(k 7 13 0x6f9b05d52120135f707f98952127e3357dc1fe09c505c26ca9f218e6c63378481fe2e98c2463c5012c6ca019ca7ca98de3f83863cd04dbc24a9af0bf75e17d8c79a121e218c254c093b1fb03fd9a314b4fec4396d781f26337cd90e2ab18650f6f097d2bc1717c4f141fc75d41e00d5e3b3f901dfc5c5f9fc9fc4d949b390d45509a99b25581091f)
(k 7 14 0x4eb82fd70fe40f0fad606172d0bd5523f921ca91fc97978804cbc40dac2f8a5483c1ac38b9f8150302606470f3645dfd74247f0ba531745f5c7ec35eb85e0fbf1f077905307d71e53621849683adfcdae83e2be6e608e73228afc1c1705f5ca2663150c2e0b8bdc1f10bafe8ad1d7c0f110f46c14d8245b6082725f4515f9528676315ae2abf532daf)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x20000500000000000000000000000000000000, 0x1259648a00000000000000000000000000000000) :=
  (br 123
(br 162
(br 140
(br 121
(br 104
(br 127
(k 7 13 0x31ca81ecab1a443cfa40464495630d807a41b83172424b888fe58b91f07a1fb948c1a58033912424012642424cccaf48a706109729240898fdd8b90914e0c971f290954fd4f8165e6062464ca7666681114f6b1c2481204225707f48ea1199956303c17e97ca7f8c119701a5)
(k 8 11 0x71a5e941f0390fe6ef8f6c057fc25c4416131f0bf54ad50980dc8e981298e307f484ccf84f8c619729019d1c74a0d80c03320725c1e3f220d884ee13d47c4bd2ce8a65e61603e958c050f84210f699421970f43e96441d006171647d78c2917e8ed28e92ff0970501f1d2cf8291dd501870052231a447c910598ce90f9840408b180b08f183c067e940792622720780a361ea4c453c63488112f95327c06ce640b0bcf4295cc2452adcace92ac64b8ee1f224200a040129418c60680d2902b91f13ad))
(br 110
(k 8 12 0xa5d607d28420509d4e10a4ba95a226a8088a2b0e642ea3c8955a221fb8ea732165813b024874e9a8010053df6c257312595645300dd84f7db39856ca722e17fcfdc0aae029cc226d9cc4e97ba78908730f03e4a27112b4b1549395273252f9007527321a50a414d493873b51ca549524bc1f13efacb52960484ab08aa4bc9d1c80ecd95ad04ac08f9081fcd057b0223e0f81c078fa053efac0f27844841f050e53a952f2513)
(br 108
(k 7 11 0x1f04be5830f9edc82b57328a6178f6ae561fa3281b9b4af29ebe83a2f07e995521621e7c996af2827bd297c84f7528b82b0b2debc61aaf3e2beaed8992b0eb2808019b3d87a2b0087c94014a80f57fd3bca12fa830fd6830c5cf283cc3f78c05bd427d95859e301570d13)
(k 7 10 0x3a9e82dec0e56918019d02e0c0cd5c06942f5591417057d0d152650b05c0401085ec4c731ce745e63d898210456dee460c1ce1d14db085cc8ce541bdbeda883070932a9636cdb2117094810d130520c6581564733639d680541a076c7d730d2336c36c464448843be7bab539a788b8134ff04cbcc2f058f40313b981331f))))
(br 161
(br 86
(br 102
(k 7 9 0x7e20de08b519a9a1c0c198d8331b0fd033bb1b670119c673f101fd2fd99b3e0829d7d483dc19a9a1d9c0c3c3f1152a6870319d523ee5e3d90e7183d4c0c02358af953688c6733bb03ee1fa77a91b75)
(br 93
(k 7 10 0xfb919c4408998220f4e036661f71f507e8970da488978a20d81b0f008fadc8072f1f706776197275a2c928388d78c353cd97c0fa928ef765683d792614da47f4bc14bb3d85fa0e0e8083b8f9dd87b33491b75)
(k 8 11 0x258258c25a559c1430896d43e0fab3998c63382822661340c4d650bcc04498281ee3bb38187836ea3f33207e86701078290e06068cebe633938881101b197f8096306787030fdc44cc1f25c590f6705a59f06797275383a172281fa56061ff94d4e47ea9c1c033305cce4e2203dc0c01929e9ac0fd3bd48560fcb81fa0fdcbc4f46c44bc630f63a1e221ca6ee067683f4a9771b75490475e0780f711172f8b2ce11d78381e2c80859530301fa7f33a98b2493f71133d5)))
(br 96
(k 8 14 0x36d24088176db417aac76c7fe291d4050f0ff447442f3a8363ff13ed8e1bd11127c7fe19e887aff87bdb358ffc08d281989dec476c0f6bd12f3130e7aa0bd5a3b62619e944fb3c385617ab747433438a78c810159f476d7fc4f8d28113304c176cd65e6020d54fbdb1119c3c33d2866da06c3a67aa02129ec735ff19cbfc6533939e8178281d01088933fb0f33d11489dc809829192e52fa01c121ee01eceafbb16cf4cc546719d5e7ee4b9ff8a4af03de04cea660abdf460ba5d55e050cf8e125fe02a9995af0983ff95672763)
(br 91
(br 166
(k 6 11 0x13f45fa338ce521eed45217e8d4e6e967a52f91f467290ce5214be97f8018471c72b3f4f18ae967c4f105ec6fa2bd8ccfd6e96d18c4ff38f1cb52ba518df4c71594898c11301fd2ce7315)
(k 8 12 0x1bc1115cc0f7134d3723993e11a481be849810069a6d08a0692a601a9c9256c60ad8ca77b13650e7260bdd340c0318e94be4639f304637302b680d9edcb0429b38189657d4b98a98e539143fb822287f73c8118e94144c3c53052673db93ac524093e3d29b3d2b1831d8e953ec0f10d93fc71ac58c378e7a262231829b934811610467d8e9452c985363348feb683602956d23fa2604dac4b129e9261fdab003399ec987f6a4540fb80dac00d2c4a567a0ecac0fd530067a5377a912e0e730d8a62b6311492f))
(br 76
(k 7 13 0x2ce5a99e54da0d3e83dc1383001674a9b4098086d283dc13832f516a026307b9f413831f91b40f731a58c76a9e207dd064607b92a25634b04f2a5cab5b452808699705a3f21ec64acfd618c8c0080f2d63250033a29493c66aa943d8e54016d67e9)
(k 7 10 0x338036a06ad67e942f94fcc82203978a63d754901f7752318ca51480da81fd0440434cc0bef3c943ee0d67ba21ff8ac7d60c1c4c110080f4e038cebc072f0a61e21b00bab682e0baec875aa497e87ea670566ccc170507ecce007aa493d09c183817a48fd82a0fdb1cd84ace3dc19383db93e81e21b131cc5452da99c2a4f948092a0a8fb8061f72563af4b)))))
(br 166
(br 96
(br 174
(k 7 11 0x811ff07fd021f7691836a810fb9e93e1e86ba23ee36204f405db2d43ee13c0b1815bb0142240b5acd987d5cbfbad4a4205addc325fd48c9a5dbac98b25f1aeeeaf478c03ed4e0a0460a33db1ff7f71f47f36edda8f635828fb86b691acbd4e3b3668db331d4174604746b1ac0c0a07fcf4ffce314bc6c66080c0a7b9a0ff57821dd3493ab05d10f)
(k 8 14 0x67952546602b39a89b0a1983a20415bd76c4d3ab29cc40f180b2e0287b3d2867910a40afa13417a73f12bccf8201ecebfe7d318770ad665d03b60a732ff0052b00bc6debb61eb6cc102c8b2863814b8d1050f6739d2cf80a330ccbc330ccbe4747501474052f9b0157c333188ebc3331b3b68d62f855f1ee9ac3f4bccaf73182c61ce944a4b0eaff6e9bb3367150222b810cc659b1d0cc0e8fab44b3b60397693330fd5f0a41d3f71cd34ea2292d76475e03fefee81398e982119717fc33a515782033d0f67d5))
(br 81
(br 174
(k 7 11 0x1c76a3387a31f1da8319eb8ed47e57e43d0e96bc69e21a4aca7e319c74bd45106b5645094f576c6fa15ccc3ee670f42b0eed9ad441b68b1f596a0ae673a1a4e98c569457cc5f6253d7d01ff1f52ec6b3e561467c6da2688e866cbe3db29)
(k 8 13 0x4f1b518ccfd63199fa408a7b90ee51662f2ddb0fd328018db8e1d9ca41112e229ee2f10576a296503c03e325c459c2b7304f6a5a99819ab511cd8cdb329495e0bd34bba71c60f032783a5f56121d744127333672f9a52ecd6290c608b3d286a525f219c44876d867876daff98d3a533f322885ec6079881b53199d7e475048b432a898cce3ea734f1a5144c628b3f58ce49844d645510aeea2f63e96d))
(br 101
(k 7 10 0x52150a43c4465a8e62a758bd59c534a07882a29a55fd034a5278da94ace52834462a2ff9ac3a47d857a59f229e94ad81507ed3c33251f307a0a859ad6c3325bd0383b15078867eba5279503fdbfab1e959c72b7888c6f111f590f4ac6098337f563b38a8176ad388c9a7529bb)
(br 91
(br 102
(k 6 10 0x521980ebb35ca87abb0cdae9c574d0cc0fe81d681c951997d58999625149962514a79760ceed4453d2ce1183fa85ab00e2fabcb0ce9dab2573)
(br 174
(k 6 10 0x2e49ece6313c43ee0d6d22fff1a88681d8f317a93d9c278f28bed694db0148d6a228157625637d0e3a55c9ca579d0d0a2e5357d29)
(k 8 13 0x13ec3fa08e4cfdc4fd42d38ca734d0538619fadd229a71d2ce294d18cce290521a7ee0ce1a5f07f72654733397fd38b5db3985fe5f3a6559eac0178f6cca73254e60d78fa59d3694be433f582367e9194e943b3948c6670059d67e92d5f44e87e8932b653a50ece525fe0112bc995805e308b7aed852ca1d2461ab573053c600ab203e308e39cc2b8478c2bc788aebffa3d2cf4b3e2bc5ec62d4cebf219eac5f633e58b53c69417abd8ccb129cd9fac0441e57a567e96d)))
(k 7 10 0x289b6656306f5db0ad958c0512b3f58194bcbedaa26d9c6cac600c0a1e4fb546d9fa431f283f638e7d645795f3e561d4f7db0e30e8fc81d5b1797adab285e275cb85b2f93a67f8c3acf4a3a8ea2e0d9783ee3a88fac7417d5837762d78c36d61fa609830a0eb9646255132cc125182feae9bb336715)))))
(br 171
(br 91
(br 181
(k 6 10 0x2f80feb6e58bfeac6387f5b534a5368e7563e9a4089cc842c261ab197bb080566d987f40f7630159ae65a18c440a0999db6063e94a1a157323)
(k 8 14 0xbe13cf0f026c22311134c316934441d30c4c3c1417ba49862f7210744c1a898137f52d04c4b9e9097b93594c355815109e81e21844642153d672f7134118a97baf80fe3b387ae63a2ac5eedfe3d084d23d4ff0d29f60e9a5bfcc3559ee389878186d1f70c65b9e31b0430cf4fdc23c7730f187823489ac6e6ee18cb436839cccb632f72688d781cc842c52b3b184c31d29240b3190d5b08c62ff03fa1663210079e9231899684997fe185b2fb4b94a13810308463e7a48c6038683fad6261535234f))
(br 96
(k 7 12 0x235e2f278220f0441e7321098e65fe6d610260a1841cbc5f4fab0c6da1b67c153407015350556d3c5d8ad7e08260a46108546a84c1c3c405a58342ae66681cc20e93c1d734b1acc115230317c7701eb50f13fb398e9fd4832f9a83a832fa999a49817b75)
(k 8 10 0xb33d82ae600e1cf60ab9afe80510e075e5a4d1cc439e90e3a0614d023af6eab60e9fe45997887321c71d474ff47358aa40ad7cb81ee731d0b21c0e3abd9ccf76431d7dd89e0a83803af07d53c1f52f610145f4f01cbeac6d02a680feade08c75e05107aa6d304541c8cd50bf5b4bb0bb6daf33878b19b2304fececcd0541d7c3d3b86a530f11d7b043b2108fa83d497712cc12315037591)))
(br 176
(br 91
(br 102
(k 6 9 0x1061d730be6f7b107b84626734f12a1fa2688c0c851f72a44a4b275361fbcb732f0ff52e6309a95295d8952f9128ceac4c53dd87b85f207f4f6944a4b7357)
(br 110
(k 7 12 0xfa2ff8989e2f6f908c233f9186b42514969fe95601a682626d7a480fdcfe68032f755cd9ca1fbc72f09a0fe924fe63d4032780692de64391f25a43894fe55b8e9b9d3d03f65e00d944c4926d7829872bc2e2f259d3513c9909818ae2f1fd12c529276986942be3d4fe4af40e69a8eb4b028a457207b4c34b8f2a3d9820a4394826570db117b43f69b6e504ce6df3274a17d9ba9a2d2559)
(k 8 13 0x730ca73211cd260c01d4996940687b81ee533a1603dce6ae0fe8a2e65e14e2e0babd25949924902429e288a55c0fc544b511b990852925e1fa2c924af0f07f55c0c306922fa7c769aca39ab81852511294b5a9e0faaf42136e387f4925e7afa20d4af63948d0617f9b7a4cb0caf6474aa229c3f42ff030bed9695111b4143de440f74f8e53d985a1497b85129a73b4059f1ea681b2852028843405510b4953c548fb9661a9347f414235987a92065e0154471ce93b067d295713)))
(k 8 14 0x330fd910584a260153c2215e1fb22136fd4f70330fd911942c26589940f4f12484bc898c47540508b690226bf2044bcc2902be87eecd43c88af9563006ca4f17899fc8fa8db0fd1e81ee3283dcf4cb55a54461fb223293c252f130cd2a40bd8958d6402beb985e2a098ae0f150557f4018a8273e20a826159f1c70544ff0a859ead861a503f6732faf04e2a0609e3d43193b7981fb63c74f02a7a0a8581ef220a9cc36033f98271fbc763499502bc7e465c3653813a749268193ddbf43f615bb4b))
(br 181
(br 96
(br 102
(k 6 11 0x1cc8407b8e8731d129e8e77a019d4e6426baf0759563428d90f50f79b17356be258ea73cb67)
(k 8 13 0xce7d0ce3a1987dc9969569067624bb3858ceb1632441608b180a02bb80afa044ce4406e541413ca964458cbfe7c9537d8273fdca9fba2c56c89f48c1fbba9179632b6cce73614f10cf86750cf2e73bf11f5221a3182e1f31fb9997b88cbfc971cdf46739dc8ce736919c2c40b3b1d2908d26c9f4331380f74d25b93d12cd6ee63490745997014db11773e8ea050fbc8803d68943dc12b48f4cee425636d04a179b5da8d6251f71fe43ee361643facd31cd211d103f40d6ffb381211a418d3ec467ccd3d1a4c711d10f13))
(k 7 11 0x179d982a19c1ee067b0e248382ae602e1c15730554c2940e1c15733d5fd167023982b674a528e65ea0aa98e8a6770b4462a01dac07a9206cc4f1c151361c871b0382ae67ab604f1c07b8543e40f703dc561c0c7f9054ff4530e8582b23665cb9ec852318a8161a230031f35b1282a0513efac64f4a319fc7ac70ef22639e8e82757cc886b3f753b34995))
(k 8 12 0x166ea2a2bdf4af15c71f44d00dd454f4ed1d8752685ab95e0a9fe80a186bc3de471c150ea2a7fa559d644bc48303f5e83911edf4269d40c54f76476827753b2b818277559d7814a5facec7da09dd4ec31f184e16ae2ccfdd4e0f40c4eeb5e932a3297a6aab873dd752f303c0f3a9ebe81e21fb0442449950ca3e089d43df66442be1dcc7b39ab8360bf50b0ee6ea2a3a0529fe1615ca4570f77d0cca50fb38ca110370eea1ef220795c0375150ee6aa7d9aa492fd2701ee5fa6d8700cea571563bb)))))))
(br 139
(br 161
(br 180
(br 120
(k 7 12 0x3686b070aa54462e6ec0a663e07dc54ce2300c0a01f2da1f069fdba6e4cc23b59108c17d6814396b4dd0c076b17e4a70f35a92b6a085e031d8a47f53882ef520bed32cf071b505ac374308c0333bb61)
(br 165
(k 7 10 0x6a1a83e69c65a54d71c3b8440fa4444ccd45c8b5099225e7bbac85487ce19160bc65d866a0232cd435331129c2798f47d41e8fac89a879861703c370f90a7221f2f135777f07aa935816447f105c3a7ea0f9410ccc13d35846520385c147c7f458970ed88b6ff860ed382e270dc2e1a23cf4b03)
(br 174
(k 7 12 0xdb262c953279217d8226a258b03eb82128fb9d8e50907cad4635abe9cab583176022b0d10c1a231f74b1447db514b09920ba4e2c761dcff822db05822010ed0cf47d6b1f70ec2f53dfd83e63b612b16b062d664343d358fb86661255f104afac6826d8419f07e8d663970d4f4ffc1155044255f10cc6b41ad0054217888d72e3ee2b22c220fd0ce852f77a22ec346325291f)
(br 102
(br 172
(k 4 7 0x2203992f81ff064413764b23)
(br 68
(k 7 12 0x17c4d3b7f029d4b69dd38c7251dea4013b8ee0fda153c90a62f333b59261b9d82f73ba718276237fa90dceb76df22fd80f9b68fdccf2e25dd82e3b8064f2664a95f0033addc890496463f20b6255fb5fa9d8edc953a5e64435f2f9)
(k 8 12 0xfdd920fa9bfc4f754b7c8be4ec04a58cc1ba687cc06db325f127521107eec8c008fb82f089ff926c9187265f28b01090963ee12d6a08661db7c87ef3e08a5cbe47ce50683b88b187dc33bb0f303f793018eea4569fb99f5c88062f4b8b219c98466a7ee17c947f50fca9c592e770eea75fa1acfe4801cbcc806be19e797c82f76d648be45497e9adbe4ef3d4013b95254d08a93f71dbb805fc0130e84a977c90fe4fc99fb8065f2128d62c4472b38966b9d97df32f1)))
(br 93
(br 219
(k 6 9 0x9a3ee04d68be06b63f8078e0fd90c7cc9443498ec2d2181c283ea1fb048870300ced0eec27a83c6a42684dd83b21ebfc3c43f50d4b0b41442c583f5c7029aa9c25cfd6ec515b3b4337)
(br 210
(k 6 9 0x5e032d4ce021ca0f1faf5b199e440962f1c3f529fbc47cc1fb87cfac4b97898e1f33f5e96f90cca749d4b0a0835931fc27bbf89864d34018973d443358b05fe863e63fa4c43593f71f)
(k 8 12 0x22c0fa8038f16064581f5075da6bf8c31a9fb802d6e18d724bb02a6c98560103e45e22a57e54644c1128c10f92a4fd57e5046b2eccc3b979d4b08f981f53a8d5fcad2ec0a6b2606afe592521c581e8bdc44028facbc981a8fa8380507935dbfa694e2b6a46a257f1443d00905fc45e32e3080aa935c895249b5a0f4853bbd4c186bad2ff8257f2146f2ebbdd1f3b0c69635c89521fab5a08a935c883f56b41e92449641832ec53ee8f50c2f16b1f1f36f9)))
(br 75
(k 8 10 0xa1cf8b0ee129135170bb6f329d2f8f16063fab3c013f703c9701c91dc6f313dd52de32e9b263b83f42d644821fbd62152e1c4148b38f981712ac99ec30bc5fd64c59018c3269a1922ede24985dbcc1ab7880d4f8f1619f16351733d6454bb8feacf11933f70970e9fb92ea70fdeb0e6970e1eaa576ce3e73e06ece4109126125a0480a3f2a04534cc9330cec6305d380fda71fb15b279221823267ee439bc45ee658680086a1cdd0e2d2c2902504cf0880ccc2d06e9a008445c24bb4367612f9)
(k 6 9 0x63413088cb520be883d20d404825224d4e5f2165dcc36781a9cc793971dc06a7250862f23351f)))))))
(br 152
(br 120
(k 4 6 0x16450d116d44f707b8e81677a9)
(k 8 13 0x4d104444d0129604a08cc4425e482cea4d1f999023ebb53a5041d5a8f83e0b1260a9a3581564e97587c46645900c02160049e23f2eb5887e8439b7aa5c4e234b3e2c6041f0fc8e8b22696414a14508868a55f90fda854e49364ca91f31640f997fba805030464d35beddc54914375f7c309a0fb7cd080a0396a70a92ff37cd0ba9d8348fcd096432fa65cee238e1dc069a0283ad60292ac8062087e8514cb29d96ee39848cc467db41d4b392962c9343a50dab5897031cc69b11a476851473110458e3aa84ec1177a915))
(br 188
(br 166
(k 7 12 0x37473ace49ce131f30be4e70987ee2f97fb7f503e67384f2564c9933fb00c7e45083dfd48717c6158693f76487e4540d0a81229028ce94be433a85ac861982f3893c905e2c3e6279e07a39ee8590a61dd9597c82b67326879c07ce5d3dc29c91e83e68626760226afe19f1ea3fb3c7d4944eb233ebcccf353242bbbc33b01e593d03d5)
(k 8 13 0x99ceee2087c1f52c8cf88a5903ceeffaa4fb54291303c55ce077eb911054a2b3e05854eb91d50227741130736cfa298ca7a77911acee6aad41e7fa3d150bcc3d3ff0f59e3b3be88a44c7e5c6a838ce4987cdb6640acf8d23dd51a416159ff3ff3545b0282ace07cddc76d56d9939c2b2a054ffc7dff46905854a4158f9934228a67d7c4d056789a45159d86c9652f74b14503dc0e7bab0e0627df41607f55dc3fd0ff44bcf52f10856d992148c3ecd50f1573))
(br 172
(br 215
(k 8 12 0x64ccc9887160f8dac74e0043f420247c02078b0864645eae08fa8ce0131846079101d2c49ddb040e4a928f8292636502127485f6322c613f227fe6b05592d5950705e62fcb7bd883dce34b8523ff6f501c3cc15d16727c7fe2924d17a2263e2208a12028fe095a0e294c6ad9993730c2239f0feb623f103ebef86da618db4e0da7b4e5ee0ced27f8fd0bff0dbec7f2f1f312c47bcf8db9f27e225cd23f227dcfd38be2c29c5e5fe8b4b12d843fa97b8fc54e2f6d2f912c25839fe80e251f5d503)
(k 7 14 0x78b183fe112ed260b2e22c7d493050121c2a02f390e5d8297c81811c887d0e53150983c40fb6855cc1f5399260a021e8ea3307cc6a7f134f47e5b42a02f381bb94e8b22ca70062f047d46300f172e222c8b20e005feec141f37304d3da537d8963321576da5ee5d9182f74514af80e06dd8281cf9164514e8b07172c601bb7f2148f513a141f927f8fa9e9160a8971ea1f5077f03d5))
(br 164
(k 8 11 0x6e6a63b569c13159d8052f27c464c9f3b82ad5245de5c08c98274e08c3f46e5f8e0e17cc1553770a5ed27f848fe3fa4c46443c408c9b542b3b03f7eb1f902f6d41e9779704c0ddb69cac1ddb4dc1db6d39fcbc2f5385e20fb9311c76304f11dfa5b544510ee0b6d4106e2683b6b1d6856b6a08ad4a9d84d9323092152c55cc2f8f9822158f992e8b8e2547d54e17ccb9d83d4b8584e7711d503)
(br 176
(br 124
(k 6 10 0x21c1a1b85c61c70966e774a08bde113510d5b1600a6e5f34e1b83fb3705229db683b2f018448706cbcf822a7d5)
(k 8 13 0x52b50cb162f0263eaef34d0844295ad38f8220f95a8a58c50a290c218447c2a98dde3f6302268fa3e02846543445179766e43b50aa3e4e9f4ab2a63299703486d08bcd42865f7443b51bb2e53160141b86894a65c07d47dd10da1bb3b0113e86bb39cef9f2906173b7e92915764327c010061f8c344cf186a8b9f291f90030e1430e55eb0f81bcf6a17c8ab3ee729dd31c5aa19de610fa8614b19a18b694be48707c83443b51d843b5c76d3bcef0d10c4b21f7aeed461299fb103))
(br 124
(k 5 9 0x14452143705229d822450fce3b6811ad9f08ada05e1d2f54850b8a48a1115)
(br 108
(k 7 9 0x9f318dfe532085309633541a53ec944c7f1c15294a72a04b18aad53444c7e5c05ea8dffba299047e4153bcd3aa9f6061b72ad6152543e098708b970b0deb3eb94f33574487048cf8c3435348b203e304dfcc73b2501)
(k 8 11 0xa50fb186b1330d171c4f305cb83b6d0a8d7aa0604534e70fb58dd0266ae7d11fc71229a6b296549f15774670148227a23f2e0cd541f87031c6872a8fb9c31cec5ebd61a8ec4fe3b38766a9a97a95ad50ceec4c7f44bb33dce156b1f9010d0033e53bbf54010dc832f923182e131f055ce098fcb8613ff29818d13b6783ee79739c9e6d17f016b00f9e0fb904072e8a3183f2e059540c1ae49a2dd3b01bbb5)))))))))
(br 151
(br 112
(br 89
(k 6 9 0x4d108be053a80a9ada608a9521b0522ff2bcf0543526c7c82d9fb9a8e61d4d5fb3b06a7ee018969ceabe9213fc2c1ea48aa040de79521b5f991d5)
(k 8 15 0x3a8922b6a40bd912ea83b63979b3aa5fe0d57ea3f53b6a81401b8fd6f93f53b02b553f405ef8367a0a8eafb9c62fab8f7c2b0d9e805a71f89a8fa3a5f69a0da1c5e52dabab682ff211f43207490642fb07a518e861dba83d6f9da6b6b0812190c612190c6333f4a06e1ce6420356b36339bf6ac2318a94114b984863cf194926c54a91161c5487ca1c6c1faa0b98750770d144502a6ef9223983f53ba9a5636d2d))
(br 119
(k 7 14 0x1c0702a86da1d9aa5fe2b754bed2e9c04b54cb99150387317a3fd06aff9ac7c11036ee65045a875ac1c3d5341341c3d40705fe7617fea8ab682a6d6aa5ba82684b383984a7e940d6bb2f9094d9973a08752697d83d44d9907611ac3f507a8681a294fd4a52fb876713f4a822960dce07eb4b0edb6a152d)
(br 154
(k 6 8 0xf50705daa960522e0ec2018bc2f3f7950c7aa2b0990761085aa962f4e2d51400dab5810da802522e0840a5f2945872d0c631c0d886a2b0b77ed412d08aca4291d4d)
(br 91
(k 7 11 0x2d210a8b829ceea4be4bc10c44b52411484939e08ada5b86124b41d9697f9bec25ee10d269c5eb697a49126dade332509cc5e9a87b87a8156f30464ced342c1705c31c3d45cbdf2c171322e5eec203f7412f99905f332150f536a6c58734b17d8e6a761264730f50739d2fb614d1145e95044d34e4a902730f54d6322c9a0bfe9d2c9b611249b2a525aba4d63394a8129872d9f)
(k 7 12 0xb817a7cb0bdd84074fedb53431984bdc170172c0ba0b0d380e1768276da24db41536b43a807054d0f53086aa694ca85acfd283230da908be37d87ec9a1ea2a5a02a5a1ea05208da61169fa802528f52201c30291d010d9cdbff2c149cc36dfe0e80c38549db980cbee44b1ab4e4d670e6a9a726b183f517d382f0f513fc733f56d4d41ad0b)))))
(br 166
(br 105
(br 102
(k 6 9 0x73339e88abb9f1319ca731cc2c455dcea0836074bd0c0e87d8cf27760c1eb1da133a2c8839b19a976a65d998481b1763ee410f923fc365c73534b)
(k 8 16 0x36c847c74e605d2c8b6a31f04552ce68c209bb1cf7fa42079e44409aa13eb1d0149636734136c263444daa7384e041e63a21aec960f935426e70f31b304bb030f398fd6891026684ff57fd23cadb2744d07ac9113fb67341e907473e93742b50b9874bd413509cce30e97fc1d9d411f900bb996849b667215cd848694610a55909ab867721212f33b62e76c999d1341290a19f6adc8fa5ddccf885099bfc94273082b9a1331ce04ff57fc659ba666894a3b02bfe688053990bfe8e6057f14ff0cd0373b64fc886ea86e4cd547c61055170591e70d))
(br 177
(k 8 12 0x35a17183c611b00a1e1b37cbe3e3986d040387b9be82c35a0ceb401fe1b43ba2ec3f46e44730d94a49cc87f88233ad610b2856a018792636198b61ea82038cc21ad87a9a2b50d83d7c7cbb079cc330d6185284560147f1e81cf87b28ae03d9c290fde3177263995ef45e87d852bb932f99908b41b5079cc3fcfd9772636da398e6ffa2f8ad5f727e857a5950f57f17dc0f5cb8b1ccdf61487d99a3b0f90b15117c614ab8980b2906c3eb723a516362214ab8a50d2ec4b6a294132c5225739f09)
(br 169
(k 6 9 0x2f94b871789c1d0d80e08bcf0f9ac21fe1b5aa3a1b208070f50d45fe436d1f035840e9798bec1d534b85)
(br 113
(k 8 14 0x4312c5c81270cc9e2722c14d086c429e5ee49ce3afe608ada824bc3054b5e7085ce22bf9b087f858114870e6bb521ca5842121ca52d949d2d98415412942a970a1483ea8fd67d28273b458ccc70b9a8e914c0926667499e526adf2bfe10e2d3e421e2e94290eccf8ba521165b774374bfd3c6d59178079bee7cbfcda8a13fce610f4b7c8b217ddc90d47d1309db4148b8356f927c81efba873231c7d4290fd0fe73ce74b178605c87163590a27436d00d1f917aba694499fc9434a1aa4cbfca67c5ff3592c39b38e61ab5a50936524e2cfe4177f29213f709)
(k 6 8 0x1986a533e0ece793b30a4dad573ac9ce02d297b28960cc523e14a5b28fa1f03ce62a39d28cc1ab982ff59c12909c3)))))
(br 171
(br 105
(k 8 11 0x12c6087eb9ada8202fa9ad06a08d52fa883fbad60b2c56441c410cb608a87aa64420d29522a12c602a7ee0a978b21d6d41294210e94ab2a24fa94c9b659a877350ed48a84b996a32c7dc5417fa794a53a11cc442473857ac0a6681db644157397dc0a2fb8cc2258d09d5b5077c0b21e923bd64be55216ff4877813043c0f0fa8aa86771dad0e6777d489bfde0eb347d29130cd54342b4cd6a0f9b139860afe983766a60ac87829e0c28ccc1e71d151f)
(br 113
(k 7 13 0x609b44ffcd5105f9b0a0a9b4296d4ac32d2a741ee1e428ec38ca516315552288ed98a9179a8849b565df9133516358b6cd87650bed9b0a9607aa48797182d63ea8e3863bfa8fb83a82111546121cfb30929e33e968423be0bcec1792f867645e78178bc7211165fbcf49204832b152762fba59f7309)
(k 8 12 0x1a220e1440e732ed8db42418f5adb16651f0c6df1139a58aaef37c2c039cc2694852897f88b32e387325018522f9e920199a8610e2f1c03219db68430be737c064f70fa8411f03ec9668633c2366199077c2412c2945ce7d8405af86561e7006a201c58221607875dc01c881f5cd5dc58e6b30b328e70a76da17d8bee2a2ff05ff22428f85f61d97f84998e601e74b322569941239c28f8a209144125f601eb57dd05b4738f8fab94127983984a0ceb0cfa68960ff186da2843a2f2a5ddb505446100e0397880effa3eda39b7cd5034b8575)))
(br 176
(br 91
(br 180
(k 7 10 0x8d2cc3290c34e4a4581651a71873c08f3d2704490997c4137f51443f47dc2bdc1fb337a2f59e5a05d3a4a0a189f4587e8a70ef0c4c7dc25895b40fd4906b52619e89a083d07e9092429548967dccbc0837b161342cbe4559f9900bbd436d1542f70b4907786a71357)
(br 173
(k 6 9 0x2b53a7a1d2a824a4e7cfde54211862c762ecbfd865da197cd39520fb9cc1a274b05c2ac5939498ebd11ef8e92865a15ca486bb4d)
(k 8 13 0x2a97c8aa42319567c4d27d3c9f597ff1244953b0c7eeef36ff3bf8ca713052690a44a7afa17927bcaae62ff987de14be9547c07ec7ef4eca14211218bcbfcb67c2fd291996529194a14b8e1c99272d8b63c70a93bc31fb81f6934d0769e458b98e4a9d978169a1171ee5a45e18178b08d2a5e7ee31a6cfd289a22c5c0b4d2f91178605e2cfdc634d9f990765e45a7d645e92aed35b41de19163ba715d344c0d00f4abf218e94fa5ea3185f631f92445f639f3eb74976251f0462d8b15d943f718d367c070b294997)))
(br 101
(k 7 10 0x2a97b87fe36ded38c66101eeaa07bddd3c58051f1258c2aa558c051f970932a0e954b42d27186b6cc1253dcb230a1d388b03dd261cb40d9432e1cf43d09a44745990e9eee14555d8739d2643f76950d23)
(k 8 11 0xbd34bb6107febda70cc5e9a16186b4bb0d12c281796f0c1387d97db68436d4d0b67a1d2fb08836104f3408af45e7ea276d2d51072cc868180d0300d3e43ec039cc355b26066061fac22188636631641ce65e4610d4f964d0861ee5da0b09166d9567c1ce7c44d1bb0bd0eb4052ffbbc057d01644348c2508d0c4d0348eee1407e814610337ea7b80a24e389a063ea12ac8233fb07b8c7556143651f)))
(br 181
(br 96
(k 7 11 0x1849a06c526311398c2833e1269fb5a0b822172f7075372c6d07573cec31600652420f09a063aca00e3a1ea17c1ea3abee1ac3d4da4b7531cbe07ec8ad6d738eb0c2821352c81a875f57f44304ca57d2a19aa86877398892c35214750eb45681f4acb1119a3a864b1523)
(br 106
(k 8 11 0x11868a4c61489b7ae61450a5f24288c7cc11978a4816178d9846c616c542f149733b08c1688e5d8c08c2cd4113d730b6ce7c27d4473a7611dc9d733181c8f1ea49f00c2e5f24902cbcc6b08c0cc708e7ee41c3ba48533e03ecd2462ae63a0e803b6b9d86b424db45fe9a35968137f1f429039ce767d8424169853d4751b4b46d615b0bcc6da95f5101ea130a96826e761850bc5de56d495203e45674f40f9318929ea778f4ada907cc925e33a6a54af82a731d231b)
(k 7 12 0x1843d4e6019cc7cc0e97ce787321549d85ee6105f2be62f31ce04b62c8b0e6760bc5d3986b4668739f2ffa70fde54319ce2cb42467b183aa9b31252a03e1cb40d947317b8e6019ccbdd841b1840c29c1835ccb46136bac2820695cc34731523)))
(br 186
(k 8 14 0xa71dd358430d39342c4d2cc732fb99d3449a68fccc8545da6b6813a4968630aaba6bf873570b0901b6b0f91aed4e64882c2d1529ceaef530a548441154f492661ad04fd0fb06cef2609a915230bbb30bd3817077569c2ca72c86d2d4ad98272d4929c2c0bd384e5b161209d6427b30534b86374038387139681e248b8d503b3a7006c700eedbe2e678c22d03b32f76502ecb2f71acb539c390e1f7152d05c92568945ffaa0250e5fecb15a701f2b539c38e62aeb0a2481bd5ad0246f8baec39e5c28fb8e61b4115234b)
(br 105
(k 6 11 0x18c0e0989ea592faee84e53982999070f8e866361a0da94734b5d8363b81d48a81fb8e8b833112eddd36b45087eeee4d1ddd6ec73bb828e6198d8887717268497775a9df)
(k 7 12 0x154cc28126605b68a9090b6a272d695212da428d635548487a82b66424cc4c84ab5b43b85a1419ab8487aafb82a70db5440f58537c36165fe9a05daa795dc4edaa21dc3d4970aea249521b6f8b85f105c4f3ea20183a2f0a0b85d38a2857506cee0ce14a9099f3f8260e86c462c2b9df7c36169ac20186c278b152df28309044cd4c8a932d70a1cc36df2138f99667383512d)))))))))
(br 134
(br 161
(br 172
(k 8 13 0x237ff00d356a09ed4da0db3c54b50fc96ada1583ed00e8a538fe9aacf9314c3dc7116a645cf0578c0ce72acda15091572a6d73807ab021bfec4c76939f8c4980e550e7b223ea4987e4da2ee549a2bdace0180ada0cc1c0309156aaf8ab67014a4930feb685a88e7927562a0f64c3fbce5e679a52e33ec4d2970d38ee34fba507f52e25cd38e3193c5cfc69f70218eb34e039657756418541b250a5ee4cf433c6e4c359704b267a0281a29b9e30113)
(br 180
(k 8 12 0xbb0532e76170bd4be3ba717c765d8bd082f925e7c1484a495f680a138dc1dbb6d5252cb513ddba83fa3f8490fd4b9e88749dd4b049ed2b0faadba0a9e94826e7052f07d4be2f098266704c97673d251ce762f09a584b198684e7f53a5d9c142f13e2f32d573992a70165c4ca45a8ecd51f5670b8eaa713bb01004186544a0967e96d81788aa98092907b80868a1eb096d4490f70cf56658fe85fa50f582e2f0f32f115910493f5131366a2e0276d7c079f4a4409b9671f11)
(br 184
(k 7 13 0x8a0c7012f513e0f621f9a51ec662a05f4a0e01e71a2ce03f3812f609fe22be67331f0d1d46e0b60f7400c980c6337ab21c032500dd5143331dd82f838a88da802914ee6c4964aac8a2581c160c26414674a014deb4a50fc388a1115670445dcca50941ac21981d2c2f04c0da50acd800d286ae59c7b83090bec66251ec4a27490cf5409d3ed623ea090bc6627d1131f29)
(k 8 13 0xa45653545a9db29d42c812f94c160206ad4be24b3d3e2e226e85e650fe80c7dc0fa1cb804404cc7c7387e5c111fd0d4c93b5380b38019998c7c972187a5e27eb4459ec60483163d61f73c38861115002033310ceb07093d7bac64b6a12c9c813d85655060c6ceb581252045f09e08f8862f0044524a1e085e01052c42f3d4f8f75fa0b8bcfe4b13be7fac0ce9126044415b033f4a9924854dc24a4125960c070fe8c629370bd6837b10cc7e1c559790c1f71115732b))))
(br 154
(br 108
(k 8 11 0x17a58021b94c035a0f803835317c2e024a00bdd08a54fb27cbc26d68734d25370be4338fea808e8fa832b4bc3d8487b233a8fa2845ad11494dc059d97c5e4fb44162e3eb6c740484009b80c25731664e18485ce4925017732173d68811f14b0230c184bde784e04bd85f2e710d683e092e70696248492e38171b9023fb60e84b02fa1ceb424b980c944c8487dee0c27134c35a20424071f7ba59f2b)
(br 100
(k 6 10 0x5db21d8463a9603f25eaa6a1124851440bad8c4b00a0481084ae0c451246e97d65a12fac3e663385a6e00ae87f9e1c00974cc3728442020390e81dd2b174f2fa1f6325)
(k 8 12 0x418f8996ab182b63b1810210140d28062ed99aa2101eb15a8767043814b7b049bb21c0998f8e8817485e15abbeb180087990a0c1080914012700497ac87e703ea025980577a59c3c295748c4085ff6cc092968a687568290240a281d81531dac9bd03902eb492b7b4b08456335742b1084be840e6aef4b180292d282e8e86e0f61d74869405438a525992125a4a5706078a53d2980487a59c339982ef6198668620ded2c7412e1d9c832581dec1aa79cb876733211f73)))
(br 105
(br 121
(br 92
(br 166
(k 7 11 0x4ecf89f910cee59cd54cf493e6a832dfdc1e65e23a42e6fa12f72269b013ad4cdcb38f93e24c742f1172126c7c9f6a9a20f24c2ee642cf4a37e82e570d8ce3f50fd8edc8172bee83c33c99721f7c31da501721dd0782e071d9de7)
(k 8 13 0xfaae2c5ceae0e87859ddab8bb108e878453ec39ab97ad2823221f26c1106622a10743d3ec1cc743dbfe9427d8883e44750bec66223e8a0382ae67383e40e0767c336395fe8fb3fd0cc0be593e7f27fadfe0770c6f79f2f52173a506c10cbb9c7f40f225c94a399172cd466079ae79c7cbc6ab9e3ece77f10425e8743c4e8a88c7d8730f08bf8e181d7304386b12f07c3307c9b55d407fae6434a4e8a8897896a2f0b53))
(k 7 11 0x179bb50e60f43e9294c60e642eb9b1f7b03ee5284e0d9c179fc90ce6178023e63387985e360bb99083f91b131f07c3efcf5a03ffad1f701e1d2f919d0963ee07f6d6447ec0f90f9821207c88324472dcc7dd9c07d28ae11725cf2c734b8315))
(br 101
(k 6 9 0x17ab517a8abb0a6e727960ac5e3eeb5430065bbd16e4d761ea17da5c83530050c5e12338732ddeaece7930d05)
(br 96
(k 7 10 0x33998736700649c15f430ce663981a150cdec75d4132f8e6b521044e7bd1d43450e666033a843ad25c344c0ea196aeb3603824498699af8122e4e75a0d3367010e75a7389217338927490af99868ce9b152f)
(k 7 11 0x148533214873330da5738a53a4cc356a10c1707f372ce0a1bce0541e63a0335f07150f01407330d05b336081c56d516441ce943433150e642152f21839d286826f609bc3a50303b4ae62a1e14852f603eac22cb03e6ec6327fb4be862a563d86717908522610e6405e867c0bc5dcc8694fdc3e84413b929007a840dbdce5b929a5c30d0109))))
(br 91
(br 210
(br 121
(k 7 10 0x3a5733a512e0c40beb192207c9ce0c572672c2ff05e920408d6b985fd2150962ae1b4ace319f5076a2058c813302fbb9cb2c48104434742173a5671f0ac3f60ad7cdec667583e4a50d14211a5736715)
(br 176
(k 7 13 0x522a0526a9f5a27bd85239ad42f29bf10529e1fdc10ce63813980f94f1794d2e1840d2b189b1ceb7ac6e52398e6c9278458c437bcb2f702a06c0ce6ce662959c140f939ad4eb0f8110dc233f3a34b02c6205f4670c35b034a72ad413528ce2f2ff819d2b60ca6ac7594aeb81630e74a39c1b3ad41842607477ba2f2ff1866606743049c75e097ddee0694817d00c4a7b83292d)
(k 8 12 0x3985a3a1b2f904e5fe9129d562da55f319a044a8b92ff6129254c2663e1ec50a78e65e0f8534a22c25ee00a3f23a2fab2442939d2a04b514670441fa10db19364b559562ae2c3d72c811575b4ac295290bfd2236c08736714d2969b96608694bc75a958c2f29c319d6a19c847d1b292d2d4a10bc85cc630052ff36b3f48c6fa1f1b2e4261fed286c0ba958484a69c632f9d61f19ca68439b3909d21f52f85397f97c9783e29131bab01)))
(br 182
(br 185
(k 6 10 0xa4acae06ce65f012ccbc840da78442b57490cf021b39ad5b4832f852730db3807e8f4ac6d5c540195856ae15c3d41fd2b2f13)
(k 8 12 0x2b8529e56279b89eb34c88404631488429152f15c01b306e14d297c80f92b1509a7826148a8733b212fc302e4f2b19f166e2f17cdf098e6439e8a044761cc873d141b39ad43ff5ead4a4ac0fe94892c66ec25ee097021ee081dd3b0df5b180095ac43b0241ba5cd9d6a0c1812b271cc02dd1ce0c94837b292d017a97c8885cdc04c7e48141ee9489207c8ab982537278d958611d0e6ae3b0db685e170fe9080d3821670cf7240b18f89213086cf330607e047195d9c36942f0fda0c0d5714a1a1b67155d))
(br 189
(br 121
(k 7 10 0x2d4b5430ce021f0d0940e9e8ce571e2922056ac68318fac5cdfc8f8996a6587dd6c613ab4cb1f32c1aadeb00287d2cf324181c3e3981f02c643817730043c3b5a09802420eb44456204202953f9930d67a52941fb4b65810e5bae74eb1fb6309643993340dbbad07dc1773cb6715)
(br 113
(k 7 10 0x6d1786d8717d9af607b7414819ce0c951419c1496438718c52f603dc36ceb501f30681292714ace3986dbe429dd00f96714819ce0c94ac432870ce96d01d94cb938944c290a50c29a52101)
(k 8 12 0x54b317d285e92178370f12b53d4370d99034545704d3c57b3014525f4b860bc86561790d1410c4664dc1508656379909b370f509d2ca4156302e56457bcb2f702e6e27d80be58683a0b8771dc74a421eb8c590bcb89859cb07f4b25f6da020994a56895b4bed2a0a886da368531f74affa4b92e929f71cc534a27e8a9ff81b130c2534a2b44a5f6dafe2574e27914076941413b6854922218c9c6d05573bcc21fd432b03a421390db4430ec9c4c040375a0fc92b1b6942110538e56068d8a8221b4937ab)))
(k 8 13 0x4b568074b3f7063254b19e48963f62043dc56a9b18cdb42f22856b69781ea3fb4e1b8be020f6025f34a1ed921fd0122898f62a0bcbe43fa17a2b6d5e58490b9b8be3b0434b9e8a14202420ec044c436da702931efe4044c6300437ad29a50f6be2758cfe463ad6dab6102603756263fa022ac92226e09861a52f92497ca85e0750c5e8a11429a52104524b522b69b8173f73a5ba05cfde6429a5210994ae96d012d))))
(br 182
(br 77
(k 8 13 0x4e0fb838cc432041539a790d7c410e06c452730fb0ce39d38bea73f10cc86c2be24099cbe0869c743ec04332ad3c3343451145208ac4e6292b0445273210a59e3a5e3e0e81bbb01956379b34bdd3cac571774e3a09c4f61a709eac9a76021849c53a780c7cd7a5e3743452268ea2a5826c1a594ace34604360ab9b189a25e59841d8753c152f95293703e0e10f023e662047d8c0fe8221ba240d88378b2953c743607c8532e6ce06c3e41119cac2ee637e94257a50d155d)
(br 70
(k 7 10 0x1a2703473210853e3a3e589cc3a0a774e61793c2133b10e65ee17a69d4747d14038cc34c64081d0da56701c6640b190212d64861a21b9b38fae81ee07102966d6329502ce2904cc3b9a583dcc6291f37102c62921d9c07ef9c6674b3ae8520ef3a58689e212a663b020e8a57c1b355d3a273671f01)
(k 8 12 0xce43da8525299868e6150d193ab4f2ad0c13444ea668a3458c3333c3881d10ed28092a331d843565e3e204344f2509e5ee432b0dd1d7553102760ea1b3aa51d01eea50d570104219b9d5c349f558ec9cbd2c152953225ea8558c40a58531512ca9481ea295321a960a3559d6a25a9454b4dc1f21c6c6705576361f207ec4338f8ec090631896ce2ae61d61c3e16c193a8315b55d)))
(br 70
(k 8 12 0x950c74b0ead18c524e3683d42f373e58dae7614a8f80eb7fd28431d3d016046703c881d4303a9e2f071f450a583738263e9604c7dce0e2052d9a408fb1813a58153c2221c7514a11086ca53347c74bc0e86c9c1d0dd69eb3ae8837307b9ce0e0db180da101b2e731d0e63e36ce25949b81f07ba581d398f80fda583f6bbce1a0e0783e4f51b630421e1ce1a0f885cf5b5e21747c3cc7406ae81a96051b670098386a580e0f51f2901)
(k 7 11 0x1381c02b381507459101d0fb01d840404d3c1d140f56599661072f1f0ec3a0f0cf569e097434d032b0bd4d030d51da755a78089a5e0262fc70701c9a0a8a960388373a584d4b4ab38290201d9256e60f8db18e5072543d41f19c5e9796526e04c7c0a0f83854cd2047c2ac616776228ac366e960fe46ebb059503ea500c39fe415036972f3401e63e990da507675d)))))))
(br 166
(br 188
(br 207
(k 7 11 0x21443231c94e39157a22e8ccfe4051fb2cd297c8398f30e4371cd597a8db07bc099c7c392f930c7219a144603de0546ac7e5b407efac1fbe52f110c3dc370e446fea2ee38ad9c54511969402a7b99cca460c36723b30bc6ad0c842eb28ab4302801e186ae918199d86d3f9ab413913)
(br 77
(k 7 14 0x1386cb069179f597883dcc767152ccb35305c6cab10c7dc20d3cc81ee2b92451f914410c7c8c52514f730c1fbbf83386bd156fe22e1a7b94a6b186bd3f7912f1c767045090d2ad0c3dc29c2c5d9484219198eca02aace45d4508786851759443029c9d898ab53976cc9b4087d43bd10fd8da4ff2acac2467aac24662a725f230cecfe0e4ec6fb93cf12ef40a17aa3562599ce4dc3927d5)
(br 64
(k 7 12 0x7f5eb240e4ec512f54f1061b4d5e4872618e67ccefacbd0877a7f7507aa39228a28fcb6922488ec56c7046bdc76fb6709e2a61b07e5142337d87e724bc45428b685415056fedfdc75a88722a9ea0e7ac85990e50a2a1a10475512f1144512b156138ece28b2d297c956068548c29652acab2f910cece44c41254dc1abac288ccf138da4b3739d5)
(br 220
(k 6 11 0x8f547c2315104851c8f8a45ca08bd3fb6846423e294f7db04639d5a10423e296530c85ab214caea0661adad5390f7)
(k 8 14 0x64830dfd7b567eec913fc7f60f53b2f41f7c9228fcb6867390067232945d5b4db3283f6092fcb459e94be45108ca29ee14b283dccf1daac1730ecc370be426af1d9c841f0724ace118767217ca6411c08f8486898758525544460cdfce754c701f66b561d556fe0d85956739217a87c21b68fc854328fa9d484fdcbd0fe1a6a27d51d423e303ed875607b99cab6fb0eb7a7f538fc8ca391307f61b7508eac87240febde31fd7b56df6da10c3dc2737db38a8a71738dd43a87dd5909fb9562ff1d4d4ab27194720603d5d4ba2e5f20da95372f4cf0c751c8ea466a27d5cf14f9)))))
(br 180
(k 8 15 0xbcc1ee1600c0a5f2721c8356a854e4ffc0f3508ebc71f72f118e2beb0a81e7d33e0542415915109afe0dc86032f9393b3541510a7dab8e4f85d97230764f8bc64e5ce4a3d2354e4979f2b1f56710a368554433239103dc33850cc8c7c436103715ab00d34257c019a8160192ce4473236c8c840f73381ee670f91747f45d119788a8b88511a58dac25d0fe5e9fc56ac0b27e641fd15a709570d4353fd5a9c0d5fdd4863f9921f32f1032329ceb0a1d8d44e25ced0c35750521fbe3a73913)
(br 172
(k 7 10 0x1d629055aa9f1f2ac871c06ca88cc256086ac4e0184842d51182f48411bef3ccc5955a18ca0a2682684cf9fe986ab26b7d81af8c39353829b9218524e3ea559744e1fead0c850f4e69d041c9a9341f5ab27c734e0a4f8ee5e202a4685ab3d0313)
(br 108
(k 8 13 0x153542ba2059957ca71719427b9ca7d8ce65d13b09b2672d588c27dd39c876ca2619c1997faf861f1866760fcb469cbfc02b7ab46945e7c672fea89fe30ff409e31f90772e6917213c69f60ecb93fd5ff319af444e84c71586507b858cace3282e04ec6503dcca16be17f8ca1b85b0974ea23172acc32311476ca2642098935d04d434f3e071a7d8689e186e81a84367c8c2b50a89420f70b57)
(br 100
(k 7 13 0x32bb844bd4026764f19f8f327dc65ea5604cbd684630ca0632babf98ca3a918f9908a5a119c2642194aca504c5ebd61fa108cca420845eb42650844ccfbeafe6328ca2e086959c3ad08844c7cc5097a83297a9585eb43d7cba25087da17f328794539580b65212649f2788463f74b422e5381986ed98ce36ba11fcc3a918f990898fc846118f854210fc0846210a8b83e155fdd)
(k 8 11 0xca1959c3941194161ee56104ce460b571941ee3a48d9c84a107b81ef024f846421517054a10ac3dc2c752083dc2b0a1991af89e202cecd24f82cbd7ac0f7e95703b0b0f71875693132146ad39ca7d9cab0581efd202c3dcbd55c6727f9f45cb38bd7ac134d813335f2950e63dcb38fd082e10ceac323130be161ee01456e9230dc570ace43a21378ca607b85816421449fe50fd02c3dcad422994e5607b90a845c4fc988285a75090a2321131f90d))))))
(br 151
(br 180
(k 7 11 0x2ac1e9482ec73e028a4338f8ce639112c91673db902b49a703eace174d0c6da07b8ad584c5891671b4962b0a0a81ed58a8496a07c8ac8a8852548a82b065a9dc5ad4cd9d8a91e9dc547407ba58b92a7700f9099d03e52a7a2a1ff87d8ced3b4ac3b8b97892e771d39c773b0fabb4f6459ce4633741e62a148a25e61fa2fd88c6290a6912f107c8ad486d830b956ae5f0f70b)
(br 152
(k 7 10 0xa89a0b411944128d8c0882058a851910547c7703dc2d077405ba816154520d36c4341505544a10541605c0d8a08e851318c817634b0227a04b190aee32ceb06168222844777515a917cc21b5958d0a07a8eada9551b5)
(k 8 11 0x13b3c58153b2b052512b490e4512b01eeae5f0bd503ace9a0561fafa0ec88544085cbe1633c88be6715971f0443ac5cbe52b3da8170929a10a3421389212339c9d2a2222f85c2ea58c0e62c24164285d431c97c96aa94903eb5dd588775316220480ec3b6d597514048b867ed0bc8829094388243b3c89e829952181ee121617f85142b6d590e2fbb69c9741c87c8a23bab95152b106672b194658110e04dc9e8548777671d4d03)))
(br 161
(br 180
(k 8 12 0x1e8f8273d910f41ee781f93d03672f719fb40513126ab15067155d354cf3c04928666b4e0cc1ec898c24be4092ea48530919d74540c6327f8ce830a9e94c24b559c95159102ace53898f93888466d07dc7d48b5387eb3c09cb9ddda0ac3e261fa768353d0f8988a48612f924874095a9de0c0be4f4bdc1f31d0552224b0f687fe5d2f5670319c4b9de46a40165c7c4ced0c1a89c173f70964e5f2fe309b40c1508ddb06118ee5ea368fa82bdace172ac4c7cc1ff97a8c24b3d07cd4e3bbf85f233ed9109c67331f4975)
(br 187
(k 7 11 0x228ec1f5833380bb5148b827fb6c64458c89e82c33a18a959da0be7b4248490c1fa97c924459f1c433ba900fcd5b1cf4ef3a270127a774293f82029e563090a67fa4c88cf454e777672f70f0ffc568339c93020e7819d48bb95623156702a7fe24948ceba3e3bae45d911745424bb8ed3fc4910d37b4078a95cc8774d15817ba5a6a1942650559c3c4975871d)
(k 8 13 0x131263a24802e3d482a3b26ce221263eace0a8e80287dc5a9c4c3c11052d113a102a1f5671b42767028987805854ad131d1118e2615876263a864d99e8403b822ace5c8f4c76b130f971f0eb6a029d4a4508274f925d8fca22ce1dd0c4ea40f147e8c272c99d4e91d6290921d28eb9115ed0ccda17f89e547d59c759fccf1fa38e2e5c07ecce12952702e38987b19568b033130da11754f520cc0a02c1f686667ae89909056724cc7a7130f1fd)))
(br 171
(k 7 11 0x26bee2f8bf3e31e39f88be150beebf3e9a0678fd9f6136d58260fc181a65db1869f28367026feedf0543e41563e523046630fe878c31a9188817c7f43c8f3c3b13e6acf1ba125ee04e191826630f8616787ab033303423b5026151f1d00c1119d1606120fe82606461e285823ea59b7c5a90b1e7b2ae8a23048e3f42333446ee4298247560617e8ca83ed0cd7c51428c3d50b1ddf75)
(br 176
(br 187
(k 8 12 0x4b28b521cf952cb2245a7c1e146c55c07bc390e121f650be1e8b0bf6207c3d9e7c4d03dd2c1d1f65913d08c7a3ff0c93fd324f425442e9fe8573d3ff0365f09518b0092e87b38ae2f87d882f87b39e96a430fd9f066ce4288d04234b2e85fd05f90f95fe5b15484629cbfcbe457c91762c4f87a6b384bfe8a836ab25c971b8b0974d0916a1a473e16386468513e524f8d8c39fb1095710ca7268489f1d10ec47d944c43157623e9310d2c45b269d56122ba5457335d0b)
(br 159
(k 7 9 0x5f2ac4991aaf0c4408d578612ae1187c0f0fa13c357090500b17110ab49e191833848ac582a16aeba428264626aac5b12426c246821578655a0e7fb40362c8c7d0ad5ab89a61d58984809d5a7c8c168b5d43)
(k 8 12 0x338a815670f09a238504e2d0c07ec884d946500f15c31394e924d092e821af81ecf2219c44547e5ca72ad4e12067cf158b05ae956bd27ccf0555e2cf4852ae7c2e9f55e2c3f49753898aebd0b431b074170fd00fb091d07ec88761613194156712215671d0f03f60b84c882c049759c2e2a221184e96559268b118675786458be69c24d119c2404c582c55755c2342994ce2c4ff4bd3d348e823288a82d5c328f9956a70fb1343b3)))
(br 121
(br 206
(k 7 12 0x36719c7405018987852ae2b4955693852758a84d981b2704ac81b0e83a12b20d87c0963134301309630555a5482a364ece41118b021810223abfb620ec44eb523a95c4c2c1d95c3ff674303c57b30ce25c741e263e875a2b83ee911fb41875a927c6cc10f6715231beea0ae1ec6b241852ae0795a871d67b365)
(k 7 12 0x33829a5570130633d680aad0f03fab3054c69f74a3398e0482af163a866ae161363e641ed972916713227ca1a4194a1f05e21f22ce2a0795c0fb3ad231d407b1b7d64570e84ecd94e703c540d59c5424570b2b41425e2cf227d0d19c1b7520c1d670f19d5c548c6701f223e3a8ea4249636553))
(br 186
(k 7 10 0x522e595707f46d0ac5878481e5397c0f0f50303ccceb0a0795c0feab82867b0c27940fc115ccc0c2b81acdd48c3182b16128511806134259cb3ed00acfb31d0f0250a029188b0f70b570a45703dc5206126780ccca90539cc6319493b284e0a918070a5998c038765754b)
(k 7 10 0x285a20bd5be138fa6acc749f09cec458ed3e9b1e62687f4bd6a40125253d88fe898032359184091991d9ab89a1849e2c26b6a886107a81956670a30f941ea0fe87c1401bf8278624806265e266461e1981ea2c77c0f54b1b6a89663bb577e140ceffc1d0560ef8331f3032375)))))))))))
(br 174
(br 146
(br 102
(br 172
(br 187
(k 7 10 0x9fa73f87fcc74f93e61f108a6ac3ec6b228a4d4b11a8524533962439e4288b8b8e0946a4927df58893d2251429c95b06a1acf3e9e428e2aa05f6fe0e3fc987d9265124c2c4185b102e854fb01d0ada067059c2d2ebf8856b2144452455b35d5)
(br 178
(k 7 14 0x1b1e4e317c74c5e3620d81c8b6f8f50ff01bd171c990daa173c8070d09e1b622d2a8e2f21fe2a9e43cf0c0c839edd62e5b3a62ae0c3c6c4791c94893391b3d0a23206a979ec83a89486c6f6a8de9f161ea2086c418b35572a57b1f)
(br 106
(k 6 9 0x20c320e47e514520e2493cd53ca7e83cc792787ab78ad450c8a404a724927aa286c445353907a6a023603e6b45f9179c585eed51b0675acd451f)
(k 8 13 0x1648a79c32ac43450fb072436aa2cb83e6d5a709f6b667314853c43490f2392fe97b8667ba508a27bdbcd686ff1e908f27fe55e8ea84f3c886bfa5ee279e472279e4bdcab378de9e4300af8d2855392193cf35a278c89e13c845516ca4f64c292aa2eae08fa89700d28bfaa55f122c1fb66a297b84245d51e407a5115165ee190e5741703ea9f881ea0a6957c4d907a97b86607d52541eaba1e6248f48624a28d643228723d219156ebcc4927b38f206916c3934f2110cf2d57fc1cf))))
(br 180
(br 166
(k 7 12 0x10f2cde2080c9c21a0859431f50b2879e4f819582e850798430bb721f7211f5084879e22a4c56918e45c472c218fa81e6820ec9ce517110ffcabd12e81928c12087c81e66231c1ea5e6f048fbb581e6970246271e52935)
(k 7 10 0x6a85976f03007429a8182ee19a8b8885e1a2d66a17a1124498de92d60be4c924e6a248d66a2e22724b83ee14cb8186bcf1ac0e8408e5dac065e09cbf4035f500e54b16b111fd33ccf0496f03af90f329d9e03e5163d62487984939e501d0f123ccf45fb1799789a8fb888462e8bb821ff9747dc7d41fd3043ee3e6ad19f973c0b9a924448b2b42ceb85039743))
(br 140
(k 8 10 0x1c81ffb1108fe9920fd192423fe37ea818210a43f47f4bc00d6d443ee3583cc6b1f70fd1ac4e304a4cf450b03f4292b0a4a362065c972a214879908ffa78a21a8fb86a4d1ff08a6b3503f4064e3a00eacac040926ade7233da42adee9ccf0fb99a079235885a5bc7f422aac0300eac8b3e7d60192cd63cd5914bd44b3598808108ffe08d10d63fe7a6205c6b8e5ea3ee109ac3f49521466de17e7d8e3b2d034fa1)
(br 188
(br 163
(k 7 11 0x1169f6383fe7663a153e06005049f03088114301a7df58111903cca2520583e86034507dc450050d04449db54d5286267c0c5f11c89727b9ae188d7986a2707cc1f454327c0d3ed6c0ff8d64c118f983e6afea0f980c1f4b859e839459a80c446f12f9661f3d86a187e8a23da147b230ac5b1ff51c312635d51d92f9e16718010fbcf8b21)
(k 7 11 0xff99ea8288380307e54b83c838fa84651c74299ea893352ac9ce4443311433512bc8ad66a1755f8609144cc8414b8835c3091446a2b0a47fccc0c259671c7679173d60880cc48b1c86d5938084e1397999e459171cf261b2c66272f301052120f9998024e14cbcc88209138030f3331f394fea710b90902704365c27337b43))
(br 108
(k 6 9 0x806c113ec033ee20053ee2f9443395c4438b10c2e5c1787fc1fb064a87ca8822608443fc710f303cc4f0b1ff182e20b970c5b2a55121)
(br 204
(k 7 10 0x43975282217889e163fe10dfc4f0b972113e0b1fd011c7714f876169e3590424eac8a177226889cd089e4b9450c359147f4b960904e427c0d153e843e410c9e3fe1151005b7ec9ac27dbf87a38cbcdfe70c447f4114949606114f3044d1139a131)
(k 8 12 0x4f00838b4879a5c8b1f74308c1ff016864f97c108c7dc841c999ec0b22812d60fe93c87042d1f71341fd0b41a113c023c8199f11f7288881fc5e6327b111fd0224e49391e43fe1f51246a0631dc69ee1aa2c352f33fd114f1ec3f127ab0464068400d58b9c32e47c011ec443cc4f07e91622011f70223fa0122d3e5c84559ac7f111fd077169f4f1fc3e6388c871c31c5fd3ef60224e24118304f2e1f1adbe2c117b39a10dd1)))))))
(br 108
(br 112
(br 62
(k 7 11 0x3fade0cf047e262408620e1f8b646203f8f1051fd8119950e52b0c83fee5304acb6041847f4676424410b60e16905fd4bec5f31f8904be45b16904d60c3dcd8f612064fc4f6c23947f5826aa7dc5feb72ae2011955f302b33950f30282ff334ae0ad80fd4d4f2661e60fd479eb33c1611b2dee6caf98147b0d40417f81cae08480fee0969b64607410d)
(br 54
(k 7 11 0x1d2c87aedb642d8bcfcc46403fa7e23207db950dfb2410b27e13c0c5f431d16d2a57b79a106b495c1254179bd043d76db2e21683d4074b736040f5169f883293cb734c102918fea3f9075b1679aad4183)
(br 46
(k 7 13 0x43b671043cddb0bec6b066db95c4fc406ed9c4430040749b79086d90b790c7f57cc1fd1c421e68676d078e6d9c5079ed53f13f0624b80436943f1830b7cae24087e07a9096d7cc0387a87983fa0845f9a83c73143b9ed53f1db0308195712560c1f881c3d45b95db051e43fe971bc74d90bcdfb67e0f41)
(k 7 11 0xeb0f12101f2de7e7283f1210bfa3ff0f107c9fed8623c8ac6a1a1cac2815f3028fc41d41db018f104f5cd6cd282d83ca83f10f500b0217994027e32a320bebe6c203ad85f67e213c7fc4327d88b6952b81cddb1827909fa656b60f50127e23da5704b60c0f0ac0ce57f70eb2b810c1d12be501715ff))))
(br 122
(br 106
(k 5 7 0x321f83d683ee0b6c7c1fed869186fd0d01fd339dd90fe1e1bc5fde433f7d09)
(k 8 12 0x964a0fc79e54001c5e50becfcc4fc464a527f83cc22e50b67e7d27fb7e8680606ad80f35b490fc4942f16c9646a2e1ea0064c2e378ce86923083ed620c9a81fd95491ca0da50b675bdc0c27fb7e8312d0cce88867be83d4d472c183fafa5a7e21201a1e79e4189fe1a739f88a50d0f33f2b40d1343d4240127e29aa6de3b2819061fed89fe1a220e009ca9e32d880fb1a8086a1aa7d87f52f34e87ea781a863a004872e362753c2201328657d1ff1965c11008469e3eb2c090803651e492de3939c1a0216692120d433f03ecef218e6c40913c8cd4f20489e4323490fc1))
(br 117
(br 172
(k 7 9 0x305f4e207f8e27e21c4cc0e1e6c1af31241e62a83ccfc79111ca1233031f705fc81518556fd154ffe0c04aa9e6940f306a2e793f01b05f48438c98fa07987cd449be87d86807f84be9ca81715507f81717905)
(br 192
(k 7 11 0x13c0265c1004ca0a3888802009940122d3c34d4aa38995e43cc110ffce386c5058faca278e386c50fa5679650f31ff01667b2958099d2d045e60411035c40d00845fc553cc582c51969e5965c169547f4970621a7133790bb2e1d8481a4fb1a9980823cb0461a71330fb8e12860ecac5a0281de5947d168ef93304123fa1a796f3f)
(k 8 12 0x6c3e8ff8e8f2553f1243f7913d5427b8806ca57a20e83cc0880206361de500c031d970de43a51bc86ff25d1bc0cfc4ba193c0501808791d6288803010250cde7fa207e67c38e18e4740108e2843af310cde3fa21829f8ffce85a304b4aa4095a1802c095a78580fd2b022360167411e510d3fe1e63adea3149f628799580b0fd394330f35b30c720b051d1ff3040b008e2860a018446c4ee089d7f772828ecb8c9333242402466b649829a87933171104796308f2b6661678e9f227d8efba612860bef3a1fa03b04c1091fd6f3f0d)))
(br 92
(br 172
(k 7 13 0x16203f01a520c789061e41e95543cd2d1946fb5a20802070f301c418f10d43cf0c05208f8dfa02d287a9180a4111636ab3798205208fca7e946a50f5182fa3e121ca1eb3203cc1eab616c3cf06543ee202c43109f80e95115f300e1f6790f3006c24584e0899008480f4a1f050ff)
(br 157
(k 7 11 0x6f2f17f70446c38e08cf0fb1c4466a790f3216f502c0fd07d6c1f051d0e3860b211ff08b096f70e2421d1114b46e504b8e158b8463fa120a5680fee9be8483e9971c19707637e8bb1cccc7091f59e3e817e591824fe71c7f49709fefaa54e84cc823cb0ec23c73333c769f27c41011bddf71c243e4c107f50417a486a591fd096f3f)
(k 7 12 0x7147fc0c1e43cc3fe42220113e9feb78fe8dfaa083261fd33043261fd6f013f042192de2c309192125f302904ccfc0ac6d045791824165c041b174235683507c3cb1349d01090638ffb7e808f20e667e221c44f8ff80b2f92563ca5cc51ff214f17)))
(br 87
(k 8 12 0x329f822328193f440d8893c0fd0280ce89e160667e025385606ca06a1e26297b8ff9e53c840ff8e8fc710e8de7e1bd112e3656974067e3786f443f1ff9d07c3f1b0b07fc1ff0f32765c9f5079a76041a8ac6cde7e428602e93d53909202bcd183081e3beb2839411f44fd07987d04174987a9a8064f550de2f3f79ad0ab0616d189613f41ea6a55ad1bf65f42a8b63c49f4587e53f42d0ff9d091aafa9939404c19501ea5ede1f710f)
(k 6 9 0x4b28c3e661988f0437a28420b030466f451bc0d7c41d13cf3a260908f21e3e79a6487e0f4f10cc12c2158420f351b170fd3a036e3867f06cfc844d0b1fd))))))
(br 96
(br 122
(k 8 13 0x18b960f503fb8b2a05c3927054b0db5b06805cb197b0e4cbce0ffc6c298bcf641f21e0787df16141c06e8d6cc1e701e6504ca82b387d2fd13c3d40e10346ee19069461aac4bcc3d44407f4d43e9cbb86797e9def6b692778079dbc17f65c6c490f4331468902a6b63a07cc35455b0f4fc103c1a0cd883a1be7102bfea309e3e6930e45df5dcc50e8b61e3e81f1e2ffa0793d4c5b09eb7261fdd13505230eb8f108ecca3046ad812f3d11d1f4228648cffc16c725e63e61cc5867443c75d6821a48de2f35233ff25ecc24a7a886d55b0ec610bceb64c2f4939d11b41)
(br 92
(br 70
(k 8 14 0x4ba2863e192e864fb310d55ec0fd0449e3ff8a008441988c3fd16008f222f61e60f6660091ad866e23dcac091605a2dee5f448422c049c6a888060ff57a26a3fa2c840401889166a8590a7bd8213307988223344aa6702118f6672e863a0856222088798139080839270b888d13343971b0550ff3300a33d1170146d8c7444f55072c41110aa806ad2b4069fa07d8e4fd744cdee8427deccc4fac4cdff467cd0351b3320c351b0d62c14028f2cfb11337bd10f)
(k 7 11 0x6d8fe28201e46390503d041c88c2bc5050d111079bd8123d91b1416946fd04639d1db41018f10cd4a1b266e20cdc43cc0c409981b33db528883899ede0881430d8234282aa042b6661b21238879998188a1fdc1e6e22d9b4e50f0403dfc41fe66090671417ebfb83cc2ff17d84f2b02e20f993c86278335b930f16c3e6831723057d))
(br 117
(k 8 12 0x2fa4ff8057d1ff1d03cdcd098822088ffe281d3302c08e2139f684113b84e03a11b04e024f1c466863a1e7a24b84f09d0c76045509cc6842c40e78145098b14d1017240108c984b27b9819f51738b7e61e4447da108ce30213c9caa195f4ac337909c56798104671c31f572ca3fe3a008447da11b0f3210b782022b9a3274b0cfd9852d89c320e609826a6c8c90a214873c711179138b93fb01e6fab9c710c179a9ecb8ad998777d3c89671270bfafa8119050f)
(br 127
(k 7 11 0x1e60e01b437106ce7445b10d86e214c75958a423253c0ddca1858723eb886403678f9872361e660e46c21b88e74413cf68d560e86d0c2c66b084f43073a23ffa3ad0f411a41fd1b0cc966288601712ffab12f2c0ba59c822f0c729e160d87981b03eb9b16b27918b129e390f9505)
(k 7 10 0xc15b03a3ee22e0f39181b0f3088360fb9114460fec4e09990a1b2041d0d879e883616116144fcd0d45c3d04409080636134735e08624729fa2003411d0d8585533210690f9c08ad1d0d8799981e6568ae0507450c3c9983279053641e668f595a3393e35ba2cd81410f25)))))
(br 120
(br 92
(k 7 11 0x3ee4f70798954f07e9dc0b45cb9080a5587993dc8b4b908ef5b1cb5d08778e5ae847f25d421643620149c4f00b58239908dbd0c74052e4433be78ee0a1e61f5dc4335808fb872010b872712e6bec4f91f45bb9ad4f702c850c7d6b970e4178808b872d742360b8067729ee022e0a09359dc938082e8292c045c845b004729fe11beb58ce07f9848c03e4deb61fe1553a1f26f6133433f)
(k 8 12 0x427e1b2c4118fba0c610f9184c4fc851d0463ee0f9188410048c7dce21e6360081d4133b7805a08798d92a1821805c46c310c405711b082710f33f00a7e3ff3a0c41c0a40a082099d0cfc2f3ba846c3cf441ea587e1b648f41439ab0743f1b430b00ae2204fc36ce424e07e1f20e07e2625a02a59061d0e46c610e872373a0e3ee0d86202701952f3813f670185b4bce04fc3e8016d2f3811d046da0fc231c879b6be8859d1f71b416b))
(br 84
(br 112
(br 196
(k 7 10 0x3dc8ef6f3bc3c41ecc26b722501210040cc64067433b7832008ffe8833665e6d60270da50104e033a1386627d314a4e0372179a266598efa200e6939798885e627584b952bd8685e62fb418796db9670125a2e45e706b63d869182716c5b8112b7dc82e56c7fcd9b16f03feb64e772f3cd43)
(k 8 11 0xe49f720f90223fa06766cc11cd2f3b109fe044d4724ffa50f623720204eff2309b6b6a53fd1119c5b196b2f3d13040641aecccd143c6741127acd9a08e9dcd887708ce827be188e994a06dc8c27b0eed6333a03a2421f88030da5001a5034ff084430b1dc063641c1a83d7d8887880e0cd2a3f16b19019d022460713f340c23fe429e379ed0f4c108c2da3fe0fedec17abdd28680dc86780d0c19110220e19182879b5e6b67f08a430fb8ff802431f50d6021df350c0c331383fb9d77116d2f31d))
(br 122
(k 7 11 0x6085f61220c246a9ab3e20f5a303e47dcb52c0f540834509dc864fc113c1aadb78882f3433fa32301e742005bf4fcfa0bde841d0d879881770863a3fe344d6840c1c979b143a1b110367b0f34e83e4791e5f43fe5e67f466603f27332f367)
(br 104
(k 6 9 0x5510c9427fae4fe2420fe942c1f97986c1f97986d743cc9c12c008669f6234a9fe19936e6844ff0029643b93f0d)
(k 8 12 0x16c42660f27e08ade3a3f0d9299a180e86c1ff3f9d05ea1fe03b086c3cccc9c07c96822e50ff8066888d08860f9039f998680e4353ef44a11b0ca19a1bf83c88ceb68e8da079e481ff9d172fe1fd0d110da963c99a19f8cf088651d1ff0f3022218ff8ec0837420cde417650cd0cfc85ec0c21b3f2f301c342d8b60e17d9f881e65e696038c333464e660ad274ba30223f1a30435b77138433f790f33300c5b09fe1b4222108279d16c3444fc3c805fc3f1fd01a354fc3a1e2d1115b09c9e01210f3077b71))))
(br 90
(br 112
(br 140
(k 7 12 0x1793c073d8889e060449e32070fc53fc7b2747fe0e1f887ddbd7fc1e48736e41f71b6327e20425f6353f14ffdf5af73647e03cca427e2378d52797d83fa4f35191b25f60e08b8ce8788d53f103daa16c1d3c2f278feaff8f207b9d32841e27806caa11e43d141f883b587e27f183ae338c7f1e69e2eb0e4034fb1112f3)
(br 172
(k 7 10 0x81cb305ac11251e4b681050f24f19d317e4054f6a819a638a788115f30fdd88f2351e6c49d772116d4a1a30a3c4ab3ca7e83cd8979d089ee7ff0f55f90700caffd8c08f2bf213dc1e2422fc9ec7882203103621f901f0c153f410d7b80a5e742f633484213f204215f9679de067e27587943b10dff5eed321b9162eb3d416f)
(k 8 13 0x9e432f30b69f2a389b282de1c44f95210031fe4457fc4fb921b103ca1e69088610cca42de3a218cd0c90b79fd7b827ca8284f1d2c4fee41082dbda187f4ad15bcd8e680890d889e3a3f195ffd30af18f32ccde3f2eb1044f191b25ff43cdb11d3343f20b79a864f988a78822167350ec4fcbce04409f8214ff97d9fdc11044fc5b5290878ce84221d8874433f02790cac0829053fc5290822211d0446f213f14a07ee890cff8b6fee6889e27888e827113fd3b90d)))
(br 122
(k 6 9 0x24b40d8fb8fc44084bd8091c9382a581a09163cb8a0503ee1f30a0e1c8b605e7424e732a2dc2b38de43102be6227585b390fe8b6861dc853e07042d87c8a54ff0d01af61fd810523)
(br 92
(k 7 11 0xb9077b08907a781e732a03a552c09c865604074a9ed741432d7cccbc132c9643b95d284433f0b9a1950f056713f476a113f542bee1bc1e0d9ca7b81b991c88dc8078ddcbac6986ee445b35a03c6f431fb2341)
(k 8 13 0x7f5c44607954f2ce7586c214fc3e6743f0d858361e826286c1b4083e50c02b883784b04b40f905673642db7c084fd2143d5bfad043c944aa5816c3fac7f1819571168c52106d8a1600c2495c11e456d1b2e54e5c575ae8a507c8a5a1eb95050f671d603fe867e1f33a206fc481a3036864f1c9e858393d5087a09382182cfc3e40767d486040663c70c06486041f27a0143e6843c6281eafc8287f2842028781e4fa90bfb8050f4fb81717b))))
(br 106
(k 7 10 0x3b8798d87881b0f3d12142e1e0d93a1a2023a1b0f3430bcceb0d9f89021ff9c7adbc7597e62c37321e4a043009e8d87e388d8798788008e8fc391b0f3d103f21e60e46e84008e46cf43c9c3adbc74179812d21f27e1b5bc3c07f582f31ff8392f33fa305e4323344e5b461090f91b6b)
(br 98
(k 7 10 0xa31721a125884e4302175ec5cd186919d6086049c0f31461e1721e0f3a321817b00ff5cd18363f431fd173472a043021e610d6ee5ec34cc0240df2bacfc43c94c50d83c079e8884950feb0d21995812701e61e629621b0fe5084931fc53c43e05ec5d4c81b13d86395fb0c93ca85bb905ff5a12278ac40121817b0d05)
(k 8 12 0x960280a960799824a828483f5c11ec14e4cc0f324c2e508fe82918680a05c1c87c89f2a4e0a205ac075949c3cc4f0d04efe6d1083927050f7b4b07badd90fc0fcbd8ee361e1f2214216502b5c0839328e81f910bd878723617a85ea217b0d9f8798f6952e40ac6dfdc9e33e0fe9f8481e3f1dc6ce434cc40bd81e3f0fc27fad9a8059f1fbb8da05ac9f17a93c442198d83d87d8d48437721783fa0febda19f87dc2dc987f45b17050d23a3)))))))))
(br 140
(br 121
(br 117
(br 108
(k 7 10 0x7d3f09cea79bf32115cea1605b27314b4aad4189987d2530da93772e21e61e444ea07e8155c350c2e24e033a1c84e3789ce465ae4fde4443c99ba8ed0587e82f565e4ad8120aae164e24e16cfd43f9d35010d)
(k 8 14 0x40a582be509e21f020a3f80fcd0510b19564519486d4ed25496fe079a756c7d4e9080612dd43ca9a04440f10680bf8ae011e80f34ff4e8882f30f34ed4ad81e5d53fed5024220402ee079b282b88223e9e44a8e52c9dfccd0516a4e66ad5e4858cc413ff641c0d043021e960943425951c52a24ceb3ea0d5b4bb583017110d07840888687e89f111058811f8886875ab1b3828a3e9e8f2221efe0043416529f43c140c89cea2e53994271109dd44dc487ea8ca2288902b5750fa32330f79211f))
(br 127
(br 108
(k 7 11 0xdbb50fd6a1f4fe7d4841d5a858593f5002b3361fb3383d310b002e21fb0c59c019bd13541ff4f210f319c09b30e52b8fe0d9c1c0c68c1c1ffd1ad49408d495c258c04b38bdaa088fc0752de0eb8c7e049c47fc111fa8135661d1019d0de561f13cae52d18573f52cecf83efa274c95b07792844e9af193ba21c9c4d2610d4b27eb92198c213763476da671ab010d)
(k 8 14 0x28d3a7d28c97076a4e82f3bb0bcd2dc407a30e26da95721a7ea109fc41e0d811f331032a255a80fbb10e680f10caa581fbd11fc7b4079a7df58572f50d952579d17dc2f307ec3fcbf21e7a24e9fc7b4570b7f26d021fb22e744f5584553da5485979421ffa96d50242620bc2c34a2e043c279e4fd53603fe7d604847d8c2f507ff44195481907fcad5d29161b0ce581fe2f3bb2e466dda558d2c0841b727e2e484fe20d8111619a50f1f27495ab15cb92103c1a37ce88e58951feaf993a5e65687fe9d9535a303a160f8724f953d4b008cab79c83d9557bb8367))
(k 6 10 0xa429010f81c0d4ee621ea1dcc5f58c63418389dc14647c3c52b3846057d205063381694fa3e07fa6a52004c44f36c04a41cbb1b622290bfe2266dee0a4cee4012053c190f051f170d)))
(br 101
(br 127
(br 161
(k 7 11 0x2689e17339fe9c47ebfa486683134f635b198e380e198d88b4f4982e5f64986c1e2bf6c79e26d8c0f9b1bf807293d93604e7e94a0f15fb63931a22207886dd526ac007441f26078445f54634aa8c15d8c03161b3d98881d11f05)
(k 8 14 0x31dd81ee202b3c76ea1f43c03cf44c446a45094822f61d56611d1066242ae249ac4ea3abbd500f35c4855c475bb03bc9750617f6349955713c71290aef629830339557152b0f463715d8150bcc2a0b316395134b32d01c4d30b1b8863610edc7634dbb0310f523e4ed56c60595a90341fa5185c46131c368b6302caa7978e207b1863d118dac710d3105c99815c434d60cee44d4482878f8bb03d5c744716b1c434a4508189aae4d9982dd0819260d570f51501))
(br 122
(k 8 13 0x1d404531d4057f4698938e3a924f53c0363d482797dc488c7b2d194814f754500349c71d426e3a4ab89375d55305a1371c343ecee0b82a7a1d75015b13c4a070b60619ab8295708ea4bd26547701dd42349014c2ab1180eea8a0bec40f08a48faee3aea8ea69a4aba980ac98682aee03fcb7260e8bc45dd405c4930f726070fb0541f0aad80afaee16e4cb4038f9926508fdfc3a2eea18cf6ea178481c81334939)
(k 8 11 0xc61ca4842561f5dc01a98bd243c4f1c4e411414ee3e022555c721c64c75bb014d0040095e3b640a4ff406ec720385ff5c998fb88b86817cb0bc1f0faf0bcc57a94f02eafcb0bc56030ba78fb81757e583c9e2789a319772a06ae5e1ea05f3c49b9284010f03004c63ee1583c9a0cac414a9a48525606ae120ff89e0bba87980f9808185e8400819d43c158593442aedd453491581ab998a82dc1da82f961c8396d490ac5c57054040c240e5256c39388682da9c180d3171750731c560101d14392bc98630c5c5dc397517057b)))
(br 96
(br 122
(k 8 11 0x3de414ca902469e0287dc050f1fd0c63a82b68796f01daa65757b1e4f6632d4a58427e08b36527828495db293dd48d1495254a407379d5ec0d5bc0f27bee080e0bfcb63e782ea46035b52a1faa048c14e4148320f56301e1ea0b5e01dec6d05148e20d1a80aee38ed4c13f752309c1ea19633f50a6ee02bc8291d0b8e2bb1f3750149e6c1841a6a7738c1f3d175230bf29f1d1638101)
(br 102
(k 6 9 0x1b960976457509e7539009147fc229f8b041798f9914f6eb6a5d9e460dd80827c11edd4e4030479a53c126c7bc175450f00376454d8bf0a7b1f7)
(br 92
(k 8 12 0xc1056dfa0ac076c1580be8285214ac57ee43ad88117b2109c9a023a3b7c6720a6e40508ed809826d9f414ac7fc1eccee405c44cc0656d760239055ff3040fc9f4054a08c5c1988f6c7fc16bfe0a562edd44f05178f68a4302228052f1fd6a804535fe408a6bfe89a27290d20a2688e8ed8051493875d11704535c4e4088176c061481f63324ddc153404852d133db17266e22e2e4b9113336d72522e5c5b60a4e027e1a41408b4bc835279e5ff435279e73479534538ca60284744ff20cc0a9f602e8b89c85d99dc834a7bdc9c49f1a505010f)
(k 8 11 0x84160c605010f50e5dc922caac0a4502205692f790f1d411102ee0a023293eaea045bc1d750f27e3adadf9a29082da2b287f32a2ba858a53e828ea720641c2d87f465bc190501c29ea8e705d5143dec5a83d31d28ca44baed9f80a3ab19fc604014fc7f49e5e423293cab0293cbc2c0500ad2f260ae5560be54677653aac9a40ca828085395029ec31929ab825599d032a6133390f27))))
(br 91
(br 166
(br 102
(k 7 11 0xbb1edac52268c85100cae521ea54bd8f6290fb1ec523fe4e679521fe75ac0ddc539a55c2e5d89d9529032b3aceb47983ee5ea31192a4d6f611a286f1fd5c81e8fd958fbb3c6b031b19e7e21f46c1a37e4e0871a1b92935)
(k 8 12 0x3ac6472b8ad7449d8c0c9ec305847e5d61b27630f1c43405ea6b4a25ab00c4f35450f609a7a32bf23f2228e2f60fc8fc653c41e86ba20637522548c13afba55c4ad11a544d2d1905510c6b5272e4ae1a0fbad4169eed674728c83fa5a27636b31056f60b71ce5712d41101f2e88fa31388ff9385ff4eb88498185cac9b389383f656a54e33a6afaa20d694e2011e3e59d316b274061fa8471c987f5343ec028b8ae054d2b1647230dd82b2d30ce9c49c15846b64c8fe6ecff5a607ebe6c16fd6b045c73f0fcac729478cc73f7f99d264f69571350d29))
(br 161
(k 8 15 0x14869241b418a4b405092ae2488d39261fd0a4c16b496f7b07f4015f57ec6c8a305f5846f03c182f1b3781c3fa5205292b614868c629419683fa118a5bc178fc8538e4f637d6b092220ed6c5b4907f25ba71fd6f7b350155e0147f4bd3424c7b1fd0fb2d03fb060d13c41a64ca78f1e6379ec45348fe8fc87e36fa6a0637d451f90dbb878f627d9c43f06d3edac347b1ed6c7b7d770fc9e9227958b8930fe948372a2c9a4368302f9d630fe8893507f493dade525a3185717ce8c16f0d296102b4a25265560fc7f5bca41c41bca3129057b27)
(br 171
(k 7 14 0x1516def240c24a88493f6b2f1bc062d324d4c97700d243c0e2f792bb0300a01b78a61a019687d80a34b240cd43c352f1fd03c0737842b10d4165ea3d00b925606a2318a46337beb586696c8c63b3d6cb40c0b64925bded942308c0c02908c66a015e7d7caffa2467af9b7b08b64618cc10f97d2d035100601d6cd48c17a8f484060fe9a96b59020853e6adfe04ade922d3d0f4f)
(k 7 11 0x64a14a880af607a3f327b40c15b36f0031b510a97d483549145063d89c9a527e054a4a326ca725760608552a2152f1fd043120d07dc2e14818a84206c0ea40f937bb04a47d1482a8a78520a81f252a7434a5ec9d02f5297b0d0a42f51c4fa52bfea209e9f62f2f53d85f606ca948a81876bdce84fb07c94868028cbea0c52a200eac7b00cbd6a4522a9a17c1fd3d03e6ec5495290b57))))
(br 161
(k 8 14 0x19a68755d844cc5c3407d998524555ba83faed07b7bd8039bcea2b5b068f65b06096d446717d0ea2e039a94a88c6305d48c113b5d4cc0701d440d2c41ae5752316c185a2bccc340775290511f31ab7beb58631680f3711aed5460d33310e2a22d1441e0c1333ae217d83fabf61a6635839493805713181a1ee1eed60c0d07b847069e2145c41ee83eb071d176bd8ae00677444eb1f6939da771a22f3011d6b3181)
(k 8 13 0x6bdda93a0656a4e1ec613c655613cd4e28a07f1e69e213c464e23f21c40c6ea5440f34e8c64e0d07b4ad2b6ed438c033ae8998e3752316cb6d4bcd3a27c54b6ac6d66201dec66ed9c47d6d9c7449c3881dec0fefa266e24f3a4e93bca2ec22be6dfa27f87a81ace93e086819db38837eaff9a29fe661a2957e4a171f2dab58304ce7434069fc86a3f617f456e506818179fae69821a6a5bb625465f44f168973121fb715129))))))
(br 134
(br 166
(br 92
(br 172
(k 7 10 0x118f6e2084fc720d80a42121ee1f4e2ba1f4e20a4e9f4fc5fb07fdca59879cb930823296b4fc4f7074c30e6bdf8c3c4233fdb938a09a60ccbb8ca738da356fe5db8ce46387f81f21ea7e208a52fbb9c30929)
(br 117
(k 7 10 0x1022ff88424258398956a7024cc961ee305f40fd4fc111d6f760ed881048e823cb049fd290222cfe3a0fa82433433f2ac3fabf908172f90fe88e89fadc8f982b907eb72961fab0584508fc1a9fbfcd284e17ad18646ab030929)
(br 157
(k 7 10 0xc2022c214e19181f96114bfa2c84290cf176107d1429c323184308483e6467f2079a0411971f7f1043ee105857c41ff5d8b1d174bf22e81f7708f0d7ed14118480a994b13e108f9914cc7c3fc23208121ee0e3027d6d8f99b084e07c9b6a519c7eb723e6625e2472a717fda6adc309293f)
(br 177
(k 6 12 0x621fd2e774fb0823e389c73e23ed727fa9f38bf95e7253a3420a4294b30bfa2c8405176961f2f50844b058b06696325789c1133610cc27344b2673e02b2c6627e3293f)
(k 8 14 0xa3105c8d9c8b94b346edc4cc6db0a08f8c23f18866720c8487b8ab090723e662b5967f25683a58fe8b1c872753f61290ee9f60f8c34f918e4a7449f176ee08cb978803bb24c4f73511d11b1124b8d9dd9e0daec521aa2e19185d058b012460891574cf613c88aee308a5d5fc74199dc5ea20a7bb08643603dc1053df447cbd436220cc8c7f2959d75143099c615b330af61891c83ff4e1252066528217d8e54e123bae829f8660bee254e1244a9ceac21fc81c330fe41277231f5d2117)))))
(br 117
(k 7 11 0x10212c120a174127e423f80f37f509cfecff44c407c0827aea0414420e84f05d11087998b88079e883f4b21310f703afe0227e7ea8107f403e19dc81277f0f3d11360fefcc273b8799fa98908f80a1c49f44728fc3f31074053f0ef4604267433258663e1fdc633a12425c89b1fa84be8ab09810f29)
(br 127
(k 8 13 0x2c58e83e4583dc0a627e2083dc6c1fb083a3f99cfd2ca403ccfc0f36331074638ec24fca4675a8c709718123a521e33a1121f9618c27612520ba1fece06436fe30864fd8c09308769652622be430d7c8d8ceae18c640f7318147cc7530949f988014fc7cc671b310fe9661297106c4b29390f3d106c5214ad429710a40597306d4c5fc0f34b86c61295ac587db536d72520d8a4a50ff4ff3737e60d86463617f1174c21e6627e42072558144316c60423e68b0db1815c5f416aac24712254e127e18e5a124b105862c2507ac6bb0939290f)
(k 8 11 0xa41dc3ccfc2587ce21e63a1e200f31f2f31f3102317f1079b081e653a207dc1e63a22984c41f2e424a4847d0a5c43c3f0fc291d16a7e2e8e87987885d0fc3622297f0e41744a5006cf0f152c58af612d5748953849f9088b1d1f87e1f9487e148e878ce83905e6627e3e61f83cca7445abf96b16114c43fce3949f90a182981458186760572522b4a4c706cfc5f78b637d0916afa3e87ae38129390a4297d710f25))))
(br 160
(br 161
(k 7 10 0x3d1b00e1a9a24d772a07156dfe411e8a81f3631271ea3d0724c7e411b250f03d0c150cc0b12088cf560e0a84d313f2c43d8c3ff014fc832b0e2628317454f482364e2ca4c271e9262224a1ad80784d39d486da09c0eb22598c817193057b)
(k 8 12 0x3de04144087b9387e86150e202cd12f331632709c0e1a06cbd41b3d1502a360e2f7a21ef442e04ad2c40938340fe97894058beb40f907849385e1b06034242187c8348c550417aac4342b1b05ea1a188d858620681afa13c14c5c40d157b01ae2408e21b061502f52f01fe5ea3d1fbfb18bb6ff06cf4bb3f67312734417a8f6633dd1311ed621a20fb4163d8687b71338fa7963313f4303fc1ea0890f0c0ae1979a65893ee9441b8c09064c38be9f83db8be8f6eb1c6060ceb153d0f5d))
(k 7 11 0xe8a1209f8e33e783882367225c9f61cc08527f01e2c7282209f41ee1c904a4fc3c34108f9823e60847f349903e617e6866927e3e1a0183303c43ccb9208688a5d213f1f254312c0d0907e0f10c1e722b092907e19e8879819a19f868ba97048cc847dec2e852627e2e8432b9f00f95ac18a4acba7e1233ad483412acf6078fe8410f1b293927)))
(br 145
(br 164
(br 106
(br 102
(br 206
(k 7 11 0x66b641a8dd699a2fed68351b5b10c17b23f66685f9758a4ffc9727e87cd6833b2be116bf20dafd8640fe8494d6ce80324d7ec6c4b81a28a232299b0164da70163ee515a8184d21d39d6b528b940c7fce506d4407cc2daf68364d07fc0c44178fc84d1f90888a0349e493f3dcad0f50f83)
(k 7 12 0x4980cbee1fa04893ad25eb07cc06935b064a7831fd24c3fa018b7261fdc907f65c3fdbb1f9365366c83737863586aed0b1f90f302d25d91b20e65e7495775a07e81f20f36d09cbe6c6982e0c0b19228396b058dad9d817dc85f5b164d96c8c6ce9a75449307f65c49af8d53c9317dd8587a89d2f110b3b8e03ffa7069dbbb3))
(br 112
(k 7 12 0x7e57e48fd0c916c4363685e6d0978b090c872716d1f95f91b45f91900d16c40d464776d0f304eda1f236fa6c85e6b6688fc3f3d0cf26391dbde5e3f2bf202d3a5e622e9d887fe19d7d57e46e0c01c9803935f73341ea1f91d85e27a1364e9c250f22681ede6cbaccbc0c2bf9bb61b79abe710f51fd29)
(br 122
(k 6 11 0x1ba300f980d156c8c568f99cb6856afc8fb836610f90903f56d12f5b880e13a3ee3ada0fbc28da0fda768c8c56b68946db68fb9c80dc287a8e5a32301e6fada0fbb0b8f3856be84812257129)
(k 8 13 0x30a0c5220c1e79a41c28b308cedde883666b08a4d37787f3b07da13c3fa3b830b1e49e178fe87906290067a3b39c3cc4f019921f53b9dd1006560440cbc73da1d859ce40bac1e63f22d99c456d16cce9fa73879e1867bc1f583e645b103a8bce0fcbca4f44f70bc7cc178193d27161ea1e4a1b5f43910dc79c0fed694830b8f3807edb92b371e70bca677448b1c81b7d1c79dfc439037ce29710eb617d03fb5a52133bda73916391f905e1fd293d0f2e43083864716de70b27))))
(br 121
(k 8 14 0x1f80c00eec3fa46cd13c29168192a183f792d60c52f60fb99c49838b403309ec030445f2716c60d8659cc41f908c1a338878321d9282f59c980cc71fd2b53676133a524e003723ea5c87e84e4309e3fe163ee3c8ec440ff03f443864987a94e1f702c3f463f6b2526063188a983b2703d4766a025180e3ee5628c3ef5a45ca873b20fbb89ece84581f2ad42db8ab45a3ee1e80c3d110f8301e65ea06c7dcac310fb809821f73d6715)
(br 91
(br 176
(k 7 11 0x16b3bda217b24c2f9909f9621b4e8840c3eea209d716ddabd9263f0be2bf24ed881fa9d1b17c840c210d8fba8c183e9f9081fd7b0fc9e740fe83fa7e27e274e3ca95035129167261aa4c7f407cf686d6a21f2e09da1b2f8297117e2f940b42da89d7d17cc3e5440c5b03fd67260713f41febe0fa80c1fd0fd1b1f715)
(k 8 12 0x7e83dc1ee4c761fdc19d0fb92649c48ec530ecfdf5dc3d8fe8d67b932d02ff29309ec0a4f63c5b7920ff6c113d8b932ac1ec7f31ea5b0a66c7d47bc7a71fd2724c760fb0ec3ee1f524cfddc64a2c5e4d9301b7d71638a21ea3fa0467c0f5c74f2144f08c99d9a86dacf247b4d044b33f8b932ac6a1e9826a14e3d38fe8b3c127c4414d9934fcec9c041f98e0762075ac3264c3fa0636c76063fef65a078c3c71f71f8dfe2c71d4c6b3f037745))
(k 7 9 0x430ac71797b13410bcc58c62971270793f310e23efced63e8297907edc88f310be83fa523c989f8fa311f7510fc6b2887e8313f0fdf5dc27bd90cac6be72544ec983938a27b03dd061c4fdf5dc7b289581fd36bd83eea20fe9821f7936b2d1265a95278139))))
(br 154
(br 121
(k 6 9 0x1085a59229273c2f24cb2427e11647761998c738ad640f4929254316c1fa07e3eab242f601e3e1098b18322187e620fdd7821f06ce033a21e66099c3cd51b78e3b59212927)
(br 96
(k 7 10 0x3a29211e48a1e08a5616114ccc62921124b9e7063453f790f2507e0f63084a49c219142c22ad9b43c0740c3d0ebc964ac3d4ba290bd83ee0eba9167b229f8750f03e3c5ff40f01cce7e7fe1b4ce7e1d17916cc390f43a022f296b)
(br 91
(k 7 10 0x2d4845129092f65119ca2125eed60c5129430149f939d8149fa6c99763da19ac33cf43ca56404270564a19e527a4eb20526ad630a2c67509493c9856760fdac0a5acffb41627ec3f6293f434939124422b084565202c0c512b10d889210bd8fad67e24cb41f80c29cf3d490f45)
(k 7 11 0x3c9ec1094938792124cf25245510ec8a0bc1d8bcd79432d4599fb8cbb1a64f44751d311c4a5ace72886d2da2bd80e4e678023d1d1d43c5af38da6731149fb581f8f9dd914761fa4a18f6272884e2185944d1518bccfa296b1d09d8222e7926ea1e218daf62705e6633e988cfce296b3f8139))))
(br 161
(br 172
(k 6 9 0xbc33c5a786a3fa03e61fdb10f49cfd16b203ff5a0fee494833939487ecf2d43fe824a7a1043fc63d58d580d353a87a4e22294f4833f0f47e120a4f604821fe9a47a14d884181d11f6b93)
(k 7 12 0x2706792c5ac81fa9286053da07e87f4d5ec3d0f4292f50905214e89a8fb5926044d5a2924f421acbc0fe9ad086b07ad6926a222c83e67607e8ba2292863603faf61787f5925a9e93948923503fa524e2207ccec1f313ac8339a87ce7ec1f7fd07f446729930a45ea0f83e63568d2bfc9a2d2139658d25ac1164b8e1f307cc9d640687e8350d4be58e125e5a9ad9cd16d49433f))
(br 121
(k 6 10 0xfc29090448c2ca4c5b49092504f94a4848b646019e6b41f81924b24a865aa0c06908f916274ac9f1f86848350d23297b13a5206a3383564679d29093f15643830b27)
(k 8 11 0xf23c87928343f103e64685756b2d41a12a884edabd8bfecb12a8c183e9f9098207fe7c0c273f9d30437bce9f8690603e4fdf544a40b65f03ad06a180b3f107e420b06e083cdec7cac110351f14b59f91635ac86b5b0fe99cd428e1836293f3d0f0d45f1a83cc5105a2c3d4059290ad63e428f249513d0f0f2a227052a2273d0889279430242f51f36ca5acfcbc2706ad10d83fa7e52a212846850d18e8503ad037062951432b41)))))
(br 139
(br 164
(br 106
(k 7 12 0x61802008e74463ed059a200b084639768d80b1be70e4b32f83ad4339c521cb9c39738a677440dbe8a7b4290b270241b8538836720c34e4d3f429c46d01d84e79c3e8493ae252d60c63f2bf207cd8831b68798c113b687c8d82db3830c3660729510bc01afbd581ea498beb534182079aa21dc29685e8301d140b01c010f93d1b232b4022b43eed607e85811353d1b3915)
(k 8 14 0x273108f9dc46b290a429010a58c01f9c5ad603a88339531d560e4ec27216836292709c1915c6d062b94a8958c63106a36191506ad6169849ca404358045e3ee358eea27e8a1207ccac03df58c2b29251c45a0c85e1b0c98b18ab0902c2f9d31388e4a49c04a154c02539f80298a16245a53e3ad801311d04e632a0293a2529710ece5acb103cc13ca87a97a892451c9e8e507888660f50318c06ae318fba984e7701154b))
(br 160
(k 8 10 0x149380dc5ac8c614d9a4a18296b00e524e03e454521e568344e56961aca4290250c4e14a89584d152882909278cdaceb1d49ab655bf9766b6d2793410cc68812521a9a14b592e15998290fb094322c0a5fd2cc43f12cc252e205b16ab430fc529a124e020eeec3e6272ec4a15b9c7cc309993c48d615b9c97414d184294b27070c4692047cec41e12c9ca58c3443534ab45a1830869f82a31d11fca49c040823e762756b1d43c208f983db13a9da1882499569f60fd33c3dab7f4b271b39)
(br 158
(k 8 11 0x35a482d5b2c807aaacc58e549c3ea543486249d5ac7c14624511250f042416c94841a3e5607ab6596b0343f1512ac5ad631a18482fd3e868230d43185ac7d14429575a0f869582d569f8b2164e01f256523e8a4fc67cbe8da8850be8d8361f05a12527ed6820297d1f0d06c1e039aa887d0d3181f0d07ccd4c74287ccac6d0c350d556c70f07c41070b482c67e069041f1f504d46dac33097120e348a58c318a52c7d411b2739)
(k 8 11 0x4d2501e6524e1699e52d64b8d602630ec16b589e246b0104f8e0ec2722cd0c31c4a2852138387d8b228a58ce4250a49c296b010907eee45958021c9f924a744958c6860f2507dcc6064fc0a0cb182e5a622494b59462d0c58c631580fd10c4809aacf3929274b03a420f02e7e3b8ac0f57398e56864224973ce1e4a18c527e148864f2b0743d3f01210043f9f9c879380fe73183a7fd598292a0f5296b1f))))
(br 160
(br 127
(k 8 14 0x52e202b2a1ee2900f7d18901090b903fc34ecbc319797b834605f462c629354cccb00d7d710bcc6541624cd6a844cab882baa582965c48016dab1c5d44c8198c02c28210c5ec6185c41a66338a4050f924c047287edf40b31634b0c7492fb4c90209ab116960b2a72308599518b892a2a00a093201132620627a364cb062c543d38c1cab396627cfa13320680949520785f9d107c0be82a6882c2a5e05f999951f3673112c7d0929635d)
(br 122
(k 6 9 0xcd2e01318ea336112424e43f18516190f01f21e0d15030a2db43e4fc1fce08ce2660c81f24933092941)
(br 157
(k 7 12 0x2cec492309240a8fed8a0846cb07f4ccb30fe9781987c8194e19c48d8231f3b34b11206558fe82fad395712064a13e1f2521a29e641997da9d56230f915092b03fa1e8bc7f67ce4c87e0b1fd2b18c942f30f457326315186b32318656149fbfb8493f15cc86ae8ea2b1d87e6d95a498ce4148681f9486852538d8a958330d7501)
(k 7 10 0xea66410cc15ca97ae82f2b05fa952f0fb09023c31787a92a75330cd04670ac23b1c3254bc07ab882c4666ba05283624922c07c9e8d81644cf94958481893990d87f407aaeca85e58925749400d4d2c13f43e40c3fa8218c7fedfe4122c3fca94a99d6293d5d150f))))
(br 154
(k 8 12 0xac3bae8525766052fa6a07f38ac7c2907a9dc1f31495808020318f8c2f01e383b80848c6ba31cee12062e1582e8d4ee7efac62c43d5ce2b1f07eee149580a192861631ddd414a587cac1d8f80f1f6731c3bb3292040f1f03e67e624f94b1ae831cacc912630f8280a0c4527e1487b18673f078fe39c80a1f00a1931670079e8884c4fc1ec61087b8d1134844d0fc73444d213b29012708cc71d475230fd8d845202344527e971dc52020fd8502c6721c8bc1d0ffd66293f3b204cf8e0088a2fb3e31f6b)
(br 127
(k 7 11 0x18cc482319162aba18f16c61b39052c6412e82963390f06c6359ae8ee30a2f1c3672862562c529758c490f9e68314b2082cf8bacd028d9661c916ba07ab0b1818a582416571c8b1172b4e2c4df2c69a30a0829634aae9d978523096aba2e89ac27e6229f2414cfa68482ff648622961a70a5747f184ec6114cfa6b880a770d94e93c73901)
(k 8 12 0x1770e43ff5de722c011f30a67c291dd162681e890629ed05202438e028ce231f702c0c6cac0be76cc02418fe81f20134c07a214f68021f8e004bcec8b34e0ddd0453974040084986ba2f12c0f54118424ba77030f174060ffce42e81958d882c61871c3607e438e561047cddc050c941f701e06319787a895033303b4f83e68b772f343410034e2f0ac82862690c8b031160643b307f8c61eb8e0bcf40208c0cac6c03158060241770913286208788a20c5bb82f38b228a44107ac1e3886013b0f456011b5d15)))))))))
(br 171
(br 146
(br 180
(br 157
(br 161
(k 7 11 0xe2411dc823e1a94803411a9dc411486a178bbbe97fc4808999a8b4030fbbb988663b80d046f1182d0511e3e08411f105f4942d856d1b47ee01968d24b81d8811e3e0894231733c470a6a2a1bfc0c05970035b1f34285ddf9c3d088de20937f68061788fbbb8234f91a47cc3de59749)
(br 182
(k 7 11 0x8cd42f725ec5c476a5e7c4b8ade93e8318bb8872fb378e64692b6188b131690e666198f93aa3299f418f633150d06a3e0d23e5ff1211a493e836d03c35d33741f62a31541049358307dcc4030d47dc562a5a07983ee621890f1f6608165ec40f302b82059767e7)
(br 119
(k 6 11 0xe7208be06f0ec115208ccbee243300cadce2fa0a685bc1089cc2ff7383e2a824671b4c01f189f22330c6f1f2b78e05f6235b00e778da67a7386e63818a8e836e182a7ee5f623352d)
(k 8 13 0x6a52029989a24b7a088200a8ca4b4209e9a4411981e2d85cccbee243999905343b998b6c16681d6d25416f0d47a010d5a434978bb80d2dbd8cd34198eb7e1b88923e8fb120f8ee977d492ff0340f87a5c3ee737d6d374e61f7310bcc6b06b4f38410b71faebc15fd106b46f1f7150ec6a1a8a8ee1d1a86a62158d4547e4668e882e2350ee35ad0d5a4772b5b890b2ee3b9583fa6a42374358547e5f04311f7e7c317a07a4e0856091c42cb7ade0e78158f97fb9c14e70ef466f50f305e62bba0f411de690d739f23))))
(br 167
(k 8 11 0x662a0d48c350f101523356908d54bc19b2c5a02abc2ade99918885533658b4156f4cd5e05230fd53542235414660a88e78890cf54440c3519ed34205866d2062843e2a2239e5c1f561b3da5debce4198332fb39d86fc4053080a332fb0d891546ae7044cccd2f57a690a1884968cf089095e1789797f80e333103ee2a8286f3841ad0fb8a9180831c5f6e2969a73a7d12c207883416850c43521092d37)
(br 117
(k 8 11 0xae7c0c6f0d5345a6e09b62551510888060d67c33cf07c1685030f0b49a6fde1b43c02c4924279a5e7c3c0c047823e66080e4c0eee047b40692de7224c0c05bb85a066e3b954588e818199c818dd7a6a221cb3d7a3e97a3e661c81d26bd0524c92de1faa05684033116839beb88a1191cc4d10b4922db9f5b1c466fa3eee016663e038cc11be82b8aa87302de80a1183e7885ab1690b120632e249a2d373501)
(br 122
(k 7 10 0x2843d0239735692f0f4441a888350b146fa7a1faa08822dea08cbe5c0461f346fa1ac1805231f0fef05415411422a314f30c5dc11b38c4d41a86a5e2c32333c070a17885f38080387e78123312e6a77d89dc3c0c73cb866220a89ad3421a8b43c672081c313377af0821f71f3287b4770f0e776ad9985b6d2d036f39)
(br 102
(k 7 10 0x55af41a9785538e18defe229a378b433215b43cc520606f562d378184601af4cc23af1c5bc3f54112b42fd0757882de1e07c0e660b61ca14b99d78b1970f0822d4f30a6c46d496f033900c0798c4ce165e9fc229a7ee33e4c671c7867fa14d143562d034f30b5ca169885a33673501)
(k 7 11 0xbd4211047bc088239377af3901e2059fcbd5fc47f7d1fda414a083133739f0105ff126d25c9f3e8723e666193e3e6bde4f8a419b9be808bd830c3335b7d02c023faa00c0a739f27c2c2f0cc0e14351f47d2ff8910882208fb68080a032b40712105f5b4e4055e80252034833ebd008f80a337dd5250f))))))
(br 120
(k 7 12 0x290b06eb114b58670ee1b623e87de21d0c550bfa5b6706e6a71311fd57743422dbd59c15d321ce2ca3faa948090eb113e160148c5c714d08c2355135c47e436840b25c0b8143016861529043052302b42e21a5613eaa862846221016e381c283e646d2d62a8c427baa90887316943011d)
(br 108
(br 192
(br 166
(k 6 10 0x5119da61a6d99c696536f4c6539be86211b383fa61a6a1899ce61e8d4beca0a25fcddb0a8cafba65a17d9c4a21b814e716657901e4a529f5ec3303b04ab090d55)
(k 8 11 0x1252e3d92e7b465510e5a16d19542c432785476a199554ed6907ff9e0ff89fbb7a16562f8e6e2219e47924b28788543ea79e44b925f594f4195a63f2078e18ca7af612b9aa8786b01e262739d0b0f60da505818bd9683fa1a38b15e43c68c0b6ccfc4097b32c9a0e6f15079070f868f2f60ce94d286699fdc5554446b0cf7b651ec45bd440cf9461608918fa0f3651ff0dc860893ccaf7ba0383776b7a98b4c048661d954443b381223a318e3ea6382835198fe798e9f03650fef))
(br 172
(k 7 13 0x1e60d5483ef0165e67d2ff04665ef05d28ef1f194f27a9205ea8c11bc0f1e3866a82203393d044061fe2a0de4a37bdb289e6d328cf47b551ac2f54079e78de220e7540c554c253d81920979858059253c42dd5014bfc94070d3042317f82bdd187301a48608f80ce6fa399ee8cbfc0d1fc0af74bde32b4c040f31bcf782079a087a5fead8bcc16703159f)
(k 7 11 0x35d885962220d6510a9ab482a69cff18086a838a87b15530f28616819aa69c49a808e865ef0590e05cbb941105a88a8166282c554ced0544449144550da4054f77a6e28b283985a885527df5815ed3c6f1a79ebd154cd154fb5f71541605954fdc154fbeb0163e60bd9124d03145cd6c2305439f2b)))
(br 102
(br 172
(k 8 14 0xde9e2e908cf2396a8f82307285bc27bdf4872079a78fc8720f31e49f823f9e1aa3d7be903cc7c441a9c8186f791bd9c25e7ca79e0306b861f11a33145e2d913cf2be0447cd74c1f21d9c3ce187d8b461e21683eacf01ea8031921cb53c1f567bc9e8437b5500c0d6f72fe8f34249ae41ace02421eccc42e5838a2de1ec231f330060b5597db2c0d23070b61fe1f24cf5bf5408d79822d20b78a62a88819c83d3043fdbcb90885e20dc1335047d0c2d0de4a3781d0f1e27a288cc3fc0ffe090407c9e82c0e843ec285c9bdc2c34cc3f7411f4fb1)
(br 176
(k 6 9 0x87caffb3e10da54437285542c21b484369eb1d044b1710d2866f8b082861cb62ffa073e13d423f21bdc832ea1b10b0d00c16de8b11fd0bd09b816214fc5)
(k 8 12 0xfb48a102c7ccc4f024096f75f5269e5ec843cb482d3ff0de32551697e816e38fe90d343d87cccdef24262374cf970b072d20ba101e3ba01c7e21e2a21c8f2033d13c2e84c6c44d10c4d7918e9f1201c3c4161c81ead892eaf70c31da785baa1789a66f2621e23d9e5aaaa423a1689a0b8fc8685a350d65c2da1c50cc79118625a860c4b40c0fe986e0331351d1e45b1a969821f72841adc8f8b41a98bdee86806d588c332d311d2101)))
(br 96
(br 192
(br 117
(k 8 12 0xcb19031030bef3d462ab9a189a6e0c82a598a6500506530632232d1878afc8c10f628c2e65c98ad86232194c46573550e25f60c644aa0c61c01bd2adce5831915cb7868380e222f219dd310aa222a808e8f232be82db0b8aab9891651f44d5b85073617d710f073015b05b7d5ccf848aa017115522b90b0d330b107e7dc8bfa03d3c4621def47d4c53bc3f3d6cab820620e335b0c86583c8ae434aa222e4340f3286a02fa328cc86aae624ddefa1932d36218e6db015b0d0523)
(k 7 11 0x30c6a9e6f5bc11840e39ab4d6470a069b4be1b434d756cb00f7d0cb58fa05df4645b6705c5b43db0d230500c792a88806050b6c2e603e249a2f0e0e6f255430f30a77b2879282dc8ae4445c9cd6c0439a68c25c9cd367c24550e6fa02e20083fa86022aa022e3b80756df5cc04b9ef0f2314aaa1ccc55b2234873019fb90b0d33))
(k 7 10 0x35cbac44435cb808d619ae4aa38a7cc4ddd0fc8086d09122261cd423035b43bc38ee1b12860c90487356b1d0110b7b3145c731cd221cc8df4350cac0b934aa1a0c64546d60178af6ca03439a79942decac7d0cca3052ff01a72796d0def61ed3c8d24028c82f17b771cc7b3d7d034b1339cddc730f1911bc7223a3d50f53))
(br 90
(k 8 13 0x1d6b32827ee859594600ce5b46f2786f7b654907a3fe2f10f6c4731ece60a3f3aa1e02cd2e61a6734f0bdd1a439a785b7f8b327b9bb8a2775882896988699aa886eef781aa882d2aeebd988a38a33c772fd144497bbd2a86a5a16e6ca3780e3ba8afc82898d887451c5122a2e6b658837a7858eb146428a06c58a1d1eca2e65a3787727a8bd9425ca94cb91510726d3a91730d110a205891445a289de5b9e60628b78d60ca88a21a0e0e3727a777780aaa40d1bd816836443c461eabb8ee32969f4f27a05a23057f55730f21)
(k 5 9 0x4f2151bd86617244508841c66e204dc3dd21084768deca36b11)))))))
(br 140
(br 172
(br 180
(k 7 11 0x2443dc3e3b804541f0a839690587571299aa6a7b065ee075a1338a82a190f7910fc40a43ba8faf877910f84a7a0d25ee6a1a4d47c97aa349dce4398a80d78693502a6a025e177541501013dd3ce4434fad21f6242a026a0a82a72ee4917)
(br 192
(k 7 11 0x3b8f4c60ea582505c3aa61e21794cf40737b482eef2200d0ffded4e443c427875f401bd9acfaa6094f692ca7a5c8ce0f7328f20d7391698309f0e3485ea6159dd3c39a9d4848f20f7339cc5f0bbb8ce731bc0c1d755391150f5a60bcd456d26995eee9e318e6a607b9cda43aafabf4f541d178ba2e349dd9de4179e8f27d69651f)
(k 8 12 0xb0541105c8cf980ba518e040d0aa1e47ac52854246105487378cafc8f48731500a4a320a868f902511cc35d652f48073af0644732fc803d6158e403d2122a328db46092cad5193c9280541a0474052e8b97dec57a0dcc1ee5cb38695e67151f6901692e9039bf9b5ee440339858fc8df6496a80b8f34f101292d5e90f70072239848ce732586703035cc247e407b9cc1c3d88c0ce613d22a1f424e66999ce65fe398e73e029d5bedb45d12263253db2a48067503df64e7aa3381ee67031aba60f733ba95e6773151f53)))
(br 166
(br 180
(k 7 12 0xbe179f6a8671f1881a517d89135966f1505e9a188553ccb406cf8d7120b82e518936be80f103cc345c050fbb59889600ea43e40bb3875a416819788abb95e0754d52164490e2f15031b4af2fc485535d4578bc1499e1ce531179f057a7bed9cc0d671f02eff21b8062f09517d15e170d3598c48beafd50ce3e118e675cb9119c2373091535)
(k 8 12 0x9a17d34e31f82b422e0fb1902c9a5a790232e05ca23133b7af195e173f35144316b196098928695aa72a844d0bcb988685f05cfdec5f0e25f054d0cea589188b8695e816b1f0032f5339285e39849a8ce0185cbd6840dc5ddc37359700ccb00712122f351d156905f2ff7b1cc342fbd9adb41d35ea8a10d52b54a40050f15d8708ce539a8405975d0d170355d1702c75ecbb25e0402b7d8063f25e3a897b52daf08c5c1a969d475acc40b978993ba3f97a82f1316999c7573e30ea062fa685e840585cde5c169b89135751d1553))
(br 154
(k 7 12 0x587b9a46305a98c20cae9084b85908ee063e331770f105a9c382848524f4d20b21c162101ee163ba5c860403dc642e0cec5ac18121ee295f0169f0f734824b189d31770f105a98348f8289a6e3c864693bbeae908bbd83d7d058e7223482ca4771dcac0439a07915b0c8587ba88d21a684af0b296b)
(k 8 13 0x5e4d0188425f4c6a26b08406578bd2c0c9e8ac24546b0ac11a8c8be8177b245443dc05e1362062105cac0b95e170f91b0065e17219115770de73513d875a11f8c8f65a4ba0c6c51359eca41b9d5ec5b0ca887b816878b0475493d17cacb11581f7972f5a5073a30fb9ea58379e8c8de5612042ea2b1d4bd4d42f3add82f751bc6437b69ec75235b3d91150b06e1e217859d21b9d6742860e44c65a83dddc84750b7b024161cb181cb198bbb580d6442dd411c892c6f090305c11c892c6f09037702164bac88217301848061737a11553))))
(br 134
(br 152
(br 120
(k 7 12 0x663a32836ea06dd41b373b05a90c48b4042305ba8ecd8196d95f718868383140d681e078df2c34152cb52d8302d3f3b47ea66e6508419ada1c0a31eb6cc537f3f1863fc71d01067226119e05695d0f170dc3311c88393a838cc335a918f85a230fcccd90761af)
(br 114
(k 7 13 0x3cb110c614f1d0791200b8fa7899869080aaf21b69fd6842150d44a33b90335f1f30d6858038e879b943ee0fd41c07cb07c970e7e621f94c199f888ea4f1b1f49a1e72163b20af4878021b0667a1fd632c824ba506f9639150d022088df287dc27cb192cab073f3109)
(br 102
(k 7 12 0xfe1e8781e4f9fe846c0e83fbaeaa100f35199e87cdd5083d06c44f3a83c6c2c3307dc74e6b51c4172317ce46c441ff0ba8675dd0d8e61b11066733fd418ea3b42072127a17cff42d830ec887b485a030753c17aac43a9e3fe2789e5a9cce6be845f2bdccb51b0e88833049057c3aaf03f38e1b170f53)
(br 96
(k 7 10 0x66be2f4667e220cc3684331d0ca9207fd43625a8ccca7fb22e8cd5eb2409034a49205b4633109530ca2e0248c832f83bd83f315ab18030bdcff1daa1fa7880799186ad45c869fd78a10d5a80f35c869faf9990912b513c6905ba81223ba05d5e22371646989753f0465f6251a57e4b20cd7d5f1209a11b)
(k 7 13 0x198476a1ff94d8c2300066d76f49e0ecfd9415c46c8c3221fdce96da842250fc85d25084bf5ccedb100e22372bc042ebfb29fb187e04794093f6310e5a63b51b31142e6b5018c882b89962f301e0a6a5a92a08d89e2d0397b0e4bf52c461b4e446e20a2843c394f415383)))))
(br 154
(k 8 14 0x1484d502484a433abc1f9c24a980b29a10a40b3b4163f29f24a98050be73f0783f17f0c4520e633984d3318d747c840cc7c8407ed4841e0326e5a33004b39f225a574ff9e1c5c27cac1e521a42c0f81accac1fce738a4492d42529ef1f214313a1e20b00a4fba3ed01c9242016627e0f03dc40f7301e31711a43d497321830e64210a0d027600ee6422e3e7682c9f2b3b417420f007171f0462d830921297b)
(br 166
(br 117
(k 7 10 0x533f01712361c77a2230bf908a702016621f96aa980f70b1b03c0f7148ba38ba8fde8520f732c123f86078eb863f6423a0241b03b7a420e3ebe33c6c1f82c6e2407b8a4fc2ff174c46e7c9f0e8bd9f1873ecc4d0b73c86188793f51f5d7f2117)
(br 157
(k 7 11 0x330d0890d3f0121a879f0f70461f0d0580b0f9fc3a1a7e0bcff393603a5f74ace631ba2f85cfc356a733303f52317076bc6e83c7f4acfce184255a3092811849fc8a5331f0d292e461ad03b0e6219ac20ff1cbee24312d090f721)
(br 167
(k 8 10 0x7e1b07e371206216373e1742c1fce19e7e9f110e85a1d8141fcf5d7f2139c1fd981e189fbf98e3a42074fe4205f382d0f1174fcc46e1c1754cfc29918d80fd3dcbc49e6371203dc6184949f81617411331f2ff0ceba62373e014c21f230fc6103c051bad7f14a5ea531d5de70cc0919b08fec74fa68c21484873331f2308c073114c6607994ae6b9231f2b4891d04736ad7fe75d210d)
(k 6 9 0xe70cc18cf87b94c4fb393f5fce7e13ece617aa7cfd9cbe3087ebc840585ea7e0187d45f3ece5f011e31f53ccfc175e360a16184909483dc2f57f3821290843dcafe7250f))))
(k 7 10 0x1f0d820bf88527e3f2199b442e7c306d1601c843ea0cfc6c24e739c6ce4943c31c349f0ff87bbb9da07bc39583c0627e1ef0e5a8292fb0a49467333f1f214310dda085d49e0466a7aed0f830363f1f5f7b))))
(br 139
(br 152
(br 120
(k 7 10 0x7dff40f00c1effaa65494c27c3ee594f424774913f1b06507bdc8547c152c83de443da481066b65cb681ef0e1182c887521b6a085832da9685a333040a472203dc15076d19805d3328c48c7c56952e2236d4127ca6b32ac07119fca7b88233890cc46860684665b52d6101)
(br 102
(k 8 13 0x30f4751f0fb1108824f91812249d64482a2679d6146c731cc1f3e0347c841043c47afe21e8783f73307c7a6a5e2362248904732f508275af303dc75a96d1b0f42d0b43bbfd5b438060f3ab6c88de2f52e5e23787cb6a0d885a1d4f52c1242163981f3e07d82d37353a908082335248b41186924288c644b50c19868b4e419134466a2d0101e6f6d0740f3fd877569046020f08d24cb378c82318c88118d8fba5969b254d6839a12b4057dc005bc250a08836b1a1395b00d70ea4048ca1396d4153)
(br 114
(k 8 13 0x74190f399de0b05f61f635010d0fc3a066443e1e016b6053f0e97a8ef0f05d88320cb08b4974b120872fb58a5802661a25ba80fe7361d2cb4c40630e965a758c81fef10e094b198086908323799956754b12cb43d7782c4b03d280e3331614900c1e1107e0f3d09236d220888cd2d2085a18d20f91f87e1607e7c3d942517e913962185fb12c2390bf4b7bc169fb98ecb1cd345a6a021fe85fa5f607a1c363b35756d)
(br 96
(k 7 11 0x27d8c0cdf4f74c078fe241988cd67c8511a4f78460147e4019f19004da8231a4a981a08cd4bfc23014665ff1218c2843cc34cd3ec448c8661a0a620661a6a43bab6833870de66236d49690a10d690d266fa1981d69998686607fb61a466a11ba8096a3e93e1a3e988bc43e98d8994ffbc5a8ea7efa1f96302b5196321)
(k 7 10 0x1fbc890469278c4884ed3bcfd241e8a2633f5f927f803ccfccd4644ef416d06ff1bfc258cffc27fa88d20884b19e89631849f86d635a80a058fbde696d5191032e2198c26b72801871f32db512443848c80a4f9728963e65ac6a6620586a62107bd523bd04d5b43082522a205a0a483596905b42d11a4a980a3bed4125a834ef6b4b2d2183)))))
(br 164
(br 102
(k 8 12 0x2d05a174a0deeeb613e7a39a986e026a39bbbe864240b4ea165ea18ce6167a02c6c23210105a6e1c819cc01d183f9c3018fbbaa9a586087dc2dbc1d8580a7c030460601a8af8a7cee1d58c5b070bb127c3927f9c032f1770070a0191808b600aadcece3786f033a8fc8efaa376d0b1b0cb856d1bccc392d09aea0323539102f0dbfec282e4d9f008cbd3ce146d3e020a207623585c231c818dbb89a2fb82fcd2d85003978b681918364d019ca9962568d8be6f5b27c0eeea9ac4bc6f4fac43b37a981e6371b6d0b41)
(k 7 12 0x12d97124d0a401e76102b24a594b9c3c1681db3378ea2d010e58cc54c2d025db505dce5f4059dd4c779100988d81210424cc9637969485a448b42c1beb5046f917705b223887e3ac203ced677816ef3e8480910f793e16520fa7ac21df0639be9e8ac2405bbe0cef06a036d777d410ea164ebb85f1279ad8ef3b065dbbc9d777d911b51))
(br 158
(br 172
(k 7 11 0x3d0a33f398492c51917d1b05a230903cd2ca48507f94a27e83cdb70c87124488db6a88395b0c90e3f139be929e87b824b48adc7213a97f9b2fa1498e66b61c984dad61c9123b9cad8be324a2db6435c48ce0f79f390d1f)
(br 157
(k 8 14 0x72b2ee4f9481a693681b12490391f0d9f0f70b6390d1248700d9562739f2916312491cdca2d07c367c3dcac1f8343dc87009485f3a97f9b21fafbe83f330c2ca52b62db64347c841abe823351f08c397706e121f80584b4119a872ee1ff80463912d9f310512d5b1c828872ee3f7d410e47cd4004b4c461bb86f2e1f89ccfdf5be4233b83e1a0d4e43f2f72b10acd912d9f6d03e462586635092d211043d0070ac7337717a7e972b07cc6e6b120bf1ea356397d82f849a8becb41f23491b)
(k 7 11 0x2f505ea16033f0f70390f777122415f0b56c72060239617948490617ead4c46d7d911ffd7a826a362061c0e06f0e5212421621652038678ec24b45b2ca590e0761291847c844b558033d2db083e62d818d4b41a818063577391b6b)))
(k 8 12 0x2c0085ee9881601b506bd3010039e165239ed45202800b0f3da8012d298701652a21cec2258b92fb092d296ba101eea221946d405c390ca252560423eb631be89f4d19739ce10959ce168606417d9bc24b4a416ce392213480f3b59f84f87f897862c494f43dc0ded6253f091aa4a874b2916c092438e15cfa19adf43798494d6323e00c349e80b089e65307fe4a6b3e87125b93d2b4fab9690d6b671011fe70f))))
(br 145
(br 152
(br 125
(k 7 9 0x34a88a20658d4cc45120c180e63208424918998f866cd0f83ee5d92424648924801ad6d410f7144a9a52b41b390ea36a231910cc7c29d88644349090a90785d881636458061239534115)
(br 90
(k 8 13 0x1246ca12106c422216af6925a969054c10c8904761103d52209c882549fe9da98a82a11328427fa2e43dc421532d4b9c2d11904328783e502118b6d4e7220e4bdc554cf411ad9d5ce2d14446fa1503fe5ae701eca3903cbdc3dac83dc423a926081ca2eb22d206e1f7b4903ef61a1d5ec65ce36a08377b21894b420d48922d20a9832410f773f687b197382d8cd68a63fd230ff5b504549b883b25e936b9373fd2d3b1cca20f70e2f6ea07b8683e5107b8c8a65a07ba09520f7e71d0b)
(k 7 11 0x2d18c823e02c0247ce05a9b96a9988c6411f1d418de8a90b372d15273534115016016d1697647ce1e9a40b0d2932231a9988910be7ed9b02d5331064ad36a087b87a1d6443316a9988823e118cc5bcf360d262b11f0da8205998160123e7811d)))
(br 154
(k 7 13 0x1682d83ed0c6526902d3d2f70b4563ea42e7671ceb13cb4924bc168643dc52be07bb9c33f3858e70b210bc5ae70bd243ce72b431f40b3700e443642484d2012903cc890d487a1e1eea2118c6012926c34b0b3f3b58ad1f1483279251c4dc1f07bad97a0729253db36059fc0f0f485240f05b48fe50b49d8a610bf8079ea9885240b69ed8318d6a10c18321ee295f7b)
(br 102
(br 125
(k 5 8 0xb02e941b8335b728195864243d26872061e8ec9b370b41)
(br 104
(k 5 7 0x84ac08cf40fbb21911763d21010324f53887e23b8485a6eb67a05fa1fb915b390b)
(k 8 13 0xf104febb0b0b6da2d9185c80cf50420859bd6ce8bb91049423064482ee164b8db76062e4ea16032f001dd95848bb531ce771b1fd4e745d8da79851bb21910031b3d14c060bbb41ed9b01f7617643221e20780cf41e818459e81ee89a03a10fe3a8788f4bdc3d4c7506d626d031d4063fe0fe3f2a6b10f5080601eea84ec6e9eaecbc2c6b0180da08582f1530d819224276ee1456c19091ec06ba2ec0f9739e8d872279fc01ade4af896a11f2cea988b03219101c81a99e839037706c76370b41ed83)))
(k 8 12 0x19f05a1242520423b8618f3e12393d0f708336830059f9c1042c4d1042e7c3dc1d40433c8bb87b8913d245dc77168642e0c84104239103770ea42021d644410f70ad2241830b1b5106c52148c671084a4190f7813b0711d68d4cc43ad1804a41ee3a0d8a41eebe1fc84ed10a9821910b42d3c9d6454c3c4093e84322368854cf451078dbda3f90bb837753b871911b8c8125ac89685c1bd8ee1988c1d2d0ea461196c1a985a01e45d4ed411b1489120858ce0226cad674177e76b))))
(br 152
(k 7 11 0x48c010d0ca469208d4d049b10489115f112231708d7f3c5f17c5f89612241216c122e2a46ab0333053170e8082e0091869041732f3ae996002da2aa20c92c3dc36925f41719631521eee732ca90953413703dc0be705fa962312c47db060cc2d0a19a891215268660660e1918e84119144da054d48f2c3517e9b9221f335f75)
(k 7 11 0xbe1273ae978c220ae9b8731cf1cbc73e3818789f0f71d42f091b908ea091b8da880f5d0bea62ebb85d77010332ccd5d2f02f913980406ee03e4cc965d1b751b59617c2dd400cec9574dc54330e65eba308c206309b872661498d7461052c2060ad2cdc630adce52ba17872062e857139e670e2e11867ce02c026652d61b409330f75165)))))))
(br 165
(br 146
(br 102
(br 172
(br 204
(k 8 11 0x3045721472067fa0e50a06ffa1464c1f85d315c3968b4c0c20d58bfa421e25580c2dca81c3d4bd1c524bd01e3d98c17b1f3fd9f05e2df23897a5e238c48792f15f11c8788bd6f72a81feb31443d794853641d7f46987f83d4a5ff4441aa782f307428180187aaf88061f6923241eaab9535c9858f6498d84a291247d70405c98fe9282278baa727c9ab89e28a15e40f10da4888bfa672144af597e67cc641aec9ac96f61ca1f21047d7ac940fa92a149296361824a725118236877129033d)
(br 180
(k 7 9 0x6abd06abd330d6bccf5eae8b8fea5703d356f1f507a9e6551ae7c982f19307a9ee2f11f50721e22e1e99c9ee3788343d1f50b9789a8499e9c82d540c2f8cf8959705e2be33e161bc7d42e9ae78bb7a033d49)
(k 7 12 0xe68c51d33059c305eef455110441101c587ee43a7b98a5f91905e2e7cd3c43074d46f63e2f4bd6fb0f73c971eab90a07465199c7b5507b5e20d07997888f484f0199e030ff0b03d50e2ee0b885a553929530a4bfa1f8927839e0788881f60607dbfc035f1298355f1110a693cf0880f4c856287890a7b4600d4c35111272a710f103c4951aa7b808327ace0cdc47b235521)))
(br 180
(br 187
(k 8 12 0x4d4a974370b43d4ba2aa3d41ea579e8174b149bcb82eb9cbc53cc518a4bc4d40f55512c609e94d8e1f290a2d15e8c5515d252c00892aeb6304d4927e2530e21774149ccb8046e9c5fd0a729c888390724a4b8f55530c1ea609ed8ab998a314bfe8ce24d19e8d6160bc4d4e51487a4919c3fa6b472e02cd629b12151f26bbb9f20d44433d687bca291d2b907a9ed1cb89e61ed88168535dd1f56f)
(k 7 11 0x35e7893dd1f50179610b78dd0b6ff0aa172e0b45c9b7a6e34a7c693f80ecb24cce7ef4690aba669cf156f45c25c382e9333126674e10e52ce5502b0f933a3970b573944f31ba1f721128a4d66a620df260d65cdc2c374d67011966e24b5832cd4dc92f6420e47f439374d06b9606e5d0f1352ade8c335331711))
(br 160
(k 8 11 0x149ed885db1d32c54d649f09629b1d31721986a583a52d366063a2d21481e21a19af4c6c4449f02b9f29d30882f744345222d20af758aa62e3154cd20a66987659be18222b2c58aa77a072236229f743a5e80ec54c2c43a5e6016f72c456ced2669a25c3d1a657ba9e1599cf8674f13db2521a61f69e6219829d333cbe289e971d5303fb866e8a58b2e19c5e6530e157743ac518862672933690b)
(br 176
(k 7 11 0x126559866f02e5ca437fc380b07e9ab7908a3289085cc54dbd370173e144a4c54d6903ba667210110a5121007ea98877497b10d03fe0fd21c501acad8cb87e22de08a2a337dd290b4f1163487f795b10b0d144b10b2911)
(k 8 13 0xb348e871dd189a6311d0c4a406774c4529a13c3ddce9916cfba1d19ca40a774d4c42c8402d3cde3ee515886e0fc40e32661fe8698ce1a2c3c4b11a85a7992076fdd0f21e6279bc7dc0b339540bd39707fc116be20fb952fa85cbd8816172f6bb86458590fb03ecd42d3c1a8588dbc154bd43fc321c5fc0fb0b7b33dd0d0021e68b388d91aa791f60f3330b0fc544a40dc340ef64d09efee2b40e172e16cc5444b87e8377b0f105137c34d17a5ea7b03f4a40f96c41b80c9e5ecdf0c1bbddee5852019e5eccc0f663868b0f122c3f45f10b4f211d11)))))
(br 108
(br 117
(br 192
(k 6 11 0x226513e742c5b3c8b49d21da6db0d4c63c434041137846514f32f784f1b975e43125e9434a52da303c32879e8cad21ff783e188690ee202fa5196c7e20448ce2653355)
(k 8 13 0xf03d542bef1be40d0de5694650793e0c2c5709a027e1d01aae1637849cb8093cd42e1bcd569e1656058043cafb8033d7f1e4168c3e7c0f15c7107e9592a711c8f22d3d0fa3066498287aa849b7986e93dd4f155942b16ab893dd1e8785a980b13404fc0b008e83799a808162256089242e19a68562d0b57690062487be887372bb4819ab9bc0fbc6d81a62733501062a30d168580f33551b))
(br 122
(k 7 11 0x78ae0f1b06da5f46529a0c3724c361ea0b70e3295129982bf3ca9ba110f5072f30b043c78a7b8e73f102cde948412c7e22f38720a7b8d83fa50847fb60d8fe1c6d87aa1d7fc25534fc3f1b2f3690102c0b3f2bc3f6f01c310f50e4626606360cabe6061107f526073f121ef)
(br 112
(k 7 9 0x27fc189a1f896e54bcec47315c1e5e73e4e9b69d4f701fa1b4a2963c4712f32545b0d9d9f010fc0e6026bb65609eefe22d8fc67f6c5b1f8c190f78ca089baca5e61580c0fb15a6811210e926372b35010ca0af6c048400819f8490357ef69)
(k 8 14 0xf3553a307fc9a16268ca577d69036d23a54c420fda306d544b80c7fc1ff3ff066af3e53a685858f2b887f693650d32f300cd4dea62e8e67c651c47236378ca7135530064965388e67cf68c210720673530e46d5449be83503498d8e33e02589a6031ff8a79324ca8923aa60185c933e161e4a25c0b1b370a74655111a45fb0b570dcaf32d2a6f8625abc6e16c8c1ef40fc0c82021c92c1c82c7e0eb6225297a96004174e58818ff37ab6ae667783fa52080b7a685b9f19c04670b6a59fa30b066c108c156c9641550f0d))))
(br 120
(k 7 13 0xfc2f6941c012b99d58017f0042c013f210cc6e96017e858682ab81dcbf55e21a0a17ad210af5dcdcbd57251b170c405a78dd0b010d067068c43c40e5640c12a0fd2ce314d69013f02c74530e84ff1798788bd42d5c6e8fccc39770413381ee8821f77719c3507209fb780f303cf748707c834fd9c33310100dde3380833670b571b6b)
(br 180
(br 122
(k 6 9 0x1dc416f0cdde3d5728c0ce4c93467a1e12c460a17f58a0f95b172b6910d07830220182e23ba0468c0071d6c34fcccc433838ce0a3bb2c44010e5debc232c505bc088390439050f1f)
(br 117
(k 7 10 0x300c046e0b8782b880f93308d74374ba30cc96710a62208b78774b37a33101a0e5c8140d071dcdd2c1cb0e6e72a9a5d180e1543c110f43f9415c60c731987773050cb0d07112390d3311006662f64c143c0cd1b783788838bd874b371f)
(k 8 13 0x3742306820ef46b64b146b64b7d0e6023f8e4447ccc48bb80a162f4155449999260afa24ccc00c9828f81c99d1926e2498ee3d03410c9bd53c98de5d490e20a2d338550f51ea081c18660500d26823e4a1e0577d33a3124392d0dddd2c390f8e2fa0a1543c6e198d21cbb9572c44333ed181c6e5a407b9859de0c77310cdf52c2db2d5afa0f8aafb5e20a1a1dccc4b1685a415d8312c0f0e444cc7c16e8ccc73417d2517)))
(br 96
(k 8 13 0x3c546557b06e229a0b1d0222e2f4dc037742d3c22f6560160c3324c14640b82c5956178bb8e61fda4cf5f40f358b4cca08b9c88fa19a37b0f0d62202dee5c489f5ac023a0dc0d0588bd8222e56d21988b0f251161e004229a0043fda40f19330d00683cd5020a46d6659720d37304c16f230b995710ca0f7d0c9961a460a65832c8e283ce65c98ad81e3218bbc65e28c4472223c405df721a0e1ffc5cf2030041e07888af88ef00a02110d1fd059cb5b070fb01e9e207956e5de0713f4035b0d890566783ec2c04010f93337b21)
(br 90
(k 8 14 0xa671cc678717122225726838aa8e63f22f556c4143c344b038073f0e83e8c12b641c0d1cb62e90f05717b0ee7e07e5864f0b5707e25716746d3051f902ec43dac062a27ede017bad60b61bbaa29e0f602e1cff0c7b28de87b7377370779a9f89545bc731a6730b3ba8a79590e388b94b03b9bd833c64d4e216a2ca134340740a8c03737b0c4b925a44343791c0b5803e5de8731f8ce8e722ee3b81f616ef4f511121ce62588f4c039c5cc5312d187886533dc84a7ba33d103461c4fdc7105cbc5ffd16e6ee2e80bb99ec8c7b7105550f21)
(k 6 9 0x19e3a3fa37b0690d1dc845c03b884d0f10e8733fd0fd221e24346f60fe8dac4406a680f1a3170dda30d0b57)))))))
(br 140
(br 166
(br 180
(k 6 9 0x3ad58a81e61f0a8a49c2d00dd4510a9a8ba1ca5938fa852154881fa06b38faf829e53387a1612dd40c1b8fd82ace6a3a035bb358ac883986a683cd60b7123933271f03c03274baf)
(k 8 11 0x6719e842b350af3393d081843aba587d3406a932b2f30fd15f4c4ba109d9c2c50d286f717ad781e3a13b3c881e019985733274b09ab6019352c15c35a24eba522bcceb2110acd4060661b5e5f09d9d3401d7840c4b29cc743992b3878fb4812d759cd163270e23a577b06a3ad63a4a13397ad280faf17a81e3b220740b573100666272f54b1500b3f3b01a667b5f09c730faf0f66a3d938e8f83b67578740e939acd45797e84a169ab8195e24d2d5d3413979a7c3f350b2953))
(br 121
(k 6 10 0x20c0b650ea423a05ab8ce108165ea298165276092423e1082ca4759427c3a1652ae4e0882b6902d4d5c692840e9385908921493a9b28b8212b8a60b348bc1811084227e273171f0f)
(br 151
(k 8 12 0x510d83dc0d8ac1b2f55b15122362217c2ef63458c9c636b15e1748da82e03dd00617b5378ce4f422aa6106f64b8ae5817abd8f643063d9492214e9c5f755b15b500f7193b0b62acede19c54524e160d32b0b0f70fc5613416b6a52913415a686ff1e87d83fa56179652938ab480a958b8fa630b79687154d00d0fb25caf2c3f0c41ee291f94bc38524e16a6ae0033d4d0f6847b288587c841e89ad23a1e9a684835292e4251b48594810bd8587b8059493829d124484211076b52290b7b5365)
(k 8 13 0x440ae9908750f739a982bcfc6242b46736909c070d8184414939ac2aea01dec630742c9d946b3187a1709d34543289c9ff06319885e6d9290ea660e938a85ab83a8fc86c9fe13c8c183a8e97981ee6739c898c7c2718ebdf4074bf475af8715c0f7af0f506ccc543c0b0a6691703315bb0b571a642318ea2aa60389d5ed21e569601835b180327154b572441f6309c96398f8a878170549d2c13c880e274b04f463e1ed21384e8157067271f07b878886f01a484b53276539))))
(br 134
(br 166
(k 7 13 0x4f9495c1b8597d5e420147d4be2f52d5c37af1b15fce292bc6c57f38af53290394baf1b250f00a028e8331d1f5322c3dc57016328b1de7df19c1d019672101474c54c16c587b83742c754c5795cf89642522847cb5310963e5680b0f10b4bb3fba620f71f50a4ce8b0ba623759c7c1ee163a1cd78163d02e257aae364e0224262294085232c9c7c5ea9c08e83ebe577b)
(br 152
(k 7 13 0x463608e0c9e32526498781fa1382a78ea5a98ea8101e1b251389e7a27a9a4c740154d945c1a6ac7a2a119c42bceaeba138ae060cc4eae96126ba2757ab02e1e02f9c36ae0a7229832da96908c615b9682da058cd580b0db1904188a969280f70b06e96c1859d8740b1046d5d2c0eb886c0db8f38570b0f70169606ce5040d87295735371830537)
(k 8 13 0x9c01ef16d21e7392636160564d047103c4f0631738e20b9181fd1989c1ed2158f46c2c5574188885d8b271a53e9a0d84402b8b48b8820f70ab152b05a2a7a411b0b3700c1e136c4411e87b4811b102c560f690f701607ce0a8162b00cf5741386e27018a9e8ad2c088aa08d9cab8757b0841e1d5ec3e3a4e0a684290f3904a2e0860c0b908fbd90602c67211d1f275d0418a43e4216a12507c2129273765)))
(br 139
(br 166
(k 6 8 0x108351f1b02c12c0c6ce49ce71a45207f3b58291f196019c94a593b2875150822a160b77a824a9ba6826b6a0831988d867509c8b23b0b294b2757)
(br 158
(k 5 10 0x6a27020818db585099e0ccc4fa29c31b4b032739)
(br 154
(k 5 7 0x32ca49c0bbb81e1fe71221f330b20b294b27392843a26929ce02e54a5ac495137)
(k 8 11 0x1ad22e0f03dc2c2709d64248a86331270b0a40f5150f0574e2317530d22e3486c2c6b08c554d0413a9817893184e06d20a644b48b95836631122e2ca6cb606524e964b836660f542964e8272023ca871505195694d02aa607a87296d22e0af2c490a436570e166e03c8314b58524e1482e031b1553016361c5ac12c6e141b2315534106c1040c6c442904f22411b0b03c7601dac07151381a99c8770770583537384ada8594b580b1b51036a201af444cb5aaf54c417712a0f5b50b1537a9))))
(br 145
(br 188
(k 7 10 0x106172601eee70b930823606720a49d74110d83606210f6a6065ee0c2cdc2c8f82494c084e3e72249ec688841e524eba09a1edd42c860c7b1f2cc9a526eca3b8c403ae9079c1ee3b85d1b310dcba41e71047e6c0094cd23e1062c3269e78102c0b531ac39c2e4ea4e405a98a6fe2209fab9c07693783df)
(br 195
(k 7 11 0x58d629a109a3d859b974841ac7c0482059cf78e74085893b11ac4ea6823d8299b275d0773514484ac7b14c0c440ffd38f6538311736046c44f15c9feb660c548b3d87b859bd482a42cdc822a2e83283ce176fe6dd5906f763d90858f96a630f642531f1764641e78100b5b531c816908b641a905441bb106a4ff407fd4ea41521d90b3783df)
(k 7 11 0x842cdc124d41673de02e4c499442c250f410447b210b4197b0b37a904e259302c92722b6ccbb1fea42d210b37df1ac29a101f593690f0166e421261672058ac27358d8ba423ea009445d27105acbd7bc05eeee372601ba70b1fd0360d8fa8bd42e4c2f503390c10b930fe8192f5275d01b271103dca517b8955d2f5150b37a967)))
(br 160
(k 7 11 0xb9989c14f0f2c2b0ae9cea660e4540a750f17a53817860aa7be538ac720161a560a2e0cc0bcb891c4930b7522c92284661726724e9603cbf4df0b828690c8a8a4cc6f805b49d04106adb4960def8738ae9c53349ca58b80f703dd072c0521f72a32490a41b152b87041ab6d06331394b270b37)
(k 7 12 0x751503163532714c530f09dd504273925d6a20bb8752108395b50b5105f74ecb17017634b27370460a028e80a2e0bd5d41941a9a084e031a75319054963a8463ae9c08fb48e816050191f2134baaf8080a298a13ba685a58954085107bcac18583b85c1a69d84282e0d041b511d13450d38773f4d4b1700d9abab68c651955f37df)))))))
(br 146
(br 180
(br 167
(k 8 11 0x156f4035e949ace7050d6358a82149a30f10a40aaa1a82a520500a055fd48cd420919cb5b49786b310666218b88e68c4969174122363852e212f261e22649c92d2722a148f616939887217918aaa8884608dc4990124692118b4c68c2d118a878849230fc49232f12c90a4b8b65e466a27d86ba0cc152feb4891b8b497a1243f7bd5d712c85a18860147c5221846525f29f990349a9548c7c5529210466a110b50cd61a949886b14cbf384ecb06246861688dac67291501)
(br 166
(k 8 13 0x1899843cf960aa7e42e729021057113e08cd4872c3e834d4560a3e0d4aa6252f608482198f957cf9638b9c1cd099c7c149c1b43c5041a9789cdc433939169727d86d2564b823692f91ce7c6721351f1480f3149a989ca310bcd9f9d0c0d5b4423e0c8b44e6227b83c49713de84bcf9dace50b4c45d6709c31433fb0320887356df24e26831e3434f319cac67508ce314301e6ce0fb98909ae5835313050e09672907c0f391189ce276709a7ee1987e5ce9e65c98f5fa2135a16b15)
(br 176
(k 7 12 0x370bc840b29518a3149b94629577b15c2f0503f3717c1d1939da2f1a416ae2127c01cb80792ffa3265c6e5eab85d192e5745b14570b29150d3e515d2f473e2145b2f918971fa7b8571fb6926c40d4c9dada4930c7e43b7f90b9b8be8be15ec42967714f92e2f85156907eed4bb39cd620197a92be0fd240aee8a415a397350b43)
(br 173
(k 7 11 0x5511a70a4dc5ed18dc374d15092125d124a40a0855444b1249bbd871150427e389b8552111a30639bc7a82f7d0fb7cb6838ca8f90b9c149c139e8273d05ab8c5952f6b0f409adadf24e135b6c5a4d312e92d21a6c70c8c411983997ad9648c518788f4189384692d2e33e249cf220e38e92d273ac423493d3f1637a249637a7a1fa9c4958deb885f5a7590b43)
(k 7 11 0x18855ac358a8a72f90b527449c6b1ac55150549cbe437892eded6920619833310a93876e4d187e520a889b8696b04e5f215112f1fcbea1e84813b6b082f459c33db11509ab1ac9f0a5a43fde8bcf4564c2710cfc27e4cfdef455a70b574d)))))
(br 176
(br 108
(k 8 14 0xb0d3bc24b9e0c351566b7a4d4ad28580061fbca57c3711daaf8a0b0def7a79268e53f13940fd05979adcaa88ad880b24bd811e52ba5c118b15f14162aa60021a2e11a194405a187e0b7b2897c80b439909a1a510dcdef61f82d0d24e525cae3f22bd88af162b8582f357c509f6e5254bcc3f41f9d30ae9a134fc4b72b62a22ad23d82ae23d8717b7315403bb16c51cc2fab14af65186857742c178d2014d0d2b50e05804350c1be0e7dc834f106b7a27ebbc6b866fa57b3f3bcef36c067dc3980d280fd5fd155121)
(k 8 12 0x1cdec058286811d1c09478a2feb6c28f7b386811d6a18161a2041a46f64886a16a2e642028442709c140b1119caa02e06c419c3b983991bea44350da44f82e8d622185523015c5edcc7bc50c5cb1ce94cc7d050d211f0dc0b1e54694395ff4e50fd9f2882d0c058fc807e85a7d584419d0c7e5a407e8fcb74847102e941ec24473e5085e5d8868a106e57b1a5ab51e28a8230d01a2a27ab0950b38938280fd0581703623f1b646710d43e7))
(br 160
(k 8 15 0xb1ecd69a1ac2d462e0584d08bdd198827658884e1e44e5511cb21823b3ba29444ab1ed0c974f9888862d82444c77434abc513c1e878888621a28537154c358866bd3b32acd635a9a684d178919fc4104c587e25d6587e25dd93111b11500789ff47a9a222a09a222a126f415950b849314d0b054172f2253405a46b058926b02c9f61a162061ea0719824553457d97993edb22ea6520a82fa60a4554c6b0fc520861bbad19fb305ea86294d0aa1a6b0bd50c522e1613e161a059484e433f01e7)
(br 166
(br 192
(k 8 12 0x19c6b285ec3d9a95774c433028237b19650d2dc998160ba214af7725518405191166a557b8f1dd0d035330d1567d353c955edcc358c89a0b08c0b0ff0d6fe21182e94677434219888b4d05869ff3835cb358195b4a8d77405d58620c93ef743a24594a326994a1adcd08c5ef743454c731c3ec61c9a9d16f23daa81aa8e18c70fb3cc5978aa7187d81f6358b00ce6fe0d6acfd3433956942a1ba1a028dc64d4a555ab0b29)
(k 6 11 0x5c5fb61a0a11b581ae253fba0b8fc86d092e17c89b127e52178b2d6138d6ac3517cb8d6044c43f21ac5a1156900587f866953e358fc86819a1c145c0527186b20b433fe7))
(k 8 12 0xb304db10de7a10297bb10510d83144a774275881fc19397828e79788527a338a4a38e6f664212f1772710735616018ab1ff6e859881a1567227d98d88ab486b01a6b3fda3312c40bee87ff0fecfdd3fc4ff3dd1311553019d19383fda3349545cc417c925ec860a50d556917293f059310f122e8c14e199f162a1441a8183144a7bc17f1859623daa80a869166931270a22a0fd04f07df620a8a5571c3dde94e174a70ccc0d16c7b5d3127144bde6cc732c83f5eaae78148a978955e42f45e465e21e4cc492a84819ee9893bf8aa693fc7172111)))))
(br 140
(br 166
(k 8 12 0x3c149c19dd926179122fb60a1a0bb59426719cbe4570bcc82e5731291bdc3f6172f81fa55d8a59c14aec255c55a403c1405273597833c4828b84e6b01ace54a86269417992900a4e3d8164eae0149c056b2f00605353c89c5cc44586b6f733b48d63e092f06a062e1344e12ae2aa6138620c8b44e2a3ea368557c510f8355109c7db427311ac5d9acd6441ce74ce6a122a5e00656279909cc435c88526b0915171b)
(k 8 12 0x31541f693c510a82a165e04909152f391441ee288d85b2b15068b197939ac59f68925e2aa61442abe0f48335ed2f8d8a21692e562a149397859b8e62f1a45c348b87b8d23490c18a35f00ad22e0d82cbb054fc40f7338282ae6a607ba8c6b3f103dd477203dcce1a19e549c1402aec35cda4bc7c3e9e83ec65d8a87abb20dac1f0569390f016690f714c4969292c401dda994613654a576d22a05f2b144bd43dc2c3f07a169a1485204d58a95b48558a959560142d56fe634e38d6153d4d533757))
(br 134
(br 160
(k 7 11 0xf03cf40f2b5d167d21582304f485b983ff2325c2c3d0465bd8dc079e93e56ba0ac2f10f2341b1032678110c3c4f848080d3f4104e7e0d0fc3f4d0085ea22626e1ee698dfd30fc2f50d0b02d621ebbce1ec4e518a83117010928c0a6e319c5061ec4e7a0b9f84e02626ff387fe27c1746562aba41897a315411b)
(br 166
(k 7 10 0x6c1e08c850c22c3dc5242148146c9c659b8a507b90a183606f2c7c0df48343dc2129272f50141e03815ec2aca4850d7c0d8843c7487cc737192f8f1629214303e29210a409051b272f006cf87bb9c0171c119f0d014524ea67e0a69c2309d84ba1484c7a98ecf1f9008a191e383f1117e79a23f9f1f210140513cc85268a7c44c5ce268bb1f5d211b17)
(k 7 12 0x2f17434a0cbddda2f390f01f065f7b00f72b090425e0a424ac1486c243cfc0bcac1e52124bc6ce49c635a86c1ee0f01f8594cdecc9e1c87829ec814dc9e1c87f6c1811a9878dc01c5a6e0511395f0d202a98781b5327c3f1b036a634884699f0d9f8f89f53155d1a41fcfa9996051b391117df)))
(br 145
(br 164
(br 181
(k 7 11 0x816820fc80b41a70a65cb111e906e7688b186c410660495670f707262212900eb69b77f3938820d879873b6a10a5ce6ed60dc3dc0d457de6e4206a6e41ef104046d442087a8417ff589e802059e8fa89b411f9002125d09b533d06d16510587aa0876a9d29bd389b8b0843720d88583ee41019709a0322c9d4c2087a8b95d209e84e0337b109a034f3106c439271b1115)
(br 125
(k 5 7 0x144720b4b61606c4256a216bd9b81b513a41b85d88163942a985ee431b1541)
(k 8 13 0x138e9110d8aa980549c454c208a8d9c82a14944ad018a8d9b8536e86c0c779a8e6acac3d90d74721441086c542d3dde5615857de0e67c2ca7530f036066b17472377b21888a2018a84f9580d9e81a98aa085886c2c860d818a9ed747b10454e41b06c2c210da89ac1a8d80656f66fdb061f9ac1b5103dc1c938d8b13d1c8dc562a220362a561388b00c6cf455740f70ac54dce708f527a71b390b04ee70acf88b0b15934848b04f3f4e108122a6a3639c1ee4e6b2f50167)))
(k 7 13 0x148e43c288e4a4ac06a42110a40dec351c93958a32b2e9ce8b2c40ce43c249581e1c95d8b9c6da8cac87b60c290fa8525603f96421100472521e51044008e6af2d460027e12092bf601093929270e70f3900b5b390a0f8a40472159b84229515f027358d8295c87eb3c22420239c524e084a544ac7394836221043e36d62e8670d1f210f2f))
(br 160
(k 7 13 0x2b4305216619122e3208c5c018082d441987b89fa528610c07560a40e54462a56120bc3ce608caec4127a4994492434a215692936c05d49cc010d9f10db6b3690f70cb2f0be737c296b0466622e9c12230f515534113fce73f49cfbe06692360cc2f9c07b480416521a0782d9a3881ea1666248d28b05803679f2b0901e29905bde7c1b3ff06c1efa0123155d)
(k 7 9 0xe79f4139d741b0102c73cfa082b1b5d06c07a49f00401911b5105e534105c5e121790c5ea98bae80117848014317a082e8b10c1f06bb3e0045e12178562eba362a2a40b97e7d9e1ea65ddf))))))))))
(br 159
(br 120
(br 146
(br 127
(br 180
(k 8 14 0x6e1be180146bf9f88330ff3d85656d98c9310119000b88c8717b595d1c8151937cbab0cc0180ae867011744c8447964043f23e14bc33809b8b238c040ce6ac01e49fc19a557d45e3912a8fe518aec696a0ad081e60a87cb387d078e49162e878bf988083f39235745e267a4a4a85b072355a82da2f897d45e39336b0dcba1672abb320e2da6e1923f72a2492aeaca1837a70da2ff2f1c4016d37ab0ef8dc30b3c353c69c4be5400655c409406559ca7333905)
(br 176
(k 7 10 0xbcbb2a7115a19dc9c434810fc1987ec69c4372c8442a06c4813f31c6a5901dc43459033122f95a509ea6a058bcbb2a592d5c496ac45ca8c78b6d1986605caa783f7159431c4711c72e240c9a964304fc435c6ac77acc8b064da1f67e20ca2cbf0c0d22ee40d71899505)
(br 160
(k 6 9 0x788020f6cc9b6222414d73f422c91a4a6b064174c4d46a982543fd9c6731dd1662f1951e9c74418c194c310f13f0b)
(k 8 12 0x670d058671ff19c367c06b380621ac992160681d9356621e22e819072f14f1a2f0505eb4e4919ce2b52f102f24671986a18980bb319cd31882fe87e85ee8686201792624a86b39f80e198f010710d9707fd2e3101ff1f36781b12341f74bb8c78ce7119ce3922e59c661a468941cfc4c84b323e343f1aed47d0e55a0398d28680074a4a31dd0b00c0360d587271050d9f00e039f9892a33d683f33313886a3c84040e3a21a1f434fc843900cfeba018ba327a2e90928190f8681b1e0a428e40e43fc3463a2b16b13a1))))
(br 117
(br 160
(k 7 13 0x2a826a9d679a66190a41cc4198b21cba070aa360ae201cb30527c996cb32785c86ba4619c285fd014072f54faa9a6521981d4eb32798ee84faa868c744830a407310f1299f85d178988b3a614a1a7105551b0b)
(br 166
(br 180
(k 6 10 0x228380b0fdc6afe0f8210f345d1ff046428485fc354507cf05933cd00d9b7f2c8395625193f056660980ac3a79d09541c0c4308684071fb8326a626e039330da103b0d975505)
(k 8 12 0x16a29031a51fc2f41cc6767c028b82cc102cf8fc8689fdd0fcda85c86cfc7d084613c7c1c313880a1600a1feb90b1548c5ccf866285fc160f4a63ba1a01331077f0162c050b290cfab01a290e334d0cc4e3c844f83c56416035644c2ad649a1a0b02c074d0f104f70da12110c3321137f0b53fb0301d641483cd8330d1482d38560ca683102878858030d1261a3fe018788333b2113c93f))
(k 7 11 0x11868a40596774c53c2326ace844ba192e30c17623fe9e034845217b80cba867e0c4070db100ed47e0c80c033f1479753e844c428184a293f2d53e0280b8646850ab3f10fd2ac0c4997654142d3c60919c44a9182a150c85389b958250308b9e052aab27e0e1f88a0632228fc5ab881a1471054301e22a2d5f4e5153d08a06a1ef371b)))
(br 115
(k 8 12 0x8d5408c35542d5c08e5cfd4660fc8416cb8dc389b03918725ac953868082f11493e1a5e14858fc8f1489e38a34172e1a068cc599fc979f8989f0b571160b22c17036232604fc011542c265202ec5b600b38164b9f8986958b30e3cafa7a4394e97e521c660ae565d9c599165ec42c8729d2ece020be9c7f14e8e3d23888c662f0d97131b432c423098040fc8088d10ac697be840b570d15a82331688a1a97918168d11a5e1062e4eb4431791ca92e099787a0ce1f20d359701391b6b)
(k 8 13 0xd60e191ac86118e45c94292d42b09948b1e5099546c941f314825031b2d4379a5a8e252321601c3f809290801070130dbf808c948b8022b09ec9324fc4c0b5700ff5538818e29e11ac9596602d1ab69599124bf4158b7243d05a48185997fb896646b2379a86ba1bc9422827a29a95da95600dbc5701999280637451b150fc019f89816ae22806450953cd4e256168bf46f16cc82dc9451b4301f896c4ed684ae21846de07dcb4466d071b403b5331b6b85))))
(br 134
(br 121
(br 160
(k 8 12 0x3259cb01c4a8ca7e8065fa1e078d74f8c9be0f07d307d53e1627f4c4f98859be3606d3f43cf68c1197e9be65bd83816a31ec711197ee58c817e8ce580e9e4b5624c648584cecc902d240c08f5c5b2e11a4b2567350c0f8ccb343fb07c6648c0f88683e24a0e0bc6c230f15bb1ec0b0f46c711c77c0b0d8f8e5e18161b37c8b1f1cb04c560f88d81fb8988597fb0d0b3f59737c32e5d66461a5e06817be15bda781927e1bae3256b38599f869183613710f05)
(k 8 13 0x468cf7e3d9ae0535c0affa47bf8868d7ed2d44c943c25cfd484364310d073fb703f450439621cfd14659efc0fd9f350c02914fc3fa28146c19028174e06c640efe422e00e050fdb889832042e24a0e07a828b80f6e2181a0ace1e023380e238f10d7635e3c464b6a4b82d191181f7417cb80b971f905e0e23dd0d007dd08c7dcbe3c25116b44e8fb8588c43d7b52119c02b380816d74f0d10d052f1b0148b23014e403f680a5e135beb878f885a35c46320fd8380bf75c34650203e8ce23f60a5e00aa61b2f0913882a9878b8461911a160f07b7df))
(br 115
(k 7 10 0x1be5a6f87c40f8b39cc08a608c3c7c41b01a461fde6f87c4dc07f787c4e437484345b90a1c1911869f81f13108c346cd73adc4b7230359c3c064404c343c11a18192d118b8082e191a61a46ae2b80f5a039c82f6d0685e5707d703c0d2f231f18f)
(k 7 13 0xf8a281159efc041b118f8b7c7c0f887b801bf67149b8c8ae148f884da3df0ae9adf0bc7c69407e8a2e02178f885fbe3e0bcae3e221c4a020d8847c45e3c1f5c01f1d74519912fc08a2e0fae4b1e019013f08a4a0095e6e36fc0df780410a986f7c31c76b24214ad4ac363e3ae6e5a03e11c7a1e682d279bd143e37c78c83e2df16e099b36e1a7e1b0110e022783c4ca3578f077b)))
(br 133
(br 162
(br 121
(k 7 11 0x52419900bfd3d5c36648c41118284111856ec290be72a82230525054835bcc88141a08549412c0adc8f341e47ecbcad00c944c25058545e01170bc1eae0e4e9539a07aa644e3284acb6df2dca14515c1452b21a1285f522b84ca400869121fb25059519)
(br 151
(k 6 9 0x15027df8fd89734b4570becbc1c590bfd342f1421d90acc488b29a871d372c54a08a6fc54e690e910b2422b813b2d19)
(br 116
(k 7 9 0xa953324050da115c2503414bc3f407b9795cf4038310d568283621152f20fd82d09297f78290f4564a18a8414bc22f185e422e0cc14872957012fc8500c8a0e03803539eb8d0416b441aff84119b688c85b51428a2f079d2513)
(k 8 13 0x1e66057ba2df768434a1b505a32a1a900f73d2f5b87a28a1192841180a3f107c99d0ee8683c064407e959df420021ee422dc3dcacb94885e2a19dbd09436a05d6f4263ba038142dc3684ac0295805bda11021ee77adcc484bf441f882eb6020980a02720f494d63bc7a3ead1052f1b0efa107b9781986d0db93ed113fcf4b91c9178c4c3c7c2b08b92ed77d082602cbc251709d09481e69efdc0b508fa9da3d0982ced50f7c497d483f105d6c0413009c83b1fb0bd0fdef00a6a3b3d1f50f454bc6c22a0fb401779527a5e4f94e033d29c7245e3130f41))))
(br 158
(br 122
(k 6 9 0x5a52839b80be559c140d9789b45178c9180f670981e0fd8d97838f813a90e319130f11425670b326391307ec07ee544a0a191f52f1b41)
(br 137
(k 6 8 0x2d44a008dcbb9a158024987857467a2e83b2d13b96ce6e4204c028233ae8ce6f520098e098ecd53c130f4519)
(k 8 14 0xba39768159147d47c0067b0a658cada550405014bdce59c4503dcce833d22c1bdd1e6f48fa90a1411fbc480a28504647cc031b3d0f117aa90ff6d837ab4c6644f40f7338fcf832452e81ee671f20e3c84bc1f08a6a391745ee06c9f30f19d193d410bfd825ac1c78980a00b38bc050ca0e8422978d8010326a5e3e1326f19c73700a5f1e420bc94178f8ceba8f211db263923c8319d7b173e419063e6639662c84365e0a7681647e7d9c1eed32f066dd143c34b1032255e9ba0a5e361786e065743e8f2f4f21072ed17928722f050fdf)))
(br 152
(k 8 13 0x11eb247c685b9bc691e8b0c883065f5220a3c155bae8783e8315c3b3d7d17420c163c3e5e1341c5a6f460bc7c822a361d916548d9795c3311906827a07b943f310bcaf5258aa41fb87e563521e7a05e57b16f72c7940c97d487ec88764f02799fc09d9da7b1a2d420e7d4f68191fb2c838971f93a516193f0d0824f31fb13ccb46cbc27eae80ff338f57a3036761701b0fdb54b83cbcae2aa613f8c198d113da3b0ee4c0f1d906198d2f4101c0f20cbc14e458c68051fb11a42a9192f066dcd306e8c71a9575d0b)
(br 160
(k 7 10 0x78a7c35a79a9868867e01f6321603c42d4205b86a119536ba90b4861ac6b53194d091192dbf37083130f14c29011710e360789a1afe3c0c9424a520584fbb15032059f24cbf4943c050a871052517334549684ff45e583d54652337e08b235903616133bcd1cb2e0f05435d)
(k 8 13 0x7a0b177b60c0581fe1f5019167007bc8a99e807ba79c8858199f01d3cc04bc4eb893b0627704b5838f08a196f13a8f13d2743d60d044c00c780eba1da22878989f0f0107edb21682098462d018f1768a005c409c793ee34e0aba4a2e0064fcd02ae99ab70159c044281e0b1e1080d744d0c250dcbb9a0de8b22169060c0b036ba41016720c1aa7a9dbc539243c9eba26337e00837531c47216284642e032207e81fb530111336670b3b49f768329fa5885e3db1e38624cd473b6b313416b)))))
(br 137
(br 127
(k 8 13 0x670f8086f9b459df1a2a59c3d0f8ab8085b0fb136163f89ad005c504132bc793633a2eb467312a402e26e0168d2b4104c2e3f9055c042b9f8af1b1e663891e013881631005c53e43ec15e44045715804e2828f89166018b19cc4017137190cf32208827f60fd9c825fa0ae9e79670ff08ba91519845aba183e21b07aff1752cf332a0e352261fc9e821557250018f2a59cc406d9ea4295771195d)
(br 99
(k 8 14 0x6f2792adf19ea40c7f0193d5d740f9bed94126dbe2263d5cfcceb43716857010a33f578f330161f93c4ea43e2338080fd643c53e53a30092a549f898ce2d0b575d31027898f604dbc134fef5ed19c269e25393c6e0a808dd483d250c1138fa313c4cb278dd492a52aebae2449369fa0980449a0a3d5ccc005fc0159006ffe24c104cae66b60995e4c09e0a2a788f0ef899b41a96f23)
(k 7 11 0x6f004b5ef8d02b22c6998ef831964f41572d5ec0a99e34b4dc940e36f6a15370779d915371a6e5a04345008f9042c458d33021a7a0ad84fc130644811be9f36828a4609804576f98a2ca7598b733338b4c44f054b733338187f85883d919e5468ca883b3de1e815a921caab8155703fedf7e3418ab90633a7882ff671ba9715dcd)))
(br 143
(br 162
(k 7 11 0x47a193c118681e821184e3c53899c828cf0f046563e0b6564504caf2646822b8b523138f04ce4cc028ae2b5a0ce1599951281ee4132dc261e1bdd7d47fe9f57054570992a791826720984ac19d81faa1b706c4d3c1ff0a12b0d9f344362995570b5d)
(br 160
(k 7 10 0x1ac463585e875a08919ad0b13f4535b3064c8ccc2187a8159323851575a852accc13238f09fa30f0ac2e11878a8b2458783f7a30a8def846128462a1e5b89423151700ff1f30562c3ca308c546f7d4c230592571118781d92b88064607883eccb19e09fa18985ea1b14c172f51ff335be1181c824a07991752158d8a9ba0f0d86cf80720ef8822943094299915950b5d)
(k 7 10 0x54cc720b846871e04c2e6602fad054289a183785cd9368385154107e031314c160982f450185928b89e0d84a5e20c95bc0c29e790682116a79e061e2a0bcec06149f88b9f22c5ea761b0b435d08b5d2f0ba5e361784523334296eba1e146ba2e4f089a318998628b38aea14bd4c01e0a5e3e41819ad428ccbd0407db80e052f5d0bdf)))
(br 158
(k 7 10 0x413d1cc2823195d085210f0d05b411b8230339856b09446a14dc642a457da6e0e0b20e195d130dc5d1b8cdb83f36f6019ad410332a595d0b0ad1902f1fbad6d411044a208381fe32bb1a208ad1907ac7c284a853d8fe59073927)
(k 8 12 0x1b85b16db271451900117198f064a6b7377b0f6b9178e22e67011ecdc008bc780790e9c9e4a11b5841928669c66231541851ec8f1bb683c838652a2d9365eda828f0bcde9c29a0a3c72377f270b90fd855fc5c7927bd8e212a161fe0185dc4545b47b640397d96dc5ec6401e0371191300f0bb88cd38163889a79280e066559c710ec072a26019e44a988c70b97d96e7f6e2334e0cadc19177f275d)))))))
(br 114
(br 140
(br 162
(br 161
(k 5 7 0x54848d20a027ae0e769dac62f8bcf45f17b49021f13050f)
(br 106
(k 7 13 0x14e2f72189a4a05a44340f298ac7e41f90f8a475c88689e0142d5c1f5a0432b0fd9109e560f3d05e560f6900aae17aa5cbc2cbfc1a41fa4a563482f253d0f4f18913c1e5300b254f17d0cac3d2f490ac0142cad5c530bf22d22f9e8783d25c2c5169052f6d02b4f078be6c855703b4ad3c0f6943cd0c82b4fbb5f15)
(k 8 12 0x39afa142504cc65fe0a00315975f02abe4089a78735f428da2ff052f0153d5f0f03d1dcda0cbb0289a790c0a43ec2fae08c842628b68297885254171c49b8c3f5644301f7ae5202cd3121305350675602815e317f99c480d051275c8eed5c24ac4b9793c150144c3c970853c35c0bba4202cb978052f0157c3e440b60c8409f19c6429e144d7dd210165cbc2f1a43f73d130f0945)))
(br 174
(k 8 14 0xf05811ec7b3f1da1f814d5ee345e014d4129eaa4b43c1b0057d512113c7fc2d3f00a1a02b5cd46f791ae4a01bd9687a28a24f003bb152880a1566b9206f6ae5612158210687ec08563fe179f87906828e402bca2878f8364143c2ccf8fc4206577b01402a63a732fa425ed0a08deca20afa1b6d35185028077e0195c6f4680f24037f00eb665a54269dec64d4078350f55185032661f8c2060f7e0c8326600d6cd919070fced8d0fc3ca707bb49aae1e8de6a0612f6921793c27abd81c66052497e9ebb032be1)
(br 172
(br 198
(k 8 13 0x50f500a4af202868052f0d4b22e0c8157c3d10dedae0469ea6a11ac8ae2f9505092b005190fb05cacd702bc8056b8b8bcd435158657c03815e4323e3d99cd92f70d45a5e6b8def62e128a1ec2dd7092443e07d221a6a024bca6560a72073ae214bcf4945f5fd18852f047ae2e0aafa28055157f3422ec97e150c224bfc2fc8b6a894636a664434d905ce45717ca9282a08675b838a26c92c29da15922336e124246ca5424655dec0cbd8ce572505e1)
(k 8 11 0x3a6dcac3e054f5041ec64576fc2418d83d2b0f82bb7e121025028f98b2058b4113c405eb0f43f73d9a8482e02af8f9587a2b0063208d7cae446b8c8f8352f71785cbe828a10d7abe17d049e635451b0b05c7202a0845d72b8d7172b882be1e22a0be547f125be4d40539631c3a60728a12e14f311646dc251041447987e506a47f17e5d142c9110454056bdb84520cb8f74e20a497b9c21285507b41b2292e49252f3d53))
(br 160
(br 186
(k 6 9 0x286d05370059d0b412ec07ddd9526e06b65042c5f4d1501419c4dd85d858685505c22e34956bd4902a322b02a1293c2386340b34924ac016921252054d377b)
(k 8 11 0x2b3d80a9fe9581807e8a9d36e56860adec70c680d288495a197a8fe6014fdcf66a08cfdeec1f923cc61458fc978bbeb2b410f77a2f854f75220a19b8fe628892f66a248033302c4dd81715dd976172505c2ff36978059d2b0d0154504050b50c5f02a892e10c2525ecdcbd42c20d9843371ef86344d0b8052ff01f9432f3a5135b45f152f1ec5a028d57b7f39535daa02a69a9aabe6e1601654168c814d42187d8157c19816ec2187d8640abe820af089a0150c758abdca9ae55bd844a7a8694414d4118b8660543bb092b69))
(k 8 12 0x31a84340a0cf56e562ddec2b5117c5f2b153702b36835bf082a823f983b1797fa0cf4b7419a8862fbb09e27848c8b514052f8be92214d52a25c557cac1535efcb77b1905bad9e8326b7e5bbd897a5158a969b82f97245b21bfcbd7e47e40cdf857aceb1482f8b2160c2e4a2280e6f7e5ea2886a2bed19cbf2e3682165b8547f0f6fe7e0bd3b78dd152f0b707bf17c19b77b3753)))))
(br 136
(br 166
(br 127
(k 7 11 0x643e0c80e0901422329e22e0a5b42112a0a1e3e05e1e653af98fc40c5503f642f950519810bc15b91568d13254ec0c29056a4551b1107c166c0bf43d4a21f884b692a03e04555104b68182f5a90a2aa36220faa9d16850bfd44a73906d32458e494511995056701c67d1067a41b34ca61b9706dfc6369872a491311557)
(k 8 14 0xc9a8175ba8958322a8648c9b1445c2ad681b553128b38030fb707bf03d44a43334019ab646546140ada4bc2613f4e22c734e4a1ea2e204ce321db68aa460a66c6ca54660431548421e2a8db387aa88280519e68aeb7057a4134f09042578f066090305c143c210863c5313c45eae913a92dc030289878079b1b35190a49f0221243024f8b80d9aa3da4159f572a6dc510567c72265608cc41884949a22b810468490c7803091b29cfe1e144c41e1f424a66c0f8113064a7378481ba518838b91e688dab8620fb7557b))
(br 164
(br 174
(k 8 12 0x1050c0f0acd3279a72e6aa20a064921e0990f511f4a0a187f95ff106745b6ce9a8c288a1911232460c836922b07bf214a21f50a9b2db057a4244f146be4191f50a9b61eb6fa40300f24037f2ddb74fda7680c63534f097d11aa708c0c2419e689f571f87a0612fa13e4c2309194913c3f032195bd8320c87b30b6864fe4178ce627e852554472bf23ea00fb3f33a3037329b6d4309d617497a867ed288d9ec9519090d34f9a91a7a399b0c618e9cd82b3fd18fb48d3d9d951527)
(br 186
(k 7 12 0xbc8511f69d24195efcd5fe138cc4611a79ce87b831ed5f4c11df9ec2f688249cff4065ee0c5e7b465f8922b0cbddb82f27092f64f9249c2404bd91b18273112a4e5b8119f9b7b090119b7b2315)
(k 7 11 0x9c758c4316f9224129e61e3220328b2726dee447a2a3d8ce4ec627989209c2427154f30f102a826fa4467154f33d1b124894f30ce4e09fb483227a3ddb86727632f51040f1910623fedf1031a2f3d1243c68c025249d8cdfb704f39b153b45776c88543c42b0ae0cf46c2160d04036ae9e61e3224385e3dc19e8748cc18f6ae1e34609e6c2ec609c7b4f1571ec31279b159fd3)))
(br 160
(br 117
(k 8 12 0x3c2301f4e4f09530140a4bc58c7fa122626e34468513ec24d102c646120df341f8781e3f5327c7e319788984be809a7025340905fe126646b6920a815d39f16e63090aa980504ca9a21506c52126a03c263da44791a7c7e26563184cda012d3220e188a938d23f08d0fbad04e145b230d23693f0d3f41feb7090f14c07ec8da12d2138f24c6e08c9a954fd091b19334078c424541872acb0fb8d29cd9cb4a848c8ab090261e8f0dc684f6126988383107028eb1b07a3c1b0d5da26b331092355)
(k 8 13 0x208ad0c311246f7c6ca4c550aa1e67f135a2a8488c12848553fad1708c324103c8d2448c6d577c14130b8824791a1831535b823490cb4efc291604832310497dc480e2ff0cd580723cb23212854d064cc4584812b600b175a2cdfc078a42413313f2fb89022365334cad5507e5fa7d3cc8b483fe27566c827b60a44e7415b4c895535b40700e627e038662c0b9fd023218c5cad7f4d838480f0ac20d83495819690f895cc5826a7e87d82621855a4be34071963f91fd964137f4fd408c8484e8c21e6aa0e15319527))
(k 8 12 0xd2272a8b71f3482702aa97a80280ef736aa627e18c5d071e0f6272ac6cd8aa2383147071e028d255154c66c015543e45531830bc5cfd4c18c445c014674edc5527d07da429780a4f84a145d4c67f680f50f97b8be0c1542432f61ac28aa0b6ed21e1381461268e4119d1713c1c9ec690a219397827611c8b817468127ee519f53cc9c3d349a8d29206212f6270c41557b66c106144fa69106413c784e1f2827a014327d3506ef685490649da403bd80e4e758461f2310555831b))))
(br 134
(br 160
(br 116
(k 6 9 0x3e28625092321c0913a123e20f2507d703212494b30bf5250c8c241fecaac220ef60246ca7424446469699124a0ff641fc492d581e1f1110727)
(br 151
(k 6 9 0x1b191b44a23422639abe0c4b40db3905b406c249551ab192709917f8485fea2310f5081ab26a88c662da0bfc242ff36a88ce07319505)
(k 8 12 0x9d9c1182f58d9da7497e405eb690f074ca82b397665a5414660410c341ea195f0861e1b0362226db50cbc9c14451933add256d21e0264c092f1b03c3686546042f52946c34fc15040bd53e2887c44c24641109c2725dec242c088f88c90b0993e22f63d89d8744c410c5e5eba6046865ea1f1110633e2097a8584e1d33e13190440b08eb9ec8c27443428cf8a25ea1b42656d293c4bd4344fa8803e4bd84826c2627e1684e826b89d840f881ba222bb08c3d9197b9a20bab1ec0b1f1a705091b01)))
(br 152
(k 7 11 0xfd852a0caf84f5f0c8b71107838320d83c8c145f1f1360d23011313f0446c1ef6128a2341c0783f0da496f3e220e4e078690f089180f2dd362246120a720bd444a614d7c4e0894c14341785c14235f0f05e4e0121b360530f90f6d830509c368fa82af8da08835b838048686c649c8320d6f2a0627e048d97addb414110410bdd0d19a8a7e1473441051b5f37)
(br 166
(br 180
(br 104
(k 6 9 0x1641c438421a3207d70d12ca8e68657c20862124a5a368a2220486e4247a87c4472c169b424a420afa8e42d370625a124a4e0350459910eb2ff0f501f1c92ff95044a225230905)
(k 8 12 0x8452cf81242dee0fc83f411210d67c04b7bcbb7a8037f0bc5a222972f5184271f1441a8201e4bae050a4213f156fea7030283e222f61226108ec28909785e0fc884ec2f07e442777fadee014d42702de80509169789ee6fd022f6088284852252d3b6f514404425ec4e5f20d4248403816f411274b8b805272f2f501a820449c53cb8cf0194814d4298d7b09139b0cd5143b0833220ca1c7c05335446d27415f))
(br 172
(k 7 10 0x179e8bfc62082e4a05949145ba065c154c2fe784ecf3f16e3207d747867a788b832be11db9d608c143cd9e44056b85c0193b5ca70567036dc248440c786c8389cfc07094675d8422f194c218fce985c94ba494f50420928c91e94938149fd87e4fc64a9e359e06f6204ce4bae0bcbdc9e1ce488d7ba7050913)
(br 196
(br 174
(k 6 10 0x1ecc4271923e1394e88798f6091ec4ec2012f6273fd07994a3c84b73789c6d94a0827fbd98848227b138120b02a20422180cfec5f34ff097b0a77b09051ec09191041ea0929270d)
(br 192
(k 6 10 0x1ec0574af612520586811c74f82d2f7539d8a73b9b0351e138fa788b8320f94af82d028524e6221d221e627b80a7f202a184e134a6fd0d6706107bf0c20e4e09fe120ef6339ae09190db7)
(k 8 13 0xfe0b88e881ff078bf82f2e14902f63f21638d34c7170a4632e148c69c1f148c5fc0ba68dfa163f21a18a04a51fe4c43140bf8858da2f9482788cc48675f909cbe52db021486f9a52789fc444c5446702c9abe6ddb8bf21f81014146949ccb3789d7c19b76d6fb38c29d2858fc867273357c2905014a5097b2f90b719d719d36192714aceb705032fe05e48d32f76e864457e2434bd41f18867310c7443cc40a78819811f2dc2767318717e403c8a7885f92788cc08462fcf76e0e52b398a884e13c08bb230c8badcd7138159c0fd285ea1f1107e4191fc95f0d9f)))
(br 192
(k 8 12 0x489804898fb87b0930a8cd80e1fb70c23e60fb8f8b38122f04e7b07011097b23b70120abf22c9d9f74d70484d8fb84918be230246544d711832120f87983d849190e1fdedc24665c190f612463ee07f6f6121184e17eb8cb0a8e89ae090245e5f230e909055f89d9f74345f13666afa8b084e6c838f8d74311b2ef65108cde2d170a20a2719e67e1a344c74a7f8a34ab93b7b9b00b2ead128a5050d0b9dd8fb3fb93b3849492e03f212f63ee4b8763ee4f1178f)
(k 6 8 0xe905670f9ae0597a84cc908cf8c82e1f107c44e3c44f49ba449b6042ca26b92ed1511306b326b8a3c697131b6b9816d1f129)))))
(br 162
(k 8 14 0x19d705f221f2dc86029798808b7a8494a285b8387f74592f8143404a987ca4dc370985c5f1e028bc1f4307c44051276d81372047c4c9b4142197d57ec7fe4c9b6f49c117b2075c24a420f747b6b9022217eecf9c7d822fe31e56005090b6b95802938266709391102909d706d3909052f137ae4192ece4e254da120a439440abe6e360148ca2204640fae5b84c0a1688f5c050170c17b938162c6397adf5cac24039ec2425148150911270ac2f531b6444cb3c0829c9ae2f08c07d7138f0f)
(k 8 12 0xa0a5040cf6bf022728f271323443a04fc537e0a4e49f8d21cfc9c3484ca544ac028454187e260612f60b5046f7e4686e689584882070fd9ce49c309b82b353d8564e122f99e44670997d05446c2dc128a8f110528f272f00a4fcac249c30a285256a26e42449246bc492409672f70e57c02a886d29272f09222b397b97c08c24144e04b6924bc6c6b8d23d2b09479083e9fbd83d9e8527e1281390d94184bd89e3cd31fb243964828441feda2827029d21bd7253d41130f)))))
(br 133
(br 162
(br 160
(k 7 11 0x290340a2919c70a486b2064460a0998c0fb0b293501a4608c3453137604434098c90cc72f88819a7bb61033920d5377423430338e59110374f7621d8c1acc9b42ca424040c8c481d10d8883109039326d19293704cbe8d30e3ea749424a41a4a424cc248487d48a7424948c0913a530e0b912017f224112f7925078f)
(br 180
(k 7 13 0x31108083b0a69cd14b8f4d404352f2b4051d929c89839130dd1e12a081e254c585c18854f44424be740f9785f5178f976c207a76176f717a8cb1556898480976035043e0a72084ecde6c0f5051e5e026820a073904a828503864de0c0c80866051f4780a82375f)
(br 172
(k 8 11 0x17ca600d7cac1e81809141104c2a4a0d4fde540bdd847ee4a5a248358f321a7014d1184f5bc45117feec4978178882a25230902682098f85e1309050828f1304e6c2f71784e0c1c09808468a44a543c9bce2584465e339e048e4a61cf690a2087b062480243023208c84816d052f2140a0343e56012451466dc208c8da2107e24157f1c1cf688a115bec02c38a6240c9205ee060245215f044424913e3)
(br 164
(k 6 10 0x44819e958480f1e09a0978490654c230c909782f9ea088c32238e0acdc24a9897351306446425e0927a134109413ad0911cf)
(br 192
(k 8 14 0x3ce78ec19c7d1398b3ba089ba1a293982204744059791611b7dd0d15b02520b4465ee6125601c47221f0eb4ecb93ed0f221f0d102dd0b5bd424a41184b9a28252f0bc2fd13102c29c8840bfe9d85ee85e2ecec2f44340b84b981685a9e2122e5f02c096381290100e620cbb70b36e77979fae3932d13b190d398832d2f949b80bde4cc950a09d87812d204cc40869023f9399291848cf17078f)
(k 7 12 0x32051f0029ee22c5f1205a488886bf10053dc7e401112153b9b0440a5e02e442abe01422321523ec7edf743407274be4ae603e7a2f8bf12139f38fb2ec010992bf8c780fcafcc82e5f4913a5e028957db401d69c64a511329))))))
(br 160
(k 8 12 0x8c36ec2c86a680b530d5a43c19e1c5d9186cf85a5d8689524bb151707f3950d21b764604c8d64950599f0d2305432a41602a69522e1a93e56860641b150b06a329a038b90d840ddd82c8284435345485a530e17c8bb239f0d0a8b8bb23014466a00d97592308c14ac292d430901054ca8c8326aa203806e3888ca689b0a424b50a866e0cc112309029690f252264a1e0cc1a664b4a42461070665d91848683484969461684998992d07056490923251700d2309438f)
(br 164
(br 112
(k 6 8 0x3c8396e36cd44c647219c043c8ac0486440727c42cf725421d96f5193702c6d27fc7eebd0b9f0d40bed2265c293f03f26a5fd31341)
(k 8 13 0xac1637a98482b0364227899e7cb424042f0bc2f913d0585e0230cbcbe3397e47e4070c99d3c424a78a645f33d2f4cf87a0be3fbc5f2459c048433ca4243c94c78815f927ca6379fbf493a52822651882164781e82260b48f790703fc134093c4cfb60f50901172508c92478dc3d4049b968028b4259c05c27d2124656047b416058d84a05c27a67c0f08d3e1b091341430ce331192867611bc130f411b8020789c783802fb4de0c1bce8376f595670451f503cdf12d9411319bf))
(k 8 14 0x2f10456831141a8482b38d83700b3815e8e38560c80eedb8053508a126c8290e338e5e420733e229082805672f70720a4513e56436e338cc4685114971983f58735211903f3e0d4248414bc22cae7c2b210e4011cb397b8ce1f0420245195f07b123cb686c22e187e42d159e4278c882464f40567a5fe320bfc65e47e7c094785644bc8f909781f3523de41eaf980e052241fd9193f74113250f01fcb64840584211b4ae442048464dc17a80a2b1a8db68221b0789a0a8812b384c1c1166c1a95c09d8221aa2b380f411319bf))))
(br 137
(br 152
(k 6 10 0x9c23ed064334110ced1427a341c0c43ff5ed485a34b4ecdc0389d051e234325a0c72d0e0da782d8d2f70737830cc3e1381f1a90737b7)
(br 164
(k 8 13 0x5a5bade68de324a8070cec8b85bcd1ec1edc0388cfd4279b03f507d91719e0f6e676101032662d80b9b099a8ce13950094c9c099a91645d6a34f43d5319c041c5b0ccde324a87ea6f27ad8391a080fc441c11a309e20e19011701fec8b4fd4899d070fd1a4e271e2659c07a8110bb918944ee6c33a88c99a197b0fc668113b9bd903306b703d5f53f98d4ee6d6c2c9b8d2d0169e1bc451a234f43797a86c7f27cf85f6c186a0ccab388d5bb70737)
(k 7 11 0x4c6c1e898791a04dfcc0f3d0771a6a825603f6e13334508c11a7a9a83eb2a09c272f53f01c072721b7010edb213ca85a078d09c4d914fcb4c4272dc1d44dc1b9386e0e3b4dc6c0ac020d8c4ddb4324e2dc0459189b83c58089d9b81d9b949589e0117a766e361608804208ca790c4f0ad1e220107231f1)))
(br 143
(br 162
(k 8 12 0x12ac2bb78aad840c012ac6f155b088c0c1c008488d0c8f0d91e469e308652a230a39a23435f01311a92a54c058690a3e2b88b05b0cbfe5451264261a46125628a14291088909570d85808360d889c8288f2508a2b8097d88f38c055eac248f22836570114c8a0895e3c08ab8ae36025e21051e2220a3d5c035d212ae038646619140bc6446c0544451121ff2fd0440957950153684abde95829890448402774c489295717c09571b010b1a4360baa4171b113933)
(br 152
(k 6 10 0x586808998686514572f823172f86a4957338f0e9910a8333f72484624c2d197a88952451cce9a92f50b0146606d3f2f2b998486654ab815a94f2323c2fa9855341)
(k 8 12 0x431303686510a808669212e73331502c1b015100a1204898460201466125fe86560de0f33f08998142a0140544640b3a5da0cc467616749d2173e058668511f489a19d27485a89364d998e90b02c4ca6be2a8227c04d3e1a468636a8828114308c5c08cbe5a54405cbee24030347fd7b56234a85998050d02c362ac46661221b09a8234306c2c1b5110d840b846860a4f83f2164f8172f969c333092b010466633409868499a1c78a939858024342a46662e02c296905513350a01a46123697828164d918c2290933434157)))
(br 164
(br 127
(k 7 10 0xf46c2ff9f1b54e26428254c1714609175309f0f11127c43de5f1e19c240798fc46467093f0ce1222368ad6f51904a08080606d16ce12722f99ca7d505eace22012da19671b10a4297c80c246d192f37)
(k 7 12 0x4f0ad4f1503704e4cbfd3d450734ad1908c510f50541f735478615137190111701791335a027d21e4a0d83fe90d89a882613f357c5506140dd3f3417098491e0771a6e6a322283ee1101797b035014784800848bc3800cf402019c848e913410f02405eca08b928b75285a44822a1c8331e0383ff8d428c9b88f1711a1118c2cec39138127c768d43fe6e421383097b2d))
(k 7 10 0x26f608829590882c043913270391bc1832bef60986e149cc1832be024e46ece4e360bef66e17dec269b8ce224e0242478e42716842049c8fab3821011caf90a044243d08ac9c89819250240a4250494b43c92c28396f301b41250e4a4f4421c8521b0911272f0f))))))))
(br 108
(br 162
(br 133
(br 125
(br 87
(k 6 11 0x73021b68719108c119131cdca2a02c21846dcbb91f009f1a3c76c04139d3ec7996b51160a47b87d4ec150047d40e3ec1bce2c5e0a65ad4ecb503a10579ec739462dbe3455d)
(k 8 13 0x193c8756b680079504348e641bb690e9f2057878f4d0bac84d1fb09bc6da8a2ebc826b6d685f6174a12840507965ce56d9543c344d1c9761e641c008dc20b08a84d0a3cb12c29f2061b93e56407b2c355a05637e54115990d41fb2b4fde545a230dc010ec15e3410b10c06561fc8490595a188f90bd7ccbdeb4d5853f346687c7ec0063c82009ca16ba1b322b5971220801878f4d13406378d69cb682843c49fc81fc99a1e240d5a1b7130e9a438f8d96114b872a3080f17c4cad6a08b28b02a7f23e607d48b0e0d035d19))
(br 160
(br 116
(k 6 9 0x14cbc46d878a1da4313d7d13adb43cc88719edb684ed0a798f409426744d87e331010c4460701eb41883c3b183d091a47a0269f8eb41789e8495f50622f19d89e32513)
(k 8 12 0x2b52a0d89098a1992484cb4124b61c2cdc8cc55cc9901de42f268df217c485e266a3202bca1fa06856843d718990ea106b5a2627434c4148918c3d1678dbd54262132d1420aee9a84a0d9a9eb984808992fdcc24614a8a6016b1909f9a4396d02321cd24011e9884969b84a988492a4a1907b4e8b092fa15530663dd3f431806642b299cc2b1654f94541e9665459a7134fb07a121882b0dbf99717ead092fb15a1302008ac947d42b004565f6159285627f1889155953a15d))
(br 167
(k 8 12 0x154790403392f59e8a24854ac249a5f4c6150264a33c843b678985425141a89854ac33c763f62d198481509e783814e684229e41c79cd028351b1a4c41154a481597dae8a85a1e40fdc71fb5d0aa1a4642125e0ccf24a068285d027b668cec7928ba1a098f8385e61cd25c132b097537f3978c4fd03f52e827668b752e6a360718fcce8683f2d662129ac4c5d15a10222f0b65cbdc63c5b243f6285745a3361a7210901)
(br 174
(br 121
(k 6 10 0x2542404b185f6990fda0e5454950383b95190b28612d607a89951929c1eca9d8a71fb5909bf01c17dbad523f6135a16f3c762ececbb45e325)
(k 8 14 0x65ac1a5e4f54267d48353d1b410b2a21f2b42a92968495811b58b4946b1f0c204466fc812d91b584a1d857c73a5a128a0125a4a2084ff35062dfbc612d61b79a6d8c9a90544084bc76565907a8212b08d613c63f6039c6820a10d9ae88421b3d3642331e36b0a1316b0f27a35252d099d0843b2b0878e040406cf50212129681ae7b583809ad12829c80a205f40d91ce84810a848c673a07bf02426f186c149d07ad07ea81db1560c8340be8336d0c2661fa8acb4610d91849121e8842ba1cf0d9420fe3079d258f))
(k 8 12 0x2e8128ac601311b212cd73043622b4259ae616aa95837070dcb44f3c83ca7e8883c25740b42514053919a5a6e3e85577b4668d6870fec9424b41ceb4244aba228723605d0829dc1832014fe47cc1902a6866849e41c3205ad1b4d9b91e454940b395b6a92a8789e249369580884b98c6624302438555acd1542a0e0513eefa1525831e45b3c95a17d92ae84d1ab08624a5a188062d9ab58da312523090123fbcf143d6a9790707a01090f5043c8496806255d1901a4f1890aa12420344a1262208462fb8f6d059d2f)))))
(br 140
(k 8 13 0x133d8662250c9f9a054031333195f395b6310f5c6264e020269e2f45107da4180a269e029781fa3e98c7b15b106b5638d640535c95d87b0f93d13572b0ae26511b41655cc4ce5a4e01638d3fe7f55cc41e8d99e1aaac353da7e3137b071ce816deaae6217c84bb7af1c4b383624c3ed9ea7e3130501090ac1304cad3c5caf9ba97052f01fbb64bb38029723fefee1f706d78c4c047c05af91405af9580ad88155f0fd2b4f0152cd8a9815b12b571b4db2d0540e275f1b414bc15caf6c1b1780a2e4c84eda155f0fd0141)
(br 137
(br 182
(k 7 10 0x4f0e69e0f4ec449557090084edcd3c159d8884a2826570ae0ee62d410260c9da781e84864ec4403ea7a12d628426555d74719563eace025ec12dc90262449b424b44192ae9d83b279e96415ad2542cf1a682ad61235936e45ea98224d3d315737)
(k 8 13 0x71101d5c07370b41553049ce8f44d04318b833931311062fa0c41d8ca130d4fc6274ce4c4d5e3c3b0ec865a0787622668a1641c2c87a8da765a0370676f66e12218cc39a08af1e0e0262231826faaf1e022420889a790d1404c4413578f0112109a790d15fc47888267784c448f57330af1e861594c732115e6462045146b93134fc30923057090aee682062c6af1e0e0b4ac18c255e3c9c0ac24b44e860c8671d8888f7d062c62c8acaab84ae996ad368ce164255c1c054ec25ec195d378b))
(br 143
(br 121
(k 7 11 0xf40d7d3184a2ac0dac4c2b99e64a131057096b568661a37c89f12452513c3056ab848624afa025ad0e2b92b180e0afcb5a3125006ce170a62b4fd5709158b1422e13126261e7215815f18992abe9e50889a15f01062021fcb587f25f95570b)
(k 7 12 0xb08c26027d2feae12020055c570b15c931323411c83917002123e91ab8ae156033a7d09186024639138f00157095109ada0081187a0a3c0c1c5702646026602cac4c9180a18284042d8400908c3ad13234f5f13413950261a460121c1a3e12609230d22c130bad002daa282013090d238f05c261b7b4a7130f3905))
(br 115
(k 7 9 0x56ca9ba970b1c8bea217216516d0a504f8c3db4e6040795a5e4604c3ce63c339c8bc31369b82e6709809da2f144ad31926d272261e17a2417990ecad836d02c9e4a978044caca50dc5e4e99c042c170becbe2c8f008950d2f232109)
(k 8 11 0x9e39001070d13c3213e941eb44a3e01e2cab0b28851cd254720e4bad4946c17bd684a55d6858e46d0aa8959b84313f07345e8cba501278f8271e0e1b42e29e5c4c0429c5c2602420440c1343026169e561c8adda00d1429f3c06fe0239130f097b0648b05b68892b5c8c6b90b1f478c22ad7c9b516d0813b0b03b9b6d512d3732c8f0586e08c7bf9458419c6c041b3701ebc6c722d8676565a120385a121681c010be444246c2d0393213090f3927))))))
(br 146
(br 117
(br 91
(br 174
(k 8 13 0x1822ab2460e29a9345507fdf43b79213f02b164763ff2f8206a9c1455248b2579e1643fd660b4aa9f2767e860d41656076cf1ff0d1690a782bcf0e4357f0566b8b820502106aad287f90d1fe47f6aa2b9d3a437a1868351b0acec85f4fc0412f62a20b2b0f2fe423f8d8f2378d84217b8f67455513b3f0ac614af085a157621a2da70d45a19b7be483d158ff8fd25bf140c1fd24aa362a8f2a22a806cf797f03ec1ff2d0052aaa38945e70c844d174de4d0de76c3217913a865a0849b86b30f22e0ff9e484ec343fcce90c7121553f11)
(br 192
(k 7 12 0x7d4f06f17492a8d877954fdbc3ea54def623eb98163fa33701fabfa1fd19c2511faaa18169e560ee740ccc697bc311513aa50d16d181525c3f53a53b2947cbd3cd9aa8885a47885434153ee985a791f74cc42d3eb98fa29cd40b97a55501)
(br 180
(k 7 14 0x23de0e75a954f50066c1a6a0082cac088de8cb41ab785a95035502c954d802570d3500c351f906e571bc0df437d2ce97c968016f05a952f903553116c2d67402764eb7968de3880aab683737834d4a302f94ac4daf52a22aa2a10ecc3f21bb406218ec0616560190c556f1749)
(k 7 11 0x38c7e023e9a62a01571cc4355004aada3e886aa923943f4c50fce995454ac4e9542a2277954550b02cd205c19de9e2778d695241ff7955b400dc70c01b88d62c069f5bdf14162a57622a84976aa9f8164901606da00cdc222a561f4d49d519f4c4da5197a169228dca564d155753))))
(br 115
(k 7 12 0x14b872ada2542f542606f544f133543f132b7d0473600d682b5987d8d654ef36c05b40b01656d2004d46cef0232a1763aa14b2abfa147bc3f01db2968c84c50cd0c952543ec442b4f0fc561c9a8089868130108445e41f89801cb279f881ca565d7a224fa508c1139e155)
(br 103
(k 8 12 0x37872067f64f0e66c9b5b02d8a019656cac390fcb146e1be3d46f3762ac8221bd442bc55906b56069f21bc4403ef54e40c2fb0070c6b00cb89a01e104d3f1300b7ac9fd83fb212888c559095c2d3c0221f7aaabcb1458ade0261e74a4608af40273361a0e46c2fdafa9340da2836cf9bbd1104ca72280c84040994ab27e2c91445bc9eaa088b6612e8ae1bd8642220980989f8265b00cdec2a2c579)
(k 7 11 0xb4c41fa968de56da158567f64f4900c0b4fd5061031fb7bc928161866c214f1cd1416a8ad4fc50c15ca8a30b628455f4aa8969b8133e856d415c5d18150fc554ac0f30fd7cc3f1540cfc44d45bc5908e6c5a96a282281969b82489e298ab2314b515bc2950386a28b0842d3f047d134136f1187d92a712d9592a6f7933cd))))
(br 115
(br 112
(k 8 13 0x294ac2f694ac2c00a962411154acbea154ae54179b4ce66a02da02cfcae004d41657aad2095716da9554442f329554561605b025e6dbef2754a3c90e5a5e6d33981a2ddb1c5b608c36955404844f4688c092d1c82b2d32c462796afdafa82fcb16bc81f9629594a16c6909964ea9424fc04034326bb60060bd1a9ea6bb6326d3f1048064332c127e1682f337bed87e239d19210878604030863f2560bcd406433f419513)
(k 8 12 0x2b8712101012ba2d13f5962d99069d5570ab7a2206a55972109809186805e029e2d31202d5c3911d507e0b1105f160b01210f22214e127e02264a2a80d4db4a572a164383405958042b1f99903f0d011f4aa57124a805b5a4230040b0097ccc82b0b00b68d869350b44a84aa888a5a32a81ff1fb4be9592e159562c0d169542c048417891855218d0cc0dce849f83fe950b0fc3e9fce83f7d2a9081b950bad03fb848ff9788ac16cb8d83e8d849ff4805a35fdc11848ff8e255c682e5c844682e5c6c33178bf623093f0d1343))
(br 121
(br 157
(k 6 9 0x2ca641f8985f32cf044ec4c107f822606889b2ae92088c382572d02a9f62543fdbc594fd2b09)
(k 8 13 0x4fc8c8f9ab4b10dc6c4900ab8be564a186b4610900f57f06e34c4120dfca1eac1710ae1b3104cfc8fe46428c62369e61846d240b4588436132b2d43995b12503016a6208ae2d0b6069212254b24a24818c8d8250b61fe8b05a1ff1a061202c7fc8fbdd006132e3242d6164f20e248540aaba9811491b07e561580946151121004610307e1a2226120e1058890806111b034791557124a30d439f9888b032b8130d3585444240d2300c0868c26fee3e804fc434038700c225715711917))
(br 125
(br 157
(k 7 11 0x1866c14554c5152b08a561605404234c96415452b690546f22aa80b2d097a551550108c4999018aa6959004169e51a295908424906e030b10634546c55a884151e30076201a48d846b102cc101a8968033f107a92f82aa4213dc427e1a889e030b2b00c03c9104596f493f13cd)
(br 112
(k 7 12 0x160ab48840b005a4950090ab5b4150986642169b9282a0bccac2c3732d2b1a4d0440206d22793462958fc0c4c46aabbc17a349e032d1bd544c0063ffb65a3276c97a555012054a56439a054ac220554a5616128d49a036913c0fd679047e6a4d2540c4c06a7c8fc43c8981a034a4a88c034d5b2107)
(k 8 12 0x628195d3fcde4ea8c44cc640da0872062a8aa3601e662fe8d05908895c2b44de4bd37cc9b61bd7cc7e21fe327e0e10634ad4f03d42d33192349e56a084408caab8381a9fc968949bcd0e49b9507370416fcd022de2b91a2266322b85e163906caf1a0e9a0df460c5843d734c521c1596a278a7e2de0afca3f1313890e2d9f8e2998621f8b889e09b7e287a8c8168d257141b39070315)))
(k 7 11 0x15832360358d21010ed10aa8182119352b0d42b24d546a0626a20844a0d88c0109929a9de1303096b01a2609846224215544ac5a9ac111f80848d8b89e144ad551e055e9069088855213495802360ff241a1b130943)))))
(br 160
(br 136
(br 174
(k 8 13 0x435f10d7406c79749c479397e430049d742413ceba43537b9f52a0788ff5343401cfe8cd03818640b2a0341536b47b0f61adee3d95a0d5d7d2fcf72a23c9cf6054d093f1860a029740170e7495d30d0f1750c09bf124178a4ad86a3f0d4bc5f4d334c598d42674bc4698233a13861af646134342a431c6d3268682886babf02492718ff43bd30d7b1742e84be8ba020278d349e3417d3a0a9abf0c232092ac9a0a009f40f54d5f270b20e27434140d41af2878bece8fbd23e8a86a07da68fa1ace87c8cb35c10d097bc5)
(br 198
(k 7 15 0x2ed184488ce346b95f0285e6ba4a1e19b36be86024cc04d18381f5095dbf0630e0261dc413712dabe07d43576e44f31e81e4304b8be8320d61c258c9c3e828923f6430110d313691e235f49a6a9212f603d4c2e24d86a5b4a84bd801c5916d57f4fd254090cb8c7b8567f45803090cc68faae80fb08822fee209c64072e81c588f13d1743fc6f1a4681f6564dc55f15)
(k 8 12 0x2707b18ba2ebc8e23118a060f5f3dca8a89d7483d8c00de404df80e55740326af9ec54445c9622a7a0d49c9e625c1fa2a56021ee8c496309d7a15ca8ae98d835310177162d7d9aa6a2f30fd01207f83df838928785d7c128bafc5e6ba06925ee8c2f9745cf634e5c1f907e625fc9c0440849090e57127894fd179c7b8270924b54bf1c4124f126a3db6b18711900e318b468310f51324e1933711fc061726e2af8cd09468938af63c8079fbb55fc270aebee2d3f4712f35d1553)))
(br 137
(br 121
(br 91
(k 8 12 0xfa4e27d817b203d8d4669058fccc80b1b1665f2d21f7649fa0f676854cc402f6411a15307d5b2a16989008e183c54b627a34958f21e63ed3ec594fd02efe8b09c578742a62a05952a62b1325a27159e4f4b11fde44e97a952a6539647d58bf82cf53fc3c453218b35630dfc1693158f27f92499651a3f059ef189d2d0e53d6b271580355bf893c301e4bcc181d9fbeb9ae178a98f6c44e00d4c64e184ffc31ff3d791113)
(k 6 10 0x59e5658220b4f0cc46a7964949c4c86904164957ecd64e6ba35e41c05803131fbc9f44f65ca988261503d4625e602f542615957102c6207c489e2a0c995cb5183d53fc4f1113d719))
(br 151
(k 6 10 0xa82b1e8ad88f627104b42c0902ad60e2702a56f607b4604b189a16622d8a96a985a0492e7119b300c02d7f5c63255818fc8123788cc4a681689cec3f20497cb687a95152b69)
(br 116
(k 7 11 0x1f4c7a60361e20f3d087069890e1987b684862d72c83f5314c8483d18871ff21c3c42f16987b1a984e0f29fb120e199668d269884da36d09e3121a01f2db461e12d20f2fed7090f212236bc4879093f04e093f01e2129fe831e444340fd4b4243223c41ea3d093501c930fc0c25e43f270f13)
(k 7 11 0x1509bd83311b9858d08a84c5b6d7b26403131e5b4b4f4630445436318222aa61c78a51c913590a22a0ed2e16366b82d4ce310c07923d9453c4ccf468be41f96485a861f6d26a0388c3484c1d449d04d1309352c96809849686d090c9981609b585e63551079301c1b424cc6d270541dac27118266d092d5341))))
(br 133
(k 8 13 0x177904c0bc4d44d40aa98585129c484d3464150871213052642c8b90d24265a04e988286a686215170265a861680fb4d315426aa6268e26a26d6021210f344d071340bf7134a43826642aa6d6322686a4d21a4886620c8a969b80151a9807ff182925a42e5a4351a5e44c943c49184348496c382d2f905a2369490d1700ba60109a1c783e6ad142564a04ab413250924a161f36b0543e604c241a048ad682a1244f64192f3250f0c4348a1536b1a49425241e4bbe335a9848a8b80d0513ec2b24a7e81349d909435d)
(br 143
(k 8 11 0x10e3c152890d04190196b289a823512b0902abe1c44626049c45080e29123e8491a9b5a080d230b8250689a1c79981ea190684c869189943952b0461b1e118275a0248c3411b4a8a08283e84a4809490f12441130c4922e1a048835a3e8ac824a0571249692640a59848986a18097f0121ea04be82b0314c3e562c2b208042c5409d881a9504c95049904ca15309496b5d)
(br 106
(k 6 9 0xe3336a9b584e86a98b6264342bb2d25a298a25186b48282a34c927f1553027994d814340551017361915695f)
(k 8 14 0xccc657c316989afe269a63d0300dfc4c369c7a4715136c43710d2842631156927069e52d01ad207c89ca2260a0541505a4a98bd491bdc55a4cf2ad6619e4e1895c903137b0345113145a4a7055a40fb017a9e8fde45792061f41a29dbd40196e1f48af24d44dec0b0b5fc469343d57a8185b8792263e9c4a538869442ad24e021200ca5050144d0085f25612f60fd34bd26959564d01276900a159342b975391a4d49097b0164dcb04d313684968024d61275337))))))
(br 158
(br 137
(br 174
(k 7 12 0x1eb240cfc514f0905511046341f9e8d556089d83558919ee340c2514092282b091381d4446e689c9d228ac24b5040037d35158037d55097b01c89272740320be84a8f084f0b07a0f1a378de6f7032c43d24cfde4448d138ac8d79b9095d)
(k 8 13 0x2c27424b4ac0453d15c2144165a6e42145041fa2694276d044842410a7a28666905612f7c20567e6c89e6a1636c6969b84684a2b842d370ac091f547842d372111a8a124d4aa56d3db3606a0ea20ac246ef60840c552b2081884d898e426e5a173324a5c84ae81548425ec023868a2b090168d9b0ac36088ac8424dcb41b96939d85620878f62087e6e5a5db1384ba549b90f6c182ab9837c9a6cd4109ffaa9684827a34b42515c203b1b1084969b84c81f88e39084ce8a509955d67))
(br 145
(br 127
(k 7 13 0x424102beda6e36a0a3cba0063cc43c978212f0f0b5211b1e5a4ac294859c042cad459792b0f4b2ba26127e10656120c81921810ac24dc2a9586c2f1341510596d2f0be3c0d80932490d23b5947b69584836690ad093d135d8d1ec104956532095066cb42fbfa6c04c957482b20e01e2bed83338012b2243da49b338bc6c495087f63dcd97c81e3f59130939)
(br 117
(k 7 12 0x15801310ad24d42b2109015b4849c8aa0d42462fbc3da4d8561586c0c490f07a1e2a959084815a482bb10d8182a9f9590849d81bd897c856708dc237968426c524e11b90f6c184a145843e819be68f20ebe01ab22ce6f0879075d03430d1a569f9abe8b1590fcd4344dafd8ffc3f7d55e10550300cb26a7e560883b9d2c9f83c3f35390913)
(k 7 12 0x99a80c2409a08562f70d2560167084bc26124a0565921370da13cd06c264a821a82b211044c0c2544098466a1b8e40c1325096b06409d680c240b427b4212f003209ec6806593f1c89928ad128ce1303096b5d22c5d8d1c81fc81b68940e204ddc204d84036d41cd515f)))
(br 136
(br 127
(k 8 12 0x5e7684d3946c385d8d0bce4343ecda8d08dac30bce41f968c68b2d1769f9583384bf8aa673f134bb1a449c878049583cfc2f97d8b609cb2ec681176c199c018384d078326ed57ce6c45f19c24b329ccb309747d5a2478033c95afc4d688f831759c24fc2fd68346db0cda890806090fd44721fc694269878842100d1a7e3fe7fe1ee8c7b164cc348d288c82ce7878c206659763425f49d0ba7e1c97677b431eb4fc846db0a8da806090b61aa217a84e4098d4d13)
(br 117
(k 8 12 0xa10180a3e849094a7d03da40921ed1db420f07ec0f091d8312f902527b6c47d36c621a0280d54860c070280e2a82d88057d2a90af8661149e3f60ff3d1ab20e0d5f483550722a8d4723ea7f22360d6434144ed0ba44ed0f6860cae1a79620f2756c279abb4066787bea4806563ea5446d28fd8ba952fb86a3f213f538c2b1fcd685623f38c7eb18d9d0d00d4dafaafd80f833ff0633b2a03e344eca956cf23037d550913)
(k 8 12 0x860c35684236221670247204c68983200c4c242489928da33d88ce3f459081fcf19c8fc0e53dcfe44d0907fd66344c6d0fd16421f82f53e381259cf390d4ab1a264a0a26624da49182b98908d25a43cc4a2c4642678b31a26be1e26d06da6588c179a04be548426b687d9b069181e204643ec3f36c3d543f2b2743ea12ac8242f50942dea0f1f8fd9aca8980a07107346d224b20e1576c839a2620db60ecd215f51)))
(k 7 11 0x279a8216ac2426ea21083f8f2b4e44c07e268209c787868260ac4c137d0907e38f6c3c4d05441400e583c8f4f0d51a15f681097b87c18769fc6817b9e847868a469c878984bd802104420217c6c426ea20125a571a3394a07c19681e0997a08265e9e4be3c012da21ab16959b85f21013f0bc890f0ac990fb111a7e00a7b4e1e2602906672d0bc0f13091b3927))))
(br 164
(br 174
(br 133
(k 7 10 0x4f2e81427e68145d0d84f48299fb86c24e94e93a0f1e06103790913fc2232bb7e0463cba0863cba8604904218f2e8b83f72d36c5d3d8d0820a56c78608ca4aee78821845a5ee4481c7bc8792808a08c82d6f0836a00cb8d801191673a839e1780ce23579096b0f39a071c41b35191c876b4d3cf39a071b414716c8e23f6179c080fd959d194151)
(br 137
(k 7 9 0x9e6a1e91a6a5a061f90c514f2b046a613cd48aa266824275b6c96a08223f011971f878f492e3f2104712178a98095f52680309793f0f8f04a4e2353c8d7907022e232378c2649edbdc0c3c9e8f27e220acffc1179b9095d)
(k 8 13 0x1822f8d47a0664a9cfc9c043fa9c042d0fce413e0856350309c35037f01ffe935a7017b05101a7278284813e28a7273f1cb086a71158e44f1c8724e790fc35395c40c031fcb9ca9e56f63d89ea6a74947645195076f653939c96848a26ca54725a13854cd515f4105a045ede4248d0b854640f42674be0a79d3d098d01fe121ff80465c453849c93aeb7805a0af8820a5d082be052ef48be1581e82ba4a01656415d15bb)))
(br 186
(br 137
(k 6 11 0x2f13b1046fda208dc3f4170225ee08a2c7e76638131e2ec20701e2e21fb8e79ec71d9ef6d18209da78361753c4e766e1611671115d05d043960c739bed0c52d9b3b3715)
(k 8 13 0x55040b9381f927a70107d092fbd936672f939b82e0f43cf626e2c724f46359ec2e8be4c5aa4ec620c279b0ec06bf1604f3606722a0b8d6172d03b092d7b06e3f2f1aa7ec51727a71ec16bd9d8528ac5afa780e41e1b279bed02d097b139d80abc9ec8f2d0923cba26cbe48f210a84938bbfb780a5d1745d2f87928be1583d482ba2b760c2120604998026385666005e436062e4a0c73c9785c258c1e424325e17016bd7))
(br 192
(k 8 10 0x102169e8fe20b68e0c02cfba65f451152b05f0f141d1902c6158aae85f1af021fafa13afc2543ebd181e35df6058e3c056b91a5a17a34ac4f46aedaeba0ce7a4e26cb497a509e5ab6be0b6375c0db381f6511365b06777e6e16064d44f2b175e405f046b12dc8491a6e5a45a34b93f0dcb93fa71451a3384e491efe4e0126a796b0f2d6512f25c86515f0b40b49425e45f5c511440d849843d41b7d3507e2e512bbb01)
(br 180
(k 8 12 0x1442a561ff82ab52b5d478517d1e85f7fd17c3f4550423c9dae1e26317e822a0b562067b28c1ccd8a93afcf44476a3407ec1a7958e42484e9fea52f51e89e56ba0a97e1587e82bdb068225d7c1e9d93616c1f6df8bfae6e161589c2b1384e5f1847d09171f99909e65a351398829c2da220cbb7c9a81e9de485f23b972b0d6512f99c5f33878c7884e13978273b1aaf99e945f4793a825e69e6da2846797270832ebe138ba5e1a8b8bace1b9057dbc5dbb1501)
(k 7 10 0x47c383df45d47b187b2e958ed9b1760c5107ff157d04543d89daec6174f4019b9747b092b20c395f4107a6e2bbf151112a561dae876823b6345d139d9b8433bbb0df5c4195827f8ff9e85f972b0927a419a97cfcdc4bad69476cd97c542d05e6a2155f8341c50b)))))
(br 166
(br 134
(br 174
(br 117
(k 7 11 0x5133ca7031c642221228835d11b38c07f84e98781f5e10f80601f49c42486343b539c61dcba9f042206b1faa70905390db2538434211f0706c8d211a2360f29c86e44b9089fa1f9e2e47646a9f0c84441e8d81fd91f083c840c25fc60e68146109fea55c868f838c24e5c8fb3ea6ca043c07fd2a884ff7d37e87f77226cfee943401a7e85ee030ff084067f62b9d093f)
(br 127
(k 7 9 0x10b4dc61bc5a1386a2658539088b081b092d7f0c9092d8d0a7092d029c83ea2f839b41d96424b417b9d98e3b1378e244439135840d8496bf8768d2685a07920643d4288cb08090538d45b4092da73f)
(k 7 12 0x142d2f817a413a761230c7e12de5a5f028be054307fdb0707e12410675cb4be4683da7390bdc3220827244104d39f82879283f0fd341fa0878380f390821e2ec8c24fc14344108223cd1041cd3718424d2747ea6ac233ae36c4527b081127f189a359741cd36c1af1a083af807e43f4c4f07f1a09a61357c473c7c23883fc3f3b1f40f9a50f5090551)))
(br 192
(k 7 11 0x48283e8a73a6202d4c56b7c6d284bd8096127009055100aa7184466c9cbc129685284a183414049693b384e868481c5a70824140287a8630ed4465845a4e01d84071f01fe3f82cecc41f1bc5a774a12f62e09e94c30162d1a45a372452e18880e03afd744278921bff08b9528772e1de4e68646d0c93b084a2941c345283bd8715cb694ab907271f5f)
(k 8 13 0x624e4c8c401d357c340ec5cc45f6d7b132311729411992953adabe4e7e0689c01eb7e23f2fe9738427416fb0dad57f3fd5f1794a0fccc8b87866afa889c090de122e03afbd826af8689c13af80a0d138b8fccc81a84bd8c24e139799c2743c46a1dcb9a24f353091ecbe40b2798fc8b988097b14a9d2d271164e5e172124ece03c34f63a5040fd86d2a880d4350544e24ebeda01435275fd51b)))
(br 140
(br 174
(br 91
(k 7 10 0x274d4f3ae35dacb40fb2778c2e06b3afa7151051c62e03169e437934079256349cae2397241ef28d9927fd2288de1681e4959abd859284d53dd561fb443fe15359e9421aaac3f4063f7f06a1a9ed098205e31fd387e5383f47f7230d4e6b82368b4142d03c927)
(k 7 12 0x2e1a0bf18054657cf60ff434168427af9ec3fc8682f19a81701af8a20a029a5ecac1b014065587ed081fa0682f19381f8ff938de4d0fc9c118b829c23040bb67ef61a5ab58f813a6a32a3ae2d0a2064d0bb33378c8baf866077b04f3553d08a7c11f52ac19279a83772538d7043f43d29c9b927e224fe6664e9e8199d35112662d5f032761))
(br 180
(k 7 10 0xf60a968b24e028276d09c5684270b44e2a1fa5e01664273109c317b151703f2185d3ccd535db02c272f93684faa709045e62a1fa104516f9350d41a8693ea89e29d15a15f0610d029a8b4e11b47c2d092767)
(k 8 13 0x670154f35fd305da6274344ece7e6a85417a704e8900c557c688f65f4f315177fa10ce160829e60fb5f4d00a5e6701433cee88ce16be4e35cbe0599104540531179710c59270146107cda2da4e082a20a07e8da8205271fb2f1ac621897c80b12158c43da78d08a8b8e51f8afa4711aae3423eae407cb957fd7283a604d97d35097a9429e3b61a0dbe350a78c4b544d34ce26adaa212e83a62e53c684557c07fcffa40147f6c342d156769)))
(br 127
(k 8 12 0x672374cd3e3023a208bf86a0ba79b8e2e8430cd9365e116561fa2e4e2da15d3144e571a15f1729e60a9e972c610fa2565c87b8b3b485f0b817717f03c62c71510fd05c391b42ae2bf4213cc5cc4d12e43d0e02574559c6c38cd91a8b2f18516479a6e2fe2e1c5759c17d8c936da306843bd37f02ba6db5100589cb36d84bb162ec6af9089d5d3041ae087e80c8f4e8884806ceb6f8c5f3fd07e41fa6a20480c21118d04409053913)
(k 8 13 0xb85e175103c2e0790c13172b05de57429544479a0b80c1c09e1eaa39a1364f9510d07350a223c314734728a82a691444c341cac6f198a20ef208c1c66306b44671354264a1e265c45c199ca1eae22a32be04f040f53c4c24c1072266db057c1c1feb4c4c24c10a2be718983871a789849a868d3211f41a511c8995bd8ce46af832390662c6daf842ce130d0f174722e04cd42fc6826721af61797c3608ba16d869f4d34587a9a92af26995908e30d0ff5a66a2b135105))))
(br 136
(k 8 13 0x48cc4eca8384d3e86873360cb193849508de062e678664a83818a89e07a8341d44124ff127e0ce78393f8d1793c6103275f00d6c6e434240913a121a7e0389c24a9df4632714a07e95ce8684d084eb18480e34d3b6235090d2489e34c11981c4e16c2b9d3d2c85b5f313a1a9ea6a1a8ae54240dec17f18be9d0fb0b8539abe842a7349b69da11640c35ec6da74349d6dbea887232c25f40d4d2705)
(k 8 15 0x9dbc5e07bc6139eec7b47b3249cfc768e50fff6e0814ed3f7b0fc9e344d0fc9cbc07fed8dc1034fdecc13f93b5c0d05a1019a1d702800df4d76235085e635ec06b831af635e846f3fbf0d67a1f9a8196a28ede51eed4c9510c1c97b0333f1c9513f1440a9ea48c63d8ff8342a51c96bd08052728978a1bf015453cac24b509e8a35da8ff8723d8277be904f925cbd86b7821272f3f1f))))))))
(br 162
(br 140
(k 8 13 0x3b4be00c4d1402f697c930169c4ce401d2894630557136055f162ae1207d7d150c1cc7d4b3e39b68541b310051667f4c78c6d2b8106602cfd28e62a0e44559e30d988b83e02d29b443155f03f22a2f1728cb153101f63b0185b08e62c8e6166212ae0f86a360185676028ce4cf467c999f57c600c6cabe37f01f72667d581e06d20351ed284f181f070f44e9ef184b58e31f05a71301)
(br 134
(br 166
(k 7 12 0x23db58c09288c88c1913c40e232118db7ac0843c0d434242b83c88da881e8163a5003bfa7c44162e02f76dc8f1300911028b808f1a8898d91e4d25c4c25028d8630380f4e97090b0640b25e2c1c1323d6f3e4622ae624780e02c5d6e6202e2263a209c122f1e732108c210e74abe13071b1f)
(k 8 13 0x2262ae0e2181e3684662ae4a120ba98cd03a888c5b9189c9e11a18f803a5128141e02cb79fab4f16e3e15110550215e2c3c138f43092b023cf2def41c0a048124286058730b0765aab512b4f1451e1cc8483ed086dccf018fe4226121e8a204811f63038be62a668640bde8af3e0e15c24562c668341c15cbd4c4111f6315c542c2b17a2eb7112dc3c97128ac973d57235d1cc038f854ac0f938a713091b01c11150f39))
(br 91
(k 8 13 0x609cdda67db88a26098763c8eef5145913f4a66560c42a760ac585fe2ded694451e98a0c2b159f5d110a793252f4ac0a82b3e221cc55ad755c132ac3d3b15c811115cf67d740ecf46a1606b574a55e58967cac9f0d48c50db926278eab1926fa3f0c4415733b454f059cf0dd593111a10477a19ec8626790c79645c1aa78a7ab08cf94e1a267279efe260c62c6645ae8cb3119de99aaba757012dcb53f508b4a03ece686d18b18166edb81ba732c7f77ea538463e60ed483153b37)
(k 7 12 0x478049e0fc4c2020e3706147ab80857195d01c3b60cae62326f160620e020c857dfcd5d031b72be696a04416988553f0d4f9a0118131b5193b370b00995e3c64cc2d98404138f0723))))
(br 174
(br 146
(br 178
(br 196
(k 7 10 0x8f5ace91e425aa8802b8a7f8e3721a33d245a87d9663b1ff04eba6f79170de320901f64ef29a0ba131e2ee9a183f965fe41e362638ec3ec0e2bb866638939bde484c4138c8790d0725c1ff06848790727a33841227510322ebce58050d09378b9b10ff946b90d2771e9)
(k 8 12 0x9c24c33f81d88f20d0c4551e07d8e43fc93bf80ec4068f81fb8c89c019fe99e3f77f9e50063f77f92986bf9880763a34204d7f6187d8fe24cff70de4c46787d9e4340cc187cb328966592899ec713ed65c70cc71d9e5fc34e12cd442c94ebdce3144bc49f6df228878e19aa359371c5f53b0bb86f2fe636203ec8c4e98a0d446f934426e3a7d87d8e14bafa936c42719bcbf8df271b443b71a7d87d8667484bc9c28117d546c70e3c8429c04df24e01c7c2aaa077868603b10256a2309c06fe39491b))
(br 163
(k 7 10 0x4f82c029ad08fe1d859080606b422bc11f9b50cf0fb1a90c780607e4c350d052186f030d403a33d00dac0b42284c42724cd4570230e54d6619fc04348744c302d14034302c034502d081767d250c4f84a140d2301544d4153fa1466b7a881f08389fff0cfefa0270e54058f8608ce19883b0b0d1ff21b1)
(br 157
(k 7 10 0x156a705d0959cf0b33e7f03b10e24eb10031ffb13109e3c55e19fc161a42108a23894606c42134e7c161a12f62076a5604615b8e780b49036ff0ac0411e78e20a1581cb8d80d13b894604da8b51f347b8be99a272d74c270cc263cc4049180ae2b5833f)
(br 166
(k 8 13 0x2b5ff5cb8805717d1731e0ff6d72a209c85c4c42147b4401938d81ffe90ac34d78a3e285a21a6780c6c0fb0fa9561fa1ae780f145424f1421cf3f102a4e0707eb3ee410e88359f1b0af140c06fa5c41a38f147c14b5062a2678edc48409fa5c414ff24559a83f0fb332e842ab07e8427e4e62957a2211f8ab351b037f0fc2bab06a1b42479084e13e08fc039ae781f0d051b9701442048149b2ac241f050d351683e1fb8aa842e103607560527a7)
(br 145
(k 8 12 0xfb9b18ad20daeac8c5351083f410e2dc843821229cec8a07c5cd887e454341960da96ac15c8d235d888457143f41b1170c179f1241569c5cfa115606b92634221d1114ab0f67cab0ff7242e8461a89099e594282ccfe6a8f0d885086b2e133e498246617cc26d6140fcb858d84f51f518233362d19aa20cda8cc389f88ffadee13926684e2d09a70a1b5e149c503106179989080d83034aa1f88c989067db5e13f)
(k 7 11 0x2a0673c1c1ae7856190fb3301d8687d90ae872057043f59e2d434a27e4e0f8281d87da863c2a8696a2a50825fcb5850773f6552af3546c4054267cfe360559b622b1d3622b0fd15653cfd94f9b622b1ff144cd15a1c501c3303d193a0db5335aa3b513f03))))))
(br 140
(br 136
(br 127
(k 7 10 0x26dfc150300c7f0540dfd5846102ac796619cb4f2a18c141a81d58a2493f87f4f1b3f614e1e8dcb308d315957f5090b23facf0e5402ca864129a26d6cc218c14269c3ec028b27f1a3f8168405a739)
(br 183
(k 7 9 0x2d818359359cd06a060fb196f26cd907c2ab632660fc4c3064d869365906a5f5bf5381ad87e21fd60d7e2337ad8c8380fcf06aae17f87d3839ed13f536343f269423f3502b83da6081f79e3f0f6f34c6f2d9788e90ad48acf4a71fd48c27acfd84f5c9cd6f350309)
(br 176
(k 5 8 0x198fa0a0ab786618df414190d425420fd824fdbc5916afa830915d9a2a0792b3)
(br 99
(k 7 12 0x6f469260637956598d15c0f24037f007a6164fc57d4599307ab6d92c8517d9509a711a03091bc3ff84916372cda3660c0d6c8a83816424bea45cb8d37e480e0346bf80700e6f5b3f15f50164c7f2fd642ff0309a73514203354989a6f5923406fe01fe0a9a6fc900b96038153e417d8381e666b63a4bfc05cb09a70fb)
(k 7 12 0x32cda37e4806fe31ad42b4e12334096d630533c2c99d380b421669dbc450bea6b079b14414569093415ed098d00aadbfa9b20aca849174d2629a4d640c198060e9f22c80f92a70532c0e198548dcb00c1f2428c68ab5f3037f2d40e0fd8ad3849a866cd0623fb150f906154f9072943e0a2d5f43e27c66c039d15090fb0d)))))
(br 96
(k 8 12 0x2102c0bc9453f1ac0a07ff0c038ff849bc0b32cd7245a9fbfa2c680d1382982378c80e01e49fcd46f02bca28781e0ffb46ac07bc8d5141989fa4331386807de9a7b8b91ff3e9e878281e078c8030f796b00e6a558cd1a037913bf81a0c84e7a1eab01e0fb196ba700a1e1f80bc61a00e12050d03ffd20d3580a1e326a0186f1f702f18de033f792ac38a5424720a4e056ac0d052bc901)
(br 91
(br 166
(k 7 12 0x278a8ba4d60a9e86787bc81e1b35450c327d12680c0da88546203f49ad58156f3d23107cf1e42f50d9ac69564e128f3523cd581bf80a3e85ad67a036fa3106fa4d6ac018149c0dbe8e215e935a9a72d41e0d0644f171512d4b50d06a3271512f50351938a88d83f21b150543fb5fb59896e19868faa2549ac54659a8ae4e00d5c7ef20fea403052b71e9c9)
(k 7 10 0x54d38fc29df4143cab29c3f49a91db821fcd5da3eed61f5c416343f0167e03c919ef235126f235c93f8780bb116842f237f9a86790bc8d5fc0b0b40c6696aacd72635142292410be8e307927e0d42571c903007560fe651c903a91c4037d05572b))
(k 5 6 0xc43fbc8a83801bfa9ea49c6f1380f058139))))
(br 136
(br 164
(br 127
(k 5 8 0x31d18a26318e2740fb426d5f4a30133b6a1f8e544c42fb4d872096315)
(br 176
(k 6 8 0xb54ef680327d8a885ad88c601da8df68971b10c0762a2fa08e8c396307f060cbea8f48094f13c06a213d44133e3915)
(k 8 11 0x13ed466199269f9a6688c1405378c93f8dc6828edadcbe4ff4e0a94415e91563b9d1ff3fb40c1ee1a7ca60bc73c0d3c2455a29752600c24ba1da9d7d4ed0780d140f01c9e78d6468a8fb8d90a819821f70186251429f8afa89e056ae3415034529c9f262ae349e5bd386da8857a404e90a8fb8532faa4dffc4f53a788469de59269efb9e126a324fa3418ec84fd9150720dd215090065fa9b0b59d3113b6a294079e4706668a84ad861cd2343f432794e4d0d48c0c25f409b1adeabf22787606539346b1a3ee0fc57d5260903c7f035dcf1949)))
(br 158
(br 172
(k 6 10 0x55510668cb70d0034d9988e8c195126c3f6c6fa03e41a461557e4510d070851e2883dd38d5f9198311a0e03f61211829abe8609a838cc340906abfa46851bd43f72ee78bea0fb598d191f)
(br 196
(k 8 13 0x331549b0d0703414ed0b7426a0319106e903ec6f53a498f69426a2cd4f8e379d9091a3b031426a74a0c46e98398d378398f691a2705ef1a3b9d03ef7090337e03ec325513889bc84556c8763269c552f78d0903bf706a92698d6342dd6a63da539fc27b321110436a1f09c32622cc6a425af6bed082b3d06baa8d37cfd974230faa818fa98e41f68188447b4fdb1a74834a2064c7b42fa8680f6a42de618afd9fa70359)
(k 8 14 0x156498d018fe211a886a3e234fe6a3931a110a420d0849c5610a34145f43f59f4207d8d4422b031f9b503f225c34a263421581f7420ec240c0fb11218f0062747dd0623d210a3911469996e0e2308df423830391f52c83b0439055c8f868d637fbb45e29f7d032468501e33a13076a0d71a0a0f8058d07d684064da756e221a665b88d5fb2de7c9a1a0e02926094f1da3eb1a768555f521111640faa8481918279db531b1)))
(br 160
(k 8 13 0x1f434a7248ae8ccc0e0373454a323e0c2a47a8ec3406c7849e90f0c4b30db12f109eba0b3269e5d190285503fe5c03697f31642da7aa6c0c7d5661f4d53c270c8c0121b1e6203c1c2803818674c58a99625b9a97a832272a9e9562c72ce92f5d304fc30fa9e9acfd86a17ae98aaab154d4f5fd4240d86215b1d31243db1e3154189ed8acae9c6024574ca77182ba6aa26b4d24151656c0a8fb98c06126abea14c4d49e304a868a85d1531b1d30fb8d03c070d20c0486434c63c159984d31071a73e4d19a31da0f7d633f)
(k 8 12 0x4e9f545548424f043ee050fb274028cbe87d578c152b003217d1023519139880873f8c640327158fcda828958fc846944647d4854301f67f64f15849093a275721a36c45478c191a89c1903aa9098804c7aaa91a1f6064123ea6a1c944afa63c153a42a7a07d5927f3d7d16a1f26c54f49c5101ccd0ca89887d542d545f439152b1b18c03db868232136ce3555106b9a08424658df469868326a27153040a13e3fe2f1d33040bc61a1189e12084bc44fe307eca727e69ebe89f1ff1fe93fc61feb8d3ed32f10d3500c3905271f0f))))
(br 134
(br 166
(br 96
(k 6 9 0x268883822ff27e1a10213b243cc528386889fe88234472fa21a4bc784f71ecb8d83113dc3cd8c461fe47d41e636d4ab93fd0d073f21)
(k 8 11 0x1443c38a8c08460363fb908c88c254434cd1188a21198f009079b88d9b2813181c8482b88781c84b888c3404918a209198fe90a31e61a3446d5cb804e1e99872623a209fe12a225d7400d3fd4427444e89d443f5978f210213443cd75c47292c784a6113a424e88811d10478e9425446c4309c618fc99e8dbf09210869c3d10cb851478c81ccd024658c5baeb8e48268386893c301edf441d8b87fb26425b89cbf0951113f31))
(k 7 9 0x18849743e84a8812849184f1f713c1f8241848c8119d078f0224610838f8150f91c604434181204612867e631e02eac38e1888e21b47958e20c5c50cfc0bf7358c40be903d20589ffa262e2153d5d57))
(br 145
(k 7 13 0x5a90aad460182ce5909f8f8761f1467a50d59ac492c88849c80c8f8783907118683e83b55d09e562732422f21d914e41d9387608c9bc83bc924d3cd43d31c5b6279450765a53939c801114767e1d83fc3710fcf40f240da8817d5440c7ee3d2018acb8033d18606e23067c1f760e19aa795848e238a0c2a5638938038d061c9838892603c971795da9)
(k 8 12 0x4682b1aa78f21f9ac684a28790c8780e1aba2780f1e079067e0d53c798d450cf1906df4d408c683fb7f0a2dee1f7c903790119e3b4f2b0901f8183f3141c683bc81211efe3f11310079fa4ac445c46576a4ab06a9e03a9008bcc680fecc5e4441fe4d48184808790700d28d58a352fa1a828eca8c0d1af262131e0a81c1fb88c87e0b2b0a91509024031f83d4988e1b88c811031f803118d07795d57))))))
(br 102
(br 146
(br 180
(br 151
(k 7 11 0x4ca886e1c112e11a52192bc2bfa2186b96e13857f74c112280311229e84e3501a10e4c1049fdb2c6f16a28e28504a185fd09e1e502fb0454ec411493fb032df21154ec44535cb310bd5385af982b032c914fea4297c97d84e2b530646f0935a3)
(br 178
(k 7 11 0xde1bc1c0d1c7ac65f2b843880d0988ca7980e072060e598de72121a018cd88721c8ec3c47a920fed6c128b006140c5caff96e23f9424958819c93839270bf47fbd1c5341c37ba557d423bd0955)
(k 7 11 0x10c310110c272865ca13501c108a3da109cd33495a1817898833426a039e0aa562aa2d29ac8515734189f88c82e45154ac268c0d68694d60228e5ce24dc2856128609c92353151802271a92684c576872d23db10c48b1cf6a5d57840c071384e7629c1c4aae93ac9465d0389d0a0613974645512e0b2b2ad1843230d047c21c52bca55abeb13fc2a3310957)))
(br 204
(br 178
(k 8 12 0xcb0bed7219331721639c13644655a84e455d0858386b6f1c5e59a2f994c66461210e2c7932e554466ca85851c31732e538b570274d76b483351136e43f47a4b9becdd6f90ba10f904ffd90661e31f7ba32cbcc66a21c67f91ff27db48ab1d8ff8fe65f537c9fe7742cb965b64d67b4230cbf49a769372c691e83c7655c1341c332984869548b135fc64b31c93f0988090d07a62321c938aff2887e803313d2743e0f93fa8cd2e174200c3f43b6957f451e57fd294ff25f0b2bb5)
(k 8 13 0x1c29e358128635d0d98d6629254ea69a6184d5b2c97cdc678de069e169345f6f3713e0267c3f10b0fd4f0169e0662abd5d28b2cf0b5ab0fd0873d3c5f109b91604e183427c557cb0a24e0a25e6fea28cbe6a142aa565c66121c49d9a37848683795428dee6ea5cbcf34599b17f4cd37b7b84e280602e5cded50c9f03f5446f118321a84c5868edcf3b43f40487e8139e86758121aae608b23259ca9b8ab0fd03c5e12b))
(br 192
(k 7 12 0x7da10165e23fa2c9e6bba4f893ccaa298cc9e60ff968024e17b8dea1e2f23789d5774441c373bba605d18c1ab0af3c3c8d68744027adb267d97f6e74c33025726b4202cbc47f4593cd4c77404551c233aa07d9573d8e7905e20e09172120644e5f62db64ccc5fc304c5725f6978b02572a347da852e17ba221a7680c1ff6ea1837f09b8b203430fdc5)
(k 8 10 0xccc6a1387f6df2234232c45c2269b2163c89caa23baae189be41f0d4c404678b8fc870d08fc95855110aa22e1e9045c262027ac1ac59b21663baae1a698c41384e3eb32e0ab279ffeb00c6a37b83ce7cdf26342364026259e995742ae1650c74f08b287a6384e19f3eba12bc509f30fda87add1bec7ba2634208b74a11f91423f207e82faca31fb528714ac4d5393ca117888809e509ad24f08988682b0fd69a84e131c55753))))
(br 160
(br 136
(br 180
(k 7 10 0x154242a838621b856353deb03fc8c31cd099f16455032780355071386e4aa44c464394ab2bd63113adf91568472acda9098b3acebd35180f3d3e50ffba63d0d406a4d16984e7a6269827df6f59584d84f580991313d558d)
(k 8 12 0x1be4be31ba6dd007dc6e9954006374cc744348d34c340ae355423ce34274fac3c03c57d6346341e37a95f4e989a17c4df31ba6638a249d2310d03d5f9a313f4c3ccd1248c4f8ba934c6218cba9ca9699a662938aa627fa5b2066344634e3427ac1907a231a230118fbe514c1eca88f584d4832b90dd731a2313ea65c91bd7a6348884832b913e4331a230469fa9d09e53b48dd308c125f511550d16607adef3e04ca8bf6374c0dd6fa6539ec6a980f19117d5545f5d31e889885e615a5d4e01935254c065ac19958d0bf4eb952bd3c5b1))
(k 8 11 0x1a9642ca56c4454609e16360d53d4ea4044861f36213f2d4636aa32ec4b14300ca7538a1a42b1b071e584110e622d2158d8480fca4cc2138d54a13564369c50105608a35e41c65a8cac2ae35a5e42465b881a122c4f4026ca8d96a66232046440472ec43656079a638a3446c411518d9eaaae91a0fec0c0b4fcd1520d3512b525612044c4360d46d63523210cac0ac250da45388d09496b53c537))
(br 164
(br 186
(k 7 10 0x1e41c32ba0ed3c2b110919bda3b0e39a09b7371dab70b848031705e9c0412684ecb3ed04931ddb72f9be283cf6c18022e2e8dedc9b0cd386e9b024320ac266cec5db70dd7d3cb1168be9b270febaf23b424725622de05d6e126282e12926285b835b85c24ac832f8835bbf9896e1201fb06b7a7c51918b365f27e1)
(k 8 12 0x1c84e30825bc04cf0644e0211e106f278495823c3da384440fd03f4dc1670889d9c20f4dcb4278595f6c1856e104ee232c25c26f35011700af3695bcdc1924856274f0644e0211e15f0dc1a924dcf40b61392de001e487c184e29585b97cdcf42787e958581a8badcbede02420ed3762c1c886e2e96e5f370b17e6e5d113d03ee3eacf018be6e1b89737c506f4ade165287b7e2256768468ff83c76ed198307a06be11a62336e1d83d198309c32be0f56c5619b711e1b1))
(k 8 12 0x17c6f1769453b4062fb4f0d0865c19976e561f01a19b72ff0e981bc5cbed28ae64b8d645171152ebe0d66f2f6e138d62e39af8d81f10c25bdc9e206b3f19b6f7114866b4f11736427cb5f0c456613a5423109b769035210d0aca78a508c46c9d19e6f352109c72509a8d8b869b94341c08ca938d38d01f14657c18e68ac10988c8a14f303f4c3af1413a631690c48436df84041b9d86f6e03c220e1f234113b0b848e45e88aeaa81a5b87837468c8d83ba117c3da40c744848d0c4311972a48beaa36221b8ec2ae34460ebe1753e1df))))
(br 96
(br 146
(br 180
(k 7 10 0x176a2af0818bd0b3702b331248da4dd2e4e6a3970b430320d5c8d6248d485f5a5df4209c4d248624f72d224f7801af49a1a389083aa8883104342730d064e1091cc15f4d4970661a3490b9958da3890806113127010dccf81147da5c341e673a5075501)
(br 192
(k 8 13 0x1a72e0fd4f508683ea7cba863c0d39e46860e73e1fa1561fb02730b4f2b064d523e146ab88792f7309aa9a14cfec9ede62fe39858385c868320d3138bf8f30a15ac42ccc2b23c646783aa92204aabbc348c442f30af6c35139e4aa06a0e4e190220eabba62188d2e2028589f092942c7d712e40a47a21bdee4d20c6e40883aad284f52fe9aa545c83aac78ee86855ab37534220c8d44e03bcd0c79563c812aa0e658249e46034d45679337301)
(k 7 10 0x1b7a4d78bc6021721b622206805c34c4047e44d0145e7c93420e7563984f9a86e2828086d3301a739f2491a1824b542ec405d5b5493a2225612684029b80d9f0b1ab0fd4b855a56aee85a7855d1112b53)))
(br 158
(k 7 11 0x12052b5bc8c13cd4090dc69180921b50fc17fcf9243c03865bc6c1967e56de113848511825bc3c84bde0c0780a4f211904f1b1083aa8e1070646c01fe7e2336a2d8dc1c85bd7c18862de32384c4340755b7)
(br 152
(k 7 11 0x1b86e76b707a360d8881147d57c7742248880d01412336e038157c3da40b87e84e4d8cd185f2c6046409276353e109e3601c92be4f53092311196e0e7e06cd2af839fa9805e7c1c07313f2104e2e045a51fb075f1b1155)
(br 166
(br 134
(k 7 12 0x4f8798880e1a206942cfc038058341e967c279a2b84d11131170d105d283af8d81201b4a124613612c61fc22124607ee7cd90266ccf0fcfedea71fba51cd3c41c5c2946c528fdb6434e60ebe27c1fe9f81e7a2a6620db721)
(k 7 11 0xc41e5a8c542362f85f07531080f6903c05d121350d03daa31295aa6898a986218a798d82e951e846be5b84f0f0da7b82f10f0d8fa8460918e89a908c82e2990a421b5f270c49f13e6a622e39af84e4bc08072a72f10597311709cd536bfafa9827051a3d20b3a3b61a6b811b432231a20fd5075f0cc2949e2814f7db9f0e61a6b311769c5))
(k 4 7 0xd234af839014ac2481ff3f212b736917)))))
(br 90
(br 192
(br 146
(k 7 11 0xcb4a1018cee8fcc4231c2be625510d08c6f04651c14f198f147c216b994e03dd1a43f9beaaccfc1a9c5a6846c730197a388e6a27e6e1cda41659918399fb480a1fae286058343885b9a79589e063471e05bbd44640d02c3c979a8a8cc41c5b23c6447b793cb4075c86918e60fd1cc0d36c9ee5a40bdc5dc3b13b0b7111)
(br 158
(k 8 11 0x16864253d14ba0c81c0ac24eed4dc2e91aa8a200dda7a01bb76c549f80ceed403cf4bdc0911864ee3c1b65ee136a5c8387a5b9591ae8dd590daa4288c81c42824bfc09c901da959bb786dcf8686d8783462a2378bdc771e32068de4d17998838b7eb08a32553113c3b038f06918de2c8193c6e0fcdc0fd8dc64db09110197b83784edacc2b3fd2143ea592fb28497b423096142b093bb5e1)
(k 7 10 0xd316e39c8b4a2869b4a8f081684a7a3c0709e76326e5512229d1c78620e2a89ea618836842246b5e1df09e04c6958068a07ea441916d18568db73701fa5aa06dcdf143fa288d2d3705ff863501e7a0fdc92b6f0243e84a78566e16b6e6f8a214ac19a70b432fedea627914ba13d6a072d01ff3ba719370ba9)))
(br 180
(br 183
(k 7 11 0x1bd48b51107b6a4a2d4f4568fa335b783d251751f46aac513f525495347a60fd023a3a9089e9541181f7c8f5769e123c6f10c248c0190ee93515c2e8c5750b583922729f4f411ef00c7e176a0f4224a43713f3)
(br 165
(k 5 7 0x34f09522e028df1ee12f700e23e157005b3570ba32220382232de028220319373f3)
(br 93
(k 7 10 0x560127e60ae20167e61f9f784da8b648856353f30d139541cab08a3704dfae181237cb06e097d3bd52bea77dab782b95848df1e37709421bd140cfce7c1bd14246f8f0bea453f904f08227e62a4ecae3f3376f919)
(br 84
(k 7 11 0x353f305b521c444fce441f996922327a2b9667e616378fcfbc3f32cd5d54529f9ae416d495c069ac3c41bee95c2cfce44169f9d187e7de1f98054fd11a4f4fd3d59abaacf86a6696a00d3c4d2461215cdca33f3072d01c9c07552f9)
(k 7 12 0x2c34bbcac628fcc24b40955231bdc2399f99541c3f3076de089f9f7da9de548093f30571152ef0be48a033f309b532c5dcd028aa4690c9e032d09230fcc2a63c243b73ea6d6443f3ef0fce8c8f55190b327958c51f984969548c5b1387e65a0d1cd541c3f30fcfbed40fced64470d48fce8caa1f9f79221f9d19543f3ef4f107e616550fcfbf24a36919a59f)))))
(k 8 12 0x673eb1cfa45a9b89e395516afa553a42a9f98d1f0ef8ba06574449f189253c30da81cdc248496e5b838a70bb537c52dc11f4adcac0911be831a3124636e33c21692274d189ea72ff9f05a169fed18df76e0b310654e0c88b685a3f8ceab7d488f191183137070df14062b60db70716e9e51add248f855ca13445887e93ed5dd0b4f01e3221fd18881a0c53c923202d3c8c35c883f31a307573f3)))
(br 84
(br 186
(br 146
(k 7 13 0xaa06539a5bc05da9b8161707e4bd4953a68ab594f570138d82f1b53f0f19104203cec780799f8841dc554039072f39fd3f108f4dd0f21e6e9069ccfcdd399086b29435bec73490fcc77f21a13fd09ba237cf685983939f873c32155a305521dd0fe43a2085be46b3db109cd519355e43fd3543c43955073fb711)
(br 160
(k 6 10 0x18ca9b70914632ba18cb4dc275e41c4f19827e83fe8e7424663c0f105834a929c14df140cbe93a0202e978ceb4c341c5919b70120fc341c46924681a125919a3e1)
(k 8 11 0x4aab844be2b8604228fc8ec36024ec840cc7ad784050f2fea70339e28b9a210a9cab22885fc4fe888444fc08d5543a3c22c8bc40302d0e2db8111ba6cec3b604ecbe4f13c3b0930ce4ba22aa2a8761f717f3c1fed09f8de8f877c1b9d87901170f202169bdb817a7124be033db6649b737c504e0b8cd1807490d7a2336fc202d36761f80c5c270cdb83184939365a00c5c2db719a708a3217cdcb53c3c8725a3c8b43c68c0217c9c3b79631e4392db7116fa9)))
(br 146
(br 98
(k 6 8 0x7d352d40e92023860895ef40f36f0755023362e8067ea0e1fdda9381107128fa55cb0af3e7da319)
(k 8 14 0x48a5093305bbd9b294241c6e99865ac19294e15f31a84f80ce8273fbb9250709c9d19338f03401845bcb46f230aabe64f89286e6a1684e555f3134553f502d7ec94372b9ac788ae168884e08aaaf984d9fa88d7d455bd155349422afa88b7a508dd34d694370dd7cc2d138aeaa4a2b9ca6e6b3e0e044ae1e23d0ae322bbe9a8724e67464e8013d0867e588184a35370ba53bc0206e17220dc2e7795633e00c6e6a0dcd4b4088bacd244386f99fd178ce809387889d91778864e9b9e8d135017db5))
(k 7 12 0x779df22397080ca8f081f54a46a26309550109eaa3908d555151f09c353da709c3521689c1bc67849fc53523d4713f80b2e3f2089daa808b83d28da4abc247947c35204fb5376fef5f06925932e8a935370245a024941904d49a808a312c9804829f89fa3897e8e33e7aba14a1356048294a9f1101550aa4621d541c1a6477c64348c89f3491a9fed0755a3e157)))
(k 8 13 0xe15488a39ef144289c554846328b680860b194784e1a9ed37d5238ad4235a854b8465456b3f4a0d5bdc2649fd5484045c299a7855206f6adfde043536a38e2851915518ca213daf080af94ad50dc011584b69da8f2ac38cf82ae956048280aa8049981f247461248c8d117ca2a87c84b6b1f0ab823c248c0126ae602661a0363c158491f0a393315c86474601e6860ce5a8ccc758bfbd20d090025fe4200ea80f1e529c727e231794cb1cf584b682b886e43006de430fcde8dde10ecc8ad53d0e606cfd2b54356d01b53f3))))))))))
(br 162
(br 117
(br 140
(br 171
(br 115
(br 167
(k 7 11 0x31910c47e5c3ec9f073c697310ae24437a448e40c12c3f962389165773c2fcc78cdea11263c62990bb856409cc765321bd0bc41f891cc84770bc5a57e73319711224be649a83ea7f64ac8896507e76c352c98cb8260bc6f4cb0fb891d01)
(k 8 13 0x77430083e316516c4a18e68d9cd16472013a87a5911bd0ebcb27360ef8e42750081f30c5bbd31e307c0f7319718eee4223027600f76fb3d05cb81fc77703dc16770561ee1f91110fa913d073bddd0b07dddd4911f475c4886443dc7d488f8780fb7aed803c48fb98dd038f98808e8b60647c9475cd03b83e253c4da311f075f01e1117734078f838fa8060eba87a1f1100e3e1f8e0e8c9770e808c3e31103dc5d1f0f9313))
(br 103
(br 169
(k 7 10 0x15044f4d90b38c425e8454c533f97aa3835232985fb7707ad47d7c4903dcbe4588b7c63e5e601e227f1f35132440a8f81eebe65f207ecbe7f521c64d55e9c6ee0f5b1f2f32445b0c8f9a83d078c8854bd01531d)
(k 8 12 0x2387717ba38162f7a112b6391716c4cbe06488543d1c80f791d98304887ba382ae77a031d07c0a8fa473d7c1ff3c5b031f130f2e458c1a7f93aa603dda416561bf43c084bec4d3fc2fbb96a6d87899799b607b858f427723e32c7d5b21c81fb3061096ccb470627b063a2f43dc970fad4c45c5ae7afc88881f130c459172f87fcf13e305ee620237acf6494cc45cbf2e0fa8235b43819b65a87cc46d73bd1d01))
(k 8 11 0x9d0dcf0096a221fcd1cba063187f3692c8811c300421112f709042bfb51486443a7a8b2c79aba2483a0bdc2404674bde4d7a8e4a0bdd1c4bac9d90e21368ee6a1bc8916d14c0a8fa44743c1f0c6444415074c40461187065a598420f0c40774b3024b60c2d8992242fe68e0608e440754e0d2c0a87e0c1f13c103b2217ce443e6aa93245b658ea9a3ba89a0b01810e3a397b88e37891c2e5ccff60d2c8308e6c2fb479120d36471f1d07f5f34711c7c47095f4385)))
(br 155
(br 121
(k 7 11 0x599d9661fe07fc980ed99d8b96a0895ca524244a91d8c0ee6c248e5203fc7d40ffc959da9383fb20696d4032489ea6a21815640f88cab1e680b828f81e0107c46d46455852b2358a5247ec6b14f5805912c81e0c64426221881ddb13014f51f07)
(br 166
(k 8 11 0xa62aaee50776ceb650ae1d592d444c40524a0f9e038185203ec063b565a83a52224e0ef34ab27436105c2b398e894970fd8943c4175307e429890a8221cc76ccab595700393251303b12bf17c90131d2ad64fece604ca4acec2419c09b22f50442c98f184a56768e1a8b88e23854b30898b7d8b69309d84be42f62c228faa26d0c0a32e6c8b1fb07891d03ccf33224fe06089388bbf559960787899e03c98905131f)
(k 7 13 0x9224de89289033d014062601ee7a3a1e1e87b22631100f73d0a8ea18c6074939e028840c4cc926993560e82683c90300d24f4471251e621ed0fa07bc89e854743c19d2806bd2514a9a31c48284b926752b8e4bac8744bacaac067a52ae4f8841e9658cec03491107a26acf6815b11643dd5c3283dcf40fb691d4309)))
(br 127
(br 166
(br 195
(k 7 10 0x620a81f62631e30c46c290f8547419989941fef189861310811f1318f186e7f53fc290d8967f31e97cb3c62f8f4b32e3576cca0147c2a626183ec4c762c0a474028fb7aed8051f14b293e3d132b)
(k 7 12 0x9a7aae38ce4408f83eac3253d13132de23f72b415aa3a0a8a4db0481405191f5f15c3a0a87cbc45f1aa3e3aca0ad7c3f42526856028e8f89818b55d14c4d2b04c5312e488e2bafdb340a5f2f93fb090bf6a188ac880a014be512d51d2044c2f3098448eb8c940ec5cbedaf8fac80ee6a5831b50b79a5f1f11334be2682664a4510c4a426cf84ccb891f0517))
(br 161
(k 7 11 0x2f975026fe050f04a7a912984d97c83ea4a263e220280aea1364463530147c445c1d423d6870443ee6c09d590c2987cfdc1fa221207e90c099e94c131f111f48117e8fbabfa483e0fa94847ab0287849ab02ba8151d2fa18125ac8805172f8c325131f1159224920f0c67a912d4c6a617ec4910fd1f110eb476314956051f6503)
(k 8 11 0xfa2b8a83eb503c315715d915c920bc5da17ee3ba9dca8079947e441dba83b3157151d17f40b0aad80631854ee540447eed41e9658fad0618e1c0b07e9942706522a50c542417cbcc59b118f6c445f4300313124b27b7211cf6441dca82102e4acb1b28f958b23309b3b954b096ea432744741c888da8960ac749d05ac8fa9d3d9b2900626d0ced3a7a4d8420666862a5094c9d736772a5a82e0ec866c7c1da189734254759635d)))
(br 167
(br 166
(k 8 12 0x4b26d1cd93087cccbd0ee9c241d4890323074ec18f28161dddcf6b25c3f8f99888c8996b00ef467928623e0457a62a65f223dc8c0fa78a6429310f104662a7120984a19310a82a2d94cce4838678bdbf3a8e724751c9db7d9889917a569ee08917c61b6f5db0ad941cb1803b7bcba047cc67ccf2683a1ca9dbcce3113b07cca332b427244c071444f54d81c7c5113e44a14f74647fbe4bc41aae92c3b9978d2e3efe21dc3b9e2f9669c650313e44f11892a66f5a41f1985f11d8fed86ecfbaf88ed32622880ecb1f190fb8905)
(k 8 12 0x14bcc3a9799788751feaa6443ac8978ec94e0a82dd4741a6241496038268904d121f60a4b0421ee01a9df4c60b112060ec869c4c2594016f459331f1a489538598c2444ac1d01f69219a6a225f21214e74b60617c92401c492ac8590e88807dc888da83a488ea3f12089d54dac640ee22652109a7cec971ddd403ef2e5d7a771118c524d8fb2c482ae8b209a58a4d6648d692ea298263e26624b54925c1dbdd59111134561322426ea2f724bd07ddc1f3389110539))
(br 119
(k 7 10 0x20dd40d4be134e074be1286561b213066ca385f4308f8e1d4b0b48e1d876b67a350f4263a0f4269abe12560e95c31470557c0ab5b08ae474b0a75f4d091fc038ecd8dd3b077551c435f1f0103)
(k 7 11 0x1a422df203dd8f74693184f947d1941fa07b4c898c263e528c45f0fa8b77a07d8bf120e099025f09b7c81e4c7c5fcf8af120ce4c4c2aceef42911cbe131f5ff6f903e4f112deee84809ca23de889bd5b0be13c926c01813bc111c262faf46d1f5dd729285f9107390a40ce48819f099de085ee482614ab8fae58311f572cd928471f5cb36c79a034a4131f075d))))))
(br 137
(br 151
(br 154
(k 8 11 0x9700474334be4d4213b4f16f2e92560e83a5b874be41d3b530cd1d8e87753be92ea0dd0b3bdf14e76561a82f99936958e62e4f4a42d5c5b94e7b1602c18cd0fb0c5338e2df747a76963a9a0a484210424adeadd0a4961912c562125813b03e324c8ec0a961492c4b250cc08dd0b1a4f60c744ca58d60e2582db86b190393e960598ca55d64a113b438e0c925549884b3f431e19e02561dd0889694d07e42f32f90ec8512163a3254c6b2f904d6492d09923b3e0a40a3b1200f327ee4ce3814a73b215917)
(br 182
(br 195
(k 7 12 0x99528fe61d38be69e629607eb021f70c61d2c1fa98da928188eb7c15e516a781b4fcf1727f607ca789e7ea05c9e620b4e0bf5241b6fa7aee6952812d6b4c307eb4e38e0446d4cd4985d3cc4644d1847fc07d4be552eebdefb02d6f5110b6f49f1fa08822b20379b7a114fc305e2693fee8fe2e0b8a6251b4fcf153be07adea621eb99bea1165cdbe6e5de1ba709)
(k 7 11 0x1d49a451bc4b90ae6814b5148052f35c8fc083239932cd1509134055bff3d4cc473b9831d03dce507f96a5fd09b114cdd1f045cdb5038e98aa6dc8904f2154978ec805212f46d64252694c0ce78620a398c7347c745c2905f28959279297a1aa78e633c74c5654c045bc6645387de694a31054d57))
(br 189
(br 91
(k 8 12 0x6499e76bd0ec5ee07ec63a4f24bdf2ebd40764c779386220be6bd43b31de72c0f71cee9d34369f8b0cc707414b70a42a3af2055be4df6045438e793fcf9de5a282ff0ccc814f20472d4e088ae04ec01348e85fdb118db8c630c45bec530eb24c3112f10a54e15e481579110f9575907750bf87750bfd7a9f887f649bc47750d7acc85e20eb4828fe2f6bd725e72c1d158fe3ba101f525dd64ace787627e5c212559a717)
(k 7 11 0x2b9e801c9038e996c3111cd1e004746c790c816845c029f88791902e58767382d3a68ba20c2e33968a08a7ea960a5e44936a2e681739c752c1406c3bcb06b707b903b3f54b05ed44d4c822497903a926d45cd0b3322badde41c408c15922e1f283d4b549161c538bda83d08ab92e2f96326581c25e581e3fc0ec195c1d170f11bfc59c312ef694074045c3407b70531))
(br 91
(br 210
(k 8 12 0x619d86c1d9a9581d53e491fa0ed39d8ac49e48d84a0773d4e77422e149bcd7a051284a2c72ca74b12cc81983052f90740bcc814be4573506333020e95c991725c9015c0e4c7e81f25f71fc41f25b86158fe23a69cf064c67f12843e4d34e76b2062762223f58676b2a10eefab70775acd151d450111d1d83b2d9f98fd03fc3c87fe481d7dc1ad7a9f894231988f2c2285e4761f2189cd42d3960f592055917c9421d3ba74d)
(k 6 9 0x1131fa10e19d83b831b0636e5b85b0676b2299dca9b701fb991fae3906f23a17ba3f42dc33b4506cc9a1053c7a1d909fa3618d0c781896e4823123a2241444af98a14b3f7995917))
(k 5 6 0x1d874cb4c8ba5800c08e83f54b5a8b9293a29c182259b707)))))
(br 115
(br 171
(k 7 10 0x2901e971625897175a0c9ba3e2f66cbdcb27a58bd018b0ddc11f02f8296fe623983e3a75896633103ed865283f6637a5222649863ea2f72419198facf97afe1e148ab4fc987f19c7c1065260c95a52fe4a1882ff7d0f87ee7f353c24c30637ac3094897a4de18781dbd0103b82254f23)
(br 121
(k 6 9 0x3d5b28320ce08324a1884d869287d941d64cd06494570e881cd3b0b0959a1487c898307654f17c44f3b224a13b0b0aa27ac8530d1d896529c691594d941d018b17)
(k 8 12 0x24c3287fde8ca0e5283a6207f048c5965126bdd90b4f17b9205ec81b179a8675b38e0ebb2163a6aac8b81d2ad3cb20e8bb28ca119956465195645d2c5ec5807e193e3eaa793007f89697267ef56459224779a27886a648ee7e96f40b0ee7e4d3c64b289f3e14aa84f9f1d17092b0ca09ab45808e2424649fcc752ef45715dbe4f3260636e3e0eb202c3f69b1f0ff26262583fc4b11c98cb9a07b74f0bd4485a2cbd02c3712b65e20686c0db184aa9ce31689cc092f6246d6411868fec933e2d2c0c79c2c136533e2c8b0581f6cf65891f1d1701)))
(br 155
(k 7 11 0x5c041c1100a78570c51e5b96e3a3e61cf018b04b1e05c94046607c045eabc7838c92987c1d759459458a61fe0b928019f02e4b1214c1725018bcf0ff261d67622652b05c04324ff7a228a660b84c13651ac172564809563b449920e9dcf95a780ff1d83f53c0f7307d932957093ebc90cceb1505ca4ec4403d580eb217655d09)
(br 163
(br 103
(k 7 10 0xb733c5c0409c799eab010042ae26c414aae495cf848625297c925aa12c131f552b055c917010aea6252dc32551f5d0b15c5715e2574732ba3c55ac892ead54b5307ea293f70af4b56565b9122e02ca16512120b8236e021133a2e578f23)
(k 8 11 0x9bf8493f2468a0b25612452e84b532e8468b8e4a0e84d061d8af3e1215f5476160cc942b849fa8574bc123931745d0ff182965d653046646921d89612e6425fc3b0b23d926b164859460c48bf609cf19918b87d4b324042a8469496102ab4a5256078740cc7c7d7041da7c87ec44e68a4a80435075fd4668a0cd14bc44b03a8b8212e24762977d14270c8c170494b0a42554acb50bc4aa2e0b97c8083b08d28926f9da58bd2f91d92495740fad884c58888bae67630e4c3f91d9def475142c1d52d7403424a4554b2b12c17890165cd))
(k 7 13 0xcf0a7124d102b393323b009110fb0acc10239212039e6632ba8768b0766216549ad9574651643eba007ef3afe4a22131f260aecb4e2bde89965755302c225394b7aca5617c825cf11ac85f211928488b16c13939e320884d7f750431f4e458941ee23cf99010717)))))
(br 127
(br 161
(k 7 10 0x42208822921494e0263aad0c2911590451e0294819582f81889063547d1e3c47a39363e298494d082623ac85c0617cba8265f1fd242e2f8628e06223607d836ab7f12c1415025062513591ab6e5f030f)
(br 166
(br 112
(k 6 9 0x3e8967deb01c2ce49166d3b4b310260a718840c3c2ba5a44fa26cae9662364381fb1d075c6ae620c83b574b7d8f03ba513ee4409dede68409ddc9f52c40d289b057d0929)
(k 8 13 0x8ee909ba2c85e5c6c8f1480e3e0fa58e8c6290148e1ee165565f20787652a69fe2acbe4fec5584a81c93fb11e3e166770252573e124783dcc60e90e363e409481b1f07c1d8129b9036c60d87b87c813ebac3f1e26c8efad900a561d812909374971b03a1e604477741d8138c3aae0747cc629975f706c111d06c3aaf7a2dd1e0e4b14f298c58758f8d83f0200a21cd25b183a10ee8f9881d3104b723e0b8ec3b02521607697d60f074c431630b275318f00e6a8ea76963a3e1bad13b2b08fb7421d83e2e420f83fb67d1d2965))
(br 176
(k 7 12 0x2a1f1488840897264c44e4a4a182e0a52c3f723ad2c0a249291e291103ab2490f1bcc58ab8764c1d5943098b09e3e1250c9eb1810d8b9408f948582a40f58a443f58a4eb14c0a585740d2c7a8843abc78960ae0f0f1e63eb20421fad2e3e0c07ec26e5b602e9f60f9098329077028f19296071d074b93b291f65)
(br 121
(k 7 11 0x26860f888074447c1c0f408112b98c78b911172761d4f1f4b07c7a2fb885fe41fcb16e97d6c64b97cca615d2c86622b1607c83f022796d0e089098858eb2060d2c1d60d2e3c18a5b18421d52c747c0f0c58c33d64ea3a3e7a16494eb419071e631d41d591f4b5365)
(k 8 11 0xab490f03a2262074c40e988883e2c1d0753c2c1b4741d4fbeb1d63a3ee40c1862c609f12591d1f0ec3a52ca08822b30946d5c1f710e05fc11419063ca39281f02122b81109929fa81f02a2265d4222b80f14fad8b0445f222d5c940f81090197d1f53c55c3f602fb7d4b1d07c0a88298320e843256494863ae1c613ac1a5800d3ee060ca47596243b60c3c620783147118b05c830f04725910929629831d65538f)))))
(br 115
(br 121
(k 7 9 0x4e918094c177d02e0e1d95c2f51172c5c8e949314f34299883852cda28ca2e47060eef526328c82998c181d2e4049437ec1a9868380f911360e451945c348f9c3e8c64c8e4089b2f531cd63)
(br 101
(k 8 11 0xb7531b54e533254e32a9af8e693211c04be499c703aa6be20e20544ca2b874570ecc865e73b0111dda2d92e1fe767244831ed0eaf8865ed0ecc9920e86e6c396d3b53bd0e4011c97c81ee010ece65c4d11f383a188883aeaa7260eef4131dc98ca324774aa25624cece71d02c0d65b7534f074e7135b9363adb8758303c1b6eb77a739969b5b2dce58110c0eb9bac19fac99564d0da4f5f775cd1cf0613099eb4186db89a751d0745)
(k 8 12 0xb21e52da0ba380e0621ee0f16758c594073ac3631068b919420843cc65311d13c6c1ea22396e0e1421bba1b173903a172fb198645b879722fbf594434659d474c41c5bf596e1e374840041edc74c418b966c348d16446d03f0c468919a3eb56a70a5814194a794e11c48b95611c497a07b8a57fdbe4bddd334cb8924e9c3117fd5a78bd472f5935666c4bc82918a389fc90bfcee9c07d81f653964d91c48b8083bbd16ce50ff9317c2918a39293264a9cec5ce42d8c84a328b9499a12e5d580bcd949c86213d47ea2e1a0cf3fc33399b234509)))
(br 155
(br 121
(k 5 8 0x62153b228108f88d288b96124cd0c11734cc320af5796450765)
(k 8 13 0x11e4d9a860395cfe9e2389e3213e973418494fd48e0e027a7e92ab83c4a882f4955c1c0753652555624a38491107a2ccaa60184a294f21c4848cb2f7448212f72aca21f9e09aa222653307c51cd04a1a28a21703e9e07eac2a2660188b7f303dfef51c940fd5450c6645a3e6847313ac1ef2223873cb1d0449feee9cc842273f2c8e3b165095665c48eb28f82792a883aca4b93c448edec5b0838114f1fc08dec5a397a0ec44272647c30cc8645e591cbdc07fc988ebd250850f9a2b84b960f5624d0c148ea78cfcb07890901))
(br 163
(br 103
(k 7 11 0x2dc558be4ab897f1d2acca0a5952c296272cc22d092b036226f4223a2e2249421cac959427e83a1e20f7898b578f17a2f904cbf934e18968be2b72fd587f9b0989611b706c5e24041f1281fa5281a4a7ee16074ae965b95ead9421f352c1283b4a7ee225b95eae2d742fc983b8e33e4d8e144a165c717c3b575e7d603fb455819d4761c33e64be5a31c75d45f1d4755f11dab7f45)
(br 95
(k 7 11 0x12cbb5ab90b32829a10d8169f2b0907d1e32ae8a50f9025202218b98340949581f1121ae849fb802649585ea5f174ec2b490b0571249650041da5aec582b3b103268a49856768924cc3448ea2a88561722b28c35388b121225aec5a7d84094848126528c784f989145844314848082a0ad28948b1da1ae9fbafb80ff568ba62325f0013127c9d8624a0f75187)
(k 7 11 0x55869331e12569940d4784aff83b558dd119f09329564b15e3d44450afaa2be392840cf8491ea326174fb194448892649ab090fdeb182254b0a20993ab305161c55c985c04c9ca896452d7f)))
(br 167
(k 7 13 0x665d0103a6503450235d538481f2317446126622508a115e395c1862d9289cf024e7593f70125192128d80f72f9184973c048415b294e2b10b3cbd048d8094889bd17afe9f0902d749f2b089cf0b043925e8dbf853e4934fec573e0209b422b9f0d9c88822077240c769597a4223c0e840ede88e38a110de816e4d087f8f72101cf4507)
(br 205
(k 6 7 0x3ff421fc7fd7a4230dffc5f5bcfaf44409d080db721010b55614cffe2cb72fa88be00696dcbd83230f)
(k 8 13 0x62100e84a10130cbd590b16da1046063ade222088074848c4423011f50b733110fb0041f5c10fb83ab711bd0750618db82f75f71f8af8183a0599734be0fa992c30faad8922f3738cdfc0fa97b87f626c76451f864246ebc603d7421023213fb087347d52606084ffc132f97e8137f011445b9888dfc75d6ac0f30c2618db8882173072e61e0741e236f7a076dc2f75b97d940ec1811c8a9db81d26c8af87818b7a10eb91b72f89a53118e60c3c5f1fa85bc307d22fe46511d75c7)))))))))
(br 114
(br 133
(br 171
(br 192
(br 105
(k 6 11 0xe605c558c24975e4c804140240e640c474520d479fc8618486cc80826604251d8eec062189fdcd8a84a3c5cba4940af4ae46d5b479107)
(br 81
(k 7 13 0xbf0b6e03eef0a2fd7868a9973988637efd0fecbb4bb11321a221fa928bb2dcc97ebcfdc009cebc3ca38cdf80e4281cfdc76ea21c6479072bc193b2fbfb90c42a590a0eaa6ec66dc3303b353713276374057eec643512c286c484a0d2152c2a428dc4a325f89327949072d)
(br 93
(k 7 11 0x2f8144b0297f1c42afb833dfe761b81e2f1b81a06bee3fb9241a5f756038058900bfa807da737516c1a8f01c765f10de64406644075b3f517d81f853bc32ec375f428920e7ee3990e065b83406ad1c19bf)
(br 69
(k 5 9 0x1f250485abf190ad1f75168381f1903b559fc91e1dc70159c28498f0747)
(k 8 12 0x3ba8b461a3bfd8960712efc5b428965fb090396829090b75e075da58965b03aedfed1cfdc02a590a072d02f5e3703a3c5896bf10a12332ed2f2c850396c497e2d12c072fb0cefc4d839688f013981690e4404e6ff68e7ee00afc27a83968034923d0c9b48a7aa3c5833bf014679627a834b62494595f85f1f7512cb443834b400baafc3b0373cb63dd7ec1296812068f83fb12f4c8a3c59961f8b2efec32c7d237f69ea1685faadcbb71230e38c55489feee8b740a5a4474042dcab7625cb1f0d8919)))))
(br 188
(br 103
(br 105
(k 4 6 0x9d23c786da38624a921591)
(k 8 13 0xb4132fb2504d123f6268e45a47990e4392fb05f7228eda0ee7ee7ea31eb6644d1c97d912f2c2168263f63cb08c74d1c80601ab6d1868e2d1c81e774d998ff31c2530861ad0b4eb0f325f234af79c2604c1f151fb05a71d597c8f3124a639127ef337f604c1f151fb2b66423a1da452c25e85a4d006acbe4ab131862495bc53d43cb088f3207ee1c3a8fdd68913f53ca3b685a048fd9840bf1d34ea17dd58f2ab476d0ee9a56ba88faff47992f905a4a0b4953c4ad2b6bfdb42556ccc48ab01089562b47d78c3c4ff77130f1112ee4482fb25ab0f112f25e7549))
(br 96
(k 7 11 0x2fccc942d8951c1738d6ccc1256e64872392a5d7811470b600664361c40ccdba5811279299dd81a5b17f322e36b9c5fec97fc4cbf65c4928285c92a090e1f7048a81e6079b681e63f616ee4031cf1f38e5f64a8f0a0953d40f0798789021a5d97713322dafc8e25132dc810aadebba1bce4c9d48ebf4919)
(br 124
(k 4 6 0x238242597c84b1218e77994b49af)
(br 166
(k 7 12 0x14af02857c484dfed7e02a78f995e2397c8d2738cc4e392834bb87f2870fdc23c399e3af028b93223832eadf60335aea36d597c87f230d1e644c5ba599675b08c81a189291c4dd8eb068c80daf3aedd2c31058860d91150eb91188543113739fc862e7874785)
(k 7 11 0x27df584a2082434af475b18e1e63b826ed0ada1c8722fb118689414490eb924d990925a3210a5f2623aa4855cec25d91e278badcf230ada05a12523ae44542d2c42d30f3c88c81930a66143accdd8952e261c6101464192f310ac273924661c03ce45dc8543047769e0b81a158512c4647bb1199b3)))))
(br 172
(br 103
(k 7 13 0x7385412496460c8f1727a827585493228e348f43d3f703e7aee44822645bc4d4b31603165278c1ac58da060d4fdd271ebc31d561e20bef1d56fee236d0a6b12f11bc4467a2a348f79c3525c3f72f13d492f02f1777f1e59e77352c6ac2ac32ad0f14103c47c0947d62cee03c6225240607d42f17f25ab3d13)
(k 7 10 0x11d78c6068f828f24c88c14368c70399afbd5b0528e07de464c71a83f7c72b00cc66397e475b1fe3af49092ed0997a1ae397bc800c49784c143d3b89117c7cd4492bc7089491f18f160230d123ea07c75e4a4882f2fc88c932962bc1ee3aacbe1c1399030f4af09f180853c73b90fc600cee536fb5f11ebc790f71cb1ab2f1c6ab1fb131f85))
(br 164
(k 7 12 0x24b29da3d0325c4c1796207565d8e7072f224df3c2c64f685ea0bde8e7c924b3c0c36b18c6feb3ed653b5d439bfaccdd492f532dcbe2460c3173a397c2f14b8bb280e038661d7e13ece724c3956da068e6e21cc6620923e689c70df6927b3fe3f8927b1e659d89121183c5fc0742d98033d44a4978858b68c6444941972f77)
(br 176
(k 7 12 0x63398c624b9f69ce3751d24262243d976d7388e937a225ce13ab37527b594bd1bac5af42a4889cf18f5f2f16865e8ece753226ac57c49cd253c03b7d8e62a5e8c7af8b2ecee244ba27758a57b9a48891203fe7ae304fb5b63c0994a7d82a13c507a9a391bec540587ca3f9c921e84f17a9ec7e8af3dbd27bc4ee8be5d9db36b72f8fe6cf71b76be24ab13b103)
(k 8 13 0x1fdd3b9baa60c206be2cd4cee2cc0722410baf054da5e5f20445f1ff0b2bc855dafbbc487a1f1304d7a4f37416137504991af31824c8d798c3f8e21c3e2697c8d6be2417c94ebecddc770b87cc63bc491213b3111dc4c97ca2492b6248921657bbc39120a07c605ea7aca348f4bc690c41e23d9131888af2fcc8862f6d13cdd2f150b02a4129d89223fd03e4f47583e6442cbd46d0a8f87a1e8487ce591317797))))))
(br 105
(br 166
(k 7 10 0x50b6226546605364a9e2a97c0f5e12c3e642070092dcc86828b93607da7c821915b2cc0fb03611444a960183f2369a07d825130344a4215610544a96764a824a224474362a4097d364cd7868af4d057029b4f2589bb)
(k 7 12 0xff5dc2b3a0a9e89e164a81dbbb30541e4405c3414164545c4b5e132122a25bb4b0141124b2a0a13a4ae75e0b83a09784a0701f312caa785c142503d78894f09ac22fa6e240eec05c352a0a12d781f29904b032b76960c69207af1cc0a07171120602c3410d3f7ac56540f7612561782b17d03121a04a38135121332060725bb8f))
(br 99
(br 151
(k 8 13 0x412e5d24ac8900908565b90d88ab16557ba02077032a1f03b44c0ca9ba3eb20121049959712a96065583f3163b012b0d0630bc7e4af2392a6381d197491f44717aa8ab3b012102c15c3b19126db680ab948abcb03e63526c391eec874b15796239355776055bc41e24ba4a5f5876af1570eae2f0f305e3b470b6935e00ab948152a87616a6059595e55ab8084ff2aa38f868d801d584bc3bbbc9784a80de4019fa9e71cbe2c475b91ea030d4633d792f49a9)
(br 166
(k 8 14 0x4484b9902a780af24487cc3b0f9a682ff890ac068e97c581eab458f9bc95626eae247f3b1840e97abc0f0bdc7606271c17b9d85e3c83d40a3b123e69e4a03cc535e0bc3cc520943cc1e2989790703d4d0f11cbe361d62474ab06c2d558e9d81e1b186251fb5b8ec4a782f31287983c30c5a2435e6141869ecc3097ba7aac04c7436760ed583b1bb6eaf212b868a40fb6180a3e63b661867f22fd9506cc30f98e97fac80b570158e3a258dbac483b0d1495e5f1b4dbb)
(br 176
(k 7 11 0xf2258153c792544d8fab1e253c9431e2de41c8903a35894f04aa9092581c281dd3a683e63bb3005890f98eecd5c22074b235184ed57129f760bd764f952a42558e1c1a5243928a799bb090947c4c96aad7e2dc4a1426ccdd81770f3312c20fd4b70e5abfaf4b49)
(k 7 12 0xf42a60ca9e9770ace89e16047ac753ac47141e01d4c88dd079123a0771cb75e923ac2bc386e3892b64484d87491d8501a13eccb22bc9f12ea4d879914e1a06c493414590bdd4f667776962483081c3c287e203aa97949952bc0f112deb52f20e8221624922bcf3123ca48789e491b09e79250f24a0742c481a853b2bd0a7949211f2f))))
(br 93
(br 183
(k 7 10 0x198065f090478f53094ac0fee3d1cbc1c0bfc5f70e962b856be4a152f25e0881356ae0e6e17c0c031b8831d55e1d2e64ab0bed2c1ba3af84dd82501e5999bf4b04a3e4b2f17ca75fa5958a75f1642cccdfa59bd788e012068e073900c0f1e038032fb1d6a62b99874b10e091515e0925471f85)
(br 195
(k 7 10 0x141caf8729679251842082c482b4d4b057369901d019b33194861580829cdd8475918d76364d88e4a56166bc17eafda642ff3f5250576215b990e37360a65ff0e12966e008c58791048361291e61bb014719609012bc5f717f81c3a5809151b60f925471f85)
(k 8 11 0x11c472f2c84785214acb217c94bebc0150caeec17da54be4a0084a562f0711e56478c2471d0185791564a0d8acb3320fedb336238482a0d80d1c957c55a58549d2f8071e8f0a3caac2f15956aede20bc6c47570f107370e40e184128e1f16f8e0bfe1c152e140e5fc7cc05bd07f64a2901f220a0e0480a3f0b5e0ea2f818ecc9120900d04834b5317a862bcbf1206560195e360201c073237884801cc83d78996f10539bb0ae1237895e3657956b2ae0e0be4241baf85374d)))
(br 87
(br 183
(br 151
(k 6 9 0xc368e048542f39a0803048da39683b950af3d2b730af17ee95aa40c0f90f6e42f1dabcbccab0acfdcbf4823696153064703578e50bec2445fc7705a12222b7907)
(k 8 12 0x10a0385a070f7906647794282e0e0883a1e82152077611c0e145d8bd7a5a98120304d032fb8512c4b2fb2fd788e2a4273a18c88380633398110bc4f43c13a90741074130bf72913d0f1f792f0762652c9a8903bb036760ed1cbe070a4f1223e63889995b0374e89bb205552ebc4284842c89e92e263e04c740457c5161fb8e00c44a201cbe2cf505e4ac03089990319dd81b0921c5f2f038539))
(br 177
(k 7 10 0x12c1ccca0c197c8717e8251c2f1d8021217873321c826fe2f909070bc010d9c828b8021c806640acbf52cec3931c43a3cca5818022184402fe2591cbe061376055a3f68bc6c0c470a81b1506f9d2cecdc2082a3f0a0f8281b390b65e3faba4e4563e013315c610481b3f7029cd681e319107af)
(k 8 12 0xf200a822ec6d2d3c2ed2c6c5d4c0552144e3a5d78062e1f8815c721c0d2ec232c48260190a2425e4ac028c24b00e5ee05d384908b80a16986153c210846117c424744c3f1196248701d958427a8e90b1e5f092b79010b48e02b7aa900c841c0a2e4f017f9fa8bed2e7417d838613f517da5ec97ebc0f8288e412d11c018251c7e140bef647ca9055ce3a825488409d48ac42de62a79e3e63c1de4bc0a8851c2f084441d8195882552663d2abb1b4b1ce5f62a4bec5d561dea4222b790737)))
(br 81
(k 8 13 0x152de6008e5fc29548443ee6412e641cdc092a40111990994b3b37045520ecbf4835bcca581c283b2fd00664298042d85f2c72ff470311d0e77329605b470399070be5f24297e6426ec0902482152d05ccc115dc297a2903733760f5e1b83b01a3e4ff422960fe42ebb1b8aabb2b4b11c2b21d4d2d6ebc3711cfedb2bb1e5766620807eb3a6a6f0e525a120f8541fd97eed1c2fd47c8bec1f0067f627dd4cbf61c3d40d05fa5b0f32970a019e42fde4bc7237d92bcbf1b71e8ef25217e8178723cc8216740c2f0e29df8995347af4b0749)
(k 8 14 0x9074b2962b11e9602089c80e1533a1d2ca58ae560d80802722e0a16e57874b15205090ad1e394b171b20509073060edba581c280a10c24ac174280a0e02014b77a3b836222e850a40a0e735e448afad39238022032fb076f13900cac01f185ea3602122f4031f303a86116f13903a1a470758aca01bb58eeaa6010ec3b012195a5dd8bb0731cbb3b0768e171b0920759574b37)))))))
(br 139
(br 171
(br 188
(br 105
(k 7 14 0x20a0475a08798c40f3247ace7810cb07a387dd84d52e597cf224105424fe475b943502758210d12c0d7885223f5b7a891eb148c2421e62ed84c66404739fc8633210499910d244c78c5f1042231639e470f1f7c32d1cc43ee0907dc2975eda082f50f30ef5a15eb1965112c49245f3d5319107002c2248dea3121092c452820682a9d314b73)
(br 119
(k 7 11 0xb40fbb83c216a80a38fd83900cb453754b9921c121f258022ecbec7d1c943a80187034b06aa3809f8a644f173805079a392fae1c2d989cb0e268a8eb5a47079121c8e23ad8347db40b808bc7703e2ae72f411122e0c5325f217c4a6888894d7507dc2f4133cc620f387335aac707031ce5f072efabd6cd4761)
(k 8 13 0xf86db224b2f803b0db43161913319625c041e8ebe659344bbf0041e8e0a34a44c203dc9328719bba8e125b1659a5cea1e888ff63fb0339c2d0b5bc6647396e6912be44828080e378cc85b9a44af815dc2db35776608ef8c2471680842e6760390400afc886697aa160fdf7cd5030b617992d13201b6c98ee2e0192af93249b69be0325052640a776a839c809a25bc46d4484c3c4860a1d4070e20b988e398a8faf88e872dc5)))
(br 172
(k 8 13 0x4b8151f109e8426900c3e7bba1e8922ac5958493751e607222481c47851f35d5001bd2f1112b12f1931925e26a618038511978b145888b24e4f5dc63398be851f00b9a0fc28120191e443e0e0f4552b4b0fef8932633987dbdef416e285aca232fd02b4b266440cc6737d12e5e23d01c70c6bf200d2c63092b05eb69c81c085fa4d112bf644a6839d2c608924e973b7d81788e5b57ec5fa3ea07220fdc72662fd9357cc5094e41436a68c247bd851f0bc4038500d94078e481e2059700cb25f698b01e3)
(br 140
(br 208
(k 6 9 0x571c7a05ecaec4702a46e6122c5dc06ce858160f4165eaee2a8208f0a5f151f0826aa3c28470311c7d7c0f93183febd07231621f6388656da310591)
(k 8 14 0x1822a60193c479de889e80ffb7a83ff7a22d2167baa605b941f73166ee2a2f42c115301966ef321797a2259bbb697c8221073c2c0b02d667faef1216606a60ff85823bd11d50ac3e27620ef7a0e17e86311bdc713cea37a93c440883e3febf64397e8d2114d7789194cf02bb84d771b6f446cc1688ef44944b2912438a925dc0f8c492cf641ff11dd88e318884ff4098b9848d2771de3ed020ab9972151ff1f21))
(br 192
(k 8 12 0xdf0f887810f9021f7ff2fd0ac851fbd03fd85b30460611e30970e160202cb305b7f9ff8b325c2d2cb3095305b4b8731c085f8b2de147c1fe9a91623e33646a5508eec2c04c48710b7a3e25d4c8b428f9896625b187e06c41f144dea0fee83ebea1ff3ff21cc6fa31902dfe31a99ba561fbd12f1638e2ce30b6f538c870bdd0129184962d2043e621dc025a12510245625c082202162052c27a3dc0688afab7a89f15340869df0131092373)
(k 8 12 0x32c88e70789a62f8c28c88bf49a45808884d6f917a85ea8217a8dae7e3010b1ba3d9102a6d0f94112e6202c544bec9897ca9d881c97a9172e2205ea2a49231ca981198854bc0a6eac4ec2dccb301807da9700d2fde03e40c2c44c3822dd22e5c7c00dbfcf4d5dd1ab7a23021698eda3292e77ee818162312328fa06262f447543e6c46904fb413970dfe1181288161397b118c496a9ff934872a807de631b42ef774a43548f0c08b48da493d8b044e46d264939ed50b732b)))))
(br 105
(br 106
(br 166
(k 7 11 0x75817a21a7302ca400bbb1f95ff0d398db2517fc34a4ace3045cf7c110a44a7a0492d6466a1af87ac9089c8d84f0182a5e3f2e70f44c1e8fe44cece713cdd2f1f936c4f3d138b054eb2fc8a4342f50346dce6d9492c484f525266ec1107d51d)
(k 8 12 0x1d09b260e9c866972b1f90ee391d0f3055c60564c5f2e1250c9607edd99a52561f2248864b8505e862925e684b031250c9e531929a1483cc764c4d1dc74e6646c1c8db143a489223a72e2929d62443cc6d8a0a00fcb5646b7ac74910ae2dd85112b6dd336520e2482fcd4309336cd2905d9a9602c5644924bd3d449124be7495cc0e83a3696068283a53bb1240d2f574912491b11df))
(br 101
(k 7 10 0x4e98a0475cc3fd4b8312f53ff094f41b0ec8ef85f60baee044a7201807326313a1ae6560240a039909d812504b18220902ef906310ab9a98ad3b0347ccdf1766a14810a8121b762ec240f92f43e6be64f0f52501)
(br 91
(k 7 11 0x5db7c5c87dc958c2688839cc45a1816ae071342949204958c0ec872c522743495ccac1490e4d9a178e49405d1ca4cd430296d6f90c4da3f20a58c1a262785c84962cdf37cfec9343148febd2f45c941bbb4d02a1a86888a4860a83ea4c9a86dd8aeb907f21a3ee73258901)
(br 86
(k 8 12 0x17736239280b320953532360da8e4ac6044977c3b8d81115e283ef402879760a9b512d5111b4d00a3f20443c407aa3949624741c7182d320595b7c0b2c98ee83d47218b9e76a82879d60a8798431da2f9c39d500a1a25893f9054050d12cc81f90f3057accb23ab4b90bf9494c41c745683872da0390c61bb1511c310524c934dbb1f90179c1dc957673aa00f9071512e3ee1b760500f9e5330c4e50f90725891b01)
(k 7 11 0x17605dcc145da382ebb0d9901e1f2078740444b3b1929761b6f9cd0a1ff93664290735436df039282e1ddd51c1517a8f9622133261fecd4303ea03a7ea3948218fbd6854330d05cea3b1dcca9a1d90b7baa8f761785c0f903ee7f21a29130441f255d57381f207c9e81b0f90b15250161)))))
(br 165
(br 161
(k 8 12 0xcc443f87b7a22679dc05c1d844624e607a1e24a4d058618907a1e36222061e8bb3b018584e2592ac8061ede88808e873a71124e00e4b1273bd111a4591d8977a3a025603adfe0eee818171d13888375db686d7ff4f90f98660ba9cc8a200c3ea7a9a0798e92bb835c9088cf1eac83e63d031d1ba66fe023603e0a3ea0706aa74709c0e524b1f303bee84495fc890f98e80761215b47f0e89eabf107c3c47d494f40c088382203250220e472708e4a2380d2e142dcc83e812505bd0f)
(br 151
(k 6 8 0xa206cc4a2654709a68a385851111cc0216422885fa0126858d916512b0502c0d210bb010d2b08e0a135b41ac3a3dd8eaa74b1b85)
(k 8 12 0xd976160dc297a33c50b37a5b8e8ca0547714cc0b08ede20d8743c4c4238385d941423e380fb33d5d875c303d1c76152c5d8593c850a58a0e731104e0fb91125f111850f41e11e44c6238a3e1775a1602a881d33c5092bd53e383d5ff488e91244d3ddc2a59580a259841c5f1b2078c23b720e98df8388e13772ad1d61278b1a2563992c844b1b0660761258e80fb412ed84bb4bad00ec25da5988583d0f027892ff1862c074b1d6501c5b470256d8900f9255b471f2081d7523a584f54d9129e4a0d847111dbb00ebb474b618501)))
(br 177
(br 81
(br 161
(k 7 12 0x10a6590cb401cda230a0be444b4112223aee1480fb890b40c478c0ce24851697c888dd7e87a84e0717d8d907198225b32de21b4cc431fa926bd992d2ec4a0e7ee0181e2f019481f62f900e640325110950d7c251684a66853b)
(k 7 12 0x3c3d1b6f809d0ada5f23fc4888e8433d5d8bb8b033b93d09e2976ca3e5604a14165de281d0776444629e9484e8642b16ee4c3d00ca5761989d0cac094527a561fcf46c129e90c0d8a888eb7cbd0406dbe165a037be221dddc29b8df1106eecbb1ebfe9be5f06e141b044ecc5fc5f38d55be02f997671b3d8b32876df1ba1f9d9219a222295717c2f5bb1b0b01))
(br 87
(k 7 12 0x678a09014793d03f640be2af87a0a888eb7c1b1cc0e3adf412f01ce6026062f1727a1f8a2db28f81489d7b87a432f55da43d0f092b21418ee83c8b2242c6e442d8da2cca0dc28f87f330e69fa475f09010410f58501bb91f409041fabf9fecfdcbd3b330b60d1f2451c6642b68283e60aa249ea3ea23e49125f3003331f7fb7f03e61ea476d5f390ca3487a9ce8e6d0537)
(br 93
(k 8 12 0x2ee14992d8de0418ee83c38c7b271603f52f2607cc4858d80542d880529c597616366e0cd6c1b850381f887fa38ad0ff4c83829cc8866004fecadd91109d0a334317eec17a1fe37872d1b2024e52121958a2d9c99976be05f72098b32939b21ca18473f711ceeee14738bfe1c1fd83fe451c1033e203fce76c053fd6e03fd1e4434147c5f1984e863b8244f766d94840c8a893207ad0bb39990d0541)
(k 7 12 0x290905a1447c5022430915c361607ac285a33c59318a06432158a02b28f81aab83cb57649a0c5f0fb45a184958058dc880e65428f859431ba5a52bb09010654705429b821849680a218e85a07110f517c432d0bb351f4082a383a1681c44cce40b28b159606e5a12520057eec15b147c82370519))))
(br 183
(br 151
(k 5 8 0x18424473e916f2dabe08eda120137a2fd6d0bf57ac216652d)
(br 176
(k 7 10 0x10b1614aec2cbb1489714239280e12c2c597f8a5d83d9131928a5947c428b42d3fb0bec663fb61430c31376198876d09d84b4a45f53912c20a58c367347250904a075958ac26607a1e1d65629683a10e5f712a7bb854b)
(k 7 11 0x23849440919e2b68bbc53147fc1b7d3c875bb218eb090a2fc9714129b4c40e894da621611c741eca308ea152d076ff1403a1ea8ec20792c2a5a98a73ab680f074840fbdd91e43a5219a1b084297e8bef20b8eb08677e4a2f46c29218e8866d0cc9715040fd4b5b44297e90abea3f90b677a03a147584316fc3d42fd2fb254b2f)))
(br 189
(br 93
(br 166
(k 7 11 0x43068be85252144a272150c432f7cb15b0a154e71d43270864f12c202852f202ac90a868e218b27907bf086bd0ff172979a25c28524e5a0957c0ff2b41c6e0e83c94140f088761f31d8539)
(k 8 13 0x13d990cbd10c74f2226296427b32b4b296a6428088ec490a27a71f075be825e1fa80bca668940e5e5c938bea043b92755bd044b213894bc85431d04eb25f791f04f9626c9ca5763c9290a0d93a18495a0e9797eb21cc363a8696563c885430034f53d2fbc958a70951d7ca72382ac9b8bd0ff07a11255f0dc37252fa81e1b7d112732b03fc4a1f7a4485e363a0a0bd0d032b01fbdc72f4eee3030f12c111d1b8539))
(k 7 11 0x2ec524e14aed7c048082e965a2b69c8e62ab6fc14011b896b2308fd45f65e05585e40f9c8837e052f20ecd61056f2394727015612f1581507625848e0208f8e5f69932c3d4e6140bec7ce4009f8a24412f1bdf82fb4da05227237470502ac2cb2242ff2f26424ac44e58128e224bfc2f156101334cb09084b215bca39b81109056133d08a380f1f05395f25))
(br 195
(k 8 12 0x953c5e36004adbe13d98821680a785817f95c3a88212f2fc2789b3650bbb35313cbbb32bc5166ee112cc3686750eb8a29ecc85754b5308965590bea08de85976cb6656599d4930908f6625bac28b20751ecd940ec996411e144e5ee2189e26cc2c0400ff91470508e120b2d590370aea6e0dd0a4289d862413b080a792ffa71fd8aea0525616856296978b611c3e49447043bd0ff992d9681f2295f000d69fac98021b11cacdc2bbb128280180434ac1291c04063a258ee3a011b85396d)
(k 6 10 0x6c0537027b3074362e0206c44bc6797c5c2c24b716e021e617878de2b78115c9ea17b7883c4a4049584b5ff07f8240435943725a897e25a982d4f0ccbe05172bc5))))))))
(br 137
(br 105
(k 7 10 0x2f0445e1280838b866258943d412426e7412fd19e691e0925e4a820e9e0bd45eb21646c5c016fa281d0bea84f95e705e1782f3f5934f95134108a1897a781ff7a2055a9907f81a835b4f930319b73174b05)
(br 140
(k 6 10 0x2099820a2a7e684133190ac5e124490f0a444a49297a0bc82b496aa78388b05ff165e412501e4f2b19104994b0078fdc484d3c462991f4505)
(br 154
(k 8 11 0x3c8784f0711c9d84476688e320a474d54f3c8383a0e81db9292b2705e498be2c941d9084c2906c48c81e458eea828f8996a83839b0b541c329e05c640e83a9e1753d5054b0cc321aa17a4a3bc9522e0e076eada0fb8c8521675493492547278f07907a92685947164f20e05268736f96856a90749250ce2927152ceb7076d02997009584882869082f3d125dc970ba91937)
(br 182
(k 8 12 0xc4668a0035a664f190bc4d0c808184946cac2b0963a03aa9e0e178d51d010bc022e12c3fc25c9eaa78179907c955a05e644a6254862e71f07cd26bd4b0ff45050369e077164a0a43fc64bc6a8e83a171b011b44f00ea82f0092802db72824e0148b321381d843b06c541b890bdc8a422389e0d939da4928272f55b81b273b6d0da459b114873b250c830a4a38b2166f42276da2249302324e2c8b7614f0c838269dcc8287f99a4392823a4b088e4a4d82276da4e1289eb749268389a00242df1fb45053137)
(k 8 12 0x33124dc9437268023a85fab217ea49bb6938238947c968a0a184bcb7179b8612f00a684f8f03a9e03aa0e0bc1d017900e8217104014b45051268f111b50c4a8282e3b192f04719933c809382f005e41c08c78049c074045e3e03fd152c1412a3936da1e495320e122364a0a6e6202a50494bc1d0179092f22c9e494da26cc9b8385e2181f260eca979252f4106c411d0105925470a55226cec6db4dc9c334c43799456a847913652a3e0382fe795412505b98b)))))
(br 143
(br 109
(br 171
(k 7 9 0x2fd2511e79623bd4818232fdafa8165fa0f81c23031d1102d1e089bb9e6e81908234700e46063a022272c0eaac2ccac23e804071d234f2c42fd6f80cdd7480908ef5237e6c23288c823ad071d75)
(br 165
(k 7 14 0x2c1fc52b1c91eea12d4c0b6295ab8a68f03f8a569e029844a0d874148340d81190323ba73a83ec9ec35a4888e572526d84c42c0e92875194b5106c1dcd81474e411e4414069aab4050843ed1e6c32252301)
(br 183
(k 6 8 0x314952309412e2a0a98ae0bec2446fe15cbf4b31d658f0224aabe297a2bca8591267d984606ca56077121b9b10c22121d86d9b230339)
(k 8 12 0xac65158fec0415809c8c662996cc510118a599d59482a63155c9e652b0aecb1e02e120145ceb5a16075d5942788682544062464019589b959316456938f01d91244821f69fa15e44829f21b4421591055056c4fb898c42ac2020da07367259a3c72368546120898368f3090809d80ff950a7be0955b264095caa081221844eb3672064133a5f40c781904afadc39434d4319110c060ff0920cd81a2581018923))))
(br 125
(br 151
(k 7 10 0xcb090132a02d1c7d09254919632b0e6815659862461ab090eeff6c90ca7eec9992a45fa7d00b0a3a281d91614512506217328faa06a22bfad5afb88a044ec8a8babcb02cb22c80baa088d12b013babc300c3614754df452fd00c36fa09c2b65ab147548a028e0142cfe4902c476545756d)
(br 166
(k 7 10 0x611705c9c0a0bf6148f657504a01a1849180a473688cece300f74098f1864e43017c6029dd380cac28938061536848da69c60b38e3c7514a3c84ab0bdd1c234f3a8ea282ff1123a235a2304119270294e1d93a3c281b9151d5)
(k 8 10 0x9c4f97102971d1f0c5994d0302ca911df13a62c8889aa9e09e242303755309c850069aca8e00d3431aba484832232146fa6b2a38230451d24a7218ca069a1326138c3110669c23032184c4c788b1127821a48489e3f2e2b8ca4e0508d0e24538480a864f1b0124d610249461938248eda1124d45cc8491819589a231849923650eefe62f726851096547006c21a80eac018491a78cdcb0839a192fd00c15df477545)))
(br 115
(br 105
(k 7 12 0x48efa64990d0912795c1d2bbac4d68346d036646d274343f5ad9503b7e4d04204352c44868481c1135a0d4f412642654ac2681aad890333cca750ec365b826250e54449122275910739025be0d80e0c6447cc7544357ac366598c892b035a1d63b97a11eb1bd50761f33f90398c88251c4cb2c3af54fe51e443f5410482199810d01)
(br 93
(k 7 12 0xcbb311fac3575912c40d6a0ba82b430aeb3962b94c570af12865637950ac6f560e84ce62c1c808720e6f40401751d1026e61a59055f54a90d872372443e092f547072227512e56019ca18e85601134d08e319521b47370028e732224c85371ca38f8015f72681bafb86f867ea2893ca92657008df2c4339410bef86268af8796268261b39434b3b)
(br 99
(k 7 12 0x15eb4519318a9e652b03aca51011aaa26e2152209011564242ea9ba38cb6ad394ec34d03a97fc38eb5b124d10ead28a6c7fb788a226837aa89870f10851d54c3db84297f86f16d5a73a8cb17186ae0bb293ceaa613dbecad17018908501a73a9aae7374d0d4b)
(k 7 12 0x72376710c9d0d41012021bc425027206ce4166e8e2450631ad02ede20fcc7f83a86b7872044ff1f4aa9f6628e0c58a3e6ad39dbd40ae3eedf742b29f290a7fb07f86f965390c6ebe72e62c086a584896c0451429ba380b0ad44518ff6f1042a398a983a021e242dba581fad6a080139470e4473115c36a90f12b516851cc7f90b6e188752ff850d4b99d5))))
(br 127
(br 93
(k 8 11 0x871610e2eb4a9090cf523aa5475464c914e9d4915701db391650ad578b11e142b8764426cb2615c242ac255e2d0a2bb2c4c780ed5c59ab8601f7571659e1ab8592ac262d0c0f89803ab1dc8b2958c77504c369a4283a17aa29a0485c711c810b0a303865676021341f00916363eace2c8ca924d0fdc1bab8bed156b2166ae2c8906ead2419d5570012697fa570c3128a184c94c09057dc3297e89b3219cb0cb3699473b37)
(k 8 13 0x725004f58eaa64c4115c24ac02549b8c865930ac24721ba222b0d9ff9f52a6e214dc47c28a93765491909d033fb00203ab0918e123b0046f563205856ca1040ce66534011b83719851ceaa399a2673c406f3c6645fafe2651c1951e673c40c769a137564d9fa937328e00cdc049b8599735240043ec0eaf882d169e0e01f63b010ee145e8083ece66d1f5421f540516134bec1ba48fe9b3224a2cff56122a4dc1094808ff1eca7586d528f851961))
(br 97
(k 7 10 0x13fb1f939032ac3200bf8da25096ac6123034d2cc3615806725f60e40c8d240fd4058408b0de9fc0124dd49321cbe4dc67543fb03ec643917e86d5b1c8c75300b09fdde896194ac02c2004fece40c1907ea7f6da6f831dd4780ea9b9d80ebb918ab118e808266d6500462b147807526e5b8020edb9fc96e2a018351d01777545)
(k 8 14 0x2082fd4f09b961564d0db72fd371904d325580732ce17da6454269b9334e321256a2c032b57ec02018ea280ec39a89e5fa3a819354fadd5064192f91d5fc8a4c81a6838451fb97d88a19114fd71c0c9b9d8872fd031cbfcbf40d350c06db89b0e6e22838a74922800cbfd7d50c110bfc0e9c6e9a13320bf5d4190ecbf4dc03b0a7eaa5851439b8de226e3aac45269b86e06ce524374d43092442a8709a060cbad683b680647cd1245751053f2c2096e5791ad0723))))))
(br 140
(br 119
(br 171
(k 7 10 0x4b050c28e0b426646102c7a96309928f230e060ee8f224105e25eb6d914c53090148f22056c50476cc0f47fcffcf208cb6d991bd1b2964115a479d6cc88e8389a03814bec6d7503f50aec83b0803a1e7f62aa64b97d97a0bc565c9b0325471f)
(k 7 10 0x4f0640cbfc23151844a194907a1e4fd51d4434903a5f1ea6b540e6403c895c1e753640a25030ae0615c5f64491d4b5300cbfa24adb6403e48c5406855844a928212d24470ff6fe9a30a49281122d1de5b47cbc0fd3484c8703e504251f0bc924f20c8e06b67a0940c4d248484725028f9a8ae69098031b4387cf4740c8561c992444f3d058da0886051f5f2b))
(k 8 12 0x438ea3e228922f052925605eec22303055cd17353c12cc9b4993692d4c27aa3a54824d08b1f596d11978264102f329a0244c7f707d3d44b0d891907d20646662491210991916244c63e1284acb6958464981db403c5f165f2178981d0f08c49284d250eb32462e722397c12a388e238fdb7d98862992581799238912c4c9fba2c4f5218fda383e84a46648c8431848c6960951c7c4c4710c733f5931d73471a2c223e4a0981f53b84f51d599147076d4505))
(br 127
(br 161
(k 6 8 0x17c7d40fed00cbdc21ac8983621836224a9203c5f033fb0281ee300c6e65344702804220fd5)
(br 189
(k 8 12 0x291910252da0a444204145232149283e1657d57ec0f0d8a6f40455e4c760f86d6475b424ac5c8784a36075b4c40b28f2e3607d51c747c9917f894188e86c1e5c94b6848120fd06c311d110323aae13f4da1d8fa94a3b08084b958d52bb181005be1b65c4a426225c7c63019aa6db680959481904e58a652050952f93b7695c946cdc07da245e32408da0064c1b374725311023229a05b46d168c6994725098f)
(k 7 10 0x149ba3c3e1ba48110d88eaf1e9a4a85e164dc5e016d3b1331e06c44dd2424c301eda1d848da088cb08085219c946cdd4414a482226978f9020adb4ec1b4d1a21b0e8fea80842008ac5731d10ac6281b10064080959480a299489a2bea8dd1f49251b370b)))
(br 115
(br 101
(k 7 11 0xc472d5072318703fc343b07f8039a07516d126a2325e829cc86c991851896aa796200f5b1627859020697ca88b6463a21c0cc63f8463a02070f450aedf3108ede20c8a2dad50f11b00ff4d6acc839289fab55b451190d37)
(k 8 11 0x18859aaa26a9c8d10b144ac470ddb41e73020dd1c172288f720051cc62c66a54d51ba39280dc5ac80e8a0686cddb5447f1ce89224dfe44a7b908e8b9620d0c41e64c868e83d148cb100e8a1e4481eb236732205c046e498949917230268e29c2cbfc1cc989418a051cddb4010045c8cec37062ce009497c134c8c51c944c8b9180021fe8eb3260056494630948e366edb16658db56079c80d99234509))
(k 6 8 0x1fe3e2333036221202d168a048ca784a2284bc814eaa3852da1862c6151cd08f16e50598b47cb103621b87251b21892c581b254904289b1450937))))))))
(br 133
(br 105
(br 143
(k 7 10 0x264b3a03f69b0d006071325895d04daa86855744e868552c15415300399086832a072509e2607aa8a8ae2242e849d656d869583ba2494770d0accaccc10a8347c036845d5e9b0745)
(br 139
(k 6 8 0x1d1f70a8a41a156640ba285e452501910cd2b430341405efc2b362a86a28f84a2281c03ceb7c966c06f51f32f2ff2595002c22fcd41)
(k 8 15 0xaa4409adcbd52207d974963e63b2b0bee2e909d8965b8750c0b48908f98081348c084b360adbc483bab109784b05ed6b63e65fe685fa09dfa489464610043ecba4d9782e47800c79291e1a2e23c94c25f3a47a38ba410fcda28380befc1a3e6b613b1f13820be549406fc0b6d06543e15c5fbedb0d1f35b0778e4789b1f5b1ad2cba3e782136ba1a0eb25981f3c1128086bc11f26c1d141acc52c47928fb88f0ddf8311d0db58f88f2eaa88a4da7404c445db0d1705)))
(br 177
(br 99
(k 7 10 0xa1106b7bb4b0962581c283f5e5e12c070aaf18e1f76562399a075900a0e07cc14539b5e025b8940fc18768f0a59dd83e0e8a14c275bd6d5df7c32868076a2a9495829010f98eab07a11be0737a9880fbb83d08ab0714aa8e82a94e4855293d1deecb5ab1b37)
(br 75
(k 8 14 0x31394942f49492176699d7863760e60c3913004014b1dd7a50bf9c8962b18f4272010fb1703ec06bd0085e80eece47c50de9dd06bc07a84741d470bd61e3d08b8822eeb4b63f5e8a2be5c009883f445558702b436a274c41fa07d91685dc7706ad177a11595d94dc1c3700c4c4b0961f6bb01a99423b2843a3b03390eca9508ea28b5a10d9423a6f06570737a12cfdc3ec4b00bf8028a2e073221f33294c25c8547c1cb554a0d7c28171f085258336a085f656a08ae4e8bc78390a0c436ec72c1a441a0788d71fe0d31174b05)
(br 87
(k 7 11 0x72a5dd976005be7f621cfecb4dcec0b4bf403c183b21c75551cfecdc258c2728e419be8e5fb0a060b4dc2ad1c0e143b80430af9e39fa87f65f6ab074503e821db34cc56b08551f0bd04012a9b8db1f36d04fdcbec612b482613905c033bdd9b87a83d78038f82ff890bfcbc72835e00802b62087cbc410f81ce45c47838caa11f4505)
(k 7 12 0x374bcd22472077ab49593715a820e6ec17997d83d5ac7ebc17db7891e1f0d45070478f2581906474506b071faf85104b28512eec870695a822ec8b3b1e56a58382b686657e685b2eeb400b584f96b3f72fb003b2008e5ac3d48ff0dc025f21f3cdaf1b277639fa8db835797da283823e39764b3b3fb18e061977576765fa074ed140c41cfd407c82d60e1eacd05466413baf8561))))
(br 171
(br 87
(br 166
(k 7 11 0x2f13749d652a8682655290273b1e05c2f5798e5517dd0d13b8e552902e0bf1cec7d083d1042a1fe3130f2051e08b0de35f10a47f3f7c9034ee8415053b21f79d0a486c1b9132e5221fdae4330d0b4ba0f3a620fa90c0fab1f2477122d551d)
(k 8 11 0x3a3b03d71898782a3a028571c4d8eabc41a6c74a101476bf2450eea3c2ade9dd423a77123e0e44d5e9b0c51c259c9843b9fb82e0a5083f3d76742a9dd941d23abc3c0ff54ddc729fe9dc54ab420abbcbf1c1840d5f79bc9890704264dd815741db69c82d3b891542605d0867521f25ca442a0b465561c50ee8261e099548930a78ab8e3a3e0b417ae9cb865f6de20b8299289028babf66db94bef3c5d30e3847c9ab0703))
(br 96
(k 7 12 0x25c61039099207a100eaa5b95434b748954c403aa8ca1a5611c2b6a038cc2a0cdb86d0ee842a18f064a12f16eca0fdf8e86bc9712e6a7fa5f9e976072ef189878854b214cc449c98eea4dae91c1c42a590a66248ad17e9fb97d81e27ff19de658e79076101315850281cd6d791c1db4179a0976662fc3e782850515ac24707191d)
(br 186
(k 7 9 0xf54854aa0acb8856d195530e2e9b4c20e5b8aa9ee1509352ee0c93a55074296cc818ca6387cc2ff8f700ebadf68b1907552c366178994aa1845cb218861170de3a10d43c169861dcba7b988590d551d01)
(k 8 11 0x15e0aa1e37191d1b415474661c154762421efdc75dc2bcf03aeb8f32061835a26af0b8cf97152258ebbe3a3838ab0585e8431f04c73caacdc640d071d0108401508031edea43855039916a06564c806853ec1798080cf5b0c3855b3166aa0732019580b9911c4cf58680d0ee836864fe40402b683a80fae44020bc40cdc661c03008039275068029f21decc2f11a6842d55098181bc49d4ff55ec301eb991d3b))))
(br 99
(br 195
(k 7 11 0xe550976054aa369e9606f7c854b374dda101bba02e89080a363e5e0bc4c5acad092a962092c0d051f2b33429791364a37d2c8105cd4f5d0c29e14bc95e79278f987f0bdc7cc1bc74f2507cc1497d7852f23081a1bc70b5862f71f34fcd12c621b0c29e3b0a02108743e2d463a23b8eef8ac291863a2959010b482291b37)
(br 183
(k 7 11 0xa574590d9b825cb97f12030fd958566f8ac363f66f921852b164b22c96565d00e566e4a12cac471586cdc6b25978f814bcae85f8eac9b841cace953228237cdc44ca87dbe9e854b53)
(br 201
(br 186
(k 7 13 0x1aaf014612de540de42ebc8383a5717abcb303e0e5ef207404bf4b0143f93512cbf44bbfcd0bc953f1c57374bc2f1d052055d2086f11d01791ac155743e0a0bd542f2bac84fb551d4bdd0756e429e14a44051f0a995cd41af1f300555978753c2f79852dc592b5d52c3ad787506ec0ea78bc6f97836ae1325ff86bf1d5937)
(k 8 11 0x38520227ae85f8eac9b8070115c035f8e9b8ea2e81dc30b4bf57e6eb23f79200f035580bc82a8d84d7456156be23a13014f0835e55a78dc00c5a0de420cea444f3c80878979280512a7805792dd64135ba79580507db8108f98b705dd4f015e4746b1d416bc046e278dd9a792146f5613c7d4af2c8f982855e89a3bb42017747a50d58e95e790f0f10f2423c8deac2799ac0522b7055f12f1f))
(k 7 11 0xe0215c3ab26e1e4045fac956366e2e9d60d14808038eac852366e1e23f603e65f11d099e40418506bc214f03a02f25e00cac366e4a06ed68223838ba5f97828f82f791e41caf3ce385eaf1753cf23e62ad3e14618544a97761542a362b1748ebf593753))))
(br 183
(k 8 14 0x10a072142fd0721479070f11fb04b4f9cd23c6b4113e52e14ec056652d5e20e68826fa5c281fc5d5f520b9d2a8541d4c07218db076b0ceec4297e976859927a58f95e5da583eaf08eb22b3707244151f2590e1fda3c7c2b6841031b93c550bf476132ba39e54a81dd8152a8d9ba58278d9b9e4b41d80eec2f20d78a70379330820558479471f2f0af61238f9584709cea463cbd05c0ce6141c8722f03171046f5e17817dec9072a5e8222674ab1e37790725)
(br 93
(k 7 11 0x8dc3700f1e410f11fb0078c7bc9780e6e4a0dc5e2a4b2bc1c4b17828f850994ade45d8dd2d654c66d7aec59166ed2c66a0817eaf43e6978225e6ac801959cdd8280da7c8a801339114213151f2d63c034b853b)
(k 7 11 0x1e55e8232d0472a5504140e7e20062e03bc9583c8ac28137907016104d83808b8175300a7a589b0acc10fd80828b836028b8361389334053d740519e0e2e8b4145c210861441054f01ebc3bea41c7783c782fb07028f88f1bcdfe844207ee3caca11d01792f00c56478d88f01018bc5603e4ed329b2ad3c6d2c3c8ba3601958b82a66d84a92fb792f0737)))))))
(br 139
(br 96
(br 105
(k 8 12 0x55011d4bc66954045e22c7d596225163ada4f03524ac4987f8476d85394301ff7e0c6451c0bd4f3396900ea799cde80dc839bd910d0504d21b0a4cac07acc93ee991d41e3e60e725c9225083ee4e434079c8add8159b4892f5a2a8ab4215484c4010b92103cd73420eaa1bba09982b2039c81f5ad0add87936cd0ab36cd6f97e80ff65c8a38b591150aa0ecb00ceb766580ecb3f91f50abd62a36cfeddc5543ad1d48e050d1d45)
(br 119
(k 7 11 0x17606f77720e268e41ac1ce43ff544a1c84502a6cc87fb4d2ece494cc358e8bd053901c371cb58147ec2d809368a6a8bd64ea87fa6ce4951cbb2081e2101e0f9b9255d83a8a662b40f47d92b4277627f80f132f36b07176361c874b91333878ab0816d1e440bfc96248604c3f66e4ccdb1b2016b2f30144dbb03f66e41cb96719c1c8d87460ecae43c4c1c9b23a8a6ba1156d)
(k 7 11 0x18861071b2bb6141ad8b047070f650ad0f52688e35aed87541ce49c33a38011908a489ba3c5988b70d1352a116e51c3d944700d2383a6cc89403f64269fd8683b69c8280a0d8084500b42022bdd05fee3b90f650957601596072516c4ada9a0745525bd028bd1dd0ddea9ba0f38c77171d453933)))
(br 106
(br 105
(k 7 11 0x1be0088abba16fda8019b4a9488114f28014a8fbad5234225604520196a027a260524b2a173d64a0edfdb1d36c17ed9ead4c904b2a9e494303cc141724a27b65236335822a250bcee0bc56241c492d4ef763b839832a24c8b9205a4816777f0f9030921f249e083a2e362d454b575074bc751fcbc2f4977dfa9)
(k 7 12 0x4db68c20e0508e0fd895849c1b05ad0014709b32d5254edb49c0a1d9322db6a682e4a6602f6d3b007549c12ea84a9a6604c07eb1d0d83626efd482d68584d6103f625d54712a4a1535afe2eb0bfc95b4141fc56d76da2533391528e0d76a1eb3209a5fe666fa3928365981cb3450ee0b5312a497a2f4da96185))
(br 151
(k 7 9 0x42567194644d52838283b6d0141d81d8534e454a4887534500e01a115b7d3594b40a84f9156105644ec30b381b47150c2a60faa0c28e2d3b2a43aa68a176a5079901c2a33c8b683107614d85)
(br 161
(br 81
(k 7 11 0x26f54299364baa2a463b2954d070950e47043ea928fb81bd5471514c6a8fba683c28853b14c033b4503f4071f70b60742abf43d476069a5a02e07aa2f43f8d8197aaa0d80c5f549403b7a062ec0d3e56d0a07c929d8b90fd3551c3fea8ec0d34cc0a43fe4c2ebb00c6487fc985d773285254811796a291fc6c043e494b50fb976a9150723)
(k 7 10 0x290288a2db6969320acec9ada1543494cc5ccc899bb12ca8bd0ff0b9724a02df2303ee471b59e140a07a91407a8151db4b4214ec854d10a9a0069fe3a77d6da015340d87cea92999760fd64c2e03d56a0777320d80732018512b5a1fcb7d1c312ab7c3f72a82e07a81decc86828be603e57cccc0f94a9b6e4994a8281b0f947252391))
(br 166
(br 81
(k 7 13 0x1384e3276d509c0e9a0a49c019343f6625b16062524e087d6252f715c57315cc49729a661143b4f90fd8551b4d312d0b0a43f15c8761da6a39989a5aca034cc1d0703c251d6703aa64d06c1e0d25158511c6fc585caa275ca671d4a956f41d324fe9a2f3d2501f3a550176bbe17b42550b0c4bc41f707d51e2c75149d05a5fbc195127927f3245a7f1d554308e0d9d2923)
(k 8 11 0x94336d09a0a32028b62c0653e43f65a12ae407cb8c2e4a62665099c4b8d874168cee9882858da0edb7ac3f60f4b6d96d4d0cc1b4725850bc592e459c189179e80bcd1c77ad026e98864c990b13322a8abba1553e6f4fe43414339543cc92145e64c9ce912307264e546c05c981f661c98bc7cc2f8b09624750c71dab742a868b255b5a10f46a34ac9543c16a6c31cb3f919c633260ab431472f31d4523))
(k 6 9 0xc7acb4238c83b4f90763aa9eb2d1be6266161d9344cf588e4a061dea423f58ed9c295a9d5d83a0f55285521f202ea431f0dd455031ddf23))))))
(br 137
(br 105
(k 8 13 0x7dc825fa3310cdf4b02a3a8b820d645010f9784b1f7208cc490b8943d400b5932df0fa589b1f6fa2e0a78c85e81fe3e7829607cac1f3015b03e6b6252f04b0ffc90b71f672600801bd0ac023e696096b63e65e01a3e6b6374051ebd0751e4d8d8f9e08024b124f83c45badf188209c7e081fe5b12b3b8297269e2841e3047dc620d1d016f8b626c77047d1417d99669b24c5e3b04e253c7c3f90f8342f164079978c4a78d88f91f1d01a0bc4bcc7de744fd08dfa6207dc846fda12f1918f011705)
(br 182
(k 7 11 0x228ad12c3e6266548ec8a4387cc5740f99801229698a78c80ff06c1ff26325c802364a0d85e6201f1d011f301b4b0ff93d54f09407d74dd013119171be01205725bae4c47c75528a0a00a325e03f462752ba99be5e960664c43179d9262fb9410b2492513f543b052b26232ba06663ba0b812cbb2eaeb2ce3602a2c02c99123d59d51d0127)
(k 8 12 0x6d21c94dcc13053c60a78022e66322593401096b24da49bb685fc9793ac31e00a58c9384e0f9283e254513c2501d512c06e4c27895704d3c892697c78c18f136443e02320a1be4a8a4c82e439b8c86701250512c0a3cb693a2099e443cb380928a92f01fb30117c98022e0045c5e6e324e2e9e4008c9b85d1b8931d0dc6c059c52004663c9c008fd837459900137670f928ba0f9b859950f979962ec386e4e4997808c82988253709b41252386e0966d05b43fb07ec95259b4b2704307cdd16640049b2f95412505b98b)))
(br 143
(br 121
(br 105
(k 7 11 0x1ff81cc87ab381f230596cf3322cd1503e60edf133221f70526499890cf32054d8f9818867603f829b03cfdfac752133a2d6902052d4361f6fcd83f6114757252cecd8383505018ae27dc8b91f48b7bcf8b967bd172ce1170c9d5cc9aa83efb63a115d46703b5990d02e3956d5c0c2783ce53ff276d40e6457112b2454fdf05c06ac93d5cb99b0725)
(k 7 12 0xec06160cced943b12a66ae39328ae20a6d327616a6e2e0ee0cae139901e6c0c370a40eae03988ab07655903ab21b37c9707e8dc9862a60d99a27129f164a07f34568f838675319c7c019d94c671f4b2b41517eab47c2fd0ea983cc8df0ec0cdc030b1c83707652545))
(br 119
(br 174
(k 6 9 0x161b72832b4b01f3254d981d0401a467ea1fbdb2ce0c5a88c6c27c4916cc269c61d230d079d8f36d1e279d48927d0e88065aba856454f1d09e56391b00a72450f1f)
(k 8 12 0x2791e0a3546ca14d37104910547c826a914dc7422a78dcee6c070644a820aa451eda09faa4500c8a9a0ec22454c4a4c81d34269882a25a907e84740c938342a252f70c29e6f86cdced2e0c0da9a29b09b87fe534b20ce80798f878da4b0741e3e7b72258b93303f047c54a95a8ee1e8707b2ea131c15cf86878f8751d07a561f66014770788f40ce4b5371b916705412d388cac8206447231e3757))
(br 109
(k 7 12 0x4884e3c75452b46aba862ae41532b41fe5603a3eea8a160781f194b04c59b69d8c2931e04e3c135b8fa2b281f1db0876da1d9143b0325390075a4099c343aef81a112ea3b5a3e8a0aa440a84f890192ca9593a6083e55c0fd684a3fb02cac0a6e4cdf45410267ea810620d079d8f13605950f84503073923)
(br 115
(k 8 11 0x2b41cce0e50654256e4621a06a0c635a960f9be1c8fa583e1d45616963f7aa104378bad1d51e373109b1e23c530d8909c1a9a96ca3209aeb1e37104ad4b037560ea69bc5807553275a821612689138f01b3a0ed360d2d94d510c069a10d344c0da19d9cb68408eb581d750a55c130fad01a96a600f9541ad013b9950cf72911f0d2b04ea0b689903ce9893a3ee6fc8d690265a05be09b26260f3a1b1e07dac03e0656b4676a8ce81db0d3923)
(k 6 10 0x3a8cc78dc259b8379b4c8895706cdc66b4570789b6d25959364da59bdcc59526ad68624153089574b2b0b0295b9596ea6960667407138f65354252680cd59b4b39)))))
(br 115
(br 105
(k 7 10 0x995b26c940115e941c342e664352c4e8fb865cecc8c312ceb6c1c363c2da38008f9ad933261a6fa6496449b598c1ad1286793128ce338e9fc868089b47868381bbe8a137be5cb6c9b1fad28386807312b47dc4e8bd0e9faed8386c782fdf0c51e0ff53d4339b0d019117)
(k 8 12 0x25b54c11b81db45b85d9437ad1901e26e3295b16322c93c2e0d9bea8fd86e05e170d650c45d1ba386f5b1632038ca0200d6b7d146f87f80ff0d23c9802df370beaa98962591c47258fdea8338f06f5a1fef7d32950d4b6d2b45d3f83716622ea3d9464ec01d5e3c961b4dc370d81b3757310360c87ec1cdeb62c1603d2c2b00efe0be4d0c7b280e3700f422e0a48e6eda729a32c041915c1e3c45371140124d5d5b1e11c040e6e0c41d762c070c85805c1c357401e845c458069a0eaf1eca05c1c009d8dc2e8e673925))
(k 7 10 0x18994ab1899423328ca8a2e321948424957164a9e2b664155316fba1d1f03cca4a4eadc12da82fa50d9b2345071564519790ac25d509632039288fa16fa2b28338f9873407ca7328a0e084351e32988c83fbb50c95a0ca6cbec2c914766459ab07258b37))))))))
(br 165
(br 114
(br 140
(br 119
(br 151
(k 6 8 0x19d8b7511105d4c7b0f6bf6bea1bc467c031d8c27b7f2fd0b0f65bd88882aa65981cf6d24b934b770b49766980cd67c2d5c23486a47b530bf6bea1e83fe6a5fa12e6a3d194d0b65)
(k 8 13 0x2bc0b5fd04c16155b01ea9275d95d81634ab83d5eb4878250a87a9a081634878251a68c3c7c0f2bcf413cf4d21e3a26dda5958249d43ebc078a8966780c3575615104dec1c0f03d3dc208f23e1e2a2d474502c07a86a2d0f525bc3c9404dbc640ea5feda25af04dbd2c1f8905841d441b2332213077b0b31d651a43c192bc06c24b1e57c4790fc4035b195f505b690f3295e0317d5263226bf23ea5185b0f692ec2f4420836575e2cc3de4bd451fb0b606452d47e1))
(br 139
(k 7 10 0x752c19032063f6503a3208bc87f080f9e87958a20f0c2b60baec6f32254710e1e1f208caf8248b83d2c02d2d5c4b0f2b07f2595b288530f098a86f5b365846f4b2ee24978403b0a643506904170795929c9985600e1f2241452640e0ac5c9a0307929c807b788ec64a106b40f9107e123)
(k 8 16 0x56651c2c05a8ebe2585a8e11d4c2d0b6511c06aef66e4a1c2234fbf13d7c29f84cb6f1985be1471702eb70b08506170b51d6f5214c17520554c350be12dc455cddec644704a8a1e1585be1193c8162982e16ca1b3230609f65ea78c8b482c5c15043062e47c15eb473ae6e447491b70f062d94b0b7840aad8647c4d140b0162eb7a90655cddec07a08134f2b003690f06a269e08806ca1317e1bf071046e032132bf08159b05464ac2c0acbf4953604f84572b191733bb)))
(br 136
(br 154
(br 127
(br 188
(k 8 15 0x697587f56114d7c4723f24385d0651291be324703d883d22c2d4c0b1303f2601c0f527e8cf58a40b1f890036deb149be3ec2d2234f42607dfcd16510bb1aff24c2ff7f3076c21917065443949c5876930645fefe604d845cdf14cd2b10b8b06545bc4930645fefe63d8645c6c8ca880e498cc5dfda7a8da611ec1ec382ca4670e5123efe65fe015b54405928f2939911cfee2c9121c892d90b7cf60cbdc8f0fc972911f05fd6987293f0432277144b1df0cf72079c8909e897211bd4a28bb10b144030b13691ebdf6949)
(k 7 11 0x74a69dc473b81914d785d88d12bec49114876af0f93f0b690a42cac604613d988599744804a42c84126a5168e4ec19a21e82ec43fd059fd7816e0744843fd059f96752763187e16ae28e741fd19fe9522068f458c2f12c858ba980b23fe7d4f53d2118c9d3fd27c9d29c06b69a188ff9e82ec40ffce81ff3fd0063ea593de90591ff3d2105997348ff81ff0f94d0b3f13))
(br 117
(k 7 12 0x106473b2ba482e5a1252c258ea78dc77344920193fdd2eefa01915d45a8f0a0e8130bbbad9662b9b968388e468dc2e1faa43ab6ee5e8ff1a3775052051e1b816ae17a90b6bea0bc489e054b1d19)
(k 8 14 0xc2191747288a2462d96493791b83b9b87a9d40ec58c8580387a928f21faa43aee8e2e02ca562a910e83eb1f4a47544590166f622b875d4a919df050a60b8703e4614b07ea93d0f10ef660749ee7f2d13b81c180639479663a2e3a4fd520b8e85a3952008330e071d5123c0ba90d21e60082c0369eb1ddf8509e32af0610c818b81d1f74f017622387dc74490c93a0b0f53faf0707cd1a1711aeb322301ea6a773c9282e4985fad52291905bf)))
(br 166
(br 180
(k 8 14 0x9c538f99fc2eec8a0350347065461405a3832064f5541eaa20a0624a194700db4590f5270a30a3b8ac0f555050149e4e5eece01e60aa2bf1384e138557f403a15ed7e6da882a1f27eb9b00b7e4893b38751dc0e15762c80c5ee24c14061e24e8e3a08fd33e36d4428ed954847451109588d05146157607ecaa3e310b203477d273d1321576618162ae887983d49d5c35214771a9c812bfaa8d17f350f056553d1fc3d42d1c2a4685525230ac1efc21094d45f15b02d84858901c34818770f11f3473927af)
(br 188
(br 192
(k 7 11 0x790703c4794997b938052513c49a3bc93dc805193a9544f272ec3b27b90b01cbf050335b6f1a3d83e878a94fe48d228fd828321526cce1e21e5b4325ee4ea2038d18d050551f7bf0ad78a3764636d221e66da47ac16a389e7516bd887eb40a883e0fa44bdc05c381e7221e24e3fe0bdc9cf640a89583ff288c902eb477d85)
(k 7 9 0x1b3d6811f914a8846aa89cf43c6f9fe846aa1141d87ecf9f5976271d6147c03cbce050e5216a60f9b21f2161c295107e43f3e2ff211aebca1447e40f297d006b22140c3c278d1ff2fc8d0f2b3d043a7b8ff8798df078798a29e23f21f01e24e57fae43c27dfeb9169))
(br 172
(k 7 9 0x5832293d0067ad208cbc44f469e90825051a42d450ee538579472f709f8d050f2454785b7042bfbb8aa425e201855058d06a8d934f3d1309c199280e3327030557f250502d6610b442a42bbbf8724595839033d6947af)
(k 8 12 0x13aa94c2c3a6fc4e5bbd9fe8af279aaecaf13aa859083d9765ee8e748553fd61af10ac2ce421542cd2ae03228a3f4b4816695718423190058f9a3dd97b88551139ecec42dd82d7e2ecbfc9ebc860744530581c93945a402a89ec28b68870b47279f2b02ae8d78581305513d81d859453d41fe82caada19a51bad10b2897b93909484e1384f52185176271e48b0a425ee8e10af627211310e4e11df90abf10a8e4e435e6f808cf94cd28e1927578f))))
(br 152
(br 186
(k 7 9 0x850f0c4dc8d1f90a1f0611a63a2a90170a3482cc4fcec1248b0a1e119d70a9e0c8aa8a75cda0e34742349c0b5a344273f3fd0dc54aa6206f3a0fd1a23f9f989fed1c28b91e1b014630593d680a460a87e1b0b310312da3364372d0b8557)
(k 8 13 0x10a13a17ac4281e6063a1feec0a11ce49c4f385571b0141d2dc0c0f51db43d7f498515c93018e93878275dba88a1e548692d3f370fc9fa9162060c5a4fd1cec751a46ff07f746c0c1f4f8781e13ba84222d882f7678f5bfc6e341b309621b5f52140a8a9e3f658836bfa0152caa24c8aea22a7878f5cd8e80f93f2143c27a37ac850f9f0dd37ff58e9090aa907fc1ff1d2143faec6dc03ff23d60df752fd231a904fd6e90f01ff6ea7cfac74270f690144e4289f0c279387a8d2891fd982f93f3767ceb0fd371b570b))
(br 160
(br 182
(k 8 12 0x1532e1651c4e1665decfc4290affe56a167cc640f0ec592e13c49482e372780f1dd03ecfd24311fcb875ed4c194583a310f5076dc1ad49b952294acb80a0393c48278b11663a21d06586b70f09ca40c851381f6e4289cd9053b0a419a9377b9f2bc207a463a20396a3831af153643b850c4526ef62053c407881e33fe3bd65c94815d16e8fcc49da4153a51c8b2702e0a68c28d24f860286a894f86a693fa69ba3b5e2c954cf1d270f52155e0517d5124f6605a8f0a0bfd166af61a806725527371b)
(br 198
(k 7 10 0xe447a35e03a1e142a9a0726623af00e59d79a2068f0a1e03cfe4d107ec83b01a381e142b2cc0c050c9a9bbd807dde9a3265981d680349d6c582d938d04d47b93a50e0f918526c4703d781437033927)
(k 7 12 0x557d43c65c1fa08d8c3155d11520e85a361e6549d63a1e1e2b70311b3de8aa8a913ec6e44567cd103b3a48a743c5a2f618c3c5a24e138178878c8957ac622a18d675e274287d88438b81b878ce84f30f10dcff61dec1f462387fa18a79bddb80513d68f646c62bc8c3fd3115532bc58ba41e20a01c2bd87e588ff9520f30bc5533a1e24e3d86c27a91511a55a4c065e3623fa4c27a93f0f13)))
(br 174
(k 6 10 0x517b05177bf065ec2dbda28382f761441c036f1bc2ce75dc0d1e14288b82e1e3b94d66063e864831a0a1d87b930f1ec371a07d88e2d9314c2d3d610327)
(br 186
(k 7 11 0x5d9767fa1397b81e3f1142c7413818061627880e2702f49f8b84e23be8d14709cec9d17a317e7b9d01e1edc2d3d84f162a0f74e6e13819d42cc4bb2302c7fa1ec9c030b3b21c3d0f03c2c74019feadc3fb4675dc1d0b1785)
(br 182
(k 7 10 0xdc3c4de13814391f56700f3b8467ffac74a703d46e2f1d930c6f761d17234428dcc6deee458315f37b113b0e47a5d83d43d97e9b80a27672f72ed16453d866dc08878a24bb6f019d8978d2344413af985bbd9147fe1c0c76c4050dc064e2edd427672f70b822b7da8f0c8d2144e067a0f51d1b)
(k 8 11 0xf3ac470f328907d21e3221ec7b7fd0ce1e61e3223d9e8a82e4f1057ac3b0bf4b188b2f71ecec27288e89d2ec5127910f1150a316144eded7209c270f18b3d8a9e83ca397b8ed8c42878bb3d151ed0aa36f6205c540e9c83abea1e20186a5ee03c40c74f46c0dcec3af60edec9c492280b1b7e17b845911e47e4743c156d81e970c43c43342b78a2eb0d51fd207998bdc898c5c7b0f991a2301c4ea37e146dcd13b02f381511d0307ab71f51e4bdc3ec42709cbdc511d1a31a2743c6141d51171b77))))))))
(br 134
(br 166
(br 127
(k 7 13 0x27bfab08420f0fb066246d00a9ea0b6644d8fa8b494bdc0e92878a3dc804e5c84611d15d2e368e6200c0fb3b1f01f7764f084ed841bb9037ecda3b089b471f310b07c5b0620af6990b65ee4a8e49ab4663409e9b61330d1841b6703b9b612927c3682da22db29b56b08ca885da9ccc3453998f840cf958119f57078773d2bc0a6aa71b4739)
(k 8 13 0x7bfa3bd814a39be51255f370a29e371926c3210a8dd88d2e4951c2ec2d1c1e660bb3fb0a68df7e1851c3c948ebc0f0a242118c77407f37aa2423a05e31aa64690878320341e6dee1d2ba38a29b0c9250f3cb671b911440d8d032a20d5b5d8e90d1486c07e47b2a261e4a82278f63d9164c0b06544463e6b603dec0f31e8d8623d86ad9a2228e842130f07e47a367f31a01e636a376961086c1b06a68292117cae36a2df3705))
(k 8 12 0x228e414089c9383751c9ce6bc57a29088d052febc39272b11456a98e49c07918690f3913c4f5b03a8a034754e352c0f03c6c07cc681d0b0f534105047053100a5fb10b1babe366fbe5789c289384c869184f95510509e3e4c07d9a54360af02f58d8588d055787a5836d693a34471e560c64c89a4a36675e0f61a6608aed1c9c0f7a2173e08d88626886817890187b4834d7cc893225411b05390119b1028e4abe00347392888831690d8593869a8d8858b4a8868c434ebe64456411b053757))
(br 139
(br 160
(br 151
(k 5 7 0x68a3859344b0e46a8e2e288542ed844d1fb8747851b40ae645c870b475f)
(br 161
(k 7 10 0x208d8d2088a8183a1b288351d00c367fe1980a385800dead8460519928030a074d02b1b0b13225c302201c3c6f5fc3d54c198d833890ac6e1cc60577a1ea0ed22e2646325c30892b69db09446054283a0ada6f41c3d43c33045360a404379207ccd2021bbb4724491610266961db011bd610f50727)
(k 8 12 0x27e90a8760f50b03a1b1251c2c1d0f104922e960b9de13271a544732f8e77616238691d2c986b3bb1707a5958078c3a988969098690a16e8c522b29a39b253448ac943c21d22a61e201e4a87536303c3f87928344295a261da45c8503d0ea617dcfdc075b3f01e249e3cbd1993e1b30c4b8712ccd1c2c612d8544297f86a221a9a3a432448dc8825470cc7816077768e0785612701)))
(br 154
(br 172
(k 7 11 0x1d4749026691e819a23d0913d4f70f4c7a28ea6099a448b4deaac3f928493f72709efcf4fe3c352ad3ccab3d05a2879070681e8f9a9280f1791aa38bd3f1357eab030a51c9c04128ff621ea07e2602b49aac434028686605250040e1f47e70cc5e9f80c1c67472739)
(k 7 12 0x1a23d8f0bc5144c3f9fea749d11f3a7fa1e23191fd20b89e77454ce906afc6887981651f44a557d255869380801b49c8dc0687fe8e3fe8a010b0b37e058b82e1f452fc05b093808010b37210169204c340de4f47a2a65f80e190693c4c782e039382e2393b785214d88ee2769033900f7e1a27ad22127011d))
(k 7 11 0xfc56036567fe721d8d44212c8aee351b01026060188e23209a8d884450584c1abe8d9c87206d04d44256a22356c461086a36022888c23352bbf01c3617dc56a381d6c4faf6b50a427f1e07cc5214aada4fc89308d88561210101c0200325690f9a3859252f47cc1cfc3091b320092a393e01071b3927)))
(br 143
(br 152
(br 166
(k 6 9 0x5af85fad42a982888c351e321f60588e8a051363a575b998168d13d1a8abe6a1988a3ab70657c0517c0b56591868a3ad2ea2ccb2d207cc2d8405d68df0a511927)
(k 8 10 0xfd25d42f9b815b110a2c6858c69bab87a8f0542e07eab9b8d81fa2ba8a217370bd139f8da3d5da42795e7c0f9fbd885f4f16e665f8d0741d852dc821f5f75451b4575bca8328e239381fdb95d841f5478507e756d0551d7cdc2c2151c568c89c5cfc23af8be3b8537036be02d0a23411d4f11432830144e760152c74631989c5c0cc78dc19415f8d0cc4e02f0c0b3b4113c6613c64152c02988150b85375753))
(br 160
(k 7 10 0x6da61bb4869e8875a4371b010dc07850e482128652ccc0c9b904391b905a44b0ac9e6e36a21b80187850e4d13725828c2411c92ccd1c2c37096a64d90e3256393315a5111959040ca39b8e4145c190d8621dc287616c2148936db30385181068a405044ca39b442b68cc782882e240cc390a5101ab6d0041600466151cdc0028e1f736053927)
(k 7 11 0x73797c4133234ea39056ea96199bd045b0ca145b5f374717c1bcec330a05474d1042f909b83735110e48221770e4054b00e6fb14117cdc2d44370ee8a8d089984c8651cdc145c8d0641d660cb78ad24e14663c05390643b6d2cc7202866143ff0b473727)))
(br 137
(br 154
(k 7 12 0xb41d4f0701d1a170502e322f5522e0e0b83c1667e8e7611c327e2ea607fd4cb93d3b847b910e9f13fd27990e7b46d23a00cf43a0c832523d3f13278f0641083bc96e1f83c8b1d1f01d1a960a11c061a47c143c0504c0c13593f00361b7099088b24c647cd9611d2701)
(k 8 11 0x264e2784c6c469a49cb7210d808468bd3b09ad9f8358d098d82a2824c2d3d1a0a13c8c278389d441486c1634f40d8280aa2104148cd4ac0502c9c464b0144e02c692cac1dc0c320e79047030c9f93c786f191d41ce7f296417f0b696419b8d0545a908cb70723446a9a080b07876058ea7ad8941f25936831a8a22882235d52c748db7010502c8e076b54c478f0c23ab70127df))
(br 127
(k 7 12 0xbdc26212f4591d8080c909dc78b2727e1d84c01810b24b7a0ec0426520187852126d20ca9d194601298f00e1e92ac9c8e8193b076166e42ca2983a1d9e92816078dd1ed20e8d819170e83a760e9e83b7aa7461d8326e0bc790ef876850da063691e664c07e3a8e060ee2d47993b05c7e331e019c82651c5c0c42889d8a2851937a9)
(br 119
(k 7 11 0x2e648f42d2c0c8e68c0caf45c06963a02e3204cf40d2c3c030083b0b37210e45ee131f887bc1b908824a05c3aa60e80ce41b3711e3e8c370b807ea989e6496917032dd3c468081ea4f0b1044947533b4bdf041179923c398d0b4dcec0b4ec59bb94ede63b1737190f696166c2ee2d4717e8822083d45a973205d2c478f1662d17371903a9)
(k 8 11 0xb88552df00b0b819b28b5211d148d0b70616760d8bef968cb47849654517152b70bb29b83d86a8f1737a91521b37df118084fe45151e0a60ba91737652d1901ed4a2a383c47129321923c3a8b522e1723145471147437b7114ca1c81e8ad22c8648aa62fbe1bea9832a6dcdc0f1fc2d3a8ed485a16c18ea16a38e9536fbe8a0fd140c9083f4945df08a5a19a9177b07)))))))))
(br 120
(br 146
(br 117
(br 115
(k 7 13 0x46134f02c0bdd0104c0b0fc8ff8161f968cb8b20b85eeb28680b010a55504df435deca5238a2c40a78595881b102c691954f7459298aec4342b2982ca55c0b179b6c2604c6e1fd66260b171749607d675727d5b590d653f13c4208d3c4c035708a13350e40c1b9162c8404012280e3888e4d3c2c740722804030585d5ce5371b)
(br 119
(k 7 13 0x376a074376a8e33030cc0347bd2501b2b8788193eac609d8649e0982c1e898e9d6ae03e7f7826882c5fb6a3606960041303058e83505ba82a6e368a0276a7e02c0427da898e82e450628e0719812494fedbed40c6dac8710e3e0e6099902ca008ac366e125fcc13b04c3606de009ba6209c78324b814f21)
(k 7 11 0x198193c2b1cadb1dc5fa6206451b03a4d1fc6cc404dc75084ae02c06651f90b78b83e693098165635ab8253f10c44782429e43801313f0ac371610b29b8c836099f8d61490b297aae15c3d108d818ca326e1f8a61487e6242caf2058ac23058e82609b89821606b298246429e3a80c2301158723a918ea163613c023e7113c2c2e47c3452ca2383e31c123214507)))
(br 122
(br 119
(k 8 12 0x1f3783fa2009895c1a6161f2ae1281c179b4806afc96f130262684d6db2fe09935a404fc2781caf278c206de26084d31a34862428a07882f30f10fd0b03ef6a4e8bccc41f8113011d11445354e806006aece7a04ebe4ae6ab622877c953d783f6715ec40ce48747d90e7e1f7310318fbdd05e2ee6f1f72bafe95e7d2bd34670a9190e6eb78237d771f0f300cdfe3f13a4a755788aaf2fb770239d3101b51b)
(k 8 12 0x9e450702c5c86b291a468ec6f25011d0bcc5b0c2de4a071300e9a11b92de04f24d21f24a027e2374c3a5301a1e216ae0b6627e0b8b64a168d0da0e29dbc571f87c929c8dd7813017ba026eb286829b44342d5c1304c0405ab8ca67011dcca261f2328fa2604c1f35923010d3f02c4f468985e6235a74c0d13011d0e44607f88e34750082eae0bd59e3467af1cf30570f92521c1eac570fb9ba1f703e6030bdf88025ea7e7782d5c3e4230f38f91b05))
(br 167
(k 8 12 0x7703c6dc05017242c02e4898d13ebb9541fc487caf42b781a0e160fddc1983c684e8683b28cad115e1a253f6f13210143f429b9661487e0ba71a07e324a0c968253f0848ebd0ade562152c0588ebca4b31a2d20f1d32983fc921f742c155c1c9281c8d118c85e8fc50efe4a2f4941c21195d0077a0de4a069645850ee9a11de90a23451f40ff18928ae46535e1ffcbf4fa1288ef41f8aa13978d17ad2af5e217a3f70e3e88d69bd258f9051b)
(br 177
(k 7 12 0x737ab615a321a0e17c56c3f9fc96e246561154e494658a41c2b8fc361f230b79291d783a2bc946c5e9f80737b0864840c21b03870f14181c8dd78570d8788187c803496f2503661034b4785)
(k 8 13 0x1750a3a1490a3a2657a155c0aa4a735e07d141f4b163ca672d44c96146c07fae8215d072340e00c6cae4a55914012b9291d78015a8e800d7a343d032500d2c03066b5dd75451b85055379288d12808c14511495bc610723af15e420fe0224b7d78dd13a1e23e6833d03251bd1a07f96a1d25094bf40d2c03e46ed403008ea2c28361d00ff0f101128011f50061ff932607c83ec65832583ac81b7500a281b0f992836018503f6b60f5e47985e68309af8821d104cfc131d1546f240e86f0d6e0fc3ecab2e65538d05470b)))))
(br 134
(br 115
(br 152
(k 7 10 0xe2079187111bf8a71a022986c29c685c3ce64481236442d328c9c4dc3a68c942b82d1a62651900f3ff0087644934685c348c128a63f63a12a346e8e0792e27987a98b8026957715d114650b21fe737a13cc44f0ff328e40dab9148e4c0ea98e4ca6e057319103f707036203e0c7620e4c360d1d538d4b)
(br 166
(k 7 11 0x1b9314e3419084a48d1b8d829212bc556361a9a02be586918361f43475c574108e86c239186c8814cc42c74360b6077a27c981d538d0d4b7b011c79089625b888c7425498477a36fe2f4962c49a5858531d15c3d971b8dbf1fc9e45016b62e928f98232987f83a1fca56bc96f433dfc231d451c53e4c6ff16ea69e6084a61f90ff59ade5c133d8d0f)
(k 7 10 0x2edf91af6235ec194580ff938d2548e3c7b017269e11846d207858b89e0f03cac65bd83cf63574388e3a62e6e07a240b03034234705c1e4a361a41fcb48faa9e342ef672ae017530d0dc1a598bc7d08ba420a62eba498352a878f0f65)))
(k 7 11 0x3283f71a4692ef8df255d370e6ec053df329bb79680ff2489465c1017275637cc4e265454f7b01281a78dc040b6481756370bab8ae1705b1a6fbe6f83c0f2d41a422ecaba3216c05ca87a364a7205a340403c94e4250b887250f8f6515cc11f4bf07c898e5ecd89a0f7f61250123af))
(br 139
(br 154
(br 116
(k 7 12 0x3a46987027423484cff44850193fc905185d20e1e20995c68899a6843413a8e870f15304d0da1691a33a02d0aa5dc029f898b800b487e03e8898681fb851187f2d90fc4b63f60a8e1126989b12dea4f369b910a1e269a30abd11e83899164ee0809287887a30981e020a51c1f896c728e3f6459290e0f61073ac64770990f46013327)
(k 8 12 0x349080ad62d9c433d90f0346bdd108212701f20ed67e2acfc284d5a53cc69d304c1e2693d0f0293d4d03c43f21604e527ad303ebba1642388853d06a6825336b1b27129273f026e209cfc06fe61f93cc53d3c7192fa326ac4cd2128789e87b08082507f94a146d1bc94cc0f2309c1a09b590e01fed29e61a03b5d08233fb5c83f34afc83807694f301fed245419e878f80e268030f6f251145c0785c948c77119366d539983f548d21ed60f0a008010d0f9980f3ff008160f6b2142e9a0e4ec272309b417185341c1703e8e6d4d0537))
(br 164
(br 116
(k 7 11 0x3cfc3fa30f103c522078a0ee4fa7a21c710f17edee94383f4f70f0f1910657ee5fc4d1a981f818788843651c4a0e1e262154c3f62301c941fd1d4c0725118b8b37111df8073f06c1f307392777)
(k 8 11 0x36b347150285db7859980f0742dbc8c0cdac6c07b780636a60cc46de028cc463616268536f0f2ec2c038a8948c039bc3c1b0d676de165381c28031bca51c6629c7cd7a0307276139003bbb585ea9922ee8e29b68ac29b8d6152fc0aa2818720a918dbb8150fdad140d81dace44ca303e6447f72fc3e674851dc5d7e01cfc9f4403b780ee2391be15ac4a81c8c0f9185be14554c273088c899509c1c0ba98ee8a419c8d8588f985392c680c6ce4234500c27a7536f0b41))
(br 166
(k 7 10 0xaafc4e038c21927cb0557e4580e3ea078e49384607c998728927ab0d2157f91343f9e8d878839278bbd2502a6611e3c3905b0939485903e45fe1a9a43af6fc140377a0a85089610f9337f0141bd41f6528e072719e4835530cfd60d0f11d6b)
(k 8 13 0x112138fd8581b0f908e540b0a83a981b3d0fc3c421c3c6444287890a1f46a6438461e0780e0f43958fab44872140eb65981d7d4070fb1fb03303869880ae20691c4b484d2707f2a1e271e0bc42c055854cd219c4c380f13309416541668c59910f10f45427130332542a683c33028b8294727690cc461988e4467410b1b0172551b484c274104d078ab481e4d130853d1f3019762e16c20e720b9ac170537))))
(br 143
(br 152
(k 7 10 0x1666d046d02eef1e3229a3c1c0b1b8d2778f28ca307065054d2c0b29837a08dd4cec279152c4514702a6823b82aa66e3a279051e37578505c595704f6108c654d04298c8d2af1e258d20b810b8176e8a6605c3c0b8c80f0b3bc1c68239151ab81941858811953410963b830b8d2af1e0c8ea4d4b0963a576d3705)
(k 8 12 0x136f45330456f25028b86e0983876de234ea161c9fc3237a287998a830a5b7836105b40ff0fc728d2f90a4ed2dbe6c258d89b660a03f3b536f0a6de820b84e3cb310a8b1dbb96e1d536f37192701c376b21c0e1e20825954b12c3f9250e4543cd613672d203a98b99839690994c2e0994c72376b050cc0b4b13c67192255639053f108b05e5c483b6d0cd5d98a68f1cc385953208271e39072757))
(br 137
(br 127
(k 7 12 0xcb8e4b7a58ac14d1c53177709c7837b89fa2c3b14c0c2d1aba158571bde478ba8f08f6d03016969e7e2360c8271e5db343ab82785a3409e3e161ff6e963891a5885c98b31f806168dad15dc54d044f11aa676519a41d9f9c51aee07a354d1caf1fbe0bd418828e8e54bb7df11632028da2987fa581825989f83a648d8580ea587894e2d64058d5701)
(br 115
(k 8 12 0xb3173a87b450368afe3bd9c68188e808160587862028a0a6017f7111825c1c985a781daea4ddc5d0b5142c2f50103fa33b28c754e377c0d808010366b45008f9883df930b1144a85c991a78135d06d14021e8021b352b8def0ba2e8982cb7011f30040043fdc446977a04cfd1603ef242e4c53126a6e229a4c8c25c985a781e211a8d6ea60ea3c1fb7169104ba162e19c6c4733cc8e3c06cfc4942fbe7991a09be1b0088c29cd93dec011ed4c3fd2c27a58021dca8fd88e2783d2c3fc0f036e3964f255d8d57)
(k 6 13 0x1501ff7f03324fd4c0e9f89814dfd75c446ee104893fae8e85b795c5cef009c42b804c42bae87f858411d08a27de57234f19)))
(br 127
(br 164
(k 7 12 0x3681ff929605d6e9623f25668e3385bb09ee9d6629b696e1fe969f2061853e41fe1ed3e45d324a6961fe098ee3a4a06006a6962fb99c8d6d4105d1aba5f23d8ac47258c2b938b6a085375159b8967b5d3b9b076a603a76a6960ed1c2f1e1c40d1a05792b50ecd9dae82a458770aee1f937160b876154cb3653719)
(br 154
(k 7 11 0xdc942ea3d641c23964fec37076f6255d9b291269f20ff19d240f2f9034673f0167e216fcd9d8927b128721eb44eea61fe2f4e4b7539b0e51e9f20668b74171d9ba8f1497ad082924a990852b316e0b534923c5236884c4ce02ee4c7071fd8fdb49faca588f0fc1e0252004a61a8f05c590b1e8cf927e0b8796fbe9616e97bed92119)
(k 7 11 0xb24a0a633471e17c8648f2eac8380100c767a4a06ddc1d0b07419c95ea9d184db0a3936dad682348b20b875a4030fd65dc6c1dc68391d031bd1d2f534ac808b22f723432468fd64742d8868c5c3f1ee34ed4c032c45ea1d5901fa021f9bac91d8f96c9d85a580600a3cec2b1ba7602160b23726010bd4d13b2b8d047a10fb02762b20339ef)))
(br 119
(br 164
(k 7 10 0x2e360bcd9bbf814dde3c5c298b9b8c841931ece48f07ea6822e0ee2f42085de34566e763244cdf172cc462508c4b3630894323256cff36a6820a61fe8e198f036118942c74e459e982e3b7701e27717533703)
(k 8 11 0xfe2e0581a5802d63257a008ddacec0d05ce46e8f03a10f6761e818041da685cdc840b8c91e061e00d1c3d23c85ec396bef06e324f06f36190379b7f0c8312068d4c0cbd51c1bbf80b391b818a635884053c740fc6c1ed200cfe36ee06f46fe01f467fa5ebb9a40d4c5c41108824a10874162056ba2208ea9d18415323405ac2993efac81418b3249fda3ad88e1fa0dfe92a601214b3bdf))
(br 103
(k 7 11 0x3f7be004a7bf4a2a45e3c0b8fd89e45254b0261e06e4b3622dbef821c11b83f62343894fc771154f7c0c82afea62311496a45d74a92a464df4f16ea61181ea63a0da7f3f0b0793a5b12c131f5921650960a8f83e1fa997aa38d20f85804741fb7df4503fa38de8d4c4506ea6ff521c864212f4427eb21fc0b3bc798f8d2212305ee927f534565177b)
(k 8 12 0x2377c941732806470362e05d4c36061fe4686c7ef7c3bc68e43911e377c4565252d0a60145076a44512ced95ec08d177c8f228464b47d491eca2e0a977084041743a9efc6843a98bb29b88ddf03ab7df3708aa64396a4a0fd4c521fd4d142d42dfc446421aca0ca7153872243ba725a9175d0024245778213f0ba422d43515940fd748a01a99788067f1ba9170427e22c58a71a298a63b522a4ed6e1765377b19)))))))))
(br 174
(br 127
(br 136
(br 195
(k 7 11 0x27ca64340aa7ca0c2ca5afb9b60ca64341d4b5ff0fd24c960a42a6c559fcb1d361f627c9564b9af481656315371e249b26d3f41f4f99301aaa63cea5b689f25d308aa1693d6e4616fd0ba4a61a518e1f62fc487f8683fe44b14740a8e80cd89b7d23f2c5fa63dca59082a2d2d42aba17b934ef759332c0a1f61f8fb620c6747e4152b02a9f22fdc74b5b)
(br 177
(k 6 10 0x24c1732e4c64368a34eb39305096259fa24743fb226148537e8b42ab67a2a4bd43fab089d0f14b3d2ad661f78e13e56ca7169291ac599930301f67e0125d5c07d64c944b5b0359)
(br 186
(k 6 9 0x2356605d3c983205170d52e02e245a15a7598198ab30fe5c651d590743505ab9621d654f)
(k 8 12 0x518309f0e81e28a85a0294e3326591953c1ff0783e6424b9b65524cb3de9f61a15288180a538c8ca2e1e9122def0ffcba55a70e9324f9b30324c3a0c9aa7878be8fa06a3ea890327afc87d032d00a21311746a217d5900b2644a788e10ae8badfa770fa96932d1269f12060bc70cae08e2acd883aa71bf45a1a876253c472e8badfa0ebb8b4931a876240c3c4941f92e4fa361e878742cc0cb3593f016b303b103475941900f11d211bf42ab6062d806112159c51f))))
(k 8 11 0xa4fc1e0f8b23b291d3d074021d965748407eb2729612aef783b01a98e4031daed4872164e4115d0629a55bec7ab802b8868817100b56289086be8078928d8e2511d25ca2426203c42a64d2916cda45a34847c055436d5876223a8d111011f0b7365584564e49317c80872e4dc46410822b6a6063688436f285fa10e58cb88c19b5b3b4b03b2c888fdd7dc7d0457dc530faff87e952b5094a56c8d16a1dd144818fa1f793443d6fd449d91a1159215dc5))
(br 119
(br 145
(k 6 10 0x3b8ac5a762278496320b73676258cc694e05b8a3ed487e8849fb29adf08423a9dc5ab67e6061abbc1f1fb83a1fa079461f1d213f34f)
(br 136
(k 7 12 0xe0651c0f4e3f85b1f070febe6369fccc3ff29e0baa2822ba88a5b821b514cc228688a5a118c83c680e15f64474d8faa2449a38c8b6c4539fd4cd418a0c3e0e2d83a7f59be9983a3fa983b668eee2ba9c3f588667bde1ff8e8233ff12c673f6feea061a8355ff0fd0acea1296afb819351686aeafe046326a2b3bdd47d2d214f)
(k 7 12 0x5423bc8ac053750fd907451f0fad90ea8ab76a963c8220f07538794d0647c0c9a822ade1bb8965a79471dc3fab0bc99818c2890be6534b20c96d625d58181187fe7fd1f2983ad8be6536d0ee361d1bfd861efe8aea08911229a8fe063a0d47c7517d5122203c5d515fc3c1f5538337d610648c812d214f3f3)))
(br 115
(br 146
(k 8 13 0x1543c0601ac8ba9e195649e0f84ab2791f50707c012900564294f09fd206a0c94a301e6b6e2fa1e43c7c3c410ad9640d43442ca0f1fdd5140fe08953ec4559d5144b12a79d8f98085f434520d9163a3e020e8fdd4003cd6df43c43ee2fef21e00fdd10d1e4a484e110d88e28308ca471118f8e8a27101e2e23e1fd73c3ea461e9f260f27e221487f59869fb2807dbfa9c7e4711281f647b608c72fea71f0f17)
(br 136
(k 8 14 0x224ba1595514291960d640f81a4ab24d96c1f12ac8fa8389607224949b038559b30dfc94bf3a9867537e91ada283e03ec34a4cf619d87e9a08d5ec5647cc1788fe3a0207d566ae0e80ac96203f48d5c459a80a7c986207d26bf9a9f875945c3f8687d2935075d423068a554550c87e1d0d07c0fb1fec434a7278cdfbb7e8059c868a7951e874059c87436c42325c7627dd892ebf2149fc868ae5d193509a323ea587f246aa3ea7484a6225865f43fb2003efb10d174644b11aaac83a07c3c3a020660c237da9778d)
(k 6 8 0xcb1aea2b4b11b521d6355c590fa8f23e600c685d957446ab813cc4064c0799662031a962340d03fa41f33101715d55)))
(br 103
(br 155
(k 7 9 0xba175947c044c48318bf8ae8020188a7eca5a8cc446cae83ea19450f1fc507e627289e11317fb02165042fe1e060fcf422ea9a1127e2610325042108443dc40f01e0642ca045fdd6a10874b9110fc51f3f3)
(br 171
(br 146
(k 7 9 0x78adb5f3598224f019282203314ca420ff078a1e01c98062ea619e1a0e83dd5fc679691e30c4694348408b78220fcf0361d350743dd56c8c1fdb68330f7f26c0fb3a9fd8699e7506271c35688c846408b78351107e780c1a8d8163a2247419e99dc0f11d7f0f755b1f)
(k 7 12 0x421dc7d62d23ba5ea41a83eb62078741f635010d45626c7ec7bc34b12ff818cd94a1a46426d191fc31212d0caa618a0c8c0086ac46a11995dc7d6f84708febb06151c3624a1d4743558884444687dbfa985be10423227f86ae9183538bf81aa24741f50abfbaad87f61a2ff8b1d944964842f35b191fc5))
(k 7 11 0x1884168183e1f67e1de10065a708cd4870a987c3eccb128d61f62985d07ded8ff08c8af140f1641343ec061aca05e2d6fe1e423fa9c4b86afea607c2099c535132461f2687d869665a1741f6fe3f03ef146444fcc085948f57bf0c33511158bee08bf87831191864a378f822461a427e6021530fb13e4d4890a8fcec4345f93e54cbf2e9286244d68f8ba4dc4918c82a312de14f)))
(br 99
(br 167
(k 7 9 0x7dae9f83e3bc20ac235d6f07eb4e05b787f771a81a3786a437a587f539a88e7f0b68f4e1f7c21fc54c4a07d918712135be8115ff11d82423ebb8a3047c460887d8420f01f64622ba385740c210865cc5116f3f3)
(k 8 15 0x8aea5d1281f55d1740c3f9f981f7fc5759312c7f12eff843b9d5fd14451652c45b10fe8a76420fcc8c10f0b2e388b1d9fd83f3215fcd8119aaeac808a788bc41a0f01b125d213f301eaa2e9a87e25db1e17f0bbc20fccf48abfe0fcec437a2974ec84c1bf1f31c2fe5706bc2ca0063a0f7f0a2223f160909f9e3928ae2e92c8aaa3f83fa91e0909f98428b03fc2cc151094753f52b7048f864c4986a0f7f074350121e18d4f))
(k 4 6 0x3d7d5267e60199889042063e6933f34f))))))
(br 180
(br 146
(br 151
(k 8 13 0x1683e0e3e8b4941c92cc84b770fecb43bad89f21a27c9683817afb6afe077716ab62d97e86f33f9c9fda48318f51962525a4a0600d4c27c8165fab63e168fe1ae1b88038a0c5dc2c944700e6aea3e99ea65b0a8a5182f900546bfa034d2ffc064a620226a1e82c0fac1106ada06a601a68a8709a98a8c4510b7f9c24510afe81d6d214b49206fa2d6440243d18f8c8521c8f9065301e26a3990be87d731f7105)
(br 115
(k 6 11 0x1ab852398f8085b7f5e8460eea0041a97b91d561e757100e06720887f1f303ba88f955bf8791a2823bd07c55b3af100cd67d8f917)
(br 119
(k 7 12 0x11232de1bc640fd2d264daf8b79d5fd2416c8c3e0e05a220e16b0d1ef40f0cca61601f0c078e0de9ba23d5b70da417c41d6c536d1103e0e6e9ff704c303c57c6f5fcd5d5140728d1ca30391c6403c4ccdefa6a1863d4d29988a36f7d1ccfa191f770390f12f8b7a487d33064fa8e2d56c4b7f12e1dbec42daf89140f956fa96e25317c46945357503)
(k 7 12 0x1740fabf88e1fc7f05dc7e6288b781fec50de1e24a530aade3e060de325f25e97a220d47f6bd232687dbdfc3f2bac8c5530e47c0c07b898a2a0883cc503315d54c6f36d8a064a0845a3b8d56c4416cd435211102ab61f9e2db78089a82d6c0f30d8e5eaf89abfba9183326cd5fc299c5d4353aa7ca6c343ae9963b67326cc56c113780c7f75191f4507))))
(br 160
(k 7 10 0x19e97269e1753c1c13df52c3eb8ae8285d4f2942200d3438d58e27afa9600af48f3d0051e620663e0c949c390050609dc4018d7d4b1864f25118470613f441efaba0aaa14c0569630de8c872c93c320661e8cc42ac781953a38307a1e5185948530ff0b8534f0711a0b19371cb1a019c89b3f7312715e1)
(br 167
(k 6 9 0x2714c648d07e6e8d1640a0fbfbbf088a3717afea62c832377f7704eb21907e328ad2dfbe04714054dc44160dc8a1e20ac648ca6eede0857d0f17700c6abd04437777f53e1a9)
(br 125
(k 7 12 0x938020a03e030a00938138191404df140dc547fd0dc9e7ee551f11445029bb491a2f90ddfc468f82bb91a0b5fcdc0fd4f53df0be40b08efaee3e9b8fa15270302d140b520a43e0a2847e14e51f43f42552701e1)
(k 8 13 0xfede6287577e18d384e18f90512493190293807e2839c20a8a0c87d4b0500326490de32632052700fa4ef85bc20c8b7141d141f859dc377f0390385138fe6f52ef0024eaa0a94c2ca4bb81b8a85d481c98c29648a03c212e6a16229641a81d390a377f01c52f54704e3e6188384edbe103e4eaa0c49c1f72b6f84438f8520a042e2078a8be90e3e4eab360070a01938777d1f47db129c19bb780f17709d362a015621b878bbc1f0d482c9147dbc3a9dc7f842ea78454f550eefa038fb782aafe8ff0cd87545374ee6e00a37eb77e183df1d)))))
(br 186
(br 96
(br 146
(br 172
(k 7 10 0x469208f04eb269e305bc178b7818b8c83208c653c488556c239d47e492328a1d595e41c22ad8640861cbc5dcb1398ca7afa5591427915cddc3ae98eae61e3223c8c11e48a8ebfb623c9d74c542ff092063aa293df4073a80e8ef210a1c668e143caf885b453cde873711148c7326118e6e2391705)
(k 7 10 0x7d1ff05f0d88370d26892370b1d0777d85384171b868c9c20d050642dbbadc341c848b11a158a2f4854f2f5e428cbc43c41fa6e6a3a1cc1c0702918732abf80e37c37102f1a3190bc5e61439878e29088885314842e223ca15d40291a140fd01fb3e46852104326050d41d0a169e38b144b51c28354f0b372b))
(br 152
(k 7 11 0x1411594fca31d0fc071d9b21421228cc186e2f442930a03ab37a2127471377a4d83f7707e8c909145dbc7708a1ea4876ef0afa038143419be8969ba315b02c64e538fc832f7063a23f3b09c7f8d00ba29ebe03f5f54632b18b87d6501fb03463a33c24680fd1d4f2c48d18e88594b1d2755)
(br 154
(k 8 13 0x58057304e92b242015cc770aa8ae7065ee1a63f2dda104e167e0925e25ea12eb2bfd6f705e2b25eb361e892270b810b277912a8aba63d0fec27610685c1909d81f9dc48423f59b70770da10b33f9fe8ff8bd1dd14ff43c43756464194913859f8e61e03ed64aa1de6c44858cd3816772abf859155dcbc524845c084dc9eea05a49e44f3c966373c93e0c373cdb89f3653af45e244f02b98171ff01c4933c9f742c1543f6f4897521591d)
(k 7 10 0xa83eeca397c151dd304745857316e1e138e90a02c9c743f46211a168421c644e3a1e4d307e938ecd86a3b17a8327934c9c751c3ac28dc074bcc3f429d3275fc50058ea7a346468908b2d11d275501))))
(br 84
(br 146
(k 7 12 0x384a30d370214f491c27e2e06b84dc640b02f840b1d1662e6e9b9f96e3d0fc2c3777210702b5ee2f362842a797af21b43c4dcd4743700fb37794d05b838686ef2197f2d8b9f8b71e45e673a32a9fe86e58bf8fcbd0b8ff4bc5dc374541f8cdb8fe3c9fd1a7b8e61b9e4fcbc43c484445b10e06324381d3c2d00c1c0ea69c21662888c9b887150cdc24f0b8557)
(br 160
(k 7 11 0xb60d0ca141100d84722dae80b9b054652c9c0556c4987032a422326e0aaa400cfece82a1b814224f9d3fd10b4602dba7993a26878b7c27153d0138acfecb94f520de8d6e7e17880e2c8cdb8db4606e5e27ee2bba17c20dd0b934f0648f2e92d3c1c0c81d74754b05bf)
(br 152
(k 8 11 0xa03a474b270969e035740d4b8d074041554249649c7f37114450c9b849271b9151cbdc24c28069f909380b22c0833066e7612e141d9652c9c079d1838324724547066e3a12cec9b548849c22d08383f451901f73219229b8bb791e168551e2280b1a359bc197b9a2067063ce59b2382a688fddcab06762789c0a02ed42a6ebe06eff3a3f9fe854a10146fa25989eefe7eee5517e1)
(br 164
(k 7 11 0x964e24ba96e2200eccdd50a49323e8eafe2334e113702e0e3cbadf8018ba0e322e0651e2f0a05c0c0766d2cec9c0d4ec3503110ea76451d3f9bb78160528c1601af87703059dc283f88acddc922ddac0a889e9a819a724859b88f2f512415035f28c2a0b3b272747fa50844556e17e9c2c4ff596c0a16cbc46a8f7f7717e1)
(k 8 13 0x6a97c50b2a74be297a84e0d687142747f084ee162cd843027602c27a1c5b701127d105819373c97a8a6a2f56e0a149a2e24eaa3a10942109f8428a0e10874dc1d964172cd087605ac8ea59a63f0ede8b21d212702e32259d4141a6845d6e0f7e0a40356477a2964e02e1aba06a582807434157423a0c9d2c855402cb7214507174058866d2c9c4b12c644b2dd141c5f2537c50174febb80674aa0273fa39d3fd275467a43ad41be88375f3fa30be165)))))
(br 108
(k 8 12 0x314cc034719416b2f09ca01e0e285a9d3e8798f51c8ae07467e66e2b537461f995a9b2b07e7b29b49e501549170750b0a9f9a2ad8654e858e53f31531404479fe95c0ff3f3a30d315e41c4d8b3824dd1b295a05808166309b2c8ec387a4346cbc24788e9606a8c5947e120432be8d1617147015500b875717408cd80998033fb00e644b9bc1c527194aa7280d550101652aa86b2f0817194f5f4791c4ac2b0fd01eea793da30ca4222878231c87c980f359878baa82aa7c985c2b370b3f305)
(br 102
(br 119
(k 7 10 0x37258373b0dc5ea40fe8e1e15c3bd635914bd40644d92f95c52d3d49b875c3c19b28e978a31458d2a8ed4ac0313c7433c5571d6e52f112c75d9d30875fd20f94034fd3d3943fec421a30f3f3)
(k 8 12 0x3c93152062e708fccdc0e83f86343fc27c985c32faf843f30b370b5758e83f8636b45d0ba2eb6377101faa1548b8179f0ab87f1178d3d49be28c822d4b7952610e68a5711404570bd4c8e282e17c347ff1a0c8ae1b5a229180dc107e20badf5865bff8b8dd3e467178427858eb8a0348c72220dc358aae39439a3e928c8445b10f3f307003e1a9245c200696e15700cb2509d8084b3ba9c102ba7cec89fa3f114e1f6894f99be11c49bd94b19c527))
(br 146
(k 7 11 0xb53706091c98c123494f00c3f1db15bc5c32da9b8c84b5aa790ea30bf4be76ade03b469602cfd45fb6a6e0ed8a37b5c10923a96a29e4031b8ca3c2839370c80f930b918b6068b81a733713cae5987c9b882808b636aca2c43cca9fe395ccbcc2c2287acc32b99b80d732c797164407cb286f0a23a307)
(br 140
(k 7 10 0x3884eae1bd481ed21941f6a7afa1ac1c01c4e3a5e696085536a6e1609d2c07f2857e56b3a40b3581f9450fe50d69f21ae60e108851b85b28e627b9cf3ec0f1210fb5910574b271221a02ea4367ac0cb2afca0e2580717138de24b22d19b7)
(br 154
(k 7 12 0x26c1d740701a0e0a960685bbf942b74945070493b01a5c291e03fad4e2c81fba211ea483d591d8ea59380847466d40eba8347f6960c87f6ff4507376f0164763aea0d4b2712c3fb06c78c80d5d08d1d7506a582aa807ca3c1913affd19e8166070b6aee13d1ce88f1955e1)
(k 7 10 0x13c3900d8d0501ee24e96aa01ce51e0849c3b27c2a58734b038210bb5376f28caa0cd68fa50ac5dc19a38514677850291f085d0701444ea02d4b178505b0a071c464ddbc1b8c88c00ed4f45a9d85ddc9d358bd5d3470bc3520389e4d93c0e960a066b4a385214b70523e157))))))))
(br 192
(br 96
(br 146
(br 115
(k 6 9 0x4f0e61b72162c5b6069f5cf2c5b04461b9959bcab88b221c342c0ebc87b28c10023e607006f56d141a878b80ec14f23)
(k 8 12 0x4f331b80470408e587d80ccc0f02d8a22de2e1f885f665d595ade6891e0a78de708372d1e6e321b9144b4f0ec331ba280d6c114d4040307a929e1e2795be866f20fc50ede37238cc280238b14445ec2b143cca046158a078b2cf88172481822b21181ede2b1cc2f331774501e31f217089966123a2925e56c08ac93cdb39a28a5319b2e57f24797d8947908d14ccb9713fb0d08cca8f0cb238a709887e2c11948785470f1907))
(br 140
(k 5 7 0x796973015451dd30273d1a84eb2161e889851649f840b371d65)
(br 154
(k 7 12 0x5c1417190f336b7010643b0fd649c02164bc45b2dd641d140ec3217be3500c323a6ede0741d0127551140b5f902ddc275917b816229fc81635772c805310685927299b04fb15285c080292f7c19d81e20687e49f6ee295642c5c2ff4bcc2c010589e1b9d91a3a95694690d7f3f9154817d0f60d7e47d40b85c480a27591de1)
(k 8 12 0x23350310d0c465141c18a28620e8c4bc634144f01fa3aea778506a8e02c3f4744287ea848ddb5f2708d470a66c9d541b8b16898f0bb8e10d47889452c9fb481db79380c8341dbcaa8a0396e326e2de84aab502b6e0557cc49f81b10c56a7e0b2154f0fd2a8ef08583aa28688c9aa78313b0e93f0902475b9b60fd1d6f2a80ef96e0c5141cf25b8461647cc0e63c20a2386fbba3819b55fe185ef))))
(br 90
(br 146
(k 8 13 0x3e645050bd4547851829e8518a5111371903271050b30d45278389f0a02cac3511374f901427959946f1119182089b8c8321956dc417acec42f7877372b05b710511e143df4089b81937092190347850b2794905c0f79194df3ec9f20e9a08b829e0c82f524ff43cbd11450353c1c2283876de1465a7dc14f85164171101c3d0770d6c2e1e1581d829e0a463793c0fee4dc7705a6d729e5606e0627ac8e94e4f0b650db2362b58e251628185a0db91100373518789547f1e70c792780cb100c3c5ff6ddc4508e06f24f3d0f25)
(k 8 11 0x15dc457546d48ea4fef0760aca0663c3b3709a25370b2140b37a91746954876161d8e9bb290a0ee3c9fbdbc244143882aeb2aa80703c4934b2c8a281948c5c6423071949d741a44d3d1d032764d1285b29be282c8eed42331046b90d18b4ef8ee69164f469027034d40827032c928b5a38d3d1d653044a278383531068b2520a2780c032797d81a23c79fe88e4b0a07a06595f1446a253b27efe1))
(br 102
(k 6 10 0x175c2372146e17be24514ba379bd480717c9f84041b8c10d4f900422044dd3460a78dec7ac6287be8c80b0d01ef29a2293c8c1c188084426e9a8c3db10f853f3)
(k 8 12 0xec3ca387f8790ff0702899270286e4517987402d95dfc2be15414fcec43bc03b662e09549c06f081a7e60a77d60b73e69045113f3a50d01bc22a8db5b0ce9434fcc148c0471de1657789b3ca38093800bbc34009947cd1f84650b61a46078b63701713f3057d00b379b82e3485946552b5f477859409f851c13f0aff781d93f084d9d939e554049d5183f158868fa562daa8280200be9b8158088e3311bd0c28e3303278110137793f325))))
(br 198
(br 96
(br 146
(k 7 10 0x33d146eca1602a1406afb816966e220081a32c672203dcd888e284d0f5c2063fe028684d376b00537cf0f40c2c30d14d4850dc757f3c110aea9607e866e61e206023a00816ea4285c490b858880b1100e6a0b450e6e20b05372b)
(br 140
(k 6 10 0x1f437068b2322c938581a6b6887479138c1273b9b3642709e5c567604eb27e2b2f504e2a3a8e1b82a4ebe021e6f42203a288e3c91474455fd302f12ca0688b0a79730f)
(k 8 11 0xb21fa3a42839472f8749e840623e7c20a235dc053b8307785e147043c682f0aff786b065142c0bbb80b2759a10780b4b0b24f7a3d01dac741741de4172dc0416fc00ce49c3aaa08a1602cfd64ee8e0fc2cb21fbb9d8d60b448d6ee13ac8ef0b2845052a8059d8ca71591e80e929c566f49c2fd0c9b85b0feb2320e8ade1746465508681a190056e1fdd4ec751d590526c3245852ccb30ed081a190b3702c92758c80b93052c80597c8940b814b3b27e1df)))
(br 108
(k 8 12 0x3f30ca7e6061f99982d4707f22da10b476993c8eb2806ae168564d010adf4fccdc77a29e44515834f23cd892829435fc3f35b452302f32593ca6838e12d3c98a70af91e011d59016018eb28bfde01abd898ae1074ae3857c3a573fb031c2ca011c2ca013fb593ca68014b3c85700be88e7098a02dbd625990042de2ae83f2e9002da57c336764e2a876890acaa271df06004ed065f1cb1aaf4a1a7f2075940d0159e1154561b822060bb106f4a044560b5b710fab605cce9434ec1582d145717233f305)
(k 7 13 0x8ae10764e09cec1f33c88c9a42831e1273b470dc4ebe138dedf140408d141d0a39b84df7c007627206476978a064069a0e4346215e2d898a313be1270eb194b0624e237ac1a310c7146784dd5c0885c71058342da1d5cc45700e29b8c8c5370343a2b98a68114523070352bb115f1400d14044b571d853f3)))
(br 204
(br 102
(k 8 11 0x1bbb86eab01caabf451833627838df842f7c0acdc4b9b85e284e0447a2b47066dcddbc0168eb71937006165f087eb0b08cd93f0d484e5d0acdc1c93afc01862326e0f63459019c93f088ab8110e1930ff096a203ffac2f053c02f84ac0c4fec1d5b0b11371908a4d059583e032688a1fc74dc2c4401845fcf213c5823e8a1e0e134745a8e8884508d292cac7284b875fd00d3f4f46b2587f8872f304b3d875fd1f0f853f3)
(k 7 10 0x1f980f3f3030fcccc9e03a3f37d3d3182f33f30b3704f3f30b13cf3de0e18d9447a3f787d3d3182f1403a5e6a50b652342fc3d081a220befe100be16555271541e8aa3a5285b280b1f511b421105e8806b3dfc200c3c5ea4c3d55de07fd3ebf61d1269e37950b3f305))
(br 115
(k 6 8 0x1d89574aa0aa3aca0769f657de04e8e13afd0942552b01e10741628c3401790f0e22daf89287c17059d81e4f232b3f3)
(k 8 13 0x79f980f3f3034709e7e66603aca113942d244902cfec8a4f2b02c1102d3cc92060082d149e5a0acfcde4dc1f9d1bbc3f30b28dde1f985af888c9a2f888c9a56229256c0b17c43fb1f0048d142e9187d3c34613147c9af20e0074c3a00d083c4f6c81d2b81968560af857c3a575903a02f855c0cf24f5f12509b2f5314aabe0207875947c0e95c3bf8402be328e95cfec0c2587f8025725004ae7f6b2794d075dea905602aa02d746e18664119b01c5094b64f0da0deb12cc8ca5080855eb2b9be13b27))))))))))
(br 146
(br 117
(br 180
(k 7 13 0x60b07751bc108f93472aa8583fd0a687dc41d435542843416fe6790989183855230500e06439863a7186b82feeb0a021c88cbd21cdaea11e78b112934f43e070a860ee7f170fe6202e23351c0eb510c3101878537)
(br 176
(k 6 10 0x10c9e2180a9f3e2789f3e46218e26f162a85835b50269e09a18ec28058fc096e3bce93e9735388265bad92e6a71b114d3e0b27fbc53b7dd0d3b4176a0996bde552965)
(br 188
(k 7 11 0x753c80d051d4070a860280a3205a140d3c2a9baa1310d13ddaca1728a82a1623e140331142621a508a84640c2b5b48751db0cd48603132acab47992805239bf7481e3558f9c64661955a6133b2101)
(br 184
(k 8 13 0x8f0429f6227c2c34b890802aa919c403cf85e25969310465e20148d5419711f90d0269f61f9b510b0e348b9079f0d0fe628501dc4c10c51c8c863c04870aa0e161542c7c0b0b20e421b90e05ce83d89896e552694c2d1c86e9a0b692e56e00ce954844e9f4b7c75b01c0ae23900f820e46fd235b1f88434a0aaa3f20387faab04d5b3fdb3c7014e4018394a0aab621a277045ec2a3826058f6c40c77009bda8ee3d00f83b48ffc386e27cd23fe2e27d818697255ed8f65)
(k 7 11 0x4ba18069e1880a85430c4520ffc7a7f78b91f0070b77ee9889753016ef1ff409de3538cbd88694b85bbf743427a5c4cddef2965034c7b97c41c7cc1239186a9a38954352959403d289ad262016cd5774346501cc41182acd54a40cc59c40c6e41c8c43e99026213858f01)))))
(br 119
(br 180
(k 8 12 0x1a4a121010ea1288e34e467010b12e060e23e1d0326808a98e269e98e3ba5cf4bc7716a4a01b6c68617775392d4071845b07ca3af88f818978858cf5b1f303ccd48c33609d9429a02d6019dc08d1dc4044737170cc5a1a7b4379700a8e751f0fc50e07cb8c7f2407ccbb94150fdad881d75074dc069ada4699e282368b41449162724d6d05b3d0f92d032501e65e69903fdb61f200a7eecd6d1f2343)
(k 7 10 0x10ed28e0204f1f1307fbe06c41fc5c1343018f06b3287cd8816018983d153580da802098877f01178fa11346a1ac0815c70262a6b6a560a8d61ac77890182b2e3e862603beb03150da3e0b4c4264a0a8c41513234308e611f2056a31230cd26753b6b011d))
(br 115
(k 8 12 0x2346c1bef05fbba2958b28232f306e7c0432a381a07e42f19d986809184a2a918330c918096e5506646023f21691c00928ca19808691c7d08b76516ecbba3294958720aa1a0246362e19d1c012d0b30d1f01788fb979c78ce1a0246328cbba29047024582e5ec4ac3bed954068f8982355011d0b41cbe91a1fc90e4ec0bb16d0667247234725a4a6098eee2f19918da18caa10cb2e8150d88234f23446023a008862d3ac6806cba185c86b380918ee33391b6b)
(k 8 12 0x1d1b8a6251183865118b8c812b5934049916c4ade4f07436021600c7703ea9a17a1690356d4701cda072e36726786bb10303e948365c842dda89b1e0da1476509a0209a368626808587d062369a031a08d5b6d0fb9e750de33694b81cc8d9c8350d0b55b47a389a1a6ba109a5214836c48594b40e8081b64874051c23b28365088e42d2029a0211f70d0698fa110a3b291e17dc7dc0f3470d19c1a1a8a82c6c8f11e5c84045c0958256de27862553344c74042523f346f5a9dccf97c11b4323af))))
(br 152
(br 139
(br 105
(br 96
(k 6 10 0xaa1d45fba1553c4fda46c5b8f47515d317291478bfe8ffc7560e6b48780f15530867e03f4dc6219fcf94c532ff4d3c40979884a627b9896aaa3a13e1fa61f9895a0d656901)
(k 8 13 0x5316a06c489e862d2a45405843e87a9d3127442690d0d312431a565c4063c0ad482aa656a6c76298798583a0ed481e73e07baa54c05040f46c9f0ad4e984d3f0147e028b87eea390f6901f25ea0a9a42f534c78bfe82a219eadc152c87f83f20f70a9a5ff45fb26cffaf9824d4df814ffc1a50c9f7e0eac4d25f9a1634c4f73fc91a64f73f9711a7f21fc8bccbfc742f107b877a605a787ee34c3ca9699f9ff9559b933e07f85c238fa85c6a8f5256085f9ad2025d924b22d11cebc1155391))
(br 113
(k 7 10 0x628ecd0680c794b224299437811a418adb340e45b40761c051e2a7ae4407b808a9eb07b8587f8a61f808031e4586f3f4f902fae44c42d68d4d1eca325c80229804fcb50085988b6073901c37008ac281ee66cf8a78ecf6561)
(br 109
(k 8 13 0xa7461668e3c47668ad53a3412b6441f83da4ca0fc7a55d92c8554c27c688eca599f808f8013105837b8f240634008fb28c816531d66907bdc8161f8098c88850100d3f011bc3d947c82da00421d18078c2f1e568c48d1c9e8d3b72238c54c68e5bcf5041f86f390f690df3e37b4a8d94152aa98158d0d372ca13f73927e023e4a1e9a40200d4ce407bec99e2db78a8de8616219139e67aacde06ca053b36480a7b8ca0b2cc9fc90107d4f645b24acd771209b66495b433f61)
(k 6 10 0xa8d201209460137e803b20e06aa4cd0f156103e0e07602c25a9d61e3e2adb0a0c80119ad03dc592180cff6652502c8f6519470ad1901eaae322039c47c1fa8ea43e50b416d05))))
(br 143
(k 7 10 0x6e2f01c6eca05a78d20a85ba816d92c8de4f01722ea811d08901b0b28d20f85ba978651f19584476e179bcca1a43cca462e664d82b9a2dc7c1cb72dd2c0f322d42d020bd0467360cda45c942ccd82b6e018d21e6517235d)
(br 137
(k 8 13 0x6620ff0b4688202e056e0646198609685989c44de0918c8389371a4a8225db8a9009f80770e6c0c5d258d2d152ef832b4e36ef66e238023254804a900989f8a66927c05c427a584b93990e32f5b040a587fb2e0f3427c1c98c8864f063c65e4a16198cb27c185a4fb71b25ef36961fecfdd1c4716a955a0bfe6c8eba4a05ef363070d3d2dee3440a6cbd82179289e5ba1c983f91f5244b40b438d2305)
(br 145
(k 8 11 0x608036af6328ca4a5a2dcdc29b88a6ca2317074427f3a8ca470841f560ad9f8b8b624908ca0129b69bbd846118a601651701d018d02e2f5365372d190741ea58a66e6c8747e0cb90c802624787e8d1c0f36d80f69154047c2694c04dc5c4b16a3f0b008fdb82f094f63b36008023e075540f69164048c370e2aa7ea62e5888c2a808fdbae83232d28531926c95742e60c952c478f2d07)
(k 7 11 0x1f9d60d6e961d7741e6329d4fc7c1c38829b28bcfc23031719065192d370011f0048c4e8fd71d4c5c469288c0d519b2e2a60e8463ea0e8bd65b23f36118021d1fb7075d03119369b89b2308e8c532788a6011b259253ff9b715d007f96c68c464eb7105d36b72391245064dadd0240c1d69365181f236e0ca7e6214dfc6060dec3f8c08b93f40c18393b15a329a0f7b70d4b05)))))
(br 164
(br 137
(br 115
(k 7 10 0x4cee2454c1ee2f30109d535d02f5a60f5c8c39a63b8ef0e0f91b0fc41b8707c809280863c7dd222091e5b913f90107c918c7469662f223071c133bc68fe3bd98bc783e63f8b8c7d30080e352c698047f29eed9448b3ad14dc5dcde64095c5742305dc6440ecd91a3760bf846714f4b7b)
(br 139
(k 6 9 0x1043f132b60b92eb846b792a081de8f5e663ccc37016cdd90c499d75b912363cb464b882a3a1e8366f02f92033a71911921d0103b36de8201e78225018f23)
(k 8 12 0x8f1bcccf630a64ba2d09d776f00838b7a08031eba08fa70e46809aede5a388e306f64a6e009ec2d6c83fd1a0e96c8c5d714f1b26216e62f7161636ef71a20dedc4df347b3040429e0895bc0b42cc4e20ef3a674de0918dea511b0405fe3eac7896f2524eba7803332e90e5e01fe3a1609575c42cddcfd45fa0e818777f59e091b78b906310de8777009edc4ef01ef0e99074a360f6b7bb8876701d73719)))
(br 139
(br 122
(k 7 9 0x16cb43323864c10b9bc943b828cdb5043691c143f54c81f617191bc94cc08f95bd7350026246eb8e8c96c8877410ef32cf63838251514c9a0f0a00c2ec75b03ec2e6f1d1c9980635e64763a392d61)
(k 8 11 0x2d0c89a3b83a5aa6c2009fcc61c141801c891b78661bccd0ac20062429c889282ee462e4a33ddcb31dcfdc17bd9b0a980e8fc7fc07240e80892ee463283ea2d3d085922d0fa80a68de08f240429bb84c43e480c7864a980c887883771dd04050026f9f771b4b6442d1c9104d6f418d1bce4392d2448205c9a9f24383e5f48707c92b0c28710e808bb03304cb1f7991839260ddb78c1c90fe41f7991d0191133222845cfdccd4d9780707c9bc2c608bf6b536cd036d412315))
(br 143
(k 7 11 0x184cc03a9ae85d991750e0604f5c1df1c4d741c231041c09f299d8296338c341133308226bade37867bbb7a5807772301644bbb799817c48584c87378539d07775d172513287cb00f0411b083839031a736160964a91030f903a1ccc66cc932c1230dc063783e67401d7dc5e87e583255d15)
(br 133
(br 122
(k 7 11 0x1dc260e09d531f738838082d851073201050775326b08941d2c130d31fa7b89b7e86d839288e323ea0984ace11cdc481307dd4c1c9b238cbba083316c281601bb8041414e1ddc298e808cc888e0b6145307610eea6320052c3b87674e20e2d2537)
(k 8 11 0x2d059a9bb83b0807830047705c18e8ef0713f3a025e3bc1cde29a7c059c0137906db12cbb864192cde7a0e260b5b216130460a3728c5d37ce83bb99e1b9a87407c90070f3c313a0f42169bbf808b9281bddc6f0125370046e3201648879fc8083e407bc88ef1e61878532401649282f0fdbc042671d4ddd8438bb9185a6cae4f42fef07d40534438bcdddde05e7ca602619b27a261e3acd92507b8fa8b4231067d060f7770b0747))
(k 7 12 0x71192f983853192246e4483928b8711915017253711c4625928382a197651e1888c745c64b405f24711d3711a9e08c962dc90465364e0bf8b85a4f0f41d770b86271edc937192dc0bdd1c2eb7532691e46fe1bac49a47918375bec8b54c74391ff8014d04d6fda0b31364ed7726894475bf5b891e5b23c9077b)))))
(br 158
(br 137
(k 7 11 0x182b64618982464c8b63fae32004840f8b4f64a0ceb87bc87b8d6b84b168024a0f8ceb9080d10a39ae762f1b370061a3d804d711823993dee8687b910f8c43b8fc0d88a484910196e4fb38096ef66b8cf1a118ee9ea6a6b886778d5b235afb23e1e234d4066b00484279083cfe48d119684a234319c762f771b05)
(k 8 12 0x1c4a4301c1b1a61b99038b721010f0d06721014305057da194840711ecbda1f064693c1e26034841f6ef65b83e07670770d769b82d1c0543132320523e14670703207dde1417c783a6a3801370461a250511e150c8107c0fada7dda902098fd8b5908016717877850bd45e0e0385a38138502a18411dc67971f050419d3d09a5eb63b9cc28260108cbd4d2f076b1b01a250262f1f7919001898fb58b7014c85e3e1a4c8722f098f928281f2f07fe3e270a116263e0d0bc6da087c4c9d2a8e59c94d906a0c131f47070fd7))
(br 154
(br 172
(br 139
(k 7 11 0x1a6640c3311b78066f1ae4a470718e5584cf65c3d2987b3f921eb480b084fb0b4140c236f013230d0135f73f735cbc0a4a0e1c49413ce767cd21a02168cc010b5a51c4d07bb08c200a382e553325878f0d21331d56020e369568f0a0052e69470516e1a719bc2e8e0de7a24899c66f69b938c2e6fa3253311c130d231f)
(k 8 13 0x10e32f20344a7e7507034a694cb92ef6c185d6e0ef6298a7921b61a0e01c5dec7b4b47b482860ae8cf5d12d1e5a2e3203f06c104cfc13753041fa3477b04c2e3f5d076f0b45b8f8c817d34380b86a5808c16b05d6e1a251f0521c17098f82617018507c0b2af681655009c67937b49781287e7ca6020c3c7257f07fada45c0fa38028f0f82c8fe309d4b5f9479e928983eb804c7dac1c230676f19edf824a9602e4aaa1bc944c1f5c05e3c960e02667254b47b780de7ee27724a3e6601c099fb786860b7e780e09b79f85507d7255dbb))
(br 196
(br 117
(k 7 11 0x1dc026e0436e6e439124d0b7256c5c6402fb60c0082cc51c77059922ca6808b8da21131836a109883fb1f2586db8388f6f21d74330cbc8210b42ddb060a61a878f14d745286a1c423e2e14c16622992c3e1b6e0e0a61a2e06fd53070d8307db70d4b0555)
(br 122
(k 6 8 0x6e038ceec690bcc4b6f93485876408a4bd43b0bb48088503a585e23ff0140e7ee03d98f89eb8039c8664d0cc0e4a02c20261f20e051faf)
(br 157
(k 5 7 0x6d004064b0a0082e1289eb8286f0b0552301610063c2cdfe44c49211faf)
(br 167
(br 87
(k 7 10 0x5b1e0093e29e383ae87223017edc998f8460ebb7603e0a8e4787ccc0bcfe63c8ebc16d18baaa1f28c3f2e05e999263bf98ee0b31cb447863483feee0b39031bf46fd31cfe47d4472e937645d08f0c9aee1bc72586cf459438e5a03ae0961fbb3309dbb4b0499d4b0f83eb855372d05e0e4399e422fbb5d6f)
(k 8 15 0x851924d9911838134163c3f324cb35848f0f91d780e2d086bdbc071747c2114cb417a9aeb781c9352c8fae014de9602c796cc8085bebccc37a987d745a2cf5e1584af0383fd13008a6aa008583fd1305505010ff44c7fc5334858021f21afd3f9055019f4d1bc052eaa8c89e6690989fde31fea982c010f90bb918680702c809df0e3d1f5c66479685a198f8a60faaae8c83e6f5d82d850ee2d5307d76187))
(k 7 11 0x168520fae378eec35e0b4d92c8deb632006ee770a12cc40b0f93b63c1f5c23e7c0447808033a3fe47f687a012105d780700a59bc07bb0640a2a82fb40b2f02b37190281601853b0533719b7d702c4f3211a6aa13aff2ee5623d3ccb355019f2cc020b69af0d4d)))))
(br 192
(k 8 13 0x1a6a61ef4c041747c94864700eaaf6161dcac2d155dd4cbb0e2eefa05db869449de85547c2bcbc56c6957b8833175baa8080b2b02caaa602e9f60bb9176176e08c662e7b551f016058beb8d35e1daa80ee869a60fbb83e4355007595db78a7a6160105cd60bcd6e569e600494131f268f6a6fe3da7a7d80387ddc7a3785eb81f00e4aba2e4355016771735dd8fcda9ae058f6bc2683814012d3d9b8bb0c81f5cf69605dbd76ba522a91cd67b0ada6072edbc557b4b1ed74b713d2e26099f56e55b504cbb0b81176260982edca1550d1fb1)
(br 176
(k 7 12 0x2e7b05e640d195417dd8f5882068d1e3caf2ad8cf9c38ba1ed753ec136e94887623b8260392a1c5c8737a19ee3fb417994ed4b529ee805550e45a8e57a1d8858bb258fc84d1f98f2983b0f9ae9a3f20fee9baa6015769a43b1b703dceeef6827536bc17afb1f91342e0282faf3bbb3eee15e72bbb10b13ec43b1130d)
(br 122
(k 5 6 0x103e26008fcda87a2bda404a4a502c0b131fb1)
(k 8 12 0xfc87a1fb100fae005843e1ea1ddb1f5e3b82c698080234ebd563e7c27d8f8b976d7c7b494c3534b50063c4ea8e3fb4160063c2741e3fb4164a19c7d6a0094802198b55407fe75dc02a6168942d6176b4c7c38698aa9e7ba2a8fc808021dcbc5a6ab1e478985d4fb1c55e0213dcfe4ee00ee8f8b9d7047735e558f6934c55718d2c93fd698ff877e30ff7b43fe3f22ecff46fd3014baaa9f6a61a2e1b992ed5a8e229ad8682f1e327685c3ee0623fe961f3b63d1c1a5345cdc1c14c5c608f8eea63f252d8868a4838f557b))))))
(br 172
(k 7 11 0x1789e62e38c7b9247a453cebc508b827baf8928c30d2307b8e908d36ff0a4230d1ae4a233fde30940292bf8fab9175c724f44c33c5ee3f3a601a0efe05dfc3a3f27e003029fec5b5c17921ddd0fc4f76fd2752203b7dabc2eee2d4f353)
(br 192
(k 8 12 0x378ccc15d170c4528f0b61705efccff47e25bc9868284d0d04dbd175bbd8384fa68690c0f8cdfd784e80e053f57b1300b7ece0fcc56a038bf26a58286db80fab3d74640cc975c535d2f41f6f67bd838250cae8338f2305177f04f71bc7d48c1182c48688916de9281f07e3ef741f07b88faf231f714caf1bbedadf829cd8234f729c7dee823068de6336b71f77b05eb70500d1f23af431d)
(br 180
(k 6 10 0x7b19efc57df89f03cc629e62eff30e0771f31a8286623afbf0054f36707e52eba79d7a693e1bcfd3cc0291b5ebec5c34af0a63b5d174d7071f170b)
(br 188
(k 7 12 0x1bc8c8608c7dc5201d3dcc5ed7e8713dc23030afb892cd28fa3e8ffa7bdf87d1dc7fd3dc3fa043eedfe6b88ebee945ca535c46118779fd3f1ff4f7430dfe699bfebed7fc5217a8649788ff9fa7b8984f705dc31ff5917530d17fb4a0f738dba2d530b)
(k 8 13 0x21c1605852fa1fcff49e60ba538c4c6e964ef7e1fddc5c1717896e17711ff531aedea1ae9b5e2fcb641977171f90a77e3bb4c774f3058beecf8688602bd8672511df84ab71d82eb32dc4d018be4bfc8b7bf3245c7fe1c2788a46fa54f3098194d00e9b6602fa6e38921e4cf817530ec0b9d80a074d9f1340fb4f8ba9d99a6268662ea6fe03cc9e2439f14cbc409eca7f44d21cff18439f05c3b77534f3c91ff0079210d649afe01d34afb316eaf0306607af4dc99f00a8624f26fc4dfe4340706f5bbf8bfce493cc57e483f22f57f19e9e6b22d530b3f))))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, true), (139, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000500000200000000000000000000000000, 0x2596c8a09240000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x1020000500000000000000000000000000000000, 0x259648a09240200000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, true), (131, false), (147, false), (148, false), (149, true), (150, false), (142, false), (144, false), (138, false), (141, false), (135, false), (153, false), (156, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000500000000000000000000000000000000, 0x1259648a00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed2)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4.result

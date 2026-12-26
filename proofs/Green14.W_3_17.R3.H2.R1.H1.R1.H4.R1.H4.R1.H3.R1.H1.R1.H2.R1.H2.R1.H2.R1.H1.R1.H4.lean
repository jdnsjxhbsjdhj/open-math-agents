import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 12496 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 156 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4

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
def choices : Nat := 0x402a050547c0c580d04c2404fe0f058500e7b4042e8589050021983ba4270c66419ee1d0d8984e240c01c5a2079c004423183f406f00a87dd8ef7e3e470e84d909f6ee1942de84412b9deaf2431593efa108f9dae319b8852775ea70e2796e0d5d6394d1e0629e5a91874ea78a90563b72b90b63c6a8a9bac61735868da178d8a4d7209399cdb70b287e733a13d3acd2629490d87316176de6237dc07526b49a8b65bac0c0d11e95530541bb2170a025198a2403d9b5565f2295d2e882e90da09223a8572c0659e8966a2f288fa5c549b94e493828ccaaf3216982c9299658ab367ad15abf6398db2ba282f1a6c2379d94c625718564be349c962c3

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
theorem closed0 : ClosedState 279 (0x200030800140000000000000000000000000000000, 0x24b789e00000000000000000000000000000000) :=
  (br 115
(br 152
(br 174
(br 169
(k 6 9 0x17e59e2f8615f291847c47cc330cd046b5f0df338b1b17c069fa94a7d8c65f0cd048b318d8f8bb806504bed62630a2c6c3f5291f22c321b01507d9dc0cd40bd383af8ee02b8803a7152939)
(br 193
(br 190
(k 5 7 0x7f952501b7f0a40d5407ebf8843914819ea1806019ff8032916c342935ef11)
(k 8 12 0x528ab7f87f0a8dcb9023fa49c59c4b0925e179798e8cf15294303897afd81ba286069b46a3603454dfa0346e5c1b38b3807a5e22a5ebf61792c6d0d3eddc0c81859b71d1c484351b0e24230a2c6d7d44310c84631b03bca38a2c3b4a529f63e10c360df0d77d100c94a454a5094d41a5d86a953f501405e9e103abe621cad2978b8d684a29c94671fb1c40c8f8a9789ce115da4a180b74fca7feef113539))
(br 175
(k 7 11 0x3afe251828ee0dd1808da0a50ea4846d548250946d7c0c8d80919a88600bd635810f42943155710c04a88548c04b392eda0489cc8d868670d9984fd04abe1080f5b390c00b3a94a9351b2308612a510c74091399072e41913108a3092903)
(k 8 12 0x3949165c4331c92c1c9e92c06dc39a503c80f59e80201c5d7c8415d0c74075f084040e8194e5dafc8ac1d2ce42430b19c42a1527ee094165d8dac708a8e1714f10466d0b9986699318082171249cdb859710460d3508db52534291cd2c583f842224a434933c171fc033f2466a07a462e7708c041ad445cee32c441ea88b9ff90868464303fc46ce1767a51afba508cd4146e4c30e0cc1a1e222265a94e0fdddc0976770d1707091b))))
(br 186
(br 177
(k 7 11 0x72af886198fd8235fb4697cd49c689d9048d024f48646118353f9065cc51232717b90be4608c5c9d4c35a087f23f3248121795271051f25789c7cc8b4fd97e4b240f295ebea3e2089c248e64411051ed6015044f33b711d)
(br 179
(k 6 8 0xa20706c19cf318453d3bc248c341b48cd41022fbe460e11868081909cbf27a463885a3d450d1d)
(k 8 13 0x366d0ed5e1d8da127a020ecf4740dd388ca7071701dd145148040edb409a5b908c09af990ec046c34710c61a8a19938e20ea282e4e0ed1417275f51f074e4b90ec4f32125a11874a9053972d918b60867a565b3f96d0942d894f50ea6652410ea4ec0043a3e09512335006c04f77c8c0084909993da90723428c3e465c84c08868aae0bb330200f51f3f504cc80a5323491b0d41)))
(br 162
(br 180
(k 6 10 0x14e44300d2c02a79ca062e4e1880a07170643f52fc828e95aa68a2697222a5075cabe728061e23f80608f2923cf7213db8b94c394bab09)
(br 177
(k 7 12 0x3b010a82a4e005ac0b94dac2fd388cbb6b154f02539153b1ac1cdb82659b917258220f8a472862a4e321183fa8f6b23cec745b82b5663398b02e4e07f48c4333939c82a3b290d41a035bd340a89ad4949fd066c4514b117309)
(k 7 10 0x2a5c8c81b15613bc740a8d8a41b39011998393625549d8da5c582a46b0802b5b05140fd029d843491a938e8291d868253b86f7849391d808023184672360e12562e43a9e0242a17f72122e0e1deee07090d1b05446dc8046401c36e4021223c345e3a26205bc1b4548cd445073931)))
(br 166
(br 177
(k 7 10 0xd173046e406b980811c0435ce3c8d11a1973372980a044bdd1a320d46456018f17271754ae916aba01c1a021705617111c475f30c8b1218685c44075f825730d2445d742408c395e611463414528881e336571374a611f1915)
(k 7 9 0x1a0363dac4e468ab981a6114a2a0286c68ab52888912b86ae8480a34457ddb15d1d2b08dad001338709a515c3f90a20e661372014540e2f89d833154f019150553c6c3585041a9fc89e05d3fc1cbc0b839981db1008ba3885417a4066128a03b8ae8ef0919b90d31))
(br 190
(br 180
(k 7 12 0x303ab8be6b9470a6a34b0e3f81c823fd580fec380607575f345817330fed5f08834a4c8e4e6327a1aa9c4cc795c3411f32ee1bde1c83817a5b99328209ee53225d7e8c881ab096e71f4a06220181c01948826700ca66434031049439071d3ac72960fe8039111175d)
(k 7 10 0x4411044041107a50234a06e9405040883247621e82a234a2657423009fc074a0cc1fa7a0d8cd740da580f1b53d11b1911441042e37c228ad50e7ea7a1c7ac2b1fa9c84b0712c046c4408df899efb55d618b))
(k 7 12 0x7752802520d81f151f151b089b272e4a3a5af05fbaf279180150edf85d24e7206228157483d43e2ee27eabc363e1393ce6dc9101e33f61eb1a0222a7209ebc1f1b4b0fec071b41a58b1cc3e259bd4e42ee988ee60897f4995bd782225d7afa8f8526273924430fb678a6408ba79c9380d3fb0ecbc5f51f1883a1739452d))))))
(br 162
(br 117
(br 174
(k 6 10 0xb8e57c021788079e2b293b01b361d834140072ce41d14128fe8c67ee0372c249a9fb876fe211834a349019b004a69fbb1bf89a185bc0cb5c8848287e0fe8e2c119a8fc246313071b)
(br 177
(k 7 12 0x747f0481eee1390138406e899817ea343424a46b08c8bede102e04a3026ad1e1a02e602f4f223504a009a87bf68860fea48178f0047f4d604493553c41b6445e3c34ec378282e6a05cd7840b1b85fa4315012379fbdc8e4fe1c80a588605b4e3511218bfadebf223edbcfdc5e04156327)
(br 178
(k 7 11 0x1c98c6c2ff043367fe7606d4c3a0e4840402a9806048c397740f9fe87e97b81a8da992dfc4b071cc088f98f881d8f93c81a575a0d8f8366339013f034be08a595602022df6dde5046ac110092c146c244698efc631d01cca961727)
(k 7 11 0xe008010d1b3b00415b109c3dd94114156300496764a434901db1f38081d94ad852c62a108045cd430406fc2a0e0d88e434503e427600a341fa02a3f6bfc01190840302121a561154c210c8e92c13846945325f2afa88b3f18c9c0d45ad00e8a4b2985ce4170699408ea9d9723957edd3c43fa329fc9122982960e43ec74144b07ab092d))))
(br 97
(br 211
(k 7 11 0x310ee2a9e0781723316b1ca1f53f07c622a0841f29ed73622c16921023eb160b3f0490f737e3fcbcc028797a8161f98d884a682a07c5484cf017cf098f172327e24634b919153100097beea44fc2c07044d71e01c24d692519f8d62a1e26084539e4bb182c014422f9e630778cdc9891848024fb03d494010853ec0523173b2b)
(br 185
(k 5 8 0x1191404db813ba2fd46949941907e16260747c45ad2d73)
(br 55
(k 8 11 0xc56c0fbba445c22a1cd89643009d5173522c1e05c8c9e62b6322285f358b9a8772e33c7612315b2d0290905d173c2d85f045e4609f6022e765617d8212450be1223a2ee8971490ddc055b144454702cff774414968c40628a450e1f61882e06006bf6e488cd585a033fbdd6b0c48d290083fbc102ced7c842917882de304854bf4161dcb8b5173505b622fd00a2a860b5b1113)
(br 42
(k 8 14 0x148c4d4b7118b71f55f90d424648b0ff7167ea078e7163ea078c42f32d6c40c253400908a4ac0563414011907898611ac622b09058965a0a18a6c2e426c534b74696c583c2b22c1ed61fa1f88aeea3114c45f11848ca788326b09e1ea27b58be01234922c00ad85c2cfc1315065164721a29fd817cf3288c2d0040dcc193580e230b5cc2604036093c8b17c021246924d8ac262a16972128b0b4bc42684cc45a8e4345ab)
(k 7 10 0x16856d610e6c7fb2047d5362c16ccdcc4fb294f0290327915ac0a98e0898ca230b401037304d6b8b0ac434d09813042b459185f7314a7a49362b024cf234c7044c54290139e4f0b4bc6c42b4721a2865c1005cc6b08cca01b984c093619158111f6a898a80931064b4e613457f3ab)))))
(br 77
(br 89
(k 8 13 0x8ee7ea7e13c4c542b4593dac6305b21150b45d3c9c2b10206ced9f1e4e0d8f207bf3958cf8f2d09170529ea60a4840b8bfc24ac541fca4ec073f8d879fc8358087b8be9e1ac025f4f105e3c5f1fd3b05417201670f727f68b938181d2f8183c630847c17398182e67e4246c3c64810a80b85aad7c2fd0782c07b45f02f560f011fd02c190f1b3911ee73c8b8250f00a1221171b2b23)
(k 8 11 0x5c129da98ca074ec2417394304a521707ec92de0b5c13f33908d8295170703b1789c0d0e5cac6301e2f3b01a18c6035302ea205c9ed4152500a1e05545ac15214303d22078da06327fbe06de40bbc844172445496542713e3c5307a4b7871df8dc7439024ce361e150b83ee898451d8782a0a922ffaee0742a423e02b1756729e0864e420b05e27617a787898c100a2e460e56017b50705017813901c25442732b685a8dce48100b4fb57717074ff2d5b))
(br 112
(k 7 12 0x18fdb7a68d60b204c6066a378028c4bf7c4c6a3182f01ee95803b19980f99f741cbc4c31819abb8e8dd2b009ed0db7a6a581459d2a0e5605ed633df07c45950b51f7707dd1306e8498b58126b27a9cf02066a2e1bc977913033630193dbd341789fc8170b230b23923033553)
(br 92
(br 166
(k 7 9 0x27854290f02e0e05c1d3fc310a83a1b38d0c3cbc4bc490115b4ff950a692de1b85c1ccce117854a60f0b40f5584f18294f1da2e4e9fe060a8761237d244f9f13fb10c219947f6b66b1e058bca30f1b00309e73049f1e07a48620315ab6d)
(k 8 12 0x4080f310c4bc7b407988d918274f991a2f74091f684ec606108c41e1956c0f1b09f69e7f6da08516088498918178f05c1eb1ed036b1160fa300c1e3e0f8bdcc44512c0f5f887d43f46214910c54e66ccf01c9c0b18f945309d2c0fac88ebfe82735ad1f03cca07a7888a27ab14d8ce44f0bd14ab2587ea3a4e621d82e9e21d04e0e32cb8d6ac24b404b395b4309dbd24338088fb3a5df92a25ad8b838120ec5c6c172708c1b252db68172703352b))
(k 7 11 0x136f0763fb11b680cd41a818389200c4c1c6d13fc0723033537035b5250dc17f8c9a9f89ea3f0d6fc1a9c9b838e8033f301207f57e6224e066a00bdbce096f04c22081e727033507170fcc39033280fd3d7046f275b074b))))))
(br 122
(br 166
(br 111
(k 6 9 0x351103835015441c0317b8b4479c018231f22168ac013981828483a2d034a211046af7407d436d41417ad42f0f10d9171144b54881fdd470d45)
(k 7 12 0x3f496f0fc49033501403e30cdbc41c312080e3501d3fc71951d805ed31a4819b803df80e7f74e1fd48921c83978058dd44a73bab8041ccc7443bb81c4d050ac451d00d3816248fd04bdc009f914643f0139605b98377201111c6548a66244910f15f308d41235cee446a0cc849c40c11ae60668836231e12065231a12a451cfc18b3932521b710c4292d452f0d))
(br 178
(br 167
(k 6 8 0x4494233281f23285b23393f3496f0ca4122c5636921ca2c392bc10229e62d95918381b3a5bdc2d06cad043e471204e2662e16802b116d582d1f19110d)
(k 7 13 0x26a489ae2729f86a0280bce0e18804367fc0c80a08b50d038a31593ee641419011111a1d549c88d712b2112abe084091127568b841491b849a90704482de2f893654108de224e2e00919d1730d990d49e600dcba9235f208e83919072329a07d80d7311afc8c64f522b0103184990e968016f05c35340df842e0d85c366457459cc7402a48340d2101a933))
(k 8 13 0x1c3fa4e0e89c3881a927ea662287e139165d3f45b8ef5811e7228b84b07496fea4e199088a22dbd7857271088a00e8a2f6f5ebea3e0383a4be71f914c44b39c9c4b3f2a40b8397a29c8c895039980f727aa08182b87fb385e03293284d2909a52be64704d29329f986597673d990d0ec32a501952663a39c44072f15e4e064881a0a662e00dbc390702d82998685b1f07c13ac5f65414b092d)))
(br 117
(br 192
(br 190
(br 114
(k 7 10 0x3f4bb0fa922db3a48843134ea8db8fe0d928760300c357cc139c9cedd4c0d9e8bc0fd02eecb5117f317e475d9e8f9cc8069587e8222b0b03692379a7882b6243af8ce82dc78890427b72d4b05f2251114e451a744c6c17cfdc5e47d61e478175634c945f70726af88330f0cce7119d1b01)
(k 7 9 0x9a3e616268368e510bfbf72fc1a0ea2430e4387f44f703f536fd40fd470973317c505fdc16c3f38e79143afba89e8ca2748cd45f9fb86303dfc4fdd448413bff8afe1010021e633f709ce71459c04ffc0cb95b83d49e71faff54bf1baa36a168bfe751870711))
(br 201
(k 7 13 0x2701c0597b84e326a9703fa72f9a87e6030702d96bc4088fcd40e3f61ee01821279d22c8a1e0f5c4038d9f85918fe200ad8035e22816371e8092c159f98a83e08015b17a8863f60150c4a0ea281e2a5e208405251b66dc40fe908a8167e6a7602a044b54c144c27228c8229ece9083f8d97a80ae95b0b0164e8644c6c008fd86701032300fd3d9b0280bd27f3b0f49)
(br 212
(k 7 10 0x2083fb5195fd0288fdfa488807b879fe944f407136bee424d859167b8a03c2c410cafe8921fd1f8883206c8c7e1e7a6a16c9cab00ca43d51490f5c53dc2d803ce4e06cec4d6b1383a0d878048d244da584d1301710161eaff9c9c731cc043b1388d7ec0f068ec6d240171af10164e26cdc0d859ea483d0b711f305)
(br 223
(k 7 10 0xe21f1145a3f526c0e03110ec8a1d9147cc143c9d2741ff2d58c606d8eacfd444074b825350387b8867607d50e5ee31978684dbf088c68a46dd8f9828987f0181cfc2b03a1f2176f700e1d9a9fba080e0d33710b)
(k 7 12 0x2b0ec4e138181d2f741130143fa7178567a1e1d88c03ad939567e13aecdee4110b88581e3d006274a08863490694826a2420acec8d0e9189c113f0b1f09abfa26c3807d46436444db50500a9e82a1dd8191304c23199d03401410b4700a261e909624f72fb85a88222082d1c108784c110b511f07e6a02c16d4711c2160b76471f31f1)))))
(br 177
(br 217
(br 178
(k 7 12 0x2e0a63e7722214c46bcce707c8255f51f568250f90b9c8210087e876c4272f81739279d798768cff4174711aa3236fe79c0107e79e5478b7b8be4246ac4731dd10f905fadee1e908b932139598c45440f0be1e1f61397d9c0087ed885f8f1dbb)
(k 7 10 0x11c64f4298c8884e2891cbc1424a30f83712ab82b7f672054a64e421fa057afd9788e4e72320e49c84110457ec43d12e56e4e02b44d639ec4440426743d109220a21abc820e4ec1d0957a7cdd94a02d687c2f3908487ad0847c3f9da2ce5bdc3f8ea7ca8812015fc875e41a30f))
(br 199
(br 64
(k 5 8 0x245674163842c0ac24b4169f2a20242d1f192ec2e168e2945fa121905d16730ba3)
(k 7 12 0x218c8165c0e298222e1b94c2f7205e63207b85a585dfdc5704eeca22a0c81fb15d944440887b9a867538fda5c16bd6bc371bc7ec0c82a48493367bfa80a210c87f82745a9f2120a00a9692325e748840b0841776de25a816393fd02c0bad1c95e137762378ab4722aec4254417e8c809b10b03f7a68f840285888d38f78424398085c28dbf852c64046c6e437990b0f7ed124159763))
(br 193
(k 7 11 0xa23d1119e394b0a5b4ce865783de40bc1502ce03d51bff671fb01591791b8a2ce094fe4156ae8dfe8413f96897dbd65c348f05c53958da2a5273cf11e63f7a72505c17730fb02302089f94aa33a77c5f11f371034877f30967350110167044dc07b3a181e010252c0f69d3ee74224a043aa3ffed19e3c2fe90d49)
(k 7 11 0x67443472248ae1a5e128118f2b869484803444bc2f27ca8849682e1d29200c7b58911126634292fd090d0641faf02362122a261c8cc01f2bb090d99d108ebf279010b004091ff8cc3fc53388545f0869332bea0ffe702407b582fded0bf55c3fa134622078010fb03ccd244371029134f91532da23ff999a3320109bb41))))
(br 167
(br 178
(k 6 9 0x4db891617acdb2857cc8470139c10700e560107602e24d9f868eb2084f5e138fc6c0086b9cc8014fd0fc6c0112b99d84a0d838fe0d92cd81b670106c1125733949)
(k 8 14 0x2751c16a38a221c1d1e948b5d85aa3c27a1681dced88082d5dd8a8c58ce8b5441c44182920db112694ac270af4a37dba41786d2a7c8009e8bc36c6ec37dac6dcb111512dc9ee5296e1eb0e8f3a5b8b7e34faa882541472d050900e12008342d0741014389e8140e8addb7889b390143415a186c7f3949513b0f0b49d393540a1207a2c4d1380e17e8284f1d193a27006ced2829fc0fa30373b621376208528284ce807092d4719))
(br 178
(k 6 11 0x5c532728c1b398054401470a3a56fb1c9180e4f023282d810d3041a0ee20682751073f0362206ce532de1459c1c052886f761cfb4671b110d49)
(br 174
(k 7 10 0xb5a3913617dc6fb3d09050d15dce8707036119c83b78dd84201f840b5a088847c25c14340e04c8416f182cfa848490ff2288ce5441b8ce3f60e0881b236f03f098db383a48054f70fc05811b0da3)
(k 7 11 0xa00b7d81a04828c83202f480109a51300513014a6328e09c85440289d680513114868c4907f9144523390370d0514c440515c4411e3b100680dd82d18055f7016dd0e0b99c5f7372988a887a0bc65010d0547099d022ad014278c0e5247e2613908a61705f8c4f70d036c4709e8167d425440261e94068482872014bc050d0919472d))))))
(br 112
(br 167
(k 6 10 0x13a5a269e827a96e5bba560a1200c57c883d4c2561fa279ce9820ac0c33072700c0e825a3203fd2b26d287e8072b410b)
(br 197
(k 7 10 0xca8580141c66753cc0680d3f5269e824bc82e1b2e0a121d9043d3f07c624e698f43987091901a2f8938b859680a8708a4d01f7c04dc02838b879492287e791cdbd8d4c09114643f38858ce7ff0077c7197050d13)
(br 177
(k 7 12 0x261e92e27404d6dc244e8488709131f105035cec384863270121a09d8fd3501b7050d4a60486c389d28008f4d4241c824d42709e3c7441f104e6a62096b9d007cf6dc5ca64e1789c82125a2096e1a8078fb2f2e6bdac5ca6048130e1a262bddc3e074a64674939c87e8c81add01b1e2dd9518e46579387e8e2bb024137195410b)
(k 7 10 0x2656064d4768031e0a273a1e8642f5682414b40090d05132b064870c89e2120a5bba00a562604c120a5ad613d44f3fb6d2741915859180a450141b014902cfc350400ce801052b03f0d41190fd))))
(br 167
(br 97
(k 7 11 0xb8782e3600d16120bb1012660655b0933c118504b4af0441b053b18401529e8970d8b962b606c5c04441b0054e2ddd0053a735b05090257320cc817cfc116c2e760d85c042cac168481216cb9344417e84844136048c058d9f8b9dd0bf56c2fd4d09eda30240b84d182f2e9b05400d18af6212b77602cfc41156119)
(k 6 9 0x3a08065b110827a16ec4443281d6c14b42413ccecbc46f0463b1120a1a48564113cc09046bcac8c1c3c490396f732d08b3ff114f302188b7a4882026ac5ba311072b0b))
(br 92
(br 166
(k 7 11 0xbe1c2d652722f8a47c57886e4c40243dfc2b4e82a525f250023f64b80bbe1a15854d45cec013886614d68e347be1f9c42a3e10852224fe82a5ee0a128203f6de6e1a8bc5c110fa822923f02e0a121a0b82e6a2ae60006dc153fc5c2a01d5c170382d7ad780a4f70567cc1ccd45ca69fe13df878fb4a36327)
(k 8 10 0x884f3a6b0154a565789ef2e1065cf44b888a66187a514c5673052d0909c274f30d4564f3b90e8ae2709c9f2125a4227e8ffd602a1862538e9a82aa302a7a4218815293b172e5294f3539017d3bfb87fe2e7656274e55e0e9bc43314ef8521ca9f34a3a3e769e61e3889c8b398d10887d809a8e61c9392a73092d0e402004f41117272b09c8d2318c7627df0392b4698c8c53271f4f30b))
(br 192
(k 6 10 0x10a789e62085ac160545cec0b0c83e2269ebe0ac8f131726c9a460fc3ea29024144dcc040644c540141f20088b5a48fc2bda08d241315e941)
(k 8 12 0xe203c1442d61082cac151302a260a85cd40b1dd0e6c0c9788f110555c4cd10b9a847bbc7db2e6d3e6ec4d82a3e6420c8b721130245a1d89cb9344404968af04db8982814a782a31ed0622f1e4217e3c2c0b03c417a4ff4170ca6c09059584f72b88815771c42a2e0a2777621489471179a3fd5e2e12a0113090449b056b4100cf6a6848118f0440a0ca7f81abfa92f5a231e123f1302599d10b7303f9b190c4d60480bc6329a2b23a3)))))))))
(br 117
(br 97
(br 163
(br 162
(k 6 9 0x2f8bdc748c156c28b011b6317201090023e42157838e608c8e9580be129e31e3957e0cecc65a10ccfc59b06c141b070f)
(k 7 12 0xc85a260143e269842e09ef290866747b0bcac1b4105e579e2acad3a763d91c36c626108861b2326c0a761ec20e836c65c985040507c694a320e1484321080a822c416bccf31d284ce81b20e1484379b0975130848281b0ff070f330241d00e121d2b0741b614113045db8fb1c33620fb1c32364317c05792d98201704ac823e22b8b464018b3d2193))
(br 193
(br 99
(k 7 12 0x650bd49fece35dccca7f23a59d2e39ebe893e2b1b1162d1740443aa0ab6e6cdb1025b6dd29e852a60a4d8db4d0978724d28e6676d3d058f50f51ae3e61fef849932a8354d36c923edfa520587eaaca0f9a14353f07bae354d00c4205808fb9ec81b051f92e0db3896ca7b3a1575c3db70ba55d5157b404422e9aafe60048c0f14f11ab7357dae90317)
(k 7 10 0x408f4840fc881fd7678c0818b87e0fd9cfc4931bccad6773790d51f1c5e6442687c0e045c0407cc078f9ecbfb80f090f5050110b8496ea80b8583d2c62c99549d2a93a16961e212c5f5427ec19949f7305015b07d1fe4e83cbcb114c14433e4192e8626e145501a18f9aa4192e838f72482a9802c0a3d43d4d5114dd106c4d0154e0c4d650137))
(br 175
(br 99
(k 7 10 0x90a809994b0181202b6d85260483e109e8360b26038131b05618f50f5055d203dc8c6c973a0788410cc80d90cceba4854654b1b66f5e903c4205b7a8db081914a7887a1f571942f329e903d9)
(br 83
(k 7 10 0x19e527b01c6c650125c054312e6705530428601a6e147c0f9822131e015bcc051bf0b0ece92028a8397b91e4b26452061480849bfe8f823496dd1802123632018ce0a018168e3e0290f53f30101a6802b79999943a4cdecfcc12d1e1b0f111670781)
(k 7 9 0xf4438a3c99cc98a04261054cc148de43ecc50488a82bcbd87e0b06f53399c50058f95fb987ecef202da0438f21993084cd1824140f608399819b7ab29b208d7d47cc2b88aec241402c787b2642be4692c148880b766602dcc8f672304f7133365015b)))
(br 99
(k 7 10 0x9181858a20b4143d4c71741b61050f90026a17aa88b848299b22c16020262c3235c2eac0cfc090a66c4fcc82816022feac5f84f481a68421ec17320f47416460222d54495f81213375fcddbaf5607cab9ae21e9031f)
(k 7 11 0x4ca7c3097ed9c5e61e52c6c670d836c24616518173e0159de40c05cf8330843379230b0de6a3811fd5e40c05b45f02c041082c042eda137149779042011b03e05f580b3a7c3e40847f14012a8e266f2db32f6086640b44213aa02c7cccf11a6424157c05a7c0b02cccbce641859c05330b23015b)))))
(br 151
(br 118
(k 7 10 0x104f6006147eb624412da00d54fc03470ec004ef5c01356d0aa42031fb857900621514180600c44033fa700de6443d8fd9a8b885a70050fd09109e82881aa9f80a208769703d7003013b357925)
(k 8 11 0x5932120522050b00764c84f6155c253c83e3912c32a580c3dc2cf4a60d5e40feba5c945d1c25d88fec212c7afe384f4fe065a22d2c58848966f700d1c4561392d1900c3a530b425031713049b94b092961e2368966c24a581b4925d95bc6afe05db44b1abf8abe10d18d3f32075e5c013876524940c2c05cd91e3fb7f018830ecd492161281808fe791b69235e2d44392d254b0ed40bf9aa990641b682d3b32a0f54250317553f))
(br 163
(k 7 11 0xf8b260e94c4c1e174740e584143ce5078039ece83ccc0e9e83a5b26436a04a01d73b0190144ebd6a6e92038829d01064f40753c5470324e8980e1e6600272320ccd83dc50761007c5012985c12b166cc5070f553f04a9dc141841436b80f1faf0147d4ec20c5c108fce586742aabcec3e5c790f21fec1070420393f46674070f6104e4c0ee6c9b070f55c515)
(k 7 12 0x4ca18d40abd8380d83fc8c060141c3d6d4856080f5e2a0170a02008183d81074737011a1fe427ae36a16a0fae3b613041aba21fe860580213d60fc2c6e6476960f6d48e1508b640c94710327f22a108a3470193f96f31507991d8379b10a6e65010054ddec3fd241ccc5f03dd9432809db083ac36923b32809b8920d8ecca0207254bc5))))
(br 111
(br 97
(br 163
(br 152
(k 7 11 0xc4b412362991107f9684815770525a0a00e67bfcb09889e30c7bc58d82b090571e3a0496a384d9903363aa0543550ab092b188983d3316e3e2e50d83e27b9e40818e09ec7856311b2321)
(k 8 12 0xf20a662607a47192f1223e188d80b4bd47f751c4d746a8f81c0a8f84dcf3b5770123a5b874b4140fabc82a3f22188078cb0a6802998a43c090c884c44c0487d812218112812216b0fee4ac0a43c622628c7c0e56038140f35a2c1961774d7f91b03a09ab0c41232103aa3e074acb9312acb7744d1c196088b11990b4ec1102d190662ddd2363aa050091b790bf6e1d1f214355))
(br 151
(br 99
(k 7 11 0x1696058ac6cec155ae0fd0977ea9264215534167c1a8e9b2326c91a4b3b2667c1feb815eb899f9979fc819269f22c488e91bd8195f8848c2c0b1444c26eb89adbb7065ac3dc35f680f9bfe9350301)
(k 7 10 0x1dc790f71a8182591858d80e8643dc0e7c0b0cd9e2a9d83baa9f9c53cb407f7c0c0f77c0e4c0b1f8550313dc2e053405b41d93cb43f108142c4f9f0cd3e02f3e97699918580ad8911d07c7a4200858161dc2b054b0910e78558b0ac2c21067223a273202caabe098b41621334f7b))
(br 169
(k 8 13 0x8d1e805898bcc3ed1eaa408df0504c130b03711542a864239f35689819fb6af807fac0cdb9181d5a0c4d00b4d050a426061f75a1852602d340dc45504c0cfdb426aa8321e9a8169a061ec997983f01535549f931b2500b33130b430b883a4626ba08455af8e898c29aaa22c46c78eaa80e050f937b06c13dddc5e65b8f0841f23624cd70271026067edb72182aa931f17c210f92d9265e71e49926e23f6d1d0614d1864c332d550fc19f49486b551d13ad31)
(br 99
(k 7 12 0x12c25c0ead06be00d565e018061f6be2fd6e262afb50656035a04c134fb118185620f7c7e69a9600289ef82b2e07561f934a7972dc1af80ff7cb706261747c7e0592e053405b402e0d54830c8e91f1e9a832294d032f3184db1f8db054d5507c1f1f95906d74d4b1b)
(k 7 10 0x4aae8fc2108c9115034b8424781ca8160ceb40cfc4c0b60414773895f02069a0a906ab951f90647bc81dd463dd54fc9524401c0f283c7f7c4c6aa0c142f771dcfc032e906ab029a020325e602b685804c8ca80510b6a0d54b44f84c17eaae7ab684b4d2f3015b)))))
(br 151
(br 112
(k 6 10 0x973f37278161fb4b8da970fd819947f0fd8f6da9ede04c2c562d329aa7f4f0e3ae0bd5ae5ed92f303ea51130110b02fe072a1fe9c0e2032a4a7f0335)
(br 100
(k 7 10 0x5bc22625d2bae830b0172b0a000bfb9dc1858d70960f6e5d2c3f80e541850217ca46a2cb54400e5dbc652784a072a01a441697865de0f6c27b682d1ca0c8b17cb53ec75422ce76c26024b8bcc4a8c91a19130103a755)
(k 7 10 0x61e8f88164c84268d574488160d2c2c0180385219302c4abb2a19a7c5607f4940c12819a8a803e4e76dbc018ec060c033502d9aaaa4e9c7f038f146396f14e4a1fb01696033b17d3e0db40853c16aa27c990a1953fcd47125039559)))
(br 163
(k 7 10 0x14ef3060160d646d891b1a7d53f5505453c1acc98238cc988eaa11de44f852143f15107331067611cab62214fdf15411c0838552d49a7d3ca87e4717421553b00a169dcfc8eaa23a188e5510caa7845b9c86ee013f0844a05590544f5993836d)
(br 67
(k 7 11 0x4e0d741d07c99263110a06bf2a0191e00c0a5e2f9fcfc76d54250f4164d6402f2c81951300b1395850db8b2303f57c17afbb8391198883390644d7c0c23cbe2bf2a6f7f553f1844f555154af1f102d3a720e988c82ac0abc2f57cf880633e9db0aa1fe6b1bccd7c4b419bf885b818cf6ebc00aabae860c40e54bc4c2d0c44c950645b0200c643a2ddb559347)
(k 7 11 0x2c8d307550bd5a388260987dd68182e97efa9cee211dc776fd1dc5fd70fb032f32516d5a2d998932d9384ead2f16ccf7c07f66a23898ab27724e09d68940cc4592148e7e36c858147085b9813f037f)))))
(br 119
(br 152
(k 7 10 0x8b2a0e01c84073700e42209b8e84aa62787ac836a2a1883590828a872a1ed3c3353a2a541c5441ac88a22882455f32f10824b1a0a4390cb32a15c21e91cc21458385045d508a5e33706b23e208ae0ff4504fc5458323c150fa153c2b97ccbc421c5457b070d)
(k 8 12 0x4a857071f84a999bac8e80b2b01c662f2d07f0a0508bba0e261a039cc3fd29a784ac1a3d1407a29b84525535912e72133d8465673254f601e6d1495254f150ab1d1f8981f2250021f2253f03e23db0c6027e261642968023707fb2632560c94ec07e6ceb14af9283e1f80e3e26f69e0cc1c971168fd339b1640a07b12f105a01dadec4c42e591603b5bdcde2906cb43450d55))
(br 123
(k 8 14 0xc21e26ab8e185a6aa534d0261907831db535501f551e8e8aaa61b5243e4c11b790c930e83d24931e83e540d64351be930733074330066adb1d0b3d067073c998d62044e3f0733c5036296f6d534700602238e8a225c290a9a1ca1418c1ee066e1d29aa88b030e94e4c1340c721696b204e725a5509636918967e9a0e83fda208ccadac533db0b02c95030fc7436a7a989a3b786b5f8194c35818030b3d07a1ec2ed8067e3a53473573)
(br 97
(br 112
(k 5 7 0x72db426ea81d1407790192ac7bea9bc930737)
(br 110
(k 7 9 0x1cc6d22c98da3126c0e00c1a2aa80f1b36c0b0220d14017355019b8e607c99064f31514078ed8174602cbcc7cd50b41425cd556c45013261b3be7645551b0268a031b27609b3fb6ffc54555290b406259b71ea1ea458325)
(k 8 11 0x126376281f1aaaa4d6c2aa4c7cc553125127060e0cb559bc509b49a2e288ab60e1541daa9f9166c14a082a9b1f8613f4f22aa898558100c3d4f208a83d41459325c70ce6c949280ff0da2a524a763ac524a8216c645a961b8160b57c256c370e60202c7cd7d6c0f50a76494ec5b03662d9254f0c4292d0946c31053625a5e28aaa2096c45250420f5b3642d4525082423e23e616830c6a089d68033b0dcdb2541a39305)))
(k 7 11 0xcc0b27ee360f266e01ccc339325e284700e663680e66ab8a620aa4d6c021393f915a709b038ad3c980bf6d655403fa72067159936d254f066f26287e0c87f40ab233a3bc98a628a964955429e5c596d2520c3353e283c9a28595b165260fd83f6028e6e0b6aa02c9ac82d45477973)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1032000140000000000000000000000000000000, 0x8249789e00000000000000000000000000000000) :=
  (br 143
(br 166
(br 177
(k 8 12 0x505e3b4725037018d0701c094dc0407997a8fb814d2a887ac8a10f70539a0641dae47ba809ba3bf837bf8577f370106214958784682df8ce6e020449455443380a385e14958222a097ac52021b9208d0e8e1797c235ee1c7b6f911e6868324e58cc9192f324a43c3dbc829370d0912f79c915a9324050ce03924a3791a4682bfac993522c87f2703ccc5e51c1285219e5c70329a590040f35f058d00aea07992807994d68056d0ff83310d53)
(k 7 11 0x1d7b032027f1f7208f62f964958311e52a011f77f33034160e85485238078518f1c342b9af6054ffcefbb19a0d483f1011683f1bd41004c40f31f705ea88e83a1410a027e2c9bd0d610fe3a3f8fb8004c6f725521a5e3d8597f1f7cd5d10a022140504010ab338505eea33477f1f70591f72f03eefe7217c81b921988eeafe026208f225f211854ab8da908f22577f7ba1))
(br 165
(k 7 10 0x4c9682cae9387f6481d78e8337f01a5a02a080ac3520a4443a708a841d125075fc07b9488c0d188e8c21486822a22a1482905510651c07240c2406918cc2086952069f899ae8c90116592a91d030b)
(br 171
(k 7 12 0x251cbc0781c7f46684a3c28018683e380e01f775a1314701f7a131174be14be4079dc01ac9bc280e2fc1c0b6f595d075771f703ffae19b661207debde85d4dd1dfc0b284342ccf51c00e1e140b34c3187f86e1c271c3734d318e7f2301acd05d311d6601ff8e1b9b0e120b1d0571fe435e402d9da9790e4d42966aefe1e15ab3091d5082b8284c680880387cdeb098515a9)
(br 173
(k 7 10 0x41d980c3cd9802b62e8078e1e60e0283ba1472505b35594288e2ccb335592051e7dd40f2140f3181072f902c81a0ebb071ac701a15a10ea07b30f853f10044a05f20262c70708603c176ac729cf3ad6ac70707fc7a07fcc5442f0d2503c9)
(k 7 11 0xd8ca31932443a93b1d60e00ecea400cf86b662f7597cc2806165d4a3072f906b5a8381e4988a902d441d0a26818a8c79f580fb870301e60fa9b8a30f1439fea8d2acbf93e2141cc79f3f131c0516fbc2485a1a907bca0e8739a3e2025fc3f8e85463a88f736a43b639ff0c7fc595a8eca94689fcde5853fd0ce8372ff037949f34ea4ec08c36a71c1f77f0b65)))))
(br 123
(br 112
(br 95
(br 206
(k 5 8 0xfacd121e2bc5b677a0cd4d3c34966771b9a6bddd434b086e69b36b7b)
(br 85
(k 6 8 0x16603afbd09ebbaae14c0c03137514cd2c200ecc1781c48663b9785329031306266b34f63)
(br 74
(k 6 10 0x19878031f15c13751d73e41eadfa4f52714cd2c203aea6e0351ff094f56903b661ef627806267b17fc06350bcb36f91d02f8303314fb06b661dc3ccd3f47ba563)
(k 7 10 0xf6b7a123c6f663b998a1911dcaeb20f7225737298ff8632cdee4429c0d43ba7557691ec53c7c494e419887b1d07b3b49dc0f3ab254c15be417b186f6629984018be0d8cc4bd1a5dc6e18d3d4ca42b56207091d4356bb3697b284273306f30f8f1bd987a85704c3f5e4f52717b679200d7fc01c198b181e0d463a7b3697b6f9cb))))
(br 87
(k 8 13 0x7469310905e72559485ee2e9798d081ff29cf92219ad23e2c7133a59885b3d30593734d9b190e050c566241cbfc83e6e2cb38bdb20145bd4bcbc5fefaceb6c9d65e06622c9bccaf13a194f18714e546c9c8081cfe1878a62c8fb8611f75ff00c07981b19b65919912064e2689a6e2bc4ae98898ff2311647c50988c6d9284bcb23a03a0ff1acd087bb81ff2873edfece15f30c47dc591d01fad2521e1734c12cca407e85659b5a1e6e05109c9012a3664a85697b)
(br 183
(k 8 12 0x1125ff2e86d89348690f3ad298c30f3e9bb7c83e12b8c1fad690940f7d3729e989e61878083092b4807ac87996661253fd2998661e88cc6187be9bc38d21f40c9cae0dc1d740fc322407b584bae2ebe9b94c6f03b4f18358535c940fa9b8cc1c19a1e3e6e537d8709e4e57225740091939030fc3956701e02591ec94252eb0c25d709776dc0f303ec1c6325d10d2f66187b592eb529807fed40f0c3c5d897d8f)
(k 7 11 0x1f63bf1a55bc03fc6d2df0a11306955703ef62ec483e3d87f8da5bdf46135c1887b5e48691f03ed2d67d7b250c33d8fab844ceb4c287d891eda4311a96afa6e0e23c53e330e55bc8934c28528b4dcd2d63499838690a1390361c49896a697b7d67270dfba29b58cc3de681f3369851bc01c486e3eaefa0dc371f5710e0fafee68f6896985cb29))))
(br 102
(br 146
(k 7 10 0x1a60f0177a07e7e998293c97d81f5c51423ef3522741f522fb3f1dd3a805b0c0f75b32fb0f3661e47e7ea4be44483e3f213969897a650080389951d4ba1e232807126e1743c4bd1f3f32904f5a10abc5ad14357825a4e0a4bdc292d0b7b7d)
(k 8 11 0x580b9f743ac816058ea3eb71861f65ab21e2b83a9989b0c574fbd0ac816590f770a15d5730c3a80d0ac8a17d43942ba1367c755705729a17d0b19450b38becc401878fac9f989f0b21c0b0f593fd891d4a11462d1f0b3aae8c544ae97a7b13e03298907858ba0bb8a0b0f11f303f0fb61ec24899110f121fc79afa2f89861f70780f5f189311431e6ca0271abee03d7c4b40704cc30f5102eec7d4cc2b8580b030f1f5937))
(br 122
(br 106
(k 7 12 0x21c7dd120f63aee3744dd9123e1ba243a82f8d1d771ba26ec02c1ff8d015f7448284bd7dd9ddc32d38339fe95c50622627a54320c4bc4c761efdbc13438645ef28c4f63a09833c6898ca1efc19c4f74dd4407d6ec3e3a234160fd08081300c6a1c76fc1f88e9ec18cc4043a266e0e83e160981f2f703a18957)
(k 7 11 0x1d51240912691a4cc07d4f96448b63e22dbbb39383ea892263c4f50f8e2cf84fb313e7cfc6fd5c1c891137e0fa2535bc1f002878d02c4fb7468f8e80ff385853920f8e9b82d295e9422849f2416f6d20c406260a40c2c1301f1312f703a189577d))
(br 117
(k 7 11 0x4f3d8f3660a09ebfe3ebfaa392638f265c9051c9691f5709f5fd0d33f0ec9511a4693303f10fb33d8df20f503f4e7efd5c1c0178c14efdd494f3929a0d30b894d1c6b68705ea1e324a4f6d23253f43134e19465cb290cb3eb66e0524644e9858cb29691f577d)
(k 7 11 0x2ff347c53ba8f7b2299782e481c46df91ac9530ea6e03dfab8531318c3e1d641d425426202df4b33e2c8c44d2ccfce8626687fe7c75988896f169cf85b280e1f88073f15103f56d9294cdd5643e8a303597531059891bc6f754d6f1044b7baac8ae14c3cdd5f40e7c3c00975c9577d15d762b9381e699f0700cf564f437e021d6847dc03c53f5742310f597bc3)))))
(br 119
(br 187
(br 117
(k 6 9 0x5f82da82531d0c3ea38da5e4140add30bbd89075700f319686da9fde088bedd4b51742d4f2087880478e45b5e4146397bd64fd6706e4f87cdec18bd37174b56d9f65070d)
(k 8 12 0x2c97fba82cb28fc928651f9070bfc89032b6cf86e383e1803c434b2071d2b06559750caa20e3f2218bec1121ad80f11f09f3ff07c8682c18371d32c9fa650ffc6e15ab4c19f0f9830d1ceaf120f7aba1a56c1abd1a412319287891e60fc18e4691a60c892180f3fd1bc1ac80f3fd03da4be4107bda41615ae86cf81632b480f3fd29cdd64650881e7fa07b497c834bfdd402da6ce65571e4ae2a02c040b185767c3405816da5d0d0164e5d59370785))
(br 183
(k 7 12 0x2b0590f32bd5022757d1940cab8d83b686941058416905b68750105712b64e904dc9e14069f7bcea0226efa4497ad2ae34c744a17e0cca13d846db4341c335b43416a40fca0842984052f830d1846107012a43cd3c225b4892f03cc3fe1b0607ff34bfe4483405d4ac4a82f90737086ae218a4345f2dabe428821a0be42ccc06f5743e86d7d0f37507e6b60cbcb0a7d3707c3)
(k 7 11 0x56377d0fc838079b816da0f0a020fc8037a086bf7a3e81a65bd034657d0fcd08370d0ddf57a66020ebac300e370bc3d5c377d1de7eed1014bc68839b8ea3af7b443cc02b4d0ec24a1b522ca141581f8d0fc8fb8083f25fe0e2784f338901641ef7da95ff)))
(br 115
(br 171
(br 95
(k 7 11 0x2b424143fe4a2a2b72c1ff2b3a811310ae225e3493403de4409572f1175a10d062ea598ea05d307af18d3142d23e0174c74bc77c700cc72c6f0f494037700c0f03f66d25eea568e1bbbc0f55e9de34b797f18911e8e891078f18912fa11115a9)
(br 87
(br 109
(k 6 9 0x17e690ca1d573702315eb404dc316c8bc3c058ef07af184abb4e18163881474cd3715da5743112f026e608059c17d9a8aece01b3457692f7016ae05812904d2f51f17576cd672f0d)
(k 7 11 0xff874d21fab843fe04425a450a7cb65a61e17fc8d7634967640354888e97827a10a70cc30f0125e0487f63c45d8d1d09a112f18613b26c9965effa1280e3408ca44f42c30f5010d2120de521b420442404f087fc040c03f580f0ed413164075d0d2120b0da119602060383c05d6816562fb01c30f131))
(br 191
(br 63
(k 6 10 0x5f6623bdf70c2655c37117d5d001888697b1c2ea18af10eb45f79e1a62ee76801231773ddc110514e1b6a01f6ef8605f4eae06bb81e381a5d7d6f2ccb35dbd)
(k 7 12 0x3e8c459de8a72b7d5d1defb862197443470a1112f19e5662bd6386bb87d102fa061a63a3846bd3eae80b04e3808e3bb978818d691803310f70fbc36f011e12f5e8538297a8ddf6a47d06b6a1de03760d7dc32f4377d5d10cc7a72f5748e15af45088dab1c35dc2f5e811377da9670012fb13202de638c5df0c7da9c5))
(k 7 11 0xc434a181d1c37b68432f03adf3677a0221e203377d5d0bd6b472f4377d5d007a9ffcdc45f6a42e95d6c23975dc078f6d6a50c02856fab61e81d5dbd0f71c5080c46d5dc34b519a061a0d38e316b47126a494bd9c8d144c42d189781d0bc05b418808dcd2faba5a8fbc615a9c5))))
(br 179
(br 177
(k 8 12 0x8602656a7e80838cb0d0111f15132c561a4a5ece12200d6832561b96186565e08cd53e207e48d3c0f96ff1f43cc040d07c81bbe0343e46edfa06efaba4737c343cc8796de52095bc29d686b6f2b47057961af20e4feade35d68de3b2b70c470fa27ad0a4ee845191c1426248c13f59f0c70d08262437948942907987d82f7371db3898082d2f03f647d0681fb206434bd9c5fb07f81ffb21e60320f4f90ff87d81ff0d67292b75)
(k 8 13 0x6517ba8a404293c817808993ee2f2b752ff07fc2503a7832001e51f1f9692b01ff1d025a5aef4072bb9ff0105e260987f97fbad09a2354f24a076b1122ff8d43c892b2ff75b34705ea1a0be4ac3c406811b7f9783465757d02b6ff2932b680b782b0266101ad75056098ae84049c1c0ffd96be2fb0d17c3e9b48c6f2f01ecf2c9c02d99960097d996de5e537aba32835752ff07deb0eb750fd90107c3))
(k 7 13 0x28ecf64293ca781f9d9179580f2ead25fe561ac14679e31f90f03ccadd4bfecc1f91d48c3c879581a38071f95d0de00c1ece4a5e17f8050fb3018c6260bfbd3de40bc4734260327be80600b6ba612ecd984c294f1f9a9)))
(br 117
(br 87
(k 6 9 0xb5045e4079286e34b2e2417d8bd4871f8f2f790438fe9878fca38cd37003294f9b879a437f79c73e03897d)
(k 7 13 0xf637c7be80f5890fb9af73e0f614ae7d410def6012060b890179af73e02c1e1f903412500e03a2a5e0b9a0a819a669803c735f4461c1d157b0f90bc0aa386efa66054cc05d32f50bc458e19afba6161f49f2c721c2a3a07e9e6bdafe8dd4886e6307c3a3811871c6221ba387882247077d1f00a97ab2ccc14658d30f32f533070dc0782454bd41a4bd41fde0483cc60b89cb035779))
(k 7 12 0x940165ea0f57890bc3ee56ea5f603894be40621cfa41071bc4fd7c90e5f20ef203f2c203c7e4f4411a9b8380e03d13a65fe208f67a3db4b097d94dd41cba9c43ad7b089f612f9056ea71318105d4f4bc3d0ada6bc1f96361af9254727c0e07ddf073dcf97c8b36f1041cbec1bc28823f2449a40ddec7c05f403cf64ac0e03ccac31132ff03ee260b7b2fb755d))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, false), (143, true), (165, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x200030800140000000000000000000000000000000, 0x24b789e00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, true), (159, false), (156, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1032000140000000000000000000000000000000, 0x8249789e00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4.result

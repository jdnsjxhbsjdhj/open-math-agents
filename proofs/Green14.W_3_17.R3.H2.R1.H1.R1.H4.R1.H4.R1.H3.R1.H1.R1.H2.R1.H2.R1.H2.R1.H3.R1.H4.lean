import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 27765 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 172 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4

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
def choices : Nat := 0xabdc041788be41a0f7e21a0a0e81c40281f7fc5832e11384c30f67f075c6ed09408381b158b472ee0b40050251888c342f843d060ef833e04ceb7dbc440fa73b88823279031ca2179955d285123b1ae22160dd10b0743c088d81d8cc5238170f43c4e6e974e2dc6d8e9368b449e1ac2a72398f43f7531892d13e15944de6fad5a6c927b40689d3b8d4b8e026aa4e0481f305b49e3eb008acc6a32c6c526693186cf3fadd248f3a31486422a3548ed92cb10be6a6425c804b59ac98e653b2fd22d21e1457ace2d92942502c14d84ca5e1e53e6e5a2815a9a539194a63531a0de662f185725a39980da575d988ceba57af95cab34ac56cac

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
theorem closed0 : ClosedState 279 (0x1030000100200000000000000000000000000000, 0x249609e48040000000000000000000000000000) :=
  (br 134
(br 155
(br 115
(br 98
(br 172
(k 8 14 0x5f660c425692e2441c5841c59f803e5f799c342c119322e1a2224e2c17258ce1a1608cd9170d11a312c49c5ec8440b9f85c48840d164110f1b304593175ecc84246bf4a0846585886cc23e70d023b3670ac230d2bf681a165281f10d2895e1784443c28efc8c13c49f8ca162e4427e650848d24459976459bfe9bd42c2cd97657cd973d189d1467fe9f6659b3908684341908d9b91da764292af00d5f052b0467e1069e15b7a828caa9230d0b4b81)
(br 72
(k 7 10 0x1ac02ad83c3425b59061a9e2f81c0a568670d050f01c1dc189a560b02360ee9432cfcbc173b6119bc20511eb43c44057021a0a258449e6f7044593f4ff1064a5f12c1b0224cfd87645c35138c25e2c86d69997a11c24340d0b1ec565e824163f6b2669024d1fa9f8225fe2051eb72c17858ae81bde90f7)
(k 8 11 0x363303b529f62c44499f998b82240868fa408695828161ff278161ee2f899a5951110461ee23ccb64c23088af82b1b144424080b81cb870f70f1490938910a883b21086253c6b3a4361c24c3f41587b832666abe0ac7fe1d7ec249261a3f624d44441fb0891c5e88a4c39b22888d18c29389cbad097122f888058919667610780682c180d052b815f1b12c1711178813f028699871848c8321101633022ff7e5816bde90f7c3)))
(k 8 12 0x6ee49c5b51a087dc301f9a7d30d7e1c4e221fa0f41b57270033a07b8055d043b9a27e5a23125f95c6196c0f12199ecd4b4070bd7dbf2b81180ab6fc1e249e4cc31c77e1e20ab80257070014315c640f8a20c58014b24a781ee2780b4b0e314655c4315c641c5980ac43cbce0400e297c1100c58822d4f3b16292b9011b1015ecaf0c088381a4e94ebf78fb275165f0f10bf6f5ed2f1110f016721))
(br 171
(br 121
(k 7 9 0x3a109583a260981eefb0e06acc108991a52920e88492fa06c821d7d0af7d855cdf1ecbe61b49001135f307d897b005c624a889c69083881992381323012340f77d119b289472f092fa1653efb2a305248c8e166f9f5c6510d15)
(k 8 12 0x6fab807bab9f8015767bd11e01d1126ad09ebfa92ee0107234df8102d5a01230c21a0a1e004fa5bd123d6201054008587af98e55f86805748e7c3944f494717bb95b6200bab590152454093271a7e0575c8c1c06f44c1d2483b4237d855c4137c70beb7e85843c14a481a0fc4ef64c1c41184ce133d8ac11e0436a57c5ea48fa6b87868285e9581b26a22b43ca17d7b1d03af60d68d894d1307151b))
(br 94
(br 91
(k 7 11 0x2e07854967a20b380326498073749b8926fb5a042263210838440195074930708ad8fe1099c1d0dac9324f5c1e8c90f8c0f0d0f40f46a27c6bfee67097b562fc4c07372f6adbdc4b8022ebde35ff7100f17bd022ce02259ba7d80e0883dc4c36fb0a00847610887808afb9c44c110fbd23)
(k 8 13 0x1f73287928650f1b02237c88c140e4a054bd40e36f61941fd32879280e3632038110f12140123ab9d478bde92f41fe28f490dffc0fbf91d06a071d2fc1d870741cbcf440f5e97ad6ad0358915af910f3a288e979b28358910a3c55108e8520ca1df400c48ac98fe83b00cf86e569d805acbf01e9402d7b80ae2498443fdf6f5744c09fa2762e9061df4331b8141af8f44ed6c0e81584e1110142af08fb97a96211650f97))
(br 87
(k 7 11 0xec13008fa773e23cbfe7d130151fd13208ae0e4a2e2b95e4781028781d8e8022a2603a77032e01c4c0ee540b5b4f326604945c0e847b092d0856043d642349216011302b85d88044c5c098f5943d038955c3c8c574b8491187b84412df474dc1e479d8171501130ecae0f1862d89071b6b)
(br 80
(br 192
(k 7 12 0x1501f3e3fabd0931e2154f034152fdf02b15450bd2b151b03e5e640f17e809d5e5cf89345098b8371b0966e0aa489de86e14a4a782bbee210cf68a0c4f68a0a89a48a50193231262a0da080f7589583b6108f080f61609b8ebe83b05766ac12527962a224380113158a8285503c021b597b115c6011301f2aae0e24d5596499a86a57a11d25)
(k 7 12 0x3621a284a0041d1424804546dec2510d14951b5712c306344b176f703dcbd1147d384b150114e2252160b8140537e2b4a03264382a4207e8a0e152949130499a83a280e86802be2a360781107452546d5c29972f402008ec841100d78223b00c981e3b5490c0e7a3e815075b01d3f9fd850b73fb5ee1f86fb070ecfe8499f97e9f63e43fc2a83b887e454337136b))
(br 73
(k 7 11 0x3c3601c5d1410cec6e8a25570420e92a083b5283e1c0f57299701caf0863e4af01e3e43fc870a5e80f47c83fef716cc088a875f407085d231050d41d21287a4621fe4a0aa3c008aac82a76e22601d0c1e078359da2a1ab857c30be022f888a807e28bdeac4a0e509dc050f7186aaa1b130ca315013501c5a5e87342b0f14041d0f715211323)
(k 7 12 0x4502a071b0ad3530839f515ec21a55147b03e546d5c050e8bd0f4be342e508280f0441185bd8d3445dbdf0c2357d5428e1e859481604616f4110b83dcbe9d5a015ab039085859a5930113)))))))
(br 115
(br 118
(br 90
(br 95
(k 6 8 0x11dfaf84b0e0bf6b1e64ebf808dac79895ffc0c08df98a235f1fdc157f9d010fee1e5f88883016577efee0a43c3)
(br 67
(k 7 11 0xd21e2e4900a1a068690f0adcd69982fbdf09ee431def80f6f9d8159d434fd030fc416739d8a93b0ef7c0c2fda415730acbed3a1f4e1e201dfc230bdcffc3fd2f1690ff456e4447180dbf01e9a87661e2349181e5f958bf0f832fb1fc1fe87b4808c7d9fe8adc81e11a994e49124feebf241159d01)
(k 7 12 0xbec02490f103c2243c330c1110caeb5620447fe30569111bf2fb01e0e8310caee413124110353f57e4822b3a038a00a1a9fe08e180715e28226923ad0922201e0a1a4388e1d8837d12181ac0c3d0c209581a7f2068a86e0143427440187a1878d982b9d274157a0547dc838f50d21e20bc7320637e9ee6b2fc69e30523015f)))
(br 98
(br 60
(k 7 13 0x6e047b41a00c3c5be078a24bd86748303c3fa560463fa1a02330d4113371c301208878d8530f1180ab8120f11c060f89ff444113640cbf5cc0240fbcad332749e66cd280b880c26e1a0a0f1b2b4cc218788811331b212370d0780d981e68af98094f320ed403ef106020f4f7e35e80d650694f9cb4706c0c1665340797e87311e5bd8e69d3387)
(k 7 10 0x13530dcc269684d078d387a06e6009840081a0cec480d375682b1b93a1e1a020070d010a60f1fb114d2447a357f8b13a83050ca1e2230c834d05038fd80d03a695d7c407829e8ddc8ad051981f8e584414823d7b87))
(k 7 10 0xf1c308b0fb9172870f1fb0d00e32efd86630ebe3b89c0064662bf0f12225c85f189271dc6a0cdda61050c21e22bf860be22f60899c39c80d62ee5fc349fe2c00d857c47b124e06c22435fc393)))
(br 98
(br 173
(k 8 12 0xd6125acdc3dc2b014de26e125ac246c650bf532861ad2c2957c6524dc0402d0d24811a5ae644b03c4615f10a4824b58c8187b80e038496b05371b3d0e4360f70d36a2b896ca9e8600c4400d3ea4bd41bd11fc5e6ca38d3d16448cad0ac51011ac164401430fc472698616fd27a7c07715ff2a48605990560551254b373300400c2978699902b5f851b0081854a040c3f01e110b06ad47110f)
(br 206
(br 159
(k 6 8 0xd247c69e13c2c350fb517c160987888d93f127c75a6602d465ca897fb40b410b4d7b9065b32b5f3f01)
(k 8 12 0x5804110470a02a60221a02661974c3d2715d925fe0f624be0f10112711c2dc82399c9a709e3f2fa3d68220becbdeb508c2a640c0d01c7ec161fe8fca2225f02c05e281151e12ba32bc1712021e0d62435b906b121adc97980d4f0fc1a1ee6c8474632c480d5800a68021f06130713c93569980d813587b83f1fb6c82c9305d183f938901190010f13f32c4f0343dead3a8e07b806a7dd1d4830e286c28493fd92b07e36225b27e0223ab4d90133935f09))
(br 63
(br 175
(k 8 11 0x8e06ad1114d5a662980f88688a8c9404111c222ca046e411010040ea48903473c281cc88e22fabf202da40b832646c02869982743c4bea3e70d1941a1602225db5e068599a26404674bc22b4cd1c460408ce8f43b70c14ac516198607e822e6a257460469caf058095e3586cf40e241798ca0d8bb300c4e8090a3f60b0de700565068db0846037681a163583f2fa5e111b9ef)
(k 6 11 0x6c2c02034054c2062c6b2f1102c7e2984e878c5a8cbf021a020a6982b0101a25c09582b59988a02902469e00ad6461ae2cfc441957fdac2e020d62e7e1034f3a0a013343))
(br 217
(br 52
(k 7 13 0x931901ee01490921ee010b3f02c03c18ac6c15a4f64650b127b2be15d18081915c287b86827cc98c998569c203ce11ccd84341b034042c52d385c47ad13aedaf16aa52be105808887807a98cc44330713c13ee4be1a02034accc164407af81ea2249f80b3d4f0463f1110152ccc57a587e920b0143)
(br 30
(k 7 12 0x32050d0070d83014ac6c06524fc2b4281ce32155c64343dc3f0ac1613ec8334662a741fea4a7908d92b49af868082953e43464cc0d8040c4595a9e420057f43e2014cf379c1b610d15a1a00819c95a70a995a66274344e02221e1580f5319888660e7093c258bf062b0d01034cc16443f51178ce32ba78e34b3309c3f490143)
(k 8 14 0x65061a038d824d28570a7e1960cab2b057a5ef428c8687b8460581e2be4982e8cc50578a235f4e9cc1fea4a790868080e2b0e423e1868c9983fd8301c6c618699859908681a16021354a52f09582b07c7bc9ee9a56d2865c585830160226221e0ca264d278886b112599801a687896653f014301438414871622078d81617e748c458143c40e0994b052b5f0d010141a113391)))
(br 228
(br 52
(k 8 11 0xac0d3d73279063d93c6406d38f64f01ab5103f492580225a486f38963f0fc54a24d3ed4c3764491249d6cb0dbd435840cdccac0500a1859f0808b301af0f115f016933f02f64411ed38969320816933f018912405367b52652858ca921a01a220205e482266248ac160b222982f359ccaef63599b0a18668ba7f8b30d0ff3404308895e1b4e1e248c2493f0cc6b3f4b1340a0641b4d27c18325657d90d37b9)
(br 72
(k 7 12 0x360699bfb79800afc28420e111f1086241ebf95c4286923c6572106c1fd0667ea0a1133497521bce899d0061e0f45c6c81f8a1a6e660e40d03370f720cca3738c08878a6878d87e84980c583dc364e24839e71247c57c5f13a42c18fb86ed641a74147ec3406804fe6bf208834ff4331ba590849033d4f)
(br 60
(k 7 10 0x56699b87b89a44ce8d8af08c853c1110a2674158889712e6022746c44ce80afd85e309bd437510d00d370f701a6e15878d81801868030d370f707e1236920dfe921a1bfc35cc2488b9c7fc043c471b280571118fe86e360478ccc08834cc371b0fd08937f808fe84937f80b28220d337301a6eaf4fc3)
(k 7 11 0xc1fa008ffa88be23d30d45cc718caad3c314cc1ee1a01a6e1ee92047c622a7e8453c3f0686b3d069b87b81801434dc3df0c4b044a2e61fb9cc08eacbc407734fd4f01210223624dac6b38c3c7a1443c453c370f701c6c0c2f108367f860221f11ff510964f39212083fe273f0189))))
(k 7 11 0x122660e07f85722223d8667ea570179a49014304f34d48dc90693890877e092223fa1b99c88515f092230e271ff1fa00856451914a91330702880ce878883f17b16a7e66731241e5301434f90041e09122660e2bc3c4405bd95c0f01434f7064010f2181e078326f6a9f20ac12c18786a24008783207bab9bafe2801370a6021e260880211a7bbfa81e23ed04451011fd9185))))))
(br 94
(br 66
(k 7 13 0x619040e1b0413b3081801410c86e0a08cc40141434b0428e233a2462c4d4f09a9e45979c08078b3b00a72278e9a50912f381058b1117c800dcc461e73ae5a072665388c5808afcf4822b2f6045cc729e8e19a86967ad201b2f3ef071071b3b370360e07eb202321200f9a3481daccc577b4393)
(k 7 12 0x1b20f1691a403dcc2d2be28e2209e8ed2720d9a48b1691c44117d25a13c3c95a4e400e2843118b16ab2e97b93b900281c3c48f088c5891114f694e95c2fe7407888b4c583dc0129fa06b9694f01eeae01f56078b091e1114f6909e0621a4c0674bce044b818030f3258081eeae01c3c48a5f85262203cca81ab4f693b21))
(br 110
(k 7 11 0x370316c3ffce81d186a0d47d43c457076b60215cc4f6073a01c3c481beca8d3c031ecd47bcb27c39c96e1953c0c17d3f53c7ff9d0112c032587980a278c9c96ead0fe4bf2fb167404190f70d23495dffc0c2183d7d4720210d7d4736e9e5e702568372b8e52c041b87b8697f94f033b21)
(br 104
(br 90
(br 173
(k 6 9 0x920130d62124d4e37301c50dc3dc0e43f44411044e6dc1901e21fadf114901e2206124d40f89cb980c58221f9a480f6901eef06062fc492f14fd014f)
(k 8 11 0x3307bef8b912f72019ff9f973bf161fa0a6393f30514c078c58788827fe2c3d341dcc44a8d3f40e27fa5e29fa026fdba784707b987621060e20c65ac56e620c1cd407140f248129fa0660c044310eac336e9e0a74d3307b803a6b9806d9879a80e28b12ac8307010f37c069987e8c85314c3c644895581c398698a1fa1e21e13cc3f44f34943118b20c17dc1a7e85f6398731238978a7e808d219b74f2f381))
(k 7 11 0xa563db480a07871fd16333d887472600c078197e9a88ec20483c0180203d7238783865dc3f0321316009986cf7264998427f091c2bc0d3dfeddc07e832611fbb907fc03c37ce932f30fdc33f1189))
(k 7 9 0xc3d7a0921206114f00a2ffb900e1a1c83c4469ccc1ee5e90c073497a229e038235f693307b807bc38981e0e2783dc0e9a0a2a6220f70253da47ee0413114fe01b8caea20e5695a1c88c5803e10fd48623494f693b))))))
(br 127
(br 125
(k 7 13 0xa64309f061fd29878e8ac670e898ba438ea0887219921e3a2b2b44f3f3130423a820ce1c0982a980a3300c04dc044b4fcd932ae3a60250f112097421879053c742b475549e2606504260653cb5c4086fe7e608472044154cbcdd2325b174a16a6e284436a110f1d1580e878f983aa62609e4205aa8ea0ab801411428219ad09e26618e54213cbcc3a425a1284a6601413f331)
(br 110
(br 154
(k 6 7 0xb828bc4a836063a1f9934620a6e0c4fcc020c75c1b2a008b9980176b381a0109fce2103e10ae0f1b3015c49125370f)
(k 8 12 0x14c3442868782b0f06e521a2f3f0dc431b8f43c0c429f882c431bec57850f030063a0de541f520fec3e143403ccce021e3f03c53050d11a650f0b0dc7a3f0d26212d7d8ae3fef158781d990813878570fcba70bc3f10dad2b406421f883f12999eb82f01878218f88180aad10c0cbcfc0baf86f08063f0620a1a3337a16106e3d030f67b42004666e3d831a15b1ec0cf62413b883b71030d606fa87076e27b57214b))
(br 160
(k 7 10 0x1485396016859c8f1685ab20b452570ff0039329d3c90334322e201ec20d25c780281c994a888f5f7548a6c90505a29c911e332227831b761c78a47ee043105ea5f23c65a5222e760050f697b6721)
(br 165
(k 7 9 0x2ea1c6a0c41f361a102f0e221e618d5a6229880a1f3173901ed34d188a1312b03a550d259ba88874f1a96615cc80f0881e0a5eae3a63885e2872531094ad088781a3f08a995a3f3391721)
(br 175
(br 90
(k 8 13 0x158059799694c4c993983b1f88be8fa16d23e9be251114eac0b190e43f31106705132f50fcc133fb094eeaf4dc4324143a7fa2889c35e343034a7cc8114f053fd015021d3f05702278e856696743a509e5533c383fa0090d3cbc41eda59cd43fd341db49c3c63484c56a627857be3e60c88ed24aae1f98fa3fa15dc4149f985a78325123e4494c4ad7280c1a0bed23f3b12c5ec05b4c7b08271eda7b42f12447b696121417843f30b1117)
(k 6 8 0x3a0144f0c5a9b80a1d00bc3620283e63a6ec342154ce14d8c38fe1f312ab8880281f08228e09d9c04053739))
(k 3 4 0x180ca81b1d37))))))
(br 143
(br 110
(br 121
(k 7 10 0x956985c3f816320e405c6942d42d84010042d2c5c0073c0300bdb382e1612460ce9a95370a42c0555484d352d992c0401c842b8500fde0cc0b7897980721004559c010580e6eaa121a00fde1d37004e34a06df4b330cf8487b61173f)
(k 7 11 0x394f002421ca7e780d330013f321004e73d9c0112c729e005340fe8bbdb3e4805ca88dc4054d06656198c82e8c8743fd34331c98da83247855c49a0e63cc43c3903a73de0fe97b8545c940f2f81c0f2f872321ad741c3fc26a79f411e79f43c390a99e4d079f09274be748e46489072b415031d311b))
(br 105
(br 187
(k 7 10 0x67b24b407e4a7804bde7b259c19cbd484678900d0115084a60c29088e86e3d8f1303a38c7a987a1483f31f703ff4c84340294a69c60c941d825dc0206ed63f37b1aca4027e479e8293084554610f6ce5ea4d210440163ee5e26be701150d45)
(k 8 13 0x9f1322815010048f24690f06d2a20c1b00a29b80145959f1a26e4a9ee48ce1fa28013713077c1a24f4dc00b9998db58a60f46c239be67dc24b06690f32422c6b44dc1446cdc032a229e8951b330132f38917a826251d04bc3061fa69a11b443b830dc134ac1851951988f4c6c30b3b3c0107b131e260f49e1fe36042a63a10c192879880ac1a3c340ba9ad70d4f3e80d37224b41d679f1b003198059f3c470042c4c391b0f0012f9f0671bef0bddc17cf809184d813e9de77d70045e619f0d4509))
(k 8 12 0x22cb452148ef2f31d96a7b7c08c5b38320cf16009c2221917697105e31e624a00b0652110d35e24e9194c176b952160a0226129146205a2b0181d9961459f091a429074b5140850d14460e82898b82569a680ad300a263fa00a5ea3ef063848e0ad22e3103606c2d7cc1b7f230cefee0a121ef63380d2108e784d1504442a6065c49a310f250fc250f0c4562983cdd446ccc1303ea4130d8c90c05d490f4c2508c1e261b3108a260781ebf52099ec14e844e3c641189884457b43173d)))
(br 159
(br 103
(br 125
(k 6 9 0x532d2a99c8411888045435b24140164a7c158f983fa81530fa509e0a03a640f7d71d6829878e9f9e9a695a2954c8c1f44414fcc079f31)
(k 8 12 0x12be6018ce160591c44142b14aed111f6c59d4c831886719c04bc534b127ab8f98ae094f813ab8f990a8f90867c46e8a2e134fee0a15d1c163e61ef608b7d04c0d28a54d18802133e0dd4aae124852612049ccfa9ad61b883154d15aaa088e908b82a0aa68ad11211542a5680c0242ce4195c210a8485878249081326ee30c86c427efd146219f2c9edf571123071ac29c9067056bd31ac7747e4b4d5c2293ede246621ae64016249dd222ccbd801e4a494942938f173d))
(br 121
(k 7 10 0x487ea059190210b58222e085dc17b108918380be48388cf55c37054f401438462a15cce467a420b95d9e6299817693d1f40658a4833a51723073102e2307e2317e985046ae1f45cc6540087f8c43308c677f60084617c23717b57b)
(k 7 10 0x10a789a1f9a080e83216701c21310c49c09084af7c2143e612f61128342438883e60f99789060e4262cf9e19cf41e01699673d0cec21e2e2687cc27242087f7b0841c5cfca11fc0e2209c44290e85908780b4102f05bdda9e8014105fa1088f8bd96a010882e01b1210f6701f3022420e7e3d1701c0d36bc206112104229033d0fdf57)))
(br 167
(br 99
(k 8 13 0x511e1e1549504740dbe8941c07838142b83a3d41b2280e055565cf9b7c8660f3b0360d8ae582a8867cf173c8f2a928ea88660f0cc8207670575a8720a1e423e8aa4a82094cc1c778c153a73c1b036bf75f6fa00e1fe1e1bc51044115e9e423a4a3200672363f142394116a050d0142c843c0503c84211521e050d3933015d055496d40089b3c3ebcfcc4f8d80567c6d240113070071b9f01c5cfc0d4f807c5453309)
(br 103
(br 160
(k 6 11 0x19c2e3881eefaae49934570701457e902e06a900c1c4d05ef00cae173b5101cd107fab85c65ac01cbcfbcce2f8d60e4787fab8078f17c9)
(k 8 14 0x388de98610ff3e92a4a719f0fc45c02ebe651d10556c0c5b0103cc9a0ad60089eae478069429478be4829550a219550df55007be2abe37de0e839aac1874a4558f1f70e642cb338a65b5501090120a0b8ae176b05cfcc05091d05c9f5e8c22f5a057512fd27d5afa1fe3e8c8d101716b1ac1f5ac7d9fef1b02b96550109073f03a3e6bd0291e0029b062a389345b57390705ea714cbd8bea014355476521580f5e25301210f34cf633b4c041f3038ced30157af))
(k 6 8 0x4d15e0f1d5711402a68d8855f114755dac57114361143fd5dac6412e9833450da696a3f2f43d5eae7e60fc14a2a1a399f334509)))
(br 171
(br 103
(br 105
(k 7 12 0xce14a48e401af82cce0e8a47dc6714808a8df478ec9873832e84973599f5dc61055732949b10811f735cf85c04840788a4548e0a55444808a858010b0052484df013c4808fb88f74fb38b5cf89a770b31a037b267e0542c0e84ef6722c61d542ace3d815634a526c40ab3809087722c06f64c8cad0090e210546d6201d70423ee774700242150b0f)
(k 7 11 0x4091c1623bb83951c165e702552913c5611858560c858058b1582cbce04aa02b3d3e17670102c0205015425082cbfc0ba761b10aa0a01b26062288c0ac23a0e9562b8e8475f2bdfe8f9823af8ede8bd6bb38150d47050f7b))
(k 6 8 0xe8a8d81a8a8ea285f0eab97a051b073be029a59c843c0043d9c008a8f6cf03a1eefa0e5dc033e1a8a820041a8a0551464530e4cf7a10854728a1b1d33))
(k 7 11 0x5087a2a360a852422607ccfa25d70ecdf1d21094541d8fd41dcf88043fc25a5ed11ad07cc363283e73e6ae07cc422647a2c9694641290403c4a5c429898e64b16434a316902bbd90794b161a1104e457213f3))))))))
(br 136
(br 122
(br 145
(k 7 11 0x4719c0c198a605b4cf025b4458a4369485292aa4210a3aba1805070056c16b6a988260978192d0325a3f66703091f11c4a0dae44a4e38895c541a685cb71c03e4705673300809d9ddc240a564924a02061495416a082625298106a5a29596d033c70781fa69a0ee26270260a4ae34a018f86d0f0024a6703092f91)
(br 115
(br 90
(k 6 9 0x12d7cd4ea07b87ec2d2b9d9d50407b981e608ebf7f52ce220cdb402671d90e013684822ea54b946719cfec44176d0fb1)
(k 8 11 0x3a2ec4d401fa5f2283315f094254484a893f70968d45047f17eee01a08c8fe6a10464073090473357f8905ebe2589ac3968269105b628639c3f4b12c7b4d437003c1a306e1cad44338d85b62c21e07346fe20fd14ccec2512c45e6a6612dcc721443f4912457cd61c0d97a741b4d01d99807020e6a5b12047441ab5d7c352f87ec1847bf11d7c6afe088725e3a81c881b030065601c887ff03c1ed0221b034751a377c3))
(br 110
(k 6 8 0x1b08d5d0c339b433afe8187ba82d1c8051ff0f2f0964f917b92b68462f703cdcce072216872660f2b)
(k 8 12 0x1cdd55ca415d1c9c470a6a47723f3b3889820cf42c352159d794da057c27f6236211c4721caddcbc0c5728e224e21ca64a04c3caca404ec42a8994b68ce910317567bf1220c7b5d7861c4484cc589082108705cca46727162674519c6c2109d1c0890b3898422399c3c10b5f3c2e6d2357430945a0261c9f1c0484a1b1fd44d81292f770625e221142925e1012529216b38083a45d749ced06a5ada527e09d9c13291346c3c25094bc256d339107))))
(br 118
(br 186
(k 7 10 0x14616058e81e0797e968291d401bf8fc4968911230e1fce3f6ee0f802438fbda672200ba9543407d5eea1983e77230e0f301c5f9fc8e97a018073e2ed0f87a95f076ea7d0ec170e57167225981617b143072448e2c61c4394aaf38fe658829a3ed6f32e40f14394aad4962b30b0f21)
(br 90
(k 7 11 0x5513b085f0f2a807d7a0882aa07d1b0d49242308d2309612bc5f38749ad0ea020eafe1fe07fd1875e78d0930d7600f380352b30f0d00f5f14ff005042930a38027d0638d2f9a1a4d8800cea34241d3708d0c08732f6b1bb33d7a526783fd0d1f010fb30b)
(k 7 10 0x8c17ca6a43c0442bb978c615abc09631f100f5fa94103082024892217050835a865e54814af20a185812152be82af010330fad305dc67878be822183ebc04bc5f0e8be82632443775af03a161016860902ebc0bc6303875f0070ec20079d032d0ea0603e5f6062f5f87778906e0621978092f63a149)))
(br 110
(br 154
(k 7 10 0x36c81a0d9dc0c3c4030ad2ec33a569b407f3b640e840ee1b5a03252bc3e2b0672e1f1592a781b868ce5c370182e449e8c25cccbccaa0be5fd22765d8581ee4b998489ffa7adc33bbef02fbffbbd692e1788c86e4b5fbb550d2119a1a05b66dc06f08deb40907cdc05c89196a1b0f031d)
(br 178
(br 174
(k 6 9 0x11207b641ef6e225440fd07b8ec435521bb014a507d48598d3f0b21f825203e6a3a02474159f88e9443615703630a2c88387ee51bb01)
(br 125
(k 6 9 0x5e94c00c7d2e1e56a1d8922568f81e5346cb99812cacb8a59507c164416c7f150c048d0181992d28192d1f0175)
(br 111
(k 5 8 0x1f4cc290fbf258121f6fccc2116e3f821f4603a5ea6a14a8429ced1b6e7f21bf2d)
(k 8 13 0xbb1221d3af2d4831bf0c6ee8c29df802295bab8235fbb551425ea3a85f229601d775207eee8cbb55210230525aa9760eabf77465daa9097c928463d9c4915d81d3f53cc530fa0a224a41e44050181ca1bb25d22a69e6489121fb949a94255bb04f290107afd2f507c0e0faccfa2303f5beccf3ffbb21052b2b725d4efc1f07ce501d3cc29bfc5590672f1a1643fe9a748747d4c2da798cf1d0796cbd44d094041c35114feca12aadddc8eb91229efc842a8ffc86ec13c16440597292f92d))))
(br 174
(k 7 11 0x12f7eae3abb1764e550340e0dc86ae2183808379f118fc0c612456d547410d84055b03808a21f4027e3a0607c0da198a8ddc4a5966279480f8cc2814971d01b660fb0966612f10f019078ed785561515709e27c08174b1d91070101ee3e02cb8b114a1a5c58b08fdc08ec4355bb21)
(k 8 12 0x532d1d6bc0402b3f90101afd4852032d075032d1d4011d40cfe4aabec3420b43c752a8fe07c3ebcb40407826ec09ad35c519821ea207d0d2ea7c22841a1f5e02c24207f68de110ebc052c29033021ae1e86525a10c320bc09685a568021e61f8bf50adfabe1bf4255fbad03cc599ba75bf4047555842309414861dea2e70f115584dc00cfe43c4019fcb0802005855d547408c144301af894b2f))))
(br 102
(k 7 12 0x220ad6c2aacd0c0ba1ad80cfc2b1680b2fd1fb681601a38887bd83d9682d0c1100db49322c60be2226d4307100f3a74d3c6c4a9abe22228966593f6d91070841a0ba18ab25cb43fab95bd81a06a847fa022341b52a76d1c20b3fb11210f06d0f971280890cb9681e2a5b54452878247642566617836aac580292422d204210f0b63b1)
(br 94
(k 7 10 0x12c536901eae0e3a8be49408909682e1f422421e06117cd12c050d8c2c5c8880169c353cf6112111c0919005530238b8286dbcb909980f074a6120b5dc1aa3998be3803770bc121a00ddcf61b0f910739)
(br 158
(k 8 14 0x161e0584843073942e2601c4f91989a898a1ffc31fb810093307b692cec1ce0b6d0f972bc29b183cc42bc7b83ded0d5411b827d6d0f7514c5605c3e5c068482e1e3e558a612079583211abca6860885c021e3e0cdb4160447fc3e5c098495e0103c34223e3f70214c3c09eb95ff56860e3833fb29878635f2eaa03db422077c33fbe78325c4955b9c7dfcec0486abc05e35b42203584043dd4b45f9595407dfef0d425980fb3c511809681e01efa5ff7207e18860f010b1d)
(k 6 10 0x225b020665ffda3b6e01155045bfc4c5f76e04c333155027476f761b91c5b93fd1f0d5a3a1a5b82a8ee18ab768e0bfee42abfd81e3b86bbed0b)))))))
(br 137
(br 155
(br 122
(k 7 12 0x29046bb829e93821070a85a04caf4a563e82de8812d1657a450f95999da0ae34cb0246ba80ad18330ea92b59091eb687500e02924246968365b43801a943ab95d8874d29f82d958a8560a4555eae1406efad6633f0f48c72b68c67eb6324686f9e92f5d454444187a32d622454523d1305c173f37072f)
(br 158
(k 7 10 0x1b4fd45a0f9582c8171a465e9d425249504c9aab0b1697656da520fa2216d8d7428898960cb6845955c2c9c1b42c934a08f08bb7507d3cdfc00ba817013681ea92a20746d1f74b2ec1ebc30782114aeaa56824571f1d0db7a0acaf4a12ea7f615c2c8a02c8c2542d54eada2624b8c13c057aaa1244e02ea0a07bb8d21)
(br 166
(br 98
(k 8 13 0x83159bf7a0fe3f4aea266f7a407cfc47093f51b4613f03fbf6e7a1b52512619d10ea2438f95820c4ba5c6ae5e8cb9638d5dd45ebd95fa47eae144d288df3528cf93ee91f013850b0da0b5be92ab18d13f1bf126d5b38dbe12ea32026b5acc18f863831b4d10b9d130712c0b6f9097de11a9566df3d25516d7aea2207f843f2b0442d3f05b66128e16ecc02026ccfcdc08b862898899182b4509057b72ff03c44628e0e196e3530c7ff641185d8417a5011f0b1d)
(k 6 9 0xe8482b55c285789074907306e1cad570a0983b6847058986d135b1103297e8330a16a1610ca168d3fa58be0d8c8c61b076d41))
(k 7 10 0x1b2282b84a283a3e421189c008337e4e84f7e1fa5559c50ca3efe960c8b63e05d84014b16c01235f50fd15d5600584bb4b6f735052808e8f8681f05038649c543daa80aea1ee34fe5a026ac011f2b18c1981016f4158a8a5654ac48650ae160484042c230c632c085ad88d75053d6d))))
(br 151
(br 160
(k 8 13 0x1f851510ab7b67e0b6d11f190300cb8ad809e7ce21fe1f1903eb03e03e8e05d6db4557e143d9885beb38c572fd151f192f3b314e21a6da0600db504312f98d66d7b2141b6d7101a6e37d84614ff1f705940e9655ff20f043c5ac0c7c54bc031dc1f03410c4df570ca5e035c56c6f10e6d712063e2bb60363295c65151f2f7d02f13710ee5e3eb606c38c3fd5dbc5c4270e960b28ab58e321571f03eb05)
(k 8 13 0x558ac5a5e2a05c57037117c054beeeadcca46d9b82d090dc6c35047f1381b82eda088e1d8881d88bec38139d88827713e82ab862808482742978922276006c41be09782ad8a509028265100a4e8e6e07d600c0789b8b70f11130a7ebbe6f96978a81d817b4ac0aed9ba09f8122705fae61b89642014ae8dc4050d1d91912c741316ed414dcbc542d048a2138a9ba0868f82c434246a1384fd63eb60fc962d2f0730ddb12c4e2d2f1f150f5))
(br 167
(br 115
(br 98
(k 8 13 0x1d0d019389e8fcefac06be982979f7805d31d0d391be7e098143402dbcc8527b903c57c1b894ff0f47f820597dc0b070fe141fc498417df960c80a02d180a12df63f6241af040c96c27a7611d6605b09f81e2073b29f2efa305868e9787e1e93e6b3f2f07f96b3f042d990b8a5ed67a061f858034f300f5c188744cb5bff8ff00cc54fb0d60a097305a7c89f10b1a74e4b051bdcd37f903ef0ddb)
(k 6 9 0x47ed20c8e32239381fd9ed838d482f6d450428b2fbc00e4227035102d772f0b40d1cec026d606c3830fc06a20643fc32f47dbeb))
(k 7 10 0x5545d67a0f51b3acae1f5ac251403ab8823f0f7ac1383834246c290ceb412eb45311b73e1cb6dac290bc523e85d3fd60e7e1af6c6b393305785134aed62a052aed7b616c3f072f084039d84f82a20281c5469ed862173b4703eb3d13))
(k 8 14 0x1b03a05ec97b0a1686a0816dfa08543d4b102f73151905adb151d334503432074d435030f50576121270b4093161602462db4c14a16ca325295c0801a7de299e2e6d61a42814470ecca17061353271b2b188e2d6b1901b233b047b61d4d7b0fc0b0d2b2f150b26dbf9681502b522dd7c503c4158f7a51b6d676563281a06ec82b815e98e16ac210a8e87d1187f61b0242b18c85a082a408c10358a490842178a99e19274709a3588f6c779e192d0e60bf0e1c314fe077e872d7706a71873f2beb1f09))))
(br 143
(br 122
(br 121
(k 7 11 0x42ee200a68fa0e57436ee14924216701090bc6a38949f85a0093e42f00f79285a01c0494fd041b807371b0df4d343b0edcd9a00ced9c5cf4618844d49010a426e18646c019b52404258c1503b1ff2130cbc8202044ec3b3d751f)
(br 81
(br 171
(k 6 9 0x67839186d0733003bfbbb87a80e0391928b9d46f85e4acbef1b416be8e4bd54291b4924a0fa465e05f25e6a6da5a1b49d1d6405ddc0c772f6763)
(k 8 11 0xa6009189b18110c928670118db44ccc3306e0e4e215ab2400444cdd41089821133f50260a5f0141c958dc40a99b8c2331ccc19b68732f3d071b0cafea3fa8dda87e01cdcf724029b4cc49011b40a652197b18599e8bc0c05a0e3666da04cd4da0884695072501d34d04c3f0f5bc5c409cfc113d13052020bd9cf4941c1d3de8200839283b02bb8044c8c08938940a016317))
(br 111
(k 7 12 0xf534c1305329511b313d0fece528217153130fe2994a88d843ba833174a31d7cc4530c8492998253b01ccd4840ddc169a9f8080879903253b0bcb6339ac0c15dc3f9d9eba83b0ecf68c39d18a8865e61b38d85f6d14d0c2f0059c441f5acbc116705331f)
(br 71
(br 118
(k 6 10 0xb50eea0a0872f7505186be22548146505d4c4484108082a361a94838780703178060e2522e221e7a0480a092f63)
(k 8 12 0x251e8da5a1beaa5a084940710898257f16f969af28ea1e83f463603881013a8990845898375f1f013a83d5f03e7b46362a060f80e0398eac1d68f14be11c1d55444c1f03eee3f0fd1343d1ff18c1f3da3511b0941f370074601a594689df3d150360e078147cb4bc6371873c31be2a9a0d3c55f3501e221eb681e631b4f40dcc844c6587bc60f5318c36387e83a68d81173022e6004147311513301771733d1cc2f7026e6e2a217e3ec5fe30da683873211c544094d632529))
(br 76
(br 115
(k 7 10 0x125fc0f7f319ca22103cf4543b078981155c290c0f3f88a6074ff01f8f14411cc557c04050460e3397c14bc411057c860b4d44e0e056d09c2a19c5594168ffe187a10b38988998352d0f40a2a03c049410828424a26ea03fe062a0a82a1f52f5a90541e8a9799ca7289861e22f5271114c1eb284e157f32270c0d0c169799cbf27071b)
(k 7 12 0x2503d4b417a8643c10b6998980994e2c042517cc4ccc4175711ac5b0f0945a19898c636094cc0f631f71fd06f44132f826aa2098e0f631b65104152f50be136307a8886600b1a1826251046c1f4d34038079e89c5888ce17c5ee824a0783d44c040f503d47a264175170b4076700f1ad188504941387a82c9aa4b18982636b19980f51320ba809e9ddc1c275107a83719411b09))
(k 5 6 0x2908262ce1b01eabe619828982638c850e620f454c3438423d15317f1f))))))
(br 118
(br 186
(br 115
(br 98
(k 7 11 0x298083c6c653fc5dc84d13dc8051f8f682e1c7ec5cc5b6cb905f56df87033d05c876bcd5716fe03c73b3195a45582dbc5a687a80788c1d03a914ce40187efa68036b7b4a9032fd15a76b30ebe6f803df750ec661c80af97ef61be1e33a03c4157c8344b981653c48e6359c807523e2adcf301e620d13a1639ab018b21)
(k 8 11 0x10f160054e8c595b88b0e87a939c87fb92e49c2fcc6cc1cdf8ad7c018ddce1861af8f4ae1c03dc9344d4390e3e261f6af89a1ea3a1fa275fc09a697c4d04cb403390f51d0047a538f6dc1788018b7f30f51e81938033baf8f61e241dcc90ee21a62cf6162f8733243b880e1d23ed39c34dfe180e61c3bf9d980f75076ea37e1d7ef6c26321c9a1a2fe5e21788beefcc43b2b0767f34914d945313698b0321))
(br 99
(k 8 11 0x3397b502a1eaea5680c25050f1d2879711eefa3d15e2183250f0840a909981e7a0a87aba87f89f57cb80ac60059f3e0683d5f44a1f4a13b3c425798c0f531a9805a71640421030f2f115e9f20d2bd7c752101e0b033d871f405819e807a9df3ba8a805630783b7880f0f518c07abee5836631fd0bc45ea345e781eaeb3a18ccf075f0540e4201f9e064f847ce00e2e9c043d4745b5a8032a1a33ec2760087c18f60f52bd3)
(br 187
(k 7 10 0x5305eaff2c30982687f9c44c1c0b0e2d2cac300bda0b13210f0070fd149d80b010d01fe99185c4ee7c0b0f0f514d8c018581a2d058a7be7e2099be102def461653fcff5165306052e30a95690f3d)
(k 8 11 0x269ee1e0422a260e8df1d5f10b4b1807854844ebc2984f9ed22b16e5a21938847d3a8a8987a8318283cbc0d0288c210f0108407a7fbb80a8e008c3690fed3371097b514d8d9401405cf53f56327c4d0c010367ea97b50158e544fb7c8d019e9f886184fb67c0404df7b415ac10c19a43d7f320f0d5e0ca4a05831eda44c3c16cfc416c61e82c03019502507013333dbe008e92a5b830fd34d))))
(br 162
(br 177
(k 6 9 0xbb6a0105c5a0f3096bc1ac0dd4ed011f7702eba1285c29ce8f809184a3a9890e0f50914c8e25d4ddc5c5f00dec5ff084035ff7112ba8f86832d48091c3a9886b531f0d33)
(br 105
(k 7 11 0x21c0b849080d371d8173b01a8a12eef6068090d1f70066e0b9d84717a284bb9492a4a9887607744dc7c06e989423274367c246c170ed1709410bfa8c3539e8a46121fd53dc7f810ec4752b627b82339ed95010254f848d8473b1f33)
(k 7 11 0xec0105ca82400401c1a330ce73c07c0cdc1f3b04b9876098707571a50ec7c13570a0087b1f3b0481e9fe24545aad8f4a43b8fabc7a1d999097a8afd10cc24230851c067608cba2a2d8392e917b48c84057ea401e280261af03e760b03e2a3929d661cf6d48091808ddb520a407068ced1a9061eb48747331d)))
(br 154
(br 172
(k 8 14 0x172ad6c05c1cb40b8393956420485c039bad93264b8cacf87a8073702d784d4b8c9d713350273c028260e12099ff80e1fa2e3f80f5133f8ab0c5ad4814c5058941c860c10d48145590bd8c3ab67afb484a1f04b5ab5d703117a89a3e20e0f510f380b12e7eb87e96a0196b678a0b0ad09cf25ab07f24743c2689b3c01f3c36133e098b9561283a28135f15683520b8281207e8b83ae81ea1283829f6b58f8b531095343fae0953412b3c1f9c1bd70fd0b5d7cf0248b3e209287eac1fc91d23)
(k 7 11 0x15203e0c1402d048c2f0740a5a69630240905e12bf0a04d483b178b85e120eeeba548cf311d05c140bb183c01879d8071a4143cdc3ccaf0c95d0503e063a461780503096399024112bf0e34cec124fd2103a910f5a13a1f2c1797ee1c42060eeef602a0618c0c3f0abe208061ea319041ea120788c7c740a8943fc31ca98846030fb8030fd770903c7f1d1f071b))
(br 182
(br 98
(k 7 11 0x2345e1fe3137c24a90586fa23e02ebe4a450bc2f8680afa12c61e85e028bc258ca426a082f09630ec7c6e64ab03fbe3a30a18431f0f431632981053be0b2480b1f0bc16bac2ca268ac218c74c2e37c2bef4d00b5fb85871f7b02dbe363fb6a3f88222c8c7484d9108420f57f3f7061170f0b03d4c24e0237c7413984612f1f0652f610f0575)
(br 90
(k 8 12 0x15dcc63188ea42fc91ffce89230b014630f31d6a40b01e7c4601705de25cc348a4d429bfdf1a4430863fb6a1b87a861e6f600ac6348787980f8103d96d4a40f1521e123d75012049fbd482c8603661497e3a0a5dc1c995aa1afa83b6b0b8d36a129a6098b0c40f1dc510c5f917d906a417d906a57cfdc0b97517a60490c2e5d45afe8593e03c762cba4e026986e3fa0129f63b050c6be8732038d37ec31fec8225139ceec3cc014dd3ec2e549dbb88617d906a457afe887a61627017b15e3f8243ea40f057561)
(k 6 10 0xcf3987a85200bce1a3d0362931b5870a77cdf4903620ba815af87eb25ee1c6907a86ba1d2701d7b1bdf61a1)))
(br 174
(k 7 11 0x3d45b0d30d0e61a290e0083aeb0aa81f0e97e35055b0a473a26cc043c03c7dca460b081a0491d9808390803584bd679605c3c170d1e81ea3d99291047a11b721b8fb83868d81eb0dc8a40f54909396c30841ea3d29c11f887b1f0f63e3def07a7b1f85b3b50043af52cb66610f18401d7f4943f661a2c83e921724a175d0eb0803ae9281d651fb3230115)
(k 7 12 0x5d25290703cc35f218ee0a2e4b41d8554034150e02dd80084c2806f3be8287d983a8708605af3006aeec04d58b969052bcf63a1ec342112c2411ebe800feb87ec3e095e08e1c7f7d857c835a03e14114290ff23090a43c1c37d869c29b3050d15))))))
(br 110
(br 174
(br 109
(k 6 9 0xe430640e03a280e34d0cbd743fc270a24a3a119b6179b78b7d815a90397b8460f659d31065154302a7e0a9183c747c11eb8008391e9806c6539ae02030f09)
(br 115
(k 6 9 0xe41e0433a2a558143e2c2118fbc638508406d5a1c547332158841ae486a32e3cc56ac74053c3953b6c02b18e40c056785ee359d017b)
(br 121
(k 6 9 0xff2a3700e4611ca8df4c004648ce34a03ab66a18ed5330e218631d4d18c06aa808c8a8c63893a4f552573c041c5c0d0c60d151ccc8548353cda171505c2561070109)
(k 8 12 0x1e606f601da843a707ff4e3210bd8ca1212cd48d3900a962a9a310103a72cb03a2e6a2dc076a2e83963078e8081f1e4e268e27f6029c4054d5b4f0067b990341f6a1c834210f019d970c41203c26140d31ec812178815998b5d1580909c5c563c6407c79943952800938a8bae8ac142aa7c8633482e122b1939071ab4f4e8a8ba0e420183c318a83c145d07290014d1883846720c63c21ef0f1d25))))
(br 154
(k 8 14 0x7b03e3a4bc797b9741f308ba0a069540e17bd5908ba4e8873c4d07eb244d0d5501e1356be17b83f920fd58e8025776e740154c77090da3077090276c3484be4940083614db008381a0a369f47401002db1d10b68055304b6c375c6d005db8536d7434be4b406a28ee3e5611496020d81817010ac0c851f77034b8c28080a38c2818784ef7e584bb622aa81f050bcc1b47ed88aaade25ee74954b5db3509417e92a8090b92edae869b8319701e0a1f74794aba4a1faf)
(br 178
(br 125
(k 5 7 0x632e0bdc2ae20774d34624a01565050103ba6158752ccc06a878f37f1d751f)
(br 160
(k 6 10 0x1b2fb0d4b4a7045336ea6ac0f023bbdb1d40cc4630944b87fa05c5d51e2e3200c45d34d1891e2e0e00f14332343)
(br 111
(k 5 6 0x24ba049f814ea68c3494db054cc151f80865050d1f)
(br 104
(k 7 11 0x67e281ea58b1ec24650525e6c1590ea684d079a8aba1114a61c0e3fe235f4313d9181d3f10e3a3e22290e29fd97632d99667d11e0ad87b2304d074fd4f308d450d9f87d0503801ab148ed7f83e5d0cc290f0048f04609481497de08e9fd7e97a8c200585b3461f9a445e7934745b5d291f123566712ec8c878410b661c01d147fc874f296d807f86cfd148769bb2f9)
(k 7 11 0x1887c1fb3015c40047c540e22dd919561d1341c28c5813561d0241c055d8120f3ee9f20e92c0ea59a91f7626824ba45072f722c45d4d589a0e01b3eaaa27051509cbb21043769f247a75765ee2748419a58050d555f152f925)))))
(br 162
(br 97
(k 7 12 0x197d4fe400cfc811f6808f89a8c207034198fbb2980bc1cbdc2b5a05d3cc3e27e4282f9091483814379d54046031e27f200823011f13511402f6a980c055500453050140e8c36a40701c074fd4f32d13d4234e9c4bafe8f89d4ee6a05d748a0e00a0feaa9143486ec0d5427ee18535557c2ea78023d35a3154b)
(k 7 11 0x9a95400e3c4fe46a0b86d48213f2d0241b310f88a9706c240b474fce3051f0f14fb0041f4b10e3e7e015d402a5da8183e0303eca7e05c503fae10e963e0a4f8f40c37528963e7e1e3660333a5a00c5dec05311c23d170342514012f8035611f2d6560a97c85b7537051f71001a90355e0a578e8f9de0f9e8d817010496a0bc1ddc025a3d4523))
(k 7 10 0xa43c1a6eca4b402bb94a2c81ccc385a1b8ae1c0341c0489bb2efbcaf1767e6e5eeaac20382e7621c690f144dd8289e118e97655c3d081faf0072f73b01ffc1e7993d89034b00607e7d4152cad0f52c1ea5c7ec484a8729071e1039289d0ec106c35509427f201495557d0e894b6115)))))
(br 154
(br 94
(k 8 12 0x1123cd20a0ff6ec0eb49a801eb80899084777012023a0bae83104bb8843a690f06cd20480b11175d0d07010b8c28882211c45dd3cf6134041a80878e8f8d2368245e255a45e22c3d4cab09e12501c2c808e82f02a687c1788145c275c8103564be4b40c63d7f411b9045b4113f117a38008ef68017b63404d4026e69cd20b825743405da71a024216c6459741ddaf4e121103f562ceb80968d62f11dc0c4b87c1434dc29c0c3c170034e06c672b34054c8469ca70131ab55901230b0f5)
(br 90
(br 174
(k 6 8 0x15e9e18d3da44f2d012c68a0ab9c0f47855b4946305c05997b088030f124816dd391808980ecca7801d48ebd80623011f)
(k 8 12 0x6d802960388b01135502408f6b6db818c7dd82a09810258fbb55013050f5db23c4b0aed809c301f6d54d401f4e04bbb7bb798df8f1f101e22478291e5e63ba3c2604bb114b4111debd44c47ddd1827beaa0143d43fb76e1a004542a5ac0a6e47135d8db0d2b02a1fb016d81e2787a9d932b52ac0474d41d6d8ec135798d740ea681d99151cc1f25694fb70c61df18023e3e20444dc47b074053ec1d8f812c7325d81c014083e7692af231ff03))
(br 190
(k 7 10 0x2dcd90b0883fb6059b2b536c46dc7ecb7204d40fa791e47ec9a8fd8118297888073f13bcaaba0442fefa7230bb90ac1f37284ad3507c1237d91fb6d83e2f115f05f20d85b180a4f0d816223e0f974318fafa30240482d3c04812bfa9e058bc78444c111f0f5)
(k 7 12 0x370eb718d5f4610e3e225e2bc8c110f0ad5e2bfb68d6e3e22bc8c1e3668c0f111f12f5f005894041c3e4600c043c00818065e0b63002a30f1f102c3ee5785e028fa9e16c73205c2c0f5f5195e02c8c2e1e25b18989617118f80f69a8170f808562bc441701130dc7c0c0229e170f0022e64a9c5d014f23131ec234f1f0b0f5))))
(br 162
(br 102
(k 8 13 0x128c4053b40c055b1706a5f02dd89f131b805130d9591e4791c9f222528298e3a4aa20492e295ac4cbd425110a65d97a98a941484cc019ca03730e30669871705cd30b3760badaf98e0bad97ab682ea404d6d8e66227a1c40f3033513d4c4fc705371ab088163a02e420f3732a82c144c1d1b03a2e09450f50d6261992aba3612d28cf11a5ae28a0149a4f72f538899d217b888f2a0682928b87b1260c035d0d05d8f0d4f8985d4d20c9412c1cf8d805b82ee5e460d450907)
(br 166
(k 8 13 0x198130fafd82d130f80b09a8960b511541668969f8088987f341f6b0d9e8199a816a22602d446c005842c7c740757819130d8ea6a2bc4c363ff8207ebc429d9e83d3b02e4a1f053503f5e3d1ff4b5f001869fa8f81e998986c4f02c07eb888dac030d3f508c17c6118d8fb79833130f4f604838d80ba50227a063e3ff0e0b5840986c4a56a206b052b3302d4a030d1f04c028680a023f5e0dc770a113da3)
(k 8 16 0x966d3a86d131b47ccc15abc4c57af92823ab1f0107eb221f6416ae94a261f3fed00a330b4044c2d1f2a54e4e9cd2c8476aa812e6828052d7cd4350ffd3c08b987fe9eda07c14db522a5b44f01590be41b29e116da7014be4a727809684604d28871f53e70051f53a9ed1da0205c4c4a13cac7c152e8c34a30af1e8f88fe1c3d03f4e4aa147c4dc1f054bb5088069b8fabc113d75030f43d7301ea26450d1464a308349e3f6a0fdb5466489807234501a23051f010740d12a3ee7f1ff071b0b)))
(br 98
(br 115
(br 96
(k 5 8 0x333b40500a5b7ebc0f06dbe7e6e1f8d4b4009a8017b0da8851013f0b)
(br 60
(k 6 9 0xcbc31ab095aab288c2dfa0ea1fb86cbc1871fc8a088ff8667500c478c3082807b22488c4434031bdf3041a8900c4487610fec26a0eceaa28907a06223fe2fc5bc4030890e5161e1a34b)
(k 7 10 0xc21fc9a8117f2d01e616f30b2026a16016a31e64f0221a089ece938ea088ea1a0d956eac2be213844159d856ea3fea20eac26e08819ec381ec3a186f563d87a2217c4a3de3b0b5d4160c3b0896a860a2d66612dd43414ae8ccb1380101d99243aafd80584d400e08c6bf205b0a884ecb00fa443590ddd4fc750cc1c7b1986d0c03113d89)))
(br 145
(k 6 10 0x13257a18982607829e92a8292b886b051182501094252044ebc415941f815941f47dd750e3407aca160343d34d15e0a02818d31fd23310161682d248c490926a5a0b6509)
(br 125
(k 5 7 0xea02cd4bea3252842b4f1d46415b59d5c40f19867a69a19414079f3113)
(br 105
(k 7 11 0x20d3414c1a3c24088680cae9397c52022e5287b820de2131a1608f2373c10dd2e7c1e86e1fe9ad60947b1e1e8883f0a4342c045c4c268b81a278a40425145f01aba5203c57c289ec484627b5a0ca43fc0f699888d6d01a169e25091b)
(k 7 14 0x1fe9a71028365282494ac2187f83662148ea324303c445c1108cc41844c751985088bb89e8262b0249461608fb665aba42e2285c2143fc37c14502ba84c680084a291875370ddbf4921590f07da067e21b4c62068b9e82dbb2146c05130a3837d052beabe1250f7b)))))
(k 7 10 0x2d128786a0781e5bc2c6007127a00d0c2505630b44d8104b0212d2aa83a48062951c07819ea88920b1eb18175f111d541ea7b81bd85d250940fd34d00c5c1c4418c3fd342e15406c600e9c33472fd5103c233305f2b924928b58c7c417c7041ef62343d8cb30368eaa4685d641cfc175b80eb2033d6d)))))))
(br 155
(br 158
(br 175
(k 7 12 0x13ac91a464680164eb22e8d1f71fd0054285c6b2b684e09f84955f1e2043a0945c0b8d296d0ce27d7060d49ceb1d72bc24a4681127592348c05ca56401cb71da72720840ad8430b4ea9298d6d0b03a416daf57)
(br 169
(k 6 10 0x188f8bb02abb280503ead055f7bb0469185e157dd32faf65d974ca08e897656d28289823e323c9c2debc7)
(k 8 13 0x31f86b423490b83e15cf71a0bfc9628c98a2224eb2258070746614fec5d93ac8f81921ddb1c8c5c8b1f55416c68e9821860f1a0856edca34e4e63853a897e8fd6ca42bd38a505b42c75ad85a461256db4bc4290c5c8506f5c1429017344994846271b4a074c2a58d086162e38894ef2c87706541c1849d54afa10641efa433464e13859ad5129930b485096a2465683247025e6032bf261066040525ad0331a46aa4376128b4279308f932705b07d72a23c701)))
(br 166
(br 122
(k 6 12 0x118921f9e80ca3f78702671b16cca5307820883f3224ba404540a8d84a0207d60c075d6395ca56416d749411044678322e18225d27022b64a260d84a923d19094113d578d)
(k 8 12 0x46008af0f2342d5584538042d2c2dc684b5ada02c44ad07b0a0e87ab2b71ada155651e0eeaa4605acc49de08e35543997d55678c810253fc81b72a94212aaaca8a49488913c68160949671b436ad821bd8647f46d830f1f704ef6199904f3ee4b058881f85714a1918df7804ca5b56c65091f70d9470908f0e2d3f2141491a185cc845240f05a205642c92ca12128b4e30c80f5611116459b31d0b230115))
(br 146
(br 172
(k 8 12 0x154130cc09086f5a915054551063e2a8cc09086105f9c5564d404d8b0255bb0b38206a7eb22cd94461b020354635c5cd48d84542c0502f7632638152a0e5d85f71302a541c0ee3aec094a83ace282544c771d760882418898282cb68eca83a881dc75dc799a03ac87e0d611021a19a30fe24549c4ac680291898a913a51501a82d68444c01e796274b2a0e1642405166a48c40879966b6ec5718a4e0bf1ae8251744e54251703fa5d592351c729)
(k 8 13 0x40a498b5a08b685c6d03cc2209f1ca45c2c14a48222e088222a21368da520798340def071856111fa22dbbb7c81bdfd226c093846eb67053d08e924cd682a3086d9c5dcc9deb426584b64a23cb6f7be0a1a0a524072d8fbb684808b38460aee6bee22529207e119906c7171abc2e38ee11045d7a268822ca52ae87f89c698e0e84664c72edee145c0db0652ca00e53d609077c1071b6949c4c097b05bd))
(k 8 12 0x12e2aab87a56848fb8af1ee28943cc13ec46420a81c978402a555ebc0416c3cca4153bc157b0cc68d8295d9085ba70f6195dbb4b06410dd8a5ec56644b05443762b8ca860a8cc0806d98a8780d45415c1591704e59174b1828dc51ec350f152361010b0425d8acc812521047a0d151b03a4513126244e10a1c7e2164f42d7a3e22ce0247a2615ef43cc0917b02590f31b086c708d552157e118e39ab94a48084a14a4813bd671f467053d11eb))))
(br 159
(br 118
(br 115
(k 7 10 0x15893f104a682a00c822b0e08813279e5880e019be0a2a229a3a07e2a79e2c412335305c662a9ad23480b211508eaf0310e920245ab08feafd818abd88e5309b865f00d04546c3f1339d)
(k 8 11 0x108783eb4c180b692f71710e3a3982c9d922c8ba8e2c43d4da53405078fa589a8ba7a028697d0fa509c199af5e9a693e1acc99e3612261f5740f2706afead20188e16054141e730593e987e214a7c2c438bb619f0bc927426e2855749c9303c210b8369170162a230193e01948fb8152303d1c35238fa2a073212f61e8bbb70221f0627ad20ca60789eb449e78410f0ad0acb48a602f8d140a94ac5a48c10a387cc2f05c7dca47d1b0931))
(br 146
(br 174
(k 7 10 0xb42d2f3b101e62ef9cd5846d7d5500c745d8b8611fb523c4da221b5446c546d2143e6238798b22246d88b83f0315c031f1ec3da397b86a2a2ec36a4e1896a6d0f6061640c9c21bb178b02e6da90529)
(br 171
(k 6 9 0x11e23cd79411e64fdda6d05c173f36ac9381d7b03ed66d1b0327c20d9e0626d617065131f76d29)
(k 8 13 0x3596c1f1b52c44d2b8c4a52416aae1fe2d4cb62bf2aa0ae52cb020caae1fec71dad0ca40876c47c0c35c085207dec42911732fd09f1c05a3e35362462e0888fb2238798236d089487d57205d262060a06b5289a6c687da5ad114b11f0592fd7308ec2225be5666456b08958b0a534693159c7271704e3ea504e1654c7dcc1125f22898ac8d34a4f8e2eda09d343e8fb4ad34d1314ada620a66047760ae38daae1fe1ac9c09c7f5ecaf93a6138547c589188b2927238271115173f1)))
(br 122
(k 7 13 0xbad31b0ba5a03d075d34c58b82d5d4d2708e4e2100ec75d3482a042157301491651e9411cbcd4053dd34d0b48e0b5659e06418a4084a52405b4244c210982a8f7190030504832f481978d8596d3305e3549019d0a6155f1840610a9c5b48f8511b05f122a29116831fb0040104ec4df291fb491620e369483513044a5255484138bc44368e0a444d3030e712292f3d57)
(br 158
(k 7 10 0x36d5303e6d510b07ebc28b68ae46690b78b02b6858532cb68596de31426d59692d290b2da0fed44008a717b7615922c9a176c22eaf1a164e0a55cbf2b8f84d130f84e492342d5cbcc62d684957232bc2bf09254c2be2d4efcc1314d5e05b5541f07ebc570c49ca31fe1017032305db4071f0b1d21)
(br 110
(k 7 11 0x522a067a0fd78033d5795e00e0403593d15a5a818fa7d8ae11206b2168e8fd9e282996da8cdf414cb47b6a46da2dd655e02eb24e238d002292f309d5427818047484270c2ae2329c02b38a00c7c01da8055d455e963292db445268ca123111a0b8852c04bb148843b6aae0aecb6a00ed5ec651b00a96085a76d8165011f150b)
(k 8 14 0x3158e8714554596b9b422aca49691a161440c01acc48440300d65b4f4046ac5aaf1303f5275d0235d27c700a2332ae9a42928833594f977d283ea8b5e989a681b4d0b441b28591c4c245b2d40a036d11c24a50f40c0469dae1e94a2a491988da5a8451c009f4daa2009a858118287fb4cf55c21c610bcb7b0d93205888921f42fbc3aca02fbd2c1459328084e168465e6b213899231ad957fc652be9f480fd2d1d031f15))))))
(br 127
(br 175
(k 8 14 0x155b4e108d6d570b270536d23db869530d03a9e01030586a23d4c34a399b682603a8e660ee997a88ed20451d4d3c311543a8f533492939c811690228be10bfc0a16da0a525e105b69794814eb4e48f6d250256da9021012640ce41792b68ef0836aa8955c12b698d7858abd784e6d8d0b411f46602e663a4ec901153212845c0a5d26695170448e530ff4d0845317316967)
(br 183
(k 7 13 0x1622d213de2c0ada2a9080b1102c149c8f02d5403478660bb71d04705330aec58d47808773f10b5b54c9ce4290060bde148f41d0748408e39387a5fe0224f8e9ef160eb5a98da592d45392162ed540b1d051a58b029481d8f03a9ee5e20c8c7511d8b0e4149c064c128cc0264859c802171f458bedf9aa802192fac8fa25058eb6a08089f8a988e05cfc54da40bc967)
(br 187
(k 7 11 0xbb510a41d278f9301102211499e4cf42e888671168d8833e192744e409ce7844c8c29f22a8c85b2503714749e4c0458aa86b93812c44e292fd0a5c49314e391a1908825e10bf4d7263ab60b6c4c704a7f23ee14b591e4c821fedaa611c02722c84727390a65b25416d33)
(k 7 13 0x33c28c709cbc4032ff31c7de4c040e83e4e8b9324cbfc610270a0ff0a4a5688521ff165fe4709a52d72615e1fe3a18a1feae1f19416d532c4cc93528ce9a1f0cee2a50f8188217ad81389b8e9a94671f87013c98ca687eec26c4817620f44c36c694c987a2588d0ff6d0b415705))))
(br 119
(br 187
(k 8 11 0x2f8bc7649401030589953198682f8d5a4940314602337726002c3f62c95a444256d0355f32c762c00d4ddc99486d23c44745a0236eb2160585d2d1902d8b5d23d477316e41eb173a0e1883474e418db9a45cacbd8176de2ca5445d1a83faf62e5c4b43e6320c4fc1f30fcc434a53500408ba62da41f10674b1652a23b264e148b4018a8b1192d007fa562d741c1c63e3069abe524a2e9a41e2274ba5a320b4333d5d04419aeb8866118b9d0727eb)
(br 183
(k 8 12 0x1b5a62c0762db48b0588938660106822010303d42c4d11c3c406ae8c4ae32274c41c2381c34573502c3d4749ce433008021a04b1602060c4042c2b89865a7ba894b92294ad9f7510674ad24abb8b01d4d136b290529a1e9eca262188b46434998bad3712b4c41c2880865513314534ae1f916a2623a4f26052bd27ccd7494072706626d37105fbd04abe03a600f164a130960e95343d28803561957eb)
(k 6 10 0xa6030620e238889a57188e9c8239aac82c5702dc53206198689a0625fa263a0183844bc546d0a56d070897948ae0444c369a43832834d2b928e24d2deb)))
(br 115
(br 165
(k 6 9 0x9e4c640c93ac80d13c98e99eb40d197840d0ca32628e93c98086b539dce40aac99c651d2dc6a27199317)
(br 172
(k 7 11 0x1561d2d0df232650b0035321344035b134f6248c918a9c8a6679ef840a919942d041960d9fc20846a062f49eb1020668cb40c2d144a6060b210612f145919940768ea4343daf8b21d350320c8fdc083519590ed18180cc59185fe0e8fbb2858a82a09c281c151953b8a320d24609a8c584d0dc51d2793)
(k 7 13 0xbc5402c560ce664130561406926ca4715cb039b9126bee062a3a21f2c477d1c85fa3ce85fbf0747d23afdc38a81b383967777b19c2a890399e33c7dc7c40abdcc8e827eb1950464eb038e4049aff781b2a660c1d7b15850839e192f989d152759dec7d40aa0c7c432b3b9859eb0a73a836777067650300c1ceb1902f651505ef4d1b)))
(br 118
(k 7 10 0xfc405c18073e6a00d64a79e3ae0c940a606bf9e00c0383590a8030753ef1b00a7ea41afc3d46be7af57c0a8bc3447b9aa7c152503292fd0602d9425031534d7e094543d1dee640d15252b201aac2707530bf9ebd24dec448180e4e49c3aea3bb8475b8390753ad33)
(br 146
(br 96
(k 7 10 0x108163694e58022a73c016d14c94356e02b06a20f529a10bdc01a89fc82551a51b434211f3154368f312708e35a2ca47dc031c80a0d52c58bde64554593ea832f7330142f105694054bc75c367d422cbfc0aca0d830135)
(br 206
(k 6 10 0xbdc5dd1aad0846032909c5209ddc7ecff64f97746155117a1fe2880d013515a90012323de84e2fbd18a49616accf146024a00b68c835150ccad010d6249c950bd427c5032907)
(k 7 11 0x2c034168c940b02ac24f9600a42ca01597143650c7887368da060a1ac0c1cbd36d594852070ca7c29478cc65016d01c0b7a144a413a8c7928fd83294e08530e27dc349c1797023094a532b5b4a44791f026a2b41ca79425003570a138388125368280e3682a7d861409aa7cdad61764b460675cda0ccbf47fb0210afc9ad486865010b55)))
(k 7 12 0x1616534831563c95240742c0460afb9833292058c10549650c12f34903264928e2a2b56459035035b84d03532f5d72d1ca0107aac858068fda245f25a00c7ed129207a8342c5402c0d3c6672806920b01213904e66290bc1b014042c8aa68330dc09543f07a8d564bd75cb4590d8b217c3f6593503054bc04732a94a482f9645f552f1b0aa072f3347eb))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1030000101000000000000000000000000000000, 0x249609e48240000000000000000000000000000) :=
  (br 137
(br 122
(br 182
(br 127
(k 7 10 0x374c43114863ba362d0499559178bfe17ba882ba559239ddf8473b13e5617a381f4f959e8d6159dcdb782b0addd1c34988adbcdc1bcacec6f37124a58d3780caf480cb78950413ec0b3a3ea5a07da437a58ec73dd1c504940fc8143b9b7f2d2b35)
(k 7 10 0xdd07250277907adfba0e36116de09c9054010ab783f01c9136de4d84ea928fe4d85f672825fc1de41bd2ce60fba3656348ac159d83f192f470d6fe3b9b042563598c546d8f27ed60e7a0a85c7603b5813b88625f60e3616c7e2a344ee3f716f01370620858dcf04dd1cc42792fb07fcf347524d82ebf20143f2e3463b97938de7f03f232f29d0bcc93f2b2d091f))
(br 166
(br 105
(k 6 9 0x1aa049286c09754dc37b56045e6e9190fb06f37dd07ad606df451dd005c4dc9c6b1b86b3a5a3e0b46c005bf747f2d1f2b)
(k 8 11 0x2ba84a048d9584e04956196b31968f8333b970224a28de40cce968024e3e07cea0fb19047d12d11971d4398c92807d95d5807d92a08c8560b2e2acac27050c8f9aad97a28e85d4428452c94470449c0648de4565a088152c2728dac2d637d1473f225ed89622b63e2a00d87fa39dba802d50fb07531111d41f632b608e178a17949c4739e25ca292d190903608c24643d31750ea362d97054f1))
(k 7 11 0xf9683e9e2120f846a087d838ea0c47cc84312ca34fe5a9e2020f8832e3a894029684a832e3c8fe5a3e6a00cb7824d5647c540d959ba239badefe3e0e3a8291b974f1db07c1396cb97a1fcd22573dd12e76bd277d04ba16e928bd271f1500f3dd1b09c7c010fb0712abd0fb0e5a10102ad523989dba8dd0103e32313b974f111)))
(br 158
(br 133
(k 7 10 0xfc045e32f20fec02621f8c908013f03b363f792b056760db51211f42876d60b2e12c749b3f0460a5e159e4040fecb246627608c040b908680130909e4fc25d4bd008b21f0f292594691858160325af25e0048401793f090fb)
(k 7 10 0x900b09792b044004edd43b092101702750bc25e47c36c424a792b00684bf9087f2b09cfe32f23e6a1288a4226efde42706b9b4f37f07e2b6bc11f254086549e14051f254db352881f2101f9b05dbc146b5cb81805c022705bc8f848520052c0bdc8a4449c09213aa162f0742b8101790fb07))
(br 162
(br 98
(br 115
(k 7 13 0x37652fcd2380c03730fe7ee1bdfc38d0b56e20ac19856f7f3f711f6fe014347fae2e66a0c84586b7bfee81a1ac1f237ab3309b0286bfc86b053f5015ccac2f08c7e1a634696178d6164fc343f4009fb9a8035bd64fc04ac9db996885050be158ffe685b9f334fc042b2da9435bc389cf344b19a96a74f90fc3bce1a6e17b9b3629d9a3a2f0d090b)
(k 7 11 0xe84a280908b41551902d2f1d314575037aca08419b09450647909070f90751cd15bc50ae8026a1f226684209fa9fb8354573374b5ac6438871596f256908e00dcc0d504642c948adf9205e1d03858685a29f541acd0b9b092b))
(br 110
(k 7 11 0xb0964bc804858e928560f9450623a9b0bc665c0f900b0964bc8191d450023a19252b06f1d191923a562534cb9a81605db92e0b51094090f93265dfc229589b090f90ded32fd201f2c9790123a8a6a92958d2050b216320b724d2572e6a06094ac378792f515b58c84a79090f907)
(k 7 11 0x6e8fe96323e6e958321f3544b16b595818120f901612563f8dd6b00978f82f0f8481f28e085a0b47370d67e0f824bc3e40efc0c816561206c7cdcdd09646092f750288d828f80b9b090f94f105e17deea59542b096de371f07c85838134243a26c620a7e0497a78ba803b787f076b1900c0ccda788d6cd034740b2f07090f903f950a27f362d1a818d28f4f19729)))
(br 166
(br 98
(br 115
(k 8 12 0xc60618cfe41f94901b964f5034dc4f87c4fe41f13d6f03194613518892b6029601231990ecb27eb9a0750bb2490d0093fb190c59e03ec139e31199901412cac602419b3cb27a94a17fb36cc963a0de63a20b9942564042c631240408dc87e8020b756027ee6a1583f204c5afc0c1f907f4a0481c583f37e020adfc3b6e3fe5a07f6e4036b194ff2d906e3f5690260c0c3417a65994ffb90c411b9d90cade308481b181204bf985b04b09a85b4b650127)
(k 7 10 0x285d48c0b090320fb225d48c190668424b4c40587c80cba91808ba91ad988190048c3e4cc73041190f918858ba188e9684a28024753c44a1f63d9445d190f2161208803cb791c5749c3e41c0ea5af24503ec059289f0b456f591928c5a22801853f114342c240b1d2de0925692b))
(br 106
(k 8 12 0x7c125609a321f2016fe27191f0162d090047cad6c2b0ac3ec0d8287c8166082874242b09ea0a1f21589c5a12060162d092b02dde3b005d47d6efc1aa321f211cc5d48c18c3ec6eb6310dcac7c01814c41f908a188fdc08ec6429008e8586247b83e76324e11c647623ba806011d2d094f10563ff5b08cc4348036f2f76f11a41f51deec2dc83f22d818230fb019fb06e00ad802b9851f064f646127748e00f683a235ff2ecc242c32c643ec190a2761d371f063cb030a20652062a24f77f1b90f92707)
(k 7 9 0x12e6a03e56c0f989070b6310f903112320cb089c018c89d2e8401f29e232e6314628e84f192e2ea788c968062d007c17301c07c11a8450f94b8196c4a483587c838d20fec3e4ea469e200ed6230f9031129)))
(br 106
(k 8 12 0x7cf14401157b00e023246038c6038c69e236320741d194f118c67d3ea83988487d8362303f8fd4675408efabfe32c68a0072a1763257541c4f106e208c9ec1df46c243e422c1dbc4129c023a0ec6c208ef2c01bfa8eacd8060761404fc24ac31884075bf8c6f0104b356f635b09efa335fc7f8105474042464b7012c6b63191c0c6ebf96e5b808e832c62a3d9940c84e087d09474f1310ecbf03f3962afe1d876064f11b0defe12c4b0fb151d012b0026bb18c872b78246c1d012b031011d37071f)
(k 7 9 0x29cb77e1bef2c021b0701f24623c3e5964e2d8080716c0f8b4e1f96c043f52c4f07989c15a29932f7e4207c804e58026f70fd32daa013514e121a4a56012321f21fc0dcf0909b7f56fc92b4515))))))
(br 133
(br 122
(br 186
(br 104
(k 7 12 0x23ac44e0eb4a8e5e0bb7a01171d80f27430057a07c7e403dc9749cedfc403ccff43bd9273ffa70867abd0fc04313b062ea2eb9532ffa21f397d5827019e8150fbbd04e3e313b07e060863faa1e1248fc8081f101c68ea8e40804541f49fb4061e607d90f9cbf4413d4c44d27690bc3fe275d29)
(br 94
(k 7 11 0x977107cc840f5e83e64a792f5744310e9c03ac8372276bd1fd1a5f3b3607c9731ab01dcfccc87985e17f28432f996ff73001f3a18783e76bd17e065f3a8e099ff4434f98f9846a45df2ca43b5ed384dd8879365e0c43fcec18e3deb7f8153122cba5e63dea5ea82387987c40c0fbbd03e629030f0aa8675053d)
(k 8 12 0xdd148524e83f24af26ea744ebebcaa83f206cd2014f41f44431281c2510c6cc47cf7412ee99a478fb1ba97251082f1f13d0329730f308407fd2486c4791f906236073c82e0308f9a2fb0f33f906a97d81a841e7a207989f31a11f373dd0fdcb917dbc956211fc802bea0f37329a927411c4c3e85ab150e5d5791f9284f21aaf25f61e62caa03c76c6e74fe407984d311b03cc5e0fa20383b5e8798bc0fba1311f373dd4b)))
(br 158
(br 180
(k 7 12 0x6a553c86a421092e510125f2690bd74bc49447ef28128d5f5024ba6961d52710cfe0643f54c0fb5d01f609d103f407e08be40718cffc1fabfe32b95bfcbc4d607dd5ebc180fb0f30aa7fe0fc97dbb89b09e5792d)
(k 7 12 0x1b23090b48d9b0f23407c1d502e92b9948b602f08e59d9b183cbaa4e0d764abe51496bb95255051a9256a9483ed509d1355492118c214316c05d4e8ea40cc1a35dc0c93d45d675ce5d50471a77492d010432dd50099d1f4bcd813210862670cb93a881e098484b93ce886f2a210cbc8f135817819f0913d43e0f04d508326e0ea8480b2f1a2189b430f028179b095303))
(br 166
(br 102
(k 7 11 0x33b82847dd430868e1fc0c8e7a0beca24a7ee1e608e067a01f66aba25c0f74941297c80a3720756dc3700709dd25e50947a0600cc50a2303207250947c1730ab77b72aee455df9fc60bb8128f6ee6019576e03a3a88132dcc545e45bb9b4938320c96413a1a39fda475036279bc75d2d)
(br 151
(k 6 10 0xb4044c1d80fbc505b125fab6329b3101f3470f43036157328473a346e8e364e0c9684823598ca0f2248f05f4a307988dd92709a31d92d7706ea223031511b9b4b05)
(k 7 11 0x264c43ed2e5180e038154603f2899386e3549c3ec23cde3bc804f2eb81f7a25aee188ff3a07ee6a961b9ca8821e2a8d2ce7ba6d9b6962a2189d430642714ab5d2d0103f400ee50c1909d139c0fda1e8945e421988511f510cc68c250388e21a582f343c13173dd13aa2218168c0707a06469fa1f39720c50e8c6a8160c1892a88fdec80dc247cda23207e5271b)))
(br 182
(br 172
(k 6 8 0x1645e54391684c282e1b9ab22b6244c654d50dc5c6a89a458c26a4054dc4c371f0126f220e07ee42920eea7546e0ba748d27566cc53692d43)
(k 8 12 0x25c4aa44ec3ce38426a938325a2612098029389a891c139137770099d579e881f5a37f101f518eb863a34602744a23f2f21fc43e2314326c071f189d81f4da7d9b83feef094c4244189ba20fa8b8862d22e8fc632e0a4e0c50c18c89d86fce09c711f59d25c9544311f30ec910915227094d25c430c644ecf747746c0843ce8c0fe7063c421878ec3cdcc18e5421913b04b8e0e6324225130908e913b25cfc730eea24e266eba0971c533fcbb486e0c4138e4a08f7346274d7929))
(k 6 9 0xd7091f92d5902e0bbb9b922c7d514232350d777631f92de50040644cd425804d5e794399551c6cbc8953b0eb360a1e697ba6a85f0515d1373c14700aba1aaa92e910f33f29db)))))
(br 154
(br 94
(k 7 11 0x3b9507c9368f3026ee9e1b0923c2f034243e41427c3e4270a01cbc1dc71dc4c24b75c94e0ecf8589502eca9c3427cf9de1a29bb818c8911b08f050d13a1371b26e11e2f4e120244d8b8ecdddc0c09dc8132cbe8274e9e0685f36e09d3c7ad42f242d178027b2ba1b2a2d43414dc16a6c646276062773212ab3b203b5031a73b110b97)
(br 106
(br 97
(k 6 9 0xc40464e085ca80b8582e07926e0f90c63b2a4a99baf5030a26303178d8171e18edc11e6acc11e6d38580c036b8ee07512f0109)
(br 157
(k 5 7 0x7795e50102f3e182fa7736003532246165a804171232a093b7703)
(k 8 12 0xc4acf83a1dbbeb959227283a0613aa1951bda05f021d099f19b22085a781cd0e84918581581848e203912843a024ec0c1623dae00a8849781753c0e656b360983b834894c0c72a8813ae5eee326e0052c7708db86e092f29ca2550c1959f2d66f342c090269d82488248c16effaa2079eb8f88774f36428443b17cdbb818014b5b8bc3b8496a18cf812ef2206337224607425b83bae826774fb70314ecd0021266a8cf88edc2c0147cdc0301daed177092f19db)))
(br 98
(br 97
(k 5 8 0x23c8c36c663c342401b1e0173092b012278e01b1e1203207018f230f9)
(br 157
(k 6 7 0x8c041707e6c04e3e448c2c010300a09130dc130b7b5a80a1584849cd0b96f513a70b8f0d)
(k 8 10 0x5e4409b284922018451d0b099f03a0607e424bc13348593ff55c7821351d0b2301c07eac0c74018ecd826ef07427320eda86828d44ad360604e44121b426e03a0d0be66d3cac090120a48cc844344c0293c0986c7cc804223e0376400b9e695e09958130f98511ee64f4f92f1659a03027ae0042744bc1104c732f0ec786db826a75a83e230135190d50903202c8cc844344c0300e6c48825c4b7730d2ba1db)))
(k 8 13 0xac04db1542b4b0fc8c67776db80f28123336e2f4e3bc5f2354bdb244919501f4f5aa3d2c14dced36d4f1e2dd522eee121a2dc4ff37ab79b9cb77381917044ec139d47b79d7a813553fd36cbe2550451f6e5f74e2dd441585589bfddce480a2b18cb80229ee5b6017fb004ff465bcfb42c1592222099362e04c5c24913b775d01f23e61d9582a544243446110eddc4d3c2468cdc371713cc28cbe08572276f60247c560244c3e46346142b28c4ea5dc0e8fa449597630103))))
(br 158
(br 102
(k 8 13 0x4914d55405ad2271710b2e0a1fa23efc44d16c4c78834cba181e0b02ad8fc3c409cb6240c4408938e31543a021216ab016030162e0351c13554c3a8d8d527138d4d00e80848582205019392bc80bb726e5c057502c1aaa826169a00e23130b2509db0111d91e028625c5e15a404e5c1424818030f11436b0020083415d48c0fc65d41e4050cc4010a25ea0a009cc644943130921)
(br 106
(k 7 12 0x3940f18346956a600729878f8275cac5b0181f60923490925a03edac4697aa04812a208c1f7024f58f14e131a1609655057513616120234b05750d5134d88c2c24676c036010575230468580bf88017f1d709c6dea8ec2e174e0c42c008589f142707510925)
(k 7 13 0x4b0165fe0312c1618add725e203a711970ff47e548b47c403f4747ec6bce8903f41fb9544cd5841f1a41fb9a89878a58962797e81f60921886091f144b7fa485505c2c64118260a091975db0028991ba83ec2b04951d5008344c2494116a65a0285e15a40fa968761245c144c56d600c3fe863a50da45ba1814c405a185a0a532b1f9721)))
(br 162
(br 102
(br 174
(k 7 10 0x239b3240123951a49bc9971b87e1f229c8f0a07c83837076643e419128320a8ecc8044e7c0ba1464011d094859905feb202264614e5f31f705c77338f36120bad402336d44be08f39a2f364a8cd9b3b3d047d113334cd47170d00ed200f907958501e6d740116e3fe35cd1d3f91)
(k 8 13 0x123eaab1daa207ccec0c3107cc5f651ab3f9b1363ea091d11c5e289dc5147ed018281f24be480344c3e4164448cd92e423aa5c94910f93f70f312e752509b91033d35409230b22e23770a16f76f30bc1a812bf39bda024bf95440b8bf96251c6a8480e3b9b8b80e0525c3336761b8ee125e06254b685194d828ae898281f20e7f82e611f420683f432d644e879c5406af80200ac83a008386f38e3085ccfc0f9010f33555))
(br 106
(k 7 13 0xe507c77092f142d6558d6eef60c543a236065b8913b17818030f900e4401c9a30f339554010056b6a89491a1a303007f715bed440ed446e746403a12a8371f26c0a68d0c8d1ee86e1b86e323e284360175232f4b004c900424941b245c6d51377a2f1b9903e4dc88dda812232580df8466a9da4b0135013aa47f194e036e0482ee27f0048c06dc4ff3e2351dd190b)
(k 8 12 0x3a978092f472840c284ac0c014565e7eea8f730508c898d40081cd79c355406ae20a31131120a3e279a44f9126cd9051f2b056d24a0ea26e6dd2556a05ee626ea07c856ea026a3207535190d6444c6ea8e44ae852c3987fc450d1f0592f9736a88e4692ce7472f95386a792217b9b548d258e7d917ca3a9c363c13e44accd068fda83f2b2441226036442e9631c2dcbc644c24099123010b)))
(br 166
(br 102
(k 7 12 0x8f110064ef21512e2e03e56e07c81a7f84ff0f1018893c285a16c1fef74c50c925a27a1006509683f010b1915590440e0312d75b35b0180396a48b88fb30152db3750523062892245f6320badd190143e5cc314491231192db3a1007660180766e61ccdc1148d7d4117372c2332acd9808588a5a2a0decc0300f9c9c08dcdcb01b30b7909)
(k 8 11 0x113105fb616fd24ad8aba107e96835b30b309138127a8c219a7f36f664b1d0f6abd717d59a1197fe8ac858b60047c7c47300c28a20042c3424159142684dc050750502702a137278503c02b201f2b602052328c038644cffc7500a885a003d9e5c080858684928433ab5456966891a15d72d1951a2379c68dbe5d999a9616027542d010010b511b0b684dc3a8283727850c570ba82918020fd1d51e01d701b032751092579))
(br 102
(k 7 11 0x5fb4064e18849010fb07c918307540c31a48b8fb860ea818922f326387f8d269676f02550e80848118998e1203920b86daa048129a1701043030beacd86e170f0c4c700cc6dc030484632ecd940903014d6391)
(k 7 13 0x5ac796a364787fb20fe6df146898e9e543f29d3f69611ac7bbce03c52d44d91fc7e4ab27d9ae5c083f0fb33445b30d69c244b078cd25c091c8aa84631c8a7a85d3f9569d562888d610245fe062af36cc2e98f1c634f976e3a022fa88621b886e8f488f8063f0901c90dc01230a2068f144c61fc6429f953cca78d81cb14f1a3a0212c925)))))))
(br 139
(br 162
(br 171
(br 195
(k 7 10 0xa6821b23817290522e07823b8b63b81835bd4473b8a1e302fc68a1b29591dc17bb8182e17a0e3f7292f47892d05d4f316682deee4682f96f05d056404ade839b4e1a05e642f6f1ae852f3045ddc0ce42505e8e523282fc74701cc99a66ea85b1ce6868b2472f6f0b)
(br 190
(k 7 11 0x250faa08251f1502ca404c5c452f1506c35454104ad11b0f80af382c72828b0a3204f9ca72d3358e5b0b0839a7218447e71bc2c739b0a1288e5e0f88b81639cd2fd1d067173307c7717010262a2744c8a823222b3c2d05cf80b5d016ba2605a28b949ba1bb0216521686a72824a0e03ede60f8ee2edea5a0f820e69287dbc9d1b3905)
(k 8 11 0x1f04720c1958d070ca733202c83e697ad99a728c9cb78582f2eb794e2f8a70464729485ede0e062345c16e34079414e3853a131c5c29204b4bc6414aa8292f0b9acb474cd0aa261d6b0cee61d098b8dd29112525a5e0e8e6605e53820943ea8201bc9c82e22c7a88e6622ad8390305b41392f2fd05e8e0e4bc0e14642996829ba452a8671704589292f04a6a825a0852f03790512fd71598f201e2265fae2b31905b6f2f2541390777)))
(br 143
(br 102
(k 6 9 0x1747d56cd413d414d462a60cd4c6c05882b6328a19e38e27f06b3f3d1145dcc790a8f245355519c7b0e6b79e8a5a01a3ef2a050fe7a0d6f0b07)
(br 82
(k 6 8 0x2d6705a82793508296061685a827953006f2450b41fcf5bc49054b2b150372a010b632688fa8f29b06835459f2b6f007360d0539)
(k 8 12 0x5c34144c310ba42298e89b383931410ac0e838568a0285c1943415fc7c0b00e1a0a262a00cdc0a0166405b50b7905401558179a3a199560d01a2b9a0a260055d71071767bf01a262786f009cc010b35131502c3627c0c1672f20687fce039684f06de41a0e11566b622acc1c0d0ea0a02e2dd354b2d402030345411435bc0d01070b01426cae7c13cae7c0c1ade255dc040d0b394119)))
(br 115
(k 8 12 0xfe068e8a2398e47c48415bf84f2b13001c16be6aff21a011441fa4f5b82b6f199a9c978a8075b1b833b8822ff377a00e2e023f330fe210bf759c1ca881f52f507d5c6144b1c8f883881bf8eb82536b790344b4f30fe896e212cca1afe198344c5416fc0b00efede0b54c0edb8d4e484070b5ac058b7746c2dc354b2f6f0582f770d67c0ce5e43f8280eb7c2879852f1cf75fe41bd2dc41bdda963fb5f7f01a72035bc2c74d40d13cbc3939db87f5f35131519)
(br 87
(br 206
(k 7 13 0xee2d66cb59f0b950520e636542912e14262e0206aaa8207e80bfb1bd25ebee0bc2b99425a55293f3324c12ba46aa60d7a22f0365f67f09afeae9141ca40ea280c454488aaa0e0345e208adfa0e6aaaa605ee9e560d51474455504a8a2795d09ca081786a82564a0e81c1997a958984f156840b354145156f)
(k 8 14 0x175e45d13c0a82ae898054b05e030bc543fb533f550968824d8140c052f39792b0279c8d4844c3f9544d8e5215856fe832e26c15d22ee383c99867a25241531b0a6522b0353f71516d541acf9ca092a054cce29af28a0e6261c9a978061c97bc8f3ba3f83545731e42a3c9aaa8b4a433115bd3fe22acc450dcff9fb88a7f9fb06f2b2297b9c81c5ba96f25ea06a98e28aaa2d4107))
(k 6 11 0xa958820e0e43f7014e714ac3907790664f2b0e60e2a1cbc898f236036be67f2ba1026ba0154c33c71b0f2aa389543cc1ca4108982b134102f82298555dc70f32997)))))
(br 127
(br 143
(k 6 8 0x2581e4204262060c4b419a98988b382081841a902869b82622a087d45331082ee20b1ca8410f0264e4163050139)
(k 8 13 0x98331589a09c80689828366f26124c7112909e009a8980101ad8024282720211305539305b4205a080099cc86f2f5b14cc4e45305c9ac8c82989888960a45c44bc0747d4d482205f419f185ec66a31a7899c84b2f0298b8988b385e0ba12e68628f2e97fb19de54045b85d25a129c34128988b78131704c4404cce5641d296825e05fae88e58985a3eace075062a9a8fa89474994a71e8231801634f12ac64185edfa664a260cc019d4f20c715d251b398527))
(br 102
(br 146
(k 7 10 0xdc0b889981e0cc948a2e01c14a6029980ee51cc0cddac640514c0c8c113ca54ace38b807e7946b59c717029f86ae38b85823133580b168389e0f1b6308f32608b5dc2d6b3f1ac9b1f3170309)
(k 8 12 0x14c0e9101e6a60a076a45a8905e4403ac938080bc89b81117010159f3cd482d54cf9e58c16a48b8481839cd63c2d8241c0379cd465145408938cf0b80c884217f663a3fa28a84b383d230c6063791063d503001a4838fb8b84bc858197300bc6192d00a0603f21206192d0dd17028464f8481b98031b00e128a5b129207880c018798065a0193b58160501918881e60b18c28818d93bc812049b88a060c81c74e79d2121882e13c68a5a02d8ce5964040a460b808f372c2359b301090b152f))
(br 97
(br 154
(br 172
(k 7 10 0x120758c354b1f02b0f318482cb2978cc04c1b18f85e4501d748c5401c643165229193a1f300d6c6685e14271a10ad72b27e4423e61eca16c2ec2ee12821784c091f307c4650f196045d5c80a5efae5a8e30a1198d9463a8aeafe8d846c096424091d0dd2a3184c3baeba0e1fc4638a0b6675611824b63212e04163ce50259ab24b1d1f27)
(k 8 12 0x5d5c9794626cbee418c7862858327108f8132f3281aa646378de62d091a921046c10bfe82761af98f026c6df4e1a120282c04c3a3e20a0280a2a5e23d6c2c7c17005a10169c939a0fb8ccee2e1a37834ee5e126e3185c0a0782e3e6e0ac23059903ede775b2f1f4f606b7806f7ce8d83fbba79022e8680f3ede07e5e40ccea08ee394ef061e3b86938db1803c5bb8b8366f0270d6f0fdf386f7d73d1806cc8ef996f7d1f92f0903))
(k 8 13 0xb6021d2021242032090145004ac5402ae84626c0c246de42bd0a46b61392e84038095d036300e1205018dbc80d0908c3adc946cb2e4378cc63e31834241418c7ca30fc84b784f813189613bd86cc818051f2e8660f95cc82728d3d4ea3e19617666b9d52c8d6c30968b381195642c240454bc192482c120fc2e1a04e04360fccc331f101c24347cdc2316c7c6e8d8346f06ea41ec617090393))
(br 167
(br 87
(k 8 12 0x3440386a2c8815450541c242e5bc1c410e8dbc845a100b7ec71964e0ef20345b011f0c1615b6b01c008586848a978d93f06c3409838180e1b090d440839fa8d14f5733746c7e4c1301381772708a1e204b8a0853b782e5fe37b5cf84e4105c0907c0e9efa31604b5bb8185f70f01c3e0e84cf858051bcefa23e0065fab6056b06f4d453bc1c79228076f977e8879078177092f06c03a0a288ad61aa81351306a828a3e8d848479a84c5413271f0d39)
(k 5 8 0x1f5198721f32707703069cc886203f33e0601b2c9e79391b0050d391f309))
(k 8 11 0x6a131f1741c2e93968098d59817f8491ac859a24f701f96ffef07f3664198f8ea46b6960a9ca099896d2c228388a02f02b60e16c1c3f52c22df908562bd3d14542d04017ae6a262256e062f00e1e039185a781f973248b74f130461205ad9a8f876dbf289e09f485a9ea061584626164217b8120eaf13c6c8a508129e3b95816219d134107285c297426360553ff090deaa262e278c67f1544c5d741c1b06e3c35831f2739))))))
(br 143
(br 162
(br 127
(k 7 11 0x74c59c34b381f52d134e22652016322669413519c1a576543ea68834c7a4099a504c107987a16526a063840411ed4fc6b9699c04cc1745c4c0d310b5a4154c29866ba538e0b7312d671cc0b2d0163205c34144c1f3983ae23798598909364d81a1605ca8c84f0b868296a68806012f19f314139)
(br 115
(k 8 12 0xabf879109c8fa839052b02a260086c15817f071fc763f8d4079d0033b312100e3673112fe5bbace02c771982bf80b070ff6e0b018289811038e59c02ccad42c393d80e360676f2158142b1f8fe8e6310cec9054f53247d46b006041dc471188ac0b198389825828880b5b0961a0a023380a1a66fe2b7e00400958ab94d41507f5f6f0dbc818f2070fc2757de52c310f3a3035077f73ddeb)
(br 121
(br 87
(k 7 12 0x6a2604c340344c2edc02b0d730342dbc4cd4540332c1eb79a85bc81ef39c554c17301c8f5239fd6c2ca4530348ca10dc379c07ae39a0d6f09e6a062843c49b23150022e15b783a58060d001b7cfcdb888ce43d0086fd70d26c396fb5055cd35008c25b0d170b41)
(k 7 10 0xe61ade5fc360607986f233266de4e41c8f6bf361d1fc9f1d0e4ff36e2120241fc3c43af213c74566efc378882d9f1d0de7139bfa8721cc7996d3dc2db7c0cdd09589e058091315054011d67bf016de090ab9e3ee16b580ba7a93dc42d1d472907))
(k 8 11 0x1dcd9bf24ac1e9341c0a8fa8ad8eea1bcaf25e41881dbc1bc8d6dd4009bc17242e8160f7e150b7ac1d075744d0729c7012a637815733304838ee04f7771a507342eb6f6b0090d5b75052b130d682269483c95cd81a26ceed4c4137e1a77e620fcde6c12a6134a71c1587fd3e0b790f2188edfb3818cdd096a078cf8ca09c8920798592a9b6f007a29505ee77361c839d18315b781313a32821a133e0533f65ee105bbd634534a5bdac02dbaf23773c1d7967bf0f2823ceef58d14d29d3071b))))
(br 154
(br 172
(k 8 12 0x264123f23603fa573e8a01415b344c0b635b1f15e3ca7cadbe84668b27657b1b780a3bb3403635b1fb9c91aaf2169e47c3107e42424ca838d88200fdafef21fc7c373e57d60c6162b792745626255bc31938138d32a0848d84a84a2c41cb9f06a82d056dbc139e08f54cd1bd8c2de514646300b21138984e5a05a08c93e4fda94c0b139058cc49f1fce141770310b41124b58e5424841650b630b75233844650ba70f0597)
(br 174
(k 8 12 0x9b5db51b0821a8a00de442388560ad3c3c69c15490ac2b4fb7990aed42286e6c2e11565b22d84e79cb116de9c3ecd81b78c8668acc8cb0149e64bfd6606f1b2ff2702ff2ab7a3f34556426dbdf40c1302f1e3ee0fa83e0a2b990141e029182a1a1f4ec1b0fb1cdb7d3dce4806318d20a17504640b58c9c7d5bc0508336de104c6d4dc20a78a72d0b632823e8063a8f319b3b97)
(k 8 11 0x63364e154c59cec050482601c4ee41b0848227131900571270154e832e04d140bd3cd87d9705136de208fa972a4b82ecd09b869360505f27cbe9ba236120d80e5673ae856420cf9b1b9d1e4ba4f8d95f58131c5ec84cf2e76012fb360f81ba10d14c1b459f99114452b13662376a345f41e3e8bfc07810bf68a333e12fbc99d9104963e2057429617114228788ca5d069c35bc1583226420ec26364e05efc2b0ad2c641beb0c41f90edbec6e85e40fcbac1e33268832eb993ac25f4977141773703)))
(br 122
(br 182
(k 8 11 0xe1749c4d2ad74a44c2935405e4a90c52d921fc0ede6aae87e0438afe079f01132b1041bcd4144e5c0c42a31bcafb786510a480e6e4f8967e56023e174122e41c7d462f2518099d39412e60e0f373524d94d8f463ea28443bfa307a86039db998ee81e6079b9934a42ea7d80fba6fb0df6039bee7cc441838ec3f0f6f3d0debadd4d07d4088fab97a4038f9bee46f5d1defadd099d271b)
(k 7 11 0x26790f2665a0fa830bf968f8de36076fabae5791f90367901d2c3cc378daa81242afe62092b6310f3071f17e07311b73dd1ccf263cb85a365203dc40763063aa260fbaa272e0fccc01c50ce2c7c331da3532011b27))
(br 174
(br 106
(k 8 11 0x1b0de0e1bc122a048de3f20e8a2545f1c6301c6c1503a29182db1e3878098e038deb71ea002de0eba210079653802ffaa200939969265d9856004d4641506c038e86009ca31beb783f3dc801b3bd86c59dc8477dd90fac2b3a724cc83e06e6caed410dc694231f01bfc9064062dc6428bf81df81c26818ce31a6838d88b17018636918d76dcd531807e31700e1e23014dc729)
(k 7 11 0x686c264e72fab7a28ae488a1141c228387ea581e4209840868bfd3c2e8a2a02034d513c36cccb06401cf4f5f5150d948024b09c3d748790cb815da804542b2100fe7a8766de0115b9022210ba2602eb35255cf1545290d2055d0c603e907b1f21bf319767))
(k 7 10 0x3100e028a154ab5b3b1982f1310f0020798298a9cb879109482a214b8791b1fc7f2fb452906c5f69707f45b905474a4fe6a42125c1d82514a6a4970beca4378986c4529a1c173022360ed422131972703)))))
(br 127
(br 99
(k 7 10 0xce220b6c43989c459e24b12109e1e05930fade33ca9c8521542c05ce974e50433c48c729930160fd41396912c0b1a40fe904efd9c442ea0a3c26724eb21d9620ee6cde724210936724e4587266b1671f)
(br 101
(k 7 11 0x134009cb780213d04522e2093ed1e9004e4a6de3205c06724e5bc2d746f0643c37864be44200ae9c8281cd5ba43c1cd58f932530be54e72de29ac5d60434e5f2673917331bb260b62facc72901e6ea6d287c08a9b79d6321f5b9029c58a6ad9c840fb161f4a1f10a1e166642c662e09efa170f3447e7587c9ea2f799036fe943)
(br 103
(k 7 11 0x14843623910e4c03edfc354d290e41f602db272de821c8b61f60e4cc109c82b7b58c8393502d3c05e66de724a0e40e4149695c42f0fb850726a088e53dac9c0164dc40b07d0f439303a058cca8160a72df920281ab78fa872b7db8c812f28ca086a0c9293825e91a90ce81f634c1f6e20a3a5bccc0fa9a8427a870601f6325e9509ea411c9a8298e1ccab4c396f335deb)
(k 7 14 0x39b39190ba72508335d390ba5ef0a4e0be333a07d8bdd9e0093aef592808938bbd64a018d47d40fb2684e9306413a699f592e394829bf8f8fe1f07cceac1f02b88eb531c833c5458f87fe1f852b71ea3aec6e71c64930073bd609ea13d4bd6c518866c054f5038302f837280c555ba35ccef59a9262c677aefc010ca8ff59330bd43a758053266ee4b6ca35836f391f52d))))
(br 119
(br 122
(br 159
(k 6 9 0x1f96233b979191a45579134d237ba05c2228e647e061e01833aa0209a03cee284d83295b0a2061eb74f31a7e04dc4bf19992f27)
(k 8 11 0x5d3b0ec3ec290ffc942f58bc87803b105cec4911bcbaa023883ec0a91de45c4d92a64348fc8946926bc8bde809a689a0fb25496a80aeca8010951b37aa1dad83f9b1d9aa6aad808b91a7905cffc3f37e8795371b909a7fed50056306b61e5884a0d3164e2517bd09471036485d27128b9d8f217de0c924a2e969cbaa032a0e4693632194d24a46a6a6e5424d75a42e8ca687a0f9a543d078b05d7f70fe8ca69383214f482995076f25ee1fa6ae9282a008fc1c3b191f1733))
(k 7 11 0x7ce5aa12ec40c56654e42c9c1792a29d88bf5cb423d503107dca9185bc8460a83ecbc4abcd880fc9cf164f2a72588c40e0f0009c93c584e0bb481c323f32a064a07d91a46095ab2379b1164bc14cfc633658812a987c9ca83cc9878799b18858153c9197a1818166925467261282c9c0449c95260b79172907c291701795073905c070074a17430f93c9))
(br 115
(br 122
(k 8 13 0x28398a0aaf8021e57d94a6374157902bbb9eeca539b1f526c260a8d7062f89b885b5f0d8c8280294f5c64056b00af2260e17c86b073f3a4ca458c8b819151ccc99b7854f2a38e52c969c819990285a025e1ae6c49bc8557c32f08732fd2ca4808fe1f5064b4ef029383ea7313ee8d81849963c8fa83fafbcdf80127178a8d209072981b090153d45b785b6211c0f8dc9e938b46cbc0a88524592d010343)
(br 157
(k 7 13 0x1bc1c4f15054642d40c8e877e219bd9c7d1f4076a1b01e6e4550c13070b6f172036f0363c195240c6c264c6502c06015947d40f720082c644d819a77d6f0162ca6c1b2d05938de434e490d06c72b2b781802f5c640b135b0d7192d65010939)
(k 8 12 0xd9cac4b11ca48125b588061d31604314540f027f61ae0f02def203a7f6460a874f2ca1960c211d395e5bce42c1384ac45b06559150ca164e12721966c09cbc2f1965065c519835b06f2f15001728349c74650056c1b04f8a330a0783391bc194347e5ba37261206428721210673323210669156f0060d39091304ebf2133932090df16ce2a3886433456e4423e23e99c3ea190939650525)))
(k 8 14 0x3ac0200838f980497ac40420ac82e1381823048187e2a8a52866200f9302dbf250c01069278c808190f234f7ac6fc943089670e807e593290bc316775c9e13929c808072f0339e2503eb03a002cb0a5b19390840b6024a72325e221867a4eb33853260f92123e608cbc1e51352ce120480567c23790b0919010fa161680201de4069e46455bc2c00f5f3c378182df401793909c94513))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, false), (117, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1030000100200000000000000000000000000000, 0x249609e48040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, false), (117, false), (120, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1030000101000000000000000000000000000000, 0x249609e48240000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4.result

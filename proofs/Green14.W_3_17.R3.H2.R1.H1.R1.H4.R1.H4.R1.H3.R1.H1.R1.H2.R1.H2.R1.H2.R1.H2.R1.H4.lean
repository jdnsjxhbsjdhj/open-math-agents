import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 24279 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4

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
def choices : Nat := 0x3d22d0708c48187f7f81a19004f802091080839fa167cc182e150d3b0150b09864121c743fa10fc7b409ea207b8b04d05770c430387db18d01b0a09c44250f8c83ae276879f424158e9f0ef1408db0f3243c04229173a45af2181d854e73e0cdcacd6ebc5c6e6752c138d16e36c7c3d1bb909ca470b79d6424d8d9be9254b69983c4411072d57013c5eb86a35988772635c94ac6823cd4d25b0d0b23f4310c82d323ad48c352aa148a545fa44ba4965b28f2725d0ecf4b74e979786056b058465323012e4d281c0b867673658ec92d33d34635c94d307438ab8f09e2b1014ec528948b0a555a897a5f399bccc7d5016d90bb5795c96b13118564c3509b966a636ad17c69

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
theorem closed0 : ClosedState 279 (0x30002140000000000000000000000000000000, 0x24bf99e00800000000000000000000000000000) :=
  (br 159
(br 115
(br 109
(br 122
(k 7 11 0x3e1fc3ec024603b761fee100802ffa0d1105c6100888015d5486c308d8ba026f2aaa265dc4f03dbdc4fe11b10423193ef1855370bcc94050c8f026530fb9f025821f2004fa4a36582faf2363c81f32cbc9d93eee014249f8f854b00b0a0c8982e27dc4b30b7e5e602f640763f7c611d64ffc663c7f0cdf81f78c7d1b2341858aff3f3165f6fc2405e44d42cbfca81de319136127)
(br 152
(k 7 11 0x13e2e0b4674cfa42a047fc42a072dff4a101e2e21bc8d868023f84e16ca0083e1e5f60b4f2de71d08cac90a0bf182ea12d10c6c7d2c4fad31ffc9c6565c419058270dbea684f938b83f877e13819279f13654188c87ca63d3fc59288cb7f311f9abfb020e31d8c94c7c284d16f180a862184ff3b2d23c31d)
(k 7 14 0x12237b8797e81008e9f0c0df88dc1e27f8c953c0fb04287ced93e7c4a4e27853b2cb23063c3bf05190deaa2508236015bea408a0aa9680808879c2fa9f616286fbc61ff6c5f606c3d558431029c63188e925a46478bf2fb61271901e860bb4b37e19de5554154ec0411c3e5de54b4002c67d2d2304c452427910812cb08c9487ea25004b4110f051d35)))
(br 100
(br 122
(k 7 11 0x22719bde84c2262ecaa9600aec6efc2112d0c0121eec441b2a91c9cd407dc9fc366a57e541d74a641d1b1f9974bb5f0dd544524270743fa1f209d14a32a8fa85f7f1bb08d97e095e5bf7f3eb0b2a35d7b2ac471fb0beefe68f30f9d910c6cdf93a2a5835450bf1e2251ba13b)
(br 112
(k 6 9 0xdd2e4a1355502d26afe898e23f8fcaed7c09918466e0f354909a3a5180f9934da10e3265a623a4014d2fbd8dd01044b408c7a89a7e23a2611cb43a1f33551)
(br 92
(k 6 10 0x45c108d840ed1764b42d12a05bf3b05f16af989a8c38f6005cfb88af98144cb409a8e0a180a118143d4028d975ec0d9fcaec3896acec91eeab03e4e9ab17cc4f64431480a512dd54535)
(k 8 12 0xba016fc954d7d1ec261fb5104c3214c799a6e0f1340f29e9094aabba91bb662348d27e3251463776a20f988a4da107da3bb2a8d8bf4b1f45c198f2d3b0b4ba28df45951d8a6989a84d9527cfa23bf0939fbf311d64d13081e3131fb511ec0c8046dd1c9caae84d365c78d66fa3d89a262cc4c7ed461c553785537bdd58ce0f050325a09abfacf266206461078994a88221446cb408898269ace0f0264d113749351d))))
(br 91
(br 122
(k 6 10 0x6f0c195901b01350821fd0f95089e3612164986c2702c6d42b2c38f014e30b28c270b0591927e36116405938431f505171b509d82848e557c05e6d79e5f011149)
(br 92
(k 7 9 0x8a600ca8015085a18e30c6cc6417930821649012d051960200aa832c7d46c5e6028604ff1991c306b22025a4604cff0e02c6cd41d85e69202aa0c64c48c3809689e30d3c6c5a2082ccb51014311)
(k 7 12 0x1fc9a1a91831ca8b9384d3b09bd21605c4d441345cec6980a14e9170b2719786470e0d826938145c467616a882d8f032a27d270674d16be8bb7d611119a431b30cb48cd407c925647f6d90c6c07d8c96a9b889f53026828bd98a9814f7d00aa606d86e238c9851828bd9996c34f7d09edb32c6f0c8cec04d9f6d9a1370d4d24810b85fab01511d)))
(br 73
(br 158
(k 7 10 0x1d01e1d1f530a41f09a6b68231603c1f1be78880fe1a98191f0bc4aa1fb216d4d204a71c36d3a04197f03207432febe472a0dd3c5e20f1114b18089ad3e04088e80f11db06bbb1b6f06d3c6d45835bb1da3c309ada930165)
(br 95
(k 6 7 0x191b53c36d185e251a797f82facb69fc8fc8b2f23685f6d590cb6d2ceb8ca0a4878447334f1d93)
(br 88
(k 7 11 0x4f1a84d43015fc3ea603d56405016d3647f9f488794f058b0179b793c15ec09f6cbec375521df8aa4335630dd7200ed926a30fd4df6bf14f09d84759426888292fa782802172704e2f75307e2dbe4278fa98417a125b1c78a60ddd8a1e37901f8bb50eac8da02176369e6101d4f5f13ac886219b80b2837b58d9e44b016323)
(k 6 9 0x4b0c22ee26b351647f9305f1cc60145dc4d6a6008beb31635c7f618b1fc3ea6148530cd197b897ae269fc32c38e1b8965ee12d7c02134445f5c09c4cd4113fc58294d536165b5))))
(br 199
(br 64
(k 6 9 0x1ed1e49843bf7d1863cec53026222735511706c388c8a719512d7922c2d218862d6b3b045240d4b486d66d5101)
(br 46
(k 7 10 0x459b46da31acda020de0a23190b42885a62f649af36dd305c13e55404dd2d6b0ec93161255576da7f60ec5c20cdcbe43723028233b13d450dac0b9d8be9316362583e4787f4c2334209f316da106386174ba317efe1f1b087260f03ecb331192d53)
(k 7 12 0x7f0c99ec38f05af21c4bb2e8e9fd86f0c0ddda0403960c97601408ebfaa48a600a1a88321acda02df60115535370bf37014306e1e63c9380246321fe0f70028b4b4f3b28c0b6bcdb74c27b58bba116b6a38fe1685b1e9f195331)))
(br 64
(br 208
(k 7 12 0x75166d0bcc375505f307cda85944b5ac471449c0d633228fb52896bc922148b5ac0d6d54d16913685216eab5bf982d6b4f75913435917c7d209de44d13f1da859443da88a71e29a2dbe445c784e6745858a6a3aafe62696b1e09b264e35415ad1616514f71709c5336a68a68b8f09a1667c7e584b175185)
(br 99
(k 6 11 0x8b0538d489acbec270d447342fbb54e7c169a9b4278b09a47de9c37e4e11530bb504e6a4d0da9afa016a64e4d8fcb05ad617c5cd6a623c4bbf278b3b)
(k 8 12 0x5a86c7103652d6dfe0d87d1f51f47df8d54b52d49f711f714c5229a2c9f8c479f413af98a42dbfc2714d168711bf31bbb0ec8714c53b58f11a8e6b51712d126fe28ed63cb309c3d4ec6b013e9c11394a88e8b81daa89a27fa2c9f6c8f6ff610871ff03fc7dc198bd52475540fc6eca20b6d4d34c462686bdb1b0b28a19b86da70ec98d604dac027534e556bb50b074d96b3b03a763644313116b512d01)))
(br 106
(k 6 9 0x10dd8d6a30e1e5bb16fc6aa176a258a61da31ad3c832a8aa9afa2a8356513486ec2f2c1d053cf11084a4534dbb06c06c447d5545ad6925182d6dd3027be9b7b6a685a4d5331)
(br 70
(k 5 7 0x22d1c2d6b1ac6bb50b524a2f2438920b358103250cab685dd0b6e584d093531)
(k 8 11 0x2332d64cb310171d45b7c87d49b585e54189a8492a0c4d425b41a858d640f1ae82ee202f961651874f7dd0f2fa05df64c1f5762c2479d902c1e010f2d617952cc1e016f922c25fcc3c8f31ee7d7f302cfb2a0b49ab231096d1bd424584d1127c9d4c5d02008b2522448c87052d6b4f7b508c490b5adfc9a2988c17271909c8b6f9204d7aa9ee008d6b223f048f22c2c9c5e5408dacd4178b09cf)))))))))
(br 111
(br 160
(br 157
(k 7 9 0x13cacf47d1e8addc4fa84ac450acf42b39bbd8aa81b1700942452b0ac2b01b12507a1a7d499262e135847706c964c09a2a7958263b0954614c2f1a8a560944d440444176e83ded450acbe9104a9fe2b174d0ac11dfd88220ccac14128b822569ace6a02e564a07a8550f50f95bb8171fbe81f2b4f3d130b)
(br 164
(k 5 6 0x1e5c3fa5df4f4039cd540fadfacb68e64d17c3d5104a7e9f178f53)
(br 178
(br 162
(k 7 11 0x91285223675a3851790645d14312c88d771fd077610042c3e4476f076d034b207f4678fa92887a2f1a06965bceb08f526f0f50ffc8a3fa5488ede0e1141c4a2e1f2560b222c225dbc97e32c50df40b88c985f60bd88794700f6a9f658c4cb8cb880b87ca4c940cc487d2b03ad53ee5c284ac7fc1793111d)
(k 7 11 0xefaab70bcc0db282ee2114bcc75ffc30517a4611bdc43b3f22f33f302faa0b82fbe8a0f706dd3f4ac071dcb73ff3feaa94eb22885c943feaa80eb2da323b8ee0e0c81f2797d3d08e1ea2284b6e3fa238384a2e7920c3b8bf6decc5b945947f43d178d03db101dff408d8f5a38229f04493c105faec4fcdbcac3f92a5c11b29f53e04a025fe232f5111d43))
(k 7 11 0x4a9d856431bbf1c4d956a187f23b0fe4764a326a0089e03808ca351fd550fa8610c04ca618d13c2f51a90c046c4419308cb664f06a86024a17996e0ba2934145115a989724c45fcd59c74569a9b2356333835219e8d853b18c8072fb0fe5f66a03a18d8193d0641ed65c23cbecfc9e14e31351ff19590b161036a700b0da97d8fa860d58e071ff190b79))))
(br 175
(k 7 12 0xf88dc042f878fe0e8896a1ea020785f2b404beed42a85fdd4f00eaa026e824bb8c3d155dc3c3d18a783fe0ec479436023a577e0787c401b50523e2823385f6088d80f93d2b4ed553c9708878ea983b790bf3d5f2b29cbf07fb186b0b1ad4409c695bb80c38f2c70c72eaa0f898ef2b2158d76218dac09d8a3cae5c6fb203ed64468e877b155377319)
(br 180
(br 171
(k 7 11 0x2e7a871a6168701b3d4f18c8602c6e1e4c2f5149464ac3402e1e4c4791f668a32ee4aafc8702c92489d8cb58106fd46c2556f683ea9a862a89bba09a2c388a32560ac0e3b2fb78920b6b10411e5556d01)
(br 157
(k 6 9 0x27cacfa159260d9fbb804944310c5e27e2699d3e56733e888d31950c34cf45cbd5ec931584a958682f9be9fa4dddccd43bb6845672b4d0b)
(k 7 11 0x22e2197f0023ea2534e5cd31143049e1bfa995a6a2a81b7f002762b03a1cb827b2a188b18e8a7708c853b53398c7f42d43edc2631918d0e5c0d43edc23216f201ffbfb5928fe83b894fcda2b4501f4e5c331146512064ffc1d068c4947f4191f5965c0bc98e2dee11b2889a84a12a5c225628c4436b78383bb64467caf540704b260d1fd234313)))
(br 125
(k 8 12 0xa616259ad1f10cc1997d9076a16266a04d62361e8ca1eb7daa342d0c0ee7f26170e10f1203a18272e36568c64398cffc640c89cb80ccffcd44c0c9a94c7c50f62aa032e2531f159c10773d350c5b41a8da6b1fd0597135368389b783b89cb8e8432ad8802770b87232fc2fcbf1b43631d09e32ab6d4e22847fc77931d3501fe05c99f889eca862605832808fc177e0589a180b774d8711)
(br 120
(k 7 10 0x6e5f8e8591e9b8370f18c65e497285b26e3a6a0e80ef2a607a177f0e01e5c6e3d02e1c4d53004312c8b3be7fe319067a41b667dc873187dc6871731c4f2013bab0170e6c9bca9a9f88bf4306a236fd0d8c740700f7e7a598c2e249926ee0771aab45011d35370027d1942efc774d8711)
(k 7 10 0x46df9b215dfa1817aa7eda86f17710463fa1707f42f5172b4302e0f937f5817b505c1286561bc6f9f9cf1f45dc4d44c598594475d1acc93713509e01e91667a171f504c7a0f919637ac59d08a300af8f59a94649d988a02ecc94050cacdc08217773f7102e267a13f42646137a43eaa1d92b87))))))
(br 99
(br 122
(br 160
(br 162
(k 6 9 0xd258963ee039dc1a3b92c1a9e6258fb9f883f073b8344f4b1124409594250fbe34f0aa7d3f27838d8778f0943f770b0335e23a7c95a19550701)
(k 8 12 0x801615d0ffc0a00ae8f9c615a7839f1e6bb81f7cd4c98e9e9601696ca05ec808c8470db286f00de99a0125106e603b7804bcc644c050cd6a246a46f1f6d46d942c4b008c86fad07d42c2f383184971e05a0c4be120cbf41574243eafc83e33e19e7cbecd9970fa1217dac5fc17d88f45650b1f47c441eaa15fc3ec6c27c296203b3ea86f0bea8df0a122227b81fe198d708147c2f30ffc0fc2dac787e03eb0ac230bfda8581ffc292ab43f2a8120b3ff610701bf))
(br 90
(k 7 11 0x1b86e229e96098360c89bf8119088877a913c6e545dad370511e2623c1d13957f0f887b883bf11e5e2ba0ba9ee6019af4f732f12ec1d4f1116a1dbf2eb7c9e9dc0ef69da32015ed1ea65f82f33d495dad1f)
(k 8 12 0x48197d04e19e9dd2c06804141ee2142437b8a6ca13c7dc02bafece2fd0f8a585d7700387c8e842400b420fda261a17764053504605ed20c46ba1203f40a95d98f4b1fbad0d40cccaec7c021438e778d5c91a7fe961f88020a01c2c3dc3f10fc4141ee6f2a1966e02092ba027e2002ba6e0a05e25f63648ec464198692c4b015d1f1da1f1210f7ad15a7ddb09816122ec1d0ff010045ddb004753cdc0cd2d3cad011f1155)))
(br 152
(k 7 12 0x71fb4b01c00d68289c5fd61a5a68c30703ec783afe8f4ad137b44d1fbc34b1f07c1893c97321383a681f3d19a1f51f0706395a3ebda1b8f1f30d352d9e145f06a7ac70d41c9c20cd49c210d49d341beb70c189ea78340f175f41c7d9c25938419a938c82f93ab6fc7c7fde42c41f6458e0ab47d4d12c9e0b83c7938fa7330c2e0e39827b9af87d80e52f62b4c47d074d1f1f1)
(br 162
(br 160
(k 7 12 0xa0efe05ac412d74cc0b7d0910632114ac48c79e858ff83341bf85d2b0b6779014f18645c1c5ad0869d289912641b0fa9f2de2e0dc88197d1186b89223a06cf4508b86822029546c1cacbf0e8de95076d13)
(k 8 11 0x2b77dd77e02c43d69a3ac3657b22a8e22e06fac378becfc0f9bb71cf130012a9bc186e1b9589907deb1dc44d038e555011d3f11cb5a4d04f5f5185347ec0f9176023a01d5eac2e39e008ffd54dc452c39485344d084ceaaf27583f75a304840d9588aa9069a260a08884248f60f5a18403afe8e8618f3dad3f11f10490d2241e5e8c83b8922022ef2a0e3a0340b9fb093d62208437d6a1236124419078900e4600f1bbf0d49c13d1329))
(br 112
(br 177
(k 6 9 0xe12f45e626009b8ee2fcdc3e35a4d01f74e3e88d7e47689b9c18f8313cf08378c7057465e0be8f883bdbbb4fec27cfcc8c1fb10243f60e9f989e4fbed0fba90a7df7d4d1327)
(k 7 11 0x130738432809b82862bb078260205e27aad5f7197d8115511a9ea047b60c1ebe3a20d5a7a0c6641e01c301e6ebeba3e2f87af22f8f88769798ee0fdaf8c13ff1799ea7ed4899381a0f7034ee092260a1247c43dc61e38f8fba681f37004ee3287b87c4c4d0f8f8aa80929a2637051d03783078882b07d89bb8f89a1f1f15f21))
(k 8 14 0x265204cc43e0994a781fb4295af21b376221f374b07c554b023323f270701bae8569bafa8e88a585f188e9392e1880dcf2de7afe2beba1887abe3a3e9e05c9c139e8f807cc87b766da7889b83a5c45c443e261a2b417dc3ec1f26ebe1baaa5818c28967aaa136640f7ad07cf57d3c7756825d69e9dd54252fc267abe1a4204c3409cf53cc4370f4ee1a428399387d85f37ad3d4f0bea3f655071f192b)))))
(br 95
(br 101
(k 6 10 0x6c352301c420c833c2160a0f54c01250acda3d0b2708429939342c7dc128f43d0da1096560ad3c96a70abe4c8fc36ee8083a058ad6731c7fc196321050b919b127005b61d1f4f55)
(br 164
(k 7 10 0x3a7f87b8212901c9c2ebd8c165408987b9e8aa1546f213f12935154424981cad0106ca18dd8e09485210bd842108036b629a3e07a376217c9fe020bf6a023fa4a4ea60089c0c97b93d4207f6c3f1f94d2915a3d0fc948fe8469789f932020e63a9e011f2118e9300a68ad014104c074d430f76d)
(br 178
(br 162
(k 6 8 0x7f40fd606eee643d28cae3451958abda01d546c568888534140ac34db26368ad3c1d0046c1c9c13e87b40887a80ed98900edb428e1e8220e36418e21d114d29)
(k 8 12 0x943ebe17a87c8e07594110ed6a6b6814f58f9d6221089fa2382890423e5e62f87c6d08e7ff264f272bbf07c1cc7db6c44a17ada5242324c81ca13d05cac5501c4fa113cad3f436d0f68eb6d0447ff12045b684a12ddff41756f595a382b4f1b270bfc2b2513c84930ac9b3e230253f00c997f88828072bd5ada0203fada7e01931fd5213fdbf44d7b023068ede2689a26cfeb7e89a8ea29e1ee002ca4224d944400595b4933d0b2943))
(k 8 13 0x4f2119f2603add340f75a3fe22211f5324c2790a69a826dfa7802e19ec218f1f1cb869aa60218d3f6d03dc0f73d12a78254307e1851829e13ca67a2853dac056d7b0a6331e005b41b0712c2aa995a7df80f732ed9c453208f80eefec5a65355128c82986d0f7d3057b00b5a6a698228e12ec46efd0dbc09f7e4e2b53c150c29d68f814eb47c861fe6507e020a4a63e434f550d8885ba78da525ea24d950c8409e0a2f57b430f71d63))))
(br 91
(br 155
(k 7 12 0x481f101aaa270901411262601c4c7e6138d803d089a3bf8020382bcb4880d48021942c9c6c26562c49a2c5f04dad4413458748b412b01026fa134740997c7405453c03ffc1448988113e1e30588de085ff12267efa0da2c0504d1f7816f1d4f012138b010743)
(br 160
(br 105
(k 7 10 0x6a1a0825eb229fe2bc6c93e51961aa3a89dc7dc28f2af8e82a87c898260997aa88b7130be8af3262f867358701f25f45130d2b3b409117545393009bb29a2869597e04d84132e09fe8a3fe2190434441c430c90e4313009e786b088a566a4288a561216066140cc48fb80b65938f8b)
(k 7 11 0x7a0642ed4b31d80ff71ae6ccac341a90f0a4383ee868a538cf190e5c87466cd76a2388229fbbc580dc390ebfe3fa1710c509a90c4c5fa2c58d937ceec3d995c9817c7545e53c459c6141f71f8b8560561f76645856279bc6378458b2b3f0d14c866683ee6f7970ff0748637b90e5c435a8587d84f4313c433f8b111b07))
(br 180
(k 7 13 0x3b4365621843d195aff8fe821fa52f465f2bb30a72ba31706d16814f29c2be30d856114ac6c5c058ad0c455cafd9bc99a29a6822aa187169e017660fd87df8f34650c1c348713c5372af8e80f922aa887a39315645ac43886dff467903810cdd0f67461ca1f32a352dc4d5420b74dd7c34ac0dd58921f23b43746556b01ccb552fb785f8fd0f6865fcb021a95f85e58b01)
(k 7 10 0x9e6bb087167e4085c8710c875ff1fd0260fb53d18b87da310f47ba1fdcd995c99169e2680e17e550421d981c4c1becc395809f5c7e80587caa97dbc5f01c16868a009610f91ec6dfc409b78826533ffb5cf8b01))))
(br 87
(k 8 13 0x6eee25e18113d568554b810f55a5387c37114b114aa4e569e053761487cb8966e12e144b2b3baa8380fbab47efb1601589b79fbea18290028fab1edaed54af2b6ec30ed95b76aa2b594c25242da1097c2101c3e5562c0705e6c67e07d98cdc22bb424288acbfc4eb50c04bb1335a021357cad552b09504d9cac7ec21196132adf16319f42ff87d98cbf42f526822273e17fc3ecc66e3e860bffa28fbda121f6f42bb313ad434f0f7)
(k 6 9 0x2f317c340f8afa8c56b69acfca70c38ca4354b3d35c084ea70fd46225184eade31f2b2cd76850569eeee27981ec236116221a08939b671293f07)))))))
(br 111
(br 171
(br 110
(br 102
(br 195
(k 7 11 0x3894366758df2be2688bda2697b8b843babaf74b32a7f60a8244f3029843c150544b663238836dd1509446ee9ba9e7260b99d9a18e24f02609ec93514561fa40a815b39507cb72f9ed3d09830df8783293094561c5c0869a155f1eb0ffc6c8a8c70b4d5f17509e366ed9d09ad181706afe3ba453b06a8a2a1a8359f9b3638b345412501)
(k 7 11 0x1e27982e370e0f5bc87d6438bdbf3649e6508dc387e817bf095ddaff055531a6bd7464683c518a8957dd523217c2e1f505c6cdfbeebac382513775d46f1bf740bc6a2f59a8085c87fa18030f0482a0f433749e6388dc3f084a151903d430fc4d91b870fd024860a82ee30fc2128cd18556e9ba2fb7a2c3808281e0ad18a317c87f58041551876030e1e882e6d9191f))
(br 97
(br 116
(k 8 11 0x22444a46a46f46c03f636f4040c4d86dc4a328c36e2de16f5c07dad87f9a601658d111141ff8fa807ae6c6f588e6f0111c753d9103122dd7503ff2f9a36f0053666d18861fe26e4417a3658d11350f5ba0f83f68ca30fb87e44d911a3ee748352db799b1b46bea1fe223786c88ad86fbd1a81c680c38bd07bd21af59d634443d1f002060f6f4de0ffecd726b8f7a634445c9e8fa2825b32356601ff9b1a22b7afa888d9cd1fa319)
(br 151
(k 7 10 0x2440b3a774350f880bb88f4677d14098269fa223a53f40c8706d0c1646f42187a2a43fc46ffa41905ac81709eb80b7e35456f06bd6d91d6114302c237fd2365bc352cc23beeb451907636059e83511cf918d)
(br 158
(k 6 8 0x2443d8734efc14106fc7d47c3aeea8ce248819b30b07de8254f8d1346a5a8c9d61aa6875875ba316c3dbf06cad7535dd6f11)
(k 8 11 0x172015bc6c05b5002b8afadec881bbd0b6175f56fa32345b6f16c1bc052cd515224607dd731a089291a360df636cf8d91036de06c5c22058da30f4b6008482209bf0bea8ddd044124a866d9621f78d03f1d903c457d774112500cfed903c446e1fa4d7004fc4451282837de8d8873fb066f46b9a12b7b0e75df81f70dd19a9f891a07f6be8ade02062788a238981f345436ede94602a2b789e598d11b50b))))
(br 82
(k 7 11 0x917906c795d119d822d98cb98910f0ca8818dd7503ba35b22b784f2fb02c1fa26c2d7dd949b0fb88b66331a1d449bfeb0f91112c4d88d181f713e4466c5ff48b822795b4505c13e66c45143742078a2f3230e08adebea1b0de824613d3cc3602e0b7ab904b6623d20f2066a4d88da8585ab89e43d44dd278172aa6c4525b3197343)
(k 7 10 0x13e5b27f607de818b64604c3d44110cb980f051d4bf0f27c88a48126fdb25e4633aad222591832e62443c2f19510303d2612f648cb30b813eb03d7419239b5116632e61d4a3de0f491135))))
(br 180
(br 105
(k 7 9 0x3783b0e3589a5615891d30ed35b524115bcac37a6a483fa69585c3f286f2b1192423430d6ba00722d61635a4816358eeab46452b871b01fac30f55b8de5b8923b916b158c8de115740e3a00c4a16d622934ad0cc30923e63b916d09)
(br 115
(k 6 8 0x380f0b16a16489d8ba9232d600d7479498581977498705914322f3d23b0b1a6c677496d)
(br 100
(k 7 10 0x1f271b30ece22a0f40c111393026ea0fdf83e2df97b41f35d48eb3d1519490d75215a29420de1f61fbfeb3d1ba1f2b1b211dd431b0f01beb0f1d67a2a0788bf0f13b05526e6388e23a568a07c7e47a0f27a3e60aa4c746e840547fce31a0faa8e624c742ade49aa8931d1eb8afa87e24687f9d6110f0dfc60f5bc3fe4c0bef1ba387)
(k 6 8 0x6d191f901503871b06f2b23c7d6e4150ad3c4415055d69ee67a0e806224d758733d191668f33d05c03b78a8f98ba7330c1c750c3d0f6843d1f308ce6491d874b))))
(br 166
(k 8 11 0x2b43ea065541997110a276170760fb8ec6c5c54916d0154ff27ec3ebd2164886c2a6d5116c8a913b6b0dfa174d2b0304a0334c4905edad8884651038460588d6c01036b43016b607122e21291eb6d6460ec5c488bb880cae85944913b6b0335122464881b69783e22d876c3db17dc11d33d190015b3b6185c498b9e845170036add5b0e7a6dd3d15431345b8f08c641db7808170330c8c0bd0caaac4788cec3d518d1d354b)
(br 173
(k 8 12 0x1ad261bc74ecd412e385fe3b0e17a03ee77471a8e2dac5bc548f0466a1e6631d0f5046863586b515b498de02e2b62638d18c74ecd40b85c38d80c75d65237103d406051970ff58b891d98c88a59931b428a2a8e1c1d21c43456b1b16614443235baf6b0a3662d90ea4743d404bc7101c072f398e8018cb882328a281c74d4134ed6c019d9a8e2173cd0c3966cd1f884fb0ff076ba0b191103fc32012cc018cb88887a8013501c071f78ff114ba1a8581fe0f62731b154b)
(k 3 4 0x1365f51935)))))
(br 177
(br 179
(br 115
(br 92
(k 7 10 0x5985b1ff09076a700acdbc5b5f531aac353044c74a9284918170f0762e6a23cd5fc7f27f81f9bd85e457cc3114fa684240c2ac7fc0625a103f34204819dc630240dfdd7409d30ed14d530c94d561b1837a28b36a3b17035305)
(k 7 12 0x2024b73e34c27bc1de191838c1c7dc762e4e0b68ea217031de0a111383f8b938b223cd8880d49c5f55171c37e18a117050b22e4e0e638be96b611d442871d6c343b3f834a12c8fc8a19b4fb1703b55330d222549c6a3f25987e4350f57f06342030931c1a98b0d8c5f03536d))
(br 157
(br 180
(k 7 11 0x3db1c961ec34068a5ecf43f22e75924060187881173079a9def61ea0a82b6a251dc4d9beddf1a3ee2207a92c3db512d38a68407a8fe86b1ea4e385e441e8220f57ec3dbd2703ed05c3c400bfbd8150880d0f525d3b98c7110f3545)
(k 7 11 0x3088231a9613c40c1d8fe4fc2a221e43e4774e0789143f90f501277f00696096be17ed27530a4293f8b1951ae2abe66a1594e2a9a0615806012d69c544b1a9e9385f651de279f698aa1e7a0d71c2e56094232fdaa2a8c6fb17c467e6338d15110d))
(br 101
(k 7 13 0x540ea629c29c7fd14554c539582e2fa56ccf422da9671a2a1a1a9c21202060243cc450123ee0a986d5943ecea049f404b299f209351669f21b29840f4d54e8b9b6a1f60077abf259d38798ff861479ab1829b216aca1f76609b2aca58dc8a7b26236808598a82b8e8a2ccd418c796b66ca0c56a1f7651236ab135c73d07a620e3fe08b4e072b0620eda284c43f5a73d6327)
(k 7 11 0x2d87b1153ef00ba6b1432d4e61e00ddb2ba709d42a331034068880c27ab0829a81a03c74c150c2e94cacda7592a0a7a4eaa1ad14942c4d44efe0d04fa601e6d1c9b453d334273103da66111538d63))))
(br 175
(br 195
(k 7 10 0x124f5ecd51047fcaf30ff0c7b41a1ec7fc87ed3d051ec5e7681ff6ab78389848039580e86049241331a1b784e091d43aa83a0248c53048eba83d050016f0709054344c06a882a2ffb4f68aa70f1a1aedc6d038483445532f3f3)
(k 7 11 0x3ce683e38e0fcec8070903e27aa643b980ea71fd1754e04dcc076c9cd4c3d0db13f303e2ffe1d43e2a7b209a1dcc27978a9c7f47700e0f89ffa9eccb8fcaa8730f0e6f6120385f60680e127e604834733dcd6f0de0ed903412e71a2601b9a2a531f11b45303ec8061bcac7187dc7c9ed3bcac818a7d87e48a060714c48848092fb8f90300d8e8b4e0a28f4502e59b50753d92f))
(br 151
(br 195
(k 7 11 0x1a89c275309ea860a10d14430a746c214cff6d540d49d4c43050d43635bc188e812430f6123a96ea2fcbe63791848ed0e3523d4316e461262418eb1d4127051844a34d0cf40ba29586a284d47ec65096f03d15092fc466a02f638203ec559a3fa871a1a262582aa11ec5ca208ed40a8fbc6e68680314e352c01a2954343c284348c00bbe1a5345bf2787)
(k 7 13 0x5363098261f63108626870f4b31d2454201a1fecdb35382b0d5f45133354f0e4e439ca2344d0e1a0998828b31d07a1f229c2b0ac79a2a44344c7f08f354f0e4e3fa4a11a538c47f41446e685f74e31271359))
(br 167
(br 115
(k 8 13 0xe27f1032d836c0dc53e6840505cfe20600ad9de8c0d2c5a6a68a06be853350026a7f10300494ee3d81a6a8a4638a8cb66c816fb40d743d40d49e2e9035d0ee253523a102553710e8eedb476633d4d5eed90b603fdc76d9a23467d06a0677238f5311fc11176fe424110fc9fc36c470c24741066a47860187103d51753071e4020968c0e120d077ae00928ffa060d51c2e0e16d1c5b3b00c03d517a35351)
(br 91
(k 6 9 0x768a1e8380d2303ba852598a65201631d0241a234561a488568a13aa0241a4e2448a1252fa1dd141a388511fd0d8d052e23a462614f54fa14f547f7d271f1)
(k 7 10 0x16213e6ffaa589187fd51fc8c758c0d162fe0d1620e13aa0547f414a7d8eee20e462607a56072703bdbad0741c0405c7e59a2652119f43a06b6c5b0de120faa06218b8b7839180ab786be8988da8c618c3eec42b1f90a7623183b53b1db0103f2ca3512c3d2712c1f1275307a4e030db1310a66f630344c5300e76de3eba80a0d13db1155)))
(k 0 0 0x0)))))
(br 162
(br 179
(br 115
(k 7 10 0xa377807018b80817016116677cd9fda8c170111022047be8c0b83bbc2209e5408e7df7b080a9a7f82c8c43d5fc2e9225f606121868c3b01536d23c4d8f9a4415260480a360163d1404174363e72601330021760e3c8c0dc88c71eb505610034e2d8bbb6126e9367f601532cc91011b116b)
(br 157
(k 8 11 0x6b067113d292241188ac52c00c48ef6711277f1dc3f3f905fa8a023cc892631f6cfe47705c9dcc1f897e802cace661482e916e80801650a7bd9c030f5d0049e06c1e27f2fa0b9ac31cfcc82de1767ef00f50bd1bb92c3c44141368a0a3f91f34889e0467e5136cefbd9c9b0f1113cef07d188a2288a0762025603d0fd0545234043c82c8801b100c3d7400ee99a4a23406c402c8b99984f13d9df4dd0f11150d)
(br 101
(k 7 9 0x95151f8804010ab348600c48910d1ad224aee80ae8186577b38025a87d803ba3fe2187e2446d846d015d63050bec913343ec01b165218fb1200801b52fb07cd222280b2b08dd1f30091e226d6441da2808ff9de01635d27)
(k 8 11 0x776b0c45415d6028ba14f74cc0c041e948a62d9ea58b23f501eeecff6ff046ca4121a79823658d051855a3b958b67a2377454344418403cfd186be5541ea381e0636ba01e30f788b2802009fa87ea301c046d776c02f580a020788a1b181ff111189c588016561054449dfc5f305c833305c430ac1517658d37889384946394dfba4501808866f24c412280887461f222022ca43a3489e84e89088273313d47365118d150d13))))
(br 167
(br 195
(k 8 11 0xfe27a828f606ec89ea2ff050bfc5e6178a0c0762fede094fd41482a1a7ea1580ee877148f98fe090107006399f5be53ccb100dce340500a36ba5363a30bf094b024a43987f87e21e0a3aea46b54932718c238d0d06c1fe49b2942454886b98913d029d54503685224a02e1f24e290709131b2e24d87a4c833794c04711c64c37ed95405740d7d0db3f5ef14ce326134da53efa331027460f0a71a02a21bcaa0271072f)
(k 8 11 0xe8042900ba87c41f774e6ea1f1004fa00b187d031f10510d7d3fbcd88d84982b1801630f8802f362012faea1f1975501c0d04f1803173b89f6632611b646f07882f78fe0d8a762093b0741c04bc2441fa0ac61cc7e47e215b6c043a98cbcc7509025b205731b97004051d097291d750e6063e24a4982f31b048081f993310fe02a25e660fe06020f884c3f40987e81304f743ecfe40fd02a1b2207c54cfe0362360a4742625c01b1031f12589))
(k 6 11 0x11aeb05644594b03fa4a52088220a122c8569f83cbc526520903c6110446b4088ea46241444889d6452c8898d15910d1373)))
(br 174
(br 167
(br 195
(k 7 11 0x1c562e53024a6b60091bdd3f10247cfa3a00a4cda05bb5d9005d5c3620b8a24a508ed6c254cbc0ac9441b78141c244c69868ee004bccac160a159be2e35d146b81d1a8bf82b035387)
(k 7 11 0xfc47d036447f01030280a016f4fe9fa1580f881928fe5ea21f880587012077a3ea650b0110e1612a8c8998b15307c01a9d8809e43a00315b11b2a8f883e29818011f58aa853030f89ea65050b87126efeb488552881c747f04b680601d8a98097ae81203a981d090054c0d8742465534b3f10a60e3e1582cee05ed4162f0702c872b2505e1))
(br 175
(k 7 10 0x3a8280a0f8868a892778fc826910dee51141096d0770b150ac774913c2c14044bec453b858a86c387e60222fc236089644381859e1071b0ff21cbc403038169f60591e8a048185e0e7e60b82e3ee0445c0c2f1071b0130c090307c6b53c07ef53)
(k 7 11 0x3842a4e1f4144e096d000b281848612fb2e82a0165273a800d7424386d45c9e4c04406ba1238c93b51727012f530fe534b0acfe19a99382f4054f847d0a65fa0312069c23280a9ae8187f0693cface02afaffa62224c1df280b682205f7404ac1705f1c5d03c71d14088dbb86f1b251505870b)))
(br 167
(k 8 14 0x61c0c359797a87d2f258171d29bf2fc499d47417a8bc3949e8654fd0c61faba18c742339c39282b633283ae72e01c6ca33d045933d0f7de36c62e83c65631d0be560a4ec8a0569ee453b031cc946c3d88cec56254552665733d871117462072f0503d1f110040df08b62252de384cb2ef20b77a3ea01c1407bf112f0902f1128fa2f11b6f1107b6f1106c04111f7517e230e28fbd2614404cc43f7a4c0701112f7f)
(k 6 8 0x9dfdcc6a84dfc41c884904456181f6e5b848ba5a8741315117fbf0e62b110bc51117f871f))))))
(br 115
(br 171
(br 167
(br 116
(k 6 9 0x1a099b00e123a0e83bf18e83736421c66c343c3341b2587d8b63eb023a9e102358de5816c7d5ac6d1484af3685f33ebc658fbedd58e88acb6b7f05d9e6d05bc1cb6b0901)
(k 7 12 0xb31d014bcc04a04764c14733023a9e03f1318e889061eefe1065ee4d030909ade6b0070e091d050101e631b028010f50dbf8519a802ffbe121066c348c01b58464db68682335ad92612c176ff9b191349602061200a6c00c3c6c0f9b6b0049b0f0820613160a160ba32078d819093f80c58197f13c0fb1909154814f0c85fe1f50f051d07))
(br 146
(br 122
(k 7 13 0x3aa3c3d64668f2921e4f1b01c0e87bb87621ea53647cfd80f3fb0a26c498fd77eb01f2020791e521c772795d241e360a0053f725993c49011d7f0040ee42711baf6300f364791e211f7599f0b6592a41be977492141ae38fe4b6ee0e3a0863ccb491fbb)
(k 7 12 0x1eeae810818db18c6e20bcd8c4d17990842ae244d977bb230ba2e7f03cd9b76479c6bb02063a05e7c1ae5eb0206230ea27c0f1e04fe164d83e02a29fe07eed0213d746c01e587c05ac1fc0574134d63577bb176ee26a7c0a8819b8fa4050f770ccfe3b8280a48ec38594900400a48ebf8dd0b055a68ebb85e6352680a88631d0748455b589ade77c749bb6d))
(br 174
(k 7 11 0x26c355e0aea37f1512481455c24bcd7474084440a921f374031bb02a20b4ff01400bbbf902a202a48eaec38db1f70d5dc779f30426608fa8f82c4517ddc0770cf2ca0157dde7c2fbb9878e3e92048b3962ff48ee1bc04911f905005fc058886a481a024141adf2244241a06760ef466a5f515d6d)
(br 188
(k 7 10 0x31b743b245babaaa5782bae84eeb88ba4b91f9a2255a442f327fb5918095d478777f151a32a8e9a8125d0cb760184858bb012fa8b681204ae80a7f094263c00d74242c38e383afe2152c7f23090015d0955078b)
(br 195
(k 8 12 0x3a9376da478bcc0092821bb77498b2ecbb1d01bba16c93763b2e2ee6cbb1d9f26d7225ee85c38fe81048816b1740d71dd14421494b8092328a3c1d4844d273474d44502c3a06cf9283a89a88211d4977870ef769b02d3f720d8f8874d8071c070906ee8025dbb9760e3b179e0076c358676f05c59b6e58c87206e41901d1ea1e4390e3ef77373e0459b496d024931600aee930e3e6180c9f984aea3cbb1a8380a09133865dbb89e190121491d55)
(k 7 10 0x24bff2976412ec75b4054783dc5e61ba1a4a285fddd262c017b39bba5d977373e0ef76a20eaeefe923b0e16cee9207007e5011846c870fc802122cc2f461bba21c1417091d5d3941a1a892da7f632c8c1a8e0684246195262c6d8c30e2cda21e516a3eea31240e3b76177166d9b0d9f55))))))
(br 177
(br 167
(br 87
(k 7 11 0xee4c98871e3070535d16e5c5325cc6fe1f7a64c96c01070914c0e3292f78107093f9af1b6e51d481e327be9d89e015103f7c60e4a07cc4a0943ec4424115301ca34f1824d0c4bcf54465d997f04412cd853114dd5023a6768bec0d74257d819f14c530ab361fa0f90700e1253230f)
(k 8 11 0x26f2825078b1d45e6d62e8fe4f2089280e751e52f4c26bf85f17f508e68473ff0ed576ec54c0976c2c250eed7b6a232f6c3dedb662c1c62289ffc2684d88a21e2d87b8bd9409fcbfa8da07d8fe4995f11891812a9b88cadafa02ea6e26d513f50e307db1890a12c7dc63420d4eca28af24583f40ff86a5ee0613626d9946b819f5d22ce2cd007db8b3f90713f3128688b2f74c96c00f66dff164a136206d8f50fce64c754018ffae8259f36b91cf807d50a7b64632b3465db0b0f119b))
(br 175
(k 8 12 0x36c01da8b55f12555fd5e417db4d6a23ba480493c583d78078181ca31e51447878181ed54c3b9d8066dcce584fdcb649c1243f6c441e2c379d381e9f116d1b6c6148557f50f033bb5cd86fc302faa85450182f105e3639e9a2730ca41c7701b6824e388e4d8fd8393c5807888a71c32d3dc1e5206d6b203b8c5599024014c98cee073f9af09f3203264c4777d0539a0f3e3b88abf77f51869e450a40ed453070f1d)
(k 8 14 0x1d4271d6e4270a64ec222c9d2c21d3fcda069abb5e1de423fa7193e5750201d3ecaa27c9becbfe27c8fccdefdfb622088d61e18444d40d2993813b08f3df1ea0a48b272352a7f606c8b79809e3cde54c8b0d6540f18223c9db2d3e67ee4b513eccd0fcd1b69ded6633626807173683b4b1958ec3164e27c89412c5d18296b04d87b2c6a9da84f93cb6871cd93c5809296bb901eada6b0964f175f3e35abc63b68f21f96b4f3159)))
(br 162
(br 167
(k 7 10 0x2e8105c7f312f309431930b317257d0902409e31621a45805b7fd9bff8125992d8f780e144841bb205034b3cd3b4a7b605dac228ba054c6c2c3c466c0d84812161fc3c44d09512c48b145ac07f8d8e9281726221e46d020d9fcd90ab5e16a7622fcec0ff859224d3b0312616b607095d01)
(k 7 12 0x3f2ba3103c4387ee8c444290a58461b504f6dc99992605c97461fa8122c776b8f610278b35c984e9327b0d7ae9466b0898ac836253c8422a90277a9a7f8aa0f114c051b278b11db4551dc061e2d6bb5e1843c4c640855031700317534ff05e2c536d5ddd01))
(br 174
(br 105
(k 8 11 0x42206bc86638fa880355c08ba427f0b07903091384f5e01d747c0ffec40c750ea2551b1114302f266100c0327af0652081d889317d46c4450cb136c2f117ed78efafb100de5747ed54c0fc38559303811250be5dabaf51431d005436f90534f7048f8a6860604376090885f535d1f0247f5d133622286a20a645c73b8fa48121dc140903af017eaeabbc85fb5e3e1260aba11430b6d)
(k 7 9 0x1dc4c9fc988bb49189dc7c612bc7e1c310eb02a2408093aae98c9877213f80325097d4303e431d1743e4313e623a916d14cda3bec4ef29cf8f89f530a64afa0a2e24bde86233610877d8a7c447c27048584fda88932031f5359))
(k 6 10 0x2638748419a4c58018497e21bb31cc65f874ba0f16871101e2fe2145a1ccc7c1b0b9444988926fe6201c6b0b81c6cb13ebbc24466c074ffefea20941c2551110143)))))
(br 151
(br 171
(br 99
(br 110
(k 7 10 0x3d21388059ef4f180385f7c16ae32aa07f81fe3604807d935571500f9e87da481f21be6576e39e27ca6410a7aedfc4e2aa2442c0defb35760c85a49ba9b1580bd94b35151108dbf1f107c4bf408677c2b90dd82d2413cfc40c0b186fc4413d576e2e3615735ad)
(k 7 11 0x124148301908bb550788b5bb124f57c07498096f4f8b0f72fc6a1255c1ef160d41ad686a1e3c6ae568d4641039a329235150700cef826220a9207c484d41eedaee4ca4c551526409151907a2b1638b3c930ae0f92130ccaa9b22a6a12a122a106ae120466584d456f18093d2c60454641c8307c8be550a8c8fe418222a1316042d95f511354f4b))
(k 8 12 0x205160d5181988868a82a4f32ed844304336886561b663207a129637d83f319bd37868acd8381ee9e08b9515218862a95822aadea34566c349e4a10c142182b6886961766517ea7d8bf49028fa81a878ab80a2a1addc6bb8355701135cf26554863240936af2a8d8aa58390e709c2bea1798190846a57b4ba562ecac43815f30c472e95a05bc3dc07ef947a560f9d60857d47c11b33d150860150cbf53ec431f5814b4f1d))
(br 177
(br 99
(br 160
(br 122
(k 7 10 0x8e9f0bdc262206f0fb9907571d3234e2784fcd1f71239a03b8aba9dfc6585e62f2202e0e6d2f36f21485074b090ac0af363d7c47c2a59d642a583812daa66c8d49fa03e4073ff6100e24777295af98030beb0eb453b43ccb0b034b0d)
(k 7 12 0x14c025bc1cee3e01d4cc40a8476f3d2b045e511cf4ac62029fddc1c01d3c88fe091bdda7681118b28e21f67e7527ada01f203b7d4b681e090fd91cac1fd448a868982581d8d3887ddbf8c1112d4c711bd54ae640d43d47ade2a0e4693e461990262e46b7b88019e9aa989689151caa107c9be5401c798cc15b1350aa0e89132b0d0bcca33887d86113770e3c615076d57))
(br 162
(k 7 10 0x23110d02b15182ffed7551102b9a418558d0377dec552fb114b8b0da4683bb87b2106f9532bd9e9dc4caa8094a9f98a83a586f7101c25f1842b1993d194611857c6644554cf044b7c69f98392a114b150d57)
(k 7 12 0x960d155702a5e20f114e2c3f90ee152f1078e6adc4c7d24b104c84754881ab433604550a8283813056d770142b63fcebc7538f22d252c11154da15952fe2c2f100eaf2aad130d0f0c350c5a580736aba2c3406ab9ac4f0e50b29c5a5932134586aa8884c88c5837ab9e8850f58b0703d978b7ab87b17860f52c4af188c66b7c104b11178e0b782b4685e2de0e268b0d1509)))
(k 8 13 0x1383eecc4b0ac34444a1380aea298860a2785036d488828564e2662128150bccc52c831f21024019d4c47c1798a8537fd1d959394e239e846a7da983fee7c69e8a94f0296223a368276d378582a0aa341e89d9869288501143d36f8f50049581f26a7e6220fcc22de750444d0c1f97f9b321413b6f4dbc55540ff1dc120545626055bc17161a224291607f49c3fc07e6618d0b8b110d253f01884804a7a9052e55540f12c4b054c4143f9613d1441ddb944c40f4b098d111d07))
(br 162
(br 99
(k 8 11 0x612e8546d084355c309f88c3bd574b15c20c2a9993ae88413ea88ab82848aa01d84418671d116d0ae220e0aee2245457ad2b467aedc42aae221a2c42fb610c23a06a7dc5e62a22ae5f88e249c4c2b96a4e0c2124e7484e159119e2a221b1a261d62a220693862054440e96ea2244097db0f19c22588896662aaede10844888a868038dc1ab4298456f0d15114b0cd4f32469d841b0de36c2ca07efa6f72ed9444ad61b506c6e9592c440d8915278b0b)
(k 8 12 0x1280ff886b456444695455b45d954444225e1c982a43156c409435bc2c0e82c2aca05b09f484488621d6d750f41a0503e42d5c8d1282a0e90c88620a8eb69220a88aa13d4087b224a1a2615c9c5702efecec03b1a0aee2ec74620255c6c9c1d4b1ff0150b5715c55410a90c4c341c466c0844e1c0e92f18d15130d04e150d02a26520e49988270a86837a3454348d91290ae5263361dc4e0d89491051b415912129131d89))
(k 6 11 0x156d0c44325e1c98ff123a10c0f70f44425b415c2486220f3604222923686d331309c91332fc455c2120c447c247b5f812a3abe5f939eb68278b913304eda12226bf278b617f59))))
(br 155
(br 171
(br 99
(k 7 11 0x4886f1f74d01eeeae87980e5d1f5501d7f6f0f10923abe0757c890f85f37a780476b44f008788060eb6d54036020647f782878ae871a4c1d4f1fbdd448fe75a44143c40799b603ed5f8f7575540d0479a0b055f958b)
(k 8 13 0x6e8021e2ad022028227912032a005550143c422c62683c624061c025ac0e510122a86a0805dd072b01430952b78e2d5c458285b07daff8b76a4c984cac6fe01dfc6dbb7f90ff160981b250943cf116febb5f03b6d0383b03b18daec148b2184aa808bb552f803958fd8765d568071b1ecab7c580a55014262201575340c61f20a5600b56cd1fb5d946043c61c1c3323d835d013060f5bc651ec1ae9581b8307edbc1c13025811fb0907d4c6252d47ea250fb7f51434f1d))
(br 174
(br 157
(k 6 9 0x4981deba89665603120953c3f5043ca7e5d92c9e560216de50daea4875cf2441eafebb51011d)
(k 8 12 0x40a7842d70247c41113085d4043383e53c06988740ea4aa808574b3a4343b076153d6437808030e80f11125017502092d88083ad88097fa244d0cac9b0bf0a0481362219fa4dfc4111baae375d4fd5ebb3257838211d43cc45135a020384517e64ac2acc9763ee629e0ac76aa0f509209197324253ca1dc86ec0474c727c7c5d07dc2400aba48e8015d03ac2923e207ca441e25f07c5f9115a923a660eb08079f17c073f53109fad491d1175596d))
(k 7 11 0x1262c8123a9e4d810afdd808010021e2eafe01c02aa29091d03c41f131755c078824d68eafbf81eb7aa84baacb6844bf824044c9581c7f04808e85d4909f3d1101587bc490981e2ba0bfccc7d12fe2b4755e038b802ae93e684acc580e07a1b11079b214a22b0ac0f160201b11014cba81b01853118600cfd5a569e3745125448ca23ca1b011d43)))
(k 0 0 0x0))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x1030080100040000000000000000000000000000, 0x249629e48000000000000000000000000000000) :=
  (br 127
(br 87
(br 177
(br 178
(k 6 9 0x152101a52042a3bec90f797184155f1024cc078e4be41c87e9c207da0a820d4be435030c2720a164428e4f0625f244a6d7b)
(k 7 12 0x7f1a12c1c2b5e3103dc1dd481e0e2d8941e2a1bce03f0baa1981841118fdb83eb63912e52028f8784b8a918051f4ba084ba9421f01a0e1e148521e01655aa17a819387881fc90a43d6c970157e4f61296c2c0b2e84a4b8bdc7c1418d399a08485b0b00c11819c879ab189d69188ff60d5b4c4255929041050912cd66c4b8bfd5e3f25c94246a0f15c5))
(br 161
(k 7 10 0x1080506b398dc25a0a59c5481852b65ea0192c0a8698ca53b9229c0c158369c9cd7314face6301e62a173a0141b2e0a859489998492f51247d35050bd44e9f8cd6933334c26a26c60b2ceb623cc6ce6a33b05060a155a434d3854ffc694fb1321106b6492f8fa5562ac8411338524147c035541c1080a9d03486a43cca9e11505f3f5529c7f6606a9c1ea3fa9690b39)
(br 145
(k 7 10 0x2e83e0a59110411f05fe2617920ac20d7988f85654b495e291ff087b82c24cc410838a33a4a68615b05b6f547b38f9e4c48330909802e88fdb141984866265fe3f24db0805cd8267f20997f998339b136c63f53f905af0016a745259c1089c1831330b3f39)
(k 8 11 0xd5133301ee66160841222031670f509331f1925207e4847e24049985d2d0b41ee29330b066a2070cc498f95f707d8f851750143e0587cbfebc26ca9695b0b0f969cb28a8d22907e476699b12c5226ca4cc19d09b43485ad9ccc8348583dccca7164a62405ad852dad1393f61034108899b123e0558a8fae968cd1f8907d44d01c099e482619c4881148356c1f98862151f9499859a8079900a3e2a0ae6c2dcc83b085f1991c5b0d152d02dab330c47eeda5b3f397d))))
(br 136
(k 8 12 0x136661f49e665926d7c7c1196c261e166c10529c065069c14cc3f925a07e6dc1e2d813190f0710c13e1f606321e2ab21a07c6419c909e1533054b4243dc014543e0842b33828a8781869a70bf0b1e10506320cc7f8e210b035b344330fc3ceac4205e2ea0b64998a84906cb20cc2090ff024621082704060a869981eb214e6f729c7dcbe5043ad3c1830cd8b5059c146b8181e150d5f1339)
(br 143
(br 93
(k 7 11 0x58a8c9481f110abd323058cce80896c652c0a8c82a16526a15a1f19310b632960542ca50c0547c444e859981f154ec49387e0835e591f090bd4122b019de9fb3a075c3258984189fc98414be8226069b3df47227443f333539)
(k 8 11 0xaf0d67c7d06b32df618ef9281a1e2a1a6529d1504a07a59a73ad21824a5b29094b73a2a327e0bf5e1a87f4ba1e2a579a4af17c6a1e2a361acea1209b88ab4eb499813690f026c615d13f3903c7216c1e962d83c341c1281da192b0d9812b90769f21f95b037664a320642674a44f8f93eb60031f50d190f01a6f76f8c928a8864e878449ce98cc1ee20e3d244d9ce87d43199963237f93a66d38929253f59))
(br 94
(br 165
(k 8 11 0x1a4690f0d2661fa82d78a864ad878af15279998810f2742a6107d7828af155f1b0e21c43d6044b198151cfd40ac24ab2f89999a25f10d89d092acbe260fdd1dfe4151b3f905af9b13228a7cd88bea6d611245b24b38fa53908987ac8e2d11643c2fb683c5ea33836bfbb3908ceea0a9202d926619f2744240843c6433878672123c91d4ab25b385ad93e6d111cbe4a719bfb83390c1817c90c180f21677f7051a41ea34d9d5871155f133f)
(k 7 13 0x635e2f81e5db951152e40f05070b7929d20c1655a583dc0b16d4415099d193f036e48c89a15849987b8c9af548c93344b88669f3a134675bc90ac32159984a5cd80a026743ea24e8343c28af8070f05cf2d39cae247bd0fdb2544344c2de48aa9f128f81a330f6759))
(br 178
(br 73
(k 7 12 0x9d1114e0a19c24cc7c034cc3d648320841091f1040fcf8781eb21a2093f933a0824a22066575e039f97f81fa71a90623aa06c3c0fed00a57071e4e320c4540c61ed2074703c663503d7e046c6107a8146a1886a168e159fd41f0bfc3e662c4cd7c4a70297cfe4fd4331a88d7cd81e38a8ac8623696e7cc36b1c7a8b21883d47f51e661081b69630f3f39)
(br 59
(k 7 11 0x1c124a4563c56a01c5388f5f1299715b94480fa8cfa0c2714878d8c82a3f900b1f9158903d464b38d3020a34af803b1879a8d810a263c24866243fc540f073f39066198d87b81f151a81f15815f05f51150d2d)
(k 7 11 0x31a0b4d387d0d4f331041e0a1a68c690a7470f529c0f4fac0a798d829c80b273a49dab139985e213ebf347b290661f9d670641114a7a082cd807bb383c4eab2b0df9f3d8c80ba70859ce5a41eca4144e0e7e4e8391fb6716d443d84a5489c9094f6325207f4347260b088e53868a70ded190f59)))
(k 7 10 0xd4860788247ccc9d21809331f590b25f1f00a125bac8680b030356c0cc554426746403f21b1a31150350f150629e607afc08be33511b1c418a798621eb020be7f6153f508d7cd801b88782feb887e7945643116e3d41fa86eacb6c76799849cf479a4b2070f3f39))))))
(br 112
(br 145
(br 174
(k 7 10 0x790e87d591523a319b2f125060b010cc312e59dce02821f97c4aab938c857330dcb2095c4548e8051dbd594194f80141850470141e7006166e3077c820b1123a52af72054746ee7cb0ed74e390ae9df0567c9)
(k 8 12 0x217bc0843d59c338f87fa6f8242833aa4f062b83c31ba9044117dd42c3272178058c8a839b8181fa0ff91c2fbac2ea8763ae0b3819711c88507688eb57aa3ca141d17eac8ede61563a85190f3150cc840cdc48e2e5596a8e3a5e07921c81758e2f190b370ce164111da22f2120c64e40c60b3e4ad8ba1f0790e8f2023cabcbd9ce4140a474720a821f97c19d785faf20a1abd23fe17aff7ba8016103b751d0bc7d4ca661d4ce3e610596671d0f789c949))
(br 103
(br 105
(br 86
(k 8 11 0x5014e44107e8acb0301c9c014fe664e73f5f50b04faa06b127e7264aac631a8aa319f9082b38892fd6381ccb1977a1bd40d14fc742c997386f5331966a4e07c93cd720a5f1d41a908a060187e0fd157f7cdbcc0ed5835eb0a91d03332115c4e0bd63c41a8e8dc640d857dc031b84555819a87e883cb23c59c2d4908f19713179a8287800ade282ce2fe5898588185820b180eac03453935c5)
(k 6 9 0xa137264314dd0433964a0ae0c167e1d97c5f0772d245f3fd1528fd3f61d59562687c95aa80e63f6acad422adbc47ec33b71))
(k 7 10 0x261d0541d3f03a1ef4abe05783156de22e7e720f48f360e6205b52269de481e920de845af22847ec5f492bc1d99134a90345ab0e2af2d0ea38a84930cedc4249fdc144e18cc804dbc41407661dab479b2f))
(br 124
(k 8 11 0x170a6a81fad5852f5086621488e5a086630a021608eba3a01074f25a2397cbce40c1e66cbc3f0103a526086e2d030624a2d0501414932c0a9c8fda14560f2065e24ab40f3c8180908621266c57989c948cb2b0b4cb254901413550a00958fa390319131242b751244c010bcce3e63c8790b012b0f413011483e65e920a03a625a1c84c1c8a8e9486fd492f8a91d1f3082be620b381e5f2560202eac0bd5afa84af1f32f0335)
(br 82
(k 6 11 0x65f138239f8987b8018ad143f470ac9b47352498829686a0068e264905070923ac34d81c019a83a9204d1c1d49053129)
(k 8 11 0xe45241bbc29c9b9354071481e58311782d3114a09c87fbdfc9672549fd504e62eabd8725f30a2b029394137f259dcc2f0b46e8208fda7bb9658290ff18b3e4a6801979b8f22918b2c0fc3cc0d9ce40ecb4c417895cdc5a5e29c90dea31deae4bc84391681d3929414903ac52d065a203f4f5a91d6296988151d0c81f33351c74e4a40b37d6a425df4e44da38c87e83d80c7cc8e49390f64703196b2f35)))))
(br 162
(br 87
(br 105
(br 110
(k 7 10 0x55b482b64f28a9ca05ab5923ee05ad9d9e42d952122aab470030b27558a10b3f73240f04dbcc440985939d928150381892c9251fb83d88ea40c0c8197b8549ca27259cc92489b7881fae282b1faaa17c540f301cdf16342d4fd454a437eb2dbc43e637c80ccb135fa90bcf)
(br 124
(k 5 8 0x3100c7295bc87e15ef98858312aa0805199885d484a5f291563b3f17)
(br 103
(k 7 11 0x15b88034507e8134505470ac41a3ce437a97dd15560606514151f7dc11584fcab15b880e02dffd1e0607ec2164e25c24cf033947c508a56248ad54bd00cbe27cf1bc43308c57be4e0181626be047be4e33594cd335096c0dbd5151ea4468eeac2cef6ac767e4717)
(br 75
(k 7 11 0x65330b01503653702c034111c8c6404e5fa65330b0e1272fd890066f52d197b08e4661879e48447225e400e2bdf411053d624b4330c8443c140a9b84198682726e5fa0b42c419c82a066eca18a461612a08c8c5193c8b41e0a619861e7921064f22d7b7f9)
(k 7 10 0x2cc479907cc4a12a3a2811b189cccc302cc2372565cb14861b0858150b391b82d156180b032519c50ec390bf4fc55cf1508e96016ce2a060228a2a070192d1503c502fd3f15290908e0e03ce14b97e9f862472d150ac45ab0acc5ab3f3b05e5)))))
(br 161
(br 222
(k 6 8 0x1b184c1082b387601c0806d200e3dc1908c7829780e01c0883390c829483bab01d1d2c00cb47b52018f41c2d3b0d)
(br 92
(k 4 4 0x18032f2102d492f05)
(k 8 11 0x1a25834ac39158fc84390ce067e508381a560a0171e1d754cf9213f59cbe3386899c8d74b148349fa05435d40c131785a9fa33ef852ea0a099a4390a40d844b092765e4200f24261a08d241ce484d9c1494a96ce060abf6bee08c230b030ff61cb4834bc84411248c16858459c140d08433fac4cea1a720bc2fcd690ce262f0d19e5e420620d84ba1ca0821419c8225ace0b1f21c872149eb08841180f24261a0989210b3e48821081e65aa56703055fba9)))
(br 177
(k 7 12 0xa80b2aabed4765e290e47ea705c765e0bc5c4a532e6286202ea414a9110d082c6c54b138af05aff22e625e188fca4cc831065e133904abd2081a17ae0be7c60c0d6c411058c16a0857acc3ec0c83113706c239688e2a5807830ec5cbc1332c153fc529a5)
(br 193
(k 7 9 0xa8725e0a96839290e4b65c0f98680b0d2d02a1a52b60c431b39b0fdcab053f015120b1505bc6324c5522a5e17996a94c8b27e4a2fb87e1f610f6ea419e3c72c1f33f8915293303d8a94c48298943a5)
(k 8 10 0x1485b9b112243744d18527e7e20bcdc6894c4f083100317a92f0b062962bcc4018b96ea4bcdc1f94c49983310810e49174414e40b98a225a1528a2e03aa56ce4658957dc3b0fb0a4348b97d4998580883ec6d2c0799981da2721d81b525e6eca2bda34ea50bc72a50704aa9331525e07392902c339b25c962fd116a3fb2d77c89c92529b317c4e2941cc3d14b01ca559293f61)))))
(br 82
(br 101
(k 6 8 0x1e6e02f1cb4590701e189996828684f92d22694058181612664e388541f8a9996c1fbb887d491b8a8787d31069860d0f0739)
(k 8 11 0x31292c8af188a81ce405868164e44948891503c313f16c1e2a5a07839c86619845640d0cd4a4e323999131668d02cb61d878171a2a1722a16065a5321e0e015bd25023150b5b03fe82070479f321e069e1a325c49e338246b8b4341567035b0ce46830fc442061e3388367091cc084559c8f1a33de81d2a59b80479f303088caca5896258b61a1d87cd872271ec03054b3f0c40f0d152d16c1e0d188381602a7e4a3352c484a6199806b60233f5903a51929c5))
(br 77
(br 115
(br 177
(k 7 14 0x5084ff4a7ba3859af00d34a7b8fde840d1fb9d9682d2ced8230f0351a3807a16180727bd0806ab164d29efd28f7fa20d3f42c300f4a0069ee72070f477f90fd00cd701e72063601f6c5211e284e0317096b072d211848fdcff4171b87ee11ce5a43c628d89739692d01)
(k 7 10 0x124cc4c10814cf243c0bae86207cd8045a8c71c7fa5a23de0f6660b88c1e439233821670b65c3c0190c1899a22a454cc024b886421e0a720e6bc1d97bafe81e1e20e43c0c11a7a80423ef09047490320c024ee0c437e64608c8407804860ce5a4ef02da9030f0d37))
(br 101
(k 6 9 0x3cb41946dca423f7010041406cfc0069d144a560789270123f73fd3487d9716e24540f0729f440918a37863f70139)
(br 143
(k 7 9 0x2af9c8053902a37124e01df400c1c143c07fb480a1d8e5a4b4652c3907e1fe7d891ec2c86c94144f97e9942464a40c9f80aa09c968233b01819390901c072d05e5032d7a8fb9d95ea729adfc70c0c444b47e2a3623c86661686318cb5044ce40288e061e08c72c65a32003411339376901)
(k 8 13 0xad2908964022bf24af053913f1244dff8390f2fb00975f1477f50d9c8780908019cb1a0d3e320896403da51c04cd08e02c673322601fa8e08d1ea42ed20a846021883818de8a99e678a8081e0e061a5e8440783818cf9200e6d8e0d0636903212bd0612469605434031df5263a2348387fa018d883a9090b59e1a3273420e690c3b23d7b966a4432ff8bb480841e88d2892d150348308f062e11c843da40634285a4694701993937))))
(br 97
(br 115
(br 154
(k 6 9 0x2397f44707eb48061b23e048474d5952761a1686e0b43f45e81b58042c3fc11c8c2d3d4031909)
(k 8 13 0x8f11f3508365081a2e3e77a03e66612810dafe82e1ca5d58177b0ce160a1db48fdc33afe88f2b8e198721e1983c6c310643f423f48085b52d207ee841f3173f7034501a1e0103933170086fa38e0095e06b983e6920abded2af39e90fdc1a813b344036aca0690be918998b2010f63268f195efbd206c5c036aca5487eed73463fa43c0e6406a38127f60686613561145d1fa5905c34339b864840c2585b44020c87828020874404d18675d03177b0843ce7240d00811050f07))
(br 101
(k 5 8 0x6c0f2d9685a0a0d807892d2729c078d8386e0b1165c19b45140e5b892d39)
(br 143
(k 8 14 0x1c8a51b271640d92802dbedbccdee76035b2d0d02d031902cdc3f08a8e5a7247a359e679f91ec74c81c3706f2a1591e34fc19059681848073f0f60644839682f283e61f9084a0a082165a250e4dc246c19047650b3711d9e194240f034510664e5a48d168030b0ec8c941b8942c250701d32739e1a021a20a00859c8970303836411789f496242940665094500c94095b1929)
(br 73
(k 6 9 0xb290ef0594cd8880a1101005732194886027213e0a4f938c89f191108ed273391302431e0c24310d110840f0cd3c34034425fe8602060780343013937)
(br 59
(k 7 11 0x1982d0d110b0a53e05bbff2d0d0b8900b06327281f621fb814428ac90ced1215b2241d8616c2c3fce403487f8798584ad817471a73c84099283b2d5b086160973c5c6785ad867e38585ccc0c346720c441d8b7bf612462d86667ad868bee8908c04840d2c0f01fe890b5b0559b024fd2f4401a2b2437e43ccb5a200cfc40587999b4aff8462f189010345b09073937)
(k 6 9 0x1685ad848fdc23211a418b442423a2b25a404e4c9038131ff0b56c0e221281e6399a3818686480b235b093b05c315f73f4b))))))
(br 92
(br 180
(k 7 10 0x947600838831930c841fd9d8824a0783cc8980e00794251bc37918cc700504013f507e4b5005046d14940f394041f1420f1c992f98fb0051c1ea0794a323f2166bc6399810491fd0f1269422d982d0bc7011b2f)
(k 8 12 0x9c8013930c9c33c5c0c2481c7b84611883170fd07a81b18064e5e30de40b42c040bdd3dc0c5cbdec6c2cf7906322916da272148ea72be038a4374c872fa6b85eee9c71903f5ae1e5e07021cfbc3206444a400c18642672688619bd48338a0262948af5fd6780bbd470371f66fbd8afbd47e9001bd0b6fd2f23019c52918b4a02107326e2386c0411999aeb6325e06003c216086021602c5246325e08e095946c042f1483132709))
(br 101
(k 6 11 0x1c02e36e5213fd03494e505d14fdc04071886185b171c1099c78082932c30171b048fdc04ff40e72002171b2382f57d20940bdedfaa7cb46841281c6c173f74527)
(br 143
(k 6 10 0x689f85908a7ed2974a068384a1160c07df47032460330c843b05e508a993b61852a082928d81385956464a1a168aa22e592831e5229f9d2e5264033f45476901)
(k 7 11 0x16020063c0fc6278763f6180908390f0842f905831903fe039183f739108180825010d13c108793e6c02038ecfd2c41847411ff11c8c239c87fa4721030101c9e1280868c73480bb4819082e127e977a6e0347e02390042380818a9078082800a0a0c649c0fd5a47e02722623802038886876831183fd21034b0694701393799))))))))
(br 167
(br 166
(br 171
(k 7 11 0x58ff4e60552a529e847952b234b05c191ae16b74f0d0596b1906454bc32416cbae288ca164617f833ae0591e385f203f42c60b2a8eba7a80b055459405b28d828deb2854212b6983010308fb4f117cd2b441a69b44c40cb5854bcb70cbc20c6cb53062fce29186bd31ac832b650b0105)
(br 177
(k 8 13 0x5e73dc8527e0065ef8ae79516c0bb9932065b2f1ec399789740f15cf7a018591f02ea9cc9723750467b319d615ce164a714f4010161701850052502a067e020588ca7141c42eba398d87a8af711cc5d64bdac1d53c48e0a2945d2788f81eb8757381501c54f100501c595232b14a0e19a889c17f8ccb2ea3e07b65970c6523fe15f31ed740a6547d4cc8c18ca47ebe6590bd7418c7d48ccc0c4107083b9a097c8d30b20ef818f857e74cea0c6bf273e14123051d)
(k 8 11 0x1656846163a6291cac26ed8163609f7cac13858bdc74fc75043bf9212883632ddd58a7ed66f8630b832b0515b7a3ae480200e28025ed60a592b67a2b59611ce9e17b589e567393e732f1505d3d0aa781a2b0af3932152f590bcea118eaaf92e7876cb91d4fc6dac0dbc98c3fd752b010bc7b0f50a4fcca1d43f63a718c7d43258cc98f9a718c7d4bf46365010c975292a411cc9d978c67501611d33)))
(br 174
(br 87
(k 7 11 0x9f21983dc331f01664d480828665e00415e78481033016904a79d71586818c710998f80200b082e283e066bcc25fce108cb0117e42f816105e2a72821d70d14a0e1295945a405940cd30580141c90537)
(k 7 10 0x330bc1f183920b0bc24483e0319c50179c2101fad221065bdd70cf24340c6985a544aa0e4829b837031a2be20aa147cc1ee0a0dc0cf60941f34180858c221407846f920a36164bc0f94e28de05ac008286940b1d2c418082c2802869a53301030fe2b9c05031154b0686634825bd0d650103372b))
(br 154
(br 190
(k 7 12 0x348bd746e094a21a69c0de86e1b07eda47d0a26e25190dd70a2d32a42a841fb812043e60d9f133c0f0fdc0ea88dd4178fd9d475017ab07ee14643f5a44fd0dc64373f319fae19f7281073f375205720cac8852f5204643e66e1fa1a1d4cd121948c6bb29c9b908a97219d385eb90c6674e3618c625f02d600d37073f10cf751720e6e1a2a2108dda29a53d)
(k 6 8 0x1fe9021cb4ea81a1d45e1a5207921d5331f2f50661a02ffd521331f1aa666a90821df0cfb5d4e42f0dd9469d506cff4b913c37155f9305aa0fd650d23c9))
(br 146
(br 87
(k 8 11 0x1d46fd1380f18c646d020a1fa186813905b701e0a0051ee07b480f4f31b052b0528bf972416de543a84e0630719af050fd8500a0202ba86480b097dbbd85be08eb565ea1c872be0d9a48c33c1c9d50721e03d7f618404bd4646497a85e42660fc1cc93318414e58cb92af2cab81102bfaab05e1eaabafb5fb0423297e4c285e17b885e4207f583ae3287e9cde9b805011843080afcdc81fbd580e5833010780b051925cd13369b0d382a07528c20f2f817503)
(k 7 14 0x2b26143900d03326480081ef4bf372a703de040e15d45b96ef60872754028794e817503392f07ee03c04bf3720fdc072c95109965169004fdd942f81033705e060025e95b70f2ea05404dc012f030506e9e1fe978850117bd82f960c28c92fb710aea3705f2725e060a361c8dc3fd7901b17032f816b08c237500f79041c9013705952b))
(br 190
(br 136
(k 5 7 0x47bd81158cf0d150702ee60733e9c029c8177319152f)
(br 192
(k 7 10 0xfc1439d0b483469b1d2f3217baac7604150e81afa4c8a1a7408e8662a9ea5ea668af1ff28529fdb4e643d1d814f103f4d352e6887075c14a7ad639f282856a169128529e87342008654ad60a7e34c297352cc8d30e5fdc1b7aab1d81ed)
(k 7 12 0x5ea07868e41c1f838a23f69128091e2166f73c008d864e7afd83133bd1d633240cf3f24740533c6dacbdcbc00b5e25004fc3f400dc832e7ae358075fd2b1ed7dafd809564341c5e0accc0ada4fc61250501bd0fecd60380e9ee5600a1a0e7a5ef8a008bc34808bc250d0e73600c68023a2f04a022f4f544d7dafd81a34aac046b2f2f70d3070d1788e11da44a566b01bd37)))
(k 7 10 0x29108224bdcbd49da401039422a3b5cd92d65299202566480e3a22a84ada419cb866c9411d4731d2f52f5ce4c8e75ee775ede50a4a5073d0501502678b35e5e1ce28251982f3881050020a39b5c0161058d97b59ce7a07b802720cc2d124e32984d31901c7e2501051d7b))))))
(br 172
(br 87
(br 171
(br 105
(br 206
(k 7 11 0x3cc760a02f52affb2b18a51943cd7fc60879acb0818ca6696ecadf60c43cca5cd59570af1ff120a80074ad28a8e34a8b7f8462cab84803132481b539e42112048fb798a806051319eab4a006d12f5cf2141)
(k 7 10 0x8cae3fa02e27841185559570f344b0800c54844705e5031151f0d34a08c66fb0af2a29735856425424ec2a8230584c705705040995188920a2838213ae0eeaeddbcf2c0d21e76e0633424024cd3f433edb72316edf61543cc9575e6acab8035ff0b02426868e199092fd0123e2a6d8c6ab4a608c6cd03214165))
(k 8 11 0xa902f20555c0a3aeae9a166aece12d2960cc34361f104e42587d8c43e324092c1a1e5a0122aae02aae9a2b8154f523094bd102c1e276e4575b3114a120a28fb67575b4b015515b8f826208aad86320898786838768cb18175ff03a958414b6e32ba0583d8c0397ab081854f58cda9670f0ca2fd37ba7db348c231840a879aa5940cbd484230173b52758c604048ab999847fc7ba8d94175d2dc2e23b491eea3813859a0e2e8ab7d80f072a454b3a55f914b9a3159572f))
(br 189
(br 151
(k 6 8 0x2c690c66c64050480a98dbd5857a7024545cbc02c958425e64955c03cd2eae122a5225830bfd9282f5571529a5)
(br 96
(k 7 13 0x5e01b7a563f605e7f610e0a4d78060903524a400eacd1b917d83ebe2c652ab8032913510962fa50bca42b1f839970f82ebc1d9283f4aab2913ed32690123f4aa2bee02d41630a65c6452a095c7c2f0b7f90fb0625e0bc3d43b18dc8a55d0ee5d64a43e42517b5829631680357a589)
(br 217
(k 7 10 0x1a4043cc6ac7824ec5e72119ecae1956ae82d8138217f81918f2f672ad21025aa2102d4101150572c08c245442a23ad045b0a47f6920ae1e6df21246763e0a83b250a948a2159443cc4f3049e484079928b45417f824fd404a0928b4ec04af2bc012da92f0b)
(br 228
(k 6 10 0x7b7f443497b0a0242217844e8e5143d81e7f383f0083c3cc5d06c05a25faae2a1058c12e5aa55e940b97f8b405ced78aebd0843c1700a9c07879dc85d49796e4b09af61a053b)
(br 85
(br 261
(k 7 10 0xe4411f0e43e5fa02224160a031052e72c20840c3e0ba1e65f14125cba160a321ae4272348ba63610bc840c092268a0798acb8287889411520216e702c4e74d11132e2a33c7e773fe4499ac6266787e4bc79a557)
(k 7 11 0x104bf40409610343c191f1c4361502ea43d89886bc435de80f56904a28b80f5fb4487e9f11580d58190a729e81ff0f7b514ed73f2d7887b1ff397b6ac7fbdf0500941058798f642e702c0b2ff0c89ce8d12fd2943189a94bf494a5790143c4ffa943ec892fd2243ccd1636157))
(k 6 9 0x2674540d558099d01a9e62b84cc9d83e091529013562515aa206e780906e78929d81e6210f8a8082557a5))))))
(br 207
(k 7 13 0xa41e178b95a0522fbfd0527a2f1e69ebc78c559957a503cf60671f90f52a4ff4424014a43c0fc978b85e078a82a7e178ae0f1505d10f1084084fd9d5d6ce401e2aae52106e41e5b0a6941cb305d3e429166c231171f905dccbc640a8f84b06ad8383f0bc28ae9d3b00aae9d15d112c26c08cedf05291843de962400d3ee5c170b0e4051f7d0fc9f2e705cbc646912c145b0d0f2d)
(br 180
(br 183
(k 6 9 0x384ae61670823e4bb182a00cb806671f0f708c5767a53fb08c5fb03f63b5fb130788008af2dbb3d58ff6810411510b393a61d5490c241674d0c60ff89a560f3416713df)
(k 8 13 0xb70ab283c0193505f47c0692855dbb28085829250535a5710d28ae14d68d5cd1958c2c058409208c25706310b39d8bc214e95c543c44127d48c4bd783f21a96709d100f36320d48a42f0adb8086fb38788338f8843c70437fcb96879c8d59701fad597ed0532ef618282061e22093ea9523090974a8783d2917d28633f1680f2800978f61f907bd6b00c033df082d011ee958c3f1ec3e55c0fde745b719))
(br 99
(k 7 11 0xf334809083fa7d0138223211902491a7e8468e079ab90b082491ef88eb71225eb47357004840e6c2ae0277c8c852e0248c47908265c7c64068f852abcb8b84957026ae1a036dc8f7c28abadc4af88673d909f52e1ef1d2a079cb8c99a0c119570f315f365c0055c3cc84a573619f9)
(k 7 11 0xf70b16869631a4230f31574484e42b8485ea7b07b95eac46078181382321180f12491ef82391b3adc481e69d025573b0d08a7646aac7796d20042c3e5a14a4a15291ccc239b78863b65e01adc5be5b4a74130d011907e15291693a0d0fdbcc6f3cb5380c486b4703cedc1030d2423d96a25240fd404840169b72f75f))))))
(br 97
(br 171
(br 166
(k 7 11 0x2a7f1c06a0ba81e623b041e6af2a4a81695004c1e14103d70c141051040d24332789248e0b4c4609788681697898d78b93100d4a0865b591cffc47955116c2c8c413a800c2a0a7a8c73a8820618cfde8bcb470abca8420d202d1b1069010b0ff5701fe1e6134069fda78abc7c4b5be19f8d0751f00e1403bd411c22f11f9f384ea51d48ea5e2006d21e61f01571767)
(br 158
(k 6 9 0x31c4693d7c288f83e36690103e61e5e423055c079f98185a00d8e5aa20f1f0d002826093ecbf400daa9634033a81e33d78cf83e31412d05)
(k 8 12 0x16543f4188bc84410508c2e0b13e3e61f3a0607c1489729a404168284f8d8b90978010031a171fb505c7ce759c13b739eea3acfbb042308c343f413e7e61d73f1dbcc0f95dd53e1e61a02d1a957507ce7e7409ede63e570d608008798bc6345ea4642ceb6108679f9d016efa0b3828c14133818986bb38cc0633caab8e7eb4a82d0d02b3cf85a0355f1c2fd99d7a00c28f9080fcc9037b3fa9501f0dbd2d05414d)))
(br 189
(br 115
(k 8 13 0x2d0ba90928a11cbddcf9fd207a9ac093fb3b05aaf1f3678b2b94703e65a6215e3e6d60b5c42daf37c7cd1fa40d029dde82d470052d0bb91ac2d47bd003029685d487ea0cd78165a76ca3d95e3cabf5d1e42359568e0a0ba3e424cf03cfd55e36c2cb4ec05969881e19432828799685d4d383e36c7ca416478780f2ac3ed7dc5e277021fcd24006336f5600edc5decd11536f560a0f99728eab0ae2e0597e8321e75ee26c5c9bab990973)
(k 7 12 0x644f8c9129f8f9a70645b02018840ae60c8243908423091f650a604297327d021cb9899a20f80abcc89d0fd7964049fa6f443f50783f56554e783ea7e030a00f0d050f9685d4494ebfe03e5da4b4e5e49f07873a23d8163105024e4b4d105a243d8588b6e3d848fa82d0b6501e7))
(br 207
(k 7 11 0x5b13a0f73fd1739e4068c41c05c6c07ac91236ae0f0a07f38b63981940ee73c6c5cbc6421029ec148bc7c0f50630a7fa21e20b87fa2120573fd18517ad9c8033daf8160687828390968f38b700ee403ab0502c24b6034061fb90346b090f5172f2d)
(br 183
(k 6 9 0xff89247be046cf0ab61e58ed22da5e743fc850f25a1fe9d10af8dfe75914af2e703e1eea53fb08c03febf6272e1f67ab002078cfe81e23e66887bc281f2d79df05)
(br 165
(k 7 10 0x1a27303fba2422d87f93a7b06901212f70a701e74ca1411908e6f65ebe2be4b810978fb884b878f80ac8972d1fc8132d0f10441970419b3f90fe90e881789fec8c2420818e197118d18541670f11f05)
(k 7 11 0x7902ded7c2a4be7dde078042c0ecfa9f69b0161fe178d7dc978f82807bf38d30a1e673003ce850ff0977b134280fc8b45decbc398032f21b72f703f3285004731b2f5f15f03eea1fd47ce6ae07c3e140fe70a4b5026e4036e0f2f590070a0fcd6ea1acb42cdea397b9edc4faa548c5bbaa145fbe124b93eea7b1821fad5df130519))))))
(br 92
(br 180
(br 224
(k 6 10 0x52efe97c5bbd8788c13d87e80faa2630484c1130047b0f13082cbd34a91490a7502cdc0c8a4163e1ba0c7da789aa8e0dcea9e22f7b709)
(k 8 13 0x9e188f2366e0785e7f23b2d2f412dea147b37e9ddc8082f291325e3fbde81b2fd29edb85a1eb20385e3f62a56a3607172364a0ac64034e1f20042c1e1fb00796146fd1ccb20083c53721f20f53b06292295fdedcf73d44d97804497f302fe52146c043dc11837ed033ddb802934a6392a4612768061e2038065f6e09193fb04a2f491ec41498f30414f1493d84149cf3751271c169943c290923c1))
(br 90
(k 6 8 0x664f21e6dc927a3c984427fa0b801cf15e2e1e6d47c6c849902f4e7fa3ce7c0831b99d2f)
(br 190
(k 8 10 0x2677252802426e528e2a52f2145edeab21c73c3f6149e8293d05fdad7cf6f507c85e51cf3dbf73d4169785b72178022fb9331f80230a74710903f463d7212f373fb06e29084921e5e01e1ebae26092275fa1f52f508242108bc273a9fa1253c476cea7e89209ce8273cdd704afd04f5c810b5d7139d4fd3a82d2f0bee4a53f04fdeebab9d564afd13b7bae6f3f66b85f3a0273c6c07aeb81697a7b8d82fd79de95fb17)
(k 8 12 0x2f39198314d8369d0133b90a46252e89f800c2908490f2f370124a29c248a5e03d4bcff40909a499d09426f47fa249ec798124d09b5c5ea2f6055e412743d267ffa49d13a6f1a0f8e53b324e93a7e00acbc8b2af1243cbd7dc4a94a7af637a8021097a74fec590debc21412743f05242f4285e7fab61cd5c570e6aeb21fe344e45a689f9641916dcae84ffba9d8ff41655e7d4597573330ae029d1e40bb93980b993fd2f370923))))
(br 171
(k 7 11 0x3805d13103e0e1a2383bd113caf4ace2b9052a5287d9c34d2f6a6a58209151da44a05d5c420165504ec69104942f695a4ab256f3cb03b5717db880513778050f9a54104ddb1f9d89ad242ce0840c0b050413b550ef6c7c029d96b447105a83dea5109b6713b696507e2f7213fd01)
(br 99
(k 5 7 0x1f0760cb98f8323b0987838e2170342ef25aa5)
(br 189
(k 7 11 0xf8da6d3c03c614e74406f384fa7792d0fc4a5c9727f969168138ff03f722d1904b722d265a5073c69c8552805e703412ae763ea058693f516b788693f516a798821197faa42d084763e1772ca3fd01)
(k 7 12 0xbd5857396fe881ef4a1858c191c908794a0b6d4bec00a3fe25c41192e5c390f190ff01f21f9071c8170768cd8b4070666c5b723443dd3a4b3f5d344a53f14a9e0f8fca51b071903c04d9c0db3878c2e89c83213c7f9c52d3bc968396310a241d2aa4a1f2e70c6ca4ca177ea5041dbfd924614d0ce761e21607c645a1e1a7bc79a5b70105)))))))
(br 177
(br 102
(br 105
(br 81
(k 7 10 0x27693146e62c7b91841ca8788698313268152391895472545d5c277c2b87998c0337049982604da7bc5eb49380babef98a46132e00e5a0a087146c8f169fb8dbb904c638fa911e8e17bd690f)
(k 7 11 0x4c1304c0c3c4d0993812e29184825078e86595c4c9c12de215c2ff132709c512309b9330fead21d568572731462a3ef849298a1d0f1da068f03a4bb4878940f10484cb43f45b93824690f956f104c2516938060f125cd28f130f3140358a4a2d0bdf09b90501e0ab70a2a5690302c01a7898a32f1786548c2401a081f1ae1a0682832ff1337))
(k 8 11 0x388e84705c955d64208980f912d39155c831321f2aeb2364b01b36590544e731b20c735725d2826c71062647db82837af9d27c8215f5c5c247c09b08148f0184c690293d392c6a898687838853137e9c73cf8dc6c069fd878974a06837313f04dce20434dc6e853c20c3a4e361c4e45587a8727e3b4e0284f370e8f9883d151d40600d3c48c249a0364a0781b9c541da7130d2d))
(br 92
(br 166
(br 99
(k 7 11 0x1447ce26205714a447d976e40717389781c8b873952702ef81c8bf481317271836e05fd21e605f7bd23ea2e07ae1c85ee6296dc03175d025c52900a897cab82f0bfa7041717b89f39ebab81bd8b7571b89f4f14ae28ae69a5415c1c5970e36e25d4b6eae09e252a5b9388949d01c51f523)
(br 81
(k 7 10 0x9c4dce838c523058e44e5a0589d0b1d0dc3a5a1182c3d85e99321d02ee55d8c34c0c2c70b2c9db95f9274b7bd3072c7d49d1123c5010c3315700e2e69d5d8c74394f82c8fb30405d3cb23c529)
(br 63
(k 8 12 0x1ec0faefa8839e3bd8185139ef938278f0e995c01978a9183e5701f047305818030b270c6576f518b7bd21482e5c0b0c6832a69a788c6f7c246be61689d3a00dcc039cf3c539881cb6dc1691e285b03118597ae83e57177042097c8820bd7030be43fd4f10041f32a178575f901e1233702cd503882e62398ed54f10bdf174e62eab85a0986c62e6825f20cbc2c10fd01f17ee9995aabe67fb3142962928bfa8fb65d786e8e5f29e25193c22f08a401c525952305)
(k 7 12 0x15c51c10ae5f22b82f5c0c27e0a745e18b7bc262b292a220246295742a17b85ef6e0040b01f65ee83a61fa8e1774c0b39cf82f74f7414f1df1cc4712ab8e6009ca097c86997c8d32f9c10fd0dc65638a82da15d0bc9dc51ccca6fa69e21893cc5259523050be429a50cc311c978060e314c45e5ae20be7a46bbfb80d9697f4818061327170f5))))
(k 8 12 0xcf0720f7a0600e3a06397500e038e81ab821033701f00ce819820053dc3ea060b0a07ee939c117a8429f90657592f9c80597c0884038bc2e74dc0d6c6f938bddf05059832725c39d3078287e85f20021fa9ee60b7f55fdc8323b5400ce97c93c287bd320cdc1e41938ed417518cc11b8e674f7ae062603b860a10857271b81eea15c9c1e372f705950e5ec0e63f20a5e2045c8100e087ce417908397b41cbc143c03988040582979b81db8be17826579d274d))
(br 82
(k 7 13 0x2d0843cc700fb17bd21e616510dd700d079f101b8e4ed483f547b4dc0c7b03d1c391d84f3701d643f4345b0783741750cc6e9f0dc3ff5c0c4c02939ec0341c3aaec503b70c105035d77c148f8534ab705b03372c86eb829a513ccc199fda3c25194cf057ec069286ee74f1743e33032f107e918b214d28a2290a6a4059cf3d7ec752f1337b09)
(br 192
(br 166
(k 8 14 0x317731c806dcafc8331f4fb29cc1bb283e229ea32cb919aa732b8d5b9411cc6ab86be49e4eb9c3ce7c73028dd04be4591b91eae1ba0eb8e6275ce8d0ff3f304cc1df499e1ab2f603d40107a834fec25ab3b2de848efe4732b85139dca08e623ce251259f0146e825f20347e1fe3723d5c83ae089945725738033af60ce7c3e144dcc53f4f500acb2e477a028e61c828dd043947ab839ab9f8df5c7307fc73c1330ab3b0b8ff903827ef60dea5c869fdaacecb7a1239f1)
(k 7 11 0x5fb703098032c8687e8fdc5b84c0dce5b2108c160a0fb9c27de5b807bd851ce5a1fe3982d2f0ff0030fd8d978057c57c2dc7885ea0696b881e3f015910a030f103406260a721bcc3291a7a83cc0c0353ac7030b5b006a2731337))
(br 62
(k 7 12 0x2de3c17c868981f8f0953a4e9a0dc0c260dc37130303903132d869f9a7400ce56c9b8e39c6e9e1746f6a5e43ae01e268e0302705bd73db93a9b2a168395b1cca372739fae8b6c52750a07c089ac80fe70788079fc79cc0f39130504d3a2f370fd)
(br 52
(br 212
(k 7 13 0x1a4e0183c417090256c09939987a8260d03c0c34c349d341ef14ec17349a6f6161ec0dcc2415d34264e661c4bc28b89cc1e2143e6e23f23617f9cc1e3a01cb65ee72d5db900f3291d02f5626008022fce0110ff010bf4a424738a18a621a6745c041b07853f2149e12e15c5963141eb9e851cfca3e6cb0d5903986a08421e2144356c0c05e981f998a08b616060593d41fac1230937)
(br 222
(k 8 11 0x11c0c1e25b06381cf97c88c242881827de2684c9c23092758a06f388e02c247e42d849697aedc8e54762873ce008c43c4850ed0a1a25ce4390f47131bf418d0db823d300a3848281b071a512022ac5c4bce81e068e26004524f80674249d39c50ab01b70b8028fce7e1d81b0a315c47cc010036fce1280f147484edeb2a268eb20040c51208c7ed0b5b106224e97f9cc4c2f9031a142b7e85e0147230937)
(k 7 11 0x28789d13274708e6e5b0309d342109da42701c3c16dc09e7c5d39abef85e3f11d646e1b88e0a1753f1ee22de3f6d5c825f20ff8baae9d0e66617cccc5c0dec18b2ce7b7a10ae66148bcbc5a601472309)))
(br 202
(k 7 11 0xa4293f3b0f6cb09ab06f889cfa44c0609c4d34039d81f557df07772009fbd86ee723094700e2f94357325eee7b70092f70114a740084c79813046126f56b78d2dc1e09024dc004255c09372f70b68e08cdc01b908f01573f091ff13a8e263a01cec62348b85b3b0bc45ebc130b7565ee8e5e0765e11edd8a170109e79f1)
(k 7 10 0x9834850686eab0f105d5655e5898180bf3d1e6bf6e703b701a4e9a05cbc01f3e1405e99ec7b233b27473838b434b733c5cbd76e41cc1e153a13b7211c50105fb8a527e02f4c2d858185f24f52141a9e2c1233709))))))))
(br 105
(br 171
(k 7 11 0x6b8983e1306f11d510e5996947034102a06238fda60c208ce0319c9603db37cced30612318c68200c6cd30626721428e0615f14cd0bfed73fb4f14f51be62630629e26fca8d996d3061246328ff44761e680a28ba934071a028e96381fd337567034f100967051fe82a850fde647fa065ee02ab467031349)
(k 8 11 0xad078aa7ea09a24729fcda5851c0f510ce1752a5caddf088480f1377a244904869a765899c97b9f892012835a0f1114e216f54eff2f241b2c078e9a69c890bf58d9cfce417cea8aa7923b3a5469047a9091d4f31543b47b90d7b67293ad63a074edfecb965aa9fb082803d73382893cd25e47c0163c03f458c1ee26de2099f9c8d70b24a681ee410130f71cb38b8261f08eb54403cd9a7ead2311443fa91d0b0933))
(k 7 11 0x2a66590dc121b825652caf05ff5e660f0663ea55902333708159bb91f12c3d4a6e9e0062a2b474fc0e44c9a3b3b5634815670547936133ae5fe6e9a18ce42326c1f3066e129626c0920c14fcdc154d837ef06ed2ae7e726201eff2078e999df123c819c3d51f0a0a2b914069d133f39214a91cb48ff40188d06124d4b371bd1))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, false), (143, false), (136, false), (119, false), (133, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x30002140000000000000000000000000000000, 0x24bf99e00800000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, true), (137, false), (139, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1030080100040000000000000000000000000000, 0x249629e48000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4.result

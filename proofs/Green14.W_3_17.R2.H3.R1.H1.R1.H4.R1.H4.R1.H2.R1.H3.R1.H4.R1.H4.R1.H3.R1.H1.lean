import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 42930 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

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
def choices : Nat := 0x223158744a10188a435ed0282814290b8000c16100702838010b069fee8038482e0909c1dd901023e9f0fc133e43c2008b91e50907c0c60227b865d4f07a8c9dc15143bc3ed41d361ca857a09d1e2479991c0347eb885c3973035d2736b3ec622c6e06de21d46369bc256eab4543675b6c924871b1842e7328dc523e769e4f844198e0468916b44d8a12ab39aec3681d180c9442e184cd6ab1dc2cc1e9c4b0983d349824122b6574c434b21204026a909e4a1a978ce8d34139be6e289f5948e4fad4767e41a6c56975b11d622f309ec8cbe5f981645d2827978cf6992cf03c3bab8b8875817ce4b738108ea9c53a287eaf2a1597a94261a972925014cdea551ab0b2bb21948ec9a65b14ae6353218b4b43321144625596d50b3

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
theorem closed0 : ClosedState 279 (0xa0000300000090000000000000000000000000, 0x2002000002042002002080002002002002000000000000000) :=
  (br 205
(br 37
(br 69
(br 123
(k 6 8 0xce3e4e6f14b3e317f0c4e21d5901d0d3102e9e212af7b16941c0b038570b2d35c4dab1b816112fb994215a5173b)
(br 171
(k 8 13 0x188f84bba19c467e339305f65fd33c98660725f7ba1ee59092668336e20cc24ce04cdece0919dba8e344aa261ed3f12c18918fd38de24b34becce4c0593b40308d3b43cc6eb692fb0ac673e20a3a18d640ba7897f74da08cb2c60a15c24a53f5389b63059303eb21fee9b40a2381647319fa9c4db182c9c7f8b208d1f74a11067c2e016942e4c3dd4cbb03cdd534929dba334b00182dbae845d0d231754c1ca9b67751c18c7f45d34a7dbac8c1409dc8aaee0584d8ca72b5727)
(br 179
(k 8 11 0x35c6c573752c36027454e9c6ea38591d1653ea61b5734425543300f5557198d89fc900b3f694feca9cd87652b647726630cc362a0a054cc0586605d12ef18e86b0302612050b536d0051511055963d63084d570a888b803c3b47d1c61184ed5c11b48775e0a0baf842ebcb15ec3ce3d616309ac23aa85f615ed6f0475e25c5046c2ae063b846333ff016ee639b00a46ba11c4c0d572b9f27)
(k 7 11 0x74a6120a6062ef491db38a619dbc740e43d42226ec7862b2169d8dd0f0661e9a0372c72461b8a86711044bec9f0fadd6223a53a149271f1a2ae5314e3a539f103715492716276044545db1492fb05))))
(br 65
(br 125
(k 5 9 0xa41585bb08207b248a4a0200b25014527166146c0a99836eeb905)
(br 111
(k 7 15 0xe2142758181a163eb20326fb2c9542d144a2b8640b4e05414068580c25b40471034bbdc60287883903072bea2f9a0e220540542b7c87d64114443c1a1c8180d5700d45c5050b01370da2fe8ca180ee207c763d415c7c740907cd3103e60e82f9a0e1f60297677192fb0034d508e58c509dc177436d08e5047c034dc44cbe705d0c059f0149)
(br 209
(k 6 9 0x571c84c1c072fb0b2ae6b1b05936a48f801a3d5bd24640bb38240fc781a19cd311421a920ea63786713124341c7465b686c9200abf2be499f13e92b24f8d6260d0729)
(br 223
(k 7 11 0xa07262ce03ec743e60a321543c723e918fa4b8d816321aee09974132b12e133725c3497af1b2500afa016ae5605828980e26988691a79d5c2c1187989b5e1f303193f0d6190113b00938f58fb90a974b2142405c16035e0d05c850465a1a16764b864970c959882a0a859bab80d6e8dcfc4068580d0b233b05a7)
(k 8 14 0x1685b401b7891805829b40bbb1300c624624803cd313f730622f7019aefa3a7201f33fc8b878883e6062b8b20a166e1c816e603ce4166e0b2df21f00858539b4b4de216460293be70b730ae166ed202bd78c808bd4a70cac81c74191f3002da0dc01e3451953030d61602cecda1ae9c4ae75e059b8d823590041f7b68481406c323a76ae160f924a71ac741c0b1188a491ba994e256b01030d2ef)))))
(br 81
(br 63
(k 7 12 0x4135806cbac052ec207aca4531f0d6a602da009dc024263ef268213d89ae77026bda3ef4ba1517047d4bcc177dcabc139ff8b9d91dc9a0857d48ae465d7625cb5c485c879186087919aca4035580b016d02a9ae8062e838290dc04628a4e05dd)
(br 67
(k 7 12 0x20590b8f0180a380b4980ab819a38169357017ed1f507607d774d90ac4a2831378547dc156f3773740d232b47006318f01a76310b571f25c152bdb1da1fd2d25d7cec2b374fc49f022e29f1f5188fb94836ab1980b7f11b4c31e658c2060cc7d46ebcbac047ac0c27e23b1f7af08ddcdd2b05)
(k 7 10 0x10a038e95ab82f3012a6bb2607c348583206023e65deda21423c98fb9799745480e2a5d6ab2b08c5de5788c31ab177b4dc8851eb2b805975aacec147ec852147ac0165d6770a975703b07680c9a151c3b055589)))
(br 89
(k 7 11 0x1357026ae5d63e206cef82376944606f05bb762977495540f88784c363f62a582156915cdd0bdd3f5fc4575ff130572eb5297ba38d2851914aae367f360647dc269f9551c1300e5d6a54701a8e32463651c0519dd00b0b2168a5ee8e02cfc4c2688942261647ca5010b1b0069205195727)
(br 101
(br 75
(br 41
(k 6 9 0x16e2de1622e220f859480632c5c31a981b7811370b94a4814e58b830a98f80de38f03753690da185806a9b19ac0c0433b89625201f1ef036f0342369935307)
(k 8 13 0x3b880b0103a9aa80ebfaa9093112194804b7969d829390683a768933b038927f6f0d8de11ea06de0e11e06c601b5812cd0342febf981f18580a98119f780823015f10c6be2960698ec4058080f024f9c8d66301e3d46b4fb4b6f1dc395488c263f6284d653110383e072147ac02165db265204cba96050de920e5433e52ce4e5d62983b2d015cbe3491f10c499f2912619d05bca435c9a9838f780e50401d0d883d62a3e920492c1c15383368e01ac65d6534b0133))
(k 7 11 0x14c53693f049b4b08a9691f53f1b0baee03da526ea98295254b4a146cfd2c6b87b9bc15371193e7d3911d124b02a09399b074bdd845333e9ae058cc0ba91f51b19c232f685244c010fa81270514cd54367d770928a0e5240e660cc53231f733be82c8f8a47d46eec1f12527))
(k 5 8 0xee0a96119f402c040e8e7e19e6c643ea48327d770728a23470527))))))
(br 13
(br 69
(br 117
(k 7 12 0xbcc2844d6a5e68e0ab122f3277702ed634d80b686d258140439075d05e65d02809b85e05e6079a0065e6da3e02d600485979b747c23c9f77341c934d8db0b1f05c772f702d55b79a02c20df2c9a4fd0882dd1749)
(br 87
(k 6 8 0x20c125e6099f8145ff2162536d1551ae06490058ab9834bcc25ac1d9869b061a2ee350b0f3447de005270c3b0b0933)
(br 67
(br 197
(k 7 13 0x2e83ece0d47c018f8081c1c8577711ebe245dc4ee8666a3e62379ba8f0f0549aae00c7c036fa1498f5006de207c2c61033eb4f8069f490af1209de06c22ba4ee8380e1c89a39890ccd47cc7349f0825fd7730c48056105fd7eb051f13508d74ec1551c5513232b)
(k 8 12 0x1f605374da47988f85e60cd1cda3e0e616c23d6050100a021f03e220f85b7c84f8f58082b85838fc983f627602272cba132c3cc078b8de358547f2cb41719c463d24110663d6c219b74ba610701e61e26ab823031b8680eb6eb2c47f68409ab95a480e0583c41f07930440f62765f60cede760701f60e92e207be3c8f3101e66571101e6d331b5ac331cd92aac20200802c7c1cbace3260f81ec4ec23054bb8f0f05a9aae072bb3e030d49cd))
(k 7 12 0x58ef6e97407c7c5f401cbb47c414d41045f6ce4907344625e17d8099fab8085f70a3e87ac2ed1df42b988eccc7cd47419f18493eb30c98777eb11f741f898ab574793070c4e618a76978761de88c61401e8ebe619c18f8984038f89845ea9e2039757c2b9981d57073135cd89))))
(br 65
(br 87
(k 6 10 0x50c189a41d0b1883048583ee9b8205e260b8320c146909153304eee1d90a42d75af790a7f74f70cc5eec04ebd49c4d8f107c1ab821eb8181755096b)
(br 137
(k 6 9 0x353e8593513046b27d09f23832b898f880288ab8c82619069011102cecd422554d209a7cc326e023b0aa2213490533)
(br 67
(k 8 11 0x299864764f89a02e184ccc659683cc65977f386580c14bbf8c65246ec1826ae04e0c035749065ba04f2586660a0e1be47acce15c1d2e338ca4b885ee1f63e0c6c998295c09998ae326d0124cec5d9971e1e571075c410b67c061a939a0d4bdcd2216ec5ee261919db42b8c8818519e7c4cfc0f30432260a063454d6d017454d692859618c28bf3e2666268e4398f0549bb2118ce8419d77d1d)
(k 6 8 0x851f104d2d4a0583c01633314b76e20cc1d0a1645de3e24b1827e77007697fd00301634bb933051d))))
(br 89
(k 8 12 0x5715cdc13239b0640fb97b8bbd5c195283ea05d2abcd8d8850dc180a8f684da4a5850d9f857691543c8302d5c4c37762080f7c102dc806a391c1a5c4852e0aa962151b0550ba5470c8552f714bb28e19dd0824f97baa82ef0555052c4187acbdc0fbddae53e9626508341a8543f377c9d08761a1f32f7470c9187e07dc4d7ec934b0132d026465d65ee9220d341185878114d1642d1c1fc98161a02c3d7c4c7d407858450b13a55727)
(br 101
(br 45
(k 7 10 0x47bb12d779a11cfd0615d1eec7cc1ca38fc00a4cb20a9603ea9eab207bb12417ebc0c044f88380d2eb01936d53106d20286822c1aa80fd88164de3454b3301a0206d880163936d0e4cefa2149b498326ca60a671327)
(k 7 11 0x380d0f9a39a82ed4197fd0a3eeda0d39a6a238770623dd8f994c3f126bf426989823eab200c98dcd8549fa0db6851b4b0059b1f301f00dbd240be58c60600ebce707d78da42c046b1adbc34976c983b6a9800802d2c21f59b1527e831276c549fa0da52c3b24805b19ad4c05b46c001454b330d44c0a87616bf60ec7c0326363ea0f8de0194c7d240e1acbac6b53016d272ef))
(k 6 8 0xfc3e66a1f81c15d1d240e4fad259c641ca388e6e1ddf48e920a0629a0f8142d1c077d3527)))))
(br 117
(br 69
(k 6 11 0x143da154044e05d9059e7a52f003b4247c4c8e528280c985e0e4441d0404b1e060240ada160226a3fc160e268dd4a5ec61782e1f04d4e369798494e0da1a3ecd2f303016b)
(k 8 12 0x1dc3f6572708f3608e02410162237630cec604a3b5b697787e17dd8690143554671319df49c010bfa0e0bb40c064db47c4bcc138162401a3e3eeda36ae807d92bc06264c17c4a084e5d0032627896b01407d64023ea4e00c052f769c2684dcc00819c8190b0d09409a76b02bd148c2c0403593726c53808ae0e4e00ebfa013f035dc66ac1907d6426ab838c6dd114640429c9646020be683012343370036d17f4650cc4cc2fa5d1))
(br 137
(k 7 12 0xb23e6687c9c474188e0222a8f377608e7726da4d8aa13270018f8be86660213416d20d07ec4edb4bbc239fa0c1355d1eec57270010383002668eda3e25e60ae6e0991cd89cac2b8c8059d8486400b68299833116fdd1)
(br 67
(br 69
(br 197
(k 5 10 0x1f41fbb0ac05351336454008187adac07c44710b0081e94312b17c5fa7355727c1f3167)
(k 8 11 0x2c038100f2c2f317b863c6179c9c7802eccd88e05378154793353304403ae8444a1075b263dbac07858543b55c3349825336307ac1eb332b8a8961eb6b0ccd62b9ac6baffc91ac0ba527b9786b2f36d2eb15c2326c54cc058f580daf3404b22859c9ea0f599dbc0e178049f1f0be5e65742b7c80202c1c7e4c1fb12eb057e70b03eae0e01c3dc3f2601c3dc3f625f60f797cbe21747c45ef6215c1c1f8081a3e5d67193cd3b))
(br 101
(k 7 9 0x8a223b4d13b43e2aa014ce3e22ef6d106661ba031fa1338f8be842cd8fbccc33158f58b23b052c4b13b671301c0b590040c01038169f93b5701a4d0a42d5c7c7100802c7d5125d63571291eba7)
(br 81
(k 7 10 0x113a25f60163eafdab20f81c89311d032ee2b1acd4a43f94b97a4b5907c6a2286661dd184d404bac549b8fc23a29185d631af07cd4744bc791e57050028e05ab8f81ef5f930cfacb429758f5949ff83b2fb0a88e577706ab2dfa0e8671e6c9dc15354702a8a05434d55c7c0abf58831534833157eb35051f1)
(k 7 11 0x6c99835d97d1f47ec6ca38145402a38033f19571a4051778cdb42a4fcee323ef02507333eb48bb0ccd44433ec87acc44dbf40289d2e88aa5d84c8e19230c55c550282285ab898dd4b05407dd2f747a52b))))
(br 47
(k 8 12 0x3e9f9a80cc8ed27d3f066d3066a1061f1356901a3e2fa2b8351eecbcc850aecb42898dd2f7473f2a9260f07eae277608b06771f11baab4a96561980a851778cdbf4bb0b901332582d2e892e4b9d81c01ec55d1e960bf2770a971ac110c67adbe4bd0c26c28f590a028031fb350f0014b0623e0e466b0d25c850ec14bac97ab0bda5f6935571d1ba3ea016c5dc118363cdd05d90f592e052ef15c0d1f5499ae15c2c3614b1052eb07ec59693529a7)
(k 7 11 0x2587c69c0500ebfa5de02ae8068fd39f43183829ae7833a4c3de02c35625deda5e603e5d609464192ef1f14b2b1b4571ffa5d380e9327cffd4ba21f4fc4708e7e34c18fb773601eb2ed6b9303158afcc98f89625deda5e6095b46fd4ba74ed29)))))))
(br 217
(br 37
(br 69
(br 91
(k 7 10 0x484d8489d08540983457bf5aaa7b8760994d25bac8c20854ac0a87aea38b1125541a5da5d08f45b403ec45c0da2fb1da13b0b0541e126844d5c618797a26465294b262943c46c64153b9)
(br 123
(k 6 10 0x50988174f1209dd2850a7d28e613f2ce68f1d311340b067d10b7302e9684ed54268b86bd1a10a9f815a503831d1284094fa51d33)
(br 171
(k 7 11 0x11a0a3bb98c572b2e83b8f881eba920087bcd93e8cc758774890ec3be3187743ba3c481219c4c67c7a2aa1dc773130c483da5609e89fc98125d3445f9553eb3b6811c7683dcec3bab204820249666c6084cc547c3106367119d8ae7eb08c543699b1a4af8b78c6016bda3eee1d98c82aa248ec610a8a6c6be20628342230a8f9fc98d1390fc4ce92364d9531f61dd9b)
(k 8 13 0x241984cd8faba45816761184a4faad0a4b381b199885a26d555c9f673b0668f4d0ccdd390f30d62460ce7c5524630493309d109f49a1062f650a4aa9f59db47c0ae774b3e1183ee5eedb07439170ac8e46aac2224ba7e9618e242523ee998d19f08e9f5dd44b08490acee7c89610ac6cfe4c333080570c24c655253f10063e52984941130cfe481f6055cd87640b1267c4602cfc0b55573b9b11c1ad542f68899e883ff339b096d01))))
(br 65
(br 125
(k 6 9 0xa42107cde3424314c2dd81f888a964bc61241f892808a5149c02a9e3a4b0a36007920da280803434905)
(br 111
(br 175
(k 7 11 0x2605da968a3213c5bbc19450506c4505017458f7208cbb84e4a04b631f0743e4e07dc66c1c01d5f569af70fb278cdd812816850427b78434f011500d01d09344e3e068c34f01a581a508184b78c34f4f9420602c62787d429a2802c69605196d)
(k 7 10 0x85bc108c82cfc5140b250644f8380a1901e3014fb4428d9289e278030fb1d0f83dd8022787af8c1f62282803a7f93cb425b44403614204211f1631f07bb0006de9f42c6960f8254108c0da1636f096d1bc571d177425fd431931))
(br 167
(k 7 10 0xc657d083f251706409b6813257d2bc4a7ed7023e885e31b0570f9bb8af73c632025ac0cd0b3b6888814da59f4851b18db4e30de3a29690bb6bc64c41b18db40d948042b80f188a1f9687e6bbecf68570137f1b48633faf1949)
(br 209
(k 7 10 0x719e2c0c8320ce7ededad717021be2c07d97f41c74970ce260d07433106c960152c5d8f892c4c4581dadb64c02c35b5bc050ef161b570ee16ce327600a46116ec343c230a83907dd7d1720a4f82add07bb130146c6ba085408dbd4d8db4170fa621880da53dc659967da6f314132c0633b6863033faf1949)
(k 7 9 0x1685b436859240167cec03496f12303a620986cd605919d8fa038c44d25cca1008c4713772c710eb044752476720db13054b054413900c8c450760a5db5e320c94c7d231f405ab8d816321aee07dcae3e24b02a6b0d25ebc6c940f8be80352d24144c69046deaaa318c6272604dfe4d24e2284c41634b193fab)))))
(br 89
(k 7 14 0x4b9fab81b0f897580a8f68f8d2dd8613f118e406201473f936e81fb1fc983f4709ee8f886c11805e29dab9f8c97582337495543f618c13936e8f88ae362ba1464feac6e8f886e966c1da388ce2308383122c62bf33b19ab15c1f71055c4c0d0543b3f574704113571b08e4601cfd5c014922d845731192eb0099f81f75fb45571ba527)
(br 101
(br 75
(br 43
(k 7 10 0x128d2056bc663d65088c0c50a48260917b52e053d8c230c210a48f99bb82630d248c7ec2f68680b230843ef0b096301a9e2af052ec2a02c346b4f124cc2413d0ccea51c10c08662aa1132ed)
(k 8 13 0xcc6335a785da0533d8813c1358d6150662a09b5909f881423672701f6020fa48069758cc0401a484769069480191834bac9e02be27fe03d9d8580c34bac01330a13324b1942d69fc61df0409d083454136b00410a842a5db0240b08ec4f08c0d258dbc2f6d081d976858ee50976a786824d0a782d8ec52c034bac66020163ea522780be70d015f10032eb0d01c0b013307c633580a7f1847278081fb18a626d70208b0b0d1ef3b0520e0842f031603496f9b))
(k 7 14 0x7e0618fab4a48d2c27e36175dc26da584b105c01d588e0e0d5ed34a48a6c20a5d3f4b0443b0b055471f113d2c6daa825cb07c0c490d473ecd83a5eecbb40852225d19c3e20147c44a260355c6cec04c7c41c960083d6085140c7ccc011c6663e09b0ceebb1f51b4927))
(k 8 12 0x709a03493b82a58232584645046a67e8e0e11a6c3ea49f8394511a38284a27bbabdc0883984038f7a4cd8c93877238d9475d270454f198cdd87e1c693a5010c8d94a1764c1c3b825451ef19a48cdd8104e67c034a06c8219cbac64a4c40ca2934188f7eb87d5d0bfa8a3246924e18d24234fd08c00c986975837a1988636f0ca48f780d00d24840d4b03de6205cd20d2eb49194501c31975948de11b1a4823975808ce0ed67e0086f4331064190149336d53b7)))))
(br 25
(br 65
(br 185
(k 7 13 0x38ffc19bf58dad6190672f9a7eb68cc02dadb73c2fb159b4f3263c8cc77c58460645c0c86a7c2ccc7cc3ef06b6f130d6de934fd2f715c7fe32118076b0299c7bc0c8327e21f5210299b680e1fa4eade49c42a584b053389)
(br 165
(k 7 11 0x6b4fd205264111eaec66b5f1001d58ca990a579a4653d0c429b41b5548b6e329e890191313db4fc6d15e7e2328a0cbe938e86d08ab769194f290a40f309f020f35f96f06f13527b7af882b9f58c92ee20d5ac4f336f4fd8b)
(br 180
(br 125
(k 4 6 0x864f8a69609cffdba6602126ee257929)
(k 8 13 0x667fe24c7c1c03b8c58e619a78093eb13dbe79c4f26902163e02368a67fe2787889e0714cfeae80dae6394ef06a9e789b0ca9d582f9a7e8ffc19534480802860329fa1e2710b50e2ccc6b00b7712c9bc8ce2864ca1556b6d08726dd334f3ed0198b03d5801458b91672660540f1fb570641939336ea787d80d44838a64f998536d27ccdbc402ccc9c0b530d08aa6720240806c08f80855024cf2c1ff99c087880f811b41979550647fe8a3a018aa5a0072d0a2e03405c2c52f434fe3))
(k 8 13 0x22859e2c212d59d74630aada4a0520e7e242148f2870605c1d9cfb40b53d0c1904f033f4b12e0c078c19f2d3ca16e9ac0c3cc28f2531e53d2c43330b0a6533e13d0c1ae15bf49f79290a69633c2ccc539f01d5a51e433930cc55ba01a4e0f1f72586600f2c4fe3453f119037989b6979835077d01c021099e2c16a7e24ada12a5ae906670043fb8336a3d63c90c5819ab27839f89f682fea7838078cfdac4f066450b01a581))))
(br 69
(br 67
(k 7 11 0x1362f551104d9185e6ae623e0e045546107057621599cfc671590b6eaa1abe988e80e0332f735610666a62df1605e6da5d1112c14f14fc39559f01a2a674a1acbdc2b4daab0808028991c2c1e23d04470b02c843407c2ce408cc50411e585868050b11d8b38254d02a7e8e0348c4c550f572c4771798a8420f085342bc982a7ecb0b63330723d61cb38c27f1216b3b)
(k 8 13 0x6317d8f8974338387f0b6e3e80e03c9829a80de5dabf76eda0cdbcd4035b5ae6c005b9b5b7dbb6819b1b6cdc7789b6b1a814573383a76c586317985bb1c199d5684319f8bce04ba4d86b12867a1635501266670d6d1ad7444931781fc98788761694284cd8d628b16f0a6d1a8e98a78e337cd81461016964c0be85b54a03b0a085e15534053911085858c4d9562c5e1866c632a8e60d2f36d016b53))
(br 89
(k 8 13 0x199b07b4620c8f89e52c0c81907e33563e31df360ca144daa883557700a47720f8a2c7780643ee847c52624c7c66c850c4667e6ad2e2c611f303e22f79b06a0e1e69616ec6ea2814dd551527631ab10aaa05a54b8903479a52ac09c9865cc07c98683f0b558098fb8fe4c32e63c87f26190d3b08a9679a5570677413e9fa7661130074fd3b47114050f0761a8e9603f932eb559da95e43b192327)
(br 93
(br 63
(k 6 10 0x24cee76a525c05a53ff184b107e4e052eb00f62a910d59d80501a58909e0ceaa221f6da2841a63230655ced4b6e14a0d251f71dd4aaa095ac5080a98c60d233f5d)
(k 7 13 0x320ca949f6e0174b0a0ee4c1e2413f8cbcc176d0ad446ce01f7532eb0120d3c0947de0d740bccbb604176d0888ed9e4c07dc5829833b27a8233b0fb87e01868013b23833397588318e04fc2859d54453eddb45d30a940108e02c202eec1f858c6fe28f210291cec8c058e47dc11aea381d979c7697c85ac0651d54a50694a4a296c51c7dea42f33095eab00a85d79fdb8bccec63a55727))
(br 53
(k 7 10 0x252288aec03f072725475d0aa020397d2903ee2cc4258081d749c5d064192919988534b7601c3c4012eb01a5d6218025d78a7e09aaa45af1143407009988806291a5bc401afeb9863290d316d53)
(br 101
(k 8 13 0x1a4a50834bb411c2cec7cd12185a489470c2d3060f994c03a3c9b76ec1f36d9b033239f4fc0383350bc23c983dd810a69d80e3355052620299cec4c3b0ee0ccefa4e001810d4f0628227b5afd85da0342807670286b1811ef429e238f99768524ebf60bb40c0a05b3b1d888eaf94769340613be80180f1868d6330a53ec4ffc17f60c77671fb001533f12f98a64a3ee04c01c199daed41ef0290d5f94ed472ed936d1f1)
(k 6 9 0x47095f4fcd41fcd8eea5054b11447228394705111541fa39f60435115d00694470e85316016127)))))))
(br 65
(br 87
(k 7 12 0x8a16034c4220685a0855a122b189a02858a8655c024fbe0c0900b3f1450993aec1f507d78c9f058853ef44f1afd80bc447d78c92ffb062a06a3adee41c488a7fec605b0c354d0113ef4d10c42968ee1848bf602c84127de8a10616ee1e106813d858e81fe4ec2c7d78c4f04cc5da0d54e32f36b)
(br 67
(br 75
(k 6 9 0x3586b4f3f09816156191819450999ec80b1f039375c02c0e427604c8dae921ac84236bb3a782145330d)
(k 7 14 0x1267fd125bf4cc931926c189a8fb97b80a0648cfde46b0666a5d83f1891878ad77ebc10bdc82e349cd9f8980343ccf20e193f11dc14bb830659df47c40647edf4028cbb823790636a322d75cc6267eff21f48b720c666267d114ae33760785eefa10999a9f793e0704c077d1f1026a51d826ae211f1330263dec3027821895c1a32467e1144cfa00e42572f70c6ae3e20a8fa9988a5719bb69))
(br 47
(k 6 10 0x330acaf12e9431aa86901a501e9676660b723e80f5712c8de5dc6b3e813cfd721423792144c66c60429dbd8b42c4d5cfc85bb)
(br 137
(k 5 9 0xdc66a66020c8011f69a99a7888028d48e7c059a814ccec0549)
(br 167
(k 7 11 0x1883928474cc4433dd022f6160094222d63688a3207a1435b686434837de30fc7b89619e080faaf9b6a29821769f9a8dbb60626a6630c16deda05444626b83e041c2ac98496f1f519bb691b44195cd46d633336c6a0698d1466bc18c323ff9b1564ddc205ac1a632bc99f85da636d79)
(k 7 10 0x3205b388a189a999ac7d098326d1ab5819230fa6a0fcd605ac34bb46e899ac02c98c8261ab583ea2ac98c9768af195f3d708a01677260b720fa8aa3393771068269350f06787cd805af986b697b8cf9b03ec02dadee1f5033b68f78f8892332f712401a48f78fa8c8793b338bfa66026774da487e62326d1ef938ef))))))
(br 69
(br 175
(k 8 12 0x33a98571f0423e1d2fb890376e658d6071214d1c6b1b2f305317034f9f809ba2bc4806610d8669e03360ba461a530bcd5c0aabd58170fdd0198abf7db84fcb7393e3b823b0127c1fc4e089b620ce1e724d034099fb19198815635d91c26ccc5455231543ddc7c47c9c138f942056dccc465ba98089b0d0272f3931acaa33b7630836ea6deda1397536138a6278939f9b47c4539305)
(br 165
(k 7 12 0x11396731b3c66f7eb2064c2051e25041ec2712ae67b1033354d8f8c20799a14410ae33359315ec41c6cb789ccbe2407d83810e583dc8cd6de1082c9a3985a3d6723dd88f939d89b0fa46179b580fd904999ab7c593e19c4827dbb7b68821f070a14fb715e9aa1898504635be889a130c3e2375c491998f8fa336f351d)
(br 135
(k 7 12 0x514e7c03616f606c2cb47cec0cd266adf160e63e07e4cec39c48eab805da8f1293dd1d26c0485a08479bdd1f53070366a35dcc461f97b44e72299bac14ce4bcc660185c167ede20182a16e65ee9de14cbcc67b608c0c1185bd805c19c968662335b745741175501)
(br 185
(k 7 10 0x39396e1aadc0e4d9ae63b76f8b012165b8985b8584998d819cbb4bce4c632e806dc9db4072c407938b2143a0ae2a0e1c8bd4be210be30135785b1891c43a07e7ce204cbcc6a0f260f81ec403c2aae1a3181a2a0f33085624f85e1f0b0d23e3271f1)
(k 7 12 0x5e00a2c055fd7d165b9545e6027da02afebe5b9545e603c6da00ae80200805b9dbcfb62db4bb021798aeee2d54c2b0f472ddb65f02a5da1a6d893090d770672ed0d0669ec6154244584998d82f0d534ff0aa6650a780a1a06bb80d7f01504b499a7a7ff182a0ab194c150d0fb6d03a0e0daaad627d545e60553015d11)))))
(br 53
(k 8 12 0x114451c11dc4fac021f149195d88a20d541d4700e9f47010391147114ee7fd490067d1d45988c9382e228592462360cd247f2f0327f50e83a1e66204cfc66270ca483dd95e0d0329aa1331bc6300c650c0c839bc74c461b7806016304c004bac3df968a00c04cc65241183c57ec348175e5d60207880c0200a48bb027ed6daa607cc44ba10b123e2068d9d84e1b07eae0655dcc720c91975847afab492b)
(br 89
(k 7 10 0x52d48d8373603effaab52a48923ea4e1a85f4b124d80391a480e764e09b07c9e4c7d4ec5d9767eae3926c079cdc49c8d24bac06c9d84d4bdc0f376ac19376ae3bc191f33043fdd892ac2ba3805a577894b00e8589bb1f1)
(br 93
(k 8 12 0xa90b10976979847368fb8ae34996b51799f8919f849389851e249c2736a5c973697981799f89768ff24f1835a8636b2954ee4fc119798032f91d282a594a0bce0d1c057708db42301696e66c00e3eeba4e0eec246059ccd82f335864bb3601d749c1b4d89db4bacbdc14cbcc040a190c602d570420aac9865de6c0ccd9742480be33b2f32e9f9385e6194282609d745e646299c85e65d4f07bb0c71de01a5da4e31a7860ad57b50a0f93976c9979974199b6d1f1)
(br 45
(k 8 13 0x5e428cc9c2493bfe806a3c9c9e1029eda021880d247c4927bf84b5dc484d1707cc4850685939df186a4b5d80e17693b57b41f6bfc28472ed0058d3c0057b47d4db471026923e03e16661a899d93c99763185da0fb1a7b683e02c7c57073b27b10fc1f4fd07121f3350fa18d2464fc60a6d5408dfad3619497d771f4d4490026124cd8c80e97d80584d400c04fac002c246a6d9075d4727dd)
(k 6 9 0x6b88e1ef1a49da6a5da0bb63c46c0711cd6242e83634b09760cd403c9893bb760246db66c22b5c2387be4cbb5b426cfdb67fe931b4b)))))))))
(br 229
(br 37
(br 65
(br 125
(k 5 7 0x7eae260bfe4e5214c2dd852285646b25851b0133b8f880e963a1b05)
(br 13
(k 8 12 0x152c2788819d143ee2cdc6213c065de92323e92e36278dc621089e1e64149197700aa482898398fb62cdc62338bb41a054cc46c6084b55d2464fc2331b74198986c2d2e15d64770a248b24957191043e8ccb415c91af92497f75ef09e3a311d93f92064752684f60f7603a1a1f61f0923a9ea1bc0e3a1f4f00e1bc59f681d0709e1a036f14223631f492ef09e22370f10670cf3de3dedf160f93e074f51d3b6d)
(br 253
(br 209
(k 6 11 0x591480cc59f6b8cdc0d03842378b053c325e2c7ac250fa789b8b37cb0b2e3691282fbcbaf034922c522c8193ed8b377f3016abac8d8a40c9b8523f028290ebbf50b8b3b)
(br 41
(k 7 11 0xa47ad1604f29e713d161eb1d3ed718881d0f581d1936c59f6b8cdc32dcc7dc611e29208f93e3d4742c8f9a41f1b1eb09ee2038e8133f3b8df265a7b6b7c5a480b2922c46b22c8f80497f9c0d072919c0866cdc163316de10a5a16590de3ea5fd064bee2c0d071d3b)
(k 7 11 0x22c6e07d65166200e3a1f60759423a5f60da1e6a67101c747c3e6924587159459888b1911e0f307597d87e3d43e6920769c8b02c746425d5d643a1f1b3bab0a43a00edae218b7c58c91d149166e1ba0b291f3105411b6b747ce729006de32931ea1f34f)))
(k 8 12 0x37e318ac8361f34900596c28e9d83898ac8316f8b0f983c4cc148f58368f59f683e07e31106f90ff1ac85707484fb62cdc370d83403a75833c606e7074038bfa323a0662874de2c088d80b163d69201e2368679c2c0e521adb4320642c341f851d17a2214858d833b7b680d19dbe4926e2fe99c2c662cecbbc064bec411f491883c40ec5a3d41e203c62c05c28e9dd583e8b0a4671106524740ff1878a78e31f69b8072c81c9b82cfc5777198b01d3e09c58670b19293b1ef1f1))))
(br 81
(k 8 12 0x13c072e81d0702a3e090752c3d69eda2207c0ff18788421eb296d37027150d27f60f787991ac89f0f10cc741d842b0652eb24bbf912dd01f67f34b2758dd27368f5975949882c968e87cc0707cc3a5abe20b3123a3e20a42d3e2c9681c3e23de038340d8521416e703948371106d0a163ea17f4a43e6da0e8a40b24e5a160f888fa838c2c7cb40edabe25de1887c0387be349858f9381602c3c43f26028c948148f5af444214b4428fa89dec7cd706a14a42c8ed07b84252c9071d2eb3b)
(br 89
(k 7 10 0x4bab92e0367eaf0b7606cef826e87cc8202705bb766e92aa81f10f0986c7ec0ab48378397ba385ee6e85ee9fafe22baff898460ef155c64192955c6cfe6c150c88e578c918453ef00b3f2f74718c4c17983c4315fb1f1b0927e0519570b28e19dd27)
(br 101
(br 75
(k 7 10 0x2900ce27193ec7c52923f8932eb291eb09f373094807cf2dbe7c31b78185210a983a48f78290f7c9ac403067c50fb373083d6153587cc031cd3cbbc1eb01a6f8a9f692df160547c361f304226cdc7f0b2ef4fd6f01f32ef09cbac7c071fc151f0b1ef933b)
(k 7 12 0x1d984fc49308d80577214ba0a6dda10a88d2411c99d829fa58921eb1d8610b4f892b23de074bdd8ba052e2098947d776f8b0deb12eb278949f607c0cbbf9c0a46d7661bb8fa9160d8167cceebb7fd1f41312cf98f88f7a48028f897fc4a261b3b27))
(k 7 11 0x349125dc152c0f7a48920a1f1f4320529270611f8e580d24672084b456335c583611964228d859388222b1b69481ef092c66b6f19e4db41c27888dc2711db404f6f45036d2ef4919c45bf98a52cc464270ffa278a4c52449bb19ddb7)))))
(br 101
(k 6 9 0x308c2522e9856403eca4dcc23de308f582caf80b592d0143e0e039492605a2a3d858ff197593805f1b68bdc6d791f33b)
(br 65
(br 185
(k 6 9 0x32198f58338b4b5f1064028ec48323e619c4a039f83ee2c3e756f217b9e403e5deda4e3a1f680b592fb0161e21d0706e7f113038ce16df161f34fd)
(br 165
(k 6 8 0xe31ad3ca61a40d0f36fd12e1e7120fa9ac897710f789707d8329e961af244f0f31eb6f8b06b29d65bf49c1f37e98b3d60f8f58fd53c1eba529)
(br 160
(k 7 10 0x32d1e0672cf605c781816428a8887b0d0da3e221ecfac0c7439294a54f0b4f948236eb02a9ebe32709c2e86a99fd8f22729976ac81099dbc5205b2f141bc5bc64743ec0c8bb41f90b69fb47d432d7c44c368987e329fa531eb3ed8b)
(k 8 12 0xb4fe8413d4cfb44fe31eb0be5513cfc2c840a7a13fb59c907359a12d030078899e42c679f290beca6b202a03b42e4c3c417e4dec2a6b1d0714d6403c2c0b2d33aff80af253ab4a388a57129032a607c1f60593ae955ca79c01838851497689c01d08167f62ed535914b2619066f679e34f0f114b0a272983903649ec1c0caa8058ff1876873923390a121f581c3eded3c07ad4c6a4f3ed09e1e34a523a13d74051c4523d67da08a9ef6290fb8b11))))
(br 81
(k 7 12 0x41814bb01526aa01e3e3e3063ee1ac2a3e1eb02b4c489c2794d2c0d5640ec20f8988351f13b2714cdd0ee4c3ea4f3d6bf614d2c0f103e25d642a78d4a403ae98402bc9d8e85e055389035071a4f2b2c201f7ff210f5949886a15bc9d939fd8534b06ac201de4527620c0fb88a5bf4d52e63120a42b1aacb0962590d4a4c42b0d712351f13b270f313c01b5a985311e31d8a6ba356d)
(br 89
(k 7 11 0x621ab1177a583706232052eb031251902d5a58dd0ccd831850283185ab064bbd2e7e62c3e608e3743cc4cfc23eeaacd84501605879899fab87aeec0d1280b72115dc0291a96e43cc5529414bb52e24b10fc543203cc3e6265892d1c31578c8aa3f792303218d2d3f401c7cfde4ecb10a98e955ca5164968e19dd27)
(br 93
(k 7 12 0x224fda25e247c0742b383b52aa8893b3f0ec648b97076a589054b1540a30805838f83f0b5498eacec05a5890b95518cfd2edc039fd8d61e60ec1dfb40548cfd2d749c49c77896ba14dfc119b9ad3c8b0453d9edc458aa9e22370cf161f33b2ef6d)
(k 7 12 0xa4b03531590329e3a1f586253164e03e9483d6678b31192704f3119bb014988c93846453e89c0e18978148f592cc466ec0bc01daa3dbd8c0fb006fe62329601622370a4c5546b3f671fc5e1fc0c0c71e629f16de18863968b291eb6d53b7)))))))
(br 65
(br 175
(br 41
(k 8 13 0xcc054b00180998eb68149bb179c3de0dc049e3a3202682028fec65b46d1a47f632138da2832ce0da87ce0a50c7bebe4369f7819030d0328a0fb6a69ff9c2278f89e2794f38070dd64a47bc5d8c81f336d0328a07ccdb5fbc050c81f336d3fb1d3f15f5063a10d94f0c6f10063b4a23014dc3c23376843315131fb014e5b88f7853ce8b00d1f331d3903cbd14ccb45128be181d0eb01d458ca28b8183e4f1ecb26e030d6f)
(k 7 11 0x388de1e60798f8f581901f6e7c2de07db8c58da293893f9c07583902075c797d93c039ca7dc4071cc1d73e523de0660f2604cfb762b8d9381b450509f0d330370d331500d1f27c04cd8db40fb3793dd5e1a4031f50fb009988b01b7a78c8e83235c4c050f2300a450f1bc4d5cac36b7805331d1f3))
(br 160
(k 7 12 0xa91f31935c452308c7cc0cab8a8194f008058b1f304a5333a288ce5542c35ca68a72110674539116422a1626155dc552500bb34e338ae021647c9c671902a2878215fd0de9622ca47ac4203e2d9ce445908ab582b85d484582b687dec1a706f330069c2ddc8c770de1d60ed1147dc0c8b0503a9e07dc5b3eb86600216460a00ab8a8078bd80d3c1d18dfccc41d8b210d)
(br 190
(br 165
(k 6 9 0x27c5b9c3de149bc74434b8da3d60650c061eb1f721424378a53d2e960f781a45dfb8ffc136b14c290d3971677f3)
(k 8 12 0x148191f7030f5852070909e0605dd1ce0201c9e1e21f6a189e013ff5f5014058684d38121eb393307ac46018686f8b07ac040e662287ccbfa06e9d34030486a7d48ce36a180e0f7b6bf68020ea783a53a1d587bcfb40ed58a70ea1a7f180245d593c3df1ea13d0ca10300e1a4f210f11c4436f01eb133f02786a184d39f680f5899f84f2109eda134fc65ded62153c0da18081bb36e21dcf2507a5))
(br 165
(k 6 10 0x9e59148196f0f742108def61b0a23c3dc07da58bd419677b0739ca474711be2c52839bc748b16e6d6f0de1b0a2b99c1c75ec00d1ef9771431be2c279b5bc2286c28e8768e74f297f3)
(k 8 12 0x3d65de4f076867d70ba9667251713c9f291ba4a14828ac1c42a783d6030cc451b0b0102b9e0a8283e2d281e203c4050c0063c3c40052e3c5da5ab87ac742ae153c4f067c6a51d01430f70b20fb4753e152e07881f63a0e0e9640e05a78fbd8453303c43e13e150c240aa9e9a2e459ce3e0fa185ab83a6d00fa7d4f39fd833196e8bde16058772cdd2545030b3ce1f07d0c851d1eb0ed07c0a1eb0253c0f1a52911)))))
(br 69
(br 123
(k 5 8 0x1b416342108aa78788a1084553c62bda041c76940170fb7fb891d31)
(br 91
(k 6 12 0x461516402c7d8a3a11075841c0e9b80bd857150ed1643e0f5808671d0781117361bae8da5de2b49)
(k 8 12 0x49092e86e0740d162ef496709f1d0f8a489218d266c018bbd259db47ca500f1a5309fa9f05b206133253f1187666c2ea59ce92158f5826538783d6e1539fd8491d4f5c16c9382347027b1cd9984b6808560163e0aa7878866248cd7bc33c51da522c01448eb08c4248f78388ab76943c5173618e6cba0e8bbc62ceda1855c52abbf685ef62d28f8b1892ea58388758bbc7bc03ee31e1e4f8ce84a127d7bc5fd6f571d492707)))
(br 81
(k 8 14 0x1129e1e24480589071d0026e198889e0d01da40dc749e021a6041f8c738dc46023e65de0087bc024fb41fe34f432f30bd42bdad3d0c0093c3c40712c6b03011d004a629b5d3d0f8c210fbb76d00d0712c0684a1885ae0401b021e2437f91aca75e221081e0a6eba00d64019b808065d61b86c6603d587c45d61e202d7a035902eb8f0b046f60ed030105d64633071d17a1181ac8ba0e3dec225e242249e0e974314cf992e25cbd4974b1d13ca4191576e8997434fb31)
(br 89
(k 6 10 0x9742dd811b080f6c981fba534a1e20f94ade24b88ae36860675d0aa92bc5cd81f1b0472ba4b783ee2c06c046fd07a50f1019dd11b0857098928e5ee1ba51d27)
(br 101
(k 8 12 0x124490d1853ed27e1f8693f611b014efad24c20a5d3f08e0aee960687cde24f38c24fa48f7a5eec026364b3b8531efbb1f5029591ef1f149270041f7f0e24f1f04fe31f13c92defe24811493ff5894816610c56b4fe305fd33111ac2cffc079c4f82ebcb6f4902c499f291ef1c66f9b03ea62fb88a64c2901006a635cdca524408f805888810ede31f5f900a7a180f59f68a64c9b184040fb24a784b0fb73a3d4bac3fb086b17492ef6f8b6d)
(k 8 13 0x3f03a77054b07d2903a3864193e8327d771b28a8e0a4e1b28e0a47d673104f25238fa9f66292324e12c1c279889e2ef4919bb0c64518cce2c4908ac6063580b7f03b53c66c7167e202d04d61243d626a5a2b1b48128251cfd76528d822a3ae892364e0d2de09a4d55045507ac34b7a5a2b1b6949763584f1099cfc58c0933c9b6838eebb0fa867275d9886709463cb3f134aa886490fa8379b4a18d22ef494712449294b456d1953b7)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x22000300080000000000000000000000000000, 0x802140400008210080000000000000000000000000) :=
  (br 97
(br 177
(br 173
(br 119
(k 6 9 0xb87a9d4fe1ac5cebca17c4ffc32268dc65b293545bca41f1c40ef07aa587e5bc389fa83a877996a2e2df1a1fa828a2759795)
(br 191
(k 6 10 0x265d4a2177ed14499174eb0f6a203d5048403d5bbd045c1c3f52ecb8ba4b0a2172ea5a758025d976f05c558ba7584bdf3f51562e03d6fdbbc1048481173ff3f5078d)
(k 8 13 0x54688605064a5b7a8ca8de43102174b218083ae92a17c3ed8d05dbc1d743ec4acb80f5bf19ebf414acbae8373558ac77f14fb18eea638b84b6f10c16d3bcbbd2d077cfd46ef27d832c7086a3be7eb2a3a8052b2e63897be3783b420d58bd05dbad7c5bf253ec419052cdb02e1eadee17bc19925d05c3d506fdbbc1e35c4752045c2758bae35bc09f71b8b023597d444687a908398a6f0be2e17e645f13758d97e5)))
(br 93
(br 151
(br 83
(k 6 9 0xf95597880e0fd3ec3e624448bc6d40f9175f11d42a1322e2b723585494154d09a060bef323f1517096f07f34b6f95)
(br 77
(k 7 10 0x358643d404adf9f3689150890f5b50ffc176f0fe557dc3f0903f21f60fccaa6c64270d6dedee0fca253f40fcb783f32adfa17882e5a8f6c49ffbffa788179b0543da3f2255bf4150f6824ffcbc60c03264dc15172642a3da0ad484b9508a4e179b19c5)
(k 7 11 0x275ff0fc80f90f501f21ea5f613ec4cd1cf7c7c817acccf7e292fce07a8da0ba78b14057c4ffc38af8aac437ff0e2be38b2b12254de06099324a6e6f70e27fe01945990651cdc0f503cd2700fbe705ffdf17bf3b788a095f1430867fe01ef56e7436f15133920579f2c456b19179b)))
(k 6 11 0x13edbc6307082d220ed863895f80426505562ede02a750ef0283d504bf449fcaa5bf805931121f671951b))
(br 83
(br 29
(br 75
(k 6 8 0x1261838040423e0f1afe049f43a91cbb091a0b8a815175f72fc0621268547b411846dee061f8e7438d170991)
(br 105
(k 6 8 0x10041c171720f1afe0eb332ece08ef42336e64dc18e66347f050823b2eea03e4fe7ea011761)
(br 78
(k 7 10 0x138be313221f225d745d1ca9f713220e1036a175ed08412d207cb94424ec23381ba1b0c015d45c7b6443e402ae8175f1026ae441c0baf8a5c04c89f815471bc751f99df17a17098d02415857ac04b381405013827f22339385c8b8497889a394deebe21098d5ff)
(k 7 10 0x4a9f8093f4ed0050f902ebe202d583c88b9175a8be7ec2bd64881c0bcc83e42c2084fbc17697f1bec29da46aff8079902aacce05c3e40efebd6fa338ce0545c6f221f2015741c5f71b96a3da156125c44c887c8455d226441cbdc0ba7daac010707e05075d017910f9671d40307982a2f2201614ed47))))
(br 61
(k 8 12 0x34827d80b780d8480c6f289631135527518817090169007ad0f6a5dcbf815569b437263f84147568faf582a4d6f0f646151d536bc09a5eede326657aeb6a40a8b9727e2e5bed47b5841b07f6f735b68dee36122688413442779a3f543015ab430105dfd7ac0385f907433fe6ca847610a3696f709a7fad612f708ec29da0a817690907e1f50ad48a20308f462e135a0242a7e3da96118549a0184fba317096d6f91)
(br 77
(k 6 9 0x936111e453b4da3941c1f8c622d6b7b87d5be452c1bd85220c5844b36c88ea7883798b08da368ec88486d12cda7e3222a5de3081c04cbc99232a0a95a4a1848e7e9a2e80ef4b91096f2f7)
(k 8 13 0x7e536cbafe5ee46af582bb5841c099700b9f8aa6839c5c552c2425b7cac897b8472ffb1c364e0132204cb9f4bd4971f6d03f910dafd86f613f9327f7eb411329e24c84b18997f0373f1e50dc052a0125ee8edf222a965de01b89012d6bff223a0fa5ff36977b081145c25ae45bd2a5fe25c004a27e992ef02a5bf80a04cbb38970f91bc1c02bf81eac03cc8eb2e3ec218c216b016243e46318d2dbc05c252c6d0dbff396a01474d615170543daa91525ffad093fab915eb4fd))))
(br 73
(br 223
(br 166
(k 7 12 0x6703ee35d43e40a9fa8153f57518bf807d8759fe0407ab0e35ac1c07a8759bc0fd168ff920486cc96f31fc68230eb1981028d18b60409ea7ea86bd6619fb0eb6b11b1e03ed3d45d3eb0eb192234b1bd0dfc540f911a127508c0f546e490b585a09f67d7024ffc9ad19c23751f5ce42321f97ac3268e660c4caef38a8ec881b0a2b71202ae8755b8d810c88d096b17264ad8ba1fc68487b8e58d031501)
(k 7 11 0x1443a91873c16490c881811caa8de97a11a88030f523e44841c65518ea3fa0540d7a32a884881c0ba91b78ea64ca8f60e54807322897b2a9a1685b1f20b63e57adce4083e585d53bc29197244d1370465144a53dafee3a92968ea07987f40c733296c0b78075877cc9340395265442450cfe026021de5119c0722fee5aea1869a7595bda33f))
(br 203
(k 7 11 0x1c0a3469d72afe0845a1ad3acde54990c94eb41210713ac0407e50b4085c53ac7ea0eff1a3a97a5265807a87691ba886559c077ba9861d5ac2b461b9d5bdbcc7b0a8c737077a5dd4fc7536ca328d3acdeea0498cc8eb2e074161)
(br 213
(br 151
(br 166
(k 7 9 0x26624bd4963a1cadeabee61a643d4a29fe13d44f57f513d4812fb5f17108d1d4f5e50123adede213d5c47d603adc427784474fadfd45d13d6341759f591a9ea3bca6284b5d1d6fa30cb2dc083f99915c52f886205bac9ee7d64eb0069ebca0a3c9ad036f1d37)
(k 7 10 0x3993ec3b966e09dfca421f587d64f73ed03a861ce653ddbc4084446a7aa18ef29bd187d61bb886fca1fd5c41d1084f51d37e5a312c16f2cdc4d03676f2700ce63d9b815205d4ddbc750de1de7b030fac7da3781d6f43264faf04812f8a9431de537a33f06f11d728eade061973221197327dae2021034f5264fb47794518e61d25996f370ed))
(k 5 8 0xd60dc68b80991837323a6f2e05dbc4c9945e5dfc3112ec2099670f5cb5f3729))
(br 233
(br 166
(br 195
(k 6 11 0xfa5f0c20f6c8c4823e4402a306618124476b4729bcbd40bf60d8b2248b0df89923c89859dac085df1c364691adde6f6141)
(k 7 12 0x1ec6ad193ac0bd68c036f17f59101051d697a9924b61011038a612e800a0d8a3a64c0d685da3228aa5c8b7863bf8b7882106363d3ac20b78838fa2f891ede3a8ed683a2f9265d5ac0758a9d61ee751591710c230b7ba80148ad82aea5d60081d9116c063e44cc8e280aadb7b09b91a0220881804763e440b7e285f1d01d6fb61b75af984f51d0f783910741d6b46cb8156f61a3e5))
(br 148
(k 5 7 0x74076f1743ec0841d7463886549923c841e35c4084a4750f9bd0750f9993761)
(br 76
(k 6 11 0x7b16a89ca95007cbde183be647d30a6c8818954dbd0521d0645b81c5990c59199153709937e52443e4128768e25a378f93e84c9b80e4714e50b699370f96175)
(br 67
(k 7 11 0xfb03e819f5c88e81ec0d7c6443e40431a1f20e37e525c07993ff86f8a4897ae2fa03948768618d1d5332e729ffc72818df14e56191a3122b651a688d5b26c7c84c9b932eb721326e2348c0e456c074dc53e8a426de82a23e445f7cb9937003525b75616f)
(k 7 11 0x4d00e5403750eae37a28cf64cc7c8981ea9925628f6526e7288d912f86f11bc88ec7c81f23a91c182343e6440ce2fa1b9480f5291cb227ff3960cc20639644ffe3a9cb22c22e8ce1ea526f46052ce61bd07f41516dd48c0c8f05b4cc8c7c7c8a4752648d8f9161376f6f3)))))
(br 148
(k 5 11 0xe2e87d8998d08655c401ea7ea0f1a03ec0134ba34eb931ff9fa83aebf82e8f0c664312161)
(br 76
(k 7 10 0x5b3728c37992db28062a0544b46264ca0307fabe5f34612055bed8eb62e2d89195a91bbc31630ccc82e99018abd92a25574fb45f4a89565006be48cad1df68f65e8bb2b467dadf64ae397a9507b4beeff29bc34d)
(br 67
(k 6 9 0x3a44713f68bec3a0380f95eb037c5676f913f56fd03a3ea39645fb497264b637bff8ad3f55eb62c8b39ff92e07064ffe0bee3d844dc591bf)
(k 8 11 0x568c4888e5491157b2f40300e8ccb2a9a6181d22048fe05610389a7f2fc897c80e28d7e440cf602b1d6b64c8c2120aad8be1d2f900f9095f0e81d18be17e44062a9a7b6fb1704c9bb387a8063d9bc892a910421f60eba2040c915b0dc3100c6f231e1bb29fd8bd5f70fea6b792e710477b86148437a03021135d070f50846f3f683ec0c37c78e6ffe5eb25d84de468c378a3915f0e819ecc33081c15055fc4d5f910f7176f3))))))))
(br 63
(br 203
(k 7 10 0x378640672c7ea4ca759b86fdf46f28084d1bf2d9c20c48b5fc0fd6359c2d7f5105a9d6378753f8d67071a32096bf877ca8c63aa0836e357e826e0dd1ade413199610827f72a881683d635048421041214eb7f9507)
(br 223
(br 166
(k 7 12 0x7518c6bf8090b4bf1bd74128dc91dad01eace9b08e34640798b592de3f9f58214ff54b5419114f50138647e4b7888c56442e86407d80c3acff1b02012ba767f41070a98917ad742dc18092f9658d812344a0ddc8c822356e45d46848d55f3168456c3dc6f03150a24cdc87588d450db5f317eccaead85c8d977a6d1a2d9bec8d3ef5d094101)
(br 148
(k 5 8 0xb5d440a6e6412620228ca84602576640f52107)
(br 94
(k 6 10 0x42750f50426332188753f07a96875630b4378ec09fd57cd1e0b636b40e440fe7d722235741c5d4680c085a174fc7f8d659551)
(k 8 11 0xa21d48c4093bc7486440d7a01ea43022357ac2183950719546329d48c0f51fd1d41f78996c8d095104d07513aedc0b7848c4a7e87195204952f93f501c1540922f72a9fa5de329024887bb7b90207b97c8edbf4185ee453f6fc01cc934014abaa778ca1d43be75921945404b7589a26e0af68a2feedfe3a92968a275018ca5b02de1021df324d00e54995115281032a4489fd80704b5d401ea9a526595bda33f))))
(br 213
(k 7 14 0x7f06f317f0c4a5845d394ff1a5183a6e0e8b85de06f3193f7678acd80e8b8ddbcd9f1ae202e7ee2ef1de50c42efe9ea146d4061713bdcc042fea3a060e8bd180bafa18ba4fd3fa8bbd9e3a6e7d60ee640617b8be7ee0367a7a9fc0318d6c031fc5c263447597b80c0b82e378111aad1d036f33f7017158f10befe63b9eba46a645b75676f91)
(br 187
(k 4 4 0x108386795bd014156f37)
(br 135
(k 5 7 0x3780bc6b783837d8c12df1a021237e5d64885e8c6f37e5)
(br 151
(k 8 13 0x11cdc0a8b846a7ab88fac5b3f8b79bb798736f030d51bb7c6809ca006673f4fd6f073036fbf1bf7c13ca8e537015a3171bcddfc5bcc0a03aea6e23cea2a2e0218dbc0d9fb89de569f589adf7e3a071f29e20846f030551a2ede23785b8d170813f13425bc379fb8e81d1c184d510eb465a0fac742305b813efb51fb78181dad28d1281008a8b9321f583da7e2f60f68d5a399b911ada2fc6754948d27e91a0aa7e9778fdc8ddf5b37c5)
(k 6 11 0x7eede5ea0fb02d9fc68778eaa2e202eb6de0507d82677c754f1629b82f94eb178d7106f1bca02318211908655bdc37a87b8be60c17c502ede0fb02e83814ab8ae8a22eb02ede8da5e507)))))))
(k 7 13 0x380effec518c0aa568c1da9e22fe8c1db8a0c404210741710ab41077f0e32ace0ea7e3aa0877823625dcdbbf3706e7e4131991b73275976109937011357a209083842109b8425a1083ca92e07e50b420ed83d41dfc0649ca43a8768324f2ace4b9b420877863323acbdf821bd133b66e0de64c497758d612f71f))))))
(br 172
(br 148
(br 114
(br 136
(k 6 9 0x1fc0f7c0976803ca8f7c183f8487e54622a01f542f670bc090743171aa0e235c4335fe041e5411bb6cec20f85c1cc4e4355962e39de838ce620447fafe672f65)
(k 7 13 0xcbb63f1ff2c085fe34c2fa1091a178db38076f0bc36cbe0c447f07ab05170053b1c4fce5400ebad43ab650103e2191a1356fe0ea202b5a6adce42677f084ce3ec20445c096385686a2021be12964089846b8a59e5943eb235c4465412a964097be68f956055d234f23c846db8ff6542e0481fad2429756468fbf82b21610739))
(br 134
(k 4 8 0x629539ad00288ca9c83bc1ea26c3)
(br 146
(k 7 12 0x18cfd1b8e0071d44bf433db86467c77d0c41b9501165830376a06f540165832fd06687e85a9fc8fbb8bf8d9f7a88480e19cc72c01d60f743ab171ccfe3f9083867291fc1cc403afc855bf838487084bf97ecab28271871ed483206d481184012fd830fdaf0fe00b8c0821c197f8fe70c1c0ae8815f3690951ad0c704a88083e20425445d0ca12fe420e2e80f83c6b8865097f9513)
(k 7 11 0x6163865072114407a8c90da8ca003f5a6aeb5fc1d444ba1802978b6d0c040380f575aba021dbefcb8d83ba19781cdb018d71061d6a197b3833b48fc0b5a2048137aaedc8369ad510436506edc3ef2e0f56b7f1709))))
(br 166
(br 151
(k 8 13 0x7d66fe7046ac178d62fb0ed598bf86f1fcfc6abf200d2c2d8a8396f1d03ade9fa3f96c7f7f73f2ff0396f0555a7d63b6f56024b6d60e16cab38daab433026b0fe22c30bee5b1ef4d152f4309f607e8be47d756060facbc2f90fedab8a2d82b721ba3072063b5686025180e3de0f786b212592e7379715f132c072b4bf2866a0480f1e1fd7e50de4390728613cede085e4964ab0c3cc04b582b860aa6a182a12ad464442db5842739507ab3b)
(br 191
(k 7 11 0x2d71c3f5b194e907ad2f80f509056fab6d617842c702b08a82206b093fd10d583ca861652f8430d9798454090432f6a3f6b2fb0bc03b9806b419df56c0f5096b01ea5e2a17cab8811011d)
(k 8 13 0x5ea195bdc4ec2d45f29616dae76ac219d33d671ad1c401d696eac2ff38807aa59dd5f4caae9d28d35b08380a11a7ee865d611afde220b65fa0284f180a7d625d3dd0c0c744fb0070fac0c5eb5a5b9eb06c860140cfac0152c36065ea3b56ba25eb40677c430398e5fe16f6d2ee6ac7e71a11a97ab1118e09ab6511a12a236e247801b7ce872be2f200673d29f6c202044ec46c09ac0515430d72e05b430ef15004810aa19f89a0f54bdac6b880097f73f0fd6d6ae04096b43672f)))
(br 94
(br 211
(k 7 10 0x258fcd440e1f9ca92a8d15aa2954b7f0955b8d0965ea03c69c83d52eba03e3f351290fce559c03206ea07b4d49662722691a63b18f23272a2c2043753349de193903010ad75436583f75513b007d8d0c0ce41c0fa69ce06343ad351f393191)
(br 202
(k 7 12 0x75950b60f1a00a74010d4fb53af628d580aa1e5978ea515f8cb4d288482f4d6703a9a067f2203807950300f2aa201d849528bf8154ab7f8020707b5ef34033dce80e03ab91df12a01e540c9a5fa2554403ca81d69021f9caadc69c84aa89c9d4513590cb851cb06b911ed030f5)
(br 238
(br 131
(k 5 6 0xf6ca9020f6caa89c8392885ecb8eea328075f5121)
(br 116
(k 5 8 0x40e447b53f421085f4fd41ed085f43dc0073b2248af90809953951)
(br 96
(k 6 9 0x10d69ad2a038bc03dbbfc689d71085fc6c35611d41d2348db74317e3e0c35254311db721912dc3f3272dc5f1a3567)
(k 8 11 0x12a205956c4e80ba9341fdac9a5b07008eb2b1a0a3562f190636b21268481fbcb18d456c4aa88a2b61500abfca0f0c4084d68f7a6806ea7f224a851019d0c495517f19b2a5d308384098a6b2cad03911029d4ab388117e9397b5840a98895adb90b72b6efe086629a0246c440f6d6e580e477c0046c65c72fd16f8e260bf53495650040c3fcaa8d680bf4c6b4a30219a0e963f3955b8d39))))
(k 8 13 0x5b2693aea16c1d2b1a0a236122ad2c6417e58d6a2b616c2425adb38ea067f2210cb84201c872c3d417a3417b38ca692a4ab987f6b9d217d019955114436146371c4c513186da5c68fe556c952552c955d2e58432f7c8407223da2f8645f957d3905e9a1841c84219707d07019087a8017504c677d953919efa00938726f70049c1cbeaf9c0803909768423f61cc18432789a9e41eab7df3ed0367d35255e40718a758073b5de254629d63a86b5f3213eddb0813f4d2f910ed))))
(br 76
(br 184
(k 5 7 0x9ba8062a19654ea722f41c0f798c88077120546657f0064eb812a4a93eda3912f4d)
(br 202
(k 8 13 0xe00584bd40398d63adc73385e32ca84b889a754a80e5e04a5404a78d6a8bf81d1f024ad14426bef346714424fb401004fb401afc82a3f3a5fe07d3bc1f8fd055527da0aaa735ec150557b4151d42a3a8557b5fff340a849f697c88ca2a65451655b204e491204bd342a328020657a8bab7584aa8b281903409c85697c099534033285e9b522a40c135175061c897a18ae08a94307e740226de8ca1c83ca807ac0a6854a3ee44cbc343152f194724d5103d4ca4e8040c1351757f7)
(br 211
(br 34
(k 6 10 0x30867515b0c20e074c6453419c060795ad0ba67956509143310c23ea30272016d347bccb3943913100e54546732802e70049bc248ada18c2910375)
(br 64
(k 6 8 0x651fd8312f94d0061fa2b574036165390ca9a3392aca7396024e40197c8a8d54e8ec8606ea4a3a9962a659943ef513914491314d81)
(k 8 12 0xc534be42541fab6a203cc1fab606ea1741c024a8c5fd947512a150fd39185945b055340fd329c87b815434d8c28d13c52ebc4610c69e2969fa17c83ffad1fe55957cc0f3006721fa2f91357e31655edab0e42681ba872bd26b2b7fc180197c8a843184040dd494c71fe8cace07e8be4ca756fb0e45ed6a55942a6b50dd40315ab054955eb289aeabde0a21fa7226b28be43756ff0542b4052a06ea4a0a8629a244c42dd68675b83513905796e44ec02a20375816eb)))
(k 6 11 0x1f4b6093117a682d98944e49a7df02065441fe8ca6d48cec70615b01037502432f0cbc910498a1861390315))))
(br 67
(k 7 10 0x5b0769bd9c6f1d8fce5408ba9440409a6da8d6cbdc7e341dc400dd4a20214947d20e545bc1d8454818b63b4eb38073b1c4071f9d210041f9d0ed04201ea1eee27601cd042bf20e8fced183e1c838390301144e2073b6f91)
(br 31
(k 7 12 0x392a4a90f77d2444d74c98fe3eb7809a3935f309a9ee336dc4d6902c9bfb8778723fa109f421055f7ad0fb5200eb4e41cca8ca0321090545f70adf6b5360c71308ea314abf80ef151f41ea9a56832fa72dfe07b43d4fa39aef002072f509a1de3907ab88d64d7f9325)
(k 7 13 0x3d534720493473b6136b44d091d44c3bc3901ea9a4a9cafb839955e9d76dbfc3902a9a395f70724dad098579cd684881d68484cbfc152697877872a91344c392684edaf78ea0e4141eabee0e49b5a3a89877d1818afa681395398301de2a568072a753925)))))))
(br 148
(k 8 12 0x2e131ae205c259d44517505d6751290233f514b8992510e426caea26594dc3150f0ccb1ec65a7784a1a881fed5f4e41c4fe6ac472ea7780f90fbc6eaf6c24445c041fc098d719911c0490dfc06dfc738d09711ff2e676c137507f732fbcc846848275bf84b997de676c1375652f084170105f0c3910abc1735986731309db05c9932c2417849788cb098ddb7f084693a45c040f94b8144786c22678421cb0844c04a880f78bd59612e22e1c2a2cb0921ad5d07)
(br 94
(br 131
(k 6 9 0xb9d4441a83a88a35b020254404a8d685e0bf941e357cad1871b8ec60c6438e07e62ea2c3096b)
(br 126
(k 7 12 0x4f3fe118d7728c317f031810711bf0e58c2e8223fd28c6c0812d3ae05458d6c4708ebe622030816331c44c4e5861b62ed60085b0701c881cd7cd831db6e277af685b3f5009cf6cc60544243f305c1c5e1b309b6ce236acf22f9119)
(k 8 14 0x5b061ad3132e457b43f988c7236e056b4b6318c938620182f503370445c7b0b83f35b81310105c0fcd6e04c41c3f9883203e6213021fc8c0c6deac6a0d9f98bb580807cc60424b72048c3f3171026242d60ea216c5b170b6c35f381110e75a5b630e61b03eb613025f51918d0648d3189103288c97e8246fd7b42127194707fa5fa25ed88d7f703a964ec6b61d4609391a4bdb5b516b450eaf6392df1c089476d6eb6ad0bd5a8d5f0b72b5b6b0ce7e62f197d)))
(br 166
(br 120
(k 7 10 0x3f302a625e0e5bec4e1a84f1bca0bcc5fc1c3f30266451012df7b60fd929883f34cc6f283ad581932a230c265c256dc68d807c8881c5101c44c6ac5efe02037a7af389ee16dbec7bc510897dd5bf988f24fb0161)
(br 134
(k 6 8 0xc4713f8b77f996d97806018475b110ef174145f3192c309470fe62115f79901022ab430bee225e0bc142970c22bef32760fe231a239960f95f7993191)
(br 99
(k 5 8 0x11a5480861ce8087e60108c6f3812f8d7107ea1f2ce612a44d81c1d01ab2ff3c85f74d2f91)
(k 8 16 0x85f44daf09a511b6384839f6d457ec0cf6e5dc9251075d641a65bcf6d3c4229f7845b77d0b731730897e845aeb05f1e6de7b6be608d1401ef6baf6da56c4bf29fcc22590e4428ad922120a0c4bc2d9d544064c1fccc87f3d203cc7f2bac300f2851317f0c5844391006a2bd7f50ff4094b08662c221c89758e94fb31c014bab17b88385598c880476b44887c862e77f1fcbc26d78d2131a0ff40cc931ad5f))))
(br 67
(k 7 12 0xc53a6127404019700fa8de81f2073a0c8080e8f87c98c8818c08fce345f3599643ca18b084eb07b85b8dbd813957e441c008420ee203f280218afcb9d845e838c49d0e81c887680f9bd0cb712443e6f40f9039d1f984c87cba8e26e0230d22a20d72e45cb07e44841e8c0707e60f1a02daec9a7f9ac1f945e94b385f127d809ce62c20080fd196ef41c1f31916f)
(br 184
(k 7 12 0xbd05ecaea01d227f20f903bcfa6a3f30beea5e186641dfce621d7947518b097a1cb1b843b220600c0ebac301c0107e740e443f300ba92230f38fccc5bdc03abeae73a98cc85fbd0397a629a179746231bab28624bba8ea074e57dc2fbcc9bc8818995f73a922e731c36f3)
(k 7 13 0x25c2f5010841d744b81ef70c2f26405d4031cdc35f6c90a20e27b88107008812554d7de093bc0c8c0f839085b01979bc881275144c45bbd0c57abee1c8726232df6f4292468c914ef3258c09de8c291cb1902dc884838c49118dec0a883eadb192232ea461898c3ab0af8fe84c8745262c2728e2ba0c6ea062647cc584040e8085b1f3191376f))))))))
(br 92
(br 177
(br 158
(br 104
(k 7 12 0x2ef8365ff12185220ba20a33f35f6148c68912ff1220ba20f43d9f5f07797e518b51e032ff914f101dec20bfd0c2ff03918d1d037bec70360ba20283bc4082a880a099a975fc0197fc8a7883619102a291d101419ab1aef81df8f1a021fc6c7f0d8085f8f9f0263d0ef610dc378f28c1ed2ff1a81c89589f0ef035832d9115)
(br 105
(k 7 12 0xa83f2ef004fe2d8d0e52eb0f5971300e31b46832e7e60825ff1a1e46ccf2e613f1a87c81d03ec3abf3f3a1e83b4014ba087e615432f621144b68c1da5da308957b07687d874027e01f3463fa7c7403321066454d594670bf1a023957d84a303e63409c6f299c28cf4b55b6f12f8a31fcb619737)
(br 99
(k 6 10 0x6e5df960dc8c3bc0dd46de1de1084d7c3e4050a2e22eb1a6a3571b2a132c3be051bb44ca75b88c25d60287c8d351ab8d0104cd1918181fcb59ece7cb43478bee13872c8421033791)
(br 106
(k 8 12 0x3da5fe1f6011a6c25617f93f5b6208829fad2362646de594088d81b1768889105615b2fc5d2468d3cc6db51ed371f49979232fd8217caca3938306f7c48bc82d2ff1b0bf91790d25fe37469e627cddacd0dda5fe278dfd18d81b2463efcadbcc4bdf89724e34ae0c1a46e352e5fe234ac264ac514ca78d18defa089809cc959be27e4c7e66edbf00cce9937697f8d80661802ba04efe450c0399793f)
(k 6 8 0x54d483130261de37015350ef1ba79e9815350426a3712306269e6108fa0ef1304c3d4835d6fb0ed02ed2fc3d414566e0bd60a561535b5)))))
(br 154
(k 8 13 0x5fb1dbc5a03f371190f54e814dc620232b1acc98b08732d48cc439cc8b51d1ed2d4240f303d419996f51ed469fe274fe57ce60eb230300c7a3c97ac73610672ed46e58237303e7192d47b4de440f51cc51a191c88e6a53296801ae8192ff63b387a81ab985a8c976f3e58866493cdcc0e44de549107d1e00c243e491a3350d6910f901ea09ab174fcc0f51fa3131747d1ee58198d0325fe17f89de5743d4a33d81d607224646827795da507)
(br 134
(k 6 13 0x7f16807cbdc8989467b168ca032cb32c26203d41de5a0778db1b069d31b3d1bed2135f763ccb291e57bd83cfa081bc1c652f55d95030184643c53a22030f51943bc8f9137)
(br 126
(br 156
(k 7 11 0x146033f3d3843bc0044cfcc62826481901c8d182308f241d063c0cc886a0976a7ee612c248cc40163b94c7007943768cb8c68b56d9a8f433221f84c7aba0f0207a92206208827da1fdb070c08d1c883891812098bd80211a03b6008bac01ab5d3f306b0963ed9a61ed5d9f65)
(k 7 12 0x7b411920edd302e9ad188e3c078b9bd8639fd9cf921d608c09354fb376e5af99655808362b2e836bee1a84e9b2a0cf82043e645ec5d1fdcc0ed6f5650baca118cb7700b2cf83f875b2c8c0995865958504c41ee547b17dcd6470c0483d938c918190eb3f910ef03))
(br 118
(k 7 10 0x48bd8f4049ee44640f63e7d0420cacbaf65f803df89ae8039100f7ebaf27a36e349103d52de4696d96a7b65c89a848075d0a59c670380e446544653d83389cb83d57dc3cdf9e8917b061270ef0028e1ea0ce5fe4b8d91cb1937)
(br 114
(k 7 10 0x6e41091a30774cdc07413f9031d351122189ee99b90604511cd2e1f99e8ba3da6f6a2d4d35a9ea88189549e5c48a281289b7a8d7848a79e997e5fb78bb5bcc06cbbf6ed4f4de3c4fa09ce0767c533a30826613d1871cd333802ba3db2e6e10d0420a1968264e16ade3daba0967eaf43db5165)
(k 6 11 0xfe5eb465a3f98e18fe3109fe2eea97e84e7d040415f52ff3c968711b2e9f9ca807e6fe3a6d2db1b03706055d0136c6702aecfa882eca9a63cc7cfdf836ce2e5b65fa1ed050613f301c737)))))))
(br 134
(br 151
(k 6 8 0x84b61ede10843cc07b424c41c9881ed1f0721cb03fe5187d932a720bee277e0537110763e32c24a319612e651d7a1978097331c3)
(br 159
(k 6 9 0x638ff83bd941bb43ae744404675bb44ea8c3ff120ff97fe4ba80f5a41e6279608f69133d110f4ab2fae3a3d95040f507b43bc17e9fad4f4071ff03)
(k 8 12 0x1482f58e83fe36060214838113703bc064ec0ce6543eb28c5b41cd1483d5ae83fe653a80ef8d06c7fcbc0e634c71ff1118e72638ffb2ca8420e4847d2a5d01efc7410823e622f10c683b883f556b2839388a4841c07b1e1e8bf42594029e88a083fe00a866ed1b3dc32f01ce684b1d941bb504f43fe05b848df39c4a4e4440f9fcb1c10d5c48cd1f7107957f003370f50dc09afb87b432627207b6d431413d61)))
(br 158
(k 8 12 0x1c654fcc370072a72762be7c7e64880c91113b1a63f3218baefc4319422437f1758d804c6b3ecafe43cd8eb2b0dc91006772a7204e7ea2231cd61ef0a788fbd444c3d438a44ed3a0d33d657f03d4b63d31c4e767c740f6819c2af20d941ed0fc1da32075a2b40c03190489c8e818f68be5101b4bab0f8e27e6738f6a04143af8337687e4fce8a31a4f8ffe38980f682d78a236cdb6ff277da904e71d6c1c4e544550285f8eca31ed439410ff8887e1ff033d01)
(br 146
(br 174
(k 7 9 0x4a0bf8383fa083837da80f7ad41ab1846aa18de980a88d3610711bd304b41ab69b0948de3fa08398814b9806ac0ed05e43c98e968356e771042bf2009cd0741ab0414b00971411b29e77f95)
(br 182
(k 6 8 0x41cb01d5b1137384fa0bf6d56c5b31ed43fed3113106f61011885b3f7e08378e80b6c881820bf804bea0b8838fe5d384e236023480d9ea0db801af276151)
(k 8 14 0x7eb1b92a23963da10c3ee70272eb4091b16eff8ea201ea3ec215a629d1d91030c75b310045d9503a629d01e2aa03220603ac866e4a83603aaa29ee0232a371ed0bf4b0091b2fd175dc3fdbdf88ca98e62b603da19955d17e3ec20c87b46a07581e2036f22061747b4032df1e2400d58c27e63203d5847d44fe6d4334eccb2fd6dc4c737685a84ade0b242af3405c4465456b26fc7f03a44258e621c4772a1c47c6121a08388d1c46c2461c7015181)))
(br 154
(k 7 10 0xa2260dc371edcb1226ea248922ff2a51223da6a0607d440707b674d4488180fb794a89b80703a53f9b50149b9885189a947c1f2c1f9afa8d4094e8134626149ba95463c310c4a40f5c43d690c9dca8fe1f57e4d40f57d505e40fa767f5f541ab0765)
(br 114
(k 7 11 0x51d320851d32097694a0fec0759f7b4e04f4ded41ecf83dd35aa882ed97097d351af05e910225dfb76a7a6f1e02fb5cb052bea1d0c38e032e6e179f463839ea08690fe3ac2403df87e522aefc53121067c41072ff105a57d407a50c741ab07b41b09d3015165)
(k 7 12 0xfe0365ea3fa35a87fe5431dfed4671ff2fc30bfc071fd1836e7b50ff829014123603a6a2008019fd31f8d39f19cbc3a011ff0a36e17e385f589528f6da9b8048db1c04613131ccf2a1a74c89793545ed8f2ff9f2fc057d638025bc48b72ed2ff05feb72ed691b2f41)))))))
(br 159
(br 106
(br 90
(k 5 8 0x1dcce37695a457fc5fd18dda7e5f8ad043fed205da5fa1cdfcbeff6c1ff5d)
(br 135
(k 5 7 0x2b1dc411bb4fcada5b605fecfaa4e8180e856feca82756edb9)
(br 72
(k 7 10 0x6f7fb60a8418b5eb2dc89a6705f2417fc9a54172a87bc7595743245ebc6e07fd3fa5d8903feba5fe1aa1fa826a8bb4b28884ee7b769e4151347fc478a8b80f1335fd95064c105fd9464bf8bca8412453a2e5fe3ae25c97419aca8201e3b6ca5efe0ff8cd657fd3bfe3)
(k 7 12 0x16c17d6745d440b8fe75340dd7ec9b1da02505f43497d42402a2ca0a8cf5d0bb265ee9d639b55520b9fe8b66f1da15e7fa2e125f22e467cf1700a004245f565c9a68c5ebc6e0ff80ffaa97fae8172097fdc8120bb42545a594339725da2e1dd7404a8b483f9797cdf40480a8e78d5b934976b28dbb5375fb2746e0fe12820ff9e120151653ef11))))
(k 7 12 0x1ffb5082513f02ad81ff208981ff154d5f70d6220be4e410ef3e8820a260fdac698bca8ca0bb5943bc2fd17415b2441bb56cfbc261de2b5e5a9041fd9504650ca827de19504d65fae234cff2a5f217edfc4aa8b583a7f41111701416a5f3825fa28e3c4d7d340445c11410ef0283fe7b286541131ff15091847e01abc121de185346489af5af81e21febfca8b58f1f8061de0259409131ff15a9))
(br 179
(br 223
(br 166
(br 189
(k 7 12 0x721c9fcbe803dd0424db3d3957ad83d3fb52abd4428cbd420848f4fe6bd4b8603b6eaa0972f1835d0151bb6b63f8149d4b975805e96a97d81ca758152e1ee3afde388331de7f20168dc603dc0ae39fda75e297ab282778e9fd823edfd7178c3902a5d223a9ee48a77a40c07a7f6813567cf24775ea50e302d5658b)
(k 7 11 0x710742eb0247fa3bc60bd7540e97a9fe91a9dc7716525cfead30cb8e32bf78e81d39579f58964be3b88883a01facba66381fa2f9328486387eb297e8ef19a64e8ecbac9d274bf49702d18e9f58181ea8c1fd87444241e88d7fe48eebc05a51c476d5658b))
(k 8 12 0x394f3a30b71d39b502a220336a722d4e4540c044f65cd30ef653701ea1b2886037f7279d192e0182a87236a0445421b4a5c639e877b2a097851e38569ec181441c7436500ac7b50e4866395a08880563877a462c21d189d43d30194b076de46d40dd4750eb6e5b93bc352eaddbfe06d4050247f604f097a8d5658b08d093d709ac3f58143d3043130ba86b663822127aca1c286388fb9fa8c543ad394151))
(br 151
(k 6 9 0x10610c5c24144251e4a8187881eda85d9a86be2f2458a935033980f7173a83217f8e819ca7d8024550f0caf112bc0ce6372f)
(br 207
(k 7 11 0x5109638e63a944e52c4e9592c4e8b9feb1c20a88493ec28e6804a8b297a8218b9ece8838f04cbaf8bc8371108f3909513f3017af1b88861bfada90457a0877881b50127a832e6398fd2175a18b82ef091ff652f)
(k 7 12 0x12ef2018e53ec3a9450c3578d94d5510902ff679e97e86fd2ff1903d32a40ca8256b93d751953a1cafb87e67a2e0f5d4a24b8f0b5514fb3a4fcf1c328df4ce903dcfd32f58d069ba9f85cf65d3a06c22543c432a8e682e513f31442e6bf241422f245c3903c59544274c7303fd110f103d932fb0f43ff9a8610c5c437f50827a0273c86df1ffcde3652f7f))))
(br 163
(br 174
(br 191
(br 53
(k 6 9 0x2d82420f1a565c1de30d7d5a60270c9b6a2188726376f1871e1afa90dfd427e90c258e6ed71171c71e19ed39a078a18480fd1167413d)
(k 7 11 0xa91ff0242a2e649cc6ed15049e8b5c7578b51ff09014bf22197f8ce6ed7f905ff86158307fc2f926182f14341093db90fea0a0ef007ee18b8c3bd17fa0df9e99e71882ad3ed0bbdc6fc7ff6c15256a42fb9047fc1043c44451afa90f8c052fb1b63fe97711709186bead30e3c35f5218865f621b88b85f567048ff99e048e37e862fdc471110257fc71e19fd3861167413d69))
(k 7 10 0xc302e3de320f43f734092fb05f64bc7df92e12e200bf4a08497a8410ef0158d1ef17581e8ae2812150eb2fb17ab1cd56559fa9023de2fb4bb8a19961867eb961207fc1e27a1fa1e87a1201ffc34f53d0fd2f5007e9e8543bd06ac957129))
(k 7 13 0x87861fd34c43882afe3fe222fb8430862f2f8655888481fc572c1fcf4550f0c48996822a48a68889d18ea07a2e22030fd02d9c5fc44062e1202efe22031502a860ba44e22203a307f17430862e6202a2e76065a8ea8202b471e16c5714153b1ce62adf18bedfc5c46aebc69ad8911324454b55b1116c2a066e1ff2c1710c54c4ab0373))
(br 155
(br 187
(k 7 11 0x1f94b80fd1132839344392ff05e77f50e40e5079cddaca5eace0be5941fe8d3096ed391102f941652f50653ed1faafcb4e2c2e87fa21b7b5020c257d444e41bfc44e4213d6541073926edd3e77f065bf6ed0849f6d32ef104a2210247387e889941bb505943c4e77c0dda82ca7a0481f4fedce1282ca648ff40df25e28212dda2272fe0d30911399771)
(k 7 11 0x97673b12ece39c76462c192732e220a3756ed510fb43c4810fcd9c1f6b490cb8432276489d41bc890809514bb2c5b883de1c96ecbce082cbcf9a32b4c7fa21072a2025f4413d656ed711fd48261d18a3215f90feb6a02735079cc9d38b7f))
(br 187
(k 7 12 0xca089b87e6a230c74216b07fc653b82273a67a6213be2c653703d19772dc3fe4109510f43dc70f45a873a67b7f2e16e7212558b73dd31cc39097fd6f90122f7d3024d57ac33be1cd3415a13a6bd6723fe62ce1962d3a4ea8815270fced5a66e077673f5df075fc1d973161)
(br 191
(k 8 11 0xd31445139399f69c65f601fa2e7a1d9d1041ed18d33d657506ed03f74cf5953a2f16017cf673d1a67aca2ac84ce34c5f6698edb886d2bee7216c1d3967af310b7d3311a6623f37fd0fcc6997d98f1817c5cbfe7431ab02e6704c583d672f9861263a6bd630dfbcea8b0736a618bfcc3ad358b832d69ce9988ecb9161aa7405e4cfac7ea5190c5afc88ba322ca21fd92d6e636a648ecaf8b17ab05f6ffa146957ad1604eb1d732131e791)
(k 7 10 0x3997f96a17ab00b81ae97f8122ffb7e701db7b51cc5d0c5d0c9263f50bebf5d4f543156960b81faed5d197f8ec5801db9e6d6743997f87317ab0879c862df9c2fb89074e72e7610a3cf212c6b6ffb5ab9d0074252c5fe9eb1a978b71)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0xa0000320010000000000000000000000000000, 0x204200a002080010000000000000000000000000) :=
  (br 143
(br 162
(br 163
(br 103
(k 7 13 0x2988a1ed2fd2381fed10f08c11e3ff8c3ef4217d1e1ee0110fdb91f7a106e53a21e04f448d87e76923c3ef11a275e47a15486811cfbc3c9c07e736244e872b17fc3f21ff6201e7ce020fcbf8a6860601fa4d32fb02f55fd3712787fe90bd47e33d353cf)
(k 7 11 0x3ea2917aaff84ed034b23542090171ed56aff912967e6b0e0243fc0914e840f1e827532b45d14d38d3ef876709c07938b11d84c3c37792812a18fca984a79df8569e9fc95817af056863b0f0ff333540f93023aadfe43f18221dc4a1f64870694ed0fcdfb3c4307e4a7443c7ec689381fe521623f24ed0f19df92807fb4ca45d826b41f9a3f243a581ebf332b05))
(br 171
(br 205
(k 6 8 0x13be2f118c9c09351262f133024b227852b057620d33c941d85f3c8c107ab9e26139596d985658a3c1da5f6628775da2fbbf07ee66bf07ef679e3a0855887e881309df4ed2905)
(k 7 13 0x4eb32fd8a0a2cf1486560129a47e43c7414311d95802c484a4eaa02cf587f21e21c24e3a76f201e3a0a02df87f2311d959fbb7780a7f31e78c594fb188e1271482e29bf3b1e40a3c8175479028678fc8464f6605d51d18a75a7980a0788eecc028f780a76be2028061e21587cc402949db77ef8125914b140bf184e469a8175474270b46f1d353100f7909f9a8291f701dd9a3e3053b87))
(br 179
(br 91
(k 8 15 0x4615848476605c176781e4ad213d505d678a4c83c4462b545c629294942990a43c45fbc37c446cd17394a7ae08b377098b37ebd50cf6f8daf785e21fb6eb110521fb07e6cc74366e8a3b84ce71cc3c456025445c1f58fc873551b0364abea53aa0b8f7140dcc829170911b100bd0c4e68cd5f9291c21fe3a09566d3cf224a107d987f856c7884ef8d9d836590a47ec07f13c61d4b012ee1bb7d95a7f2362e2b87)
(k 7 11 0x112274bcd07f854f396c3dc8a169fc38c19316f824e04b37821226c3f21fef2336648a1498a8fb1738c3ee1ef82078593fa92d871b041cd84ef89c0443c944e1fe027341fe2f14d95807f92879be126a660ec7e439878d80887aa7841a0443c6c3dc34ca9cd0d1f901ff520f1b2503a5ea739c79a2997a8fc8608785c9db75d4aa8d82e0d8799968bfe1f923b3))
(br 185
(k 7 12 0x19a275f86619df97ac74509148c5b0e17e4548478c1e27f60846d6dec112d36403c6eccfecd95b1ce1e5a0a3e0179c1e203c6ec03cb6c6cc0b49424157e46f8286f82af9525fba50e1e5bce748788d81e138fc12078d96b89481707bd807888b807f8eaf781f9af64a01ebb2f60223ed1d0fb39ca45c14014245c6f388ac3889e7ce4a2b2901fab2226a8b878893b80ff550f79a92d85)
(k 8 12 0x1a6718b3330f17b07684403c5e47e46f81e1fe19b624a21791f9b301e2cdc103c486cd252a40f1c521f54846ca41d0d808928787f814e697899a434f30290f7430ff79850340f11f903c5e2251687e46cbf0b61c0ff0b61ca4d403cad7c0f7b01fef25e20340f115ef07b9281587f8789e62ba92d8508a128717c4387888fd8236ef016afa8788e08228a4a114a50e56018117b0fd9055905b0e08e98dfbf13acc71259661cd437c6c0b8bc43dc5a03a5e2124b7e6669b346987bb3494df2d2b8531)))))
(br 154
(k 8 11 0x1ab7a2cc3cc4c8798e826b32647b7858c2d076a64b67a37e3b4f6098f6802949594c3fab6be27a1d660264645b301dbd8c23ea5e50e4e93c921fe00e9237b3631d14c09848fe80f66be01f37b3a4917ca97b070077ff5eb0ee54d683af7c790a5a1530af207f99acd3cf54479099a99d87116cc4c8f6acd8ca92a49210c3ac1cb403d9a79e90a2cf8c3e853643e6744387c85997a97d82a48f65987eac5632a6b6741c7403e54c3fa694ef1156a69d51427ab5c55f03)
(br 142
(br 168
(k 7 12 0x31801c5ad1d1b32608af783fa7da0af8e74298680fd111de559152114d26088828fe878be2fb355a32749d1d2cc11e163087c1e506ef118706f56ef111d9d5905e7eb535f7b2b4439a96b3a0d8ac1106e4c7f415642f14da49de729ca07cced185aaf9b05557bc457c2456828922fb30b8bb79a93d)
(k 7 13 0x42ce81421f953abe03e67407ccef081204e090b3a02704156430414257ef42e07827b26302426075827242d47d6261b1ebe04e1c5189d982612825e22087e103eabf229f0f4af979aa0be44c7f6d521e344eead6ac822378be44d7c99166261a7b7a17070123d0d4c8333d17ded9b8203c570a17c1f30e6bca59918d5075a083d898798443d0f63c537b0d5f2f31))
(br 166
(br 148
(k 6 9 0x5499910e5f29931017814243cce517948870f7729a687051d5b110b3251d088b44787c87b0a7601be717a8e8fac15240f9088b43700f70fd5b111d0151)
(k 7 10 0x21c8c1c0601d8a7543ecc0e9a43c141ec402813e156ec794440082819b8f201664460771346b70e007940a01755524a12094bf40962406641107f47b4243fc41c786ab8c040d0a5a0b41c03fcede6143b0393c400754bf79c1474f44f21c9c044747d6920a1580488bca78793d05f21d60ef2849dc28093301d09110501b151))
(br 178
(k 7 12 0x280a5f3626e1e2c6ccb31329a88879b6c86e4eb940c2abca880609a8f084386de80d2f1129bac87f8bb511444cf40f006372893bc80081af6744a361486e5e07b3b1a9008b1d78830e54874f546642f902f832b8f0781a9298a081887983d0eb8f2b29a8814a181e224a0790edeacd10c1e31e08949594cdc1158c82b187d95b)
(k 7 12 0x2f4588782201f1b94e51316402c68880d6e1f644eaa41fe41871ea885eec827660951011bd07955a30310e1d663b20f681b1387018dd87595aa4f546641107a561ee16256530147f424538707f4f5440441411792501e0a3fa5308ab21888d2f115f10e0b6207c414f4acdc11b241c6221cc406b22b4038e8fbc26698d876313b7a31b1d95b8f))))))
(br 134
(br 91
(br 180
(br 162
(k 7 12 0x2b6f35b08fbe06e9c7ed548a23834940d25a3ee450d05569876b3264b1bdf2fc52561217fce5b5903617b4f381ddf8522798e8fc86c7ec1b17b65a785543c1fb06d7e0d7705e9dabb056b6b25e22d83c5b078b60f6fd1d00697eadef84b7dc381e472f81b450d33c69e103ae62877d9e4e8e09d15e4678e99852590a4ec0b9f880ff3f73b011b55b3)
(br 114
(k 7 11 0x3d37c7ac14d7843868a68cacbc2d036bd0e0bf41e3d1d05fadf70e5601d4b07de7df241e1a4aea0a6bc49870592fd292b029c9af02f29933d253703dc2fd12d7ccfe425af9e4804b497e9157c024fe4bf4f252096bc1a9484aa8b8aa87d9)
(k 8 14 0x71781e8b13d8eb1d550ec258f0ec76fc522e0bc941492d1855b3438759b27513ccb12ed377b47034df9bf080363f669bf149bf08ea1f202d46ba8dc7eefc755fe7591420f90f5ec82de70f63f669e137550dc5f471d40e9b80eb750f91f902f0fb15dfe786c7ec0bcd53bc364bd7c6fc521bafb49fc879460667adf0aaf64a3d6026fc2ba72f4100f7bb905ad53d8fbb240f45257504b66499e417dc914ccf42f0941fb3d3f901fbbf5c9e9156445550f370d)))
(br 162
(br 103
(k 7 10 0x33cfdc744eaa09b697755790b93b6906f625a2e5a7843c258009d80f6297123a37c7c42a8f88fc80ddf4ed291dc2513b43f24fb83aab493a385214e285ab20efbe5203f4b47cec693558b826f8aa0dd1450d27f22f505ea1fe1e21df7c550ff3f73b011b)
(k 7 12 0xaad511d4e29250a4acc53498a5a2e07317692506ad694b4958481ef03b296cb494617c7bcaafd7aa0f652be6e3f7c20be6e8e00fd29256c9db4b9803b0fd1f72a92948592b4ef69079b129372d0f0366e3b85fe17ebd518adf6772b6c87e2d1787))
(k 7 15 0x5fade203add40eb1245fa526e5f20bd040eb7503ac2f43949ba18ea01d6290d2f91d2d349993705aea0741ed7ec7ec5a53c20a494871495ada641e9282f292b59869b817b9cc8ba1895750b879d88b303f642e5f66c8561a0fbf0c50d2100d899d07593a0eb2b59b65d439cc8b8e8385a468b4ea87ec81a42172907)))
(br 103
(br 108
(k 6 9 0x8d193ef6114fc49fb91eba81e62a888b8e1d52109e29499f585e439a807f9788c7883caa94c987b8678661fe022a83fca47e46a3a21ee43f7453f0b)
(br 102
(k 7 10 0x75889780eb0701cbe40bd543ac9f7b11d903cc5a2f8685f270687b0d5909412e79e9fc88ba85e178a32d10cbc35642f99f0a4149e968523d83acfbc45d12f11370567ee1a23f28a5e1574494234bd82be17cdd63dfc28e1b86e8e09555a5cc738295f9f5905ed20d8fdaa88855770be3ee8d04ae6aad20d89c662b1fb2d0b)
(br 132
(k 7 11 0x22807892b07b2f591ec7b750bcde7c3dba8841c00a285a389e0ee5a6e4f02522a6cfec3c4ee16520884f554b1dc7e4d89d142c05e4491a837110426e7de095bccee094fec9e1596878859481120c3dc2c5b8592822027cddf330b2d011b)
(k 8 12 0x1de25a305eaa47928758aa07797683cdec254684e7e0df07f94969f8d81dd7bc1397b78e7b189e4e838bb1f91de6ca4451f93bc81dba49c7c730b85a1ccb43c70426dfc4ec8407fb49294817110233e1ee089281fe60f4862db9cf04fbc375b043fc07fe0f48866eb39e69fb96808daa87b08c1b450f333c0fda7caf7422938cc057d3bc009ecdc1e607b8fdc452f11552421ab064e46bfc20943dc27c3dca6745528514bc441bdc82f5371f111e25ed455cbf585cbf8abcfc1b556973470b))))
(br 111
(br 98
(k 7 10 0x1ad24abd60957ac4d92a7d386fb9f069112f4d8166a4b7e05e1a4a27cfbc178692d386c2c822de72a01b7e5eb4a97d979597880b5eb5f82f173ef011a70d2504fa082c360c05868895dd8013a41cd427c04d734068b2cd0b9501c079f35bf0c4088b936609a85808112d0042d590b951b05ce7114fdf)
(k 8 12 0xf69781644434bcbc4a74c85eb2f1edbb01fe2207f8acdc8f10cc8b16f8ac15446667c2c0e9aec8f6b1805aa888279f05e16237e02e7c221fe0922f79f1f00efb7df07f86f88db938081677e4c442f2a3617e02d265f7125e25e5f97fbe166240bb7ae28b23a5e32a575e1a80d1fb25afcd95084ba26a4e1a816c9bb8ee0295364d77c6c2cca8366a560bd0cd90b1264e5f978d67c04b7e5f69e10d67c1a07a3e5a0943425bf2f3f905edf129b82c1edd955110ff0f))
(br 87
(br 97
(k 7 11 0xa92d06eb362168422595aa4342d178ad988a962808f65480ca8770f7c10a52a421665417010ee7e525a161a82f2a08a1617950b62e2c858087b82e024041e37982e025e205c2ddc3dc00a282efd602f6e16ef9b820580b595fb6485cb4310ef11)
(k 7 10 0xff04a1726020024a00968593d782d0b0c4d955110024a16cf8443fc3c008d4bc4152165200cf9ffb449c0882ad4928842c9cb105c44046645b87baad485978e982e25cf8091f746847a907aa8881e2a89c3b2187c7e4a4154470454aa96855a9250134c011687881fbc143950b0ff79))
(br 97
(k 7 10 0x1525e02edf6b629cb42e3a034be8417091102f11a12bbcfc03f557ca901ad07ec560be9ea434112bc474121b9fad8582e03bc3c1f23f2142223f62b03b85a79d3d48680b108423aa104c7816bf5a29e0c53d788e824173f5b31)
(k 7 11 0x27c1101e24747b44fb7b99edf02c3fe2450da84bb650efaf58d3310d3c2163a9a59e224e1e228174503d6deeaa0fc8587faec06aed54038ecc8170f91543dc555a8e8175b2a9f8f680b0ff0f8901254d5a259e114943d3cefc0fc55a174e11c440d5691c2d54370b42c0e228fe46955110f2779))))))
(br 142
(br 180
(br 91
(br 162
(br 183
(k 6 9 0x148cc29d55f785e2413f70342f033045e3b4f59301eedf24ff0fd5ce1fa1f2141baa3ee07e81581c3c758199fb8daa80e9581af82b448e94c04b4ae61c378c228bf542f03cf)
(k 7 12 0x5c849481a29430cc3659c29d8b93d1725fa12020988b660fd9e874ceef9725c80a98263fa129da2281fb2fd099e81487e97c042e135e612cbc1fd090d23f67b762fb18b91fb03f67eb0d83f613cf07eda7840fe978185e67afaf38786a304bd4c6eb3789cc1787e97c7dc0d9d8bc5c7f4243f90c66a087ca4bc0fef8520f33c9d7d41b3f73bb355))
(br 168
(k 7 11 0xb30139aafc688a1fe1e18e1c03fd1c36ab66035643ee68c45116cd6a27ad643dec0d98d82b22a9a4c62f7e0af8b31b1557bcdfe7b1092e4b9552e5a4695383cacb901da5d64e738ed98b98eb384494f701da1fbaa5e8b2bf47ce5cad714b92fe6419dfaa801b90f5ef1fb3d)
(k 8 12 0x7b03d7bc6a07c8b90d09e4873878357bc06b7aceaca49664394d6421c3e50ab204ecc1fc3b25a91c1e8b5a3075aae68783fa26be0a7477229cc81d68e0254ca3b313412f01277554c91c2fb038a65e266e81f2be5f81b0eb26a588f43caaa49625e3d90c9217d8a65faab3ce03fc3c04f0564be1201e7ea3f62b3d29bd0dda73c8ac8eb1fb3d0293b0d2527a7383fd54740790f9cda3555f0f17)))
(br 163
(k 8 12 0x1fe270f08dbd236e56ab222a38120588373134f0e07aec3da70a7bb092343cae142e445470f47f21e3f61a643a70b2e5054e1d9c05b1805dc8684cac059385facec8ac3fc3c2b09330f48a22a98452f88aaa162286999ba3d07bc21eaf9fc8dddb07faa8454f307f90e06468ed0d643c67ae784cf1fd1043fabd07f6bd57d4e15c87f4fc40ff03fbc31e76262c5ec5f0b04f0ff558f316255b96f50ab7213cf47b3)
(br 136
(k 7 9 0x7b4709d880a49e8f9d7c1301d7cc40b3d2365233f85620e1e45f872706c6a7ea73024cc3e6f43d0f2aa5da1997bc0ea4a749c3e4b30710f4609024cc0487f8f6cc041cd64b50780366ab4603bd85f5f3093503)
(br 181
(k 7 12 0x2ede47dc2c2f416f2533603e43c05e336aadba979439382f49f4c03e49cbdc7e1cf2ce03998161486c7b0f9bd0b20e2a5ec3e40cd40f03fc178a2817baf27a0bd5f05998481fe1fbe17a7f207f7d643c5f019761612560781e565d87a0b270a72f983df049dfcc22e087f8160587b82fd3d3f52f179a985)
(br 199
(k 7 12 0x13998f30a209a9a609f0af2549aa79801ac9ac389ee1700f1fb3d01fa6226bde06a02061053dc3fa2f461057d407e89a64bb42ef6df601fb29e3121c8503a7981203c7ecf5bac091e97680935010303c5e3f40f7540c3d17e9c107a2e43a3804a0988686e9a8081c0985032f1)
(k 7 10 0x17bb492c53c1b2910e3602058c42fd185c870b01350f2160f90f63e2b311e53e1407faa8010b06ee61c2f5568c177b10ab20daa858785dbcc2856667a0d554330f090aa4722858f27a03c3885df00236aa0046c6a85690be3dbd0d092f10f7))))))
(br 162
(br 69
(k 7 12 0x143101dbd20e0280875802231147ab200e282c876838178c19981407a40f3310f706c2c8bc14228e65e0bd21e1a4260a1986c591782ea84a98ad330282c97b54760a1e04daa3b05091fd002b484af8c5014101da02ae6bf15cc5cc51ecc4763a41c02463a44d626700282c500fd24e0b9014ef7eb3484c6cec1459334045309e28be62082aa0d013357fa4273b2fb3)
(br 225
(br 200
(k 6 10 0x2634cf683aecc0849c56be0eda90a92fd56af83b47ec032f8132b19d9b18578bac556eb17010260af68200876852121c03b32f21c7a56a984f313b3050d)
(br 210
(k 7 10 0xf610a42c7fce87590af77a0f6f4b24e97c9c2bd7b032740259ba9c2af07e276605c7f425a40feac93a3de230f0f32f403875836025e2034241d6008027daffe350079c140d5d96435a90fece84fe7210ed)
(k 7 10 0x74b34f30b83cdec6087b88c1c21fa5eba65ebe0a606b2075813051fd54ce89d03022b75a77828768083fd99790a335fcbda417a981202c778fe8981fd0907f43c2fb34ef2156752bfd24e93a1d60843b40053bcfe57ecc2743cc1da0e076808094ef0bd5a19d78144d7c7f45f208b80be4342be1012cc7f57c85bda93b)))
(br 56
(br 210
(k 6 9 0x26bd7b15f3da03f6bc7ec7b415e87980d4ff042378a7ab49fdaf43b459800cf68689c788a62f43dd7ccad1fd0f2ec0f70768275e21b329b481fd0f6ff73)
(k 8 16 0x533a07983b41c068768b14ef13bdbfdcc040f0091fd4f56901ed29de04236d3520a6d2e60d2cef44d7c2b01ed20144c3562852bcfe40729b30be0a0dd98fe8e62e1fc55fc20eda90bd052f90345f20423a02c78d987f4afa9e15f1661fd3ed10a743b4599485c3cd3d44103cef417e83ddc26e603e0c26a9e16ff17bc22f938406d9899c352be109533a1da2085f29bd0f3bf93b00e1e65e8843b4415ebd81ee23035e1d301efe1d3cd2f5f31))
(br 43
(br 251
(k 7 10 0x1787853330959853590cd660e0d5531e6277b482f53014a44d7cb302cb495a778280f482310bc83fa66b30be4ef693b85f1fd13053b03b40ed3f0041da334040c7f42981868f682038070f7c1027664205bdd5)
(k 8 12 0x2ee5e8af5f4ff54c79802fde0768040d00addeb1bd5f130050f30103b4e10f3070537af615a3fa263cd4af9d8bd0f0a666120ec86ccc4548acf4159986c1305af1727709828133f3183486cf1411b043d5e019f85180818fe8af7b07680259030d2080e04ecc840768382deea80141dbbcfc40500d8807989af9796202bcdd35f2f310bd0ed0522317b77b98381ef6599620a03aa2b484ad0ae14bc0fe878550fd52e40eee17dbe551fd13053b6ff))
(br 238
(br 30
(k 7 10 0xf606ba65ebe5483d75276e4fc405014040995aa676c47303fa26a95f2fe902e1e64ea7f839bf783a75dc10416cc2f828fe8982bbda93b2f42cca41dcc170ed1ccbd0fc26e60b876c75c7884e876a7fa7b97a029f68732f4e8f788c3c3f75d5)
(k 7 11 0x13a36b303c14d88e65eee58898282e556cc143c8f889d0f37ef8300402d8a141ddc42ded48460fe82899d809bd9660e4217cacbcc457d682e122a8bf6a42fd17ac0f3293f130e60e0fe809533a0797ac521daee03ccbc47064184c2e13b7a41773d20cef335f20769041f83de87e1303dddccfbc2144d3c41303c1b4f1775ef2081b0f833f7d5))
(k 7 11 0x7b07b66a90ed21178590f307aea274b21e6fdeee07f5642b9d0d4024147f5a57d3fc4e8768091fd5f132156753d228c2e1e603fa1e6fdeee0b97b05b303f47f44cb300abe3fa9fe2157c1e95ded49d80fd0f30768f60ed0d01fa1e60ede1012f6820794f3a9852741c9d05bdd5))))))
(br 168
(br 106
(k 5 10 0x628281dac5748770f0028f36ff7197e87d80297ee29fcd9801e517801c573170c57985a9)
(br 98
(k 6 9 0xa1e96a7319061fd0154eb453b06a429da4147f402ea83c6a82d6a9ac85e0e90d4e014bd4da41fd4ef0d2560ff60d4af8731701c67a7797ed9853b4828fe81bb3a9b1)
(br 154
(k 4 6 0x4e8eecaa61c490e98cbeddb3)
(k 8 16 0x4ceeac5fbc0f694ef2cea40419c193fd533a0033d6366c8e9663b82a9ac8a93fb70874a99d3644382a9ac87c833b11327f23a54ce83f92fd4c80a069fcb643fb5ab38a014b36f50fb1ba0a2e9203fd1c474eb0358ed06d3ade6d4305e6a45880faa69051fd0f01c58839f8849431fb014465f366ab46004170f905cc40b988a61f29ff0614d24496914d66462f4ef23c41fb0f11c478f11143dfac2387b4ea83f992ae287e22ae51c0ef228781bb32d469477955a97b))))
(br 132
(k 7 12 0x17a2cd3c5e0f61ee5f7a8606eb87530500aa63d60a76a04ecebc530ec4f857cbc35705ec09098283b130a7aaf65e2a47ee76f564599671fa59d4978b10f30f626beea74b040f63d46760ac0f3b38fe92f0ae740937c8d531305bd0f4841c29f283d1ef043def41e8a6f60ebe52cc123d47966537b2f5f00edb33d2131)
(k 8 12 0xbd01fdbd59ad0d4b38d03fb1fb5abe0fe9ba41b33107b1313b0a3d97a1de8028b8feaf402deac97c97a178b8798171fd01de260265fb7df1a04dfe5e6f45eac97cd5b10f305497a97af80ef0eb0f754077875b560c0eba90bf46277bc20e08e1ee2307b354f30efbd2f43cc2a43f6f60eb5f05ea1df7bc2621e0b843170506ad6ec85e1c0f1e8d456661087ad53b84ef41eea8b8283817087661c3d333199)))))
(br 141
(br 158
(br 103
(k 8 11 0x13a05f27d60f19d03013d51b9f58ec098dac82816e7f489e62b05a1687987e7e682d1f70d87f82b2d5906e4f10b57bc0f5c4b60c3c05f7aab25a0b1300c3a07a0c2ea67614430457f707d47dc661fe02c22264e95c4b88079b895823a64e07981311d30237ab207c7e44b669c66d0e1cbc2b1fb82b678271b123a2a51c07cecbdd50f4f10573a37e3d3bd26f9dc188e0889e29383b91c3c27aa0f68277713c58707)
(br 91
(k 8 13 0x58b62d8eafcac2f44efc05898d8ac3f606c357e4a224c8945f04a01cbd4bc4bf123ab62f5e068171b0866f3eebde2778038b968128382cb5a754269e20b43ac2fce1e5f8d2772f4bf4b42f95f68227f2bb1d02f91e6647417edf85888fd841044b4164e28826237e0b283a227256fca71789ba5f2bf891d250744ebf2b3d0b3be1e4045b3c8380f2dc4978b8f21123af20e2e40c448e83acec85fa1f905b2fd1f92f0d35a348c5ad6fb5b4b2b87)
(k 7 13 0x13a0ff7905c2d11870102579010230eb32a09ed4b5bb0d83da4ed780365a1e2b207c6e777c04c1cfe49c3cac07fac82249dfcc894f3cd07f9d856224bc4510e8e21f0b27a99d798504f6a07fb343b69dfbcb38ad5f90a561787f8981defc944c0eac97e5e567a17b7c2f2710bbe364295825950ed3a1692c282e9f2f0ff0f33)))
(br 162
(br 91
(br 102
(br 160
(k 6 10 0x3b1b0e8360f8e83987e7476364e8ecfbaf78432f1df38737b01fb5e0463f7c28e23b98e71fb1fd5f10ba21b2d29)
(k 8 12 0x4f1148f788aaa1483fa5f92717bccc1157bf3dccec0a64c7f6549d0b6542d3b05a39aadc8ac0a64c7f654158e86c73093b4ef6915a461783bcf0bd3c5be41b0779f3ee4f15ef0ef9c2387edbfcad1f7129673fa523de03fb3ee5fb8ed27dc0c1fd2647ef85545caa83fa17c7f47dc23aff18979c168ed3fc1fb168b83de5fb276c798e7329e207ed54498da7a89da9fd08e2494a5a754790758a42394d98f7b217d1e3c97ca7881b01e72e422557552b2625291fd13))
(br 98
(k 7 12 0xbf0d24a3f259ef83fa69cf076d517effeee2e9e21144405c6c043e768221c04bf3be706c04554bda2e2d919bf5a56c79b7f8099691ab4ad3545511176ff0df171b4f59300dc7b8bab47f4850bf6cf7c7dc168b8b92fd771a75417112529)
(k 7 11 0x14dc829b98f70f2528a2fc522e6547ec440fd888b8ae6404b123abf171e425a729230298917c9d1ecc2b0fc5cad6f80fb22b992b4014b3c8f215a58f200a5b7e8e91c3824c4ddc7f4560a7a4024a11e5e5601c7429935e8fed682603f65fa4a2bd1450791f903929ba573229d5a521149fe53a20398a027d62181c021ee0a4ecd3010c58f32d071d173d)))
(br 123
(br 102
(k 7 12 0x130d83b04a1ea2d29277909425330ff03dc3da03addc125abdb317c5f2608f68be4e87587a8d91decd3cc2ee605c2407a94a7f81ea1d65a17c1d61ea04a09294ff03d43acb63edbec790d8d9330ff06ccf330bd980ff1ed03fc3d4b30b96b7d8f21b1b2661fe062fe3bcf0cc3fecd3b4fb40533abd6d16f8d83fc0de783fecc7bc130d83b9b2a40f52527791b2661fe076379e00cd3aa4d9dbc89e290ffb355)
(k 7 13 0x7915d78362b04c251bb30a4088ef37041713d3cc9417886edd6bf61284a7ed669789fd89e5f92f46e7d69e73af3520664ab3630cd52b3130a4cdc10762e5a34c5c3b069bf29046a5fc59e14eea79929120304e9e7bb3af27a128361dc96eccc1d96aa44af24ea3ec294e9fc83fd76560ef82360d87f8df1b2b02d1b83cfb309))
(br 103
(br 163
(k 6 8 0x4e561487f88e079580ff0f8f10f733c8e1f5abc749ec7898e62fd8561ee5a1fd0f3ef18a3daa904c8cfccf03fd9e1e3309)
(k 8 13 0x1d217bd3c944dbd9186ac19fdba6740798237be094244776306745a449287f84ed710b48f251b19af205a1e1fe9da05fb1f70fc1128dcf866bc9f586d3c2f8fb82603c7e43fc0fc87b99a7def237d5216878fb8dea8371f50fac7e5cc1d9697cae766c0febc87925a902a8ed779683ef8215928782d2b0983f28e3343c41ef2464e52098acf209da9794b03e359e3f2158fdc9e07497d97a90e24aca411a181f90f9d62c3cd803df549df06c5233153a3b790471e263baa4239197a4b06290f2707))
(k 7 13 0x4b522f69c7ee15968731d33a1ea3e4a1e549062f107f84a2df36ec1ff3605c941f0f272904183e77524f3a13a5f654afc87884a3e1fe0204a2d0f10ff95792540893b4fe40400d4801669ffe08b46694cebcc3812ca848ee090783b4f30701fe9e2995796701fe03d4941ff261e09c3fc36020444f251f2fc1ee25d39504a1227985e3a77e27c3c3fc7110d3abd6bf2b2f33))))
(br 166
(br 156
(k 7 13 0x2bd6609404094ede6143bb3a9055050aa2f5051fb8e93ebc00a5c3ad90a42f290a158f611450f721737043359928113b03e40f9cd1f6a49a6020a10adf221f047925e7114f00b9a104150bcb1e4a8770a3c8cc04b4f42aa1c660233856bb33953942b598e837c3c724453c8f023ca5a770a0952c59a1887aad212f7d66ee1a76d7e12c75beb355110509)
(k 7 11 0xa4f2ce3303d04b4ea9aac50f30761e61e5241dd384948f2d303e524023a220ab62e42d889e82cc87288a7a14429788ad2f910a3da224a232901b2156ca4443374d66952943053702fc3e14ed0c853101404a792f9d50fb307d9))
(br 178
(k 7 12 0x13958d9c10a41e4a14978837290ff670acccb508a7a0f251440f439b9597bb20a007ed0ca43cdca22d83f641423818260551b32321c4102b492937059901e5627803c112938a25e2f217b2a1de03cdc9551db1326e2496b3a850114f0ef95033fb008d9b20bc342f90f3703bd0a0717819368551b3a9)
(k 7 11 0x1af4030823a1661f66f41425144092b6c828092f7b646e1e0c40aa227660189e520102b564dcf4acbd1b92807b20b320280a310c49e3ea20accc3c92825df1395c283fa0fe85e22bdec512486178b266bf8a48894829b879672f4143133d95b8f)))))
(br 132
(br 162
(br 110
(k 8 11 0x2524c2d25c155183a28af2096bc00928af3fb16e4e02aa17ec25012f14579037019d0072a0757acfd6025b0e3601845dfaf0ad9d5d83fc04cb6ac4ed181b75afd8b29d1489e14a76ddbbc4300f543d11c11dced3cc57978b040b55494fe31216819fdbcc288e17fca58a260acb44a36518bc4a0987f8060f70043b705146087e885790df08669d97e5e49c579695e259300f79b13bce089e1f70bdfdc3ff555401c4e1e20113013c2b75afd8069e609f36272501793db3)
(br 98
(k 8 11 0x1dc3b9dce87a5e04cee624208466aa0d5660533775ed0ac710947b4cc762f4b41597887b84f13d25d50ac159d87f3ab3a0fe1dade26ab4d7cbe3c6a9683612b274e66a65eb541b33b316c3d3f92cc7a2be3c57266b2bb2b0fd830bc0153fda44797c1842265607e61c41d39986ce96a82a99aa4b5a17c2b5b04a9fed50ed830420610b9bb80ed8503b4bc0a3983b4844c2be8c3f45981db1e67a07692a8cfe49ed2d84c25cd1dc3dc5eb9d4f71145)
(br 106
(k 7 10 0x2e40be0a564b44caecc3f4254f81bac978aeccc2505f31fb6fb164c50fd6905e1fa6e560b5a067060be0c1db482d695c7817964bc57666128ac14d104fd14f304fa202f207c78c3da1f8e64187683f4838f7d11f713b345)
(k 7 11 0x14e1c0197c98b1e238fbc21999e7453cc373fbb302282a9c38355ed03b40eb4f345b317a6a0d9a62505af0ad05538705a3b2b17c5baa09c148a6a4985a2f8dc500d9d82a891506cdd44c22ca8d434c13dfa722a999c255d48a221144489832b331a62b12888268a0b5e0d8028da288a3f6220082db922ca95a45050adb907debe9cad8d22b3a98b2469a869ad052b875b))))
(br 154
(k 6 8 0x7352b01d4e1c116cc74061fe0a4b410d241daa6060261fa1da0f2a022e283829285e0bc1c14ac0995a3c7eb1b9e4071345b33d)
(br 158
(br 183
(k 7 12 0x5a370e01fe364a4579598453504a8a0f51b02da97203acdc5ef0143d4b49421846f41d6f61e12b0e3617f1b5e0d83fc3cf30a609143547dc872b2d17c6d980fbd78da1c0bdb92235e4a5311baa1f10d4f61046ca7aa3ef660a2617a230e12a4511871b06c0def84a1fe1e661588a0bf51b5fbe0821fac9af0781e3f72b1d234570e2204b111f7b953055b)
(br 148
(k 6 9 0x2cc4c921242f45b35acf8791146c49adc6ccc3f905af06cc91282a1c49178c9af0522d9898360144f244587b511)
(br 155
(k 6 12 0x869203c5354dc96c040c21cd4041c0f03c0bf4fed836a1f70bd1756e45ebc80bf724fc756d42d0f2505f920e83ac1ea0083ac013fbc92d1310f6e03805872f3f95b11)
(k 7 11 0xec1f5e80e761464888ec920a2483514c14040c00b92263ea51dc83d686acf8787f16acfda952530b3a3df14dec1cb527b88801c916801af27b93a012dd505e760ecbdfc4c15387f31a1e5980d185359979921a87ce0bdcf89803c386c8d055313dc2f2d6feedc2287b93dcfe402a2803be014bf4af24443cb382f0f339f5b5f))))
(k 8 13 0x2235422be3d0f717c7a5a15b0e3d0eb2987a1f9f51014be0d4cc3544bccf94c351983f93d21c7ab20a566e0144d1e1e878562907b1e1497ccfc18534fc7a889f10e6ab31a094d4052b0ff0ac5395829e9b829944621fb060d4c53f6a820885615e0ac90e0be67c061fe01e0af8f4305e614fee00d7c9cc11a87b677fa9e607b822b850f6ccbb40bc44af2b30ff1e4f4dc1685abe1d0ff05a251303ba779853d51a97b))))
(br 154
(k 6 10 0x3d86a3da9918cd500e9fc879ba898f6879439a87a0b320e4e88f05491ed1e353127807c8ebd9531e0ea22741d63a01ed7ebd545b317cd259ad7554c21e55669e2546c07351da903)
(br 158
(br 168
(k 6 10 0x5983ce8045a14d643cc1935202357256474012d0eb00401ad1673a2cea40774a99503dfaa0cd4d3bd52b347725983e4075a49680ab31d3d)
(k 7 13 0x4793ccdddf2cc3d05e91b26a4c82932128799fcd68d903c9d0e6a0745f24aa78cc8287c8038ede8a65a17c5fa3131e8f6816ac97c3c0350ff2d5900366825ee03df81f25795f12fe2598088e1ebe261e6035bd1d33999f03e4950f301f27b1e03e4751e920070eb9d03e5ec740d6a7747b1f7a00402808eda79c950028295131b0040045f36626823d9f2d51))
(br 126
(k 7 12 0xea20300a0e3120af4a24a158adbd00cac14f421c44bc0b21e87112f27ec8051a83a88368721c0a0f967805e71646ff1d479a88a7c3c2b052e11f967829ede8110f0951abcd4aa82b333d030eb019bce350f91d01fa079fd8d9488de80d43e52a3b7a03e4148735070c66662a20e81ed451103c0f1ba9037b)
(k 7 10 0xbd1664a095101e550eb17c240c5e878074c6cc4dba95512cd0629acf540c01feaaa2f2130e10334968dd4f3176de8782604a3f37a1f660192aa21e4690f0325544fec0123a062d51011ba97b)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x8002022000300000080000000000000000000000000, 0x80040000008000000000000000000000000000000) :=
  (br 71
(br 120
(br 179
(k 7 12 0x958db6694f93628f942f555bfc5a7c6dbfaaaccd6a8ab1fe32f5e10f4d57d28c17cead5c58fa934b86a1c182e3863ce51c1f63c2fae38e1c2045dc50efa4785e7c07b889425f217cc0869c9fe8511475e3c2a6502ea223d040ed17bc19cc5817511ccf821a8b29b6721a10d3e5a22ff36c256da77d0935c0beba8846b921c561e7221caaee2b3dc7)
(br 144
(k 4 4 0x1f905c173d8b35c5f3dc7)
(br 172
(k 7 10 0x63b9a087fa650737d3fd0be5463f5c2a068864584c0fd0d52bfa885ac3eb81f745c184be87f0fd2749e7f2f9329aec70adafc31e7a420e687567102b8a2f939bfc84fabcd1cc4bd5a1ec83fb3ed1ccfd48bab7f17)
(k 7 10 0xed3ce6b840d5c843c27e62382e7fa0b892ca12e60364c2121c5c2886c98fb36ff63ea7cbf8fa0ff5fec411fe8fc9e804a0c7cb863889e8639f981da0f77f113913a5dc43c3d0f47e443918f40c11c7c4ac833fb66d4341090d5f06fa0ff75c40a3e0c8e3fd3905fa7a1e8fc9f42d5fc45f21da5ab28690ed92e088348f418308741390ac411f93dc703a4fc43b4ace287393fd0fc5))))
(br 117
(br 179
(k 7 13 0x1743059e9393fd1355c26873d2b25f034fa2a01a862b3de7e1186cd5af8ba5642887d865db0e435fd604be1ee1cf642e74b2821b2f4ac866be888570d65810669fd89ab8727fa07da1afd080f3900344f64be7a40b437a5fbc2f9d51b21a9de2a07d8657d01437a56407eafa8b7fb1443ecbe40bbe93ccbb6388b4cd390e544360426c340a32bed0873cd395f09)
(br 172
(k 6 10 0x6b9aeca0f23c3ec790804bf878e17f8f39412f837787b9b6121e26a83fd7dd7e95907ea3e06b892427db8839711fa8f84c090626ab80a1e22c830d390d25dcf050915)
(k 7 11 0x1dbb3c22a810063fda15f1f5049300d3ecdbfbfd83fd732719b9e9f2012feff60779fee4c26a89f53e43eeb93ed872270f710d7134fd4875f0e2b83dda28a4188e833ef20f45f412a685417d14e402af98277b83157d115064193e51c8d743e8a8ae9a1f4ff50605d7db20c209767fa9d67de0e60f445f0e5043dc41490fc5)))
(br 115
(k 8 13 0x8f0c7c409605473c2d4384552904bdcc32b8b1042080cb8f435145062c5712e031e08c2547873c4c1c93825b7139685fbb64197613862acb452cfee18fc83e2f97a8813fd04b8b68272d2ef6c1fc31f10bbc5a96b0c7e410a08febe4303f52ef1c49d4b023e5ef0e204942d4b4023ee194b47f701092fd04bc2024bf50432424bf50ebe5ea04302e25087dc8e209b70212023f9efa11854679788fa5df72270c151091f6e44e5a0bf42fa3dc3c7)
(br 118
(br 144
(k 7 12 0x28417f1c074217f1dedcc23e1f1d048717e843514027a60cd78700c65594097e848118a9207ba186847797307ec6ef3fe17b7d10f1e277c08137b3961d7d44091171c83049758737b103c20bbfc7e82609c998edb3de7e20340d9309a73d)
(k 8 12 0x6392428c39082286e382ff837d0ad0606bda380306851034ff3ef08efa20884343dc0d03ed7c832f4f8a0b8393663f841a0394f1e16cc7a0e28c60be1ef43c217e8434207a47e6ca17e1c7b1e827ea1e1059463c0a88ca1a20882ca197648f20595048151e98305c6bab8397722e387b817af0c781a0f1028226af2e0bebaa20d0987006a759fe381a14e5f302a2127a07c5f20f391676421afa0545ec3eec886be3a55d1e4365a101))
(br 112
(br 102
(k 6 7 0x33c860b465413d15034249e96a683fd6dc08b82e9707f61a088359404328aa040f710e7fa5f2035f3f5a1)
(k 8 12 0x9aa21cda54e133d0653d517fb0691f117bbc8738b06bfdcd8a1139707a9a470343f20347e4453501a56351341a3f29d7a22687ba5e9f143d0f5e48e268cb42260ca32d0e78984d1f90267b26f3b62689a20596844c28eb8571ee42eb0cb72d9e31bc44b65e94e815772844c289964d2ed2288fcf08e9939f0549a1e97e84369c0434856b9493d01f93f3d1376de48110e42d70e6cadb3d491a5b612260f4adb60f707c377e4ba47f47f8b94f89eb77886ae4c24d797a72d))
(k 8 10 0x1941ea10737dc30fb720f2f905b861a21810e56a05da7eb57d2d0736a1eb223d44512d115028fc301a8a05f2770edc50be63ce43d0436a5df402be9a23fd41d3e286d9cbe94428e3a9c340434c193f4e195a71c20d3fc41c984d38683ee10e4d521590ff605f4b406914db0fe436d502f60285abd86e3b2e186d8881f5ed0368cb4e40453c4830d7bc30bda432d3fd0fe2234415ec878f410f3d))))))
(br 183
(br 172
(br 205
(k 7 13 0x23d860ff95ae8bf2391f087d761c49740098f52f5cf3d1c95bf89607fcaf44652dd3863d70f4af3c044fb0e47ca729dbbc2fae79f6bf8cfe31ab9e7da33c29bf6977d19f58082802958393eb890113ec4f501518e47c1ff5d2705b051319e2b4a0860223f3d8fc6d216c05059435e3ad6ce66c299c89a39c12085723d4c1ff2b07fc9d7e41ff5f71535)
(k 8 12 0x7be3e297d98a63abda29efda708fac7d1ed3bd9217cb9b778f810a794e03125d03fd819fb007249c2d87799e63a7f98f727a07f1dbb9817d9b19e0119e3fe4e0be346b61ccf40e9e241f5e49bbcd40f71f40a4e0f73c6b7fb019b1fe305f6e31f07ac9a33eb0d7c519754046280f18e67d344d11f90acf3367afdb568626cf414c0c1a7f62a0f94a152fbd10fa39b2b187b05c10f702b9210be868bbdda9cf5ac5be787f21dbd39a2ba34574142ee880ed5b89ecaff79f361fc143ec735090f1))
(br 144
(k 7 9 0x1ecf41a6857c1e958040f157b1ff08c0a6b9e809d0af83d2b0abd8491ed651ff0d0a7151e918a71aa7a8150f12fb02b4e3e3fe060d17b3dd7020e3adec56bc67e89e8ff8098f11e67bd928f64e2a3d237d)
(br 179
(br 205
(k 7 10 0xf6dd61aa31935eca036048fc523c94813d86dad88c7d78c50d1f390cb360340daf57b478f80d7b28e3c1ed0ea7e343656903497646ba1e9cba72e88cf3d0ff9591e3fd07ff1c9c2335815e490d956e6c6b8ff95c8f233541)
(k 7 11 0x8fd9e503850725943ec3e9d62843dc65c920465c917d465c90f74eb324c93266deeac10336722202ddcb9a0e4b2b89b20480d894eb7b1f29ca1cf1ac7e46a03de3d048fd92857f978c28e3c518356ded04ab5185b0d082b68a06bebdec8c9e3192be2ab0fb6543))
(br 200
(k 8 12 0x2ec5bdd9ec9c1387d83c53c2195bf8d9114ac9c7c231ec5445413511c3d0e5043c20eb8878410ab856d78e2b80aa61cb5868d6fbb60e6741e6c8778422a0ae4c05d13d06a1e8203e9d73a0287881f7d20f69ada40153ac3c486358141ed35e8ce8fcf08d7138174405357d07a9a1a93c7a28c7c9ed6420279d39c487d8279d3989d4eb2b1f09d63e6a2a074e6788263908ff827e917dd0d4ca70ac7e40d3fb1ec3cc03e9235d)
(k 7 10 0x44ca1fdfec656b8acbef6c4b0acbec4b6394eb6ff6ba3f8223253d595fec7d6c849d71106b0f7c724b297d8926397d83297e8955dab6537fb5d9b194359089e221929e424965db0a6422d8881ffc7655d27)))))
(br 225
(br 81
(br 120
(k 7 9 0x21c065b068ab835d8f88a91f90252cffc1ebca1c3f24382187c5032e44b086fe6f202b611c265da176d78a1b5026dfb0eee1b1243aec7100f964c0fcc3b5c44780f297a8a125f6ddc97094b070d580c985587de2817ab019743b7)
(k 8 13 0x3ddb9189f8f2b902009f63c21b280170e79f63c1ca3fe031f57060f88621e1085f4210d8723086021140624730e59309015d5b4100c155ec121a016256e4b5e0481a00c357cdec00d567b9ff00d7cc360c21808e50321e1d091802c18b624095d5b01409355715024eecf0233ef1fa18fc8eec505da7e27fa174fe0c4557057014f119f0eef2605890121e200f28e5c92f500407daac075c015b43b73d))
(br 69
(br 106
(k 7 13 0x240425c5f14389f9ce92e5d07cb63c7b0124de6b1eafa4329f9b8b9461bd8f80e48b92e586db9b2ee38b99b2e8285c9684eb897b011f0eb1862d0303edec7e60b44ff9758e544047e04790a2658ed3cb8825091543feee5b81337b650826e40427bc1297ab0f118e4965711c47cb404e69243be3c49ae0491cde18c72307de5fab64f95d73)
(k 8 12 0x7d281e25ac3008ae2314207a871f5c01465af01a11ff2855c2ba7c720247c210810eba871c7fcdb5701a024702c604d3e4db571f404b997e9c847cd83fe6b8fae39865732d0e6f664b283e6bb8b9604056c007963c2fc08031e19604018f83e900f80cb8fb936fb0e004bf53e48d041253bdcc0d3f15c07edad8778328084b86465b7d0043893e44e24069b63eaf9b1e3cd850e1d59a8ff8b60d3b6a101570515))
(br 93
(k 7 11 0xc01a589c8c275b1c5865d12e01b916d752c634b9149e241f8c65b63809384527c3011929eb48ee272d31c715bdb027ae23c39b1f11546b92e5cfc4f935e6cda7a358d64635851b93dd71f90c3833689c8c211e8bb83634f90b4012192784973697ab5be817891aeb0c07887bdacb40c2104f4b0f1219680fb27479527fa559b4454b43015bb7)
(br 97
(k 7 11 0x2da4939b40056e6d2d0497259b5ac2d9144797276fd004f08fad63eda35a5d2811b19047e4411f043ab41c707d6b1f11c5da3ebba49387124cd936119a9caba3f22d86b9b1a9f9ae2308e04235f209adf4bbdb4ffc078fc8ee728fcb58826a1f43f2924e18cd67e27c871015b454bb7)
(k 8 11 0x33496097561e21747e52fca72e181e25a3e8e6ff2e16697fc0fb4b71bb394d40759cf0c017107881e8f7ae80795b4c30bc4319eb6d3cd7bb9b0f427230544f56d1ed424e3feba08b87760021f73a2a4bf404ddc1387af77366b9ae82048a9a8f88c3bb16dae318637b6d9fbb6aee6c08e3b504a11509ea72a7d9f69d21b4547c0fe53f50f6823267fa4151f0be1ee09e5013ff09f246d735d8ca1151f1352efc7)))))
(br 43
(br 148
(br 179
(k 7 12 0xff0e3d3d8439fdcb1ed621e3c8ce40e53e4b51e0121a21b48ff96dec54709939bae07bd8a33da758f67d62a1ac7c8f8b1c734e71417c91efe1aeaf94e4ca2231c8f18e7a5b65c9027a91e3c785b7ef0561ad6ca87561c8ca15c99f0e1231cc7f283f97b3863dffa4439fecfd5d21f5e68d7c90f827d8ff8afd4fb3fcfcd710346b2d9c85b2ebc9e581)
(br 144
(k 5 8 0xe604c7a63078ff8a8c76547918fe0f408c71ff8fd7)
(k 8 13 0x4b879a04fcc235f0f40729df57ca3f221c7e2c029ae39a2a7029a27b3f1e0e53e5ba707a3f30efe3283f889c8841253dee736cbb60b792ca08bf816c7bd2595cd75c411a89ac35e0c2a1e91958682b0691ae847b5eb8ae2bb607af68fd70d6872b3915c543f141f58a212fe3645b2ed2f90780fd7f810bd40f97ccf89d0fde18fd705b7f0d364d92ed2f9479081ec727c873095303f4e6b6722180f13d1756dcd945315c3c1cc24093d1ff0d0390fc34adfc81735b152d)))
(br 134
(br 172
(k 7 10 0x2d9b6e6748184084a984d554f929c7eb67200fa44081e487781f9583c15f492ad835cf532b828090d035cf3a69c254c00dcc5612c6009bb7bdb0f1ff0263fe15ad83fec60ff8781f8184d3e4159f592506b64a3c8f3a2529ccdb170e39ae92bcf0e7a2197a4ab432ba7573d)
(k 8 13 0xcc607a723f62ba3f08ae52818f68734183992a6ae8b839cd93f6c735d65713442e7247aae0a0f5061a35928c94303f9fd2ae563d8f43c3dec89a2e0690ed82e124fe7da0f797a9c356f60687b40ed3dec884be41710a683fe3d07b4e91e85eaf73de7e2ac7fc3d97a82a7f83de9206bb8a1d21b923893fd2ca102c51f7b2f9c98e315ec342bbf829428f3a5943bf6439ad9ac316af24e69a2e02009a70d27c9e8c7631435e231ec3eaf3d0d1ffc3))
(br 120
(br 81
(k 6 9 0x7cca0f7707cac8f08c8542388bd595a43fd043b6e22054423392045c0441ec8ff4425ab65091c390914238c09c9fe83295e28b484348721c2e212d05ca921c503)
(k 7 11 0x5d8236535cb62e14afe5a420b8fec7381087140b9fe9b78e02727e2e5e43ccdadc791e6bdcc70f8fc95dd9b40944c3e2560947dde400b69e456dee158fce89e82618dfedc0123e2e3a24e9433f6f762e6843f2034f8421a563fe4e827a20263ee472787043b6c50770fd2116f64b44701790738a034092f9390f012a20bec85b8f39010b6a232ec88f1f212d2b97))
(br 106
(br 204
(k 7 11 0x5baec1c87ea9744111cd95c4106f29f2235d1aeee20c34ae9c119c87e2865511023e722d8fe2743f54b065f227f96e3cca425a08dec1cd7bc0e870c03c46f78613f378e57197447d64d96ee5a7095105b3fdd14b98e409fe9f5824e465a101)
(br 190
(k 6 11 0xf8010fd4b47d3c920fac0fc194eae5d64fbc56189f65f95c81fdafce7e680f28da4f5282d1f871d25f6cdcf7f003caf153ec7ed638097c8020ff79a025a3e0bb5ccd657371)
(br 218
(k 8 13 0x1d65f2744405cbe4446519575cdc41fedb8235d731e5b65d8781f9d0fe1a874e56a5c50ff6e648f64fb0eb01d75655c75a18722dd181a0360e8d7d40d0fd7f2b17413f455daf4e123283ccf158f6d2862a6b28094d17732d0461fedbb98e607ead0c08cff1dfcac138604c3f279d103fd2026e6579b9e68886574e4f9fc1419e57367f8e27c1b4e120b53411390af4e53874e4a758263fdfecc905cfac1382e5518301)
(k 5 7 0x3a41a03a70040129cad5de4651ccf81ef791b65fb9e36cbf4a5636d4f9))))
(k 7 12 0x437b01516191884078254c464fa7c9c80f3913e6841c809187203c9f2726183f5e3c0081d65a72ca28a7c72466183c2395c040a10c047fc7ec00b2cf84f90139a1e108c078fccb8118473dea27e22d18e0263969c9f8a60a6383f171019758febea2d1ff8163)))))
(br 29
(br 253
(br 189
(k 7 13 0x2e2abba22ff1ce9eac054d405f445576ac7bc006e7574e3e119fdc4d7314ed615170fb017f9e9f68f787c399fdb8473d5146e60eb4f50155dd14387a352ff1ef0d43d0ad38fd59681a97fa9eac28dcc1d7569ea05ff566a0bfead747bca71f3454e1f7860f99b8a4785c3286b87140aadb8756ac5f29c120503ac9a1a01ef3f6c91f75b65054155b170fb01)
(br 209
(k 7 10 0xe10ed4b0c30557cf247a5fe02a83c92ff03fe8215cf4b03ec1674c30e264a7a9685fe11e7e1cd81e92b6c1e9297f96cb873c5314fb473105871eb5607683ac2d73715d4911f8a1a27eb1e1e70b641503c303db547b6847cd9e97f81ced93e5042a3dcf2ace171872d1f)
(br 203
(br 221
(k 7 9 0x54d4150c32d9b3d00684bfc0ac7b6c7b4e4786d251f9c082d36cd9e84e1de9e247d9b6b02f72d3901a1da4217ab1c25e18f41870344f950f086dbeb6821dba76b06b216b96f6c9f282478e65a9d0016d4f813dd1)
(k 7 13 0x23d864780807be2c78821da00c097580057fcf4bfc1503ed5706db224f69c105dc2a4e1cda2271ad3e281eead39681dae2204bf2ff216dcb6404bac17a89c034ed129c15c33847d602076b8977a75ce85a39b89028f01204818eb137b78a27c9684dcfdb25421da16b9b891e072e25a518101cfcd))
(k 7 11 0x7594ecf29e7cccf3f68ffe18811715c5ea6482b28084f94b0bfdfb4708fc93e4bd401dc843b25d78a40b64a75710372e13fd03ec07de7b99a20f427c848ab98722042595073c07348733d3e47329c5b4b33cbd406e41cf2457648117c9cc9e197247fa03c33a06b1c64b2a0873b91cc1dbb22a3243b4655183b4fd4109fa8bd4a77ed9de13f371))))
(br 134
(br 83
(k 6 8 0x4181f8e01ebe78e9fe29e0cae05d100afa2ad0c271fa73f1b61f10b968cd7f07f94044f9c30903f1d65701ef1ff7f04a07ca0fd4bfd9e3f866699af61f01a1)
(k 7 11 0x51fc711f0788271fe9cf045a77f09c06dc2707e53c07d8fc89c074404dfdc7d1705da44e0996806be919ac31be8ffe197f8ae195cdc40fb4e83fd23987f3404132d9687d1ffc3cf9b09f33f60b67cb616869fd8af27ce187e21a4e281863c500ba22ff3f50b802e7f49380d2303cd5e3fe4f9c37b29c055319e3f231c7fe6d8c25e8a9c941ef27735d))
(br 120
(k 6 10 0x491f421971f07c20465e9693f3042fa3d2d61cd81208494b65cbfc418f8ee2f51b63fa23f254abc830997a7)
(k 8 12 0xe613e4e55200b0c8dec30c246af483da1e34a5080bd94a0650b98e9388ff85ac300bf79ae4f9c709bc71ff119b6a61a19a6bca08cfd47cc30fb0381000bda98fa9f27209813838f042bdaca0fd7072024617d70c133d87c0687858c050012ff0423f9f2ebfe29785024f94e87c9d2ed38e6e103ee049f202ce873050bb407f0bbd38fe88fc8d1816788f32f08388ff8e2fea4a38ce90e3f02fa17f8732d0af9a02c3cf1333c7497fb3e7c6197f80901cf1fc79b3d))))
(br 148
(k 6 9 0xa7ab0f78cf011f0123faf1e1aa1c9f2008256ca70274409b73d6511e491ef11e0200824b47c1fe808c7632e9b632cfd89f29612e6e2720345da11a3f67141573a5f243d92d21)
(k 8 13 0x10a193e50a1808447563de0e4047e3c08b15c5943e8fd8e4b79fa1e121d920043ed0c52938fd4023e31c9dcf3f0ba72fa33f347fdc6058c0fcae94f120865a6911e5bc25499ed3023e295b6bc0519372016e4fec5d03d8f847e67744092e2436daf27c80fb4ff086e50203ed0f8676dcf42ef08713b7ed3c48afa70fc838b7ebf6b340fb1f270e2024f142a650d28fb6e88491ef1038a33724040fb2787ea025f20492e92e6068214be13f37114e879743b76b)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x8a0000300010000000000000000000000000000, 0x204200a022084010000000000000000000000000) :=
  (br 85
(br 99
(br 138
(br 180
(k 6 10 0x9e4b86d0a15e53620d152c6642c4903b078879e481e60d0f72f75074fdac902fb53f51f5a184f07c978d9a62bc3c4279faa197d8a145c279781f32f6f50363f60d2503)
(k 8 13 0x30787b2115125d47505c06019e4fb41405e7fe8c990185e6c5f752f094df22fe6ca403352100c2f27b7c80f0f90189f5a6a1de189445f1a35e0216146879203dded445c0137a83551069281b7dea8250300e6407ab7a8945c248eba8022a1880143170542cad2d5bd40d25036fb0c4ea0050c5c2f8295e02171e78a3a8e1150cc042c10dcc040f3491705e17ac81fa70c7e83e7aa1dadea1781a5e2b50fd9281bb802008bc140685944218ef6ff02c49751f701a16512513))
(br 131
(k 5 8 0x1705ced44063a83bb8968b82d752145c45041de2d4b406128069ee1605b6a1359750d)
(br 89
(k 7 11 0x112640c01a6484b7758b0def7e3a812af7ccd5a58eb0a03c2c43752fb128c1e9680f1590b62c061fa4203c44dd4340223b7a198bc40e645bb481287581bb9164587889ba8778161edbed925885adee7f322f26ad2c06888123ed37db262cd40b168053f96488978ab6f72581bdeaefe2cfe61e202c9203add62c3d05888fb8089a716665ee7f31f977b715)
(br 82
(k 8 12 0xe9a8187582d4d40c3c4840322c3b9981878ba84e3ba583f7702e7e1336259ae4f18501cca42cb43c4befc171dcdc276f620121fab5210a202ac9685a0f38b2dcee1d66488ba8681fa5bb8ee1323ee55774bb70999f5003996f7b71bdc7c4bd41f11336e4cbb825fcd2cd407deacfdc06945dcffc3ff5ff0441e012b21e206dee5e80a133eb7e3e602c34790352ddc06bbdb83b0f5b96fa60b42c259f782444befc5b858240b3f3515)
(k 7 11 0x98261aea0778fe04b243c4b454d75aa64370b40a1b809dc2c541bac41df321780d0d979b87aea0b15111fb00c10c042f2f50d858279f7978af2bc7ecbc6c445428eb8d7772f12fd6e79429684cbbcd808a192ebf440f10457d56a2dbf2f0f25a05df0d70fd00ba82d3d6b8580b77151fbb117)))))
(br 111
(br 138
(br 102
(k 6 9 0x3b42c2e07eb0562060445c0ed0f78237e1634b056206bde1a86a7da01982110985af782827887a8187791215a7f8224ff3ef0ef4406dc81eba2bf1b2f)
(k 7 11 0x497500fd9592ba85c140b225d417ff15dc17e2df8285b8d858546885bab190622e4c4c018ea2da4acf40ae642a16003620a030563a08c5a4815110097ba800e99788945f8e828c9112f17af00359003b95fe9a79a7b83b891f074ee030840445f4c765edea1e601e76eee06f50f33bb72798831ed69bf0ef1ee692b1f91720f505e1e6eeea00ddc5c89154ed87))
(br 134
(k 7 10 0xb43c2c02c3cd62c1b8787587b0b02c5a620783d770f715e161e316561880f3870b17014bf16c4ac61791326052b3d01b17069286e7b035d42eb616c5d3225a285d782b07e6dddc17e98369da5f8fcc4c381d8f9685e2d8bf5725a56348c417a09d4343555250f11)
(k 7 11 0x43eb89e2d3d511716c250ac250fdad0951402a7b8732faf0ac945cf4bf0758e62e5f8fe85e22f463ed76561e1615e693d1fb05e1e62d1717e76079a18592d8b2b00fd11ef10a577e4aea0acf409514ac8405b121d459588b2b47e4ae1d6c2d9585a0eb0b444943dd434030b2063de21264750f0eb1ec425880c1083ac0e2dd4ac188311d997b110ef)))
(br 119
(k 8 12 0xeaa20451497213a877875110af450b01fa0b43c47be2dd49404a78dc38e9812f35e2f6202f43113ba2816cbe5c4a2216896b42df2a5c3ca7992a28496a4588a520925006132e4210f1a13096d4452eea1a0591606006bd61200c3e4970e1fa03b4c47b07781de9ea23b90ca31cd3dc0d0fd1103b50070e24803870fd2ed06987988979240843ec0e2e3409c387aba8127707b43e40883c4ee129e2f8a3aa1a44ae78a239e4b6235e568a72f8f3044425397b7a846c4ad8624303e587174d)
(br 97
(br 131
(k 8 12 0x6a1f237b95b3ea355901b1a0874d1a350f92242697e82eb407868260bad270bea2d0f8d592f703e49f546acd3805eeff31a350f0302c4223565a603e350dd4353b4b5000cbdbd403e54d1105e03e50b0f1342b0bebf66a8617f942c818685d6807c6acadc591db4c04436350cbe9c7e42d00d0c2d3b0068600d0edf4c3b8ee1fb5a0f05aeeea03c3f61ea02cb5dd3f40840ddc030fd5a8037775b7590af1f5590443eb279ace981ef593b0162203432f1b)
(k 8 11 0x3b8a8771500f50d750090f7c103d4b41de2bbe2205ea02163c8279e985287125f622e2b4245387e854ea5387a222eee0172f290fbf7dde6c17b7a8b208a7df282e0ef178783ef2f7778d0261fb04ee43d417c6d78173f02e9da2202e9dbca1607d6de9dde253412d6c3dc15110b83888806b3ca03f940f1ed094d16c1e088fd85d140c56c3dc22018221ed094d0ef0162a15a3f2b65617003af13bbc86f512c169fed22f683be0eb42cc49bd469771ed4d3f35))
(k 7 10 0x68134d084342402cdec40589a682d00c5a4aea1a1e02c942e02c943410842171605c241e9e9af20add41ed2105c17010880c213ac58211ed05c3cd47cc60d785a978a783e143b9bddc4087444edc130f07dc174f105392035e361583dda23f354ddd)))))
(br 90
(br 138
(k 8 12 0x110fd01df16f600ef4ffb50c11b1199a34f067165687e838070fd0e63da0db51ce648403fabe421cc9fe1d746076a7bd68a311047a32f02af8b105214bc3b402af8110f52fd19ed3fc330e7c2f607f57c25730ec468c3f47b08b3ed050ed304df250288a7b87858d32187980d23f47f392b2be15e1a710bea1a1e7922201b46b243076821c37353dc4524c90ec0d59a3084068ee49a23fa30f3074441c72888bf460bc9e21ea110ed0b75)
(br 158
(br 131
(k 5 7 0x1d602af9441603e47cc2482b9443e497868890e2883b422921a6220ed05378b)
(br 117
(k 6 10 0x37efc5646ba44e3234ab414168bc2f871b2fd1a235661c146fd58422fd97c2f6d1e496ac9e43c91a77592d03ccbc3d47905190d)
(br 180
(k 6 9 0xcc38e50769ec2c0ec6cdc9fe5bbe03d2ed33bf6d85a324a0c81fa0f93b9987733df10e32563e63241e7ee1901f2370e05b3fe2caf4360b0e17b41ea4f70fef24b4677c05bbe33920f5250d)
(k 7 11 0x3461de1e60e5f833bb2fc32dd053f7017620d4f30cc0119df2d03cc0d8ca880762cb5447cc0f4b42c1996a8d88df190d0eb045879a085b8a32067465b760bda30f3070bd3519d186619ab2ddf02d198b0d32f107a1ccc8b191f321c332f15f88bdf43b1466c422c8c420e8ec1f78b2d190d0eb2b))))
(br 162
(k 8 13 0x1984914ad03ac8c3983f4b419291d2dfd10eb0f250325e22ed3f7a4233d8663fbe2b4be1cacdd0480759e8da14661ce732d3d0487ed682b0b6ec0a661e3fa01346220083c4b407aa983b42982af83dc517c5f0147d5a4e71f78fb17ef4ee1d61b8a3217309ee53055f0640f12b04d84ac82883091b0ca99687ed685e848f68c420ac8ec1a30769fc92e2b29d4d3dd140bc154c235654d2f0e7482f9fbf4825bd3fb6f30941412c7d8a32b8f70119230d)
(k 7 11 0x4ac90778389e22a203f125190efbd15ed211c58991594801494666446c419ad8298e83af6641988d8a88bd97410237a439144616e4a2b1999510ef7b073199901cad2e1a8b50f32d01970b9cc9b8f98532d0a77a1486f8788c8460aa65ab25a83d2c9695837cb79c6410e1fab25a0aa716298560eb02d0fd055359070d21))))
(br 80
(br 166
(br 141
(k 7 10 0x78734481e6525f0e0cd1f90d9781bd3798705014d36eb7de59c2651fa1d6e6268bb439cbb4fdeec689e5bbd9a5e29e0bbeec792f112414dc0517b9e4010897c38c80ca5d5832b7e700a1b094389ee0f35b8762fca1dbe925ef7fa603e5a622012f33)
(br 138
(k 8 11 0x42921e60386c0be707c946490759a0e06e607c8e6061da00f9353b156664f490f30060b011cee20349087a73507c8b5a30307737ef00f73b01fa664f490f3006dea1dbaa00e5e2320e65e2326a2ec2f053d03e406326607c80e1f1439c6ee687c8c97886880f3406e64fe79a5e2326a2ece7053d0780aa70d95439cf683f6fdb6125d84a06326602924c1147836e35077465f9a2e50c3497813760a4d65f343e40bf6e57cc8e17df85e3231038711)
(k 7 9 0x28c3e4440dc644400e5a5eaa35a19ad8730110e92421a70e92ea21d24d70137031f301117a8d85808ad8bf11053d02c0ef7d6c44240d85c3998168db9c2c4f025bb69e702599a30f9111915)))
(br 158
(br 97
(k 7 12 0x34d2161a81a690b02d361f90546cfbc0107997e87a321d60547ddbe0eb08b6f1068a8580b1fb3d110163323530461f30c9b91d0ef5901a06c7e80fd0d1ef592d03c7a220185ea0ced86a48061683bd64d71fc74469bd6e41de1fa6b172e039241787680f95105e1eb063d0f71104236108280ed8f36ff0a3248690f18b206de4b3461083bc3b5bd40eb7c0f31b59e5034d)
(br 99
(k 8 11 0x2653408a6a7e94f442f113959e45314cfc4bd6bb1381a0a2ec0ba2979f56eb12d761f503ad462f9900c075f3889b972128a83c340181d25113703ac26ac8fa80eb590bc44664cc07bf84dd1014aee435bbcfdce71352e0087caecd46e03c2bb9270a76a01a69788b526ac8286f4817d6fdc4bc0604b7e1a92268dc1a4e044940d4d4b8491d00c7cc978b2b2f1007324d00c226e096fc566602c9497b50b206494d0d05d3)
(k 7 12 0x4a1a1e0377de408ab61a0a0f53010828f99b86e7a134d43f7401e69d67ee0f9e983e603b4594eb3f707cf4d7e47d44d9909a56bfcd050061b10cddecd0114d59d32f12b146b22f1a27eedde044bf3422da55a564fa8beff4c14f426df80d3779fb87611cd0bf4cac1695846253bdf0f33)))
(br 162
(br 134
(k 7 11 0x3a268483da7e044b40886ac828372d079817cf683f51400435677c440f32b268d82b0506c047046f7c3c2d0b63dc23dc04441e69a06928480a32f51d590f72d2686fa7b8083cc461ccc0ed3f80a02bf99e50f364383cc44008799c21da114d01e77243d686f32562ef4c0343dcbc40a56bf2519)
(k 7 11 0xeb04a8a1287a7b8561fdce65a6607f6b41496879b87e8089b8ccc856461443ac39c387e860c387e9ca254f70f0108cb99f8749788c9a87321084930eba333994d0a21d613da1d6128a17a0bc972d5fb5b110900617ec0e1d34085cdfbc26b46dc3821731469ee22128a1fa0154c29b997e26f10eb87230d))
(br 154
(k 7 11 0x6e2d2645602dad0fd11c3cb819320d62c99251324a1d697030ef0ad322a0c4b25a5a854941905a1ee1f7ab43ae1cac064b56411c38640e5c344ce993c709ceb469a78d54f8710e9e662a1da304e5875938d24730bda3229c3ccc55fb870d00553af686da87e8491999034d)
(k 8 13 0x19866872f044b40946444dc0fd05ad18387eb980ef8eb17681e3063dc1f1d6094f735e6445811cd4972a7b807a87999cc3b42d81b8a07a916a22d86c7ed681a076c387832024d4330e21e340bf34641436d68c3f40d3413d441f8a49e337a3262c64c592864c592bf78193311030ef1fbc27f28881de01abda077879ca2fad08d187e84f7ef0456e2fa39901a2213c44bc46729e1d32b505116fde3953c443bd3dc0d3404434b4590250f3305a2501191137150eb)))))
(br 97
(br 131
(k 6 9 0x8c0300612a22e35d1211b79a880d0f1114fae0d0f43bc0dd41b03f42415d691c8c2c0d40ebaacf287559458778180307bb974c07c978b04d45c1703c2c0b2368c7f17032f4d)
(br 83
(k 7 11 0x2cea23824362a0542c0b3a816539bf474471b15111fb0220081d2989515b0bc0c0c56c44545c569fa340ef1b0b6f60781ab6026b40f75b0defc6a5958088b8ab04ad0a812bdac1e5024bc088e822123cab411018494ead0f72f1608078fdb047fe36092f8d02e152f3f00c1d750ef4d)
(br 87
(k 7 12 0x9a12c3d42687a8fadc80d1f507a802c44047ec2e2a8a0065e9a1343d6e4011011fbb91507aa282a1729934266c5914d2c4d01bbe530b9352cf3820ef1622e0f78069da2f744a697c680b1f78171a66af58a65e25e0161b72077c681207a687aa58077e981de3e5ee4b00f2f7177a7e81e6f31340b0d093f72f9b05ee9fa468537f903d7cc7d4c92ef6fd17884b6f10ef272b)
(br 111
(k 8 12 0x7529c8e2a3a88e2bbe03a1216a60075696d30b6222a1152ec45c17b18092f11d43bc018497d3a68432f5b82c96d6c48b7ad2f103c1608d1417ad5b03dc077d68ea68166ff2df8c2a12961bd4fbc01d697e8adbf0bdd7ae2409aa6b12f7590835a692f2f10608f9888e82206f181ded276026f1879e69d9780557ed925a568161ee53231d59092591d0169adf3b02cc47d2c7d4231641105e997b85ee6917edb81de01a3e9fa761ec8d0c3b21aac3b1fcd4b9b2b)
(k 5 10 0x16cea14c2c34077da82c10c3407e537a916beb1a2387aba8115b1e4112f0f9174d)))))
(br 111
(br 79
(k 7 11 0x5868743e626efc3e6d2068740d1f3ad0412f2f14d810cfdcbc3f7d32f1931b0ac4995b482a3dac6134268fd9fb87a86085a1de06da4bd3f7340b00d37a42f0687cf4c4281a7e27f60590adee269f8b884a0587e8bb7042fa6979fb958781e5f816060b8792811150b83c27f9281a681602c343c4268f980d4f70f9a7a85fa4a062689a11170f2b09)
(br 61
(k 8 12 0x22c2c54170ec556cac09426ac8870ba21ea366986a0680d93af33f91340ed51ba8ea0b5ef592516869a7f86b5e67f23ab7d8778b10eb232b0f18c4d879289ad35ba1456dba582d8fe88076f274e428b222d3617442f10b25b620aa221da16eae084dc10165ee4a7736360545c289283bd340b9d82e068a96889a89a1505c9a0b3041de0591b788012f107efcbf462bc4a161baa0583e62e459bcc1e22a22268220f1018b83bb12682d3b0d0b4ff2b09)
(k 8 13 0x218077b36bce4cad0069fb92c98dabb4bcfe4995685f8fae9d3db8861d01f21347d474fddbbc4de90bc0b0f7d3590add30bc750aac8fa82e5b4c82e3b379a24564caebc1fbe88135a4940efc1287d817e953a709fb3e20fdeb64c0b6f300b8f302c7dc7d4044d1347d4579782e4d4f59324c940cac240edf8268adf9e80ab1dfd785c83d4bd0ba2129a86a05e06014d29b4ede9c0a85c44531343c57ecde609ad205d3feb485a72503bf094f3)))
(k 7 11 0x7b4f170697e0f00c1117094d0df0b0d0166e0d0f00b8db10689ebcac4d02e9a1211a9aaf7f36f534c2684a798114fdf0f1047a60353f7c3d9c078858094f36fa695e27970bdbe2f1016cb5643f42f12f2285868da98023c8acce03d4dc6ec40acd40f237b0add43bc4f4ddd))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0000300000090000002000000000000000000, 0x2042002002080002002000000000000000000000) :=
  (br 113
(br 99
(br 175
(k 7 13 0x3c5c3cec40798758a62e0603cec40fab5c581c928b818134f0fa81c4bbd3cfc4551f50f19d7fc1f47c53c9e7e63b4b113827e589b18292c53f7ccb550f29af829458fa83a5345d59163718942063de9d012bedb9383f1f10c67e473ff4b027ae2a878faa787d9421b9a43de3ea769483f6900baefa4e1f53f40f276ef80f371c80537133f78b9b)
(k 8 12 0xd49b0533806151c84f030065dad70227826c90504d9c4f03112c42bc3c53c0cdf1f8162cdc04cdc84ce056746e0ba21f603e6220a17826d2ce1769dc0f9ce98a031fe06398672937014050f10103c4e53071f100c00819b837010061f3a223ebd24e8d71616e7e20216e1f66fcd9f8c58f58018f98a674d7129367e21f58b2109401ce87f163e60f47610279290be83a061091dfb42903ee9da4fb71eb03d6227aa83ff4f3f4b31))
(br 91
(k 6 10 0x1c826274fac7d7a5a25d1d28e02fa5a2266e0a8588589d098c00647860065eabfe4ba10103a9d28269ed4d1c537d2840f9cfeb99637531349)
(br 83
(k 7 11 0x3339f786745130fbc254f118485f40c41c1f610f47042267d5ff0063ee10899421ef2f829a5308f580761217d2d43f117787c5143e634b7c0e4a694c2fa185f53e8a1e8e9da03ec4a530ef9ae0f0621e8efb9e308310310eb8620c51e3c31031847ac3c1f517fcc4076127a7)
(br 67
(k 8 11 0x4916b967e28aa615ac42595aa8ce1f8a94fbc4f05db3e26eb3f14b450f01eee11ac4313081a2d38c2062e2298398484fc41c9144f774ed13f3c1f5a71f77d01f3451f13344f03ed4d24cd2f084490f3057a47d3b4c50fa80b4ed1500aa76a78798f80ba51897b8806085243cdd21543ecd2b1290033eb4911694052c13d2ce91f31015d908bb253c51f25d282a2329a4838317d016dd60f301f31f507d918bc582587dc48fa12e7cd8386e268183fd90b016147)
(k 7 11 0x274a310f58030f5c48fb8318947026ce13c07cc0f4cdc7c43ec14226e69d1108e166fd2043aa2611d3b43c007aba742a74a3ea5e0721e8e2381089a98a4e77c4704a26d24594f3cfc4ed085fe59e0fba0c9401cfc48453831303c0fb9477d9b)))))
(br 120
(br 66
(k 6 9 0x31a7689445afeceda8a530806bfa160c9c878090d0795e0953230bb255d14a36120242539536bd78b809b38411309d1e96e432c7c4b12075c18176b686a959d8c275da1)
(br 76
(br 119
(k 6 10 0x383ec5e1a436a6b8b84710b5ed4007037e27e23ef006071d588923397723499e3f652c2928be10873cbb92d13a1)
(k 8 12 0x28452d096a7c6e1707df5e5d1f7079b9a15a88c14d0a1298f16e6856a2e7148646960614227ae68d7881449fe42c2742e5b186b9f7d784a1b351f709ca1d703227a10322a4a1b35042c4dc8366db781633f11eb1e453136b84aba06d3f43f6308a807270d81a0dafe846d74fd4304b423f64e9164a2a7e22e42c0637c58fa9a87f9cb0544cb504ff611ce591807cb058a9f8b1908a12726d4c25af1724e1b3547))
(br 96
(k 6 9 0x7dc07acb407434a0940c25215d35c7201c7684054772c720e43c658aec83919a13f11eb1b2c20343d61ce89f8989096ab94735)
(k 8 12 0x341a8c8c237ae03c5c37025b22e2a0475fb25e5dc82d018692d0d880d21037cbb504c3ef0217d703437150b8239cf2ee4af13a1b116e1f56d37c8470d949ff8078998c0f03e7c1a8386a76949ae1b53b58e2c012260f3645b6a9b785219c1d4c1323c586a363273be11dd2006a76eda016bfb120cdb98d7829b6db81a1b970903c470130d1d3130c48c24e0bff0662366a1284a7ee0392c4312295da7))))
(br 110
(k 8 13 0x30e96146c8e07dc6c1b473f09f0f0d46e940f854503fa6a85a7034470f220e943cac3d93a3aa8a54b23a280fa9a93d385e086c8fb8783da32c010ba5473f0160d27226169c54370357eb4fa10075e18a789e368db06860e819b85805b7587cc6d1549c351c8c00d8ff38fb8184be94727037be6b4a07ba4da07d281b4f106f144f045be4a14f11f7094a51b830315e626d52a3c2d89a20073a3ead1e92bcc41b0347dc578347de9c05c0c4a3ee4b55d730c2393d0b5c470d2319)
(br 119
(br 175
(k 7 12 0x27e94e43c4f9c8681ffd0a384e0e8287a08da790143c13e3b42aa034dd144d8c1b4dc34219bbd81482878b84f949382794afdb68071d1480f122705a1b107d4aa3f35c0060a1e3eb7202bb807c581b19fb96e142e65fd2ef5ff1540d051f55307ac2ef6937c2555b700f55131f50fe6d3cc327adc632ef0632ef3f028f88098a62c0d3eb05d12719)
(br 125
(k 7 14 0xe4039c8783d94cf868678444d5407c2842d090a1a969e2709736a68a2244e1e5305003cf9ca9805408197f413cf9c87837042c508f6168e821142c2a8784e858c1bb2c3c03878b802e183ee4627ded5414ce93cdc4e94c0878581fed3e23b0b1210c455f854fa1b1)
(k 7 12 0x22832461a4e9c85822ac472173a1390b124e8fac580d1900f058b0308b399d0bd10fb02f3e0e81f493e2c53cfb400f7192903ddbcbac1cc86ffede3df161f6da02c3c02878f6ae806b683c2ce10740d0143f042c1767c3c03cf86a084a0fb7443c64e45d1a832260533e82193901f7161f7858133e067a4bc3407ec4321558cfb5b46d5d4fa111)))
(br 117
(br 99
(k 5 6 0x26922a936964d82b181b4b02355b747af0fa3ee0577)
(br 92
(k 7 10 0x14a7fd378960244cc66c00db82197806ddbe4b702506086ded55400e0edd1474090aa9609d103445319b13c2d4fc4fcaa1209e9aab076ededa0dd4a5de890da0dd297783712df20d2da06d297783755891d05)
(br 148
(k 7 11 0x3f9b138d9179b22f7fd6f90e8282396aee096d29086ee09070865e3b82414025b4a4b90533411432f7fd6f9077472711cee1884b68120a3a2488f5e05f071e6ba48468eee4d89b316d096f5fb0a40e448294a1f51394a0a1a2da522f22415ff5be423938492ef68b694a0a3a2491c0b096fc1)
(k 7 12 0x849ca5050424e5294affa0adf200c294fbd14849ca5051d045212708e7e2ff862968b36de01e7208834dc4700ce443968a04ce5861204d4e2387dd149cd16d0023ea8952828a54ed0014547272941403ea8a8e4e68b69120affadf200e0607cd14849c2ef68b683ea8952828e936130474e8e0918431bff6580d2f37456f0bc1))))
(br 118
(br 175
(k 7 13 0x1313ecb13618a93f6208e7e552b192702796031f30055fbcb1f4675c25842d13fcb6317447085f5dc0aa26dcc327085f4210de61d66e268a0146483084fc4d8c3419319c412c64af04158fb8892b05b10f)
(br 165
(k 6 13 0xcfa73501ac7d386a1aa768f9a4341f821606594938f5824b516218241d04024341e6a056450d50a393d88b112d068a32c24fc4d8c1b80fb29cb1eb18c56964700f3350f1f719)
(br 135
(k 7 11 0x6e2dcb0589803190458f028985eb83d63f10d432e219656ab821e18c1400e747d23809a8148b973feb7c8470302c040b02c567cffc2900c2ab68fec2c043508e9da6d1f516eda5ea11c5c036d438b6f1f3)
(k 8 13 0x10c1f3239621f9611ebf3e10819050843ef440fb6d2ec586806b6d881eb118c34640c23a285632578ac1400cbee7465a2b640400cbee74114353f1e2cb011f5e908419050320a7da0280a2619e9d1006f6066dda31600f2da20209c23814347cc07a41f0be3e68622c341d1f3033ed6d0c14486d383d742cc308a162601df4619f82a8e1142d62264f4263365826306a061aa382b0b08616030705b10fa5))))
(k 7 12 0x3dfac2c0ba0a16310fb102a8a03414ac02dde24561f5e9368dc58d098c281602e0c422a25047b10b11c474503df9639058fb8a87d280347d7a4db8206b1f8262749b402bb8ad24459167f62e0287b0856353119d7)))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0x20000000a0000300000090000000000000000000000000, 0x2042002002080002002002002000000000000000) :=
  (br 65
(br 120
(k 7 10 0x3407868030d81d7013d28108c342c13ed4651600ed4d7810701204976a0e042a81819030fd1f4070bb40cfe06d40bccdeed4e461a4222c7ac03ebb3803d7058260685c0c1816466086a3d6065559c3ce43504802318c8bc7ac44b8c275d592115)
(br 110
(k 7 11 0xf29c4d0f590377622a9cfbc6a1994ab20d53470c186f1cd8f207e23ee5727a7c11e4662687cc010da7930b154963332d3e1a83e4e074fba0ae9a1386d394e330f151ae213f10163d62106c4d4f10f580d45115dc45034de9f5c0c7dc1b4b04d3f2b1a8bb551b5719)
(br 118
(k 7 13 0x1862b899f4c30f07cc1e0787cc0c47d9c893551f30b182051308a2600d1466ec053c83ddc0302a9eec1108050eb2fb0545522875c7d8baf6174e1a6e0682bb48a87cc10926120c8ed38427e1a16762c9860213e7eb91361828072e0de2c06069f84e4fbb1949)
(br 113
(k 6 10 0x1513078708ad381769c8542c4c030e42c3cdc318e6038647407d976b3879c85a9d21e32069a0f98450f57151101e2a0444c190f390b44203c1c4f19034d49)
(br 111
(k 7 11 0x1b1d8af05110d055051f30f02c0b130163e609d8c09f2f14643514840f0450d0ba71688f2d4908410938c9060c8783a930cc7f837c616769a186d26a138280b17d8288b1f68f58c81c0bef34e24e05a79788827a69680200cfa080e429202816714f816179083938190d1f33b09f74888781aaf87858c61094e190b450d3715)
(k 7 12 0x3a1e09f29110f6ba083b879c83b8d4dc0f5c641281eb37f93bc1fa224f9d9760506554dc3ce4191144c342c05a29ae0b26c780319058794e53a6802e7f0a2c3c02bc8640b1b86e0b11a70d1557))))))
(br 69
(br 135
(k 7 11 0xba4e0658177ae243122d5ac6cd47c8b0d9dd210142b97ac48e9261d8b3518c1a908a88c3e9b28f9bba01646154db743ec6aae4e0e1a805c1ebc9857351d016059ab58d800cb417d20fb2eb0bfc63eb248e8060b05455c135cab6a9dedbcd2701)
(br 95
(k 5 8 0x359184f9381c0a461a631ba27071a87b23050f)
(br 45
(br 175
(k 5 7 0x553c44110309f2327011640f338ce4c630c73666268c642ae4e0e2b821574705)
(k 8 11 0xbc5bb18bce049c030bce0614359c8ae9a0142c1f7ab978a8880be345818c7c9e240158f8e6c3c4052b370e457178a815330be2aae160d42c39058199dac8f07c770fd0b0722207892c35050f8597d88f1397b884e158283e6a3a6fd20850fd7085f1ac44281e25c409b1e170a050083e2b8385fd0431dace0e9da6a3a0bc440117cf8020557ae23e1c47c031fe00f18ae67850b11c0a319082a0b06a1726058e998153f58863351d5707273b))
(k 6 12 0x330d0797d846026182b9f8ac572f3c1136c47c0f6e8cc4d10ab83938232f301eae56670503db2601f13260e05beb49))))
(br 81
(br 135
(k 6 11 0x6c0406c0c04646a1eb03e6548d808fadb807c9814a4369601f3233580c983617a8e81c0dd48bfe8f211f35890023ea07ac04013ffdd0a41eb0180c483ff013527)
(br 95
(k 5 9 0x1696053701c0b121029e2ac483b5868296b2508f0720cd40b121fb91e0e054b0f)
(br 185
(k 7 11 0x6cbcc429fb8178a88807af8847ec2fab88e0c2cffe24059ac00cf919fb8221a8580f356b0541e664f919ff9381784a3c2f890d08a166b1b032166bd709b3e110360216af6e1597f43e1f50bd6dc039095c05209ac05b1550fd8bd178883a0e0143407b115e142e0e24890af9d63ea1c42c23be246a3a0e3e08e24b13505271f1)
(br 45
(k 7 12 0x23b04850fac185e64e6b8100f4f0f990a2783030644e8e0505454d88830d150b5711017a160c544458ab87b0d2ff908560a16214320f14f0e857eb8c8f9819b85e642959521fb014b13735aa8160a8593503a1b0a050b1101a9d606a080e85868a807597d85d89b86ad707122382a37570d6061aa38350b064dd5dfb40e5ac0c199aa38161642c455c7c069b8b137350527e9)
(k 7 10 0xb3ef20da40f4b01f17d91e1fa9a0623c0c2c9c068580600855835d87e80d2f31b326dfa029fb97d85c48b1cb0183eb030f81f0301ac123014eb1c71de49b7e83e7ee5f6164e6e06c2d0a1062a66dd0154f70be0c2d5e240c1030b4d331523e7ba0154f737faf68155f3830b572711)))))
(br 89
(br 67
(k 7 12 0x1fba6b8261e46108429aae05ad44b0b1cb231308caa01a759761fa166e57b74055657616ae2203d2c4b0d82c5152c451b0bc1573b096ae1304c55230f0da48fa80f0fde48d742582a5ee1e03c555c32f641a4f8597b80b2f720d2c3c17bd885eeaaf2588dd48b11302c0a550f23a5)
(k 8 14 0x215264b83cc1133f70f98369304cd41fab8573f2ad2c2c4849133c8d402f051492376e0ee1f82190a801a16e23e31202f04c636085254ab21f8cab8328903f0c9d869487cc8c1268e7e2a0e313c607c6243e6b3820ae3e27e335204c1e5ee19dd9b1743b13174763da15c06221de7e4dc1b87ae80a9f9498b00ec8c344557478303c0f2303d5cb1014547b5dc93296140b73120c82507aa47dc0b45571b4b))
(br 93
(br 67
(k 6 10 0x176201d6158bd85aad28b52120c1e72177244227e947ac55ac2f300c8f8cd84b6eaa2f3a95701a8e25d747db71740f8ab64bcc7c6ec018bccbbb202d74340d633f23)
(k 7 13 0x2a406e5d4a5de11202a7f125f74b0a19034372f6e2aa5c8393032529da2a83b2f120ca78f8dd858a7d28255d08cbcc7c404f156b119f9ff815179b583f89232ef0108c7757050929e32358030f0ba061a472e96164a40206d5d8429007ba3c2d540b260dac97d82a42d564c7fe034a00b232ed3180aae016ab821c82e0c3ddc1497da5eec52d48aa2f357251f19b))
(br 101
(k 8 12 0x1527e36bb9b0baee15c14a91b3f25eed2c548d8261b9f3305dc1983dd826548d896c17715237763ea11ae9384e470d80df1859d8011b4906c2b8dcd86b0d706d23696c25de00d712c8fa8aaba8e7d0d8a93f1263ea61830fa1b03e6261b836135184ba07cd1c3726ddbb9b08eae1355cd636965ee04cfc3e91cfc4709c19a857054b0bc0a9a8f689744868940ab4aba38d6fb762684d8310aa846db05d8386f1a2a58d76b7d049230bfa42d6673f1a815832513271f1)
(k 5 7 0x3651c57308c93827071780671139629e6119bb)))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000090000000000000000000000000, 0x2002000002042002002080002002002002000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300080000000000000000000000000000, 0x802140400008210080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000320010000000000000000000000000000, 0x204200a002080010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, true), (163, false), (171, true), (157, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8002022000300000080000000000000000000000000, 0x80040000008000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, false), (155, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8a0000300010000000000000000000000000000, 0x204200a022084010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, true), (103, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000090000002000000000000000000, 0x2042002002080002002000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000000a0000300000090000000000000000000000000, 0x2042002002080002002002002000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1.result

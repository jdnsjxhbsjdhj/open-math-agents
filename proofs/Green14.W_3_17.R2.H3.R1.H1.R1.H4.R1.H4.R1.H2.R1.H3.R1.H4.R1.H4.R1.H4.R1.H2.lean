import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 42779 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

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
def choices : Nat := 0x121a05834401d040c3f8140c7c408381e0d00c0311094142c098581c20f67fba1e40b11231d411130820efc0a40c26e242856023477090d2e4763d1faf57c85de032730647a976a191da306f38050f116bcc1e36220ba121f6b09c1a7c680e9b8dd5cbdc84eb1987458ef6d0e054d8109b9ce797d9ec36e56dafd9c25443a50ead71b1c90b86913cb0c91797c8a396138598c82030194cd1f08d12c628b5d644a149e062901e27ceed9620dcba8d67ab9424c3eb4d86496fa0d0ca42ca7056475a9d16065280fca6462b1a1aad120b04c0bc271d91e524d950c4711aa10f43b4c1b17c555e9c8c24b2baece0634a2e8ea7e37a8d8acb2f2294ea65b1709aab352953c5a57a895867502dd624347199669a5a16d24a8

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
theorem closed0 : ClosedState 279 (0xa0010300000000000000000000000000000000, 0x2042002012494010000000000000000000000000) :=
  (br 125
(br 117
(br 126
(k 6 10 0x3da1284a4d30105052a20dee3b1bdf8f440414fc34a28d3a6023d6bf29230b4d33a3705a16c7ce9847a2a70a0885a530f50042903fb8f35f50072c5664012d050d)
(br 142
(k 6 10 0x1901405192cd1234c0415a5ec1b4ee462545850ac530f50116d29005a4641083807fe3f581c5732f4c0454290d30129931425224f4c0456642d8a8030ff292845b015777050d)
(br 146
(k 7 11 0x77005ecfc1f10888a5f28726c1715c15d3013be70d001050d01534e587aae9b8a22c5dc15370f502a1ea02a76020a1aa61180a4216c3828c396ae80a5a5ec43ca129a45a8a0298b260da9a4a8e0a5b5a41c3fb96852d2026e01e6762a0420a2b320a5b5a4052d0d19)
(k 7 12 0xa7b0c811ddf8d143b88f2829991985062f3c98cae8113f0521eaa60046d0ff005bfc1087f9fe8a808b694cc9a6d23234fac02008a8190649f2b65217d43fcc75717c4409487fe9884566414f183ee35777050d07a0324326178a4980f55d770640ad2520ba578f94506c895dd101370004b61c65740522d6d4508f96916b6808c80234819e593295d3709))))
(br 111
(br 142
(br 180
(k 7 11 0x7c2be70db721f60f6e464050c80ad2a3056e20f4ac8565ece73488f315518286d3d348c820d5d080400c5b444ff2b3d590d196520f67236663d02a3ee067aca413fcafd6b21907dd6efa7a1060cf757421467c37bf1a7d9ac1a07a9bdc323e66885605a17b0127)
(k 7 11 0x5f212841b3d570057b150e207dc15ec56876407fb88341906decf794779e815ab868be42668a142f6ee2d07b0fb8a9583d97ce581577a13b051c53e02bd9384f83cc37ac3445ada1a8a1189c5af632520357c4e3d83901e7265ada1a324a16c9c5903f4b205d57b16c0b18e5a53aa1ada2b605a7a1a27c77f71901))
(br 152
(k 6 9 0x5d1b148051b14868241e968123205232da1482bd8296d02b95839eac815839e8286d1805292e84502b3d07a1590d41)
(br 167
(k 6 7 0x35f7ce8020700f421f7be75c49c1d6b21a0e3bdc45f31f4ad64333b460024e5a05e4f3a0f9710b46b2f0292d9da31909)
(k 8 12 0x8a0e0d9075971a100813bfb83d18148c92807e706574040c3d006e4be6165ec297134c67acba03eccb277b0a5c4d300a5ce233424662b953a2e414023d8af720efacf652010f907aae09faca45701ef01e23f8a1a04e025e08ded3c29032021f200f7816064e40475949280f9596f070d030190521275ac0ac216bef1af1674b420c7c1c4a0f918ae065d61f32dd907c2b0507170da31b))))
(br 113
(br 142
(k 6 9 0x728348204d19b320868cb8b44905ec943d02c333fd0d0f40293d0a083837b828b28f30d0722c07fb54374f83b7bb4c15ec07f9bfdec3d01f4c0b330d1901)
(br 152
(k 7 9 0x3eca5661a0526e715d0904511072e8254f019616d0a415c5ec0a464252f6d1a60f661b4608a5a45b89b819a7a282514c5815c5ec370da6e22cdc070fb5f545116fa779b4ba6e59710d41)
(k 7 11 0x40ddec0d469e014dda0889467b197110a7ba31ed053ccc1a776597103f8eab22cf888208893964f61498e6d2f09b4282e21ea0940e227b082de03a7c44dc7b594f32c20cf841c77111006a3070046c599740d34dc07b80e225eb31609b661fdd35b41cd350852011b23002ad8b14803ec1c44e401291b01c83b68b84f07b34d03190d)))
(br 108
(k 8 11 0x7a84d2f88a2f212320668c6cb48b041374d0ac6e599f0f5002004ecbc62b6acd340c3b34cd37f72f23190d147760eca422948be8c14a2a082d29090f514636331eac97221cb42459f4810a2b6acc368c657c6f17c04afa7b9be641703934365f51146026a5354430946a4134fdcbdf67c510dc5e410494af87a82e51802a30933701032f0706d359281825341a61ae25ea308a4a08c0d457129410a4257e2c0128db429198c7452f091953)
(k 7 12 0xb90f6d31572420781e42d62984a1b037b0a68250882521f0a02967a10080c46f608d4c6c9d0024d513d8833ed0b8815b39f402f6a6826605342820fa1ea0551005c77586f75f13cd58537342420e0294432021e4e07c05d3014de0293838150500fb7a783967d6e200cf8d80aef0041480f7cfb14017ac6c05295f230d95)))))
(br 135
(br 117
(br 146
(br 91
(k 7 14 0x5de1cf349829f19f4ec52f18d8b80dc7a28ec01df576940417fc340c9f47dc5da515076aa3ee38fa15717718eba5a176ae645c3e832572d3b4982ed287f923562a02260aabb260aaec32761b5544c9dae84814cbe78fc61a0a8dd74324652008ec8e00e4fb6f38680c94ae80afe4f1409968021315b3)
(k 7 11 0x8e06ab9b4a40344455892f02226da2e288117d2f0faa2116d2509a4a2c554ba5212162eeba0e3d90b935501166d90b004a43b3c8021726095b51c02495346d296901b1a03cc2c0b6128b6968c936096441eb4a08f0f5cb1902402a62207e90a222aad936a52144455dc0d228158d919a81951012d01db68392a380bc9534442f1124f35f322604049f09296937))
(br 138
(k 7 11 0x3f071df9b4a40878e4c4ef1ad8f91c296208c23935d0478e1a4208d746896869f828168097406c02b72362f23b9082d8f91c29b813211fa1485930fc23856900af20148c1a7e2cc8e14b4642300aaa150100a460073b2f2daa808bf5524d7424a4024549a221f4325a93512553)
(br 154
(k 7 10 0x4f36224c0ff04f6454145d7419064098463e08d7ca455260aba42488b3910c90815870be2b220da0b0e6919170a47d0276332b62680453262c414a107ba645f286643d444554d540043d465225d244029daebb802008c82eba5a6937)
(br 158
(k 8 13 0x1eb5671bb8fea1b22e38a828230a0e4163e1912a5207f97c8717716ae852be0a7e148bc296d06c26239482a9816aea44041dcd21fefe68985174558d216e20206971135d45173700f537290a40fca51d5c29372b019290f324f1462949c807fc7d6538e064a44d5db4850fc342ebb90a8e6e0988e7fa323e068dc09968cd981b58e1b32b62e84af59b58e1a5d9906e1f10e39bd91b5d77150fc22e38c72b3fb0d471c7ce1c7d6da7f659e39740fe7d67f61a5d95930521)
(k 7 10 0x10e2e44a3c282e10e1fe2f26470010b176919142423e90e43c9f381f21eac36645c14058080293e70b6033247530e30cd0871cc8380a980787055740f8ac880591175dc5d693702d5249be836c2888aa982f98581ea0a2a6919172f)))))
(br 114
(br 152
(br 113
(k 6 9 0x191109296f96650812532eab8b0111514d08124a7e06d69978688b13915900f55d2f3704d8d01db4bca1091917)
(k 8 12 0x3611370280a7e0368a2e08d0a9813b35085e4a2844b1650894fc1044d42258b5306cb3d304c2450e9c383602c5f4c34530694a37bc5ef978c9dac97e1783883978d8b8336602445a98da325e2e4a079a44cb0a4dc0ba862c454e64044dc0a1ea45b2c0b220365e2ea1537712203d4ee340a5e6997e5e2605c66cc07e72a52f1725112a6771040a7e2988d0ac8a84092a28068c948420ffa1d347))
(br 102
(k 7 11 0x4a1128ea742032aeda0523dc7c5f4c0f832d64a07f164c03b647c5c0c2510e762e1b4af2609417050ff0f95d660e0626239c617055983ff033172f666a0f8390f10b8281319b3031b0295f4154d070b2039c84d0ff038ac48d819282a5f31146c1c8c8d229cf9c43c493094555c930ac8838b83ba7ff187c4f88a99a632529ac0a3881157fdb94e267d453cb59a12f)
(br 97
(k 8 14 0x498486b03049280b410c86f49cf82d340b104ec1c5c37d88ec32ef0b644bffd88b6da6a12e06d37ff02c936b104ef8c1c04111b8641ac086b350fa9a120ae77124996dac1c0c942fcedb415a273ebee4d5d24c1c5c3581f3e30edf6642907d273b4996fbddfcc0b14b38d6719d8a83808ee1ee6444320e4942ab3425e0545c1700e2e5f126c806338762a5e0e0b716766a02279ac48e773649a35df051b)
(k 5 7 0x449661b81a1401c493b488946ac91a0b22018bc004bc477c9f3719))))
(br 111
(br 152
(k 7 10 0x260a36169484571014eb17098d88e758db4ca4342950846ba0bc9452d61202a5605230192d2f0ba5e12024b4d246526a0168ab2228684535cbd081a044765a4707677eb228a828089691e3409042feeee74a28aa9948074512452a61c82a5749592541)
(br 102
(k 7 10 0x1c03a29045c01eac8ae3420d4ef451f3049fe0cae8778d0ca9949185320a3807032503e321fb8fa1f17e38380e3680a05acaecfa08b89fa7459a44f828c9a69f1b4645cab17f827ff5f78d47dc7c8c4c4fa28133b0a8380ede0ae760e4a02a1fe2f1d62aae1f207c4fbc8c077d62a5e0ec54263e0720a760b57351b)
(br 97
(k 7 12 0x64031bc249419038b811352e877357b0333e4e046f66b620490456ea8cb0f338b79ab58086a1d60ee2411aae83b809abd8326702a520655ea760ca2b3c7835150f51f4ce199f27035cb0c8088e19296b2f0d9012704e0e060a4ec14814ec8c3b9c8493b2701351b)
(k 7 9 0x415f70bf64244981832124a018b8ef032085e5b0b24e826a0206704192f10663cc451713e95611f0418fbef032779fd97c84ea26a02460c83b05270561f200f78185607d83e0bd989056b60200a5e202ac9d82c059523351b))))
(br 113
(br 152
(k 6 10 0x5c0b97accdc250c9b4ab0362c0db2f161a322d81c971b37b3350532e5d04597293709012a112bd84bd0c5868257b08aef8b0d0fb0ba09171487fe5b1798240709a280d4517253741)
(br 102
(k 7 9 0xa10ba0e0dfa60e2609e7ce29a2e15a4f8bb33506e192f0b3662fab0546997de7c32262e07d82a6989acc2919a61745c5d44832994fb6929781936a48179be7a68521b09918154d08a9a2263813076d49171f01da6251243c9a8d33b07251b00fd688d5832c74913b303)
(k 7 11 0x4e24afdce6e020602f0f8efcb80c9c05888164901166ccdcd4ef2249c2e9b89c243adca12f65d3bc040c148483e7182c59abb32306522026a166f212166148c350141112061b801378d011270389351b2d)))
(k 7 10 0x11717c5f0da497414af80a0146ebe92261a420680ab309c772d31435e52e36093672e0b36625912490af9a93e0f85c03220089124919a80203805d9ad9ac88373bd4a4a78d84a1702e0a09e7d244c598283d46882805a99f0b2bbb335491b0d03)))))
(br 155
(br 137
(br 114
(k 7 12 0x215c48f7b23e2c51838123580412a211c14cf81dac03a609898b5327c536b004a61a558a73229cf8b2536b89518712cd080504121ea02da8b5f783594a383e98242083a7c0f5cb27000cf912516bef003b20fa609533f)
(k 8 11 0x24838b8240680bbcf609266f61e5ec04248f016dee0e13916b250ba42e070f5142230d8f7105945011181379097b41690138929808057b23c29f7cf8021f7b0d0fb3e0d87dec9c8c3bca674461707dcb714f938016b0fa020353ccd7dee20f826fa8d45cf80205a845d017d01a023e0e0a824f87b4fa6ce42a1fa0fa3e83ceb8852f79603e0e360380f1a23c5948287d3353a33f))
(br 167
(br 97
(k 8 13 0x3c8d6775ff13bae49371f4ce23c446f52b66a4e0bba64a1863900af897dc0c1c1241ea1a0201f34fdf24ad849aca8038180714a34e49524c6aab899696e7ee2b857cb9f72ff92bcacefa6ab63e8469f5fcc2b5901350d13ae21ca2612f605672b20f467e1ac45d1c0a8881514d14796095fccceb2370700961ac85b33e1c49da8dec38d6cce0e03ce85b93090075901cde3dc075ff12bca2b81d6445c0a88da950f55b013555)
(br 82
(k 7 14 0xfc1f84a0a8cbb3e987521a57a5e207abe8d3521f8a9410f51f6f11a407aaa945f4010f8d20097c97887ebf992a0a417a9e67fef2821ead21561c3b09e61eaf283862235d7695009e9e77a7fef282d21ea0017903a087ae1835bea089d7da33fcb2700c6902435809ae18010f89abbaff86b839a80747a54fc0c3472a74e34e82b3903073fa3590bb10806b2ba85c313c1ea1de029d418f6937)
(br 87
(k 7 10 0x39a9380e729aa49466b13afa4e659b80735595502f63d05e5ec049049e69502220e5808263c9c04bca5564d5a400796f6049aad80e821447c5e23ea8c3ead8fa826a105ad46a3964e0aaf635c04126ab6004d43404bd82b3907a3593f)
(k 7 12 0x51904ffbd4404d1986a32093bd803cd649d2a138bab2d20577d20e593964fc24270b71ed203e1f6b67f3a082dfc3089cb413f2701350fc00ac9a401ac9fbd86b4a8d23f9ff070b98f6912a1ea4e4a9a495073ce3d073f5901350d))))
(br 172
(br 146
(k 7 11 0x9a04dde02d200bbcfc06e420e9206e0ed6015500e02d21ac690a938d635b7c81f0f890c4ad80a5f9063e43460e7e9e1667c008380f3e1ea02aa80e4496405a408a3e5201ef08e0a0e276021f59073f0d00d051300d5f101044141c8d1c80200b38022a1d97c4150539073f1342a390179a387f8b25139076b01c055413149354a0bb3b7b5b0aabe2853707c353)
(k 7 10 0x11235800567641f7c1ad1c1c2f326c085e254c2c87f88e596b0250759010d07c1f0074701ce5ad4d540535138b5cef78ef1da384f05395f82a23868f839fd1805009f902f60260a013f61b884e8831305809383e07f6452021a7fdea523))
(br 177
(br 97
(k 8 13 0x43520067d421df7d2707d070304807c7643fc1c2ed4aed866a52294a5d95d0fb7f6a30717092be20552802c4869a80ca80e04948d6020e37103070e2026a001716f15891e24b34f1a0257dc28ebc57f6060e0e2060e2e038593b01dae3f413ac84fb58f9976259c05f435153f1f4518b01f38928c587fb0c179e9b9424018256c47d32902445a8a69860e2e017aaaf674c1c1f839aac86c838246afa5b03b0ecbe764fa0e3645f2b27defd3890155)
(k 8 12 0x84046a3520a08c840b90938470ab38627a2c1a7835652010b8284f1e2788b010b8287b79c3596906b1e61446b108a2cefa5188454ac9c1abb835014103c5723da7f918237d510d5de1771ce241010b916692989050f6bee3a514d4413df78127b250b83447ccba4677a09380ac9f82ccf818594f00e2e2c80c5b486994a38ef231f0ba177f305d7f3011f10faae119fcc4f8088f7cf4c7c8e1a908286a250799f4107c0b3fb93ed041c5c350d4be5725d01593f0d))
(k 5 6 0xb8d40392818d623828d71607e844a1eaaa00f507174169)))))
(br 160
(br 85
(br 114
(br 152
(k 7 13 0xf43cc16a603837b21b41fbe8c122b46c5fa28ba036242fb8be71dc6843b1b0ff0091f317ddb684891bd9250161114c3eefc2fbdfa97cd744c1cdc8129c87895cec38beb8c3b77c8f47d41ba983c405911101abeae30ffdc4fc5463b88bfe2f9e384f914f38f13db68c1cbc336286ccad58981a0fb02f93b39d907d3)
(br 102
(k 7 10 0x3e98da320280b2a59815bea59bfb88b3f4fb071334401ef0647f707032cc0705a31b27c325f33bc01191b27c4b421b494b301f62a160283e58e2789efeedb471e607a8148b02bfb8053f4fb9f1b40b5702ccc6da319072f)
(k 7 10 0xe7f703d4321201f4c07efa30dab351bfb86d9def0243e425072f07eef01eb460ee219294a5b314b22198d0fc0583b154b231204512a33bc8807a319051b4f004e23883864235062c0b190fa160e26007bcc3071b0f4458988b1315c724b3ebee368040fb9def04c3d1fd15e2e26da31d91a1d8557cc150fb0b072f53)))
(br 116
(k 6 10 0x5f130273ec5a3018be04ecae84f1b16ccc19b88dbe30fdc444a7892dee1229e727fa36422ac7c1f0177dd3c409ab878827661b460e0dc6c33090069b83bbc6c07330301)
(br 111
(br 102
(k 7 10 0x2f2f8716d017a23602224018b9f06d710ff5f1318a2603dc058b5d04c32c5dd0b0642f4ff1279e3c02f9c041f12804bc894589cf81827dcf81e2e20e22da78a116ba9f73e260bc3fc5d0e2de2da458fcc8be1a1455f4108b1f32d04db41fdc4f1c136d41116260f8d8191f2d36f58ab2f016822605ee37e20acf43c40197c5e38e21c5fdc13df74f16d07a3)
(k 7 10 0x1462d211b010b883d199c2815a8abe26460ec074fb7c88dc4ee0609405a289afa0ae9de5183867070c823050142cb44c070efd10123015a79cced18d80085824bc159440e199da33327))
(k 7 12 0x1b8bc1c0c09849683d105241321275301b898484a2289a0aeaf81a9d02d02ae834042ec58ba0a261f29f07a1a32279b46cb1eccda1a279161a0607e84c8509f641f7b6820e1b812015c5057403f50514415f5025c78b710d5f69))))
(br 90
(br 114
(k 7 12 0x82067be8c91389463216c0c1b38a0b22028cd18da783216e44710f5511260e6a841df38f493fc169a26619c60a36a62980f555a940f5053b058120581c9f39b2013df05d9208a82c47cdf5c6a6058cadcc81b03774301b7380b73a7b20da8aa6826cb1cef6da35f)
(br 117
(k 7 10 0x6d3b13067acab6285e60ff0a233b226ba30c941be18144d1436815f40d1901b2649370707913914e815251260a26ba120d8fe1feb06e19935d07c0d2e8b57cc07cbe42dd5712ff5a2918023338e6f76ff18de141420b322a0073f7136d02f33fb07c7490d41)
(k 8 12 0x4e9bdc9c191aa32465a1388c6c4e8c80c82665f0a3192d00e3e13fc1c076d410d1c60e01e8c64cc11632264609c1c07f17ac0e1b4609f147128c341d076c07c341c46056570e506891f270700e3e1b463601bb9235d044321abe7e05f051309126264601824099c405c5a30dd904f371b054343d049114f1b0dee93b60f434dc1987a81a924e13c3b7f37d2fc444f3753a30795)))
(br 95
(br 114
(br 117
(k 6 10 0x2c19250224a3b058be38808be0e5e529960f8385e0789d8082cc8a829be92b1495e714c05c38cccc9849be83b2688a9454940b0ec14059da980bb81c64444dc3203b7d01150569)
(k 8 14 0x955c076c80f463e0c97cc9fa1146e2518c838161463fd0728f2df46ee20dea40280e82fe6fb3e28d341632a65e0c83262c7d93fc570fbdc8281b29a4e3e37894f15c9a088dc1cc319531b095072715c0e51a6a98074f74384d0711002dfa2f746868c8160be8d5c82104ec110ee2da42fb90668c1dc4cc22532a12f34da438a3c1467460e21c1ba603ee2a0a366999dc8121f54c5d370bfe6e0d192f255f))
(br 126
(k 6 10 0x332703433273f36d3e01c13d34449ccc1ae201ccc01d14dc957da458889c20dfe3e22fb7a298682f451274c6e538543)
(k 8 14 0x570d06402f1d2a29b6b8a186cb8b480edfe455c50cdc09f617dea51b270106eba05e664e1e4cc3e6f3a1e454373b0df6c3733010910c219b83e0f28a865e1a0dc6cab0dd14bd7494219b80be4cdd0d7410cbc542695c5e87261a0e2540def01abfef22a0b01757fcdd0c54bc3b9380ae39a52ae21902d0c3403ca80b154308692d26e360861bd60c88a0b43ad3301031b73a270681fd80507628f993ce86ce283e0e0a1a7e04d1f0d0795a3)))
(br 75
(br 114
(k 7 11 0xfc0bb0e5e4e07dd18c8a3190334644b7c9223e6369e0da135fdc46d4f071902f130f989a223372be1f5221bfc270e33320c89105264644c371783c9a18179fe86f33221626f32a38b033460cccbfb9163fd1f83237134f906d19910062e04a33e93e2224d3cdca319bf05c8de2e24bc179380904b102763c60ef3e5e137d057f353)
(k 7 12 0x176cc0c82922e93826008079ae8c89849697c01722920213a5a00c8974dc24014281159c4c6419eb02d12a285e0f10737935d0301fde987da4a0a18a320c28537720ae832046ba5a260088c6c9cd18d882066768ccc9cfc29d18260909c0c04008485327035d95))
(br 114
(k 7 11 0x1222e4d25e0fd18c8094bda546321e8a31f270038897ef8057f3649f9071fa3191b4f0a3070beb8efa51b8c077d111bc8803f3826c892b484b725e0d80a3fb89ae3653cdfd3c1e8c657c027f38a87ad25f7a0a06f7532023dbba9907bc2028f895a4bc650c045916d378b1f8008da845c9e9355c1c92999789a26d788071f598d8b6df36da3190d)
(k 7 13 0x13a030020602d456d0319430da120132d096d1907101230e33a1221837bbfcdeae47f6e28292d26e689c471a32088a011c504299b8182d1b5240c650c208884311531b4ae0fd1b68c8d125c6da06327e1a01a8220cfa783e651868c8a61054d270c256d8cc01f6dfcc7c16cfafa801d043edc4440d193f270e34603049270d0921a060e3bc6c8609002a1918a86e9227030195))))))
(br 165
(br 85
(br 111
(br 163
(k 6 7 0x24362b83ea820908a820913ea601db53d54bd7c03d1803a9a7fcf827f87f83807fb8ae82b717b2f5f0f)
(br 99
(k 6 9 0x1f4275a1e1864ea6158781587beeabd81e0691a1f5a3222c3c068194629cec2b7d9f0f1f70702b856b4ac3c2296c35047b095f)
(k 8 12 0x61b558a5f0bc3e6698cf54272a8061a01a8c6c0314cf603a3331edbe1ec0e8c3c1c0acec3f141056c361a158092b3f7025a5ed7ce41594cbe3e89ea832661b43cbeec5ab0fa0e018d83ff95ea87b9109fa9fe8d2ba32dc46a9c7bcf878b61b17af85d3f70c81ea3072f999ca883327c3d7dc09a083b0f2bc50d913090ec2682be049ed8a196e212415fab03c2f8be5f29fe560797c563ee1f4bc376e07d072f0d02b7b07007143c410d8aa5ebe760c97c1f50733398b)))
(br 119
(k 7 11 0x2497bd84afb82f030701c3606cddfdc093b8dd7fc3c9c803565e6a0bc262accc0416ce54af2366a22c32116bb566a66125a024bdaa1e8c85097a091a8b065240c1c8b1c52424bc892ee2a8277d4503dcec44bc45d58981daac59247a366aa6174a756011ab8b2997a081d96c7c44cd90e56c6c2e4e5e4660e0bb5716532f35156261741e6f2532f095f)
(br 113
(k 7 12 0xe70fa6f3df1be0e060cc1e14be420833351f1117dae2f907cc5f2f9114fab10a9e7a0c80d9cbcaac01c3c0c2dcbc343504afbc8bf56761ee0019c839566a5e1a0d434f61e2dcf672284dd7b41ab5f1103c060d6cc069a97e2407c4d57d06ac4c3d93dd1a5f21903ea0e2fe9f985f6e0b5745f1a86c69c83e65dab338b)
(k 7 12 0xd06a0d9ca88f6441ea0d54c4f818d434be9200897d58cd7c198becb76ff893586c594a15007031b199c90a7a9e022fa660541a074a0112fab5f1ac362c3d4032b437f9cc5998c85f3d07a86b131e8c8d6411bf6ac7adf90243e644ae85e5f413f3064661a85ebf5796051076b1b03e7127701c453e5e04a9c1ee0d5f398b5355))))
(br 90
(br 117
(k 8 12 0x222a492f31241e01f0a925e6bea8f244352843e156c20a4868110f503cc307881c98366183d6440a87aaebb91c0095f7d9b1ec88132a926e1a83c51030aa571511c1e7e496d0b6aa63a482fb3969fa08ab15124088a87bd382a79698184d07aaa829153f24ad8487219c495fb117d024f70d4c47034264f3513499699c82da391e6929a0989a23a61b8dd983b294981b7b49c3030b38115288a41fdb1db5243c370a4b7321ba485d872d0919)
(br 111
(k 7 10 0x68d61e0e2e43f141551d14b10f04af81e1987f2b0f0706c410fc5270240f43dfcc3e2148f40f3e9c8891c1c2386826b60d91449044e56e8c4101bad5bb102b49831f10f2c4151f1095f53024060d8092d7f7006097f72fefad81b6b0f86849d51fe8be249c2b684e1228435ca076b0f19)
(k 7 11 0x8f337cb089c6b04a986a00d3452365f0d4061a1ea037e51b038182414d3cef326a920243d4324886459c88646d3c195f00c2fe591dac1200d34be1ea03606d613848ca9aa8824883609192d07d0f16104d270c9d8883292032120c81a4898320be26e32060dc9c3719351b530099ed6c5cad9b8c9a8b629092765b13095fc3)))
(br 80
(br 97
(k 7 12 0x1ec24bd8187b2d0dd24d417bd824bbecedec0c04a85ed041784879094e86d14d61259c4d7d045ae49193b3527036892020612404d4dc64150c80fb41490d4300206092c4d6546b1788e1c4b4476b5f4511c4511dad7e8c17afb882be1201cc77b11238f60d19033f)
(br 106
(k 7 11 0x6c490986a360c8190702f890f50c8d86aab0c0c124d56c0026a1a710f513c010d195510441067540cad89a5e3e622296905b024bcd77c12464fa5ee386660c84c28c341c6c0497dc441c888385e0d19333f)
(br 103
(k 7 11 0xdc5a0dcb4ccd40621c04af9b834d400a290e2d9b849010d35029df87038c7ba2ea9b8499b4801092df4506999a8016d004d40df0cda0e017b0bc021a068616c5f720696c121f6bfc011f32f690340d9903550bf72035b5a42f2a848552f05e3e1b0d033f)
(k 7 11 0x5524a442fa0955ac6910407033f0d024f38186a1dc447ee03806340e450c0d950030d0f500386818aae6455407808208bd157e2c03f5d2be8a09000a197d26c46fafc59abc82f83cc343d42fa28414d7f101ef73f3161a8867101386268f88be8120fba949336937))))
(br 97
(k 8 12 0xca7b8541aae87d33036ba06aa3f21a8d6820808bc1e6a2097405572faaa5ebe155840d1559c0f15100d3f705eaacf3e622fa3397ec3e97ef742f9055676f35f1cb111543ab1dc4f01a9e2a2ea893de54030c8f23c888aa1837035f4bc2f13a8ccc175ac6c045f5bf69e228cd68e1e2150703554d1b235a3845541b91cdfaab160828e0be8eaa9ee2a88b3a35174e068095f3f00d54816ba640d2295584dd07eebe39622862a35cdb8600e1c03370e74f76b0d551929)
(br 103
(k 6 8 0x332907b093327c0d34371686abf862f8520cc1c0c35540304737031d806f29a1981f0a032943)
(br 94
(k 8 11 0x4585f552188826bc88606bf60d286060780685435fbbde10be082123e22f4d330ef4a4943066aa0797c1aa499b4922031dc8f0a8622fa4e804aea1a142fb4c5d580129b16d2be42a1bc85e254346baa9a53c6c1e2e8695d0a59de42995430322c3b3c8228b2f9690d28b0610d4443ab069091f117a6be99e58061483eea956f212754ecccd40bd06ad7c71558714908bb93f21247c7cd3d35a4030e26a5f3355a9)
(br 106
(k 7 11 0x3851b49540cbc3f0d41f4f05e63e1a0636053c27d0a72c659f4ed46227e1e00d446971002093529a3ee275aa5441c0225e2105472e0c35d472c22face08d4820a68825222d2f60fa76aa0a35224beadca85ebcaac441f129693533)
(k 7 11 0x2aa25469e1a8bceea31692a02f1f7b11691540ebeae2662aac44179114b666057962a88a09faf8417b0a429cb1ec44fc3c49004bda0b4d88d249209f815e117d40fa510525f405f2ce2a5e22083df44406aeece2acfead8fa155f5cb8543))))))))
(br 95
(br 175
(br 117
(br 103
(k 6 9 0x23e11320afa0a4cb05990ff264444c94c0855513303c168591c286e4e81e607986809a90a690f79)
(br 91
(k 6 9 0x1fc409e11513aba918d03d878d405a40043d75e6c43166df41186899235d152100220c1c68118fb9d8a24f878cdbe88203c434414f3794781e72a2a08dc4ba0f0774f30f141693f)
(k 7 13 0xd203c53e937a1a6c44207ed252c511c11a4149ffb0c4a99cffd876234893065f22844693c37a0a82a5f25088c4d7f18318b060fca5a70444bc411a489d230828f8a22fa488167b4a9f866a10520b352385cb10b7a0d5742a69214853b1a70444690026a238308f4a10a4f0dec7a94a4908f8a01117d012ba02576c415211980b2385cb37)))
(br 167
(k 8 12 0x5b0cd1afb838a0b490a3713882e2aa9b3a16c9c322d88fb1456c9d07bc040b27e0db4a481eba3ca0a281f868dab84969104fc41bc9a4593f2d38ce9021456c3c8796cfe4ae1e49d06ac410b0bd0ff2a63da495592549d2404d49725ca9572f707e7100c355c019460fc1e3830b0f3d617dc3fd5c25547dfa221a78de4030787fc1a687ff2fbe0a0c2fb81805062261906c169790c111693fab07)
(br 137
(k 6 7 0x44452f6008a6c40108342420642f9fa1855518b56119498a34949389fa700451dfcdbe851bf8072f90f17b69053f)
(k 8 12 0xeaa1f918070f20f2a06a14d18a0135518359512a24a79bbda26a7e4608c84778081806d201aa81ad6a8c44495900e358d3145414fc343534835010ff142c692aa6a78d8315e5dc0650942ce0f2378a2ac1e863c849c00c1c043b168af15743c9af16143b22a841ad881f70703016907b2bef0ff627c847dc7b1ee7d5a6760f4202c520ab4f32f93b15352315a763d8deed3050835a4e6a17434f6699824f9d8fe8289c1c0451b0416fa076b2221da2f95fb3b0515c53f0f))))
(br 167
(br 103
(k 6 9 0x3fdb40b010040686178040117845bf420e342c2f2913e5357c428f042c058185e370680c986951b69ad343fd5413dc0f4f93b2900c6e0f4dc3)
(br 94
(k 7 12 0x2f8af8b9c31b0ecb61a57cc31bb9a70d2c32eaf9473af2248921d855930b248fec68ab521c7041f507c81e78216499495f21d878a4b48aa034d4e2d316022694516017bf7c6f20078cbe2609469a02793cb67511a62c7d407809da0f518187fdff8a649a6891698b00752927fa105544ea0b489a17cd4060fabc31183)
(k 7 13 0x1e412554c1bdda4044eb4a083b0fc3272f4411101f2669cb03f42887f9e6a4831a5e4012ab0c0694b4dff8ff2c418ac04551bdc0504411e43f0c449c458fe8558b8307f54e10555870622a7c6618768230c0d5c2f94b8082099e0c5241d5af98ac9aa63e20458fe9f87c87e5ee920bc3f1fd07d5a43e403549547eae160d43f0f0101eaff2f9924040fc30f90f23fabb57ab59)))
(br 168
(k 8 14 0x41530528aa99a8a68212411298664c34933703e322c0601aa81dd582d64fc0a81a186b1f51d8b97d0b00686105f421de8e34cf69053cd7cce3935515532f12fb21ced90de32f14c05869f9a80b3702c342b8a97818d829d92ac525e1a4a4b25341db0065ea0c94a5c0c868dc931261a2a06148ba2aa68611f57160303720f1c5859172ed232dac6b0f88d61f15f50882824cb854530b0d59054f683053bafee148e33b60cfa81dd58a8a40f8b3858fe87881f10b6f7273f0f)
(k 7 12 0x97178d41351d5423859fd185f21a09ec34afb6eac1789f6c8623a9aa94807d1818aa1fd1af83f0e305a369aaaf90d1c28cd61fe03414bf3743039317f460f1bc504de38715c345f38cbee5203f897d3f9558a97876154b9342f8a94c2acff6c9df409cff6cbe3e207e55ab5f59411a4148282c87fe39ac4e820a979f8a6191bdc06704830ff8f2127c30fa1))))
(br 117
(br 103
(k 7 9 0xa12382d9d351beb62dc38dc24a12cc0a291549942921e0781b1aa4d383b473f03905c50b73e62387dc1423a2a48987647015eca604628fa239ea6287f8362617988ada3701577a413b3e323)
(k 8 12 0xb64c8684751104453c11068570a7e07ec32311046234b2208e540f132b60b2388f3675f523851533263f3823993fb0d4912246c30447723cda792a11c8a49b80e0691891a504611c7cae87b804aebb82391e724ee80bcd7426cd4206a44995d238fd15122b648a385d8f3174ad222a1220f174f191becd8870d08c23935da91dc1a5d18f2a92119744cc3868122391ab174a10d79bb05))
(br 111
(br 167
(k 5 8 0x4f0b00e1e0d498f303f5963932cac9c02cd5f40acfdc44a272b21a81f0a9d28c070f7f19)
(k 8 12 0xa36112754648c1dec20ceaf580a3e2461a02483420224e1902e291ed83e293019eb7b3ac32265f98f26026b2ba3e26a46156b63582872015aee4f7b26f707a1002ac9d8542f98ce561fe1597982b5dd9a30707beb450163ee1301605eb3b1f1230441043fa72760a3586d0e28780b1ace809cf8efeb2d04c34154f35233bc05ef8b4e70dd904e2d06ec8728a6c8169f3b460c8e4051523034a20c9489b390500a79190b0fc51b))
(br 119
(k 8 13 0x124101e6b56cd6740c8483e274a756c1910a33be2dd9a57ac8c4c0cad98a95231b2d2854a08d17140156d26466a0298a317ad44c505595d0e211a2d48e12b142dee0752813233506d438b520a01e6e4401beb231335038598f8d3876e94c9c942fb8ab24e18a26d601191df47e2938b96287f85d2313dff02d136b28409810193afe84e6b06f32e21fe89af25c98a4e27be08b524e220a06c6a316841c9dfc62a2813233585190f)
(k 6 7 0x1f283303070e226e286b6c1408cd46c5a1a8cd42230d4913662ac8153c4e813a31b4f0b609a1db1955))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0xa0000310000000000000000000000000000000, 0x204200a002094010000000000000000000000000) :=
  (br 125
(br 142
(br 111
(br 102
(k 7 14 0x117960facc4415afa87c0ad5df4b31f10fe583e22e20031772224e419879e5968c8066bcd5d3c0eb7c87c4cc398583a01391145ac81de3e405147700e8a00f0f1f28963f1a7d80710eb7c603a2007018f94538b7abfb8e21d03b120ec7caf98eeb90e87fb7b83fafd973c2621910c5ce3972158f92bcb0567f4f08a0276b2ae1e973420feae39b91d2105)
(br 96
(k 7 10 0x13ec03ec1d7fe9f68a11c9429bd0313ec8a0ac1fa4a06ee0391218f2b240b464141fbc0c83f94337a82b4805072d45d114202f78ad8591b50915938e144942c8d87a2514d0f2b262434b085ada16964ac472c8283b88a1610591b50a8ab84ae5649782ca8998a24a229e9588e0762a29d903d08281bc9b321)
(k 7 10 0x417447cc716d019ade59960a02ee1585762348fec69c70a24a1d77711ccce0f104b56562201e843a0a4213ecda8a0e97fc6d00e3b7ee2e444b25f67227d8669ee1e91f20b720a3de61ff330f3cbd100769eb01e6c0e9c8240a9e0141c3b7234972224f16a2908c8044324b26128da283fb7789df44042cd6c23897702f3b345211d85)))
(br 113
(k 7 10 0x42e341d1263a420a04b56268f805849e59c588a0188edeafee004be401bf5c80e4d219ef4823839e9082bd8028500b926e02a150e01724dd3c21d153ec0607cc423d0d15bd467a2f604ac4b37b0596716049e860839e87ab91d052119)
(br 117
(k 8 12 0x2977010ee580ed8808887a80b0102c753c0f948dc1f7107555cc8f88821e30048f303ff2c7c541f0a64c1ed665f246f0e58acc800c7bc48bb29284022a1fe0fadbb84fbcb01cc47a3a0a1a1ad3ec6b1ac86c421085441fdce40f3e16b3d052140523cd3dae6c310e83e4a0282a55c17447b6b3d074703e51390022a2f7050029e61b40d451b405bd40d6f710d7c81dc70340624217b299919)
(k 8 11 0xf61ea3d82822075c6a908808524cb88294f74c888f87a80203cd723a013b159722e4af2c7c5ca7d9bdc1d2101d290ff1bd4057ccb91f11050d0340143cc863e4228ea3810948521ef6e0421ee2f1293b08a01293303a29450665ee290111990cc931d01fe52f6008da3a3e608a02008eb682f2511e5e8a1d21110051b00e882b948e8062c1087b842233e1b721ef646d2e48514932e5bf4939f1261e649dcbc8e857749d9d22216de46d1133012d19))))
(br 146
(br 117
(k 7 13 0x9e0620e5f20a072a20e85d483d42398862521527d5751054076f51080eafce3a0ad604af46e055343f5740e8a25a288448429050f50ac1fa057b3f07d45250b3515b13c225e1b3902854b5e281db31b0eb8a6209e394fb3d8d872439fcc5cb28d98fee216b071ec693de288728e588769a9392f254d0545a2b5ac4f211d0b0420a075ac1d6d3918adea62909782145092919)
(k 7 12 0xf36480fadb783251257b00fa68956c252f07550057b690b2f6213f1ac37b583aaa78044bc84fcba03e2c575979ac3d41d5069b8e1366c52ee0a4e09fe225e0514d57056b0aa0a4e1f8114463cc0adaea325a0eeea0a1343d5740287a82a39273f2b01dc4ff315705556b4f1d))
(br 143
(k 8 12 0x270f52191601dc4445c87ad486e0f4dd5c14344f21ce8225d03c4aead0d5f04e2d0c999721a0343d41691db4d63286138176487a85717050d0f65a0a664477b433243464bdd42aaf802c664c1f1ea3b5a18552f0a4042d8385e022e07f89f7de00875ef1fd10e510d7ce3e45d8903c9ae5af2434c40c86cb4be07a8427e05a8a42325d4304e1387a81ea7e4f3321ce82a81f3273f2d330fcba555f064ba5501929936b430109)
(br 144
(br 118
(k 7 9 0x5627d8ff4447b16cc4a94c801a908ca8e87a81bdc3fee4b6621893fc0890dc8e82868149725e423e6108c40560c3cc020467c37b9496e2ee4743400744d6621880b3221f1d1ed28a0be5b4056b1d4319)
(k 7 12 0x4490601c70151c650c43778015900ae53fb90fc86b7a22e801ff96bbe70593436b0d2c4890503d5740a5ae99a90f50053222e26e464006a43d413fd6d5c420b2a0c877572f82a18b2050cc3cc073d65e578904ff895739c84153c2cc580b8b2f159162f1cb680b213055c16e444a7a7c97590b95b5705013f0d1d))
(br 136
(k 7 12 0x860209dc674a10b8196b0be40a1927010d09c5a014523d8170ff6d69168ca185e2e71c04368c8ae0a2e1a8a1d64f2603c4ae4e021c65b07ff5b1415078852ae021a3602a141b43fc6d69451908a01693715a3e0c814a415cef4404350c03454d252be4621c043f710fd3cbe24c1fa195d126325d214309)
(br 162
(k 8 13 0x15eb82244326da5a320287d712f2eaa80587a97834ec91cec472ca68deebb0a5a44414084be2455052d0ce3d3f06c7e0a564e0219f7519204a95d0f50b3162b62e04932d3f1275219116b27eae1163d3f2f2b09f75190b2722d409fb6814d4a543d4333a8c88b1925d64fc049725c161fe4b89f61ff9ee02c0c8c7bf3dc3fdd40ec9f2e0ee2c2cfc840b43dd340ca685fd312b751fc3d2b3f57050d034564f1740d950f50625fd1086954140845e233a90d196b)
(k 6 11 0x7a8ae0a1a9d00a1a0943d4fd7c02868d20fa6f57f72b8697c141386842be325eea00a9a1a00bde5d014fc3405555f31)))))))
(br 155
(br 95
(br 162
(br 168
(k 7 11 0x673f892703e2ba1a3b8e38fbe728ba875850ebce1a01435776c1f93806f18ae627d0363ecff9c3e814fd4485152de21a7fe6a358e20b302ee7ee3b93ef4564e2a6141482c581e72a3f0db9)
(br 154
(k 4 6 0x6c4e1f5dd7405e6ee26f20fc844f319335)
(br 189
(k 7 12 0xeb026c9987f42a718cb6754d8c19383f590d0cc5d0353dfac498fcc0beb3f7701aba45856fa7e266a23d64860557b6275851d40702aa9380997bc489e6747c58540bdc4cffdf4fc046fa31772b5d0309fe1a432a809d48f8952fabbb60ee56458a43574035662cfa7e0282e335955b9)
(k 7 10 0x32ddc850a10ae85d893a82a5ff38853b6ee4e1d4443f59188225c988751106cc67d5bdc1fa2e4448434751d6144e0f3b6ee4286ae85da90aaee2aba84f036dbee58060d1e4fa4a89f8dd57d42b21d88775d2193c5d219a8790ccad76e407db31c16b))))
(br 154
(k 7 10 0xa4188d8660aa19483c8fa427fca1690d54ba26061e49c293f1b2264390e4e1b2f3967e5a0b626f2e266031e5b15d04c0a84e5414148cc272b967e866a1a4552705c171b5d131a4875d01db)
(br 146
(k 7 11 0x15c0afb32a463e1060e3e007e5e64397060e3e9e362e83ea900eae1f9747dfd63c571a47e540da3d5407716b330315db10842553a0f05ac029f8356b8501576fc0fa814bc442a6e587f160838177045f2c4c09b072d9e0c29155743)
(br 138
(k 8 12 0x23c12557eb60207c8c3f010d1305b014cc28ae1f002e208dc4bc4be40fd387f0669c11a472b8c045786f42113fbe6292c40460f2989f828e55d063622d8621f611b8ccc285a0ee55c40291949ca620b414e2027f96862d9acaebf2143e46429882dd8c2954d203b607f641ffad838ca8fa76b63f3a1521aae38c1c575b1f3100e3fe038fa9d21f97abff0e139b8957101c7fd521bc65486b550865572bbb384e14bba8c7d8d37201c86f26b3ff5b0133)
(k 6 10 0x552141c0117156776c4e84e4f0ac2ee88eae21e23a87e86808ff95213828d913038f8ba550101aeb320ac3e4f1e1ce1aea859fdb23)))))
(br 111
(br 102
(k 7 11 0xb91d074d44fab93e3e23ba8350fb7891dc4178bf85a5616efa553e1fa05b3fb01119a83a3531057b91d1a86b8e1f4743ff0afe6470589005b886c041cab828e8225c404772403fd744c7fc15dc8013fde708b811580b880399808ff85c8e4843b571d053559)
(br 96
(k 7 11 0x929008038f818b66a460075b1f030c431034f1b036061b3961e6120081f070316c25c404ec809035b024c53ccc388140d0c09958b2ce69028bec7e8fdcac2b1662f7c1f5472cb2ce7608d642c189ab24311ca12051b038f63)
(br 104
(k 7 10 0x13cc4895b1d01f4acef7c163ac61ff01c5904e2431051d0263a1f09e3a0a1621859028262fd89571d9f0305bb1388081f656318282b02ad9082d808c58c18ef9983b5b16c0423051d5935)
(k 8 12 0x77212c423597101db10f83b8931354300f18943a2c2c0c4d6241f21df08cb9718f6308f4f090cb71330e41777d5e2474ac0a8f8e11f0fd0241eab80472562cb88ecf8b22b32cb2d25fb87ad20f57fc3d392b0d2b2e23a06c3e23a32c76e41dc963050d40e90958c91b19c768f33172ae0f9808ec490e1085668b397d8424797d9c91c017189591129e60d4670e750582b1f094895ff013b67172005e425640f9998671f35927c4efe58c91b32cb23a1657ea6a1f313052d27))))
(br 113
(k 8 12 0x8b00c210582f1ec6084d406863c8122e0490ed8280841e24670ce24048f4f83e8eed873bfcbc9a9084a781db90741d5ddb1ddd4d7279640c2e4753c164753f6c84149c27a24045d27a241d2105850b4db659b46d885e4138f098b0d40739033710ffe5803710ffac83389bd1f0ce3fd3ff18efd12020b227b6351ca2606129e1b8c75fe5d2e403278d90c75db8904631ab03163ab8b2e5d63c6d94a84031b21057b)
(k 7 10 0x2e210b4170d552e889211b8008f9a86b353d0037f6ba90066e5fd4823add4b590c28021082b8ec6cca7c0c1d1e9d4421a0243bb61891ef20e909a83a1ac6c426e5480ea98f31035d0543))))
(br 160
(br 95
(br 146
(k 8 12 0x469f8843f0bc841c0bc5f25127fc8c7a5554071540e9e3623d2b562ea5534ad4a82c4c2f073305e130911e260a0bc94051960a7e47c889b680a02cbc655405016272602f7d1305155d0dd0e058519b1f974155c3708f125107d49a5f20cc39080b19552e9783a18ee175dcac3eaa44c3c89c59de934d1743f1271f7ce1faa5449ff12160a934930b05570650a02a5ee0a0b3f1b5d40b5501f396a9708adcb70819e7bafb82208b798fa8258f757d2ff5127f8ee2b5d2f1d)
(br 137
(k 7 11 0x6e016a88984908ca140e828686e03aee2105276905e0a1265ee0a1a04cdda211e0a264e460260a5e17bc89d6911477640ff31e260a4e17c4c030e12ba1786d2f1e47d149f05b1e029385a32420286898ee02122a35a27f8be5ee0a0325e264ffa51d75)
(br 141
(k 7 10 0x4c3e165c45409af862ec87895c34bdc0caf85f1319c5d68a97316826be398134982ec86d58be458552f098286988550a92f5551ad04f3271f5544daa08e1e2009dcb8fa791a4bcaa0d132f7051d)
(k 8 12 0x9c32265e3aea13801277104e025a5f01571910ca182a27c989417cd5a221987010d086d9554e806aff978ae17a1cea2ba80caaa182f070086988861f8d9277121998ab3301097308f8900e16669e5f005b4aff9b9743286058045f0893494340b07c1a9a0681f4d431b00b01431dea2ae661b5553a0683b55015ab2f94543012f7502c1505a185d37138561a36460bc94be05efb3a0133091ff))))
(br 90
(br 146
(br 162
(k 7 10 0x656c770190be702daaa31216c2ce41427c889122c5fa7e6d6f95b04e5fa057710c1799fc280b3f17e85fbb22f32789570fc3f2aa893fc03c4c28b66d10f7c2f9dfa83e6bff123227f8c74f16c480a1288e9e5fa564e37a8fa19df5d2f)
(k 7 12 0x348982a198c3f94988644b18b7d6d92505b2605afe2a511c0a094f9110c120ed8ecc656c026ac3e7f216cfe4542dd92f135505e3e032125e630bccc1c978ba6e364a1f8371b4f014371b17a183f2b598ee370563012712db7ca1d0a1b5670e325a268a2d85f3b72f16c5b05f21fe2a5e2d1b00c888fd6ce4388f8bf64cc0c8ac19892f0514d19b30d2261b054307))
(br 154
(k 6 8 0x365264508b222a8cad8980ca79990dcc26c882d7519077164991e873b055d09c1349c8811331a42f7d13199d0136905138ea05528d29f2227f87d3d931e4cc8b13191ddb)
(br 162
(k 8 12 0x32ea179380e1b2f3be15ba8f2130ba6d79930d1c8283d0510b1227828c827f898e62c0a199e9f81a0f2261a0a13c497eab8054513e1fa2d3f08b22195527c02a2c880fe5b4b51465d417cce47b3e0f4fc4ff1297e9589a1305272fb9093971aa7679131c63ac8de85d0d3bdd53ec38e0de64c2c1d53ec2ce41417b81a58c88ea3aa7d8c8582ab8164149da43a8160a8a40a784775a59138502d92b4fa3d93192fdb)
(k 8 12 0x16825d906cda05455f04f224f1697c19437300c9fcc48936f705b91b41fe16dcaa8873a03e0b221918e7f909ff731e6325e0c832732f430d24e2647f98f09f1cac63ed82c8b880fc68ae4417bacb97f98d03cc289fd89b141f1e4265f72da325a0fdb40a0284f6c3d730fc0a978147fc202c8dc86a2ba805450153a3203e82b48fa282b10c1f690545130d25f3bb60bcfc45448c80a2f9d7363))))
(br 85
(br 111
(k 8 12 0x738be0a1a17e8318f4f828718b0d5572b0572a9f012fd0be3544e7cbf41434745f066ae3a01a1e21689cf8da055f2f5500a1a0cc9c24174bc277f302d9e74069fc89f6771dc1b1f61dc9c050d8757077360a80a768aba02c6e600807882a2c27dae8589868244893e1a5eaa3fe244c621e44b5540c811e3c88640a26c6ba3b8b60539005dfb829880aee0149d0b12ae488e2892d13ce2778500a9fe4e5d2f1d03)
(br 113
(k 6 11 0x6cc889af88c5f0917402809b843809aaf8ef5dc15758c0231f3bd5d0527db0368399805912d31aa9742f1d03)
(br 103
(k 7 10 0x1e41d8f0680d052d009db018e8050c5ce7403ae0d6304e3e600809178990a03b60240a2606c603ff0eb32a6240b161aba0bc7fc13fc0e3d3c10e3e71e1890e5eba06c6458da0bc4c167c8b1ff0d55)
(k 8 13 0x6d22c1d9f0555022c3476e4060aba048b404ca54ff2e8e81857720a4e01a9405e3e6510303e63ca7efdc8e80177c76e434bf40ea7d80166c623a11a7d93a786eda2e47436540d18c5cbfc86be8062a3183634630451d050e23b721ff0d8b034065fa735d07146978131d368bd6d1c624bcbf406862be5e134bc723a0b7203e89c58262abe06f93f71f38b0d023be9e5e3fe0df5143c6813df1bbfc8280ac617e91a2f98f2343b2a3688fe78d0b4f035591))))
(br 75
(br 103
(k 7 11 0x43aaa1a4c4e0daea025a178aa720710c178f84f0527639d0178f9aa5aec64e02e62181cba00e4e6623a198d540984f910b0914d0b390511eaa36ba978e81823cbf45a3a4e0ecbc489788aa85aeb72318dcba16845b91b4b4046d1d75db)
(br 101
(br 61
(k 6 7 0x254ea21aa803431d76e4c04c14e6aa5a0beab15717d455112f031d2742f3185aea3a0e81626735547)
(br 193
(k 7 11 0x4e0e84e021d67443551f3fd04f1f313e741d1c70554bc0910d547cb9018906f3a564381d273fd06e279d2ec486eda1fa09c747521a7d8ea431f3255b43fc98cbedfe04dfe47cc27818e90d54275d05)
(br 37
(k 7 11 0x1ce1c1f30e64f129e046aae2da138ac272e53ec2d1d21e74875589046aa7505aaa0b555d61e344413e6ce41d3d39a34da1ebb573c213b6c01735ce087e809cdd88399b4704f546d85f6831c19b6731a731f2e4399885a731f7f318c1d46aad884e138e84e9f6138f98737f90b6355447841d319d40bcb4bf727355c105)
(k 7 13 0x31d88dc15a79388613a787e8e6154b49f720a01873722ab9888271ff154439d00b98ea138edce08e6b31b41b9c624da3eb307d67d639ee87e813c39fe801391cc7d67122210db71217eb687d663987e827439fe84373891105caaa697e82f081f310d56c4db10dce24376d0757109e7c73873fd09c9f65c89e742d1d27d0eab1222025cc3f45518e7427010e81d55b905c18f5))))
(k 7 13 0xffe3388e82ae80038396a973389980f98bccaf2d321dcae54740276796aa5a2a9c6360729fe6a898182bdf04e3ee474149c04626932c4776c27c2c740c142db18029f0a860623a060e80580b9b181d4f00ae6c73e1cc7cc3a1cc1554b49c33a7c741880b18051d03853f)))
(br 108
(k 6 9 0x6327156e409d8c667c04a961e4455bb03138aadc8025fcda4324e35c3a322c43f7ad2c7b60550c77016ae2f311d0305)
(k 8 13 0x229ba7416ba8e85f09e5fce2a0f4be5ed216b98860179c054ff2d03044057105e0a5b72ab2204f75f5689680bd3ff6db475d4094bd0d320be6f94397a78ed2f436918c869906d252f1d03398252f03a5e3e772aa3236cdb09031d71fb9b1ce801c0c6d3c052d55055df7890bc123213c5e3e62b049687e1f8675e7c3b81891db3d02fd57030676d3fc2f0d817eabea8984ff1331b9051d27))))))
(br 165
(br 95
(br 131
(k 6 8 0x1d068018e958342106454c11d0f5d0621b1681aa83b8aa5a5ebe034555f2f1ff0551b2d0307421910425a321f404e71f0d0f75)
(br 171
(br 73
(k 6 9 0x2e85d0ddd0b54485348350d5d0667172ec89a1f10cafbc49787671214ea1ad60075a088cafb81e710328a4d9f70d2f655e5d909)
(br 49
(k 8 13 0x4ff6b856ba97deac3bc7f6b4550c3b6b85ad20246a0fb8a83ee6760a86ae6ae8617c5340b6e6152f7056b44f713de669d0d5dbcc2fb2684d71690bc9a049d8515f1264bdd4eae863fafe207e6f30fed685e69ab430640763fb5686e6a20681f9fc8991fd03150ea7f217c8e3fb56e687ba0fd0c1539bb42fb485f431d8a8aaa707dd4eeaab73890e67f1a5e02f437303cedd43b398d8f83b150911e10ea8aa703cc7501a18c82203cfdfc1aab86a06b27121e31ab4373c1)
(k 8 11 0x8d383ab66243f443117303423b3a18c8218a9cf74690d287ba1fa09f892fc10917573348f80f33f8d11034878a187e864078f80f1438f10dcc2f04af88afdf08151f2b9a429d5d0c33ae07e040fb49dc7f8a7570113b6769036a7572688e77ae3fa268154dd71367c0fa38550cbe410c54e7ba3487e8640fd0c750d1f11e101167a70113f7f0aaea3f9f731fc29c45d43cc3aab85fe9a7f4319c12f1)))
(br 187
(br 67
(k 7 11 0x32da4640eefa870a56018ef0a27c0d544f81b4879036487d431ff752f1a433350ff8439f3c818486664ba8c5756702a9a83da4cc062443c238ca1bac78d27fb55cf80664ba8853543791f)
(k 8 12 0x3a6a01e12261fab02184affb14d40903c7c348797d59084ab88098f075ad7fcd41e661c4bc1786e481a168c87ba821ee8380cc6bc978348da792a5a0f1f0873e950ba86f212224aa9e0ca1b5818337d019d6b3c18212e9588567437dcb066188fe8d85d892f0137d27090aa9ed7520fef65a1bccff7ae2d1d51d0c65443555813aff9aac469bd33066141917b9235466321e5e20cc3f5f5d434de86419064bc704153483383960bc1fb56337d154096959034f7))
(br 195
(br 67
(k 8 11 0x1121ff2fdd03c7c27069f8e6270683e9fb9ccacfc5f17dbf55484169089c1ff0d0126619972bf220d550045f37fe58033311ef61e3ed2002e21e79478d2be078045ee67fb20bc34078a9ccfc03cd405a724238210f1ae7cc49fd4aa0e70a2f8e61fe73fcb2246f30bc7f72caf3408ff08a80f1fe58752f1d4043fc2d20040193024be24a106a01cc8a8ead25efea01aa9263a807ca852f1ff7d43)
(k 7 11 0x5e2e621be8079583f439b7d07eb113e081ee207e8782b60bcfc4eeae796024049683e2e2664e5da92a42f83f043c404af91e5f1f87a7834d880d6406b58ba13522607c506024a24e06aebed4801351743dcccc34978823cbdf43e2e20b66ce6488a80f0169b1cb024fea06cd9cc0906a445401690fd4361))
(k 7 11 0x2fb388c1886088768782320ff6c1010fc4d0c1982e878fbf881f8795e0b3c183d8799681ff75018137f1334319cb02f013cb6733277112a4e5b520763f0f0fc1fa110fe6c0303fecf023287262e844be07e7f25611c103f3f90f3b07f96110d6063f9b00c2bb3c08ca19780b796767e1e5fba526359781898010187e5d0f1301e0326196ee136b2f337d)))))
(br 85
(br 111
(br 123
(k 7 11 0x17c34c41cad8e9cc05e729e36178e8048fea79ce5a3d92a7d9171330317fce004357a27c34bc56c0f65e2564236001732f95839a79f0d00e5628b577c0ec6cadcdec03b681fbbfa908b40e5611dce2645c47b090f)
(br 75
(k 7 10 0x7d0263204df63f7540ed9c640787fcadf4cc09ea92a661122295b8b182d1ecad22e21ee7560061407c38b5ec0f71dcf8e60aa219b7fb4f03edc46b1dbe48d1133910765e1d878630bc740c10c2871212ebd879fb8879101ff1f0f858d0bc22f387b3b710f732b39)
(k 7 11 0x3ecc3dc7dc5409f26cc85dd6902d2b6300d0f75b0f730565a03b6606008743e140787b81e10bf81e567ee05a7f15b887b98065987b4bd8c636908367f307fcb4cc1ff4d9cdfc0fdd1b6601dc5cc3cac342ac788d037903e1f66739139)))
(br 113
(k 6 9 0x5f60605e06ff603deccd3dce71ec06852f910a5f20be1ef2207added86ac01848720cef63fa66223c804b79bc81b0a6a781243c8842f6108d59103612f6661e2fcba5e3d8f69e0f09032fd)
(k 8 13 0x6aa06e1c4edac3c0d7403d75440ff8d606aa00d219b46a68721cad83609018e6395b8918a8caa789e13c0d569416c1a423335062361d03019b58edc82b2106dd60f88e998781e06ba0182f070660e9f7a01b2f01c04ccd4359781b8833890184938112e33fe7d35330316be7048b40d54bf6440db58341b5486603094f2b49a01d2b18060d03c096351034bf5744f01b63350ff998898f0cb2fd1318b589a6c8379612013ca9aa58963035519)))
(br 90
(br 103
(br 154
(k 6 9 0x2d17caa43df5b1e61c69168263ca7a19a85e1b0527e5a1a5341b29430306ce58f9102873205f7e8a32d14fcb43d690f)
(br 98
(k 6 9 0x43a289f398c076c51c0ed8f388e5e2185b417c7993ef9c34452e474b5d4a908b329b291e4f403099369e555143)
(br 84
(k 6 9 0x1d05e1ff0bf56cfcea5a075d434350442957cd487fc0be7fddaaa5fa2ad81a181fed156d02864f85fa17ef68be8adea1ff1ccf4fc1d750f)
(br 70
(k 8 13 0xaa1d05fa666a4c8eb361e3a8d93309a7fe3487f8781e06365c8c73fe03e4d3a0a7046fb41b679852a53b39879ad8f836030e5391b1d0bf400e646c23898e8a56f53adfc8dea759b9ff07b113907694032fded0eb4a2fd0f35bb305d4d5ff3649a52beaf98aa63bf0b4ba07990abb835217e8d25cdfc83e7373fe5c8bf7b41e600d7ccc60a54abe663ed2943cf9c691a43cea56c03e9cfc64878866b020eb392973330762a39031b0be4f813d0119b1daf8d392168784e2d73752f)
(k 7 12 0xd2361e1a46d8c16a84a57f0f7518c0bf4b40c9f16879f9a40f3078be1f316dcba97806dd444e411445d448bfdb4a681e75a517e818d6c1e360d87444e40fd5483a16ce40cf2a203a06860e915d445345fa0ed29fd81b0319863332180e1f16c9fe3b1b11391a5520550c4423b39fd4534032fdcbb3)))))
(br 111
(br 67
(k 7 11 0x48091365a1a167125a4efe1fa42eb80e6fe43ddc39bbb880fb91cc1ea2b3968df0f11dd41cefe5fe47322f7fb8bbbd93fa075261ff0fb8f9114b434092cc749cac07af8b91ccb5c45c85b5aeb1a892f23c7c1d17cb42426f05c2722fdb391)
(br 79
(k 6 8 0x24288bf4b40c2b5985b3e1ef62e4745f5987f217ec7bcf878681f1b0a4cc05e565fa06b91d27)
(k 8 12 0x1e3e21f0873e15a144e5e25f22247b3e278761ce247361ad2b5fb007a397e8f4acbc7041c5dcac0a28aee5623b8c282b0fb05fa8f55f523b88562250e3d6c6444fc201f5abea49a38472b0682fd2b854887d815dc8b57d41141f22da03ce4523e8ee20adec0ec4812ea23de7c3e46c63cc03dd44398734563b6824a4733d43d7048be97b982fd1ec889c253c07dc84e5d17c5f3f739b88a8733904e7267ad510a2e27a03c540b57c3ce75a02d715f0fb92fd2bcb)))
(br 101
(k 8 11 0x86dfe2b01f131ea10e3d7847547a83ac4c7af0856fa220b4d41e2385e1e2eb1e60ddd43a97f44d4439e081d758dbd0732b04ba88d288e1ea94b15fbe111a04afdf082ab897825f4443d2aa563cc0ad633671791a5820ff82a12717dab10c4404bc9ee5a78272b2783e623b8c7a8477126827dfb2b27f082d44806e1b304938881227ab8bd4c95835794f1724e23c21a86e065d00d540d8065e5606c0ecc124f8204d3c03dcbf046732117dcb03a6a0e818e2ba558f32fd)
(k 5 8 0x1d3b881f520ac0cff6ab0fd5d0ba85510d70a9e862143dc270fd13e27890f85fa27094f69))))
(br 111
(k 7 12 0x125e2c60fd1921fa5a4e18cac9e08e56e31e618f24866490cac44024b5d411278fa664e1faf602247710300ec488b8aa807774acf40fd511542d7b1175913540923cc7ccc0f9990d844f1b63cc4f16bf8eb2204a2455026256c3d93954bc31ad8261c7b074b5d444e4048b40cbf4750f6ea5a1edd50c1f048f79273632910c090f70245e72733d19)
(br 103
(br 118
(k 6 7 0xd62d04487920b51400e3ccb475b45c8f98d286aa5c812d2649a58c0361e22d2860276409452d7b)
(k 8 15 0xc63db490eba06a9b666b4318cba6f8b4c64e1e6048dc0ed7c87fc351b0483fe095f30366a0e5e348782d350c6f6376913c9c27c48dd556ca109eb63a0784d882cc6cd56c09c6cd4bc14b48485b35078eef8ba2e8d2227204855c1392903cbf43cccc7b07cd3c7b6303e092703615990eb1aa887635d05a2608ad60e0e978996d0d9325e227203a456be706e8a5a9a3d9b4456b294303))
(k 7 10 0x9f02266f69ed21990c3a9590cf422359e43507998477b2abaa88693300ce4218f826ac1ce08ab1e64abea88f53c1d2a83aeb4a04e3a0ed8bc82743ae4d41e661b974aa074445dcb27032fd91))))))
(br 95
(br 175
(br 117
(br 91
(k 7 12 0x1fae94881fa9126c7b1ab4d5d880a80c97b8a9a5e46c34867140ff07a10f0811529092115c12c909f692ef4807cd3cda714843c16c69f4255dc8c9501150cbe98d0843c5a4d4fc19003960f16905b014501ba21eda5c48c7fc0c9488a28486fd0f8a0693babcb07eba522021e1261e02017071a1931c975)
(br 67
(k 8 12 0x19e0c324898a421ac28133108e1f8aea9a62846b61f5da5fe01eebc211e0bfd81ae0b39f4fe4c1a9fb48595a3b81fe11ea8d2511a63eeb4152f9cb3b0463fe33ba8994fb8a97cc080ffbaa68db691cd7ee04190ea3f8769399de082a02454d26a08f221151c65d40f18c2b9f094811f48035aea0c93ff3fb73823264be4fedcf5aea210d0d41cc072eb40f1af48861423a6df41d5baf295012548c540f1ab49f8fa0488c0911f38a85510f38aa0490ccc983fe0f6991ab)
(br 75
(k 6 10 0xf33ac88ea5896326ba03c00bb8b4d6c40d6accefa078e26ae7330a339f4ff2c10c8823e78dd4feec47d0333fb578d68020f317894c9cc8aa3cad855af1754705b01350a40212232d19)
(k 8 12 0x1fc65d4a10355bb1318503183275f64ccc7f4c9f4119686223358466b267dcb04980d8c69f410a1e75011d4c4353a91e0e5cd8585f20e75aaf9632eec857301e75a9919c103ec3af08ea0d704edc2d205fede7c22a1e611f8532008dc1f9187e121f62b7a245d4213a8a9a43f7743fc080cd89d80fd812f12f909f4cb9de8092101bceea1fb822b55cad3b11c993b2f907ece03ec47fce2e87e808e5ffce5d73ab99c1cb9b29))))
(br 142
(br 108
(k 7 13 0x108290f10f315b5852123a4140348cd40109eb590352f32302684010841979018d852127083cccb2b0efd2b20a0086c127082b7eee8b200446573ea11cb86a031b004263dc231dc29ad1084f58a8190d6f4a41dec8ac1590d0819353110ad6020b72016ee2161023031f31dc06210f10569)
(br 111
(k 7 13 0x2f96928d584259005a4158a97c8c515085a6ac14520879c1f618a851c10d5f481fd1dfa4420a039424210b945e7d218a851c02b4c1d58a53cde441e58a59c0ec54167c167640e7ee02306fe59670cc2d03b640634007640e2208704c53b05690b)
(k 7 10 0x8e6f914b25eca16290c8821245eca14711010ec89bd968c88a24cfecffc014983fee214a943f40ff1088f398a9fe1a081c16ff5082812e1e38a0a432203fd1f562681c2c330587d330ff9d6ac441fd1d5721f303f481847cdbfc770f1c521057b69)))
(br 137
(k 7 9 0x133300b0e0212294549f0f9aaec50a46027abb12301424659483179b11980a3304909ab482048c5694520263cd6662155034ae06ec8241151d5c8d8a036943484ec80a27c8c1909a557010f20201aaa628e0d28af627f86834e08883b69cb55232975)
(br 102
(k 7 10 0xfc5097ba87e3644c27f94b9ba81561fb1f21fe39cfe7a2b6eb926202b5d21102b2211642ccc6c0f342852158d8ccfc042ff82c6c1e61bdc161446829f989a89f3641df59485d3f3a808d8ff80b0144c151b3f3523)
(br 92
(k 6 9 0x732f11f140481e2b66a0201c0795030060e6a46398d4057645e7f8a04808950a52a2b859f9a918d82d809964d0fc2c6cd4c919217264a934830b07030044d350933)
(k 8 13 0x3249eef2c730072f927bb039958e7764f96a209c7eefa4add8890f993a42c92773007b2076911ab003e0dd954b27d270060ed29a325d457009967d05b4f757599d3501c0c2c3f324c9cb2c9387e0e7829f2c927511924e0cb512fb4093aa8fc03691119201eecd49c166ec0c5eb9ce80e03939aaa80307694d0b2833e8073100e09a8b693030b06a210193866035500da45d9769f24e10b48fc03550b1b4f))))))
(br 168
(br 111
(k 7 10 0x73350161e3e27dcb384399af19f4446594996bd0b2700a8683f745601a0f3b4f303dce2eac8d07ff440f06d8a9f1239b8826451c4ec710f8b22dba07c68885ac86a430e86a15cd5cc73872e868d10f881bc7961ccbe43485f0888d138f490e710f1590f05)
(k 7 11 0xda95219a81e2a888aa4f078581e537a3e9c62a2ad6c4c6dd48dbe3078c704a41cd743e5c0f8983c66a0f05b24f8f04d41e52661e60dd3cc1ce1cab0a85772d61e0adac1a3aba0cc7fc6dc99a9cd562c0deb32e26a5d85))
(br 182
(br 111
(k 7 11 0xc42c432909e162b0ac149d8aae6278a28617121f603ef9c8b1f42c569e623b9b8e590e3143c84aa058ac9c119486a03e33eb888839958e22b8bab1c4220f98ae9ee1ce7c44624e73893dc0ef083dc330f9118d0b592841d7d03a3eabf2878ca102c75f4441d472840b1d5903cc90d3105)
(k 8 11 0x1c4f623db4dc0c0e9a83a060f21052330f310868350799981e426ca4cc570a6818c8d61ff0c58921031c4d6140de3e2c1f504e8b4d0f903c2735c1330c466bf0a53e79870300c3e85684661e1d216900a27449880639cc4661e27585572561e0843c1d04cfe6666bb6108213f9be8c41407414846407cc0da4dd0c24cc4d4461d0d5d143b6118693bc60e908448d8c4d413d6e75cccc6c9983ef397f93fc740b2d2f4150593464359883a93c505430355))
(br 189
(k 7 11 0x7f127feb73a16c2c6ccc371c67fe0f887eb2beeb606428350287d8ac6c8c018348616049bf9869a9f84743031309a5145c188b0d353331006551507e6a468189866034d16c6271849afba7bf592a1f414fc4d726a047898fb5b1f48c05e6aad69e6206160970ddb5d0594f0355a51d)
(br 196
(k 6 9 0x7e1e6c8ac6c8c71a1c6e860d9183f1421c1fd635c986ab6af997dd6c0ccc2d818d636db09a060d4ef3cc05e31277a19ad8179433348da18691ac6772ba3f0f31)
(k 8 14 0xf2423285035334f07436540f03cc407d282713cb3e89a0d2193207e8295988eae83711c19988ffc76a53c3664c93310e81a19161aaa0681d013031d0f10f0776c1d0d5d0c5b60d551c473908ca18ba1f843a264f1421e34321bcd97b9acc40d0c1821e27e621a01842d200cc57408ee21e21a50909f8784336d762400d75ac7381908786b0f31ff93fc0f324fac21135d0d1d050ff))))))
(br 164
(k 7 11 0x1ac158ce6472f0aa197310e74240ac5414b92903b053f2b83f7b03372ba521f81d82b48fdec1b04d793ff17f57eac60abb8bb2065ec3fab0322a0150c7e8e1c44d2aef57415a7179434802dce29ff18865c9f90e7b690ff070f)
(br 167
(k 7 10 0xab1a648d31a21b5a792a164bdc2a97b93c2c642b07e82cfd847346809552dc2dbb23645d46491558b62fc1c6c1215a44094f2e58e74e4fc44092784ebecd81e0984b9c8848d699e0c1ace82b9dab7d16c13838d824139a82bc1b99d393f05eeb22e70506dfa5c888c916c0c1c4331ce9c84181838c73a16086f2269dad1951)
(br 159
(k 8 12 0x3fb9639d037a82b48727ec6114fd4a114342da575472f01905690f65d050df44ec8f2632f6919005a792a1a0a11ee72761fcec2e27643acb6240a1c95979f8d9a879229f8388ea71e53ff25cea1fef640a5c2f9a04f232ea8a5e02a86205150a2051574970ee05eda41434c087282b4972baf205ef7b2e51e515d4645697f87dc0153ccec6915bc88b667229e240ff4e76d20a167e361e0398c2ff94147e00a2a02a39f81f9d8263b790569070f03)
(k 7 13 0x3946c9a89f19731b0326a24e441fa498cb9a182d192197449cf9f878123511d8c04b98266a0483b82b48167b02c64fcd53cb91ccbc064bcfc6c82b49ab18dce81fde8287e174150c2455915d42acfc3e4c3f0e49a8a379204521b247dc154a5f275b7e84d00a2a5fca1a9cc1fa896832218deaba0a1ef21210cbd43c8ca68690d41fd65ee39a0c7dc146c4c3ac26366a0307b3)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x22000b00000200000000000000000000000000, 0x40008008880080000000000000000000000000) :=
  (br 87
(br 121
(br 183
(k 8 12 0x1b0f500f8f059086c0f0bf21f72f31dcb84e06020da2431de93da9180f1f90d81088c781eae602246c6125dc271f31b3b06c5f8f9b185da8271b010c6760458c2d945c01ad14727b50162f0702c5d8c170bc376a467a0ec5c0f0305b9e469788ae1e2ca05f84ae03c447cc024bfc9b1e6b8d0762e66819121f30395d957ff2c3b08a9c653d268d687088d36f1a7268467abfe0767f22e21ef40d3f71d32049e44c87b28bf0fc8886e6f1a703e525)
(br 163
(k 6 10 0x5c8c0764bb4b70b7172105d941c2fc908c74c93b2e4ad82745112ca2dc2c5c1d1d8c06a382c0de259992393dbab90641a7eadc06c9f1d6427ed2f51068e11c3e4c981594db5)
(k 8 12 0x624d03ea0e010476a01a7a906201a703eb9e07d7b72e462c8b0edca4fd054adde8388bbdb5a72f500fbf3fada8930617b4c0fb5a703dc0f0f5a900f1a75fb8b4d25004973103d5323fa3289759d14c83d69c18ed6740396b8ec62ee61617b9e2b135b257cb4f109ab7cf54a483eb322dd3f403a7135245b96f2fbe65c92f4d1cf2f43dc8453d593a9a560bd40a9fa4f906b255582ef4de34e02e4f6a16b4e4a930f4d5fb0f11f9)))
(br 112
(br 165
(br 67
(k 6 8 0x3d084b23b1069a3d5bb707e5261060e108c73fb163bde8bdf817c3fc843c264841d8c01093f915)
(br 55
(k 6 10 0xee3bda84eca07d9091691cb0ce4e5f6bfe1659c5924e88aa210fbe501f6b518aa85967638503d6a908780ec6084ac679f27c7)
(k 7 11 0x31b997e2a2ad9c1b0b8ab78d381e3b39d6cb753c68762a9a07a4c2069d5c5eab608c5f257a713dc1e29981153d02dd582f1c126d45f56de34e17a9640b993d00f75fb01d9d6492056ff76e2f8156157c5659e9d6c5ae3a14ed36a4116af565f8a81f9ab17c9fa3b2fcbfc55bc69c0a8382aae7a0389c33d3ac80f110aceb34eb616a0967a73b0bc1e09154dcb)))
(br 158
(br 174
(k 7 11 0x772e3d0ec2c87b721c10a3a08a83b0b07a236e01d0423a0cb83b07239fc811029ddf8adff81a2c57a83a20991593111def486240f9bfc82f553b788f6c4052107b3e689fe4ee1f9384f5524f8fd59c2ef49c1d8ce8f2e3d0498f471d8580ba91eea94e1115c167b6e5387e40b3d2f507c41f3e35f81f1c7070ef2e36067bd0b8706d2ebf8f471553)
(k 7 11 0xa610ec8682d9fc82bb22eaa0b8b4688ba3a08639718c6f90d0f56e1523f1d054c31cbffa2823782d111f5539a20f993deaa8b82a130573202c78fc82fe3c08b70b2fc1f22a2e7aa1210707e51607d908161bd9c7e54e74670fc8673b0b152a7aa0b94c9f05de84fb23ea0b94c111b13e220b8584e5367bd1501))
(br 102
(k 6 10 0x8e820f0670fc95c9d1c2f57487da9e816edc1c261e0f4bd41f90bccf6ded68407c2882275331)
(br 172
(k 6 12 0x9d0920bb8d3ec2ff8c5f46d49d093f507a3b8a8158f99fe42f73c7cddcf4b7a9c70376505dddbe4531f367b52710a2145444850fb2f214c4338f99131b6aaa0545d1a0baa8178d9d63)
(k 7 12 0x26188380f02e820f3d508c41c2a8b8c44edc11c7e67420af818c5e2b83efbd4d041c29909a24f6a8e7a0e6420e1327a1f90709a080aa7df182083e3b18b70a88aa978e13d09a2f34b9396e2697996f2e1ef08ef469c633841f2386f6ff44995b81f2e1ed1115b51708ec65a9e40e5aa3938aa1f60aa0e27ddadb88802072f829a083a3847131cc57a73b9dd1310b)))))
(br 122
(br 97
(br 144
(k 7 10 0x3f29a5a87e6745893807d6c59c1f58f2f303c42c7e48c5dead083f269ab9436a0fc8160fcdb87d41d6a2d6dd5cbcc0b02c238fcdb87d41c1f9b505e203c7442ce323b3d382fac08789641798fb83f39f31f91fc42d9edd5efc16f4c7d49911f9c059fea64445759b7453d)
(k 8 11 0xda118898373a1e86211f64344c3702c8ba2dbb28316f1386dab7c86e1336e15b51102ac708bc7a22e160d11d6207f3a637b1b511e748c84118b8ffa473102e1391d881affb6a08e621f90b9d4109c6e1e87d44403c47e45c386dc5c178228b6e8e7a1e83dbd5f36c88ee662161bc2ecacd1b06e42461fe97d41e211d7d5bdc1bb3881235f59922c508c73c3c41ed7a9666624310de7fa1eccdb8412315110d07))
(br 106
(k 7 9 0x196734ca638343d0ded44acadf22848cc72518e4aca638caa1d1b51f3045d1118b8c717b5410312507cc8d9c4718e397e2798073fb9a31c5d04e30f51d9744650c4b205030d070c75931ef6d4698575907cd326f6a7aa1650abd307e6d494d3106d4f4b52309f2f55ba1b1c9)
(br 124
(k 7 10 0x161f908c5a6f2746d4205cdc3e20ba39e8387b9200d3a6f1b50855b71713044269a3521a73fe9acf4eb20ceb34e761e816373251a26b3acd3801c6ac97aad8774c9b85f0baf981a3e2086f481112f9591525)
(br 94
(k 8 13 0x5f05e0e8e7a2f928b51b9d0de31128f44ce587fab2afa237a643fd596707a3ea1511d306c0f9e696407850f6649471a08820e10906ffc07f838840c41cfec124ea1c3fc7cc839fba20f6641e85da87a4a1143d0b071f511422ad83f51973c2cfe73ec2297dff8a888b8362f1191a6981d9465c90479dd303908171885a0e882b236656434b719ba22d152c67c32964f5773223121286d993baf41fc83acb380325110f)
(k 6 11 0xb21657c56c2ba21100759252c431007170b47cb083a6128b83d671c2089f76a25b70a8315a8624b6e208ae7d825150f0189fc8583896244447699160f41c4a2205890d7fd)))))
(br 114
(br 94
(k 7 12 0x2d48c5b888b82e3105c959a1281fcd788382fe76d044b4bf22e2abe02c0f987ada8b82642d141f62e7a054440a88a7e806175ff012df221e525650ac4caa5967a0ad65344bd3856f59c0bda8999fd9038999fb711022061322a22ca07cd524e4b8ade87a8d8ca1bc6c2731030d)
(k 7 10 0x21434274ecde621f6508253b094557c172142a220d2c43ec6d641181ac412af82a1765ea073fe36b20681517224ee0637c6bf2006620b8c4312fb070c5be407e4bd42b9602cc831a708c565c7cc6c0d2872cd107dd89222d596527))
(br 120
(br 97
(k 7 11 0x1b8c4589fa81f3677f12ff87ea36461fa82347410927ea05c4d057d514df32462238bc8e1c118dc7938248d9fa8485e85c399405de82a2207cd9c7d44c0c29cc47cc3d07abe621bc707d9321a0263ea3d0ce19ef4ff43f34e1f50b31c96b)
(k 7 11 0x220d1332818030d4101a02746f427cf6bd4440d8442536bc468d88588de8836d4cb12095943ec32a285f0991a7d84641d104aca2688a2a36122e6e0180ade847632e01c8c5c1b8c596324f5677c0bd4ff726c40bd59c05e49ed39cc339f992456f6d46c4701505514162fa292054bea250dc2c5c7cc060947cc0fb49096527))
(k 5 7 0x588249889cea984e09c8c4c230d274ae092748c6c0aea88525590f5f9))))))
(br 95
(br 121
(br 142
(k 8 13 0x1a70044d004bdd6c4d17bc98fc883c907e6c73b01a14c44ca5c060e460edcc3b83011f01fda946d39fec53d4824d49631b4e83b50b46fd010ff75306ca7611b4e765ea126341097d83b2f10fc85b0f107e6765e306ff64681e2934f520776ad3a78b4d251160f1126edc77295e0885254d0e5213284db94811b7036760203c456e6790eb0ffb501c04ec5c109d813de9d809189a3b4ca2c8b112515)
(k 7 9 0x19b854dad880c9c1591a14089284e36061a118b529095f01f3a9871583f2408a804379d1a65a2725031132a1c3132a42588df12d60ac7e55254908b7a987272a48d5b9789520a9d87b8176f2b370965))
(br 114
(k 8 11 0x46118b571afa8b9384c8798b932066e0b80b0f103011878ad40c7c9c04f6b1e990f3019b8d809c68ac226e088ee991592e0dbb867bd9911371501e6221cc17ad21c543ccdcb57c0aa14063fe2bc6d4066e0c426028d819386817870a9259901f68943ca85732122de64e643b4e56847c1383ec6c138d9297c132222a2737948488daf116836df3a2e8de176d4b57fc479689e5c0a88a342da999173765)
(k 7 13 0x3c9b8b80bbb9b8d84b8f986c9c8d4c1285301918abb8780fb1c62e2f7713a984e82c8c6c273b97834009d9ac6b930f5f93f5012bf20d83416a240a978c395e21443de1c00b7c48f84b29382e9d2745f51097c5d04270697c270e6e747e304e3ea2e266209c6c4c8fa87c1f55b8288bfd3d47d60ea427cdb83e2170b6dfbc63ea3f203cc14544c8c0a9486c2702a43120996f29b18765095395)))
(br 143
(br 116
(k 6 10 0x14421714cfd401f9530a487bd2e7400a9afa082e2742dca270d84c0d0760b996b5f533113aa6036a6290fcce824a9854ec052c208843153295f09)
(br 102
(k 7 12 0x2982117d97b8543c4a111d43c618b4c9a472843ed408a6e8e0f3d50b2c68b20149d540a65e0a54c1d8d6a7a1560e4794a98fc496628e189260393c512b7423f10f01e961bda99418b1a9afcc81d2528e620ab1347317fd631423d0f0e313d1314b8b)
(br 88
(k 6 10 0x5c1c3cfc416af86ecaaa0b8b40a079ef255f3bc521556c96750405c431b6e197bc943c272a988829d094b)
(br 165
(k 8 11 0x548dea0be3ac8762d513346395acc5b18995f698038e6340395ccb18b80aceea45e9da88071687bccb1e885963208c6a202ecaaa3045fe56078980bc4959db1ccb39b8c60bac631cc8bb285fda85d8c3c9c1395813bfc878ac8851087d480b83fc3c840fef00e2ec71a0b817216705c179d63084216256c85bf9d4110b3a03b6737551731042fea328dc652189004b40a8bf393b17085941c3e645f842be82152b60b82f8e1fe4232f78791218ce83c3b17638b4b)
(br 172
(k 8 13 0x1887da9f8b585a0f5653f9a4b27097167ea0995c0aa9838771696a318f53290522ccd87c7affa02ebb6a18824a49c2c91c1c4e8f8c465472953510f44dbfe86232a3a994c5822ec4bcc62ffb1ac625817370f0968f99270a7167ea07cec2cbfe99a0bb29bc68079654ded766689d658913a760e6f322b8ee2d8d9c0b938240a6d43cfc496053812f5b511cf4620eed4960a594dc29539d174374f883f31ee229c87e24bbf071763d1)
(k 7 13 0x1708ec60b879f887e25a8c53a176337142004545d949c23a742e2389cc58d4c083c6c6b50a60e655f3d18c11ceed57cc418cdc960ef99414b0c532c6a7566509a6e0c58d4ed6745503f2310700e769f10efa4b707c8ede93bbfb56317053635a841075f3d05341632d4a6be620473163530c65e2998a5ce84b550a60e1f880ea73218a74b57fd8d6317c70b))))))
(br 71
(br 207
(br 121
(br 165
(k 7 11 0x33d380b67cd5e7374e5e0632116cdd38582da907980693f63cdc42ce168e406846c74ece03d9635647c17e1721a70b0152167079811b1d3ac8f87b81a07908b4831e8630790d7dd883da701e632167378c48093183c840f003391f0c6368843c7e7ccecbe29eb521e211)
(k 7 12 0x6c5c4b918c7241b8185c06e1a0607908fc810c48dc0c7c8c043128e5f0bad8ca174505c8cf40f21437030d31070638fc380e6e6217e2416b452c0a96b193918089d846fea2a1949c708ab1858b863210c7a25a10888c9630682eff2eb2b3db5))
(br 97
(br 122
(br 144
(k 7 10 0x5e776ca263625d024192fb21cc09fb88a510585e10df8168a7e69e675958f9184397a392e1f2703eb6f201a3f77ab4216aca29e116a530216c2f3813f727990eca16d959c452fba156423afe97dc1f772b573d)
(br 171
(k 5 9 0x2d5fd45e6362288a5b1b47057766201a8f774203fbd22a120e51ce96af08ca0d813d)
(br 180
(k 7 11 0xf8f41f110829e607f5159462279822f09eb28b8580b450df7615a398a84340ca063ede15994f46c410163b1f1e9086e0d2086e429e603d470d20c78b20f97f4be2ab8f4f307c1a00e3d040347909fbc087b6f903e1a3d835be4831e0dd3cc876413ccee3c134fd026fea0f9d9057dc109e82a5fe0e47cbf153b2f062266699adf2211fab2b23)
(k 7 12 0x23dbe46c05b082eff20f41715338d8341b8d8097bb119adea5a471ee0582a5f21685a7eed932aff82744170bfd14b232103e462fc8cf506d4328180d2b3103684650d8cba22e3d9041b6c97cc474107e63e429e63047c3ea11c7c841f5412b2313))))
(br 112
(k 7 11 0xd2307862170927f6d92341d100f23cfdc560e1a6502d0723410ca2e3b9946c47a09190e23a044d91ec862571e1b6a4e11e4e2091da84809950f5421a03fce50f4ffe0495d92485e6472b0717fa2168bcc11bf41b52321)
(k 7 11 0xc9bb293108e3f23b232b048560a5925662139182f3150d65e65212360061f99391c79241706f5ea6fd07d47e4c91ce89470dbb3105e68f609049c872ed3f45e7703232b1305d42030d63612ca0218903e23ff6f87296506b2b01f9c9278f0361cc4248341f523c8f75f7558fe49381fc959257f41fab21231395)))
(br 85
(br 67
(k 6 10 0x2fcb7fc08fa5eec25409e83e12b7e85f91f05dd807d088c7c4a721583e40b2500f075a8fc09e97d82fceea6efe42fcaed3f45f9168172b4b3197a14fdc1f0dad5bfc179715)
(k 7 11 0x1b2165a8c66201fbe21075a918f802e5f9639b0ba7011b1d3b385f9638d1f2517e106d49cf42f328c792259fe5d76a3e1e85c4608cbe0454bf0bc9cb512d1a4213b28f82f171187f3022a0e66ca767ab252b26c378d8c416cdd8c152d909bc412efc866c969c4b838fa8bb3137d6a18eac3b2f212317e3fab643d2c46d380f33b31879b8633f95f9251f0f7))
(br 73
(k 8 13 0x1165168b8ca234b4096517cd04b1ea46e8803d397db383c0fa87b86737f90867ecfc8f59c21116f92fb07ba31a2ec60ab2313550790e0424a56aa95652ec12b7c84a825f88d4393562ecac373dc797db1938032faa83d0715b561185c2c958d7e4128bedbe853701c31ed5df7c41b105e14b4126d45c1704ca8ab6c9565f181248bfab2b0708f419b1bc5ed48c0b9685e4e03c125a05c4c9fac0443c7cab08c7e6c2e7615844239ff0227ee04afc8467affe1ea7c40b8f175b25214b)
(br 67
(k 7 12 0x14b186570c4815651703d2b1957fe245f5f902abe1fc915945d540acdfe2a7ee17d73c3f705f3cac2c605ddbfcf40be7a5d9c5f90545eed8cdc32c78ca5602e23556ff159687a2b9f00f971de3f47e47a9f05be13d046de04a38fce78ee3b9e84736dfe05c54159b03fddf85c8f3ecf4ac118fc9bc0b05d1cdf9e9767214b)
(k 7 13 0x158b14131d5411a541a573e07b81e1184756576207b92a0d1195c490a58047925f6c62bb102fb134b005d56b59c1a5891a595a54842c6ec4c4aa584b3fd7397d434ae7c27cc947c119944a5f626046de247510f7037c97dafab7a8bea1a952b2d27))))))
(br 183
(br 177
(k 8 12 0x671b2ca2d11175501e462519c5d8cdc2280d43a38191821171a6820b9091ca81b208848c3285816822ec6a6104361058c2d2a2e6a81f59b5fd020b1f18293f40b8fe8fa858634a83fb23e62107d059c8cad0ec7210d6cd84163bd2527154de24c3c9405a081fc556b494bc5685da83c5c210796a972700a110f903fe5c63108b66d16aa9fc8b802ed49c7cc25d1ed4840fac992a473f94153234b)
(br 197
(br 165
(k 7 11 0x6715b8407c4fe4453f45edf83f1bf06d7a565fe05f7e5faf9a58961ef374e37e818d9cffc3f187af949820819f986367a7bfcff17e2b1fd3900e0fcd9e7ccfc42200e6e3e657a908443f729d9d640f98849cbf4b9b2b2ff1f)
(k 8 14 0x50a703076708855030165c0194c440ffd8c0c438acffd4d9c7c4fd26e9c138684ec617e43121093a580ff0bf1f3109f9b7a584ba70f9044b2163536705f90a5c48c7a61046f214b096821b90b1a988da9184b23329b200a466e97aa838d837a58dc374e2bf4052ff06ec6104fe52d3f48c36221f987e69fa028c6a611e15385da8b83ea2982827065a76f15ac868821bdc8c369620caa9b384fd0faf685f35f9185e9c2c55768230d12d541c4b411101))
(br 97
(k 8 11 0x123607882161b082020143fc1c8d2c0be7bc2162041ce140948d8821587f3020e46c606c244106c1c8e5409034465e04af827e9058e5070bf9f32e09c041690839fc91a5807b5016424117047027a296306f876500412235f954fd0240d1197812be023c208c0848d827e902e82160b9c237091b06c20848824e022083ea4e16908391a5805909e8811b1024605df88e232f33d072fdb21eab858f19190846836a102367a0460424a58c07e61cbe1b0906c27012395af3)
(k 6 10 0x1bc412cbe55a0fa8fcb3de85feab1563fa0373fd31c6a7a8fde04956405ce16303fa7eeaa6f9e03d942e258dcfdc23bb04a6e822d4fdc233d218111))))
(br 175
(br 97
(br 116
(k 6 11 0x2ed7f4cf924e0d1569d210d85619c7cc5dafe9769f255b3e493833d595924844c8c335ac6c10c49823b876509009013b09246311341)
(br 122
(br 171
(k 5 6 0x471887a8a11d77020578222723617a8440dd8e5bc813dc9)
(br 195
(k 6 10 0x2c1a072fea419fd63df2684699088a7ff0720477922c8429ea0697f4ae6c479d81618eb20e1b88674ee9d9c3b192073b6f504d84274ec878ea40708ed34f3021671fd2b13bb23)
(k 7 12 0x32447060e20cee74357268462177624f3d9073765646262b88f234102b9dd3aa576479206c2b231316411a79b64cb1e13a763637c9195838159189a5c239dc96fd4f70468223c8c573dc90826219e0c117249eec8c05ab8e95766da9eafe9f9823098fdce468902460e0ad5f24f405e8b241bbfa8f65e60b23bb51)))
(k 7 12 0x1a09e1c236484e6bff1aff0464e09e90310d1b958470f1f25e0c43413904c724030ac9c8c4c08c131e4e0471e4fd603a744609c11b00747689886200e8e624fd218858b51b848d855ad8bc841f30d82fcbb8c6ac92760220ceed454a485e3bab0706707d583eb0639a913234b)))
(br 177
(k 7 10 0xf19411e9aa867231285eb3918974c1ec66e328252328594bb0d5512e460d32ca84b91a7c894ce08c0d6205bb04a649f9afe8256fd1f9a7b86171918bfc925aba9632703cab3ff5f99c9b8d2ac0a09c0423210297f8ff411908837e028076ff919093bff821231f5a94b)
(br 197
(br 73
(k 7 13 0x2300b3104e96476a02efe74fcc07988c92729c07274b0791d580cf4e5f608e982d7ff0f633718c2127b9682d630f1154c9632b270b4124e410b1eed5210f124b67cd3d43c4043934e1e324dc42ca5399c33d3acb197d9f887fa10803c857fdfecce1e27e21245ffce07da89d21bf7ff4b25)
(br 63
(k 7 10 0x42419b9f8810918639d571f9d3acb38031b0974e622fc834c65a83c52c8c2c9b11242373f10ad7fb2fb2045fe5603dbf41e606e8fb15b181bfd9c84ddfc92a9ea561f88421fc9b8fc58c06e071f6cee76fd2fba75925)
(k 7 12 0x2ac3280d3dc318187e2caa207e21e3960ff43dd66ac945100665512508c3f917f8649593a88c67fe4b57360319283192c2b7e868ca1284a6fb3f30d0f70129781868dcad653dc046252fb08c079197dacb19b81b918464ac64e034c407fe7ccbec94fc4094acdc039190a5d591ea2aebec08624632fbab8f59f30c65f77a118367)))
(br 217
(k 7 10 0x2ca54b4250a78c31dd896cf56423389d5902ddc28390f0fecbb8704f56cec6060424f7a0467a9ea673f10287883d591561b360caae4e01e731a329eac810c09e89607a541a4e73364a0a4f42769d657aae4a8c603cffe9c7f6ad9cac3917e401afcbfdb7e8395f92911)
(k 7 12 0x129c906dfa9ee2a4be4a90b20355ad8fe9c82f9ab1f907d51ee08f58fcc3ac3d3e45f565592c2765114b6362acbfcab7f52f2581022721f893e6ac588866c211392ea411d587acae30da7c846045dcd8b22ac366c28cd8da7cab8d50fcd3825cd897523f35603c4b2f15a6e363f20fcc6c792f3d810514f8849e6c669fb863df2a938230790a5d480628cd93d40183c362f813f75939257fb2b)))))
(br 177
(k 7 10 0x5acd0a90b01c8c5d8c5580c7e401b1988c62eda2c6161058c8d2a2e4e0d1390b1048c5c58a096cc40dc5a462e45a4c672b31cd05c0f8aac27e31f90845c8c2b478570e632aa61042c2e4997fd2a0b3102136526a6bfadfa126a6bfa7e61045d1614c7f44f92f91f9ab234b)
(k 7 11 0x25808581e3725948319b92ca4ff6220c9a9ab13e422ff63f218c962208e09495816760dc2327049783f20fc94ca810918c57f4ef0463f22e31ab0463f33a0580913afeb7e8951f909c2eac04950594a5866cb82c1c28839e818df98c99b81bb1e93f40bc1296353)))))
(br 63
(br 175
(br 132
(k 7 10 0x48d325238872509637fd01f61204829119d5503dc7ff5ff0245a8dcea6815251ee9b19b96a4a861b72a8ce6e870fb0900959250f4b1bd3aa10373a668873b5925030595ff25698480da111e6b59250f3f1)
(br 142
(k 7 11 0x231dbb85ee31665cfd4210363b377704b6a2106e4a065a08c5f81929083625b55963001239713e27d04b441cff58ef1fd1de3fb3eb62ca9c02833b25b5093df1522fb83b52501c8c852c159084215e702eda9d9888c0fe20f107b9dd48192bb84b8f35a48ceb70d6761acec3b1fdb525593f1)
(br 112
(k 7 9 0xb53a1f612048798620ec5f913d104c1f6aa46099705f3a4a85ba6bc9284876e30df0e594fc482b3b4b87d9190823830a8231b042b25ecf9dd38212ac484f9d96ebfa4602c84466efc0c74f3a13b8f36123603b417ff09254db5)
(k 7 11 0x480c0187d806bf2aa08c235f9551302caaafc9180987d9885b89afc918799a64d34c3ced43f5210621f6cd1f8818684a16f4f24a14e81285f3abf392238127447c6420dc379d04a69627fd13ab216c7a86fc9af137d3b501db393abfe6e09425bf077fd89084b212bfe82cb3c7d81a7fe16da9be98076f06e741b9741c0ee76a26f3a461b842b22d255f90363))))
(br 183
(br 177
(k 7 10 0x1552cde12eee418765ee9fb7a036aa6e03e5d2c442fc9fc42c07da58882918064a07c82dbb45d681fd3f8db8957fd1543eeb66c08ece566e0960c2505d6a5de85f908fe76505e7f25a6eaa1048b4fbe30b123b51dd04841fc96aaa588827e8fe87c8762f98c6413f30f90ca1eefe20837f23fa7f1ad0b0078f1a0a588f3baf92c5f92d55110517)
(br 187
(k 7 13 0x6cbfe6c951f90aa6e8a6f06c79039957c4b01c40b28db1a39e81212c259494451fd46c318d838637fd20cdc3b2053c43b1fd1112e76376a164ec0ad7f51fd07e53f56c5ec6258973ee1f8e07e316c607f6fec3ce4164071122ab58cdc074b412517)
(br 197
(k 8 14 0x1404dbd38aa2a818a74b0c60ba62f887214b89b52306eeb66805230b4bd54a702b28d802b188822319171c4b078fd44b55971b18c0aab34f6e1df845f21fca7e88a0c6703e45905117f14b23063113729c117f14b0bb51709f0d6362325da637b7886acd3b389fa12c5e9c2c12e1e61ab20505c5f2669643f92d4fd2b005975f9f3110109656394adfc40303e2575fa12cac1dd2caebf78444384fe45ce11f88185e090d87c41fcaff97bdea7e8094b031819974d64fc43f90412ff2fbf5f3a725)
(br 207
(br 67
(k 8 12 0x1f2560917b5148217fd02e826e4b00c6f9a4a0bfc23b8b9b87e21f60f266af9b8b8aa0d2f8aaca1f6560565ac6cd0172d6308a2f9a6f3f9e0f43d290b29602c5cded43e42302d4b1bda8b822979b98ee523a59ef084627eab45c7e401f28ca32cfe80e1bb29fc807ca39bf703403148067f2438e4a1e60b8e45eafd012521145cef5fa5f22d45c4a9fa478be179108cbf22d83e45cacf6045a9185fb51797)
(k 7 11 0x15a119e9581552c5c8c4b8b8d836172506317118d8172b256f102e4b5a1283cc1f88aa965e2118b60f9172b813d5902bcf0ac3cc94046aa3625590944b9f0f10bf230d895643dc2c842964a11ca8340494803471b0fb2ba702bd38554b81592f108c165bdc8efdc0ba5a088263472b3d9b))
(k 7 12 0x2387cb3811da8069c06c2d17ad0953f9173d81255903ecce08605de293bc5fe92f725bd0e4ad1f91d21e1b01e3fa5e69505d7c3e416b5e23fbd22317c064a1cba45f842c9dc8c0091825ef036ee465fe390f4bcc0d87d97e41b177f58f196546303c77172ab34dc128796a2e965f95f8111)))))
(br 187
(k 6 9 0x6e9c3f26f14f6a16d9b4e524199abe23f33a3181f94b09165941f905b53076a4a2c84b1f8b7c199a6f3917c526cd1f9a10c6415f0bf20e56cde6ec79204a96b6930f3d)
(k 8 13 0x2b57a0e47b02b24a0ac03d97b4ae2b073d13a2d0fc734df4e3d29c101f9b512d68159f9cd821a92c803d3d486a46b01f6a42b25e204297360bc84ca1f65f92b8104b16d4902c1592f10f33db715a4a128162c27e8bf034981f6b5a4b064b8065a9196a62164d82f0b25f636de29b6fd06cbdc969cec12e4ef49d38cc4284852c3c48b54a6c310fcdebb88b54a6c94b41c8db7d68315b16876de0b0513))))
(br 55
(br 183
(br 67
(br 163
(k 7 11 0x254bf021d29e39e0f301790b7dd79b382310654ae0423d7a8ee0efc69e39e0f3254af3ff854cd50fe817252d48e0c00ab2772f3234a9164f15f811f70ef4bbf6a8be12afdc183695810454f12fe14d)
(k 7 12 0x154208be29caf4895534509bc22fc08d948481ba0885143b0fd4abb20dcec1c6c41950039073fcfdc770f3e10980e76162e2987ea7f24118c085dc5d2c4118c854ed48112a9fa8313f7843eaa61cf1ee952fc08fb93e3f727c5ece10c59d838a608243269708e427f296264606ebeaa3f10857b17c8564213f10412b5fb27c56ce6ec63b8415f03c777eb203cdc8521e74b25))
(k 8 11 0x41271097eec404a4e265e2ee0de24e5e25fbd14b02591d39d84d4b255910e95530959b3841e27a9a08e554e3fc4f9e84c9f0ba6ff9f7708e1c3c44483ce1da2a6bfa18d3d41e60fca7e89f17118471fa762b45c6abf89189858287a18d4c1f68a3583ec5fd103c41ae054e3d63fc0ef441f62e2b9eafe81214cec5c7ace3604ca6be8ff02b29afdf9afe82603ececac098eebe822b83ee833f71f35367230fc40490a421e08c858c01d7d34ad13414b258b))
(k 8 12 0x12604c5f65ee2984eac9c7e4134a76a4e7a1959c31d492813b284e9fa5613007da7ea7a8af354c7e409d3d704182ce2527652b0954f58ff07f3dab50b533d510c42f715e6762fab250959a52188964b0623ff04932b0ae3623038ce52a67b161e8531f9ab0f425604f4a4440beced9c0992aa69ea0fc59409e7c8c27256367830c60949d94ac6b158162b634aa98fc96a0f044c10fa95b299a3582d8d2aa67aa207629a3fcbfa25834f5a90ed0b531f9491f))
(br 175
(br 47
(br 67
(k 7 12 0x6f922d4dca71e769da3eada5907d4531d8a63f22a898c64a72769bc8f4a9c81e7706a201f4209b7894e4a40373489678632ec6ffa339341e6e2c97f56a2514a5823070b27f24a0a52c3cd7e403f51fdcd31119bcff46f18c83cd3101c4bb5236f50427ea11a0caa9db85204c040fcdb8067636de012961e64a0976a1e607cb84b410432a7fe4a92a4241df532315)
(k 8 12 0xf14d84a2a027c75308d2e3c0624e3f2a72a561a21658c8d2b7756118a8ee326ae3c2a2491f5604783567247f8acd8788a63b3241da58138f6323042966595aba9052d41c9f886f27550300c37551301befe79061e67e21e08e0c33a3cac3fecdaa6dc0e66c236f8f3c89818257905c2b18033941afc0ec94df4c1d928787629324ce956f256849d940f0270dc791b2734139bf44f23b47e462230b072365de8b2404afd86f760fc9591c7b18ca41955351))
(br 67
(k 7 12 0x27d924115442a98cd077fd635112bce0952c67afc813214b29ad8531fbaa4aceddc08c852c298399306c68e0ad4f35bf410a594c14ea4acec03a9811c790a582313954704783b1bfe97e49f4b6f13e1a12a31f684eecad4f36dc1084b0f813d00f2b0fb4f928630513f2e4f90a588f10afd984212b532315)
(k 8 12 0x4139b10f14b04d918a92a3f2a6561084b1320d4c4b07d81fd41a98415310a5c7bfd9788a66fa15a2962594c3ed3d404c9d4c255ffd2c84aea40ac9c15c39f8b287e266bfe8a9131593b184ab5d89846b4a95832b5ca87d83190736b49218c7e73c6318dfcc2731a395c7a9a883f20798995209a897d85fbcf095e7d118d2bbf521cf0f2a1e6106545dcac3a3d854c151e93d412c3cc234f5df87103360a696631e8557ef3e3c0472e73363d9f0f105)))
(br 67
(br 97
(k 6 11 0x7e65dc252120036f91b3b18c7e5bc630248a951b41fa85b7aa56dc63076f90fd48a95210fd43f50b23e55045ccd5aadc31b689ee1a0e31c7f36a366d58d2a422551cd94b4123)
(k 7 11 0x1ff46e1dc178fd378f042ffa5a8420ba0afd8421045cfdd7cdcac8f0b4168f9e887e2ef5ea2f84cc610caafd8281dc6f765212099b231838d8832a2e0de3d760b9dd6418c3c25495397f15fb171f70523970420d96a585f3b88ece5617e48c15af8bdd9b84a8b87c8bb4b8d896dc774d9dac87980a2082e25637fd025210f37d1ec67e203ee029b242776a4617d3494631b4b8b))
(k 7 12 0x17ec1fa9bdc3c66e9c9a02353b75fb04a8bdba9a6804296834f2b365629846791357efcc4d5fd077c64d068318c67faffa00dbd4e9c1d8b8c63b6f4d1b00d9dac896420de76022edaa9d3853011f5236700f0866cfc4ec5939c0bb18272c0bdfaca58fc534962c097a29ea06d2a2e9a0589b08460b71d2a3f205ac817ca5c7dc8c16bf611a3fc235fd8b0f105)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0xa0000300200010000000002000000000000000, 0x20420020028a0002002002000000000000000000) :=
  (br 193
(br 99
(br 77
(k 7 10 0x703f0ff1ff038334d072b3c180833d51f898fbb7d8f8010fc5f5466199e8661fb385eee63ea217a82f2a30af85ea23b08016117a97d8fcf41705d842f9a87fcce6c0fbb08bd4811987e1a99bff9934f3fa179be9e1af58411ff1aa283fe26bea5686a3eea501670669e0cc7dc4c3531833135b02ec635a79fd0632fb4f0d7ac2f7135f57325)
(k 8 16 0x13cd1104b4de2bd205cd440fd26d477442808f466d5001070b21c00f8513c11f98081d0b89abb681317091dc0b0141d55113c2280544a50fea7ab8513545e137f905c1c3ff4a17bb55262f0bdc4dcf049405894444397b0ada3fd510bd85310b94a4a035e92f31f70580e082e311ccffc31c2867a31f668d38d502eae337ff515f529daa6a97b94209998fbad94ed51ba5e63ee0218851eb010b6f31f6707eb2a07eadb8236dd8157baa02f090e3545c243f56d510733f56d2561))
(br 91
(k 8 13 0x104747dd4a2a329e817b818e83b7baa5391e7e3140d846281c883d1dbd00d263282a063bbbc205d81c88e858ca3f3d5105e2f723c7dc547a07b98b2262f683c41ea3deea8c7156298402c0c541dc59102a6f7a4998a058198bb63bbbc200faa7a5289f2216a22e0eb4a020c2323eea51311c1cb08ee28fd89301035a7cd96f9c4f871d1e8820311c82439788cab63a2b5e2bc35650108e8209a102a122e3264cd15d8be4451354e5287fcdaef9ca55147311f)
(br 87
(br 131
(k 7 10 0x1f993c42a061770fcd9c045403b282fc1173ded0f5c205cf7b544010bb147ec35878ca03056ce30e7c86b2f076f3150bc01dea064c018ff83fede62aee048f4e65a04835b29fb8df656703cd25)
(br 163
(k 7 12 0x18454619b0c11f70b8dee339b0f701c661fa91c5d87b45b2dc9ea9b071843915cdf086605ccd87b544171ccf2173297d8e6510c23ee2f506b611f717acfa8bfd9417ab29cde42f7a01c8ec8cdb983f59b0f73f25)
(k 8 13 0xd32f70bc7f53f25f91367f2217b09280075f60e88efcd9365661250942b1f335112272199cc339b0666fd9b2b0cd9d442386b473f72519a1c8e92823c780c943f73e69ea0cc943f6af9b03fa4a1285e3b5e2ac29a003da1dd9d22af3605a00c76466cc21e63f601dc167770826b3788eafc0774daf9c2d0c4209f98e9ff85b7e1ee0d63a7e60086b7710527623b82cf36005dc25b889b71c10bedce76c39c8eb0d78032dbb8025a3382e334f509f10757031d510b)))
(br 103
(k 8 12 0x24f4084ff46d10efc8a88091a9e8a848b687e8af456bee8c53d079aed842b49f6d7870921d2c440fd2bdafba3149adabb610bbdf47c895ac2a3ce15e67114d0da3f6af0b0d6ce0dea7f6421b4225fd21df91519b1d26cbb079b08374f36f8e6ce355158417a79b7c1af79afdd841a8755c1f4d02fb3fb7ff4de0b3c483a1f35456b2b0872196b7049b224ad6a25a07c1f391100b83cc67aa275a0ce453544d705b1f151331bea228b08798c20fdaf3dcd)
(br 111
(k 7 10 0x238749433137222b25067221dc94253367ad51044a20ef5e1fb6128eb8582d511cc94169287b88fd07b9f98e4d11dd36d7bb5e3759c3f403cf20e17e114496441ce0f1dd07e100f0f71501e2a03e0ee8ee235e08edadf61ca88ee22045ceb400f1fd1f72fb0f715252b3d)
(k 7 14 0x33404e6908dfe1287d8a308dc55beddc250b4cd2fb2ff06b2d258107917fa788fde91e1692c7e8027a17a05879ef8ff66c7ec0799e87e6163b9c8262503b26073d31c2c3bbc9ca7883b959b8ff23b9fe77c7fac704a1d656f56d0ea56093596a7a8fea368427fa2b07024b66dcd440f837cdbd13c55b034a1fa28809cd3543ea20cd91511f2ff08ecd1fa7a5bb))))))
(br 205
(br 103
(br 99
(k 4 6 0x3ab6c281f6d871cb0ec206a3f0e4b7f)
(br 92
(k 6 10 0xd60eb6216076253e6c4f610ea9e60742c73074060e8b85c8986243a803456f57f308163d0e8815fd23cbed364b22d6a23140c6a00722a2170fd91ed1af1d05)
(br 120
(k 5 7 0x1f5789e0f43ddb6144f0fa344f890ddb644610ca523d516b)
(br 64
(k 7 11 0x5d140db5988520d8581817b2b1826b5e49886b2903470573d05a88525785828579ea68a2169e20e4f4579e97a8ae0fb10e0aca2bc1461514fb0bed0dac21849546b457948759109f5ed609ffe67f72f33453ee142e6c740ba2802c386836b087eb5dd4740d8d6872f010cbba008fd89474d49b30802c5050315)
(k 7 11 0x2594888d1930518a9a314142d3c41c95e5ea7a3088a222bd3ec142fb4079b0802235a02c7207997804446ed7828089c97db6c0f0babf1584541453c6390b6c885213cfecffc084db9e16a30a215455e256b9b01fb5edd13d8414978429618adc7c443d0ae7ae6129c87a9e2ed0d6244fedb514cb5aa22bdba7a27b0829890c56e3e4b118f90a29a0db22be07595cc516b299b47)))))
(br 99
(br 143
(k 7 11 0x1026096243afa87f6eea24f61374010a69c7c0bbff82e022782e025f6079f85e1f0bd5cd52f5a7252b0033e22b4047c1d0b8582bb798a82cbfc12874842575075940ecfb91c5e9c2906aff22d1f813747ea208ac84172d3f7f1a22fa95b6856420bc380f0702c760c3f327c91a2b2f507e0ddc2f0b8ae3aca215b4329fe85e1c1f0549f20717a958deaa2e20208e2efe17a87c2f757254fcf)
(k 7 13 0x4ab7452929bdba952b8d01c122f51c46537889e82712b29614ffc30a28010ec09fbc38612d045a5251143ade563f8de2f52b056060f61df01fb0e0087fcc20085c1caf75e402b0936fe1604874008e86c0e54542bb7818e0a08586f194bd77d2a5602f242e79613d))
(br 91
(br 163
(k 5 8 0x156f0788078ad7836de579dc099337cff8096f5f3370fcdeaf31)
(br 63
(k 7 12 0x4b151bc2a0b4043a0fb1db072601b28580315508c4478a8bd2e78161f85c5400f9c2ebc0e857e38eb9404031b150cb8e16de01f1ecaaf1f0f703aca075442ac50302a3b60d442c5c3f60785c09651f91)
(br 183
(br 13
(k 7 12 0x2d8dea505e7a8030d1b0b4030e4163a9fa10e3a02076bca73d40d3b8dafa8378e585dc447c40d8483c7c628d8de52078deaf45013703c32809a8c21bd87741ba5091228715eee9be7dd0913fbdddfd1d4b)
(k 7 10 0x200b798bec7717df282f77410013730bbef881f775d06e5a012723f6eebe048745ba70757dc091f0dea3a0907d5e5f70f4b0060f01012ee41a737e716c3b848f83905bb874de048fafa801dfb9045c1fc50061dcaebce4e56f05809b8172f03dc1737ee8cb4a125781f3ba0b1d4b9b))
(k 4 5 0x6e15dfcc1fb4b1d07caf296f))))
(br 87
(br 43
(k 7 11 0x17f9cc0c2136e0d43dc32848d6af1d2b6fd088ab780f92bb983aaf150b08a3e3582e1451185bcfc1fb1297ede1584b22a2f202c044d058ed79c811f3d5ce416029c7f41d1d5dcef402e7dcca1ee3595985bc1cc881ef4e790b82b0f765253d)
(k 8 13 0x295e4949e20fb7922097b69437ea94ac1eedf1a0af61288e83aae1619e1605a44454adf69e2e600e8f7a0b0194a23fa1e8e3107570e4614d0c3821e46c5e3faae4a15d7a25a53080786c5eae4a1ee0588eaeffda0e813260b97cc6216de7a02cdc8e2be342b8e8588e7ade3788f5f603c731d4b0b01e17473d61204de12c88f26f6107e3f7397f11285261a8d80939d088e7afe6f194657706cd42f0925a515))
(br 111
(br 77
(k 7 11 0x12bb8a83ea206b1a3e15fcf1a08ec72d8d11d86bec1d0da3e202258d87f7455bc3785b8ffad611dc441c8fe877615f0eec35e0dad1088feb09fb95f637eec7e8a80e011771dafad0016f561088ab994811c10c431238d83907886b6fb6e9453c51c1d5c1151c1c1e239d69488e11c7f43dc476f153d)
(k 7 11 0x3083f365206177092104b120903c7c3ec440f1185dc35bb908520e66d1c03cdad1f9c295f987b5a03776d07c9b89075b1239287dac4f38d2d510a461288c28d0c2be2a2272244117f390828fba7a1fa24d2c23b09484bdd07b8de24725b0b7801d79482b8ae5fec2579c9481daf003fead6de2b3607c774dd0b1bc5a1ef1a11f740b42d5c0b47f9cbf85a11dbb1f29b6d0f73dd7))
(k 7 10 0xf41511047573d074ae163a83aca5208eae7a0b4f10ee6e329bd58eda3290835d891c7429092d9b51023c0ce43e0ea14438e8185c2e35447ec0b8f8651f9b0b45eb5a1682d1b1fd15037cdbd04b1b021fa1081f21cd18b12837711072731f05e93771ccb49416e384aeebd3d51a5))))))
(br 217
(br 103
(br 99
(k 6 8 0x10a3fd16e80fd73250758d2d0fe14d517fa061d443961c958461688fc3a44ecc4b2b92847731f817f)
(br 120
(k 6 9 0x24457d6b0a680fdddcd9495e7a40984fe42d88229c948d5ad1307c5f65fe03c9f6933297a87981d65819151)
(br 92
(k 7 12 0x4a76b083506a656b2f012ca6e757ff1b63c9fce4c21227995a2f505b3c683e256b4537cc21e6a207b81ee9e22794451452bc161f0f34f50f4ae076bc2c3fda0a2bc2c0f32bc17442d85d8812d6b7cfe720b519b)
(br 148
(k 8 12 0x57290a31fa28eea68362d9487ce42bd34440f707ee441402945347adf69e21c8f7b43189a1f9f5244dc441f12a8d6839268895e0a1a26fb4d1107c1faf17c7adf60a9e205e1f9f523cdc46b42f828f7b63e46ea8839dd07b8284d5103dcd147ee9ba0f76fb054f10c2dd51ad374720f828f7b79c3d2b864d6a88147c1943ceaa20fd89e4a5fe8157a6a7a85233a881fb10ddb47303a5272a3225884539516b144af05d19b)
(k 6 9 0x121281827a680a175e0495e9a3f6308af4d1125144028580a9b5e029847ec6107322615125e71442785d784d85136447ec4f259b1d)))))
(br 93
(k 8 12 0x3f6f2520df692fe00a9205e96b755444c3ff0ff439d310a883dc49145aaae589451e3cada6b38f80b1fb01ef2171f1da2bcd8fdb08852cd954432a8924ed4f7f026a23b42c4f137f1702c52611fb05a73512785728d293d9c7cbecbfc02fb0bed4f0188629f336830b6fb497f052c23f601f70a656fb032b7adbd28893c0a689fd247e9c3999c56a3b0a880ea591e8ec20bd55fa478fba3c88290a6149bd)
(br 99
(br 143
(k 6 9 0xb0988166ad83766ad85d3e5441039a26b617d50ef5f513e56edc29d1cac7b00bfa8258ef5804b55c9407a0c5aae0ac9b7f57a705b27cbfc8b65a2b97ab381aab93e5fe4412d7f811f)
(br 163
(k 6 10 0x2889404b2b781955c5ea79676fb7958de1bdbed4e36844fc2dfc37dbf8940955d1e9c47bd61)
(k 8 13 0x288279798936fb1f74d05b78328085c2c7c1705d4457058031955cbd4650ae9e069a278597db797f86f0b001510b1f3f00c0bd5e47c3fc0f9fa83f0acb7a0f89443883876fb6f110946fb0bd4651f826c25e601bcb78b79589bd103a9b0b777fa7671a37a0f93e9c5ec1ee840d29287f06006ae4a0ddbc5be9cac04d04e26e12804169600dbc6f3f05ea3e6fbd8307c650bd413792b6fa7678d)))
(br 91
(k 7 11 0x18a578581fe2cfb98b4e3e1222b791fb0032d796f002f23e520cad77a3915c3f4e058411f0c431008752c2d3d6bcaf2bd7cc6f076bd3ec57c1c987b81d65018a22e1fb1947e463417aa385165ed035a387b2ea85c2383876bc1a9b91c35316f3d)
(br 87
(br 163
(k 6 9 0x397a80e85c2fb5fc4da7c41f9fc997b41c2ea21e4e447dea69367488e7fa4f54d8fe8c25feae4a0b9e409656f)
(br 143
(k 6 10 0x3e9a017db08ec1d785a940593448978a884b4adf69e2033a58ed7858af0b110131f4d05c2d4403d5c96953d40fabd341f03fb0f91daf0b9b)
(k 7 11 0x528610fd4a614f5251107dbc1102561af4d01191511f0025a5792c742e6c12d3d412ebddc440f96a88580beda501dafc90fcd40b11c631e098881804ab8081b4b1d656f1375e12d2d3b38911fb03debcaf244e44412a9eaed9f92b8fd8724f57692d281ee0440c576557b38af479583dce40f715818c78183acace0065f600c2ebd9c441883802ae13a5836f8d)))
(br 101
(k 7 12 0x1697d94d68129c9023e520b17a0fc09482d3c4329bd58eda23b34dc129b8bfd025a9ea0e9fd4008bc481f812d9b510211bbc98e850bc6a88fd832f2934264a095947c6fb2f6343f40fbb8bed1a2204ae62623b340b1cc4d7ecbfc3707887b9a098f51ef4129c8314d89b9c0a8d28238023e72a2145cd1a1604af336074ae4ae65227c8239c9a6e63ea57253d3f)
(k 6 11 0x2939374f41ca880bb289a9c3289801edebec7e9e3472de2b4dec2185bd9ce652144229e2ad04739569294811c3dca29e24a6f573d2b)))))))
(br 229
(br 165
(br 99
(k 8 13 0x42a4d3e34438bc5fd40e07b0a9e5eae64f889a17ab98cf4f15b36100203e9268bd44d0bd5cc1873d5ea6f14f07e8ad981f968da4f8505eaee138f57ff054cf2f5018d10ae6a71457d42f50cce61f727cc0808fb3839abd4567c47326d34cf15b306481731f7f06fbf72898bd4ad268356a97ad3c685ea7a1debeb6e0eade34e0f5e73cbd5cc0f1785f81af30732d3a4e2c22f5ad0bd604ffc01bc80361e917aef826b70bd69cd381e5152b)
(k 8 11 0x2ac222936670443dc7d43f9c8f4c21115d705434e04bf1fd15021df1156f610399487ee722aee220f6b544ac21db58411d711cb318e5e756b2d03e9b470f40025f66675a5ace0ca5b5ac2a23226ce474b787d417c58455340669ac3360f7396f30049edb881d35f9c8a9d22f75b872565b8e585347f4074f20315110519b39072c22a9a0fe85ebda7a0fd42f5371506e2a5a018c7369400c04122a0ccd49b03396fcf4f))
(br 177
(br 155
(k 7 13 0x1e5dec28d082c223a8a360c3cb08a8df6e958fdd2a8d07109651d72474a9c37831799581b3a486602e5e73ee2ffc786b67f7a7dca58f3f30f94b1b061e4026a1acac0c553c2087495478d81d0f99b154682800c6e791a7f3084104cfe8043e32c6b3a4861bd00c20d28be7803b707c99a78bfabd07b8038fcf05bb)
(k 7 10 0x15cfc985242cf445bb995a4838810c206f252f4a48b818a496e1f5290700766568081d9b00461b3490716692bb0cc645d3e5444909a920e066b401bc8b303e94917d513c0a278751505bd5386105149f8fd94a02a78903360026a1984a8d689e078ce69d202d985c3f314701ee0a5d81694547319879006043c731984cfc81e333f11433a0e983cef09d5491f))
(br 201
(k 8 12 0x5247e2a2e0562a920e5be2a7e0e1c84f450f43db34933ed05c491e8310c8ea68ca52759f81d9b0ca5ee3d49031b33d1cf69983a880362ac29e9a01cac3252004010727f632efe8e87f8010f0e838a82d780d828a85d027addccd7b291fb00e293742106dbed8454fc26b380a8bd59cac18bb804d4009f9847672b657902a072a9215e0e9a0246c541f15d83a2a520a0723a1eabc1d3400cdcbf310733004031b154f6f)
(br 209
(k 8 12 0x2a09b2b013900e8ab0a7815346e8a82a56190021d15052900272074558a9bd35e0b34faf15171ba0877c58454005e45524229488e0d9b8c20dabd36567f608abfa8d1d8715050391d4d01fa8f88e8087ea362a9ede1c86631830df066a7586427ca4b98ad191cf682487bff8de66378dc18080f02d2e28d519012a2238c925cc2f0f3d645df55b9c948092f0125e07c9a68c52f06d14c54d390026a24ecc1f7010f00427a407b26842e01ef151f)
(br 161
(k 7 10 0x7416bc3f6769da7a0e8297a1ea8a48397a89203a880faa31466bd342f7a5243a4f4939e1245c3d07bded0ea0a3f607dd3c7a03ea021ce9f4872930e74c3fc0e0b5e2a20cc4b74188e728a02906920e02e294a13f2bea0dcf49039af0f05151f)
(br 183
(k 7 10 0x23ee0b5e3a47dc7c2481203051b03ea963ade0280b7a3f0cf8dbb079cf394f06c15bc6f17f4203d7ec040f3d05af1fd1240082d794a02684147ec07f48af8f7025e4e47c13e8534028fa8e97ed30e4741217e39373ff031b6f6f33bdd200a7a6fe94f11277e075bfbcbfc07ba7d20237df97a811684fd5f1ee0339ed)
(k 7 12 0x6f39510af0700bdade0207eef55f8a579bcccbd41d0493307d50fd80cce436936f45024723a13caf056f071fd05124839981bbb4683f61c8da4c745fa7a3439bb076f6f34d0332f5310c71404bc8af31093ca33d32f5010020ff0f066720de723f9179b79a6e986f2f5269883879310f272021706aa24933451f)))))))
(br 253
(br 189
(br 75
(br 87
(k 8 13 0x678fe9c9281612aec32720cc66e79c8663ea3fa7b3e20c80b06f9f763d5b771043a00d143ea058bad9694a3dcd4f90cccd3f866c25f60b8cf3c0b1907f21719e79e8cd01d28412d0b67ed02c1685b7981d0b190660e250fb983327cd7985ee0b8cfb73c7903a0e663fa7a9ea00bcf9f70c63c0c610dcc2672fb01ddb64a088e3703cfbb067927ade17b86435999c9cc4f302c771af36fd40b5fddf0739a7fb221bcf4209685b38723d2b9b)
(br 78
(k 7 16 0xf46f469cc7a560fc7ec8723c1a825be73cb6347a1b83a1ba7ac18121d2d73912347a0a007c5becfed041fdb7db6a355f66f86e7f611dbed843ffba37c7a8de008fe7b3c1833350ff9e8360d4b4ddcd2435a244761bd003062d06edf66f105c3f76620d241e827f66b17eac20fd96c48bddf05cfbb)
(br 60
(br 213
(k 7 13 0x16b3a4433d891c1fb1905c67da1b5244e3d40fb999c2d0fdfc7496b38cb79802afd9890e49b101c3a8e1adb473870d4b4673c6f01d6d43af9d882e3e0e87ec7a075259cc41fb1a8ccfb817492e8339a3501e41470701c2e3a1fe528e4669e924cc7c43399af439c3f5491d669fdafd4e22dcfbb)
(k 8 12 0x48aed0e1cd6d88038701d040ed89fa8f8866731f244b31e95a381e0ebaa1c646b988de3e20fd47c4198f884a8f1a720288e2399fb431238fe9f9e97a3887fc3ac69acb73eec630c5ad0e3582dd465144919a1f49730a5b71bcbdc37d2d6e7dd805f4b384d97b99bf80a87dd19133345a4907302321890e49b10e487ad19cf1cc6b0ccfec5a1cd7e8c94867e88d7627f67116dd80eeaf599a6f2f3334de3ea0cf543307391f101))
(br 168
(br 42
(k 7 9 0x1e43f6730cf069223d615b632188e649b1124dc05c28b672339e03faae66a8c82dcd87d57cd5a72521995a19eaf58de5e6105e4663ea039c8f888549066fe65a1bec46618819a8de07bc85c0633cdbb)
(k 7 12 0xdcd40cc7d020fd69aa48331f9ab78451f120cc4323a06612d703c139f2df20c87c452688ff6ed140f8a4864773436a1cc5621bc14926e1adb50e66968c9621bb992435b6a1c352d196f91cc7366ad9bc3e520c83c4de1a904b63c1ad6b9472db00c036d074d61439a4a08f89a26696283be1a9627f9412dbb6fb))
(k 8 12 0x1f11a80f9a8d5b307c5bcc37cf0749670e20d47c6147f4439665b22731a03de42e3786f3549333d03a476d8e5e405c28b83f02124d5b666321bcd4379a83a8fd908763ee7f41d47ec848235eb0666a02a081e032107066b6031d47ef36ec8d39814003cf2b6d07d9e0c070fb9a48b3a524816ec0b0b66c398fa48175a32398140b63ecf060387dcd24730bdc0baddb074167303afe670a323787fe0b67f67e5d61d00c1c846f351d4b603cdbb3fb13)))))
(br 155
(br 91
(k 5 13 0x2ecbb062060751abb832f311f9e3ea1f9cc7d906188fa97ff382a67dddfa1c830fe80b65ed3d)
(br 87
(br 176
(k 5 10 0x331f567418061d150cf02006cf9f06dfa0b308b71505cd80631a5)
(k 8 14 0x1e8391f132958cb0e0ad04870f59ea57bef20185e62e05fa45e706165db5c3d5fd308074b1e1e91f2569b5280347616b072d61983bcf2a018dc83e72f30132f32f74082706dfa328cb06160e83aca7a3c856d63d03aca1736063765ee439c862163d6101dcf830f881d0b65492844b01134c6967d431058bfd0e4a82efc04b29e831b7012ca7a3285cd8872059e3ec15bf058f58415e787c42b65491029a13a57f3))
(k 7 10 0xca5fe00e78d5670f6f51a0f40f7a8dafb06daf127e83ee9aa2de3f4ce2ac2004d41acd406023a0aed84b674186a7acbae7e002cba21a2de6ce2a3d0374f300d9d02f26e82d8fb2b38816707de455bccac8d12b7afe2f5dda2c22f5dc8dd167bb49)))
(br 135
(k 6 10 0x13c5227816c547f5aa1fa5200d3c2d8400c58e7e380675018dbb1e4339281a7d2875019c8b33908eea0361afd001509c8aee8ea03a505)
(br 165
(k 7 12 0xf7195841687b83fb367a7e15a32c2a50fd0723982f6f87b88e23a7ac89c8e6399b1d2b711e9d95847f4f401de831cd00637da018ad382a391d22b4ede6188065a018c7373e953c330610ff074fee45cf2f7006c27300e969d3c2f7002e7aa6ad987bdacf7f49)
(br 175
(k 7 11 0x58170b05016ce2b5cf3d24429890a0fd6ec1fa052ed9e92ca034a2480a20c3e84634b7a529363326c2c20c0b98ce330642c21328cc2ee6de692fe1dc0c9b7443fb3987fdddbcc00b387e80f57989f2de7060cc4f1cf6702e9e22a3fe56920172f740a78a9454db1905dd)
(k 8 11 0x185240753cccf4031882a279faad8651507a50145d83a48cc53aa24802451907a7e05a48a54f26c641952a4e6ad80ea7858f4cda508ba2b71668a159fec1a9d241c27858e959b29e83218b08061692065241ee0c4bfd844f0830e92161fe2e006940ad294a05a49faad819b29e80cb0a79242c5c4f0643f5195853cf401a7d284b11db745241fb40cb0a940b0b801d9e8819b30fd070208399c18bfb76038c86629736f349d57f))))))
(br 209
(br 175
(k 7 12 0xd3390cc63060d892321bd9e0cd4778c8e46f6a8c60c041c8280f8d02d2e28a513c189fa4b3c18d649731cc49dd191304280a4b98476fb08e1faa188630a47733348e723252778055d5ba3f67d4390242d908d41ecf1f62bc14930e5085edc3ec7487805cbe1d057dc22b4d041e0284a6ef84d099115)
(k 8 11 0x92190304c2a02fe1483226a229415497f04d441244c2afe0644d47356c528ab540aa4bf8198c89a88b9a61f701f12b013900f88ab0a7815340f88a87ebd20a958640e8a82bd20a535e0e5053929082450c4760d3406e0c1798062f3832b4923d3d9c490284f671246b2d2b07e4f2b52e7c18198b53d9c7f6344cb70376e561fd5048701491a60269af980206c26dc7c4e54b4f08f1f60e86fca8d8705156f))
(br 213
(br 177
(br 155
(k 7 11 0x14a1f23cad3c035287c3a170503f7f15a481fcf4f3f700a2e23c160a1ee1f892dd47e795c682f3ad1143f9e11c0c3312cbcc16ca920cc561f9f7088b6e91de4d2ff0fbdfb7981787104354b9f706a971e0b816071a0dc822f39f712e3cac3f9e9ece5281417f979ba46b0dc3f9e600dedfb7983700e4cc29e05812039f930a481d8f05cfbb)
(k 7 11 0xa516615e6ad8560e3c8208190f48ba48248583802599667f2278e6ad8320e96b349ea00acd241c02d7d46e9259816ec33818c8ba7ca883c806160eedf79f4ace9e05e951a0a569342d0b191fb0adcf2f314a3f3f90059452a28bf489e2f2331f))
(br 183
(br 265
(k 7 10 0x96034a0ffe0e058ba48163f307e0e73dafe284020b5e08a94090e8041da1051fb00f2f34981fd23ee1e684e47c1d0481f54b010f9d22783a0a3ea0297ff383c8892c761c011243e4b1bbf6f)
(k 8 12 0x1fb0748e248fb781fbb7a78e5010e88e7a0b5e0f103a1f70588e7a0a028fd8bf17e0a9fa96476f8f50bdcf4905dca0330e0a3a3f60939fca3e21c1de74f1e81e1d05afb30e40287b88f0782d2deabc0b9f811c1c7dc149202d2de94a0e828fd80b493943a0adf1ea30a441f0cdd8616f08832059ebfa482fd2de83205eccf5fd5e1957cc8e698fb7a78060f83d47af0f0bccba57c380faf3de515e3e2471d05cfed))
(br 179
(k 7 12 0x598cc310cf243f68a00e4f140f0143c42d8196819b1d045bb3510c47d24188fb78383eeb3acef065edef5117395d23e9200ccdcb2634f95bc04047b53c1705f55242cd94191256c0c1c1dbdf7e23a59514045d441be5d25b7719c33d9a3fd3d41f9b3f6b0a7816bc0623ea9e02de09ef2963c8f29e00e3514041bed3c225179b31fb1d)
(k 7 12 0x13cde3787a0ea20de620e0b8de668a014e53f8f7143ca7f21446c1bd7e46dbcd66f237999c8f80f8fb80e1fd5bd01dd5070f998660361fbb6f19a2839a103e5e60fa7a34bf1cddb78de49330701f5091cb78e80a61c56f34d))))
(br 177
(k 8 14 0x2aec19528174f296edbc7315825736104ae71ea05654bf1faf8330bb0bce7a4db861250668fd82c66ce61190a28d254914ab646b7ddd680079f4a9e4a0061b19c6a786149bb6f0660baf5e44998afbdf95a5ea36e5d8573e2028fd8fa8fe8661fb0e6a546a49291a4f3bc19c6adddb78bb24d98bb678dad1bdde0623fa9ebb02df8734f028676fbbbd0e6a21fb12817bb6fcf4d5f1)
(br 165
(br 233
(k 7 11 0xc83d8c888eea32235c1fac2a535cbf07da453c5fb7c3dc47012b7bec35ea328cb5e63387da4636dc191fb5c110fd035790188a79c8a800d9e35243f90037ffe90fccbcc548d2f7007a58db712c3d47394f0112ff393089f5e1aa92ce6133194d)
(k 7 11 0x321ee463fc145bce44011079b6f3391ea78fa800c671fe6f34f392bc4933194d07d42487e8309f9a699e0cb09ca7b79800d9ec29aa54f24d98a82b4b4cce40fc44a21f92228e7a7cd9c8394f3d1f51229e1249f1afee1bd3d940273dbc7d4a5ad0227f2033915ed))
(k 7 10 0x13c7d4fcc5ee1601dd557b2838fcd8a9a00301bb028fd8614f00c9a009c82d78a8bf01067942d968031f12d8e8663e7203f616a5bf2941fb0be900c0082d79c8a82bccd143a16296f411c3c16bc0747c51405011fb151f5ed))))))
(br 103
(br 99
(k 7 11 0xb0af023e016338340e8b742bb9928109d5b614755986f1a5a07c0fe785f482e408161a80ab8fee8061971c5c0f1fd58751670752d3961d45840bd680b510f915ced0f9331a2b61704c7e040bbb71d76dd092c4638b83cb2848026a3f0e7fa4b7f)
(br 92
(k 8 12 0x3ad88af894f0b04a2aad0581fbbb0953d3584ad0d406b62682d8f99825bf3610f2022fa29cd684809d69991e721b9d42c0d6b4cc0047ec3f5a32807b42d9e345685e613925045ad332ff9025e3e37a8c79fd37ac88cb62035b6b0b6161f01e69e66730d685b0b0246a3e1c82e16079b0d68d8b6bf0a4160216cd456b38eaba7e812b293c53d4651945eb405b389f23369b12a20061791510732227b08fd81d0b13d36bc351f05)
(br 120
(k 6 9 0x7c33107223e0f83fa6116c2faa3313ad512cc00e7d614b391bf15b226b6104d0a00c1c3ed61aa275a0fdcdc8a8a680021e09bf110cc013951ad039d6abc48a237d4645b4d76b9b29)
(br 148
(k 6 10 0x6e8fb9cc256126ca40956607eb0a68b3d1053fb3ff13c0fd8bfe6ca41fb5787c179c098284a52be1c8a4391f1033fa12a7a825399b4d07c17d5095842539ad51)
(k 7 13 0x15c3e20c4cae290c406175a0a4514de9c088aad834d01ac29ac2e6c875d93d840305150814d058698590a9a7f67fe5f01c8aa7e8135ba635eb56c57d986e87ed684a6c388887af050c7af051340b20d340b205353c53d42d93f42fb410a3cbbdf913fd6a8f38af09e17ce13c2cffc1fb5185043626d027c48846c21ad3fd03921addf51910394f926a889f5e13dbe6751256b9b1d)))))
(br 93
(br 189
(br 75
(k 7 11 0x125bce6ce11c0d86f43787de42e3a85c56bc85cfec4c350673fbb179162deea208b8082e9e5f603a9edfa2fe9841f1bb3a49987233528494f92947eab61983cf8801a50185c67da0e6cc7ec831f0412d791040b1e198094d03956fcf)
(k 7 10 0x93aa528664f917f75525fc05248d565a5297b4a5831f04761050eb674a3f60cc3f52c4dc61779f54f255244aa48143735a780a3f89ecfd60293cbccbff9c953592a6be70d69e49673ff19e0a0c6953c25b3a49ca4d15031a54f33c14954983bf6f))
(k 8 13 0x6023f62a0cc7c00d287d4033915ed0663e2481b4687d143a003bf678d12ce40cd9c2f3cf4fd27c8f83b7a68a5028fd8723e1f987c018d8745ffce3080c4b651d43e0d9b92f9c1f673ff004030f92c6efdbc560cad0a551add511b5ade1447d67c4ad144331f490c292055283a758ba683e4680d6b7c1898de3787b813510547ed8426a796692fe378de260294d380b14d3f35fd46a4815bc3f6399bc6f1314a8e786f4f19cc212d62df65fd7f49330f9))
(br 143
(br 99
(k 7 11 0xa42957098023ff85c55021ffc2e2a1f23a4b1cd5b03a1f20e269f2fe02d6c17b87c83827aa0d55b0f91305a7ca8881150b627afabfb8055c94748bcc328ccbdd5b5e6ae0d55c9f22d8100205f28caa10bab9798b618c7d8f217199fff486235bf831f)
(k 7 12 0x12844290a6b43f41f51482c5739062da669b809372d11207d44c1db48911c1cdc1d0496a78a7a82f7572f88134f9003bf120ea94b6066d441c93d536a22b0158328abc2c006bc57809c87c95ca75cfc588ce6ea21455ddc4dcd09aa23a268e4679c89a9eaa215c96953c40fa895e9a0b9b15e4d610886181a5154f))
(br 183
(br 91
(br 23
(k 6 10 0x7ddd040fbb8bec0fbb8bef940141aff2e81daf5f0374e048f8329a80c8336006ef7ee41a73701d83ef50026a3281f03deb361bc3e6b4e962bc740df58e43ea5fe5f47e7)
(k 8 11 0x44b6f058de0aed6ca3f4a2fa91c0f80acc8f17a5cf29c4baf2bc7c3dc0187437dfd7700c0311c3c3b5fa233cc23f6106fdbc0743e73c0e87c87bd79685fb0b78960b61eefce03c3e6febdac3787d5c1ae9dbc1c8d872035e1f200c3bce5f08fcede578d47e04ae6c32c7850c19c88ec241d28fd80d9b8129647e7106fc651062e261d876f00fa100c1e020f88ec1836a701b6f2b1f58103e23a238787cd78ed571423ee0d9cc18890ffeeabc2bebe4bfe1e352b811f5fb))
(br 99
(k 7 12 0x4a9ec215c0bb789ca3fe1ca2dad6f161812521c03efbcb79580756f12d810ad812bd3b09295802b31853e43eff3612b3c29d5c0381253795c68038fb80183a505c2c418fb87e169f2fe20c7dc83a51f056c095b0928ae0f86f14f2d14e6116c095bc80eb2c39020047dc1b2ff832b2f306a0377956f67)
(br 87
(k 8 12 0x7f1421b129421ad7c4959d8534065010e87ccdd78580e1f515dfc8d00d5c9fa4d25a506a5f60dd288215cfe9dc6f715b78856a530f380625404d40980a0df8408085c4c09e50ae3e2111d875fb006ee3717f8c22b03f51f10f712d84567f640b3c850f7204adbc4ffc03e404d4390f881dfcd81f28103501048447d634008fb8011f7830dfa030256004d409005058400c1d29f98e5010e8e50112c1f19b1d9f55701235811f676f)
(k 6 11 0x35e1f21849604ae521052c0f99b0d67fe0f900637074e2fc8167610d703369fade11e5e612af9487e82ff1061f7bd4697ee7afb1177420d3f63f4cec25e60191b020f9af6f2b))))
(br 63
(br 213
(k 7 11 0x616ed05a175a0584c0b5940462268b8fd2809d6a88130f95b79f81d0b07ee940ee483aca1152b7a78391f02e3e1e207c2fb46b23f3c4b0fd78651f0f76f0501fcf1310a0e62059ba3e023781edd026547cac04c174dd55109e32968ca5f8183a6b797ea72d82c37aba04e90b011f6749)
(k 7 11 0x7ec1282d511fb912489d680319929bc37a7807d549d31aa2625794d07ea2050ae9ede3ea3783c9293d5e941303f4aae0a094de560f81f2dece934e035798508f25cf035102d28b592d28220d64a5a0b494ad442b95b79f95e12d28018fdabc2e6c769295c9a1f6f4f15e161f0539))
(br 53
(br 213
(k 8 11 0x729f985866ae01f010dc085e75a260c7941f0b8983e66ae56de0742c16857511d0bed04b8f4d09a260c5842cfcc32d284d131342e7d55c199a8fb7a783f30170b4f905c162699eaabbf80e82eda0900ea8987e61bab85a88a70fcc792b8113058a24fb896ca7e64fb844ad3426819be4075340e7dc4d65576f07ffd6e905c3533950ae662083f55e404e04934d1f700754bcc188380435395b43341e905c0f01eb0b1f49)
(k 5 9 0x2b8260f92b0ed57a54f017f735bcac3f020378e69589b787c8a52515807d17f5749))
(k 7 11 0x7cb494570f8fda889505a4ad6a20aeded600ca6bf5cfc470a6bc291fb01f1015716ca2bf296f01f023e0a056d6956f0449426c089a1f22b11d86bc0ff07c14de0f8588e0f8282cbfc0f8295e160f8b79fff38032d03e239a09445befc255f15c6b27981fa838e9fe83e11d5c1f813ff00c2547ff7df9106e66250f86f576fd2b514f))))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x22000300000088000000000000000000000000, 0x808080040000808080000000000000000000000000000) :=
  (br 167
(br 211
(br 151
(br 177
(k 7 10 0xa9000c3a1cf9bf835afdbf866889fb9840925bfdde0883bf00f947f018087f7b075797f83091f00475792ec865dbf8eb337e2001877f75e92ec5da285bcafe4b00c47d4cc80617f0eca12fe87071a0eb8f1a1111e061d6c44ebf63a93c416baf48456ebac1978d481d818f61220cf6133e6861143c1abf6fe136e212031c51a612153fe457f0f59c3)
(k 7 12 0xbfacca1ff50c590c63f0c1fd0dac83c32ddf43e30c6c3e7251404a28114be7c6a4b2fa29a644510dedfc7c94115fe3fdda2f70dd4dbfefa81e454997b804bf88f8d90907bc87f527e6bcc1fe8f71b4505ff5f34fd11ef1a388fbf88f8c19d830cf8d49646fbed0454f193837d076fe0ec3fe0c0f790eac37f51caeaf2732f0f901))
(br 121
(k 7 9 0x4c8442d6197880887c8ea4a2e095c49ea44f700f90119774725e3321be1eb547a7baf70f5c1ae121f2044fe2e509b7b525c2a044270443c1bae9ea1f20205f457fb0f9c85f22a2d813daad87c40439453b257f)
(br 106
(k 7 11 0xa93f800d7c896c3e961cf1023f5c63f0ea4438971e25e8b0ac8451321c1509c7ac7f8c3135f112c95fd3dc5312d875206906135f104d8e32cbdbbfe7806dfe9acea25c04f2314b7f14463da817bc7ebcb2406f447ee8c98f4f54f7c3d714c0d7f1af5c1ae7c75ca65e2af5d9920d6bba8ca010b5c7d76b013b5318f4b99)
(br 136
(k 7 12 0x14f0cc5143f81f7fcf6b87bac29e1bd97fa27bbb5cac7c345b50457f4797d3dd324a30c5c1f668b8c2503234da3fe1a2a7b81a4b0c40687320345c2f886bf84b0d15f868aa79e26145d4d74c92835de43f0c51751701)
(k 7 12 0x14c4fd88b5d9a1e972d45fe868866a20efd7f61f50e3c0f0f9c9450ea7ee2f13248732326fcba9ee068daa69fbcf131927514c6a29e4e1a2eb87514d0f240f0c345b753b530da211ea68b922187d89bd9881684878172d1109913b702d1309450fb068fe9925004220d12ba8991704b32a6860370688bfaa7b814cff1e229ee766bc303)))))
(br 203
(br 121
(k 7 11 0x12e362f8845148f1697882d116ff0345f1088220d0f9011bd41a108021e9e606f480f3a968275b8f614592d48d30f910c2212150c30fb5fe8780c1c438680800e9af883b010301ef77e15f2ff65f13b0be39ef82037acb6356fc479bfb152f901b823e8a4afe3a87cc186035f2e90f77111435b0ebe5d2021a12e9eaed3a4178b0f90165d7)
(k 7 12 0x2984e685309c33a804dbba9863ebcb24fe3ae03de3f5921c4a61275990eb421f77c253dd7c4688487eaca548c37964ebb88343e4069a800efbaa8c5c6530dec010af484cb9388a618453b7f1d70021e433a88a013eebaf887d010385c3e40128e7f4013ff07dcb8ff817f9a1f68a2617ebe266888a7ae8a1b0101a02c31168b9a2e618c3d360b7c3fe1c784fd3bd75f12503))
(br 219
(br 181
(k 8 13 0x32407e2cafe122a22987a6264789465f9fac7e9ae66a8d5efe7fe1fcfc42e30dfe3c77c044500c5451b7ca39f58123c49675d5010c3d7032a4011693dfdaf1e23ab0c9c68836a4b77f30f5cfc7fe6be42703107008d8bec3453f1096fe00e1c788478b597f46478afc09923fc78eab7981f8c6845ae1ee37c8f13ff010228f1811f7f02dc78809a8118f10318e1a78861c7881825bfc78d1826637e29e654992ea07db34c90b63c5d5fd5e3f89ea1fcfdf7cf229c797c470dec27eced7c46ffd78b)
(br 201
(k 8 12 0x8f1071c32dbb46c17686ff43f1091cbbe7957e1e9861af98d8861ae3c46387a7928a05dfd0603e3c5e5261fa9be3fe7b5c169dc78ba81fe3e4ffb1e276afc30c77f3b519f8e9808010d6485f2c14507fc0930ce9cfbe50271dfc1ef957ee7ef3c21b0862837482da79ba43d670c172fcc4021cb8ebfb12d7f77643830f38ef612ff1e226698a3bf114045c0092d844b7f10a020e29e6b21e03efc0f0e3c422dfe9ae73bf03b39a2dfea7e8838d618973f74e4fda3fc7f11096ff1e23f1c13107)
(br 151
(k 7 11 0xf2fe0e0f2b6f6eb251d63980ad8e6ed0d62cd789cd85c51604039882d98f4afb812f2263946b8512c00b98e65f20497e033e75fbba114240910612038e0092f9634d3228d325038d30901c70960e4380c2e0bf88713d63cfdd1a5913df5c188384d4e11a029ea23e37753f6a445098638e3a63d47e3ca857fc33b)
(k 7 11 0xcec07e40037e3fe6181a7ac1bf88a8030f6dfe5f24fdc300400c7ae19865f2be277ae0d9810701c943f36e0c46c38df9e9860bfe9929266b88a8572bfe980952d71470afe0e7607787ae0be47e502026bd51ac33b7f153f1))))
(br 151
(k 7 10 0x30c2fbb0946fe61cb8436b1477e96759d6fea6bc30f90725c351ae3f5ca30efbe8937d8300c1e97007861ff9fd5ace65e1f20208916c3a910661d387c84fb07f3586b20fddbe859dd0f883a91ed670edd840912c09dd324123e25d7f0edcdd0966382c30f97f13)
(k 7 15 0x592713317d00fc7091cc9c171ff01839be96ed447fbda0c1cc915f76fa26623981b4fd07ff95fd3f79e1f21dabe2fa3583dc310c52f74150c4314b079f16187ceb8458bc56552facf01f203ae0cd0f9178acaa59efa00802ea00a5ebee825db838122a07c80d7a85489be857e789db8f9933f602af60c5fc4edc597dc39705f51cb87e6dc310fe9ad461f206cd6a30f90113f74609153f1)))))
(br 151
(br 211
(br 177
(br 119
(k 7 11 0xea0d1322e09119697886b6104246668d6da2103cf4300c0d1704ea8a78a1c3801c18b9081a07834ae5e20f71ea7618af8846ae874e06c5bf8010f184fe96b209927bbc87827cd030108466efa3d0a66cc818b82d9908a2ebe461d71cb28f3153)
(br 117
(k 6 9 0x10e05e1d0a9e3ba5380f8d1fd0fb879a7d56104f76f88bc6a4ff4e0feafcc3597da788e93a746fccbe22b9453c5ff3c4b5399)
(k 7 12 0x13dd7eea45189ebdc271d27b1f2f1a90e565df2985e2e2b2bb610475ee14c317fb1f0c5aa08e153c55ea43f7bb9902d2f153a2c241973f57ec3153978b5bf857278d4885a99f22dfcd507c44fe36b1c429f13c54efe46a9cc9788299fbccddba8109184e639e08664bc4119bc5d2c274886667c830ca1f62645c87fec4f141d3bf9323f70c506ff760bc5845fd2fc5843f68b7f594b)))
(br 175
(k 8 12 0xa93fe18ca085bf37f5727c83186fe2aeff4e0e6fe2ae83cf010cd99a92fb3b06b860d32aec3b12e05fc4b9f110fdc15ec45740e1e790623cff48f315799a9065214053c55c41809d80225a70046223817f430444b9f04f71b09ee364f5227a98e87cf11c308f711c4fd734e54b0022f32bac39864e97602964e61bdb08218d2350c7ff108ca018f4b274ed010232f17b210eb3a4380e3e18af72d0a31b3fd8f00f5701c3cd9953)
(k 7 11 0x430ea18cc93218c0bfa18452f02f1316110e653e02a6ae24c432f7b073752f45102a77f0a6962981b312f1cd2a50e642bd494e2c04ec4524c17328dcea7f80865e12ca231b10c94bb2042fb0a64bfc23d2d9b3230c5d7987dd4c087c77f5d97fb08cf5d88d877f2ff99430115)))
(br 219
(br 119
(k 7 10 0xfe863f94c6cec40879fc13dc3c812046c9ea4811153106dda9205fd0c7c27ab3d522fbf8880d1b53970b1cfc71859e22068cf051101f62a66ff08c533143a9034110852c830d5fb05c232105e1c4d9dd3a1bf80230846fe96535913)
(k 8 12 0x103520c40352260ca213fed494c22ea468452e7c4b12e5c0265c09b5afde68976528c4b9d9ac2a5a790e43c28d60ac2c0a188f4b89817218aa5c0be3a144b27cb89ee8fb80108cbea840a18f8620af8e18f29dd389b9bf81ac6b7ba9435701b591652d3c0112a984a861f7150ea4fa58fb8594b1647dd3c40c78250fd5195d4e523c9d2d4c7c4f94c234f4b970b2e24fb0c7538f35938f2f65d96431042fe4618842477e29e65dc186223e94b0621e2d438627f6b431361))
(br 227
(br 183
(k 7 10 0x2696409d613611f00d7f459d827e8d952c6c8b009ddb7611317043cf25c3e4438100f81c71bf9e1f850265cedfc3fafd9bfe2c07c8bf033ea3ff086fbbe4ba0d023e27d9a9e57bbbd02a643a76101)
(k 8 10 0x13e23da0f901971f47b74cb93e613f8b83abf9869ca6622613cca360a67f4bdd618383fe1ce83284ce81e865c6191885539872efe0277423c3611707e6c3a90d70afe33c441fccf9b0a98c361a73113b70761e310cb061d918fa01bd8a706620e1387fa7850ff92ea0b3b386066192ec246265b8433f31eedc244b9d87f3b351b1ec4faa4feea2662076ffbe04d863c8e7413026c209cfbe8b6ed1f9c09866ecf92e1fe8fc60c9725cff4979ff137f3b011f))
(br 175
(br 119
(k 6 9 0x1ecffdd60f00087d48014b7f2f13b001b11076237520043c8f0467fac92f157b8dcca98812f12073c38c7602ae83a910f32206648487857f43)
(k 8 11 0x4309e030b06970014383817f102854b92fbaffaa103539e12e2696437f73036ae2b89902e615ccaa618853595de689eab08652f10153b0103f9789d80b2851638089ba8ca03cbc4ec41adcbc44c74b7fdd95eea79a05197889e3cf8837ff196dca3137f08c420843ee3d4d2c188ea31bf0edab6e1d71c427ff5211effe963fd53009833b04f16aab9ff8543fd37f82601cf3ba711402eb0353fd573b817f4399))
(br 183
(k 7 12 0x25a784f218084f2180c2e78b713024969f2efe2981b790bb79018370a1add843b2de7c40524c04a192d9a262e2b92807e6a7cfe5e23ab344c86029e209f0ea03aeaeaf72f13b15ef9a0089f572f14b530ae02865ff321fd3c09ea969ee76a61fc7f3f33b138b)
(k 8 12 0x5f30c0094d2e4c3fa1e99d93a9fe0fccbc401539700352062aebfa2589612f74bc4065dfc09188fe02108216ffbb0025e2a6779e52efe961da18af76ff0025e2a6031012f157a90bc52eff9b3208d461183c047f314b062af9ac2263c81c0f3ac6d5c1864631071cd873a369fe118e60a3cf53af7992752c119788459953c31b971c6854bbfb5431730c4258ba5f5584311fca637fdde68d66794c250c9f05c851e00fb174f1cf7f4b9913b7))))))
(br 143
(br 175
(k 7 10 0x86fe13d4821bd98a7444275fd0c12ce88a7b810c94c4ec7210cc47d9d3f309c25094ecc4129dced6cc818835fcb3860d6740dc298a58280ed3e41da7ce3938d813e49ed46e844530c7ea089a84b0fb13872a612373a0d8a9137d022a9f688d683b134f93197)
(br 211
(k 7 11 0x2a4fed79d0c3b79d110c40205e8aeb3aa61f4861d50d16769ee002629d4b0c50e64947b1880917d171cf66bb2ce84ceb8453f31975cb561dbbf82e2593d49789d801310ca2eaf79d1103f6620f663876a258087ea06f0c966a759d5397)
(k 7 11 0x508d72501f77f12f8e78eb32266203aa29f989cc80caff2ea5fe3f3af3a0fe27421a9876af61fd9e2266209e139ed113d9e2d113c3edfc2232ebce861dad08c3b57b12cc418af96aca048c44c04862967e6af71ef0c6e753e65c7512875450086c1aaf892ce82e13cc8e27421d685ec0eaca8b4201053c307ebd6966a30d4c3f54b091b9d9739)))
(br 135
(k 6 9 0x1380c3e012a64e097531b099d0a62606723582535c3dc0ffa7bcf9ca98270d15a9ee9753137503ee976104a0d96a851797270ff8a836170ff80de38a602120da7ec2501359d394b)
(br 175
(br 211
(k 7 11 0x143062593f61f6e3f97f47f8ff0068fbbfaa73c3f9dccdb8981ea90621a418319ff228987bf88804cc43ec0687da1d3dc1887dccbfa1810a3c9ea41830e9ea9ee4386398803459ddf7921ebf3c442705f2e63b7c9c13032301b578147f8639fb89889929fbb73101b4f95705e1be4846e36f76e118ff42304e3fb6e33c8445ffc3945139d9953)
(k 7 14 0x22899182dcc5143b010f4f903c3b4305ee4f90f703c45fc1304c3d6407842875203c45fdfc41401fee65ed4e74bc2f9275fec6edca10ffc278979e8918980f71e236e11ef622a63615e469e67b132f70151b010fe223f8281a5335abf3c4c7dc1ed3f76e4283ddbd78ee754c6d3e65c0d0636e0c6a4017f3b0f3f1))
(br 165
(k 4 7 0x44118f53b13dd4cbff5c3b3f1)
(k 8 14 0x3f117b9d80fd77d10d14270ba061e1394cdc6c243340c040fc46edc8607f1b279704ff211b03132f316e0097fa996e4b899c96e01a1a7ccc825c4c3499437f0375a9753af0261f65301b21b51ff5f233ad3f614f1c0fc434ec86034ef5ca68a4ccfd816844a63ff6e43ad0d71ae1fd78e9fb1ff1f7b501b032bc7dd4c866ba5c0f3f1039450f1ff0d10f21a286e5d1b132fe47eb86819d80801fa2239fd07d8ff99e9903ad1d47f270e4a6072e0975fb117f051317)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0000300020010000000002000000000000000, 0x2042002002880002002002000000000000000000) :=
  (br 135
(br 83
(br 137
(k 7 11 0x2857a9335c754f32f9a4c5d88b7c354f32c6f52712020e8057e148ea02bf3f30be3a51df87d80b7551c9b6946350d4b13f34f304cde0d6c42ef458d1c9a594217e8474021e5bc2857c65ce4541145cfcc796f1309)
(br 177
(k 7 11 0x15a2cf943a5f80b7c95a05c2ecd142481b6631849fe82d772e836340931835b43aa5d7dc5d3bd8a5cfc88ec502c5c6f030a65d8403049460c61ecc340ed8836c38eafba5c98973f5012bee208424b4310d3f)
(k 7 12 0x4bb30765eece41e52d7cc0e4bcbe7f22fcb9fa87e12520265c2ce5cfd497091b06dbedc2f500ea28b8588d8f73a83a01024e6bc049c8194f09f40d8a8732f6e1485f1ff0a4b345cff6f525c62afb8018d450b07ea2f849c94cfc8127f821e206c54170b0e5010125f62dffd23dc2f980efcee88a0180c6f094adc10e3abee59a2858124b18efc04978323b0e008252e795f29c111)))
(br 99
(k 7 11 0x508a87c152cedd820bd1f73fbb304a297ad707eb04043c431875b4451bb8e771d09074ee969a1c45e878d99fd8068b80dc4ff4716e985b44c12dbc4c01d4ba76f131865c588ddb42c4becbfd2e96178203fb71171f70042c7c05c15031f76101a2e970bb311)
(br 67
(k 8 15 0x609823e5fe22aed9eaf1f70775426983c25fe07e3eb824fb5f753c40a87c89b822f81ee0081fa80d7efcee8bf1bae0187e95e06a1c0e7f847dc3cbd8d7608ea583a123978401827a65c0754a4e136d1a2a04a689addd709b1b76168367dbc47df8a31bc7af81f0d2bd1a31879b6cf85897de080dd7de42f821e6162bf832f7612c03c2970041d5f7afd0030610fba864de14bc681daf2bc1f29f343b3d70b)
(k 7 12 0xe3366db094800f08f89f416047dde1430019f197db29d7037db50c2daf360122fa19c84339708fb8c6430b0f3611901d4b770af1f76d0c12ff10ee8835e8babc7dd2f141af1ee7501a1f0a5c25cb8fc01a18ff8063f07c103f43e136e5c219c84d2ff2fb0e5b67e12f765f0584a40ddb8fa39db01e382db290db45090931d774b4d6f0fd))))
(br 175
(br 91
(k 7 10 0xd4269768c6a96002313f3543084021482e0f460369f6093f109aed82e04cd46d450081b186acb80c4c1083d0803131ec1cc410f753c5aa0b07e8620515cb8272609837a084e4c3029b8a12c6e1fa8f0113fb7b1253ef44432e8113f01abe7cc119ff77010f)
(br 99
(br 79
(k 6 11 0x780f07eb3b8b31f737866d53fb03e0c1981db8063f2ccfdcd46f294501e4d2f10883ca8e0d140e67726081e86019e435953301)
(br 67
(k 7 13 0x4d003c2179e02fc2179e21fdb08ee3fd259b5fc00f0159899340929d51b4ce12db4fec7dd846d1b4bec0b6bfe7e40793cf120407bc8d6dcbdc1b60c1d34cc3d82e316d0725c350797b82e3f0d4ce0c042dbec199a81a63036f)
(k 7 13 0x78317d8036f05a0d3881b089837c1e7a1810cfee4f451a0ee5b5fe0c44c02dea01c0573279e3b8e26e3ba5b399831453d972bd4d00bd7840d7a0bcb9fda29ec021e202f7f20631a8e01a7f606de29f6e20c4bd4004bd6f7574404dfab3f4bdd530d889cf8b94b042976221b745fd0dc437a96ee02dba616fb6d7f)))
(k 7 11 0xe2f62200828db76f7428db76d84a403034cc09db6f0fd035430f3036f087b8fb8867206cf9480bef143f5340f329612dc86172da1fa0e0025ee0e1606d736e10e12028606e1a1fa05c556eda07a7ee407e868350187eb69ee1c1ce41d23eed5c12e784c4cd1a84835c10d46cd51301291119)))
(br 155
(br 91
(k 6 11 0x46d138903f13a75d86d84cdcfed7253a26b98c154b6d8c61aa58313fdbbf17f0ea36239480731bf093751d1aa5afb8c74209806c6029e1af0077c0d0c29db45)
(br 112
(k 6 11 0x27c1fa3a428ccd40e20b131984dd73f30cc2d110467f0476e4210c614666a920487fc36f5d1eefe5f70fd47731b1358b)
(k 8 12 0xd250db6630066d87e9f80ae9a68ccc61623af3b716720347592199a9ae7e0a46c58878852223a588b49f6686852c6260d5e4cc02c74fc3e8e8a840a79a4f04a76e2c03199ca1a01b182286018cc1b898cc331bc70444340b631fc7f0cec4d50cff4773788c433219b887623847dc15811988c6a480849011684910ca51421948b149131980818f223cfccc3c8e8f2665a02af292866a6b8131f855be0df5f75e41d8f8bdb09)))
(br 125
(br 91
(k 7 10 0xbe63d0b4072e4752e5c1d2f9dc7e01e1dd74fb075dc1d28d7db47dc440397b8ee523b884221e2d0213ba1c3c295183ee4752d3408a161146455d7240651454024e784a40c4d18e3a01074033ea161e83dcfbe8a3c64014b150f43)
(br 83
(br 187
(k 7 12 0xa6bfcdea25c9807c98a85f10ff2f901a2f9610f93e9266287fe0b7f8b30d25eb811c7f516cc5fa40948882ac503b6e1621fe5f22ac53fb048520d6d07fc1d0f4b0f105fa3ac50eb1db70ab14fec29091145fa03db319d10bf44435b41ff4b2fb)
(k 7 11 0x780487f879e8099700f84a407a9cc717d9631a1ff2e038121fe03fdf4fd8a7b82048123a469685f58d0d163469601dc22a23784a4092587b672f6e0bf506b79f91e84ba301e28960f314f4732e12e8c3bc68785e087880f976cb800874fd6342c1fee8067080c68cd0912e121f101ae474e4a49701a7e178202d9fa81c74bf41d3d9705e3a0929b711))
(k 7 12 0x970f007d8cbe087b806cb878c6814dc868883e99d180e81cce8dc41d4b0969a005f4ccc28d01d12f273e267ba8d110fd704329091ba61430fd401808688b69f80f33022da7a2583a0104d1d4b15024f43cbf43f44b3689a02c531a221a02e6c00db50d8400407c13d7d05ee7a1601adb1a07487c27252221e607e669726888126d3d0fd19)))
(br 205
(br 180
(br 35
(k 6 10 0x8645ed8008e8a886520690c5c8eed859f8310626a36f5c3d3ec2c25b5c7455e402a5ef463a2e2cd140bdf6c04d4a3069469602ed8e8014b0f971663a14979669a005fc52860f03)
(k 7 12 0x3a1a9f86a5c8e9ae7e7f21b40a7a085461f200874bdc2c010e8abc80697e97dd9b462e008025224936cc0c1511712116932e978210c048b4b8d02f7354bb310cfe60c43cdc5f750801970f4b05bd001153d2dc86520bdc441629448310fd00fd110d6dc580b43496d25d2f041b4ff5c6d0fd09a22074576e2ce4078d65c3692447042d0d43a969a0bdca30b3fdb057f))
(k 7 9 0x45886923681f1607a4ba816008a85b978690ca4fc6d8081d36c077464b76d8f8cb81149024792f80ace2c26eb924b336c062ef48b01911973fd0c11da301848636dc5b6bfe682f02f6c040b608ee4197ea68259fc7de5ee4010a8183f3014bde5c2f70bdb1d17))
(br 215
(br 65
(k 7 13 0x92da148481205c87cb79b077ccc49970101e020ca8c06139ab617e8c06074fce407e232fae0fd388d71989006223736cc5b4042117e92e07a8ccd252c25d187e62cb878283801110fcd7f4113f17e80d368080f913090740e99dca5a490e0752db44b210517)
(k 8 11 0x6b9ae321b585ba9235c6401005d4dd334935cfcd735c643088a4e6ad8049982c740bf493a6660b0104b6108a7d2440a282898b8d711468fc0ec7b5c294b00d0f36108b68c9ae8d0bec676628dc485d74b03f11614fb6a48065f710d143f0f050703c09490746497e826313277d24040f071b10149cd5b0028487fb344c18c8e420a8a0492c74036d808b835c3d2cbf438c6809d186e1f10371b328c330f4b491140065cdc8e4b0f0507bd))
(br 225
(br 55
(k 7 11 0x12e6b99819b8d9c58188780a4804bf9ac47435cccbf433490116e009997e927356c66e283bdc4866e4b336d80816b12392c745c02ed80a860065ea627d7f325c17e815f4bd668e2cccc330f03f40a866e25c1410c998524352fd4b07)
(k 7 11 0x12651b6946122f8e40f0100c2464948748b1fe80800af9984843b11b86bc5ee8e44be4e088b69faad82a19858660d44b5f519997c87c86aa322d7c8b1f50925e330fea663ea2f9c9488b062da053f3f922c926617820743e4350143df056e33970701082e0ed9464315015832e146960e07d68c163a013317))
(k 8 11 0x11602abe1ea30922db4312843a7237cbcc0cef8c57c0413304cc290ecb84871311c81e025180c27356c09827340504a280b491250c043309202060bf43e21224afc4492f74ba30161f20c9ced8e8b80b310db8b0d1261c648b249b819d71ae6606edc5c480cc34e5bc462376d18a32009b946dfdb35cb41405d3466de60f901e0a2600427164904db60b2e108d497ef12526f21165f6262fd4dc14b07))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0010300000000000000000000000000000000, 0x2042002012494010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000310000000000000000000000000000000, 0x204200a002094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000b00000200000000000000000000000000, 0x40008008880080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300200010000000002000000000000000, 0x20420020028a0002002002000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, false), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300000088000000000000000000000000, 0x808080040000808080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300020010000000002000000000000000, 0x2042002002880002002002000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2.result

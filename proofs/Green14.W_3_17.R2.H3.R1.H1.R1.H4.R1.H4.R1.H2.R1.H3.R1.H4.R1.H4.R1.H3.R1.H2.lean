import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 39841 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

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
def choices : Nat := 0x3e208970481a290d7f002230287059ec0e0940020e88580c0afa82851c804840040eff763c830f97804e0707133a9e21e7740414200e425ee1a7e845daf47999cf8d8733f050347aba444d6463bc640f0cb802a364e8c01ac06f3883a246e0b8d2fb633ad8edd6d9c1421f72a51c67b0d9e84ebe67325842314b41a22c5c0a888720b8e99a6f44884b02d258c5b4ba6a21cee2530120704f1f1c4c8c817994f2d73e8cc8c8f691150ad331924be6c569d5968d709e1ce5e6f9b9105c4fb112074661296cbf33100563b582bd9ebc2b0f55c98208dd648e1c955aa5b2a291065121364c2b94d91c7ebd3b329383528248d09e2ca95764d2730d825d1e31486ab4d2dd14a7291a96a622d14d0ca0512b0aeb32628d087e5a29962a8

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
theorem closed0 : ClosedState 279 (0xa0000300014000000000000000000000000000, 0x204200a022080010000000000000000000000000) :=
  (br 103
(br 165
(br 132
(k 7 12 0x17209eea250044a5ee2a5605f71e1af2358f20f10d029d7ab09a81a6d087bea73e4e06d4f9af0087889c1a4a11ccc00b4ab8861b7201b6e020941c2193acb6cabd813d10ea4e8e1d8d40e8f84f442b8faa386d154f9af069072f109c6430b68d2ea95154f17)
(br 138
(k 6 9 0xfe1ea507d626031503aa531c3dc3c031513e0f70f0661fa09804bd4dbf58c008689b53ab4b01c7bab0bac2eb9f01ee1ede532f07de6e9f6b7680fbf92b96ec1d1d4fbc3f4e5371529)
(k 7 11 0x1ad3e002a6f6002a66a0b8e31c02e38aa992863b08a80a0e13dbd2e4b82a9e225c56dcde7c6b031766baf0329e3acb9383b190d1317027c75315c1a1a93b4c757537b0ae321cb8eaea60a238965e2374a43787d3f4649c11d0c64346f0cd8ea6ae2f7225c1ab1d5cc729011ce6a6fd31d5d4dec5f5618c049718e5203562f31cde175779)))
(br 175
(br 99
(k 8 13 0x18f33e0c98c0cb3b78f23e0e09ae4acd10c3a22b0ac4c9b3d9bcf87bb30d47b2ed09cfaf440c2b3d85272ab82dca981edfb46431b5a48758a20443dfccc1ec6493660cf381858720aa583ec4b70dc8ea11a38f22fe10bc96279cb98fac3dc0ae892e6a148d66a378461f7dabf60719214ea11a385719e78268e0501e8e0a82b7c8f2650544c156315d5617b9994bfd9769562f0567e211331e415cc23a5a749e7d76e2380301e675e8ebf200c5322017aa9de6751752701)
(br 131
(k 4 5 0x5e66c64a0939e160175)
(br 171
(k 5 7 0x18c2595d1dbc632e4fe12ae4cca75cc9a38f85a2598c33232518c02efa1457335f9b939)
(br 179
(k 7 12 0xae7c4dca00bcf2f984e3e9de02ac8992a980fb3189852199f1242c1c159c92208e7c02d99aeaba8ab13e515655af98661da264a020eace3a878988eb6046a2ea3aa3ea8751f102c5b959189c884a1b33a7)
(k 7 10 0x921623d387f0ed1c87dca14f36357bb9530df723d96d3bc2dcd4b43b4041c929ba3967033720ddfad28c6249196838475b18c7da3aadcb827751d4bfc630164eeab63e03b494050cdc9fcb90a79e030b7539064162f55807ad87dd49c4c0b0640c47a709f2f1f7280fbdabdca980dafc938362a04ca6ac1cccb91582c3ddc89e162b392142f756f0da161997d543)))))
(br 185
(br 85
(br 132
(k 7 10 0xe9a85dec064e17ca3c176d2313ea606cbe42f74f170f6a6490be434caa78be798e97470394f1706c640c5405dec17d8393f3616d98c6b2fda1d606e9c1f12d1b4920e0981b432f9278be78c763470d)
(k 7 10 0x1b44dd3832073e0e826c6339ff44e3209c64274b6f1bc92791f070067f223e9ca723b781c343ef018a9586f4b096de9fa0644c6ff032f08f0887cf8c619070d0ac27c3c4f445404c44de070a9588772462e14a4fd55856bd2c09f3eb13d115344bc640994eb943d50e822135ce38862b3ef2353))
(br 65
(br 162
(k 7 11 0xae2b857379f07cae0614c3eb0e87c54644f440dc5404f4454bbc463e118352cac2b9b827132583809b38fe83e7c6c11872344cc7c33131533c6618a3efd78275d815130fd0d4351501d99fa81b151f5027a65da19197c8da0ca1a3ea0e00f471b639fa8361fa0721f5f72fb95154f0709fee14131f51518e131565af04c7409e98c7b34323110b)
(k 7 11 0xb25cac1c87e8070a5a3c846a603d2c5316ed12ef118a8f958960a88c64356d04ca656790b25013190b0665c6c1c8bbc3aca0196c0981d9813578382609d7a98fa816131b47c5deca1e202ccc470e8183e0f8788bc4e1427e2c54da1262c1c0b3123c7))
(br 45
(k 7 11 0xe90eb744896c7c8532818c701c8ba43c448dc9721d1f2e65c0b5c9f7efa38a612c6c562e05d2c320f89766a47aa02e3e567de49a643a07c494171bbba712423c98b9ce87239286c59c70b18e331f537cec0f8ea8cc0d4c6ef7c8ee5a43502db42a14faa6a05c2d4f268615d0a7ea0cd2caeca23310965613c5c69250b3ef09e47651be147623c739)
(br 25
(k 8 11 0x3e3add0b63ec600b87516e999c862d5538fbc3303d1c1c9981e8eae0e4cc29b48de1e8e4e172607f133471f1560593999c80b3300bbb33470fbc18a385efb492817616668ed2066d28ede10c63aa0b8dc57a70580b270eb33391b00b33391951c368bc77da556005530b99a180b173157b900eb12a880303dfc4cc3c51c910753ec7496495458c01d6caaf334700287b844cd94675b513911c07594fb50c37a891c0b91330e407d7a38053ed1d0385c7)
(br 89
(k 7 12 0x37cd30a428884b953a4de69310e4d287aa2e6143909a8808ee5b3beb6620b6546525111730a062d37f13188d7b47bca73484c3645a9c2313170f1bb3302e0ba7adc8694b953ef01e1f9d90cf4401c29fc4132311c7)
(k 7 12 0x270a63b48b6390258788bb5b48098b8278ed70a5e63583e136310e664f3921472318fac0a03f67ccc94131b0313323b969df02e0f103c1e22a3597898660664ad62604d3f1d8c5b088fbce9c7007e3c6561dbccce44fa6ca62e0684b176b08c44047362f6631ac8fce782e7d612cde0552cdc5ca60ad2a20cce40d8a866226b06898d60dc0b8702f76261e25384fbb130fd3369dd))))))
(br 180
(br 85
(br 181
(k 7 15 0x2040580b0fb19f9cfd4fdc0fe87db75bbc0d0e87e9387f263a3b3c3ef030f10dea6f8195004a756f60047c4279387c2d2411c374c6ff431bc6c4f0fbf4caf90becbe50c2c5c009ff8039e03ae75a601b3d7b93bcd21f78019517ba7d3e44f01f652490eb0b152b)
(br 163
(k 7 12 0x158de271f0e80feb799c36eb2c62c98c7fe53a38c8df593182c9f6a18363e20c76319c4d65fc5bbc19248759ff81d6fcc82e86026fe332432f903fac6760980eb0fd6359cf21d1c2c2ed3e602f7d3b5bc4529fe8cf1fd0a9ffbfd80a029f6977d20e805159167b759004250b0f2058be78159c05a52f929)
(k 7 11 0x2803630581da962e052877233c5c2c4b09ea2e165e23783e1d551720a170d9489203fadde0ebcf07de1fa062e169da4e0171f4f95500c4e0dbfe8c81589cf8047de522544f3ff04b6baf0eb2396833875959484a67030b1505696009b55401888a511c729ab)))
(br 65
(br 205
(k 6 10 0x2a2e2ac4e263a07e540b8a8365e62ac4c75541baf4b036ffa04c7f49c1b0d1905c2498b282e4e128649217d8445c5421979887331d0d0b01618e8e3369012b0d826010d866c70b1723)
(br 235
(br 181
(k 6 9 0x35490fe8cabb4ef0049de05c4c7f73c2b31c04c70b05c1d010b58e179e3d61c82e6e1589892278b8587582b2d02c922b250690fb7b04caf1c368e358d5ca0273a1d0fbc703)
(k 7 10 0xd6bd2c1613ce4ab13290065e61d06a1d6032904bdfaf0e87252cabf20587de4e14868032f300ca4fd404c2ebc068994b287882d3ff0f58521d6030e40b558344e3cc04a5273aa0e80a4ef0a9489b287e816058a4fd42931c3f4a14a1b280625b28bcc520585c29058da7a81b1905bfe83e2fb11d3d4148587582e0b2a2a0ad2c1b29ab85))
(k 7 11 0x64651a956075e348d34a31c2fa4a439092170318e2e16bee18e16723fa39f54e70108faa27d99b1c2da48c0262aaa960883464312f315696194042e160445466bc6903f50a263a5d8150b310684a1b07feac0506e045400a22cab21ace520b82e6e15898560218893c2052d2130dd30b23b7)))
(br 205
(br 45
(k 6 10 0x3fd2558ec28df1ddd12c068f890c06cd8477666fda2583b8e8712a9e3f9e0c82b480ed9142869d33943b53fc047161a0e98ef87c6940e8d487be1248c7c4b4348589b951fe947)
(k 7 10 0x281e2662602c5b67875814118465e6ffa05c8c3c4cc4f74c70e807cfb5ff49ea46670a0462a17217361a12a1a179e1d60ac2e962497881b2502c2f1232b7ed00fd5595cf3306415a44d8153334a590a3aaa06c34640f10b65412998685833350f882c1996ba46ffb91718e12da79695d25b8becb4acc71b2347))
(k 6 10 0xbc49d562152c23b28da4e166205869d201b1fd06d3be5594e48f333cfd5a4a4dd31c0b858ac36ca0d806be66d7fb3918e74c7c8ff80fdca485d7dd1c06da79e087ab2ad3474b6923))))
(br 85
(k 8 15 0x211e1f3e00858b87d62985d3f43eb09f0d277a18fac5c3eb6ed14c23c78ba7eb778921725230fac5303f3e2e9fa0085d541b0b928a83eb111640c3eb14c2e9fa0b8fac3eb6ed14c2e9fadde2485c946b05c0222f646009c23eb170d0f101ede1700da2a65e03c0f1b0a8b8870bb59c7f402b38780a9f52b7808679ed0225223d50442901d15ca980604cb40692008545c005448cbb2ca7e886590d7b0b27)
(k 8 12 0xf6ae0097876010d086ae2f0314cb907b1f169c70105d66f529858b91802128b80227e8b87882602e7fe2d024580217110f115004692e51c6906d728f1d60f1170d31c1a51c5dbc058b8fab811c2c54b4478b804340100524365c86c5c8c7ac7d405e478e020544c5c53008f88338a8b8d8f60da46a20d25027133ff03c4e8e63818d812f08bdd7cc3643ab8b2175dd83f43407597581f6ef0df08549c035bb6463a3b48ccd37ff23170b7f))))))
(br 99
(br 61
(br 160
(br 132
(k 6 10 0x4b9240fb7b9d0f89d0768fab83e0fab9c8034905a925ee0ca8e034ed2481d60ef60ec445c8c07aa80e5ee07a48021ac6b6ef2fb1117184d12fb05c5f61e537b27)
(k 7 12 0xbc8c4e263ef0fb1ee7d4c230a8525e02258024e2e4f89f27d3b44601f3ef65e06120a811a7b59dec0c3793898380f03dbec113fd0304e1ea103b454fc1113171b00e0a2f70aa0af62444dff47d390435f3f73300c39afa1a7680baf781c7f48d738a62a8382b7a7e80629b7d8a1171ed36a67faae00dec0a4ff5ef9c171f5004530047b170f6fb1b3667fa8d0fb23b9))
(br 180
(br 181
(k 8 12 0xed2b01614dc95c7880b408a4ac3ac360fe6603790d8490b0a6e40ed2643dc04ae3b472be815a38769bcd1274b04cea611d08eb11087689c2f7429bd86c530095942815c87fa03b45684973f90b490bdc0eb79ba8e51bd9308b87d85317d82fb0a43dc0554ac23c3dc05e47f308010fb309fd3b453368db2e011b4032a277503aca3687b853ca1480c05f5ef9c0f23afaee3e9fc4c68899a2008ebbe783c8ebb83c8ebbe78f5892170eb02f50ed0fdcb73aee13470b93f1d1331f5)
(br 132
(k 6 10 0x21002f2170ad3a972f1950115517075a949c09c445d4a0b87582be902229009592415f4c7bb768dde939a115)
(k 7 12 0x1b1d002573600a5e32a016e49c5c4b8fe8366e2a006ac1bbc445c07f45cbc6555696dfa16e7562025bc6f158bc6541fd1b8a82bb14bd581b1fd2acdc9c746d0b8f8220ae8827171b15aad2d542b558b215b2c585ee02cc90cfd43dd585604790f26f3e0473c3d65f012ac0e542f11029fa4e349fbc810fb39446aee417c3e7d377302e2f13f507da5443819f1653203d255872f21ba529)))
(br 165
(k 7 11 0x1727558a617150299f6b768a66e9f2528bc55696dfa1732e3ea1eeac2a9f22ae942a558562afde0a82b9d8c0b97882e4e15146ad2cbbcb90fb85bb70a5792d931380ab8431547821ab9b344431d8ed01d3b73076679c3b15d7bc0115cc8159fabdd29)
(br 175
(br 168
(k 7 12 0x5c949563197956230e6520b2588e7cd7ec399482c960fade43f5189791e782a18f44bcdc3dc179482c291242f3c179482cdc9c19f38f29603de58c1ee55942b230a8580fce5cc85421129b7)
(k 7 13 0xa07e2a5205a495815099cd246d285242cb436848ac6db94f8be16624f892050905818520b05eb10ed1f9368f5056bc7dcb94f85207d8aac88847ab5cf28f6249d8155911eb1e207324ef9f90eb04ef29b908c2a176e0165def6259a2bf3360a6e79423148893899030525f3e25d580b720b0f753))
(br 155
(k 7 12 0x29271ed5d4c075ab85d65336938b80bbc55ed4c1102755110317822f6020a40426ac0c2aa5f918e5c309955444545c6c178b87b73d0949588f05a1e2aa100413aa8bdc5445240fb0082eb4a97881b55152b8513f12711170b)
(k 8 11 0x1408858fe4ac14209888aa48a17b6d0b2d0239e0542cfe45284828181d40845245284829720b6d3123c11dc8277c7dbd85b6813ab81b24086bf21ee2f92bc455ee4142302cbe417c918882b3d8585ee0ea7f84c990308c9617bdb89c2c3eebc554c0d884540e8a8fa82a0a2981d0f00c8454b90510c7d57e4150dae65c11be80b7d270160587938375509c2c55be41b4a8165d642118277f304dffc2c63d16b1117))))))
(br 85
(br 168
(br 82
(k 7 12 0xa20f5b2524ed9105ea50f0a9b5540bc0c267b3207f59c1c33b794c191768516b6f16c3f5433b783cfc7c4164643407a77a44195123b903559decbb43fa3a0459c5e254fd240e9e8487d588d5314aa60f53bc7e1e920c85d6068c8780d5ef25170b)
(br 160
(k 5 7 0x5c5101f66a0ef60382e16145ec7c454118bb44160df27fd2f97b1f10d006231f12f)
(br 212
(k 7 11 0x1f11583eb63148632b090c6292b4b01e56070f2827a3e21a03cbac8d3b2a81277708123a468125d6c67a2855d6dee34f4949785207f4942896ce83d5bc7b825dd8c07848ed58d22df643fd0263fa12b76f32f52045f2d9b303b776301ac8376f08740fb2380e3ecbd42d3fd83fa3a15f0ad806b20e04a66471f5bc83f5d12f8d23)
(br 225
(k 7 13 0x290ac05958a8f613d56cb25646148e852470a41a9591999fc8388e0d546bec1b2aa46a27d71a1fc8fa0f113318689f58789a8386cce18f500f1ea5f656aa0ac966c34291fc8523b5614d8c11cff0979e805968a7847f2450ac7d71a025c2c60f8b84a4bc1fc9498eac0ad64293f90707c452591fc9e86bf981605a8a04292f0a6ac1f10557f3d290d93)
(k 6 9 0xa40b4ed2f914292f18eac0444c5163294a52c2f91367b663e21a12cfd50214978535626c9d0707f47a7ea960a4f47c43402e9da96290d228a5ab07c536290d3d8ef93)))))
(br 102
(k 8 15 0x23c0c8487b9021a48c690d199f019090d20417248c91aae842ed0f7568a118bb6922d1068ac6d1277449a12d0640c2c057cede2853fc0eb7ab38183aab13834bee0fe604c69de6900e8486a083ab225874fe584f7545b06744d10f10869f62f89636d16134868db56271301f2ba13ef1b4a1490b070ce0ed19c5f600c7497573e5da0f8c6158fcf87de630f83d081188a7f3e3ef2b4f90270747a8524072b0b15)
(br 179
(k 7 12 0x1559081290cb78382fb3878290d6f170a432a604ede0e028a54cf414ac82841e2aac2199f171a22a0147c5f556259bc9c276ef1a22a7d13aadbb54cfc4b0962361344645c15056ac1507ad64fa2a60c8270eb1f0258c5b07f7740d7f01da138fe87587f26605514b07130f40b8d87a292705e54bc4550c8a8a75606003b395a994834070a429275305154c22583429270717b9)
(br 80
(k 7 12 0x13a01c1da4e00d7232462e7383b03d509f7d178a9f82549ab0a407b393aac4923b905c5fa2a60e91a098ab1855a9cd82e5d609972ce0e5218d647f22907de0e2a249736e1b8d232b01c031f15c8da0180e36b919e708c3c13d5fc55ea87818e83a7386de79f17cc0c26a23f63090231f54910826edd4c4fa9b084fa7ad0838a958075b741c03a7e8c918b82e03f3c0f178f1270b)
(br 201
(k 8 12 0x540bbd811a9ad8ab08a61edbcc03036e56c5c64149f78520c87d9ee450a48d6a1170b070b67901c6c0c06a5dc8285305e7c7de0b15034193ef0cc2c1c7d46d0aaf6258a8b82abe3d03c17006460d190b00f1b17094170f0b1502e363f907496dea09c3ac4a160e1f605cda0e04e162e03ac2c1c547d407015031b5c8b82d7e81a0c81846065ecb415030b0162a2d2b0a456ab1b4324608d84322aa612c940a95d88ce1495b78ce42368db561ffa47f225a08683f90eb151f074f9)
(br 212
(br 36
(k 7 10 0x7d6da2aee514a10143c2f6f030192d01bd8585f0d055642f0aa295825054aec4420488c1904773cece0a4961a56de0e368a43db68f632344f43eb3ef0f1047b96d1ec65f48c0ed07887e3e21f7958a8152b0961ef7560f7547e3dd583d452b17dc3d99d12f53)
(k 7 10 0xc646a284e632583dc82f0503091720e0fbd6514ac8f0a8d10f0fb03ab60bc3e7cfc0cb44140c1d0bc3c567de10c7d41e2259221e4e12d3f6aee54c3684a3212676541901d3f419e10f12306ddd7b249381f5590d0b))
(k 7 10 0x27c0c7b0a11f492d0640c2c228a958469a80dec6d1ec648c1fcd8daf7560e8c2fe0f8b5811976879576600c7c504238d3f515530964a3382c5762338adbc672107759468768b9ab411f07)))))))
(br 97
(br 165
(k 7 13 0x3f2e47f2e12ada129e0bdb41fd790113ca2470741287687d443f0ac063ddbb42f3700256960f851334f090125f57701daee330fd6d1c2f68742f70dd52e56d0414e6d1e7a3c8a50f72b01518ed4f90240386bc80d41b900e03c697982b9faaf4bcc8eb61b9942a57770254744140bc3dc045b14202a247b71e4dc0f145a52c03868021b2f09e7)
(br 155
(k 8 13 0x699116d1c07ddc1c0b015101f490b0266991208560b512d1aa3f709b483c740101c0200d7ad84f771f580e01510016f7411f93b1b415bb8096c7bb7681a009245f564e87c55054bdc442e166e03c22078d8e84a0ed0cc3d1d2c1f8fe805a1d09a53c0ed27c88f627a7e856973553d0d042b1f5a474e4055242c5616e747ee02a18389eab0e4554c2d0ac2b1adfcedc323d8ac32df25da3eb011f1)
(br 175
(k 7 12 0xb90580ed27e453207535c82e7e4910adb2724e83e1e5ca3ad88e01cbcccc00979ad93a23878729f23a20141cd10442d4c4f05e9e05494fdcc6b3eb05417a78fdcc6b3eb9fb0151b715c7b01e3f048086a03e46654cbf44f2066f2026d08c6b11490b0f708d721788f44642f02c0e32051b)
(br 185
(br 25
(k 6 9 0x543ec220285c7ee60a62a314f914c190c54c3dd2e1f62985c467c170d8923286c5c4435e882818176d0ac2b8ed4f9011b798c8fba5c3d8c87b87d80f49073653517110b)
(br 55
(k 7 10 0xa21d0987685315369f81325076c417a982a567e1ee0acf46d0b062564ea9d98a61b0237b19248587d8a61b034af9c7dc3f074ab473508e162601d6a22e02eb2a2d2d62235846091d0e46b5f56f306c39238050751a1056a24a0eb5b281d1ef0daa3b20dd451c0b81545ad641a474d42b1301453156bb34f)
(k 7 10 0x2d87862533f10453158785619b9d4cfc3dc038685616730c4688ca9d980f8c8383b3f50f8b454c3ec0f8481a57ce3ee066d23fa34ce8d27f2e0e754130fb8e64402cb29f15530b88e0507027660503514f)))
(br 195
(br 55
(k 7 13 0x68a60a1fb681325076c417a98acfc3dc36858ac47070321653b313a1200c642c1d530fb03e0e0ea9f38fb802ce8482c1d239ad4c440992802a8b4803b46ed6a2692387b92ce869510ed88ab35ea828a387b9283a05a8b49f808462d2448e2d1ef2443403ac7be44e4348e4e7095f51d0b21a6d14c141f5942560fada5fcedc3209879254f916e465e61b847b26b690f701514f)
(k 6 9 0x412d0123de08c3c12bea411d05a8e1d7704c691f903de825ed2d01e5fa3222980cda0240c14230463ee0fada42325950f706a7f523190151))
(k 7 12 0x23ceba4b14eb48720ba8a7828815a4264a348015ad444c5147259d01613510ed893a3e08e02561580123148f21a3f2fde5c850e79580f388e22054fb703f011f111ee405cfc8c2c0283822a60347c47b0b01b719))))))
(br 79
(br 181
(k 8 12 0xdcf1fa7c8be4099e80a88a2148e9c83383ac6cdbe783be8f2369f89b33203d7d4745ea7a28c6f291a469798261e20d12f38d5f9330bcc0997983a3de728788431e858a47e73c0997983c43ace507c404fadf45889c2c0b191ac313f610341e2333d1ebdd394c2099a2667a0ccffc291242b01e10ee78382f310b8160e3600b445a611b41d06b44c41a97c8efb2027a0343a7fe074040d0bcf070f70931a034c4a67a1a23e261247c2c1c3ac16b492413344437ed3307197f)
(br 193
(k 7 13 0x8d0b05ca41d05ca46d0b8582e11ef25f46aa808160ecb2a14ca4490b858165e21485c020094dfdc1f058788160eca4e0dc12228f874f41f119002720f10055445993494979ca0e80e1602d46dcdc038d82c9c450381f412b688480b071f10d072370105c5a0b4f51a5f010b57)
(br 205
(k 8 14 0x1a4234bd41f17d1ef03e2fa5e61325a161d1ebdd07c2f35f1bd42d932f503a023ef142926783858f5a081f79f6bf87ac285f5fef400ab8644a89c1c2f757e419064bd560f87c4120166e1f107c5f454ae15c56acfd47fc152b83f574a038fd404bf8f8823a03a127a9e205817c9283dfc7c3b6e178123a1ef2a03c261d5b9b88212168f886af681300e36d127190055c68c68fe1a161845f0d410fbc1afee51f0f1)
(br 217
(br 37
(k 6 10 0x37dd16d043c468a8342c1843dfc29dd06c05eecf88fe05eedb9b85f291f10fe1e12de0d43600f38c802ae6e8593807587d93e52e26c353d04228a5cc01cbe4a435fc0fe51f)
(k 8 12 0x5c02f611afeb201a627a052027b363facafdaa8090280a3cf607b010f7415f16e020087dc6cc8037677f293b9e8e8f63d9fcedc189e9164c7eac0163d4f70753b5fdbbc7f03a7bba3d6068747d290342f3c07d440d670e70f70c86eaa0af83fa7b95f4323386c74141c058169ee50eb1dc727f6703a51e5074e40703407731f07ece3afe064fbc3f8385c76a7c80e3ef15c04140f874a3ca0e9c80baaaac149b838f875fc3ec3088d0b397d001270d688f58376f7fdd5f9))
(k 8 14 0x264342c5214452d20680d9915415f034ae3994a283e0160ee7171a07342138e59d6c610049c0ba2984dcfe43ef12a0e990b14a7d5f501caa05958856c00849fc8fe370480b51398d7ef4f910c5a6c86efe0e0161d10ad9caf872c20e67c031a1f6038fbc5701051840105ae6171bba4c8d4526ed0f88160043c0d0b3701a1e1226059f40b02d6e6e0c848623e21a004dd5dbc1f7835fc06a7ca5c0d4f4107c7947c1b395f45339dbc643e26c055c172983d7b250b270f13f5)))))
(br 67
(br 181
(br 175
(k 7 10 0x11c01e8fa262113f7023ca287851d6c6f0cf22489f9cb7411279bce52b87a3afd8763103de7200a39f88a4d90088be83f3907bc265a379f40eb6e89f2922070c43f53d5fb29572110641f6a53d13d17f)
(br 185
(k 5 9 0xda06a326d7b158974ff36695241c1f7c8b443db693662ca2851dbab6a619644351117)
(br 195
(k 7 11 0xdd07e73226ee89a20c9a27d6038023eb699f56f30de00e89b21a9ee038c801d11301a7fa2f1368fcb280086ec84400aa81f44fe5fc5f507fa026d650041583f29fc86d650920e24809fcec886d9072beade60d87d6434f16cb2c88d901117d)
(k 7 11 0xbddd90114ff47218036e00c2e17b2fa16b4449299a2036e0194a03b2fe0cabf3c2689fc922297d1a4a213ee801a18fc8695fb0bdc7e53fc3485d2bf84fdd01f6fedda5079e16f306d96444301a5ee3b4ff1ca06ce1e42c3fd01a51f97dd90fbc47d94887acd1035a34a2d7f1f507))))
(br 193
(br 175
(k 7 10 0x23c890c2245072475f70e47f57cbfc265586e379cab850c89fb7439412902cca2f08e3e0fab0dc6f39573d5fb086e56e801a5471107fce046ad73ca01a3af83713a380ff93ed9dbc08a889f6ce27d87be84fc0b2739917d)
(br 77
(k 7 11 0xd2779a4f40d1a4f4a48a1f8e44f0e53ed7dc4f1c8fe81b2739ce5a57c558f9724f2ad44becab4701c6c4b1561e2511fd90d92eb812907dc0225d0c0095ecf380b6d4f09e5e25f31b5f1f9032be30916bc0d007b24f0daf914a40f058165e20047c49fe5e0f88243401573d5fb)
(k 8 11 0x52bf62700a290f77d12c009cb74a6ac738f83e232292f172a6138585a02ae06c9c0b5f7847d733904e3fe1f49c2c1e9c9f88a27ba2288ae1af02bbf7453d47029459311d7c058ba7e81edd2386d27392ed0de027d611cf4473ef0528b262ddf4391a47acf42d23b0c8f0cfab798515f2adba474508ebe262288a61af374a45e8de72a2dd06d536122a39eafd8c270818058c81afb8110101b98c211e7a220202cf4be06aa02c5c32028092719a5036961967077d65)))
(br 205
(br 25
(k 7 10 0x6e93809c7fe94047de8e0b8dd27d10f891a23b2836e4645c9388db95300ab86f7f1a24fba2945a0e2fab08ca5b5f470b01f7278070d117d142ca3f91f9012bea07dee8bf817551f78222507858ae5f5b9471f)
(k 7 11 0x1e8e686d911f444709e1b1f92da0af88e2789f75f40d1057c18eee886893ab87e447ac208d127cd089d7d0f7f6f0110d1f635fc4c688b909e8c692a2281c3595fc2f86a08f93a0344694ae0a9680ae7acb263f2fe728623d0d16bea3af68d1071fc440683b08c4450c41c11f95f40d2b81b4afe220c5b2fe4761650611f93ef1843504dd20ad8038d8ad73cad18d0f1))
(br 217
(br 37
(k 8 11 0x25a880ed0227a05b09f92bf8069fbf9f7740f5cd44731f78073d3084435fc0fb0379cb6204f40eb24dbecdac23f2823e02b3f09b3a883d7ca12c4b7ef4f907c414049e83e2c3ce820aebde088fbdf43dfdbc2ad9d441f496cea22459c1e3d7ca17c3430afad87e5041eb173cafbba4e185fc4229a88a4ff018fbc190b85b0d7816e518435f46f1b8fa4e2adecbb4450357c0b6f73e9fb816450f6beeab532941d3f46f0582fbbdd287f08d1093eb3d47)
(br 25
(k 7 14 0x2841e03f75147ba39fe841ede02c96a2288a60b0eb4702f749c22a18e117610be0088a88173905c7c0f6f7f5ef730220300d7ecbdd36016fe05a3988222ec2aa10f64435f10e341b9ba4e8ec3220784e960af277b5357056c23f5604e4a164e9bc5c8c82c9d3fc0c84847b90eb02c3f4213eed287209df464961f6707)
(k 8 13 0x5de3f8112f75f2f90be229b17c961902441672907350e62900c3ed731a104a51402c82a2e6238688fcabe860f914530082fd56f91edb4298584a3e9ee005542985c88371fabaed15c1a32fe2f87acfdc5100efe450d01a3e0fab131633658bd8415f0701f0203858aac98095ca8025327f944bc278f83eac01575fb03ce60680c191582c0554010dae47b0b9102c5e22383f2213d448ebe290d077d3d)))
(br 229
(br 25
(k 7 11 0x61af47184fafe11d7c1788df62a16c21f65cb441461dd1560617796872c217cb4c2beade600d4307d914a0a2d0a50d14d1613f90676f0d49c72a26c8528a5fe5365a23789c4f4fd21afa3ad8a2345cc7d6f7f064028e1a2fe3e04b78ae8e144fce5fbc289c80f7f1f12d3a2b87a3800d5b45445c8ca39387d8d103008af720a23852d127dd8d)
(k 7 10 0x614711f442f934585bcc00d7ed843d45185cc272fd87303308fc9f780b039e8bf602dfe44e1f11f9610d4111417597c8d57c036e75ebedd615b09102d7ebd4420afad800df4f644525fe511c137fd18d))
(k 6 8 0x8d019510be82ce0e6a3756c1aaf91504070021f75615857162b1a5d6006be454111405f24e2a82beb601ae4e58b8d2f7))))))
(br 181
(br 160
(k 6 11 0xb1395a40d4727c0e00c3c5c6c3950e4400a48022fb23494dc89205c343d92dfca382f74909de9114da401af94ed24bd89f1117af507f4ed7b030b)
(br 175
(k 6 10 0x2f7401d89443f507bc013f53f1489acb427d8f2bf8a20021f4a513b0240100e943f94030acfc5225a8e0f3b23f52939)
(br 195
(k 6 9 0x53af771c8fbc0705aaf94f72819fc847a4858d90ebf91cac6c875fc8e0e1a03886b95301ee3ee4f0b6d07dee51e457c23eb056ee2043c4c743dc018e855490b0d40f471f12701)
(k 7 11 0x1ca1ed1c061ee278759226b2503b9e0eb0740ec4052ca4f2203ac0ebcf01a7bf8a20eb1ca5ea6f310d647e5a49d03ac9e37b4ca93a4e8fb213c011d6ef052ffb23b84dac6b1243f501e10e8da0177cf02d0b7709a3db9ba0983adfc1d3582e879e0a73a4e39417afd4ff12694008f896caa38fa8da036dd1636e7839660514735b3111707deee1f13161))))
(br 193
(k 8 12 0x148ce149f81d69f2a10cbcc3e21cc04a4abbd2700c87599c9d0c27bd0861eee19c9c010181da370eb0fdd1300943770164e1dc3de7a6137dd0013f521949c8e87d60089834c2290026ad6395dc536e81127053675f5399129d90e42fc7d97aacc3d00b2b6f11457fd7d650da4059280b8687c42c6f14c17250b279d06d3d1f2595c6d0940413af8b85ca80b9100654532f106806859392d5c0b17882e15a0404bc010d2d0f47)
(br 205
(k 8 13 0x982d358980d19058f884fb301bba1d594369035ba39656f51c1bee83ef1f878068f8afaaf47c3a0f8d8bf891045fcc073f94300a7f2eed2068b42d1f10fcab2711a5a1f7a8ebf2016860f89e91a7d607c5bc260a0f89fbf97a05c2e85ba0f883e05ce83e27e5a4a0695c0da50015f5901f12197d802a5355fb317e34b43d1d7b402f9e0b8287ee84a398fc3c265089d050f6f7f264e5d935b48ca07c681e8081c62ca05a3b44b1383ef4078b590d470f1)
(br 217
(br 37
(k 6 9 0x9e6ea10fdd00b05dccfc94030f0455e309f78344c0187b7bf89d1f928a50fe50174202cfc0f885ce92801a50f0d47)
(k 7 12 0x1347b87c41d39056e53d03e2509c8ce9e27b260567a6233809321eb2f8148e0f6e1e4040e0b0f79501106ce8267e1441a3e9efe144fd3a8e4a374744a81bf81a5713bca0086d2a3878a23b8e816e50430fe50301e177a0c4347c51c03044b2034ed5b80312a88b32b1a0b80601afdaa862030747dc310187b817591880c457bc1f1916103e9e06d3ec429074174f0b95077f5f9))
(k 8 13 0x5eb742781601b99f8f8031f0f038048fcac6bf835d96911a00f6f7a8b0d59471dc0187ee806a7928b307d818781a2604803010f6f7f0e51779ccf4a46259b0b491a01f28351c3f900f656e064bd4678520a6b6e1fc806a234b383f935a5d9071bcc2783b621080c6a4e722844e6a8eb6be0c40f8d783dc3edba166f300c034f3f911c1d09c9e3e272b6c22880b3f783ec7c351492c12de1a9cbf83257478d5f93f5))))))))))
(br 123
(br 93
(br 132
(br 162
(k 7 11 0x2144f75215d22ed17db42342a5827597d9541e55f401ca45f0bed8456bc552f86405fbd3e401af875072f8ea3a8397cfd5447513d7e5432d382a7ea0fe6bf7c25684ce2a055b63b53d843f433895277b2542fd099c9c54438bdc5da4b7d0f60f2a9f35e43864155f010fb)
(k 7 12 0xa1616d1f44e32ea2547a0fe4cd85b402a1dafa27510b107ba7cb7df44ec2324a0be9d6096dcb21a6a24a0e46020d2a6c22a5602325076d08c250701791b44e0ae3cbed223cfc5dbf8270fb47c8ba8038a8f80715275fa149))
(br 138
(k 7 15 0xe90d296292e469e52300eb4c3ec29e70a43f48f3c1984c8c529d76efa02f2a963e90a7da52fe0048c7d2dc060eac9f694ba812b29d4543a4a81eedf7d4b0c4531512c5c8d8402eb91a12f295f0a6522989d63a9180b38e9070fa2f295325004489229da48b3be948812f1fa13d)
(k 8 11 0x116864a6ea0654c94750273d0ca992828253d0310a43b494f54cbc291d61c508f8fa0fd4b610fe9d62d0ce2a05da2adf6fe1d4544d84645c1d4a49c752309c4c1705c4609938c81d54c8def9c491bfc5c7ccc19142320200c654c00c640729530509e3e924a88cd14b1480632b08063294a7594246322efb72118ce9f0677d1b2fa9d62f29046ce3a027a0e85214a75be87f1e93ac7c6502832bec29d4fb41fa5299504a3d60e83a0e8fcaba8250b8769bcd11f7d230779)))
(k 8 12 0x4f73f49b83ac52e0392c0706a46a76212c9e810fd01d624b7d13b9045518f3a41ce93a4dc8a2a051351fcbe89a5a5c1f07fa43a33898530769b12b03c0f1f0012b0b8585f0b6903b4411f0fe90740b7f3a914bf0a058560b6902c3b405b4a847ec409c6614791e8f2463a80e2d23cbe07e9490b8702ed750cee47c11454ac01e541f752d2563c36aaafa485d0cb81a45cbc6e45f130e89302ed32a1607680d5f692b334b47))
(br 87
(br 97
(br 55
(br 155
(k 8 13 0x7e4f13e45a05c2c343ba610d4417684a16a25a10d441eb2cc868d23a1da5b03b47e02c449e1d60141c1d530940b0a9f80a75813c3f404ac3dcdc1651c5ab60bcc7f427c85e9868076a89d8da1285968058fb87fa7be0b22e16d61a1fa04a0ea12b11e920aa7e0212888b859bdb8021f87e6e8e348566e7f51d13e4590fd00a6e0dda4660ed0fd5102c6e3a76158ab49158bc04b5bb42ac744436474b00ffd3e43f45da861da3304421876b4d3e44871d02e2b1fddf39)
(br 195
(k 7 12 0x7c5a461d0ac058095602b5a99a8da0b2d3f005db3ad20eb6b510ed3747f46ec683de5ea66ea025ac0991012d67716b44721686e9922007446d017c27301516b0ed374721689f222443b74422a2664a1583205071b)
(br 175
(k 5 6 0x369e04b54073454ccc3dc25004cc1c803a3229da172a65e223a511)
(br 185
(k 7 10 0xc390eb445d3c47a9832061ee02a9e5a0fd3c742b1b44f170b5102f322dd16b0165a168164a048d8380e0659d07afdf1360e9e2e1a0c80c248583816a600e9636064aa2ba227590c16a75828a75dbbf9c768e64ebdf03f516b350b1711)
(k 8 12 0x593c021113b221dcf5b7980a889680d4f05415d100ed4e92a7f8bdc2c445cb904af64e8b8580db80ed0f701dad60228823430d0a2b2d69e1450cd622018030ed0fd1ac1ab29da6f81fddf0d01ab2d6de6344250bc45c6d054233301cf27596b58dfa028d62e1da1485c24151f004128a887d33c8953ac5c2c442ca7d8757a384446af0ba84e90a7d80b04ce83b54495ac0442c7dc4eaf7e980eb0b158feef8d325470db707)))))
(br 136
(k 7 13 0x2d6198683a0d03a6a009686c00544b4957b400a3c1780969f8a601dabde08a89987e4ebd301250dbfa8488293f5336f90663de39d30103fbbe1aea7a2981e8897b89437eaf985f36ed0953fc3b52ef6074f46d3f2f0100f019d2521fa0256be4d92c0fbc8bc01b30742f3725c76a7c8b62ed6ccc1b1ddd17c1b1d0be3a520cd44691d3d0fd45)
(br 154
(k 7 11 0x8a2e08c045a2502a19176107a1e00494ce3448b7c9ea6170f405d744a137c154f171b022cf97587b1e1e46916bc1ec3d143dc1167c3c8f15298fb807c3e7cbac35baa348a2a9e03cfc4a750f6347512a28692f43dc3cbda15f012b)
(br 163
(br 165
(k 7 10 0x9fd31719036f66f8b858562ef0580b0eb0bbc161eeff26e2881727c85a387b1a62e9f217be371be2e07ea37a16cfb4691ddf0b0fdb70175f1ef00f725cc7e8dd33354675ee3ed8eb2f300febdabdc9f367be1e202fbe1616f7c643f6ec129581e3f472e49917d10ac97171b4b)
(br 155
(k 7 11 0x38b82a888b8580f171b09e2e012b01619676bbc2485e9838560203c7f45148822b64b8447f53f47d606f10759186ceecdf2f646df4c5c3c47b4f857620280e2e3605cac4f8b8580087958074902b3e2f10b7beaa2e176e1fa0a80425d645c0b8594257a6438e83dd833470140f171b4b8eb)
(k 7 11 0x72501207d814941edc1d01236bda5a054165a1980a91198d838076b2465c2899a453c91df1761123660aac8df2b05968df013d1be1d605c3ac09056f501da0a6987587e83fa075b574dbbc13edaeeccc1c198b87d602054165a2c8dfb79f1761056027a05c8c122dd7781fd6ef19f081fd6ef01623170eb19a183bfe84f8d6b2c22e07f4f4041fd07f49d605e11aa9d66aa443ac0905d3070f175)))
(k 7 12 0xa880151250d62ec20510f253d08c6868ee998016f9e82e25dec650e440105eec3d2d1854407f5dc0745add4253a8759111344c228b45d5ac3c43ac88d1616b05c3606d6eed7c00e320fa9babd86b01dad6eac245170076b7500e5fd5f3aa488a35ef8be020957c445c2c4b88a1ee860b7d117616b2b0ac0b25dec5f55171b7fd017d16b11dba4306c1bbb1d458fd15)))))
(br 101
(br 83
(k 7 10 0xb0ceffa0e660768674f903f43b417bbb4999e817258ee8e760d82f79768fb49c5e140beac57ca01c346c05938345c3f514184456c476914cf212cf4af94058050ed1f500a1da7a0e36149ac320361a275511822338d82c647d44b04622560b61177d)
(br 131
(k 6 8 0xc80aad8b8583d30a580bb0ad8583ec39845c64440768f7817155b2100e1a2d0321da2b05928111917d1)
(br 163
(k 7 11 0x79013d046fa00a7dab22cbeba859011f41cf4a41d49c453add8b8077b07d071f50861fa8a01e85d45ee4070fc0f19e849c614dd380bcd0c3f514a127c3dd6ec5c6c643f82e1e1fa4bba8038fa8f5f40b81c8ab60768fdfdd4bd40675507308b81e56fa1f87f5d64c2b008560e0439fe55d8446c45d117334b)
(br 67
(br 195
(k 6 9 0x7e1fa561e095f42c2707e961587d5c9812be87e85afe721d4b40ff8769285e37a20d8297d2b056fa1594d2c2b0fabe5)
(k 7 11 0x71f500e960b8d02d140171abda5a0cf2aff88d0b02c36332205c23071f501c07190da0e171ba246914a4086fa3ea754b013a3be8fa858b9670014b058fa802b7539dd2c680b8d84656961f83dc7f29df4fc42d841705c6c8700e3617610b19110538d2283ca41704fd61171b03b44517b91905c170f10a89c1383d5a580f0c22e1b8fd02eb6930f11505c7293270bbb))
(k 7 11 0x590b46c28270f0d23fa96ea0fa8ceea0964ece2f98a433a60a6e47f77cd347052ea0641c6c05a1e96c22f0afa02b1a5385d842c07028ea2e0b23c43393838d8c8c22e634a4070a8c80bb0c280d8c22e4e1d6477d0b11003b48542724afa19002561e0b48c1b270b3d91)))))
(br 113
(br 104
(k 7 12 0xb878ea297c0882e071b0d21c75fc1563faa20b6a21f6a5d5112f80702ea23fa0bbf8d86ba87a2387a5387da88021583d283b8db9017b7070097b024ae94f754443d045561b070d0360e0f2460787eafa9e8e80385c3f50c8ebefa034042e038013d05c1d3ac03fa120204a49e8437d07232b024564d8eaf6a7561582519028380f190a87d6707171b33)
(k 7 11 0xf417df6e46417c9c1fc1c34490a64e2ebefb722f85e15912b1f00f3a4eba87f75330ac11537d0a772321a4ac74b90d2a6563f62156fe660f7541ea19997df43edc8c8094387e97c17984846b16743be8e9c83933034feea0232f333b9190250e114be9f62ac257b4cc74b91f97))
(k 6 11 0x1b48a391f4fe454b1164c4b0525e2586c9802238e4168a80e1b629202eb0fd0dd3138229609e150e722e16be1587c09d7c5c2c2fbe86405e85f42ce4ab0582e154550f0d012b4b3f))))
(br 83
(br 97
(br 78
(br 155
(k 6 11 0xf151713a9209569078ae981e03e3ac34877d1fde5554ae2e1607691e2e23c2ca6d223e3ac0f72f4a879580787b9782eb012bab)
(k 8 12 0x359d4079a842871b7742b2778787686d2d0bc55ab350902da405c38240d85b4be8012b0bc0f2b0ed03f75112aa23de2ff0f09753d02e1eab03c31b70343dcac0bca95c2c0905ea7562989569152b02f0e158214eb17690b7d21c097714c2e299e82b0ed13ac5c125a3de03d2e560b85ea81e0b01e2ed324958a756b6eac20482a31068b82c4b024bc171bbc54352f8fd01e9d72a5600bb487ea7c8a80b92da63c2c151782b1fa0563ae543c6c00a6cac9b2fab45))
(k 7 11 0x2f9d4ac36a7848750be8875d10905c384b0bcdc02560969d62e161981422958645c0b5f7709e3704b2d452f809581ee2f85f11278ba7585ca85f1eea82cc445d7c1903dbe4f17450b1b69032360bb082a7705427ab4858da2816151ac346dab5f05da020a9b7544f50b7597))
(br 101
(br 78
(k 7 11 0xae058f580ed036163d64eea0cc3b4d24885bd20acbc4da6f4387e8f5807f41e4e9de3d6156da5fe1daea7a1a4ee332b023be160acfe42b2d054162e3d61582dd5841758b82e05c9d3b57bc0f5938858b148eaeefee4a81fa1da0a5647ac853aadcfdcc80cef8b86c57a6690bc4b2bab45)
(br 102
(k 6 12 0x29c3556aa06e9c8c16058f586455f2832361e46dca3d67a0bb0879e507a1a811b450dfe3de37f8dfe3de02368ce2ade6fec1e9c270b75)
(k 8 12 0x1da1b06656158f58f21dbcafa7a042162542de45d840d8768ac2b3705c1f51b0b02ec2086ef4e109b94ebf23ea29c3b46e29c5c2cec198d87a5f9e50047aee46fa02b3f910bbc78950b1701f74119858d87eb480e02c5c0e3d64785d842b34c7ee3d67a0b87a1a34a7c4bc0b9545184278b8bc2d9bcaa2c283606e2effa1a1b97a57a402c2387b95bbc7846b70c816c22e01e2f2b3d1b7d6f)))
(k 7 11 0xde07d2b3f215a77c668e4a9e47c2b3787ec40701e0437848c8ac0fface1a0ef22283a8bb404f48ada357a50e1bd755d41eae5c3d0177f37848f6051d45d9c1c7d0525e2be27a8957d3a8017d23673d2b1f40ec2b0091be9d59cf5e4062529dafe750068ebe036f6ce002f6ce1b4bb43fa124e029074eb07f43df5475672b3dab39)))
(br 131
(br 97
(k 8 11 0x940081ce61a07e3f2eafdbaa068128683ec80b07752f9fe8259fb0a343457ed845c173983e690b070eda2071607cd20e02c1dd4379aec7c179703f40b82eea2b767ec22565c0b368647c19249fc689215c2d3ebee0782f0a9f017553f510af9cbec3acb891771fa10fc030fc047bc03c04fd44d57cb4006ce342facacd760091ab2b339a8897170092e3a8eb2efda0e1baa069cc5f0b14c2e7f16046326d028380f73f5307f1a23013de9)
(k 7 11 0x1710c28308b87882d2183fbd1f5450fd6907c411b7a5e9c27919a415970b02e9611a542cfdd4034c2b7ce4596c1a08a567e5f62090c78164a2092e9e2de88bf482e0b816ead21d52c2dba85cb817d1158fe2f527b461c16f452cd10b753f33dd))
(k 7 12 0x489f9c97a0fa857d365932f4312f4f64c173ed0d15c3937075971c838585a0f10042e18878aab4cfccf74df07bc0fe6c0f6e752ff1d56c253ed0d0f46e9b87a2d3f731768a0fd143fb70fe3ac34afa60da16ea151d4343705ca83998752350cb4010b894c43acb84a3e1d68400afa1da1ee0125393d9163)))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0xa2000300000008000000000000000000000000, 0x40808808880080000000000000000000000000) :=
  (br 112
(br 83
(br 31
(br 60
(k 7 12 0x7bdd44fd908ce3ffce978c28458508b0ab2cb0f200908ba04c0884bc6140cfb4950043c6aa7d84239c3f547bce725e04363d6ea408361e0dbc82f3102804861504570c80a078b67d3549005550f7799d07dc093507862f25ec6104bcc17c87d41500af968051553e1b03af1647d4276bfc97c80a3e80b28882a45438513)
(br 100
(k 6 8 0x3d8c07bc3d8d6c03cac5e1e6fbe758c15b489c282b85036561e0fe74058d95b481927004ac1b2f0941)
(k 7 11 0x7a0b5910ad5670cf0b3a182679d853ed0301e5642ceb18190319c1c8110a7c80967afe8641eea82c1e5c590422f92d20565fe43d012de3920616812c91eb789a80a08ea086761402ca67ff85033ed1f440afe9a45997cb4862988bffc28980b43c24bc970868a318ef07b86cac4291826758c078489c6a0de5e120793c08163917bc9c84030253e40c858fb83215971b41ad)))
(br 63
(br 97
(k 6 11 0x15a5d00e2f585a6a920780f0129a48090f7795501e1ee4b87597b9bce8865e0783f09e30350109ad2b)
(k 8 13 0x374fb7f3b80af5e025f29f627dbbafc86a2fd787f390877724109b99243391576611d783da9f6397f2911cfe2603c030903d3edfdb6eefa05597cd98a67fe864607938014b8983c2407024562305ef4a5357c6045e4420ce5e72e263e0857402604361e7910a081101d0de42f7212901fd488803b9c0a1979899bc281da6ea785fe25dbd7559c17fb387bc048bd4094097fb38abc91ef0305bb86e0182e5c1029f65a351e46a0792028255801abaeb06e94648199202ce2ef2975))
(br 223
(br 55
(br 87
(k 5 8 0xffe6e32dfe88c2c98fe5fe0924f111b30029a90206220d5ed592f3)
(br 97
(k 4 6 0x9379d1745d8eb35368ea4fb79)
(br 167
(k 5 8 0xbbc2f819d817e140cec6aca0d444620d404e60140daa8cd2af783501ab03b3)
(k 8 13 0x225f3b05309551fd7bc9221406aecc35cb10b3a7f07f55315d1d50a01dbd4defeceb201b691f5310445a0aa5e495f0426e271111808238081445641b298ae03966a01f0a3c84aa87f55064ada50f5ef0c955094902217b9a80d587a85cb01909032aa4919c1d3c444024155419064157bc939233cfe2aa62b20603d01110be0219030120faea7a8033a109e4dcc55401b983e1779baaaf780a0937b8790dae8795509a51aa123767076577))))
(br 87
(k 6 10 0x1b8bfe743ddd7b58c16444bcc00476412d3f1194050159402a7c366e06b2227db0a13a1e1bedbb803ec0ecc3081b280a1243ec3606b2230a0f9021be34193)
(br 71
(k 5 9 0x22291026e084dc03e3feb33eafe0605de62fe0185f2621165298513a1ee12e1ee1b4fb4f63)
(br 39
(k 7 11 0x60c9037f290b406ef661dc0d6404202ff2a10203362d0f9380d87858ff8d064c0ceff3ea061fecca40f49da6a060460203abb301ffaa808880127bca87f511810359772ad126e9092e360486f7039702409270181417515ad20f024d21fde755a1e3495a1eb20244f7f700eb6772ddc026b4bc04a78099bad2bd563)
(k 8 13 0x3b9ce01b3c9bb39f68a46727ca0c881e59cfb40cb32909c124bb3a0ea827d50dc005bbe77542408aced8090300eddfaa014a6fee6eceeeea1fcd519dfe7d40c3b1fd940d5fc447f03b32907501110ea120602401751101975648c4240d646a8499c338feed87ad95dc048fb8697f950679d01024676f7977507c3bba808cf2e1f9ab2e1ddd4067bc9d064c56b4800ce84bb82b4f06d1f769add563)))))
(br 239
(br 55
(k 8 16 0x2fb2110cffce60de23b93b30e6feb392350352f115e67c19c3de37536081e121ee32462aa9e00a12aa22063c8bc4e528b21aba166480125b267766cb3f1076cb1135009370c43c9b88bfbaa8ce0eca02ee088da13c1de5542d2f15b1873a50f2027600cece65ea019cc088087606bde21886ce0eca2182a889d818469b01b329022804ecb4fc43f97f8bd45e61fcbfc5ea6e97985e9f21ee2f6a7a181a4eecc5e61ef8510a6eda54a88c95375ed1113)
(br 71
(k 6 10 0x444c0fb52948213c81822263e274dde2f0314852139504421030eca427026f0a1a8144b829e5545e02b2c5e2b4f63)
(br 39
(k 7 10 0x366e4b92ae7019300194d99648326018b40eb9510435d5fc0dc7ac1b8f5ac8370f34e58010913a0c9807816a797aca7db2e758c3c8380bcd4267b45301424dc0c1833a129ea0f01c6ece020b7577)
(k 8 11 0x67042bde5fd4123b564b45912ef2422065c6d0c1d808029d97c82137036507c05215911850e34b0a425040840cec11402767e25a368420d97ca7c809370ddbb4612f1f705df032e86032a6ffee30f82f9810bb654dc46164c3503ee020b021ad011d65cfe4c0bc7dc3da1a4e42141959305ea1ef0eb07e379367757f016c60649a8084a7a8161d60380e020866a0e6eceea1fc243fe0d4244e1ff0105802c3dc025e3fa470677535273793771f9))))
(br 255
(br 55
(k 6 10 0x1e83db34f105a0231659f882ac7d4c6cd0c174f41d94368f2092f79d062ae1a9697875792b63002989e8626783a1b28e61e98d99487f2ff16401b32f3214addd1ef13)
(k 8 12 0x27dbf812004b4ca218d564dc5d4fb7702f69abbacafc8b32906727a8f58cfab2e355fec05041f8838da23139e87919cf41cdc16124d413a7acff80bb80b91148b2ee01c3ec214f91020f2e1384e4214c080a097fba862290522ccb31fa865e6046b43da40cb8f783f12d1e40fb810da183ff59113ed13850ad15490440e0a10b2e1d6078f20784c8a14ba1ee118dc1e5d1f72f714c0f5f914c7dca90c4b53c0d4bac46125d012f01e5fe4ea450bc60051c375a04a4403c24bfc27aa5d4f2b63))
(br 87
(k 6 10 0x5697f87bb86faabda168fc4229798421798fb87b81b15149153d0c3b9fd7b4f5f41087b52e3df0a08f3f13b3d0767e225504f4a43d104414ed351150cb434c8996ee38d2c1b09410d93)
(br 97
(k 6 10 0xba6d1743c0f43dc040e8f32ebc8970eb02d0149048093705bc87b87d3507879375d1f72f710c7a6f30c43dc315486a5a9e2c88c5a025e024bb1d600424baf25695b4a569dd225a5d0f2b)
(br 167
(k 6 11 0x4880ba807650ca177a09ebf680080e9deca7a3b3f10ea1aa080d9c984880ba8820d27e71a080d9c997f974038727f8f9650853f0297a822451881d94fc40447a7e5f01b37d)
(k 7 12 0x219aac8ca36cdc13660dc7b44e3d6cb930168622b544511754f4162ccb404d5d40d53b4ab02c7aecd97261f88b3112ccb4d5d4bfcba00844052287ea027a1ccbde073d650320d9e4dc169e218d9a181cd95150c009e88821cb313f17d13e4679700800977868054053b4d4b5d400d68010067beb49c69e30842d408365c3f101751f941)))))))))
(br 71
(br 90
(k 8 13 0x7f3e248539b2704c640c2f1e45eaa161e4573e1e43431393d0ae791e53b64416979e456aa163c85e1e434dcf463428982d2f1b5e429069585d77a7e8160c849e45314c2cac0aa98f4270c81a49768192d1272c2d0682f249925ab6cb031ff0342f3ccf99632cd4640cdc6d0922a5a08adb2c01f74ff191ea49e41c152b0d130bc560c96b2c790d0b7701a0e089c9290c81914bc5eb01a068980c64353d07491240d152b73)
(br 80
(k 7 10 0x209a87bcb6cb02434128082f7f09004d21ef0692ab139297d09f014047fcac38a08b6fe39090f00d1080bc82aca8aa1a02561685a3fe952f0b092015eb088322b1ccbc7b4450d4f2023f2004fc009f87dcbdc0fecb8249407004b4028dac95868092f7014972c0496ac43f2b3963)
(br 60
(br 180
(k 6 10 0x6c37848bdd9c17b8486c54aabcce80b792132c7904b7b87104c7dc721da11f2c0b0d9d0f6a7f83da1fd67063017909d6397492d25)
(k 8 15 0x14d3f66c0114e6c014925016ed87d3485b5db3a1ee02f20084b0125490daa892532f70c4a6090d45f62ded8211f91cd6c57390f7012f0bc92188282c2b978137131928799d178c6388cb5916b1d792bf982f570241da0f250f70ae5e25db01e105e49028482c0ec1494055726c254c0d5c4c64a3c9080589a7e84bc21244dcdfcc9705edeae12885e43dc4709ed80e780784c6cb4a6029242f73f8d55c0405ee5a36162480cb8014067554894d9282dc481873032eb2f0919))
(k 8 12 0x5897680b217704c2d69731b60225958022f0be10de5a0f68682b0d04c6cbb40d07b485dc0096849035fb0b42487bb6c04f42f45731bc5b6d9769dc36c047bcb614868666f0b449030f3973cf01e0f76d808ae1785d0802054be15fd0b40d2a784a9732903406cac3da1a129cf086f390a435cd2c36c04ac1680bc8583811710e6062f9aa2c17b78063da3de5b2d102008ff97894e4194e60e36490d19))))
(br 59
(br 168
(br 213
(k 6 10 0x721eedb01342321782b3fa1e305e89e740b7409a11b6f2426e2c8bac272fb0cc1c99b7d08390f7138293985210b606b4164345afe14b48297d39073923c8acc1092d634f)
(br 200
(k 7 12 0x957917b8204b5240b5540b025ee1204a3bc1eef33a03c05375709e5ee191bb45ee92124e27524472f99829f9503de75e4942a83ec3b9526c34a42f707d8089f89fd28342c27ed7cc276e0b48cd9590f7632b0b223af1644672469d8bd6f12f8328d3f12d2f)
(br 226
(k 7 11 0x2746fcf5fd03812321393a10e7afe80b2702c841c0919752742f21042f2182c73a2709070052757085e73c4dab93612326e17acc6812f3c844af58a4bc24632be300d297d01a53ce3c8580bcb47dc241fd25634f)
(br 57
(k 8 12 0x59570ae5ee120883c88a7680a7fa278df256434030167fa2611a7cc7e4ec0b76359c91d97a3ea9e20ff58d7a33d3c4beff23f12ef2d00309892f58e30fb2309d6406e1e0b139300c463f2762b41407d93895272c0dd55e415f1828681f50becfc4bc17da78845e4177af87606925adf20c4159388ac8037509faf1146c99d8635913d021905024752712a4e588f08b3c5eb557915c5963050d0927a2302f3fd8ed590f2220ad24fc4ec156b4acf2286f4813f1492ef2d7fb)
(k 7 10 0xc6048c8509c82fb8917b96978c657c60640187b1848ca0c819c82d8ff194067a4f5a138ea109cbe839032537040878497b8ae2ba48572f7092710814f18c69e120527f355b70a64eb4ac2f705ef5a4909e572f709271080b5bed5425c6ad2b6f92ed)))))
(br 177
(k 7 11 0x13c6c2ca65e01f7129b530e4bcc41cc240f0222c7fa1ce4c48bacbca409c4a1612a6c239382d3f52555091b01f7098907ea5a26cfc4eddc8f037dc799684c4a180ff3e9f1212e65e3202d6fd092eb0383e231504a0e0b4bac24652413d040975cb2744ac670865391feb25cca40e6aa133a11c3ec9c3b251905)
(br 156
(k 7 11 0x49768119f05a7e8160a8c67d0c158581585bb85e9fb3f5e178625f227c7a368542d3f42f0bcbc49de86c20e282630c50cf42b0b8f908d7fb2ed031468bb5c5053f6bce40871a232f6d05da09bb9e829d8120214fd37279e8288d3d49cb)
(k 8 13 0xb150d0282a0a8682f91b06813bf85362a12c78d8c85968368bd0c7c3ce082d2f099f0c78205e31f2af0509142ce057195b2c6d09fa122b050d3d1b417c8c22a9b2d2f0b3101429792493a7f03236094f0323614bc9bcf8414eba8c6318fca78092f73f85604b182be70258cbfc0cb38b5f53c285cd247c7fc0c8d852f246a48ce0a6e7a035f42700d554f073554f7d091901ed9d12a7b1819091b5e47139a48f89817cc9c646c6d790b07))))
(br 65
(br 163
(k 7 10 0x82c248162229070e2f202ff21b40a62010157c4d9e8360e521680a9f058393a3c8ac8fc20cb26565da0222962b811799d1247c0282d0f7015f002960085888a4ad7ac13148293d0985ee149580976811017700ebe297309)
(br 93
(k 7 11 0xa1180f0806e60c5b50c124531d5fec140cbb403e10666213dcc0c7e76400594ac1f1257fdc2060050f2ed70c9de90c44254bfc0caf0075e5ff0a1240c82e24693c47118504f4cc59001a173330925a2789ebf2b37a1789e9206fabe1e8160bf7267d653d1f5cc1c499f4f4464996c44c9d797c80e235f4f5cc041b0284bc203cbfc549799889c97d730329)
(br 183
(k 8 11 0x3225af6898012f00c3501491883286fa29464350122cc4038ca18fc81975032ea05af689806850aebd6018480297260091c2f035ed7d03e920240c6457258090247fe2d02328a0bbddce6db1dc2ef1af08e2e75e254d54abfe023f27e2054090266c9206323c832923842ced89726bfeab2a2ac08217912cae9404441b294ac0af8b1b0fd7bc2c54620126b2a025e00e342a0d41f6a51901495f)
(k 7 13 0x14a229e04c3dafa719d001090ad7ac465200312120faf5af80a3ed88024929555bbc442ac48bdcff2008fa061200d841fa55eb7fb0c2be09888a501294fd2ed0066201e3fe02130034a162200f091ff01036bd616beee01d921198948022945581019d004ac4405038057f84049491a24852120e24892097d035f73))))
(br 77
(br 167
(k 7 12 0xaa02125da01e7d0c9b00612008157acbb4072789ba90380f0d7817a6d1e7a6610c7a7e13930eabf60f15584d9e998fc89bc90f25da46f09ec98085e0f12a927520280a555ff0273727998fc85f73f12a7264cbb4ab002663f204c9f0819d9aa0305e062ff00c812f94f900e5c8117680998072fd9e8ec072f92244f2ed7081c99c89b26cf4ec5f22180a432f9070d)
(br 155
(k 7 11 0x2980e078bfc0c6c17ac3434859549c528580d3f72fb13d543dc04ac0198614013b09faa6ab880266720a8c631cf82cc41a98c6582025a5e2354c0be4346a7a0e2c80a9b93cbec319b93c9e26a5a02004b4139b93c531f036aa2787cbedfecbb40f43d0a712d7706a5a2a8ec5727129b93f840d24659880e260d41cf41658d7ac2a350105)
(br 215
(k 8 12 0x3404cc751cea801b08cb0300c499aff80b00c030f70c809988f0dd5e10040f142aff996d542f0806ee5fe23404757702c8d5782ff8f56301e15b196199c818cb032ac078c00f24042481e5835d401002064480cc6635e1240c1b6f126a72c09cccc434029886606726e7ee17edd4631b86212b60080a620555ef0524ba81e597a86a0d0348b1e0436530869980b966203e667201e2672a0055c3302762484f5305cb031f9)
(k 8 11 0x1f912e4c49a29360557bcbc645597780968310840c172cb100dd4190581671a589c98631d6157b4058029726265a13e4c1b9880d7ef2c07ccd26066a8cc0b936113c498fa816c2620c814154903cb2542f73b8199b5ff01694072b8be540c8f00a7a0ec276248a92f4506cbe600e2cff4451240cd4641d8d4bb4ee18f542797683547e19301726ef5e1c5266a0971feaac12ef5ff012d1f93f1))))
(br 89
(br 179
(k 8 13 0x19008250c75613d544f025ee02098d402321204f090f70dc37bef9301e6e05d69080b57593a9fe3849faaa5afa068aa5aee4a02f21a42b938855404062ca0312f20941c07d9389404642fb81ced4c143909fe3227e83eee7a0e025cb596305a6e0771ff84aace8ad0fb276f915a3bceaa8957fcd4041906e15a021955099d15c9c3edf200977193b5ff03490020a89e0216ee0143fe7a2b43c47bd6a58082a010b330042ccd404b4b60042c7d4b0d132b)
(br 155
(k 7 12 0x3897f8fdc2ff07d4fde1471330ac0a8133f01552f0128bef8404d4156081a4be83613d4c148d0f41c1dcd56405272c24838042fb0157acac3417f9f4cce40768fc9e975501c024b4d4040d4b524432f03190bc2c04a5c7d5c2b7381435b707d7ac2f37635b)
(br 215
(k 7 11 0x10f0ea027ef96ee32cfdccc0d58c042b4c5542c08985c9af6f97081ad80363014053108c072cbd417d49ccc8f06a024614df42b999f47fc1dcbc3dc052795033b0046234bb8053133cb00436a1988688a2332cee33311946a02035b1f9)
(k 7 12 0x3b84501821033fd1150df64c5ed3b8770fc97b4ff5f4b43198a1405cb8040555108164aef963b8164ea7f8074afa032763500634fea00c2be80981c05f57b4b40026e0121eaa9eee262984a02fb9603f1ab4ca81e218e580200839a4b67427a198c7f5f4190583fa27846033afa750bd5665a014c4118480e5bb8d20048c190319514ec6f3005c4b4029882d0901cb331f93f1))))
(br 55
(k 7 12 0x19c402ea00462169e2789ed205ba9f89965b04c13d160e86ea09b4aff80f7a7898210300cb401cb7510c65a789b49f897a996810067c9f7f132801cf4143de2d3f10f2aa0765132181daabc80e0a49031104208406b4058aa03929ef20ecd20d39276e6025e06ab49f4f2b29)
(k 7 11 0xbd0068d2ff293f0982ff1fb9c81b1688899b85fe03206225994c98b40640c472dd419c0dd403c84dc714f00dd444371c8560d75295b09c0055e04366e65ba93c139b8b6ea1d4bfc3aafe93c3c47e7648d068dc970bc0475a140d68b69f4f290366e4f01c0e405e5559c5687a340d3f706c5a0d132712c09b2846b75a4f2b1133))))))))
(br 117
(br 101
(br 94
(k 7 11 0x5a115b083020ff16829010d0823de00968521a2a404014d0588d73295b8f76ed10a3de088ff865a088298d7316ad829010d5eb10a3de2d044349c18beb642d998ca3ed0fdebe1444e90f407f809d83b7fb037d2939)
(br 118
(k 7 11 0x10e1f22e81f9e22417921f24e0441f5d398d0437b1ed1925a09b2a1e220207b624ba118d5b07ddce40878138087c283ee02c7de6c2d02d371eb3b0146f4800c8f38030207ce574cd041ed001298910eb7b3ce5487c3daba324333b030623ee21ccce10f012d812f1b6ba03f72dc2c387cdcba1483e0a4aafee5ef37851cc00b994be9c87817e97f8532fd370ff2721)
(k 6 11 0x4682b3f07e5c0781e9e068f90bcb880cb7cb8022b1c25d2f5a7785a5b2fd2f043265b790f26c798d0e6ba423da0a47bc2e8087e4b4210d27db)))
(br 77
(br 100
(br 180
(k 6 12 0x529a305887da7e2459357b006afb9f6ba79c3e464240b7905f2021f00a5da960b2b02c82d7e285fb10527a03053910c3ea3d9fa835012eb2d4d)
(br 136
(k 5 8 0xf60f291ec64244b7915832138292ed39014d)
(br 92
(k 5 8 0x4afa687107a68175a680849a8c54d4f0f6565882eb01094d05201092fa10aeb12f81)
(br 59
(k 8 12 0xd38804c4a7881e2eb2d1cc9801837243c092eb324be0b8a508a133428ff94250a78c9843c4f3a05429fa138270fc538bb8a13913a14e2032272fbe727a867c164a18f905199c879509e868ee3bf840ae66025a50a043413af781f209138ffe2877d7f89e1489a3f72eb00329c91657c141f18bce1227938797f81f0ef0783ee26e4385eb091fa1012010583bd7bc1f3702f9317f10b4bbcbfc4387e840f87d83f930207c3473cebf639c9c7201313ce816f3f7335f7)
(k 7 12 0x2f89e724f0c73c285fe00c6af7ce4fc55f1bc4932d2f521c61d88f227090ec2680812325a6a5da0325b1e659026d887dc57cbec29198de24019d8124f143bdecf38661f702eb1ff014d06658b88095a792e5eb05e0601390bcdc2d0bc0c0f6c8b429357b09a15f7)))))
(k 8 11 0x922686eab1f971861e0dc3e146196a2400a4f38010fc968e574cc004e654469fba56d4108627ef162eaa654df1409e158a420145fa1f721c04dc73035a2357bc92108c5335d6f124315d006adb42ee2d4cbab816207141a7da27938667207cb5ce0495c07c84948063f021375400b57a4253e5c298057bc0a492689abd626b64e929390c41930e7ec0c2d808029b520a4029a0640c7c1c178f8029a009c206322d803d2c5295ef09a1b1))
(br 65
(br 100
(br 126
(k 7 11 0xfe4ebd6c5087d8b23df0ca83fc5093c7fc1326c0fc32b5e04f1ff19030be031a27a442f5d92973c5001a90f0bfe14364a4be45f592452a078a11abf67a66720bd1417963d2ae52ba49e9a2a4d439c7be1d7acc3790f0107b3607c9ecc99b011372206325a148797b0a4ac042b0503e4779b190d)
(k 7 12 0x4b0510e974d03d2e07d8a1cac043a4b57dc00d0b980f2d509d21f90a90173c57f903f42723fe3a4b4bd4bc74d884c058fb9bd5d30e1b55c05293a4040b2f1e4ae2f9f12a4408fbba61dbb4dc2b0aca443958588174c3abaf580f03ca714e56c812061d5a1021b0e2043eb5fe48127857010bc2f0f174ad8ae1b0ebd603c6786720acc53526c16d2835fbcad2eb112ed00d7b5fbe74b6f))
(br 94
(k 6 9 0x1bd7af6c0f9341c253c2684d48423ed21ce6b421084fb44d5eb16d0a3300b8d255657df4e417c22bf67a036047c014d0c50318a06aafee1698a06bde05fc57303071909a1)
(k 7 11 0x12049983c124252e342d03ef38a02464109b8f8f6843979685f8a1597ac7b4548b70e5e1f4201e2a97b093c8f6211ed03da122103fc1adf8a97b67484ae2b790801dba90cc3310266006043e7c433748df8aff26e39ad092014033aaa03c05341b8f683fe372a57f43dec244903c7ea675506ece198ffbd86280aea6b78399b878499bb15bc3da1e25ef214b57)))
(br 95
(k 7 10 0xe30fa4e3fe6d858070b0af5764c680b9ad8e957088523de0a417c726760243de004257b42eabc69989e250be8de0047bc24bbfa42b8ff8e34d1bc872ef0666abeae0238c042d6cb44b03cfa17697502662e8ca7f13e998f7881e90bb50266bf2ae05487a7dada464c1100047bc0d953c4fb4117f133e339)
(br 71
(k 8 12 0x10fb62b800e2abd48e2638737007ce2ed908f88d0cc258c1ed234731ff40a57176d3c07d25c403d64b4b60c97f539ac9683dab70a03dbc3da294843fe3f8bb607cbac03ee1d63e5e00864247bc2a4dc9e124b81f030919075e283e0eb0b30ae201452d53d0083e0612724383fc5b85e330e6eb6c742002009bab80159db0258cb43304200a6878212a4043e144d09ade6e66ae04b19c8de09b4adeae630210c4fde2d2aae37ed84d09633704209db1fc54b)
(br 100
(k 7 11 0x900f01091115c4d1b84f3a045b0715ed2d10c09e74086c28e21ef013ce810d2744f54087adb1c38de06424bec2701e5607ad8080a1cca8b65d6de14806321222179be06b4079580a9f95b890e5e014fca90f09a10010f964bc8729a0166c1fa1d7ac5b271c809581f20a4bacac2de48289ed27190a47926cbac049b194d094f)
(k 6 8 0x9202f3721c5db02d2f8701ee22f1f13a5e068a959c50dd6c3c258c37998045fbc9c3f140297b80a3f70f904e02b603e0416c3d09784fa1011275b0f0963ad)))))))
(br 116
(br 132
(br 154
(k 8 12 0x1745fbce188d8012d870c4191b004008bec5fa004643ecdd6c6d3987633a4033b054025a0d8012d870030e009ca76af780087968328727e8033b16bbd7f8ea00c68e53b64443808025ae64a1c862118035d2f9c8081a918e405fdd540cf0c8c0057dfce57bc0b602ba8f51ff0278fc8096846b6be7536203f5312386a4c458818c8f6316d01db0e6f72a4a50469decf0f5fde103c87cf3703b3503118b1352d190157)
(k 7 12 0x1043c0300432e655b1084940c92e82b2299b4846d8d2c455589635f79e9719ebfa372c4647fc01b99553bc055c1631a52f60e31e0715c0e9415478b171070728206b232360f68108e4554c1c97b80929582f58e4b4b15b0e606070c71a5ae2169620e422a162420e5213b2e4a67855cf5fd07f45d60e4fb1014d))
(br 152
(br 154
(k 7 10 0x122d0a8ae3716a727a0ef3130c03d3f5ac7823185ee03dedfa325fb636a2f7aa4ae17cc370f2eb124e60ac612060180602582aa5ac60f63b350319e5ee30cfc7845d352d5702fdb11cd5cecf652384556e8bbce2933b11666aae27780f9109632301)
(k 7 12 0x27794c03d7bec4041b68ca642010e19fe9db6cbf408f0c527fa2e9e85547113501570e72e4b8ae73cf15d567471008b25b1d9ccd5ec0082f70108e5ef35a30ed4bab908294a0a8c615070640d645715cbdc052415416743e008063e210280701006525d6318297bd88012f700321012fd1633a21055709))
(br 102
(br 177
(br 213
(k 6 8 0x1fc50cf74388fc96c3f102a9a2c424657cbcc07e465c6bdfc0ce2894350253c6c41f6300f13517be2a7684699ab81f85b15f5d)
(k 7 13 0x26e13404bb3e22084962bd75e0a64cec4930c04b4199f9d44918ca504e40500ab213564042f71073cb35f8a009680205248252f15a8c9d8ba045655f8a2eb0cec1d8096bfdbb8115905d3559af022af590c131acd79a9fb800a4ab80a0129174048fc975dc3d80824fdc64ec4902464269a80968524902464011d524bb404a4812327ee72bfe22811091943))
(k 7 11 0x2682ea0a69f80d43ffc61f61ae0a686a412eb1808ae368123f21b714311f9d90320e7f5f0643f218ec97f54f4012e60e326e269fa18ae08276c53d0ec7a62b9a286a9f1ccf41e340658c54bd81d04f4240e66a32ab7b18c4ae32b16382634d0129))
(br 97
(br 177
(br 93
(k 7 12 0xcc7bc5af08023f3b213ec3de5da32f094836464520f72ff13f557e412b7b80f250ff6aa7d81f330240941c921d71a27a097f8f783e0647cbfc873f703e1d6091ef855d07cea2f10bd92179759c61ce7694157cc2f3286f7382ac82f333841506d412cfc84b8217a74e3ad05f3419d250f78d91)
(br 183
(k 6 11 0xb61996d7b48210e827ee0252436190882f5a78a09fbaf68ea025057cc04a0da8fc804e4af699221a78a0adc8841b50329da2f10fd4f47bc1f5b5d)
(br 73
(k 8 12 0xad371521f61ed3842f89e70901b6f92ed0b20aee46877d781f372f58193fd11a7e3160be2432860f8329b9212e617a82fad0d81e325fe04ab4fdcc90f115a6e065555212de22343bebd1c128253c2d8d8f82507dc253d3ec16cbfc323f0aba178d94500c4812028043dc37c2003931e6520de246a5ff0dd820f8d97682e878ab80f1350558877d781f0fb00f7498d15c04432f37122d9011c25ea1ce8712e1911914848129b87c3ec1fe75d6f141)
(k 7 11 0x11a2f30be4449008bd04dc0863de6487887c899200a788551900ec8a5042405ee3edf25da0d8df8574e31d4ba2ea09b807d7af24bcc3d9798f61b87d343acadc1104ba36df25da1747fddebc1909a6e09c903e0a67537243c41f5d73))))
(k 7 12 0x2f51bc4029b97ac1b3e84b9c68ca1a002e71a0047bc3f2ca7217ae34ad0bcde7c23015b16c5e077846a7afa834727a120882ddb8661cbfc2f0d425bd40d0a937c84b29c9e80ae8077a180203a4401d5393d650a93dc50f434bbc03d0ef016f1c535410ba9e1cd68e2410465a5e1de0280f490e414942a4bed45341b100e56d6644ffc3953ad0115))
(k 7 12 0xef0232f26d88081f2b0ac029a7e06ed005ec2534066e74d07808497f185a42ad8096186c3c2f19002129b8b621242404a35ec892f5321c2f0ffb249b4a0bc7e6630c7ff15261fe02ae060bf6c178d8012f70020fa301fe660f4d7b0dc0607fa1c3de7012f09e300200e2a6803fe156d8a025f620488711b12649d87f978190ff4d015729)))))
(br 118
(br 102
(br 100
(k 6 10 0x1b21f3ce8210cc78a04a0a382d62a38190084a081150f151c821e2bee0eb9829318e8631d2f50f786cb002f6830228e6c1f2409026a020085a3b49b62072da409b47954d0109a9)
(br 132
(k 6 9 0x23c6e0f690894a91f0340236c3ae041f00b681ad4c79620636c3ac4a0232f62d4046581876b10532a7ea26dbb434c602321f211a62da3783ee330d3189ea25950179)
(k 7 12 0x1fa31e49ba38f40924024cc0c6449518490f910cff8020cd740c6424b080199a38ce1849011ec7b011905f7030f91257ac0d08654c6029ee1345dab0106606333e6e28e3c2e818c8333e3ede4085eb3d07c9373e8a26a049232d3e1f2320603253d2065fc213795022521a8101a901d99d5cd847798d11af219a36acc4073291ff3d1fc6a6e8c6f6197f425558de9ee6eb5016d)))
(br 101
(br 132
(k 7 11 0x3acb0866c07e6c7dcbc209693601f7c9110f9cb17818c91a0cc8c2267cbcf62fd8d530740bf43c50c8217554cf2cc5b44d87b842223103c4199c8eea4178fbb9819485e0f72c5b8d1ec45941eb28211f5312043ea2ef1f896a083a119c844c69eb987dc919e436e26d7dc108fcd49e8810eb02f0eb51be90b99d94870c389c3c417e4b98337f747790ec31cd7422fe6aa1ed7cc2f3fa90301)
(br 142
(k 7 10 0xf681da878030f0ed00272663fe519467e518185a87c38065a99d480ad94603e8c568bf49c0c04841240c3c2a4bed5342e87c8076a3ee09cbf4ad6d10267521ea4d460fa8eccc1397ea247a3b030f0141)
(k 8 11 0xba8230c043c5b07b4010f5d0f103fc30f930b6220dc05761403fd7cc040088d7e84d1b32d75040088b0d6ccc088190f9890101aba0ec0625041bd190810da97806aea09b28908ad88406a4a41798852062280cc7c7dcbd7ac3bc179884217ac7dcbc0ed400c172c6d9ba306d5b9b0172c6d1b43bc0503215304796188ec053d88b28a92d0349b311db2a08f6521ba7ca63243dcc2f74f94d24b56182f3337a9030181)))
(br 110
(br 132
(k 7 11 0x18c2c67491330f97f738c00abfe446d5533470ce04e91b46d8f76ed076da461de0dc413b005547dc73b69ce031a4a2980f9316d09de9104f02e6557b09c822109dbde4043c8f149b4a61643596620884336318cb113504442521f2148b111357b0169)
(k 8 11 0x42db467383a2202178220200a1df9616d4d1ce7410301f28d1100f90efcb2d8e836824692c4e8f36c61b6d410828556d9ba30f6da3df182f19decdc2f0bccc8c7b270f01008e29abd96c00c9c145fa4d8fb80504b12c5ec670521538108f6f0f906f038fb503ee4506c783b9b1ce35b68c12821551bb38421deda106345b39d04cf8c8711c0d4af399b78ee238fa8662383b4672a220550f72313c0811290de70f0179))
(br 104
(br 142
(k 7 11 0x3697e87de8c033cf1eb0fb51ce1ee6ee3010dc00e78da6f464200778ff9bbdd186f50439e1e6e03def8c0406aa808a6e780926d5bc0665f211a32922839deea57f40f12936d41eda4aa1e6e235340f7be30109)
(k 7 10 0xcd04c5c3074836a0b55d4d01092aa0debe6a60104bd892b511c195d010a533078084a681d484680848743123405041fb6a3401e318a5ea1d1b4538d5d379b09401124036a9a3ff8036aaa01fe2edaa6a09983acb1257cca5b50506c80934bfd041b9bd53ed96c55d8d0363))
(br 132
(k 7 11 0x3e1c3e57dce6021c862ae809df0c310c43dc718780a3978c60fb83d740336e183687c8fb87b17878802ee1e8f960080232d7400879ca7bafe8a6175dcfda653db697e8da34a1c04329edb4bf40f61f46039e6e36db4012fb52101e5fa46855348fa8279134f3878080faa9a4dc07c3c55522695d1f741)
(k 7 13 0x191b66e0f018908402da11c0c0253d4928e14dbb41283360dc522981a0aa8ba65a3872490a73722831a00ef69417180141379b082a6060ac60070c014708e025ea00fe347010900ca6f7a3cf17e8784e6937018928db4841c7ce0ff018d1b46d2fd26813c9f3808793e0dc0624016d1f74179))))))
(br 120
(br 106
(br 142
(k 7 12 0xba00c053ce32f505d030501c2e9c9481d97fc883b2ff070524c682a5e1a52c13c99225a188fc5222589f671493749cf385eb14f0e42cc68c4033dc55d014111203a092c141a43f9c0f5d305129e018552d351481e4b89410109)
(k 7 12 0x1d79c246446a0a6809e74385a9e13a1c2d4f5d05fd53147323ce4f0051f7cb1bdc651ef3928f1575058c0c17e813c7fd572d8e8c17783ae3412c3ec4cc60c9039f63410104c4163cb49064c65e2a1c9040701c4c8406838823212004e53403f2024e76392f29004009080ed21b1001690f91b49a07f80a7781ed0fb309046d212fde72f0b))
(br 110
(br 94
(k 6 9 0xf85271c837ee9c827c105bfbaa85e9d6094c790b5ef20414c46042a0a37bc88101205bd82152997b482a0a82202f20bc0c6300f70f0f923018149)
(k 8 13 0xf0125e33020b0031f9d902d7c05aa86d8105af78e8aa3d0c82e449c0f00fcb03c243e47dc00b8a0f095ef2706e694f01439cd43e47dc3bc690021f60527b9cdc3cbc04878090f91f70247c07ad801c082e58320c948a5058109270b4150a5090f031b03bc0020a4e0184d28c25a1f022bc149da0540201b982d282a7ef7396a797c88017902a5a5e0141e3ee1f0020a4e0778060b4f4044e154b4dc3cbe040f0281e9f29701e5e21a51403192d1f71b091272ff027c1091f94f4163))
(br 104
(k 6 7 0x280a4e0c83c052701412f3b60ba3b0e97134028e81fe82364ec607de43f8192d411b4de3)
(br 77
(k 7 10 0x321365c05e021f252029ce029af3c60f7a752e0fbb7a94c42ce94c0c854e902191e4a5bd4a60203f141ff771038a37bf485209d9c75d754f6c4694b80573b482797fbc8793819b10b47dc03e049e3ee5e0fba68bfa03cbfd3c551758030105e7270963)
(k 7 13 0xbe048779db0f24fc60482f1f70052ff09274f636e80bc9e04009146212f2ee3c82175086149ca404938270997e310c08abf2f2114b87c8089ac081135790177025e1604245e1f20121ff674b9a5e404a40249df46292f0b3ea7ee076203362120ca5d345e01fce07a780a0f810927631d)))))
(br 121
(br 104
(k 7 12 0x9e5f1413cb808051b02d34114c53980878834e78094afe8877b0db1a012fd679b8da3ef2de0370700a6cb8078968a4029a160febfa3a9b87f39afe99e2ef169b87881f97e8d39ebfa13fd54dca405e4840d4660a148cc05e47900d0701e54640114bce2807371ed9709)
(br 106
(k 8 11 0xa3168162d930a4178a13416a6898a92e072694871a55bb45d2f72b0b0109a5a07e58a4e52268013b29134525eaf20ee0f12d5f73998a0e32fb01352d1ff0027610e026a5a5ea165e008368081dbb40d09fe2ef9161e2939480189035c50ee6a5a029a03bc8977011820207c529790c5912703d8ffe2939770c0d07681abafe0082d2fd2f0d8da0179370b2101c0d010038a4e187c6431918632532e06b12021f0c101c5297909)
(k 7 12 0xbe8e135e42f0b9108dc5473502c1922a68216d7925c250c813c82f873c85818978175c49384c085618ac4bc2c11218020f4140aa0ab35e022206e027a8a6af23aee02c21ad93ba8092f8133e9e012be9e02802cf793721c50553b75dd04e02807cf0ec753501793721166453b224be422e48f4d4bc03cdddcc500e6f0a4ea9091d29)))
(br 97
(br 83
(k 7 11 0x190327c106403c609f0f91901aa7f87c8c8bcbaf8c7dc00604648d4640f042ac066c558c81f1ba80639f18e35ed130175c093e0937c61f20a18822020d94a08bffaab9c111f683d0127c64b4c116d7be949c0c1f70065507c82ce83f014bbc5efa55b2700dd2008033e5a27c8913d01a52f810f)
(k 8 13 0x306b36124bc0cbd4fc48103ddc60e754b78207b203c86aa40d59484dc58079235c50ab8a658b47e4fc400adef8a07b2248ab3f156756c81cb11470e12757e284e5a01eee10f191b11c03d843dc6c14278c803c3ce154040a03f2cc92d191100f99f1f70727a02068e4de29e0ca8c6c01518894803e6ac04518d828e10119e39b09d0065d605270f9c105fa52829383700e74173caa17580a1ee03416953e1f2006010fb2db2e94612d2f0f8191))
(k 7 11 0xf279f1a4010d10a22018dc882f0106da44f14a0636e613c06ac9f8c008e827c0c649f2c03dab9b1d0352eb17b876aca40473818061f233c72e22807c8c8180413ec10f919030232f0f0127cb81))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x2022000300080000000000000000000000000000, 0x800140400008210080000000000000000000000000) :=
  (br 87
(br 179
(br 159
(k 6 9 0x12ceccc1d10ebc8f028682112849d9b8ca2249a0a76225dc366404b17267200b6ab75e5b8245ea0260dbccec8c419f9ed8850d1ca740d7f71)
(br 223
(br 174
(br 126
(k 6 10 0x28d3e1378ed410b8eccba0778f6c6c28c1c84db35f19f994a07e8b2a50d214e40fcec67f472239bbc596fd4ef510f7047cd3f313c666c13be4ecc513393bd74164347dd27b66b5525)
(k 7 13 0x4a1da5502dc7f8b7669bc6ad00a1a392559d30ffc6b5b28ecc14c7e6d6a20fccde1564531b74a3d67c59b60aa68fccd31f9ad54d64119284aa74621cfcc4a0f5de1653deddea32c42a07dc947fc1f9cf7a1dbd70c5ad881eeb32a73d3dedde2b9d067568ae98d6dbe30a6b26d83a8c94dd3f44d0f68d34de313e9a7e63e4243895b65d4f3))
(k 7 11 0x541b1281b1d08c3507da966544f4168c279928936a0f5344d5b2799f98921a0943ff3f34d1528c1216544d4dbb70599935a884a377908f6da828388b1ec3da133e26d34127e60b27e69a27c0eb3362a09642a212c941ed1b90da82a98053ff02447259303785250360aef32048bfb514ace1ed1b055d03))
(br 207
(k 7 11 0x1345aa698c1432cc8cd032ff80983b76b00bf43dc956a1306158b22992ad414162a29fa4233494260dfd48ce420c25ac460469aa60febea1306de603da13c61341c1f9a6a983f36b83215b0ba01da6e9ddf5ed2f34f3bf00ab22480a9602aaa241c07e7474b665d166ba0a38c240521279ed812496b830d)
(k 7 12 0xba7614a7a0da30109dda82afd4c772fd740cb71ac46fea0d07fe7a09b4a476f7e30dac85231747fe14d648cc36b212dcba2ce14ffc23ecddd6e460e57fdac2404b37b7853bef975c4ee0f64018060a761ff8510ffc1e4cff43fd0147feba077e089a365590d99))))
(br 163
(br 144
(k 7 11 0x2de0f647fe004336df660e3ecc0ffc3dc5ee025d95fb38f6dc1a185f622cbdc8b2fb0904a1e6214822f717546bd3c415642fb17b9b26c97ded81b6dc36f7b20a7a0142509545ed64b138ce3af51b17e9e8152510817d92977a5a240912c9405770241f255d3d0799)
(k 7 11 0x456012422a92c19f988b3b01e64835900a760bbc1564079937059054c929ad44540f405899902b1f04ccbbade9c2f894ac1c59045dfd2829585f1d849f9c18f682657cbec253d07ed8c1ea64152c1c528bae2c8b3b1e88ba505f2ef8b2fb598349))
(br 159
(k 7 11 0x109a0f4a0905e706990241e6471604125935b97c825059919a4a46be603b1e8657918e7326d88d331608c0d82cce68210fd80983a92f91364a134956a0b3282763da08ced166da189a15b6839250d82cce19161065f2711b1c54cec159fe80f325af2309e2e602842a65293b4074f1253b007056eb01c7fe739b7ed9915)
(br 155
(k 7 11 0x1ac0c6b0bf6bc31da8c3cd0c0311e061ed3b06b3fa8a2e706b2358253b8f034902cb89cc1906031cce2b31f47b21cd64065f9ff812a8c180d7eba00cecbe413415644dbf0257305dee786b2079912219eb24dfc180c9283fab56fd49036b8b1121540e3e4e424819d826875fb452a683f54d8b1370c92e60489b4a760e0a07389250300a5de1d817e90b28934a6eb734d071599)
(br 187
(k 6 9 0x251057e7e6048cc197e07018f697e07018413b17f16bf61dbb8d60f0c06495048b01d06bfe351ed2fc0e030773ee35095b6ef0786075b613461e60c87b17b58d4ee3daa30f5)
(k 8 12 0x42837e0ec058b07018f68590183959070029aaca8afebc8301ec92a4906895f81d830d74b7e2fd762c763da1c4bec7105106035f92b5a480a1d8748e8c3d41da487e604a1fb154d24afd80fd8aa6925dc0fda68920a6a0e07e9a4251043123da1453b70c038acfb9862f996c55dd4c49007af458ec7b403b1a485697e83b218f23a3050419307b9aba3da49bf14c35818253753550d48c1284aba930389150f599))))))
(br 97
(br 135
(k 7 11 0x7ae6af99054195e070bea4c42ea6415071614c8c0779ac0c0e15a9cc835aa88cbc56622a1c4145ae0b5aec05358d7760600a5f6350715e7305039949008555a6ae2b315d0ac36e23d8353f2b0efa3)
(br 119
(k 6 8 0x1aa19a7da42a60fb484920601c6b03bf5f0508197b6916048bc0efc38a2f0c0d63c41d0f709a3834320c4ca48380559a30d)
(br 95
(k 7 12 0x1d5f8d5539917faa8b174e2b6be1657f1620d335e668fd74378e6b8ad88820d34fc3f67e62a6848b21a883ead905ebf179a2681f3e022bea5187306857c3347c7e421fb3f3af5b07f5e3a22e3eccd7107ecbe60f109821fb515b1c28b6f141bf31)
(br 191
(br 63
(k 7 11 0xeabc1c124492b6da1030497309213160e1a0257f163fd126c900a7ff177ea623cefc0c44092798416b84a1c035d8b01ff87d47b54c07b4bc4ffc3ea9b5e09a42bb7e2215821af5d0561fb3ff7102fa8d797795e7fe578faa68a85f2ef0fa85704a68ae092f9f05fc1df209740c414f3a131)
(k 7 10 0x3dbfa10a97e22a62fc220db50121a7e65f070479c9df888180b326a27e65faf0fcc343ff11e7c24798887e743277e6207f80ef4d159887a034443fc1f9df8342ca8afc441ba8aec1a2a01aee3f426242134c45fa6888620688ce81e8883a497607c3de637e0da14f35d))
(k 7 10 0x4d2ca085f98a6b758311ed334443700c41429b87f8be0f68883736d4188199a0481bfb99a1f9818454c5f988621a7a3e134a62aa33f2109ab65f85dab62205f437e4394282b66220ecc05310d4f3)))))
(br 77
(br 95
(br 159
(k 6 8 0x4262305c474990be413b63e4be64c07ee249ade39262722681bc133497544d0540a04aee3ec1c993713b)
(br 171
(k 8 12 0x17cce693e4496407042cc98214b3f707ef1299cd06bc9b7d89ad64baa7e1ac95163f622c841bc11ae1ad3d43c4fc1f9bdc0accaf99f982abe422f807c4d08de0d7ad8d71f5518078ded8d62a609b6673fe1af1d134014ed1067e15e0f08db20cfcc841fb3ed0145e2dd357c833f3cd8bbf0844d0f2b401f642c14d99152948f92f8b6b12b261f98fe36bde0754d088b5ed0bdb267f132d59315c1e7eea25de0fd8fb4010f0bdbbe69c98f80fd5655a72670a8c3f55ebc07ef64be45f99cd2539)
(k 7 10 0x7ed344590a997e1d14d5d120636d6cbf0380cb31d8bf2ef07eebe2e0dad0c03cebc01d7cf982c929cd9ea8ba2249f821bd53d4ce4c8a90b5b6d6c990ba0e834d0214d1fb0890ed10dfc180dac3fdb8b5f)))
(br 105
(k 8 14 0x1124c8aa8cc417cbe664e43114263337e0f4014868cc43402a4a1e9525f2594f50da30f4634326a72fca70aeb3aa1a1e6124242640e4d7e39a10f54ed14234c268cc46da187980e55e84c43d4310e8a13139a7332fc17d6c860d2f32f9054033906afc268aafcfdcbf2f399058a4a8d6d7c04a48134603d086ae8835b5f8a11063f46ba1bb62d66426ccad906990be9a0fd2134142d6fcbacbe84034244a1124a1abb0605a30bb1b8941872bb4d15318b)
(br 93
(k 7 10 0x2fe68319537a9927eea20caa32628f0442befa07aa73228d5a51a8807cd8b31b70c40971884e33e1880aff4916358aa8c09158623742026a42fb51c4df28988de08a16b02f313f8f0dd688b531582898d08188da76b8d19087a87626c77323882b1547cc8708a8f7425f2633eebfe50ab402d0909324c9d87b4312966684964c128f684ed1db88945401159120a4da1c9a7)
(br 83
(k 6 10 0x7a188f4ee1d87fbe85190947c67e0578c134fc54867d6c28d0f8c6bc789353821e61ac6b033d05428f8f9c429da0a82afdaa3321c4541646dc68cc43d4268421202484e23da7615a7)
(k 8 13 0x311dafc1b821d8352c17d94c57e51a2c34033b2117e620d05186a7698908519e868c52c1f83fc31cd931067e1a0fc1fe18e6c982cc19f8692831931067e28cfc3fc8351e686a5c5ae80d0a24a6e3e0923b2518834f707a41adfd5645dbf0f5099188fa868a177367245501624b54d993ba70f40187a81e6024fcc311b0f5bf4ed03d0dc100e640021a4a7da20c833f0d60ea837c947e50c3fc3cc0d82a8409e4a1e63da00a7e1bc1a193a73b71)))))
(br 92
(br 105
(k 8 14 0x388e3be28cc474188f781a2d8077e0d1345e625e69f6134440aa68bcc41a3d603de637609b42637e00efc0f4e65949a30d05e3f7af285461fa5197998a7d8299ea2efc4d0e82b7613686fcc403a4868f5ccae81a6f812c991c89c89a091c56c3f2330a8360887e4247b4769c498f580933012c98f791c89c91c22e4c4ca4df979824c9841989ffad89949bf2f34fb11f7e27b892cf763d6ba0aa8c923a1ea0bf1eb5f06ae8a3091d0f3)
(br 93
(k 7 11 0x497cab4c2f0481ea924e5080e698be0d3400f483d4278c6eb0e791d3124243d42b8dd61eff861897c014d96e7ad64194cb73d0fe92503f62a13411a687cdc44251550d39461ea1f99069a29e445f51150268c09a1e921)
(br 89
(k 8 13 0xc40d08ac892de71037d3048f83bc9405e7a4d311eb210250bc847ae4c490d8b00d3177124dd628e0ea8a61e8380e8f59ff80ad796417d7b2bba898cc8490d8be91b603ace8f850361a62ee0ed330a0e98b6c7ac0912eab28af5100f6c1848fc84d044260d44ec6eb0db30361a0f58eb8d396638e480ff6b77428ba419c5765e6419e8f58bb7e0938238af6bb84ce0a4a8c3da3d63a005067635725323159510f5)
(k 7 11 0xf30d03bc0f45e63d77e0c6ec49bf3ff0f553bf9aa07a87f84b0f503d40f3a73b9301fe1e62488c5e61eb7e29e740ff4b03cf5c34d708adc281fe1775ddc2d8344424e08843d5fc572681ea361ac7c268aa8cff8c10c243f4e29cdc5546421341b371524a8f061474124714dc11ac1dc15b7f0745b398775c18e996ce61d7f77c3))))
(br 82
(br 95
(k 7 14 0x7780f004856cfcaf2d8313f1d1cc3baeee0a745bbaf69dafc250f8533f7538c408c3ac25d3b32ff6a9fa8a382fc94fb4250ed4b2fdbc0eaf80718d7afc943bc096635ea21d013436b2635ea2bf03cc74bfc31031af515f92ea81e07f1ad9fbf83e9890942363582698afe8ff8c24d44c4857c514880fdc8554921e577f2539)
(br 93
(k 7 12 0x8e8d4403efc598802310bb4d318b5f0c45f0a2bf8233406be42b604d1507fa5fa0a432600c5400c86d4172407ea24326620c53431ad0546242befb320268442334fe5721b500412e3108d810a021d609df48dbb24a128c864c943d4008d8211b0e32250bf89965472593050be908293408bf81da1f91250252b15015212b050912523011bc9a7)
(br 89
(br 159
(k 6 9 0x124db50def6364983494214fc4c8d8217db55102ae6ef92c99d8264c495dc36ccc10d9820d2571)
(k 8 13 0x37599ade048499e8ffb347c0bc7ad9b260a9bac34fc941f8f581b9a420c4bea20d034b502404a88f929b8d325109dc5fe7f17d23557c128e3826e074c4fddc38e09661447c7eb20f6b79c52c1b83dbc18e081ab3b5cd28431a301a28e9874be623d60bb685dcfc85f41bcfc7ac71cd19a3e1c40beecc47adab260d3f2507e3d60347b6b9a42bb320768967e335c4bb5dbf0c46ab9831b506ec11feaa4496bd654401a8c4b153f1d0f5))
(br 91
(k 8 14 0x6d2c340f55f8740ef2f86c0d253ff08bf80ef2f86d2c3f2f86c840ef218bb40f512c7e6fc18a9cbbc861a182fdf26050fd7e03d54e07aa9dfbcee4cd70da501eb7e01eb32a707d821f879b779d81e7772629cbbc3456fac2fc8ca1285bbc643d40690c1c0206d3879af692c280f35f0113d18cc83d4be518da58a10ef2f86c17ed09f9081e600c3cd7b400d3b43d40f3bf003990f50125e691a73b930c5d2a7099073b0f30d25cd)
(k 6 9 0x7987781ed0ef2101ea077879a5884538294e2a53809a9f80f8ff8ccd1f90ad8b628dec4d150153f215baf0ffeecc57c53f18a3210278cfce31f1b)))))
(br 95
(br 93
(k 7 10 0xf1b0c42f286563c3635afd682f950cd5f51fbc39064d0ef07ef9ad7a603fd3834d0a76688a68d83624cc57c143c842681e466b2fa8a440f6a682ed216987bf82218808625e0fb545222f521cd25)
(br 69
(k 7 10 0x5ea71310225f8b22c5ea70b898d788be20d7e6eb8b1104d8f7311b569c11d98d92f906c5f32ca458bd6fcc5440bd5c4c40db0442e34e3a07882220c44bed71fa0788363e2561ce23f64a8fa289f4543cfdfdc2c57e540463d345e7e4386211711bc15b)
(k 7 12 0xa735427cca82fd150f5b3f0743bc0ff496c269f94e03ce0d0d45cc18a88e8b63569dcc3baeee071775ed3b5f94e2587cc4259197fb5445a9c62ca34ddd64fb5451c0f1a60f3fc10b307febf17068620e2c441287790e3f60429a1e3ba59f98a883621908108253f0f38343517316c16cc6bd4ea23a0c582b60045e1287b974c7645b8bbf7f)))
(br 105
(br 144
(k 6 9 0x2d403cc3473064a08f0d05990040a830f50a7061e6ae0360c1c9883406c1c5f483d7b0688f0d059901d43830687984883310b6bb1615ef6bb319928439250f51b)
(k 8 12 0x281b06268385f98a68bf533799074720d19847b88c55e3a1c64d92720d37a703bd2a0bf6c314db12c41eaa771034724a1086c3f611f32629a10929b81eaa733150c9a75b07a80360e2fa484313e822b61f986e9c150f51d0241de1793431538aa2fa4710f54701a97ec1ce8841fe1d0f31ed053cac784a0a0f72aae12a607267e69195c1402360af32625e0141d4e11c075d8b314da1))
(br 93
(br 106
(k 6 9 0x38d087b4719d0719d509fbe4c8b7c7f07f817e6af7a4f7c1c47b4f4a10f6801a79d93910f50513d0f537c6b112d71669eca8988318b5fe9)
(k 7 12 0x14ac17898a6ccaf89b6a508e22a36749423f734caf0a1ea17809553d8be563cc107b40157a11b08331e95fad28d220de4c59c9194214fe564cc4315f51284a11ff05e579f03abe066e50a443a2fa8e6ad88b3102a62144c62d7fa44c92b0a0dada88220d8a8e8710a9b8e33a1f9d0c980fcf3454dc719d01687269c419f987e74207783f31b71a30f521))
(br 89
(k 7 12 0xbfa4fc3bc3f01eae99db104d3f150fe85c70407ec569c1fb056a7461ea960093f3959d12aee71a11dc3a0ff1f90bf0683da3a3d60353b4239a620ff01e5ff41c982b1ed0d8b5d01da71328b315d2f8f580fdd462cfc510343151994587781f91ed036869ddfa43f310641a98360a763da28d08ee2e8f5862a21747fc71c91da30f521)
(br 91
(k 8 14 0x669c4f150145f4207ec541fb9d51a594e110f681b4207a80e9bd3a8d427fe117f0fc1354e7e6222ea9cd30f315370ec07fbe97403caa8c22b7320f30767e74f3a53d0c281ea01eb437e07a8ea7680e9ea643d4284bbc3da7e74e762e96c1d3e83ab74e239a4229dfc0f520c3cc0363ff15990f5007324ed39dc99321103cc1eb3a07ad0df946990798974e1b0a01e7435e207980aa7687adf801cc87aa9cee4c41d182aa32ef01e7471e53906a30f31ed0dcd25)
(k 6 10 0x179f97eb434f347d2c151322a02b4e63aeee0aa8dfc1ba8e54a3d300f3092f301d7414732125e64cae8f80f55d0ef1edcd21)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x22400300080000000000000000000000000000, 0x800040000008010080000000000000000000000000) :=
  (br 151
(br 99
(br 163
(k 8 13 0x723e8c077fb2ed08fd9657703cdccf401002ee209bbd7fd741e6b211202b2220892c5e80ab91e088391e9620ab8fb9d838ae89af41747f4f49b4780a084d8017f97b2ef3d0dda4e0453d4e3beb2947dc3ec60838dacb1828419d03f592a4f5740f39d63b122400ae83cc20994014f10834601d99118c27b97793c465d9415d10401630f33d7b1145eec80801910c607ca080ae8c61e67b1e0ee827ee1ea2c02625658c5ff415d31007cacc485f22b43ec05b5595501110f)
(br 165
(k 7 10 0x30c7c2ad2c1388e66022a63c7dd5d047e4ec162c75eba007921ad7a0e1ad9361d9f883b4f1910b2037ed0ed3c57407682bfe5ea1658caf2215cd43ba09de19fe8b26210644153365de4f1415d3dc5)
(br 171
(k 6 10 0x318618097693f504618fdc9fa8218c111ff0177af0ba175809768062f36877817aeb0ddc6d0f6d80f5d01dfbc5d1125da775503b7782d7e2986410827eebfe1047e422c34fd39)
(br 177
(k 7 13 0x6a58979624e077861ece2b981e666962a70c6289cec7dc2f3d844a788ff59211c355335710422725be42ac4f08116f9af30dcd6c23cf83ec733507a5d64e20e1e2811f09cf0ce433e24cf112ed2d51e8908b7c8721e844ef864c3c040d6bf1472182ab5e2a9cc9d2949ebf1439c89cb18e109b0fb6f91243bebce78a3b4b05)
(k 7 12 0x1ce760eda30cfc45d63957866353b0114607050be4c613c3fe9a21d65fcc75e0f4d4551e97c82f43ecf47d4b3351b607dc880abb7a5291cba6ab35f8a02f99161a695ef4c6721e9522eb10a5891bd573b0111)))))
(br 106
(br 87
(br 53
(k 6 9 0xda05a30b10d5901484120e0387b362117a289a3d01dd1c7a6d2c344623d9401d34eedc07e9d88f01ce4ed94f407b3ab4be43b0ed2c650f591101)
(k 7 12 0x2df7cfc438e29fc09471108e723b86b586dd783f48b5f5c51c4357409008b203c0555b687c5013267f358014d0243f7ce41559404090f05911014b0d9d0112eafaa38439a47802961f3341dd07347dcec5182a02960a20878681170aff9052620bb9b607c7dc1ebea03c350577140283f7ce4dc0480e439a1147e22581a0c983e03f404013b07f6e550f8a07811014d39c3))
(br 93
(k 7 12 0x201fa2202761c222021eb145870f38b102f3bfaa7d8df0f007864c1f01e03120fe42470157c9030c40ad3aff80c41eaa3b6501b7c8c33115c0c314fdc9017c80aa98aff9fb83d050040c01a7e141)
(br 89
(k 7 11 0x3be2c995dc18594c50410405546d304043c0aaca6283b776048da1f006bda1159406fa1fe8208aca5ed7720a881b40ff0177c1210ee02120067faa0fd388a22b2912061fe8326766d9b66a00bc26bbe077818c1d541c537cc10ecc12138b2bb889a3608b19b1f410d)
(k 7 10 0x1a904ff41127e02aa62735103f77cd1aa8a048074dc10fd3a09d87703f827da7fa0540cc100a06e6609dcdf07ddf34ecd69c028198e2810735dc046d39801350040ddf141769dd0434010c420809b5fe401afc50fd0d7410d00cee41c50503e829db171))))
(br 98
(br 134
(k 7 10 0x65d60a055153bc450aa1b1e15474c60a0cf039a26a2a9c6719e9403cf05c1009b994e769a8a07a821c5863d54347c1c8f00fcf3d7b0aa260e258f457670551e1e8a37837cf0ff863593f7107b9e529f87877208e80713d76705a3)
(br 176
(br 168
(k 8 12 0x1ec90931d03413180626c7a3a82636f0711ff4ff01e1da6f4ef12cc6577a0187dc6703a1fa5fa76b16d898416f1c6f4b70bf46303dc6e9a0e9d6134ec1a1d3d135d28c63c958934db28d92b126c78a7f81ec9588b1134d67a901ae22386a3a1de0358c1107d41a621767ccf475bc23d59cf43b1100eb3a789e84564115b058aea789e876234626ee15408d3bdbfe940ed55bfc5501edfe9df4b1ffa637e80b12a5e32f44498aa85281e48daaa1edb2fd3f)
(k 7 10 0x269a6ba30f4c6aee8a14aaa1a0bf43e39b197782e87b189507d28e9ea295862528fc3b112c8aa060a2cd4a653d0d0999b6fd1cc411d318734f13788997782cae8981307787b8e9ea2d187603bd35144a8f874611307aca3ee1944cec13b10d09ab226d28220263afe6fb3d5d0507))
(br 92
(k 7 13 0x639ba30aa2207e9eab120ec59411540c7409639b0105d630f746071d450d73b0ff00f3f5b630091b975e28633f5b71136553f538de0ef03be9cfb437d80355af3f5b0f401de7e67cebc90319c4441a70ff1d013501c0ef224038f58f116c159b449f803fc63372eb7f12fba7d88903c909012fd)
(k 7 11 0x4d03e574e2a067d9aa81d2a244ef150511423a36d02a9de5526c9de44aa9135da9e2c4741d6305d6dfe15006ab4ba6df60441403891bf66f8c0edbec0c1db2b8c443b23cf011b4070d03a1e2b0481d14076de81d1779e898135ff27e8263ade1d81f65d61a87877808da091585de00d54892897587e80617587d9b4bd00d3bc5df121edb013f2fd))))
(br 100
(br 166
(k 7 13 0x443a020ecd83a006b6c6672cd140341af34f56c8b6731aeb67371077b32ed2290475645893405463f8f089412c4742400c4c399c0058cbbc67209e83798a0c49388f4b4db52d4c1275bc60a093adeb30e60801bdd183e5bc0f901f28346b21e137049da3711b)
(br 94
(k 7 10 0x79c43a0207135013fa901504405444c2f0a90e1ef21c452717a8a740476d4153da9c03c383d1420a75c4346c074ec1e9dcda28388f81f2a3361a2697a6254ad811b7045dc4c0fd3ad34232f8f30465e4daf1018f)
(br 76
(k 6 9 0x1a275ec0413a90540f901b503e4153dd1a9c3daca28d8da33c1f36a0203e4063c1304631018f28c6decfd40d0b31e8a6d0d40f9b503e63c04ec0aa3d14da136d59e2a674beea30f901c9)
(k 7 12 0x1eca38f23d641b47cd82514da0134d09a917a9b1e00e9a3b6a021e87a3a7328c011a8481345538fd486f451b176132ec7514874e80da8bb311141ccd4fc188eda8c6089c8c61ff52029d623d14da224c405f67eade31206026249a22034a001a939670778ae48c3379aec1d414508b1eda09a135226c784d07b5013b33))))
(br 104
(br 120
(k 6 9 0x182a2020a00e782ee28223151014d08ab26f0ba03c9b1e237a02263180c0511565041f6f02b4e1e607f81fe515f32a8229ac1066631131011d)
(br 134
(k 5 9 0x1242297cd3ecf7bc106787954f4cf597b0def68a0de3fa52705a3)
(br 92
(k 5 9 0x923d89b7b45a31346f7089d4f7371ef4c4d8f14ff14a2753dcbf5ec9abe669954d34d3f01)
(k 8 12 0x20de87cac00ed3bafb4ff1a6f63fe020dea9fe02001d39d27f8ffbdd188a06d18f8010761cdc6ffe10261a3e562281b97dc6ba68a3e3d8f61a4e89c69bfe8fb6d18925613de1c0db1e3feab3a1bf4c9c56025faba538050ac04ef5436c9f4c00cec3fd4e828e34c04e603c045d60540c8a0b8ac61069c45008834f9a238ccc65fe2087f8e85280a686ffe12b049a50ae6d041e63f1e015d3451f0aadb462b0922487d9380f552b012fd3f))))
(br 108
(br 134
(k 6 9 0x18c06b1862a20159c1f8603d8c455100a726eb282248ce33d282b781f0fb82a20bd87883621a07a0f9075918cce4dcf0571015b1175a282eb1f0e841bb61312f)
(k 8 12 0x15a70aa0a064505888a688e1ee2c315608a4bb986823a1157f44727178552308a6b180802009633d2eb6d939c27e2143f4c31f708a3bb63e1121f22a044822a818e84e4d6301c90150f9135ed141d8bcd1c271b64e6e34c3fcb67e20d38e962c6026b521f8db27370677739ccd81417ff0aa35df3b8622a80a0a8d883abd0010f018e8129e005f61f7c811b862a28272028271d20878c5078153c0500c050417d883cb1051d0963b5))
(k 6 7 0xc61dabc6c4239d8d76f1d0ef02f1fc33181f249368dfe6f58809cca815411780fc31cb783967a31b)))))))
(br 159
(br 106
(br 95
(k 7 12 0x470fbb61f4ff550411e68f785f54700ed991f4fc0fc1d56da0c99d80d4ecbda0f235f50ee3e0f87e86a0ae20dcfc4b0ef11c7c4701c867c1f1bdbc5007e28279abea4666844ccc1a0ea99a0faaac4410571cb17c46087842be2bea03b484050aa09883043ee4d928e1bd539)
(br 74
(k 7 11 0x1a0f32d72e0c3b877809b75877af9a7784f383022023883cc83076e1969e528cc19124d1180a77876865c1cc88983224043e41972d1c41ef9c8898811118c826506dc4c720c8729a021da14a6a4fd8327d343bcb1098e4016589add68f6a0e0441f12230fe2358913cc261e570102208d2876019f4700e1b6232023c34a1a8441c22c4cecb50f9898309)
(k 8 14 0x418fbcc9db6d1c0ef03bc9a0e1ae0996098798f832dbdd1cedb69ea920ee6522049332626415b78a0d47003822687c1d240860e64724cb24911248d32761e304998b18c48263b04c8f1601dbb79c962393c0f3e725df580f98b387043c8c0ff8872c02cf83050038a0844cef6c545f165b1410e1434fe2609a4400d6ef9c86a38d78c16eb065063eb6e4c24ec18b759c932710d1523ee6f878553505cb471137)))
(br 134
(br 121
(k 6 10 0x3f860fc404831bc070ce29602a263f14428b98154f9079de18fc188a0dd3496226f43f0c04842683e9621c54f3)
(k 8 12 0x4432888081863ade0e4201d0f96f5ad2f18c3a508a4203820a17c40222588a8960540484490bd7b0165e1e082b88420053cc661f254b8c714b00e0200e0a026e422238b8c0779f1207830dc1e02420e37a30a080e0e19324ca7981d90b8e166c08e480a2a681f20f8841c06e3ee331f4b2253a4d214e23fc7060e6b40d41d120a0d43b4ec840401405c43907e83c0a0172c026e2a00a2802920ee9483104172cad3d884074d01c3c1ab))
(br 120
(k 7 10 0x9025456204813628e269c80d0ef0dd6229a07c229a260059fb6092159bdb1f004873701db368a494d474b03a112282815cf062021f21de005bc464c288cec1d11cdc448a120ee0c238ec067418808884ca3c2a2a6f1803a6a284d2308f6d24188e4de29a0ef6d81a005bc596660360c35019d090f94f3)
(br 92
(br 197
(k 6 8 0x19c04190a8216fd0e23b82020f92c9e60fe0c1d583b110ec60b388808608ee483b0799454d0452130f049e7063883fc0f926e093cc45210109)
(k 8 12 0x199241f92c09c1305470e243f0f89ee03a5da6f0a120c4052c024dc371d6197685f11d51c11102413cd347c13c607e0d2c36c548aa237584aefa6849be0a38992662e0c2181facedb830241dc180534dc441da6827b68a52aac5484191121f22a1347e4111d3f68a511af009330798e9fb55f126183a4745730213f791304120847c123f28e0847c0dc8614241e61370421093f71d1070cee0ce111c4336890746e331101c9))
(k 7 11 0x1dd5be8779b861dc4bdf47004025df14339feb1734ed9786466580559546f48219944fe19e6918e82acf305a7c21969e73a468e7ee03e70c4d1960aabc34bd50420a11f044402844849e73a07ddc0880e0a497a075070483077991d0520c44073b79983051521c371)))))
(br 179
(br 95
(br 165
(k 6 11 0x18a32137358b16de231f24314c97edf8120105ba55d05f7a504c186ba5010fc910c33621174a99250d816e94fdac5b49ae9a82810bb8e88b655112c03c1908b33501c5dbaf)
(br 166
(k 8 11 0x2485820099f8c00bb9fe9971637593382e35b07fa41d99d813215d01feaaf180842067f1e1740c177172e2c08c04c53bc19dd9966011880cbd076ba07922d9ad7e386b849f9ae4d0ef03c4715f132c0e59809a8097f6286b9a061da0e26b8a2ccd4cd033b7701e12038e4093b8f01c1f884c1db8992906070fc1f2e200f0546304fdc40f903b7d2947360383e40796658c5c73b04c623b4eb0c13523268352349306adaf660bd4d2112ce8389a9febd8b3db13af011b)
(k 7 11 0x8921db1b08c230f0255f1c0038992d790c188b3900e9ade226e7c4a0966c6ebc2fdbf315f1060cfa6838077e04626c7b708c1a84e94475e7fa06b4a0991d1af44d3588f041a91e3d980a491632e2c096587189849dd9c181ce3ec817daa9a98fb27fa12af41231575b78f66020ec2571095742404d98bf098b6b0319)))
(br 87
(br 67
(k 5 7 0xd611c98776fc6375817caff9d80a580541b7583205638480916f1c8c12c163dac0764bf8b)
(br 74
(k 8 13 0x148aa328d648f11f8ab2e20160dbac0686b5ed4eb8f014b00edea01c14dc1e17c8760ca758aa05af6b0fd1fc0e43b60c0ea3a5027b7a8dc16bc05c40103b7581a0837d3707a38280747190925014b206b7581a120ba8e2c82402ff7e2e86ec81fba78afa8055900ab3661e202918dd609db162057f71afc708c014188f83b1163064780aa868d62960f6d1452a2c0f06be201c1f64a2e86e41b75ec8830d998f0839ef0701e9426ae837af71011b0521)
(br 60
(br 223
(k 7 13 0x241e97d80801f4b3ff1f771ab26a655408c052400b588c64ec046024a3213485176c0d01c04886a48e0d7c42c80a8c5190855a301049324183db9290ee3258dd64b6a0380ee203cd889835188921075936c2171011b05)
(br 191
(k 6 9 0x129b0500e4508a5fb262f89157445b7cf05123da82acdf8b21283815212cc241b4782c1859a3059e1b3165dc8f5d83550d)
(k 8 12 0x2c8368c02e38c7bf5d030ec049dafd7c447a2564dd60a0eecc5f21b0601a5f2235531c325d6174be4d6233b2d4891b03dc233768eede3c230690a778e0a0201c142f4eecc039d97c8091413f662897c809dcfb81a11e0a0d2f90250955b38511c98dd60492802aa8ff93485740537880a064bdbf1871bb4331fe11c0809d800a7bc486dba758055b17c41b053906eb23b50ddf827c7dead54be21bac1b5983050d8b)))
(k 7 11 0x25095f1075141d24c23b73938c3d4eb3b0e30fb255a8e2375e0a00e7fe6b890218b05830250f31f8ecd54341b75eb209a769625b3698961fa0207d2c07f152f65c52402c181b0507046b20208c05241180f07e92b5808e306b5847c1869c60a4a422bc8c0203c941445c183ff8b550d09a338c02268bac9906d341be305214551))))
(br 71
(br 207
(k 7 11 0x24934491f07e6cdd615b7863960288b5220d14bf4840d28c0d0ef210481b84f737a37705cb25026a2877ac906dd6028078345216319706094cb334e848184201ad8a555bf13a4e8528c1f2134cc3bd1f2c14c91083226a0c87143f01ada289a2fc15bc03cb49063090121f21eaab103bc830f9050dc7)
(k 7 12 0x188d407be335e801c6c031dc782916f4840198819030ff4728c4905fe1de5e87fe980831016eb06eb3f0500e9a8a42c60e8077e4f8685a828eafcf4136d414be2625e8340d5f117c41fe8e0d48a0d7707adb1b1d916f4315f11d0053f0fc188abf083370ff0d0963210c40d0ff17c40d0ff472599))
(br 63
(k 7 10 0x5e90b8cbcc3f0846c1f10b06a61409390035623022d58d8450d8fb30a91d09c985014c58c0293e1a420be27ee27cd42f1859c78689ea0746d526f8213fc5f19f0d2171114229fa7f88b3e028c40c3f16eff21f203bf11f06450d6399)
(k 7 11 0x2f88343fc4787786e06c7831853f217717c491076e683aeee2498d51649988079b87c45828343bc94fb4109f803bf069287f862128c7344d0f84b6a7da4e1884181829d80313725b58b05cb22c01c948483710ff0d77470c47da00f905591b5adf8042dee0ab1830ff0d63)))))
(br 171
(br 95
(k 8 12 0x361c84cd29284a8919404bf6bdb40d818283a39096bd7c4030065e3a0283ea6f1c505e011b1d00ef2f2eb029cd980975d5792da09ab61d2fb106101018d82d78a8ad1b0e400536a425d76f103c41f5a94cdf9781b03050f917f060730e0efc712b697e2dd783ec0ef0769dcdd61df341e124a1b0518c17ea6cbaf14199789ae9de724d85fac26da7785fa575ebf2f8b10c08665667e548779fd4748f23dec4fcda184f90f166e2dbc44327c378cfa1cd97a4399af0945f73f116661de0f9bf45)
(br 191
(br 144
(k 8 12 0xbe212a0a3b14b517c53cc1b771d1160b962082f8908483bc740ef0ca52c19b5540a4a8e17c42abb90cbe28e7fee21a1141f09a910c3f0357ec8a825f1152d6db771d03bc6e2b6459b6860357c45f1a901a9da452bd45057eccb08e410d6545db88a434591e0250f99ef27b81f71eaa1aca13fd123d6501a3e478e9ffaf8bbf48a94f308a1a47253881a45027b8fa86bba79c581b05030747bbb1eca58f0d5f15d)
(br 165
(k 7 10 0xfc5d0efbd107164347204bf8b21a7991ec617e91f4a036b22a8f4f710f6c4d0d82a7a8ba810357f1643007ae90de8e81f58320e2c868e05faba9ee2eb26c158cdc5eae97a431d00b6abd2180a5e35e478fd42c8aa3ec445da86c1434430fd516434f303e51e2fd63bf51)
(k 7 10 0x7187eb6c47f1d88360a13ce0c9ee23e0ec40a2d604890decb96098f550d16a2e8778688f1d20c0ef8ef03bd3dc36c5b60d828177cf83e434136ecbcbadb620c3ec65e08d84b6a0a6e6d827fd7d8b6cbc07cda8281f223c3bec4b5050d5115)))
(br 79
(k 8 13 0x1765dafd9756e23cbc0abb330340b4623d7fc32a79aea295258807b9eaecc2caaa1a2fd54bc0a13cd8e5e18e1efe20a6606c3c0a698ca43556d10c209e9529ee23c3c63d487e248f83b131c8230bbaab28697608d46dc17c86aeaf8d1ec85faa97809250d82976bf2d414cc20c3bc9a5d60e4cca362db368345d3085dcb230515025b120c3e244f32f909e689835f108c142a88e9e64adb460877ebfe6b1533607bb458b)
(br 71
(k 8 11 0x6b18cd3cc03d62c61a05a312c8f258e807bf32a79817edf8bed3cc2fd024cb1e42c68a1bd14051b91546421780a2a4502597464a035bac1fcf8bf4858c0517e5e662a66cda0d01de9e470515176069778f78da5da0172c1f50d7da32c4bb7705fa8afbda81e2fb2fd630377e5133454f317615726fcbc2adf814830286ce8cb050cb47053700b96662a07784b07de5828424f3077912121b4601f778a4d8685d607bf45c78b)
(k 5 10 0xfd054614778c06a8a798c60bbdbc5765e0533015b7465d9be0bb506ed8c8f1d45)))))
(br 163
(br 144
(br 131
(k 6 9 0x3d8784b1f71d815a90fd2c3cbf44b00a2689150381e079912764593a27336e1b532bee36eca243ee0c94002e6c23b13021554309621133b0f30b7133b4eb0b183210276fb289998f)
(br 126
(k 6 11 0x1296a2a6067c5fa0e54b1dec2fd00bf53c1d7ddb24b3209665623b89831c61e64cc48633d3081d852ea758599cc4e0cbd3d163c6079ef13de266484571750a1da08f85d3d63d98f)
(br 106
(k 7 12 0xae070a913062581f201c37c20d97bacc1828491f224543b909668210cffd62057114a2fb87aa8bb62054f3005cb1b00e0a4217eb8405a510ce843d51ccca433f72e83d2ef22c98554ff1e8a58ed3fc977916dd444e0e6421be871653d0ec5d3d130ba269d620d1c3d0f7a48313211c43d41882a2274a00a6e239ff9444f2e645f1174bec2f88fa83ee2413210f38f)
(k 6 10 0x1e8ba262ea75843320ca1e7a1307a85210f303d652fccf5836098f52c2ac18f484ffe65c41e93ac1ed2ccc783d0a58321998f1b2260979f3d6106fb8204e0c84134b3ff991b7105))))
(br 165
(k 7 10 0x13c564157402acb5826b304a26d655876d605697360dac82aec5813036218fb38511f6201d8c140129e2cb1f660844c0290b19ffaea759068f23d3dc03ee43068e22cbbc07ea746e4306267623c242507b371ea36217ae6c478991ec65de2966d1e7a17ded51e1b830599)
(br 158
(k 5 8 0x517b1e1f216b0e0ef05358be24c9e803e47d46c46471d72507)
(br 172
(k 7 10 0xf3010136b0f304b07327603cc0406cffc1e68b592d4098fa9646e660c14011324a6bb11ac6b0f304b07327603bc022b59052ccc1db92a3c011b059d011e0e6494d7620d6ff2268b04b0732760ba36b20f302e977acc1c582583990551)
(k 7 11 0xbd4b1315412bd4eb31c3ce3c040ba42269d609b1c3cc89990717a43c711202092de944c2f7358be62c10898416521e3879821470124a589089ccc180fd31cec07989e699079b2c7d88141c655e8c2260944c59630f30c65fe185654409b2af4ed3ac045e9d97a7a04a18d5389771c4c2271c24894f38b06bf18776f8e0284ec82f93d890f31129e627ccb23d6efce3bc8f1ffe399830f9)))))
(br 131
(br 191
(br 106
(k 7 9 0x3b03c313cc3b03a304c35af1dafc04ce877463360c4786060a0d41d7e279b644f307c3ccbec6a06923070c0fa483f860ebe20fb70c260255c27983a6a383e1da3ba410bb9070c1dbb97f6e265f6042768e62f483bd5c33545)
(k 7 11 0x28db52c0aa2908387042a731d818289f0ee966c73084ee0c3b15453517c44d20c134d211aa2889498d40c0184c844d41a94d514fc4508a428917c48a6a3a02fd032114b926a8ae620d2c452f8f188a4276ef1e13a26135043ae9047834d1b89908e94f561afb8db6fd79bfc099097e98793020c54fb734f37485bc5c33545a9))
(br 199
(k 7 10 0x1325a30518c01e736e4a0776e7e31e26077867fa6a020951e920ff70c1297da480df811d1b0ea46097d860b3aa8ae4a02922940410aec78964a0a099740104a1e65d0f99d175248b11f240707404d4e15dc31903)
(k 8 11 0x833140d7e5481fc541bb98a068a9e611a2fa4450ed7e1db6d14bf45fa289b4551084230397dce9280314514bf41c9b8433a0e564055f9153cd44962c019d92547b22600725053b077522311e46da0e8ec252305a318c2fbbf0ee51ae9281a48798c9277afe0c04a1f33a150f304725090943cf0c0c6cc78079c181f0cbb0761e607464ada11e260f3833040e2d84d66599d80f3258b83c35f110654cf8bf42fdaf13010c1ad87383b3350b7664f40d49660820ea2c5af25c34543)))
(k 6 9 0x17e470603e6ac460bff0dc40c12818131f9181c6595c99a52503c336c6d9192d1b680700d82131c44b13ea317b67f07860ec9404f8c4a4f3091522573db83a35f1)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x400a0008300010000000000000000000000000000, 0x2042002002080010000000000000000000000000) :=
  (br 97
(br 83
(br 199
(k 8 13 0x1fb8ed3240c088126302049581587e9fa836479582b5ad207f53be2577d92449895ab4263acd4054bc4fc89051bc1bc49fc08d36f0dda4d3056b4fcac3c078f782d87bd4cfc1f9fab4958a75a42119142b63f4540fdcd6fbe5bc2be88905042dfa892cd560654441779f661dc5b08073b5da2af89834976de26a021f84c00db97991815b313fc69c7856cc4c3f8bdcfb080e0a86b2a261190212de2067c4f153f036b)
(br 160
(k 6 9 0xe5c5f543bf59762f049c4beb020be043c111306f8957458898b2302b825fe4d40406054d51ea733f2d6b)
(br 134
(k 6 10 0x11651fb1946fc92f8185f9ed03fa1fb23d5a7ed200cad5a131d66a54908de4f0199e2fb054ad2fb8eb37a9f87ec3c0add80c01cbc65455151113)
(br 56
(k 7 11 0x21c374ff01dba6372f1042c226c2a09c4a7c7f9bec15cf050317d2f11782f11a7b0895d30252e6e9ee04d3c17cfe9fa5f3e04098279e460a8fd60543b74f3c1ac5a7b818811093dcdc8110e980a2b8aa7b0b5805370d6461231dff4131538cb8e2231fb07)
(br 225
(k 6 8 0x378087eea4028fd9f98576f15b1e7ea62a8221dca9789c46b5706a620bc6b4448e7c2b4566a0289b495a1e09944234f6b15)
(br 251
(k 7 12 0xad354f504f740889c382f2ec8cbbc5a1e10e0f1ef8103f25f569389521e561a8176ad9dcbbc3c2a5d83d69fa8824f4783cbb0463c1140aa89c28268703f32ad25104e1461188ca2266fd64584f78909f12358b03069350106f354f7032d01fa7e17acdc8b133ed0065a32c5998032d7d616b)
(k 7 10 0x52f0ab082a0cebb5840ae4992bb611ad7f4dbec8f0be5e1e27aa98536115ad006d64b9592efd617646eba627da403c7ad4f7084024bc5f40f2f0fdc6745797035136907ec2036b078ae782222dad7646029ac54bb7107)))))))
(br 131
(br 103
(k 7 12 0x1004013366b981a55c64fac66abe78aa3789e0131cdda46fcd57731aa133366b28882a1a43ad6e733707f347b384147b2f224544d841503e1d619330aea39a0603acbb5bea807a40309faade26c0c7ccc1fcd224cd09dedfa1d69ee1453ed0b9e438c82b161f9856dc43031323)
(br 183
(k 7 13 0xa2d22897ad044e9d50e9f64e87c1f08a261c39c2a797a83f3225ccfd0406f01350fddf11e64087e1faab0e0fc053cbd40fc7f5cc152b81a0af681fa4fb022859d022029e5ea3f2378876f0110ede1fcd19a1fa4133482e67ea2662080fafb8183e2a9f8c87f9a3de0ff4cea3240e1400dd9ff8fcae882208413f52f58900e04414f03b4665d0ff81202cd18ecd5fd0f90a694f3f1f971)
(k 6 11 0x7e8b2318447d2088548b23044114591ce8611501d16463da26598020987e918262b8269d66684e3ecbd4570869d69513b304c1d6cd0869e20eb66be93ac0fd04ccbaae06018bd5662f617351)))
(br 91
(k 7 12 0x2785f332e9a8ba422177425c7faa3fa0fea1a1504218bd5d8eb350bb7a4217a3f61d65de6b68fc968bdbb0847e45d9b842bfbba1f8039fc6ec8c620427f1fa7ed2d5fd00c0f12d189b8563ebab616c9e87bd21c7f4611587f504036dee567fa5e968bd35315d39)
(br 99
(k 7 12 0x214bd61ef0bfaa3f23917ccbea01c447bc2b10456071ef2d004e5745f0089e00b4839cca18ff44c1ccfc02d208c0ed7f56913bf12f505689d4a88bf5b4c759a8010447ee2f53f6974af982b44ae62a231113b301f958153f2b8feab63acd43f075b6805599f804048133da1f605035f34151)
(br 67
(br 179
(k 8 12 0x6a07e9cc352a57cc7e4ec54a7d9c81efd654952de39a7872090f98a95b13c3f5a41bc04e69e13c3f4b6d2bea6a2b85da8fa90e61d9fec48ae321d9fac8d3fd7cc7eb054b43f7c691a952be6118fb4234ff2b8f797a0a8f79681ed65395d13ac4610c543c13dbc0cbc42b455cc4c35168013fd5b9d843078a89e29d6e613ac64461bd7d4bc42d0f02ae6271f65ea19abea6a1f8ae06015f301f1573054b43c0ab996e0ab9aff8987e88fa92a424231f44e1cd30f5b51)
(k 7 12 0x4f0fd328fc835731ca08233f17dc5e3f607c5ea1e06a21b53ec6a1fac7ec0e8a23dfd903941d903f43f62067ce42dc32bfa9acf86a0272118ca6afd7b3be0d4e574c46103f40c61218031b6b806a35eb614584e44307ed1e07451440cec54978ba1aa08185d5f71fb09d65f656854ae4eb35012d5f))
(br 155
(k 7 9 0x308c35e1a96ad82dd5410c3763b004b77c370a25ea1fa108283f431590e1f87d6cf976569680f485ea1d96c73be3090c7227584487e97a979da8898369712e2a3fa4ba3bc031b2b1140a9685afe76e15c543ac0bd4d4b466f4194ff42f453b055d)
(br 51
(k 8 11 0x6ae60ae32a21be7c3f7befd62885e4bca8d31de2d83c6dfae640f7cf81d5a67c3f7befd60812309e462b663aa2ef89dd85a0d22f11c08ad756c118d4ca5b21c9f77befd6622785716ada88231788d2668f99a90e2d5487ef812ebcc351fba1b4d999221eccd4350a88ebcc33dcf246a86b6a2fd6348d3be598540917a823b75b087c221438122ed4fb39551130e60855cec144b87bc9de7d2f111c0842650a8bb13c7fe766a2157bd5d11)
(k 5 8 0x1fbcd5d157a40bbf3574e95ed2d174118ad74b40101fb1f1f30bc46bb02adbb5b))))))))
(br 103
(br 64
(br 69
(k 7 12 0x354c401908a67d63a1991233c4c3e46d6085ae0e8f9978831042cf763a6b23d30940ea78f83a429eb3603eb671135a783589c487cc844f13884741403b4ff9b6726d3c7c0fa90743f98fb590ab8064489b54df6a989526609b88d21fb05e326de131d1b)
(br 134
(k 6 9 0x56b7a7b819e3fd3d3e4bde01554dc546f37b8de37e7afe83ea1c50d8425b3f08ce0f4f7378923c69670734e1d59c4f5c3e604eec6719cfc4134f7111d07)
(br 82
(k 7 10 0x137f15a96dd690f1074ad2aa58dd81108f9872ae2b40a9f37066734fae1fa15c0412975822033e5307cdae0e7604c5b2204f3c21c45bdccce4d22778b4070f980c8729b4c710ea76e79abf918a69b4b81fb4325c0e1cd70575)
(br 225
(k 6 9 0x728b37cd416b8de8970fbf83ad21bc443fe549b9c9983a3587d7a73605e028f9f1f9c386619ebcb897d70513)
(br 56
(k 7 12 0x17ace970fcc7c0c1f4b897d70a6463e9de05130fcc3e0fcc7e7c570fcf68d70fa778714ef6102ba7cfedf682b5b9e9f20729743d707a70fcc0e3f614e6c078ff14d3fc25b3a5c0c1f98553e44b4b83d380e3f604c7ec3f3078f83fb2f3f3f20f8fb41e225d0ef43f307cc1c7ec7b0e3af2e07e7ca6079b0283a14c8c7c299084f4f997d74ef134f1)
(k 7 11 0x65351f581437dabc482bc48788720eb499cf857bd046393335011c47da0f15ed384f81e1c7d61f3350540e863f64b92f12439f580d4ff48e1cccd70513014a7ad0bbc7c0fd6a58d31d06a3f601bb1f30734e13d707e65a611af0a86ae4d8fac07abc481e693305789bd2f41e26a020e9c47ec851f683c432a1ded39aed34b83ad705134f193))))))
(br 91
(k 8 11 0xfd9ae96ae065fc01dec2a5f605371b01d8500dfcfe44bd71082a0acf88625f60666e5fd6f8f1b3f529c066b8429ea35c943f71e20a0cc765c056edfc7f34335c1fb4f3304f6b8510dfc0d5c03f6fe7e2665d898ae4b6ba18db083e2107ec4f4f5050ce0e07e3221a8e99988146c210fe0618998ecbc0813d6c1da3f61ae14fb50c6b1c80ed1fb7f3300f915fdbd10ad612c1e7e475270d702320607c3f44f85244d62748eec35437f1387)
(br 118
(br 86
(k 5 7 0x1223e0db78e421ea9ace5336910a1be14fb40c1fbdf1bc6f011a69c1b1fb331d)
(k 8 13 0x1c2362a890362a3487d47f6f89666bd7133e24fd2989fe90e83621698f00c018fb58078e00cec6cad9b366468600f1c0f97a81fb235b3a4d366867eaa23359e69211caa43490aa4534f87ec7c7fc259c8bd6921548692154811330fcd1e063a3ea21f610c553e07daf34211fb0ce9c0fe681fc98e5e30b921127f30ad63a071606b1f3307f2d6063a0e8078efe539c98e09f263ec79f5387eda42fe9369e3e1a80c840fa9cd61))
(br 154
(k 7 11 0x4307d81fb4501c59ae0dd3c03a91f610843e23c0fa7b91e6cf99231034f535d125fd19b12d722784dc5335c5461894f051bc01e6e5f73e1c21e6e2a4e1b9089ee6b87cc0319152ee259c6c19b494cfe5d89c4f737102de09a7889c36463a015230eb086fe6626031f0261faf5a364039135c235d8ceaa18b7913108c130f07ec7dac0fdef8621fb3304f920603f53a69bb131d87)
(br 82
(br 181
(k 7 12 0x11663a1863cfa187e67b368988635b1c4dfb43accd72a2cc70077cd47553a1828a988b5c074d66a2a6d18ea6221d6279e458d47cc871ac14eb584538711250379b52c704411097353fc088984b9b3e5680f299886310d432d96b03)
(k 8 13 0x1759ec17f9feb40fd00dd4c71eb1d4138f50ccbfca63ea3aaa09daf6152fb0ad336b3f934c840f338d8432fb1fc884365de07ee1c51ad0daaa58ea0d8373f9a15809be331fb044dd669d4740c7cc97014393312e4b3e6e066c28b25cd33c0a0f25e1c668f8e4969c0883a0fee78759ca660d82b3a1c4f5c014447ea1e20443c47d434a181343110b4223ea00d0cfd43f403cd8d7454301cb40faa181fb1f301f3cd4453f49705f6ce0f1b1519))
(br 172
(br 185
(k 7 11 0x6129af5a1b0fd3f51fc07cd9c6f34a92a7a4ad1d5f909626334cc1d131ed0fd650bb13ad0d46c8c099283a0ec7acb8460063efe1ba5aad6839352244c6dff4030fd8720e53c3abdb1ea56a98019fa8c733655500e245dcf87ec8dfd3d4258f69764484bad2311130fe9e099a4237fad1f0f1)
(k 8 11 0x5ee4f50964a1fb07d3d4bec1aa652daf5a00c4d52360e69ea225cdfd614031aba867d69a9180fa7a97d81f0e919322fb07b4d52c09a1ebd6801b3e390c6cfd5444bab4258997a8883e67f24beb835310d419031103c0f9119dd49ea863602896d7ad2a46c7fc2327a8bec0a19d2d523604f5c4f723ad510fb22427cffcb83f9556b84a475a038867fa00f1cd46c333281306c7feec0184dfd9ad6471fa08c74328e90cfb43343ff763bbe1183a0f8ffb299a7a8130fc40f1c976b0f18b))
(br 37
(k 7 10 0x851601367b7115103e62c23353c40a7b99ac23e9ea1a4841b5bb49fb023fb5d853c81e5970cc0f1f58cc4c19b480f6b14c444c6b7f38ef0cc3331b707c03b587b0f37f94c444c3aeb403e73e6a221aa24334f7311b)
(k 8 12 0x3e4a6e3694dbb419b7684a3f30eb11e8ff1f6781ed4f1bb47d3dedc6ed128cc380fd8bee7c6421cce66221bc6489378f4f70871e0e3629d844ef8701c03064bd6fee5f60fccda12b7ab0a063bdfe4438e833a709eb97889fa36b7690e4b372e07a5c01a7b978807589b77a7e80f2f125001335b80f1df1e21b55ad10c0fcd81dd507f367c391a80ef8188353fd114f7a71fc8860e989362f5c7fab44ba6cfcca72f14f711652a50e02666687fc3fa070bec6b8b07e04fe63a98e3a1d6cd4f7034f5))))))))
(br 99
(br 177
(br 61
(br 131
(k 5 8 0x78e7ab839af6a788e2fa232d05789c915c27e1047229de0759c24f1f61fca24bc62c65991d)
(k 8 12 0xc8a8bdcd445687b40b1657cc8e808d9905443288836ad991d04e860506e121b810221b13aad68780aad2b5cc8102ab64552048380fc0ab4b5cb1ee0b7241f1563c4558ef20465cdf5fdbe403c9c6c271699e5c1dad1421784c08f6812398a14ed9154c09435a4b8ce120e1f60ec7cc321be855c15bec44b799edee33a5c1d3f896fa120e0380e9e21195c9cdc0f0ffca516f09803cca7886c07271dad2f1))
(k 7 12 0x1dc33879444cba0f780fe51308c77740f27a87b40eb2afc8408f69ca2d7f53f50f10745a6b2191bf87f21525e2ae54953021e0ce3dabe61755cbc4430f1eb65081e5657f00fb029fa87eae62d0f141330d6411af74b5c40a2670912838fe8038e8fde2c048eca8125992a8938913b09cb4231787e607271d8175))
(br 168
(k 6 9 0xe577199a864ff48c329990bca329d8278510aca66e61946aee4289d988857144cc820254464fc4110d67ea9e203edac644127352d)
(br 87
(k 7 11 0x4c90ac2599182b4544e9619857351045221761411dd1ef0fa5ea08c46cd44ec0bc4e86be0c84e966608cfd459994ec33c46cc8d0df794110467eb160815544b08fda25e253b48e2cad0da451e55991949fe138fe4cf65731cc655ffb311851d)
(br 78
(k 7 11 0x1a42d710722a1165022ff6e51dd9869710ea236634b946b2d4f9cc23650ec4767161e20dcfe408b29ca2d3f9550afc220594643f5203f9c88b28fe5540c22272e5651fcd4cf8720fa9fc803286fa7222cae66654a7c0a03eaae2f2d03b0ae71e21844c2b98a10edcf2d0e6710f1142da39a7c1d1f56fb85611541)
(k 8 13 0x72904611d87666413f107f11e53942f13b7720b28419939764b311350237720597950c22c2308d990acaee42a08e81027fa46fe6641392b40f2710c47160249c8fad1ff08c7f2a209ee462303ca086236610a22aa1a83b29d8ad4b1bed5aae0552c7b0aab87581fc8aab93856c29c52c05448410515571b01a87d8ff90aa2f68f06c54329da28448aafb8365e5a1f69f4653311197337)))))
(br 101
(br 83
(br 87
(k 7 10 0x231f6efa7684aaa88f4c0fad384fbe6e9fe08d3b40eb43a7fdd8119093eedac3727683da374ff0fe4364aa7b382a679943233aa9386f2a2225d3dae1401a75a642a86f9be983b67dd3fca70bcc9f610efee7d6ffe1ed8567117d)
(br 77
(k 6 9 0x1897a839c92b4722ebbb3f903d0e360fc7d41f8e32ec21fa750ea3df1207e8f9908062d07e4e6969e4889653181)
(br 177
(k 7 11 0xd6fa3587e97f8d6b642e690a0bc61735bc35adcb80f34cbc6147cc0fd86e7e3ac7c9bec3c551d6444f1fb039788c90fd0fdd48425e2614679691b5bb87534d9affe0fce1d3d4050d9b8fd8711c5ffc6b4f5856f3ed)
(k 7 12 0x97678da622b53d64fbb0cf812f1110dc5e26d316f0dac20fae65e22236989c8931504675152f105446da1d60427ac29d53dae2cad4b846119eb1327e97cf01c3f4b8fda784f78930842bde91311d4711385a36308b5bec651d9788c2d60fdd4fa7121550c9f883f6155b45e2154ad236dbb13dae141187e9515bb758b77))))
(br 91
(k 6 11 0x6e7e870d90e169ac1cfe17a432a0db097b0ebfa0286cdf34099c8279a461741cc2082ce0e2b138d8d6036ab0a270706d7f61d2c26c0cb46b0d65ab6398719)
(k 7 13 0x13dd7a328180ac6c0d5495096cefb1219131023da40b785a5b1f319465cd11802bd1f3e92ec1fb2aeb34962f6ec7ce4cc4370366e26099187ea7047022632011e7afeb4eecbd2d1f33106415669cacd2321c644c3e623226689f0a4aba8cd0ca4eefa40502dbd1f510efabb65cd03ac5acd2303aa19551265952b5122a23114b0232f87195b6b)))
(br 111
(br 98
(k 6 9 0x1bd05a3191411bdc0f178832a5614d7f42edd303938e97a0b57d05f403e62b3773f041275f082566203d207edfc821065403812b00edcd20afe81c9e4e5d8ec012dbd71)
(k 7 12 0x2fbad48760adfcb5c42f57e4c661880d81804b57d0401a96a8ad998884ebeea0a80e1f9506c9c742b07ec6d0ee296045d43b7104401eedc58411c083fa4f0e3a089c40deb3fa0edcf77208e82218d7871d7bb044ec871d9f3f06a8897cb5d40fc86abe5a8217d5fc872f11048175351d030077f710cc3f20d4477c21c9c87812d7f00e4f811d751fb97))
(br 113
(br 102
(k 6 10 0x2719898671189c4d2c1b9cab83a2f877a44310dcc066604d7cfde2c04f5c09c89d4741118878803f53dcc4753d48c198c867ae368220e3a4f023680c1da702266260748d3d4132787)
(k 8 12 0x4e3480fd435fe907ed2670de230e67ae0fcd287335710bbe130ca624388998e8be33098510895abe262b47fca23101543135fe91f045c8a1f48be260e613430fd016bf8d73f510fd433f54581882832569188af9c3999c92819abee5ea3f922d0f52d20a839994fd0df4010a29d6193f21eb55ce4cc10f32fa0a99a185699be89c53be84e7d930241f5459eb4cc3ec19c9cce1c44568250e22be2604d0a7d01bad390999a2c5f3f51ff07f35a27871d4b))
(br 117
(br 93
(k 7 10 0x9f5e5450cacf871d70c9ae579f3f08771890c95c21d0ccf5e9c0fd03f551f2b87e3f5438260de44fe575dc48421e9c13d09f99811335704390ebf222ca011a765430fd0950fb43bf79d99ebd685d9303f970f6d35b2a35cc4078fc3ec3f871157334b)
(k 7 11 0x2f1f1adf429a88a72a022b61ff0fb0736b7d136d64ea23391f372a7e01c7ec4f0e288be5e22a94493045443ec5435a893d6a58ae0295cfd40ef5c1427eb91e3e7f2a0fc084f5b8707e1fbd70063e16ebc09ae5b879771))
(br 93
(br 67
(k 7 11 0x54432308646af4e10d94579f1f819022475d6dee0f79cd9c4c870673b45d5710c871167a79721c18b7fa9c1fa5937523f225a1c3f5fbc65438292a6127ccb0e224a0fd4e8610d9476219187632a18fc8a7430fd7ef17c509b8939f20c78be2a86310fb00fd73431d82835730357337e82b9ab9985fbc3f4ec35231844ad089453874ff1fd0eae1f874958721d7e4870fd676511ad)
(k 6 11 0x196b442fe722245cc213f71430bfd20659574b3d68eef8e219409e54c26e3f3f5710c26a3258594743f50408be9c408be9c4ece925dc48c17d9ce24209f72b2271977513))
(k 6 11 0x4d9d0e362090c24571fd00e36572737f8862550e865a1850e4c94679f820ca882c27edfe420b64c135b09c3fb0e0f926098fe87e4e820fdb4931385610c4260dcc67c871fb8197)))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x20000000000a0000300000090000000000000000000000000, 0x2000002042002002080002002002002000000000000000) :=
  (br 69
(br 91
(k 8 14 0x5393ec2369eec0f46888788de0ff0e87cc4887874fec7ac0b8be47fa06afdaff80d1b1845edc8db90740f546ab80db0c89fd969f880b9f58e83a16979ab83cc6b9fd94e1e600576111d1eb03e6222d2f33323ec01f66dcda8d53dd8009fdc6857c32d3f114e3603fd5c3e62e221e26a4892e7f6262e63412e55521ea09addb52268c81634fc4c311031ce1fd0f59ae4a987021eabfa07ab5e4c5c9115c3ce70ff02fae919da9bd)
(br 123
(k 7 11 0x280b0f3350f21e6661487d4239fdb08f5829dd0176719b08a43cc3fc0523c5c5a0d0b49705a613fb1843cde45d9c0bb08b517292ccb43c0d02117656105ca47cf5c26cfac9b21171583e63fb549bb6af26f82b3cefb28791f90f27f7be0f335b945)
(br 163
(k 7 12 0x793fb07d7228c22e6ed128a488078b3edd765026eef7c3a7f60846ee9cfbc8daa281745aeccb6a1fe260fa82d67077827b572c8eb807a9376d43fef42eed43fdae522d48f161362e1fd83c5eb86b8bdba6c03b2ade3fb171107cdca3c81d60f9338bb783633bc9fd838d73f1148d7b7bd01bb01c03afda2c0b8d8f9eb82e0bc782f368a0367f60e2b8ac1f31b17616508a7faa70f333)
(br 179
(br 175
(k 5 7 0xff7973050700a6abda71347ba91e6d45ec98567933e501)
(br 203
(k 7 9 0x3d40e8f9eb81fe07fb778bacdd15c7655bc131481fe07fc8de9081d0792a179c98c322cfae0f53fb172f46a268b56ef7935c4db51ef4f70a409eb8e5350f59319829dd0ff671ae6a6b8b85717b50b01)
(k 7 10 0x640643d40c14135e85e8197f503670f59b03d404f7a3089b3c9eb9fd8b80b87f8c81fd87c9eb8e5912a401a6da87f86a1ff81815976cf5dec987a8080307b51e0e0a01eacf226b8f98d7098f999dbc488f98d793bd16b2235ef64efcc8404d9c0b1f3d7112ce1ea7f62e013671715f875c02e9f0c1fd8987cf5cdd0f9ad43fc1c2bf2ad44d0f7a7b84099f2ad48117670f50165)))
(br 83
(k 7 11 0x7a819bcc2281b281ea1aa284da2c5b7980f98bb09360f51272e3e68a07ad3b294e1e6661bcc3fc1f303fc3e6ca8a521a9b43309d385c8f9ef84d8b87bc7cc4c790262f371603e63fb79070fedca0ef03de663e73603e601b702e3e73d69fe07cedc960ef66a8a07cc969b4529bb)
(k 7 10 0xb8f9eb9496ea736b080253a2c3fb955cafd8321fe80a9c7ae343fd07cc1fdcd9ecff4d4670f980f6ab907cc0e0f9cd8bb28971f32906fd79073940b13fcfac5e6e2d14035e9865c98461b5510076b22ca0182fcec818c83317610f305c3247cea6440b8f36a26bd114215ed496f6a53ba0a64c0fc8bce4d9c1497e8018d79b51e41f22f98787d60080312297967a908d7935b90f3bb0ff))))))
(br 53
(br 81
(k 7 12 0x228e82909a2e385f66d02ae54a011170bd39b1ac2f43feddb25e87a88808116129c08c98087a9fd97a1483ff65860bbd0c3d4179f587da7f6254fec4d863ecbd43584516430f107d69d06d73a63bbe0222e7f6074443d46b451303fef6cc6c87f97b860345c6bb50a43fb13c74559)
(br 89
(k 5 7 0x272233358264699e3826b30cc261ea01e7f6271a5e60fec3ac130f1d)
(br 93
(k 6 10 0xfec3cd6e90041de24c222e1fd9e4235207ae3b3c88d74330c1700e0a17af6102623aeca014b9d714a183fd0153889ae34cc2ce48ae0f3432789a60eb07997996a8d290ff)
(br 113
(k 6 8 0xa49cfb43bc00a7da1de4e116f00ede5c87980ef4f19d720ef2704b1ff3fb6f8dc701fd70d017aa1c6c38bd8d1f3c7e9)
(k 8 12 0x25a9d9c5c2203bcd165079a2822450008ffa5b78f5c6e385a3785ccc2d5e75c344691a530e17ac3d71a3e78fd26b8d717332340510ef22117d711068118707d69e5ea21cff41a8b8e262288a2287a184419517241a339080b7ff468011ff0f02216ce088f9e983cea40d0888d110226e03c967b5027148561f23fe139bb39b22917a88a15808297fb8d0eb364664f1177845594694b7c380023ffc30e5e11a3fec9876f1f3c70ff)))))
(br 81
(br 67
(br 91
(k 6 10 0xf9016222e0102c2d1f894e863a3d63ea0ff12e1f372af4b10fec747ac7d41fe0e1ac054e1ea0b42e0ba192e1f58b9aab83e973fb61)
(k 8 12 0x1ba0b8054e1ea18e9e3d6df45002a70f509b02e4e2c74d68ade60ca04b5795e9d25f312e4c098f98d97a53ca81d1f31b6f9b03d42e4fc4346c96e7e22e223ea0207aae402e6c5c563625d841eb2a7f60a764a70f502e5e17da8a726c5e54fed863ec6107f9ac2d149f787e2bd1488b7997a81f7dba2ca40108807cc5e22f4e1fe868397a8fa85217ee87f8089fd8dfb3d63503e61135b7458bb0807c8fec5c1cb97b0ac474ff07c81f22b13cbfa56c9cfe8583fd01e59b45bb))
(k 8 15 0x619f6a18a41d1f589c5a964a40045c1778ba7d80597cda77600ac8bafc875de809cbf21d69d17bdc30860ff949f58ec982b8ba18a42c949f582930e89397987f845bb0b43e6b20fa984bd49d0fe827a63a309f792e1930b887f613ed16ec21b0b88fbc6107a88c995a003a63a0085ab87143179abcfeee468979c4173fb0713fb379d019970966e2e7f63fa0445c6145868a74c6c1aa2859a7aa2a19c42f4bd47d41d450de5df))
(br 89
(k 8 13 0x3e207f667d73ef07f61e970f8eef8468f884d7d407ae39cbbe638f88f582bcf693d4e5276704c4e3fa1bc7ac5fe07ab24c38e130f0f117609a2afa9ca31c641ea3e23d63a0680f5c70f102e0f1192343e41686047941f88cc68186397a9fd8997984b9ca1f20b430f105f70d1f7c59ca7287c82d0f7c1b05cfec4f5e444a92aa94507aafa831cbfd5cc724d14fed7d402b087f609dda294f1a04e3430e3b88fa878d788d04c7d4bd4113884cbea1ea5e60722f2a1b2b81b070e4aea9439c45cfec8de5d733)
(br 93
(br 59
(k 7 10 0x13a1de134b42d05a4e13931767d70649e20f8b0c6b0f5af03fca44e86c3bc9d71d74fb0565701374648d234b53c4568cf524e638e22e9f5e15a4fb707f9f7b1ca437a181989cde2ecf5a0a46d3f5c7ac1f12d4191f683a8cc713d5d6a3d71a31d9cb7dd0ff0ae2e01057111f103e50c643d40992f2ace71d72f3)
(k 7 12 0x179eb9ac6b1eb09e21e616b6fbac3011b7dd4fb290b50eb0474ca5863d62a55cad2a55c052f3cfa76bba5488d018a6279d021e65e61fe30d3ec5fe618f5805c7ad8774bdc34f101f78bb0ef9862ff071618bb086f5fb8ddf4fb0fec5aeeb0c3cde3d75e61b7c0fbedd17ba3d65203ef65df30c7acb91ef6708d43571fd82e006d6743fba94fb03d70c3c9d71d733))
(br 101
(br 67
(k 8 11 0x5e8fec7cc0141f2ef3ed2f5610861f31300c1f36519d3c28c7cd1777d2bf71ac305c308b8ff8c92ef204a43cce21fe06c0798b97f8f8ce5a8029f2a30e93fb61171301e6320e8bfc26c28d1f2f52d40180a7c82b370a5bd68c6d09bcebde15e543ac7c2f0045f76711843cc5c3fcbcc2ed16f417228f8031f03f6a61172f507de2e05e9c0d8f99f783be6c5a8778b5110ff0116ace15c3e6f2bd0ef01ff6a1b1f8dd3005ea6ed9c7ccfece507f922bd1f711eb)
(br 75
(br 41
(k 7 11 0x42c2b9bd47c41f3eb05d8cdb9480cb323e2d864c5c1f30142e860f98f880ee4d30422e148f87982edd3004911714908f9d480bd48fb4a90f1430fac4d0b866a40cbb0445d8597eb798231a520fac0bce7907d6ffe37d313b5)
(k 7 12 0x4fb03e372013612ef0eb013612ef2ec7cf9c1f31d17002bff8bff9c4ed64c2957997611b702c56b78baa429b5c908b174697787cc193cf6a5fa03cc66dc118d29930f12a473d4aff85d948b83efd338d48008894dadb816a90e27d6148f987947c8ff83ffce1fdbd1beb45c795881d601e99f5dac987da0308dbb1f31f1b91eb))
(k 8 12 0x3bcde3de099798361a7826f37430fb41f1b90191f52f507c474b434b56b1eb05e8f58f878bd698f5b78930f0452d4997787cf4c5a81f31b5ae997a80f170c83e19370f52f3047ba4cdcbd4499b87a878788980ff28f580ef09986de3de06f041de56b78f5878130f508a3e0f8b784c7bc0de087f6de538f8f5e98e8168985a7da8601eade7da6983d43da265e604d0c6122e48b515e04425a8da1968f783e6b706f1b432d1ebe991)))
(k 6 9 0x14e1e09c3ac7100e981de1e3a2340f5116f03bc07ab284d0f88f9ddb78e80f9c8b783d4bd1fd9ce916f8dc731c1de06c65ae2b9fd89a2bbd6f7133)))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, false), (125, false), (110, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300014000000000000000000000000000, 0x204200a022080010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, true), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa2000300000008000000000000000000000000, 0x40808808880080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, false), (152, false), (117, false), (157, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x2022000300080000000000000000000000000000, 0x800140400008210080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, false), (112, false), (142, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22400300080000000000000000000000000000, 0x800040000008010080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, true), (135, true), (162, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400a0008300010000000000000000000000000000, 0x2042002002080010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, true), (181, false), (193, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000000000a0000300000090000000000000000000000000, 0x2000002042002002080002002002002000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2.result

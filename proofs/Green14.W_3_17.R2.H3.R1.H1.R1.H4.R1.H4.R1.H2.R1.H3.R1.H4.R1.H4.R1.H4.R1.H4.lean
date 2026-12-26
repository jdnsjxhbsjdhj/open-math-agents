import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 44243 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4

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
def choices : Nat := 0x844520f15893fdd0050900c390200c1a0816020603c0b7f3e812ee88c35ed0b82c05e0077c064400e7cbc9f8260a045e87c7640dc50972055eae5078b9cc71099bc44247dbddfa0d448683a3479ba9bce00bba5deb86a0a9b828768d8802c6c3c5ace316b5c643812bac424463340f66e1187ccea163b444eda1836c5ec064309988c1d39c62d227b399a5f241755a296e9090e8d1bacd721b2cb7c723334afd9488363857ad9230ed3ad55f1d4ca7455990d08564b0c7a5659291063f4318094cb30954c6544e1499e41260ac7cbc4526cbc9f6216c96721aac130d324ad9745826a689c453331520c1381e5447d47ad528763c15c789e29970a07a4210d62ac51aec8e7e571a968a53129cb4b757a5ca2a8492811ca6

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
theorem closed0 : ClosedState 279 (0x22000300800000000000000000000000000000, 0x400000080802aa080000000000000000000000) :=
  (br 95
(br 131
(br 102
(k 8 16 0x86b9358769ab584c3ea78886660ebe01c641fe1629da60b6aa3ede6b5f0258f77d1f49e2be0b61fafa660f6a04a33ba5f00985e1330982207987fac8e80ffdd1bae40c88b58b505603a521afc81f47bf0b753c4aade2940ccd720ca6a322b02445ad7c10e38d92109815e08684684b43546e43b21feb2065540f30ff0b4114a0607c1207660129e23a12be807bad8fa18de43088128894be9981fe2e0e1424a86011c81d33a51ac642d6581b420b09414d)
(br 106
(br 142
(k 8 12 0x56260a2d8082aaded8ce7a0ceb7b6339ed48b22ded85fe7a5e6678373e604c6c3f45289b2afcc083997c619d87b8d80a12d2958985fe29929e82b01044140b3b6ffab612aa0f86792958284a0fd8d81e574a0104586069584c0b781e928f817f3f547c3602152288feea8f86e940d92844141a47fcac2c99c7fd825fe1046759730f08849982b0d03f9f86007999ace796f6c2ff3d0117)
(k 7 11 0x19066b967051c82c8f99ae40fd447740face3f0e0a32a671fb30171905df46c1c94f4a403e7805677104c6a1c87d29070f73740f30097f894f46c0be56023ad15748d07b80b72725fe0e5cc3c242062c3cc6f1cc114bece61ef16ce1e01cf4eb25404f076caace7aa221881672fb708d437f0af817673d8b251fc3))
(k 7 10 0x1ecf435a0da8035f1ceb606b371f30d7b3ceb6be03e6d66e6af79e1ab0c058484c21618069c0c01979871c329c0d7e60408bd9c407d0c1f0c528992a1fa0084c0584c6aa81b78478392807bbb59d2a7b860270c6d010317b3)))
(br 155
(br 121
(k 7 12 0x663e3a012ba3a0044be57674247634540bd9804dfcc6f6c87b8f8256c890798360e57c7dbe74770c135997245878441c00879855896d81c84c7bf082fa087e81f74470c130098f998290818ceccc33790529a083043f4eca41d8cc2e523e0d82e3e6d79072500266b9036de2885108ed8bfac70db797e8a231888ffbf88522e0882cce14e22f2096fb9071557)
(br 81
(k 7 10 0x71150e1578db1143ce00f42110150da1e7bdcf17a2f660886f6707f8ab640ffe1577b0721f3855c017c71f3e1253d2900e2b8fd8821c5d731b8a736727cc3fa07fab80f9f097f81f3e1253d1ce174861c24011b8d6f151d)
(br 151
(k 7 13 0x13a4fb14cbe50217b316312950de8189d917c51348427f78767731d02e90a08496a428b2de671d050e4a40933effdde0ecf9810848e83a06c76fc67cc305cc747f5bc0ff43fa3adf0233effdde18efc5de6fd6f740810b98e8fe9981da704212ba53974a72ea7dcf98cf67a9b91535384b1d900f6a7b0bf090295a0d0ab99e33c7cc2fe7f3d09820362ba1dd85b5bd)
(br 51
(k 7 12 0x16207455bd55731200763df0d3d4468eeec28b624b10b14f9df8d98823b0211b0a4787f8eb782b58836a23d1d335f02b8a87f8eacd797a2897b3e62f92c556cc639721082ac4b5040702ac5ed5c0df022b1a570d4aeb261954085050f0ade335f1d69)
(k 7 11 0x1eb3ac40490888212ce78529f308429d12f5ff4be6cc116182911351e8ec081d87024252f444a41c15aba081d8701121b5095dde147f8e8a9055408e788207f4d47cc420f614375fde547bc31a3b02de044b14bed6c7634aebd0e1257f73d17)))))
(br 187
(br 83
(k 7 14 0x6192a061e40cfe07cf2067f6f551fc0604c0cfe212f91fc79031fcc3032f97fd1fc0a9a90b289b03006f6fe7ee3f80c436f71fc065f23f8f2063f986065f2ffa3f82a42cadf0202cf57a5281af2062f66016bebd0342d8f9859abde782190da8218583879351e50c85ec109fa836edbc86879670b4157)
(br 67
(k 7 11 0x106757a6184a9fa9ea28950d5e7845ead8d5cc342100e04070138179036f4db32944158962ce8a00d97a8ab3d08416d790d19c18f843cc1511db0a20a879ed8b63d3cb3cfe8796723dc1b7070cbf40f35ffdb4f70f2228516e857c08ce96c21bf880f720fd796f4d57)
(br 75
(k 7 11 0x3c97a323ee5e99abd7e6d12467b3086d4d41b3483d948559cd433bc818e8717b03fd0e588f98867b0a63e629b3ac454d4092c62a7658bc818e85801aa8790381b30f419bc818027b63e1e6478b39989d1f6fc31d4d)
(k 7 14 0x6faf3f506deda96b9e05fd03dff56cbed9c24ad84c1e56d9c2c113c8d35f60887ecb608bc87d9843dc0c19bc82200e492f97908af895e0c9e755fdc03bcb48a89504d9cbedb7871a0581379671040b33cf9df8826ca208e33e6089a47f49d38b2b789a0b330275241b935022b1015818721ec6542c854d3d1d))))
(br 211
(br 75
(k 8 11 0x2041081a0892055bcb5ec1a8f9e78b11f300ad2544557e14742348d026a22ffb11f31ed0e0139e23e71ace3a2a1661806a21becc030be666fc31d0f4d0bdb32cc2b6b17d9e06bd550a37adab65e9b60acdc923e79e0242b7e02545940adf8a2cade1fefc0f99b9daceca0aefd7e2099fd95be041549b33500f1f30914cac304aa3299ae42454014ba2ace1bc7cd64acd42b024f22b51031d0d)
(k 7 12 0x2f401c684cfe00e343c81899fdbd5414c1207367f00c8d3f97c813031fc13032f97fd04cfecabf23f986be5e92a065f25e8fe098197cbfe8267f656f8109a9d8d5e8bd98113f51e43406afda8255549508b78192ad6bebd36cce2e8f99abde7807cc871c3567034b5043f506da8153c82a790d0b02d7935217b57))
(k 7 15 0x2f406019fcaf136bdc7f53ea8ff97a036d1e67cc7f1e40c7f1e40d3ec7f1e40dff4be4030fd2f4060187e8062f484fe268197cbfe80ad3909fc4d034fb6f5500cbd6f044115f95f1e4031080454033f72f495156f2f90f20736018f20d484fe0d4849a062a5f21e40e6dff6040fd454f479035e8bd98951a97ada117bcf0169a90c841682b501c2d217b57)))))
(br 85
(br 104
(br 83
(br 98
(k 5 8 0x131494c9d14f6cc4db1fc06269e053a20362ab29b9e0694d6c58808641a539d8d)
(br 143
(k 5 6 0x7f1493c21308a41384835092b0d0303e0a07eb49c9d0123cad0d1931)
(br 71
(k 6 10 0x3104f4f3ad164442ff11e7de09e2633ba1a17fccf095808a655a9e613d3cde4310f2aa064f3b13082563d98ce969aa159e44ca79dc3)
(k 7 12 0xcf09a9f2261344d3c276246c4e8db1c7fc08af8ace4c45b0988dab9dc30260627435fc5f86b0c048681838b658ce8e600de494e100c429f22dc381b071a8c676b4340c4649401cc464441300d6d3a2a9a018326214e1d1b7aa813031a21afe1fc0c2da77549b1b313f708416f3ee345b9b0f33ea137549b3fee8a7c8981801bd93c35fc4e8d88f9d35316f81))))
(br 75
(br 143
(k 5 8 0x2988423ca68340c0ac041d0591e1a32620780747fcac24340eb40500e94037925)
(br 193
(br 53
(k 7 12 0x39c34ac26818c2ab07c1f6f91f9540f9c0383e47865faf2274123a688f2021627418b798e95868a81a07e0a560ac343cc40092b6fd0d0f22de40c8d409248d0247ef0229a4858ad68c3210380faa2c7f0c323a01c64f2160560a625281868f29a4a0240c01f7f5a6232c3a3)
(br 23
(k 7 12 0x9a1ea319310acf206c3019134d0583a0cd186a988ca6801150b83550743fc988f66c07bd58f66a23426069f2bf21681acd86a763a1a18a68625314c425a1acdd582a094559c032f70b838102cab05c189d5305c6806c9f6831d53ab3d0ec16076a63a9f601f53d50d8ea7c988b82a013562a160d49)
(br 43
(k 7 12 0x10ea30430206ebf45eac2b056069f2a3000d3d63fc7ede5460dbed591634958391307c870c8f4483248614dd7e8b9874605d5e6158ff8940c621a3c8bf4be10b085630d9456f2d2a330cc72b7d231d025790307cb25b314d)
(k 7 15 0x929ee8f105f91e4940c2b310d00949150b7fb015b7e86a8c05bc96c940c623d3f7074298e9886d158e96a3cb789dca7520601a623273b570e8c27c8fde0428c64c47903834d0032f97b9686a5f0621a17e47f3897bd7e842be5a0d5bc4bf3706189fbc087ee4d937b63126e347b5fa2e03e4b8604adfa3ea29d78aa4d595a2ff02ab28c8acc4340121a56066a9366179c369234f3))))
(k 7 16 0xfa305818c095809af0c431812b150d30c036b5543c092a8121a2a0d6a412b78e95b7e80d36c9feffa3a4f90542c0a8582a1ab08f24a1aff60593e40186aa89a0a85c19798610f29ea1e40fbf3c4a4192ff01c761917d849a4a24a8c0cc1a69683a0e2ca38d38c98812061a9e61182e238b07438e880069ea9e75fa5f9b308ed58611d2300d34a4056bec24672188f206150d8599)))
(br 67
(br 143
(k 5 9 0x20c78a49e134140cd6c79883c8130bad1f04a684e012100bad090d03)
(br 125
(k 6 8 0x341e25095fdc279958940ae88840a8486d6a889e01868161c89e88064332087bc462b5442c790d27)
(br 71
(k 8 12 0x1ea891622aa8644406316ab621ce57160053de5440a5563dc311497e88be80695899c53a779e8f23e95a7989fe229e8692b4f31101edfa03e2c3d2b5167ad23c5602888068f06bc8262fb05b383cb0b8644791c4f25f61585226b7d89b8ef3c2270a0ca2f7191069fec3223dce879a51e49d112913c6232269e7322ff810e1a8bc8440d04c16ca0697fc4eaff97d8269d4f331026af5ff03ad079adef086bc11a33d27)
(br 188
(br 53
(k 6 7 0xc06d8ce803794d0429d0d02aa20188a6d684268886ac1a18a6938224ef080c88957c31ee453da3)
(br 62
(k 7 11 0x27d44d914e84d7928d0a224faaa4b6ceb14ff06a425b1521a38d1808bc818c5344c2feafca458635104c6753cc030424e10b4d59146881806421a0c54c422b40c4d340180b162346b251a74279d184ea36ff28d621093c4d59e80a0330801bc89a3316085e4324a17e56c12bf97b8aa883081899c49c61b10d1008ad68af250029e035503fa2011579670b)
(k 6 9 0x1edfc3d2c675c40dce82cc42dceaf8fe51b8871770663d3a626a13aff1a9f209e22b17114622273127c80752108b7524d9b3f7)))
(br 197
(k 7 12 0x7b469f228c1aa2110621b633a2fe96d3a9a308d4db4f10c29e2221ed3e47135670fdc46b7fed93fc0c40eef15df389b10b042a628a28b19d032e1998b00732f218862fe62cb3ac6b4340666419114f311f2260c53ce778534277847aa20a4143223460b2094d578883f789b10d100d68a88a5792bcb385c180d9d2680c676c434114dad07aa20f514071911a36f)
(k 8 10 0x108ff868a5393f894569e0847fc68d5914e70c1e878419d2d5627b4e4784f4a3e6214c429e6022769fe15a798989a26a7fad94610d59e84ea50278c2c0c1cc68e21c89a78069589af226060589e33a0095a4fc6134444e0442eb4e4c49d2282127ab0627ee1617bd19e855a7993fd6c9f50f29e69f226208363d8ff8e4c6749d3444a9d45518291ec7fc1c42108435e4e08823c245a3ab3d6f0fd))))))
(br 131
(k 8 13 0x1b310189d04a88311b0493f097a9860072531190170d47ac016324a6205a799cc90074a192551ad15a320017596595c53c0600c4c115903e9e35712f38b0cf5a0c888710320a269e5e6064191131e15503e594ec5e191861452b41d11ef6624f25190525345672b4065bf5774188c38653010497f98602855290719255100e521fa8bfc4a0a20e3c47ea036520e4a32223845faa20e21fa171b2904a0a321a63e0f9483e09031d53273d)
(br 155
(br 71
(k 7 12 0x58c58575a9fa308c2dfa30a7e8ff96211553102d3c2ff078c3af273d01d3b9d1e44c4e98839134f2fb1542e3fc618acf2a2110226237444a6c43907a725ee1e988a5864fc20c56427b097e39359107d434784b247b88784fdd7095c598661ac9c4562227bc898132905355310444f860449ca4741383ca6c40e4ec6d9b5fd4f3d85)
(k 7 9 0x3d8033a1a0be16180de10e21a0b1c21b06aa158365ea28ac62c28858561b5a2e62288729a1c8685e6289fb85117e10b4f00b8ea8cd8e45305c930b5607bab25511064b620b938152ff2bca20eb3ac49415273f70b3d))
(br 43
(k 7 10 0x48b81a06f097a81af209e62f379c90018e89964122214bce1918391d0849b0a5bc53810ce5953171dd50216132c3ea2d97c816fd5531d042c3a3561963ea0870ebc06d67241c8d996a787aa3a30d847229d1233d)
(br 27
(k 8 11 0x133a097bc2c094d0549d250d01a1287ec180a8589a7604068a8bd689a0b04c2e06c3790de3a290743787ec19c858ce8192fc18eb7ea836a8895966883dc7c87b8eea8535edf560e95e52368940c0e80c3f60c2be24741092b7c0827db7fac801af89170b3d06af217f64401d69c4f2269d5f0022979c3019cb064bfc0753d94075bde00c740b0110d78298fb989a20647dc763d429c90e4f253c3d53d23)
(k 7 10 0xc36d987aa058169e0698d6836d46ac1a0b0302d3de44606d1b1d10cd83a108766cc30655ec38f70323a21256fd50daa64d986bcc9658bf410e1acea918251d074bfe520b90e3a1457c564af5ff0303a17af150b3d))))))))
(br 106
(br 75
(br 203
(k 8 11 0x1f3c5c00e4adfe2e164e8095d3f8b8687203d0a461ee248c285235fc301b2dcd836090d8309e33615b0bd8790d04abec22606895061e4121bb62e06109ed3a02a382b2387b074f39d230838f9064ec2ab223d748fa587208b9890a0f164563207b0c56122e4bf475ac8062702388e2aa230e6e47947051fd7e0363ed940692522e73c090cad2c6b1014bace160c86c85090d1535)
(br 143
(k 5 8 0xac0a015bdd7e326207f83c090d0302b03a50283b8f8a40c5e6eb7925)
(br 133
(k 6 10 0x1f511503ea2a4a1e8c41b157d035690ba6b720fa74f22e1de4a69db1a4ad34f7b7aa8a85906b901c5c091486784ae8a9a8c4342b03e0f317d23)
(br 193
(br 131
(k 5 10 0x1f5fb87ecc61cd6879ce0d0179ddb0df3abe1e3262009cde736cbf5a1e06c3)
(br 211
(k 7 12 0x5c1602c5d940bbfa9583902efea3ef20e20a1a5607f3c3fdb781f048b82f709636ff0b012ba1a2a6a007092b0d0f635830b82306ac84617e74f30941a4d739b62b59857905c09158680b9db7f858a8183e0288cacc40a848173b3c93e64a3e27982fd798523c3)
(k 8 12 0x28681e3d2902c1a2a11e182a1b159882aeb6181fc30a9e7bc1561864f3aa619e47915af1e40c8ab7862579242a6adfe1600e62327907ecf3c22fd4d032620aa940c349407a798061e494af1fedb7dedfe06a763e05e342ef78da1fe6a12de2a162943c296043c0d346fd00a56622481f1625024ac0c0daa7b62e14c5cc404af98ef0902453cdbf102cedbfc5d14cbcc0357b8cb9a4090306495f3096f35053357fb05d3ccb9012a62edfe2d44d3635294db09176f8d150dad)))
(k 6 9 0x7d183b0ed54542c05cc4025a53dcd4ac0946ebc174d6e42e562a1a0f4a5862a878d2250ed540075e364a310d1502e621d9a853178d2b6fd)))))
(br 131
(br 87
(k 8 12 0x173b02987fc18f9b0817b87fb6e0e6c0363e6bf179c1cd83e622d5b0a7987219032aa7ea2ff01c0a0281c6494446e83e4b861bfc234f7179eea2b3852064143f0a2a605e0f2ca47cec1702cd801a7b91826598104a320ac24e00719510644494cb0445f8f96f71bfccc128fd7938039c464050c889280a088a2af4fd1f27032148892819438f814264f5e3c208d688302ebe2075a14c04125fe11450bfc4a15414443929996524e21c0e620281b2507291904ae10281c26361fc3dd6f)
(br 71
(k 6 9 0xc338898df3a0526ae227a0c6f7113055316f9de100527b887b875b2b88a5ad09d8c0d862601b075f3103f066f1c9870e753cc0922c3c320786614027c30b16222759)
(k 7 14 0x275b6990b7b6a20c85bdb519f71bc6a3798f58de02e1fb6b627993ade635a2740cc7fd6af84a4e275bc4f065fcc9417cc674195b8b111867113022d4596debe13929888d6f1ce1cef0840818533b0383ead04c38bad8062040cece2262b40a5838b0f6f51138398b11319ddb1144e064d26d87c588ace283e1bc7dc41c8f8982b7841ca78a79a889e74c417a853a5ad1303e7)))
(br 155
(br 59
(br 92
(k 6 11 0x18637c3906742606b3c2900d6f872b034567415a2c15ad0d13e10cf27aa6cfd6bc154d015518b0d5907c3c9297997e1747ebc542c0af788b852309c1092815af27e10b3d)
(k 7 15 0x7eb5e5f60fd4440fd676bf84ab08e74265f6579342b0d02d97c8073c5c3314c5e74265f61bca63789c367427c2045c28b171c200b7f8bd7858ac68520a8b8535e1381e52461280b93d78a859e83f87ca216b63d08c4d3c1357c6f1343f40fd4f1831040e2723011938fa999ce8564101faa63e0598d6353151731))
(br 87
(k 7 11 0x1093cdb782e09dbc8339afab0225fe07e5bd621e0a6bc9c8c1e4af1f3ef250424ade559545f1af02a4ade2217f82e4b620ff5e2a4e1613c660393b0604f3a52b22e1603c4e62079485317c3233f70d429170a6660edfc40fb0c09a8a62f56038271f3530c2729132385)
(k 7 12 0x341b4f328827e10b2a6058d87cc6b40a98b0d56384541cce98a6800f9fed5d7b7ff08a9066f310b1100d130b22e0699cef08150f2a27ee1605f08155b0542c5c390682c4d3c05ad8150b1706c173a63ce0e3c316790885909c2806c297dc784ac2a8585e6269e0441cf0af8e16f2b9d3108ff8b089585f6e19dc323)))
(br 163
(br 59
(br 87
(k 7 10 0x14ca2108150f960f82a360f8554f543916586bc56b78423789d781f592761c0f818598f5291e70c4f548c133fc8946ff0b84c0c0c797de2c896bc7c0a5201f6fefad1b734008b91b035e2a1618877b275429c1928f814a4059177faf0b154d)
(br 159
(k 5 7 0xf8d8be0344d941f254f026be578be4224a06558b91323c3)
(k 8 12 0xd6c151708c4c8d0527f353319d04a9a014943415590542c0313c9d314d094376c04d28159d5313a4e9fad79340a8d996521b1f62fcc35100ce29d251b052e26184e5d7d8590361805d8c6c0b09af155f3e12f508c70e18542ce189de115ab2748ebcc305faa670d58aea85106a634ef0d79288d5b298da2db791b575e2a162216c0c04c340d7fc2c8b2ca621181e483e385341a6207c2cb6064a08d1753af268a6007846c3403298033b1f08d1703af0b15ad)))
(br 43
(k 7 11 0x54db04a1bc25ea79cf0540497a9e76d6c1e57c344c0d6bc443fc790e279135f02fb112c972f2278646043366a148b853351645f5429998597f110fdf0210a39a8a637c182fb0faa9ac8bd58fe20507cbfec3810bfa29ac8f8b829afc87c0c37e49485281c313231c6621514c2313294d3d)
(br 27
(k 8 13 0x18757aa018580d2f304b5e0d3104a1a0b03ad05418c97bc2c02462a2cb290aa69960c806364a1a6a83e4a0b81bc84a310340c9d01b9e0b1715ade7026f203b41d68189af89d44d7972f386464485e61617da0eac1aaca1c1798beca44c8c89016675613dc4c8cbdc05c480b3f555c18429b2ad4c0aa88535e16b22e02adeebf61c183587af067068706b0faaafab05229e18991853658631faf2510f5eda190b6f3d)
(k 6 10 0x1ee311e43ced8b805edbc8790b174f01b5a63ce232bc9b4d20c6602abfab22e16030a7a82e247e0d0e18502521759233d))))
(br 187
(br 96
(k 6 10 0x17067a07e0441a9bf886cc441c08822e6a22851150b1163c444c30311f53a535421f7859346402c0b1fb311908d5d29d68ab0d44c3054bea3222de06afea507a8a1f8f2947)
(br 90
(k 6 9 0x2e4d4354f10f2060f34b5e9e569e4adbf11d3fcb1e1350d2a41e60c0d3c4338e2de0de1fe7b070220dc8792947350b)
(k 8 12 0x70d033b1062ad7cbedb606b614eac14dbcc356667a0071a2961cc49e760cb6c113187eb5a2a1fd3de42c830299fcc54be634bec4f1bfe342c7f0f80d0cc2dff40c0d05eedfe3f50b8ddb5b17453030b6a20e11d34468f99bc2c16dbed4c357067a2e2047c03077b62b9e14c54820c8560c31c1a1dc407cc6038320b7fac5e42c9b2ac14c3fca428b7fac4542e0c17f5bc8e3e21873d35)))
(br 167
(k 7 13 0x6485c171adc8a75e0039ede2e73d9d34045a6bc33a2cf22345c04b799a9fab48d20dfc35ebdfce1a835efdb0f46ade1fea21606a12158988def007354c5f13cec678bc686acd0079e133b07eb9e138ddb0a73a0ac073c235bf57c4f8400c5c6a1216dea204e3429c7a85a642b02bcf09edf78260b6fd516705f15ff37e807db9f92bb10d)
(k 7 10 0x1c879181edb1a564fd4238c8b287090a2e20a1a1e8163d1703d4a2667861591eb3cd40d132b4f044419e8781764ed8419d5f1eb280d01aa2de670f8b05c7a06754fd40e51b0e479d2308e320102869598815b3801872ce78beb61a0141fe3c879e9a83cc5ed8ac533d1708db60a2163ef207c72460b0503453bf36d8a60b1fa51303)))))))
(br 108
(br 94
(br 83
(k 7 13 0xbf6e74f31daaa9fe0389e2ed09dbad157c2f21ad7d1a357301aaa268e41a9e1c9acfa8468aa6807ab00e4a9a5207e8692b113901b0183aa83597cf69b46dafdb1c0709e032fe8d8d427b556b42342454ed3cb6c279f6d09ccada435bc09e643daab6b09e7b71a3b45c7f554f9b)
(k 7 13 0x39c3dc1fc379d3c0b06b343500de7794f6d08f0856a889d8606a7f389a0d5c47ee1a05d3c2e85f4031724a1ab69726d124d5a6ac05dbdf41bff6c176f7d01b07b155ad040ae8fb81cac12d217d55ac54aa9bc0c2ea49a8680b8ac680c1f4a46f1549350b73))
(br 100
(k 7 13 0x21086acd601a2b52071560d170380886340a9c5090d5d4f0fd556532a4549bc6843c6d6826e6039baf8264704c02702a2e6de475f04d1a6e3f62676c3783af85b8702fbdb1723d49baa868183ee2806744d3b01daf9a3ed8d355206cdcfa033601c3f75601c946e110fda68c8020065f26f1de282a01d52b0d31)
(br 92
(k 7 11 0x60e4353c39908fa1acff4217d2e42f5b8a0032b515886b9ac82b04ec6d6720581898133901206390d37d10dbe1378b30a2200c540abe80601ed80367138ad6ace28031e6bc5e62609eedb9923b7f8bcd65cc00676b22a164ec2f8fde282e33ab0a5bf84e129821099f504212de0186242a93bdb374d)
(br 98
(k 8 13 0x1c0dd101a6e9a0683ec786ed84eb861c941f7064227d59153153dc01a6442019d9b9f76d34c4054040d8a83e28150b0362a1ae601802871b829034fb1f10071c3703554031fb055f46f4400e4a5f200e5f201157dc501aaa08ed8006b4346c120be4ffc64031fb0644454dd36340d02c0a8086be80240435f79c4d027b6008a8584d7d129480205405f437140022a7712a69482a07c55346401059ad2668454018e33b01addb550d374f)
(k 6 10 0x31c357dcc1bbf9ac1f7314152c8ccde343901f7251f290cc1aba07ddbe9e1cc5341c5ad7c7d17dcd8a3843f7560d378dd1)))))
(br 100
(k 7 10 0xe09cfc044ee28072d00e5ab756a3002518b356438a16eacb6370c29ad9745314cb505ac4117586426a17403cb177aceb148ba323eb600c6e4406ae83686818d84182a680519a31f134f)
(br 98
(br 112
(k 8 11 0x550078a2a01343461e497163c79138008a9dbebf84d68bf84ea359249e8bf06ae81a060a4dcba3e81ac337018f0019de2858ba22e8c7d0b01290bb46323e02c1afa0ec2c520d36c0115b9c501bb66efeb601b4a060a4c451b0837590d5d8f28d1e3e03432ba134dcbf27290463208cdca63dfc4c51068520d250b1290ce88349c15805d88f94c781629d11741b010d7d01208ddc6402008fb584a67065196f0a68775331e148324a0f46584090d5da371)
(k 6 9 0x6d808531e1847c91837b1942302b0606a4b9bd80fb5908196ba30663d04d414c7802c4636fa520e518a3ab293090616f609ca43311cd81394ce85851afe9988b8e1361d13d))
(k 0 0 0x0))))))
(br 87
(br 106
(br 163
(br 43
(br 61
(k 7 12 0x2d40c9db0d64199a857c719829533c853294315c86d60c109985c3fd0aea2cb92328bef0d647c0ec3dcd41099ab8283f001af6fd3554ca4cc06d65842de68d5cdef1ab8601335447d54c5c544393ed4c610022916c0c5d4ed4029084672290b62e1841f56dc323533bb3)
(br 69
(k 7 10 0xa45d02360a9082207e2f3607f0c2ac2a214b0c290a45c55bc3c41f56181db78b8a86fb36183fcd1e70e04c33343f6f14d44545c3c75409c08297fd0223eff2109fe864652f885544cc0abf8ba685fe073aa30afb8f8031f2119baa362bccd5308fb289e481455f65f37f93b1f26c29b788a6bfa7766102c235586bc46cf2af321c81611f13c323)
(k 7 10 0x9b0545e65721e6ccc1d91cd40567f41f0db7d787ea32dbc3c756cc468a829b78cb6f0f1d5b3171663ca044f0c09a7993dd7fc8d9c26a1ccc078ea936d4830bf306a26f02fea8c1b09bf54470796f15f92fea8827c87ec191cbed34392b83929afc851611f0313cc6fc92907c5279c323135f)))
(br 73
(k 6 10 0x1db78b30b470a64a01b836ff2fd51a309a360fe6c84409462faaa6179859fb86581994bff6630d468c2b80d869ea9fd052c3b3532cc2cfdc8c3797983c4460b08f640da88531f25a37d)
(br 61
(br 27
(k 7 11 0x2b8be1605a380b873306187bd99d95c20ca5863e06d87c33bb3532300bb383052ae0b3315c76465ee02ab31b292d4290a97d817db6865656676a604d591f5994826aca7db15122a162e2f861af990c459a6602c5ced3305caf08b34ce0c54433d8285fd119d8215fb501f53290599c381621c16779a0430f6a07b0cec0b8911033121a8430e108fc82987013b23b36f)
(k 7 12 0x16676618335f16188b78ca6a844a411044538187c3dd0526f0ed7e1c29818a6ccbf421438765ee17b8d5fc402366de7620e74ce045764532c8766f15c2994996dd57430ae7e430602e77aab23e10e3e41ee21051840478c0c0fa890c0252a767460033a66b52c823291aad4cd14c2f35294a1881531c9088e0c0b0cd85647c389a8299a02c0153178d10e16532115c5))
(br 79
(k 6 11 0x6f0284e8c1336754198fa268cd93675546a2193658432d1b7af8e1d50a4326ab7d1ac813250763e350b94952891d84c0c56e680f9de6a8809e681d798e8917150b)
(k 8 11 0xb21f5066e4a7aacea918004eecf643dd98670e7ee0193c020b2de23ee7b27c7bb57842c44f0bbc2248f85b2de0551e621e3ddb487253f702afa2bf4c44b323e10b3f50149b0898ea3db017b73fa5f830ec0be385721298fb9fb84617e159224c54485809ad8770fb71e20133b2b8fb81e2c29ea0982b0616bf1fe224b26617066615f02f8a184ccfdd67341328826c23844e2416184aeca6a94b0d648c236c857289094cfdc236c8a67ee5ee17db4f74d)))))
(br 131
(br 79
(k 7 11 0x5ee6617ab022c1abd58660cb0afa7982bd6ed82c9da0e0417bed99b7f810e0eac94176fb165f456a1eda798798170f30c386aa30e2c290f94c95f59c8903edd8933114290a59c1c2930d0d645c0f879864d5374959414cc4cd030f3ad5f6f)
(br 187
(k 7 11 0xc88851830f30cc14b063ea621b56f5f03cc198904414d0c533b1f0f3db4d1f40f11901719db3eb7f8a20501c6444612b94aa61e60c93eedf60fbe84f19116fab0140fc5c7f0c0fe1aa842148d87c29537d67)
(k 7 12 0xc30f3ab3393f55a05ebb61e7aa01991eedff165356226ab380be18676caa00c461e75a0c95444fd774288d8512ab39588a01b2b6f5f011b0a7988ade3756a2145141b2a95b380830dbfead44ce21cac571100d8756676f090810e46f0df41c8721ce0e18d9861230d9cac8c8b110f32ff)))
(br 155
(br 201
(k 8 12 0x23b23f70238605e61e261a2eac2b97980e1f3b591129850242a5fe1457c14c080e8151850a4de06c3ec2298167018f3f44455bc29b133858896f58814bfbb3c28ce58859fb9fa83e15c1622511503fc20f9ff843071b2915c3ff0860e3652be25283e2a10c7ca5fdeac941fba2c7c34c947c171b1509461ab46c122afee0fe2adf820486d440901c0ff50c1c7ca430d5429170705386515d15110ff)
(k 8 12 0x22454356f670156f256c9060a9982a2f0a4183792abc7842507981e63047c943f4bf42ff1281e6dfa2a6630c956607184a62a2fdf5617f822c3c44614c33fbd59161497eb38790a07997f8fa85ffde46144aa2a670408798487bc107b6f1f36cf78d8a97f83e0be98111f5511ee225218d44bea552245c543fc057055a3e61bcce3ea44833b11f30cdbe3dcfdc37d580fb8f9aadbfc3f50f982f57621555ac11f30ceadbe3dc108f9aac1e60cf0419e0d5b78de0a60c7cc17abb1efe1250b))
(br 187
(k 8 14 0xf36f0647cc2c0cf7916ac0dfe1e64705ec47cc2c0cd1e25ee170f30f3360b474ddb01460c5586ac0cd86ad141f73780cb7ac7041f601594da1551228f35e3e601432205bfd622a6756162220cec2eb516a9abe02e66b52905d4c14c5b5f752c1dab0d5c2847850176f856702ace05f0c525f85af0643ea0657c5bec618b829d98b9ded88f0f1aaa2320cc4317293b021831f0a8de618bd9a98212fec3986810849f661b78b8eb7947b36185ab1370636d44db0f33326c1361474d73)
(k 6 9 0x63e61347cc3c26878440157c4440c2798440b0f337c08162e2a1fe02ed9150ff0150f32f8f98b36f3043c59c672f8a561034d0f73)))))
(br 102
(br 121
(k 7 10 0x7987fa388e0f34f70f28edb2fd86d6ff355906b0a55086133323ed81b3107884c0650ccc1d3dc0225eedfe6683ab2518e61430c26a92a1c18c74187eeb22e6b1513f4da03662861fa0a014446a31d3dc8c1e43f48cb46d1a8b2470a264e2d48613ac8f817f8c24e4672260861925a102529191107a3)
(br 100
(br 131
(k 7 9 0xc888fa0ccd71e26f112d1f4de270ff0d66e618641c76a18062619a84de0e1febe0087d01188f818a1c18314333004111f6b37334227097df4212fa813a6618972c9fb0604a3e097d3307ab)
(k 8 12 0x2289c3f5559b9f4087566e21939f40674368f35e45251240b63e46dd73a2da0c664932c431b25ab3705a9265843251b3f506c1996d0819f08d82533a1efab7d070037902a2837c183c6ac941128ad5553f51e42b560789aa7eb5a0436aaf9fa84310f4c7c496dab7906da4b6d582929b84303f4fd75403e87061fa063a68667564e24809070090cfd419f78862483667dfc22180947d7dd530649ef2dab7d21))
(br 94
(br 131
(k 6 9 0x1f84cde59a7b82183e38261febe088225a4fd08c07292788231b0fa187e80c9688b5c486b430d69f67e0893f43f17ec6c9e208c6d0c3f4d712088220e6b07c430783c7ab)
(br 126
(k 7 11 0x8a2336402a28888e2408918d42c05aab6c94b46b27a9565fe125e42a5a08e242ff67047120b2dad08621b6bc87e0a358a929b855e384611a39ae24dc0b118463f2264e0261fade599667ee13b0eac075984cb48c070cfde9105497d)
(k 7 10 0x11223918490a968bfc3f0fc90eb4dc11b6966861be38fc9c152fc90cb31f90549252fa0fcdc493fb68054b4fc08e24b6b4dc2cc8d8e863f2705566497d019d036da0d82c448602d54941184a92da0231b05aac48478e866e02e0c4611a844350e595e365885c48232d1304a360d944b49167497d07)))
(k 7 10 0x7d1faa4270b010028602b5604b56535e0b858dbe8396655138832d7d04e7e6e1f9641c9f9bce86e02ca4865582c6df41d84eb10d5a6e118cc9c3324be88621c6867da0b56c9b0bd69b8c743272cc92fa1618e720337598378917ed64b41f00411d30444a3e6eb3aba34f))))
(br 104
(br 100
(k 6 9 0x6207e5e8bd5b7838c80e0d7b462070d4017d8b0da060374ebf60a2d9f41d448584a302f46061566a3e04eff27e0234c063e2601832d59f808b94609f0cd4a37da72153)
(br 112
(k 7 9 0x7d44827890617d7f3b0b1fc720fec25b5a1fcb4940101e6025204d3f49272fb1e0fb1213713f8131f1fc2c0c099387f6f11d8fa26464939d102608c4b8847b2804099ec8c7c14c41303a3)
(br 94
(br 67
(k 7 11 0x21d39b162eb0b3101c0fbbacc4fc929f604f76f0f991b38231f30b23c3f20394a7d81491b382ebfc4c6db79f55655d7a8dcc05afe8b60c6c44e119b858ff80747988c803afc87e924c3430fa631e7207e924d1030042ae0c79882555072989)
(k 8 12 0x282508f26242573ab1cc9d11c4af403c7d80d9c2f4dd471273ab290dc3f36b449ce439b54d9bd0a377939bca45e938cc48f9803bd10846a313679b09c189fa24fd43b74c2e1ba7d8039b0b88325313f73f0466e263e600cfc379ba8c4d9c05cfc929f61b810f09382e6ea31109df626ac2c08d7ae6398981e2d90848e247cc28d7f4234590c49b2e65f9b4fa26ce0841f95b8908f7d2ff23cc177d2573ab61))
(k 7 15 0x4fb073a21c83898392d0e744390700b7d2d1f49c06242d1d8e31e168866e0b88df41c5ebf8fe7d49013f788086ea3c32f50d9c119b8e34756084dc1e51928424e3e6058715fb2d88816c314be8e25b109196c482db8c0956920846c10d5df8b83e68523730ca1f74180e27edfadbf9d80323023592fc28763e65182cbd232d510fa461e10a5f2074f90725f20723c313d161))))
(k 8 13 0x4edea914806290022b002fa271f21610f1094e60861e23e61be7f4108788f98893ea80785022df8a07ef30aaf2d07e430105985610554c849c02abc5910c5a92c2057bd4c8429077dab07d3310f1d64211304eb3625587351d59480392785f4ab03d185985edc402746ba323ea8c1daff23602a319d3409a6b080abe97f8fea32692801e881fc7011f304d9c9c2d4407c94309380858277fd10fe4a1fd849d3404b56b66f46520f84d461647cc4d8511e7f25ab3719174f))))
(br 112
(k 6 8 0x19eb6f62188663adf3aac5c6795c3cb4d58b5b6a404a32ff663c84a5d008c8bc78da3500c397fb3d1)
(br 94
(br 102
(k 7 9 0xc67e432710d9c10eb49c43792d1240583fd5686033a07925ab16a4855295b016aa066accd0c1c4902549ef1b1aa0600815fe4fc6a0cb640cc7c9c35d58cb184e558cce83687d1c1f3367794321)
(k 8 12 0x16d26ac44e4e72ac94073cb480712d58c8ab11396f03f0ffd90feae6c273c87e039b5e79c24c7c825320d4922f16d1ff086af35616073da73d91e42c1cca472de027cd0e652d2de1e3aa043366147d907f9ee10de42ddfc8cbf98b7da0124e0963ccaa335a21bcb785f384093a39db690f100e05113c83f3f781084028e165a10d6c7e1fc2c2dc48039b3f3f70b712019fb7c08020190a38e605bc829075b17abb3))
(k 4 4 0x98184611d390811237f))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x800000022000300000080000000000000000000000000, 0x8080040000808080000000000000000000000000000) :=
  (br 159
(br 67
(br 120
(br 121
(k 6 10 0x4583a343b97c94469118fb0a2410709afba64053689d030a80a64151931602cb224eb1c038d2b83d0fb13a66b37a121a86c350f7d7)
(br 101
(k 6 11 0x261eec35e4c85e95a65ddbd407628f88ee78e0a434062657fc3343dd84071742719471c3c018566407bd0908a62144fddfdc22c3e0a62032f70c66205606c60d131fbb1)
(br 96
(k 7 10 0x58bac59167ac07dacdeb48596f01f1b5f5579a627640183869bd0042f92362c1ebfe7fc410611f31010d78b5f52f5a41f14136d2308cb1086feeb267130c7ad1407ae2914006c66a05eda3e3667699b7ac812b1370d)
(k 8 12 0x35cbd18b4820bbb4ec8722f618c51417af504053123002ee00d897ac500431396f0f048bd6f04cbe49f01bb91800bb8aa1e01bac259c5e87886b8a008242f018786362de589bacf6869d65e81e26d2d9125140f1677a121a7586a6fc5bad7a3283c4da46faaabcdf69d900ace8a005dc1e090ded1042647e6242647e6253fcc90f5131ae1f699068d80289b4de8098fca453fc132c2e75f5c9579143d435d78b2307))))
(br 134
(br 117
(k 7 10 0x5517a8b392288121f60045eaa39ef762a9245dcc89feea6e2a8096d038917711cfee12021f61e3de1dc12056d0121984c7c0c0905d1082ee04828381f07c266d9202d2052121f6024cc75bb594d)
(k 7 12 0x982409e1ba8136f04c175f72200c2b227f201f2bfa1357d74d0122a02644d402c887fe12061b50c3bb282824bd0401036022a02c0404f780dbb8f80834a42a7a06f445ee017460c430757152ff2050681cbdc4711a51616058777fbb6d0523fa0f89da372206f8e16fe02ea447bb71011c471852a6c4ed03d10f475bf9d72257592ec7fe638dbac3d42abb8047f6d0b0d4f))
(br 148
(k 8 12 0x116ae0e09c784897838c42cab82663ae9a0fff4c184771fd8f133900b1e629e05e662789bb80fb0bddf7d71c18eb93c18dbccac631f6505410aa5ea07ddd800bac7a9771608c2d761f7de03cc40280a7b48698903e8569df037120bee3c77dd407ad48d75f70f70c44c0bc1c02bea364603cc45e4fbb5ff057278fe88a70f036e34f1f8f03c1c598153c15416c41e62021e201fa97f717b8f5540bec6a458d4bfb8bdc7b162c43dec13ddc7c58bfb8f43e3ec178f84f3ff295fb4571)
(br 92
(k 7 10 0xcc78320e00c4cea9100af7b7ab94e0447c14c75d3406b6802b287e3cc4065d9762ef1d7de85d61b4344dfd3c0681f7f5032ed94134201d1e3e2268c8da1e7584e380fc789a78bee00f8e0b1603f580f52300c03c74d139141)
(br 176
(k 7 9 0x17a08133903913777f4f0821f156a43ec07b25542ad48dc3b86aff87db7d8264dd486fc93a9b80e648eeaa82bfed37a069ae9a2455c5e82008698dc344ce4099a67f21afe9e0280f27899c8134f0343cb5094116a777501aaa121f907bd5fb)
(k 7 9 0x20aa8ac550343eef42789ebead3ce07d049e0c6dfa03cfdb4de9b95e2a7342b4f599083a2015c4820e6ba6b48a8bd05052723182a68d32934ce41c42456ca0a1a07fe52fe699c8335dd3ebc5e95b48fe8861e88360ae241013760f8788056937bd075fb))))))
(br 117
(br 134
(br 91
(k 7 12 0x9bb805650c2660f9771f00299e288c7cc051a9dd9c242c87c8ae369d83e6bfc0f900abf676463e206fdec2029da7f80fe8184d8e3e3b838da0a9f230805093b02fb3b590f98100e364eb3c7c051847ccc590f901302053b01)
(br 59
(k 7 11 0x513241f651a901015324e8493f448c59002dfa56008af6400c27440fbb8561f20e18eef36c901236901c779648d9a03aa1067d404d38120a760099469008487cdd80563674245fb0f9c8829091643e60ed6724041f101c292f1b03174d)
(k 8 13 0x2aa8faa659d125900363e4b783ea1e3aa07f9179d010bf7224fd10ff28d57072313e40901002dea29900200b4aa8016f51014a7ce8805a43ecfdc2c28a6566ec6481f21369247bc5164916c901402a21dc7c40a56d20e460480bdfdafba641c2883ee6c511f503e4bee4f0e2ca093bef010b08c00c24022e150b1226a0a4243b03244045d6536142a8380e9f50074f1c348f8aa722a80878ef34aa81bf7a7980f90700e0a9f33fea21200d99b1ea576e202d14fd9)))
(br 120
(br 83
(k 6 8 0x986107e808b918176101ce9360fc9a7643ba1f1c1f903d50d2009dc0a3eade460e05cec1761bb)
(k 8 12 0x717590354101acc3868104d5bc6189594d00a623ba08a28b4c8178d26e45a41c61122826a9a648028f75fb00e2e5f20560e8203770d232ec774fa9761ee03e9e38011e834c2722693a46bb030f0d407aa79803631041e7fc7bd3331e80d070183507d38d090073a2740c1c7e764006341c135d81833c70077735090026608d3fcd645045de389d2300f547e4c40f63c041dd066c010d0717c5))
(br 92
(br 158
(k 6 11 0x1eef641098826d1d403e39baa8077709eee3e01ade61955090eeaadb1f7de14e8201cc54dc76f4ff023122de5e282ee1b74e9e3ec7c46d6e9841a5603b1c1e7531)
(k 7 12 0x1534e3e214f8a53c2efa863cd8f98c1b9d83b8fbc7136140fb6da71f18f18c31b49559414050ca0a63d3c7988a74ce38d20362555424495402aa8f893ff1c242b828fc8a76f03eff220e3cd89a26b78a79d230f905e27f3209942437146f07c8177f963ab9b94e04ddb1aca48a0831cac8e44c73757850db3ea9b2b81f1f30f97507))
(br 176
(k 7 11 0x29c0a1714f1e0500a0802e14ea2663550374fb6f303eae3e22789eaff7513d3390c30fb068c70fb068ae0aea3e2028fc802a70902f3fdc90c5cd5f1154bd43ec6687d8882b6907d9563cddc1c1f0fc81477170d127e9899c8c70487e55c63808b838170dd3ec7c40a2a4a94fb1f10287c8539c81c7c71c64e281f8f85134123)
(k 7 10 0x7c58d043f20aaca1a03f263a634e2b18281f6d517a8ea3a86aa83ec6720f53407e5becc1f2167502d1202c7d5bcdc2b0aefd47fe53834bc338a0e0983e4191547d4910ac4da41c090d0c399cd288b21f69a01282165a40f440fb66838561b8a01c0bcfb898f9817130f1003291847c4c1f2b2ea0ea2604a08dd1f53a81e88d2751447d40fb99073723)))))
(br 87
(br 120
(br 135
(k 4 4 0x74560343cc4228788a0d0929)
(k 8 12 0x3b86f28e4ce8775403368bc3a00b24120f0533e0377ed0d27c0b8697d82ec376004651d26e7f142209fb1759c515cbefbf0a9a628eed52fbec800a480c5e361a0c41abef0e0655f76105d16778b77426a81e1a1d37c229a30dd81f4300eca0a05cd711c51d07fac2c31bec375531015f703a05d65be9b0b161bfb3da0d0e8078facb7d342fb01f5f7653bb082e77779a1ee0f9805cbe59ffdfe0697be6b982201c1f350b283d86ec1b8a0743c41a4d8513))
(br 112
(br 43
(k 7 12 0x4a98a3a142130f159d1af254d30fb0c1f0301eed976b78d91f9b77d11be590f11dd50c78f00a18002aa1f6bea9fb591d1b87f2030e33e4301066aaafa80866aab555e035ea7ee0dfbc7cdbc2c4a800f187c5d6715d404c16b26e074ee05fdb3e1a8ef1ac8af8721f7cdc72b8a0d3133904dfdb46a21f143b03c4d64777c1543c13c98727c9206e7d652bda0b6f0d)
(k 8 12 0x1764fb7859be0add8884f80a49bc5fb17ee842c350eefaa80fe61c0b1e59e8835bce759ddca85912bce590f713e774376ea3f80d39110ae028654bb4bb17037ac2fdb788ffcf91f30b9f04cd4dc7f1a8723880a18ea3aac80a6517ddcf89b6a83b8707e6d153dc6387881ee3e77604cef7c09b0a2c7f6f5324ea3eb23a178b23e0eeedb4bbd101f65257848688813e67d69ef0e76a1c875fb15fda50c3bbb8c3413750a1874f7bb95c5))
(br 114
(k 8 13 0x6b78afd901bbaeb1205dd87fa2f53a8a1d96f00a56232a4a830c3edd6240697d985378a22399bfb25da55bf8b9a0584f9d903c41787b82f6427c87b82cfddd625beaa3a3a8ead7c90360b308f8bddc1f1f91168a1e8602c0403d57640fb05e1e2e76ca7f5542995758901a0b8524465a1d96f01653760cd842f0ccc342eb0545226be63a9122b00998378f888d4aed7ec0bccc2f17618fbc59f)
(k 7 13 0x4382fa2027467c03aab82839a91e47a29d50f5c0b0165e6987e407cbcec5d640bd9df1d6ec451ae4587b8fd86b9df597f4be63cdf2f1641f99d01ee765f9a1aaca1ee238a3a6262b5c111cc0fce8bc07acafe81ddd8f985f6b21ef8b9a0315f30ccbfa3fc63e53fa1ee2eb38a0576559c70bfab20b17df851d4d))))
(br 157
(br 91
(k 8 11 0x4301f230757d716446c51d06d3a13fd644ff89132642c131643df5c111ae7a680e015ceab2a00634af3e4783e0e8637d541e0ae641f607b81f2f91ffa281f0e63f525e1e2ab123ae205b64036705db22fb1b49f01855901f63e07b84e6c0facb0e28620770ae7590f707fb851fc3c5644c098d56fb07c7d6147eab20011f55507da65643c6848cafd08742678f10c43a07883b1d18f79d7f8fe3100fc29de78e8ff801cf1f959df4f)
(br 51
(k 7 13 0x1f83f65910027e3f24799ecd17aa7c053d44018b09f87bafb89e7fe3ea47b95ea5f55f117a801dda10021ff0f8ef8da1e23ea16007857f71dcbd6841fb07edbcd9a288f88fa803a27d7dc7bcabfb8de4f7813f3c7d542b213c6da9188fa858fee03e23a05a947b8fa83e25eace17a83c0f89e7fec20ae3f24f3ff1d1f5df45551de0e3bca63c914d9901c0ea787e4a42a9ff877071b01d5)
(br 43
(br 121
(k 6 10 0xdf4c93247a643f1c325bcc2409aac81f2160586dc959df912446627fc4923be07b8660f75703de44573f9927623ca6644d643fc83dcecfe990b1701fc87bb0ac8324cc7cd4ae0f923d7)
(br 81
(k 6 9 0x479da645c5565074995703b8e1f9003a6bf71a218743ddc41d5083a2e08c747e4c4148260faef8fe88a11f8f0760be6918d50fb6d1467c6a83e2e1e2df55014f)
(k 7 10 0x1272564590f11d0820eda4f8fc9fd107f163ff87164590f11d011c4599fd3f92403cec7c02078712ae3a24a83d48b8903f3be0f6bac8ea280fc87ab5c746bab83fa24583922130d43e4010f9dc7a08ae07a87b84c03eff2aeb2d7d11432ad7004511f1f5007563d3c03008511f0c4063c2b4c8990f7132ee1f5c900755840f86e3ec56999b073f23)))
(br 59
(k 7 11 0x1c039b16c90010053fb361e3ae64a2d32b21f635e3c23c7c45dae820031742130ff48f9bd74f004658f3fef0c91d2f4080eda459432a2301d53bca2218e24f9f09b0f0083e23f87949ff81f023b168a0918bc95906d0f76713316b39f20013f9104ff1f35d78b2306a1aa7f9cf5c7703df5c0097f4d78fb6107f4ee2c0f79959cd4d)
(k 7 12 0x16724d70f100f155d745152de63ff005d70f723c4d04d71643dc269e46208cd6f4f4c8586e07d4a2aa1e20b31e2ccdeb86a014271f364791f421787b9da0800e48b3aac24783e1b15a641e6c0b8743dcecfc8c2341ee3e22e66b28018d07bb88c42c0d78b59c907d9180fdbc3daf1699cd4d73)))))
(br 167
(br 51
(br 108
(k 6 12 0x57050d5dc0b14ea13b059431f7de8100d3e4249d68812050c404747e40098d893e3fb68060d8fe883a0e352de06f27b49b7795014f)
(br 180
(k 5 9 0xc63b83cc9a2327740427afa85858a6cff40532005fdf2401ddef55)
(k 8 12 0x4c43fc89c53c32828043f901d94039e603805dc31278f80132aa4bb738f70fc5380ecb5e5e2b8fd87f2570cb2ae2139e60089e0fc93dfd54ea23f9a1ee267bc00b4d785f569007755407c029f2a5893e7cb10ee3e2023aa205e3a62344240a0f80a7afb841050c60a036503ae23f207c85ee20fa642fa94109344029f9a160380e46278825727afdb68e200a7ca89a2083cf82f7111adea2f9d12a52ae038b11f3bce95c3dc1f900403bb4f02f234fb10b1d3ff)))
(br 75
(k 6 9 0x6c067c011d8d7107fe120f7178071fb01c033e02c2476348b354108d1d06b360e23476bc3c4018e82b9b07235d9f80a1fa85ae028fc8381f9cf0de676613f0131)
(br 83
(k 6 8 0x1ae4ff3ff098072336a7c2d041fdb43f85cf808bb032c56401cf85e8a780f1228991b0a256991323070bc063bbb3f)
(br 59
(br 201
(br 225
(k 6 9 0x22c7b8ded3ae4627aee5427c14cfa73b07c83fa107c3dd840100474cfa722d9e0b1f637863d71f35c1d4fcf5f359)
(k 7 12 0x1bc1a988038e5d83135a9bf3cf09f188fe9d85ec2bee0be57d418d1f5da62c4d84d0317ce6c1f37e79e19e3fa760bddd857dc3fd3b91431a3b4c5cfd8cf9b03f90981df9afc8121ffc693ebcc3f20ce89e008fc98b79895171a8c98b3b02682712687c84609fb0547698b0779fb693ff9b1f10c4a729c7cee1ee0021eed31601d01cdb4cfd97c4ffc2ec66a90f52ee54ec0f54a81eabf60bd67ecbfebe7360f9cf1ff))
(k 8 12 0x227af9cd87ea2b204f9f1f95c583fa774ce48d1324062ca3de0c877c98b0560f4201dbc1841cfd6441018fc3d43dc27bbf4431328389b4918329d828d299ef00cd0afa962995ff692b1640e0151bb1dc3beecc8cf05691ae4617dc77161841e6567240fc3dd9eb2a29a33c7edbacd00107acfd99bae3a02cfc580747c5fca4178af999e3ab1090c41f14f0103fb7fe6784135636f3056945))
(k 8 12 0x66de9f3e2540f52305a084543ac8455943c48025a40e6c0557069652b0a39202c2467e0e1435e077c94f34f3249fea171239515e04da48d3d642ba08af95077ef1fa8b91a785e891213c3dc3f132309934878d78453f890269e4a83dc267e46b207c80f98d2b82e820f9b41b3b80a782e62462c5c6242c7406b229fe46006262e0643e615c1c0601c96f0067e4722b203aff25e31012fe99570b4d)))))
(br 177
(br 37
(k 8 12 0x9904f4f559af1ae6a06a7ca8031160eca09aeec4fc592ffa7919ae8b07fe9ed70bdc68438a78051f31124ffd161ee1f9ae6207e1c069e26d221d640fc9f0e1aa269ed71d590f109f2a58833136fa7ac8684f1a87e4f1359047a789ac8829544d0aff841914ff2385034e200ddce2014d40683220390d5922c132ffb4dd9f976e3621a4c75dcc1cc23593fb11d682759fc88921b758361ff34d0c01eb914fd9)
(br 17
(br 91
(k 6 8 0x5d718a4ff1b35c59235d87b8af9e3a10cc40150c6d5dc407c051b0f71644e6c4aefab803bf31c47fc13310d4f)
(br 51
(k 6 8 0x1ee3e28206ccd1a7ea103ff75bba083bc1c6c0cfe444eac83d40087a98d8835590921b5703a679fbe3540da13ff08c6c59044cc1d49cf0f54f)
(k 8 12 0x3624a1df3541b2a027f89e48fa9a79c27b4841770f72bc3ba7acc8ee1dd3dfd5a44c991b5ff003ae1dc1504d77101b2a157bf5c0d0f54fdd2337418c166e64dd8b0d41304d7ce6dbe0c737ae3f26d3c8da44dac84f4f52fb887d71f93d648c0c4e4132f9cdac878d792a4a9a53fa1623bb799f93d3d48d644fdacb7c3c75418d892a4a80626b205f8fba11ac87aa786e28018f8a09c47e0344ce3420820a6a039103a2331d773)))
(br 112
(k 7 12 0x4c9f0d6f0261e26a8377c756407d3ce54dfd70cc33916b81ad14789ac9181c50f7c388284cbfe4995a10051fe91878eb99e5d9be644019189ace282f3fd01bac491b03b1ddf03a932b9e688cf5201ddc8ec8ce00d1e2cebfe339af3fabb0f10aed7a135c3dc0eefe78170f1135975)
(k 7 11 0x488019101f591d5dd89f81723e450406e28434ff750478a0eba87882aba8e90d7fdc40380e1ef161648c59c53989806071b3f2f08c0f910c820d9f9183883a26b8e963b200e8636eaae04299a7feb91828b2828340db280ef99c0bfaff266a9231ae3e263a842faa7f91b2ef83f65670f12ec46136ebae8623c5dae0e436c4fc2143dc614ff2301fb1613ae29ae75df1d5931))))
(br 197
(br 75
(k 5 8 0x70120e1a07fe123e2b5410327c0e58b88091f15aa0979ae058d47ede2331)
(br 43
(k 7 9 0xe812af30f8183a5e821be0e362903e43f70c8580b1ddf2f7102c1d076c4075661f5f7cc4d92c877d51643406acb67440344d64777c03e1efb2a195104ae0ce3c4d648c588340f101cfd0020f98b088f331323066995917d55eab1e7df0b4f)
(k 7 11 0x3f9103dc914ff2300bbe249ff80ddd1b6707e460fe64430a7f9fefac9ce2783a62763f90b007f29f2ae7ef2a9213fc16593313e548c34e88171e3ad7fc377e6491255c407279be6207e3e460fb5401af9508f7f343dc00a78c407e4fc9f93aa366ff580341278c403588292331cfd0c41ddf4ff0b8f7)))
(k 7 11 0x12282134ecfc0c149f934bc0ff42ed85143d946bb347fa3a529e218e2c20f82874bc48a093c9fd03d9c4d3b3f03c500e1f8e9344d29572441d3f003229a061f8079197dcfc1c3a4d2f0063e03ecff4a408d840bdf1d010b21e22c9182e3c008163e0629d14f85))))))))
(br 167
(br 165
(br 121
(br 221
(k 6 8 0x1325a370eed2992fcd76d7f7d903f2d9f78b35c3e67a34801bb8fc89fe2f9201ddc1531eb12134f32d793)
(br 197
(k 7 11 0x7c0f5f7348382c87e6b680dc1ed43731dd7722c1b88e9c5f5771113d45387be48774f52fa888055f70065fbcf30fb6bfbec8ce2a424c91f989937fb09111591e81887b92222b209f21ef127bb29307cc599924c5c3d2d44526126f1e207ddcfee22c0704efbbb9681159224f5276a1648c116f318f3)
(k 7 11 0x5770c60a498224637079901e0e05e2118bc283f8bba206fc22beaef160bddc061f1ddac8b065d71fd05e3e611ebbb88823320ad200a3f6096901f322ff1167a09af30124602acb4839260288b180907b485f21b9e97fb6e681dc6d3ef325ea3d0633594e77099989930d77715e77e771b078bc9)))
(br 101
(k 7 11 0x285fe0fbb8481dcc45dac38c8828736901fd05690fcbff343fc9096300931a09fc3b9f87a9e065fe3f8772f53981b4b697e2657fca15f5770dd99a7196fc6c9f8c41b713083e43f34a71160dccb2df8578e7f97f812dd690a79f500dbcc7ed7e699977ef03ae201932eebf3fc907)
(br 81
(k 7 10 0x5c3f21f90404a08069e3ada07c1f93b9b69d54410bfceee2bea1c6ff4318280591bfcd0eed61958c15bf5a40067a3f6094f099734984a08739971efd12642255775dc5ff2ff0df1778b0bff3445b3fcfdc3fa1555f51ddba0fe84dd1f3550ee7e9307f7fb12379926473092ffef07)
(k 8 11 0x499bcc27a8bfc75b4df1375bcc1b5f814bda799089997312acf7dd3d2ff0724c410a6823ada071bfcd0f707f589419318ce27fbdd10fc82bf07fe7e1f2f43ff41097703dc570dcfe4c4984de8283b4813f51623ae0e49b453c1d22cbf11073f08b77d1116e622ddc441dc46d24d7a17f32e6e3a3de499b407c7ec1206bd07dc7440984516e20240c1f22d2606eebf2fc7765053f0095705bd076923))))
(br 151
(br 177
(br 193
(k 7 11 0x3fdf9230fc9f0a1fbb258a6485e8f9f7b25bec5e8f99921ebba3f992de3297c9ac6f30ffbbaf8c29e87eec99301f11f3ef08d279277802bf195bcf25fdc07e7fe0248ef47cfbc1fb788c1ea27b93feef25bec0fcffd7adf632b7e8e23137ed88bf2fe3cd64090f5c96973)
(k 8 12 0x324ee120527c3be497c808025ce3d404b9a7af781293dd013a6770017773b10263d4003625f209778f301277d9dd2f55503fe31812f42438d883fe318117d426145e8c6043509c519eb22d13c9517bda1f22faddc285e21aa7ddcbdbfc5a10029e028773fd01b101c2764bd4007bd917732b7e80209c909f3ff412fdc409118126b7b420073c02cf99e027e1fd415c6c5cc4487a84603d53c0f58911df98078f31ffa19369))
(br 201
(k 7 13 0x5ea9d8d4c3280b4c1feb286f329998f513252319fdc07246c47ad08e732389bcc773f91fb10451030bd48e105ce655420b9b49a80597cb14f42067ecbea5ea17cbfbec82f41731d059e7e999ea21ffbb819f8032333a55de0b4f6166727c8069eff6628ef133fa33a54772f53e49eff67ee0be26fb2f93fb91e2724082e6a9698901ff2f9897f7a19309)
(br 219
(k 7 12 0xff54c03fe1eaeec624c1c7f42466a99ac9f3197f0a5fe68d83fa1d1f84cc8c6204c7a65381ddc240ffc7ec2665142646f31758a9b1801e3cdde641f1071772fe3d592e7322e34e7c06014f13a013f005c6c46c69a98bff3fae9bf836293b9123f25d05bcc292f1070a6468d85363699923e2feaee060ffd2ae2298746a64c9a0893c94da70955)
(k 7 11 0x5e1e6514e0e011332214eaae62ea6c60df2e60e2027fa5f8f8a645c9f018649eb880a78520704f3fd3d388087aa8d8691fd2280fa70381d1f1030dee7fe1f10fd9e86a208e803416d00cfdcc0b93510377f0dc1cf4bd0a2067e5381ebe66f90daff237d85a887880359c97312e4637935509))))
(br 166
(br 177
(k 8 13 0x36931ccbfc195c47e4f1b0ffddc0ffefdc47e9ff16278dd7755037ae1f13b9440ff150ade63be483ff775f58b23ef33c731f333c548f8996d4ec5eac5cd26a18d2c4bd1ff44bd6f39111e63ff8b18522870e29d6b64f79b997b26ee4658a4428d8e78a618ea43a7fa58a4d4418ebac5267feefb2d20d87c40dab8c75c49a886d3c324be46d943697f9a42f93798da5fe693ff0753e8e046e6936fb02987aec8ffaf8a8bbd787619316ee461fd3db43b298e92217192e639a885f5738bb13fbb)
(br 180
(k 8 13 0x33cd764d81c907fe166ba68773f0d75f51f93bdff78102c37ee2409fafa97e299fdd9ae6699ab2b33fd1263b029b93167785f23ff4d0778d2c6cd7d48d59a687ee1ae3f217c87afabfb8e2269c6bde6c8e2c1f10bea7fa3f24d8050eeb8fc9e1feb8afa9183f20ff47e57d42c03d593fd7f31f90783d1d02eba6e6aa80fdcd267fac60c67fa3f2334ff41fdf35ae7fb02ca368ff49f6ba3bbafa88b810ffc81cd3f0deeca13594ff5033e6d2ff01fc1b19fe8d71d01c08006feb9e67faaa063ae3a03817f7c9af)
(k 7 12 0x1d0a77f11f91ff07e516df20e31a3d1d81045a7551162c05febeb2e0e9ffa9d14a755cd2357b5ea6408633fd1fd0bea460fc8581f93d4d550931f99d3889e0f3d510efde1d874813fa9f85a934d05fefb9febb854afa8ff89dbf7bf2fdbf6048f243be197e7f331bfa8eecd1dc7fc710f5f5558b0a71f964c08a2ee1454e3f23fe1a75c812790247d7c914f02631f9cd0eeb56929f241f9511f1af1f)))
(br 160
(br 177
(k 7 12 0x9117e6131b1630cf31631d00c4120436e2cba211636e218e64fc5ea8f78bd1f30fe6458b197a131a2f404abe78fdec87e4d9a8e22d308e2389697b8feb36ee18dbcc637f51fb2369265ae1fa4d94bd136d326135e3887e5a61bb07)
(br 168
(k 7 9 0x2fb8e60e05f1bf52683bb88834cbd58d34a7135bec66a09be8826b7997a89a02d37bf341d54a73180f897fb28a226aad384da9136fd5260f9a8a0767e2088b187a17fd3836c63a01883260f9a34fe7441dd8d4e823169e7c698e922489fb8f58c0d34bd0d42b9b9faf64c5e87c87a16209699ea9574d07af)
(k 7 10 0x31aec3b9aec6aa5103e61ee4cc88ca031f90ff42fab2b486f1ebaf5e9a05fb883bbc8c588385863990cd3fd071de7f5d355403eba64ca3289ba60184f034fda8116531775f50ca7fa812ffaf1b)))
(k 7 13 0x1de4d0717aaa82a84feafcffcffbc2c77337141fb178f615341e2c6c08f5c1e0e77a89a203dae9a0f163e0c41cda0c41d54511b40d839b5557d42c35ebcc1c1f96d018564dc1f5d553444b11c47f9214e133a8a1569c936300da4d55dc8a125ea27ddc3f169a135933e0198cac7124cd206b11fd16b)))))
(br 151
(br 168
(br 117
(br 99
(k 6 9 0x6cea902f960f532e5f144ff1d40fe7ed3df2d9c488827633cb578788552b07e83972e4602e466a0ffafd6a4178aa8d35087d8881bd41e1d7e53a5605cf47f17814cc4f9a9cbdd89)
(br 120
(k 6 8 0x2350429105ac5c040158d36f64da09c8660bc021f1b38d102c611e9cd818ee34c045cae004069a0b9ffc6815da8cd558f773123a72e488ffc3508e45b4914d774107)
(br 92
(k 7 11 0xcb665397855d916b5226b64eaf6fe615c142ec72d5b4c72f5f30aede66c8b5cd2d47d5cd345eca0e5398cd62d58c0eee36bacb511c506f355075398f64bb379807914d16b4e692f01db5cd04051bb123af644d731b53fd57bc046aa0ede66d2b39)
(k 7 12 0xfb03ec3c41c9e872570b0aa0eea0159482319cb79afc88254bf8f6c7072f0f45a9a07d8914138afc81f605e443c43aacd79782e0bc88b5348c7f004ac54a085f3a9070bcec3f85aa6cd543931c1c7f3b1443d41101dfccdea54bfd9e9952648105a6a7650b1e60bf2dfde8431c0c0f8e3a0d987ea41e38bb999a6911236d))))
(br 177
(k 8 12 0x69b31d0524c055700b8e3a724082f1de141ddfbdf10aa36b2cfd3031022f1b7f3ac4601ca40a2f99daea73553ac4654039480fa6cf0bd463c7ca34f71411750bdcc75c45500a376e89303ef5a900dad440bf3fea407c818236f35597d30d3cb930d697935525db4040f8b49b41f1030d41ddd044124dac1baa95c1465949042bf692f3fa1dd30741dd3053933c5f206e347c45967e9818771f50bdcc734ff0771f355288d91a171dd3e64c46cbf580657cf073f)
(br 97
(br 189
(k 7 9 0x366543a7f21ac045998e343a067e0e8dfd30305c0fff65bc74053c32888df950eec8eee6e20be4c650524d020ea98aa023fe14e22464e9a87411b984f9a70058cee4dbcc23c05acd3033f41)
(br 197
(br 225
(k 7 10 0x4f56ecc91eadda124ce61e03e2060e80a786d0b49a09c4070dc0c6b013f0f13741d3901926827101d1ff1beca4ef8de530ddd96f01082764980777871cc76ce3c46eeca4c5f7737fb0e6ff64f749c9)
(k 7 13 0x1c3f96519c3d6f0826a27bca84feb053d34532e38e81b81afcf3dd61b83c4ffcff640ea080f1373f730ce589049fb26e20efc98fa80b3f125cc3f29c0ebf20ef1e63623cc0b2f3b3076a41f23e38e1f926740081dfe51e0080ecc7ff65265ea6e9ba1521d3b59e9c78afa8396f300efeab300dbcddc4f56f98f311))
(k 6 9 0x1cbcd60d7fe67e328fdcc8169fe68290088fa123bbe6807cecac87e7349d08fa84703204066b012f569c9)))
(br 87
(k 7 11 0x1dc31cbc0580cbcec06ca41c1ff63978f98ea682f8963a5463978eb8863ef8e8292f9638bf6ae24cbe4ee7f2fe124ffc95498f886a932d10f26598eef9c8b549408d4b39303ff023a060149516a26ce4c050a455499fa8810b148ffd98e80a78ae1a6f6711ec7b1fd114753e4a4e4249c902d602578ee3e626d8c3b9665d08cb6f26ddcd61693033f)
(br 67
(k 7 12 0x22efc98ee1ac7f43f1164ddc3ec4d49869bba7b680622b59fa897a803dfb87a81b078f31104d1135044fc278fc3c64ebc3f8e6938f72f0bd7dc3f49d7849a0b5835a09a85eeb3f592497ae49260826bd61ab9822b7defc9e68fe0334f0f1df93092067e00cfc824f352f537c710beed6821e22f880b05cd371047127afd8067eb222aa0febf69e0bc1eeeb41350bb73033f5ff)
(br 197
(br 47
(br 51
(k 8 12 0xbff8e0fe58e9afa85367b8ffc79af88df25389a0e5380766935f61782933a69ea6f832c8ef8ff85f37758a7a8e2ebba2213e546a1a9f8fd45f732d3d4598094c3c5980e68b26d324cfd31d1fa547c71c00f3cd52a1ac2c6981e79f9b813cbe42c6fc6e78e83fefa7ca8d4031a9f8ff8fa92a35004fc3f2553cfd4674a94cb301028d39793c747e951f1c714f6600cef7dc4f51a6b392479a88f8806a60fc0c6f8ea553c047fcbd44feb)
(k 6 11 0x25413f742c6789b336a47980b4f02f1c7d77d64444feb19ebea5ff1be3ffba4a97a92a3eb4217e47f1ff4f023df07888b8ba801da9f89fd627f89a04d03cf4f51f50fc3fed26ccac89e3f0b1137))
(k 7 12 0x12a2547d4058fa8ffd0801bb9ac20d7d816bf6bf2df627a44e23fe2227f5819ebbfba2237dc44aa79ae44df0b1f51ff125ba1043e4923eb3a27f5ec81f508c481fc9fa9bec11a78ffef82f1598fa80ffefc28824629ed441015f5cb89dd2bd1413cb13f230b083ba1f557b389e3554c4878c98249f96a1ff046bff3a82061057e63ea2d5047133505bed7e4b12a4a6b5cd1c453411f51ff2f73))
(k 5 9 0x3f91cf593342cbfd86a1d1ac3d45159cd2f5d9104da1640cfe8435eb)))))))
(br 166
(br 177
(br 118
(k 5 8 0x236f5dd6a2f6fc7f1e2e47a7849d49263991bbde9269d9791)
(br 160
(k 6 10 0xd67e0aade72265e78aaaf1b390757a2f43c43bb5ac8ef2ee20e8fcc4ff4589f81c46d97b40db2ac5fcc310fdc5dd7c40ec78eee2fea06dc4710dcff2c71750c6c48f4fbff51)
(k 8 14 0x5fc78a41e9fe82f5d50fd0ff5546c3f0ff640c65764bd43aca9e82f26ee0cf3cbff3f994cec1ea399baaa05ce2eed24627874155bece51ee21de3cc6cd7dc67bb44f7f2f90bd51ea6a9df9667aaa7a9a4ff431510fe5f2bfe09efe5f20b97a4f1ff2f71c627fa11cbd43eaa2b20e89e1dc7d4bece33b5bcf614ed3f9db7e65ee38c7643b97ed7e64f749507bda9114c5d627e0cf1f16d7f27c6d3cdccf08effc2908f3e36fe67703fdb13f5397d303fbb88db5277a12f7e364fbbb883ff173f07)))
(br 186
(k 6 10 0x1c67c8f1dc92acb8fe8f3103fd530fc6f4d02061c61fe5cbf5b58cb730a68219cbc9922173fbd)
(br 180
(k 7 11 0x71fc59f68b3ed2f993167da3a2cdfe7d3cd316713277a00f277a32892537ef3a1f89793bd01fdeb9e68a201ebdd66aa5eab2113261545cfef40513fa7228f4f3d7f30377647b66144f4153d54971667a2ccf57ec3aaa5e9972f7e4bcfb281d4e776cc5f9c8979f3fd072971)
(k 7 10 0xaa923ea7a40ce8029e8e8a45e8fa924715f713c1556bc4924ca77a1bc7d44153970a4dd0169c053fd5500ab3551f508d3f26e98148539e7da7e92a67a2f5542aec9dc0be6abb3bb664baf50465058f71cb))))
(br 160
(br 177
(br 182
(k 7 10 0xdd3bc7101fa1eb3f6efdd1c46e38af89fea88511d1c67c318fa97c446bcef0379b8b9f7c7a8827107c635663ea178bef1e388daf885f32fb97a3c711bdd550625e08b883187a8e2be6de61973fe7f52fcfd2f75a82f716b69)
(k 7 11 0x87b13885e714f0e2910fc3f3fac8a8e58d2bb38d885e17a88772f750fec4c6fc5f307b69088ff63d41f978b5953f95f3b1196ee82c6146f438d487e105fcd7e225191770461108cc4aee3620e08d277a7106d3c0fc7eefc1fb2901fa3e2360d2ab22c7960c63f69f5fb8839f5b48e693231be41fb63870526234dfdcd4636bed3fb139))
(k 7 10 0x1c9dd961ca7aa94e29da6233e5e0de63e2e2278fd83d3bb295e3687c5569cbc6500ee3b8e5d3c7822358f5540e9a65e9e3f2c5c67cbd1843da1185d562e20e13ccb7f33d2c47ec0eb083b95ede6bf2eab1ed71391b29))
(k 8 12 0x4507a1d4903a5e4571a70fe45e1fca280131fb1f5955507fe7a3a8a2f653117e465ec98c74f1d09ebfe05f23f6ca0f5501f16524cfe53cf515fc0627a01f69e7a6e077f1103f79607b2a3f130ea48557109e7fecb3d458f13c757113d245ebaac41c6c49d882f92f14f0ff4931fbcb1d4768266f98725c74fec4113685e2ae0f8e780e89f1bfa7e997ab1072b2f4c617dc7c49e310aa3ea0fde6b283f603a3f7969245298f1440f8e48a72c03e32ebee07cd551b0f39))))
(br 135
(br 166
(br 177
(br 101
(k 7 10 0x73a7cfa7dce64484f6fd591643f1f33703ae2bd01737489d9fb9b48313f25d3c8b00ebe6bff8a4b92ee231730627e6f2a2797a1c4153cec1f99984611f305c05cfefe5fcc4f82f69daf987197038711d4f82c682ccb8b92ee24f4385)
(k 8 12 0x1635443f074ec3f148639bcf5f30c609050fc1e3431cb9627e4f432a5120140edf66e235dc5ed482da838a1b7e843a91f0c671a9056b03ae69313c3e75ee18f3d7cc148ec68548fa7a1cd878b484f8901faf9cae289f13b22a4ecb18d13d0cdcb1093a9050527a1e8f98380a1f3375f30fd12678d082ae54a7a1878d784334a56a41bc1e30a1feccb8e92e3f0f983abe61f87a9e863e3b8a43e60d8fe344bb882e573f4307d5))
(br 152
(k 7 9 0x2cfe42f261520f72c147dc50c3ba5c24090fde81fccbb18090b00a87523ee33e06e8b3a0f82eee0c8971763655884bb78f833b7cba284858310dc5ef40b8582e093b3d0640bc2f7b9dc3b5397bb3f)
(br 172
(k 7 11 0x6b8d8245d8d8265c4f84c08b171048380ea78d71d318f007daff8e9e83a711fcb84a280e9fea789f0ea7af42425ccc7463ae095c92f316a5cec97451af2e86e200fdcdd50f0fc25ae218ee30ddcf843b0dd8e743331d4f3d1f)
(br 182
(k 7 11 0x5634301c6cfc218143b16820d83d8f1d204c62ec140e3602c79f9881771104718b2f302d525a2a58e7737116370b5daa414f53c04c882ec7029fde83f5df3863452d4981bc90c9920f8b4e5ec831e48641ea78e5ec9220ff643dc9e26e058c68a5bbf21f9c4630cbb94c0f9417310c43d902f1a2b8af5f6663a318638b0fb05f7cd692ff43ec642c48acafe4ee53bb8597)
(k 6 9 0x240b85aecfc0587b7636102ff22ec73e07c74633f31459398d79535f14bcc1b13e3cf474776392e2eb13f8b31)))))
(br 156
(br 117
(k 6 10 0x38a91f3026cd04523b5cc6e6297fc6d0f1af0df5403e3a241c9d985646dc500a76e77602824970f278fe3293fc1c2931c7d93500a620703c0b85848170b65413f)
(k 8 11 0x482838e4099e829e39e8e81d9704c3a7a72526b07c265a764538fd98c2c640cb4a9c059f85ad75545094104c2e2a92e7f20f5360f985a3ec7c5023a3e0aabe60b71c3a528a0ee32cb02fe9e458f40b1770a269d9712fb2df1baa8829d5d8d72d0665da44e81fd7ed290caa9a8521ed8eca0a7e37f5c27c59798d75935f64e72e0cb0adf617014196503f91f4f6b9497c89e02ddd943b01f853bd727948fd8d96f553d1d31))
(br 160
(k 8 13 0x22c7cda2c4c4090572f62e2c608621958fa7815ecebb1818eb87a0fd2faa78f8712909451d18cda02644d4308f8af5531b28b16b8f80a765568419eceba4596542beb8eb8818da43c463d92b07cc61a84b2a0e88092b958120d922320d88a12522b970a55dc45d8d4241a8fdc7a2b16616332e57653f06c2ec64fe8459a55c6c4117b4d43bae620c8ac07f1ab3ed2b0cb28161f93cdbcc551909bd07)
(br 165
(k 7 12 0x7417a611f527aaabb8bfc1c024e4415f717a6fd771fd103c3f1965c62bd770769072811dc1e3fa227857b23a244caee2a8783ea8651d0aa3ebd025941f6bd11546206fef971b03ee9c2d22d42623887dbbb283858da1957a7231971fc63023543c651a4addc7c0c9bf973f2b188eea7bd07bb)
(k 7 14 0xa7710e32f768a013a6538f9b6ec31194132e18e98623e6d0cab12085263a61581eb2c1f8eb13f290f41bb16b988fea8e83e0274db46a0fa5c561adea0e88560745621b5cbbb1299703a5243577100de487cb812567e06f1daeb11dc7c077575ca4326ec6c3cc4911766a3f09bd0739)))))
(br 166
(br 99
(k 6 12 0xfe230433d8f15802cd859cf817b4ec7fc247415cf45a120195baa781187a84713522347e4919f2245e76f46317a2ed71f122ca0bde93cd76b8f41)
(br 87
(k 7 12 0x2b82eea9e00b523115a1b89343891e628609ebe61f39b2b8e8d900a3e7769e4d1b0cae20743c5769e4d8b5fd059c2988362b71431bc6cb7aa86f090c47f34740123bb200e6dd53c6fd87cdd4de632a1ee01f9853ac78e83a9a32b88580b7f1a6560287cc1e361f09aaa205223e6c9af099fbd)
(br 75
(k 7 12 0xd7311041d0310c668b10b5ff2c9180e8b85878aa98a7b8e25a33cc41d08c58aa8bee1f52ff0b776bb8823cec8d761ee0b419701417355c5dc0bc7a08410245c8db425cfddc43e06c5d8c64dd9599e1702d3d41f02b78e2cf77099fbd)
(br 207
(k 7 11 0x165e958465e9ac2dc402dc45c2b914112246154c75f317fb88580ba185aec2f34baf48d65fccdf2f42c0b959f702c0be72f44f5eb88ae244ba1ac97d89a1d25c4633e7ed67bdc194112ec25e9343e5dc4ace934bd9fd05e66297d72fbc51c47177208e2459f707cbd278dcf8822ed3c2bb171432d)
(br 51
(k 7 13 0xc9af2541623cd0b39a048582797cafa8de7c8c909ab20b55cd57968096d4fde9aa2ff2bdaa460757dcefdf917f9de75dd552b0139acf0460a47c095f7024ffe543dc1f048584fa912a3e5f70242c95cfcf91c49eea5e6aa2185214875540f8a7b689e867fe24e79581204cfde8fa809cd6781b166ea13ba2573f25541b2cc939e56bd2f5)
(k 6 9 0x75086ae4f551a75ecf2b2757602dbe5c4fdcfde8578a104b171430aa122b9f2d1345605cb80284cfde8891d268315f71c5fd2ebd0b851f52fb))))))
(br 156
(br 138
(k 6 8 0xb3bda714fba18877654f8104fbf230bba7bd3502c3d6ca78e978c97a1189f2618fbe9e3a5e6781d654f07a3a933f94529)
(br 122
(k 7 12 0x417722d143bc08c8141f81e9ce2c2c744585a187980173fe5e3a1fca0bb8d20a3204c1363afd8fd88b3d050f63d8ee178e7e05c2c74bca5940e8ca861e607f2263f6179ff97a338ecf72ca42a8fc81efae2f47d49777b9918860fc97d5542c669c3f35c74a73d9ae3a521687e408e6c3d3b55d7051f)
(k 8 13 0x1be7a9a32f7c566b8614f702cf45cbcfc14c983a9332c058fecd8c22e13197be2b1d3582e1e80f73d3b05c2c74bcfc7cfe403dcb19432f06382979f8bfa1304ca902f3c67fd8a1ee59798b2e3aca218241e93fc10cf72c2d7a5e0a3ee235c7c0b979ac07eddcbd8d4e1581fbb8fd83f773ff05d5e6632f78b650f30ac2f764bd4bd732f03a5f4e0764c77d536417732fe2eec910b651941)))
(k 8 14 0x8a22cee3b94a68bd17ae98cb5d9f93c0db44fa283d6500d8c741487acb3e1ec3d1f33f3183b3d1d034d090bd630f4b18b45bb07e5e023552f33cc75ceac60a4f43d650cd552f14849d5147402c5e7b23ea35d3ddcc28abd96e77a2a80b07ccdcbd0f155cd0179abd07d41be6bbe3d5baab965ed79e87a215fcf2c311f90f58a73d78b4d1f050033f090fe48102b8c882b43358b84991aff8acbb059e8172e01e863faa3a0a7bf15981a084f13d040eec0fc81806824f1d6d19)))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x22000300800008000000000000000000000000, 0x40000008080080000000000000000000000000) :=
  (br 112
(br 138
(br 168
(br 80
(k 6 10 0x521ec06650d15054058029ee0696aa855160c1d1e82f19b0e83406deb0e01876ca8a869b823190a63c0b2b5c27f303ccbf48c0447805bdc4f70f345087376f70d97)
(k 7 10 0x348555a1b2355a156f10a4bb19056e53ec054bf4ee0a88a6806b7ba282f662455c5c87b8bd7f8d8058b8a81a5b01a9af657376f12cc0acd966af223d0ae2e6e9f7122d83905ade6887170ea683b1a07e91c2eb9236bfc6cb902eb915e700d55452e4560c76869b80b7b02d6e5dbc4004ca4f31a63feb61a8e0aa7d45c170e77f4155bb94fb95))
(br 87
(k 7 9 0x1191863c170c2ce12d59b8bf209dbdc8c8f17b38905c47874b81981032028e478bd9ca80cc7a38574d3a8b88f0f066b4fa26939189803ed2fe8dc2d23e24be26016320e8d8080b5b8f9733)
(br 78
(k 7 10 0x12fa6521182772722e47fc3f213bf983391ad01097d32900b4d155d0277272220080f78100b0f7811b45704368a8fd948c8458308b06236f10a51207ee1e56fc11808fc8d12691899a20fc80914cc7c07808b365191724a1e603f4c251680f3479745298f)
(k 7 10 0x11e07c7e79c01cd81529578923c114ffccb064bab9487ccc00803d7ce06574d106e972fd768d809981293ba80322069bc480f010642880f5f384e37488392b9685584830a9ce6ef712478323e4d93d48fd368837551b0133d9ad))))
(br 154
(br 156
(k 7 11 0x146ca2b27a82c6a0121eaa2536c1e204141e64a577207fe690d4d22d8b454700b2a99ae49f317452512e1d450f29020dd9a82c944d0943cc3c642511457ba254ac4515d682b81253705e3c6026b514012b470d)
(br 168
(k 8 12 0xcc1f3b173d80f8f89f50252028ce4f717be08116ff0b5508acf76f1088a80dc11c958e8377b0cc5c02ccf9c2aa7a872230e3b9e0452f71b88aa88a2a3047411415568c08aa8da4d150b510046441015eee41ec55be41e0aa2828ed8df4c6ac12b0ded016aa1497cead2e134440a85a88e40c0542dbc40b5f805aac08a47fcec14e2815e70b331d13ecc12040c82761443c8a3fe41a5c6e662af046d35b50d5b)
(k 7 13 0x870cd54346402ab61a0119072da0100ac2a891c6f2a1a579e007ea788fd8a414740e8a91414be87ea68330fd0cf649b3d032391d3ba30e5b40eec82e779e032c1569d8f534191cd18987d0a4da2a9a0813b250943f4641339a30a4fe230e2853a602ace37ad0b015b1f)))
(br 142
(br 168
(k 8 11 0x1513813c4bd8ff8467b20868411ba7d86e1faae02c05a2079839750e5a4441f460d8571b06ebf73455c8a54409d8cc37df30a67d88a7fe5703c8bdadee1b3609c3b150b3bc663b5706c2da7d86e540df4d54cc408f88ca15c0b49021b6d0372a0b553b0d170f41641827510b1c8451f127d86c36540d2b8f48343cd9982a271572a1385a892eae3904eea315b7060a9389bd347950d3b1d)
(k 8 12 0x13a3a5004bc40a3a6daa3a5028fdab8010d0dd5f3c17076163a0147f4008680a391fd9b9108e0097b829466e002663b2eae01a069be7de980b5e6529460a56295840e9b6955c727a01ada4e28d44147276263628c1411e893855ca9798cc04358fea6c47a88d664e3a066220a276780baf9acc762a0cdec9d6d442c1d1b402528ead84d840513546bee2948c663a04c164e550bb68661d06e6c1b1701571f))
(br 158
(br 90
(k 7 13 0x11e23d6c1d23e8cac3f40e95847d69d96c0d28e3cacbdc321dc7d1e2947d1f9e21385a231fe51b451fdf6479ecae9ee7a16c27089e94836528eeb428df47d6c7d1349cf4bc47f323d040e94888028f8bc6943606c7d19587e828e5c7cbc403e947ca30697881ebf8f2b4fd230dee5605e21b2f90bc74c3fa565ee19b90644e158681fa3116b)
(k 7 10 0x16dae35ec5b5c8e8057b0155c05418028f8c187e882d7362553cc06fbe4ac3f42b2300a57723b120486b1f18f00991b908c3a9187e9ae6d1aae47808cb84946561fa4783d1f0223e090fd29037465646b91d3b))
(br 166
(k 8 12 0x3b2335cd807d6c563e3371e11b4c6b0d6165ce88f88456b0363f4e6c3b8d090056b46c122b05d3024160ac6c7c41b03eea3f2034ac174e6c1bda8bb47359d8ce355c1f0561a120fa199fa216d3ec069b9980fb107c3fac22cc6cb30acdc7c434ee3c5c570ae363f20c83422848af3c156e83d3b19a882a1e64757050b9dd0f0550f290cc36c47d0f3172228a53d4bdc29c50561ab9d3478f1d)
(k 7 12 0x2b5700ded6b03744240b84c341d8b8cc78ae00a4612815ac7f7b40291805a368b58d7a64788f555f9119a28f6b1f19b23c8f2303346d62623cec8fbf098b80ba502bc7c83dcce940cc95441287eb44a49c2519430228a128334626c163e28b065190c8a6603cdf42227230501e67a3e85525b1298f1d1f))))))
(br 117
(br 100
(br 91
(k 7 11 0x2bb7b98c1c2b839ac7d05ab6bac612218661687dcb92f75f210502d0125a5ee1f7055f6ff110141a17d443c02421b7aabaf8288c283b47fc84141548414021a09909d3070423e4a0ec1c87029095be85d090c10d03a525c043d9c490099b630be92da4386869ad65808186d032194e6306828dea612b8f8030fbb19734e125399c3e97532127)
(br 61
(k 7 12 0x2749a916d53725c820e74bc426a5740f02744204243c340c150082bb3a349c050d056bc6c2a46b0649631f1424a18cbe4346404eb6921a60b523eec6004f6be178c3887351e887a1278d4b7a9523ef4e1682a1a0356f587112a456e5743b1a91c2d838d09210324a15024149685b42fa2e424b905691107)
(br 151
(k 8 13 0x25cc09a38264f1200e32b602855ba0841421155123958ae8d02b1a4212be2b49c15a3803ad278913a32055ad21190911cac27004d69093bf8e28332103e8813829080c0e36be5a0035a5600eb49c03e580e4a3153cc250120ed21e257432e0ad27870302a024201402426300c01213b1b0f77226d1a0b6b43c0e1c32938aa1e56b14af2715210900c049de1d723d85403da0e2e86a2b43c63424c5012e446e2bb9824fded05212b67)
(k 6 10 0x258f440cb95d02d0482888541c214884c2527aaf842848886308909381112ad9fe4113449c0d7cb4129585321270267bb9156702220c85a24e06088532127850532127673f5af))))
(br 97
(br 102
(k 7 11 0xa1011f92a6e4008a867210872c9c1b8a9724ed3b21686ede22342437633f2e4eeac1a4842d071108401690f2304f560fe4f56de2338672b6f51300184a7ad58075487896a144d979b6c9c03cfde6c46ce76ea4682b230ad9c4c0f09f2c32182cede25600c0ede236761187ee2367330d)
(k 7 10 0x1859c6e11c8d247e01a1206019371123073b000efeb1b080266136029f6009988f3b5da920cfe07dea5743382267231f739130ceba1983bd85d028d61c13671d45d1310eba433b9b03fb7b8159c342703d9dd4cc0140569672395801470059c3c090c8c2a105112321b9))
(br 94
(br 101
(k 7 10 0x7f3769cc084ac96845c9798cce6ea3193ec4716c83d901323ce4f12056e48ee756014099c80e32058f111042af16cbf41e2234204844012b0849ea028d8ca383f998f8add905274115b13272d)
(k 7 12 0x126ac1c4300a1a3604dac028df64cd9c0d82526ac846f516c4f127044ab1693afa4ba80a218b8122be9c6c43052bcea1586899c855b1a3e6486ba01bceaba105e212250a8136f14c8bc4ad9c7555888380693c4827af0565ee09c146c34b4276dba81b0d01ac38684b7b80947dd39858c19ba80e6f5054241555da6de244f6958682b38050cb1807044174c731509ab21b9))
(k 6 9 0x4e80097889246ff720181f72300bda328fb84e9c84089195692ff6601c1105bab49277fb90110444ebe920347dc13b7a84e2b3b2d13570375))))
(br 102
(br 177
(br 97
(br 125
(k 5 8 0x2842845422d3b21a6841287891cb514471a4448c5f75)
(br 158
(k 7 9 0x8c00d1b58231fd038b9110f6be23a34fb3f0ce9e21d57e57ca52788cf72465c97246f61d53f4d623306e4b44c2e43404230bf2372820785fb91f7132690f10c6d2ff63aaf9688829230c646469fab7c8461e01a33b)
(br 180
(k 6 11 0x1d44c82805140aaa40cb9070d002899081cb40d7b08f6a33010012d77ba8ad014500c67699ec1c2a9d8fc0435bc5fcc0d0d30d150c908ddb51980a994a01a3)
(br 202
(k 7 11 0x421f80823c68463a023f207e4054a06042d39ee07e48402fe6110519c2e43c68403c5d60c14c3c53c6e59e3c420c3c59c3b237fb0bec238b11c357e7dc0a76a348fc808b9693aa8e94110789d41a0b1e200e941f90f60f060a0b96769150ce3a11c6d680bfdbfe854cdd0866ce1065f7b241d18357c08b48021e0d234f7)
(k 7 11 0xf89847018d2f908406035545eaa3011fd0220a28c040d8c008288d4f111a1abf6a20c1406274e0cd9c234bef6400c2d184a1abe068110552805a447338791a7b8108425a1e2198ea5e600d3c5361e3b608434b90f1678f1014f63388dbe5fec37cd28750df20e1b1e231846df27b06783308396bfd82bfe9426700aa569234f7c1)))))
(br 73
(br 91
(k 6 9 0xe44c0fd4f636359caff696a6a019ec8323834045abfd872034ec06c7b413531abfe812051a45ad6e9855ad1b016f1)
(k 8 12 0x13911aa0811bd9c96a0202ad507b40ffa5a0a068b4ee441eda855457b1185fb41c08ade2ed077b0726a5b00a77220280a72268372078805cb0153f4340cc341c35868a8040d055b90d6f103647da0af64884c0144c772203816d46adee0144c01b50460a0ed3f405b939910e4d5bcc0d698d4350902803d7d4b5840a07869c8fda09091a069ff5ec1ec4c8d07da418231f713531847ea4680823131f7411d))
(br 77
(br 91
(k 6 9 0x474c020f17d9066b23868061725ee0b1e20440c3cc00a640d1c1300ac623819dd89696a06c840e8fb805216bc47df6c7b1f39132140e444743c40508d39111d8f14951)
(k 7 11 0x77648dbb068bf17b3f5021131f70de37e2029bc402420340a423ef6a01eec0d03485476a24a9522821243c4724808ec6c281a004cc1cb90941087881d788e1b6a0490521d9086bc0523003620a8185eed905bb00a4a1af64c84208c16e5a40190ae6bca7698d472488a25ee04e98d5bec4a1a027725ee52e98e41335bb412d))
(k 7 11 0x2b32d25a16c08bd9981f98d00a66f618e35053dc5b11e343c4b6ec1c8780419b08e92237002361a08d1da8050891ea41a0737227b8bdc845bbb117b2e4b661137b202b641b722391412d0478cdbd80909b132f70500ce63c4b44401477589))))
(br 168
(br 167
(k 8 12 0x3b0d1f7671240f9b92d01f70d5f4480d57e4357cb4215cb3973576a558ce44aadbc43c491f71d0161a86999ac0aa1afa0f722d5ac2749ab1254e085ac0c31908bb335c838287f0399ae4416b0d2d7b0370d05c19acb5b918c8a0859c340d1b06716bfdbd859981e55369328a932e007228d00cd59c11aff65bb60b07d59c3e417105ae24675c9aed43f8ce0fdd9e3c4dfe3ea0397885b765ee5a8b507050cfa60b1d83334d)
(br 142
(br 197
(k 5 7 0xfd45b5a8e0d0c637c8beba60e0a2226867c117c868be58e580d67ad010f)
(k 8 11 0xdaaf0072c24d58825aa256892a23ae58780ff8288872b3112ea921e598dc9c57b2cb551271243e3d4f407d55a8e8a368341f62fd002d7964e1d85fab547004cc45490f047ad4508edacb2732c5680b7b89e21f92b40fdcb01d328cbc43c6b05a7672239ea068bf401cb0078b4e6a3a2847cd318c163116b596dee304bdc925e21f1eb2e176af5696a386e2d0d01cd63911011d16b5963fe0239067c12f9a50f5f1))
(br 152
(k 5 8 0x17242097ad45470689203fe93972e4e0205aaad3a28689ca71141)
(br 172
(k 8 12 0x24f96e30bd43c31966024e01c743cf455cd8cc460bd43c07992f307f41f5e30677396dee18cbf48a03c043cc1fc404bd4271f5e30677249cb8307672034cdfc3d889628533878399638da47d40d87b2c2fd03f197a80e7acb822924743d91476e4e47d0972fd2f51272c3c04349f43c03ea3fe5fae357be8e4248ff828883af88110508a1afe00b4d0511017eb3e0878680f0161faea1125fa5ee0b0d9688be838fa09ebbab1cb0f0155)
(k 6 8 0x3a800eed69a51c3716b2e8a1a538a3ba39016e9aa83828883a7f16a420a009fc0a28b740287ed6c7a9e8021d084142b404cdfc1f50026649cb0661fa49ad8f59727)))))
(br 87
(br 165
(k 6 10 0xa302c07ab7b0e86583c57d42c02c9c040fdf2e0430fd1d0084c7c2a128e4020a1ba0be092d094e32e2caa520b80b5f5cb2511074d)
(br 174
(br 106
(k 6 12 0x145aa18b5430510e9494431d948860502e953f45f558301401029483ba503470c20221fa4e76524610e5c896133)
(k 8 12 0x6b033b10c14828134f10a4ee9400a4bfc81ba84e0126dfe421008014f1031521d47c66ced0c7de5c0107eeeaab06e02070b02eeec413ec05d413210e4020f2e10c663b83224ce269ac22a4a92b41e627634fb1d5523ee0af68080fd238cc9c02a929f6060219822920a4210ca40dee8083da810b58a80a2da068e424e0319288a49ac841403949c823610371223a4a78817ba78b38dc47cd5821ab5f95fb5017b))
(br 180
(k 7 12 0x4e0ed280985c8eda4e00f0fd134d0925adb4a23ddb41f14d0544a8a0a062fcdf2d625d1ca64304c07ef7cbb593813b1c7b934154505211de4a0959c0fb12bc44a43d934a4141c03044450f9ff6581e271487e81e921349dace46e938aa630f097ad276502fd56b68781815614bd4fe7ba271501)
(k 7 14 0x107983c251509e21d01d5bcd3c446c32e929f60e87c86e4713c481380cb9982939117f0728a03c8c92da139080a97a9380aa8938fa8084e1240cd6722202eda4e1142a3a03b7e8a24b681d286d24819ace4125143c276b03c0c2d1501ad53))))
(br 78
(br 165
(k 6 8 0xbcc158ff8903abf0a07fd61894d06b760b412d03a1bbdc480f8b5a09d9726bb5ab023abef30434330b97)
(k 8 14 0x25ca4e435808e58c5597983abe0fe602672e00a94455289c1f1132bf2c18b758a94b1852149c88bf8020040d1f61f71fd468a5037f09c030e93ed7e722206d2d2d43c0e944fb226fce424da9ac0f31243d9405cb8a80d6a987b0442c1ca32081e12a18ed2801f1830fd2502d950c741ec3a9217036d04a869a4e07c4ece425eb51412f6a8a8e296b43c24af8cb4997270338ca603dfc4ab1696abe9ea5ee1385948083a6d26817b3124ec040b07151f))
(br 186
(br 60
(br 174
(br 34
(k 6 11 0x12e3719d8461330bb27430926f7270303a4e5210c645da1938660a4a1f65a9ac16b572eeb3605eede33637885292d313104d57c0e50e5cdc1d3312e7fd230e4213567616fb0ce23613f)
(br 184
(k 6 10 0x19aa65c359bda84610484354d676125c13411466737007ab495fb508d560e4444dc1890559d863fc16a5abe20b38996b52331569239612fb0b52e4b9b96a01ba8272ebe335f9)
(br 214
(k 8 15 0x3085f36a1d2082d0749ace26086d4dc430ead6a41d331bc44310cb46f14f7c10052433a69ab08079489aa466548cc2913ec14bddfc4a9198ce334f70131fb417fdc100a26330756b53a60784e02925f60032ec24b9b8c216cb999520fb81da94f7d325cea923a9aaf83a61185bc48235678ffdff001973a9bc40c820fc9242d3561bf90cc4110d84334f7c10032e1d492d4d57f46f10dcb575ab2d43ace1ad0c6b051f79b)
(k 7 11 0x3aac56a52814b45f338eab15a8fb9765aa2074a43c3acd8cc0cc94159d341497c9fc451490101fa4a3a984a92f7c11c8826a862ac4300cbb092e6e0b65ccc0e9344cc2550cc94416990c032ece28ed413970d29ee491c8e81e11755f001976125cdc610b65ccc001af49abb510e5c11755f00a5aa883c25432110c74414185226334d67af58ff))))
(k 7 11 0xa8285eed301294d6720081129072096a2341504294f52f71ac65051736a0e02a0e08d4723235825191949cc115050df2990fd8281505d3029991930456341c13b59c813d6b2854040506d2d611500d2d0fb0265ac24e01031b))
(br 33
(br 180
(k 6 9 0x74a51383a35bd8a8976b392f910d6a548e872f70608e34b17bbb01189b3a7b8f64d3e8a8ce239700a1507015deb50ce5c84134d2d6104eca1501)
(k 7 14 0x294506a3e22a0a0bddfc5a6023909a5a0469e23a20cd5359c0ea789476a3516a43272ec147210e0c499b017b5f00392d5daa5c03d5bd9b8434f110d9e3a01526d6a41d5a8466c88d9c5a9096cb82197bad41443017b330c189330b407972308c2108d3df04723567611f01c3905f25202f6528332f71508d5fab491d13c4011f402929f605efa6490133977f))
(br 51
(br 167
(k 6 9 0x33d69321e0d4926ff25d3e47c451016912f5a1f12e92fe4e184cc54a7d80b61339701d0600999241a8035ff3fe276b01ee5ec49412d)
(k 8 13 0x491d58c6c281ece09d25d4078f81f320281a05210cd680f072903c4927032d0fa274f108c0f4f111ad6de27e5c8f6d635f5922138453c5253ec010051ad604ed2992fb2903456ffa93d5c20b7042d2f73fb78938fa010f5ff1f42b5fcc9c04030a5fc11072dcf5339715a32878c92e028dc16a7acb9986e4189035031f03a523681bfa493e481f45013c47c40c529ea3e22a5009f413444b4ad0d1955))
(br 165
(k 6 10 0xeaf8b55fa35d8050d10eed6a23a09682a094142af610c950401cdc949fab935dad58aa0676b1202e0cd601d7fd5a665a4a0bd5de4a0bcc8aa68250b4cc2c470d97)
(br 138
(k 6 7 0x203a681497b8a8ea1849ead247410aacdc378a26acea92f60053c4012340161494fb14a5a0bc42c17b85bf98460f32fd013397)
(br 174
(br 192
(k 6 11 0x28b496a16a3d67feb4d38b082b5d31f509f044104d8435b51043309b085ee13e08d6d63febd47d0a89c54da882b54f12fb10435611aed63fcb50d5857e5be4431a84f6b1f61496a33437b)
(k 7 13 0x664f11246abfa0fc88c8a43111ec72491ad094a058421f64e1843eebf2df23f6296b42200eb422fea0789f2c52d6845968a19a184e02b2822d6018ae689e20cd26d43935219ff8f904c7b7d06f113cf3104051d1043b5eb1fe4b905be53c41d10deccc0857e0c0040a42be925199da97b81f704742c32e51892436a08c2191ffbc7fa3ec7428c8ca439437b3f))
(k 7 11 0x84b4541422855ac047202b6a7d0502e4a182ce4a0d1507d4d2913454141c7209d942a02028042aab5325a251acbf4264cd54926bed150da26d30287b7f50febf986e095d42f7ef49ed27031b)))))))
(br 195
(br 51
(k 8 14 0xe9d56200b3f24e0f0147c0f0283464b40d1d43c755f0330d0f2d5f103e4e268ce487f00474cc0093a4cb81b010a61f4a168caa83e00832013b03cc7c6340cbd8841f41114047f455a76b03c1b47c441416a285a24a987d28528f94c23aa8d87808362d01bef29908361a06cbf4065c2f88e5f249c0c13c48be1385cb81a1ddc8bf270343ccd9c01578669a3bc04b9af2706b271b0d25d5e5e60f2d15)
(br 60
(k 7 10 0xca420a3908dbb414b9129a320284d15071c8aa0f0742e4e138a8082a4ff5a8eb62093da3fa1db4ba6260a83968470bb6954040c6c4d0011f513e40242472e118894f1075bc46da88fbafba952af1344daf1541e032113038415fed2d00e4701e6468208c4e5c84131d00e4a233592effa00b78ba8031302d254f7614d671f)
(br 167
(k 6 9 0x217b72e058340b02c84fdc2f101dd30d05a986f10d04d346cbed9c33da972d200a5c89410b2e483760db825a97b82d4c10e08d64e361a0581a8b1b4d2d)
(br 187
(k 6 9 0x451b5447c225369c0781e68aa6060754dfc1d1b46745116bd63fc45afb1fa517d760b0b41f894d042361faf07eaa61fa8d869123fdc925b49c1b8682fa7bbf884d2dc10863e890b0fd19)
(k 8 11 0x57987924228f8280fd0f086051f29a2d280f31243d4c5525c3c6c0400e58050d0e5b497011b043029683f484490bb68f9384606cb80a0d67c88eda07e93968c832518f81a29deee4e40d029088a02d147c3202d606c1fa490f045288f888288a1548f2e490f0102d47451da361f05147ca7988acf5eea61f4a1788491b6f70daa6248f8daaf068d86b535ff5f024f7c497db6eb9202d13236d01b33230101fa471b0d972703)))))
(br 204
(br 60
(k 8 13 0x14838285a720281fa050b402bf9a68a8383087d285a0ba68a8ef2106938181d2483a270fd29235ac0f03391b0860cd1a529a0e3200cc2334d2d68c392101e3fa02aa80a4a3a0c83802908981c331d0064e051c97d80290898334d218e83a0f1fe01c6403271cafc81d006269ace00c9c7205759bafb28c0ba6818032702908a5431d03af988201abcc2ec2308034d518050fd19908981f7fc1d44c0ebe335f96f91f)
(k 7 10 0x14c3e9411c3d7c40f99192c4992d0865c43c927104218d03e823fad603e4669a1b53ecfe10ccc1e5c24bf81c0797fd7d2e723a520a61f4a045b49c0c24c6aacce2e43e4925a0787dc740dcc28d6f13f01a9e20f0dc9f27d1f70829e2612d4fb0b4ce5c4687c81d07334d15))
(k 7 11 0x3690828e4194fc412f1071ac0501dbcc3f2ca42320288d6b3903c0a86969340c19c743f411079c81425190b4541c6c270263a6b074943f41541494256b056bc21938e40ff886ca220ad242076947346028e4431d0a24e06da0c24a432bcc3ca47219071f))))))))
(br 142
(br 105
(br 144
(k 7 11 0x40167dd4ca28021e6114745f879a692845116166422a698346ce03b03465fa29b43cc0759c8ce4136b44bd1bfbaa8454fd115fc43cc043c21d2ed642008eaec54348132d5ad79084a93d57ebc3d2b41e72e463a04cb45f1dbb27)
(br 158
(k 6 12 0x4d28cac074bcc3d4612138549d8488a362b0f09a3e251958887e80875f9132fb16b3878364e0b44409b3878877f270fd03c117f044253f48c116b)
(br 172
(k 7 11 0x741f39e3f03a2acb08bf80eb2934442387d2804269dacc5411996023a19e8938f8117b0e813dd84fa2f65a0382a2e0f52b8ad11d3b12a2556c954f5c5608ecd8485dca9344508bd8289c15011b)
(br 95
(k 6 8 0x28d765622856be74a08b174a010f134d60e8b4814d05112ecbb7b0e82ddb02225a14f70550939c6cbd41b25674d15)
(k 8 11 0x691107ae826b4c09ac5422da8a3252b0500f1d4701011a7abd908461da798d2bfa3a4e09aaa6b11176562d484452b04888280426aa89a5a9357703065d934cc349a90ef6bb26b58a833af1a4b521deebc8421d7f4199abfebddd9396840908f8354d97485ac1f0504769568f81e36025d938452111574045143390d1958283a2ec3f45474a0791c062c5d99842d6114543e349324a0b5a444ac1447012bc2dbb276361)))))
(br 106
(br 168
(br 167
(k 7 12 0x1440b06b7d87c511ff0ce17820681a5ea3066c11079d4b48d3022d2163fe0681a3fede6a5037060e0439c3e41618e0c6369537f11dedee16ebddde3fe089bec41bfe8ff80f67c1bf55481a0eaa6d92f8208b29ce2997bd492a43c7c87e4e73602fb4138588860b486a9c1c09999e73d28e71385a88a4a6036cf82138e6a3b61a2e2144f360f901f551270b49)
(br 177
(k 7 11 0x5100a98e48e0d2520a3b43f4464939110a4690a2a62287caa8086922a9d299e1ffbb43f44622a49c87808b0b072aa22353f427e8cc7fd7c403b7fb874ac6c197a83fe01e510fd3f58dad670d387ed470d)
(br 197
(k 6 8 0x1f08f5a3fe2981f2ba36d455acb012b42b49ebb6cf821a1e4280f985dd3a8899b609ba750b5d11)
(br 97
(k 7 11 0x4703ccad4706a28c618f074cca148462076c3fe661b964e43866051cb4853271ce9872be2221f80eeb60ccd4c2960d4c012960ce41a22afd960fcb1c7a8835314b06720dcf5d30bf58213d4bf72c234bf47fc1e79ea520cd4c720d5f10f)
(k 7 10 0x58ca1b96126ac4995512b4a306a8803f63ff06ce1b961e0354439cb00ee56d47fc147222be2be0e4442b5153d414c0452c19ca7ae9878ad5327003e59d3451454f50f2b451149da6c32d68593c7a842ee80b95751132c33a2cd944116954c725f60f90f5f13d)))))
(br 177
(k 7 12 0x6bf89246106e0ae83390b086325545a45428cd92a0f6ee2cbb51612ec3e4944ba55a4ea220a1da3ec228c9419f75143c3e4251a61e25451442fc18cc94853387d1a9d28a2092d229d2892be2a22a1a45f36251a8879ba0da8868308fc9dc859e8e02528360d87834221fa43a942954c3dfc453044fc3f48c114939)
(br 174
(br 163
(k 7 11 0xbd90ff2167a12a169b3d14eb4538ff1a2b60b9eaf9d982d858635f943a9cb8a244cd8ceab610cebf27f90b3d2310e1fcd96ac27a102da773d53033870b3081f9ec3cdb190847da8e8817530fea952047dd7cd1f6a2da32cfe61f53d296b4042047c54432bfa9bdc409182cccad07d7ac7f8530894c7d8409097c85281655f3633b)
(k 7 10 0x16a7a13783024201f8302761a51c470f30ca0f9058f88761d4ee56d444141b704941b4954eb4059851cb107992a2812abd63fc5b5f3b30a3a228b69d8a9823054e3fc56a2af987d288b1a6b46912ed35a8a8e0c6d2a22a0c29eb9628b18c253ad0f01))
(br 180
(k 8 13 0x780a9a0553441c69843c059380d151242e4f2a0aa687203f44cbf62044d7ce943cec7ec0a8496d277b055340d5882aa61e03f49c496d2a808270047fc7213cfa8694a012967d497bfd5311401210cd4c2c41b388d6715616f500e1a3914a1a3913004840099e5c3913004554ceeb405009820f34c8a80287ec18ad97232fd9a6604adf615ef49276309c27950780430878c24e088021e099387e91827cd089845f1376e14cc09d4414021844c12a2a9d2c085315173d)
(k 7 12 0x735a5282672b64089c72220cf33815d1397e720a5fc4295f3016302eda3904617271b4e40209aa227040d7b86e0b387932514525d16152fc943ce96b401e0fd8129271c80a8799988a9fa55016353)))))
(br 104
(br 168
(k 7 13 0x2e9a2a248543e45182eda1ea608c1c140b23852298bddfc45a87c8515553d32487808ea5a96acf53d32e5c04409bdc2aa6424e1f80e22720b85387c57e4058f88b8a8154869c05aa8f8c3a08672b7511e5d3ec15baa5c5b11838750f7173b1f85b0f8c692221dbd4869cc107b50d)
(br 177
(k 6 8 0x368da41b4e8da34a043062313038287e2114ea65ee26ed4eba6490574404d11243c230d39)
(br 174
(br 214
(k 6 9 0x76688f44c4436b44b55b0c2a20f3d1301ee9a2f4a03cf41511c3eb4040f54c84099d527440b87d4f481ad0127)
(k 7 13 0x9c173f8044ad7b049d6c0f1449c17010151f5015f90424e019b3d0bc47f29c2c7fc015792b7ea2008020985e96fe54eb43456c455f9b4f43b9b54eb44734454d10f7f511cd1150b7a21e3f74a0796c0ba9d6808409fd54c848124e89384e5a9fc2e010023ea4eb622809e8b0ad5441e0a83c04f45f8b8fe04cec5e31619ca52d1ac7ca8b08da144849c170153adaf58ff0ad15016f9))
(k 7 15 0x13872d9ad2d8722217e4a127043e94020060c464e05ceada391101e634dbd43469918762eda4e369c80b251b70436e0dfb89adf60693417bf7135beefe43a8985c51ed81767139282e6e3f629c34176d7f509a261714e1a0bb6bfad7ac7f80fa31141e1a09a684e490bb6d7d81e3fa2af9d28170f3154921e4501ad53))))
(br 108
(br 94
(k 6 9 0x102561b150ce2a5481cab2d9bca8ed373f090aa1fd90bf126f5630556c06845542aa7f83f2b605c8457b4afa81b83022a121617e6042e01bb7ce876b0f9)
(br 91
(k 6 10 0x1740e5580ebf1a0081c5c04426345f5b024018302634b63fe045544ac6161d83f402c6b59c80b9d9160c832d85c0b9d8cc8a13c0c6c3a982b424672b13c09161c14601552b67070d)
(k 7 11 0x27091f74385811072048d6b0be8ca82e0e62417061081666d92a4ef6c0b8a80b9d8a8fd80d8ec343b0b155567012b601a2e77b72a4081c05aa8951415f8a35091546c3404b3858ac6a6868afad80a8494ead2b520ec0ce5454ac438ed9c06cecde5424340670e2a1aa3538db5)))
(k 6 7 0x1cb18841a9685b2d02f7e1eec23e06d5b872705a16ad8ac4e954c8d02c542dc3d485a0f93509)))))
(br 152
(br 118
(br 105
(k 6 11 0x4cf66282e53dfcdf92a53a6c7cb095e9542af80a60b08a7ad0c8249c5cd3814390f88b7eaf611103b195c89934a70fb7b80cdd89df8a72b13856bc94b45c9724a5c88a28b9132397)
(br 116
(k 7 10 0x174220bdf9087982d178ce869151c8141705cbdc724901212b2743902a574e26a6004ac1e6004ae9e3c03fe2a0d5d450ba2a1a86958ba05e29f6b56977110d41508877111f1276fd3ecedb5a709)
(k 7 11 0x11a07c9a91a09cb48dbf9af23c6a5e611f5ec20843e4d5bc47fc170b457fceca8a60a84b9c6df81430f686a048356f31f79d5d14c2fea8c84d4530f8cec68218d173b01dc3f386189950f714c4629cac680d1f721e14129dcaaf86a0361c68c395b7a821250fad97eaf3087048f251be4beab1028324a3e761c827b113e427c561af017c9dbfe93e586fc0d1f79d2d13)))
(br 108
(k 6 10 0x15914342658cac140d5a80a95869f82b45055d1ec589d8cc7e022e0281a0ac16365406c6a681a4d85bab250543415ae89f6056d3d736c60abe17c2c0d8687f563059b8d7b21)
(br 116
(k 8 12 0x3f2d80bda3fa04e9f72e158022b3f05631325605a703ee23610ee1c0cb1e882b050684ea70ac141a5a044ac239d977b13390154bce81e60971f7235f4a9584aa286849fbd872b500a7e094158dec7b19135d0130e490321525036261a036c6560abe09c2b0d8ab082a4a06c54340458cac14b404e02be357b0126a2fbdae8225f1847b5f631f70a17b5f011052b0c2c6870f3231303d9582b18a17b0052b6307b4f34f91361bf03bbf095d08e8a2b019b9721)
(k 7 10 0xe412dd819a39b0143e49d6119dd612e05d12d11139cbd89a30808b835611842e0a8338bb0929aa681f20cbfc81f2088641b632d050ce7a2ff9c0f1870996b0bd8357b0d4f6ba0d30f3a03686870bdcd58dee6c6db161c6a7b139721))))
(br 97
(br 106
(br 172
(br 166
(k 6 12 0x2b036aa1e0a8ab4f937b8154467ea1a131a1fba02fd0d2f50f3ed880d2bfec7161e04be87981e0ac34bd418e3c121e60f22b4a38090df180f91a0477499d00597ba4ae48cfcb97fcb27)
(br 158
(k 6 9 0x22b4f8c1bbf0169f6d7027872fb1310c8f09c39d80f1b088bf2f91477f06561fa46138ea091d5fdcfa229a4ac45244a87b84f12b13b9)
(br 174
(k 7 10 0x8a1613d5d43b330228a163ee09d7cc0b2f9d9916540591bd8458308b072a2cc8b063ee11a6def4c450269b3db7b8a6c65f20be9eaea9511edee6311edee1db1af99191f6608f1ea54f545830f204238febfe53e409e28fb1fd3b5fd0667a32c7dc5ef3a40902d3cb3b836f70278979baceb0676194deab61d546760b83336343)
(k 7 12 0x5fd953d80b0fd5b09032c1b7b878cb6203efc0f65046cef7331e4289dc507bcfca54490f23d0c23d3c65486ca0c702450f2182d6c0467e41e460681b3f22487a291e86f6ba0ce1c45950298fbccc1df833816510e46335b05b330b7b7f))))
(br 182
(k 7 12 0x5b418785b588784401272fb16c0276088b64e92720813b018f04906529995a464e11fa64617d2b5b8a8e0cf4c17ed68ac3c469d809ed9c344aa788272f71bc4663ee007bf7dc18fb99ccdbfe0409088721e61c93d8876330cc77a623ccdec04e66c63e8655caad81d67545476304b481567588636906a3d680657ff772c09ad27010b)
(br 167
(k 7 13 0x5a78816be05cd8e70d05c1807d4dfe41ef3634c0b5fadf8af83f2019b5f90306ae6da4270b6314d1429b386c1c08109dc02a7b20d0026ff0f30c61e64e29b385999240b0337f1f85df88094101e6a602760f601336745b9)
(br 202
(k 7 11 0x11054780e01b9042c18fd296202a61bafa4697c3d9d6201045240997c806e42c5a4ad31cc8781e1114a4fd5cb4ffd97d8135fbef78a5a31a4630f238b833900ee0d563c048e0cd1a121ee8c143301670d)
(br 82
(k 5 8 0x1a12b79872d2952944939294a50d9cc18323f21e0396910ea68b621e06f75621a4701)
(k 8 13 0x2ebd88e0242a54630f008a500a98021ed9d3dc012f7b97f103f0408dca494a2a4fc2772721c9720a11bda5447017f3831ec02838f6bb7ea3db7f8398f5c8fa8bf392e92b6607918b97f124822728a3dbf98050701f7a7ad1ff8360f3bf39bf5830f70be924adc87a46064840d2486c04cc3da1c7a461d40f23135f03242034a6420266dea1ec723ea1ee1c92a1a03e1e015302646725f61e8cc0ff5551e26602874a9d8953b1a6648a0991dc87a01a021e2ea959b836f7))))))
(br 116
(br 177
(br 126
(k 8 13 0x1534e4d8fe266ba066f6ba9b10e2600a9f226c20144e6c1289af8ba66deadee08c7d41423ef520a5f2152ba3ee3dcdbfc83d829bfc7d409943520a5f2016f5d30040e098267f97b06d863c20889c97880f30147834dfd4458c25035544511a7050a94fba71844ce4a724504349287f53ab3868d27f50b5d444141c452a5046f9608e5a62204866df2fe6bb0629e3c413904a8a12c7b825a11b57f40f4f36f70558c750f35d35)
(k 8 12 0x4a87e9f63081dbae982f16f5a75fc3811235f9465e6f60bc69c297b0b408a7991b08147dc4c19c8cfc31ce84a1d9ac7d48394f147a741a0b675140f276b4fa4626ba08ca40508a2361bf8303c16ba889c93a910344626f60e2541ee009141b37421fec91098ec3c5a41a11e54ff68a5a06a9b3b9108f0f135136701a5e2e10b5632d6c81f763a3026ce1a76be549849d4fb6b80f30029fac78fbb1d49d94a05132341))
(k 7 11 0x130453f7b0913af60e1745d83bf0bc4042601e6025e22e81e6037e203cd3cc09a145a97f2742f81e741dbfaab64424090c7360204d3a9a08068d8337b54848281647c8f6871f51a65a8783095d019c1c0833ef0cc24225aba017f04c54d3da94e8207dccc054c840123cfe27584fe5d8310e469d39130354f38f03822ae9f8482284ae91e11079d7b29))
(br 104
(k 7 12 0x8ce4ac1195e98020923e33acb1a14dbd45aa98a91e29b78ad48f4fb2ba7124249c9580539124574c03f2ff22b23a90b50f0602c641a9f620ed439051f7a7210640d4134443efd8529f216b612a16129d8d03c191101e110443f4d1555b2901a6e4cd88722dbe87e1ace56460e1249cb60477eb6c21697eb7a207e79c8395005263400ad8031a068060c08cab5e045349157f)
(k 8 13 0x1da7648a014840787e9cd18d2a1238d100ee83c5484d054dfec8c0137419908070d4858d84215369d902d33cfeaa82d9d13dc860514542d5482a20d7c660541c6705a4266c6c210a9b4ec86e8106f3a4ad4c18cd145519ca7034609cb4a61ee7d4a6ff604421276909ce40f530caf91b28399d36c4391adbf84391ce899b22f99e8c5f904f7559b830b4cd145f16ccf36139a2695f2d237b29))))
(br 92
(br 167
(k 7 11 0x923e3f22e4af2da753010eb77f72529a1375dedfc0ce5643aa4037159e0c2486e41581a06b38424cbfabbeac26e5ec538175ca93ddca6ae972048282e0985f33959093a17c8367b52109b95d41)
(k 7 11 0xb953a7b53d84819c2485af6a338052d21c450567b90425baef6ba01ce659c15eee4e41181b0a4696af8728f67029cbc424319d8296af80a0857421a70967b904607cb9a7b82dc3b9c2827dceb9847b18fba34b137981574ec02dc91c4cb6ed0407d34b5130c30e0fc8c140c6460a453fb90b94505cf7b5d106308bb3c13b94d04587d77b7f29))
(br 87
(br 167
(k 7 11 0x5a8af61080f9817b1fe4c22e9a125fc3fc809080bb0bfcaad6cc0f0fe9b4d250db134bec959d0b0602c7f4d250044d0f11442108f9283e4ebf20089a450f128024f0702138112513a7b802e0cd35b251115e164f2a0769bb65f85330ce5592acebe30a01d34abbb0f00f56038c876ba22ace94940a42dfcef5d801950b5327171d)
(br 106
(br 163
(k 5 8 0x7205fa5309b3010762fd510bf43c238fa83d7fccb07c7a886d10af83434d251f)
(br 187
(k 7 11 0x38c9663e2cc7c528fc0afc88f1344d6ccc10c7c320d887631e0e2e0158c0e07cec899b4f50ce76fe20864acdae9ff8abb11f608bb6101e30a76fe38a00fd431f630388f7f329845fc40fd8a7a8580e10c1df40a03d5443b18f1b83)
(k 8 13 0x49ee2f880ec063cab1f454f5853e84557873162691556141cca8fd43910c1c4ae2aad1617742fa55447d5503efa0504c7672be2ea2245837ec5d5a7a872b30441c2fb23c729eabeaea2af042ac3c5bf62cc12fa97e8023923c1cbd4449985c8ebe37608c19d7ccec47063e428463ee6f719898c1670883833130397a8048882ece0ebe29a17e87205eaf8c47b3aac582223e580e330ac3f4ab16be207e82180c181c5c01812f5450f)))
(k 6 8 0x4ace00b0a68bad4168940b1f616bfc81145617b093a20172a75b11700bb15b1188fb11707b3)))
(br 106
(k 8 12 0x179a8846548506efc0ece2f80be742ca809b300be742cab7f97d9e0c6300857ba52806bc7fbf19c85950377f37e176772a13859798957f04382ba13070242887d95f02f7d977880821d98701f212008da6b389d0f9004ece7bb0025ee1ff9d3cc01851399c3654cc0ec3cc0ec3c5bc50f0aab7301e627e755858330633b530dc788081ded84a6800a99dc3b38004ee161c33f6d3cc013b9b1d605b441a12a2e60b61b0a2fb0829b3b6ff0411fb3bc5679517016c62fa54ac011b49)
(k 6 10 0x18f040953027457e40ed4dcc5c0b8080cd9c3486d43fc18006b5fc34cc1b198ba762e9a05c179f50d36506810b92a93362485c2def3c00bf802170701ff015341b3))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0xa0000300000010000000002000000000000000, 0x2042002002aa8002002002000000000000000000) :=
  (br 103
(br 120
(br 98
(k 7 10 0x2843fcb32212c941fbc48a8580e098e7c6155d0e607bf4b8307305df979889f4187f9640befc0e4a12c94e9b700fc603dfb495807bf15733512c1b25838372fd90b8a9609974962583dfe38baf62981c04490de242f007a49907739f3d)
(br 92
(k 8 11 0x1d0403897dea4a939f6326c49cdc3df82f8701e0c477b3ac0e25a3a082b0703d41fd4944cbec639b879f5d27c17987a9644c8551a4ced1bd7f4b61c3ddd926de1fe0941e2038aafc83f127e809690f156f73a11b43104c1efc9f1fd07a9247041474fc3e585f9feb98c52d9927cf23d253f14b0131fb178882120bc44c3d09d652ebdc4b0487b965b8249c16aca7ee7dc38094fd071647e21ea496e4b476d5dc7)
(br 83
(br 84
(k 6 11 0x1d73e12d7f40acbc72d336e39afec7c409706827b6f50fde6c598389968189600cba5a262ebd8965d412f3ac5d7b3d)
(k 8 11 0x5e821266c9e2ae0bdac03473104b3e2fe819112d0304b9f0b40c4cf44b12e7c061e7141d5c4f8983e21e44cb40c1d65b3e0b60c9e206267a3ad46c604af38a0eaedea7e20c4af8a009388eda2583c89968180eae2581504497141cf4fc4134182f6b02ce68e6204b8f90fd00b5ab80f881898020cb597e8e624b3dcbc70bc44e9789288e06784038c889336e065a1d849ef16e5b125e25e168e65983358157371a39888327c8938f1e224a38136f50fd40b7fbc7893d5d))
(k 8 13 0xae078bac203c0e44b41fe05806c22043cc5c7891c3c05726deb1225a39f8899882626c3d61c26dbe448948c382cb40b489781201dcc1626621ee1c7b4f9146de3dc3d0a44f6cc8707f859913143fc9102b7e0713730bb064f90ba827b0bfa593f113ed744e1c7b0ff2d030a2ba04fd3596ae89c38f61fe175ee44bc00cfc5ccc23d87f9898e0789f2e610ac2bf38e063ad3e4eb012840cc53adac033f1c73102fb4f9732241b57596960a07c79f3dbb))))
(br 112
(br 162
(br 135
(k 7 11 0x164dd160b26ed2394bcc913705ebcb8b927187ec510fd9cb82b203ff8222510900bcaf2be25a1fe9770e16e083ac884f85e4943709a4c250de4e7cc06f0af21bb4c886f267fa560cf94573715d525d093ca370105bca099ba798a91f700d7fcff86e2286eae37cff2b6872a28fa8fc425324be22f5e52d5fd82499f684f17fba957c53d)
(br 185
(br 87
(k 6 9 0x17372505a373177fe3cca74f814440bf145e7cb9a07fc9c484ffb14b6641bf08ea3ab7dbfdba41b8fa8299f90a43eebe14946282eeb3e36a0425afb03e549)
(k 7 12 0x748085f1208926024fb6cf9a945103284e9b709f9109a4e1c799f35296e488e2ce29d2a5932dcbcc0bcdda532a5132a2065b1613f4da0634a4f040196816ff601c2bc80fd8707d4afa736cf9872a7db49fec07ae29b6140c2e5e27e7fc9fa3acf98ea0617e92524c011fc8b39107aa4e7e1c0bcdda423a3cc476d628788ea5fa499b92cf989bdf12c8b94e1b502d2e90f38a6d8525032b))
(br 165
(k 6 8 0x128540a9284a74978aee64b415c9457be0bcfa45a264bcebd4f4fed26348813b59bf8ae590303fa2905db85a12844178be1692f37)
(br 125
(k 7 11 0x37d53d2ae2cc0c15384942c818ff8e5250fb69104a4f2261673f0e47c84a9f60612bfd86e5b9fece98f92d6907292cf96bcc882c82e769f605cee140c3a5b4ee7c0ee1cfe42e571cb227297d4bfd874b6aba7887f2573967ca4728c5a9259f793d)
(k 7 11 0x5982c1fd86e4a2252a289f3fd0b805d98f26e4b0227ecc268a458da1bafef24ca4a5e7ee1f60ddbd4b34f101fd0fd2f29126fe2ccf67c49a281f7ca5e171202cbfa5ea22c39160a67cce92397a929ca22c58299f30835f68fb2f5253f70fb09b3b9f0a91fd24e7cc332f5411fc8c70f59f2f8905)))))
(br 138
(k 7 9 0x322919424ba1df1c2e89819a81519178b35f103c54241da125f33fe43e29ec9801e302f3b737d9b26120a80879262f30b401dddf19e905404a8bd6f2152901e9f21025f21f0eba6386e159b019f)
(k 8 12 0x499b1fd0569c0c6387dc014fccd807f9291ea5bd69e7ca900e4c0669c0d0c595294b02151b1314e3a5534e0b3e0fe83fada02a1ee32f9a70300081cd8fe84c0ca1d39788020050c0c1fd345534f3e36ae06e632601f4800c6dac0f8cd80d3856a95d9fcf1ffc2200cf4d407a0bda7f220f5b4420c546427e8a8781c9892410085ba4d381f484805430fe69c38db69c1b08837c70fe61e9c167c32a9c3c0df269c641b0cb68240c548ca4cb79f5d2f)))
(br 118
(br 165
(br 167
(k 6 9 0x37130dc2c2f5fb02c18ceedcde152c732442e6fd20cac6266a018166235012e78a27cc489f2913793)
(k 8 12 0xeb09f8c244df8c12d5e4666dc32cc8966d24d95444cd08967e249ae85bc297c8f1968a32f0a32f25899a922ae13a8c2f1f882f115d0be44dcbcc1aa4d9499b70fc44b65e302f14fc94ae82f3565112d8b0de49e2b98de1605d8cf2e912e044b0502f30b7f505c170b10e46fcae5f5e20b43fd243512c6648df97865c724e455c17c8891114ff3a42cbcc3c9f89d3225a6e4a35485279906e62d0d627c26ed21233fe1737255191227eef857cf137932b))
(br 135
(k 7 10 0xbac632a589809931bfda048ee4c0fc694c6ca75134b310fc4918b0146a00a1b7a801430ccbfaa51d58d2f8c1e5949456bf6ae002865d630486d793953322488486eba0ad7485ed754b7ff)
(br 185
(br 162
(br 98
(k 4 6 0x5effe6205d2fb8735130737ff8391)
(br 142
(k 6 10 0x14e5394ebee075490227da7bf687ffed0a49665d414958eafff96169ca56253f1205060ce3e47ff2ec4c1ea9f611da44a3ffa9c4b3f30a5a355d)
(k 7 13 0xffe99911f885e7f523ae82f911f885e17a3c5fd43b475d870678a175ac16dba39b8b76bcd0af7c9206e9fea1911d46e161bc99fb86b9901e36e991d4951d9a0951f55ce1409efe9e43aa386b3e763a83fe6b5d2f01ea5fbe09cbf36254a16e5e2f38b2644fb28fc4babe248a7dd22dd74bf24b4099a95c5d2f2b194e51fccc8997375027739f5d7ff63)))
(k 7 12 0x5b87c5d403cb3286227dac9b0fc53ed0a3ccf818794331194d65d35130628603572f11361f8c28180295a198839b2d085cd47ff9d0bb6e21968f200f4bffc8815e5886cb221b4dc05e91aa4dd422c4526567e2aec63c94e0d44cffe2216896dc9c2ea2c4434b2974e5cb2b052f))
(br 125
(k 6 11 0xa94b06d165a40f1f22cbfda5a7425ade7c2f13a58ca94b132d03006c6168dd2cd42fd838129ba65d41509e957)
(br 160
(k 8 11 0x4997c895922659fe97f4cb2eb1a59262f51262ac6a3090124b4512c13ca65c58cb2f32cca964a012178e3a58c9722ffe0484c04f2a58ae195b4be2c1d7a55c6d65994bc9475096ea090b1d2ea26259e645ffcfdc3ec058fffda961d52d261d4155d4b01fde54b090b2f05d7ff4b0dcea1b8bf7538e5e263a8ea5e24d7ec1d5e2474c882431c4cd41fee59cb9a65c498c15b9645fd4cb4fc9469dffd2c09094563ea056c69fabba10c64a2b752f73)
(k 5 7 0x1626c0d4c32a58ffe122587aa4cbc09168734b2f91))))))
(br 110
(br 125
(k 6 11 0xdc9f0185ab313e1fe8a5f2263a44c7489bab80ff6f57180487f9fdf68c5a71fd9fd48eb38709e23f12ec3c293212297326e0978e2e7f7d214d8c91688d83b874b9f3d)
(k 7 12 0x6b02e2a07d21e8dc1915024911be1216f48f71dffc143d76d9a5827cf625062ab30978e170150b4b092f07f8915598259f1ac54122171c2e965f7e2ba7c4b2f0504cc1818aacc0bacd2cbc64fec11c65d67a2846f9e5706edea1fda7b85afd80bdf02f0bc73718ee6190cb8a1f8d9f59ec281502accbadea0bea53e4b3a19331))
(k 7 10 0x1a0dffc0a44c027fe90143a5b78cdd2d5c0eb3e965e2b828062f193fb12c2e928567c4fc88cc24724bcc4bbe1f89d25e66eae921d57ec3aafde687ff850ea4a7ee1f663a15cc1958d7ec371fb9ce178c0dced7ec37851937c1153dc4be1250050f1732b06450b9b143c56a45d379331)))))
(br 101
(br 112
(br 87
(k 7 11 0x28c646dcb7588ba107f20a090ce59784fa2c6685d6fe01a442a50c8d059f2f0033efe3602235e68db8f9c4fc0817aceb089e3017aefec0abfdcf2e284c88c4932325a064e5ebbfb065d6766e54a240a2a79f8cc5eb754b)
(br 108
(k 6 10 0x28c3fc2d959ffc9f1d6567ff594527c0ba5f18ba1e5e05751b431dfc0dd490217f08bf67d40f8c2f06d8eb20b998ca58170fb7582e3b199f37)
(k 7 11 0x4fbff9da66ea7581fc85d2f8cbce33ae153efe6e10d7ca30ff0ffe1fe1537f65603d6dc9feb7ff597503f9a72eb690c8701cf8c787394dea3fe39d606d640ea6feca90578e7f33ea966f22019740328ca375b69d62b3ff88ae8486e0a4df8c3ffa7cdc16eba1ff0e374559f5bf80b82efe166ff40f8c2c97b82f3a105d671c64dc1e40f8dd47536ca55f37eb4b5b)))
(br 118
(k 8 13 0x13a5a2e85caf95f03f2772a5adc331e61abfd86a1689c2b9871d0978cb095b01fe73cb3f032be2e968f22fcbc65cc4e8c098063497b7a9f88e639a5ae9b62e10f6c6210e7e2dea09a7c8e62e5faa2d9845a0f2325a7e20b25e65e31064b53e42e39afe287e2fb48b70e1cd7d0c1fa7f84b5b0d67e27fc62147e262cad8c96e39b85e18d2d6c2f18cb4f625a1898852f0d6a60080653096950d2d6c5285e3ee294becb544f60b71c39afafc9ec5fc54313e375)
(br 116
(k 7 11 0x158544b8f3350f62aff612cb66a1589c2b987ff0973e0a024962b350773eb0ffe3fa28140eb603d44effe26ea3f84f90ba5c69fd8075b17417052278e5b0731c04b7cadbfdf8078a8ba7404532d90e0c8a8152cfe40fe524b13810ea960e128267e0e65a875d4b059f3d)
(br 110
(k 7 11 0x729eedb681ee3b693e43704e7b1e2022d4b01acee1cde4431d3e4022d18fda179adca9eb0f0a7a620b52c1ecfc4be7c3100db60fb03d47bce8a3f8a84b092fbf03d2fd4b0476f94b1502410e2edf33ed643a5978c83d4b18e973e1e88b42912f053fb)
(k 7 10 0xfc4dc0b4fc4dd2c791303025cb370717c0391007227ee00185739105ee1fa7b06004f4fc4c4051d6d2960392de407258d83d590fb81c96033e2586385d4bc63ee2a61cdcc49f0181417ccca965e030731f71761cbe7c64fec4fae92cffe1fd8ba35c3804dc0c00c8807a31fdd486b8705c7f63b0137313fcf)))))
(br 99
(br 112
(br 59
(br 177
(k 7 10 0x2f0fe4779f0526c13897393e0a9fa04817ccfd382805255d27c0a021e177445e0420b4e028bd7401484be52e7df42e92e0416cbe2433e0a25974bf8c519b82237450ba0fd0de9d140062cdc8435045babe1962cdfff437e705eb)
(br 87
(k 7 11 0x13e0a5e2200411c7f4553c407f735fca43c05eb0545efa121141f7121b8c10bc9fbf3dde5e7e30545e1bb8ce56f9f7d1ca6e1ba280fa9bf282f5a581fc97bb9c2c1793edce7f31a178424f90fb89af8574f104c4f15789371b)
(k 7 12 0x17c7297c9f454213f889ce2f87ec3c7f7db703ec894700520854be67df4a573f18729a9686ebfd6961f4b47d153fb096fa151c62df75f4b77c0502a87e54b3f9122054bc67dc3c2f1891fcb75d25beaf97817bb8785e07a2cfbbac2f05e1e7ea11547af24469487e2163b4b65269c907d7f2f8f55f02129c0d3f46c7f7d2348d0f50f1509)))
(br 189
(br 77
(k 7 11 0xd28e23878801d527d1f748507dc1342251504ff09e9b9c61b478915c4f8fb95cbc4cf0fb0bc4ae1fc7dca1571fb5b07dc131bab9e8696f91a7742464110095d41a305b81a3064b2c0d1f09bf58579f03d1e600b5e3d75ee0497b780267dc3fc092fb6f510dfc212e7cbf4442d8ff5bc3f9fa85f063268dbe046f9f377d)
(br 83
(k 7 11 0x1f5d60197b832eb350761bd4ecf53c46c26f3c4ac1af5437361287fed88d0bd756cf68c39cfe4f427cbdf4fd41fcd38b6ba0abf82f67ed854719fc9ebfeea82390c681fa9d9ead97b8426b0e1f5ce4a26eff49bbfb19b7fadea2a3d9123ee0bd749f4b5b3d0b)
(br 89
(k 6 12 0x970a2f1fdb6e2c4d8a3cf5fa4a0e33f550eeb9c470fedf63cce75103d166c03d1cfd5ce11c3e161cac8d13c42c7d07dcfe42f4f886342113873d)
(k 7 11 0x12b9b05831b33d0f419609447f64a0066c1f8d99e9580f2b0a8194f13d470f1056738aad86a1f78494e7150b05efa1aa7b800dcbe8a87f813350321625add99eb787f6a3239ce1fdb940f57de12508e1fdf384c85759b0d4350f58709efceb6561fd83f9e700a7f3ba11e50bdba112ccfee8c0ff473d007e0b78fec0dbf87ad987297d83fdbade0f506d1cd403fc6d1c0b0f53f91589))))
(br 215
(br 53
(k 7 10 0x403679d242322e8079e2f02aba0503fe2fafb91ac12f12f701212b00295d380484190a818d8455d03c0c2fc900daa1787af87b5f1756c5d678ba0b22518ba010f8d2b174062a1220b747d71d7845050904c83d62080cbc444f480c12eb010165fd4497a9d67fa03e54b)
(k 7 14 0x73656ea29c94122b3f707f3220189837aa5968165f606c0b3f915e70f501b2d21caee447c80a13227f202a1fe366a8f12144ac3fb0ace32d4745003dbd5c76e192f12587eb925a4680fa19b0fd43f56fb872bdd0031b6ecd83d79f7c0325fa27c3c57042b1465e25180b241f6324fbeeed09c604802561e013c2331ee1585a2fb8912c67740f15475f))
(br 176
(k 7 10 0x9f03606260085e03d5ddb0a0605e360b3e3fa0c8025e200451190309a733c0a87bac257401f286eaeeb38c6a2b85ef8e35f1d6cc4d9bbfe84f9be08062dcfa88581badcf95c0941d50101eae37fd0240fb28f2859cbaa7f20dc5f3e2cf94fe437571b4b)
(br 228
(br 7
(k 8 12 0xfe6240f168ef8df2d8d2242c1a8fe6243fb0fb847dd8507aefc383fbfebda242595b3c3f908634f61cdc01fc6d2dfa058124b352fd06dd606c45f42393d43657c75e51871c4812325ee8e3ed087611f847ea5ee1b059be0800bf8836f73f6047ac117d04aba010fc113efa5fa13f42fa470bc7a2b37e38f307d2fd1100a320c8a817c8fbcfbed08320f3778d1c4fbe80fb9d9fa8c8d23f7eb379f916eba4b044051bc106dc60f12c44f425db9788d77090fb5f)
(br 33
(k 7 12 0x20883fa15c084ae902e507f30e6e474b02e9f8804bc45d2f2b006dc48c48052b17eafa7bbf882202804ac1fd03d742472f18e5017d4b0890f4df952c0106f0e9656224b402f28441e7a078b7d65612ffa04d23123e845c60965efa5fabe9ef825b827444b04b46809bc08968a01f6a2af4b051b)
(k 8 13 0x62602824c40c97ec25fd94048280921313f8085205f0afe123a48412023fa06fd70a0596e2405c4817be5f2f51d6822f3fd01a58625b801c1748c908052e958bb6e5e3e8520fb008cbf8351fd8bc71d795ae8e9213f80978862208fe45e11e1c02b60a90ae8df28f7015873f9032f2d99e81e2ab79a395f5bdc0087c6bf848e50fb04c0a3967dc64ade79cfbe80fee083ef9410a7c7ddcb7e60fbcf9f18642fe8dcbeb60bddbc0b373deb4baff)))
(br 46
(k 8 11 0x5f0afe024c4feca024c40dba41366fe020094b6e2b8c85e07c2814244302a12fe031b1fd38c05efafe87d2571c482535032eb4137f9c2c04b9c14262f1b2f53a694069600fc92f7f0153e018980a093103207db357ec25fd9415c6c140abf848fe874878d824091fd00a42620121e38cbc4cbba3a49606cc0f157f0105bbe11f8e14238bc46e240fb05bbebfa75c281516cfb82bcf125ea034bcf9)
(k 6 11 0x1286e0dcf79f952c014f794050f0909609c14f706f6e09d100407c582b878af9476660abcdc960417a9e9c625a8af88e9210c17de99f250517c01e083ee8cbc45a384b8b37451b)))))))
(br 116
(br 102
(k 6 9 0x1421077c2444898a1db16ef9f883fb2512c0f072b7507a1e2890ff2842081ea0f8aeab61c2be38aa3112099fb88a7980a87cfb88602878242b211185082133f70827fa20ad8cd082119275f)
(br 92
(k 7 10 0x4ae826e92d8fe41092900b3e1fd0869c10ef87b9b2f8d83842ba5610e438a2e81fe024f6deae6420a76f5737b0120795b996d0b7821085ec1d8796b9af8a8b60775ee82178cfaf882439be67cfc454bf90424413f8773eba209be44107edf20e5a4305e2097f87214b)
(k 7 10 0x20a84011fd3e5427e220ba815e0a5824fed15d0540a29a08872fb3fc81da0cf912871f82d482f505750bc4a5439d82b4143134b5f224a18718afeb604e0c5e2435f0ba8a056b152de0091e24430840e02b602843c5075f09f3be5f1da4f12d90e2c3a58321ec215b4f16f0843e90c3e285e2195f153d)))
(br 110
(br 118
(k 6 10 0x123acedb34b5f0bf0e28968e639d7893a916912c4b698724546fc0c01848239d808765a9662076d23ee012a75202d2e441d83d625a43172644bea25a0492e1c6b0be5ee0b057b2f)
(br 126
(k 7 10 0x4f9598c140909fadf3d6378b6ffa0085801dd1b3d21c43c68f5be5140fd06f93de52bcf82a582470416976605310732707a8dc3d89e514c5dd13f10377d079e90e13e28de367c0b0b78b1a3d4715)
(k 7 11 0x2cc6402a58968e21cf5fc2d03f4960a03f52df4bc2f27b833aa3d8046e8424631edfc960d814041517857d3978282a329f26a87a17d48dd09f884f8c8a815741f60c2f0fb2d00c3f8497c38064197bd87d15019108d09033f816c147028055f31d80b1a5e0584b6f55d012d50ff1ec2d3e4ed03fc3c00612fe3065a026fdee451476a583d097f1783b52dbe4027ea2d91b331)))
(br 108
(k 8 12 0x1be1787db9c570501557371900f0601e84048190c695c03c18014f14dab800dff61cfc5424390c69b896234ff48e6e05003630f0579f6319150966f500702767fa0ebe7e0de5f2f7c100ebf8a038575437178214f50218d69064565f2fe20a17d42370708421c50582809be5f146fe22fa7e97b88ecbd506fdd5fc50f3f50de27c81dcea4be2f88adf22a4ec04ddbc411f1415f08839f7156f736f817362841ca92f5f1f731)
(br 118
(k 7 12 0xfadd1fe82c1bd3df043f1d500fda164a01fb43a8bddab3f23ee0225946320621a3ec00c884807251da0ee9014b3105f5b1f8849421a335017463ae280910cfc68cd41a87f8ac0ffdb06af6a115370093f710e0c433f1a30ed360cac686bf20b6e9cb4310c184e7e2027180232d6be13dc75359b058fa21445421e21f6850bbabe37df57)
(k 7 10 0xe639b78879f3709f3f57375af87e213f1a7e26e01c11033f10069e70612cbdc4b359f5f2502a07a8edf2964211a2a1f8978392e7c6c731081e8c03d493e25909e807a903003c704fc52e7c408481c684faf184b6f3f1073101))))))
(br 123
(br 91
(k 7 11 0x2b8965e3d8282582924f49f3fabdc8ae3101f61b425145e067f0df0300337253f70fb02e060bc0ea79c26d3d4ac252a4f446252c6c05ee925172ba58120da58254b1105daf703ecbc44b4525b703494f)
(br 89
(br 110
(k 7 11 0x310c47bba0dc7ee1f64fc480fb4bbf12c914ecf8c8b37f02d2df4bc3581697d21894f9a8d02c3d4bc14db0b42d0b3a6840d9bed88525284a1279beda7f87da280cc8968a1193d04f4be90ae5a12c64f67e3e42504b2f1285968175308a16967b0a17457c92f312afd8a1b70f445926a899af14fc83ea996fd12f24946401d28241fe9484f650b4b45db49)
(k 8 12 0x6dc689f3f9493e4f9493e9e2967a014fc55c4f93e44ba11fb87d9d2508fdc3ec14e96d8946d9b958144b0ba17879f2f19012aecf9793eae939e188962480f48ba024bdfdf4030143201a4a585e624968d5193de917421c24bdfdf6142512c019798943ed3fc2597c48259eee9d2251584b013d81174965e321fe045d2f7d0ae961284b110c9e81a4afd85e17a7f81425bf8146d25978c85d2597be8a92e97922570349db4f))
(k 8 11 0x9f258bc4b10cbf6e91b04b330022a04958bbfbea7813c4d2ce74502ee62a3604cac5d05cf49e2797982d27bfe28abe85d4f92782dc82f302ede217bde6f3801158905a3da7a9dc55cc0ae29d2055ece94fcde709e5e3353f216e9158907b3f12f1ec5a2ae6366284b4f0bf379c3f107e27ea02669684be94f8907e25ee60a12cbc4f0ccf44fcfd907325a0bdbc49e1ddbc49f5ea4f96e28e16f70b922179f37157d3f9)))
(br 112
(k 8 13 0xe9ed09885ed2d84cbec0246c4411371c7d208abfc26142c12fa51c5b818135fe13e36091fd394e94571a5cfa982cd3e8572f3df4fda10962616e14bec179d23601850b5f5f104212115ace93956c052ceb1b45e74237920238a9600ba3d780bd7a3a7bf2a5808474b27c8e19c2e28e54b6d0042fdd4a7c3b034b171b3d01ed3cf80c02360e53daf0fa8749e97abbf546146e0bd55e57b078cf51d2c0b9d8b70a2db851edc52908a7059f018b62f01f6bf6473d18a473defd4b1125)
(k 7 11 0x1a8ed4b5f489422587dc21010e9858f570bdaf83ee0435ee1f1115b98dec9425f19ac4e0964e5ea13dbf496ab8221b15ca45d6b0beb62dbac0eae02e870a219ca03420b78a4217473d4bb9))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x22000b00000020000000000000000000000000, 0x40008008880280000000000000000000000000) :=
  (br 112
(br 87
(br 183
(k 7 11 0x4215c747c216b0c84b90b5848952d2542c620b7ca3a16dcae25a16dc42c7c739683e160c4ac0e95b2b0908280bc3f5523f90d24d9a52122d9ac07b9682ea4657457a2c560a15cb8cd15a2c140fb973f70ee12290423a0287dc4accc7382d9fb7f1728283a31c702471290b4accc10988423a77be085740f909889505716b39)
(br 99
(k 6 9 0xfd5ce2243cdd6b4e7284894775e5144079d5c58051f030908fd879c781f5d286fc6774941fcf3803ab4715c2f42370d)
(br 85
(k 6 9 0xbfc2ff8f5458d81f251906cae39c6c32c29e60c43fca067544a1dbce0a87e5dda11141d0740c651c01806bee01794842438d98d8af250953f4192cebf5405c0c0a3f6438b1f27)
(br 225
(k 6 8 0x5283a020e7547c2ff08eda1d0d09013ba04a3f280ef2829ca7207775ca05a9473aa3e017bb5a121e60032d4745f281ae7d519)
(k 7 11 0x9d3f40cd6b9774198b03f160b00c6c27599085ac7084eefcd4270851c170d6d084c71b1d117ca04f17ca3e7291c7293c58da18074ccbeeac61e73068405c172ff432b370018f04f294a2187404ac2d194705c2d17f9d4472e83ff5f3176d5b02c031b1082eda23b1c173bbf3502e1e6471d07c3111c3cc5ff45f28d831a1072621d212b439f76fb)))))
(br 63
(br 177
(k 7 10 0x30d0074a01570830a0b6bee72221b40c8541930870a1110457331fcc9f68fe8348683e32063690c3047f4ee4c045ccf0830a7503564be4f75b310390f2380d051c88ad83933025bf8f3b3571)
(br 187
(k 7 11 0x5a3fa10ae9226247805111911e3e0d5231e05310171e215d1fb3b00d4a5d0146437028ba831e42a5419afd0657cc10f088fad832ed0b80aed0b82e7f23e528640c0656effac55b498952f30685ae978298f0f80a06c79a4d4b747df857ba1c457729051171)
(br 207
(k 7 10 0x1ab8d5838c38581118acc8c2820a0f756c08eeb8ca8089faad82f911c4d45b6185011415b388beac0f9391e1f0c31f92178c8782f190e471052fd11955f076b60f8823fa018863fa5fda008b8478781f051195714f701fc100cbd6c3d87f56fb40fad9880bc44cd52b60157c39333511e1e1c8451f051195712d)
(k 7 10 0x1d57ff95aa0f0bada1a228e26a04975b42dd756ce28e1a6122f60ad82fd950e4d5c43c38db83406a0806adae9787e496835abc2444b7042b60919410654735888282e02b896e190303352ba5e05eda1f60f30682f190cc191706604bf43d7fc0cb56dc09cec2f99190fc95f))))
(br 99
(k 7 11 0x1906402c69be3a725602f85dd8b0145d19252f32241dbaaf83b19019c2efa895f3839e1544232a32614220c83b161e7120bccd7cbcc3c110445de1251ce11df4481c8faf39b9590a0fd4acdc390e4fd4457c340b63fbda1d892dc32019dd85898b2f303a17bac481d89004eeacac050bec3441570640575082320dab3b5f47)
(br 67
(k 7 13 0xae0beb69fe1ad6c2cdc198af1f36b5f116c5ba91ac5ac96e212b8215d0b97152ff2af94a8975fb4a85f38225b81748666b6dfa22b24aa04393309711336ff0449f65ce2180657473062dd74cc440899b7f8c561855b2fb0f38438c59a9b42d92ae20a04ae80b0939110d10c3fa0050e340900edc01212dc59210fb8fe83521841bf8f218d16f1e095d5b08f7b174456c5d357147)
(k 7 11 0x5609c75c59e7605f518506c3ccbec3c4a87b81c8dd6a6614097846c9c342b27f81a57e1471744335938e2e5308341419af881d3b9719e1a0333b1dcfe72b391110c05cb816be145ac0b9709c0a18242d65d19252f31101fd3b19308066cca817f9580a1aba382d97d8162385d6d2b5ada048c4095d1ad2e2b39110d37)))))
(br 118
(br 177
(br 99
(k 6 10 0x2f80fa11bb0835a10480d73170090f50d04c3e57e1c7308b470f95f8d03b8c815a44b424708f3b008b83b17ecbee1c2436ac08c68510f0301342172fe7)
(br 63
(k 8 12 0x262f2b853b58842404b59c842311c4bc1444c12380f0051cb5bec07b7eb05a4005a5161e00a3c28260274cbca504abb686b090e231194bda414456c1c89872620297802ae8606494090d09fa990f06fd19577083e4050f506485a47cc0f2389fa538651c191c87b7d8090d0e43da4085fe46b653901c0757098c8711c62c26ca388482889688e0c8780f691f51a436e48090257cdbf5a57dc058b0d034025a4cce48b16c395f5691916c268b05118535)
(br 95
(k 7 10 0x89683c12048e81ea0f8b11c0f53283c2ff096fb0025fd5b3283c2ff0985b714a8e10d7e48f470d477436b2943f1c4305ab6666b03d46652a387807a9a90dac458c9174a8ecabe265f80c2d2ccb8063a0056cae02b5a1876088b70b120f9ac807ac2c78b232392d3521)
(k 8 10 0x10a1e07a8b8a2be1a03c6428f08bc409c287a86cfa81e03d5bece7690f75b9d8973f0fd44390c821390cf3888ae19470fc091f9ff8f605130d370776b190716b21050d4b501cd48424084fdaf9c13328358f9888ffc24342362d7f56e22edc458c9334a262de3f1d943bb58045b9ac790a385bb7d8432fb690f50fcb76fb4714b02df086e60e65c39432fb992dd1e140d4cc35df39110f2d))))
(br 97
(br 171
(k 7 10 0x884e570ba5a225e60b58dcbce2b817c285b9872b2e3801635f10c028f2102603635d2d47274b61742ec61609cfdc43331d94b8eae1fe15d0c5f5b0bb0a6fd17e05ca1e616cc6ba2203e94138f0da65635d470f9)
(k 7 13 0x2622e506b2d110b05d0b5b17c4c11210f90503e9410b94b4d50862e60a3b2858472d087161feae4e0437eae5650435d116b391f0da6ee511c3c2f85cba5e1168610d1e7ddbec03cd5cc0f913047438b0b85016a1c5a387296b997c0fd899ca422044eff5643f35943ce3c0d57c9ac5e05a1ab6570f7023c608879858051103e40f9139a81835116b2109))
(br 187
(br 165
(k 7 10 0x220bab61e112d04c2f111e1e76b74237c3c0eae5f8bf81a52fc45dfd2932052fe3d96842e0456fba142d26a1d07cfdfd574bc284d54b2605f426a1cb425f5b936901fbee507c5c7ec0fb49346fd287df818bae50ddd55d108f869c1138442bafba89829307ebabee03fc5e2d7cc478fff1c1ffa8afc68bf0f90d382511121656b)
(k 7 12 0xca1dec7425087f90857d32881845651828b24d455c3e9408b94b42ea38442c5f08ab6062f0f9051f005e143fc64b1a3b2ab80c610e221a2c7ed955dac31823aba1a4c6f918d0e162d94219bf41eb0a1f4a10d4e17b7cb588e6d0440f37f537b97b1aedb8a12d4a816865b8b747728bf0d5bd0878df1fb21ae96e2e5e6b8f))
(br 77
(br 152
(k 7 10 0x1f08e07f878c588f5a1399b428bd5651929c650fb03ed7fc65308ca1f392354fc643b809be43e1384e1f610c3fc850f9dd658bb70692d0b6fdc6419b702e9dafb81f26a95af914434240bf49cb56e05eb565051f8b11)
(br 132
(k 7 12 0xbf0dc922d443e205bdda606e48930f5510908e0a2231a944704844141957c5448f563086ca11ddd8e2e3c3cc1ff5283563d43ed9219da8225fec6bb6e0b82ed49991cbc44ab99aa2883ee3cd5a5044151d94952b435996516f5a0d6643cbc57fc2fc0b0547650cc2e5696e3e2d7541eda8e06be22b442b987898a5472643edf2405efc38dfe4b2816b251d969465058b19)
(k 6 9 0x218862e09edd1c9d01a47e4b283e8f8b5f90ae8f0f8323c5cc4270a224c36b439cd0f093246d5db7274094fd05a5bbf332d45c04cbc6940bc43d5cb5216d00f1fb5f11f471903)))
(br 67
(br 207
(k 7 11 0x71cf19fb022d67ee3e0fd45ca35888c81f23587f82287d9ddac068f6e00a8ae51f11c6423e644e1fe1acfc6687da1a3db8394bc696b051f5b80a0bc44dac644684031cb1ea52f2dc620f81e3859df08f1fb23d8cec435b310323e060fe94be843c430140c088f85fb2a3b943bb2888c87e11b76b21)
(br 217
(k 6 10 0x6443b70190d6501fba1284bc4656e1e6201bca12728c8473f0ba1f2876ed611f336e0a799a15bc796e0cd0d2878321bdbae8e529c3e8437b7092f)
(br 227
(k 7 12 0xb716e03febaee12d6225b82dcfdac7f41ab5e384832025ac4419135bae832b70090d6b0243d4467f67ec04424348f322ddac115ba38471ac443dc4707c866dd741127e8115d019981a1746b5f20d116b0908e060650fb47b71dc45ac847cc00ef91c622e9781b57734245f8daa2e632b7030f)
(k 7 9 0x17fec8608c87d082743b70340d6511eb672b28c1a12f10f3108fb74716e0cd0d296e608dee5fb431e1e2dcfc0d1f30a78f0f114368424199854e1e1f86ae9782ea38f805f6da8483e0901b0207f28428edab605e2321f2a03c641f03c271c0ff07c8f996e0421eca3215cc1d30f09a13503))))
(k 8 11 0xb77291cb70ee3cc411cbc442571915c397343dc3428f287c84818e51915c2ba187cdb8e50f93943425ac0b068856b0f907f85bab4a8355b086b78e9585a10192f810722f01b9f28638e16c31c714a5f0f0a57c9c6afd27fee91656843c430640a03e63615564687fb58bf1903210e4a5b701fe3e08db8135b255c68447808b8391a95c7c27b7216b0ae3e0672adcb7a50618127cd28780ff0f3172f4f78b))))))
(br 114
(br 106
(k 7 10 0x3987cba8281f2df729c80dba86839330f90bec0f70f93d2901e0901e3e72b206dd41d5c01f302be3204efcae03e43c7c7503e605be17d3cda607c87ba3b2d281f21f32f81f23d87be523b286ba828090d27e81f302df5d2f)
(br 94
(k 8 11 0x145607cc3e4641430e52620b63c2ec38cb1e0a5e09d42625097ca819a3968170d730b41e602a387c8725b8a63c158688a1f20b426b7e0ac34ae0ace45f0b05672af4205d3307191ace45b16cbc652e9a8287c8196cc7880a4e03dc144f420e42f5d7f90641b290d0217f96b0beca2fbae9782afd86b290bee0a5eb61160b420151e2439174143e4210bd74ccd4b4440d0029880a5e4a5f0b0e55e8418c14441a8bc151c390f1be62014057f91118cd5ac0892814190d2f5d2d3f)
(k 7 12 0x36cad60a024456cb30380e3ad981b275f8650504889e948270c88b5ca85f7050486c131165a0b1a02c3803c64c4d60394a884509a115c050c98df86b090be5a3d1911950135f2d0241ee028dba8120b4520e332a8735af9)))
(br 110
(br 98
(k 5 10 0x299143e478ba1ecc27f1eca23cba7e532e2be54d5c5e04857090ae0b0995af903)
(br 143
(k 5 9 0xbabf0903950e8ba5708a1d09034d108ae2f3f)
(br 179
(k 6 12 0x184f4c532738341f212e232a1d074fcf4269ec895f342ca0ad0339531425e617968c8631e1e0a48d3681ca8749a0e9f8483db503e4273d9721)
(k 8 14 0x10f23c84ba15848010f23c84ba1584bf88275f846543a93014ba7edee0043c8f212e8a6125f225684425080d77545d0970ff991383d4931fd087d285e036d074571fabe57c57114f4b6af91fd088f0ff05ebfa17d89a4cad1787faf8062fa10f095034d0a4075f2120089fdbcb94812061f8523e1fc798ae85367a3e5c843f40305d3d2914c3a069a03b2e564201d3911011b75d175bf4a65cae2f3f33))))
(br 108
(br 120
(k 6 9 0x5705600414ecc6d40707f9be0b817dc1af87ab7c3fcc474270e45618948780b8093868056762e021a6e0c61c2c98b7d86f9a0390f319905c392127850ff97)
(k 7 12 0x5fb01ff2e6a0045c010d00f52fb5f05f830bc6b7e5c3c110e43c089586ba80f56fb039ad0f5bc28810f028e47ec970721eab7079afe687f8e8189c888ae1be721e0b87f81cb7a87ba988ed7c863a4c3a06120740c3ca10b826c750979c580ff179878627603fd8c0be04641c348c818694aae4a07262220c4456c2b9b43fcd417d8ec3c0f30ff1d5f4d))
(br 106
(br 122
(k 8 11 0x530d03c3d4b62992e422f884750b81eabe0e6665cbec0d9ca04649cf2979878a63f0d731be7203eb6945700f50fa513a98f84e13ea872c10e6b43c139084302df0bc58d866af87a902dfa50a5740faad853976327b70ff03cc3a87af2834108f9ca30c58d93857c705f7560e4ac7cc3d40b958c2170eb1e3ca1e61d7940aa50f59f76fb01f4507cc653cc1d8f8c2364f2a17f86407cc7cebaa2ff7287a8be8b728170ff3aea879e6829531746410f2843be720bc3e1ee395946c612105113d)
(k 7 11 0x7bca72008643509076500eae299942e5d09c2701e3d44424f4a42b84a2c4a2387cc4387cae85cf40f238d21e6be0600f7073d1717e940a044f4240c85cf574bc53008e4ba0798f43d04421bf5729cb28b20a61e1e603f9c9dcc1d87b94cf4a65c2101d7c12909ca0731d0d94f429043be47650ff5700957a50c82e05cf4641c295853cc1856f14a5d50fd1877c19175d2f3f))
(k 6 12 0xb5940cab8325e06ef8380ca9823c6ad95c25165e603e464942388ebe2125a060b435ca0f4881eea621096a108b47b2e4bef839222108fe7217b05e5a3db5313f)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0000300800010000000002000000000000000, 0x2042002002080002002002000000000000000000) :=
  (br 217
(br 180
(br 146
(k 8 15 0x24cb4027b0043749a1a5c68791e4047e28603f74e7e21f88653cc013b2de743850f14daf24a07ed0c029603d6e449e29f88a89f11f43e744b0fc50d8ca55c1271a86591fb07e632c65b96e7d292dc96743a92bc819935b9e401005bdc3cbd805fcf9c9200a593a19a355ca53e44360964191fce8492579af3bd054020021fa7e0fcf544cba87add0c96f2060c847e8ca8968ae4983d4fd4512d0f127527e63ebd926b704a1eb7790aeed253f1259763719432f)
(k 8 12 0xa6ae1d53c3f30dccaa94f09c0f525432f2ba5800a98a847ea1e8892a77a2fa59081bed8b83fb010fec9c51799f31d4a50f0fec8fdc117a93a480fe87886523569d2de4092eb7a2fc7ea1837e12a6f4fcc9cbc468fdafce916fd34e63011164a963682f13f34b07f63fa71a596e2f56343278124c4309296afd4f2503d427ed09e1ea492503fb4f4b6d2f34503fb9f712e153e20fedaf36240fd2706499a9f9b9924930f1503))
(br 165
(br 99
(k 7 11 0xe92100531210c4ca5d2769f763e43a52d043f31275d24208e437a1456cd44731bfd084e9318f9bf005472cfa4c43118ef48425a38c671a5f494d047dc1acb46b37e95704b820dc7ec25c13b315a212e0ad87e6379d07)
(k 7 12 0x17d1f45427bd06b9ae92d1d25ab70b421c88b5bec9c039febeaf85fe99748cae3096c65fe5a358a9bc7e9c20fee7ddbec15cd74848979c28fec4e14e647f65ab20825e4a5e8ba054952cbdfdc2992e64258a9296b99225bab825573c96831b35d3336e2a6e7e6043732f4b01f9afedf96c4ba93d97ae8650e67e77e5e621465eb621cea087e4b12adc3fa307bb))
(br 171
(k 7 13 0x5d0fd1080e0208e0abfba7ac48010bd3d6042ae6295153f6fc008ffa94da1f6174592f33f300c8a77790fcc1387e80e66470fce04bcc27db09c8fd475f0105d3fe07ecddbf4a53fd05e1fa259985c9c748086a03f6fee5faaf53f34b8104f4b753a4fcd1c978c0097e3f41fdc0c99d5f402f165430303bc88103a5095741717ea3f40e18dfc4633f381010f)
(br 162
(k 7 11 0x454fd0f20e2297c49cc142287f8dc33ea43fce1373f311fa8aea9200f02b993003962e64c95b424c97a69df41690c9e2e5a5cca42f31321fdc166a2cb4fcc15e4c7d41703f4bc1fb6d01fb2617b9c6ee6538223e43ea0bf49482bbffd3e59e7e6db164a13c4eda087065cb9cc80c5f4ef23c85e22e630fc2e3f9ba40db422d6dfccc62491d03d2523cb2c2763a701e3)
(k 7 11 0x1e074a0a78c4924c0c3c0402d380c1788ea9eefe2085d71c1bab9f980e5801878089200878ab184205ca4da2703f34917a5030fec1440c3fa404328a8bd2102a1e074a00f8c1e0396018a403450ea7e2154900207c6608062a03f343bd170deea206021ec6a63683ec37490924a07aa28283101a28874e03b6f18bd0f50bc01f480f3e39e21750f79)))))
(br 117
(br 193
(k 7 13 0x4997a9080c9fa3ae68df387e675491cc922a14e0a07a896ea37cef252817630100c0a2058c046c0182b9b269905e32746121d68de43c271f9946c507f952e10cf6cb44b12c1c2db7f80f0a4a1a9330b46e776238215b04b980d90a982343f5bc87449d475f9319)
(br 205
(k 7 11 0x6c757902197818046cfb9600c6c75792532c3110c25a107bb01d722723c980e7e6323a8190fb8264d1d3e21261279033f30f00c032fd0860f038fd0fcc0375491ac27032e978ea9f11e43f093f307b7)
(br 229
(k 7 12 0x4e37aa24ce6364fd2484f37ea5849b7e838dbe92809210869cba264240c3c00eea37aa02916360da7e92494013186cf21e7e224814b77d304102e6ba17c64c0f042475791753247b70f2fd0a4b70ffa4804db932cd15731d5246c039246c008d8aaddf6bc10c074b733f311d1613928475fd59319)
(br 265
(br 189
(k 7 11 0x3e83fc34806763484b99f98a30ff05c3fa11f980e763483332125091d6dceec01dbdf40ffee8c848e0b78fcc8f12609827625ad807b7e08fcc8e12e72601df4053f37501b930aade24150041c15bf0546c0ae60bc0c3c0a838024f4b7d0f5)
(k 7 11 0x5d80f5730011b7daf1501ff32064fb325fa0934f58924dcc6c75493ed7db8290ae09820564d8212498c85e10cfcd32076e0fcd95e4bf43c399f98733f3990933f319ef01ef22053e2470fb72fd036e64913e2991b7daf054150182a0e3613df52c0f79c125))
(br 189
(k 7 12 0x7f4964247e8181b6f90650c1c0700c0e361480e3697823e80ea64b00f7693195b0c43e87a83ce807ea5989823e87a838360f032f015820389607e103d79d1fa9fa0281ebce3ec7eb48934fd0c8d2e67e214afc0a0087932fa5fa055ccdd931d76c271ba69930f516dd415033320ee61e39a1393f4b7730c84b0f57d6fd09)
(k 7 9 0x1d524fa5fa03d5cc7d4f8db8cdbb192ff02a5f8e65e37ee5fc5e08ea0a83fb26c13c8480240e04a40165b72fd0f01f997b9dda4c3f305b76936fd06c3ea790c9f8f78790fc11f49607db8750f792fd25))))))
(br 167
(br 193
(k 6 10 0x87440e3fa6b1f492031f41d2c5d0b3738befa8fd2ccf10e887e67d12838c8920f14e4207a83893254b7d29cfa251953)
(br 181
(k 5 9 0x1c20f53851fa6e3d8147b278d849b5df8d60a1aedc3f30fcebc9c6e27349201b812f5930f)
(br 229
(k 7 12 0x927d1fd125ac3987f673af1891b6a8731b248931b7d2505363250420e03f64b1206361e00ee6362ff1283541e4c6c3cfc40524df4c1048797e849bd817033f303d4fe23f13587ba700b9e68d87e69212c0236fb5e06bcd372ff0e999373a46235733f30dbaa204bd407c1259319)
(br 265
(k 8 11 0x190d6c6b72fd03f189cd24d78094bc67bc1ff7787f7ba2ffcb0d10f57daf8105f8ce683fa5fbaa065ac365fe04b2ff6f701c7ec6c2f50fb7feb72fd1fdcb05fe360db99241b7daf0905b6fd16c5c0f5b90703f349af06f2c0c0f124fb5e3ee58353f319539900ea603c0c423e83d4d8c6b014cb7d1fd090fa4a3ed3825056f94b07f4259f98ef264a3215c1c3d87aa4c843f32483c1f9b9927bc17f9fd89732399241fb0f2589031bc1)
(k 7 12 0x1bf45fa26735822fd0f0359b87f7779a3203fa379a0fedcc733e87aef9e08fa5fa5fe07ee6407fe4c17df9f98cf796e5fa0647f40e065df6c5fa04b3f39917cc7ec66fdf049403d4ff4bd43fb3ec581f82399f41e5fa00a1b4f5730bd464fc41fd264010fea663dc1b00bf88b813c7e87f8e6930f5b90071ff1b3f135e684e5f064dc748fddccfcc1ea3b8323f6065ac07b91fd936fdcb)))))
(br 187
(br 93
(k 7 11 0xaf3f100e064f178784b815cbe82f1b137263a69dcd2c4fcb4abedf8c8527eb8d14b77196e1e286e5f4b71fdb14071e4bd7c446bc800e078e16dc7f71ffce51a149fa39e178d14bcc12cbf2c12e2cbc45809828b13f481c11f14ca5f4f18011b117d2960085e4f4b7d1d202050f51097d2412de0412f07a4143f109f8e031b5052cbebc44f24c2fef4fd03f34be9e345e1)
(br 99
(k 8 15 0x143ebc41b3993e2ebce5b97e85a8a02f9b2d96b0803cd833665a066cd7e445f3707dc9e9f100ece34310320eae25818c107289153cc075b00cfec4b005048a2582f480a0d9387e6965f061fa05fc69610853b1ab86e5e0e36208145707193f101b3b22c481b054fd1d20a32d63a41412e84a3d28207b900a4fd305f41f97ba78d2c0f045edc799b8fcc4fc76e05f4e0601a593a2597838d8bf12d7e579f527ef485b57071981)
(br 91
(br 75
(k 5 7 0x1f4433a5fdcb351850148218886cd1c7f674a141aa7b8b43c40312cbd3acfe13f3)
(k 8 14 0x12d3e202f48be7601c3ecb7e3078420bb626d3fc115266cbe5f60fec3fc495f00f434fbb7d87e7d224c2cdf08925ba7f8078979cd97cbec0ff4d8f224dbc79a1425a4f4f09d8be1e78cdf6d5c749886e7d06e0e8603c07a55e744927c43f327c4bcedc0f0ddd285e3794ff1050a9f11fd9c66fb60c67c401cbdc6c9201edf8c109b5e43d0c495b827ac08fc78de52f8644b70494f854f88925e62d4ff025c083ecdedcfa0fdb0a30a179f4924e3fb2fb5b))
(br 101
(k 6 10 0x42f0a86453bce28e849f1e10ff12d3a5a12d1c41030fc3f2a52ebc44b2fd00cbadee0652ccc208c87e60bf4fcebc52efcbc79188793f32f01b479d08fcea43f3914b0773)
(k 8 13 0x158ca63ea580e3606e241f6e06d5c038d87d9b80ba493cc2bf4a7f9fd87f6afd244b68400d24fec9d064fedbec0f9f104b572d00cfefa784258074b490cc88e942c8a7f865f4819e9b73c849e93b571d3c6499d38c32b704b3fdb7da178c4b12dfed2432f323c26e548d4412a60c12cbda4c46a5fa0d63e4e307ddf81c411a84b070d36e5e625fa9ee2992c0f0f12d03f79749225a06749d254a5c19525a5e1f9882f0335e1733f3)))))
(br 207
(br 77
(k 6 9 0x208b74b070a23273064dce3078178da5a8be9320fb11c5fa238a54937e38f3b78fd03c00a0d720056f128fc71e641ae42edb8651c3ec0c4043c4b03f04c15b4e8624be9195193)
(br 67
(k 7 13 0x4b264647925b680253124bb49ee85f02321a47f4029652018020185fba520e363c946361f7c60094c36790189f9ccb7e8c8c6190bf605320360e1fa02b1e0cfc8933f30fb0f07d1b0136836f21f41c214b3694693651905d0d94e64fcca3bb036fa19930f5107f61fe12e647f77629493326e07e7120f2f500e364b5f19345)
(k 8 12 0x122274cc9f191c51fd83f91153065e35731525e0fed0a871a35bb0af222bd4a1c2f05f7e6a0fbc6b9c9873a113217a8be8b7173fb8fd00701d0c3eede7c44e8d2e76e08b3eeaf460195cfecfcc3fc471fd87f67e608a7f67e605d45b7e19f10ff0455f18539d127f602f1bcde308a791f9c282f1bcd0fa30072584b1b838119f1a7e44b517d0f52f306a3123f40dcc2a53cd464c1ab98fec3fb9f10ff0060e00ced3ce300e3736ae9f103601e38fd37db)))
(br 227
(br 77
(k 7 11 0x6799d18824e23db9c20fa97d8b61b4edbba80da49f4e912df465443a5fc4dfa6625dc84b748da4f180e0367878139989693c61326649e31f6be7e43309d248e1f76f1fa0784b51190c1d5288c8a21e0061ede9fb0625dc80fb288784b51194793)
(k 8 11 0xfef9c3fb0d4b713f08fee3f43fc3f14f882487ddb82e038965e93c71fa6e0db540de3f46f8c19a88633e21e0bc2f070fb09f8eddd4e3174bb034500309752105e115e44e3fa003c6bee04a2b18180f431f4a43f3e978f2060e365d8eaa13c9331fbc63299a367d7183615c6cdc8fdbb195109c13e6c487e3c63aa4a2a588e15e9fb128a12ee47e3c6004bc4238fe8a20212288d8de47190f932d))
(k 7 11 0x1255ce99de1024f6ab932b70a2dd249cbec1899f330a5ba3b98b9070a6329d41bb03cfa1aa12020181c6c024bcbc53f60c20a780301b34700e53720cb5c980cc9adc6b53411086e24b28b73ea497839c60f03dc634abc370fbb749038fd)))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300800000000000000000000000000000, 0x400000080802aa080000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, true), (163, false), (171, false), (131, false), (115, false), (179, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x800000022000300000080000000000000000000000000, 0x8080040000808080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, true), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300800008000000000000000000000000, 0x40000008080080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, false), (113, false), (117, false), (111, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000010000000002000000000000000, 0x2042002002aa8002002002000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, true), (105, false), (101, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000b00000020000000000000000000000000, 0x40008008880280000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, true), (119, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300800010000000002000000000000000, 0x2042002002080002002002000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4.result

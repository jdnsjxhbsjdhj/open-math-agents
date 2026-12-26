import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 20971 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 164 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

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
def choices : Nat := 0x160fbe4281d8289a01137a82224137982830210cbdc0107138c4242812b8c20ec7f08036ed743a5f61c73bb8350877b4daafc7a0b046156e89088f27b3c05efa658e444f11690c52dc1d8c1c2eb6d8ddca3a1e92c54d419079c4a21c36984de3e8ac5cd15bb05d4401e391bed6529391ecc3a1146a3f5494dc0d03c361ae48730f990cf3bafd924c2aa24a27123af57097318d89e9b1a30d0c8c519c8be9a2e1fc82bc66924b0c76c909629e5f148f85055975669d2695cf4a02a19548b048ab124646712916706316594664c1195cc453b016aba629b9a479301d5725a34159686f36aecbca6591ccd4675b1a5425b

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
theorem closed0 : ClosedState 279 (0x8030000108000000000000000000000000000000, 0x1249609e40000000000000000000000000000000) :=
  (br 134
(br 102
(br 105
(br 121
(br 186
(k 5 7 0x3f0c16f330723164070ab78860c87c80666aa361f912aa15e7)
(br 208
(k 4 6 0x866e8642c1b06d841b06e1cc33e0b53)
(br 65
(br 252
(k 6 8 0xaa299c4555d144aa1fce078028e3503c2a764602385475961154270642dbc0b4f0fe86b2531b)
(k 8 12 0x3caa08f0415253b154466a2a83c42690c2846028e1540c3f8a81702b21184b02154f1b0d446084546c0d8e9030a06e167cc551a88640a78d9798a21d42afd682f54fb06c74a1850023a10c2cf983611a38426a5e60ecb2864287afbf869378aa4a1e08c3d1c0f35094de7604e1f2138182a9e1e531bd3002d3cc55fc0d9bc0c28151b0dd84042fd2b6442a2569e2084544713cde362c8de360a9d9184253357f0233b0d8594c00a38de0aa78d87e98108589e1426cf808210b512bc7))
(k 7 10 0x2986a19a3879be530cc2cac1a998422a10c6c059d9641e8e299a91bf82a4082a9e36054ec1e55e102a3fd8540836aa8e1a43dc69230213b0b07c3c571e945920d4c161186c15054d24211929db9c1b550fd083250f054ec0670bc22a1bc08d8211fb0ccaa850b0cc278daa83a1f850f47a52ff))))
(k 8 12 0x109ce620dac83cb7964841fc8842c6c59610104ea2184aa074f1c40e4e160c80f3773081af0e8ec6c46176e118e60bbaa2a16360266058473f102d0d64086b2168e11c421676c2d22a81e6e1d8310ee7dbe7d4375f73300e660082c848110a0e66a6461bdfc1955016de05908a86f2103ade320786e16a702084646ec994a375fed4b3f5e165ec6e7ee166636001e951cec2ccc0c82c1c05b483cad6401085a50b33536109))
(br 161
(k 6 8 0x1160c97a88c2f09cbd4192c89e2c8b01e362ca18f8869f7079991968210b288320aa981e6e520847c0a69c3cdc5d198de7)
(br 91
(k 8 13 0x3c03c1d1c46a547cad6443079d87637ee885441185d750fb1161e4e218ba13e9a11c79a1c295ac968128ab782c0a5be7c260945574536e852de70a561484c8b14ae8534585ad931b1c61be5dba4c1b1b81148d64768e1b070b28a560bd4468e118d96e932b0fd2ff029d901619591143f724bd41b2c93ec0b85930474e2576459c937e9dff6df441a5651c371b09fa4091ac823591b086b2760e1b8372eda43dc69ad0fc52e3b15592b8b61)
(br 84
(k 7 11 0x13c3ca5525ba996e511457e744298d978531b14cec2794aa4b753284c29e230d1cb11ce2a52378e1f4a5080d41e762a53ce621ec3c07f38590f614703c6c19288c2078d9484a0ca88c2078d94a78c58362cb0e88151b2f04397288da8415e731ad052272d2a43205d4359752d25c530bb4e522b26360bb1a29064525fe0ce8ac8472ff536107)
(k 7 12 0x2dc2d3f301c5d43e4a4564c291f8ec295bd7b852d1052a6367e6c21284e2c81e5fe525a462156416586ec46161184897612914c06edc2f9c590db0e88b25b85942125e2265cfe210e5cad42e73102146e522a18b984e29db85c98d85ddbaa42c591d84f2f71bd1610767)))))
(br 114
(br 127
(k 7 12 0x6150822611d9685aa70b4241c80e2ca1046025a5fe317d0f00906d2f5011f236109c0113878c50103e022200d483e06465b0a008232985bbe12c2d20063d823024f39f0463d8d8180d97a7d93cc2f5cb18703ab5b528a3e2b54c35b086cb92c9188b5a2b01004534503a70d)
(br 115
(k 8 12 0x3d45923690179205c79f88a6d08b734e07a8b94f52e6148d749409068bdc2aec78c25cf59a4944524c45a7046622f48ee57494041b01b192f9134197f4fb7b068e2acb0b480207a88cf6ba4a1ec6402cc48c191b6f3f6739116ba004c316ce2e8de27d6f16451913ed759c8b42914063c2fb645f0f6bfb3da2fa7ae85d85228092d680caaae88b7f0bc1b3155064059c05c2804c30650aeb358046d563c0f9cf72aa6a86207a88ee574b9a7012503)
(k 7 10 0xa9348d21b7505d8f1fdb972d21a43fc66b4b09cb38ba0ff030ba7e718ba7e5996e7fd2ff0214fc4af25662da5840408c04b461106b20062c2fdbc285f4d76d9b0b4b38c20d9b80159085bb593d9de056b366be8ec2d2ea0be11ecc9b08a6ada12509)))
(br 96
(br 180
(br 152
(k 6 9 0x42062d0f432120053f50f3703c07c9ba8c948b1388bcc3c193fd02a1f300c3ec5d5443b35804eb5896201850f0813f71900185153b6f15201fe561e061db7c58e70f931710b)
(k 7 12 0x5e806c401330de070b090de0f8b3441c210c9a94833092a40f378485871090cca50f37858420e5d4644d108281e0ee2dbc2ca4de3c6a884152e1a26b0a7502f89e887f8020a2a1ed7c46f8f1d4420e017040ff109c9ac0a5c24005818b1d744bf4dc751f10a7a7518909492832b106442064299ce2148f8720f19a10eae201ae8548387cc1eeb62a22d8d))
(k 8 13 0x2928487e690b0d36201e6ee23d95e0a03250901f1e3f00ab2339db48595867031a47e160ee3416a200ff0bc91a8521499a171e76d21d8a4fc40a14021203cf43e1d9094928283f0f0940f8d59084d40b02c0f33949f8024a13ec114f70103c69d96918120668e1e3b03dd4dc0883e141a88c0817de043cdca494390d444079c9dc6d09521c494a40f1659c0dd3c4a5a22f350fcce635a1021bc2928fca41403cdca4528780f19318d03e7))
(br 90
(br 186
(k 8 12 0x54a18486ca8a1868daa920466ce5b828580d858fe0a10c3ea36065e605ea1e6860eaa00ac947b78436f230d7386b17c8684317c869fea892e0d20401233fb12e460280436dc1183fc1c2303032360352167e0a47c2f9f4a4148f0f848052900c0a148f868862989848fe83994828361a8984a69282f7066a57446a1036be6683e40f9c1d9c81374f3964ab5a0ec8c5d0c8d838358f9fd8471f2eec9343da281ea7b5da9030d8d)
(br 180
(br 65
(k 6 9 0x295b82e8e94c646f5b80752171e288031bc1ea42cfc0a70afe524a168d4e22c53e403c4b4e6dce701ec4511900eb2002861e275392da95d8d)
(br 54
(k 5 6 0x3aa22a859f82f91d29835aa8685c78530d8d)
(k 8 12 0x1f87734234048d190d390271ab20281a3e0049a4a26a647858598d0b2fe4a0fc53257f050fc53148029a4a148027f614ecaa634e404e34391f72b058ea1305a3856a61a87dc3a0b01b1ab2860638edc5514c64710685c785486a8c2cfc3fa9804945327c8018680865fc7f301ab2e78f5a98d2f0321a130fc06acc689406c685a4a72022054c430644a8fe93901b1ab20e14e3c4a0a02c8c12b68684a011fd07c0bb24d11e8d0da9032ff0fd)))
(br 174
(k 7 11 0x359c0286c789ee0703542731a1841ace8f05dcb69068532c8a8cc8e353e4288c2029f228a95729ee169ca68d2039180e3f3fd0861497c968aa3f0b67033528285c7db80283e1a1bc58403999185b4b3810c14b4bd118be3fa3e524a0597c61071446b29058351f311e38190d059787d3d1542e943088ca62c163c19918296fb0b480e390d8d7f)
(k 7 10 0x1be5323564550387256536f70098d03fda564aafe1ce3e6a3522a91a1287f91a0b4240ad246b20f98131fb0f9aa8a2f20cc8c1cbcdf1be06aa0285f23390138d7908d0c0d671c3f459038e41fb39e34f2072ab7b8df55234219483fda565fce7a98b))))
(br 84
(br 186
(k 6 9 0x120d9c43417c93544fc06c64e7b15104c074be46c3fe3e0bbb23fe2b5741f25f24d510d8d0051b5307fc038ffbe8f83fe0ff0063fe8f0264c0a0816f1b0971531325)
(br 180
(k 8 14 0x8012d091165a03c4544a40f05272ea006862b4d0323eeeaa27e2a4320d03fdadcaebc6107e575232baea38834a500a2ec43d44a12e8347ca908656225982bb76c97f82b5d8b17ba96c68469ea98299f750340783f4bfc5d8b292d0931695b65d40fd0f03fa179584a98992812078684d1c526a612056229a134853729530511aa632e6004f4529e97c82911750530a5d531f8f)
(k 6 8 0x8666c78794cf4c2128231a094f42e734fc3df4469840452c6a4c2505294d2d09a526f09ee1e4d8d51)))
(k 8 13 0xf63c142b308f85c8029320c14be4947ccb43796853d902b23012d250020a1f8f0d07c2e45f2ba3e65b1a01407312f90ac044ae3c153544511685a392c85a17637740222ea0881aa2148524a5a3647c8d0e63ee72590bb1a225aea860ba3ef1a1309f1a8f510b5d47cc510347317c928f80a07f8723383e41c64be63cc4148021a0a0028d5d0d1300d378f1263f8fe9cfb21a4a0646e3b0d8d1f531be5))))))
(br 140
(br 146
(br 112
(br 162
(k 8 13 0x3d80e03a8e39839fcb2dac17c39d847330384202a0b2dac330bc2f0e76e26a013660e83f91541012f0b8333b71112223b16e825fe00802821accc14bc418e8338722585045df48c06a1fa0446695ac054a9d8e868359a8e802d2b5867c21f3071923252b688b1860cb8ce240743efa0e44bbc4422c99460a83a20341c760eacc1acb8363c14870aa095e0bde1d5e6b45092f6f)
(br 114
(k 6 9 0x98f991e7486a06f499a3543471d0c30a821a86ac92b0d42f104d4ac7c4c9668810fd0b9af489ac81a0458535c70fd08c1cc293e266a2e024820b899a87a3e8a919bc1f0d2f3b)
(k 7 11 0x18ee9130fd026e64b897052f0df1c3f41c1a93e43e67a0e55c1fb9701f63dc7852352e262310f2ede1fa0cc8c2f6fa53b03f73e8eae20a814bdbc1c089c44d0101cb27787c45f48c387441c2f6888b7a38e105e266fa0a80918334b97b79d9d2748984bb88fa2a65dc53cf84bd0dfa27a260e6e85c150fd3b3541)))
(br 127
(br 115
(k 7 11 0x38fca3c0078b5a2be8f8fc8360fcb247c3b3880c3b455d0ec6e0867f776036ba7cf01b178507e40e032d63f25f23d45271d0c1539d817a958ec1c81351b271303b834509c274e678dc371b0130f511afd8468a76ba354941b8dae8d603819671b11284ce0f13b451fe5)
(br 109
(k 7 12 0x5d1648c226789c031f91664e2fb3c1f9599391c28398393b894e270440c1b1cc9dc44fb455d1d17c1ec0723a71dcf63019a05eea46c088da0c9c4c71102f70a2e9c45d8523edd8438a28babe2e98c74bdc07a88e14e21167e73f24f563a308a7ea54952470a3eb88b7a75d7503f27f20ec7edd28e06d756433cfd5d5f67c7b0fafe461ee9c5fb17becae8bec7060b352831b1341)
(k 8 12 0xe4451445853243aba1183741712e87a8320b18481bed82a768207a820208a0282fa4608cdb37417103f22217ceb161e93f287639dc8e7164217ec3f78b75415d2516ea34101b11a363052ed8d807833146a7a764e578f40eebc6edd044c0425fa3ff96082ffa7ee5c8ffdb883161084226415fd03d4f604c831220a7db83b0f51d4425fa09906df2ebc06bb62228398e93946b7413507a1ee438e82fd310bdf3e0c3b1ec3c4e60773d16dd743de788345411041e245096319)))
(br 115
(k 8 13 0x71051d82242b14063a4e6d82f8a039511276d10ec1c0307d2f0ee3d53ed14428761e28bca3e1d8de3b1d9500c1a97e9f426c59e9387d2f91e81adfc1c220ae6044148a3fca3a4748e06be9350f53b958f1f90119f476220aa7270441f97d24c5e453b1f1bce5590457f1274eae2a1387c3d4ee5494350aa040537033922ebe8111b135bc045341407cc45f45dae3c7e4a7044115fb046c574050222e83078d381e20788191574773c015451d6b1f908e3a131b9563)
(br 109
(br 122
(k 6 9 0x831b07da71100f4e418d8ee7a541c286f6621b8385f471101bc0ecbae0c5185f02230e36820fa07cdf43ec458b06062d70e831d1d2e1a308ae28f61255d33e83411f9)
(br 102
(k 7 11 0x25bc787d861e1094611f91f7514ef61f98320c418fc8e854bda3894611f97d3a4e9a306ea41b5187b1ba97506c1dc38fc83baf259f35850763f2548bc1c4e3abe8f61f9039ce370206e048617f47e7a40dc090c1d8fcf487d89aea6ae204706f622e0f0440c1808e0765eea46c0468752f74e0773f0e0e302f6c2831f95d06bb2a7081d9eb438817ba91b13)
(k 6 11 0x76e25dcf17654cf19e3e1cc1c224e3f2ea138363b2e8c2b713952a417e8eb980d614ba3ae64e0e8ec6113957b1cc221d0e66a5d951f98f09c2223c393b859525)))
(br 103
(br 122
(k 7 12 0x4502a0c4504cc20a2521074da338c80f63c42af5e01250ab1b1d0212f9b243ed3f5f4661054101c222fea948473a285f30565d15075e839e0667a22a087ae91d1f91cf0207ec27030e087923a13151b95)
(k 8 12 0x204ea2048427036c29e93887352e87ade3b2ace1381f0708e7ba8fc8053fd0159c05071b8cf450457f834382cf8da228a82ade6483f33e07c9e9a8af6717913925fbf0155f3055bd149faf13e7c281d57828b73d01457029a80b035e4b84f3450fb02a8b0a5ef9e0dc148a0fe0e0a17ed9d165c65c42f36814159513410f4823701c82b20a9d85f97809183b211026e3b41710224e2042a0e3b210762b2a03eceae2579d4573d850af5e4980cfa0b7807e5ff4f49c459e908033d955d25))
(k 6 10 0x4f178145b8bdafa32f1ce363b15b10ee55041b005812c4bdc023682c631406194a8de3c194a92b1e0de0f62ea3f204246ba085743d4254f576a4156dfca0a1f572573))))))
(br 162
(br 102
(br 111
(k 7 11 0x732887d3182808e24936dcedccc015c5446f499716e67451074a9f2d8c99f630a567a371050928c6316d0f1614a7131832f5452e822e5883454f5b088ba21ad98dbc6887030aa6b0bd44416df6dccd142f5033f30667e638edc5d719f987aa7a810cc422c2419f897a8ba5bb77b030bdc0988441f50d6ce163330517)
(br 101
(k 6 9 0x330221eabfa2fc3d6bc2307a8cc0c0422efe265c2dac6dc579f888afa2212ac4c40ec588c0e34234fccf7aa022038b17ab98231880e2e1c7c4f0fe4c473116117)
(br 96
(k 6 8 0x150b76e661122c0c110232f1113b09ea6d231c46fd5bb733c50b133bd10a02337309433d30dc6ea90a518b822310ccdf1285731f)
(k 7 12 0xb2e9202848490514642338d05a49210907c1ea0161ccc5c0c4f2398647373748e43879c481763e93a534233b23487171f1100550d6ccc140b87a854bd41896ccc8c02c4846059705e1787abf6da4639829984a17c828ab785e1f0bf2f33185123fee62255f25fe31054bd342f0a83e4d6105e313330a25cdf439f7b24fa07c54e70ade055246117e30c2e94d631101))))
(br 110
(br 166
(br 120
(k 4 4 0x2e863831728c6b158d)
(br 66
(k 7 12 0x128694e5d8d0562a73094342045434199585e276471a3347cce60d0c2119987cd14cd0461a5e24f1a9e372008f4c2730c208c543f4052407c2a61450c2a21f01232ec6828a297634228f801233b250d2ff07687a3334544fd618b33300e6a49cc288009fae18fa7e89c0557fc041daff9bcc86a281cd0d2f06e08cbc4ec34e61fab34023433b3f5b9ed6117)
(k 7 10 0x14434c33f50045d2ff076ba198b9fbed23586235fc9a8e1991a07a869d8f9e681fc303e1a9e0921a025d2b1b1b45d20ce6da66399b84617002461a2ec6924efbc3b338ba0f85c2f1b90d8d27)))
(k 7 10 0xc5318cb8d00a12c6023455b8d2705c177503dc617d8d5d331ac3d8c8ec34039ec36041d8681f6022a0f864772e02301357301505450028ace254d5d4240fd9787524cdbc1ac6e2a399accb11ad999a87507c6edfa2a331b13cef4313e940f58c241b2a1986a86b62348d4fcf08d3d4f2738c1d0d1b1f5503))
(br 122
(k 8 12 0x1121e81d554f16c1ccc1b5661ea7b1704847038fd8d655e931013060051d4f31fb1ea380a0e663203b460a01df54421c9e63a3f60387d8324506a66467a120f4048f717b8e80ec0829b8048ea3c146435bc8d068a2e54f019098325437e9e509e2adc849ea3874c38ca240b8c8dc3d437150c4aa4a92a9e63d47331d031f417078e780ba6b683e632ef05c139e13cc9a1a13cc7cc5df60c005845c5ea05d34092e45e95b41ec7cf34358b83c41ae945c7cf24663c4d0665feed1f35111)
(k 7 11 0x1ec341d490356607435ed9c553d803ec868ef61b1e01a023aba62398e66a1dad82e735d3301a3384b953c0ccf4242e09d1eaa1a8e0b82a10e3c0c80b3aa868e818e63387cea0ca3887191d05e26b873b090641f12a78328e3b0d6f))))
(br 122
(br 166
(k 8 11 0x6e028c868a30f8c18b82edd1829fe315be51ccc068b9b898320863fac5178302a66a26216c64ad97e0c5c30f48c2b612448ccc2a22241333dd08921c18bea8b1a31928a1217194717c418bb76241d00b1487dd33005090b8e80a026e4182f4a0baf8c8da085d1ac745c09ae81a218b8e88307c44d7402868eee82a09b78c6e6240821387171d06c83315d330050d21c1b0d171d02f5e035d3702e57d74342e3a08a1aba098319cf)
(k 8 13 0x822e0d2244bbacc20a3266037060d1fb0cc329e02a5c23330cd5c2a07ed7c19cf0d1d6f03f317a88c749e835253a54424183f6e90de5033ce6f02a866f19ad8036ec032a9e0673c89950321243d2aa3a28c218319153aa3a46c643443ec232e8650ded845c333080a4519064170b79202196fb0ec180512908a3051923ea468ea28c87d8482e6f1bc0419aa986a5450408464108cd28663e6aa30864a93307e6325eb6198242a0d6f0731))
(br 166
(br 102
(br 186
(k 7 12 0x44804071d0c20712a347c253b1ec4ae6fa1cccc0a97882a1276de5682a7661218133e2372c067ee3088d333f75e9da86fab600827d8950ee983551ccc20e2fc60083ac4c58336f1a1986c5fc1aa88a037b0733fd8907175d)
(k 7 10 0x5407dd146262aee998dc05e1ccc13eb0471a438bc48f8d81302a3e66371b03e3db0815331b8d9da178468eb20a8d9d8083e1b8d946764e9a561c65d1b1f06c3086f441b2f01012c2809dad8494705c6c6cb251c73079a7c6c078d341782f115e48bb98e620ded6fb41845e9c4a0c22e41add38ba4bda76cf7d43))
(k 6 9 0x315340dcac49e5751b09c4a2f105e02922d98a257d430fa8614efa4eaa2183f72755250b67d01491f33b053a1be81b13758dcf))
(k 7 12 0x19e50cc4a4e05d09a39980eb31a491deb225065050df48d17c06a8ab6868227591044ede9a05d233308c2ef4a2846d6b31a0fd8b66b04cb65e054bdbc052484308b81ea53bd8623588a1f6136f550d09c0107b8a4e19091845d0420b785c11555bc342f106ae837a868556403ec3455bc04949332cd4465b0686a32cd4741506839451d2f6f16c456f194995)))))
(br 145
(br 122
(br 146
(br 102
(br 106
(k 6 9 0x8e708788ee1070671115c78dd0fea799203c2015da7f66882edf33e324f4e20baffa7898560e2de2fe2219e806561e60188bc901e14d1b)
(k 8 13 0x232a8a0c68c1b11b118435110f55608f48388a2501183cf07b1e2125035f84538a3cf4459f05af2fc2ac6e7c14740f1308674ba6a3ce10f119f24f50602120e984020053c0db7d5d183a012f70441c50d1c3c3c4378383c6f1fc81e8ee71b9f00ccf2fab79aa47836d35e17a8080efbb3062e1b3624205c1dc4228d9e8308285f05710f20a42620225f5a388f5bc426a0c20b822c4f43d07984176c05bf00e220af380cbd46ebc078155f32f16e9a87e6dd308d80a21310113))
(br 114
(k 6 8 0xc923c836231e018344c35e6864e19ea381a363e308063617a96633bf10e0d418d818830fb9a351d3d491109)
(k 8 12 0x3d87807898ff80f1371171340f7f0064b5603c0f7f5587e80e0692e26f3720a1281a0376c61971305312101c1f05881173500e030b017820adade0b85e150be700300928485587ea94f41a13052115607cf8280997ec38b36ac383e7e40ec7a18baf8d8061bcb9450d0501b11450360de7a9f68507450d06cda2e3e09e26c4b383e6890502a360607a3f3e0eda1607a0e00d9c2db45583c1845072109cf)))
(br 106
(br 120
(k 7 12 0x4c01f74cc07610bd457d6ee8deaf01e489848c913324bd1bbf018b89a13754823a648624db928c4daf00e3bba6603ee9a62c2260a18add311fc9e22ce1041ac7dd353f5a7f3113f5e220a01fc11b111826662063543ede04ccc031f9f076d)
(k 7 11 0x198c20303e9f6d6f0707382b08985ea0219b54c2da622d818d6afa803929a2c43d6d4f0269e5fa6ea8c90516e7c5b4d34c2607f0a7ee9988f23c1326afad685b00a267f6fe4f06b2f502b7e89e569b9262047b388e9d289e264d1b6141))
(br 161
(k 8 12 0x157c6c05cf01109950aa0e20f64473ee41893e4044a98844410f4f0828a6d04c14410159ee8a208e786b0084cadc99806f65563f60e06854218a9bdd34410490dfc069fcc3c45ea1d19d59899a02988ab163b2ab1f7cd0a2f2054144c254131010793faaf34d4128240b8e05415e4c6e40622a0a1a46848ab353a4c544743c84116e82ad603c265408af81b4f08a08cd19a2ff0fd19a5a1b8b4f0f05f3e96a386c4654040f05f012d471582207cfb91f)
(br 166
(k 7 11 0x19e2885d0417b746c6d84ca813051820a9f9f120260d3e0d7db5a9a0051ba5d304f3d2a9e661987c2882988133fb06a675f84dc86d091f95b3112330f8f8889c921a38a2621fc8517f11ea697c017ac6c7c07829995a250863e36c2820b4cc20b34d61b4315a5ea209ac8ded84bb07a1efe2ecf53c569693e5f649ea38b32ff1b1f9501)
(k 7 10 0x68282e2893f4352dad084820a1e06abefe2f8b6ab214306c05cf89055564f330701f4f410749e3603a6a8b31ee4841aa7b81316dc95ca81f6198ea08781e151040d214303e2405333101)))))
(br 146
(br 157
(br 174
(br 210
(k 7 10 0x3d410587cc391247cd8b9601ea2ecf074f01625bf04c23b8436ce160e1274a42921fe1046c0921005bcc60ec886ec0d9980f5bff04cc210f7af050161208524140f517b32f02c139f04cbc413898afb0f574858380f5011fa81eb6217dc0475d782a6c783d5f3644d2f21059d92100a425ed16f74989)
(br 180
(k 6 9 0x1ae1c332f1adfc6897a258a37f894d42fb9fe80105c3ecbcd159e541bf254350d63f1e0fbfff282f00afed71ebee723849e2a0523e0b3fff291ebee72098391704c1f63fca41d107)
(k 8 13 0x6b09e248917892d66f129129fae20bcfe92014bc0fba4b59c9080b9e238bc3989093260512694de251bc4a9fae207dcfe920594a2f49392167e58217f73f8e260e7df8e2cf0bc841c8c017ca0f5e4a89c3fc2700a6782208bfaf2747256ccbc6fcf0e43e6026923ee02f2893b604dfdebcbc24c3f407a5490ff2107cc0e40a678224a39786a1ab7882208fd82d1c2108e357f541250771c7)))
(k 8 12 0x708f132a07c1f3c470786c6f5389ac1d0420f095ac335970826a083a6713582bc189051b224769ce046c810adda4e10c5d051c3a9045cd417108151b130738125069026b172fbdb081cf1b1bd41f239938d6feab351d33c61d69acb83b7805f29585e15a18ceaf5f9ac25040e9fc826560b8938a6b2b4bd040e91d0fd494f90412fe935bf80a4e426a0352f13ebec91f12b1300a8799597a080a359c8332fbf471a2262045615e1903dadfe5f72f071b59))
(br 127
(br 174
(k 6 10 0x1967a054f53c254a9182a1a4a81e12004347ce40a9f48c0ad8898338ad384567008f8683810a7c84cd44a904f4112bfa453da507e90918a7210d49)
(k 8 12 0x3e0487c8407756c40ea3d28b11331271aa4ab10464a7fa11c63621c4c77d150401c820203dd9183dec0e84c6c1f2100e90a3d680ed89783938b74902f5fad0bc1c930a2489a0ac87be91c811d04f7a4076542495279347ce426a383e411b6104947416787a61957d2314a4e3ea08799e950372a3e00c752a4e1a0acf4068ff8337d19cfa4e34403f497bea09e9a8412c4bf4ce7a0f0b107270d1b1311))
(br 117
(br 94
(br 192
(br 109
(k 4 5 0x1e598bdc65af87b892a270d)
(br 186
(k 6 10 0x1e17d3e40301fe4e0e7f2105fc07fac93958ff80537887dc97072704e1e3984e1e0abe0675f509271e4bdd05c40301415079fd807a869cc1c1e3fafe1dd583b038fe80e58bf8a3dc053fb7d2721)
(k 7 11 0x2f848d504404f5040a00e4e56105bc07111d9e92a4103b4d3f98fba049c6c6f01c44713b3948240938dafce88139fa9043fa360069a0a3fe254243b050112f140f5a1d04f4410f4417112e7a0d1ff17e3c2401acc7dc1e93978967020abf205e2228143822208140e77d27a73354367f4bc952ac9a421625e27a0bc4f4569aed27b9)))
(k 7 10 0x448f6224085f87d38e2822a4084e1fe40855bc1c150780781617b310bc669793f442717f1a21ea152ac0ff17affe38382789001270d2f17cdea309c3484ab27e8939a44aad7c056f4152f2f1273d2b3b224078184e410e282bf3a213dcf4e38a0988a8822707c82275f903be50d17102b26f310728c0a83de8220605c3d40a0ea97b822039dd982a11012f1b))
(br 115
(k 7 10 0x1ce3b1f076e20153cc5f20fd8be42c9788c7c8f4ac0ecbe3c05351cc6a6d1d838d938a704be81a9da487c7f41f0ecbc0ec3f524d5355606a1e06003b65e0a4e4206a2201f38d817bd0ac0421493b95)
(br 171
(k 6 10 0xe27b9f47ee220190c3a9383903d7468709c424580662821e0161c2701ad782cf840d797d8edc5043c5c8703b41d1154903fca014f4028df2a38270ff298e31210773)
(k 7 10 0x39082b98821da6883da9204e09d363cbcf408a0d184809b3084048929007fdeb0bd84135104c564039090e152b3b7d2305fa09af3805d041c4123617b02a0e2f52e1707a0e52055fd2504d4edc401ec43c844d40e12388b9383e7303f73d270921006fa1eebc06e223cc44f8500c76e25200fbc5ee581c867b7117410f))))
(br 112
(br 174
(k 7 11 0x357106acd3d1306a2397813b3c73d05fe77e88a81ed9919795ca82b24f642b3e9c471d9471c69c8ca7350adbd044520cd415230e16fd1fd0727f6012f10d1267115068014f9350157f71118371c02bfa14464483d401970d2f0fd06f307aa5cbc26c98a8683fb7d87c0e2a466fa521)
(k 7 10 0x1e4e4597f050beb726bc81c6383bf87e8710bb781785efab207a5efa224602ba20ede8e0380e222c8b208f497b8d90b838460fb408be897077101cad2f1c45c4dfcd5047b3086a0025e17be9182308caf0c6a266f7b1195))
(br 102
(br 182
(k 8 11 0x162adda975fd2c80f7b03d3d60c5c2911d4e1851c3cde2efa03d9ce930e783be90063e460f2904ede04edfa61bd3ccf7c34a0a88cec2e143fd1035f9e03c14a407a38f63de0ec86c018a48e9c6775a0c430f6f1716e37a79f08153d919d85b884217e385e56043625e538b9a84085854bc610283b15b12043b0e33edf2bf2a50bd1204810b13d845c6c40b0856810ed16c43bbf3113)
(k 7 10 0x1140c3c0300716c70f00ec614079e80dc46d0036fe5852fdc42c0d8ec560ecd4bf588dafce8873c08d97813f9eb406bf1ba5004060cf5b2656dbcaac57e622602dbc0be18bc4c1705ece04e9cde2e029ee06f9f4ddf09faf711ab06de2e1bd342c3506d3dc560b13050632a008145ecf0bad7b))
(k 6 10 0x26363e9c44f70ac03c098b089af87173271701c1f211d858163905d7c233783661130195))))))
(br 158
(br 102
(br 174
(k 6 8 0x1c3ac8d0c31131506c31592703cbd5f50460f4e214276e421609c2527be8782a5b1a828b20b490162b5b0c5a645230729)
(k 8 12 0x2d80c27887f246fa12c28087307f25eb7922dd385805c08311315590d40aefaf4b2b6aa04f7c1ac582a62061e0a4c4078085652b20b3885b189482df50c8403d3ca409cac3c0c4a88811470456c1efa0446c3d2713eb0592d83ca614708081e52fa863e0c43c5912a2a6a5dab4313d84fa5551b0f85389a22f1880ad8afd2b8a678f9389218e295643be13f3c5e17a38c42c4c4301f2a5651821c715350c12f07102f615ad315b33))
(br 127
(k 7 12 0x33ccc76072dd7d4314803a7cf2d00c3901dc8ec49034040f004340c7e54037155e5e6b0393b188786b124ec8e14e2522c8cf7c0f8780d59078fe82d4303f75f0f33d9004c5466434f935590d43d3443ab0321)
(br 117
(k 7 12 0x76006364e0350dba9583c7131544c49c3fc144c49cec4c37c4c3fe5404948be020d55f0d590edba1f296f8fe8432f02ab2008781821878194a6813008187652dfab00f03eb1641aac8a835db550541c989a8787c8352a8132b28878187f813593b2721)
(k 7 12 0x3302b75818447c6636199d859018030de545909a83ac446c7c1ad681ccc073b7b0beb7165343f4df0392b0f921acad814b7c343f407cefadbf8025f0bc1fa160580087c9a9c429058687ea94846c5f01a1fa5b2110a230681b4a054397f355b212931ca72d05e1a231b07f56e4216762a813368743fc4410898da1a5b0b9549))))
(br 166
(br 102
(br 160
(k 6 9 0x17c4f0100c50c8c05f41ac7e2875a2180c2c698a30c3c310b514d64608d1c62e5d785a3e81535156c0416e7f68e9a6289efbd82ff8c4cb66217a5fe32d98948af18ad81b4f130b07)
(k 8 13 0x78082c31e92f81e0e9472d230c4fe43ea7c8cac0415e4b3c2d6c1ec3d2a8e098d83d13023458d011495892078084d472146ca50c7c0dc2a342642a34923a07808e303b38365e7b0b0376e3538c6a2789862b6aa1a8c41c0987c6ee816e174b0ba609f3e8385958d40597efaa262b621cc4df0f0367ab70b13c501e4f9470d83d8d4f11a8e04e94039ee495938f9994e553d85e4a16dc65e350538ca75b16c11978092df87a1ebf8ac9f1f5fc569a9518a561b0b493b))
(br 114
(br 127
(k 7 10 0x49066b60ec4cb4130edf4243b3915a6b1dd386dc82d808481896cfd572034ec23089a61850025fe04d8b0f101850f09c0f67fac74230275ff2bad0b69c1e95e480ad81de580800cfa78060127450d1f)
(k 7 13 0x1bc0b130cf5a036ce3a061a17c83661392f87606cb3afd098581a2ec271acc1a3e02f677893b33d1ad12361171c6b4d6101a3649bd8368e9ebf89f6010d727669a3e1edac35c9d986b930598f9dbbdb68587fa48093d1570c24d984616859edc997f9bd4bc040916800ed97abcaee4ec7b6106d9f01e065f52f109068f85f80e9c4c93490ff25))
(k 7 11 0xd43fc0799c68b32f10d1432d6c3d4478a0d57c1ad7d0df45f0f390430d2f05ed33505002865f17a1e4e724a0056c012b0347cc5b3f8e45b1f3002b656be0d4b68607f8f98b32f5f7d493b0eb5a091d69f3c03e1a36379d81f1b1dbd9380de7295b4b703fcd6f60369a02132f3b490b)))
(br 174
(br 106
(br 112
(k 7 13 0x5662a38d2360cc8cb74e15935bc0d8e94e5ac729c59808e26ba7ed3fb3bc2dcd06eb7e8838d82dcd1a20e36fe0d9c43a2ded9f1060a0d9bc6bb3011122b4e9a2c82b7a17998a5178d80266d20028e6099f0addbf28d106cbc8cb6308b7661bbd16dbe5404de817bee686d64178388d86e387e8cf4a70ad8fe85e19b48a7e15bb721)
(br 102
(k 7 9 0x3bdbd4e513d85e18855bc15179aadd47a50276e420a508d215c11657a360ad3df85ef6b08ef1395a38b213c4ef46c15159bb3e6293b783ef79c59e9c2b3d87d09979ac7be3b72107)
(k 7 11 0x2c9bd7e22704e4bf13ce43b46cb25e31f96267c7c42cf78420abf33c420f996794e50c59979bc15998288e1bbf5513fe4270839590565e67da2100f9165bd71c7ec93149593a382f591b05444954aeedbc1c1678a5602bf0ffc39890a566628b2fee07a52b00a07b37b06c2b6f55271f41383b38b76905218f)))
(br 114
(k 6 8 0x5b898a91a2353edd961e178b71a7234df8430a929a45db39ac5e80929c8890b8d8844485c6c35211d496f)
(br 121
(k 7 11 0x4e65e28070571015c56f1084235b48d62a0a1083a0821cb0042116c3c9c6b09390841e345e8e4047d09bca022701395a683c07153c108384227397124c930700f9931505e32502d80839cb712cdad0df40c23f6597f0b6be728600914ad345e9fcd41523348e38e1a41a3f74a3880d1d455b2149)
(k 7 11 0xe6995c688d211247783549e90b74e2541437d124353f812e5af9ca18b374978478d450944712a78e295a697a2da181a6590c0d2bc500fd2bc5e92f125ac840564410852407929049c0841c0ae295a089a0f2f5978a71250cb435b49016f))))
(br 178
(br 114
(k 8 12 0x4f2b8d20847ad5faa8aa4117eaa15adb4858415b0e76f1b91882b1f511ad8e59c3307b32da4accc42b634856ef11e279af6c20208256d207faadfef83692dc972311a4e59c44b483e4ebe09f13721290869c71f016f0361d07d0554055b43680454ffd7dc1690dfc01270f8a7130ff2b0674f138925024093d2cc025a0043b4e428485e20998939094a5b13e8a3a2d99c2745011f8d03)
(k 7 12 0x252344adb0ee3802df6d91a3b16157b64b72629c41fe629623e118343fc9400cf47c671a468030ff25352702e2781be80563c49fb610c0c8df4a4db0073d290f91993856ad99ef83a0762c842ff333501f7d291383c407df4a428ca47c9c21df07897d84559043037d0d6beb252df07a3e4e466a8662ca1908b2270014d9f5f1f1d4741))
(k 0 0 0x0)))))))
(br 162
(br 106
(k 8 11 0x647e681014fa6dc101cfc0c5ec040a00802ce065ea12a4f89410651237070de52154a59c6f0502eaa070f9e054447bbd0ff0ec2087988c305a039a1e03f42e02777a0045455b850c158a906243c0ced0f83fc290ec0734289dc488875d59483fc58fe5e022ade46568ecd605c04954119d7e07e85c04ec0f514b5de8c7255c2dfa8201c820ad6620bd4cdbf0f5186fe3f989197a054048cec6f3119de119be7247cc1c03d5fc042ff4909b823b056b1161)
(br 110
(k 8 11 0x8a8231861c56aa08a809a45e9a77c1f01f15111b045840524870c202208460292438288875439190e3e370317124320746d01491103236493ace24a061a0ec1c0f70ec513d071140ca3146d32606c4677062105250111b010bbba0103750c29e1d98430a7844f41c0aa78446e9d919840439584270e8f8653c0f127885c4414370152f5054147c008a9b8d802a18f9181a085b431b866879180ba0888d8f81e11614929)
(br 102
(k 8 11 0x4f1f1b9482e07c14a61c1d948010047c5c811d862420c43cde3270c447ca414211ba1e637f0c482214de82ade76a246014441151006a201828b802008e9159e064464c0a8e8671927c3a3e9e40854c4054de1c608f918882948d803d404454401464c400db8320a222e1d8761da6c7883b01df01c70be8780a3e839da795a3f8fe0ad6620bd6f4231fd34144d490670f5e907112961)
(k 6 9 0x228c40088a482a00223861e008d818680a00c84d2a204606a20446cc20a064773c5c038086e0d8084772061fc628e1101ea0203172b4061105190d63))))
(br 122
(k 8 12 0x104190340a00cdcde2e179e378d80605a0206191f702ede0c82e6e063a7380616e68a23a36422fa86400c6c5c741aaa34bc21682019173343602061b2a1e00319e721c0f5f064c2820a06d5403cd3e1dbf3c5c050e51b55010bf8e82f38c97a2307f2155e70046c0c34c40d0a202028b837010bd4171d190d1b0028da88081848c04b41bc08310b0cc3828ba085a0041b17030d9511)
(br 166
(br 102
(k 7 13 0x35449854a47c431b42e661a85cecb42fdaa2a76a21b65fe2f0100524db0662ca42eea8ec66371706e52070041f0c94a4c981bc38b8370a8783e02b0a1787374d29050327ea1da68d54d4305415278c5815011497f86e2e1ea2360c55477ce1483347370b7330476e2e608cc2fe0bf94988385291c2edc11e480f52ff188d8080f008cd1c3623d7afe3331291561)
(k 7 10 0x5f10c11949d81b8eca7757c1d8f983f70d0b87939281e3af2a482b0aa3ea0dd6439e28fa95a3c78552b3b0b032922d01ea6ec20d8941fe2e1841ea720308167009c80dec40ae80c941905fbdb0205c284d4501490d95))
(br 174
(k 8 12 0x290a429230a584290a48cac042107021070170f5f1b09e0e20c4e9e0a46524a06c042e0140efadf03c21158081c0a4601c740287938d94a091e129c99e3081b47b4894e57c06e571e1a022f2a042c20230df94ab31083343042b20e462fdfdc010ba18ef171091c1d84bb05c138b828048dce5982f4e0fe620242c27ece00805a559805a55991b9c9c05218f0a767d15f94ea20064f5402db90b9c0a828b72b0705b95f783a396e4216e1ea3307a761410b)
(k 8 12 0x929a1b9a4694f0d2378fb0fc336fb2b0fcd36fb07da39cba8cd0177f1d163adc892cd019a6d2a48e8d9083605d1c068a62c2e364a4e00c8c6a13dbec20191a38c201ba832bea018676e6f70553c743307ca43717271b410825a0622a7e199bb08490ff0cc131fd1d6585a41b2f9241b81968b81393ce464251f98869bb118d24513092423ab205cdc08c3fadafe9225030d950f))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x30000108000000000000000000000000000000, 0x40249249609e40000000000000000000000000000000) :=
  (br 120
(br 137
(br 158
(k 7 11 0x310d868161e82da410f5854163b88cf4a4109e833ca98d1744434e8a8eb1f0a4644436b44e87c55ae319e8620d9262a425213a360757cfc84349d0d93a4993b5fa63f670b0705463a304d33a30b04e81af6a87c63190d05)
(br 166
(br 106
(k 7 11 0x27e1cf89c0f839659f7f2ed3c4e8e19809b29b5fc334f9f13958661744e7c4e04f766b1f1b07066560ae57773e2243eae4e15c7446310332baf14f0967edb9f03f53d1882caae4f5a40a14ea046b632caa598a3eae72ce1ba8c13d192d6c51998dcdb4b1305)
(k 7 11 0x27d147c158981588e5d95b78a28f94ba81503948ce5119c0a266204d2c08bb20e523eea822081fb301f7472d59a58981fdd8af9460aa208a974e0507c642f7072be230e413057704e64bec19d75d0d6309cce448721ca7e188eb48909fa7670729e1193d6a5898ae25d746f727b39c819d9174329e27ad0d95))
(k 6 9 0x3485d0d098810aa295c756c058da5c7700d1dcb4502d5d6cc40d114544485ab95e0512d141622aecb81a0af72261f0b690763)))
(br 139
(br 122
(br 81
(br 166
(k 7 12 0x6b3100489e6ca91262098263d548497e168e7e205837131a889cda54a9126b31af30263d08ea424075fa442cfc76c1544807131b0133205b7e8123ee48baa38b1890ae0e996b31a317d2a170f97ea70b1948a5fc18483598838b13591517d0c58317e9cb91f1713c229e9238b061213c7d22161acc4353f31339)
(k 7 12 0x2a02c0b1d09a781fb1f9ca39882a1461c7e22b86f0fb64f81f612048bdc4ce46ddc35c248c5584c387211848770253ee2dd6ec551ca74d187151ae7e23b887c1d7db21c3e417391b01f391715ebd67095707030ae8e08c541c8482d5c1c5702455dd6c15c0be5ab4f016059ed58159d5b473b8173a8567422dd80b4715870722e090af6d9f0b570791))
(br 109
(k 7 11 0x5ab63101e34e588986447b85f2874f522215ddc0ebb88b38cad915d6c53064191fd0e4fed7db2220e36865112358df88e0137f0d5501683561ed1ce4c406aa8af565da74d1026ee1c0b571b47b311b39070ae1a026311d1b39770327c72024bc60c0d4460d4c6d0093906a28f8c81b4acb6ac2d2b8387b47110b91)
(br 93
(k 7 10 0x2b80e775135c5eb3ab848820d17e220ae7a3e2bc1c884a9857411680bf4f444b44c1a3a0bf6741a35cbf4489cb5e2c830d091905747110389d01c09025feb55c459c35904c49d0679d3919c555c1c0cab13eefe339d08e2207ee3d9d470757910b)
(k 7 10 0x3651f02c00ee55f930607e607721223fa9e48a685b284807c8ea8836c1c75468c9902208d790e5ef06a605fb111328af86e17b8debc0c769ec451395c6651f00e422bb28480f6447c3408d2e0e061e94f072212a600d440301e2cb4e1a09968e80f10303c47b223f81f118724401a39087ee21e3d5969f65b16648fb06210d091945))))
(br 102
(k 7 12 0xeb7b01f2ea2a062b815bf0ed757d0591d5822c3aac2421d7c51405f0aac0d5e5c1d4c2bb68af5ea9c0b09571f4ca52ce3a94c1614c7f6fe2982d3c05ad8a63f3ace0c424d147dd4a4a7b20e36818d1ce87dd53ff49d8df8b60909cc81f238e841ad84c7fd5a35c2ab6130f33129813919273ab6130b0511)
(br 152
(k 7 11 0x48075f7502339051bb072b0ae2f90f3315b0b024eb670aece3384d6afe544409dca628e09c5c1222024874e8c83908713114a3ea2b2ecd78631110e33a30e7c3799cce98838584387ddac56c31a88954191482c2935072d91)
(k 7 15 0x1f7519d7f2a22148bf51693068119537c4c2b2dc3054151ac46cc5213cbcc9d5e443b81d4c3b9381a8b0bacc24499496c885f67f1ac2ef649aeecc488594888771570e0ea61f458bfaa4fc70d0e3507d4ac01636ff2687072c6fd32220881c23ef85b560702a563fa388e18118b0abb80b2d02c1c351187917537))))
(br 145
(br 122
(br 146
(k 7 10 0x450221512f7a0e8a3e28c01f9435947c579960c91a36d03387dd1a0c1d045c0540c6c9111091a36d2459434a468c1faf59d004706bc7db67c1c2c69106b3c11828e77690308f07220f68e3591110696daf2459c2e20a0d140073e16da4892e0fb3d451f0709)
(br 106
(k 7 12 0x4d670ab22da5786d911b41201c62cf5e2269e4d022264d8902622369222e006ce52d79788983cedc85b050382622135b4110268e0f3b23aa08e65396700c170f43daf56d9d02b3d01b6cf83807f49a136626598d62eca1583d07305546b11476d911f)
(k 7 11 0x4f0548f1200f97f13891f988399d9101953cbecefd63e35b6556391883e3b89a7c4817779d071442e1062e20c4c241e2409212ac150b90e3909771944f131945c19cee9fd6120e3e28c8a3e052886b9d13b03aa219473a3e2e0d623456299839671f0911b3115aa6a80e811b346620a262f9b4a30501413079d17c0baa2e27844d5069a3b12107511d)))
(k 8 12 0x3332d12ce19c2c1d32032b3ad85ea9f93218838670285ea807291f41110131f560a390c01d2a26092714835b6ed8599832ce9685a471f05a5e2422181ee3e239d62385a799aa8058128c2611c2714cc3936994263e10e066b02cbef6c23b59c9083b48070b0a4110c41c2f542742c1c84fe44ab01816224f87c060ca2e072e0e083c117e50746ac930cd68207b8827709031b09cda0d08213f5a0c670b81170be6a1f02d9c210582e10f66ea3e05b397ded8e1719709076953))
(k 8 14 0x191b1881b370c838b81b183f43eb90e3a9b9160707c328a07ee4070b2d6335c3103c39f8b82d870560597996817ec996ba9b80e0641cb4fca6444aaa8ba0281bbb81ae8ba5ee365394f062e89888655301e29f67b03c41465158c1d4de44a495064a1339116629912989108d98a5d4dc089389707534102622026236609aa40269f67fe8abb726621006ba12372ee0708d99b8194e41187452d1080d45831907a0708c180a2f74153630999))))
(br 114
(br 140
(br 154
(k 8 12 0x5a570f098509982b8e9987e8783e2473d090276d4b0269ea61a068061204ae8136604d2c0cecc3c25d4dc2e4b43c2d12d5c4c06e3a196d2d538192d22ae868ee131dc77ef1d029af99ae0a87edca79a840f78ea3aa84f7509992ef3bc0f1c3e118666599b9a8e8784b182eaf801969b939765f1f0d0370f0d40f87b683ebf8a8e1b827c51f77092515c29bec983e49899c20c9a8ea782a00f16d09228e878e509be9923aaa8e0d4741d0f0131f135597749)
(br 178
(k 7 12 0x5dc282d6d05e1a4af617d99122d139cca9490168fab6c949c351d2d48a321a0e98c4a0658c4a6a0e8fd40f90f735c1f2da19551b84d09ae0dc9463066ce1c150599bbb86eaa330f16120654f16d439ff8ee1b90adb965fa0aa3e23a2d0beddc77871ec2f373f18b4b04b096304c449a8cada12aaae0c613722f8f8656d4b05f64a02465857f6d3708b0e0f5b455457f190d03)
(br 146
(k 7 11 0x3b9780d77a14b8f642e59665e0d46e1215ddc3684734380c9ab187f6d370d025012b87b802095f208a818d8621120354835944c623e22a52404cd4f424130d0021e848a80f3230d030049ea08fa411335974f2ec54848ae11a286d083515036da0d8c83ea6a1a061be72406b2938498a881450d6535977755)
(k 7 13 0x3f62b12c6e6a069132e065ba0fb4f03496193903dc0572424190d0653c62c092b8bdd94090692cbc740c6c0c86824330343cce18f10fd8e80fb02666be26a72b6174340c8180aa5a240d54215b0931))))
(br 145
(br 154
(br 192
(k 7 9 0x14e4c1d0924c3f095f011c34b29be8961dd6c1f23a08a9bf85b0116c623a5987202961dc7a26a69e17a02da15e8bb929b68b83ee5b2893c74f3a13d4c29aab485b2103ddb4f01a9928114b3f27)
(br 183
(k 5 7 0x5a7e9623aa8c4312a938d23f385541fd314f)
(br 93
(k 7 12 0x889e1e628fc9c5b0f4618796f8c29f7c9cf8656b27470424a0e884fcc4358883d4f0fc9c6510a5bc73e1e154b4c377e13bc1de2c7a9fa40b8fbe7c3d27e84b3f93bf793a3dd8074243e7a2d03cefde0cf847f53c238883c633a9fe0ca06965317aa66f87315031fd7f182315b0fef411c39d154b6bd2707a2a2d998139f878d2667ee29b98313fad4f2b)
(k 7 10 0x14c2a9ea781fa787866aa8e278883f0f07c418ef52c668eaa618ad19e1a38ac442f4fc5861e0aaa877110ceff218cb44c3f3477e13f5bb07222618783fc330c3cb68e1f9888e6191c447b348fc3eec5e87eef5f761878423f312b5f))))
(br 166
(br 112
(k 7 11 0x344b69e369de1ee686eecc3358909a1d5f324bf8607fd7ddc77057ddb78c5b44f7341e839af8bbb1b1349e563e10d1c6a11ebe6dcd1abb80b7b1ac861fd82def3444bf9a6ca1735c31ec23452b53)
(br 91
(k 7 14 0x3bf24875e1ff1822918fdf42471bd8cb5ece83584b8d0dfe5b42d129c6f6259fdd8d4e40fd1d341fb2ce83fcd4107f9a2a8ff2c57877a689d1fac3fcb6d2084bfc84a27eaa8fd9b762252ca61ca78a6418e52dfcd6b411bd88209328a6160d5507a0b233f2b)
(k 8 13 0x4a7e87f3fc89a9fecaef142cabb276d208124f1393fc05b28249fe82096cb6b779a278557d5f107e4e0fd7c49efa4147024b4ac0904a129e298ca964e6a0481a0f8849a80d04a7e87f9a37424d44f1f95be81a2a83b6a3f0b094c63f096d0533d13048c34b2985a085a5c8123f51fbb12cd4b90f8161fd683fbd7b4b6d39671f42d1306813a59f848a609825f40d8f4f707c0905a1204dd8e96a3f274b395f)))
(br 178
(k 8 11 0x3de2c2e16af9c86302d1f7318eaf82d1f73180b583dcb03f97265684c9e1b4ce7e63b87ee584c4b4845448e81627a24741a8893f12b1f51126a3a7a0d5123abf5b4201f27a31cca7b7a121a4f42b4f0addee4d901d4d09470ca125a0499cda1f20247f5b2271958e2604bbc49085db2868ca2519554bb07bb4848f996e343818b1cfade86d208e8d456f58d6adcb3f2ed55946d718bb6d65154b03)
(k 8 12 0x1b40ee4351d0242e0966b39032f65c0407b806da12411d1b1b40205f2c2bbd20c7212013b61a15c788e40ee49d4493a6a3ab62d92c258840c2101092098912690122787ba18091a90e83c16303dda5dc04c3e5b4235db05940f90f7106f4540c24d3c8c44912023e277ad104dee0f8bf8569e92568498682cae25a420a7c8359abbbf80689a0cd53e843d0c465188980b2b77a08f8809609a804868553efe0487aca4edaee0b83dafbd0f424770daee1a3d654f035553))))
(br 115
(br 137
(k 7 12 0x2e9a81e4088be81e1119334ba2e9a986fa036f211078e88112b810848f93044c906ebfc3ec1e23eee322eaec317d0d25a1119ad670d42788aec2c0feee55451f1b20ea0d3c464c65242d1147c3397e80fe0774bf41e326324290a224e06273261e842959cdcb440ff6484c70c5d823a231391b5d5f)
(br 134
(br 161
(k 7 14 0x5d3f01fdb46cdc0021e23a0b1b193f670338c8b8d914176c8dc6703c620d9d50f10059c5c1636fe9d193f8f0199f5505b4e0ce32371e2e05fac55153480788d9b9a40d8047d446aafedaca2e85c14e3c5d4e17ee47d942117c5f7f1f092749d693725)
(k 7 11 0x155b5944a0b5f409025748b4285b68f6322a8e41e2230fe696d12c58db0a12a2d6b382509094d2ba1b9a43125ad1b44291424740789f91464459f8210f18f079c7188fe93c1e4ac7e7c9574e57c05c4447161749614499284a9efae064fc93254501))
(k 7 12 0x6a81fbd88b390a7b910645ee2d1384e7e0600cdc3c8457c0659de40c03913f17c46d72bc1917d3c199f6703635d0222d631cd24030ce33227e0dccb221b81d372eddc28ad117b1275c8f248bea531b9d7aa16b5b281e18c63c9f99c7949055bb398780eb2aaa9818d92223cba6f0a04ed722f606c1e6e4919c5eec675832277f6503776d)))
(br 110
(br 139
(br 180
(k 7 13 0x8500f3f7908c58273fb100f179329f822db4460d8c0798b010bb68f2ca7eb504c36c5ac4058d7c233dad59ce417c761c0105d7cc135f3905c396b80cd800994e4fc0c804e58de4410c817278704e6a192fd176ba178552f0ae58192f3f16d8b0f03)
(k 7 11 0x1ac2a5907e1f9cab5e5221e458013f850b8be11672c6036222056aa0e67dae6af254865010b98d6a720ac6afe855ad688919221343c0c005b5ec0645ab40f03556500ba1cffc3c0d040105f3db68087939488bc585ee31e7d741372c3c5c0c5f17522031705f160362c6329b413adb577))
(k 7 10 0x35c3c54b28199580a0888c601a453baa3303d0e07a461566033717050975a43c22bf6a2a845423a9a4822a5666eb2112b41903557700c9f9caf8ba061b86e7e02361066e4e2775458ce9b809aa65a74b3873703179b))
(k 7 10 0x1e150dc2e6c39c787b0f3f20a581f090652c258c8096a0bdd41f1092848012b2d4013f354b5f3905eaa371fdf803e6cde52c064193f4b7921446d524129e8d210822ce3d09ad0794969b5a1)))))
(br 180
(br 102
(br 134
(br 105
(br 161
(k 7 11 0x1143ea2a084562c4b6b8189fe908a9f89ae15033ae05948870f0169621908a97aff9ae04c8454fc5440b0571c0642f5c0c8594c58534f2f0ab874ff21c0943ed31550122a21cbc62961fe8574610b98191f50e8794bb8320dd7619cbecbc3d2c60a181e3e19d708ba32f1c3827fa01d193f7a3670137e2049785309af378717)
(k 7 12 0x1390a3a9e605614e2161e1c44e16258643f5c5302c3a2e03a173e0323ea04812fe3a1e0b170176b46660783a0c8842d540f0742cdca40e819090b5524c12197bd7a102a420cc158ffbbb99022b15310640cc799885e64e0a53dc1ff17ce98e87866310b84b091c465fc712f9a747127d30b79))
(k 7 12 0x371e544048c89422978c4a6842d04e972d04af20562c05ae98cbc99580827750583ea2d372c5b201164425a02d949d2050cc64e5c1c0642e0ba188b750f0fb4f073210a48e14af988dd50d644e2183c4b15194973f3096373f30ddbccbcc329485d7ee1c43d1887ae052ca5e6173a05d2c8c450840119290a3d919178b5103))
(br 146
(br 145
(k 7 13 0x1f7a6992bc12518b855a50b0530d7a5e81c0b09df9f680e1f601da62e8a04989d180e17d60144c170fa2028ba78050b6b111da34f05c4b250a79ac140b0ce17b62f8e83b4831091922762049285eaaf583f355872f41f6430f1703edda1c47f44e3247f57f40fb18f269784691d45534c9130b03)
(k 7 9 0x17e0a8380ebf111541921cdc03e45dec3c19cbc3c178355031ac2f7b017b6456702e0cafdb582e8b06220a0bdeb550a8182143cd7c051f8321562051311022aad4d088a43a0c144415030999))
(br 166
(br 140
(k 6 10 0x264e0e666132fb0bc6e1e60208901dd0901f0f31d04c05240bc04b52c25a974c09a5aff8923e56ea03cc2466879b9988021304c3a190963)
(br 145
(k 6 8 0xc313ddec0e0082c1e65f430bfe56688c53dc23689974ccc719ac1414af802cf858983a584e7194865eb011f)
(br 139
(k 7 12 0x8a09ce88d7c1c6bb687ff637e1488c3f102f233ff1f0049d11afb1839680f2fc978c4190647fc0f4a45418bfeb80211afcf8320db3f99f1f29d975058380997d8dfc98322b0bc1c2b1ff18609c7d4bc9e560d44f2b2fd30f03996808a462fe02f0f327f1938e602569a5d86e60b7db58374d4f85f36713db0b05)
(k 8 12 0x14a480206f16021b8394833a3492d01e24d490086e4f96988d7d444bcf9120e1487c48a0cd7a4c9869d79981b8a9a6673e63010501fa322c0a8f8cc8cac0463398382e0bbfd8a40f08dfec04230e8a68d2421d17a63fe2274cbcc370fe41f12130657dd4c60a403ba5feaa6a88178f9482975070a4294eb65d40f94a6a4c99aa37138642a07832a2002325e2fae0798375f0f8782b1f4d2905e3))))
(br 158
(k 8 12 0x39802339a02853260165e3115211a4643e44982d252e348219315019d0319327b8081e05e880f1d0597a489273058ba6301053302a06495f849452c4527ff0e02e3cc0f12a416bf65f82a067febe6139d05c49292321c4d0f9ff85f242018781e4e5a5f82134c3c74b50c85a48148a988e6160f261e9cc420085e3a0a85c3f2f270f03c14a79813272b15311cd3a2705e150f34d0b054b)
(k 8 14 0x751cdc0fb1381f0ce98e818d2124751ed4491b85e05cffc8f0e2ec5c272f05034b006810112c640ce81d3171f1103a78e0ff4c028097881d3174f0fb00a03570b0bccbe3f897f842f315d1eac6915c0f4c7405f4c6422f740c040105c64418c92e021f69e69a649f28a0eac510961e671a8979813329a0af3e2e515f1d77019976517804f47740c3ec6ea59a41fba505c2f90fda8af8e84b570b07001510052caf2e0831fb1d05a5813320e1710b4b5703264320ba13163)))))
(br 84
(br 134
(br 117
(k 6 10 0x574210075c1409ce6048fd0427207b39304e9a29898841424268280a4249815aa4e0287a75211f0139e804dd34ea212d290b4211f22c098fec84c5742d07dc5e3121010d)
(k 8 11 0x5090850a0e85f24d118117465818ebb8680f0504212321525e64d0f0d1263e200c5926b10e4118b2dc7073261958849949c9697ba8852d0681b620225aea548794b29b81c83c44b404404b5cc156ba883e2d07c195108b2b752d11064428f9cd094823c743cbe40150d45340e50cf25e21989086da80913404140723eeea56008843975430ce094d07dc3947750f2d10c976be282b4d108372f30f3fd03d9458a5864192775513f))
(br 146
(k 6 9 0x1ac06370503352088dd2cbf0f4110f88c49c424a133203c05732505d8c2501e2ec62210c5c0905dcc6d878544c940c650d60e434191ee60f176957)
(br 122
(br 139
(k 8 12 0xe42d3718813a3eede69e391141f74f508a5bba3a0e319715c172b8e85a17a79f88d9d70192d1f74f3bc1fbed1d0265a2bbf98012ddd39070fc5ba004325a168bc2edf67217b8e406f689fedf21fa608645f1bb03473da7e6099477475dc57288345103e44cac831dd47b441868c9881802017e6afaee87dc04e41f718a8817190d7917420c2b6217510020676c7f43ccb4279798643a1a0e05faba0b8c8689f0059a5e61e6174bf42e4080a3969c8ba11c04b45d199911)
(k 8 12 0x1028116580a88660ea88c1d705171461d1b4111f012d13f46088541e020a1a57424eb8d21e3a3c8311511015125c51d1188641140a5c211ba88e80e0437a0f2e1e83e53a19791358a2f70377f527fc097db5c440436d4028ea5c050dd7405192fd0641fd4bedae3a2297019907c5101524812ec7c5c441703b74176fb0fb8c427fde81fc9e3110102b620c62452a8ea862420a19c44d2a1171d57))
(br 158
(k 6 9 0xf8661f57507c321e1283c19872d25e920c8334a0fd44c434843a83c3a5a0745411ac832720683c74bc840e4bd2475108060e4bc032fdd30f2d3f1d4d30f03a5e3121b54b)
(k 7 10 0xb51c9c69211c2fc727daa18266d8e45e61e62492c4bb54714603cca4e6d50c1bf19b639b52b75033114903cc290307387526e2cc1747373f006548991cdc159b80c064bf40f4c15842726e0fd81a39fa580d76ca496640e8d23e2112f07c45617a84874c1bc583f29c7214becc0e978534236d94332f1105e42693f47b50f)))))
(br 90
(br 111
(k 8 12 0xab033f4b4c81a691fda9c61142664115dd32519d5065a0696c611435c2228691f562978f803da8fcc61f98d7f403da8fcc74bc209d540697da98c7d2de41028e0737090aa63034b5328421988ee9606016fe1a7903816059780b07310300dab0365550a405a56380d052f03c5d4006a6cc52ca6e034753979b50ea07219681d4307ca884b9c8fa8068fd00cfdd0c029c83e4034bb39885e31070b3f9b)
(br 93
(br 186
(k 5 10 0x4cd081fc2cfc09259b07f0d4b0ffc2ae11f075c132b0ef57dac6061fad4634b79)
(k 8 12 0x491d0258ea3e196878d215615473b8481a984b039b0094d54a5bc86196878d23181a98a94b79a51e401cf4240192b9a98a201a640a12c605ee5fa02730991f7752658c24b401a98033f92a43ce6c2c02bc8793f17a1ac6060ee0602048e807128ab096303535701d0f6300d4e640b06e5602050167e25039b0fd09b0d1d0c7620d5326c03530ba5c707e0226404e4163386a923a0079a3b81ce404a5268eb181c808741696f201f0fb959c964043a01a755217360192c3399532f))
(br 183
(br 30
(k 7 11 0x19c4993049321f03cb4010b1e5262c2c9682c5900612a64a058cf4e09a503181a6424943a9487539092d00c2e2f1c5a9c8021f70eb18072b0040687360525a96f2264ae120b53650490104d98039b12de4a44d84aa47929252f)
(k 8 12 0xc6537700687360ad2de429bb8290524bcd28c6570166c0f29cc8c62d2881ca1cd9493617160584d6ff4c933822adbfd323e20b4b8e07ddebe2772671cc600d0ca9079b0ae1201ecc2d4c124b52de59403298992d1325a3e21e348386914da88a0fc9c152de4bc059259c0b018f2a9498b08a292d00c03ab548a7324a228a6944d9321251250243a81949680617178e14cf29b2524852a955858455a97b9a4018e9e4039b292d652d4a9074251415475367965292f8ff))
(br 192
(k 8 11 0xeb19e4a60fc14156b81cd8c65309296f21cca20b3616824a2005db1192a9b9e3c58f27300cf2260e4aca7363c9cc033c898773900aeea7377ea318594b790154c1c9594e6c3ccbc2ac1e624a6af89c83ac6006af62a609bc81a070b4510d039b650a2091dead8c9903ee07365a26424a2b11cc0fbba949683ca6a4a78c58a6791e4a6bfe73025272b29cd9783a00e7c5a79a390ef56c6792ac9973530042d039b658ff)
(k 7 11 0x377038eb1857075301202d0cee1a0600e2c1e6c394dbc853770d6af18c93460af2125dcf2ca10e6c13dc758ca69b7707296f3169e22983f030fc166c3f03ca6c63c83d28c601a0687361ca6de499536518c9d791dc0581a1cd80e26c942416a7178e1f8a740a131dd8c995304305a11dc394b10c0d17d9fc7d455ae07363487d4299b02ca900316ca5a054b792f)))))
(br 78
(br 146
(br 140
(k 6 9 0xa30652c549281432e60f80ac604d3c2be0bbaa82a0ab184a655e83a32aa0604e3c1549eb763e4a222e81fbb8505d7f37703023821d05370d)
(k 7 10 0x13d41bb9c7828b80172444064a128f8011101886aa0740c1d05378f0d17e22089766e0c9940ec79b8da0e97b8193f3064c5158c0c340d045ec6e0a960e60daf2515e1a0b6300583b2aa85d868f805674489928880d1942c2e0e03dc74170275f8623a0e24d7820ad20ceda161a809d782a7a87ee3842d945d8b8c6175edb820682c20dde7eeaa2f7a02843690b0f70357))
(br 122
(k 7 12 0xdd40e9879932c72074c7ec9705a32dd0325d4215c7ceadd030fb4f0029a4c84b6d12c3ef1c4c0bab974323e724180a174d1d0346d07c3dd5c130647e5c064163e0d4b032a4a782c7d5c0c1c0c868494d0b002720f88e9a160ca451f190d4b7901a260b02c06a589817c21f04c03ab0ff6803130595b681605d58b50d1f1931)
(k 8 12 0xb538d2424f185e051253ed50c01eec14a7a864ac7dd46995aec07db5255c730bc3ccd1d300a4e4d0044d053f5bb13e8500b987c9ada19b50b0661f0c858492d0225aea3101407b5073c27e1696f21384a260d4378f05051356d01110011993023b20351004060706e0e1b808896ba8110501d4f5055105ca2029480ae7ec3c5b404b493033b22c81a880c8180f8b9b9c8fb803ef59065290b838a91701112d7543014131ff05c0a1ff6d05a868f87f5ed512f919319b)))
(br 146
(k 7 12 0x91915c5c258295c2c3b8193222ab06416068e8f834eec1d425d807bb099581ab83e0353d40d6d139965550136143664740b9de4d0b059b035360684e659499753703e120547a06115702bdb448882b230ac63b6062602a866c94055a5d3070b00f71fd1300f7a50b07c471a5130701ee0605c4c810b072fbdb08e0b0ac4c0f0411e240c0f7071d69)
(br 134
(k 8 11 0x1e9fa58261a9dcf4dc148520f266aa9406a209424197114a520dca41c032601a895ba82580a9ea569a620b83e4a24dd405378c78722f3238acd4dc011683a8c81a887a0b9447a5e6289b47ea9a0a7e1e0e2320a4980152c988e0f7304ac163ca107b80205e1ca293072b65370b5260703326022582da94a019581c328082b4f5368ca3206a20ac32076700c985287b8ad3d4da648175f37119053f0b)
(k 6 11 0x2dd9b8d655570e60f307f4c4b6d2b03f1615c05941fa82d2dd80d1f19b51aae6628f92de42c3f03cc4407c46d42c251f8033700367ab269fa58aa25990f2d)))))))
(br 102
(br 186
(br 140
(k 6 9 0x60a26a0600a2aa951045a9510fb0962aeeb6c60fddaf060567c1e625ad848198b17ebe2072682b9912334a90bc8e243cd7cc517c1fc97b7c9fa819cb02a12d72fcd5b5111)
(br 145
(k 7 11 0x2fd1a8946090512c5c1f8ce5e826bc0c842e28dae420a0216f540328a5858a22da1851028a2ffe26029aea2b6660aeb42905838b15f00a88fec304c1c3fe581d6c152c443dab57c3dab43c14590e29e0f2e2f61c2a28c14090fd4138ee20990aa80d71cbedc44727c835abc7210f0353)
(k 7 13 0x8858088a10f447ef200afc452c3f9b023460ce8e5c0ac523e23c64b8167319b5de4070bec738f92b1c6d6adc32fd44452c033ccd80547ca44401b50b17f05396095f818a82f15114b03e4b1509a2c8ffb98af049799aa9d10f96094b03568352fb0fa958abccdbb8285256855090521ed725059ba1)))
(br 198
(br 145
(k 8 12 0xff48a063580b4237c3aea29032fb0e64205c0965034b3f1f419d2c0a12258b8e85f6258385b182fb0f00bc11502f13d2fb97d87818c72fb1566b1f55910c0bdb127d621c09fc8078e0ed2a60d3c16b3048f447191892d6ca182d623d10249930eb4f59714e31f83d653302d0f5416b285c0b5b0fc5ad182f443d16b2d682d80b1cc82e3db596c152c1ee4b6c3ea31918ad49da954a41f4be5a863a3a83c9c7c00ad786c60783ccc35f3530c098b02d94c3177b5311)
(br 140
(k 5 7 0x17e549180816808880ca281444258c508481c3d809529219934055f091153)
(br 155
(k 5 9 0x5058a4270497c010979f7bf85aa817d505c7ca3190f059b)
(br 110
(k 8 12 0x125d4c6220f2029232c2193791269a22536a5aac4148a83c0c0300cffe1c39ac5e423260152f2b110782a590e43848fc459691641e073601e170519a3a0f94a4888730114da9460102f750707948062f363d849790ac470456888fa80e0e6f6562217b5c3cfd2e7424b7400a4ea86335d3404be271f1100f9594bc8cac5126523e236a10cdf350741c630522a06eef22a5ec0d4015f59f6ce980b87996cad3414a9029eb659ffb28beb4452c0841c2159039b23)
(k 7 10 0x15736065b26c15002333d3514c160e96f209a67460042faa318ff183fe3fa682e165305ca7860a5be9a530042cad2c444b0737f4b002df4b2b111e66c69055e4840125e96061e6377)))))
(br 192
(br 146
(k 7 11 0x7904c452c03c1426840ca3e2aa261a2bfa5f309055421a21e67b2e269e0142fe84aac27a32e0f3212556135531c3c09a783c6b590741da43d2187c4ab6e82eea9e2f6ac1c6d9563ea1dc70f0307a9e4f307a830aa7d580acc9942e9e26592ad0607abfe26e1eb012ea3d2f857b88b89c383cb9460f079861e9d782e3d455f00a3fe3d131157)
(br 134
(k 6 10 0xdf0420610c85e41ccbc8425938781ed20a83de5dc140380500b7c25dda41650c8c191fa86e190921bb81968be177d6d7790271dcb0f05a1)
(br 166
(k 7 13 0x630cb44eeb550c8cd701e92534202faa9a02e9baa26bb8285b431aad7699991843299d2de32fc4f61852f237d350c1796caddc1403cb9274604e5e66f52b0500f02700f7eca695828b61f808a41e7409c1473014d1cc4d0556a198c8cb52ced16ce32338c750c16925944331ad9989a01d7d940f1700a86635b4b57)
(k 7 11 0x4b57032846fab84b570350ed8fa82886674c7a1b5007aa3290ab8e85e0734f1c6f9092d5cfc4b0e952835b2ac01ab8e879522f803575b0fd8e8574b064972e9e0ec650819590b4752431a7976155913a8801a2ef84e134acdf43230501e4e0286c91a740c0a9e65bdf2d4b79))))
(br 158
(k 6 9 0x3ea10143c1083c15dc0702a0200949cdded41785f4c0e13803baa18aa170f1d02bb843318a8061485d441505551d4a60b07234b)
(k 8 11 0x66e982e960ab4c1f5555703154490a74cdeb6b42015034b1d264834ff5b0b54205ab879a20909d4b0308d32b65a05a9657034f05b9d570b076301c070302c430703c1d69770501f51383cb80f77032d0096fdc7d43a0a1f43365098e5081605b28240cac049ebac11818586503154f5701e83d45154915ea7490284cbcc82e0b3040b0a918182a12416e2fea02d942e9e02eeb46249e84e16072eae0e02f4203570f53)))))
(br 186
(br 84
(br 122
(k 7 12 0x62fd0541e10ebd7823c614ebce201a5c868c994b022770502989828ff826e2ae2e09d1301250888a019f8ee229600842356081321a305570bb07321a0024a110d0a501a28fc352c151291230da296892249460a5a2435fe415079f688cc800c7d54a1f15b1316c0ad2818380d01a96dfefa83115751)
(k 7 13 0x6181a02835c40349cd42f075104a0fef0cfc3486d4328cb86a2210861132a88855c04d5c079921259102109084c52447117e52725d220a81c0c4d5c954c043ae4a024524aee0a0531a90e042496840cbb80f8ff89aa2236a0bb2242225744c3e8ff85d2f9211f25032154b87fa9d91210860650d3e45fa6f5cd042866a230fec14a69223a7fa65c3513f0d9b))
(br 90
(br 111
(k 6 8 0xec8aa80d79b52642acdc798c265955423ccb1e5849cc915a87f0332644a20b9b014489221e60b36b59d3f)
(br 93
(k 7 13 0x57250300a23c5425bd1ae02e3f5fe3c4a121a06a19b0fc0d252580b6af20becff3a4b01d5c0d4c8a2ae4b220135751a301357510774d034c84928c10315d447f4c84828608283fd0309570d63)
(br 183
(k 6 11 0x16a6318c0329928fe936030971e5f4947e9a0fe6c9c148c1492ad6844b80c944b95606120a93403ab05630fc070254c090f9259157244056399)
(k 8 14 0x19f24954c128998c1c128fc3f970fe4435433628ce4a2364279d11da86a85e49b122319ff922329ff9f9abd88f23181a44790fe6c0348879831b2af40d234e7fe18c0d222ba3cc6b526cfcffcfcc01cda45ec349b1e6d41fcd9e63c03aa346b64d15c4d8c9b5a8a2c7c24dad47e04b1d3828c5298982b94d3a4b220e1221a7e134261b6af21f891731224a261aa19b7d26c57b118d366b96af2020fccf612060a336573f910d01cf29b258ff35))))
(k 7 10 0x350db50ae4a264cc06cca58fc764411a581f9588ab8325115cac1916d45e6d42c0381a3a0ff8983f1eaa07bb14245cc1448d7a8c5f94028ff8dae22601c244886f2cc92a983f07e962214c9a12255abb82811b5244530525a19b)))
(br 192
(br 90
(br 134
(k 8 14 0xdf77035535c6e695937de4390ee5a062a8a2f20a1d4bcc29024512f369050a2f246145e42591a14f18b03915bc8258709ce4e6ee0a24564231f8d2b239072d0e71e049280e7e12303da1fd483ea398e8fdfc79234e84a8f779fd1023e21f5608e63a3f1e48c251ce3ddc3cbbceafc8686f8e72c1348ddbcd09782aa180f3a0240c2c979c8bb9681222a8813288183b227ea0480e5afa228c8686991a165)
(br 146
(k 7 12 0xe61ccbd2431dc8c61142524bc4281a459434098f881eed8923a1e1243e451c0cd940ea497c880297b9cb83cc801c95cc145581848914712412ee04e3c58d2025a4c6ee0289411a1c965d2204b483827690e6130509425dd3c4070168403c1c940c01dcc1412d38f720264a1212e697304cd21a4f62304123a13496557)
(br 158
(k 7 11 0x2a934b41a6725a5e5b4916c564ff2ca889d4d098599d5f932c9d274e45400534bf3a7f722b42701cb1fb2813ce8a859434e92ad868094937c4939016ecdf1512534b527146026fa4ce9699a60ac824c0a44b42715145227f3a00d8c92548b44f9632872b62aee1a02aca3f24ef809490507205151f8688a1f9bf3fe865a9be92009f958025d632d234b)
(br 154
(k 7 12 0x2d949dcb4106013f2d9d05aca05a5e6975949774b0928e770fc1d592d0039fe99cfcb4072501f24a9e3720aad7a62f12c86b2cbb85e28f5e60485b721476c2d3f010fc9c59038ecf8b285a02dcb0f91da5b3bb64a1548f9398b7b4752404e1b3a0e01a4e3e20e6741cb4fd6d5c3903e25a0265ee730e969bb280e169c843a749c1c6b87c96ed928079701c3f52d1d4999)
(br 122
(k 7 11 0x1b565084d3fc3a024342be59528a9fe01412ae3a25812ae72b60be3aae096647e6e1ae4b1fb99072022f8ea2c1d650122d390c72dabcdb95703012048f8cc8d6af421e2f96c9715c06f68afa68a895bb905596a598eae062d4b43e2026e58eaf2e4c8063344abad8fd8ae16eec2dcc8f88b6ae1f60ee5a5703ed3907)
(k 6 9 0x4e842860d95ac4c8e6af42be2195736a17aae4325030860084abb4ed855934e6cb7f22d5325e923a12e740922c03cf88be07c7b9d7024ca0729aab094f100f9ab5f1c703573f))))))
(br 146
(k 7 10 0x3991e1a0883d091a4bc4d177708505488480792828bd0cd813171563c5c8281eb98e8ca27622391fca388980e03f7966097103ddc745da41e84871c517038e0d7a8c5f9407c5c4711eb3849944c955c2c44d5447869b80f309142910de52599)
(br 154
(k 7 11 0x1b866ae2b8dd2c19ab803809c5476537991d03f960802ce965c9a6bd2f59d2d5cfc3706496372f307ef8a25a1c7fc370c83f3d4b8fb26433571e52cbcc7c4691b899375f13c8279992f4cf2aa56ca2b8c12b1320bf1e0f2dc9c66e4a5a147044a6701e7e252f0b9da07a525e61495e0b280bb24dc1785cdc9415dc0b998943300f298b025947117d337a19b)
(k 7 10 0xdc36c7d847d6967a25de85a0683ff919f96a5bc80b82bb8113ca591a866c1965611a19b75019d2d5cfcb91b928b919ab87e96ca5a1f9ac129a4698b1a45c15dc0e4df2c3711a19b0f))))
(br 146
(k 7 13 0x14299035421cc740e86c7cc9b87a73091bb3e9b43794110a9da4f39417750307572866c94a11647501ee9ea6d0b0701ee1e2bcd165eb4083dc1c10eea120d0b80f74f50cbd60f6d0b07db2fb024be32c5eec1ee3ac15769)
(br 154
(k 7 10 0x4d819109f8684aab3fb8c70166eeb563e3420e8ac4235a58d6660f47c7d212500c0f755e98560f7559553c5df586b6d810743dc1da4358179f27f17bc5b639ea582da5be909fab99209838368689aa8db0900e723fa7d2599)
(k 7 12 0x3dc0c8ea8407264e4dc3903df6da5949d006ae992fb15c371086e5e38a2b8841ce4944e8bd034b573f33425c52e4fc25334574d3f0f0ad57551b8c52b05a1947d4fe6ec332b57064ad6702d0da858882675284190d210427162918199cb38660b42160ea217711da8fd2de47902f1690f77015b4858383c4607bb9685e21966e720b4e57c250173f12b8f050fa19b)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, true), (159, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8030000108000000000000000000000000000000, 0x1249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, true), (159, false), (165, false), (162, false), (174, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x30000108000000000000000000000000000000, 0x40249249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4.result

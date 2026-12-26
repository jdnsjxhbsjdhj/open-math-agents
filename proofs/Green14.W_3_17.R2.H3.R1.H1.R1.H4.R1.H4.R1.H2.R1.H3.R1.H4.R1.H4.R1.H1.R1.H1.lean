import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 47168 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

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
def choices : Nat := 0x2c3406108641028fe894460d1487c020b020e01014000c3fe0e1104c0c1cf910049e4ee7e07826227442c1ef814859f7017d0742add78b89ee2e193be12f60d391daf00b899d82764b9868197a8b41afd0fbac6658120a060e374bd0582b6e3a9e642668a9ce471e86c4236700948acf2531db6236a360bc617093dbee51d35870372432910b8631edb4d2222fcca703934472ce208bdbcd050b30e23e5a9b0d0c418a78f4542835cb87669a24aac86c901aa984a27cfa355e300ba4c5811892cb28a98b43f46a70ae671d8f0c0a461198dc77219d0bec12b29d0e6a5194cb2bd479396e785ca80b6bb5920d7cac49239349055abd864d451bd8ab33129574525b2c50c9b259f96863421d544a8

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
theorem closed0 : ClosedState 279 (0xa0000300000012000000000000000000000000, 0x402042002002090000000000000000000000000000) :=
  (br 148
(br 162
(br 117
(k 7 13 0x18c0fa1cd96cfc54b7446868926d44e441cd8d9073956a03584a21e1449687366a16ae2181a6721b180835223510b9ba286a161e5b15063073b0c62e21c4ad9787b770dc3c2bbb8ae1e0906c673f17c4dc8e37b1eddc119fd82b02308c6834e3da888d0b13ce47f121e3e26836dad22cf4c631b8d8a909150d1d)
(br 152
(k 6 8 0x367e25f0b1fc34bff8d85b175f6d2509224e481e7e27634b6b280e348947f4715f02a9e7f65b1)
(br 180
(k 7 10 0x6807a88fe186e5907435cd15c35cd2fb0db6b48ae0901d678901b56288eab83eb538eacb6427ee0b81705d3ef35b79c03586242a08d4f120697d406b187f4c0db3612110ec251570f25)
(k 7 12 0x2fdc9cadb62049a4776503a124a0e8256203425954c06ea23a09b62a28e721506c0351c8b620fa4ac81aca308a28a4a421ede0343c0687a38740d07f0d240eb68b20eb68cb48126d16dd20deea49375103a9ad21029a3f35b17e710e431b03e7f1b124df8c548d8a22a07c1ade420f9c85d643ec4153d886cd18c862a06bd9b82a06bda780f0d7f6541))))
(br 165
(br 126
(k 6 9 0xa761b150827615e6a56de1040f3053b2f7104ade32a08af259599c750f2a412dbdddc45b9daa984829f86f113a65f61b0a928319a8d8b70915050b)
(br 119
(k 5 9 0x141eec0db6836c08250464049cb9881204e624c20a038ecbe11adc41c96d0b37)
(br 175
(k 7 12 0x1258c04d0595ec0b1592836a99cec44cb992813dbcac258935056700599c72260c5bc166b124a1d9124f071582aec6f398c44f1d8d41c8923d846ec43c279dcb19973248ee12ccdc80a27cc8caa610595de04351bdc29826e6fe2be21adabb9760dd8f286fb14f2909)
(br 98
(k 7 12 0x18cfd44423415ec1f9592bb8462b00b6f02e3c94d57623c1c631bb10f2a8c61f506305113f50564a1b296822b2bbdbb80b612b879554424a0c37d30260e3672014ec07838987725350b01e0b250d414fe241a928056306a0af6014ac95dcaa142262242cd4944d0fc370b35055d8039dc781b0739b10fe9)
(k 7 13 0xd82b880dcecd4142c279a8dabb1dcd414fc651b40e1dc1c4c1353ec3c1225bb9a9291e3786e1bd139b100ec62ecf79a2b0395cfd440928574b014fcd02f6ee2c5cc160893b2535310f0db62ab1a00f12ddca4d494268d3c901e34ec236d3703c5bbb849a828618fb1b951)))))
(br 164
(k 7 11 0x20cc402988410fc498e39511bc820fcfcb95362eb63606d04ff760be5437d884a0fe8c14b403e96860b36626a017c914c7b2b8e0bb24379a90544379a85cac1726dbe54b4c4653983682052f0d)
(br 163
(k 7 12 0x3f43fd2690bc782247391b05cfe06d1cbeec208580f82819b70f93c942c5c343107c36085442989a1144e41b0f83c1b06d46ac4f2b170b130589c989425e8e01b476d693644d8c81a3fd22dc345ee068cb781fd1f70c32e1e9b0322197bdb958d8283f71f18497210f0526961064290a4bc7541ea356112ea3e03f5fba63f107c35bc691b2b250b35)
(k 8 12 0x2d014ec2cdc6d01455767e0580b372f2bd41fb7e91883ba960ec596f150585e0b0bc2fdd2c51c6e247c3d12f744ff1501f071bbb01b0b2513112166e5a1b42c1b42cdcbda4e458a5803bfab66c46c1705cdc2c0a34341b105d6c6c02a085cfe0283a580c838981b170d0b2d00f76369b820d88d8fc4916236820ed242cdd44015b4fc2cea6c46cb49707e827af58caecec1ed180a163603fa7aca0b58b54849e98c14fc340592ac4059b8633d0d05171545)))))
(br 85
(br 111
(br 75
(k 7 13 0x17bb589e20cfc606cc41832d61f613c0b57c9b90fe4d83066fead703c604fb2feaf983cefe4740f301feced50b4705f3c9329fb8008741d470b89194150f311c2cfdc65d53f3610611d1aa3a8f120342c7e60e87c88e20cd47754ad3c11c2e2405b091cbc4611453fc0ff473f704c9e1f2296a4e6017128e7e654875a91353ee3cc05c4a3cfaeaab89a0ae32177203cc0b8f90057cea4244d4fb8129)
(br 99
(k 7 11 0x39c3cc1fb9789fdc355727a042cb716e4e6b09ce76b5fd5f30d3ce1a684bdc3cc06b5c38372d0036bb70d5c800af8fa803cf020026a5eed217323a8230209e6427bf886a13810cdcc196b0e40d0c809397faf983f36711c3a0cd7f93ec37a9810041a87e8357dc172ef58ae1380ca9fb87982ba7ed3cfcc4a8357cc737599054224fb08c6e5f7a98100f12f94715c5ff815120dce47613f70b29)
(br 67
(br 163
(k 6 10 0x138d21e61848947290d5a42c0fd49fec24729349fb80d0b02d841387f8cc695909c270b8f51031221d85fd427758f34fb31c0b610d35ea09c1605af88fbc4a3d48350b73d5)
(k 8 11 0xb3571034046937c8025e26ddab5401035ac4e009a43cc010b3f36102f199002167e6c6058a4295f1d54b0553f6b34380d7131c042d3c5c834bc45a00684d702421fb8508f88e8bef54e31cca411c2ca4bc439948bc6d40e9480b295ff4fa8bc4fdc835984e8307fb9c2c0d5cc3eaa7826b5f188e059fc435c7b89d7fc7c426a39fb9486b4fb11e63a284751ea756048306bd5284a4743cc734fa8694707704474bd5045612d0e8e20d4af51b1f11d47290b3f389))
(br 155
(k 6 8 0x348a40040c9c070a62432d702066064e408a5ac13808dac95d1cbfa82385c0861013fa829eb3f5d5890812927952f1)
(k 8 15 0x698103a0b811a67e4fcc693d86ba9813f72a58e2045216548ea88e68e2881485a888fb03a8a3c487881082263ce3e53ece6dee348fba88580fbd4d08e83971884bd41d89474f7006736f138d2239485b0ea84e00c724e6b5fd0fdc19a389c63a7db5eac388e1e613fc1cebfa7eb1201cbddce2253fca6fc4479a7d9122b0fbed813e7734f7d55101a5ea17c403878bfdeac4a380ba24bcf54890362f1ea5f21145c4f355f1610b2f1)))))
(br 116
(k 8 11 0x1047c83330194941859ccdc04938e666be008392700c08004b49d7cc0181296d1cc408080db400d8424521f024f7024ed606e3a188dd748b020482d097f399481d271240ccc4c711fd14711666f0789385a66035a0cc2413958272b670663fe120201226168a2a24c48a0bdbb8927b6711d2edd07dec3c0108a027b0f6d60f5fd7701ff3b6be52dc6ddbbff96f3e24f0b09030d)
(br 110
(br 126
(k 7 11 0xa8e9987f1d0162604866aa1e62a8a0e664858798c45dc4228b7bb1ff0cf32475a085ec3f1d827eb6495885546f19848a8762ecb72f5319d93857bb450643f1db398c98f70f865543cc5c0472a1c890b7b0540f0116e027b0b2701615075340b7b0f1016f68a2602a1e29a21c2dec0a9d80a7876728ab3615cfd42c3e4e54dd79aa63877f03)
(k 7 12 0x2b4adc50121ed5c0c87a798a5feee62f2809990ee96230271c3a9f0e021f60aaee1252049221381cbfddc3fe281f940f01feeef70f024090e81773389173923025e207db380080d3d261f61f40bbbd83e29134be9181559b))
(br 119
(k 6 9 0x371906e238dc0c342c570592607c80b2d9909013d0121bc18583a8bee0ddc7739c297526cc848c839dd4041a80b084809014d3d134330d0010d75269483717e77359)
(k 8 12 0x93b8e6e7e50fb0737709079487c3d864db8a4cdce643400c34008e9aa781e772d8fa87e20b2523a6a29b68817284f1d77295b868483307c8fdd054206bff81a07c1a4e3a11775520422770025641631b44881806ae260045c40a98186aacde2801898780f8c8684c19350b01b3313004418d999ad083507ac61eaf808cc3ec1a12cf40f5ca0cbbbacc849481e3eb22ab9c0d04c6c6e0681878018c8030f1f130dc092a818648d8040c3c342c373dc349)))))
(br 175
(br 160
(br 67
(k 7 12 0x4d241a7f0debb1acfd3c260e104fc9251868d61982838e8264903d3fa30d04c1c54359986d6b3f1b4093700e3fa07b8f64cdbc042b54c36f3a09067b626b0241ec1824bfddc6b3b837415d882721083bffd182196ede1e5320cf6c6cc35bf80ab736360fc2e1a00af1c7c6fc41fa1fe03acb78da03ec9f898da36b28893f707928d91549370b)
(br 22
(k 7 12 0x2c943700a0266f6064dc01330846cfd40267e2a28329b781a0d83b5826089b858034bf5b40dc5633480d6501daded05dc0dec85d86930d25dbbac894c5249a5046406d88b376a6099fc1b06e041dac2057c1c143685ca66c916d22519370b09096c617b89ea62f982cee52058971368cdc562c24a30583323011f53d)
(br 58
(br 154
(k 5 8 0x4900a863d04c1d2c0f04c24744ba08a8126b5a83f233d124ad4d6f01)
(br 146
(k 5 7 0x518e81a4115012823145d6c0bb0904546c1cb78081a170b)
(br 178
(k 8 11 0x6d1b5ac2607fe341e07c82e51d7bd7c5868da1307b160f0d01dae9401296dad61e82c343f407a0624014f1ba821e91a58f899a1b04c1a820586f7dccd0dd7b86d6b098bb910786c7d84b6d08c340726c36bdc6b628094b6d06c7d87e81307368ee8d07868f8e88da36b584cdd1e868004bfc3c13bab301a027a3e21b5ac130d0fda700ada025b5ac0713023914b04cfe0487e809afa58b0d5fd)
(k 6 9 0x979a01d7f409078f883f42c6dafccb9af7193697e62b54db425a247c41bd0d6c3f4e42107b11b1d20e038e8e9d11506f5b03d88d8072512c897fb0d0b17))))
(br 31
(br 131
(k 5 9 0x28c2416282b6129606858b6629b8a80e1ff096b53799856d93f231c8c5371501)
(k 8 12 0x8125224039f8b086e0589a5bd87b0d69ea7fa05b6a7e8f6c5eb109fa827b6cac414b6334801c4c442c816b257709a0ff838267f0d1d01c540691263d54f5108dc59c494689af5b1b0cc069f86dac0db5da8d62dd8b78084913064342c3c910a57c37098dad632008027e21ac653d43f6d16c6c4f13ed40a24cfd04070d87202debfabe6038146941a302a26519b8196b07770269207b31b41a1b46dd93f1305c2315370b09))
(k 6 10 0x75f331b803ac934075f331bec833c50211b3f076b0d60e261f86b0dddd367e1acfc7ff240f01ebfabe69b2b5dc6459bb0d)))))
(br 164
(br 142
(br 180
(k 6 11 0x2407ccecac2b0fd5909409055f50611587eacb3828c3e4ac66aca7a8471fa763f9468959e91fbfd8193f1064afe2641e4a69592ff03e7b21fe0fa4de1cc24fe7e04375e9c959e7)
(k 7 12 0x253b862ce164043c11a182fdb8f03ce7434d0123a08e6cbdfcc14a30bd469a0bd341faf9b94240436e6862fe0782405ac09a03924a26964fe86008531ff62c58029e0edd612ca80cc84b9da83f053484bd1a58b224d445f1a309b51651e268950c97f8497e81cf46ea0a660247fcfd7cc8f8d4f3013d0140bd7fc2f9beb2c40519956d0125666979fc344592d7f44d9b316f))
(k 7 10 0x41882024ac5cfc5d07a543b9cebc048131fa320a7601eb2095d3f0869a09170d254564a85c739a0268c3f4d91812ba0262d68122f0e620f357ccbfc1e958823dcd8d0f4951f1315068d2c9b37a5576ad015b33))
(br 168
(br 138
(br 116
(k 6 8 0x3b6d4a97dc07a7bf8da5d05e7672b212ada721ace47dc240907d1a761d8de7e118de7fb3fd330db3)
(br 111
(k 7 11 0x3f310c1aa252a7e6be520152d8c40b18b34d2900d6f207658c8d3ec610724d5f706cc72a28e54fcc777f74bb7077811f30227e610cbec111dd7d43dfdd847c232558cba0f8bb81198cbc4ee965e0461fa3fb074a888b70d05da3951b0999)
(k 7 13 0x13ebc7f186361376d61ca5c1ecfca343f0b2312b6e1f3fd8e43daf2352c430783b3d5ad18860ec3cf7942558e441b1a469a244913b2bc343ecce72f98c0f3d066469507c1d0c4428c08254d7945123d92645f48c0e788fb853912f81fbccd7868c85b86896bf32531b0905)))
(br 142
(br 180
(k 7 11 0x50bff64e94fd08b21acf48d98f1d8de4859e928d4e36420a52b5949348190bddbcd3d412ddc127e60f2b251241b09055f507e9fa0fae488f2b25bb8b2158176cfe1e2c9e85ee4fd09e322f70f05ef8e0d8c99a1b927486c9fa0fd21095ff02ffa31f887e8fc1d8d97b84b253705f1618fd0bfcec2f70725eede69ea16e1e7656435967)
(br 215
(k 8 12 0x335dc2714459b40668e2f0c25a413564240f16434127e3620db9c0ff9f9f880f10d1ed807e44bfd2460f81b3f10cbfd91b5e769a03d8d2417c665c2f8cd485f3f1264668c739fe81b76739980d2faff8a72232be614eec1ff3f07b463617d7fc539119e509050361ff66dd81b590cc271445a1d888622cbc4a60cd7cdcb32120a64992c299257328c22dd4176c314989ee6b27f00cafbbc092617c6a55efe2c329096b)
(k 8 12 0xdb1f522ce5990936d223f88fa99c51cc8991ff6297e826567647e3febe6125e209b32db2b25b18ce33ed87dc04d1a24fcca30487dd3c3f18ccfb6098b0f07d447c6a6d9c57c79243c12e3f9d0c0da5cbfc0fc7fc329e695f306f94240fa919dc2348cbd9c18bf9643c11923cb0201ba92ebf88adddca5212d6059991f53b933b6560164c0291a7879ce6311a0ace9600bca029fb9dd3c0fe2be61f3fe1ae7fdde4c1f505e272bbe4afa94651afe856e5775ff99093d1f1)))
(br 154
(k 8 12 0x589f889705a7196b40bfd7cc4db30595144e4038e564ca1276562027640f90d4f1ff43e23764641c1454a6aec2a08d34e4728492c54a693212469e08d6b58f88120257c0919072ed5a4f73164230956b58733fb0468b27828780e127b6a0a81adf61ca1819151ca6966126c65412cf5124776728a8974d395b00d5f305358bb07c86ac81cc6a6c15353c0349536b42ca680abe0243cb305b1076f)
(k 7 11 0x39da9bc6f01fad63fe0e225bce40503e0a0e7e3795e7e02d527e07cb78a8160120bd67e07c83fdd5397f6bdbd743404ae8a93f150b10f24c24544b18a320e02664b193152c4e47c4235cbb22a39764e53ccf411df883436838e7642c0fdb41c090da620d0463edbec9aba368340dc13743c46fb1b50c3f45421b6893b14d396f37))))
(br 165
(br 99
(k 7 12 0x2924451ae895728f88f99480b3b0d652db1e6a02eba526904b6f13164d63cdd1a48c0b6284c773b2dd485494a3c0b774f6f708c0d0ff36da9f9880b730a813e1b3816058f88ee8253460ee7217985d1c082a02d7f2e6151f301b6a292d4e54177a38b00347c5bcea57c52cdc378f89ca5312dde044104ed4a6358ff5661bd8bbc58ba5b13841a3390826e2797014265b959933)
(k 8 12 0x4f096246eb18351f1254b39419f2af8a2433615785f17b4b41025b7904fcc47b3481f16f34b332b09b0512c9e5e2786fb11ddec132589393505c4b410264a69890de571e0286d5339816c4fcc431a58d2259c82d042709ce4691285c49b807c5bcd2dbc4e08d2cbca3255847fd3ba5a080a03b486b02a592c499b38656306ec681a31340fbcff9dc7f2925458379c88cfe4a7e71208ccc370472e67122b610653b890bb128f352243f2b314f0f))
(br 167
(k 7 10 0x1441284e043e3628c2c0b39350350dd18a30968b28221966425a40268e04942cdc2b128e6120c2a399251b09c110f10ac2b0f91cc4e5ff2e2a661471f6d10f1608379ab086e02cd46e8e3c230e712de952889fe09826ce09a31a6246ce4109fd9841384d18130ff2c4dc02d1908d81e09bbd43fc776d01484ac34888656f02848a82fa3f5b4bfc09b6f38ca25370b3f31)
(k 7 12 0x9bdd891123626028262a6602558c492f742a3601e241283918542cdc26ce44e3f3101c3b04a4e0b3f15036de36859c9b92a0387ce048f1bade3e628a79c586b2608c3e20a1cc1ed4236f890461f10502eb64a9a82305076f00e462deea0a591e47e683429d6a1f10ff8ec8c16553c5982ff4b2595025d9070b87881b6b3927332f))))))
(br 184
(br 31
(br 162
(br 155
(k 8 14 0xb232071b8054147ce040a829062cfec4103e1faea1f86fa23234e192e1d84f4430cbc5ec12694ff8b0db8aaa2082d8417a3c1d2d4413c7da54271944c6425b5d69999a138cb0c25ad01437ee8b5aff09d7f48d7c3f432d6865eb1906e0adfa0248c12c8c17743f5b423059c52e2fb80a1ede76187743fb2307f71f6324f8936b40b23fe964786d602097ac20bde49346902d4432f5b243f4328c94dbf5b4650a2164a76328164a261ef34361f1bcc223016b89)
(br 99
(k 7 12 0x108016b3b28d14210b002bfa2f0b3a30d210f0d29a09b3229251221aca692f12bc9271094ca1fe37093464d210f01b4634a68929107244420f156f94702a1a019c90d6be507f61a42b6036cc0a8b8367f0a86d784e05c7f43f86cbb696d0403fd920f0d290da26a2695fd1d)
(br 171
(k 7 13 0x3b6340881671f316e241d4f11c478709c1d23b584f8d0de8eeeb216c15263c408ede2aa4f3fb28afe8511b1541e6c289d8471f1710447208c94c0a1b675e1da6cb6288ea5889471dda40e81a9fe1f38b0752d8c630f992d12b7b60e86b559b7f)
(br 179
(k 7 11 0x5188aa93fb4b11c9431848c0b5ad8084b37bb18a36b5b0d670f64701a260fef4c234b8f79b6b551fecaf016d60217150b75e0fc480417883bdfdb5c4afe85581d3016cc368c1ae8c1fd4bb0ad8af0348d7f5668a063d23e0fe8ca826b0d473fb0f)
(k 7 11 0x9bc50be2e0113cfe130d6b04661450016b3b032c68a5b1503fb61388b861119f8a3135d0d1d28c2a0d04a4ea2358945d1c3c096d736aa5189435a286ba32885855513b5fd02dbdc1949c16720fec945b6b3f470f890514b630f61fe319b8d2da1473e629635aadb381a3193f5463371ac0ab61e1361b8a1ee3dc9ad60ff1b87f9b0ee1ad6696d5541)))))
(br 168
(br 138
(k 7 11 0x1f0248c230fad80653ec8ca44accaf8039da68eebe3e224a1785aa98e848912fc580fd230ae552c441409024746caf8378d6d11650221b0f9fd8563de300d1d05459172b09a3fe175d3fd5d9220e1e0319d91bf966340917647321cb2f3a440381a9f64648a78aa111f4deb6b)
(br 146
(k 6 9 0x2f0882a08514b60da1fb16220b6a0122a0a02ad8be02b6889e8231513537d22ea280fd1d47f4193fb6d116f00eb222445b45d0d0b)
(k 8 11 0x320e1963ddb5141939809eb0463ddb43cc0b924da0157c178d06c233b190745bb0942b0a8698da6ae81959176b008cfc36123a320a0fc7407cb78a8eb0b046167e1fc2dbd741d17311fc892e886b51434268220a2c97cf7645b02a4a656f1e83d0a20e223e4aaf829d8ca2eaec4a656f028054b3d0d0195b47be285d0d59011a5d6b982b230d09023178474f2408a7d8246411394d6b33)))
(br 164
(k 5 8 0xc5092b6a1bb024495b03f6b5d7f07f5d0bb58143cc34279781706e298a0d6b5b33)
(br 160
(k 7 10 0x74b06b0d1b0da6e1fc3637a30d0b5d0be41706d780fd071241a26561241a6d132d56d0474316ec530d5b1427f56383633765099838cd3302cfcca06a84164a49131947a0cca3694906828da00b4692090d0b3715)
(br 165
(k 7 13 0xe41302a17d1176441fd958172d43fc247cc096d230d3f310ca4f4209c5c276b09dfcc55155045e03fcac2424e981389893a7d616c7c58409fae44923e79a0b63e2c23622322f84a272a0120a1301ff3fd23272b0048a898ff96d044b2f0d33)
(k 7 13 0xdc254552ccc055a4a26e225649223cfc37564927e624c0c4ed88e122547c151f31f87312220bc56c6cee88a5999780983e66d0b089f9880944c3cc6166085ed2025891b0b51113709c27420253b51110ee1a4904efe601734641395111509e7613ed86527112f335d))))))
(br 40
(br 162
(br 126
(k 7 13 0x7f305370243ee636b3b0862f91281f55f22c3f1c9b709b50dc2ba884f0513ca9c91bb2d1ae8786e1469eba209b90b18589e1780a430d746f6435213d5c02bda085cd85e0909a122615e5f7a6a30aa78579484bf8e8216b0544ca312504166e4b8428fd1fdb7882a913d848cd910fd781e469e1182a3e2bbd93a38922242c9410b396a21096b5b)
(br 119
(k 5 7 0xb23e9a2f964496d310380fd05f386d3fb0457e592320bc5f115f717c1119c90537)
(br 168
(k 6 10 0xb2d6b626d6b9216f241e039c45b97b5051381ede761949c0dc3f57c273b0366eda0a19adfa698c4595b1ffc903fede42d6220857c376d0b)
(br 182
(k 4 5 0x2cb58590759dd8378717c7c5b4305)
(k 8 12 0x577ba30ab4d7c2b92898b6d60543c0f0de0451f282a07af2f1210eaa303acab8bcec05146ca8e0849436bdb285a18226b26d344d1adee8c07ac8386e87e8885d0f0973e4070fd689d8d8473f2682fc900abf060be0a7fb527611dbf5b423836164a651343891ac220f0db8a6b551ac756500e16921204819134fb0375a0de0466a4943750444130f1355fe08a3cf6c945706ed35f358ec45ec5f629ad547c4492865a14706d75651280e37498288837059b4351)))))
(br 168
(k 7 11 0xda1e6bb064e9aea546c35965676a0b3f1adbc378a8078e8b216deba17310d00ab6102288c9fd81fa75c910b6888216d06859b81507d74460642a394d5b03ccda5f11250bebee01e3eb69a0463b6e120ec7c4414048e8da22ca05d7cc0e1347d3f459e36b27)
(k 7 10 0xca8e5d0ca3e3a2b84a273901f130940a1a3a07c4c368e86d6f0b0d5d3f310540b0d8363e0be25a4e4668051f185a46c440f899b41a16ba6e12c9c07c2c944c1f34ae8071b0571f25130a4131f271da10170d0f371)))
(br 58
(br 110
(k 8 11 0xb801ca424ff42036020e3fb6a29f83615e3c0b929c988170745130ba48d08fc39178d1234239290f40ebf9678c29246343c049c0d8bb0f2701388365902e8dd182f76120202a4626f4d746c0a91846ba7efe03fe2acd059f89a2868047935a120eaba9e04d6a680808f58efc64a090eaad250fc500780d6a688e174aeb42ec8c04e2b6122e8ba2a261a0e61ebe61fd0ea1e39912733)
(br 117
(br 126
(k 6 8 0x19d340f0485871d30a8e81800848e93809013100f4d819d85d030b0135e010c61eba154537)
(k 8 12 0x44c46d88838224f0117b4907d301fd8d0705e02895b3b007adc7c8fe8b85f316d16cc90554c65b33b03ece62e032b62d9f880f1a76171f0022f0745c1d7ccc006221d5f0707301fc69392761736addd88a2246f01031108a0c80a6ec819a4a2816ba30fa4a20841e240cec0540d6c8a2e6e0485ba68081737035b02e33a5d293429c0848e81ba8818be661fd89a1e367946d2ff95011127))
(br 111
(k 7 11 0x598d0039583133aab45f368be66269b8450718865330313190445f5a99b9859ad87c075f3300e5fe1883a0f660db04571f01cce8c4e8401f6e46021a25eae3d80f0d5fd03470d92f0bfd74cc95011127046838f9d84bad6d1b4d95f270032ec49d9b84b032b8ae03c1c0c7c28e855cbb820ee522ba1ea8ae5aa2444fdc1ea226114540f17f88b0e375d2240f21030d0b)
(k 8 13 0xf41c1a8a370f6e559a98181a09bb83309c0c341e88a86b2032e7535b97f83bca122f778a01a1ec60980c2c7a04c0c033703e2600ee41e1a1600d1501373dc308a8d0f804dc060186aca4837191e8e63d5900662dad21423d690222a7517da1c181a6921b98083161abec602a01cfea0a3e2c2fb29436d033831f884f1a7613017d89b1ae87f412dc2c0c343c0ce0c4c296d06626be4897c14d1cbc43a0f292540f03b70d0965))))
(br 67
(br 119
(k 6 9 0xe340f34d830069e4d83af99806014741eec074140c05b880a021e60e804c434059ce065f20f514c6471841281111537)
(br 111
(k 8 12 0x13e080315170dc4b2701027060076a8e1d5f0062e016d950bc03478900b4502c04dc5718c56118596c049c6b0be6b4b59afc966098104e9e054ec394ba14d3375003c6805ac16064690c5b01270be01c1d089c5b0080c1b07993b599e385bd508419ada580347893f316c13db866d65e212cac8e53335a046523a1487440ae8b2061e161336e020080c2c9c04e16076e630508a009fc7b8170780938454d590408579e67fa27c3ae8ff998870b036b0d)
(br 116
(k 7 11 0x1b89c2702c5e1b5d49b7ba30304f0402d36f607d2860a3751feb586ba359030f6da6e1591a220b270105e4e138084dbab59662606662dc24b71f71143713c46ba161e1acec368a841a3034500c6e16c60e21669a29f8c9d32347fd6666560287b7f039b0d)
(br 117
(k 8 12 0xe2038909c5f1b476ea9303608231286074240e83854379b031718601af9b449b69fe9b8be43011231d0ac08955f46dfa8db5f16e769a24d3634ff49c03af8231213a252afea46e1dd808272b0e86e9a1c4ff48a0f907902533b8ef6a4f1d090dd2415119c49b7b5d8169b3fd016c69b3702c9c0c348d2687f56485e0d1a0486a980d4d630232a0ea24419dcabfa92a088383a2e1fe9dba83a1abe07202e6134129e1a4881a7ff1fd276b33)
(br 110
(k 8 13 0xb29acd1ec1c0c5c17ad47b75c4823d32103010c94d03330cc27f3adc040083c680e2b5cc0e0d9ccbe4e025fe17d1239d6b0c068eec47b82eb2311761e0562e0745c8e3dcbb6feb270100117597106d7f3f05d65768a056ef469b0025bc9d301d16404ff57402575dc547fc325cd645b09bb330feea1d80842109fc268a578e85297890add18dd3dbf8871ff0fa9ed3c2f10adcd84207d97c7f1b38bfd8211fae987d47b4b870b030d)
(k 5 7 0x7a1eb68b3531e8680d337306e161b9e86e02cdca41e9d9983d290d5949))))))
(br 110
(br 126
(k 7 10 0x1c4453f0548e663fe388368a64813770f4247fccc641ed64cc8b760781e7ea996e8b6085566e7dc5b074025beb1bcbfa2da5908aa3bdfd9023ea23554efba1f5e0e8afaa5b008021e0bc47fcde03c7ea99a35fd08d2c861c090094f7713f15d408665d5ecc54d4703)
(k 7 13 0x9c1503803a580e3ea3fe23a7aeaadc073b0309c71c384e0375512903b392700e76b71d7a462a68420f12063e0381107c141c9c5b30c444482247d627045be3c49b2d823af112253ee2dd7a1ed4116f6fd13dce20fd4a31f56e87b79d81808720769e5b7503398ee553342a0bfa44d03d53a56c2d9cad407ac0cea89a0abb0fc51d44d3a875dd0f0048e5b27ab17ac0c1d392733))
(br 126
(k 7 11 0x14bee3e62fb1d1b849239780a5b104411513138e9980a0daed2a66e20123a2a13ae8730795c299fe848e828097622cbf45bc5328c82a7a05450196512b791a07f7f10fbb591ff143f87b2a0803d7f4940fbbb2a39382287821439b370503)
(br 134
(k 6 8 0x15419e2a4801a0f349c03310668292ca2b4e6018cb78722b82b1e21f97f444b6064e0e8ba1de90d9125fd00f1e30eb303a125)
(br 190
(k 7 11 0x2d829641ea48076f17e8494496508d7f5b3719b6871f00aec839feaf829981799ac9a4ca179741b450d15101e253dc0c14dcb71bc031f8d38d344d0b75f71126c68288d3f165270e6b20060e2224e4803115986999498d05bb)
(k 7 12 0x1e0a3e2187ce30f92938012704a9b0951c7c4711d0e24d55b88e86a209c44040c00ac8010ea9ee06220a6ebe00157de560c449201d047ab26622804dc014b20e6604a0501110120a3a4ebe315054201ceabe1f0500f889c9144518c440414dc01007011d05274dd9)))))))))
(br 193
(br 67
(br 168
(br 179
(k 8 13 0xdc068fe83f5bd6a1bf345ae08de38fd206f82de28ff0fd2f316b1fe0141c5f16bd900cbe29fb5fc96b1ff1f462a835b7bd8d6b79ea014d732c63ee284490b2fb16cc11aa4828114d3f713fe3ef3600d05a30353fcfcc5a95ae62cab3eadee7480b59172bd6a57a581fb466e2483f46b4502cd40eff41f74d892571201e6127e2d9b81606094dd76125dd3763722c8627e0596cdc3f11253dc35ad9f80b0745038d00c3701a7b8175901b5824369c0b4782522129360af63d43)
(br 75
(k 7 10 0x13a84acd5005db637f718cfcc091f99484b123a0d4cc06159143a2e0de1a6bb504a6a14869ced71216ae30dff46b2cc78923d178962876a0a71a1fa956180b632c4f69c0b1a9247a527e60249265299315)
(br 62
(k 7 15 0x24b60e84455d522455d529cf98125b044b69ee0896c7fc6c553f1134318d7b26c066f78f373ee4d8239e61f2268bc409290ea071bce08824bfc7c40a4bfcee136ad604854962d9123ba6066562b6a0a088170fc8cbcc230ba587e37155b3d0742d81c6acc01e3cdd080a9f8685ee39c94d2b26a045fcb6350301a290ea28fc1d35370b)
(br 101
(k 6 9 0x551f702c5a82d5c49550f905f16f31ad552c138282d5cbc4ac053fb9558cb10141ac485db94c55a11d)
(k 8 14 0x749fd881b7e2286c4036b6fd2843f44b014745c4b04896092f357a24258188cf980d0500dae4465132be1ba68283f6f618c4035099b5bd9420dd7c152411059171f7c705e6225b1509c228282d8ca15b08a59e832979e38d2051d0152c194bcf1c02848e962973e605c3cc3f0440cc5c42d4b65e78e2d8446550b7b93f62337b97885b05434b3d0dca1c719542960685a4bfb86a2d9e873b132d089665270435b4b0669a19a48530f3091d0595)))))
(br 162
(br 154
(k 7 13 0xd60e8281d572503aae00e2e3b12358891e11e24555723f4dec0e158d00a47e9bd826361f83c3c788be589a5646697d855944b6644882448b8e88f6b2f90fd1ec72f39b05402c7ab83f750691faab711d0c155b41a3)
(br 126
(k 6 10 0x270741410bff8209f8ec38491db30420b372e31cec7f1d7114c210504dad14172b88407b29360a2b8843e422829fecfb84b0e2246c2a02909b9860f0b95f3505490b)
(k 7 13 0x16a2a412b8474dbd9080ebd828164a0761297aab8fc4dbd908fb8219b2f343891bc8207b079b8d6b136be870fc4f71a15cec9345430515c43052af0e17cda6f6151ac1e363c566007893f556a280fd070a9d8592826e8cf988e2688c411b1d2906d0c2d8dcdd88b86e368128271cd79c2c09a1054371d0569)))
(br 165
(br 119
(k 5 7 0xa660e418343cc073092ff3f0d310bcc02c49048c2f91137)
(br 77
(k 6 8 0x491121e631cc1a50c3aa8da13621340689c3aa827bb1743425ac4f012eae63a845130d6b0467f890b25)
(k 8 13 0xd911e56411860a25b9170231b4b8a8951f9bfe8945ccc15514546b06dc45c2f88480a82161a6186305128fd4579580a7eb1a2e0441f62b8fbbfa822ea02ca9980a0ad7a86b5504cfd86b7b8ae15dd47dc2509405533bbfa96659750fd0e3632ac307f6230c14372517b90368d0fd4a8831381dfd43f3753f06c3ee0fd4a8b998974526ce22e02e368a370b0ac1b3893f65791d7ac7c82e8da08aed44a7e1b4e038150602dc84a1a1280a1a161643c0344dad54057b0fcc714f251789)))
(k 7 13 0x2e05d2c6c0b9b8580b370166f82014dda4094dc2c0595838b802adc191e92073301f9a59ee3fc1325630956c210847fa3fe0172e1f25bc936da868a87f18c782c8b9a8226e414d26b420b81b170d450b5703f2b3118c0343cdacac13a0c1266222aba01a7e9606e38114b3a4508fb8becfcac0bd88d9882cb49a86a0d83eab283570ac3f634b0d0b71))))
(br 40
(br 168
(br 190
(k 8 13 0x5c27a1122cdaf95289a5ee060185cc417ddb96e3f74d1630e4d2f71b51e1e89d640f9380c3695fdca13489408ceeffa1e83eee9ee1383e274f72ff3f138812cd3897b82ca8528282cfcc269f98f62a4b3d2183b9a89cac7b3b8eab9578c50d8aec38d087a09b51242cd465026d40a4d96e842da48581e480601d1f61725f4c2d5c2269e5c56014fc0517dd1d04e3a028ba3d742fb0fcd8c0567e6531f63212ac4aa0fa3c4cb161fa02ca8276593150f)
(br 142
(k 6 9 0x21d1e0c5dc7ab2090360aa149154a12b9b0578e570136a0d95a6f2418c144a1f6128f9080d0f8281f1f99095c943c2c014f6252b7700bc90f92878d6aa07d724a60641b929529091d)
(k 8 11 0xb807311b0250e2d82a840c0347c5c0b81cc46c08878b60aa1030490f6f10c14598a85cf4dc3f41ac24358487e9c46cde3281243052701fa2a17370f301918868d81a05329b21b6b270de0e5f05434df04a1479645683ec1a5e2121080e5736699b4150d0b0ac2ca18bb593d0d67a138e018063e01869087a156bc5e65e25101f27a8696b6138b3b10bab21a1e15aa85aee852bb5e1395848e8ca1392827951081792da1ed893e22b6b113f)))
(br 162
(br 178
(k 7 11 0xaf7f14f525c3fbab8b7d81386170f642375ec7ba71ee2444c5550d405b10f1f1872e11e5d2a0b090d15422044540e12d211e84728891c73d89940b36820cb178e4ba08a22217e71c6fd47890b43)
(br 190
(k 7 11 0x4454890b024e22e0657b0dab8585450815ec850c328ff8ca9ee14f4642043d29fa2b2e1770e54c7710be0a0877e50e37250e392ca163e0957e542050ae6a370b691361626c2cbc44dab80a42860320b8b5f9074533f795294842428e5c84370b0f0d)
(k 8 12 0x594cd60d74a9a2197dbfb81d0755ddc12433fb26c06848e80b5f3588e487b770690c840586878123882f1e1e048d226a1f388e47f281f8fb30f4108f1d0f0690c1465a106c2182c380d5b284740f90a3d188f0f0930f5941508b60b664190e7fa7f0431629759b4f709b3610ad807ecc5c3c1f05d044d8955052da5b091d01fb34da89a44746c49b02c74478e91e8e03c14079092858f8f60dc2c3c1d090d09b570b6935)))
(k 7 12 0x31058f8950b6935069350985d0837508a81be087c9b698f0d2227e62ba2880e3e02e1fade690d47cb1128b63e6906929129336a121a7e6207869415507cd2221a4463c4b078d2aa1a4540e22166e0b8b1171f34d08e80dc7284fc069a8e82e0341407869280ff492e29a8583f0bd884a1f02c9bcd15b49a80b0f0d40917c906bd21b950d3171)))
(br 58
(br 160
(br 154
(k 5 10 0x1b174780a7e0607b77079541c5c55049f8e89202ad81c47a09b8a8070531c967a6f01)
(br 199
(k 7 9 0x3e494217b08ef65e2005ec4445a1d8c5d8087e1af67a21ec4876b550dc61ac8b8031729014c344d8dc9760bd885917589b808164d02d24b67f0d0f0440f489ec8400c342d5c00c2d4407058bc7802d2cdc5c059b96c0c0b0b242de0e0201cb18f8b1543)
(br 214
(k 7 12 0x1b6809bdbb8d6aa019761b81bf983bd21e1b808aa2ff01ecc162f1a1b8aa090dc3d44b11b80804d7f8071a269d556c5762e526e8dc2662dd89a831c5b41307b1431620e419bb48152ff4d8fed6051462a7a0feb41317043324b030b0d)
(br 229
(k 7 14 0x3402158f45c470adf88016f01c4b171bc106c0c9ba26e4b111e1e552b5de3401d8948b8ba15024173d4b0101252556902b320a4fcc2999090786b8f956aa86b7889ab9348340eaa8247a2fa2056168e20805741fcfcd123f95879b6aa27976131903e70c17fe3e5543424740f3b80fc306d881e0d05c67041101a2613320691f86aa2b4e2585b2f305cac247b3d07b626b55c7)
(br 64
(br 178
(br 217
(k 6 10 0x1b58a5202dc80191ba75402c5ed9b6598f755bcc776dc7ca1806d20987a5fa1ed1a6c3d0b0d)
(k 8 12 0x3374c1ffa101e1afe60684b12359487ad33ee34dfcc3fa69e68890b0097f80f0d0f5a5be4690f6fd4b63681c2ff0dbb0868cbf406878059f73fd034dc9b51d788b6d1b4016add8697fb79c7f806958841403a101c027b5ee1a6845b3d0012ff3daf7c7006011ad44a405b934887092a85fe1e1a05ca405b91b42627fdfdcab1f20452c42de68601b480f6b028027a2248c2c363fc21ca41ba6034ac420a01d09720282f1f2866910e12550786a082a013daf76f1))
(br 190
(k 7 12 0x6d00b63722a812424382c3c343d690a63d2900ee43d69154bbeb00c16421b3fa01a02dfacfb8da0dbf3bb06c170b3700b9a071f201b76eb0d976ee5fe698d20d7ff3bd189a7b9b20ecc3706c3417fd789c69c05c34bfc0786a496e6f1fe16de63480f51348342907dfa8d20ddb8f501f1fe0342c0685bfad78ad83d690f4368c0494812d20843c153d0dbb2fd)
(k 7 11 0x360d8bc7c8d20d2fd0360d8bc7c8360e8b97ed381b8f9574106cf4030d82671054165fe2fa234c5c34cbfed4d95982a5fe823623c5b23600e365fe2fa2034dc171bc1b1002e6cb8261086858180134d886fd030240f3ffd182f24346c6285817860182c4ce2035640700dd816013701c1a371b2ff179f7)))
(k 6 8 0x50cb825130b030e261e98e2da030d2cc9ea25f4c0e5fe71b11b16206034fc4bfc7fd05e19c46b1317))))))
(br 162
(br 190
(k 7 10 0x10856c4651664a6519094ca166be4010fdb10f6f0341f5900f0d090dd0d941bf74c3c0787064dc942c1f8b282200c7887e3660061c6e164a4e0e2bf622183c368ff84b2d08058ec482a8943049365b2103d361d5705)
(k 7 14 0x942c4e5301a4a490f12a0d410eb37422d82828c78048fad005d43c09036ebce23e8c3d040b8e828ca9503fa3a2f421fa095478fe8154f70a32f1afe997215b104a6224781e26836a5af20aa8245c7746c4036459400889288f421b5a406849b59504048e828090503c12ca4492859f8055b0827e12aae894f7171d0758f414712265271133))
(br 164
(k 4 6 0x1623305d3f01d8ff09170d31)
(br 168
(k 7 11 0xe3605dccdc01c6cc4598a83a2e6e1fa1ac02e8c3f5bc638ad2ce515d927364e96cd287ae32c43c7c4150387e9be0807bb06c1a6210c430fde3074162bcf43d3f3150f273b02e62005b939afe9834dc06b581d09051280f04c881e7aca4e7e2c5922213412561ac258a235a0be0a7608d883843ca928120a6b272544788f1c64e9a5d68054ba101fa3b5aa18ac9511155b33)
(k 7 10 0x7617423301399888a8159f8898ae81289811da84869f8071108917c1044ec2c3b88817590f2a9f9b820c7ec45e8408f045d951c6132ff044de5c546b06820c38fe81a132ff9701654fc2703fb0fd4bc134c4e358dd0805a19517331d)))))
(br 168
(k 8 12 0x224a4e043057b370224a4ebe2c822829b80a4e628941f05334d04a4ebfb2029644d2f964cc2ff718035b4d01eb60a65273b01e090501231da82a85242582cd9a812048127e2078c859b773b516cf407918749c0a8eb78687b2ac68229e8a92c069f90d1a6c50998766a04212113d01d42973ea5fe01f1a1f050126a034c9bc091a80c9c941d8186d7802b9b14d44d03e70d406a100c420f8b2841aaa0fc0c033fb0d435032199876b)
(br 162
(k 8 12 0x4bb26b11cd42dd78368e7e142150faf0896642763b8313f0f2a8213b12c4209a09fa1f483b599080a155fc551b1f00abe1289a19fc4821daa28214c91aee8ac60830e7e3a128fe188ac788253bb31103ac6b5aa90e6d4402904fc2111cd4213b1940a07939fcb8053b014fe5407e83def0e04dac0b462acda286813a187406d1c3cab121100ab6827e1d5ac0a2da0c782219446cc542da095c15114b33)
(k 8 13 0x349a8ce3c1f98815c7a486f2cc9ccc445574348a8131b81349738fe9741327dc132ff3fd044de5c54cc259583c13d7d84e56221de2c246b55022af2ae69b8068ab2894d20482989f81137014b537e0944d63c744b01a2a83c1cfc7433748333b49066763f070ec0cf587b927e1a2a00e661987eaf83305509d9ac4b0b61255078c90f761a368a0d71ca13f03f87869f8e89b353171))))))
(br 76
(br 229
(br 110
(br 168
(k 7 11 0xcf0473b21cb78a8391d0395b232a811c1892f1b0070a80e3c42a8d9a97a86626c3e7d66b8239582a9330186ce52c2acd98601839a9334d5b04ba1331a95e3819c5398db0fa041427a046494030daf26d8601a79020a7217954070f4aabee1e8565fd732034ac4b1d4f873f)
(k 7 11 0x10e0641e0407138b6478aa466fe907ee25b9cc4818f812ce51e025d4ffa404d1855c1890952c6f141b265b243a6c4d344f0e4056c9fadba818060e9c939981513d43fe7e8a12c7f92e20b61e7e45030d))
(br 126
(k 7 11 0x1824b2f026825d970540b612322a368a31ccc2e99ca82a104565d140c0d534fe19a09785deb4ae3b88018d52c6f152f501d354b04fb26f15c10667a27c70131403050956c0a9e82dd48a80d0514250569e1e550956a12128161c106a52cdc048290432a081204af82d4802de2ab241ee35e3a1e9c42a832c909151d03c654103473f)
(br 142
(k 6 10 0x5012b1a401a18865e0b3609ce410c94c5c42703470251b330089e1e551121e550944b053306c04e4251120609053f009a12508f9561b383c4f0905c11d)
(k 8 11 0x224e750c7012701ccc243700d0c129399bd84a998e9c4bb4500a6607060e439252708e04e3942724a07e941c93a04fc4146380b499a68930504a07b600eed2400d3c6e99a08794c013d59025012700e22028480eb2660f71202809f8aa088aabfb320289774cc0d7c348d59319e6414dc01029398a0bc9c942097899e7718a8299a6ec81d552481c9399b2844a38440c8a0c83977891d2513))))
(br 211
(br 126
(k 8 11 0x16c6a07841cd00b46de427626c42ae334bc05213b9506ac11cc6f3587a54ec03412f7104b03210072e2dbacec079e89046c55140157404828775d0ab28e9887f3506c351d0f16f25c4029f98becfe20b880a472dcb818372d87ff241304c3f46576028b61f54103453f0c62a114845b159f716c048293cc749c6092a76362d944844a9d8a8030ffa286181b5ad87f1299dc2474fed406465b35d1d6f01)
(br 119
(k 4 7 0x2d900a5e5d229d9b8012b00a5f364735)
(br 168
(k 7 11 0x447624ac825b18241438c9963054dd93704cc087d3411097829bb20cf329a0e86315118d3b0512c26ec8ec44949c7486e841383d34120a4935015d08d81bb5351bc7ea3b8c9335a062d85b7556958449c941b276ea06138b617bbab0c0e3463078f84e4c864c77ea1d694124d5f81056b)
(br 98
(k 6 9 0xc5556b5d9940f04412d45dc0d8c144cc084cc0889fa8ae0bc0c724e31b597888e178e91222ee0778c2f7703ecc600c1dde041d570f25)
(k 7 12 0x24c3c2b879e809a9f61f03c6770443ea7799250178a6c3cc845018989e058c5de29ad541ae284eca1a89c940aebef0e0e0660714e6d604f140d71556ec52acb0d240e84b28224f35a8ee2bbf8827a27ee4aa2520d714371424e018068a6e76350503a57a12843a6a4a0d7143f051427e1dc74d496241ae286e114dcec478e9a8288a09edea11d3525c1b9)))))
(br 110
(k 7 11 0x9c17be28557b75031c4811ce1c071380dd544a42700c1c0d9c826078a3e022f7aa3b0156c1cba938391b23c72eb8a0d8724ee66601807422d81256112701c4e0883b03ef989618090f1594ab61388ba8281d81d0cd80802bb03bb501030d)
(br 126
(k 6 10 0x2fbb31a8e988599772e953f1d179983f352ec5e1e0b612593fc97106e920d565cc7a01f660a4e023288465411954c32cba549c0fcd49f361d0503)
(br 142
(k 6 11 0xc7cb21ede0bc0c9d424a03b8f87b7803424a1ed5db63b84828e8436d82cd833a1006015f0549)
(br 134
(k 5 7 0x682a1552486249652b4e61c9384b5707e8e061da125)
(k 8 12 0x216cfd624ea0a064913c8253004f564335d823e39980a029feb9c25473f0306f821449512809386e03833f04a888741447252700a020e00f8c0779c16560ccc3f57c2840a672a25459b7a078cce0c03b8c930f33590b324c187ab2667480cdc0ff6c443f11fed983f1112a068e4a508e5949c01ac8273904312751ee540c16ee34052c805e320c0b2a66089210305370060a8852b1e2018d82ddaf81f89ced5426600d64dc19a48750503bbc93b)))))))
(br 67
(br 211
(br 119
(k 5 7 0x2b97457045746c50ae958a34103174042b18d148e1115)
(br 126
(k 8 11 0x28e86d1653dd8225028e988fe26c146c054ec413f5b970304b0d7a676079a08e8b83a082463a3595e48531d0f3f02e1bc103ae69503cc3cec1d9883cd04bdc426b185e1e06c464e2c8799586ac1158ed242a97a86f4ff2300c3ddd4b00c84079b5894556c1bc8cec07dcec5d2c27151ac0a950780b927e3a023181d0ad89944dd8995054c4184825dcb19b828210102eb21e60189836aa824fdfdac153d45)
(br 168
(br 70
(k 6 10 0x2847b62651cc4e4a07b6ee30958d343d11053ac31c90da7e17cfb0a6b626b1976aa7e20b8067ee21084d5b4b3d0633b7f356b06f375b0965b373d49)
(k 8 13 0x1bedc00dbede8c1112414120e8ae8ddcbb2ecbc42da5858ada58868c3adee2ec76261c050f307ac3b128494275da8c3724844b15d837495f2ff0ae8ddc178afc38274d0f305b90ac35aa88811b30309e27919162a27a58e8484a079b5ad81eada58afba2844f1f18f36e8e85627978748e1ca4bb1ae8d7203a4bc604f4a0ea692948d6ab0e09c940749d34143cc3294ec54227b381))
(br 182
(br 63
(k 6 8 0x3836039b38c35aac3d889b03136068a318e82806270523b122340fb3073f503a2618c741483a10e4ba4efea04f0e13879a682427b37525)
(k 8 12 0xf58605f360621c0d1427d3a247414372f80ac64a00fd07454b00627eb03ba60e838aa2ba22285401d8a3855dd0ae7eca94aaf88ea5cf98452da58714b01a380e9f315cac551567cd2c75bdc0f42f01e8d88164c1787ddd52638caa7806af4e12c389297a384f3b10284db1550054b1f9bb9a7c64a3b131a0380c43d29c4032dcdb5843a28386e71024b68a362d83c4d1188237660dcd81d88133b83cc740e8f88714722474fcd2c075dcc69732007423a9e0e89e8947572529))
(k 6 10 0x7a1ee1d881400e851c39948e9283d1b06e7a9223c748a0a1b80abe02b19281ec3a0d876213b2807a10d5cc179c93928e206d141c39276b29c1)))))
(br 168
(br 110
(k 8 12 0x97520883f15917017595b00cfe1625888d97a861888d859350b02e05cf8ac8b3b202d3fc965d1b39084211cf3ed2c1b114d85e5d0b3f0f73607cc5d6f1c8c09c5ee6a16084256c1b5d81c4704c70a3b505af87e2c3284ce344f56197bf587ab531f185931368051173c9001da86a16465e17a8a879d98e24ca1874ba50fc6627110ba7617c340f30fba70a3570f290905d1ba703515b50d42cec073f00e17a7c7592b)
(k 8 12 0x31c7a0667ab29216ee6b226e841d08c57d61be485b6b481ddbac8b67a03fa1f6736da1b105ee95234bf9f6258d9387431c6c6d07919385ee0e83a7eb127391ef02ea0bde8eb4d42f9381fe1e1a164a0866c179b8be4e22258724210a54b92fbac782795066be08d7c3f5127ea298aebeea23b60bd4dc2f02c840c0bd0db4875f1103b0e1385a5d28b706e3c5dc0d0addc570f31d03a368891843272b0b092ec5f070cc21bb3506c21c1374905))
(br 162
(br 154
(k 6 11 0x1d7c059511f8c070f25402b4dec0e1b870ed2b1b1e20e92c861428fd3f478911d5e8c1d634813f10f13a86cc1ed92ead6059b)
(br 182
(k 6 9 0x166f388051d014055b23c7888f661641e6cfc37e880b151641cfc4e21c5ac17e961c0ed29b828b98f10dc2c95ecec0705ea415b1b1d446208dd98411b9bb1)
(k 7 11 0x518828e2b92c1336b28aee718e04942c059b0143f8592825212840b2f128c3d1c03a580a5e2202cda1c483a9a8da7ee160a8c40f421d5042a0ad21d8827e3183c255b01541b1054ec7e3a084166e5c271ec16541664a052f5350896f5f90ca6b410f0dc4fddb334230feb7e98d6ba427616a25a1919799b24391a086b87893f0b0d)))
(br 164
(k 6 10 0x175420d1a9f82206ad81a6296198e6c902e233b0f0d2f0d235310825e1706a56413f0d1d07e05d643cc341a564ec15849f9a85864ae86841590f3049c95b331b)
(br 165
(k 8 13 0x1cccc9405cdee814b330504e09ceccc5c270940769370b06e4a129986ed2731204a5212c08b805072489ccc2fb1241da42cb483f6909ccc272841c5fac139a4e467c61487c48a1b10cc1619d09286a249982ca9fa804828b23725286c45c01604aa6ed216316b2509291617ab91207980ebf02960a66ea0b9b1349f988d228c2493726f861124782029124a76054ba7e2129a8092ff0161c8c4128d12466e7e25a5c053f330d)
(k 7 12 0x6900e2a660e50d821128f725274792a36399240e06a4a8e4e722c84e2202cd80d97fb9b59f9997866150cc6ca109cccac3350a48622f9b0d2628f1c84e662214226351b83725b9c10b818e7c5944a6e1a102226ed216ba0368e20f042f1e6a1a8d272328a72b6f0b12ba7110d4ca0dd89a51cfcc40ba582e5e0864a26219385d08d64a81d1e964d86b1b472f3357))))))
(br 214
(br 119
(k 5 6 0x3d37450dc041c8293c050c838180347032ee3d1131)
(br 126
(k 5 8 0x171d1b83a4a9d938082ee204e772a060fc4c11b4cfdfc2de942414153d45)
(br 98
(k 6 9 0x3e4222f1045dc940521c3f52fb771eb19541dc7494a538d6c0a80a8d8e0421cfc58e2cae550f)
(k 8 12 0x17c39d887bb806be600ec61c509aec4090501f0e4a049055f37192530550d88071b01cfdac5f118b63625329380c082ca9894c61e55054f44d2c9427e01fd0f947b7d881892033707a0a25270108a2303cfc58c21c8ec492aa15404f546348f04c6e0e939c85081803230da29f81541dad14071e5082609c4d3d5bed861380d34e54438dd837a2839420762118125b1b251702f70f132127757c80f27a5146ee5ee364a490924d0f35a84873db10129))))
(br 199
(k 7 11 0xe34f1d094bc6048d4d85f810bf022fb4f38b258444380843a58087c9eb1812d39fb81f244948274d24811010f93d571640bc40454ae7a638b1465f343948e543948010140e278d6c00d4fb872fd4ff0589081ad842098aa28872fd1da363810f0dcd24694b0e0927ea4dc39fbb6806a29ee1d88275f701b0f4a43899620d4d6b55)
(br 34
(br 172
(k 7 12 0xfe52aadc4d04de5e3128bc083d3b38837e8e681c74250301c03a4fa37ee71cd1707a9e60e8f895a1ff66a55bc063407138e20301c12c48d8ea88360717094075bc946c7a02522a8573d2a87877a1027461e4a3e05fd33601a38c3371169)
(k 8 12 0xe23620e845c0db7818e20b2c61b75254340d0406819c4711545187ad912220d8e22e3a076214c0d5f4437018d88e8bd081a373786c041771c115c1d370c1171d2ed08657507ff0c6f337446f3f124cb8271ff0bca82a17a10301a6219aa65e06e201827aa5ddd08de9506c3c9c04ec0da3c745d0940d051d3101b05d2d1d5e8402e974a1284ad80d37138e825329388809c41951e844e05f6be7e21b05033f))
(br 64
(br 126
(k 5 8 0x195823a626084e76020b80dc4550553604957454c133fb580f519dc2414153d45)
(br 104
(k 4 4 0x164295f090d652694d)
(br 137
(k 6 10 0x6b04e5e228d9320f0e25feeaa200a6836270bd443f1380958e203e1ec44a2e52018f84ab1b9)
(k 7 13 0x416e61c004f55c3c1dc947a1e2a8aa421e9543cfd624389f83f01e68763f2ffd12682f829fdc86e58818f81c824140da4388d9041c6c45cafa207b62360ffa465fe711745334bbd9005b43880b5859bb128b9f8292f1319548b0f024aa13ee3e50e1f02771f6588e44de88b80f3fd90e47fca1f9580f051281e3e69001d92ff0420a27cd813b1f70551f148781e55818975))))
(br 229
(k 8 11 0x375082ee212cdc89258d80e0809011566c2580ad866afe5040d1c005121f0255110dc372503652125504b12550f1d3f055230a92c04559b0d2068e44823c492c08d6aa2209dad622a8251961948aa2581171243602079547c74e43344606015d0df468e1ad5404a780d6b552b2250474049480f2360a8e040d2370d54546d9e80e87dc5c6429c30f434240f70ec40d6b554b45)
(k 7 11 0x71035120dca818e20881eb607a24b85c97fd8801069598712ffa97388d8712303a825604c3d669b891745001d93709c38b4a0818c389089d381011547c1ed8b48d81de511c3a463881d1b13891739)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0xa0000300404000000000000000000000000000, 0x204200a012090010000000000000000000000000) :=
  (br 103
(br 132
(br 84
(br 81
(k 7 13 0xffcbe41f0f1123e222516fd1c17004108ec3aa3a21f8412fd2e9d843129e338b81d28010f05e2f13ff1743cec4147853bd2f47104ba6720f5475fc18d75f41f6454a068e3e82e068a2614c7fe0f1903cec2997e99d1c246719f44034f49)
(k 8 12 0xc73d047ce4819e85281f4bb86f90fb27897d9d1c671e97ca54f12d01319e94853c401b393ec49993d6315a27ceac081204a084f941d556bb83ff41af804b7c8ca0e4408506953c59d4c2117c04dfb99d1455490cf8e2f93c514bc4ffc1fd4197ff3b912f8784f1490489d7d0551402fe5a01833c4ea97eee5517e7d403a57f00d24762c03324ec0180842a28a024a6066ac1867c70075a8a5e27fe3a9075a1e02b060a8b95aa28a0fb887da72b544389bed4a9ee1ea28b81a381f751d3f7))
(br 98
(k 7 11 0x187b8aa8307e2070e6390eea13ae630019c8cbaa447d0187b8794204ce5f4e21f896e2671034700f7771b5c643ba6464241f9832d0713b4f90baaa0c43de0c5305cc61dfc0c43dd230eb23a0df6fa2604c3ec13150349)
(br 168
(k 7 11 0x5f50c4e4be21d7c4383dfc418c9eb8cd286bd2af8a11d8709f65b261ee00e4c9349b705349a580e94530761d26fe0c8beea0657c3dc199109064196f503322b767498105287ba9929220a61eeb73b310b2a67e20fc80e8fc8be78d2c38620541e762da5938d2dc1fa003b70c8da285d81de9ae36760d87ed281900edcecc4190929f75fe1140e8c09bb6f0fb)
(br 175
(k 7 11 0x1e4a3f21654a1ee319300f1f92517bae1141b7d8b190916e21bf27fc3c2647d445b76738c3c7e40987d5fc46f30f1225fa13af062def425a7987e2a8a7d18c987d8832f84814a2ecf6f07c601317c975dc64246bc897e0e2c830857c7e40487a4732c90c4847fb79381)
(k 7 12 0x14c3f24a1894c5287b801d29d8caf85bcc8e8fcc38319dafd8d722afd8baee422940cf64c29c383b7f1d4240dc7e9041081ddd2af8131f301ee8e1d0ff03dc3ffa5210e410efffa77631a0d28be1ee770619e0c830718fd832fd2818a122c194a06fe114068e276e13c403870fca4edc590068a23c98060f787a55f8d17)))))
(br 156
(br 97
(k 6 11 0x1f043ea9987dd53c1f31029af93cb43ed021206c7d24738d906c3248a8988a05ced75361d82a0210659896aa7a8461f3b0241f0f701171d07fc0ee1e3fe32ba07a143b41172d7f)
(k 7 12 0x31468b804311f0f712409826467146ba8b8041307424923e02a7f3b3f5045237f116345c099fa8267f2fd01f8f8a7ca9c487f6fb1fd145ee40ee2ca32fd230ed8e825c8a8f81812048b89203310122a1247d72369e0b61407c1f3104968ff8d83a0e8b53d362efe0b82e8a0545cb4751645417107165afe7626ba320bfae0a998482e2d31bb))
(br 168
(k 7 13 0xb29e249b703f7960902e3f2b21ee06a1ee12494fb0c31b05ef0eb70cac9a83207e564121ee1e603f276b21643dc321262ea7202d754f1350b36e13c464031f88fc833774a168b21b3b7531710241c4d47cce194f12487f5307c351d8703e6a121ef2203a7e09066ce920487fb52447c7241b06d3dd2224e0b3a7a85c0ce083323866a078c79601b2fa16a45d3dd9a062dadb9)
(br 144
(k 7 14 0xfe6a024b43f30b820fc85c592e9683acf168248c87e6140fc9daca881f916ace6ba8bb3b00268c7e409191ff5bae8139e5a360139e3a42b3cb454e416c686c289c8b42f8b8071b9a1b757103b1ff03182ce06cce3fe067135b9)
(br 162
(k 7 11 0x6620ccd1419d0b3644ad02b0a0de68c63fa991203c54a91b174f73440d90a881b3f89cdad45b90541d51c4c7c07b9a82c87b9ae192223b388e32279e2b454a901ba3b71d24cfe2106ce6a1ed6eb80fc38ff83f36e9e8eea66722e43f236066ceea9d3571)
(k 7 12 0x8bce2ed146691c132ccde7198bee2743ec6619f3e699a330ec4dd4d4e4e213782fe3f8cc930ec1997899fd9e3cd42d4780b4673419c17f45adb90fe3f203b198a9c899fe840559c6c41e6907223f856e63c1c73a8d670a83630e77a43ecb4048ae78b71b06c74931533393549))))))
(br 95
(br 97
(br 78
(k 7 10 0x798b81e60203931011b03d7587728b87f80dba9c9c4165d40466ce3880c509d80df87a806018b883018b949aa3e87f998750f30380b083e87f85d82525699806140707d1ff1c8dd185931004cc3d413e50c426338d2d)
(k 7 11 0x2946c02622f88d1114a9fd39efc44b4641c0c8a445d44f0eabf219519842147c653c940f83b8cb2921e0853fde73114ae75fb490ee320069400d2b0df8023f60e07d80225164c4030083ec4ac37e164590f5310ff124070aeb0e3e9ce3eb9cff46c35328e4e73f307b178e03eca4645421c5e9403efcb45e96b387d83833590cc072d117583))
(br 67
(br 168
(k 8 15 0x650f51d818c85391cc94cb9210500e840e5cc143ccb924c2f0f392e704528322217c440ee54c15c8d0d6839a7d842a1753902b4f1a53a8b2e6e20321e9204a78809bf5278965ce444fb0c21e0782b49bf2307e5a4332085b74a07c4b4254ee4d4164ac499f9bf0b3221e28da60a3d15222d1b7984610df7a0f54fb4688a2ba39fb0f06c030d827b81c7cccd393240f1a2cbc57c0bdcd43d41104dee0908be278dc81909915302e1ea049f8913b03a10127e143227645036507)
(br 154
(k 5 8 0x1d4bd735c9a82f0be3c726a927d011611b096af428d82285578a97f8d5470f503)
(br 175
(k 7 11 0x17138304be80ac287a90a1ba33101717e84be81b65be8798e21b0561ea10d1c2988285c8da984eb4379c93ae21c87229735c8d84ed1af4e52428ce474e2626a1588a26098175f26afb8f9881bf0799431131c43f7d0127eca25a781b7d2289b7c89abee3fe3293c715ea380f378c5b1f04ec03082e6def48fcbd1b7d17aa383028137def9d2107)
(br 182
(k 7 12 0x194181e128caf982ac1842be0f7a0d8798419549a0e8e1ea238f407987da98030fba100f30fb53107c626398755ff1d67cf8c030fba13b16435232954c03d2d081e627aa3e87f9484f03398322febc0c94074ac03212500d7cbf4cb3080ee28504210d7a157c0ddc310f5003072109e20ea77b720fcb20e02be81ea6201d14073b0bf729eebd038d)
(k 7 10 0x310159085614c41445ad1c57a6a0fdf412d4cbef4108da2838079a98334265090883117b5e0f4e259ff922738b3b0d435232999449a120c5def214c40f52f13d50269232988e7197d0ff29)))))
(br 49
(br 117
(br 179
(br 193
(k 4 6 0x9e215ba6341c13c65de1c494981f034f0f)
(k 8 11 0x284072ddc5c9faa7c88d4f98700f5034f0f011a39fb12c9f82a10023f685022fa5a3ee12202a37fb6ff10a0443d40d4403228b807490880a7f8064d00c9b9a018da7435010223f60040e442d8d078f3810c50a8d13c0940d3c60a84072ddc01a7b2d7ec5ce5831cb2b0f9a7ceb82fc8818c40887a8be3200c8bb8194f1286453e41901e944d48e09234201e849ebebf6005349213d7c0cf6044881952020050a9ff260183cc488083d180f5034f0fa7))
(k 7 10 0x4ba268a81d838fa668cc20fc991e12203420e922023e962782d4f234785a278aa48795812d3696041e2482a1f3275848e64019a8060e3e11466920641f22a069e7a13c5230205a0e473206406624880f9103071f11))
(br 77
(k 7 10 0x47c64cc203fc026a1ce1ff06164d66584070ca2adfe2947cca03275e01c7c871304dbfc830ff0066a43923420e0201fe3a013507cde0fb7f826418bea942020e56aa21c064601b2801031f3d0d500c041c8c03118720391b7f83fc7d011f1bc077f3174fe6dfe18ab43fc01a385a019185abafe6d9d51311)
(br 82
(k 8 12 0x1d3d60c3503f790a620072159030e206c202a0607b057486e544031881fe1ffc94beaa3d02afa3ea290c08c12100cf6e45c04c85f421071f4111083f78420421f7261e11830220ad470a42ba625a1d4921e00c86e5160ca0e061640c54595d930ac7a03c0c07d819fa974861c7c5d14a469f624d099408c3d41d5aa213c6e4cb9104921088f41d5aa3025083c7a1241c495d21871435a1d8221ea0ed35841c0c932a8a14d2b1645a42113101)
(k 8 13 0x62ba1ce2d54830c2bb0e1e56399e88b4ef781f3903001cfac58ac3c030f9e8010987e2c476eb4932342a612e75d16dfe03f5c0fc6c98153d6f901fae46c9afb9d840a6c589d07eb927167ea13eaafa7d71362d262a00c3f62d5fd0b68d74844b49a1c713087ec5c127048403a121c7c4871fb0422a45a1c8c3d4088183d2387610103c4d1225efdf021098843065baa31c3f62ab0c384d018bdb07))))
(br 73
(br 77
(k 7 12 0x4dc1018d54226a643287d9cc7391c1508727d1ce47acecad0e70a1fb170bcb4015133f5112f34089183189582d42a7f8aa3e65f83aa21424074fdd280e6548e081342021e922a10ea9e291eb83091eb35122ea85a1090ff)
(k 7 12 0x10656490021fec217e4bee618c19681f731075e00c28b5d5ce7792406df75a4880fb269685a16f7d9d83f603b604d819101146827fb08574810877ed7c1887d8be1fb0112fd839181c12dd5071944d9101edea8704b087ec27da1eb614269889e07092d1d428646a404d0d1808039943ec09dffc8e0877354be73eb221e5f2d8117d63407da4926105de1c2fac382f72fd9109751f19))
(br 79
(br 58
(k 6 10 0x5214ae8c818904316f32d07e9f6c526a022a22f01ad04f2d32dbce9c17e58629646a79ff87d170026a4f2d6105)
(k 8 12 0x1343ed72320d4c754075f7097823ef59d8fb96008532f146e20247c404c4d40097d6829090e4e201310709e6f91f114c9f4e0acf584157fc190b91b008cd38194f2fd04d5ac2062ba5c818c89e0a01d6cfe89327828bf69d17d6b79c280701e9cdf203e3eb807c6ce4ca1f635449010732c3e13adb94f100e120cdcf38fd89a2d46ae4d5172075adf6019065a05fa830e6629936344fb905012e6831fa80fcf552cffc5fa6a80585d44bad2991))
(br 193
(k 6 11 0x5c9351a0caa807da681f69e25c97ba0800d68960a56417700087a82b7aa20e22123723212a636c1c42a0812ba3217225c895bb8f4161c56928f48700c2620d0a5aa885015fb29)
(br 205
(br 13
(k 5 8 0x15a2e47ecd713a824229eac88388d05a9722a60a0bd47025502f2d07f8ff8eca1014b29)
(k 8 11 0xa464148ccfe8295f907c02320ac36333fb0a10e522682c68758121ca4643fc05e7fa365c80a7414003b70229bd43838fd89d1903dd7192d0018504dd70fb40968c87f85300eb5bec810f89772322981f19bff1020f4aa105910b93fd024053a0a278831d7b91140217015b77b020e3f6df22f9023203cfe801528c80332c7c43101d28ccfec282682c68720f51682e01168f88713100d28c87f82904da9071f30067a09a3810b72c054f912fd))
(br 217
(k 8 12 0x19722075a02bae53910aa3f7b60e083ae27a9c88280f87ac8883815c8fd87ae30048431eb2d003021f24ee614644696865c881d692200d04935d211723f7b60e1265b0246a454c142f0bc7fc1fe4280c5ea7f979d8222353fcbc04a5bcc00862011f10c4034a32194643d4292b57fc2f3a8ac1ff1a045a5257187d82907652f8c968295f9081294d196e46614e3204ee409e8275c2fda7a98a38129912fd)
(k 8 12 0xb8c831110f50cc0283e61eaaf3b51912e40a56948153b0b862a2330a07ccbc195f0a453051246220415f467acb4050a464148c87a8134a57382188b82fad01198515a6605444cb2b019132c996b94c142fbc8838290a6043fca3010272c64b4e338e44008cc288edee2f10055f71240fd63f6910261f0b8046616040924eb4e5265af460b9223e8cf581519852305122beee3072d6f91f1)))))))))
(br 99
(br 67
(br 77
(br 168
(k 7 12 0x12c611d05a2fda30b43d464dc82b97ee4c89a85e0c3261e2a64968386a1e60bc0d4ad84543c151d7f7b500d57c586bccb429a846475dce31261ecaa1031a90f50b58f6100f6a374792ba2e43c465c9fcd907c91cc930f5311)
(k 7 13 0x1e33d0a3ff6f5079587fe8e2988807831753dc731960ebcfea09e1843878fcc992209dc8c883131062609af8bb9745c3e8881ea6651f50a265a0c6d4035dcf3b20c17ccc45f3071fb39e0cfd41f4722706ea1f57f0c3e81dcf8239cc4fa2e3b83c1f62d7fc1381112d190ff))
(br 63
(k 8 13 0x1d3f70fcd181f9471687a97204cbddce1344c5ce69f5ff246400b7ab3c1da15fcb01e0393cb9211f75f021085be41c3f28e0fc96e3b0c0f317c7c45f2fd17cb94f1cb0843a0f089fb8c837c97ba380200bfbda83fdca7881ea28c1ef57c842f8fc88c9cc8e7830c75da105fa7f5a10ea1e7f57ff210b42fda30b43d53d7f8c8301c657220e95860780e23723f81d7ccc300f26c7b9af30f51fc23908441ef4010f353)
(br 84
(br 175
(k 6 10 0x3b81f6140332424f0500cc297fbf802637606e3ce20e9c4c41847c402a984333836a026a2942fa94864ddc4990cc865010bd7d8321d707)
(br 161
(k 6 9 0x96cb0ae93d72ec6a07991af2600abb2dfded4649a81d96ba015766227b9a81f2418ff5c0f599072100c7fe5f706d46873b4f)
(k 8 13 0x3084fbb074d67e57dc055dc281a99afb808838f8822fe0392228fe063107efae1f70871d260e1a998265d8d46c85310368a17de83e080a3f195740409e1f1871fbe3826326487ee2665937707ef260025d21075de3eb8c74f1775e6be25782a9cf9b7b8c70046574060379221010701c714298eef7614d3c4426ba78d74f5f301c470377170c46381aec1c04bfc1519821311dc1c068c0181427880dd9887708664db5301070f5a7)))
(br 56
(k 7 11 0x2aa3a74f12c1f22b1f4745311194bd0701119079f36f70440c9dce4c45f084641c1c988211907a30143ce9c043102aed2218b2865884ba624f870799c823a2f5ebc20f5d141ffb7fa38ad3dc1f3c01d1465221d4640c8ba782fa7bedd81945008397e80ca28041ddc13214718c9dce4c40046cc42946c65141e8c8367886f47d01b7d21050f32d)
(k 7 11 0x350836034f074dee20ce4b4d40c8a8c4cb075749e00909c802439883cc31d5cc41e60055dfded4034f71328172b0ac6c9ea06454badfe15ad4ba020653f43f60fde4f8c4987ca998e518fdd8e8b93d72107cf)))))
(br 97
(br 77
(k 6 10 0x1f452838fd8321fb8fd878270a0c8fec0c8ee48655a8f724b452838fd8630a020da0c1e0397c1ee837f506dd4c90987205d85f47dc9026fb0a3a03ee84261e323e964535fc30ff)
(k 8 13 0x70190f9078380d8c83b087fa143f60788b7d1468a10de839e81caff8f4642fd0853fda7bef2af47d66401d3e2c3e8c93eccb26ee0322efa279ca9968ea0f50fefa318506c7ec0c9143c530672474188887aa14036220ebe551fb013941f53c65dca61d60c1f43dcbf4a6324a01e0d94429d83a9bccbdc1ee9eee07ba9801350e285a33105eebee01eb6a6f012107995f2d810392d0ff1f47d0ffafb8fa1fe2609a1fb7d1ff02f1757d0ff4f33))
(br 73
(br 58
(k 8 13 0x7e20f2273530a47ec0a46c1e0c8307d80235028727100838f8bd1fb08abdeb83293f5021551ff0e44c3120c1c0fc1828d90e1c81cf5948dc187fa038f82252ab1f641a045241a1c7c3f5d420491290553c30040f95984532d35107020025e2562d1f0703eeef1c18f380e0fe2e4d0dbe9320e5a488360e021f60e83a2e3b94c040387d93c43267fc5d770fd912d81092073fd1d46c7c244ec547fe4c958ea215d66444137247debbf739e6402ec2fbd685751d2919)
(br 94
(k 6 9 0xe3e2900e3e01c04a4fd464803b60e07d8dbc1b9bbc70650129932e401738315d02dce0922722e4ff325cc3be90e910719)
(br 76
(k 8 13 0x76c1c1f0f709f720a009481c8985237060447c52aa028014fd5283dcc7d80a4d404fa075341829550523706ea00e111f550a60cfd43f4149a8170c14f24d464808baa52107c70059200c4fac5cba8799e07808297d43803be9d89902e37fb5f6214fc03be8077d3b2d2e72c0f1fcb407d87a14fc04011f4b477810261ee751f1fc2ebe8ba038372429fa0bfefa5a17b808278bf8809487c008e864808887a8262f72d810fd19)
(br 166
(k 7 10 0x14a1caa5ddc8bbb97f30af9b9051f460bebfdde180881804a40b26264e44f8700cf47d0fa9fb82fe1d45afa1ea1f3f40bbea2972a102e082d31395ff0870fb7d21ce407dbed7c8013907f750fb7d4fd5f519)
(k 7 12 0x3231cff4012f133032025201ee020e074c422e23e06ae7960f4040765804ffc39be8de02065f44d014fd5290e08fa4506b6a02fe18807d8cdd8e60afbd61cf2c07ddd8d419077f5f5004a6008a821413101ee4fb530bd2f77f5f43ec642107dcdd81977033927607808841c0eb990fb193d14c7deb658853c4eb73055ff2d)))))
(br 79
(br 58
(k 7 10 0x7db1cc0096dd81d7403ee64b4140f71325a0adb20ca40f537c887073ff0d4070fb01c7c12c1ef4a4fdcfd43f43993c140106c013903e79fe8553f702c082667afa0ca5d414838140fb65b8ce36d9320a3e2029ffb7c80eaf06c030a2383e221ea7ee2e87c52c2320fa01bbd712d0400e780f026b8fed81b2d5dc7)
(br 94
(k 6 9 0x311b00803420022e1c8d98dd87d7ff02d850b87237ca62009f43cc140109101c90fa764880c08035e7ca0621ee3e2edf46201b98710223db33c14d7194ec910129bd07)
(k 8 13 0x24dbe47587ddd4320c5c4fb4e0c5c4fac25ee39db2c31ed7043946d7a0e7486cd47c4040a4044a08c06ece5313538c5380948380ffbaa4c992fd38dbe69c2b61055ff0063200afaea0ec168d8ad7fdf4653c2e5d5260a00a36df21c808df2019fd1931850020a07f8c6f5d707039929a809060e1a83e0e7ea1fa418c90137a9a9720e05fb73ae0a088558f73b07fc360252ea0b4dea6a07f8cdbd707c791)))
(br 61
(br 94
(k 7 11 0x21d020f81fe010053302520ca1e1440883d3abd79949fa87e843d79dde3807fb7a2a1ee0e5c82c983edc81f7da103c1407dbe51c1f0f0a4441d7fc0fb1f491071f00b33721f201cbdc290443a0f05998119)
(br 76
(k 8 12 0x661f44c7cb9174a6098a87b837aaabaed9a8875d07c045547cfd43f41f07d72df62aedba80feb9d83e8f8e0e01e1c5d010deb9f0201d4ee42a818021ee1a8e207724382a1e298551c5511071f1904f5f750cd06b9d70505547d703975131110a8fb0ca88079e61dfe8334a4183a4a308a83e8ec7982a67c79a7b987ac7fe1fa76154c2fa11cbd110fd070ff01c07e9deb81929854d474c9110129)
(k 8 13 0x1f53c0f86df5fc11ce6bc4e26207df4b90302a062611c3e6a101bebf89f667b7d8e2ea11ce40c1d05315ff07fee20a4edf4721d4a4aa1e005c40f3390f50015ff29610393b1be70413cc7063ce140a51c01118f30f50175ff2961bfd00387d9c9d80e8a00c798027fe0fa041d9c8063cc393ff1d0e239470e43e01110f501d404757fca5843f403b3c3ec0f71f15f6ea10b8201111f4c23ec28eaff948fa3e9ff83c390f501be57d85811f10ff)))
(k 8 12 0x1f007bc38f87f80f932d0714eec2e40f0efea03e1ee0e05931fb14c5310e5fa0f920ae0ea60a6481403ee0f5d0e7ea1fa2a81f0f7877561c8853db12c1439204011fb206443d45cbf8a33b07c390347318514c53932d048a9e78a08abb617322a60a7fe0e47c7f8533c93811fb205721f9114cb47c5be4e31323eb9870b43e00f22af72a65fa24c3ca63e8050f4394c1c044cc38bfe9153b901587bf1aa922a63a8fa008387b8bb230e1d4c403dc07048791070f1f6119))))))
(br 111
(br 97
(br 175
(k 8 13 0x17ec5377031113faff85b88948110f92fd6d87f878ee083293bb3af8bf8fe421f60c5d31113f36101f8afd9485fb6f31f5110b775689482600948f883f37353770ee0536eeabf891f11065697949063297bb9f9b3a580f7770ee5fb11291dc42ce0a7b6ee210072880e2f93f3772b57eca4071f51161001bf21a399002ee5d518521f44c7d00bf87c489a5e2684c7d428a602fe422ec39137d0ba391b312f40774e5fa297719071181)
(br 166
(k 5 8 0x200a6802620f8fbdf81cac98ba83e8fa783aa38f8a3a56dc0988c81101ad)
(br 67
(k 7 12 0x1f1203bfa8ae41d78e783d5bf01eb41a9c41c711c47c5f46201dc40c20f5457750beb4ac56ea96e578947224c23a5205e9e1343e251c3a9d8ec08b8710300c26fa66078bf0fd5683c03ac80e9a5e2564487e0146cfe6ea2e9dc3f44b89af1d01)
(br 193
(k 7 10 0xf7438f802572dd925f911290741f51102e3a210a61ee31115fb00205c6474ac8311770322a03ab63c0d838ea7e603ab808787f82b7704403ac8ba2612cfcc45dc7d403a581d2f1570fc4bb831deffc41bb9f9802bf62252021197714988530657021771f4f0fbf)
(k 7 12 0x3e42570f006ae07c0c3d1c1f52fd802ee107aaae1e560083c012900400536bee65aa12d45de0444bd189f42b839f406d157a0e7dc1290ae0e7d11c3b0237c68b8089c98872170bdc6df47c15c3cec772b0ae1e3a0729f6731b11010e43fde838578f044e4c42b8782997883c1cac3111010f50ff)))))
(br 101
(br 67
(k 7 11 0xeb964d3b800dc41f3c38baa46841d81a7df8e2031d4c47727852aa05e25a5fa17dc0e1e041e941987b8fefa3f871bb75315f903a9fe89998133b2a9482614843025a098c4079e01999f888171a51fc173e8f985a18e79d831cf21bf8315a0f34d0b402fe2860ca14d01d544c332a81f69f619954fc40f72857c1d55bfcb73)
(br 79
(k 6 8 0x99497426a982861af2b40613890f14a52aa27c95aee65c2826098387f81f148381e47004b6b644bc030ea19853157)
(k 7 10 0x43896522121c6da74327fea65e13e54c52ae03fc64530e6a71a01c8e06131f40c8878aa04c643fcad0cc28e6098aaa252010fa263ad28f8e6569995a3e2a94a382a838772913af1d913f70070f84d85fdc01cc40a07fc1b09f98419faeaab85f907d3e442ee17881d054f95787096526f503e0e284a467e59fd75bd4ac6f9470532214c28070fce9ca42a5d611d55bf)))
(br 96
(k 8 13 0x2e87bb2e440383ccef227ee076fc5cba9777edea1983abdb93f706a66136eee75d9c912443f40ab1eeef227ee156240042e62fe13750047e617ccd6b382a42a38262206c62bf20cac2bf291164a11367833b077311dc1361836719e4789c1c8ea972037e524680b2214a3413910fd00a560296ce852854686a14bfab1d5b227eea6154ec388d47c7fc067b6035a22079a6867c495d9c2243f6d4c0737f8056e52b248ab4479d9a9427d07131f5)
(br 98
(br 79
(k 6 9 0xc45681ce8b9ad1b0299107b814c8d2dc9a8b911ad194a5b9310121c1487bae43d423c3b07a9c8987b87f8b4870035f75343a78846a99330e261eeb99107)
(br 49
(k 6 9 0x2642b0795e7ea2a15ae8321d46575b67ee1881e8e0c9fcc4401aaa0cec830ff11aaa0b262eab9190129154488391c3a060e41cea3a8c81c86df43ba38183c88982e95bb8ba290f5987)
(k 7 12 0x1ff8aec247158079100591071f7016742100446b4296e4bf4654c08a068cae2b9bccffc08d18230215ab97e8961587819075688832aec2522a97e400a7886211098c87f95a0875c030f0fe068e098883fc43dccfe8cc28aa17948ee2e41d4c521f20a55c7555d7032aa1e0a55c1e065740129551d0557f0314cdb55074709f35a5500efe66ff1f43fd6e0146cb919012911913f7)))
(k 6 8 0xc83a9ab38675c338719e4cbbb38911b3a8fa87f71f989823337e522b614295b87f80700eef1bb600a0ca64407f9c89abf21a8010ff07a51061f62741d5b1a29910f953)))))
(br 83
(br 97
(br 96
(k 4 7 0x4d311b1fcfc11bb0031eebb291249e1333)
(br 81
(k 8 12 0x8dbf4db7134021ee066004c695869abeee2248312b428ff80ba384d290f95988d80649397509a6607fa480ff408a5bb178d1498f3824908673f15f75f90cc0c5850b7e3e3fe7f8330fb083fdf8fc2afb87b91a2919f38fe06d34c300b3d781d5fb010818fe976fc3c7f2b6103e6261bfc2babe81fb26d29d40843d6fc1fe2680f5bfa5178d0261fe52076645dd2d081590dfdb808130f700ff0f77f72f50beabee03b7ebee1ee75311f07)
(k 7 11 0x660e57dcfa851fe32f87ee3af187800c1c440f08afd9e8bf0fd878fe0f3113f702491c08921f20041c466403c081eea50f9a10037507bbecdafc989b468b8041ffe0795360c45cdf1a1fe26cbddc60e2eb02be0041c621fe01e603020f4043dc622f81df87a81e63303cca40ea7e6965fb079fb82bbf07f1c6b08337ff0317d5f9b854d)))
(br 101
(br 55
(k 7 11 0xdf20fd9fb83f62bd84edbdc0380b3c7f0cf020e8a0bf6c2f6703c422f5d3b1f71f40e4ec180303ba80387a985d60cbf733b09d133fd0847b7a99e4433d79c9a8967519e741d24ffc070cfa5078f0977e67274d49107030ffd1a297f470fcc079300e52338a53ade67fe0857c438d084901071f11b6e61f9c18071f10d7564e9efc190ba031a3301e603c3ed8f8071f1fe84571329612b)
(br 67
(k 7 11 0x4e9a84b210712efc6626c684eadc1ee0f0e4d07fbd73418913503c39d800c89f40f371a1066e671350a41cacbc44d19f0633ef5cc14eac39d867899fe84393533c1d2400e845c66124e66a5e83e7a38105852d34fe0053a284047c6fdfc4079a35347d4c719a3415c4d84a754adbd487052ee87850a54e0a8967a20edc033b7e409fbd7887079b04a47312cbb0e0233611d)
(k 7 11 0x24cba0fd86a0317899a375473499486da69d80ca683ea4975d52076dbd4cf40a34db6f94707ece6066fdcea9a3a03322ea1e7ee1484b296f50d415054a41cdb04ccf0750948079d3a7987c575bd4ac67ed8a4db6f94721c1910e72071fb02ae64d91af0e61415be81c2b25949aadba700f37f1af158a8a12b5d611dbf)))
(k 6 10 0x674f10cec2bf2917e01291d446baa7897d9e84bf0a5b94f100601b95f67350d45c84380dc98dd8fd8278a68fabece0798c82b6735931723a80bbb8570ecf726376678bf1d333573cb)))
(br 131
(br 97
(k 7 13 0x3287c9e5a4281851184fecb42689a7e2051343dcb57ec1341cb4ac0400979842008bdd2c7dc0305f24b033347096662dd2c04441528c154f35fb17c85ba2af41c02965ace4285b9683a281f022191f9b083f1626c9968393df41f0cd9c4f850304921064b40f73f3610ac2a0296c582dccac37e6715114842c83e0a0e5b260491f708b0df8221fe6757010f)
(br 101
(k 7 10 0xfde788a5912fd8703f63a1d476dd267ee04b053ff0f90af5107cffc14741682c9df94e27b7c8590ff0bf03225fa17b5a92c207f90722248fd9fb8780780c980780c9ec80183a4db85fa49948239c81d68f803054f1f524c3e81e4f644b19892126f41cb4007034abe036e00702761251a819d2d00f932d012100c038d0d41c57d07020e5a334f67)
(k 7 12 0x925b16124b48d11bf02a3f60fa143f7160042953fc04c21fb15184fa5788c54b41efc3c134b5fec2696a74ac7d4008ab242dcf03c492d0884b1496845bce7ec4e84223012d7fb097ae1107e027d2d1f367)))
(br 79
(k 7 10 0x8d890521d3e400c153e55c1fb0910fdc482fda72b5d1f70f00a5a2687a82f0f55197e82b330af3e1c24b9c6b3f181e2687f8e64d671ce26bac3c08ee3b8781cacb9c689b025a03feb21589be83feb7033301d07871f1f9)
(k 7 12 0x92563e0558429c687e443f6a217ec08310fb9d41c0a192d08aa3408331a5a3a99b381f3b11a5e15493f7e317ece01d1b7f87810b2fa1347fcbfb703330753101d0f77f17f0aeafa0fd83c38650f507fc18f8397190ae626298629f54d0450fb6f38359114837d7f2d1f9))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x4000a0000300000012000000000000000000000000, 0x2042002002080000000000000000000000000000) :=
  (br 213
(br 163
(br 165
(k 6 10 0x104fc1f35a93c708fbaa98457521c2129b0be500c54b047f42c1547cdba3e0189c2713e13947061a703fa9fc2060970427928087e03e1358f)
(br 185
(k 7 9 0xe54439284ac375bce54407ec4e654c46f1c23fa3153c9b37b2269bf4091ec3e5363e61fda90671e107a4a273ba0603e47cc819b09401ba8820f97be11fd10409b7891fb61474c9fba71f7352b0b)
(k 8 12 0x12123c42008f606d67609fca21128f98a95f1288847f4e51ecbd5742c005acec087847f4ba176a008063fa49d8590f89410b7b828fe80fb97a8f84f2f50d1447d4395bdc4f05742c3c0ff81a5e28f310086d310c63d2416b52de2156a453a7a81a1fbca3ee8f351bdc75b7be08491f09d39d6a2ba1656008031f73f8580082ebd4350ec0c847f51811fcad5473008da70815340c0302f787d5e17f439b)))
(br 179
(br 144
(k 8 12 0x1869311c160d959625b1be6c3620984461650b0cafa47c6324dec7a5500c6e019266f4a12ac53f6e415b183f18d7b132f67a24ec5547c250814f3a7470166d0d441b8586c562a5443623f4d4ae94a9037236d0b1d28b352b4fd2d0ac02416641f4f0242b4f03ed6b155750c8fb8232d2d8432f710c7e6e4c05c3010240b4103fe360b47fcac17f918bd4248cd485ae81205b18591fd47150120a25350d)
(br 131
(k 6 9 0x1a00d499f1fd1b81a8a2a2ca7c6e709a85849ad2ed5a4602cb62a6ea102b2303c0683f57fc990f909a72d3501)
(br 118
(k 7 11 0x5b3e5b1b034540123ee466e0205b972f52a45b0061cbd7bc41f4fdb90461e2f501a8a068fe80493bfe136a43e494fdc3047c3b91309a9f60faec4db73f12e4921f4fd18c01498343c3fb036bc391f75b2f56f03)
(br 222
(br 168
(k 6 9 0x4b8b5970fe8b5973505ea1e47b19b8595a4f45017991a78188fe111e1f77b05359b1640354a7ba3c55095b)
(k 8 12 0x11c0c248d8942c1b11e1bc3a4a6c0cc30144a6e160180a1d6049e4a1687d2114fea703e10b69f228a8550ff0c9641a92ebea1e3e1625c3c0cb28158cbb70aa80a04a4e18186807cc4c6e8e1647f4a9455b150aa92fe0c36a8a2bf65528e218ea497b9b030e70f940a2d0c121fc2bc34900f855414a1e92c51f06826399ba1afa8049a85bb937051289b03e13f5025136338554e109990b51))
(br 248
(k 8 12 0x1a8d952060aa3e3847dec0d3f41243e4c6062042c940b03e470bda781cd8f985a07c6a03fa44c8d5216ba0023f42561b42c30fa47c0c2a40c3f4391f701370a2010874a3e0a0ff08360496405cc0581686a2e118ce19b016d00536e177985b778a31adc1f07e4caa9ee2a8482a0fe8f736069e1a7ea62849057b034941ed248d4d0100a25b70d671778a11cb607c2aa007760d4b6040402db8684d03e10999)
(k 6 9 0xe1c158a07dc15ec0d0342c024a0064f35a680801a6b181603b70d670031f124042b0dc50063e04c0c35ac1326cb607c2aa0dc17cd4b6040401c3f0801a6e1954a5b70d09))))))
(br 177
(br 131
(k 7 11 0x16c1f0d06fb50f86b7ecf847ed8251c24cfa8256c319d93ea5084ad8b62c1d9687709474fdd092b61651cd416828b21f49312a4b50b07d6c5cd882f74fe1472a40f232d9f1fd09f5b050b41691cc855b9148045b920769ba63e926e248461a6282d2349372dd428f5b45)
(br 187
(k 7 10 0x33b18256c091b8e8995b255bf5ba1270409b298292166fca18c13f5458f6c136a2d533b27083c12261f5b8f10c1e0be40c92aa376543fb07e83fb4ede0992705bc4385ddec7b21c08b1311baaed8c61baad782d7703765778116c777b12bca5b32550947)
(br 211
(k 7 11 0x812d8a21d2d8cb162c6e4254d816317c4ba0c3012d372df28b623af89740de047430c04dcb4b7cb32264a5027296807f4fcd3d44c6e8eee12078939ea6c84c008f8a3d53e352231023e6589bf28e86d1fd1396262589ba38e17ff182378d1423fa377ff4712a3f1ee55b55)
(k 8 12 0xb618c8ed46dcf9aa465a4986b322d4dc14a64bc44d1c129dc341f30dca79468984a6d474e508b1372ad4bc6641372aaad83f77fd0653f77fd1282fd1fa9fc6bcc812f1b5290142925037231da7eda80a2501a9fb6a7ea27813b1124df9475bf8aed7acc95232f5952760f8b449ea26ee5a1207cc6ec618e05149f1bb3fca5a3942c330fdd7fe524986b321f36a3b8194bdf9606640fdebccfd53fe0caff948e9d604d457454cf9d66a4c9b81279dec4d819913e52d092f3))))
(br 175
(br 131
(k 7 12 0x46e14d06a9a951160648c7d414acc41aa893d42fc812ff62ff0570ba85895e50d6a435971b12f4eaf2ca3c25c9735af0924a3e54311990c13febd1f63ea5603ee6f300f9a735af5991f51486b161213eec07e9588b054fd350f2301)
(br 99
(br 59
(k 6 10 0x16a4a83a0b009cf29d6ba177449f5e3947461728585d131b394057c41896f82a712fbaa71833f24beea7eefb9a8c16e9a9747c4352e87958177044c2c32f58ec9c5d3141)
(k 8 12 0x17c4728082e040119654fdcdd023b77fb739587852a7fe2d025e21889d7413ca8053c4f07ee5e25d8b10604bf440af88812f1b53853c7f140926c10f204bc5742c2f9e49d40f9ff0cb164f3f706c1617cd4060794a42f89a8952f35a81ad48d8768f11846119fa97e808598f04e5fe70a7a9185af89788974a8e846a73751e64b8f9af98084e169e1b8365bca9882f71ff07f8476e139b85ae82b0d93827391d11eba370e48f5d2f30dd0413829585837390479798f8e18e60d4fd3501e599))
(br 91
(k 7 10 0x54d38a27247a81f34bc7ab0b9654510d982230b41047ca548d8e139208c12ff27e8b23ea46160151e234d036633e18899764111bfcaaf881186bca1feec0b9e67fa328d577cf160ffaabe2e5932b)
(k 7 12 0x3853d76dec104fcebc991f9929ca0c6676c2e8f88fbbd8315d35449db579ab1958366088f7b230b0671e2dd7ca88f3b811978cc9296d7c4ba08d9e67fae702fbb70d18d78594791bda781382ca83f34f6d094230509d3f4d58cad9c608582763db0bfd7b0b233f80d406058ebc5d1298c1648c04050b4f2b0f))))
(br 185
(br 180
(k 6 9 0xa50dad7084804f0ba80d1ab84be5ecf413d48e9dd260b98d613d0d942784c0c4e1fe17b410048993f082889a7dbc49f47ed89247e08b29b09d391f61f353a88fb8555123352b)
(k 7 13 0x6c01ab63550d388c6c39424a927ba5d55d418d8434bec0ebc6f0348c0fb088c74b088dec0d041a8e9426256144d43a15544e14d17d85be10ca66e17b06fd2337541038f05b511378408c0c4e26c6a889a3e01937855406e062729510066e3e1f5e0936213cb83e6e3a0de3f4e10c7fa45b331ba666ef0bd8dde14d034139))
(br 165
(br 99
(k 7 12 0x8fe58105bdcb0d380d6f320c0bb82dd9c3ebb76a4f16e3ea47bdf289e5cbbd38370debc0097b934bcf94374181991ff40d79446031f270c783f79f36f70ac2341a7037afe53840d6b41815511e5e647d784cb08bced48c1f31b8370b3863cbcc8fafe50b595119fa3cac3bade5c2aad48c2cb53f4129)
(k 6 9 0x81db7b0267e00c7958633f478f606b1a0b38e500c3fa461fa3d858c8f2b14f161358e05043c3f0fdbc0326e563c01c7b08378fe52c48c8f2b006463848c2c37384467f97394155))
(k 7 12 0xaf0f66201b3cd80dee1e21b5e0136a1e282068a1456a5e61ec8c3ab1826d43db3cda08580aa1a3612555443c5fc0f811948ff86b58da923f12a551f8f3106f120918becfe5217ab7b85b9d73f2de2def820137712cfb8eb77490d01e3fe0f9248fd38709adb849556d510b2b)))))))
(br 125
(br 83
(k 8 11 0x201a18072a1485ee87260186837e70186237491fc535a473134643fb694a9a17bb9c98318f0883f8809aa85fc3dafa441b8703750312b8e63a262e00842b60d89811878a9775fc0c35ac3d868118f717b80db41a8085ee450fec4c0d37841f05efe7ee0ff02320ff6647f8193066d600401df1031f75910acfe17b89a3e1fc9a3a272a04cff4ff261fdac01b58fbac383729730268f898b802132a42f237f030dc5)
(br 91
(k 7 11 0x597326814a4611d5296d9300472030037587c314c4d4fb388c4952f76db100c01bd9cd3c9f316507c1a17bb683a97b8cc0403c47dc26df1a527cbdc0d37849f15c0c05eea9a06478bc931101370518b4988ad84d213105)
(br 67
(k 7 11 0x534ac2acea569e6dc5a042cd89225f054d630625601a2f7312b4d6924c937505ef263630a4c04178b836821846c0d356c2d14ec20340c2c13c7dc8c00e9cbcc3eec2021b210a7930365ac25e6538ea08ca0d61a371ee035ac3fc01332b7b)
(k 8 13 0x30d3fc9ebe9b023f80dc561a69ba07c8c7f06b0d453fe2c0161c3e423814f630e6fe2812087fc5399fa80f81a69cc7ea00534d5a55c49a0803016909e716329464ce161006a21fc6e9ff16006d71670ccb0978bd888008027f70e560bc0427b6916315d47fa9f0e56c60c4ea018d8dbb7016d13e6210584ddcda40fec0c07de047cd440109e278f9d38025e635a89d27f606c242044fcc0698c98069e820c4313f361498319f4f2b7b77))))
(br 180
(br 193
(br 195
(k 7 11 0x4c9f8438cb91c23f59a45a08e3ea9ea2387ed38ff827e1a9412a40f9888e4e07f84d525131ff013e72d0261fa8e5f22e0ff88f738ff827534e1c49eab2270dab81a59211ac256f13867d1e17881f270978b7b9a48fa71f7473501fa713d4c15f1d1eb1bc53e4fb9d80fd1ffeb1709eab31e0696427fa7dc34fc7f27a915)
(br 146
(k 6 10 0xb93d42f96d13e83d2094432f3210069243096e5ec34815046a348bb9e988f210e808462f30494fde9478632799798657b18cbce9c9fb52821b46d9f05249e8d3a90924f541e92115)
(br 160
(k 7 11 0xc03e100d24d613e1fe2e05e63fe467e3f884aa0a8fc2d97cb446c21e90919055d329ca33242061a0d837a605f35a22411f56d004fe08d041315088ad4921d3006220be69d047d40346eb664173d59)
(br 216
(br 131
(k 4 5 0x164e10d06db42f70347cb26a04784360127)
(k 8 13 0x271a0987f9ce215b84d641283cb705a51f0d4733a929a4bdc6d03427b7d8fc7c0c0fab9a8030f92b844f4c17b87c062a2385c0689918d8d60d565cc231684434acab8d85aab9a8096a01908aeff870bd86c2dd48aa08691b00c055c1b11df307c1086818590fab9a8089487c95c227a73204e5a12146b4062205d52be217c4742cd4a3c7dcbd40baf8ad4be55c69827e17fa91ffa4b52397ca08fa82e17b87f840fab9a82e05082a97fe127c1))
(k 7 12 0x2390c152f305a47ad11c0c44170461c05e3d47dc1b5f11521f0d8fb844bcc278b97c87c91d5c1657cda6e60888c04117f0853c084540212119902a5e62a97c82675009fc24e155842a2f7863e6179803d30bcc7fc56898fe6a1fa5ea069cc03010a23eafe01e9d489f15aa9d441e8d8a74917fe9979e8817f939c271eb165cdfe403d3023a6384447d5fc018884a05571b2f997)))))
(br 163
(br 185
(k 6 11 0x34a5c109a8bd4940fed380897ad39d6031f3510d5251f305ebc23fa3ee00f84ca0869c974dec1ae9a5c591fd730032f51fd0bd65c6c53a081b13138b93e8f02636271f7352b)
(br 189
(k 7 14 0x7f084947cc9504c5c7f410d48bd57417a97d42f58f39f115236012f30098ff1b2f902e3fa154bd5747dc3c5d0f982f54f70f9cf8873bd86c025e69f19f9065771ebd8972f51b00c04557f4ff05f22f59f1152025e617a8012f52f30f9c7984a1f317a8aa5f29fedee0f981e97987cc5c7f40797aae8fbd581304ea47f52e3a36504d94b8182f51313ae889523ac4c4eba1d84a262e175fd3e548b217d91f7352b)
(k 7 12 0x549525ea3fa20cb800e1d48a9031fd728fb8112a52e3a8204c4411970172f95d1f7e503fe18f987f4ba3ee3fad45d1f70f30427098fea3d2e3a092f62600938897a83283fe3eba6207c362e26385741317270bd4133f3478137709ea3eb3212125dc49d50f04a54e9b05bc4167544d6a3ee5e24784c279fd09f844f59f0f9352ba7)))
(br 143
(k 7 14 0x13ca17801908fb874108fb9683ba6f6027d632179fb980f98fb908992f31d0b4bc042507421e083e3ea5bc2fe1788a4d2010b83e27738090f78745fecb4ac8c17cb4dec3f730d43e1a9bdc3435c103f43e27172b470bcc5e178843d82784d205c31f33042f32317aae8129f0344c3d988f8467f4f81a267e01eca03f04944cfe4e561c2267e04c347c0d698230d99031fd15)
(br 223
(br 53
(k 7 12 0x96e4061e847d1210d0a3a21b81c9be8a7a9fe8b27e22c86b985e110f4318fb91c85ec3f1a564693773d300d13230f8142ccf8b868a7aac8467e6a5603e28acf5988d45501ab2030913046562f3f0be4473e2a03e46092c98822170a8d90574ebf45a84844ff48c02524840cdc15ac80c551e803a909233501)
(br 83
(k 5 8 0xc7f3243e020983f77f3d8fe1a483e15b6b48131b57d74c0985ee3e4f823de1)
(br 63
(k 7 10 0x283e50c11808884334424541392bf817b8fb9b8085e13804477cd7d42704c54277f023c2151c8dc233501c10fe5e12a182f323093101287c97e58d9c5e00ac60287ca7b80abf2863f8233701110d40313046027b3709d3)
(k 7 12 0x905287aa0fb8b55607caacac1587c81f0f91f708a18353fd00829479a7da7c5425dc1febb8232d013d9e82b770ad0c054dcff46d7509690fe07cee5e7ca0884cba07c8fad4bd4352ba70acba210377709e515056860a8aed48c630850c290568ff00c57457d42bd31745621c109518b))))
(br 233
(br 83
(k 6 9 0x604c5407a2099f81a0d8da2a7fd106e5ea2b010820619c34903f72208acb7636d69084d64107d2fa6108082f922ad8a93e068987c11272be1)
(br 93
(k 6 11 0x558784406b210fbd50f036db9faea8cf322204e3fa9741065a7132b777b052938ff086d590984e22ca861159411051640fae48e47d24f43d02301371169)
(br 63
(k 7 10 0x271105044d641e103eb2eca0dc441fd21044fc2106ea2232fa66d8112f5470840311510827e08cb918d82f109192e0188a8bf8ba209f8c30fe914845fa22a1b2364dcbd44442a20b444112f01f7e937212301)
(k 8 12 0xca17ce9952e6548da08ba010847f0897cb97a84fd17884d44f517aa08d2ba565485a0f160aa4be42123ebcd1ea7f2f5063d64947a7c3b1dc820f6f19f527f6cfe562a02ec64fa08d1c15490878720534a18d3365b504d15d1a497124ddec0c454415ade2a7a517a97983fa5e0023e8f28b7890451a72b0ac2b5f10f4be4694fd10c7a3ea5a34a3fc6327d43e4633dcc8f801c30b48acb5a0bc5ec8669511123))))
(br 243
(br 83
(k 6 10 0xf447e1ff4419010dc10e98543b7f008fe1a483e0ad6fb215cbb6b48a51111f4c2f50105ea3fa2a0987c09272be1)
(k 8 12 0x412d8b401a1e3ee7fd54c958ca194474c0f1a223a6e606a863dd502664ad444312eca32e9bd8b2549ba5dcc172acd4ad1c0f812ca1e34d58a8a917f82f5014901fa5a17a80b288f311788b4c6d22a02f93f57b18c3c158bcd6a52129213e22f93f57b18c3c0adaa1815130965025a544a917f83e3f717c520658c7d64631325a111658def0d241895b4808a89b86369bd9cc032e0fcebc9312b65a78b))
(br 83
(k 6 11 0x642e0304cfc1b03e1a2a7f1fe5c1f019511306842371fd10063f2f869205456dad20f80c412700c3fa600d9f75024ff4069feef89f8113d272b04fd60f97457a215a9c2b9f13f15e1)
(k 8 13 0xf348ee125625c38a7eda959785ea1a959080483cbed4349788802bf919c1e4c87cd39591809cff4ac242a4ae9c090023ee1eab0256c0b899b26a565e66cda9083d8ff02443004267e40115c79da8691dc247b3f22ec798f75a5e6019747dc45443d5580489f58467e1e9fed864e562a708d2e113f596a3044c0f8a91af881bad4505f3a66e09c543d352bd12d4820a8266a567e1e8563e20d4acd217c97f856a36a17c8ac4609a79747))))))))
(br 191
(br 168
(br 163
(k 4 5 0x2711288c3249a9582c8b9388fdd351d)
(br 165
(k 7 13 0x15ea26e94848221a96e6f5eaa14451770a2fe228bb94976329380b8fbba865866f020c3eb192c9a8028c9fe87b054d379909023270f101b8494813035e2aaa3e62a86a12116103c15d7aa8196d5d8c157ee8af4fd2b3512e5e62b27094f)
(k 7 13 0x15e069e60d404819b8ad24b10120651371113ccc2b64201ff53f40d84dd24efd4a8661ab62a12e5ee0ae1014bfc4a82b870c0af234fd1640f8cc84d39582f31584eea79843d081af1f15281ff119faed3f4247ccd4289a837d7a89c89309119275e2a6e29e4cdb08ea4a21ec982302048127b323e60ab08230d023e72b094f332d)))
(br 177
(k 8 13 0xdc560debc44fd62c4244e3dd100c0313f585a7e07a1e438fb051630faf034af9516c0c27442bcf43c37099300627eb11cfc28ee8ac5b2e81d1451ebf740d2b7ff0563e24a8492a27afcfdd1554f30f6561633e2381430265b950730332a1b3227a203604030a436667c2416f44244220474dd27ec56ebc0689f04098693eb72a56aa3e60482d231161a13620694716a0d582d2f309dd0464e11c25a61de083b84cf88e5434ad3c0bfd6e7c3e65d049c5c13761)
(k 8 12 0x4b92ec23293416cb8ba1e256044c257051b270223eee908e2e5f21091c8f115111cb61851c572fb3840d19a4bd97c88f1111c37117b51d30232e2eb082389a8ab8d818170ae2f0251031025f24e0781a120ee129f2a05fa42a8f984cbb4f957f9731832e5784eaea29506e92749440e3c1bba834025341425d355413c24e09ca8be98ae361a837b81e2a226579aab8139504c353c5c048f981a0f12a3e223094f2d2b1d)))
(br 224
(br 37
(br 143
(k 6 9 0x4b85fc8e1fcb41a565cd1cbc1948cb4040d3743d1791827a9412d01b620350556078bc277410868fea38a81502ac2232d0b5a61685a52fe01af2dda67f2f091d)
(br 193
(br 33
(k 6 8 0x3d8855e3196c06b1d782a51210f0f63f1510056c441f50541a1e1091c22f67a0be46c3fb010422217c91f74e5aa203c53622d8b73d2a57c4b47f424da87a5a5b451509)
(k 8 13 0x42275102475cc084b54411168ebf81d7fd0b42bc5d1c3d2d5b02474febe60ba224a4e36077af09088e8225a0247dc7f607fc7dfa4a951210105a1697c8d80406cfe5a8200908bb7f0088a882484da98c09208127a5a1643c862c54c256c543fabc3c225a96a5217c5cc4e5780bb848ec586227108271b008882123845ecf40d4b4040057e1c06bd81a036f4a04eb92d0d474041903abe792e6064c5d4a413ce9c2f88ac7f97884406b5ad877a70454465291d8b0999))
(br 73
(k 7 11 0xbd42f51fd2f1065417d790774af02f3e57808ca4effa169baaf3b1f2a4766f00656d454430044e1d090ca6aa4b18780222a217a544a9697cb740be4b43b2a4607425444316a57bbf7f874b6122a3e60542105e92760aa2e7ab181ea04be4411243f4c454652f09c652f08c8544b40bc8c27511b15a5e5101114ff)
(k 7 10 0xb42f751fd84b983a94848a87a1104651290901022fe2f092fe0b7747e6205c224a4e361291c133f0312d7fd115092422f088082a2f08873ed8a84cfe11430275f7144041d1529091f381))))
(br 48
(br 186
(k 7 11 0xa3629701f3fb16f1930471ff0d6a4a96097a82711233f3742f55105e224602249a41725974ff022a225cbd435511d0c42c47f52f5f820b8591fd4bd3d48625ea8eae035149725f0d24d211dba450d6b02e622da2d8816ee974245e61742b6a0a8bafee1f5e289744417572561)
(br 168
(k 6 9 0x195d90d68540aadab4cc1f82a3fa9176122e3a5492e36a7e8e48cb4d407cdba321235bf83796962762ab2620325a2888c4414114bb2808c7ce04c25a112527)
(br 177
(k 7 11 0x5b23a7a83b0923e993eda0a9bb1523fa45eb19b0e9a483fc14f8bb611fa288a23bac33611fe087e236edbe7c7f40663fa3ac23f950d0da3fa5d1bbd63230bac7c3b01bd752b22c814472eb28b3627e6204c4660f5ee974551f327)
(k 7 11 0xd131707f614111c0d413f1ec0986b98b8fe80963c4fc4da1fe998825277334c210d0b4c42d277f5109c6d27da61a1293b981693f0925fcbc04c34623a094c5ec2b9288e114f9793e35098eb986d2d0b4942b938744693c0961272de17f95))))
(br 59
(br 168
(k 6 8 0xfb8d9bc2a548b7741d9cb74110af5effa0ba7bec849eb0274fd2f33b08d4a880a42476bc2bc5c15a97fd4b9d851ad1161)
(br 177
(k 7 10 0x27a39140d8329fa621200a6e0dc65ff40496c9b0a48c268984240eb0a4d783124b08a9612f311dd682344c2123092d789818544dc621150459470da90c5bc23eecacf8aa098dc62c24f13e9fe4f114954f8feb09f982086a7c08490f238925a329aeae4c59273b)
(k 7 12 0xc23a2f08e7f60851c212d0ae8e10969fdb4d443140857315116882810bcd474c11249fd8ebd82ba38da21bfc9684a4ea204ea22217c94413e0ee968d61255c9e976512a397834ab8329e8e0df6c0c988344c92113f3019310cda72a7fa0ce54627e20d7fd138eb9858898e8177453fcc25a12ac51cc408828116125271b)))
(br 70
(k 8 13 0x2b892f6184b5fc3289964920e564929f7f91bbd23fd306425130e5644ee6228251f93889160843c86c25afea22b8495708bd8348fe8442557670943dcc04784fc5afe3a0ae8eb21112b3e34ac925cc0fa49adc2fe5e099b4131528a3851d4465b510c967c3412899649c0fe7d940a623d954117af4c45e9d106e8f916ed59c1b9e879558524543281f83c48c9c14440a21fa724a655dac8374f74901)
(k 8 12 0x92f67f03957473989c4512445fd441547cc44e119321f411fce72a7e09dec0573171d164497f015ccbc2091c436208a5dd1510bc11510975bb1476f1930225e41102c61f709c662246228bb27115116326089ec277581474ff02225e3d47544b11623fa97af09cbd51d5c06a64b1930149cfc13a38745d846c1115c223a2101ba7f889782f31f30253c748c0b8e85e64302f5e973fb21610ecad450247495115101)))))
(br 81
(br 246
(br 185
(k 7 13 0x2b8be40c3a2c9783a25c9d623155524bc1d04f4ae289c9427e12fd34d02557510be4420fb9d27f6ae060883e6d3154fed5c75ec068995504948eb984612477996105d5c4c0b86a79c2c52497958c20cc330fa697a482f97308269715ab92806099bf4339739b11b)
(br 165
(k 7 11 0x5513c4f6f03faaf1e3ee23d5c222fdd0170163e7e53c3faa83512954a55c9fba563567cc110483f116aaa8f98aa090ac3d3c8c5787ee57b7b91fe46de2aa024ab2e231f303fb078fdd5774978f5575112a0bcca48cfc00c7d440201f0c7811a3d43ebc12eeab8265613c3c29092f31761)
(k 8 12 0x44384465cbc5702db78d089f1f14ff552b93cbcac0d888ac07f2f51f7e90305ea8a2b0dc4404840095802974915a7f62b5bc64c0de086e02334ff112f230071e1702206ba0fec0c1acc63fa3ee2f31590c5ad48add27f60242c201a426205c0406aabf9585e01f31f723d121037632f081632f30ae5e6611f7006c76a4352042aafe2f2b49002428a3f83723010be40bd4bd3fc8c70878ae938249b84dec4b9380a6e027f031151)))
(br 257
(br 185
(br 186
(k 6 10 0x1ac5690a5ec40f8aa5e920bd88092aa49aa0f92dd8b78c9886358b762aa183a23f1fd0845f2f029fe00187cd88947f42f97af2c409ea88494bd4172b57)
(k 7 13 0x745f0217a782be5c2f55751030e8060cc111f3812b8669e4a0183e4fc25e28813f0aa93caf096555c0c08aa8e831233542ff9fb81ff279f355e118aaa925e7f69a15d442f90aea3a62a90442573fb0313caed3027e1553fb1d7b041551ec12ae3a06e6219a4d897b980d4f09f4f95249781fd8aa8b1174f16a6aa157312b))
(br 165
(k 6 11 0x3188c5f0217a80fb8fdc44bd4564f99aa20eda64fec8dbc4110fc8c1f12b1f35508c05c7cc8c55bb852123e2569e23f54a9550a4aa1fdad4af74115157)
(k 8 12 0xaab6112f0248f893cd54174f2f0045d490882c8788490ed55cac08aa93c1895aba0895011554ff1b0440d740309ee561101210aac64983f014f2b18d240975604aa93112f230bc3155ab8c657011aa6301a9fe1f2aa931755cac574fad457ab042aac62a95221575a809c3ab1558cec00846de2420d554bcad2449846ad01214510cee04c8d8c6313ec5e24300d8d3fe2c00d7786920089f85540fdc7d8aaa0509f864c13ae92e7e21571151)))
(br 165
(k 8 15 0x2b28861a7d0434534bc833e6471fe1f71ec560fec8332461274684e197471cc6ed7a890400d797a81f1dd2b4f3551458615544e499045545525e64bd1c090bc56aa2e3e618ce1119c2260043c7dfdc09f0aa85500424a49751993f006a20100f863c77052ef3207825fdce15517610ee223b8480dc7aea8449404f578413b155570571e11e3e6227c115cc247158691e2b0567e46025780f3fb6103c8c0f0283f40f5881654350d2b174f)
(br 185
(k 7 11 0x5c34920ae4a364e043c1068fb817af1083faae7f63606a8427d88b9587215ce42f622b92a898812b5544210490ce11138504fed342f915c573f7510be45751d307ee4217a84a7eeae70a09fdbd8ae142099fe878bd78846c0c588d8173112458b78aaa4caf571b7504b1ee592fb06c173109e664a0ab864fc230d5525344f248a233b1732f)
(k 8 10 0x221556c70cb8897801570032e4a9f85cbcac3f8186c5b2f410c13f5d00c1b888090802498029e564980faab1a7fa4812ea8153fc44bc8c018060217570c43fb035d1742e2d83fe9fde9a28180fd2f30d4ac86248034fb4515297035b3fb012161063232f0c37f4fd2107f00b19780f8d0069fb7243521424f731210d4bcac57abec9fa012145000a7f919388ad90165c0c1fe5c3e071e0dd5e24be981908468b38554e1932f1151)))))
(br 70
(br 246
(br 168
(k 8 12 0x4a88a3c078918b22e17b8c6a7153f417a88c7cc0eb783c410b7d49b9c88f57b74ac4ac785cbd409e2bba769515526575109caea4126fc4116f19305a3ddd15a781d0f10ac232a0f6bcec7cc8d3dc1861f293d61ca85bc2bd549e212ef8dfc235205aff61a250de392d1c2252d9ff0b4f5343d4902f5e12711230d63f042a83c47415b78de42952d0cc6f1e0856c0c0310806118ab78156f0748c3c46d128bac81e221111ff)
(br 177
(br 193
(k 7 12 0x168312d2f316c4916f4c6224e087d78c615e76e91fd125156c8409884341382827052d8359caa06d78cc89f5578296d3223d241a7eba6069522149c12b0df3e271ac6e626986e18e7bd7885f91fdbb493d)
(k 8 14 0x23c5607f43ff4e0fe87eb797603188551949a9093526f01e3d2034f3041e24fd60c6bc45211fcbc771e8c3490f05a620d8107a1a494d138630f36d0d3ce2c2b3f8575e174a21faf4f304d0d6b0461bc2de2aa16859471fd00d142ca48344e572611e7d42f04cac8c18b5bfa7e885e194b4b60293eca9e716551a64c034acb48e9e7e2398c4227a4c4e562388ec65b1084a86b4c7fc14f0461b3256ce1fdbc465b13d1d0c0f8b483bc2188310dd16b551f3))
(br 195
(k 6 9 0xb8788c52d08655c5042aa1aa2fe2489ca22489c14155d433d21a84a272b8a11855233f0d1d1944a3f8ff2b8a2da483f350d05c170f1272f)
(br 141
(k 6 9 0x8f118e18f61168e847ab984463a0896ca8422d2f062493b228610f219684e172c25725031151)
(k 8 12 0x5715c492e49484572f9030062212ab8e8271108c2211aca397855e90472f93131423aaa4f4979821743f4a11c85a7f5af162e898a88218f997ca870abc49d4407bfa8672a3a09c5cc5eb0c47cbf4d3409a3e377ff2c85a2ba39fd88fa6a208aa234544c484239888e11d5dfcf74fec12908be44708a8e98180b91c5117ae98fe8551f708eeab8ebd830abec594fd210728eae15c949d4405f74691fd571d73)))))
(br 168
(k 7 10 0x226f0c11f7212f505c5e2d04484ac1115db6112b1d0225e05cbc8f0bab958b7741b8885c03f5bc45498d39584484111d0563e619cad3cb48c0dc8c44252f18c0882822ca863753fa869e7160bd4bc53d490952391253dd3cd54550aa1f25b2112b8223260e844172b5751)
(br 195
(k 7 11 0x2e9ee7f36085a0d0b714127541f2aaa2fe034ee9e4a85d1eae06844feaa3a3f8b6e9490d435d30d03f3e7f0bbb938cfa78479f249aca811c10bba2088f878939783497db15dc59164fd9c511f823511f8a72d9f4ff0f9c580fe8a4aa8098b8f98bba20287417473f4f0825e37c79421d3f5731)
(br 141
(k 5 6 0x822d950445a5e208e803110869ff1608aa821115751)
(k 8 13 0x18744f027112f51651c7ccbc4705ba257022aa051293a88915511d0c28ab888183f7551d059632f10427ee0453e7025fb9fb98b3322aa18c150cbc0949d442397c822a2062a8e8e33182862d22b93c94bf4d3447094927f62b857471fd00b9b90e88fcaeff223e9a8842632d8ee212ba38473108efe7ba7f611c84472f911c22a3a6062a851dd36c223faae3af615c4ea21dc238feb3ab8e8167753c7d4861653da44f252f73)))))
(br 193
(br 168
(k 6 10 0x111582a1710f485608ab8b41ac784477740066e274fdb92ec03376f006b200cdcbdc3f42d31a9009291d04ff27e87ed48a8221f21af)
(k 7 13 0x4928142d5103ef6169cd44dd2e8d98827170c5a4313a44e1bc51f13e95731884b8a3a8755f75bb984948e8570fec87a4472f907e5e6210be41d2f3d308eae213fb7b044973f11c5c6c0c0c79c8f492f90c40752108562e1880ea6bc2e8d86d1f8a882612054918854da848841daf037fd00654989b83a2d1fd1251454a4959f98122b07c3ce134d58125b262715))
(br 195
(k 7 11 0x1f4924c3415455930d151312497239267c8f23cb4b9490105d1635aa8d649931500d990b8f983eae3a6a6293e1a06bc1134f868a808e7e21fa0ab7cf81217130d1d06ab22a4a99f73fd7385a1daf09014f054171d0e113150ba38515d1127)
(br 189
(k 8 14 0x309701af1cc451b0ae8b78a7b5179d48450f5595e1ed580a85c7cf43d1c01e89a36aaf17c8895208744fec112f92c44fd8fed1c540f67a8be5cebd55bc4110bc18e8908ab933d6f05f2088290c04e941fa361798ae8b7888e11a704e231f7820be44400d3a3fcbcc68da94e8ff2f3212e4020893803010a9897d4a7f80910abc549704f041500b7969823a09dcc2715009d8f981903e93a63fb31039473113b98115d0be65c6c05c7423ba374fec172f3a90157)
(k 8 11 0x5e1d06256978d804188d80604011f30053f740889fade020b5748a364223cde17d4a7f87695378f9813fea4ecbcd3c0e878b041f3279d83d9f27b797c92a04c5f049f137880ab505cb53fea6bc542b8e8b25e17ca82f90307c75ec2783fa95571d7315b6225ebc01d8b78c98379fd8bebc01b797ca7f85e7fb4bab8d9c268837af6f19305f260d78fea7f82f6f1d23f13d7e08f98069d6445a5e214f1547)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0xa0001300000400000000000000000000000000, 0x2042432016490012000000000000000000000000) :=
  (br 114
(br 95
(br 91
(br 103
(k 7 11 0xdc29af85c0c537100f153f9298085f60fb7481ee01eedeb3bd213adeb167ea82d50cc6f51fa9fc93c5407b7a85e5fb07eb81f162fb672d18e3f9210a696be207eea421d7a41f67ea12c7cf548c0becbccfe4a621150c717212790ea6107174a1165e23f0b75134145)
(k 8 11 0x234043dc065f9004298781a68023d298a7b66a8224e36cbecf4db53230fd453db410042ac8cbecf4ab1900d8aa6fee960fd75d56410ab453f51503dc9f55a28265bb603d4c07be2d580121085061c29b88a6022d194265345db614f914c712d006822fc8cdfe16a08c89601eb9e8514f87ef6ccea68a9e2986755b88528ed7c3f75fa8d010b04c30e381fbc72b05e74f4a614c273a1e8a1fa80219c4e749c0095a74f403dcbc76c1533eb83eca30a8ac137fbd50f2d8b))
(br 154
(k 8 16 0x41178f40f0b4f4170ec0bd787ee9c3d2d3fd31c82638b9788820bbfea3e6fd9d3cc13b38193b639785a7a3e71641847a741d789b4d26d7cc58dab09cb64cc7104b43f916df83d0aa67642096b28eea6ce1de722220a88ca5a1ecfe6fc63a08061fc87b9e978d5a582202e8a561168a986c8880938ba4d8067105d153d4451ffd51ba083a03de9c46027ac210474d512cf45e6a8f45e9f6461e8152d2f3f905ece455379)
(br 70
(br 182
(k 7 13 0xd171018cf86a649956973a07d8014f752d38e3a21444f03750f47dc3eba8f34a5f07d87e8823dc33b02f6755a58ce5379391d13412c74e4dc1da7b8e49d17e8b89f4b44b14a37a7013891e6c8e9747545b88534103d11d4ba3c92cc20625b887a02760a6965d009b89ce42c5f8f34a2ad2ce5d4a59319cf21e40cf71c8b084daea4d90e0fdc59087b836c58fd8db7e79a59d45)
(k 8 13 0x17dc5d0b138719f109d342a018071e71531ec274d5fb4100abc85818268a4213e823a5e2ac0c55a98e9e81d8ffd2d0e93bf0152597e9d83081858cd58885ee02c3f476be02c769ee2a42ce76413e79e74226c85805f2ec9c9b8764e08bde5ee14c2c3d71d93f010168a209d802099c9382aefdcbe1ee2fd10763a0be261eb3a5d0b07f34a0204bd90b111b34a0f1d009c9b871d907e2325ee133f2d))
(k 7 12 0x2f858961d9fb8a7c190168ba70f71c5d147785d144d09ee79035f3b006ca05e740a8593849af85b385a45045a51fb3f14b66761e5602e3d426b38af3b5d8fd0324fd6fb17d3dc4d39a92f01627d928c967f213b2888494d05fe7a9231b437dd485d7c5f51ee9764558f71752db233f90be06ca168c717454f3dbf01))))
(br 103
(k 8 14 0x71c91c43ec0bbe9c634714f8e23f9335f1f4e21227ee21f61c6d47f267c61d8371197c3953178d0ec415a8fe78c1e8f987a5f6a66608efc150942abe538dab1d02637a87b87ed0c13ab019cc34a7633f78f62f921343830d53383ec570b178d22c45b3a79b340f77b430ecfe6661982e026b9c67ea45eea18783b331fc83d33219184ead7c338b8be19dd45ccc18a32ea8756a68a00fdda8718320cec011fbd9c933e349)
(br 111
(k 7 11 0x9987bf35d0ecc04e7d0d4c14eae61511990e2b83fd3eea86a60aea6861e2229804f550ecc8d21a9a28234b0cc27c8c89d0f55321229f20f8d21a988d5827404677f665fa36ac59918461605ee9f24667194304f12585f46346603e36ac258ab4bd52343539b)
(br 101
(k 7 14 0x3dc532794e07bb0bdb387d80063ee422d4fa70172d4f3ff00321a70845427f789e2e82c28603c9607a7ca1d599e199e817456789f23d337b038b7ab6f257d4de0b1049a13191e83f939d24c52e48ec263207b8175f5a50f0931721279ea2a1c18f604d71d9333d49)
(k 8 12 0x15206424f9185715e9d9c1868d3e422f230b19e3716626599fa29c42c5e09f20fb8dc3072a91fc497b827cd48ff26cc1b27f5d7c0d04184bed560782cfd443a7c8132f793d5230072600e9dbc2fc985b39aa5f0bde1c030ccb4039fd705ee9f29301e9f293d52cdfdead046445956960440d84018791c968bd5230a29a37a87857c700d861c27dbd42c5e08fa6ea59878197e88a1571f6eac317198e201bf90eaea3aa8213c57dc5f987675343)))))
(br 111
(br 110
(br 162
(k 8 12 0x1aef6f210b1810e3c8b0d4c873d84cb3a1c858c559e70d4c5c57768abc399015ead7df444dea878e18b948c60cb0eac153da98635ff032f2a71ea29ed8c6532900cd487b842bef209f0e42c77e21cf6f230e649ec63c95679c31c6454e34040851efc210f15594c139e2761c63c38fa8d1871da76ebbd81f0e1eb7e790422690e9e37f61e201f29e30e5ee31d4c0fcbf4ec3b3963c389a0f71971911f)
(br 138
(k 7 10 0xc62909187131f3b5d0a629122263e765e6781ee3e0f83eae059129ee2ad4c3d73d1c29ab85efa2ba8829c88994853c88984f7eb5d2b8f9d8f61d94813565a7248b3dc04c887884d14a1d8c4d48a9d283b0f714cbf4a0f1c301)
(k 8 12 0x21d8c39f7887e9c30769ea7e31a10f3246534d948194f50390f73f16f1f087216302f70103c139f22a68a31b3c0585bdeed232e8f2f71a31c24610f21d7415e1dd457072c7bfd70f77b1f19c671f10ce76c23183bed1fbf024235f8af87335652e20439e1ea3b2ad1a559680ff53cf06c2d0f71f39043aee8a885c02f323e67214c3fc2d993b2901b0ff3bc84e40293f1d38d7501f7e1ee913b1f7d0291909042a229630efcf91534513)))
(br 125
(br 154
(k 6 10 0x30d7948e8bc05d86cc1f51f5d07c2d291f9831d4b0a7cbb463b08bdbfc6417ab80129615302fb195d03d562fd9c448795c6ff2f5d2fbb318ece5d01ebb56be5379)
(br 162
(k 8 13 0x218869a148a679435f00fb307ba1837f3a1a6afad48b35707c30e7c7d5f445707f4444af99bd5254e98788a50bfd2f440fe898a1e3a63675c7e227c3dc7c3f6bf57c2c1bf650c2ff4db20203c4bf4d76714a1af8532914cf2862e8a10ea4db0b09a8624417b605c7a8f8c8d325b18530ea60783e5f6f2760f89f214a7a19aa13d0ca42bc884b53c887c817cab9789dc9f2a20961f3862e12cae5287a2a614f540b97ead74cef21de1e2021d247b607c88f7e523e29d5c23c7179d8d)
(br 146
(k 7 11 0x8c2d2c892f0962241ea52a73f144e42f3c053a25a16539f81fd153a963e743c853098f9197e99ece19cbf405cfc0b39168f8df8176f113da110b61291d0f2530f507c4ef69197a8e708c3c2c2fdfbca18536d3901)
(k 7 12 0x12c03c7c86179e0534e036528603e4a47c3d4b313cc7c5c2d5c558b8af0e67f78ed2b9480f2bed8a47c2e740f9125f616022523ede29ca4467e3a0b85a520641f29d065e5d51a6881fe916f0a72fb5d793b1f1e45e86fa0a6a31a01e3b662d2cc325351290ed15ca42ecf3c231e5f407b91a58796705bce521e4e4792d230b4345))))
(br 95
(br 143
(k 4 5 0x1f018862986f01190345)
(br 183
(k 7 12 0x19c22b144cbf114ac22fee8603913bf11026ab67108a6510988cfcbd84211030e8a1a982e010b04cb76c01a7cde68611a030b1f05a223fba189df88d53ab2904edf968cc4d9d7c422f788a123989d3b8a0e9ce22062a0be1ea04746354d3a2193e2fc0487a6be4f8b8593e02d0b6f314d3e50d144c030f6220b012723)
(k 8 15 0xb8190e229489819e8c881d1f9f55a9817df99b9809e9cb59c0b42c442d0f8981c96ae8049efe8e6453088257e0a426ac388165a520a642064602c22062a8602a12a600c8fd41f1a3e131129bf33816afd8880b2909ab3f30ac11d54e8bf4dea0cc5e32e4690c4eac578889d05ed9eebc4ab05e6112343d3534f90b42d2f302c4e5614c3e487bf210a5006ccec2733bf05387e809389fa7530f9119961)))
(br 85
(br 155
(k 6 12 0x390da7202058a71a39d2c4b5112c54e485c4a1830ad512161e1d87616321d8654c040c0550c0c1ee3f51a1e2024e0ecae1615c2ca43943264b44c04f5533665994815755333)
(k 7 12 0x3b42f15723427c6c4967da19abeb819c68788c2aa607831375ab9a741bad5cc0cf6b7a76cc299f999c03c8cdc1d944dc4fb413570b2910d32086bef29e1121f1a079489a5f43531b66d91a52ea1ff813d632a6663c843d3d54c83f18d0b50d3202e9fa799f8c690f56cc02e173a1fe76864ae09016cf70f702d3c50f9ca45700b17ec4879f88297509531345))
(br 155
(br 75
(k 7 9 0xfa1ca70674ec2a62b8ae5fa2995e7d17d7b47d84a4012cca6664c85fbae3da98f8fa816e49487b894f900b2b2957430c33207d761c19bda241fedd703b04c2e9c7c1d4647d84099cc1523c68ff685616d182b33619929bf)
(k 7 11 0x87430521e20a81f030f14fa18291fbf10c42c93bc7c148f984bf2fcec3c40c28ba43d46e26163210c43d703bbf0b293703d8788feb83209df9499b98892ff878a443723096eef606f575992f1132c2ee5200c03a718606a233d11840615d444c2c3e4290553e40194aba1a980a4b42cbc1497974ccfa218660f11f030a61fa3b0ae1fa07facec3c43b330127))
(k 7 9 0x4d0857c471a6be431217b9340f15f011bc2127d98a40ff4fa98b8750f72312a66600b0f70ff02f9d0c0b3c9ce86be148534e21b7c91a4c9490cbf40ec382bde7685312177f660740b43895313))))))
(br 123
(br 91
(k 8 13 0xae7f233eb826c523f189d1315c9d470329033650647a52ae32473121702d3a268f560a8b52f5279941523e48193a35d042c4c3c2088207d39f8e42c3a53e451d70a3ae2e08393d23616ae39c2b8bd4a53e441d70b450bdf41cd04721608c1e1617bc809b817ea464f25e66134be8215c8e1617e7e6aad55cbcc57a3410f01f2a7241f1a3917a08be163230f2403f0fa63407eba4cd7a55f79039b)
(br 103
(br 98
(k 6 11 0x6e16056340c8703d0f226b8ba31870f76b0ec1046419151872e15c93b05634710a83edac0c03c46471c92ac54eccd242097eba1e01f67e21f5625c0f2f92fd00fb3f10f5d2fb9b)
(k 7 12 0x55668a262717cd5355bd7a46235d87922a0622d56460544d14b32fcd8710f73d87ecbed62e1ac741ac3dc3272164517d564d9144db59caffc7a8bf1fa0f6a90971ea0fdd4ccb5ec8932e55cddf8d6355ac8c49187260ec9c7edaf2445249fc819d7fa40e6e3404c505eac62d583d145f8fd83bb50cf53b3929238cec0f7ab0834e8b07732ba0118e838b2f9b5f33))
(br 99
(k 8 12 0x337187a520f4331929ab00c3713c5867293305e2664f864139d43352020c99949267502999750bb222977191fab1133c0207cec009e99e3b008caf8187a370087a0c9f89d87eccd241b2327245031f8ab5ff8f506557b60091633809161fe1f79e07f8451317116dff9e55994abdb03fb55724d94ab99a901fb0b8bcf012935c3bc39224887b573f50fd49eb87c873c917b8011991ab1f6b)
(br 101
(br 110
(k 7 9 0xf600d94261f21144c5c55edaa56a21cce7bbf4f03d940407fa388a03ff453d427114fc7ccc7010f908e7e08e7e3e7aa2287f83fdc70167cf21cf6032caf64887d581fb0f70f61ee1ec3dcbe57fc873fd03dc7a14806f6ee8e28ddc0f71fb0f0f91f)
(k 7 11 0xcf0b33c66ce1385c4f8c8829d39cf19df97e066d47a03cec0b3917009481e07867147c3d0f57f43d0a43f94ceac09a3b3c660985f5830fd9480b0fb2cc5fa6129670f03b17099481e774399d5a28078e785804009e8ec29c1f60220e787c3e57c0c0a82a821e19f65ca1f3d3349))
(br 110
(k 8 11 0x208f7e5214b7a88e013be34308791ca59dc402cbdc3ec00667640fd80a78291fbcf0f70dff9e01a54519e720fbe82a11efca404f55f74f18d0f71719cdfe03d457573d144c37f8ece4a533c7dd0e2fa881e203d73e942c049c52cd81f5f70f914b361487ce483ea0f0f10a7a90c21ec98d0118e039ece224a31a105947eac1f105ea7e07a9ca383e07c3e54abee3fe67ea986511481e3e760227a0bd43e67e43d4a71562ac7991f101f31acfa518455f299f5e13e344fa92f5150f01bf03)
(br 125
(k 6 11 0x2cfc739e051d7290b4ea2839ae8fbe877ce84f8e3a0a9c2c0fdf49ce781e20f31e7404dc5f8760bc919146ba1757c2ccf410f001c767041bfcfd522ca6740c019043c031933)
(br 120
(k 7 10 0x1567ea990f15d478c730c2e345f0da171a1e2021c4f4760725f8a9e89fd90b291567a192ac1e21e3f1a4f87b160798f9ece146343f56be060082272378a8013d1d87ed94710097e22007ac5f20f3b1f33)
(k 7 11 0xcccfb311c7e07c8cfae9923d39480b84e36ceac0a80823df948056dff4f7e056ce2c2f3c4cbf32998780ec0c545585aec68c2bf0bb7e890f03b0b37388e40eeea331a07563e54872294641e2fc54f40c4f1a021449c09d463496020f52ce441b7f8e6de27153311))))))))
(br 120
(br 154
(br 103
(k 6 10 0x4397f58821e07b87f22f15fb38fd906338fd82fc9d87eed42fcb388f7e03e0c3ec68a39d82a671fbd9c9e305d193bf24ec0657d4ec3dafa808e43ec04d5851d919151f)
(k 7 12 0x4d770e51c4de5d90047cf78c3d0bcdc169e8080cec8fe4a4ca5583ec558c8a8f85a21d52a32919071ab1f73004f724ec0064dbce63d1fb090968e55a1c13d601e23e5f948f5b98027a1685a15610f004721790417f5b98f41e762fc2f18772918e53f107b81ee73871f0be6fbc0f003520bf6dbc823200794f765343d1fb63))
(br 162
(br 98
(k 7 12 0x15612323d1c5e474855e6343cafc81e558485d519065c2fb078abc8c8558c848e203c670c15a330ce282f3921ec0cf283efa429c3c6455e634ec03e43f8c7103ec320f73f16303ec9f0f901f61f5612be0487d418d1edfa20bdd8c3d6fc04b7d8d90bddbce43eeac6f38bc8048cb7d91a19750f16b)
(k 7 12 0x3d996b630ecbe6b090d983054f6d6f31a1e47c4648c9d8c638dec1eefc3d8e447b30d4a1c8a45dbf0f630de8a379d8a42465ac6493f8c19092440f6103d3dc3642491a52ff0c346de8a1f61ef8c3d0f7321ec98f981e2489bcd3d4219f1610de8a2454a1ebbfa1794a1ea45dfb8b63bf5f1e63404e3032ab07caf8013908b193fd0f16b09cf))
(k 7 11 0x77447a8d13ba20e8f545d23e07e83d1d3b2d1741d8e8de5283ed1bb33a224ed74b41d01963878f784f70f13b5d1f00f1ef09cf0b05e87d914ba6be12ecf4a1e417f90b1d2dfb6a345f31cc76d0fd0169ee07de5befbc2347e8bd405bd816528da5046bfa2f5025c78e3e2268540b23ebd90f101)))
(br 116
(br 95
(br 154
(k 8 15 0x2983a7a03c52ebe0b445ec0bc8bd65fe122294c4f8a0a84441054b48abe607bb142d1fc1c684b8997cb4323d23416bfea3e6fc3ecc1f87b166d3cc17f780f1275f3d82425cb49f147ce2c0a878eaa62702a3f52f30742a1e0a874ae0c064743dc7d8301bd8168097f8012de509611ce261687c66443472f95633a98b42fa98f5142420a98724f8a0449c8d3d2085e2ceab7b4b0ec67004778b33f79fe87a00d482dd541bf04115451393)
(br 168
(k 7 9 0xfd81ee917113bd22747eea41fb0757beb0f10b3703b3d0ee6c8a9a244ec1d4bfc2c3c4078dfa2af81ea459ed26be03c534c7097f14629671748b4d03c64efc3dac0c48b5b3dc27ac885187e969c9f88d9759d876489cb591ae707e2f66d750b0f127)
(br 175
(k 6 9 0x20d14e21f876fa0190b838d0e9a50b29e0d0d144c3f05f94f7133b012a213dcec7410d2d27df3a19fbdf4e49c9d013411d076561d84f45741325ce85804e8c2c446f1d3937)
(k 7 11 0x1b98a14a1e1ea0f43d59c22af91ead340c07ec2cdc26b583b712fab089a6b91031c4359c938dc0f17798e2ea17e416d878baaf8245fd4edc40676d1c3c5ac0fa47c2e9b82ad1ced343883c4ed7c3b3f8dbab476b0308a26270163a6f1a1ad5605c584801eb32ff2d6067a522ad04454f0fd4a6278b4351))))
(br 99
(br 110
(k 6 9 0x6228079e0533f191271578e07bc9818087d8169c8be024e09ba80fcb695851726523889139244049c136af1cab93031f)
(k 7 11 0x86ae53458ce004cd841f02a66be7172602f3c5f17c7f29301030aebe3f91de4ccd14613247c330cc7c2b83e54d0dd43304f923e19ddd0e4c1d57d0c10dd54c4c12cf526752ff3345ab09c1161fa930f1031cf485313518a7ca3085da920878bb9984331c1eb9e261d54c7aa303c5f531ebb99a28665381399370b0cc459faa4d04499b85878f40eddccc33a18a4cf0fb39272d83))
(k 7 10 0x20f03b41008781836859c86d1b63c42f3c020825f06660bea1e823b0ee0c0f41af83254b782f0f29a0a681a18450021f61f6b0f00c01a2d582d4d00b0fb0796a7cc1800c7d1ddc0087db380301149563e1ed6f60ef8f10b4e9b8cc4d6287b1962c180b130f4543e3)))
(k 7 11 0x2087802c7d041496ce852026e0082f3a1497d4c458b878185e01edfe2fd51ba099b185f1b80805c3ecbfd2071a2e8baae1568edfe1b8ea08a65e66f23380c011c421010f818780fb0a5e92999ca201038d93796b))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0xa0000300000440000000000000000000000000, 0x2042433016490012000000000000000000000000) :=
  (br 167
(br 138
(br 155
(k 6 10 0x24c31b798bec534e24d9434d2d9b08d29304bebe595dbce9c06e5996d2c23ea194045702c650f1198d0ae4a535614b1ac6cb11a03da214196563698b)
(br 165
(k 7 12 0x16861059d81a0cb4878818b3173b43c404090d2ce1bcf5de69c6fbcc5876bcd29dafe3cb4df9c82d0b22ce4131165aca7ea21d841a40ccb3941034d25f7e1785acadf8b5f31165e5f6c61a4fc34859b8623b1a43c40ce30f33e63e28b1dad37e730602595962ccbe7f01edab)
(k 7 13 0x48792f0481f539126ce17dbcd2b79d381a16e01cba51a4bf68221033962fc997d38a567178d2823e37e00d581adf32809b72fc378565698b02a7e18e161e26e025fc25518becf616722ac64329f98a365d58b01796655991662ce428bf67283144130b374123c1e21886f1ba22084aa201392122c520ca6316d22509632d)))
(br 146
(br 82
(k 7 12 0x3c56e3f45074ab290036ed38a1f85a1e20100c028aca041cf791d0741d693111404e4318245a856706fbefd7790d2123e2318b71c69f691b965bb4c587796c186fb79490cd2f10f7826654163bf196df63b5d57c25c5ab0b)
(k 7 13 0x9363bf0b06965638b1c80f16503eb4e24d8efc2c22b2926171639d506563088182e391d0e6149324c49e7fa95bce9d8e24e94499bce969c63c7670c78e18da4e4b7499a44a49b1d2df812688bc6909638b0be715631d7d9c9db16e61a71c69630b355e79a42c62e38e405142ff3f441fe7c58e5cf0821fa46723a1c854020948c93410948469090b2d79))
(br 134
(k 6 10 0xf24a723f0c63a7698e18e96fc942c2d1945466a08e82f92df81fe78789965aea31b2858c8410b1360edd43ecedbf0bcf7945)
(k 7 15 0x8632fe8320ca7e90b4ad14f11e4ee6c3a3b51a2e0431abf7901450305c2dc5dc5e41a689160f10b87636e22ac64174bc5e2c28d10f1388193c8788668c9e43c4e27eabfa344f32e014f117d4ec0d2821e2321377ed2f23a2ac650a220789bc2e278b9d8a00b28c98b0a2cc17c58d26da5e5140dfc01e2d22234bc818656917cc4a5a2b8725a1e484ae0e4afd6be6c90b498531))))
(br 162
(br 125
(br 135
(k 5 6 0xbecf9e12868df671e4826f86d9d7c674743)
(br 143
(k 6 12 0xc623d84ed674301fc8cbc38a1a087adf821bacb9c472ce3b506ac6421ef82fde8d592a981080b28d234d78fc9321f6cb8d210809cc287fd50b98a2f2b8087f8d430bf62f8b6979)
(k 8 11 0x7f267930a42cfb4a59c628cd5928521700b181cf6e785fed01790f306338bd8da479208c72f3673b4a40f53c88b51857f920c0594f68f89ce39fb75d7ced37c2fb354a7b48d1c26f6829ed193c875d16b90a3c9faafe802cd05afa8f285dde769430032605f31b563394928018d0681ffaf883985238b2f633481c8ed396941e704a9f2930eb2e39ed1929a194617df86af6c581e2711719c063429a788d52f7ed431076e19106454f18b69797f)))
(br 160
(br 135
(k 3 4 0x329bebe860d)
(br 146
(k 7 10 0x4aeda53b51c5285a7c5c7b11612ca250163229525570bda11fb45ca429acc95da492cd7c6694e280865630cac6ff25f1beed0b3b615121747297150c4fbc8c73a248e77983c903cee84a48ce79833f901e306ca318f209230df1d5f922d8d3e417dd7e506f209d7b769)
(k 7 11 0x639d18de4365a45ab4bca760d579218da594830a22243631664b56a6128ed152906817dbc8a8477939690de3a25d06145c3c8ab1d9a324bf2e628b8788aede036e12bb46f76b7c5c531bdda2e521bd2c2bbc9bc658521010cade11f7c1925631bc257697bd5a19ae0cf0ef23a42861877947694f)))
(br 90
(k 7 10 0xfeed2485bcb16c945c3d2ac44739288e93ae24a780f119048945ca41381e32e1c9bf6894655b0c74767719160fb090d7a5bf7949cf09d63250325f5b6543076194dc9e8e9205f686c225c9c3fc22d04259c445f504abea1e2768e3ed61bf39c250f8afc3c4138b93d859c33c5cbec75d7791d69)
(br 111
(k 7 11 0x8421270cf3b33c2c14d3d5e36ac27d9e142bc28ed0b673b6ac64a6768388c8b94635e6dc748516eb37b8d09f6c206866350c4fb034320b0b37b2fb6b93c7e80593c48341cdbb146636ac44470273c112167e636558a868a629a38a6795f435b)
(k 8 11 0x690ced3c61a49fb6dced558899608b4b18d231490d23149034d23138c1a10f8f7ccacb5bc9c7086ca0863c83be20832ca1edbb4916df0b8cad20273eac7b679a239df07939cfed0d10b1918ce5a6dc74558a51a024308b65636911116123a8ea8e8621b3f7ccfcb5b07b0be31ec0c8482327da52024df61605afb1404117ae47933cf688b850171652139e17e78c0cf69e51612184f28bb763694937)))))
(br 182
(br 125
(br 146
(k 7 12 0x1cc8c05d44b05ba7dbc97829a7dbc8ee688575013909d45ef11f3b9a218259da52f80d988a42f48f39a0f34a5e62301c516f7e673c8296907ec278a9f22add75c4365bb47921879c50c90d3e421baebd78afa8ab30ba82f52385294136fb08543df7518a529f7a21e7341d1f739d303901bf095da5222a1d985ea17aa28ed2921e88821d394b0b)
(k 7 12 0x1d49d715998a1a62c2bf81a218e567beb60788962f0fb85e8e3b778ed23013913a520f36e29771e58f74319e4bc3c97a390a56454f105356794b71214a212ed84bcd65b7ce46d908bf156ef49d2742c14edc76a0874642dd44ef79beed0bb313))
(br 160
(br 135
(k 6 10 0x73b387e65fe108997c5283c5df140b42d04a3dd42cac0d21abc5621151bc6c942f92f85f272b3df)
(k 8 12 0xdf37c4f05286a64a0954d8c3486c182a1b008688d805a61404b48688d7159efdbbf862816cec6567783f616820842c53318f36f4a2dc213f10b6f078928f62f3316ac1fbb7ed3bc1687de9411f38fd85845cea0b180b5f500774011f5b76910c72b3df3702bbd85e787f630d19c9f09072fe864f8688659d28299d14c52f6ae0a5d429b3ab318579d27caedc2c94b33d8bcd561cdb874e9baaccf608652ae5e6ab0f3ae7b0328e5729b70bed2dc72b3df13))
(br 135
(k 7 9 0x8f9d42847cea1e8858b77939370833a9f08d779d4f88f2fbd8318aee17cb3b3c3397cc69be59ba8d00a90bc9be7816058a6f2cb274fc2810c6b3ce4679c8ab150f119015755343bd25)
(k 8 11 0xa577274424697bc84e7101e24f7a6594c43ab0e4a674941e776746e0549d9f7ad25e90a69971c439bd17a4ed3060e49c7497c28d2df9d370e33a2159f2c21cea59290614a02961325012723491e2d0f523f467453d287ec8fdf024e4041072c7edbf0a6e16c616f0a3b6dce4559e7b41043c5a65e0c9c4192e4bdbc2d38130f2d945efdbaac2f44970999a0fd9e7b60c79112f24a10446f2d239abc3f63da2cdfd779edb7019b7064a7b4edc5ab39371d))))
(br 172
(br 146
(br 168
(k 7 10 0x26c2a2d02c72858a8881791f483d4f70f7a4448a2af14fcf7432968430b453b4d2227684b1f612eb90a27b85a1cd948de37ecaac22329a58c2434b784f8a7bcb9bc3f4973793427b91a5c1534b7ebec8516f4b8d9230b851d)
(br 161
(k 6 9 0x95b0839a8a2a1ede441670486bbce6f68e9da26d0c9bed5f91cbda3a1dbb23aab3660c3cf6cda08d2ed090b)
(br 119
(k 7 10 0x1360a82c0b9b85041791185a280659cc45411c2bae5fa3b75c43225bcca5974e208562c2c4411e589f4125c2f54497e8f8823414b9ff809eda7673b5977e08e1c119ff88323a72fb25c0259c092fda723d7791d)
(k 7 10 0x8a22d944a4daafb4740fd9da1fa3a11734177a238c412ada6fa4257685c2c688a2f0828a110b04616058178a8a2242cdf058f52c47a404859370a5587ed15450c07a8a82f851450f7c1458c3d4de28c283cf4a372c749c4b8e9881ea6f658a5232539845bdb28239625a30238d59e58a8d11d4285f9a543df0b2d))))
(br 138
(k 7 13 0x1302f6976db8e8cbcfc700404ef52cb432ca65b7a0136e6aa9bcb2f3d6c940973d6c7b0d2862a0dfabee4a9704afe16f16dfad2de3743ec4a690790fbcb129a75c6943ef9d32c1569224ffe5fb3fd3d5ae4325bd2d02596ed02af2d23b41f79e29031c96fd7581f63a875d72fde96f69971d83)
(br 134
(k 7 11 0x1db3601eafe6168a4184ab609f2168b3603bcd9b05de83ce6bf80f5572385a2a8a18456517e964a0259dcd0942ef40b45430de31e0e74254de682afaf14943bfad3c66c2ef43cb9c41cb016decbde8a1f65a4185b6382def9b0bbd188470b67fbde2a15c8e9ea082af567e1184a12ef0f50b45cf)
(k 7 11 0x37837a9a8a1936d25b4505afe16f249427b196cc614058165f6920a51c76214efbc790ed8d79cd4524892650f25f36d204232221e524259791896223b9b04b0f56ff37a280bf936109293625929362248c95450c254d8254d9fe89d9b2287d84b9b12c6f78516fd0a2434f19b0471fa6f450b2d04a45152243e610cd80923450bcf5bbd))))
(br 177
(br 160
(br 134
(k 6 9 0x12257680b025943ecb42ae7fbcb71facc3c92bb79f34095e48425670496623c1f685e789f7b3180cafa93c42d3ee7250d)
(k 8 13 0x8c530d002f37a2def4239f8510d9e3c8f2862d0097f31fca98437579314ca339f7a108b48610f173e14299294ac5cb0d5b0bf4ed3b47c6fc078b36fec85dd8b1da63249493ad21279a1669c2a76fc34e9b743df69dabfa528c65efa77e320a424c6195ec2b490c6937f7a629d993bbb174e04b9e69671a7b4bd44799c2c3c99f3d040fb3484957db8e3154dda59ef8167f903fbde0b4762b284631e991679dd694337))
(br 146
(br 181
(k 5 9 0x446809230f10103c73c07880b1858ef2f1eb3c127bc6cf588c2c3c6f4235243c404b4cf5b)
(br 199
(k 5 8 0x4fc28053a002ce02d9e978c6900b1a499eb613e56ceed1d)
(br 217
(k 7 11 0x16d2014fd02d7e53e0d73fd2fdcf34bc8cf0b009067e05c287685e7cfdf8cf0b4788f0b0883dbf3ca480869631a60c83790b465632ddf9f84901479943ceb99e1893f58c0c98a4f5a3c2e169416858cf0b0447949010f518cb66785ad3067e0625ac605ad93e1885a4c2c5800a153e42753dc2c029f2d63184698b11116ca255b43)
(k 6 9 0x3c40ffd58ca318b03fe5f7e165a12bb48b09cf01ea0f10b1bca30f50136e6fb0f14901094cf5b08d0f502cfc044427c8ca5ac6058bc2501110f21645b2879d7255b5fd43))))
(k 7 13 0x6b3d6c0d349943f03b652701314f8022d24e397d8b30b088170a087b6e709858440f3ae53096a6fe6ea0d430be6278b7e858cadde8678c8e8442ac643486b73e4a33c9c7e19e16273e05b9a36294267631c4e7c2c328878ab6095fc5ae2b04eca8622d94ec3dc72d0f103b5bcf8fbd83)))
(br 146
(br 161
(k 6 9 0xffd4e398c8d92b8b21832768667c494ffa6f44742c7590c3be2d269c2e140e8d2ed0b8306779218f243ed0b9b3f)
(br 175
(k 8 14 0x1de8a7fe02d1584189f85e9d8f0ad1217fae2b85930470a47e8ce85d38971d02e7428e4d3a168a0593a7e4b8561602cfc9f513f525f7427a858fa8ca630a1be3f54deb9de56168b4e07d42c275be9ea163a37a744b9faacc9d1f50b45d18b10a0e92f3a8bde398626c9ed145fd85a3214ac23f4bfe5e742c646f9a6745b1958d3626e4c4ff48d21716bfb0a6f865ef9d06c97fbfcb1594792fef89ddf3690b4543)
(k 7 11 0x163a0c8ed0ba585214769f82c74a4317a42d3a2f0bc4eb29c7beed0b194df37c842d46150c00b6324978cba6e7425d8c2cbc4ed382fa78b01131afe8113f54dd3858c936870a12f4a4d8c9f81e537af4e30e8d28e676a7a8c4d1cd190b1d69)))
(k 7 11 0x1f83fcb09cf83b3d98b8c1a6c5b043655b9b0dfa1ff7f10d6f2433e586c3a1a4fdfc34168ca863165c356c9b16e24e4a6e9cb5fe140b0f6179e3193ef61a15d0c15e0c439b0bcfed017c2dd567569b43df05bde0c6525a76e78e783430b651345)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0000300400000000000000000000000000000, 0x21284200a033094010000000000000000000000000) :=
  (br 90
(br 159
(br 158
(br 210
(k 5 8 0x462f3f9a0bbe8351bc127d967203cc141bad0978208c85e4cd6d078f)
(k 8 14 0x1cbfc07c17d1967e8f0d8fe803e08fe85603e0be91e1cc8c5f349f608db7e82ceb77c9f27de41c7f45906f811e9a59c13431bc37b3a7985438f3ddbc838bea1ca3f9cdedb9a03be82f917005c1350c3b75a4a3e8aaec6d3dc568c1addf11e5e23f3053ef20e3fa166b41e9a59c13432dc1e0b978233f909a1bc8384a0381e656ce11e56693f9430dece7adb9a0982604d0de41df47d3340b95a7bcf81725c11b7f9))
(br 156
(k 7 11 0x2e12898974115028c2308b8658b92bfdd89777b188f6725c3d5e43090d64615f902ce44a4d0f8c44a18894310c43bea5e211b7e8bbef02b3f2e89cd2ecc20267287de4a8433f9ef9fa7791733452bcc78f2fe593f07)
(br 164
(k 7 11 0xa3683d6b4a7086b2820e7e1b4bfc1e6952c3f8f087c61b4fe58d641c5c59164591fd0716425d0d641c971fb6e68bf210f2f641eb2a094f296046ce4f539bc9b67c27b9c7d6ffe18c343e625f35b63dc7917590945dbca0823730773f9731f104a0b826943cbef35)
(k 8 12 0x74ec9189ea08f37a41ce99512a07231085ee970fd09f6eb5d918873427de4482ffcd1124a262e658bde5c6cef0d82f9072547907ef3344af58272fde6a04dbc27b9790e5c6ce4950dbde09b065446acb8c1cbfc29c2b5e13d7bc971bdd633752a2febca789ef25b319ada1319a66ee99b2e365cbbe54d4ef3a4c72f14f30238ff2fd5f84ffdd11c5b7e91e04f3f51f2b4e0ceb3beac1cd0779179f))))
(br 131
(k 7 12 0xef03f2866d1da083ccb9997c84fb99c8ca8b92faa7b8f34a6fafc8bb88328fc8fe82e0ffcbc43facd674f338eec4fd48de23c13058f1fd37a255e40d8373f9a6680fede6d46e7c5b8fe5e41ea6f45403c78331f8ec1c2402eb3150217fb1bbb799f38c119082a0a848df3b2f93f97907bd7d)
(br 187
(br 164
(k 7 10 0x79671e5b409718a23f2767797c73318647e50c38c1c1a76038b80a073303d41e627f180ef24b8973fd2b03b69a97813d42b3b171f902a782691a3d0c9714632a79b3a5cfcec1df401cfc318c716766ab21d83f25b8ce683f2e627a92a760ef218d4c591914af219076d31)
(k 8 13 0x39350972a0e0e53d53c9702601de67c5f5414ef33e37c7e53c5c8f3f436592e050120abcc583879070334e234f1f93b07e4b372f18321bf43c3f5e4668b86c549da7fcfa24bf31bf53d413331bf4cb374ee3c6e8c0b82343108eea5fec24c3f8cf239a18ed96dfbde72fa066863e206c430f26f9a71bb1ea693bf962c24d4e497331500e6d8f1822a1b3931cf027a8d9c8426d3f3138cf20b86c3fd9600f79a31b211447944bbc2b97a73b7d5d))
(br 194
(k 7 11 0x3911e233902a78e67913cc9b5239070cb73094b8da084da567e2246ce4c57448bc80a0f30f22f137eb345c4f3269983978568f108dfe497cd00f5072e959f8da1a26b941ea1cbc8b98b8823b3a7999bd20e43cc65f4839e91654d8c1b14f7c96b4a9013a9674f3072f071a18241c470f3cd05fe3cdb84c1ea4179b26509073915bd)
(br 117
(br 229
(k 7 10 0x790483c9fcb88477a860cc366bb7c849740de684fa18dd49ca737a2a21839bd090253c03ef21fe1227ce23e049fca183be84611ca89711bc84f87fa7a8123e69e2e1e7bc076f8bb880d9fcbc8460e0f9a7998561e45c074b23bd2f)
(k 8 12 0x33ccc27c6ce50799de6865848dd4de80916612f37a4f076f20c236337909025c4598098b3f979bd077d0094f22c1cfc8f3308c0f5950f3dea2333bc5f200fdf4ea203919db8853e6b04fcdf0af3f979073b1975a07f2f39a6a071bbd2f17a8604843d9bd79008f37bde4950f5350b3a7950472af208e54366a073303629c6cfe6d4a71a81f66f4bc1de68bece6072367f204b9837c69e0257c0131e6a3160bc8c7e40dde9ff966bba73f90c61e4fa180f6109e3077d7f3))
(br 103
(k 7 11 0x6f5c090d9fae92ae262021cf9d8439f1bcd043073b1961217e7f25e65f1431ba9bd1501c0bb479f1bcd01ea43503a1de895177dee648839ab89781d8993cbc1335c663383c21091bd41e67f25102122a3766babb0467e1185f2ce27ba7c7e049d8ade8dea04c7dc673f92fd3547e026bf4ece2a4ed2e2b165999a3f970ec7e2a5f65e18242360122fd8b133b5d077d)
(k 6 10 0x198309287821658d8ec25f574013de3f075dbeb88cd19612361f424ec56f4075d92a459db8871352241ccc12cc81316cbbd2f)))))))
(br 80
(br 168
(k 7 13 0x6d0c26f428da7aff2102f316c7c1056da3f217bb7d34ec02f197c3f20860a3d1f94d0bd3a269446d053da54b0940df5f2e361e6350d46e521222a0292de838f26f38cf4cecc37ae85e37189c80d9d0e2910d3d35590dd2f1952843195f1995a2eb7807a958bd9c860a1e610e74430535cb)
(br 159
(k 7 10 0x11d4ada6e173dee60d3503836028e7de6a726f834079f02a359f01b5a7182e08d8c12f39bd0dc0aad8501c590d05eedefa583f3e9fa01c6a822cd68be0bc606b03de65978cb350daf71)
(br 171
(k 7 13 0x3f787907d1179506ae625839c80a6f0b27787ab7d0408fbd9a1e66f83e88461341d3dbc5c663793ef21cebd649fe3357106c039d9960abc9960a376a0798a665b9d693e0fa20db7c1a2a6cc63928983b7de89f3102879471b8179f316d27c1bbdad85)
(k 7 12 0x37c5c1eb7d7bccc03f20a86de27980bd27b7a144b305036da9e8d807da8d828367c079e996730539bd04d824a815de7236a540a11db7bc1b3f0a2a108b2821b5bc9f0b2829612dbcacd427cac96de2ee20da1ea560761ea56ffa1b49a76398723f2388e5b567bc36934ec1cb6ac8b91f913a30642e39086f20a03e3fe172b6d9f8531))))
(br 190
(br 168
(k 7 12 0x798cb2b357f9a71ba56c21f87c30958bcd47e41f915a152f3431160fe5bec7e41cbc350d4bcd231cd705cc2f6085e3f20b6a5f981c07a8798680af74fe6b40bcfe4641ef5bc03d45417919c98c286d3f90a35a3682879823389f809196fde838120ad3fc461e0e34e0b4a04b481a3f204823e94b959ba96fe6146ff61e0a84da838eca5dfe40ab0b4899051f94f3353d)
(br 156
(k 8 11 0x13d74473ef22c1ea1208b0f5098504d518b414f0bc1462d05740dc582a7a736609a621e6e49a28f6c461e9e821861ea9a054345fbe5c8981643d53454c6140f3d1f90516ea7bfc84f516ef58289ebfc83d990f81e9fd77e3bc3f61e6078253d8404303461fcbc9885e03ef8c59cfa9fc87a78fc8288b09178a24597bc825190f9640f0fcbde744049fe584bd095fcc7e414e316423798b014e22f1f9410173f7101232dfbd3d07)
(br 166
(k 7 11 0xdf1b84c07ce7f7eb40e47e4dcdf1303622cbf7eb44a84c268647fd2a9fbe3f2218567a1788e9fae34f6d9f1505cd20de2b4e8e0cb16172b27c722bd627afc06d3dfe4211c6569fd74e0a13cac07af98721ea1181ea2f22a17988436c0a084f052ba31f931)
(k 7 10 0x2bc2e28bbcfc1e565be0e028da1e61a0fa80fc607e48d4f5e6a5e1a81417d102beb190d5644b159fa0857eea59440f9046ff211a7ad795b798b880ff8cb79b2653d0df3f90504836da8d887be06c6405df079f1bce45447035b939da8d82337ad5035a13df06fd48abc8f3a2050153f9df6f072fbd))))
(br 70
(br 210
(k 7 11 0x39014668b9cbe83f07e0e5128cae3cc4177d5d12c6e0145e7cfb3a0ca1f91879978344edc9444b12828380a0c80a4a0efb7a1a846fe66f23c353f1ef1881a91ca86b3a56b79781190cdd2f37cf4fe52c0700e627e338f0391907fcfc3cc4335cb0501)
(br 240
(br 171
(k 7 10 0x38bca9be0b839ca3c07e2af20f7a036b433071dee638d0d044d6f357107e13150179a1a0a78fc815790fd041c055e41c174f057d0d45ac78258f89f9182872051677b5ade02039659604de4934f3670154c4a0dfbc1a5e8383f077d159d)
(br 131
(k 6 10 0x13c14b213c152c0373459ef9d13bde054b00430e6bbe74054b4f3670ccfa4780fb2651180a6835408344fa582ce86d1a8163c054b015307e399d07d5139bd06a464b0115)
(k 7 12 0x1262f45462f2015f53a5f64e9b8621463d660a9d15a9a056f0115b7a0387e4e50f1bd4604008a86802620faa77a0a056f47d710f240a9b783e0a02be2865e8625371035713101e6320f016f00f92838073f7f303cdbc041435068a64fb382ce9584798ae8a203be84b6f0b2da7e62e20a81ab8868466705539d41)))
(br 200
(k 7 10 0x1ba5f60a04de463bca799344a0e0b8ef173bccce5f47d0732b3f0fe3cc57403fa7e2a2507165f6f4b93a8621e568b33f35730946217999de23c1c7e45787e0da8359521825189f80e66563e20a0ea3f26ede2586e354d0d54c1a918350d4b153d01)
(br 220
(br 144
(k 4 6 0x1fa3d7412dbcd42b1b504fdc40501)
(br 177
(k 6 10 0x208021a59a7c150c0145e740dbd17a46027a1b802b2cb05e7cbc0683f20a863e804f40100565969f2f752f42308cf404ac0cfbdcc0e01cbd64bd9f0f)
(br 111
(k 5 7 0x37cfa32cbd6ae66f9cdbc7d32c3f1f111e66fe6020a0fcd45e1f8a75a1a0d5bc353f059d)
(br 89
(k 6 10 0x1be02be80a6d9d0d48f05010d57a02be80a6d9d2b46a03bf206a7a65828083540835b4cb1ff98416744086d5f5db4331c6d3ff672b53a4ab78fb95a052b02786590f2f4f3)
(k 7 11 0x701cdbde1a9b4347d11e66020a07e5e46d9d07d4290faafd90dcc510537cbd9f2c879786fce80400d9f7c093a1a09f2b3f99d01f9a959fc808283353c3cfa826f81de40ac8cfe49e0a04de5273a5e0fe74fa01002424e80366cbef8107a021a27e7410c7808282e412d71c098ba3cefeb0157c38a7879ff83999a78df9513472f4f367)))))
(br 195
(k 6 9 0x7d5f98e201073f07afa0100efa08cf404fc5442ccf40f36f010d0cdbd9d07e1e6609a82325070105054a60d5c5bc2b54dc50411de8289e653c995b973a5e0284f716f31)
(br 75
(k 7 11 0x1852a1573029bd3a1ca74289860b1e025e80454f4218723fefa03bbc1b3a823341fe2fb7d06fdf3a3e93a2e0cdf4e45428f94a31e32d980d7800c78fc8462c9788826faf0ffd3ce2c0fdf83f172601f9430463f23fe820a82be8a20ffa0b8a783f20987fe9e6ce0fc988b5230bed161f9af15792f)
(br 225
(k 6 9 0x378081a059d0de02be203f29e7debd00b02fa18e9b020dd34af28a9a58080a328c2ef4f36703417054d15e96a73a7a0fdcc3137d4c3f2545dcf4456b8805bc01d9de4adcb9d2f)
(br 60
(k 6 8 0x1ccf2052740a5e6135f406a6ce855041fca5806f78a5b382e9a0fdf46f01153d07ea2334e4cd17002a27e46388462f2a3340466e8b2c354b716f2f)
(k 8 11 0x47902be8e2255c5cc12d9c05bc0a068a60b3a5e60541f95fb01605f4071b47e3de1a82836750400454008aa79afd80a26808022b023bdc407ac788cde0296618014b05068b21c51e8edbdf3a7a334b3016f1f47d569b7446fb895a02dea60cce3de1999b7ba219a08ad012b5c5bdcc0fc9883f2a6488013503dcb38177d00af455e4479984b23bd050de1ffa79c58af4f908d9e4c2301c4de4adcb9d2f)))))))))
(br 60
(br 210
(br 168
(k 6 10 0x1e603e0a5f0fc9fc83f9178281f053da54b0d442bb9e4c5642f0363f0f310cd4172c199cc32de850232fd08d237a0e7a264613f91f507c45f3f9670509)
(k 7 12 0x1c804cb998360900ce68ae9c84fcc5743904c098dcf9b2722a1b734350bcf8e4bef413024e46d0d8da5102ef8da4f0d9f04c4f3904c95066a77e7cbc2568c7fc3f20a2f33e0a630a0b8270a0c5640bde14e431179f1f91840bdc82ebf960467272cac283e2f3e0a0d866722f812337a0efa038e65ed6839596592a35079cfb69786a1a2f52d9607c5c79999f059d))
(br 200
(k 7 14 0x2a583829c8424c57404d3cc13252f06a131b1c8134f50bcbec27f7cfe50c1c56f41b002dcefcfca813ad2f0179f1f927c14c6144b8b868f59bf46c2eba04c542f7a0bca37a17199c837d3c633e3f205857d0143503d98350398ac82a00a85971f50159ccb2fda7014ffc078b090973d0fed4d734310dc55b2254f65cca9607a83c8383d65d0a66014d485313f2301)
(br 220
(br 144
(k 5 6 0x1e1bdcc010fcbc9a800dcbc8380fc2cf802009ff81b012fd0905)
(br 177
(k 6 10 0x2f4fe4219ae58da3f100e72013e978da5f90d59027ca9799af4029ced47a036617ac21b87d0ff4f2fd6707a73b38b090462e7d0fa23171bc6ef41b08c6fd195859f)
(k 8 14 0x5d2a2b7d02e1b3a17dffc053f9010269f7908cdf4f051e6741fbe8df4f71412f17a01a07596f712f1b40b3a05c140efa0ff340405c3674d9108086fc70822e6f3ff19ade95472f674f3056e597b98462127c7c140048cd401ad178420b3a4a0282e3fa2f035568d93e0e5e0fc1c360a3886ce8a7d907ff6a9d1b11836334b01970daad5900a6f86db46e4ad69780afb3e1385)))
(br 171
(k 7 12 0xfc1f94f50463f227838ffbe81cd980b782e0dc3d472020ba08c846950cd046d56e881e61ab88cdbdcc37dc7ea7c973507ee69f150460e734fe8807336f03f2fa82f20016f3f9b52f76415230d4e27d970d4fa334f0502a9731c7fe9e716004d40bcf8380e26f222d064cadcb9d04d4f591bf2b3e37e7c1413ad85)
(br 99
(k 7 10 0x192647f20a035054d0d65d0a0200988fa801429043c31214032e13278c89e07fd983fdd7149ab98cb3f90da5fa9e0ace008073d1cc3332598dc021eff2069b4627deb1661e0f8c807153d698b)
(k 8 13 0x4bbe94402bea746c23215443c97d8280f58531150de510681e60b660221544851f674346f429881f93f90f828730d1c50a62055f1432148515bbb3a1a09ee2016f07e614c403cc06cd3e02bb37a6591a181e64fb062969f2550a15d928c1e72e233f927b382958071f6ce7421bea886d3390e740dcfb2df41401e72ee33a0bbe86a086d9f006cc07e46036659033ad014b51167860d67564016d0d214369fc93ecd3e37dc43f9bd4b053d))))))
(br 200
(br 30
(br 168
(k 6 10 0x2ccad1ab987e1799996578bc8c109fd842be31f6a5990c9701c8cac7c414259fc8a6660701d8262376f2b6140d6bc3f23b300b871e2b694ad51069860a96198fc4a20d593d)
(k 7 11 0x465f60a098269e64d128395e17f223229c84240287f72431e62ba098260a6375a07b52f172131b1c8861f9184c1c56f405036275a09895df9f150211ff2313479b91f92e4199f0531850eb214f0212385311be73660862e82165bf3f0a1310a32623d1f902e5e8d8798c4191be5e5f60d90a782851908d804c7cfbccce4172f37c131bbd077d))
(br 50
(k 7 12 0x9817d83de805df06c28a8121bc781ff2327c1614c4050fc1cb5bd014dfad852f2f407e4bc5d047a0465e2e0f48ef4141353c263f22782c2be812cd01d2c0123e39a29c163e46d40501ea37a33d42b341b9ba667a972e0bce9c4287d18599e9ae680e029ac79080eca2bc5e0c4fdfccaf0d40e563e20a1d2660e03565866a7a852301)
(k 8 12 0x4d014941c06564218f315d01be867f20e0a0d150346fa79819791504c941cbef4731ccbc0531850c45d0cce6cc30c64b29adf1f90360ff90c3c4365f48f884f0f1f90361e6310172f2fb4f7f90505c33390ccbc0948c16f41df40e534049c8c9a46fb5f73528354d01da43d04805338481202a59eb7a8b2090f2b55fe951a8b20e563e21e47ec4d5f0de0eb2ff3220051f134c88380d3d35b301)))
(br 210
(br 40
(br 76
(k 6 9 0x98806af89e24d73672f43f0119350bd2f7306d68013512cc40098bc8027d0f30507c1f5cc65dc21b9a4de473bd07)
(k 8 12 0x1c4c95262cb68c893368c87d818a7d9c99a1cef8c67c09a0a141ea68fc827889e3026f87fcf8c82bee187d116877a5222f943ee184c3cd34355f194975e838850985d740efa132ce8b091a72ce4173e95b0a3284ef67c65cc0cb697a18c2cf8174104e144d1f917c9f19057d0029a5e9be4fd011907a5019315d1be6d2f03de82f951b4c6140649adb0214db4bc0705334367404d3504091884e144d1f907fa4f1190257c14268fd87ebd19077de7))
(br 159
(k 6 9 0x3681a87d83b7a9be26b6c0f78dfad14a3ea4f8c93e0f34d6d2f0d4345ea581e71ecb0327f21f17a337fe1b466941f999f05)
(k 7 12 0x653d0fc1f83c786d7307fcda052b8531073973306d5f737dce7c130da5fa065cde5bf3f2b0a0a246737a2a1c8e72332835bf7a0b8e782391e5bf2a31852f1050a1be1e9e6f84e147a3f20cc7282026f4f41c4f1cb0abd9f09ee607091cf2c15f4518c9bec393ee18fa064141e94076187c3f1268c87a850cc163d40900e7e0f9a82d1c883134b681433ad7301)))
(br 75
(k 6 11 0x395a4a84b9a730d01567be1e4bec1cbc0d13e1f63f117a041e740501d646fb1ac786e6fa7d8739199b3010f46fa7829ba2cd181f90b3a7982e2a25077d07fb0a3f004d4010731)
(br 195
(k 7 9 0x3e849b439ca4311f56d8500e7e22b64cbc6d0d9d1b4df36f78fc46d0d1b4368083849e80e429961adf2fb03ea1a122f86a1a3103a788a5292947d5b414070b32fb675f17e4a419d981e44070d29e2e76d1f573)
(br 45
(k 7 12 0x3db37380fab6c2a7413eece4c12004a43eada7a17f7c0933058f50012102fb4f3ff01c7e7d232f050bf25e439d01ea022fce9ec7e89d37e14bc03c99b4f4b3439f1e596274864c0709055b438a14bdf7d04338bed7c59b390ca4198281c33b3911e437b082fa75af78ffd9c3bd0674712f971e61479311f573)
(br 30
(k 6 9 0x2bea7484734337e2c07294143cc9c580a732fb5f00a069ec980a120241c189f82d188b0901e4d04608281d66e722024f4b307c94a56d05166ce437329)
(k 8 11 0x31028620d2fd6a18cb8963e0a5e638a14857d00e0d979d4112c0725f5c9fde1667f6bf636ce86815004fed7ec619d13cce5e8aa5d2c14038364c85df36c09e81a03a78817da79b395a0585df05f2fb05252b40b264281e60a05f63eaf20eb3732f0428fa809e8da17d9c331f50105052ce028dc7d5cc244ee68013d08677bc10ceb7801051e8214f16f9b674009e82163f7ce86d63ceb7a79b380a084bdd233a4a0127e0a620e6df2fad1f409310513a011f56d851f7))))))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0xa0020300000400000000000000000000000000, 0x2042412012490012000000000000000000000000) :=
  (br 111
(br 135
(k 7 12 0x1a5e1321a5e3ea65826ce0967fa0d6720cbe1f790902441e58e60313e6f624bc512fd2c447d4191442a1127fa078e44a3bca1eb8ce05e3e223ea08ec76a279a7ca197d896068ffc37f8ffc0d2c430f89797e80d21099eb2fb7f9787c44b3ffbf0865e62f02d143eb5842f211ba64e5f61121ea0f12719a1e2d69a06ef81e3c385e17e92c4c81a8a032126445843e4860a90c1f217953)
(br 110
(br 77
(k 7 10 0x7fe1f2a6132fc0f8882585fdc0ffc46244705a167d116101fe2620e240cdde0c12c36ece01fe3e237e7e60565e1f20451e8c518897e803e880e7d3b1988805969dc443e417e514ad9d8439847391f11bf99)
(k 7 11 0xce641103486fdec05b3223063ea4183e5e0c833672b31d7e1907c90bd8cbbf09626ce2f630e4fa0d0f84eb8894f901a422f0f88ffcbf46587c99c0979c70844b1ff88dfc3839030385a092648423407af95116cc88b080617e380b03614b05b120b53e42f94c8b58496223ea05b1aee097953))
(br 155
(br 49
(k 7 10 0x17dd99cc4cd983f51f50327e6bf63e524cc38d7148f9cdec09e65ec3ea6582dcb7b0b50f5d0e0e44c2d16b9213617f701ff9219899f983373003613b279929831cc4e1f5bc1619938682dcb850bec8c610e52c4c09e23f53f329611bfc9f23f34b1f63)
(br 91
(k 5 7 0x64c6239481fd70b54c13eb85aa76e07d534c57514cbed853e4108ffc15d38ffdbe4152fdd7cb)
(k 8 11 0x4889ccc4ca98681f584ee64a4270852739eb8f83b1b0d1987fe0b69c7fe4b1743f8596b09f983ad28cd8664a6dc078a7d2c2d17e8f88a21693e6242dcba7144394b3ff0995fb1ccbc4bec0fbfb83e7e6398bc43999afdcc9480ea6c31a068cc530522a5fa3e251b2e9ccb01f30f10313a59ff8632fb03fd32b504f07aa5212cfcc4b4f903467060177a292d05b1fa0ca7d90b521a0a99db85a3f30b664018397882b5100d2c2d154f98d53610f9)))
(br 95
(k 7 10 0x13ace0914cc52faa7ca1b08154ea1e581a258a44b0d6712c4b0d0359c2406e59782fb1493e5846b8a8be5f96861617aa696274bef2cd7bf13a9622af72d9c6386723bfcb2f16a532fb27c80c87f0b4e87b89eb83b8c898852149e96dc2f5cedc7f194fbdbcb432d)
(k 7 11 0xcbbd1f50a44e8bd2d4c2586656537e792747d5dc890fa8612de24fcd3252ce3c83ceb93a2fe93c75c3dc27186776dbcf2d0c29298537e299093279670a42405abeb3a1845b7e9f19cb05f3fd278ebbca1835d0ef312ce07b4f18d79210d779330a7321a1235c2d5389184852fc90a9d0f9e703e47fd719cb0c747d77943b745)))))
(br 113
(br 91
(br 160
(k 8 14 0x5a35c2c1587cb081a5a1fe1fb03f64fb0987bb1857d3ab18a9f6085ec1ee4d6287c838b087c8b60c18a821ee1f20e2c3b706c64181aaec5ab5f59d0425fb4d01a2a18b5e65e60898d7ec56fa8218c634f35fb0cec90d2f305b0605f2434ac2cc50341f2c662d582e0b42c4c168b82e1ee16e486c1cef390655c9a1c615faae740b6fd3f062755c4ebb83e716adfc403e436dc16dfa7e0c0b6ed5bd8c8033d87b816aaf253a7ea22cb556fe2108b556d77b8379)
(k 6 9 0x1c4ac5c2fa87aa7fa76c37674e21c8dd2faf7275346e9c8adec1968030b10aac04e5b924f9c4ab2d197f102adfe5585866e6277b8311))
(br 126
(br 95
(k 7 13 0x24d159c2bd15dc9367410cdb20cdfe5bd6e2206ff3b2fd459787d2f9100cbe88cb84d740aa0a280f748c7b822c8b38917d19816bb99c65165d3ec2d1159c4185979fc84567115044f74897899fef582d453888ace1165f6830b2f1149738916dc45fc451dd0448c597827b711c5)
(k 7 10 0x5b56422f21c06e94062fa72f48a5b26ce08a825a41a942460df7acbc7d42eb580b0aa29c445672b00c0cd28326beb4521006163592e0b10cea2ab8450b0545d2285db805a2b7f9087d05d5b54e603e40cb785272dcab831997117b))
(k 8 12 0x135d359066d08f5f50fa85bd81641634513e1cbbc1b0c030842d156c45108bc4520cbc7d49367083a51159cac4f34e908831505f34e22b08588bd84511485dc5b67790832f4ba7d97a67179fc867089065f7a1c93dbb180460ef48bde174e49c0897887b2108a7c98e41a2bb8f60f913fbe2eb98cb385c696845062afdbea2b190a3ea2ada0831e0de5155c1f509c96418a92eab598c30606f60ba7fa2a0300c3fb15b7631133)))
(br 95
(br 120
(k 7 11 0x35867ccbc8b0e140f60edef40c8a51483117076e24ce420cf6958a7f241db87dde96803e3261f3d2ba06419e97dc31868e03af8110f96181d449317e2e9c0c7c07ac58fe483b730c3dc5032140ed74542f3fdeb629268efa0ee2c1eb0a2c00f64f53ee5c930322a1683d61458a9fef58153dc53f9450d)
(k 7 12 0x214fe472280322d1647340301913e7450b05d6193017134517817135d174222f3fdeb10a268efa186177a30ef5c4859f0832fda090a7a1629a4d7e2201cba4297871073d15858b90a712167cb634152d8ba0a696720e226600c443f7d28c5f611df57b064594c8513c30b0ddf))
(br 103
(k 7 11 0x432d8b15c50665f3177d09e2864697ccc0c0bf6860f8a0bbe82f83a188d2f839981d5802a1ee8a66fa00ca201bdc683b5877919983e1f5eccc0c03006672f2210c0f0c0cc33cd1513c46f14fa1981a2ad8bd0edc43ec665e8071a335bdf)
(br 99
(br 120
(k 7 10 0xc88b082b2f0d60661c288c58fa3088745a888b197dc385016d655b1f243dc2e18be2f8c81e2d60e0441c259ff87c80f91935c5a880e03c58d61ef0e143e69c0c7c638592e0a858195bcbc88610f908ae8738ad588b3d7bc30302cd606f15030f5174ec650afa0a80a8d9e97b8ab3d9ee18472e8583f93b15291f4190b6b450d)
(br 122
(k 7 10 0x6286842869e818858b02b0ac2fa1762cc218eee5fe870302921a9c58bd0d21b08ad58fa22c551439838ae861ce2a0e660dab1104b2acf40f0c030a716864283ae2d4f145435156c038b8cc22885998b0bbcabd617d0d6b)
(k 7 10 0x4282175030195f30345192193f042060a821085df3e40d1647342baeaf42adbef0c0c196181fe67b72ac09dbb38131985e7450b1140f94982abfe5f230e4d1c3081a0c85c302915e7056dd1665f422b5848db95e61fed7160184f065b315143179ca716a2861396c42be80b5d0e41e20e06d63e1562aa655b1cf407138ab3d01c9d0a06220ecba450331c8a5d7d6b3365)))
(k 7 12 0x2f49d49a2968845e228bc7d46b2f77c9d25a48da274b46381c0c7d247d4f4359980315b58b59c1f21051b58199ab842a7cad8a6216bbb16f7c6b1e8a46710968ae0af8e07033d1f497b0c5ab15e0d142280645894f929c4561935b0ae060f43d894f95bbb43))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000012000000000000000000000000, 0x402042002002090000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300404000000000000000000000000000, 0x204200a012090010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x4000a0000300000012000000000000000000000000, 0x2042002002080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0001300000400000000000000000000000000, 0x2042432016490012000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000440000000000000000000000000, 0x2042433016490012000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300400000000000000000000000000000, 0x21284200a033094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0020300000400000000000000000000000000, 0x2042412012490012000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1.result

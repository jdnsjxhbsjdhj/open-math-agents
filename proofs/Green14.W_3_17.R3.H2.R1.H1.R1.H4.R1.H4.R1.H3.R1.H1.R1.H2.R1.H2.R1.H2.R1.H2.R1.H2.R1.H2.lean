import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 15461 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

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
def choices : Nat := 0x55f2ff80bf9f0110841428180700c121239c085b081c07dd61b1185e080c8042c3cee143ec32ef81bd04c257e3d9e6e87b8883424838803a2e793945827108c1eace7d11864e318bb5b6e1782f452dc71359e2e76d1ddbacd1a2d58c5615a6dd4e01e8e8544e1b0d5cc331f31dd2851fb79c8d81dadc96481790960d16832c82cc1cb5498d426954bc441b94562c95fb5c80df620f092523e91d489d279d8cab850a70b6d35b2194ab961151b245641e894ca5199180433315cd4ab629c4baa94bb3d3e5c692ed7c7030188f2583aa694e724c17d5a632814d3cc159abcb2bc591b4dcb45d1bd4c692d30cc2ae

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
theorem closed0 : ClosedState 279 (0x30010140000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000) :=
  (br 115
(br 177
(br 151
(br 158
(k 7 12 0x1aa23481a2e56224bc0f144fd63403078490317d90dc5281de894aa1b803a50d2bc9003750f3188e638700c03c90995b4b7869292981353cda54cac0f31acbc863890d2c63044c6e2eb20843437178de6eec6208fc26019b8ba88283b8b8281f1a1b9340f2f0d1d)
(br 178
(br 97
(k 6 9 0x225915855112e8dc37064454e1c05026a61fc88702561a0ad0cde116300aaf1be044c133708a3998f26f6e8ae9b2992a426e1101b923f301f33e6f812b7b)
(k 8 11 0x6a14f6148981a960647c47b7907c774148f89e5fdc7b9f1b032ca0681ca44fb789f6f612faa9a0806bd9587a960380e7a069460f3e1ed4de46d240d0543b839861b0d29a301b0c94838537f51fc86cf9b81edf4ac7ea609d4cdc084dca43709c8226a61486e13534fd07a561b4a4dc6d132ffa30925218d7454131e90492a63e21c4a40c949b85d3f0dc1a4f529150dd08abf38260f30393826fa3d539f33))
(br 182
(k 7 11 0x2341ab671a3592ee1f44c6e36f186e323945b950fb78d222570a1a4946d030dae39b2a948dc3cd48443192806bf2273d2da9c3829a18aa2da98746d43e303e5242be9089827770ca270c90b69b869af0d39a019e96f8c5516c03debc0cf54e84445b16c642998cf50c69112b33)
(br 180
(k 7 11 0x16cb106652820a4a70e3303690c60ca1c13039ca7a665e8e1e8dc27e7acc40fc3c7c81b4a180cbd978786903258820c8a5530d2f5106e820681b7a5e3754d7a178deb3fb2319a4ffc3cc9f2383d284fe51cbce56302f534d1a6f4ffc1a5779447178deafbd783355d4d04069a4543e98a9ae85e2737b13377)
(k 6 9 0x11c1ea380edb0e0c61f6da1e8fdcc68e66861bd440151cbc4cddc548c8346f0955c431caae1bb20aed41a2181e493e1d197b0f056364b014f247770dc377b2e42737334385)))))
(br 179
(br 87
(k 7 12 0x2c494260a09844df120881fa3559044cc2b4b9f0138559198930e866f8e64a2541fa5600928d8e6aa3983de5c0b0890e86068a05a14330cd8d0a0d43214162202e14398d8242a4a1dd8d5406d081a26352b05e50048621b68feb6218be44b118383f43ec08a582da403358067200d8866aa0a496019281b07b112cf58425da9c9de0d98b34553dc0b1f37721)
(br 97
(k 7 10 0xb14c283f9f0fc529218bbc7e12f63a815cfa29a88d450f254a26f945edc41069ead6aa0fd565445026d6aa22d0ef94d38210bcf0c7b24dd8959f468a949981a9dc154428d281361337308c232342d3dc840b045441373002978e780b05a551c51ec0b3dc0d0ef90a2313e9af6119083943004860f7b812b0d)
(br 92
(k 7 10 0x1c20fe5c3f1b5a9296a46c581ecb92ad40783c5a5ef81282801a34d950fa32014b090246faa80f16086bc6e9c25e877c42e14b043868b2a9994916778485245ad534021613a9fa9f6f3da583d8b1856a6cd1849783d251184e7201cbc2b019d1b0d)
(br 122
(k 7 10 0x728492d64941482509e5df1c45206f9426541414d392c6445b882a52660841ece67d6c7a3603e743da867ce62c1ea183c4605e62a3079d091167206cac1b255b17e4e2fc9c441b433d150d)
(k 7 11 0x24140b0128a023641c3dec3d11b17be1e868250c078c8cc00858cd0c288c8a97733110aae12904828013110cc61f311404d4638087bdb08718316a0e25b88469d0d1b12e4a388db29be4b31c75c30d8b06c06dc40f4e77869f984b00b88371c50a2c361b86520f62d5ec05365400b4a588327128462b1b0d0941)))))
(br 167
(br 165
(k 7 12 0x508ac32284dc50eb97a1a5e4eeec48472111e240a6d68e6e2587f86eff2711d632573e0218c4c5e27fa742f0bd84f4299fb85ec6d68e063811303006297d057929f95373105ea89116d07ee638909a4a007de1d0aeba9d086400fbfac2a566a860992c1112cbed7ec368992c6f121d3ce13373f102a60de07a48b4b01f89090e040c34ac01898ac9b00e547d25370517)
(br 109
(br 87
(k 7 12 0xa21afd34b915b789b42328fe3ec028a52b4fdb79fb88757a9aaf29120692a255f301a9eea53f504b37623f6178a541a9a3a26f3c2b9504c9472aa50c219a61496223b82885a70fd2f512c852b6f12a2573cd8976906df8431ff87983e40d35cc6312a866207ba0c4c57afcab06535b015124a80f7b74a9fb80cad941554f448309d2e1ee95a53f21)
(br 117
(k 5 8 0x720ea4a6213030e4621c81e202db43cc9c4d4c4acd94c538914c0656ca03c54c17273f)
(k 8 11 0xb90f89d4a46f2a4440370d3fa7a86a613d43e27529b707a1a0f49c3d4353d111601e21ee7b061a2547c40ff8308f122888416bcc30d2911fe7f9cf077111f7045fedcc079858e3274389828772f8935c733b83f70cad4db4830d6aa07ccab9836f79ac2c6d189790627022e60c3f952114e421342e0435dc8b256de1ff8884189c0883c309b03af1fa056270221af1ce278343e782a985610837f7c095a342c812f0d03)))
(k 8 11 0x47772190266b16a434a98bc055b81b1814d28f4bc632fb8df02068e160584fa3d8b8474294a51c1405293b2168602044ff77e03044573e22185db111a90861ebf89877112b136ba0d44c0c16149f2882fc11d0bc2f1943010fc170fd0043f0fe7ff7401398a65d0695a4a1817a8042da4e32687d829082f0d05eee17a91de140bef444860b6b05c770b0501a060c8bd742c9b806ba2040c34bcc2feb2b6f39)))
(br 159
(br 152
(k 6 9 0x423f62212e8e2b26ee069188a72bfca7ca93d8c8b72e3b9ca5f672da913c6e115868788a08d15e40ca9d14a7217b08eae07feea0fc70e28347d9770a11fb77021275b0fc11d01)
(br 92
(k 8 12 0x1fa0a43dac6f390168e008786f95eb9be4a2ef64b86ccd0356c1a406741df43d804a5ac02fb2de72359b4010f0645deea4651081fa4289442b4c6805e48c0c8bbdd0872230f216038a4ca2f5e23d87213a23d9f80e3e848a616e73c1b005ac65035bce60c3acf82c1d013586f85390195b011bc3f0f0b09f790f925ee4de4f8a4645dec010f6def126f004fc0394a2dd46f852327)
(k 7 12 0xc400594013d9f8b80200c18029e61edde70078d8b02a7f64ff06412d09264e9fef67fa20e614650d02e7207e2e31e71b0fc943f6882e1e60ef77202b060ad0888850f36f14202f2d2004a401c940401310d60200b9a3845da9288bb50ece8bbd90a499a41d2e0d042177b3c877d91df1c74048d040f45cac0b9c8f2461182c95a40ac48c8562247b2b17a30d6d)))
(br 175
(br 117
(br 165
(k 6 10 0x14c4597d8249410c588b252f34f712e01734691a5e630a6c45b0a6f1402b7ae445b0a6f173c4bb981655ff57c41f8a887250965424070c6362f4445839df07ba997d8fdc951b0d)
(k 7 13 0xfc2cb10022fd0b0f6b02f0e02858010b0f06aa2004142d344272138f20fc2c04956882dd84f1a32868135325150099fce7cb91a5f1179928299724b251acd02f0225c5f64970f533f32345e62368cf25fa1065d1b4a8e0bc287707f026a3287e3807c097e088b3fd098823b9783ec808fa1f4bed346ca0924045e84f8a525ec580f727532f0d23))
(br 92
(k 7 10 0x326aa209d5e61a2f0085846a5c0252160a2c60065c2ca43dac01004d6053b8d90e5e25ca4d606da80142a682859c885039ae4a0a2d8a63417ec87e3b8d85214ec9d4bf1c040ea4e9a160a4ea4e5e1a461a802365c85c84bed8814e7d18046d147d01f6866f4d008580cbea3807091487d84eaf9913028e058bfc3c9c009a83d540a5ad1c27f9ad1cd46f0f432f7b)
(br 122
(k 7 9 0x29d4c1509050d60d8aa98460d8a848f6324a10cbc890bed40995c90e4f6179182838222f059162d4bc6e74079791812b9c58262572417bdcfd8da87b9f1b390054d0b0f60544cf8d8360da9839b544928813ddf2f150d)
(br 112
(k 6 11 0x156d7140dab8641f17ff5f516a2ede038de19730361a0a0580e5f6b3a0596c04a18163e66abe26b7b01a52429175eafee1798ed9010ee362f0582848012f0176a2282a7c8272f0dc923)
(br 87
(k 4 7 0x6ac4564d0e1f9ac3f151c858015b23)
(br 67
(br 211
(k 6 8 0x22c1b33e2dc41a0d801070046dec00715ec3c011ec3ce4243a8a8630b31405ec3fa3918a732715ec3f0b0f29)
(k 8 12 0x7a45b89161a7189ba7bd09ef2e55c5291928b08c1e940983a2f3d4c1fb07ba95be21c173c2107b183f607c62f1c07d90114c1ee1a0387237e5c1ca439143be00cd83c58e20bcf3c241a4a0fc3e2398b0e5bc430783a99ff8798288392b1603c2c0123a7439482387531bc1e230de10340107838b50716a0e1221c159ea60a49c356c024940e0a11613b2027e03e2522a0091801477b8db1))
(k 6 7 0x3ce41a80962a60f77c5309425341e1a2a0098ec50f05bc7012e43fc50fb107a866380809c50f817b)))))))
(br 155
(k 6 9 0x393e2d54c4c271e95868a70373a1af61a41d2e0d23410af292e8f61ccf868d83217119f8230c93574174e88c04302a19f1b390d2b49)
(br 158
(k 7 10 0x398ac0f1bf41f67eb1a22b948d394ac372451a3a14c60f888a06ead21a51469df79017e7a9d285e09b4b2c948509213cb2a3981f342d2a8d38528bb98636081c2ab181d2a282fa506c1c4d6592f2ae82a4d12b0205f15440c0b2f0d05)
(k 7 9 0x1b84d0cd40f9dc8442c430a4dc3d0385005e5870fad30a0bc5103310b6f02b0d0b1a86a348071a16d6088036905a1b08786e1780192a9d3ef806268490a51728259b01a69bca895050163769029286a0c69e140d7403cad0a015342d0c00d36144421c28ca310b6f0d15))))))))
(br 165
(br 152
(br 186
(br 90
(br 195
(k 6 11 0x35cdca40ffad856e6c35e6c4252073ed612f71850cf412dcc42c2b63668b3cc2184352c1732a6f920c24b7219139bc1257ccfd49681eb731d091f40210afe81a6a4303)
(k 8 12 0x772402861cac27f23c87e2362584ab914338689f2f721a781853068d8240945324360e84b0815a1a781affa7c81dc905696228e8489e0607724012fcc27e2360ad2c3a1219c349e069f2024725fd435fb0fb0611dc90e6e229068613f14f91b056960959b08736bf77ee64518ae6c23a120ce2f11f0d19d934e063f601256964f1cb920d590952b8b025e4cdc59081a73108d98ac9091d37))
(br 77
(k 5 8 0x1142437ac818320d0840413ad8327a2218abfe1203591f7064b22580e38624937)
(br 64
(k 5 7 0x6089c988d6926c8360db7c984af4081868d943053d)
(br 233
(k 6 9 0x9ee6451d06e093fb4ec7887e10286c27b76278741fce8463c40feb995dc46fbb1916c14a48ecb89202ab8dc68ab8028f97fdcd84243d3b0d)
(k 7 13 0x219f9b4920252449cf570052e005cf1efc069e824013f90343e4f0852dcd844b9f8016b493703f5e2047cce1a1fd10d3c0c0fb954440b6def129feb03eeb6224e0dab5296b00c1a7a863fd8fec2cab82f5c50bd55e3cc5bc715c140f5371844f030ceae1d80f163cc3f3703fbd62cbf882bfe9381ea0eb783d1b817ac5b6f270fb0ac0d124fd40d3f91d436ffe9)))))
(br 154
(br 96
(k 7 10 0x13e454487c631d0741d07cc3b260a0e074c2e20e838c803b1ac8194d1f3a431865bf457814d0122f1146f7641c74044301d6163010aa3a1d9b84d02eb8550f504c7df6d86240dcbcd7cc87af193303e5f20722c7f4610437322b0d7b88993af3303)
(br 114
(k 5 8 0x1f313a1375b780d6f750b11407630104711dbdc1e74c60f88e41f307d119)
(br 105
(k 6 9 0x1c195b1240fb08641e5424ac892c70a8f868019fea4832b63fa208ae710c87236cc6fa920a4a2058434b1688868268b6c7d6349071d)
(k 8 12 0x12467a60d8b09233d301f3de150d0300caa44ed849ef0e807be1a672903e20314a081da70f803893313224d1195b0330789dd711e479e90f27ee5135e6c3cc1b89836339fb81b3a00432a2e2825a03e42d79131640d9d0cc1ae282060d8ec511dd7c85a838e8ce1c1f124c1c0c3b2980f361e620b8807130863e0b4101a670ff0ea4ce9488953037726893f48535107467361b715b05))))
(br 174
(br 114
(k 6 8 0x1c6407630841d190c63a9e6e21e4128a0380e7e21799c424740e8d902a7bf21a116ea21fd084cc454ba918e8a1d1f)
(br 106
(k 6 12 0x6c9f1d14eb194480fcce24bd42100f3012aedfe4ec24d1d4f16397b83f1931cbfc260be239eb1907096720bdc74fd6e223fe0cc8438954142a4866d2c0c8e9142534db07024214bb747)
(k 7 11 0xd1104db13051a61ff294b04337e90bb3bd768a69f81d1ac12bd43d92243e4b1f3066ae35dd86b490a37ac23ac60631f3ff3fd024630543224024758cffc05438d015d8676243d486260d652321aeec4393144123ac20753fc0f52f71b3f1ff22436c166c1082819989dbb2286e429622ef442219cc4236124fec4327091d4707)))
(k 8 13 0x7cbdc0731066056d0be4559f17f832120d13f876b051d0cc630ae3e1d1ff07f261faa04751c1c6b04d1ad24cd1cfc0fcfec335fdbb1720ad6c67a00a09bb636d890127a024f51c6d0123f28cffebcf4bd40f53b5f77a0913a0e7f12228607c8e0e1c81db45713aae3e1d093b6b603b6c49181fb190c741903afa867a0ea521a07c340c1f6eb8824099d43ec378f97a82b68051f13bb606bab785a450121a8d1d6307e5f26f19310b))))
(br 122
(br 167
(k 6 9 0x130f76c141da2a2457ba053078701988882b19013dd0f104a260b126a375c403312582b312582b3125affa7c815eeb88066245a58fd82b31370522a17da98527668aa82637030517)
(br 187
(k 7 12 0x78fd39de0f71fd097a6259e94c1b06e54155da93a6531fd090871dd702b438e8de78360c4746e1b09950707f40c1da8c7f4e534c7f56439886e4749414dd0c4441d1a6123fa0489489074b1703fa066a0d424620749414032b0b19)
(br 197
(k 7 9 0x2792a7ca541fd2783fb206153be265387f461128e8581d9500d3cdc058ea58285486c240a1604854dc963206f6e5f63b049ef0b0952c2407c3dc2c0f75b898dc0c534a80b1d2587f9da3789fb8112f93b41d46df237251b0d)
(k 8 13 0x9e2780b595393f240c0049fa85f4dd81d2b07610124a073707c3fa4f030501d31171a8b21d0b1903e260d958440ac743e12c20f5640ac3c5646c0657fea546dc1b078290e93c6c3c4dc08b380f11b022620e07c866dd6403958f818688913a391931110061a0e9b912192b35056c60e83e49e2028ac963f124603e60eb78f8280907c938227a0482709031f0d0c418b38063e0279565fc4792c8123a0a17a9bc1deb2b190b4d))))
(br 167
(br 178
(k 7 11 0x7a57ce088713d2baf07e5bafa80a451260fbbce260e27bbad12b810393d2b0f30e53ee983d0f7a54cac142901d3e4291fb00ca629053f05276139ea5a482243954740523c9a08422b0acc421548fa3e9381a4206125bdc139300cde6ae760a2e41131d7eaf89ce01b7ba4c2bae22c4a6215d13f37)
(br 154
(k 6 10 0x44c432b01d872aa283a569244b74027ef0d1274c7e43e4ac0f917995c3743e5ce4d140c4487a8fa861587e03520579286450300457028fe24ec0fc940353898737)
(k 7 11 0x6582868c9ee847cb4982838131f704c56e218cb90f31305249e83e8fb926590cd80aa9e58c6230e6e07e14130af026f960fd9d75e2206620ea5282258fd242ec0d8c051fa48960541014960fd8c0c051f92d247fc1f976969225a0a3838a99b0fd5425a3d51c3255415b0642390c848b67d486e833610819a10fcf86e4107ec130d6343033101)))
(br 117
(br 192
(br 175
(k 7 11 0x353f00400838298819070f0072509064bc409168280e1e25cbc419628843c2118ab281514382e787d81f8c4fc442360043e75fe37c97984d087343824bc40c97c8320e1e1a82dc80d150345faf8bbd24078d7300f4900636c4847d1798481ff058743)
(k 7 12 0xd03c6bda03f2c036c6a4055c2d0c4046a2e6bcf21e3250ae65c04e9801e78310925054d06a5e20249414674ab146725e58f03c3f0c684058cdcd7802b950cad380f050367f427280a9a02c2e33721d9f401e3aec6e873c15c14ec254f302e33720dd087a8028dd0a19681b070d43e838787886ac83111078038dadf9c311ff174f))
(br 187
(k 8 11 0x172792884aa7df01ea31e1dae45103cec3d44e5a438092511c1f4f1e013c69a1798121f3d11900ca8fa1b007720ce89057e4410f503c9cb5644587a89c46a7f8074ff09d11cd0e1bc5c3ab78793a48439a85c14168398a08258706a72320fe1e5ee47407004c42517016bf2438645ee40f0880e07a8407d16f111d04044deb8b44a2e1ea148410107092021e3790f2e11de4644f10117274b)
(k 7 13 0x2383f2ca70ecb41a0238c3f2514d7287e094241c6a46f287e1f8383e9e3c0300a36a65cb39680fca185c14490f0d5901ff7387ac844188f998b52110b52e4d80fa2060786ee8ba786a218bfc0dd082f725e27e1a91e2f1088384801071045c129ae3843350b050fc1b090437e1b2d311d0365a3f1964617b9a21f6a1010705a1601310044eb90f4b)))
(br 197
(k 7 12 0x5a0206806536eb883c40f93c0cc4651c40d312db11113c170056c3400ad8026201804d71c0504a280c98a18122741cc40404da8fa4f10d17111b00c09004ffd6a17a83afa0a2e00dc41e202a98030f1093501a060680dd4c42c16b881a81ef87881d3501fa41682875c44f1460f1e21e2a626012168251c041c6216e360289d1bb507015b4b)
(k 7 10 0x702cc41642cd46202cc7afbc099a832004447c4ea638e05c62222b0011173bf07c4020046c011115b983600849fab0831111581a010c85a68e8311f10788174b268a609a325004015b04402620d9a8354312c194d015f5c709609af4b8621a8c69c0fbc027723e61900ac819174b930960129afa0221d4c1b0914f441494130483e637a1c320a011b070870553971d45))))))
(br 159
(br 152
(br 174
(br 175
(k 7 10 0x232fc198b70878129b826ba3f203f7e5e20f89ab8230fab80f03dbcc941f12d0bbb98d84609f243c8be1054460bcd5c0d731fa109284bfa11d5c01f06de64aa1771b07c1e32f20d849c7bf0525ee03ad8fd82a370de7cc451b8dc1805a6efeb7e9a458b21)
(k 7 10 0xb64d07e8e1356e4eb62a3c9183c3b5eaa43b5eaa51c2905a7736548d8e10f11848283b1f110463611a3bca28e901cfc4c54da88a36b64d83e361ad1ceca4039a41e07f586e69131b29c292dbe94e82168c71bafea69162d1de43b0372d0ddae0d1c2b82b6f065e217aad4831fa700e8e1b82d37bf1731fb1121))
(k 8 12 0x3a9693c2c968569e4e0f53e841eba8347da43a837045b13de51c1099827bca38ec48792d2780e42068f806ab8cd25731b02b0607e47c3424423a03f23e766622ee304ac0ff9df6c748c7906407ad28ef2ffa4e064841979830f8d21938ccfa602ba8e3391cc24ce1ab2038320e6a41f4c4583ba83b07c24440e4c4b73ede1a56106e32510e482f71140eb60a2691c674c8b02a5dd4308c25d39090d1d0f))
(br 122
(br 167
(k 4 4 0x220f90e22160f805a91517)
(br 202
(k 7 10 0x182b201dd41a56892301f0ff06b98069d8fb3856671d49c671f0f1101f045bdcc6c1f07fb4230f9295273e10907c1f75449d81ebc83c390a04c16ec610f48b3f37554a141c0d8268c2fd39e986958b8024bf50e0b7607c446b2f101376c7de77c3e4940f8476c1f050d0b)
(k 7 9 0x3a1e0766c2ca3848282211c443c2a4247c22050b1904405e681b651eba8288ea91905b9e8ae181d21518113ded1b0b22248c7494ce121aae3587a1248c241b6782fae0e03c6c124a0a1c9723b1f1945)))
(br 167
(k 7 10 0x647e45406e1952bf152112e1ee58d222161c89f22a2f0e0087c66b28c305089e9c83e1dcf47dda25a761260ac3dd36ba765a820d63d3b1082e576f390849725c3ed065d80f70ff5d273b2d2f5c20edc3860a2bb78fa482d3b05c238b82d3b01052137)
(br 117
(br 202
(br 223
(k 6 9 0x220212005e465112121576571f9b79c93c6397413a4e19480083a080e92120079c00f3e68b70ff06d741d948c1298842526515)
(k 8 12 0x1203f2c13011b16406cf95b780e1c899940843fcb49e822206c3c11db0d636bf08f351c1585057652946c8405e46b1dd9c04873796f3251e59d64068781a22852b0821ea04c7e776518a5742b9a28d741e0e2e22414085cddc441b0566c560890bc809382d4732c8e1965a761a1ad3d4130397f913b6020a658be227358234fbcd492143cdbc3ec01e0f961705f351c038d844e681dbcec341785b9))
(k 7 11 0x2425efd04b40d96897232352e5b7e8e1180f1d25c5c23a10f501c1797469391b06ea46c28ca05b7e427904e886b470e4463c8ecb49d24a70ec177d2301c1f60dc18ee35839396a08099602c7422097243396118cb054685e6a38caea0e85a361a508123f03f191d4ffd1085421f938d7069211835822e6437e1b2d410157))
(k 7 11 0xa40076cbec1d808fb80109df002732fb0123a111f76fb0801296b1f00a4279128360e2ecb968ba05075260e9725c970d968ec23cfb1df4048c1c486fd36491c41c0d0ba4e838f8ba276d40a0e460236002460eca1a72c161386ccf250132c160161007830100a3e1a46123884f9703486fccb02d7e8e5f9c4066c750e2d6020d1b2d57)))))
(br 171
(br 152
(br 200
(k 7 11 0x4fb1ce091b0eb6fe0f30403ce9d40680c122d9d49db07f6ea1fdb9c1c0d5b0120e0381827077386a4879a8d202813695d1242514fe03ec0735490356c3c8c069359d41270078698ce9c835099c803069aa4ed818899c8d635814d5258c9d0a524358199a1e51dacb504289686bc90331750b)
(br 180
(k 6 10 0x8713ce5150f311c1a7fe054c4155bb1336910434e09f4f427034e4fab6fe2285ee17b868aa5a1551011d4aa225b6ea0a1901c123b0d0f)
(br 195
(k 8 11 0xc8eb13630b03416fe034c619eb18c4c04138c2e2a69b0a536763f8a6b6aa5a3f8351f30b31c16023e006cefe9e0c8933e9e801c7036e4bfc356e86bc607a984731e1ebef5938fa24d3f6c427a7ebc8fb9244a4c3b64859d66bc68e01868f5adc98fa0241d9b01b08b7acd41c3c3516dfc47983f27eb356383f270d41ee43c4717b9a40f22e38083f471fe834dd9741e523e8d4241c01dd85d353f136323)
(k 8 13 0x29918487863eb31502a11b224c66487848684f2dbfc681e2382c1f0232518c7b604d8c1aaa968322a9a0c855c5350f04581c1230103c009a53cd4246078014f35091ef85ea282a6e460f07c012307e6e00db87d293629d2a9d8a29e78761529f68373f0e42a124a9b1e0042a9a0c66a021e08f8202463a02cbdc23470d40f2303c2da411d08471ea08fa40fb70dc1c6c18a68621e160226867eb0f192d0ce1e05b07690f234f79))))
(br 117
(br 158
(br 195
(k 8 12 0x3c00c78ba362e92852328caebb6077250e8e0195006925a8a03c174729c06940551c031e0d96bca1da405cbf40c750d0346c4ab681a2e1f2877f05c359f807a897f8698e03ec3dbdd4fd40687ed80e054940e035302d036523455d405f8ce6061a8e1a72d8234e380ab8facb338361a27d1c6a718bd2836438e7071b0f500e36e29e60788a22bf69fe81ba5b106c139a0383487250f51cc5a254ab882b8ae9fa62d28bb9996a39e1f63683c328789a8a6b7200dcc2d79a163)
(k 7 12 0x9e328780f271682e9e06099ac350ea8edb31b581863cb0b875a53e8783b4807e2b983607c080f9f03d4e2ee65602e06ea9e1a0381eeb1a03c2e8a0d03e3404a6cfb92025055cfe023a1f684690367e0204c6c791a3055c04748d08b1ea651046c041ac3c9c9e6a1692d79))
(br 151
(k 6 10 0x520524e6602e66279e2edb81a0c832fe14d5c5ccf0ea46914c52e6931b1fcae15d0ccc21e287f439333b984d8ba4c17240c7f51)
(br 186
(k 7 11 0xd07dba832020eb2aae4e8fc64c49d3a925f42d0050c14db601a5453f8865122ab82c9802631ada5ce0098c6281a574ad23606be801ba94da40329828055cd425034024e1f46927296b38c3a829d94475792d67)
(br 109
(k 7 12 0x828470300a186d4321c0643330dacafe0961d52fe6dea3f87fc311af686a065f20c6140192862a70f461ada40b6d0d20b5e4034339131f8060d19b29aed8724e9ceea6212842b9ae8b40c87331305c750b10c5f2b735656f04339310c40ca1b6c98d203e595b40241f6be23190f455c319cbe864c42c4ad2886ae7d354d)
(k 7 11 0xc4d20200cc61400dacc42c1d228578f7900295573ea19a8251f909c35bf5110c1ee19df6ddda7612a82d60e464429cca988196803951cad2ba18c281a6a058450b067bb966bb60d262162b845ddcb18c5cd414058181652d60066216068ccd4ac0ac5c1d40cad1a6218862f2d6163185c570b095ad122b352d6f)))))
(br 122
(br 167
(k 6 8 0x8858310b6f1bcfe1115437ed81858f8431581a784e190adbed46298561373030a4a69d16c5fa689aeaa886118715)
(br 111
(k 7 12 0x2c43f4ce08c3d15090f41e60a9c6bc0e68c9c3dc30724e3db7d309c2224b7f781958621240c091440d847c3a939248c139e8a8cf03390b08c760e55ca32788c9c05817ea7db893f68f818984607881847c60714c119f895db82a4f0589f2603e5bc01f18291bf803188583e6a01c148da400626460a4f571b)
(br 188
(k 6 6 0x4390ae64281fde56429146711d30223e2783e4c4f3fc28d83e18ef852d6379592634c631b3931050b)
(br 195
(k 7 11 0x1146f4c235306c9abaca036c3a67a2282aba1e92584247313c0db2825fcf8c4509d18d31eb8954318584a69287643a984612078690ba2918d8383fa1dae8ea2998e943e1bd4d0a07db1f7858e24289de9755d1b07e2ba8504d735d53131140fc290b2a9a07ca1cdb428f99c4288b9d3885134fd303)
(k 7 11 0x1e126a626461281602d3446546b158221ee3fa4f031cc13a32a5da0549fa67b6e22816f23d152163e9a0fac46b1743dd9e16298987e81e07e8b812791584c8c1c1fd026469e0c74a0987c91a147518dac2dbc0d5ac2d0c0b0169aba1fd110369)))))
(br 112
(br 151
(k 5 8 0x66619866ab621180604574cc5c172dbf9580bd19f54c4c2305c46c67f1b)
(k 8 12 0x111e42b0dba98c2b17351e43fd3581858bd38b58c46fc2831df3585871270c9587b8a29b00d7d5d3b016e2ab62134d05d0a0fd1a82e5b7f03f4050b5700a161480c44cc5b0d4011bc142d5c155744c030b339d00b5d030d46652d60ad740b031c4baaa3587f5d2b1b2d1f04705cb0080b82a98ba02260b858b6fe0075d172b05c2c5d06b0e1865ae25d1b0513630d6ba790245b53051a40e9746c141c1d574f2d214d745a0a06024740d96836fa2b05014523))
(br 167
(br 97
(k 7 11 0x1e8981672398e6a62a1f04d3c059c823f44c56e6a62a07e42c7c1467bba262b4f4307e02cc40272c67f0c451b9f4cf40f98af9865058ff9fc3ccffc44111c44ea50c958fe170c7ce6e97dc3cc318fc916bcd44c6b114d4c9310b6f)
(k 7 13 0x530695876161e2154de2d1547c2c141f279f8de27e87eee610dfc66d3c05f9dcc7d1f915026a61f04c17111587031d8dd82aa62947cbb7d2d1313c4f1709a1fa6a7e1f83fb04221e7521f5fe1403ce0029a7ee2b6aa0f42cbf2d04e5ade618050b1a444943f551f3b5d))
(k 6 8 0x19cac16329bc3e2329bc3e206899fd8b8852f70549e8e07f057d43064cbea869fe07c81385c13904416930f3d))))))
(br 156
(br 117
(k 7 9 0x62425a00919fc1680e72de2e8c4858c11cd8630fb514d0114d0229a5f7b6459586a310c6347118959691aa95e974750223ee2b3931153302225ddcdafe660ba882e1b5fdbc31112b4f)
(br 167
(br 111
(k 7 10 0xe80211510727a2d3b0ac0f8984216861103026708165fe62c1c30b4ec2b032fd04c0bbf0560b1908a880b1f0881de82614d24daa21e8e45a760f4e40f3408815110e7858210b0883d392bd307c3d07d7dc3cc7f81130305)
(k 7 10 0x4cf4e407c81a78051593c84aa3a9d9685608a34212b2d0227a1d4f06226038c40c7f00c453cb1099681131044feda044c4b6135d15055307dd1a1d0ba3ee7209a34b49e0f8639e008981f0b0f904e0415248621b445cc9ebb63520717f6dd307eaa24090893a61b4541aa49cf78cd49b10b154871547db4820da4f5e8103130529))
(k 7 10 0x4c0ee0a1a090b0223e4f2b3d0561a1591815af8a68e85115b08a22b231f0290551034ad3c4f00a02ae8745c0695ad8fbf8008e9181b01148247d15040a42d340915864018582bf8058182817075fc1424268580a0140d34ac3584050563e058e868a83f8695a781587e8741d4d0d00c1d0d2fd0acfe304ac5c2f50b05236d)))
(br 167
(br 117
(k 7 12 0x179f8312fbd78050b810325c4e0589847052fbd78d947b108e1702521f9623a43027d2a30325e0e0a10c9ee0e3506a3b7a06994653fc101aa2769d86a060a0c82616629a723a457b3839f8867053b0073f719e0c15444f3648057ff07da880a769a1ac5fe7e311c4d63107705357a01c7ec359dd7ac5020a425a0d635bf33f0bec439531144211dbd0623f43a92a442510515)
(br 111
(k 6 10 0xbd0ec060a077c30b211d80393f681ce8bd030449217594ec35034d014171885909c856109788c40590de803e90387c588584c841438afd44052e9d902069a5a18974310315)
(br 99
(k 7 12 0x1620ec218590ae9c87e410ed74b4432080c3a2a8ed747c10ae91c02fb14097fb05ac843f2e8aa18ba1509eebd5d1f11a9076e6510e7d228a69687c810763fe039ad1e94d2424d8d653aa44d54179f9dae8039f8a61fcda69681fa3b590876551f490b1475512aaa3b2d1547d040b01c1c51cbef5e24e9605ac8483084ec7c53150305)
(k 6 10 0x1c205816d63e2a8ec1faa8ed343285909c81789fa9d54af0ff84ecb439084b401858031fb54978a92f006432ad3a69c804d0607a4b42ad3a0ca95d150553))))
(br 163
(k 7 10 0x2a2948520e8b6148251446747c1d89ac45888814a42102243621a5a0145226468209ca408ae8748403b294e01c143418cbdec47484538061a0a1d12e192fb1388a69c8055f300abe602d79f880d05512bc3eaf98fe4daf053b0be60a1fcbee221d80e1a0b5e15c9eee22be18571dbfb1212d0740434afeacaa70fd82d138182d63510d052337)
(br 175
(k 8 12 0x2696c98e20d1dc6214b5908ae3e160a626ae014138e2dcfa29189a25f6416a68c8420b71c22048ca6ab807a68c81eeec6160827f212d0ac98920d71d3e82025240501c25055c0cb032e1efe466e119440f03c846b93085440f03f1ca7409e7048c6fb07e1fd25101c07248791de9b9160590861231e42e6c8105a88ffe0fb0d072a20f854721618441e195458ee1a46129a01f093f1649624216088ae5a215104c46ed838204fcd5bf47d2f7c103c0d81c723052f)
(k 5 8 0x5512f1e41584d045e0a2e8cd188680a1253674255c01eb7a1a860928613c7052f0b1f)))))))))
(br 119
(br 165
(br 152
(br 80
(br 186
(k 7 12 0x1863c970d43413d6cd6c0f74338cc583a0893fd6ce2aa3c5fa9e0ce061a00d9c2427df98445b381adb7ff49662b865248f371ac0d3d25ecc115b6100a0d56d6632ce2aa7839673be904f2533812b2ae12e76128a0a9bbf9f187a1e89e0792035d4168c19c870c15ad0b6971b4659c245b115bd1e8b03b7)
(k 6 9 0x1aa47089e822da36832b21d0b0044753c4bdc499fd806c514b5a3ad808010bfecd3d400ef4e7758682526741959802b7a244833890ca38b23e62386b4719013f35))
(br 105
(k 7 12 0x2c8018fcac9d807881a3c1ec7d49556544459c8b22a0371437c383416d41aa68b2ae370b762b362b0c78e97697000acf19fb85b551f9308b72d518f11a7a761283d6fd8f1644317cadf5cbf42cdb895b324d1b781a284719118571d0be4642c065651ca9110f67)
(k 8 14 0x690c9d550768e0aa1e88a2b30a9b80d51035540f51a8f4ed843b0764a7e6185449e27818aa760a13c0c1bf2aaac81e0c8bfcff42aac8751c22cfd208aaaa21a8f4ed345100d145123d1606cf6e0c4640f51190f54c32886a31551d0897c84c949d834c3ecc7f8a2a118221e5480adcb89e308e9320ec3584067f201a221e28ea8a729068e802978a184a40618475541c4758406b61280652289aa5215544b406c21a0a11c64460e8588b2b2382f519110f67b5)))
(br 122
(br 167
(k 5 6 0x889d38b28324e6a0dce24b6512dba112717)
(k 8 12 0xca1ba98a86e4d2d4c24b1bab8493b450901d570b18458849da28dc941942caece04b4d27151a62aca1b8259da48c6cafee5af784dd811731b8150b0543dc65991bab81d0b4d13c768a4a321582c1d42e0a6e1b80a9a2a5b270541d4be43cdd94670ed1413a28b913a2f7858adb30174313a2a49b8481801a48496275044e4936a0c4440c959a8564606564091d0b4d0922580a167a4e05da82d7bd247a164b09570d))
(br 117
(br 192
(k 7 12 0x2819881881aa834315081e31554fb570115f568d98fc598224f15fb55ed1540fb318a7d8ca5c4900662721fd8066207fc9e27fa43a5cfecd6cc2423224d544ee89e223053513200f9c8a0561148b8061500ca40101b09a9f85f5249a8489e2116c28f67e306bce5f203c4346797b70f65)
(k 7 10 0x7e4bd984e01f3a65948f0062e9e27a88282a4a0481aa24f194542aa89d29e06b2064d4cb0b194b3d103d24059c12e7f2520603f17e7651502aac8a4fc622e9e6604835093f024c429459a28f09b30cc8f13ade5c27a9f39b29d490cc511394c6129979965154249aa181202c252463460b4c4596ca5c3cbe499092120fcdbd94d42d314d0345))
(k 6 9 0x652d8ba781fe9faa834ec3b062650235ab69e1f80a4b0d3b179901490db8be4fc5784f5a2e31a18882dc3cf5c1f23d651ae0d0c9a83f0f917272b03))))
(br 159
(br 125
(k 6 9 0x1aa92de308a9964f1964a2a16c2404928a80c883f03ecc5402366ef9a1219c441d931183a1e0aab4128a8495a07d78c266c056cbc3f5989e676537)
(k 8 12 0x36dd6471188e1e1162c04bc4c9b883129c4840d3b2f111b422948030622802ae42873724439f35a41d4e49ee3326e0666e72128ab68880974c55b4107ced2026ef2ca054dc128ab68d237033ad868cee21e458b42a025e0ab6888ae11855b42d0724a2a1c854040056c9c0356c9c3ec39b90f0e413585c56c8cbc1780847fad8e494022b223a1202e4216a49d854034860c05d2424ec170fa87a1a047213d1733156d0fd))
(br 171
(br 155
(k 6 12 0x3b2785414c542c5601e561ab783e49cc60263cbaae3ea1d88c9e024f4543455054eccdb42391)
(br 105
(k 7 13 0x339b8225e019cd3717819495fb1ff0f882e5b7f6f11e033703fb78284f1e3a5e0bc0645340c40cdc0fb8b6925d0fc6f1e3a5e5a46a1c00ad978450534bc9183d0b16cfc4300c464459859676206e9b6801910fe0f5b272e966da488897803651f97603b33715)
(k 7 11 0x711883c3f1a83d240fa928471a2fe0c3664155d5501aa247acd06aa6e2d8f4992bd66066601627f6818229c818c989b8b355019e30d0f19944bc440c80d570ca8a1cdc19ebc6627c88683ad7e08045a0785d3cdc598042c01a1c394b222a22055b4190e7510f0109c992d03377965)))
(br 174
(br 125
(k 7 10 0x450f3f5b0a4490d0a9981da29aa2a1f9184836443f2e99a1a2ccd4b3cd090668e006664e525694434910949226b08e82247d5095b2f01387d9848e36700a2e18c14d49a16ece1ea1e722880cb433b199afe319072ab7e7236537)
(k 8 13 0x3b03dc0c31989b88a22a9c4d1fb332f0324210ae9660a93ed5c1fe9adda7e49046cc6441a4939b86e1c96c83bf0525fb37621bd9831771664d312dc980d4d3308f5e0fd1e048d5402868626ea25e3a19842ce2d856441f914dde41f89e21e124d534cd77371d65244914324444ce05a4e9a232445a2207a1a2827152948c0169a7215814582b2a6e22d4408a881fb779139122b62a0f0b67fa47232f1d09))
(k 6 12 0xd0ed74cc0168a06626e0c4dc74511a6de112b001d98b47216de2345046da371d090220b331bcb8860b155742301a562e5988c3d150b6d0fd)))))
(br 125
(br 159
(br 111
(k 8 13 0x4f6765094b465a904f5b251b0670947d4163c2a0b5845d0fbb3c9784246e0a4490ff11303aa1331e2d1fe13b3311e0e0b577cd2703837325a038a44c1d80a489200803535a03ead32761039247b18474027212077144f398021d57251b5b2f0091d338889f2616d022a0823f6223f960364ab61d857670ee7e3aa123e032248b840f7b43d1f7150a4111f70a4bef85cc24997843d15890920117ad81d0165026993f929b5ab)
(br 99
(k 6 9 0xec1f707c41f91369153316c0e81f5b5012313026d64087d56c27598b31ff1cb5ae8136b0bf2d3275b61152f0245e6737)
(k 8 15 0x1790430b285e2a3850409558cc543f57424c46015b0a978ce09370025e330753db98d82401199db08093c81302709f9ab81f509015e4bc9411978275bd68474f7911b1e12aece0241f527bcab8f82b43fcba8e7607fcc91da380982011705ceb08d1c043ec3d4172b9841705d977e8e7b0ce77ab7213a031a4f13a02d61dba8dc6a83d41fe76ba498473da7bc80ff6b3bad23c6795568ec249c1799d812e627af47767791f45412d)))
(br 177
(br 111
(k 7 14 0x541ca8a48222308e4e4400b28164a1b3847f215dc360b51490d44d7704c06447c248584903c3bb158535cc6f05510021e16720bca5ec184dd3441194dc0413182d90118b6a1eb65e4619504547409a98a43e19e0a2b4a60a72c21fe11540ba8874bec2fad10c3f7146165f6e60dc5f6e20a05a244cd48dc16b48400858fc185b2f1533)
(k 7 12 0x35b30981f5115a264c94c1fbd552183027ae378fa80fa06f4baaa578c2af810af4f54f729d689908186a5b09f25e6d716e06dc14b025e5cbb9a5ac13350fe1e26b07dc1f1317e45e25e4eb6060fd98ac2a10b36b0304c7f5a42528eae8a83b824e52429a8b544904612823a02e14bbcc9099c181517e5064c2b44c840b9944c173f15335d0fd))
(br 165
(br 111
(k 6 9 0x16e360b888ce1601fb52363e83e02220b570c20a4f00f6147b2b381e1459c3c58cdc01fb7a1b828ba78540145e64eccc16c141320851615b8f0a8e81e9e1c9040f5b672f)
(k 7 11 0x7889780ae9c081737104bc140282fd2aa0145d051499058351903e9c0f50b3c352cc3d558c6100d043f5501ec2ad00d5b1e12ae6e468ecb603c655411412f672d00fa704c0fa7630070ec49183c165ece2a80a732a80b9faa805ad02f039e2642060282e7e7600604c20b8352f2103153329))
(br 174
(br 111
(k 7 11 0x8c6c16028471e01c8cfe63833724c308a4e42aa2098095e9820ac2b6465e128362a049ab063285eb60a47220cb9a163b85b41111944e447c04898168201e61e0fe35a4202a8b8b29bb395a19c8f5a4224aa8aa0e90b885a16cb4df39710be7704155cc7d74131445b551d8264272384769a082ca490b212d09216131f1045d2d150533)
(k 7 11 0x761d81d55394d076aa0150d24063e15a262483f6b371ac72baab062a93e56ea8980f309b59b8186b3f3b21184bd1f97a0a061095a0a07f064352ba2a2084d410915a0a28b887e28b8b28821ae0cfd5423a68075a01cbd40f50387c1849b80a2f484111f3f818aa01c08034f300ad60f55a70056b551ac3c1d2383372967))
(k 7 12 0x15d220b02c11c19ba447406a8866d18498c2c3f418c352237514f084a60844c2aba0862626426fe0eeba2641110553027066e9e03b1fc8286eba92aa0d503ad211aa063e260281f135bb8d57454a45d0fb3209efb329fafe3f9b83ed507c645b1cc474f0ec1665fddc16d5476fe6e8ab7a394a3320aee220a44c2d4ca483e384bf4e105213d0b0d33)))))
(br 117
(br 111
(br 165
(br 177
(k 5 7 0x2a308e8378675c5d3c14030064e2a35c0a0b9fcb79ae05194f29)
(br 159
(k 4 5 0x522e761295aceae0be2d0f3b2f)
(br 186
(k 7 10 0xbe0e4033fb5f2711243102e6ce060e019458a0073abe1d9aa5303071f44cc6ba968ea0ff65590ea063aa3c060e0035f9d752d05a277565675707f6924caf8ce3e878843030ceeabe9ee0e1d564756701c67b70f16563)
(k 8 12 0xbd3628c60b05712193567023470724c46da2186f64ac80667122c876154999ea9aee87f310c460e8e4980646da074bc13c544758c3b01999a82a1a89351072f0ca2e00e8c6112c783ab8db1ff36804329d842066a6c8b9987983a00c5c3a2533832cb1bc5d655c030065a6a4490c1cbc1d926066d042066a8600e8c86369f5bd477b7a90f640a95c7ff745cce74cb0093c1b0a65aa23a0840c813b33e905))))
(br 110
(br 175
(k 6 8 0x528f23c521b154369e1334636be289c499334df666f6dd8d96c1877990bcd40bd862e8c1b57d563c264dabf1e4c9326d5f831b39)
(k 8 12 0xaaccc06cadbc5a48af86d271b46d3d642113ec99a319c572ec780f469a33909c8608f983907fb0c7cdc56496be25876b23eb39684cbf85f05123f8a3270dccbba7888721d96823c3fe8c720ebe3b8d4573e83b38063b85c29334fab1461a8d81871034d05ea21d80d34b42f2447ec3b09c0d357c13818032200836c61751230579900db5fc33174f5907d21ad043063612636c35f1767ee1b2d3b4b05))
(k 8 11 0x259dbecc89c25cc81b9d03d5c60c1fa87ce740dd4335f49c2c9fe8961ea14564349da5e6ba8ea25becc8591b07696ea0e820659c2c8420296004659edc0cac83b0133a5968be2f8781e1ea73802fe3a8b8754177cd0ee9f7324eca0512f230374a334f2ace4a44b61916a214a0eac28c78daf882150e2024bbf2bc2a05d7c2325b98be43063613e35540be08290782a0bd271012340a0385ef41eb2a25a25b0c18c3ce202a2149864e8bab651d)))
(br 151
(br 165
(k 7 9 0x17c9f5cda3100d0a0c888656d17c98380c81939260657cbc1c3c328c8266f5518180a191b2de19ab1bc32c60e13952218714f5c0389db4274a662e03801c0f464c2262375642b450880e598c40e065e1e1f8144107063d21895c214507031da7e3133172d)
(br 110
(k 7 11 0xba1eac0932ff60a3bfe68ffa6b204b051708a08522d2186711690699b5908eac160c1cab2c90a69111af0687029479b10736be1564e2fd753590503053af2943a7e6044ffc6528b82c181787179485715c445c2aa0e941736f1a1ac8fe438533)
(k 7 12 0x671dc77b307198b319052ee664e34c1c06362899c59af9041c67166140c77006aab2665a2589626b88c83191fb4a4cc34c6d9403ce557c4f060ee4e8226d24278f705e770bd599e18be03d7cca52c1b689e5412c67b4820bca35f9b8d1b2907007c118c68cc22df805211b4b284190bc1c7f8d5100f2f98d55592d1d)))
(br 159
(br 95
(br 175
(k 6 8 0x4a12c781eece1e425039cb788cf3f061aa32ee0481ea08d98c878721f9012f04a12166fd7af205fa12e890df80ff211b0012f3d5098345)
(k 8 13 0x39a28860c1b150024f5179982e01bb0be451b073b35420c9f6d2ae2f250ec1c108368b0602349c469bb650b23f20e68adf30612a0c5424dd99b1a073b09790640e01064bc5f6904a4e2a0ac0a93d79984e6183d7c1cece50770169029081e17ab4b380324282035e2f9041e0e032ce4215c86b4730925458311094330cca41e42e0a332127f5514ec538763202084055c0f2f677b))
(br 91
(br 110
(k 7 10 0x15054153f1af0540e2b85404242baec0ae6b54575f256908a488a97a88a466d8374a22b49080bc8174f947846db3385590cd8be374a023a119762a04a1fe230a849f995a0389427546b05e7e72179182714b48a8081b2506c7425678153b8f8f701c0725095f05)
(k 8 10 0x9ca455ca847e8cd92af84217a6de55716003ce7203ce54b5e0d82802bf01c1dc5e94066c011b1d16ebebb0462e1087808721c88aafdae74583bcb28761f99c83c1b0be4957c47b481b0ff3ea280ff693b231ca4a2a09c1c6681fe0ebe0f07969e51525111241701dbd7c158d877d137b6c9454b30027739ab1964ac5450f11f921fe92a73050705cee45838088f078d231d09))
(k 8 11 0x2f60724e53afcd8881ee0becad336f21ee2cb21215e724219c0866bb65204244781f74793dc83fc944c5419f680236198e49c17fc15a11701ce5a48af20081c348385419f9ae29272f21224866ca0da2e664e05fa368f03e5514491b45ccc1decec0163c1c011798333e0bf4a02191729456ac0a84966de20488f0c9bc43cc101073904c1adecd5390f079f2f01cc592a54240f78700f32328320f720fb2a0ebe1f4042519279b451d)))
(br 163
(br 95
(br 165
(k 7 11 0xa1e1880802fa29c3c9c238c404050091c475535190d400b28782218808d4473283f25cf683878cb19ba0c9a80701ee959030501eea6b8d2308a321d11f2c2c1aa086a7e478482cb6606943c032a9880ab81e02d8d1200fa403070f05005d9239a8bbe35b8093907e40c1c3c640b8d2f)
(k 7 10 0x4b48060cafb54ca1e2a8630f272de29f0f191d1f40f19110aa399d8aae23f8480d344fb1787413ba4658303792305fb663075d41d5f0f0503d42ec0dc51e107041aa68bd58d3ed5c3accc84411d882069afa2fa2c278d783f63f214cfdf8fe2ca0d5c246fb015dc8f04d661ee9aaa3a134c400d05749c11d1534be7f0ee9a17a82b18c869210d631414d7d1101))
(k 7 11 0x744788875357c14465946a8c984243c2fc7974d504ccb1ef21d230d24603af819329c8273f532af888120fc80f3e423a020c8274f309f140fdf6a809196ab154a0043e9e3d141300f07ed19631122ec9c1d070f05468112cc9c9f070f192f7b))
(k 8 12 0x853b2d09c006bce6ac83000d5cda68859b213905c10aae6c057c1c145342a025a3a0e80c5583168df1d0023b1e8303cd0206be5288259559566a2ec5f6b432ac7615f4110e97805810ec38a8981ff17e76cc60f31faac1c033104dd29d5585e7e2ae6c1799081893053b070540aab6d040c3898198a19568f0898745030812f43898a87e0700d94ecd48932c329deb84ac08ad28290e09be88bae01c7fcfa13a53f177b)))))
(br 121
(br 155
(br 111
(k 8 14 0x9a0b01cac2c5f425641ab3d35ec772642c4f8bbd8171100b320798b85acab81f5901f50f85a583eb2072169627c7d673dcc05cad2c3788cd50f9271eacdb8b203ef659cf73166dd8c110a4026847c7b7e138f6dd6411854d0441f50147c2c0b858440b3a8563e5ec20dcc2c5baf89acabb69aa08828388ffa7dbc21c0a6ac808b8ee802fde3f281ad2b08f5f430b8982bd80a8867ddc1608e42e617d3dce6d5108282ffed205073e562e96663041bcb2391)
(k 8 11 0x2db42446c8826e233f545748c784ac80b958381d72e357c828a0981ee58442c2ebe15334b00b24c3dec4985a5c687bad2c4261202dd496098d0244b02e97268a00af75a095707411043ea082b7e96105ec01c6a8fc9f987fa4d052eb4ccb40793a5a196961e0f1a1942a9a070932d8d02e960e8a8211447b3d640a9a4a08a96120eda00b1fac93aa84b272f8a98224e64140bc981727154b413329))
(br 111
(br 165
(br 167
(k 6 10 0xa41484d546525590067a6d02609f785624d43c774038b83290b09de062d2b004352d2f02ebe6bd68945f4c96886ad408189828292111e2d6b8287cc529174b)
(br 152
(k 8 13 0xa444b9b08da3a81f46563085fa0622ce1a86a1e21a8321480e9dc403368d676f40a6258400858d40c143d718de3ac0dd423461e2746c7a0d5bec08de9120b46062603e74612687896849353ac167a12b21db1f420781e0787bcf81e720b7a4078fbcf8e585cc14b68bb49350bb49351eb7c83d9f50d47b7a0926b8e3d05614d0f4096d07bb21eae1e8090b6d03c413878a484cd41a9390240b7ff480ad9a30f031f)
(k 7 10 0x90d59c171f04408e65651c7181d645d5c04ac85e219026847c072841115b98f83e539fa9d452cec2038563e0882d9c0c08858520f494389394b08323d03592ec2a508a33ea0c813437a0582b080ba15d8f40c7d3416bb21bd84142c7c1300a1fe3601cf4a3092559576d)))
(br 180
(k 8 12 0x653b8255d079105a5e217e0830e3d7c032fd68982998410395d1f69cd17c820ece1dd0400c88eeda261e9b4245f1743bcc829699c2807cdc37a063e07ce644c81938e4ba3e9223e6e19d5f1f4ce3f80645940d23eff2201d34071f01246242f7d091d4be0042cce821fa9981d4f43d9ca25e5ab223c245f0e4f4274c97c0e59c752b0f0e5dcf4b41eb48044cbc4f9599c0701910c3860284e1ed1e1af802af80b280fc75c14378287dd784152b2d334b)
(k 7 11 0x17c8a140ac88036d0b5902fc1334285a04af8da03afb786a48958fac80d63c0f223e2e85a0603af9981385b6803222f8adbb0300c7f00afc78fe2a8fb899c283f9e848d771073ae12be2d02eae142babf8a1682ebf3ade0586ada1295403e1330d4fe0103e7b6165e0ed5f4fd7f01f26a03223eb217870afa7ceb45a2b4f4010baf8b70ccc01914b0513)))
(br 159
(br 95
(k 7 10 0x11e175f4362600e638780bdc68f608ef2020d9f98358088ae8f7260e822084c1e8485d174f2d20227760be02f71a5e3e82aba3847c5f8f05f83477dad05ed60f8be9ea077d0bc543f30a805270fae8ad7587f8553d45d0741110524206426be49a0838297493d4930741177b33)
(k 7 11 0x4f90db5d142257c3e03220f8e2be266b4215d03e0207c078401175fc3330910700ebe2f07e44044c0be8dcf6b87fa28032212f2066be2e07c5ee207abe8a0d23e03220e3887e35e3881fe34eac7d82fd5f0f9f8e18e1715786faff0b570c14cc4c91388a345069011f9107091100f88bd7b684e1b3ca099a01d1504da01db4442401d05140f08804bc07007a54117337b29))
(k 7 11 0xbe01004541505e61f4828a1af5d412d044150f126455002824e5e0a2640327553f7b00f00848888202db45e122a98e834e22eabd8b20483de40300f5abe09a08410107a412501bf83d644404818031a02c6a0a0941012079841494068d2f7b2d67))))
(br 155
(k 7 12 0x2505a290701b050b254114404ae9580a1f50b6d145aa0c8be4eaa6601e0c2d05fcf0d8b5149504070940f06da02c941f51a4ba4ada0a5d5930583f4727f84c5c84cc540bb2c3a9303a080faa28091f692503b694a582582b68076d5d025050fab68cc5419c18276d4880b698c80b5f1f9399aeaa811ccb284c0e11e12076908f09691f56d2959)
(br 111
(br 175
(k 8 11 0x8242998677e4882d5b3040a0e5e0157c562d8510522b2a20bcbe19c296aa8160b585de061054b57b1410460e4984e46b61857c46101e72bfa5ee2e81557615b4b2f0eede3f8057c5923015d84e42fdb52f30131f7395af1808fc8848461043dc27cf8bf4732220524b6a9613f4144f08f34724a16b165f61dc8ca37e525e2444404b7fda9e96ca01412828592fbcb50464a0b62120e56c305fc33114f9902f51cca38a3b5175f13ab)
(br 180
(k 8 12 0x1dc2084ebe032220858410b03dd35f91590c25e0084b220f68ead7c0712a2d052c2f80a5e660bf060183903e31dd44d34ce48299c28660497a59696e61d583e0247c040fbf83e02b3220785c174fd6985bc8af812820296ca2acb2160d9772b06206023e188be1f0159910145a1cc0c7c4e83af807c0644c118a781ac8532b8f6644f0307c031886e8bcc80e8d3f0eaccca300aab5f3315732019105f09012f4b13)
(k 8 12 0xee0231c00cf8e887a5fe3b8f766ac2c0f47e4407bde0756410b5902b032fc88626600835f64240c2c0333ab07a6f0c4ab3507a3ef223e3fa781922beb21a839038f8092c19d69642983e4fc333ab9901216138fe40f45d3f5c09c5d3f0ccc17918e3221c8b439ef85a723e66020f63dc576f0fe16911f0fe669e15776c31f1fc9c8d640c05b493c51d68139eeb8190603c33305c16911860e6602132aeab231980322b2224052205c0b21ad334b5f0513)))
(br 151
(k 7 12 0x20cb20945d592acab114b65003533305f05870170533532500c09ee40c946d19e9ac805254b1315054410823ea46b211003b5006d21f511008cc92b4bc82254bf82d5a4c0bb1140f0415fc8c7f21c9ac898ab991684b16a08caec25b289611c4eac7d4452eaac1494499885e2610f562e2341071d29)
(k 8 13 0x569b40041d7c0b6d090be2fafd457ad41092d07abe6d2ecbca40f407c35f130cc542f015c068c1c4d7c5883b6848418097c24ad04aae00a284a08822f152d15626024940e1098e024b574940e8a820242a0a8980978091f5024164a076d2911025152f002572284a0812048380d84c120eda108124a21c141d05140360e0901410a8085856c044cbc078482a42848be263ea2f8772341010824e2fef83119008471900afd87d83c4018507ab291d4b)))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, false), (143, false), (136, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x30010140000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.result

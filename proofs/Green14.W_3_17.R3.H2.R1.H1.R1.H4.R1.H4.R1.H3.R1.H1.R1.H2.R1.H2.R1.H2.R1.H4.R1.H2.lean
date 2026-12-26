import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 18195 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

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
def choices : Nat := 0x22230680e1c1710be609070e80a20f743051d2fe084020503698220ced0504c241c7f869c60c7b3e04b081cbbde6e519bb1b64b130c450180db45f82c0b089d63b6e855ce437db69702960bc45e2017090648b74355e0ea29879f4ee6f11196f218359983d200a9c4e66f8adc8351d0ddc05d44b408271610b470a9631f53c361f938aad92b1e19e543bb34b8bc5d360923c39231624c6a1b4b0b032914844f491d08e8f618d192b753b5ccc6837af8d45028b10c8ca252696c59489789a631f2b19cd251a6cd2b53f9d57ea423281729859168dcc05dad0e0b36299cc05f2da98f2575e9cd3aab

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
theorem closed0 : ClosedState 279 (0x40000030000108000000000000000000000000000000, 0x249249609e40000000000000000000000000000000) :=
  (br 134
(br 105
(br 102
(br 160
(k 6 10 0x31a3c04e3e9e71e12e9cc8271507d6cc73a10467278313a3efa28ee44ac607fc8d832722d8d0c2c0320803156307d7e5c838749ce432a0816c7c72c95640f50e81f03156389)
(br 155
(k 7 12 0x182369c8723ac60e63297adc86373cb18c5c04398ac05d8d1474070417008228e9380c03019f102e067ee05c052782722a06a06fe2888c7f15378461503116266a031a119820c6250117d303af080b18024f622a0c60e93d880b788b1fefc65c28091626cbed8c945413808948c0c4dd1b04258b350b)
(k 7 10 0x4d8e93816c4c9c529723f3661631d0109c16d8cac3384c9d728ff938862717eb18e80e0805d0c04264e08a861f101086024ec67184ab22702f5c128aa056c0a8b63f38a07dd262a4ac65776094fa130b039938598e145b3e89d1f39054e61f892501ee2fe560f916208f9282a7d1c88d132c426851501276503)))
(br 96
(br 92
(k 7 10 0xc27faae83270ca2a7f5a89306ea07f3501e69064fd1366aaf96328e6e45400452b281eaab80f0dfcacb96b927194724a165e018022e4e46d8d033d01eb946808e82f86c981a521c815bf7f032b63)
(k 7 12 0x2b0d0c62718c631f13b784f823a60958091a11a3a02de4699434650725604a43367a1788452ca160576372588b916298b9cb18ab8b5b916635f04eca031a069613e021e1500c2b0f63cf0292745ab894138684a0201bf978061ecd8271d15878018bc55c8452ca162ba2c83758d35))
(br 90
(k 7 10 0x3e828ce2a298a61e00a2b1877634f948c64f828045bce2c456323030024563294b0f63cc38282bac9179c3ff8b14cb120cbed15a42c5162df42cd47085d8e97b9ec414fa004058a80252435e7d5b13e9fa028e8060076661b1451969fb19b150becee9f2963a3)
(k 7 11 0x1e59a652f3520c140085b9e1e00434960343ccf9e2a00a2c4581a588b57350b2315d6ca305e8b350b0a3460a05efe6a0768e341a83406fe0ad20691a04f9750f459a85ac88a2f08b0b35d7c7231261271c8414ac8050d4157a35bb5))))
(br 91
(br 160
(br 102
(k 6 11 0x271064e6693a12fae63899806cd469c80644c78913ce3183a4e5e202d67340310c2c0389cb02dcea65f5cc37334484838048f8ac81d1f16353066fa01806b31219e2b320f56341)
(k 7 11 0x394ba46b208f5f1c2b9b9a40a83512ae034a406948799391d4823d733d8c024173c44b2812c60633d8d4c35016f208c1464dc2d9742c632c47c6240d6794c91a99e10624df2c47be84f97d5d33ccc1648cc6dea8389094714928e21f28ca307cdb6eb1e01c9f20ab7a81a4e32b26e0a97472728318fa08820e8f12063184e2b0d2997))
(br 180
(k 7 11 0x5209380b18d049ccc09c4cc682023988d0f301c1174450fb883182d889c3e0973d74040fb58dc33eee79cdd80bd73196c97318da22888fac38b67719f96220215ed42d99ec6124a1acb829f8375b03559572303ae78d48d64ff6a518ae7f211300b46398e6079e0d1b783a897af460a6a05eb2460537970d)
(br 185
(k 7 10 0x9c3ccc66609564cf0f3010d4510500a63490085282075bbb13265050926eb613809291b8d65c8ccf33ccf8f014116c0a09ec4296780a6fbe320e1a0f86eee7102a79398f8396d014dddce28208d7c6a119285f230b64e0292b98583cdf919c815bd7f0f302d120c72f51385c598d6c79050703)
(br 190
(k 6 10 0xba198ba2e027e2c84c21228d46f2e1a038cf2d826250b411f00e720db1e26024e098842509714fdc25c4e3d05740c27224fe077a2d88c678d4fca12d8192803b797b86a7e039705)
(k 8 12 0x1cc4e85ee261a4ede0c63e717f1c4b26389030524e37848fe0600803821986a19e7809f8211a8086e0094842de121a1a974165776d322e87985837bf039c82e6482422da108c65f620aeb780819182e9056424ebe391816b6248351f32f0a20217bb04348c011bcbdca2832e2e847122d8b6234ff6f702911232df386a49c7a916ce5024b6631f5f133c0646119a8c10129250577)))))
(br 84
(br 182
(k 5 9 0x1d04492859fcac0c02c15dc3a7e4188948a7985b051741aadcffc35d7e30b5f3252d)
(br 189
(br 139
(k 5 8 0x6e7e4b99e0a1bad84d95e788759370bd9ad904e570652461a43837cf49b3827230b2d)
(br 64
(k 6 11 0x51d8adcea6b0e0a07abeea21d1caf0b61dd564522a034879711c956420c345416524619ecc2d0b04ece2ad60599c1dc9d6416b3949b827676b5b)
(br 49
(k 7 11 0x997172ea460a48c0948e1cb644095a4b416938ca5c97d66e2c572f04ab20194c8918584b9ef48131625f3415c2c8c24bc4be682b0d07ece0b2d06ece7a1204cce7b3eea2a1d444cf164d49f3b9d68da46f678dd9c2cd882fa3b73a99e329acb81a3f0191c38283f6d710e526b8490e03108250fd2bacf284a5c93a39b82d676b5b)
(k 7 10 0x46be16e490e7f8b00d374ca6c8c893488cb42c26cd61c0082cd41ad20bceb0e460a1b85f47d506b1fb272b865d51ba6e5dd40119c2c108a65c34bc2fb292e3a3fe2a648be20b1e45e575fe52380d4f8fd8cfae120ac892d0b6b5b))))
(br 203
(br 100
(k 6 10 0x19f1c2b5e33eb80b05571280182d780206cf8fd80b0533eb8480749d1c6687e95f95640306908050d00c2ca4dc648982cb3676b)
(k 8 12 0x8c7f04f59b2f135e81ce79eb38ce6699467819c9ecb90e1cb546be76723151a41ab5803c49e8cbc9b25693d1947213c182fe7ac936521335ab9224a46160584ece07521971519c4ab36b00c032f12b49e8270b04a10b7f9ac2c0c13b385915439ac2cb434c9c1389a1cbc844397a4564348cdc67b399e19434d4070e7389bcf09ca42c921b8b21a03872335433db9b867977509f25d701e24e5f4600d94678d61c2d1a9bc2e6c8716f9e516737596905))
(k 7 11 0xbd01746831840b01746825eae673d0dd75168a8cf0ab385a0307fbb9e1f8b4a365358705970b4bd1290625350b65c5404b36021a85e2515033d0b10e6797033a7f9f929aa3a9b87ba380ecb88e4a7e129bac805b0f372eea26c975c3badc9cbe8c15a46725c572705f2e1ee8e38e5c0355f849c8406ecfb68b970356148eda2c942fc83575110b575923))))
(br 77
(br 189
(br 115
(k 6 8 0x92075fda45905f078e4624a1c43c588b22460ba7c4fd8a7e9162f2fb690df623f075158c94151a42a024889fa51697f32d36075173d8c1f9ab3c1503870b16fcb0dd443dcf6797)
(k 8 11 0x10e46026fa461f4947a05b0e4a1580c4c8e4497091879b07e26a247666e04a5ed2095a41159a2dacb40271e1c2675f1c448b6b15c4e260c3598b030ac065a4a461619ef4653980427673d0faae9f0b4673d276b01086b28ac8c0315968ce328e40429425947510b9869ecb8a81f9ea084cd1888f474292d0fc4da0874f43d1f8e4b5ac01d88068a019c8067e4a0fc24391f8745646bd006723f3d1363))
(br 196
(k 8 13 0x7415fda46f914e0c3eacab918872d0061628c0137cd8e61f0e9feb82e5e0ad21a42d221ff91e2c8c0f9bec47203d050091e783e23033f6325084ee0fc9446008432600818fd94141460ae6de31816ec31e8c14fc740e60a1ade3181de805351b8fa065b2e14cfc2151868216f10c29e7809f821e14794c214988d8f416503230d4276f18c0ef46700430c1b38a8ae0be0c4ad21289c8c37670b184ea28c3fec30611abc68de00e791a4680825bb3903633d13)
(k 6 10 0x2fc4ac6820048ddc4497ec941cbb9c6fcac0c0c6024600975afc859282bb80589008e9f8248758dac0dc7f12394f3252d)))
(br 70
(br 189
(k 8 11 0x912f14392204a8c356c05e2226e47078e1460ad2fe4396e02cd46fde2bcfe0a3ad221c061628be8fb4602d9c517d095b0598acc87f051147c4768c4197d84fd20af8856c4258c940500d111514415d406c38fa2a6a2bc1147cddf22462a63090237d1519cfed26f2e0421a3f2d8e8290d0dcfc37058ac5b6503230d41509bd006c6018739e26c0165a51f9a8c64d9ff86baa00cbb4f5078a0c1d18a81a00f141157d03373d13)
(k 5 7 0x1771cfe1a9fcab26456021f8eb1898bd0e4ac0cbd00474fc632d25))
(k 5 8 0xc00918350b053f770b2020f819587e3a1231248b39de1d0b252d))))))
(br 137
(br 114
(br 112
(k 8 12 0xca1ec441fe693d0022200446142b88b4a78229d13a9ebe278f984d18a787bb705650220a3a09e8fa2513581d0f50f53c1fb8e9483d82c2a88880d79ba7b148214a404442a772cc0d9b124230a3a0a0e4bf439d3017a43f028685e018e9664a2a7a125c4075d40492057b04abe45a585f218e896bc5425004254f1a101d750755c04a4312bc8557017b114f630075a4bcdc070e8624a2a7a950522208823960a98a5895e9034bc039e804442515510567)
(br 140
(k 7 9 0x61899f86215a8a7a0c5ed241f608980a7862c10c7a43f07ee3e6272188fe1c6f18b38a8a211145a411d3e14a2920c67c22228a2923f194910454514f4044c4f82631017b28c380e1bc09b28268a03627a316705)
(br 154
(k 7 11 0x8467069b9ca47150497d339bbb8296312ca2ce1cc84194fc38256f6715eb23a8fa8de421aca0a00c4c0d09b4a8b133711e5e213042397a188534229c93839ce81e24349cd7c9672062a108a5399088a1a26066962a2286b18154b095459c14f4018ca422a0242a429a1764e088194715033904b820524e4b7666c60e411a1839e8bebf08c1ccc1300e5d2343190d4f)
(br 189
(br 70
(k 7 11 0x26cb620a027a07cc608222c6029e07c114f01053107a2a0ee0acd3281523029bb3ae83d1510d1c3d7d13c153d19390114f6321ca14b050103354648481d3f3116304cd604411094f632b404e88453d347e4690470a114d3730c138ca78ca0f9062df6288483e775867a1d594d6222a1a6bfa0ca1ac8328889908ea1345050d)
(br 77
(k 7 12 0x11ab4340087b1f90d4f4d26c3f20912f3addd6a8f6094908a9e200bd84a52229ec600eb44923268ad11b3c59b803cd00d4a3d889e8c61e86a78ce3e91e9e722159cc060039f31fd752ff1f63c240f40fa47d17435d7348c5424525ec6924808ee00ba81215002eaf6da2b53d0c1ea790cef42c62dca915471bdee1c52ac5bc6f0081865b13d6705)
(k 6 10 0x230d04c09cf59e2cdcad00d4f21234d0949e088e82f97c40c7ace2897c1905232ea6b2ff0886918a8a20126c4c516707400e6aef9c199b8705)))
(k 7 11 0x2bc30066b393d1507a1a09cf59cdc076c4040d0081a1fa1f243c295a4392cf8281a19c15dc0557c34069189a788b37084322959c0c540c8682226288361c08c2b3828e88f7d0066eee338a1871bc230167650506e1bb298942075a1bd7601a1a39763aabc861af602834053f511d0c4021f80434312ec004c47dd1db40fba3a185eada1634f4b5d)))))
(br 106
(br 120
(br 105
(k 7 10 0x268281a035bc140103452cc3f221826620c9ed342307fcfe226c30272088114087e275491f0d6da610c8e87a8534908898de08ba919f8014b1ec961fc8535e62b09ac9757021c80c3d01714f)
(br 77
(k 7 10 0x312840d3f8c43411429a430f70278e3e918ae23758f2c43139009316d003a21ea4a1a7ac8020b034140d05802073652814061f451763586a18c4771e819c88100c81017bd11ec3900c0a48bb2cf29428e290a4336d08f021f9436b094f070c44f030e43a1c89862034f09e621c81b0e985a19c04e2068613c0e843308a6203012953)
(k 7 9 0x710931d744f430b00a7e4f1590ccc01df8635672159a25f77007a29e15872ee3f61d474292b345ddfcc031fa0808168504c9a3f66887ed648700f450427e8ba9ac08f54e40f47f744169e00e6c133902d3c3e44f6b0907)))
(br 90
(br 96
(k 7 11 0x31e8c04a0a3822a6184614f0c31ec323090094f4d13f36d28e1e114f44fa3a780b14c644d474f1e8187a0cd14243302f121f20247d42c4d8facfa382aa8390e6958546760f6a69e0f4046202404533161d30fc9e6187ed15462ed1546c2176ba02031747dc07a4a2a3b68399f88e06314f08eba453da10811f01294b)
(br 85
(k 7 11 0x2a168c45706258481437854ecaa7f2036e3aa2448c2447578aa4818b8ea806057b046aa0f098500dcebda788d344b1d85672550c53c0ec54f411d549c39034f710537f10fb08c3a0546cf5143b3f2a8aa3b4f7381)
(br 195
(k 7 12 0x446f2f932c85171d0cc490f27d54a41f8aaa6c33a5802b78dbe8a7848903c072c4b9119c8e26c446c5c9b1f85d051380d543300c72fea184690f71a5651c3f43c248c09f55c403003aa05268622580a4d580f2727c04cdec058380a519d68eba1ec1492a696550965e63ad1c25979bfab68d285330f094f)
(br 217
(k 8 12 0x21414024fc14b4332b032121505412669e1dba417230cd3c03cd8ec54f44f01e928534a38a427df9644f5d1b01c3d1f10180e4e1c80e66560767a2a0d8b45a87959187b15088253c7cfbc013681b5dab308369a1e9741e550ccb25d1b1fd04bb9114248c0f1ed2d46184446d3d3e76c14808b49f024053fac1b72c7308a7fa120e961381247591a5143c005844f960f886f8527b91b1d0fd)
(k 6 8 0x647d23148391f0cc8c525601b1c7d07eba019c8b919e817410257234bfbb7a87c439611d0c4596102a361987902762e2903a062b194f)))))
(br 96
(br 180
(k 6 10 0x270c1f110a42ca6004ba2f5cb6689b00d3c1c4f08a984a58690f722849050f90694514848031c8497f8669f86110f0b90101e180203113b)
(br 145
(br 210
(k 7 10 0xf462009f83f6915c1f91b484817a1a58960ffb92fc0ec84500d5ee4552315cbc1fe068fc9480b0700d54199c878062f87a584c848ac3f3101a58aa38620300c3101dc838a33b00d2c04920ff0fc623f217d5c9215c3f43e42f4ce181e1fb9f477b)
(k 7 12 0x5fb1f8a34af869c514ee60c038f897eab1e6298bf58a34af8310f8a9806aa3f62e954559b8f3e12f0a6020c41c930f01c02773e0078a0e5f10d2554002a73e0bc55a845553de3096a63b002633e0ba02623e20877692abc215c9abe244eca6021364426d54551d243ed842903b8f915ff08f434b052334b070fd4c0d10c07860685aa848961f91123))
(k 7 11 0xfd071c3b05282ab56018aa01892ab860b0f7364bb6107fb224b0bac7809d92380a01490131e9aa62a949181e12d140325a98c347848443c8c0d0083c61204442a7276560280c9b409c8063690ce44923c1fabe7e1842a720e96102fe2723f3b27c3ea1c8fc0724829350c17ce5cc0c1347d46143490f700c430f8a483305018416143bf45553d)))
(br 102
(br 145
(k 8 11 0x1fe0eb0a640888e133228e742384cca0806998a886723e65a8f41a3a0e076cc1ea1888287325aa4d8499308337b7715db4772b9481fd0f475840a989025d8fc84cca183a582293132492d0e838660454642cca7b80925043c00ff61184be604e41cc2bde281ef1664c40fbd851bde29c8185a9b72215ec07ab888c25781013b03d2b80849470047f600ee9667f0b56337b166af571510af60b60ca43d61111b)
(k 7 10 0x3f0e41c614d94d2c27bc28782b5715c1eaf629375846c40868b9ab15078068701a1ea7e0540c7b0d391d3b01c166363b391fa0868360d82a76723f1d3d03d074b04415e31b01ea3a1786c761a0ed5c3bb303276de60dcd8a9c841248a874fc0487f47415490f2d))
(br 180
(k 7 11 0x1c53c8a149144f0f909167352c0113cb966825d56696a60450e1ea611fdc5c333797cc852b80801335310aea018b8df9a0fba09e5e6239848d24243c4387a984184fd73461cb016e52c292b8529ee40e2ae57fc21ac80385170037133c2ee85372ea763558438a78924607ab9a2078b84fd107e6ba808673b007441e062cd24170470a57dd0f051b)
(br 110
(k 8 13 0x2a89ba507050bed7e39af8720e06044e5aa0cc6e6c0403c250c1b066921e0a0466c1e065a0780731fb24755493f0de0e19a48281f30440fbf03ed9c818c11c8ff5403a586e6c3563c22ae2fc28780bb8a61f878229c86435540f08924146d8e207452ce74e40cb8c481833b106cdb59115050c115c812114904615d41b57014f0023e60483822cd354244314a9a58d1811b354ec0c8bb496d090882d09330f2b)
(k 8 12 0x8822ee0a19844b42f01e0282089d81b045066422e3b84bcf41b03673aa0dcd8195f2487968681e18811b19b066be30a48796948c74e81a010be1c83dd94d641a5fcd0d547ccbc0fd24551fdeb0aa93323acbcf8407a0292e212c9f692120cc5701293bc9f60f575111f3610573ad0f780dab80f5800a2f79780f1f903d1c572788eaf623328203c048fb96452960e3b06409ab19824a584846cd4c331b2d4f)))))))
(br 110
(br 90
(br 171
(k 7 11 0x3f20412262ec5c81d730503222eb05769a0fdcfe2c7e43f0bd47d0948a583f298a646a425c896a6742848782832976040bc60a474ca3d273e90211195f46f0fcb0cc30e18530a2888d7902fa2e36158320c86d0f0d8b8e8670f0db280f6704845dc0c13c0b6e028499841e33a40aa2227e28aa413cdca82226cbf25111171b3d0b)
(br 176
(k 7 9 0x2484e511e21094d4893200e672c6df432b7d8427e1347d40d83706b2565a2a86c6b0daf9986b5cb488aa1206320e25e602884cc2151bb03c77278eeaa52e39083ea2ad55943377053f0ab564f0447c4f710ac591d190317)
(br 181
(k 7 10 0x1bc15d8fac70ab190b06df78cb445855dfc13d077c70b2da66a217bb254c13d22ddc3a14f8c3ee71dad59f908691df04f448a885eec358496938a604eec8eda06f1df40ddbdd7c091bac8aeb3151904c5f0b1703)
(br 191
(k 7 12 0x2949c5421116124e6e2452c143f1681170a44122fd8b9f828ac3f45ab4550f455b69dcff8c5ca51542c955bdc81e39f5450c27a2fd9f9ffc890906e122c24bb170aabe4591270b01fa684853221e1147d44527550fcb72f8142d2bb91b7d)
(k 8 11 0x142045c6e0c6103c3706d60179c951b94c954591150515322c8c380f0508b7702177028b228b132cc0287a48ec1683cc3c7602aac582d0f2aa680501dc85a4081e58dbe821074ffd4ce71862f94031bc07868e04f5c3605dce7e14cfe1c7d4088d938260d91db4b106d5c262e529dc13671e8c818ae0a26e7ff221f944446d549461c57245544c842c77c78aa2bac937944d0b49ba68e00ee403cb1b7d5d)))))
(br 154
(br 96
(k 7 10 0x7e40cc34fa12670517c926e0483ea0684a3845431dc847e43f19c843383818cd4d1080dbc45f2497f9be180a06948880c8fc250c07396ac6f69a7dc53e52f029ab771eba828520bd76ff24507009e940c8809472f5f031bc07897f28de40f2d58de45071bcd4024bd1c2f6b8033d57915f210b)
(k 7 10 0x28e4018d90e0b121bd947a07c083d109b8486f0e2499c27a487a1c143401884055114888379a81d961c2c4f0241f60a69ce0aee8705422b700c03d5070f46ebece2250c0f82a256410998653c33828672fa1909e868be5100ada4f1e8a80622870ba9))
(br 178
(br 84
(k 7 11 0x1c21a4888f53daf084345c03b1e74642780856210d2903c125d4545d0526cea3606e6d7c0acd8145d090f0d0721e06b580651148888e0911e2cb97501e44542d5c08858008792dd42d1b1d40d1b4f3cb124160642cbc403e742d1c9f9059443242279ce150f2991084914700b152f2902c491506484068a94ba8480e17c5d07030b0f404210d1783)
(k 7 10 0x2c7d1442c5c073321a160b4ddf424bc2b4282c9303a561a120042f2c1509e2b0d090345c1c069f5d44c868aefa5e821e0781a2a76006bc5126c3c6f93ad784e95e5932eb0f4845df55c1b83f2c3d17831b))
(br 74
(br 210
(k 7 12 0xa90773f4300c7e2e17872b212c16d4d60209332ea0de0bba3b1b0ac02d606c045605a90d0f006292c8a80329111c6860dc185666a043e021ad6160180d4901a923b75b508907e63cac3401036b7d30c17a1858ef348581e0a0347e5363c17878018383cbc2dac0fc978020d912913)
(br 202
(k 8 14 0x3a8481e760c807bec7ba9163b02417e74587f28110b05c12370587e18388b0134837e687a48d842ec95804038a8a236fa0192b120d944040e7055d6745cae0c0336e2e57361f43f65e121a1e1a851e706aea1e0697838ea61044ac1120544046c2dac1526c6c109b2292b150d849510512422288d80d785a0526e2c0eaea55d4051b1d522364ae6c3fb10d74241124b1c1434111c80878370f0bc36d61441c4704a2d236e5f150885d48fa3580229110bad)
(k 6 9 0x581e8bb50052f1f5347e44c058c87e0d5101a1e62a40c2b0d070167f2a7fe0ec34132f095528771e3f2269bca4200f057d4904ec19585a99050da91b)))
(br 66
(br 202
(br 84
(k 7 12 0x16a4addd428db978872f2dc9243afc89b8110447f40411b724828b7754894429110536f0e162481a560445c046c03f2c34160180a5e2018bf385b8c81a53ba3382f2c148280bb7248a848062eea16837192897884915750b49d21d7e42d1e476c13ca444023aa8517e71782fb15915f0020143c34bfc22933205e2417bb8228707828081e3767bb)
(k 7 11 0x1e8701807ba0dc89008797a80d2b03c36029e7962bc3406011701eea0a20e3fa30db9784808978b72f9c399d4c140b54429112f122d2a61609332ea008d5024928c8899754f91dc01bb822562e69c8f38780a68e581ed1171bb5))
(k 7 11 0x29c886c1b57912a627842a2af2654f8c0df5856424accbfdeb891370159c5108859f4bc48a645121450d868be4d09d0fb069781a9a5e226a98850d058dd4804db924074a978908a2a60a26a07914513))
(k 5 8 0x4d6c90e4d1921c8701a222e9e2d90142d20aee1d46d40d6c82102d16441d675113))))))
(br 154
(br 90
(k 8 12 0x112427e0304c9a608370589d29b4844f2a19c339085898d4138d206ce003de751f2c0da42c54f40c81803024067392260320c81f69fe2383ee0c5da40c2d3c1104d07e87ca3899f40cc3dda469130b0110a998586602ae10f73f65305de24fd411c4c2c09998523d00dddcdf6e411d74472f0b08a29137d0260fb04c3d4134d7300d3e2424bb06a7b822944c1cc5e259421773f9f05)
(k 8 15 0x4505950c27636013e0aea1ab33b2a1ba90ce4f4a9b8109eb38a82f339093d2a16108a4348a4a6e5e111e54ca14dcd581a11019092f0b034220bb7095433f119e2c32b3badcdf85e22ca81789650700a85a3b0822f951c85944f9f8a2e5524144c1b06c10e546d7c3427d94161c4a86a1ea404908d4fa1a81fb450d3e8281080d952b12390e437890fd0f9061c94f036570c3d0fa80ac2659f134d))
(br 158
(br 90
(k 7 12 0xfcb41339076074cc01a0874563e16415dc3c5e24076bc6c138e83b0e228825e3b130351f326c5b413b50f0501004510a27a2a72168781e9cdb8d2ee6ece34922388e401b12f071441f8074c131a75d222f6e1444cbd4c4f07e9e2e33b58614f130f05d6111011175735124317b30805692dc20aeab888ba787a611ac23364d844d6aeb3511b0b)
(k 7 10 0x1daa43c6116ab61c1cc7b1c01645855b3e2609a371203a37c6830b2040b2f1302d890f2242c27a08071990c2cb60d6415eb94a1f1fb135840bad19c4b06bae1e165b3e3385a16c7bcf81c4bd3c2c7619cb43e0c0099c1b0b1daf276b))
(k 7 11 0x1d0d3c821a7b6038ae750cb4339b95e311b9512a360c4b5f404968d40c43c66c2d831b0f0bc5a169f98312d0f30329e0e160c41f01054d43c1896be83d31066814f010f4ac2d055c812685a2a16d485a1e0a9d82b2b3e072039b9e81e9e821d8020097ae580e121d81e1206c2c1f362e3a03809d30070f30918878a38190b3eab85ea31432d27))))))
(br 139
(br 102
(br 166
(br 189
(k 7 11 0x2c760c81d089db785b269a01633da2d148058e8b4647d0c0e93e5c0edbc75fc84168c85b264e1b46fa53be495a160ef4e3f307db45c656f3b114669e023683e3560ffdb5643efa290e0b3729466df097be8a0209f29b333932b)
(br 140
(k 6 10 0x2d2044c2b0e8c409075e42491988791618cc82b9db7235260d641e5664c46bc89d1308b799dafb9ab248171f019f14256229923e026fbb4ed0762d148f1f437f)
(br 119
(k 6 9 0x1c9d81f3b730763ec13783ec137dbd59826fbf03b089c8f9bc74172d882650f22e3a76578563bdd18c441f9fad01)
(br 105
(k 8 15 0x65196bc163e6f194df3c95c99427f05facb3e32829810a9587980fbc97e90d0473a35e45787982f1341572842b328b43cc833e7fb7ab15cc67f0ad5a651687985a026832b23169398cffa60962a799337a085a17e9fec43f8c65fb266f41b901341570820fde9cc8849cff6f7e09cc63e43884d9271047327796f1d0368fec5c749c1d4fdb180bb78ebf8de056b4cb3e7f0df5a285bc758ec40bf431c7ac86309c788a5fada2e3e0319fcd5b6d5caca402cf22e3a656f4101)
(k 7 14 0x19c1fb2bad8924f72743b02462fc932618d243ab60ac2bc5bf0276f54f7408e84927d95828ac9596c9918ca2b1dc562d08d33934f0278f09909c799a78665b278b7e2d8ee2b230e4569e9211815b694a78088a6f1d410f)))))
(br 158
(br 145
(k 7 11 0x1ca703cfa68f8a71f0c54c2ff147dc313f72d9987e62686d4e0750c1c7c315339630cc3b01236e60885e1b09071906c560393b889f210c636563101c9ce42c3354cfc6306cbc03c7a74c21d4d4314a72529f8a53f0a607a529c0e3e729a4214ce4ac07277f)
(br 160
(k 6 9 0x1589ca41b1d8f8769d09f8c277d0a58c01c647d0c2c14c2e0c1f7d0a58ccc158760b192900e32c11f9f)
(k 8 12 0x1c6ce00d784c3b7d17e2e1f0a4293f128c7c87f1ff84bc3191a1f602c231928fb90227114723e820a6153e31a48fa63088f82631948763e16b62884c184535159af098085905c9e142ad04e40222fa06c04407147db783590fab24a039385919582601656c6b61384e260096ccec67f3b0fe3e3f05bd928a18631b173918c631f2bcc62e0d8c69fd5ff688ef740b939fee40b0901111d)))
(br 160
(k 7 10 0x278304e2993a665ba1acc1858128ac62e60d99ac82f00eaeea2bf3ce93be83c99b385987b981e66fb2e0e89e3e2905276278d852fae603cc0f3710ec64a456e68c3b6a73e14e9e3e20882ae43290a455a7bc9561d43533363)
(br 164
(k 7 10 0x521f7811f7b47d250035e0846c76fa09e3e2b9d3e928012f0afb4873e856163f06b20d89d0b0989375bb86656fa823e9dc0b2b0f327076391f148559c9d85229cec7d6cacab2fccc19a99f85fa23a09664a0da49c83b9ca98813b1f014f63)
(k 7 13 0x650cc1104c2fb633b011d03605879938032e07656b606c76029ec7820ed8c3354d3dfc1d870744e985fc04e3c8a324de75fe543a9a0ea5418c2cfea69e1286218367d2521cce7d97024d2b9892db2a06716360cddc7b26d2a9a7bf9082b8fa4a462e182224f331945d14528a8a252a1a78a11d1d61d434f6313caf252353013f)))))
(br 112
(br 114
(k 6 7 0x1765e97b763a1ea4a8b51a4aaf8a8c602809487e2ad786882998058c0ac424b760bc258b213f7f4f)
(br 90
(br 110
(k 7 12 0x184591678d3a5240b4440ee8a83e6ea046d2f3170488a88566f048ba624e882ba2e1883f21189a28e2e048c89a0915916637b121e1c83a021986272148c98120496222e090177631361115d349b08857c34d3f551081575bb9840ab9887865214fd4c4e40445ddc04edf40d5cb1785093b86200d58418330b883ade7661812c319205f4081013f57f9c51029b3f51f551110b)
(br 158
(k 7 13 0x819c2b1804828c85a78c617a6ebc540101f5f0dc39113f57d3383d828edfc2687f4438603e9e65fdefa677fd511fc3d9fb8097f5b5634f7702c19958fa3b168f8372d7302cce3aa20fa2e02520780b8e9db3856fe2a1882c3b908adfd3edc2b0e9121e0171d1177a883110c48b2ba9e163d8ad7a158a8ba3b53ed8e0fb214f7f57)
(k 6 9 0x521f9d6629e024b43084988a5dc10e392a05e540454630080b87db1cbcc31f8c590a7bf83681624fe296f05444dca781614d4654108c895a5534f09022a236855941595170155)))
(br 78
(k 7 11 0x42a8ca99404ec4f5baf5515c3b550bd0921158514931106b255010f002567bd24411c4deb276aefa1bc3c05078186dd660caa12b616461681f1c84d3b3f1687a8e8013b5e948de813552424dc4de761e0243c93d5d123056011344d4905c3cbcdc401063a266f618d39ba2d062721480a5853a20b094f63)
(k 6 9 0x23ac05842e452020ab6138bceb617f1545d85e7e9efe9a16f6c144453dd5c4e20422eeaa4c84959572a8a22888808780c904ff4a2220b6dcae555b0b23))))
(br 127
(br 114
(k 7 12 0x8c345a03a427e2d28c27b98f326be1cdbc323a1a27a5ae852909f842118f8464e27a5808a78a88d6a08935dcbc34672d07027baae89eec09e4c560bd37248c3cc9815ef978324e0e198f232ba9e1a499e42cc541cacb43c10869dc2686d68190d4f55)
(br 110
(br 90
(k 6 8 0xf2172a44b28a42b0a45d09137946445729cdd88b870da32748731381513e909f8fa0b139e42a53cdcc1291872d)
(k 8 14 0x514b05ab8799126aa8e940878490f016228703c8707c5056e70bb70fa960687a4c1ac84200b11438fe838090785db8450d49832ecce1f8a65a16249b20e1baf8e0f20e164943aada816aded8b76e4396d242902d655c14ce8535e0e89b6e1a05ab80d0724c19380d071261a92ab5216e5f1e2903f95212546d15c1a2e382edf924c44ac781e242290d271e44219084fc490432a65076f5513))
(k 5 8 0x3e928250351a9b2a26d6aa88d126263f034271a9b2a015253f09ad7f)))
(br 152
(br 114
(k 7 12 0xf25a1e4021a5eb78b5043c87a702177930354ade2780aa84e968780387a9cb67c2953d5404168c804118232707194f1be0e5603c3cc6f87838eeab261a12468854f08892330ac34b43c0945802c74f46169bc15a4cb67c3182b07df47811a0939e479199587c98681983863b1554f014b)
(br 106
(br 90
(k 6 8 0x5984879542a9f889e96660adc40a6969f26620a76a470f2d9f13a1d074fc4ec5360a78262fb0f076ee4f5501)
(k 8 12 0x82b4f99d0ead9d97aaa168ac7724cb4792b490e846159d808782183ada9cc70be5afa1e006ac00d5a7aa8489e2ed84532d9f04e96cf9893a1b260eb780b03cac8c5506a780a58ab230ecac009d8021e3a034ec509da9d3c1f4627a9c230f08c014f55090c276550564600741930dbd0f034e203c34aa029e962616e9c0f8fe40ab67600aa8b64693e9c0fa174a02aa120681a028d0021a9e0be13a501554bad))
(br 110
(k 8 12 0x682c8313894418de7d131293a087812878276f0b7315c4e1a1289c25b103d0404ec668c4043078c04954c49388653306b783699a7805b3a995a66ee02aa04c5a2fe83a26de0943c099c5bd55f5cc2482b8324d487982daa60d640c87938386593550d09c16cfab2270b070c44aa602616ee336bca5194f55010900b6f3302c0f2a81ea927930d0330b27813db2b0d08b5486838e7a9835922c940b27938130b033130b77162a5334f55014b)
(k 6 10 0xf0127c4f8ec14056c0027e276b61be56121efa0d505005aa1352b61bd94014f130ca03b059d6516c25cdbc02a96b4ad4f012555))))
(br 92
(k 7 11 0x2653c958c046a5343c8777282c65485a1e07a480a0fd1681c8da90565a1f6f2e1a0ca4205e5439d08cd3c05fc750141e3b4ada805d3fc3c4edaf3f8ecb8683e929d83b255b0a6077f4f25c260444d2efe3b768a3f895893f9080a1b27752131d4a85f41044758c26e48140bfc22851d0fbd970d6f)
(br 172
(k 8 11 0x2f27130e4024a01a9a2882db65400ad8541c5b44c9b1a9eaa2344a9a46814052517a0151d3dd071a9a26fe004620d2b13c0386958720386ebe3882005b53d5420aad680d0700e57060e60f764e002329eaa262f43c0f43858561f13956627207d40e2a89a15021613d554404948c0104173237487a9c2f459f8014f15815b1099784f6f97847161ea70d01a014f1bc06a6de82ea14f415597)
(k 8 11 0x257909cb68e16db2a17b82f78505b9b29186212ae6467f213f095055e92aa55eaf805973183f2f43d748f2dcc16654ca1d230b01c10ae815964c3408d741a0a8070f723737d17c1302202461606ded280a11ac823e902c151c2375005cb7303246174a5e83981de48e4616db2a224baf22702ce60204e5c01237524c171e2c4e602b208c2ced0340d070087880d0f15d73216555)))))))
(br 145
(br 106
(br 102
(br 119
(k 8 12 0x16e7fc8d6d03462038500dfc29cf8ccb42d208341c819e819a3b743e41887f87a2086a3c780371850b266030e47cb716fc0f9c8867a1c8f41e8fdc3d3f37b1b41f4339c53b28c1a02a86067a568b47f4408242a7e60a998dd09392645a0990b32821f8a960e3f853030cd874c5206839710f818b81204a59fc611c43fc4407a83ef7123919968120fc8b4b09b9066bee388ccfcf16150c745687a8f3326149)
(br 112
(k 7 11 0x6112d343d0100c4d3b137446149041850300b8825759899bd842d9b08992495d1c8b07c2a58a8960ff1ec2f428924a960ff4f12cc4f12f1fc174b9957096bcb32cd250ac2122687f57249215d40bd347cc3ab9072c2936600c41014f700e8b86c2dc80129495711)
(br 105
(k 8 12 0x1705422862702ef6110a818dd18c28dd088180f98bc87f9ba2998a7e153dc04770f6ae0e01eaf69a5718604be4269c5ec2a016f60702fe27e0418a34b19f01790ff00659d5bd8960b80dc4af22d2eae042fc0c012f31eb092c56171422d2d465f2004fc28c2dec0dfc1101de51a082beef3021fe0c84e311700462a601c81770129054225680e01265c5042cc5dd41d773d1dd06b6f6070b72389dc20c0deecc614d0c3062d9847912c01bdbfe8bccbb84b99b38125)
(br 91
(k 7 10 0x5a2d8082a0463ec4d4bb52d8e85f2b3250c43ccca5a48b32de289422628068c007ac0ba68e87a812012171447492149664398082380c7a7f144d2d040306894250ff0799301824e4a31512d984a0ce64b49d11c4c1996cca082f0f50987913ed1cb666d40104ca43413e5a4e0b7144a626679934b07)
(br 182
(k 7 11 0x6882366648be407fe88b792ee1301ff8b67024c99251a0e2ad4c905adc285e850ef03a20182d3307008a8029210cfc710e8040c130b664ff41dc2703a204d350a2a07aa4e2a091a4ca4da86679934b)
(k 7 12 0x1d183e06dc81fe3fa2201817ce2c0a14c2120695c442c1ef151d02850073a930ff03e120c4e402069311d105b9b26c082206068f42724311f8021a188725a1fa0809bb0b4c6d47c792c85a860940942dccc8da00e885715040fe88da81cb6c090a2a04d326143113d0300dad04d0404a41f3ff8476d449c814989e55c154d33934b))))))
(br 112
(br 90
(k 8 14 0xfe390e47e158c83f0cbf8e6ac242fa6cf42b19150c45f1507d4561498849980b9f8640bab090a80c54c260ccc10662cb0ff308173d1f831693300a58885400c282c0cce62fb2614b090fdb100615eab887218998311ff26987720f8f7875ff5ec610c2062667b854fb0a45f23087e9798780214a4d4306198043f4152c5cbd8f69a0fa8c43f0185c903f17309ee142c25dc30ddf761496848837126854a307b24240c2fc7cc7f433eb31b3)
(br 114
(k 7 11 0xb505fa347003570fb599027cbaceaf8961a74714eb03f57511995f4103fc5070353201df80d01a1ceaf82201a8622be1880f44047ccbc04818c41a5e81c049597a29315f332d02fc2c701a560105c0206ea0fd45caf094d11d7a04e88bfebd68803ba0bed22a09037543f4bfc0d0bda57a221f802061985f19170d85431d)
(k 7 11 0x1602920be65aae1e0e8e4892b3440f07d547b9a03aae2248cc4908e0152e3f474c30aea00c6624d58e8c3006ea9f63a1896b7ca655dec99778be4bd503fd3419186adde17d87540b02f7c3fd243d829b246d21207fb5469090820e42af856225c43e063a1e0ea64316149a7)))
(br 92
(br 90
(k 6 10 0x8a598189b136901c806640ddc27020a1031f11d09a9827588a17f090305b2617626222042c240c1c1d098ef0a68c0a9a585984cbbeed5bd844b315033b)
(k 8 12 0x168063a0e0063a0180a081a4c84726a0fbd338a5a018e83878062d0138a3a0e8a57e9c0d1489c3d0cc345202298065e3441fa5fc2114bd045753893bb1fc0cbc2b9674e8e2b8071e0b2f410705ca62907e82c771400742020680c9d01e12f0561a031261a23818384881a58ec050402f4c34525383e489258882c0c76e41487900d5ced4f723ca9d1d04a707c84b0311058e91a57615f13))
(br 87
(br 152
(k 7 11 0xd47130024a0b25a6601064021a5e1980c1f716b8823568688a368f9880a58383271094cc1f018080256c29786639873811f1cd4a060296a60cdc69c23c7e7c22939980c1a3b807a55307c25a5330155)
(br 172
(br 154
(k 8 14 0xcc3301b11050c41073ac00f482c474b04602861fa1182c0123a5bab68414301d9da80219a582c331fc81c9fdb2f900c0347b32501cda00464660597c8922fccc05d6c5661791c3f959af83d47490667f219b680a1d68105fdc45c0da110ccc0f0682e55e99c823dfa199866020cc949b3f89493561047dd9a0e012ff00e060d2fce4273314c05bc70c21af85f190d0f3aa1f3910ccc071980888011b4652502160e40286539f13)
(br 119
(k 6 15 0x74bf1fe4bfe023f487e8be43f2ff431d732c41d2c3963f53e11435f0c2fe47b3b501d1c5252c409eafa184947b3ad08e3a0e41a8e45bfcc97e1052c1c2087a7f7b2815f3112c47b34913)
(k 8 12 0x42b310ac346fb1c5ec3da4805b4fc64898623e30d98624c86663665e01807663c8662e1aa7f3fdb5752d43125b3db0da66031421a0e66f16d0fd310105cfec450808fc3fd08198693bb0bf010fb6802826226960e02ee2560f8cc6dab5d433158730fb01f7d044c04c40074b1302e7e673257f710dfbf038980818a12ce050a6612802821d0f0cd62b30a5435f03da8021d1fc070141134b3f53)))
(br 182
(k 7 10 0x10165f2b3c703ae20fbf82c029637d0ce43886454157f1c8ee07ee471eea035a066ec0215126e21f87dfc16014b1dc0e013913005b88b9e433b60b8640b9f982dc4f2ee308327b23b484b8f4d1312cc947b325)
(br 202
(k 5 9 0xb53949417ad004433905ce6431c8052c1c23896640e5d0f07d12c5a7)
(br 212
(k 7 10 0x259a42a9cac4552ebb928875a1843d82c7d2c1c072e8783fa583d3898690823e2f070782f03e2ae69c4c07dc7c1c7f29caa737e04cbd76b5d41f83f40fb32841cdf9747cdd6ee4a2a94ede20ba860e1ee10d548eb457083560f87a2a0e96039276d071e5920da72368fa59fda0878258fce97e0739a71347)
(br 222
(k 7 11 0xbdd54568fb83a24a705ce343071d01d7fa7a12d42621d6ae80bb88e8041c8ba86aca1218bf4a1410bb5d170bbdab3a11863e86960e0e8041d00ae8171304ddc130e50c7c4db3070f34c1cf58260715aeb3aba2e00bac00e1a14173a864c8942712aa2841c1f1d132bb4339a747)
(k 7 11 0xba86ac2328482265090d3a9908eb40b134b0726444e189819bf00ae8461128386260e1e01ce69c1c43e27761fc3e39eb06ff71ab5d170ad435d19094130ba12744a0382c01c3138955)))))))
(br 152
(k 7 10 0x1023e17b87c1a15494270ffe620993cb8399c987915968792d33710132b532b4ea130707709c0a98da0e3e2081c52b8a98187610c4c13411186615ad070d1e4770275b863eeb52943e1284b5a3ee0d3ac9f9d41335501)
(br 171
(k 5 7 0x77552e81d1204d6a1044def4c0ad6a1a984e1f08ebb5603843995690215137345a1)
(br 181
(k 7 10 0x4c15cc5041c9b40bb812ee88d582203d381e1b41c4407a73fb1e52614e44593107db0229ea3115d58f83ee4888f13e1891671c1d85d8f1312e288b3b0b33a1f6a134aeaf13f317e5c1fd9143d1d045dc4bf07b83683bac782ab21ef7403ba889674e1a51c0775153fb02e3a07ddd63cb3b60e87117bf453d)
(br 176
(k 6 8 0x9d17e641054dc474071d2be03a387b8415f8f00ef4838f85fe97153130f23b132c8e9713ca9813794725)
(k 7 12 0x122853b8b046d43b11c1c4c1ead62c1e8a89895cc398f82a110447c117907026253b04c547511715d02b265391cab8f072aca6099a12f50ba0839f840e8bd8a6223996a0f4e3e286fc439d2844d14e3ac22e294f456ae8823a2ea1750f70267f256a38821762da35aeb1e01cac52f4d084aab10474410717451844117077840ef089876151d746b4eb2553717f)))))))))
(br 146
(br 157
(br 102
(br 121
(k 6 9 0x890c27a38bd8b82232761ef14113d094092f411b03e0823aeae2f6195303a3fe52f1899cd2f11ce305fb4172f7b4107)
(k 8 13 0x654a539382fbed0152fbad004323b7f1669856da01cf47e2e198114c0f9783ea7a606c1e5e2b3b625b43f0f876073d1706c1bd923436f6320081e6e388045614c047a42171507bda04ba43d7b2f1b2ff01d1ff810762ca7008645414dec1eee19371761525308cd4f1027a4cd7b2f1b0f9dd12e353729c614e87181411ebd8821e2a179046e140f8ff56a039e9781f5308312da07ca6823d437b2e42a1e8db081277e3e6c2251b1911))
(br 114
(k 7 12 0xb342f97a8be1217e6ecd080966b28c84d57e685f1f17dc426f423848dc4c0dc3c1b87ec8b8651103c251bd11969014195d8d1355a159784b3f0619798f52d7dc43f07abee3b22e1f82f54b12dcc1f53687b8806840fce22e0dd0d787e7100a5a386d0f2a86534aa8482eafb288b5f251b1915)
(br 94
(k 8 12 0x3aa32982105518d4ec1d81e120b1a2cd16a565104246103a974e2a0365eb72912e4be2e7614ec24f1b52285943a3b4bced750bcbc4842f0dc154c2a8480e8d4b2f4c26a8a02e3f0c8fda291a8e7683d730645d143f43e41ade845c92f4f7c25e6111a2ff7529c3b2ff212854c191ea28ee19021d828fee6fd0a6f7c2538ec2384e4a097817072ac0e5e9ad3b2c78985e691d855151d8280bc1caa531309c90beca3b0ecb711b907bab11091b25)
(br 90
(k 8 11 0x6101e12371d87610aa8a8551581132241b97987a8a05d181ffb22d43eea61ea283b05a37b17394122a44e979d85d18cb485e45b75c42a6c4bcb37b01516c217aa6bc328c81454dec5946a92f57151427a0102464c3024095fde702fa1cba9b71d25ef0dc89e650bde58015bcd3edec255c44570f7862e897627700e5f275abbd9e8b8eb0fb0ee1eeb9931721703c53c4177b5d3d19691b)
(k 7 10 0xf6191d1422ea84021f6c20f93a5d3d1853b42ca36186e22a2a8ec1404e1c6898533b065a6b422d02271a29c0e3a650ddc21787feb41ff0b8714b1ae871f2f6191d530ff63fe1f11ec16023620b9a0321762ba5e00a0e5d7fb65a369b5)))))
(br 163
(br 112
(k 8 12 0x7d84112f21184108897a689aa5458830f6225e120a028b80a07ca486605ea5e9a8603f34120a01111f0225e2368c0507d9153654ca432e185ed5e0493d49604ace0c210b022f74a5e2748a8602c158561218b03e40583ec84025e0a2f65e1fe88a68fb593a1dc5942143bb723e195ba2f1f09010443e07fc3dc9a26f09944732b5c9a1f7161dc24cb0b87d8a5268243ef1cbc8419f082f912edd142b888fdc87b1517042ae17b82ecbb61a75c5e3da6d886d4977090525)
(br 117
(k 7 12 0xd6024bccc54841501044110245da43b365a49408d59cc0e0f97050c28a650210fd170221e306218852cbc53178174183c4bd0c2514fa4418154b3f517049790f68262f908a602225944b617517c025ec182e09c88789783321049d30390d3886b71244d4fa694690828e30cf845ac7c491d8660e308424a1353054d)
(k 7 10 0xef2ac330703bdb09d58fa82826cad581c84027228dd3369988d07c144e840425415a402b49280a2505f920bf24a20a9a2600a9c0e0f80207059597091162e530f8a61f03e6a6039783e45954d43086a602038854d9514e9a3e0b9daee4688d5fb4da553216b)))
(br 158
(k 8 12 0x174241b4d0076d17c5c844e0d8ba6e8666013c94d0901ca74d6b174a66e6688426b5a18d8f827331341cc24846c7e4c31d149c551b86c84050251f3211b0708a86172b1142fbed055174d4693c99e85f622d281d41478f92e07cbdac53a29841a8982203c7b597a6a1821a7aa9c365e53c095845a70176925359a93b8812b6aa8210141ca68b4629b58a64b85425695537012d610c07d8f90b5b088a3d15802e3ffda1ee3e61cfb43e5d0fb21251b19)
(br 166
(k 8 12 0x1385627930844310a280397ef89cdc8b2b5c2421462d7a562793331344e0d9084205014423606c1406c15a4d62e35909b8388f06c8435caa2a189545a10dc95df007a71b01cdcfec6fcaa9d142f87fe36ac5cacf41952a2a560e93403efa04ac4e0503ad24d06d025605ab372764c090249a51da80e43970506b43952b45190261d435086c050142423c1425341da368c43509ada8aa2088bb1651b9700e56336b4501)
(br 155
(br 172
(k 8 10 0x251c5340c828940513a3005e990816b127176b0740b89c1d434d7123427aa69a9acae9c028944c05970bc69254d1b8138bc98174d7135550028eb2b481d692506f5e02da869094d130660a122020a6a0ac36d8808284cb8432b0041d1aa1998860d60cac5c178aa349a42d72a05097a80a582933162bc44d25e06a6686458de21a889790b58499cc648401a50236e951377c21ed2f14256328083e2cb218b0042f51fc857b65f2b705251b)
(k 5 6 0x229a138a92e4a9544c14111c80f704928df1997651b))
(k 5 6 0x235b4cc21a99a81997065720fb814331f09251b))))))
(br 121
(br 110
(br 90
(k 7 11 0xa3222a245444c0f1852c0c15546ec47139e4b43d0f43d6d47186b50f2a8c9e40cdc02444029fec91c5c3b6107606017935020afa9df381e9973d78a641896b2bcc54d82624033b0dda44df38106ae5e67aba9e2106dfaae32028efaf9b51111b)
(br 154
(k 7 10 0x18065e5d91090d4d2048134a04978120ab61022f5f370f2e214809a88da8321e4d452a98bead3329010012fd190ba1e27753021573a8cc481d495619808296ac2496025206434dc29809a8238bb88642193a2ee2195f13a866a3c8641c30a5897021116c293fd09010313)
(br 178
(k 7 10 0x1c4713d350198f108687a626e0492c1ab68d257070f12cec0c009d8bee4b07290f42c88434dc0b87882d83848c818193b034060c808394d488e0d1a60c010f2d2822bf5f4cec0b8a434bb2ee3dc0697df83256ae0192fd30d5782fbc0b489eb85b411330a692f83076b)
(br 74
(k 7 11 0x341cdc950767ff526a420d4c2b6088eea46c00e9591091505be51d70c1c3703cd5741bad8dda8018c4dc1c1bb70b66e0681c2898ae8daf8b61135a90830db7001b7044d46ec42d3bd7d55e3160d0c0566f9a321a0ed6b2062026aedcbe2e360c4f2b20220a7e2e6a0ac34393137027120bc3c1789a3a185dab0388ebe2e0c5ade40c790f81a31012941)
(k 7 13 0x1e62c039b8d4441b468f30ab76a14c91451101f0ab60765e25e5316c2237521a9a40917cdce700de4526a220781e091b5b01a0097d5ea3e6223b0035f0c9440d2911af3066524aafcc8a2018b86e2f8d8c81a0cc341f310129dba907c765b8089e95866c48236168dbef435311c81528d42587e2c28220f69076b5983)))))
(br 102
(k 7 11 0x980b81f1c491217d504190accc865b06b207a1400e7eb2625b3e0db5c5e27c3ec9f4487b8313b5f559250219ac1b883e19389d821b69c8cc2f16cec642d9a8b676e20e4e1682d1bb10b41c82074bc5a0125e2d1bb110c1c3505a726e294157056169883cf81907270d)
(br 154
(k 7 11 0x12690095b051b39401293481080ad8226104202b60a3752468148d234f246a384818a519956150925809483269371309c0a0376d19210dc9eec1456c14298482d8c84828d8d4040d96d1521408996c239e5c45d1932cd4ad1c45c77d702edfe5e96d20469401051b0325)
(k 7 11 0x1d82da9998482a07a7117694b05aae8c8392c61083175cb4bd9dd18180369371840e276daf615a6c0a2ed20717b3ba35b3531cdee0cedd673a368640305f5c2d0ff6a0810b7c87d83dd662408818c43100c627eb8e188190fb21595d1b))))
(br 166
(br 114
(br 91
(k 8 14 0x63a8b685c0739770b26a0dd7cc3a0b44e6e0e7205a83b60486cd20471e6f222dc52f6dc5eed97ab26a618441743c446628207dda75207888f6cb41e4ccc1d01c5c50942bd3321384334108d315d02b28b9a866171041d14fca300e128a039480a118138f750768d7419a465a565f88c5a4e0e6e1162e8631cb4ac6c640d9081b024bf7c199a82415142b0822a0e0820e2a1b852901)
(br 81
(k 7 11 0x751184a28aa6a1a86aab1a214bcaa00864a403c985910839e9420965ee66cb28b9f886026a2a0449248a14213d0ea5e322a0e0ce4c791955370325606446f4170fc025e600c782b3d1f80594268e82d3f32b008cea802190834ff8b1510d820cc0f117753f075ab2b190875602230a27fabcee0c4443aae0bd0fd091d43691b)
(k 7 11 0x54a101054cd2c23551369d140648d54a40a9255433086b27a139545e320adb9241cdc2dc6469011f302e625fe282a086f446dc02ca03ea733d170bd4b05e2ccc0119d3086846c822bb6e0c9648a1e97e322e3fa863a3612cd46e284d4170474d426e2900f1370f90df0c151b889786a6b0ca6a6b148a8dd2c1c3507b3d1f9a8ad385090cd4841a8450d1419295513)))
(br 102
(k 7 12 0x3769811791e4e1347ec5b5706b4e3048b1f58f95479f06c2285086191b0370ab6248444985958308c76a72729c0f997d516567ebc192fc83585e740803918d4bfb5824980793192d05a360c87e62799501d2fed1e7045b626fbb45a0e0a42b1897efbb4932d41570054e08e7e2e6b3e12601231a81485c7ef4c1485e4cd41d4e6619270f)
(br 110
(br 96
(k 6 9 0x14de3c8f29007332105fcaa3c7884dc192fb92ca49c148026a12370326e1b90832210650d14538610d1419291155)
(br 81
(k 7 11 0x2901e98839b869091b8d82e879b81236aeb212ab66a22884dc091a3b2bd831bc70cc332184866021a8dde5541986452269baad68f2268622759154ba426e03336ae19844330636159040e039055c1b8393819795529a9)
(k 7 12 0x3b3156e360dab82dab8de380a29124dc011b55568aa28adc92b2009076e361d8a5078306e0e4e0caa94d481b01d3e5120c948ba2d310326e5d0d882ca3b57590841782b5d14330dc6706378e0642419053c80554770c8336e0654524333502e028cac81a8be3892172880232b2ae06625546c028c9620720ab8bf2c839049c195529a90f)))
(k 7 11 0x10914051b06d2621a936d3a32908a1351fb2b92a0dc28450c1e45cd43752084cc32431bd6af9162f4f819931fb004f26a3270d0205371309d1dca8d8438d1e41252608146d6c0cc84a410ad8dd491a066ac7a0a370131a0a88347ab052913af))))
(br 96
(br 171
(br 154
(k 7 12 0xe6022da42320fe40f4aa6528578faf091b4a7f2070e639d7b97f85fb4bdf6d330548dc308a241553364f64ba381503a3e184423a1c49a643531a67a2d87c8446dc319090310c46d29080a4a089194a323684a12295231a96665222822427b2383e3c90c48f23c8f3862d889185279255335)
(k 7 12 0x3358a40f0f4063c9aa692809031143b0c819e9388a0307cfc27c84c447024640d740947a1217889a8df312b5ac12c24f2623d351424709034d114521b68432062a0e03e626a0be841a829e8350531459597))
(br 181
(br 158
(k 6 10 0x4e072e6b08c15c9c1cc953a3b5ad8550c91f4127c3082a5278f07c13909c4211fc304181234bc7902208f8424e12e3e82278f090311c22a3c7956079f6b4d)
(k 7 13 0xbf954500737273106f02479ac4a825f8d31907270312a8a1e87c0a29f1f4d076b1744f512cb325a3b688286174cc62b68fa8811a8b6905e41cdcc419232120ea7013bc9882184938c83877195d3708e7a1941c64540e5cbf0f20eab07cb0c3d1512f160da860eab2ff032473c9196c2b8611090355))
(k 6 9 0xd635cf81d828180167c3e47fc474d352509a478f3589611d7a9a6a37252309ae2c101c4d0f901c710f9ae188e1ee0da0e7a368f8460919211c23e71530355)))
(br 171
(br 86
(br 154
(k 7 10 0x21abe634d24c8848c109994c9416645de4890998bf9177884665c892992e8910d4c5a9196c0a9196cff45b0f9190903052a8ad42415199f89184246998a98d095b292146642bbc5b1fd711a4240868a132b2e5c86d69828492832669494c1989a91b)
(k 7 13 0x3206292a46c290a46c06f550a535242b5c18d625896120a0185de3b907aa2290907faa2290520bc662364a0d632064e0ae123200e6da0b6212628a2911d4202454640c1c028b68284988145b4241425b64a2122a7a8b2a12817a5a8a341fa13f194a12578c868a7a194b11da10cdd51103b9a09d1468c8188aef548ca4a90d1465ab21311b97))
(k 8 12 0x7595ac808a66db06b244866c24a7e1ac1aae87e0d64b51f881f8f1f8ad5645d41253103fb5721c48276d19030420d8f8da8a0e6828b427e0468e7b9122c3ed610c7c6c8b0f948232f33d8d92591b6854233307b6dd5052bfa065b14fd077b8511353117f41f10d147eeda2c57464b6838c81cb86a428d8891ba90a46a0640c6b0a112350a11b5230cc0c84818a40aa394cd471a0d1212364a2186c6fb0f9486d09199755))
(br 110
(k 8 12 0x23aed6447572a9a8852b824cc2a81b88d832bd06d32244dc6b76b23297e1ba48d5655c0c87c5d772106415820f8640d56a41f0378a048c52401a39a85a0cc338b7e0c46c0d98b68643151490b68e6b06b2d6164ac213f1c40c0dac9885e64b1a9ac269fb952050fe9f98632a211b0e2063f471700dac95968377606c1bd91651d5c6b23d9818c8710c848094d35020c7f76da4248b151bbd25)
(k 7 10 0xb6a67c07c753420a48d4538d4b60d645b29c6a5b3ed60b25b09064dc1411f256c208baf534d407d90af410b9afc641b4843ec1084bf98b16d0f1592a48e0447ef40ff48476fd0517411b2500e36608b606194b607529a06cee422f47c320a0de081b368c836e23496c711b1f032555))))))))
(br 140
(br 154
(br 117
(k 8 14 0x53013782b4860878081e1a6082457445e5bc28e58513f577851a517a90c88b6120780e716d888b808586f0b3040f0505ca6077221e242160210d65121b5206811c10280802388e2b50151004df6f790a602029b45f796f470b132301e0da348b939bbf839d2f48bcf204d746d73270b6f09d0f8205c6d8236b04546f08fb71535109de413bffb054a2e16024a01487c18908d2102b7bf86d608a887b55482e289789149f4713050197)
(br 112
(k 7 11 0x15c6fd430ae1a1e19cec3e3bc0feb48ee741421ce8086d78120782c140b02d1c0951012302100d78884eb4d79347f1f510053d73368acb98227002fe3e1387f41073af171db6808a82151003121e0b2325)
(br 127
(k 7 12 0xfe0b1fe4c04ebc2fb3826164611c382664bfa6a18568f84dfc14055fd34339291b5e4d1304a1f1558990ece3a8bc0cb99b5742c8c84fc268a9365f19f0c2209dcc273c92858982700ebaf21601466248dbc5480b4310c7a8a275e23cfc2eb69dc650e2dc92e60f8c9828496f0cbc9182375274ba03e438950d484c7dd1e8e0985fa43ad454d0d)
(k 7 11 0x3910c1ca1d28c80a017b105516496216da15f646174a021440432404169401393d02a08ecd7a0a30c4c1f7f0260a8d5d2340f82a2c1cd80a909f87d7dcd260a86585416bc4c010445d138051c5c4487b826ba323984e5db179230b6f))))
(br 114
(br 112
(k 7 9 0xaa210989260ae747cb411d7c5407c54c40f8b9fa880508a882f8f9a80aa2621e027485a0151ae662015ccfd44af0c42cdd6bdcd7c1f8b87f62a22ace0a20a02390541cc054415145f05ebe2a0057309210050f173448b986dd136f673091f513f7f)
(k 8 11 0x4560de602a3627a02e0200b9a89f926de092fe01144f5141d2f887a26df4608a1f0113051a91ff1d48b6b0e4396828c8a2828b4a2bf9e9a83fba9e8fc936f1bade511ae8a379f89d18262337475ac31099fcd634af0da023e159c802159c87f51b13d01f23fc2b99f81eafb2dcdbc125fd4582609f8c43103cfea23e60b7b5807b3f165011f310913da28085f457f3d3515))
(br 146
(br 166
(k 7 10 0x146228658297d189ab4479b8c90f3488f05374528ea53409acac7a30760ba36f0ec0ffa2b49a82887053385628828431d456937b51421d4d05c3a07e740c8bc481f5107c5e3efc3707c6684ac1fd08170f83c737ea115013242e0ecfcc33494502f7db0ea2c288a648f888391b228722b370549d1b1f8f436b)
(br 163
(k 7 11 0x108d8421ad9c05094513a9a26a18144d35909bb9a88ab6b019e4a6a288b460a648a228da828a2c96d083c92f04d8f438b09b1e0ae66e260e65e264d0528b8d8086d2f212502ea20b884ec51084edb40059c51e985003171ee6d62a05805134508737da82d18d211e26214dc909a261461ed414dcd62040417889085e2a0bc26bdc782a2f11516b1b1f)
(k 7 10 0xa054e46c3b0580a2709c937b6d0840a49ac49c5cdc7302cda7315004be73059ad2b781d3703e269374d02c59475a42f1a8dc4c16d40be364d9ad28a8351b0b0365627a8d256158fa86b264e6e4a0129acd8026751a5150d43b1a13d484352b376b45)))
(br 110
(br 90
(k 7 11 0xfdccaf48a29ac1320645163f215bc3c9c4e3013126cf4d42c1709c276705a290e0c82cd29ff903ae4d51213f02c87510c9e4b4dc1027fc6275111c718b9f862108c45c15968cc487906418c81eaea7880bcd9e8c8129b511104e3157cd8b22783690b1b)
(br 178
(k 6 10 0x2c0860c2c34d1d6434d41c988b4178ac869b8323781e2ba5e21e80a2363c3437c78c47a166a0731e620d57f1e1a6e8e0d4de16390dc01353d4513)
(br 194
(k 7 11 0x620d031a9590fc84dc18868d887269b806859a8790b0356d0e6e1bb520414e2428839c988c905ec8cea27e01d1434dc3111434d44f5c0d0836e4913008ec944f42c5904d1434d421cfc5a1622868d90b4eea25e21b65e27e42448c45aa7521a8452f2e85e3e621441cfc23d63c071ae9a286899b8090121a1e0bd91b83)
(k 8 13 0xb17010160a0d809f8de368d62f120e63c4c478d4362e0ba8e2e796f0b31265521300f4717288066da6e0a8e271e03c5ca23607c3dac34371a820cd85ca262d6144c42d875e4620dc5c470908e2e51310e5e43dac34189b8b72f9b8a26b52162385a2f927944917cbc248c9b2a3225e22482bdb5b473701ece8b868470ddb35044498505b9d2d0d43116de4048dc645b792b9d0d0f4385e5b676b8359))))
(k 7 10 0x6a8734ebc18e981c1b499906af21aabcad0e3e61886a1e87294635fb60c41c0fbc83e620c958782b8d8701c1b1106c930b5f3a0c7a50205e045a3c91e2e3e1e1881f1713a2f060c849e435310f595703e020e47cc41f2b8a926358d00cac83ce74b4311f379f)))))
(br 154
(br 190
(k 7 10 0x2f6aa923371907c6a0525c1d64433b58f23379302c040b08c341f036340477c8c2c2400bbe4a166a0fa1e2e6ad17449c7aa52e1a466ede052475e2c89d25297d1f434c848c2d745585c8ce40508e4a97358903)
(k 7 12 0x294bc988d2f70e61e3ede035255b7d08f0f514a5b181837d7c8cdc72066466f260e6124605d53df0b35010ba3f11fd918a40a448346a0ba1235230b2f703573051f0e62f86919bb78130a40fc787c4946ae6fa1aab407398351109ae918585325899560723390377))
(br 106
(br 160
(k 6 9 0x3bb914eb61287af883bc10787a8f81e4b09412c4ad835c4ad8e43d47c2f8943c8c0c058380e9600d2c0712b59d9834e2340f59db505eee2c14913e3e0307012669f250f29)
(k 7 12 0x3e03d1b124981ebe72265384ea4c987827c3cbddc41a07835bc0696520b939130305703c7ec4d7c368c0723ed602b341f0023f5ab652625388da3359d86812766460e7246829d6899ca58e65d3b037703c7617d6c2923045935f248050445a728c46dcb59d868250f0ec8d730b04a53ad8fc4956095cd56262339032b))
(br 114
(k 7 11 0x1325ae82331019f41c0737e2b0e8681a1d034ad7c8c5f289687803ad21c06e18b48d7a0180d770848eda4601deaed48cb6d00cac17c4c0c537a1f1a00cce17b80c01b2c9aea581961cd43437018076e24e1cd57401c399c1ea4018de12d064c368c0d370f05)
(br 110
(br 90
(k 5 8 0xbe1e2d39370e435650d435878b50f07299b968d6359d85609358782b0f39030b)
(br 178
(k 7 13 0x3b856058e818720a4340b1c81958389c818a4743c1591a3a16760980c16be9b809989c85afa1601b0a3a01841df9263c34ac0eb99683a310b7067d2d07075043c4681a06c78afb81e0797be859db5802c701ce40d350422d189c834dc42f38162634c421e60ea086b58b675108059785f995b4ff7394c18370d0742d8e0b4426e2cc3c070b6b3957a9)
(k 8 13 0xd03a1631016760e8786b580f6f03c0c1d83c860616010ec5eb68786948081c5af6b0b3b104121f4b4dc0d09d7d2d430b4c5ac3c0d03b0aebe1e1606148dc761a560dca65e3b770fa6a0aeb60d0f372d01e1601e63e1a6defc92010f0d00e5e4da34eddc0b298ec03858343cb5ae0d6403c35bc0b2341d130f14ea40c0d1224895e2cec15c0cec4c8329d4859a9caad108130b00626a60b42c1a130fd700b537714c2fa92d8337c7)))
(k 6 8 0x1e1ad394e078e49c756c468599c1f2087a9cb4004ad831a0d4ac35588de82ae16cf84b1d270b3b))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, true), (159, false), (165, false), (162, false), (174, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x40000030000108000000000000000000000000000000, 0x249249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.result

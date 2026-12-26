import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 19532 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 180 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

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
def choices : Nat := 0xd0942806dd8242c04100f85918007fc50151183bd02b051489a061e7f051fae774bcc321110875de0f02419f40c0dc49e40e1009dd0317d8cc7f087c895f8328038c56431407034f80c08c58ed78b4d3c3a1e889dcea1b8e5cc3b65a745aec7b0a9c4da6e3acfad16f0e0a67423bc05e89170d124d53191482e56b11048e46a0c07c3c243306cb8609dcaadf652f092d91a9d59ec62e1409c7170b6d84d228b1d40a36810116d7562f5b0a4392e9c04a619319097292dd9a4b3fa3c9e9862b01345a269614e5f3c2f97eb4329e8dc465c9f16a6d2ead8c8a950b38ce42381a9625b59165765633180d2ab531ccd0b3571bcf257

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
theorem closed0 : ClosedState 279 (0x40030000108000000000000000000000000000000, 0x209249609e40000000000000000000000000000000) :=
  (br 140
(br 146
(br 122
(br 103
(k 7 12 0x1ae826180b1a79190dc1d0530cf2274e0e8051d2fd468d237795503a7fe12fcaf6418d3ca780943eb9ae04822363b41a90b109d7355901be7a514e8201507143e8266a12688fb9b0faf8608505e45c02654768207b8973b4a8c7093cb2e0ad6048fc0887b97868da369a036ba34a7d34243e86f340deaaec3eb8c86b837ce411dc70571d41d5177f)
(k 7 10 0x8e5e9fc5c03f7c2f422485c15544889224e3dd9545c5518a920f1705670654e0a475541d0523aaa0ed3a381e790051dc33bca6f34e261a0e86e1e0c8321e264e0654e13cbf407f82f38b8498736ad00b84ca8f987f194d491ae8d4f06a106133726534e3c8ffc691be49be374f551abae55170f39))
(br 102
(br 112
(k 7 10 0x6f156a6bc381bc6ca6843fa09bc740dbbe8441778bfc323b2a0204d7d66012946b848ec78a75a064744fb01f6ecc1d50808dae84a9bc746c0daf8c90f01210475a498be4b50718ee604c18587949f83231c885f1d0980c8eb5c795ab40eb591e760a2c7de1300157632a8ec887817cfec5e52097668b292cd8fbe84246c5cc7e1cd44354f14f7368822b631d1b11)
(k 8 12 0x5e9fc0b73c1c01c46846c0ef425a898388878130b41d1d25540132a011d1551c14319de151b2440d949d9684b2395010bdba0b47a111cc60bd4c0d9f91b7d6b3809630ba3780848e85d53ad024020bec1c1f80dcaa8c503d291dad2449948149faa808aa8e1e720d81b213f024097904c1c244333e3a3c89ca8c656a0864fe942f10432213f010ecdb178feb40701cbfc1aec47ec14738d857d5417f1d0c5e76314a0f075513112b))
(br 114
(br 115
(k 7 11 0xae22008485f07014560369a32e60320a070f7b5110640ff0106dbf4e1362268ae0e53053a917b86e9c26fc25ae829c540484240553436020c95889f89f27d75340375e7287b808ba5482d3a6848d96693c1937032563d054d112dc1bd728cb4259b97449054d872f)
(k 7 13 0x17a049582f571387a1b4f114c3e43da74284e39775d0071b270ae9a19074bc41d0755d5ad607504322b41ecc6cac15d482a9a7a22104542b0d8c8fecbf11f787a2b2f02f412bad0723d2fa747054058d9380e09499c80e0e8484b8cf28da4c1786dcb57150fd962f0e8ca0958791501b6ffe2f75d4f70bdebf455372c3686d1b1dd48f29a2a82a33d01))
(br 90
(k 8 12 0x5d0902e1f5c0f79c7cc0da54275c090ec444704cd87a0ec3b6fd3d6f312a13aeba83520481b27c504ea52e84cd89259904273ff4f114882df6314457c121602574619384889ca82d283b5d0ac16246c50a230595012d4828e04c132bd90d8ec0082c8889e9a8674f2d504015509e560a42c0c0dd6836564e7e2b49c13b195427e700ec48d9fa0958882b410ad3c5686dfcc419b275d07)
(br 86
(br 104
(k 8 13 0x4030d0061afea008261a088261bd60369e27e0100c36bc2406844bcc02e380d0f4f730342208bd80a0346d3dcdfd40d044369f8117303cfd3f40d4b573fd00f3f18ee68e9fa088228e3fe06b6c263c53c4bc9103c242b110393f63010aa3a8e00e740776c2a8255050393c34be403c141b6d35c1ee068781a6d1b5f97304a8882534ac050f8311c050d49e506a158f2dd52351fcc1c6c1e6a60c358f02304ca8d6220a335a7da839d0c71ad34f730f29)
(k 7 11 0xcd8d010bd9c748e050440630c3c344c1a69b1a7903a481a8d03879c81a390441a09a1a0a6fc501a86829f8ebe185633a8838262b034de55397915003a8e980d51cd0f0ba3c87a883a1b75f0d1a792bc727))
(br 78
(k 8 11 0x2a884298fc0c04aafbc11048289235530d1304c551e87a4767050826e1d2383d3c97b87e2522603ef807dfad1363adf23b3868a90616a496645809e803cbca431978091eb59c0701fbe208e9485a2a978d23a8e061a8be5f6124d4fc43f13a892aa9a4882409299d21ca73514d2429a4a1da4438d43ca6642a849049ed381855a7130448d091d052c41d3f026015f53006361687c894e0109070d0b)
(k 7 12 0x13f0cac3da1150ba2e848ba22a24e08edb0e1605fe55790095d393d1505d3d1582f1c9e12af256044f684162a82158da05854b4046883fc2439233f0ad161598e4eda4f11c34d06f86618a855230ba4e13360ba2ee3a89387208d08a9e84794b693c075b4042b2788e1859a84e0e6078e150b0e6012385b48f21f8449cdc2b0a81d0882b1b01730b4f0f)))))))
(br 102
(br 111
(br 166
(k 7 10 0x112b1159c65391aa5a15cac2b9f89ca285e39652146a1694c392f490b4ca2aa2849fdeb8876a8853b290104716ca1522f509e78a86b4d8311070aa521ca1cfc4551f89691c27110230990c58e5942c23077761788ce51c488e8c7b50be5a438313113d)
(br 124
(k 6 8 0x3b1f48c1d8bd4c9523470fa460b46a8216916fb6e0985f56bd4d3b8107617cfd6447451c5a542118ead7a76911311)
(br 180
(k 6 10 0x5635f759fa542066e48c18caa32f6619ff557e154641ae7d2cb61cbc014a9142e8b404c53fa2dc92a5d21cb5acec0ab2a13aa1953c4d6d7877d)
(k 8 12 0x20c32206a455540eaecec634f897b38810caa958cc2ab3843a5dd9980ea08cc2bf38cc039da080e814b558b0811f710276f63a476715077d20479cfa0718caa323a0385283888269fb9dc0aa85e3b186321d8388b18995c485d409996ea705282ce27c24462f18b4a7672104af48e9968b76319271d14e8240ea94a206974cb4d552be86be1a058c64ac42a5856336b30d0261a079c7e2c603b9e4b18ced9ce92b41158f))))
(br 101
(k 8 12 0xbd7a414987d49078fea76a8de171e6217a2936c48fdaec0dc0815bd7d13550bdba06f1b29369d8bd0c5324c3a7e07ad01e1f8fc8930f9927cb7852aa16ce0c42318be80b6b3b8f1173e07e5ea9f6b3b02d16fa9235493291f89541c334a5bc3298954fc42c3ce4230792222379547d1f6f40f339c73fb03c76045ffa4149fa8d235ea9697af66213ef1b448ca99c3c3f3b088e8a61c8ab5ff5629859211cb6b48408e481430f3673f2f3d)
(br 96
(br 181
(k 8 12 0xd63f60f4dd4426c0afc4f64fbb28409de82f17943332ed7a7a1e6004e4551e8ce2a9cc79bb97a03cc47a720ec4801396b1fb055671d104aa6e03d54573d393f0f43d7f086bf640aa8ae7a737796008e47a1613fa45e11a96541ec88514b070bc041683d2ae94a154642ac4aa41c241d06c7aa22789da8bd1febb8a12f51ba883137062863a3f618acc33a5135f110c42687c544fa363d818b)
(k 8 14 0x1cd7afeb38581e62d4f42ca4791e82c558ac24b47e021080e6656b38075502cc4e594670f5dcbf0d8c4396553142ce32b1c656f1e9c858396510e6f0e5f59502320250eba1887426ca11c0b4c5978a62f5560ff310f30bd0f30ff166ba5eda82cc5227a299581e9b86e218f3770bd2bc7a967b26e1d509ac59f4855431d07686247ec0750c0d988528342663d51084632f4c4cc8101f9e0eaa3d138b11))
(br 91
(br 166
(k 8 15 0x8aa68b0762a492cd4541b903cc6c73116e663da8f882707fb2db988d2bd2a4fe4c1256a8372248ca3283ccfed4c4090560ff093f932f904e12228fd275de42f8ae20cbd2d9d3b290ee76027e2f88916189c95d941c32e4dba3e879af88761b2f55c5f4379039cb3b1e43e2fab52902f4eea60d6abe7d110867611ab9d20264cfde404f437b28463e888727e52027ca19e7ccffcdbcd639485f27110727e1c89813278963b2afe83e87283774e94804fc27113b09c0139570b)
(br 171
(k 7 10 0x431fc7fe72d1495a09b1686adb9630655a0650c09c095c4aa809aef3831ac9f9deb445b479dd2374163b231e62568039379e0c81059686f1d192732cb256361053cc548869bca13554876620c915de51169e7665bce5ebe83b2d5a9f42c9046c3f3ba9293d)
(k 7 11 0x99dc1b1db6c1b13225dc3d066fba60f6dc82521de079fb41d8eb6c36988f44f66bc1ee7863ba0262da65a18a1ca45905beb488a1daa604dd0798860f305e996831ad0d96a7a5202daeaa31154527afa7e31865d731072ca160ca921b317f3745608edc9a861b8119)))
(br 166
(k 7 11 0x396e818a59cb2dba761386272a60c4e41ca2a98249cb28728b17ae124de71613ee2c6c19b988b735a8f8adcc408c596a1124b596a625f2048cb6e0e5254c0924c5ebbc839cb063131104d962c77134447ebf20e58b2b198899544112dd6a521989cb7741c493383a256cc4c9c335bcb4312903b3f63010a4551365390b)
(k 7 10 0x2cd24c49c312b0ac0b6718e2cfa19c2dbc31dd1d04ec644887632a8cd962c56263790e2ff21d8c0f30598c78aa13118623f1b88dbc4b0798cb163285cfa49c81f31304e24131b1177a10f163a86663162c2a87b1d6b8b18a186f1d1b2700da89649c28c5a18e9ce1e47cc1b4d8b132b11))))))
(br 110
(br 161
(br 192
(k 8 12 0x458144f93a8cc8904804b4c5c3bfbcf902012d316134654de40cb729863027f16f92595b0622da7cf3881330683d431002f29f206822a3ee3f8777f1904e320f55d5aea26117be3bb7a9a5d419bad183d44baacb186b4c8767fb2a90f47dca47cc4d188452b1c82a1afe07c4becda3b04ad8c914ac9d4f4110f45f6113bb565e6770306378a4fe06eac2ac6c4412eaee5f9ac1455a69124d872486237098b06cfe25988ab770f6260489093b2d)
(br 180
(k 7 11 0x25b156e0f71643ee3e207d4cee0fa59798b25b87c4452f30f58301ea4f551fc23c582c3d5bc4d08774052fb03b3705a08478b05b787ad196817cbcb7800b785a787a1091da4213719c020b461e1bc2c55d10e41a3c9647dda26e11554b2114ac1afe0a268623ee3f96b6847030c4aa729e32628c567e7016ce0d19c3d4c33c8797f70b034115)
(br 172
(k 7 11 0x2901493c68c9b8893fd48fee60a078b23329146598d2d8598d01452eb027fd3d109d4cbddb86e998b102520781eeb3201316320cee9bf681b969d81b06eacb40db4a6c584699194b61f6fa39222d9c0b29006eb32041018b9f07a9b80d018081ff41104242085a5b3828a81b1d9680e85a8aea56fe0d8b49b021c8016f2b012d61b670b4f)
(br 178
(k 7 14 0xcd0b41976bde49522584d0fd7f79f064df6061b67c02b68187f8a875006794ea4216ae0cfba171a520add552b23a9640b132161e539a26624895303edf27b5cc5314c0a642361f2d203dc7cc0f7106a47e43b2d299d0b41ee2c665a5215990641f90cac816332910403571048589671505c5)
(k 8 13 0x6313c2c5b859f8061a1202a1239bd812730ce3c8a404260c2c3ea401c180081a78d906314c54745530375606eadde04ec3ae188f450642a026e00c0d7f15454041407b8087b83454f0905405c53440d5ff558fe0c671e834908326e064ddbfc3f4028c87b8681b814346402a3c3455fde7c0f6f23001a08ae0e2483d9009088180829a7d877bb068a07f312770372419e853031b6d4d)))))
(br 166
(br 66
(br 179
(br 93
(k 6 11 0x4e62379c946330509c13d188a0133d333c1be35cfb403c9e8937079a749bf2484310c49ced1bcc4e41a3215)
(br 171
(k 4 8 0xb67ce61645008169e1680d01cf07)
(br 197
(k 6 12 0x85156161a4518c7a0b0f4210b5f90109c0360e6ccc0216f8d0074dcfb50616159d278558687dac168ab2d4dc187603cf013f07)
(k 8 12 0x1d49fbe01e0ccc01cbd59c073c808a88327ef80e6627b945107ccc4bf5b94cd0727efb392e4e3c80fbe028773ff073312eea3366837064f0b017f91f908aea1e92e16020fc3f3f76707eed830b7756719e78083976079aec02061bdd9c03011d002a20b004ce5e7405b3a78970393f7c03c19980d1d1e404553d475016464886614041f87ebe6ea00cfc97770107043b60080617efac859c74cb1ce140523bb0cc00999ff8020b08bd60133d364cbce80b674f7f9b9))))
(br 143
(k 6 8 0x678f8d4073100e628b02c0a07031101d67069364dc19371fa77200e3ece0586e78470b0fb8670b5fd00d671d035e66c0b3a862be8f8d2123)
(br 89
(k 7 11 0x2dc0a4bc7b936bf3b0ee460f654ee2c4bce8c4871ec95839b07b672173231b0d71e2de161c8b3b84f730b35035360f2202c851f845a0bd91607e15f89630f41a023852f3274a241c2785b98e66aa207a76be350511)
(k 8 13 0xa92ff3c01e79f91e0542c7a0cc041f3d2c119a52216e62ad2c8b0a33a3600b21673f10e163d014b3b0e66a8703c880e0f90666278180e1a163d110cc333f1e86a37b7b9bed0e087b506e617965a198660e3d00415dd46639e6f68ae03ba8ce0c842a1600bac08444145f5123d21ed0e680c4803f6998162a0342c03570517676029609c5fa0e0fc683781888e63e0d0b51af11e3d81f30f8dca844200fce8f8afc99e985b9f693c0b07e16e69b07e423307833fb5f))))
(br 120
(k 7 10 0x2c379580fab1808c40a818896d7856150540c02c04ac6e155f05415088c43f41598d786edf05b196e591622867234d508d8031f8091c1945912840b16c540c016e7d772115d4de9a56223a338036f1123d5e05854de0c8547d58c040260a56ea194509)
(br 96
(k 7 11 0x6a687de48717c483799f1e73dd4af16cf217ebaccb482dc5aa8f2666e18d04be219c34bf4091ec4f1411d001411d635b0ae67410b050b417cbf4b4aa922a8cc671365f2f2a22bde42d0125adf6c93ca09540e0c00c1a82659967feaa3ea17c8895f1f79cf07)
(br 60
(br 174
(k 7 10 0x5b3a0b5d665ec04cfa8ea2717e87d4b7443f097ca3e2224243e353da13cdd4aa4ff2788238fa97c557440fba89e61355edcf0e54f1990ce274f32d25c0fa9689aa83fe5f0b96eafa78db95e33a79968ca4801a891d043c80d79e9212a40f940e808ce025e5447903e5191940084aac1dd487b5f4d11635526cfea0684767a9012f62f34de50133605f7b09dd14c12a29a5f22d7583)
(k 6 9 0x42a247085be476f11dd4af0aa264f9d111caf31b783aeb32d214e5c5f11a48b89004f68c53003d316de4203edf16124be5e406c781bb63901b5f3ad15b1937))
(br 180
(k 6 8 0x11a53016caaf9d0f40ec86be74dc3b2988e173215417ea086858f4142fbd8658d004bfcb320280c8e09e740d5f4f325c06471f52d07)
(k 8 11 0x39d7842002435f3a6e02ea40685b98285a0e2bcf39e0d73c0537c80b5ee7db9a24dfe49f2198380133050665f219a34b4dc0b64c736fdaf05f2ca2d0fdcd1b6aadf06700d792ec6120041c0aca66468751cfff44579a4373f3d0eca61d9f83a8f745ec253417e0a12b604813d219c24142dcc065058b2f9230fcec00828026e13365f87ebe7285ba60844c8e7ff52194fc1f93d848cfe13dafa682d1b004630d091540133659b0783))))))
(br 171
(br 143
(k 6 9 0x649cc4109b8aa1d0103a31476f0631a063a6260f8c4dc649e2c28ac93226325b4ba4f6f3746606c1c3ca682465441b01c7c54040f9487eba29b683e1b07ad03)
(br 89
(br 111
(k 6 8 0x292a80c4d28d7d4827f0d052370d01904dd57d57cad140a818341913cd60d752b0102941210823f61525c2941510304cac02d04a4107ac2c2951a30d57)
(br 174
(k 7 11 0x68660607ddc361a826e5441fab81a020fd5c1f8180dc958313f0b59e26c1b5b681db1f480db10a8368fd95818085d3b21d045d15c642a9b021346c87628f8d14d83015d88fdd34343da6b5864bdae8fe2b871f1f35f0bb0e4105401754d3f89)
(k 7 12 0x1b5cc646d3f4d07c0302a9b9a07c0ca5b46e0a40d3ee44f02403896300c048d3a84f035951770db2e150b2324e0a2ba6d213d03e4098ca25080ae9b4a4008a897752ca8a7818da370048e9e56761bc731cdec7ca40a98c0248a894ae813a88ac64dc004540151034f0bee901c485f9f18c0206d610862c62b136d8b)))
(br 179
(k 7 12 0x6e21019515d278186e3f038260cca5b40f5070300981d1f58bc459db03113a317d1e527fa324e158ea09eca347e4217aa5c2b13194501955c591a5d420b3b61ea330a8667fa199fd81808771e9886e150c6aa0a3b8771209eca34006bcdc648907218b01c0a1a4b80a426580454013303e9)
(br 197
(br 53
(k 7 13 0x43d068286e0122db40d05eb04c060ad34640d151343f71e876d60382b3215ae8f8f983f6b0dc186315007340a8680a06f64880237c206bf806563f3d6085b4749082103570503404ff62415d98563fd6b1ac62ee00ba4352c25ecc7585948181a0843d52a0842d1a0a06ae068082241e344d0b03ad51)
(k 7 12 0x3d144340b1985da327942521e87aa88182c89ae80e2e9798d43d4038f949083d8b0680e4d030da7e0d9341c860c13009423d51006020d1e828d12907bd7aadb2346f9103a8909680de90025633033245d07b81c072f31a87a80e52421d866062681b890721830ac020cc046e0a00c15d64f8ff53f43f1ff25909680ff58095c00868aa9ee9a00d08410b01f38907792115cb))
(k 8 12 0xde9509920fecc06a5f4a847cc269f8360f0642008423305dcf0f52b1f3084662b8303142aa00998b3010d003d6bc90841790103150cc2b069b866063a9bc336fd18de0143e4daeafe3794908aa0077ccc0b0302c0b290d150ac66158dfe90d19002c618fa4345405014dbd60f5b40a1e656a887f12037661f23f285d3627498a59084208d29750a68d446315570630721025f59485a8d68478baeaa3464f6f03af2d)))))
(br 181
(br 96
(k 8 12 0xc666bb664708402a098cbecb082da2f10428252b31d0332c3a72ae18caa7232d54cb025a6a11d410332c1047d74c74cc040b0058c2110404290081b03812dcb03e520170caf1f92152f7202121de5c3f0ff98600edbd77312820bfb96d812f11b51c63142090319aeef282020c61fe77b00e1226d3d47e43f984e1803c08fd8078123b901c43a7ab24b5ec0915eea0bb91f741291d67)
(br 101
(k 5 7 0x7e029221b672909819015d84c16546cf76139b6d)
(br 111
(k 7 11 0x3aac8663a8063d5f57339495600d2d7c01c48065b960667cee19aea3f22d0071232da3a5d80619d7968759e0420a883d4b113d2a12daf01fd90f5102970603a0c52286bc0eeb12519461ea751496e582933d08512903090191fb2b0ac1481a8ba8e808ce25dd41d2aa786a21592b45)
(k 7 10 0x71f03d5f5142851af07cceaed98cb164194f1d5703b2ecf023341e43d7ad3f2ccd07eea9e3a3301e87aaf9fd99a4f1d5101164ae0993a8113b8a3e4219cfc742c2f8ce1223cd9c765c410133204971bc844b83d091a0baf5f082021f00604744e8f82f11d01095129))))
(br 121
(br 206
(br 179
(k 8 11 0x68de67650b607150139429271943ece0547d43d290100e6600a7820b287d9c5b01154f51f90a407d56c04540dd18332972f484bd792e52cace00741151f51480bfc815cb28c524e1481f838ab2b38151f525ca406fcee4b30ac15050d28c0594cb9384f07ca42c28b2c5b78076d37820838a8fa83307136667f63d29015f02b0707414346d07c1c9c290547c03fc54749751656702ada104547d41f2901c3)
(k 7 9 0x15436cf036f69b0e1bce0c365b033924394db838cfed0321ee67f680e9392678841fe17e8a55c547c1b1b40daf490151f5148084b6ff386bc2fdb948683c885d12c1c348e04232146bccca405b2d1938074da352c27ca380eba8cedca5b6b4475193c23c589e5f0b296f31))
(k 7 10 0x1c008aa0db40f9881f515300751598303e5207d4c0d311f31020f0796021e10d07205b4568698d7af83e0fd626fd48702c7f3c834d0bade62ca068cca21957dbc17ab74c62b0de90b23e10b2b39363ca881f7732cca0e2a2b0109))
(k 6 8 0x3a4670dc348ca119c97bf2bfa5b4b45108ebcbf29a440d0360c8f2d7cca0326e8a50808520122829330de909))))))
(br 114
(br 161
(br 86
(k 7 13 0xfe67f6c0969166a61a6e6d10e42a7c7e2c090fa1dac14014446e03404226d1d2b890961abf0348a108e594c43ece9b47c06c38656f311b47cb4048680482c3958b9eb37c24e425b853a6d2fbcfbae43697f8acdc875c4589f056b2b1ac6d1f3904612530df7c536509e9653570d4d490421093fd7e4477d0d10a976d2b1b)
(k 7 12 0x3a8a8bcc15be8da4f750de9e6d15791bc0d2798a9683a8a868e47281ee02ad0b2b0ac3a9cd38750d03aea56160923e720f814ac1c978accf40133e11afd92d4fc3455372c2b05810e8ab23f256ea33c570f52b151d4034cf37ecaacbcf2c56e7856def22a9a1e81ea561bc84ea1622cf41a0051c05572b152d41116472111c050b0da3))
(br 171
(k 7 11 0x224310a23236ad2713ca31d464144f038d8a7df01d1eb401c746f4e13ecc0ff1d1be9e058fe90bfa0f5a2a1a02d415d07414542d473d1161ea0b0d310abe5bbc549777874052c87e2b975219616911d09e167e9a3a8eab20fd5c43a0b9eb4541c012ffe626e0dc0e623f973349f03df35b444ba82c766e224a30e09071b60db1051d192b)
(k 8 11 0xca48548b29a441ca483e7b7f2ea10d6530495f48268ca482079e0ea4f4391cf521a2a46068da0b256da3a06b28c8d606be9892b1e8f81a096421a3da917c491ea5a69185601b4e3a434572d35461587c07b8e868c8482be8720597f842391d146a27a0126d9f1d032596be92b1dc1e87ed5e040afde9653393a4e9852bb30ac8207c0fd36a0d488202e5a69e808a83d278dc3d5483e9a1f2134ac7ada7fa1ba8c0ea702a9a1e96a8c2d076def02bbb6d1d473b)))
(br 122
(br 166
(k 8 12 0x2d9580a01a12e6b66e1b9480d136f8731a9e032b66e0ac14064e53dcc66f8e2d93dc2b634f03b026772d6c5b079373908436749fbe2f7bc3a459ffa345a869062f676d62d6d1ca554619b8560e70cf26e0bc12728d1de1d3b118266c171c8d07cd522f9790dc109c91e741a8ee443909059b29a70461a534982d4c56f4c49e18733106ade69b90e0656c14dcd6ab7a7da08c347616dcd4d27a22d8463b9b839d33)
(br 161
(k 7 11 0x4913cad5487330ad7d2b00a4f2b551542d076438fcacba95a0d494e330ccb4a719ba805649ce754f2b19e5a680da715a8eaa24874264f460149c0236a094fb3e86a784e06898d81f4e75f0c390378b39d779491546b8f889705550ba1ba6e691316098811f0f7248293e386e1b8980f71f05592b19)
(k 7 10 0xc4b22ad183a320afbc131d3b02af7a3a48a6025540959e92b1023e249194e29c344c552786ab25612fa53863130f8a466c5526d3524a71763aaa4f2c959d8288d0169c3419270d4cc0c93826199091c746c210cd46470dad09cb2471549e59050dc1384db46e468572a8ec482e383a370981f0f70559192b11)))
(br 90
(k 8 12 0x5424166c5e048c5f42707e42c0fa5e3e0a2a1b190d22a13bc82952c14544f361a4560b790120a11f64ee6d0436d3cac2abe8582b2ff2095408d09ce0a7a2b961a63f21614ac60a41150d8cd49360f9eb815049e828ba103b20105150d891159b3b001d7ecd685d153d0d88818ecd6803319b1cc6c0ff2e8959f1ad7e46b5daf16a0905ab015a4f5f4d42b1b4462b053142a1b02b12ba7600c04560df6324e361586b5f03ad1107)
(br 96
(k 8 12 0x269a0d2d446311f4de2f10697844069481e6ba1c82b410b6d030394b3f1003012f173b181d0d0021206820b1e318de40a0858277a058a4ba070d074c61040c52b182cad5c7480c12234b00cbc04b18c67e2557d670c6018ea08082c481a1896a1a036ac1fe9ee06d781a6e0d56ab91f882434a6742d0b49b06034be4092db5070fc52a1136c01978874c60282550bea460e48d9c3f1010d050f)
(k 8 13 0x878034074c0681a0a039a1e5217806e9c78e91a76e680cc35a74d9b061e2a46ba61b0036a044153ae65b89f7b2d0f6036a3e8090882a75cfb73419faf947301bca337dcd01a69399f79467a7061e52017a4057f33786c035a406b4d784183299d0ea8220868287e38580a8b08805d30b0446c370660b051be982fd2d20c5a679a1e178c309328e6220088485f5a0dcc4199e8e9876db8b61c0347cc240503677b41984e8b9e6879481d30d02260a158ba223607c5e4160681b3a439cf44dc0b2a8011d0d050fc727))))))))
(br 137
(br 105
(br 181
(k 8 11 0x3b8eeea863e02208416950ddc472950d25540f2c889152483c5c24d4c09630f45331de2124d8c5c08794a407e22ba425ea2ec3c43f1491c845d0cf4450a81d794a50c2e1e20c756125311f9e7d6d08ad6368fa4813260a56229162880488c582a1bb95618c452bab0948c98ee0a2218963113f05fa51f2380bdad5c898622a7a981fdeb11c1ecfdf747f624a50f2bfca8f2b6d4925)
(k 8 13 0xd624c94b10509345056b0900a32124560a8a02b6b6305250d02e252308e0d190b88e0d25098b12405fbd1c172509910ef4595094ef033df0ad61a0fc7c0545046a14751415ac0539819f7e181c0a4a11d3c0a8a1a122541a4604a0a1a01a25e18f034151c262c0ef47ab6b00e1bc2125f374510b3f910f03f6f1630ee867a0c6bea7e4a2a8940504a12afaa1d8bb8423d4d8b2b454828161e1482c9094aed6a29de8f6c8fc1e0fd8cb13b82b092868863d1fd11))
(br 154
(br 115
(k 8 11 0x21848591aa8c2d548c84be8a6310671623a98159485ce9560767dad0a0a121e13afa6203c2c078594806ba4f9ac1596d885a5d8505094b00a2e90a0a32121742b2dc64fe0a12fa057c201d58394c4aa9918338b2980baf9d1fc1c8518dac14243c0bef7c20e0020b3ea62d41c55d8828483f7050b21e2050ae0adfe1fa0385f5ed6298a8f3f7050f7234b4d02a250050c246fac80e861982c9b1eac80203a8a1818239919e8618b0839295e18ee95c150548c623a0a96025b1050900b4619317d77)
(k 7 11 0x1b62c0a120f51c6d1f14c0e1e233ae43684b58e615802b3063e0a960f83e00e0db4bb9a0020756175ae7407e260ca69b6d2f503e3f65100dac14ec18c241182ca876ba021bfc3f51c6b2a877928a1e02a0212368f8121880401035d19c9b6492a280f1c900306b23e962e936da1440c1fd0f928384b2f3144d9979d0ab160301053b77))
(br 91
(br 110
(br 210
(k 8 11 0xf2217c7f220389a1e2a61e0f644bb28a49ba7e17c01671f773b07a12839f87e1f770ec0d3b839264407530fc012501c20c0624be163e5f8ea03bc82dbc405950d069590f1249dc953f3d234b304489485802c34545fafd9488be07e783a684b0307716185cc0c7c0f130a3e40b0f8768f07cb2500fba58ef85207883bc8b21672ecc2c342ec88a20f107d6584f5dc911d891018ee24043b44922c2a20037206008b72975914b3f11)
(br 189
(k 8 14 0x1290553a9ea3f25f0907e003163f06cfcd7803b9003120286dfb18b9039f9da39e8c9948482909530f00e9324809471e5105c0042fb4141fd0f83bb9d809b90ec3e921fa88d3e0fd288b11fa8480e5916f3a52461b26026c4061687ceddc13b272b667e9602ae437029b6058d07c0102f931f72322c434f60e9a0a2db3f91704d0323ceee444e28f829722f9e09731e0eee00701b9033f11)
(br 182
(k 7 12 0xa3223b81b72249dd7c24e126926923f15ddc23269241186bb8284611bb74d9a4aa4922ee009f92a58a223268fc3b4140e1ee04cd81688d2f1765dcec0924c745d3fb0bb46173d054159d02fda15e11262e92161e18414050a73fb648a8805ec8286a68a230a59f807c2c7c4140e01c043a0b7142f640737705845d3d7711)
(k 7 13 0x38461e2a61f8054905f858c9302c5cb3839f948480e4d24833cbf59f88c891ba3fd8b0506e83809feaed9ddcec1d0fd1d7ee1f96846c21de7ee3c2300fd149186846d3264d0eddc07a1ebd87ca38789fba877c10383f95230fc2d773b014b03749414eddc7e2989add07304ee4d050d11))))
(br 160
(k 8 12 0x3e8140b0ccc70b290f0fc99910381ffa3024163d357d0a449a35487e608f584d4158083a580b2908c4e9484b08c20912cdcfc00a581a120e1e4a15c048a03c240e00b09288e1d8080161df14d5c3c47d6d830ea9feb6c093f330c24aa203c52c0103f43f33ee370f00612fad30a092a601c94470f4043c48d2c07489d84a9a4052c073b1a54c3e64168386aab929e80f030b3517)
(k 7 11 0x18c02ad172d4b28a052f20b0f16584940eab40a2e1f8144b0712a7d4b3503c574b992511445028b82e0500b3600aca583c608b9d9299a4805058552c42ab454447d0661677c66bb5a220580b73290f4500b012ba58290b038c70b7301d240b24524bfc3cb502964dd01c07eb3f37dd6ee52c202dbeee007a1c44a6644b07b33f15250d)))
(br 182
(br 70
(br 166
(k 7 10 0x1a2b550133666034669e1617e7f56a530fccc05828a6090393278b85a9fdbbc66920580b9929254660a1a1e8c2a23393067161bb5f0c04b18c3bb362d4be437dd01e61a12169e4a2bc7f6120289f16931d06f46173d11e2a19e3c1d734f11c1a45490b43)
(br 171
(k 6 9 0xc29e2280761250d23c5d0d0543d014363c030073fb60286eca68767e66b242a60ec801c5aaf0584253d7743)
(k 8 12 0x1264f244332784a491e04a129e922e01e446d48bfd892488e985444f1740b4fd9003271e0942c0e9212861750c430932a9fe321ac1b2a2a02b670ac1a1607430918968be2791e492d17017584a5d47dc038e8ae162a05e4c8f24858f40e5a8606478ef9e47b084995b503ede068fccc53498a623491fcaa7f9261f2149193122f6932a309f8fb8ee3f4992a03a3e4524b4952c0ac638b9e92c98259b4f00eb3a7a381402d3c7dc644f07aba4f4701c14b40fc1fb49e4a134952ebb8e806250b15433b)))
(br 63
(k 7 11 0x88a8693c158293c0524c59b5470d4503fa060ac142594c3cc72d039319c07f39bc0eb78581a78b83f3fd852a32209ad6560d0de627097cc20396c881a58bb158f51c4bb58a8777b08f511752c7cd7c7728877d947a596819d80f7318c40bbb8f81817773d12295770bd4d9054d0d110934b7b2f8056324ca42475378325537a7881d4b13c258c73290b1aa47173d0f43)
(br 110
(k 7 12 0x153a84792838f5bdc62e184a0e320ee4a0d117fb12262925bf404074f01a163d8f4b0458a23cbf43b250703cf4ff6088ff803c899c496fd0101d3c35858f63d2f2c038952348bd928ee0964a0e5a17884696f6763040e4a1f98688d282480d494b91032443c01bb9d8050d111d0479291a583c8b03eee061baa2df770d1161)
(k 7 11 0x6f6b031e8b8014b3e83c94158282885818560a2e12c1c55638b92211e47bcc2a20c202967d590ec3d4ba52593017030b0220b3af740c11022c208b645fe5ef2a6f8b26c0bbd879d92a781603a160a167bd1d144b2cd2a910f0a40a562592a229161250d))))
(br 70
(br 166
(k 8 11 0x158ce9e26d1c33828586893290353ccc77c593c2cc64ac02474142c8e076a4aa2a1afe2594c66114140023f2d21207263391c00d081a78b83b4b2985a9da594d24005262c3f033306f1626cb30701034f01c4f2f713d672a0053ccc09870d25166be3b0b947dca97f9176607a9f69251075aced2c4d1f8894c49b6c047e0d0ac7e0d19c1de495b7ed789b07fc989ee6521485c921241f24031500edc888170701034f630943)
(br 171
(k 6 11 0x3b8fe82517b97d476b3778b03e15b305c0f923f01501b94d034300c45998268aa181dc82a8f3092a7813566e51e2a3fd68f43f2e89a0e0a9cc154d05430d)
(br 181
(k 7 11 0x27a181f25490070925930549e1e87d240750c0c19c24b4140701c24964c7ec2d2e91e14c533fd9d0163d0d24031d4072d0501c964c25238031d04a0245050740e85b3a38fda7b580729c984fb470baa71e006d63222dac540725014951086ce250574307d262c218e85c2a336705054512d23d4278094624940fa581fd0109430377)
(k 7 9 0xe17d247db44f02a664a0c80e199fd88f5f12e580892053b81c4f931d43090bfc6610dac6b932b162d27703e12d6ce0d70e121a1f926d607dbc47338b16646090d250d6038b51c931f09034b))))
(br 115
(k 6 8 0x12a4ad983a0f18fb4b230932a07881cb30149f2a279edad243d4c1fd1eb4250f0140e038fd7cc058f4311)
(br 110
(k 7 13 0x223b8fc0f81888ee76498780f8281ddc4b089faf9ba81e0199d2c5c81888154957884b4619dd44aee7600c44674b02c4b5182e24ee4497b944ee7fc0f00cce96115f3010443b6b1e85a3d12c5d169db5a487a0880c95dc250bc9c794a0fe876118b2514c533b07b380200c482e470f12e584111d034f)
(k 7 9 0x6f2d7b031719c472b7f0fcc5a3f05ee028f07309282b050fa690789589653031705c0e1f72d36b2168fcc20751259300a17f955fd9c3183a162e06359443fa6e98c30a897f80a30a88062424b694c23d6060bdc048a118b254f))))))))
(br 139
(br 160
(br 146
(k 7 12 0x34c2a49b40312c07620ad143e4d4470698549369089c21cb8902f820ba483d0f9069458f95fcc7b9ad2a98030d291bf01a0c29b227f080c36c88016948a0df9a89a1c9a85c9c1285d1ca70d130906a1e1d0d424135252cfb4a0d89a259aa487385074bb09350f4523)
(br 166
(k 8 14 0xb54722d89121153ed6143e5080c4732916c4d4a106602250c2022e0613c170358a09a90a0ba84451db1210423931e9c9400f841f47ebc24203177560b62ca559f51c5c4c2403d88c71969c940d9f5945c4c096ad947d45bd1361ff0df086f250b8976504a2d59a98873850146125219a82e0d45c1a8b9ffbdec10a42524a1f63a8212925215fc39095bb012117611f10c015844c94343eb08e60904b2ec7fe3df49a68b9b0c287b1d30c690b09354523)
(br 151
(k 6 9 0x4327732fcd40bde825bf01c2906254927461bf02f42bfe11f10c291f300cbfab19542039d253553017614504a12d2bd845730863e96c2b58516a4a4e1841f4b0dcfd494457d3523)
(br 186
(k 7 10 0x851a996a328dfc4297cd3d4310ca26125f6248f4d45d1c05d19fc0b44d7a5f34f50c41ff229182496898497d807feaa482c7a6a2e0a08c84360c4b68c0476a3c9aa5a1226bd2fb1706c2d490ca620984cd8b2a308c5a020271cd517473d3525)
(br 191
(k 8 12 0x27147061ea751945e618863a65a18a7d46a0e8c4b4a45c850ca52188f98ab312d3543143225097e6a27092acc4350a47e42783234506652b31095c164859c2d57351649c239681384b28723e522e062c7aca9532548c0311ab846196749ede24b3c5a9b3311c8b220a28f22298a66dbf972440c059c91ab9a832b78656f48979a7d8466f48e1938a214cd40fb28dfcb8a7421bd94c6f46526d1431328359b458f0465fd023694501e955d24236125c45a19b392125)
(k 5 8 0x1e14420227090240480c892821b291c13250511b131384f1b35290917))))))
(br 180
(br 161
(br 120
(k 8 13 0x10a361607bf8250b01f5355de0fb9f16f0f7f0f71dc135e02a2fd17c13c81efe38f06947106d3c4057439154036706e32de860e57a19b48a87255190e426062eca0168fd01193f819571981e724a1a068faaa1c8340f9552ff0aa56158e42c1403e7c041e404af5606c8da4dc946e9a83d42a9b874df2c3c1094330d01ebae9ee2cc726e1fa1c87cbc8209baabf8c8250f70ac3f41bf0aa6096b0764aef5e269860b3504b867f190f99745)
(br 115
(br 111
(k 7 12 0xc5dd7c3f9c9180f0fe1632018a8bfce8d4d0ae45a30af3efe72f60e47f2f91ece90a39098ff83e2589887246ee27c5ea9fab1118497b8854d1c9624283d4820213c65f8dc2187ee16d8b48ae37194b9f07296461fbafc5f038587)
(k 8 13 0x8a0aa18664a0e34fd6b16a5801298482bbea2a5f0829d1c7805c7d98a69bc61357e1e1417d4c8f4b191291838c3c9abe0afc61fb0aa61b0943ea0563c72f6e34b99194a7007de02e200c3a47a74b9d69384228fa8f89de03af08a9ac202a02b22c9169f34433f97a8438cd7fc3d443030cd5e630569e1403d1c2b4f3e13695d0361fdf67c479f52f8447a997eaf0a8e1e407abfe80a18a863e1b4861a10d23ee1266298a61fe724a2f83ec4d9c283fa5bef08a6090e52e7c59afe146500bb8fb8ca019d1937))
(br 110
(br 172
(k 7 12 0xbccf612cbce8c10a0b8af61f70ba965e6b205d8a7f9f0f88fe1055416ac0ba7714ffce005c505ec98a0baba30f52d05c8e268260db48b8588efe1e12dc42d1b02e741b38a74591f7371148d5911dfc14210049c4f50369a0fd7b69036ca262e3206cba5ea370559f01828262e3212c364ff2d17704fe05af68fe50b6915)
(br 68
(k 6 9 0x48a23802ca450ca1f208596be74dc1fb9c8af34c48087965065147dc3291c3e4030c466be745c3f8625a8e0991c0223b7b2825109ba282802210a82a5f20547c7040f97f5d)
(br 224
(k 7 11 0x2e8008b815ad343612836ca4617d942f82a2974c44708e37905948a2e16037c96f17c5d9634168c8db6ff0fd0e242228cd7bf878be0851fb6b098b90a010ed7c14ba3fe01f2cf3a363383b373580fd21695f05c693f7390cf3a014743b373580fd21695f1ac233f739bfb4b1f)
(k 8 13 0x3c4a07d185423abc3c532282acb322c803c20c83d94358c8951745a43d1fedc13e109d942257cefb60db4a29b81e03d60c1e8e18f04fe2aba225dc55b8c281b8903ea6ab09fb0a366e03f614851b6999324331503e22b827f1eae83217c3d5bcaa229968c17c7cd54322559002d261150528c4a1514c151b0945f3b87e80221af07cce88a0db2e8b490ae106d141b18b29b82151c7fc7c776505014050843d60c7f0f0c7827f155d9ff2f7))))
(k 7 12 0xba0c26e53b4a39281b34c38f2005062b82ba0d70f2dd5007ae698765170d32e0c8acbe42f50334225691872e34929beb8a1694ce281ab4d0ac8a11c8c85e21bea928ba28fe0e427129bcea647c1cbfae87d81f050f48fc62392982150a607660deaae56438465e20a1b0e4397b531f2380b0f02c541a40c2b82c0ebcd7c72f6188623fe1b87064393e8fb82d795dd5651713))))
(br 105
(k 8 14 0xa3272b81a472511c570a802f59ac7b695f1906cc451a88f6325eda5aa320bf5ec5425945c07f1c91572503e18b28290e0c47df551c5df4470344757251ec03b305f55230be464217deca63d9881b284a04bea38b8782e0289401c5c5576944fd5a94c17b30f62e1ec5c542f8e5ec96947cb54782efa8e7612e0595a506853a5470f402cad286ddb0963d1c3aec4c74a80d7c1403530da700488e5416946b4717e3)
(br 119
(k 6 10 0x151a381e8a0842a6e5281dea92a2d08b9c60545c1795a5009940525c95153cbf0792ce35308e1f22943e65c1fea381b17a5a13b037173b05c3cc5446513857c6250fb)
(br 112
(k 7 9 0x4a12d1a180fd8ca18468cc38316500eaa88b8a55106851170ca2e8606068de914fb0370c952c218f8511d0101901510507c8a25d440494ec194645c1cbf8943ec15464dc030e8b404372c85c7ce70dc3d417030dc018747ec5c65950c094dc8c87310d71)
(br 182
(k 8 15 0xd89f2bc601d3fc48a2b845311ca9284d9917c4d4f7be34b004a7f7560212a78014f17030908617039105c238b819896819a449425c3d70941a0ba19e93a12a3a9e8a2286858784618be8172d030c5c400c04ca2e09e33860b450f294e10911f1afd80f901b0a25496d4ca06a62150c0192a5962bf7d2c43e444ff38b8c0e6941b2a4a0147fc7119416ac3092b5ce32afa2881285a7a2994250d0f235705c47229283bdca5862e228cf43d0ca53280bbef0a151d44650fb21)
(br 189
(br 77
(k 6 11 0x279d87cd981f64f0eefe5c1945c2c9123928029e01c94348606069c61f0bec096ed0c3dc3092ebcaa58f6450f9d8613449e1ee324d15e5f62efa0353c1f62783e0d995f0f23)
(k 8 11 0x71114970125294ca339b6a68ea21c5fc4a1f62988c711948b3f71e59a8406be079176c03ec3c8c1e9683c0c050c488089e04b386509014300191d5278b80e2de305d0fc81a980dbb034dc8dc4b138d9ca6219183e4cb5cd753959d0a7420f81af966975081a069e9625cb4472285aa5430dee8e12b0e954674430fe4b92f7a9544043b8089725454f3b0766709e8a0d53a105325025010d5f10c074706849fd81613c0494003c74ea24f17ef0312ae61cd3c050d090343f7b3508af43bb5f230f41))
(k 7 10 0x48a47250dae21185f311187e98c3c3688eec17ddec7ddced0c310763e0e07b8d743ec7111497012500a2ee312a884a1f63683a0fb3b0ec061d80c17e55c48ebd4bdc0b40db407cce922019f3b12c157103fe955f258791bd8153b0785f2371874399)))))))
(br 125
(br 146
(k 5 9 0xfe072ae6f151bc9c1c8a8075927a50e4379f98240e4e02ba1fe1c0ae9c2b012f090d)
(br 106
(k 8 12 0x3b5732434e485664236d6f0b62df6e6b142b1bd0f2479038ad286f97a99b43b0716bda430e33a6d0ff770b6be6150d6d413a1c181cb49bcbc03e49de2cc98a1e6ec131f4be248472274bd6dcca41b00e762a319c50c10a1938118fd8473a0718e3f6da425b6117e960bc8410839d8a8462f2b12c23099d8765e8611807c5432712e038d43e46962f6199810639bb9847325e3905f4e662648c590c2de26e5eb61a08c62de0a55b0de25fe25de5a486648c10b998a58211b9acc5c401c244c621a5cc4b0996c4b2199230f65)
(k 8 13 0x1346cdc9c9d0340e661e06866c213958a10649dc41f184561a5e7e6b20422ae20d83ec25e0089aca1782c342e979c87bf8023795c23010a811b2dc8c4010d5cc1cca48e647c843c07dbf7cb22accc06ca6643c94ae93cac041b8493a3e348a62b009b868c89f07a8e49f07a99808a85c80b18ee621749d89730814b29428965389991f212f0bc1f21198420a4ac325cc37c529211f6f0437e1d8370e06c1ff85991f2f0106d21bf02b324f084dcbd5c0103d4dc371901f2115ac804188f83e0fcf83edee6993729277143)))
(br 120
(br 190
(br 115
(k 6 10 0x8201c3d5c2f2b82ab6b21785eaefe0ad044103c64d4b6002e3a08e858cc2bc74acc2b2074cc1ddf192f45)
(br 151
(k 6 7 0x1188b2e560304656ae228ec237a1761415a28570276385a50a07ca1415d5c48dc387265232f)
(br 187
(k 6 9 0x38c5e0e1191065e85143512c545ccc07c84c7f972f08a16044bd678c5985e02fe178f2262e2a5614417d9d097618dec644c5c4102cd401259781917134303)
(k 8 12 0x6b6130906a5b034fa144407858dc5d8a8285e0f3302ff2f16c5e3a2f4bfe5f6c171303eecac0aa182e0a8fdc085aca0b62f15430103410b62f230b612c6114ac06e3009892b3097a0eb811022070aae054e408a181ad815c2a9844bc5710d6c09529944d8c5b2b8bc0b8a984088aa19c8ae1311413112f2be501705848e82e0bb282eada182a2e020601f428a661143a5e132b416b))))
(br 195
(br 154
(k 7 12 0x661cc3c2c03a1ac20ab2038392f0f7f01780aa99c5403c5728dc9b84d5414090040084b1dc8ca0a80b581a181dcdb2ea43b0452382860d822d588c3dd36d9430221fe00c45cd84d400c455c11010702284cdc18461166c263c11114030109730f25)
(br 161
(k 6 10 0x9604ec170bd25188b8ac798207c7063c091dc4a180931611fc628f1d8230a0a9b17b3f88c48d83b1a9740405929fc341286a66c3d7155fcb50b450f)
(br 119
(k 6 9 0x220d3423203c64a1098a8b9982218cd8153b0322e6f0a888d82e011fc4417450f550315101c1e2b2e0a51511570556311171325)
(k 8 12 0x174301033ae845f84844255cd83ca21d29820f452d40f1dcd87f919b81c62436062203c14114a928348d5c0680a3b620d87c8813b01e1b1711031020f3b304fa0f933c5117031103c1a3083c948d5c1919822b98790c2c0db8c1e062e03e5c0c808186107919b92a09a89127c928221d8aa22860bc52a3911294ec955c409d831998c6aa3218ccc635515066c64a22318b36351063111b65031713))))
(br 205
(br 105
(k 7 12 0x28928088a92a7c80f0d00ab4f973c55eb0ae94450c29869942955f565283985440f15aa98207151125570bc7d17b281d2b1540c079aa8c6a24a105758272a941c54079aa8333563191117)
(br 161
(k 7 11 0x1560eb48352c5584fdab4e97ba29d96a5d0322b21aff84585708f8e085bab70801031168614d54c650683215cb8963a8a62077850a0e4333bcae5c9f1d290af970e9587ba2801a94282b008ef0868486a184d56c54be83dc2c79a83e46c2a435af18f192a4438f1527d291b1f1c111)
(k 8 12 0x25c19c2e8602060886619cbaed4e8407ccb80106a98ca0bb08881ab84508f18aa0a0f903c3311a103c0a6202d0c31944445c0c10dc63a972b0348a1650802062e1da5c19808192a083281a98c20681a523a077d64a288b8188ab9a850bf83911431503aa109086b11d0ce8444140c2221f32e4a0356f09068092b87835516111097cb20879809282a2f104594024bc544088be7acc109150143035b)))
(br 182
(k 7 10 0x1b1885b257d082130911f181b6507e84c30928697837988584325c119609a192ad812caadb0816252d8c21a16c944c6c44041610d250239545c3d70043092868467b01a82128b36094bd510988914450d0b0b1428280d0c530010d0309dc8062f09255b0f)
(br 154
(k 5 7 0x87094872d410224396ba8950c128d8370e095bc1a00c9404a145090f)
(k 8 12 0x1c782a6094511703111541a2503e5c0f02856e24bbb230462501a58435333c8dc4118df1887a916888031101a061237812619f07ee1fa0d1767eebe50b0ca9187a08c72503c111c9281b1288a1ab8221ec446460889285500f8d7b1911155940c5c4c38b8f050e115c4c404c6cb4610946ea444872c46212c2885417f0262e588dbd8887de836558079b8fa906253e1206c250eba05c6c87436530461310a41f23dd482e26362203c64fe15c646639250d2f))))))
(br 115
(br 190
(br 161
(br 111
(k 7 10 0x3e81d16432ae163e29ec424438ff8261427c5ea9fab109770b12b0f7478563d218863ded8d0fe40563a7f2ae9617a84d7f6415152576b589586e012ba18c88853a5ec86e1ba5d888a7f3923)
(k 8 14 0x11a1645146ea154329ca745002ea154321c0ed3a04022a43baac8a70900213c201b5f8987004246b1a8254e1453ba94e131923d1690253e0432f563890f54c444307806360271223b35e218536f5596102ac6130beb223a29fe9da574270e5d453a387aea29d1cebdb1a29d1c0da2ba8540898f18fb851197d84604f0be85fe3958cfbfa8bf4701e8aea3f804557fda427c550c75596113e860ac491ac70ac78ee3b91b0815cadf6cc53393f902211affa7d9f4399fd11937))
(br 177
(k 6 10 0x3a8a7f2b0250c64dc4306a130df21fa135b3716c1c643c371d4a71b8c9ab88bbdb1bc55c19079a89c2543c248f4b0fa0f6f90fd1f47d0aa587bad827191305)
(k 7 11 0x4b072fcd53e3883e147181806be01e022eafa09a800ac4167d4201ee660206b60182fac8ef1938b203fc14029e818324fc626120ae870a0125f07435b01e845b1380543030562f82ac89c7b80685005430300b1a191d5b11ab217c14644e7c2c89d0c2a09d0c0cd90c805af0cab80ae30121ee324e0366e05190860a19af1f42a1eeb63a1e8540a828c83d055913b111)))
(br 200
(br 66
(k 7 10 0x13805570440301330bc222b275b09ca91f4d56c188c222667e6b22d8090faec8af561e04ccc01978095da4274783500e9998113531c661eb6c24a0ac1e82079f52a573749b07caa09a8564e03c2342b68a5d8dc0211ab83e0f00f954500a095cd4010067c5700819784adf2345e2514abf250cab89b82559032743)
(br 114
(k 5 7 0x8c4e5b032aea714e1e53b09c81f9f03ec39e06e1f8c192081f4e2709372f)
(k 8 11 0xf592825014310d7419a28178c80ccc8e861794f3204c24178991e892b488e4304101255baae86320c8232a390262f69330bd6c94dc10e566e4e5b1c6413529c161e03a560a1396cdc65141b9a4d41aa084c3c02da464deb1e0d5841313dcbc3ce402888090f03184560f2f5b25c7019bab0b7a846288d88a10566324e560fcc94b32d8cb08712353e5e4e25433708c1f997863363e8643dcac129a8fcc3e898cb085775430512cae0f9b8cfa6a5b0fa36610c73e03432f6959)))
(br 161
(k 7 11 0x1186ad238994dc048d50cb50f0506a86008784621a7c157d3710c570f051907b6a1ebec69ae3103f4e246258468e808284b4f681519ad8330f453f833290aa18219b87cecc66b23e20ba36c100426240cfbc7431374b0c446e24786e0c89ad84337330561)
(k 8 12 0x47c92c430be4e138860f5b0107030b15b1d07d015b0749c0c2578e9c4c1400d2ce24e622d83e0a17cfd4962d8c75bcf04c155b8f16e0c143c57052cda19b8749c0fb83d0c4aa19841e4a6ae2465080cae5080c0042401519519a080f235735144030ba0612a54301f230a362626ec202866051b8c92bc63a4e028321de3ea120b620ef091d05182126e462f94428aba581d27174510e83808481ad8090364e12abc4b18b18903a4ea709051311))))
(br 110
(br 195
(br 96
(k 7 12 0x111312c130188ad982232f01f0ff5f01d331ccf83a065e18d447220472f6178a0aa89871eb119cabe1f701f61810ff00651073b21172740ee047c84048183d6d9c17c8cdc038481803db211aa12048785d0911074ed6c6d8e43b3e0e87a812065e021680fa59184206be3883ea3fe132d8e84b2304c4a0b818064222c203e46133b03a42234a4088cc1112f57)
(br 192
(k 8 13 0xae2600424314b0f40058c241375062c63d291f3024891f130c19725a22179cc3c841d0083aae331426a2f170526a5b0ae7a312f370ab46592b80f551713050840207d181db90d8c4a43b01eb3552c808bab083ca4d40258f256c4ea2146aa59271642888d5ab8987b03e48cc3dd50817b412c83e640db817848f897d94c18312fd1ea047fd325ec13a89fa867aa525a0caffa7f2d50f1703)
(br 204
(br 111
(br 102
(k 6 9 0x1761304cd52f204813f94e96f383ea90440e1f1f3044826b1e85f3b1f1f90e26a528f969480e710f80e710f801b1e9dfea7a85e2a908aa26f60ec3b2dd93519)
(k 8 13 0x2f5537152ea1f30c4b40d6bdf4c94111fc88a653f5095a7529fe40862227e608813070d5ff5ec451ff97b88a7f1a904d3a5f0c9d57ec5700e18178c0ab8074d568c04d548de78315c178ab89ba88a751f98cfce32099bc3b178a955c024ab206f217f12f71d41890bf8d4b54515fb09483a604e3437a8ba8851f1042dd9350b4ff3047125494d43ee61d8412fbc12147c75a907c332535e70bc31113f329))
(br 174
(k 6 10 0x4c5e22700c09d8898103e76312d030c4a10aa2e2893898c8289395c4c9451036a22e1468c2e0b86b012f7548fdafb8175f7dd11ff4699130311)
(k 8 12 0xa23f67631994bc2f4492ccae204c2fbc096f3802408b79c8439178d29537b8881a90d4335f72f5164a22606521349c6a2f0635209cbf5ec2709d7dcbd417e9788c44c0c271ab88c82f4507c0c0f8181f2d71290ec6332978622371193f9170e23e0d5c45e464484b71190035e4a1089eeaf1917038af8f938bc6a52773a324b4060f4441d8f8181f2d71290bc0f94888110f949faba8ae0765ee3f50453fca5bdc0887ca5cc08ec846d291c92599)))
(br 216
(k 7 11 0x32114147c41f6100fafb8e9d8ea38af80fbb1344b1f3d6123990443b264252a8288ab8185444484409d81921102f6aa220a10444288883e645f40bd818b898320481813360244e87fc66242c033d0641d8cc4a347af63e4e0227908724bd66409736464a6e07c0db473955642537b8239b55a3055b01281a90246b0d93205ed026ac45341702823ca45c4405451f1c12f)
(br 60
(k 8 13 0x16c3fe5a108b65a6a148641f5214822895b8c8076f3153b2077b258100f358c40c08ab9283e782304cd8220f1e0880e0605ec2060fb894822088fbba85e23c7dc44640725c109c2795378731f132071104418bd8fb8968571100879081707ca4b40901e3c3b04e783e5b730f030b41c585346b9e3481e3c0f730da9a16dcc7c0e7ea1cca4da07a9753347f2ddb95237996c08810dc7d4635b4d012060f1e2743c36ab8b71a3ee63203eae5a0d87c210ffa900388ad83cd73c4cc083f357078f1e41f5b7325ed)
(k 8 11 0x3e2e17d87c194d01f0507dc45cb5ec06ae2422a9fc2e0a5a15c1c6a1aac9286a1f9e16847020468c04968ba682208ab90a273b078f044058b9fc3c01b688c1c5eca6345b38845647dcc2d1a93435a51d407ddec6534352680bbd948f96c084a0787aea9a35cf0e32a1b03f44c85a6a16521e01afc460c4b41f1a591f7303c790845cb46a184308bbd87e4a40fdb8cc08032d1c66c9b05c3cd73c07d6e3e6524cba8c24a05c2f3f3b719c15f3cd))))))
(br 96
(k 8 11 0x102e21303d6c232f13e17ee7ce469032f06361411c8984172c0acc845c0b5840c07504cc6da082d416b0f81ad87200bb682065e0f2821f38ed908081788f28222f1f3881f5b2ccbc0701c1fdb617500200dc87d6d0a1d8323e5e82066d94401c7ee054a5d80a08d2e2118036d69023797127cbd847c855c008c33a82002060f410ec7c840f83e06960f5b1a41f0723f1e33e01f611fb8934817476b032f67)
(br 86
(br 60
(k 7 12 0x110d3021fe17c388740bdc7f86d5b00c6317132f100e171308e7f25e0daddb8b603dee1c08b586ee2168db98076b0d8fee31f0a178398d7b1a857710398d40bd8d45cfe45b9d0441f141a8b85e130bc7d42d5b6b0bc0317968137b08c22e61e3608d4f36f210de2161c46d25e3ea349ab8e880e57c45dec0b5ac36c48f818361e0981c0ecfb688ad839370f2067b172f83)
(br 204
(k 7 10 0x14d6018d866e21c53aea139b82711071ac008577b89751f085c41564852d8ea370ac14bdfc2f3582f031b0f87eb9a02f35ce1acbc0e4bf74c4e35ec33102365a6a08811511b0f863116b2717)
(k 8 13 0xae8d52f3ac8762e05e1ef0205f028d592345cfef70e2280a3e17bf8031b0bc7c5dcc7f13e1c6040d3d45e3c05015642717008cf8fcf28e509736b026a240818d80bcf908872f1f51a5766ae3a22b8fcc2e0b9843fc450f8122f7f04e2f6b177300f731b1825e108bdec0bd5c3f4d5c747340725fa1cbf8c68b80e11a3ad605c2d1a12224e02226d63582e2637620f3cad61b07d646b0d846fe0e65e63eb3a61948a3688b5822361fcd5b03e6e045ac753f8f8280103235ec7f127172f83)))
(br 76
(br 60
(k 6 9 0x1ae0d6c260604c0c0313ec25eba0183b7a8ba41975ec6b0bd74da5ee0185957db289fae6817bb6808cc21df0bcae265ea024b41e1a8de42e26283f0609ae8c613d12f69)
(k 8 12 0x5e0200ab62f2845f123e1a51cf469712110fa62281b5b10e6e880e2280fa77fe3f31940245d183234c207ba25e11b8b481c409147e45a3f34382e28896b1e82f7b1f9c18b4130f5da3102f6610f4e3a20fd4409e8d2e2f7a39a0f44574610bc5d636b00257d9308f8ba0221f05c50bd779c2e9ae89e8f987354bd94a4540e899e3db988a81d1cd0bc0e2b8ac8e1305c51f90025d15c023eb61141fccf88c7c14135d2f8359))
(br 166
(k 7 11 0x845d6f1cda617d060c10bc998e6d36893241838d14421228074c7b00212232f830f403631e44d77545c03a0a030121d974c7115c389ffc382d889ffc7c6e884601ad85f171311cca5f061a8bc3c8b898cd768c00a08692371044027a0ec3f4268e0268e10a8d180141389980217a085b32008df1a077b1703c9)
(k 7 11 0x3d215f7b17c4e2f4117006ab30e485f178b9144f1ab20883907c3ea33a7990d28ca111b51c06df921027a1f2f1a5c439205054ad54718acd8d027774ad5052ec0ee4a79b54de062e0982e0fcfb74bc6171002108ae97240f485045c17b8d1a3804cac7576d522413d9411704c826b38813173da305d32d))))))
(k 8 12 0x7b4e0fb94820e44103155700ba6049af1c9c09dac478c641ac649c7d368dc630f829f9837044141388ec94a11af1b40b227bc6b2088e4214702f5f12f307a2232e99683e639e85931ebe4f4bedf4650f050f411cf4bcd7c46aa8968b2024f4bedf423dd88221044cac6a20d8f69c3c0c0f15811b90563d8788b5b184e00cbd847c17818066a234b332b181bd8064e363203db117e1c782b1b0f8f5f40bf5f694207947abe35f25f605103b352af8e43d81990a5af35f3947e302397b044279d9a957c3b0779e032f81411517)))))))
(br 106
(br 160
(k 8 12 0x36218f86a6221848c20354fd21bf0700735bf018487213672426a2570c9c2acd5bc01c6a9f356c21bbd314b01b0d5844c24352f46a3662fa26c3e66a5f8fc0ff96435210af45c6ad20b4f27f17304d584212fe83c40b0dc9d650c7dc41726cd477073366aa601b3f1ff2100c9c0d4e6ad3668bc81b170713092c435256f5f43513ce8391a9089c0397b89f08026c4dcde4e01ce4027bec43fef2260281c3917bdab310f)
(br 185
(br 166
(k 7 12 0x5e9d04ed419a6cff9e1ffb5cc0baf4ce0c0aa6cced4370e7a235dce65e4ff6e1e61066613a194821439909c666e1621a657a3c95c2e260e18a5c9609cddc4374c813c275ce89d1b23210fb)
(br 152
(k 6 11 0x6a135a8c17104844571f28c1f2d21db8e22f3036225b6a1e63050c6ab210a7f20acc9b5c44b0d9186a13b89887d8570e4852c098184c9e744846c13311107)
(k 8 12 0xe5481e3fc07b52a40ef202283521702e3e07792657a2fcb2f302f411f438060e5a00fbd13c82c85bc6f964a40b37270064e03c41c84391b6dcbc040befc2cccb88f85e60fb03ec2e1c0f128604dd42b898798b2215a46431357d0bd9f5899f56629607daf44e03ecd25a0dc9d0e1c5b8799648dc66c1304e6e70c3805a19091b8862004848d2c8708edc875588ed4ee5e0d4cc59038982113198a86e1aa7b782603909e4210b43111b)))
(br 125
(k 7 12 0xc5aca30c4d5ccbf048691a65c690382dbc6640074fb7999211b07b611f43afc361a4609cbd406e3752821bc6cc34613a1b998a592e13242da02a9df8de1b53e6ac213a19acc5c4098f8726a0d2e77e124e84b7d364fb3ae6623480e348584b6979990f2309a5cc846c210d4059e48666fc344b3487f216131230f)
(br 120
(k 8 12 0x5d5af4bd6f0b635cb009b52d4103ccb22ed236044d584389b8d45302dbcbc0b00c14a6b6134301103850a63503572fc7d310d40143035b0d9c14311c6cbc3094dd42f046dca61e605136b1c4236f04c6e38dd85ed208b78d847adaf72c8217a8352356f02211e5d48d411075732c1e62e2a6f83fa6e0e4bc179c88f07035b01008b99a95782b6de860021216c25e40cbd716177)
(k 8 13 0x188124e570d412298147d7640902d9bf5849884e1323ab014031b93a182f033e947364304c215702c120590d387b4862b1cd41f6a3f82819c1b1c3d4d84230d82f0140e479e01c46262f3f100c13a9ec84823cf04d4e12d21c8c70f30289f5878b606f66823c89d38a8130912c8d8401ad8abc14d82f37290e4eb928a03fa6e031c9782f3907f46309035b011e42cadf68b20d56fb725bc07f4a664036d3ac121fd37274377)))))
(br 110
(br 161
(br 195
(k 7 10 0x320e83fa6ee206e1b410dd548cad2ccdc24c68eb899832751c54c24b8bff829b8cb8491703cde1e63887c54c646d75b739057858be5243c0d9bbb602359343cd4cc135801171b110300a6e064dc9c23019d43f15ad0d)
(br 167
(k 7 12 0x350062203e5c48c1f0db68bf1c87e88fc11f7354d182154191e3fe624d00d3a3600c1bdb8927a5d7c6a2f9fcdd10e0836274857c15850be5d892e4370b5ea5ee1c99e5c9e3e29207f84e1335d581e23ea16dd413a687880fd0986d243e3438a699c9f0d6973)
(br 111
(k 4 8 0x3fa7125d2407c843a10875245c02060d)
(br 104
(k 8 14 0x10e730822a0d8c4d91f2d49092369687dc6534c107cc1e9238a687e1f8da923fa1c849038d138b8221a47db5342a4172d3d8f9f83e0f490fc177b16a6c7e9fb8362691927440fe8ccdc07f3492420604d69cf15ff1fc85fb4b3ee8e81f11a681b0f1ec7d251e260c4c8bef64190e925a7e6086c461fc382d1911a48873f235062d4d20c5a931fba226832928139c28061307f4666e0c7b2018c8fd8347b169f8ec4dc8d21182d831f3161c0ba64a5a6872640317830f3f0173905c0c44460f4d03c018bb993a6d3f8193f172d49b7)
(k 7 12 0x1086e194911a8ece04c8e92060118fb84744bade04c443688d181a680d8f8af8fee63c9fcb5243a8fc8f27f0f0925a5f60421e5e6bfe19ee842193ab7846b49bb4666067e1083f37710d68d1d4753463138991a79408b818191d0081fb88eef91d9c1a6b51c81370d59b7)))))
(br 171
(br 121
(k 8 12 0x5b0986a00ad84dac4c858b60e288364203c6c4d7c0df685fb7298c809b907852e4368503f3e5ee01d1c2701c845f6c42dc87c13c68da884e10485662e27622786d278300414732e81727c696db8194106a5f21fab7536b4d04236ad09c66130f23c8b9382e26b36e108da078b8982889b06be10874e45c9c2c351625f0d8b8360242078375a260e7e05dc4172caac1555a09a80e806c50a820d43f412d600e02123eb60b2a2ba07564510b17271755a0bc6cc5963171377)
(k 6 9 0x13635dc413513e323f2171188262c82cfc59059883a0588459059b9fb8938b6130d7620f9ac4d341bc649cb72b44c14908649c2c5518839f82f898f80b898cb582927717739))
(br 151
(br 112
(k 7 11 0x85be0160266df992900746df0023fa210b6d16235249882c8ca4816378d287f5dc8c591b6b2321b6b20fb8d059081e46db964c34687da4c870b293f370171a058196e5319176f201deb2fe2dbac8c60f303ccdc27c8c8e859f841948248ec68cac83cc290c9242ddc1ec16c51f3f9317)
(k 8 10 0x37ad02a495303fc7c0c148e89e8e1714c559c03ecbec54014bec547e4693a8a40099e6c547dc6283fc7cb4cc07ce94eb52cc948331d69028720bf4545b8a81170cc19968ce3ee0b715021fe1980a0fb159b1d41351b407c9a281602236ec3a2e0167e2e0fe4c1f6da2987fa2188feecd42dc2cfe64e4118e8e43423059b61486c68933f970463f0b498e88d07cac8f224c6a981f23f93bb6721))
(br 166
(k 8 11 0xb12c57eb6134d0064e00ddc4c7c0189a48036b5882999bf17413c90aad9a9c26300e7e5224f8403773500e9a06bb8075e03b1ad833008180dac484fcdc24a7f5e401db858b93857b81d7c0b39170e121018b9389848bb17069264fdd89f17b7390722e26175bcd4b66f8126367484dc3f2981fcf9087dae893790492d145ec0c42162e4e62188038ff803323631210c407d82c6c62424e00e423a03cb80705cc89cb6361387e423ece4a97c05db12c0a015cc840702cfca7b8325be5356c4e3389c843f4991a80b2127290d23)
(br 191
(k 7 10 0x6f4998846118dd143423b38da0391897bf010b834234b8468ece421886e1bd9ac831989b87d938789368501d63008b9396c24cd5337e3f52124c735b0da1605a4c5c9cc40acd83394ace4e144dc99270a42059cc014d0631567775b02cbb17270903)
(k 8 14 0x7707099d924bba1c2645c4c1cfc1f04c498b90838d804e92161f2b78717e5b9fb7986c1c01ff02731fd1045ddc27449f8162567cd7f41fe923eda07c2c2fa48289293039a96c1245c2d264e620bb14930713cda3b8382a2927836790119c15010145d3d47e49301c0424b241d9f0c0bdbafc280e038020a80a2e9ea3f21f81d7e14840a8642cbb17c84144c3baf89a28bbb389a2e4c62aee02b65b82e16932709))))))
(br 102
(br 160
(k 7 11 0x568ad3f0709c0735310e1130eb546c1d4909013ddb098830849481803610d878a581fa0f9c6d4486c830189d84a46956879c909e0d843c47dc4308620a713900d8984c28d40df477248f6033504ca9bf248bf033d9aa98393f1a80f17900d44084fde6ec9c392c4f23503130903c40a1084ce40604d765a1e4fdf6c2ec16ace41fbc806a2bb9d27310f)
(br 120
(k 6 9 0xbce204c6c3c44117b388e058a804cc42ca65e9238b09c8630b208d407edbc823a249c97819613542a190b1303)
(br 180
(k 8 11 0xa0e9093878198d059f4029863798d7c6f7b4c859387818c61887484028f242621e18805310f0210b084167cfa5e722c80ad51905f2f30b1516a32289aa320a395ece5150b2d0c41b2f7d01c213db554c8f50f828553fd0f8993f790b0f031300e0904e32052d0300a13c1f38bdc33c8a97a05b6a7ed527197106a8296f38b213c3b54643cd58a9785b8798ab17854421e67ef20cadc5d6aa987241e1a34175cbd070f33)
(k 7 11 0x1eba0caac1e25f2078e2839190a8798018c8e9841e2ad59132bb019081b1107de8381e0f103c8401c1e1b31110dd1fd6310979981e210e61e16725681e0e590115f1b07c1587ad264830871dcc3c2c0c01f6e421fd2701e42308116b0f0539234163eb487d59ad30863b93580755050838e830b0f034d13))))
(br 114
(k 8 12 0x24c9e0bd3f7c710421ea2014032620a16421e0eb887d9386b1503ea325e039c40ed38296c108620a1e4e1f6721362f5b11d16cc41a484748e152308d0a11ad80755c8e14b60afa14e92620748c3f4902a46830a27710145723b480e00a9232df21ee22a7b85eae10623f61f97acf892474e1b8320b052705573310550f74d235b0f0fc1f4219f0f73268f816770ce1ee60143d5a9a463e8b41fd1a484270f89ef5c1b0f968c86e1c879814053f15c81605210f02f3535d2783a69054d492f0d)
(br 122
(k 8 11 0xe2388420d874bc02988789938024a43e9d4a0794631cdc3c2c495681482c987d3898162f4dc0298898ca79c81602dcc05f0c9948263215a26b21c83226a613c7469210b2f24cad5d15ab2932b54f7c1487ab42dc40eaa81f4e23474468eaca9c5e53878982f18f4e261e209249363878e8582868421d6d4160d43d427a697d8d87e4dad186419701a135919492f2b47515aea829a24ca46296a08d21fa4ca70cd41dc743465c406a4f444dda8924d535d25cdc0488ddc1326ed45ace859f89b3593290f33)
(k 7 9 0x11a583c447918780ff1384818b10fe91978230d3e83c40d0f019828487b587d800998464e1ec731c611743c0d87e3938981e330ba1e4ec904c0a08c261e4e0285e386a684e038181e26726c0d3c0c4cc3c43ec399881d6107891826671848c62fa1f46c4dad2f0d59)))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, true), (159, false), (165, false), (162, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x40030000108000000000000000000000000000000, 0x209249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1.result

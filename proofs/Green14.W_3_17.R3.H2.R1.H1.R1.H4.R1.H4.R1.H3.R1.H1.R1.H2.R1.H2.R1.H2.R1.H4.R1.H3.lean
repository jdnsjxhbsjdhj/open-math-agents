import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 15748 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 174 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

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
def choices : Nat := 0x3f9ea0c0a80400110fc2e01067bbe42902880810c8c7642610270b0384c286d86c4301118b5e8f8163c9f41a1cbcdc2eb0e089f8fb0f0a5fae474865362b718ddbaed773d860e81d0f0883b19bbc4a3278394862f1c0b9b82418bc454d11ab99aaea29b9cfac11b3888ae01fb4c96cc38b51b43461addbccb52281123d270f8824025359605424349728f2632146b82c18db05d6493d3474549719a55681e1be474f108eec23e35db2bd29249629151118929862134be50321c0d2c64b9e978be3aae8bcbf34198f2ce45a9d42c762b014c592b2ccfeae39194c05736968dcbb351cd58ab591bd6867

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
theorem closed0 : ClosedState 279 (0x200030000108000000000000000000000000000000, 0x9249609e40000000000000000000000000000000) :=
  (br 140
(br 146
(br 112
(br 114
(k 7 11 0x9a8d0fd941f47d634004b704651915211f42de08652d816304200b3b28c9e8168336aa366056d42c1882c040b42ed4459c022a2670ab185b11192d019291109212702c02da5745b16f05031229af07c4843bd9832b487885f70e16009111969212d43)
(br 102
(k 7 10 0x12110fb56d656a20c6d41ef05646f11961d0c2cb417026940ac3c6dc08928621c8884eca581ea390e6d47e1605d6425d92d6dcb59c059aa220695b119b43390ac2208bed582269096be61622cbc14a588d18481a3ca0317463296c0132b8cb71620da858328cad8d20b4f1112d21)
(k 8 12 0xee6500e15ec60e02ee4e17f045e2d8ca180a02946eaf2064961dbb5e56c4411038bb0cce96a38519785223b21e6ecb43065eecc1291916c4b83c081f2038525b2f82c6020466c06504442465033062740232ea5ba0a7896b4908a8065e79c19b9008fdbc1e4c45544364442432b79816f25a423e84dbebcc68a502ce45fa3225a94f2fade56294a256328fc5cda87d4ca022a658515a808fc440c8620bb5a52baf2767)))
(br 109
(br 162
(k 6 9 0x1089f1b026c7d5e5f67d34ac032624b0e036de6221032541d26cf959380b2f91a82d1892c38319f0862c0c21315bc12da8fcab219f2b3d)
(k 8 13 0x1598b59e87a6b4d0ac37dcf3e567a1080e8d271e9a86b2b03a6a880d8ad3dac1f2ecf42c20809ace8218faf81c27983a7d0a2f8f82b8b3d2f0860e0ee3f07271b0f89f8510c7d34419882f70bd74c53cf5ac1fa35bc4f1f062104e60e7c5d8b0fc39434f3d0b0363d025271ef2a89880c43d7450c272950cbc360e6a0606d1a16aac847c0c57d583ca10acd836a2c9358215be8fa85aab6f3d47))
(br 103
(br 162
(k 7 12 0x225a9883cf38fc6c9a03a32363e21c44253151650446fcb01f2d251955e10444b42bf447c1f1f5450bb5270d9ab1504765150fb18ba19a307e2a558f85909ce024a47ce75bb7807fc7d516d4ab21052ca3e16042128138c7c0a5217a1d4e8c2aedc21a308c281b650530227d11f06d1d8cf4238d8130a0d9393e854d0256a01db812ab213d2b)
(br 167
(k 6 11 0x420e9640c01a780789112f00f124a04159104be2c628e00d3403056f4033d10a3cbb181685c583d2d315301d7a2103a7e4e760875f5103093152d0b48651030733)
(k 8 12 0xc61084263818529015278386212c622cf5641f1907c076507c84b33d2d06c01b2926422a328847c59319e88a3810c7d7c0c4307025852b09c432d0717c6f8b07c0704a6ebf02d22184e43cb1ca7a7222cf4acc40cbc3d07a062d4f4ae1410cc40c7c453411c84862a0cc648e360b43f316938a8e49d10c44b521a78062165190651521471f0476081564b41347fc7d4158281f38537b4308606091a21794848286519564251c846510c014196f93903652fb04ec643af1f3d0b)))
(k 8 13 0x7e03a167a0c4f6154c006b9293151b38031d0067aa6089032f5d290b135ac14074f4a6f63040c36044069a3a09e1663033d1f01f86f5c642c10a080621110609cae818192d6b94c2dec0b672220608909a20bebf040d81885942c7cf419bce0e0602b3103813d4d69431444f1b9a80f9ba88ad9c3f00c563a14c7ea2d28eee11c74a60e86315dfa9c68cf0a338428e1099c414763021154707066818fdb3835338d05233bf471d3f3b))))
(br 154
(br 121
(br 90
(k 7 11 0x22988592505968960a4ee0a552d08a36ce4e2f8aaee0c87f7a0d8aaee4e5e617ee45f7703a233f270104a23838d807673f655102c37d08555a9397c1c472ae39684a04e02660ece260c82bdee5829bd094b2328c8a6976e3653874c14a8c8996846472f45abe0fa464a0b404d65c1c116ea5e16099a8d21355001752f470921)
(k 7 11 0x15d548423df4ac3281c04092b3f033e949424ad559c670d46705190d46e0b32a1ee0a0e9f91810b282e18d88e0b038472f0c8744a9fec642437a85e6f59b11ce4b6c4065972c160490697472d1b2108b0257c64d4004643ae2470a00f73941211df34090845a4dbc8c928721b076713))
(br 111
(k 8 12 0x5c3b8d8a47e6198662619cb298642020582f76cbe36460fcc329bd015104636208bc429bd0121151542305e1c4f91cb8d846339494c73c30c31f6519e561c350460e652d0120e172e020548c6a2a97646a2ee12a4ace619082535b398819a0858e8ce12564e1b90a02039b3949880833090e266ce6e320ce6203861ae363200b3467411d23130041d0578629019f098170e85d29019f850522ece689650942d970727011f4d)
(br 101
(k 7 10 0x8437750dce4355906f4a523fd87c1fbf08cb22927450849a1b9e4a433858852cac239f90697025ccd43f6685de935170855f73f008960a84e7ed68205daf340b854b41383b3801432844e14d48c0447d3404b382216322306cce0220243071f353733)
(br 96
(k 6 10 0x109c8982585a88058fb9c90a182213844dc038b9bcd40104c4ac38ac9c5d9cc70ca388e0fc9c5c4bd72333084c7179b86e6a2b9dc478f94c059c1a8842115014709)
(k 8 13 0xa25a89914eb004dc6a0b9181604c733621a8d0a6c2885012b854a5038725a26ce0a2862e0d57c26b48ba6e0e11011f02aac464e4846b30ce4529b853254b4d67114118044c1101c4c463ac3ee6f1104454055487134ac5d9c5510cdc4306a26699d170224d0459c6a0e0886e9a290b011f33019899b8550b690831f0b23d9c333183e633135019901501670047caf1b87c00a88a825191d4bc8554a41085e6046563c15016755530927)))))
(br 162
(br 102
(br 111
(k 7 13 0xe7c9cdc2c09e1cc30162603d73f51dc548c26ed8cc5c0282188965713ea6290b370970e77a30927c9523029b50b012345aca8d812030e05cc4b50b03046128b98bba28411711851979282e0602e9a4a05d340f9ed455119522e7e0e825dc51848c517a9212b)
(br 101
(k 6 9 0x2b08856a6f622445376f0dc33db55b1a8ddc6f13aac890ee967fd5f93e9593e275599918770fc6e068a104848d2a45d417d3f2b17)
(k 8 10 0x2e821c724dc05ed40fa4220525f2ea111468f1308aa822135706e150fa8873147afaf29bc042402e9a6f6a12fbc4b00ed4dedc17096726e004dd6c22e6d2cfa4f8969ee5d39e32105c1185ea53d417318242314c5ea4bdc550645d74fcac212f504394080282322548c3f17204dea423f78953b8b9f83e172a58e4e6e66109ec31a88986eee108c7ef1ba7a86e3e6ae5e91e533701091b)))
(br 110
(br 161
(k 7 12 0x1ca8507a818252d1bc1d3f7031129411418141397844dc0cacd70460a388a6226f061601cec9386e0cfc23050b4a5169fc9b2a26a0b69c7127038f19dc77942d2fceeb790625170223a460064e1b830b3707)
(br 166
(k 8 14 0xa3fa5046a2a51f13146e046738a20ea90a7c8aa1d0b64a7603dd52f2ae0ed2a8325239b0846e3b028740c0656c3a1bc9a4ab727370a73e1d0de2724e425fa1b812cf82bc83aa71390812190e9fc281c7a615e0c7c6947fd0a0c6966cfc08d466c8420d48e806494dd6c791e7144f94d90ab8ab136632a520bc7e44ab67e760d632ae0c9d83a460afa0dde4039da9cfc1ceb85f539030464b360ae1f67207d5211b)
(k 8 14 0x98e3935c948c0db94842d0871cbc0460cb494112de247c7bd334a410a080f9a01b343c4c703c18fc8ae2bde83dc55d198619cd29e30f282064a47e23ae118222d630382bbe9bde46494e4ec270d9dc2955084aa77a3016659f2b9c625007a95300e2a52aa5727007d51f91295c6c291d370ba520ba03979a3c045cd1f4aab1f98329019290725270647404008c88e2db783619bd3902b2a191dd6c0211f71f90119bd1bc3dcbc3a8882707a5021d7110c62a0e5e10d5948623649c572107253b09)))
(k 8 13 0x27cac5c2b010cd7e1b802379f136f2ae563a0a84627ce405957e0b8a36501c5ebc3cd79f67cac14029ce0b33b51cec707cb0532c80848a6662239c141502aac838080e2fce0bdb99818172aa586e05b500bc2a5f0dc84da5878db95938021704e020949c5c71938ea2828ca49d54478d81b6551032364208f0b14e0510858f894c188f1894929380848729b86e163284a4e220204a0e06a1f18307032717331f)))
(br 166
(br 102
(k 8 12 0x7246022467e961786fb2f3952822966e06118111d0d9b8c57d0187e43018d595211bb7ad0960b9f44e1d3700217e75882a884e0badd620b8e9b96a0bd88281a68963dd485e125aa685791c5cfc17777d0773f7d07e3e60dc847efa5e20d62e7f6e1f812423ea589edeb7a365e8d65e205c2ea46985849ceb14d0502c4b031762ec313dac13cdcfc42175608848210ba90dc961bdbac5349c31bb912460fc42166b171d45)
(k 7 10 0xf208c1ef4162fc6ede060486c0bfc6c2caaf2051d5231b072101e26e79850dc9f9b0bd2c3708c2e0a0605e9c02c5c9c0ef180b51a7434b0749f1727c04140b951274313274cb00c161e2cf431700b3e430137854d))
(br 122
(br 186
(k 7 11 0x13a0167c2a02bf1fd5cab502957e711c7d5cafa0b8e805c2ed40c294f801da858fa80829e88f3d0222bf39eafab956a0b501150f907d2c16a023e3fe07c2b6a7e61ec29b858010d9b901051502f089b8964a023e0e0022517048663a6e03e03a29f050327)
(k 7 12 0x72273309c13066874e6584c9f944314e863eab75f0552709086055f0a7766516e02aa4e66062a0c32731010064e2e0e95429016520a5d9a4a7029493808480ea19b8431d1ca5a17c55469c351a47c4111acb8949c046da186ea71306a00aa47c544350047c40cbb548026b2e25271733074aa04d448e09ce8b8a7130dba72d430523f202cbc2e299727014f1f))
(br 174
(br 114
(k 6 10 0x1a42611f820629052b6d2aa0532e160ca65541f53d0130c8e0085f0461b487a5398c3285b4a380848d81218d1c45c3032121602171d28c2902f0c04031705)
(k 7 12 0x6c526a954bcec118465fe0a168aafa11c1f6557d6529c0f714df8472d058d97f9dbc8be7908caa058162d2f3479db798149d9674e5a0aa0bc73badb50b4121d430b43a0d5c3431b05f2955270918602230508e230472a0fb2ff2d1bdc521600de8c712a5212b6aa77ca2a0b400f28a84636118aa73348aa462abe3e9c9d8352d2f43ef289d542d0b150353b471b0907))
(br 114
(k 8 13 0x7e16065530c33472a8020a7478d1700a788d170167e020a11c47a71711ddc6ef5449712fa28d0b066066a03f29831f912e5c26425bcc60b85a4b6f33350164b894c4170c0419e580bc6a886e010be59ab0ddc0cc0e640a53c0cfc1b84ad8afd106f3209630cc523202aa4e0770c1bcccd586021a2666f3506d1c5c4c549a86c1a4b694370b0d8c3a71d0902c18dbc74022885f370317352a9988d0b04b818b93866268d06c0f52d03d59606de6a0eb810317554f43)
(k 7 10 0x396f154b53c859725c9f8a94f04835e533552700d6e4cd8c76aabe0949c2a9384811939a999b6046eeffe5527b329d7cb454238be2f9f88e15fd523512b45fe150fcfa152a48c8ea21605c768e1985cb32f232d1b))))))))
(br 134
(br 154
(br 186
(k 8 14 0x11c11d288e5e27e4e80a0486b0ab8b607e82b624c486b05592303dc26cc5ac593f1af6586e052dc303d4e4b059bf05f462c09950243c15846c3703437db790dc44110975e01a5f206979d787981b3f0d5af774b67a09285abd03c222941f24b1d77af8f041db790885e181d075addc6313a8c2d6b1b230341ddb08c1a3fa0e85e13468e0141346230142f91d0741fb055715e7f628c142544a84c63c409cf0f0d6115)
(k 7 12 0xc52c048fed081cd6854b34223839f88d30356f0f5d1a1cb0122e015a204cad09db08da3b95c3f46d2f0ec61e53e84a86ab939b464370de6ac3239d86e6186a8e76be607f053bc32388202c7e91c38a60d48f5c61132f002acafa6a77ae1a9b66e2600abe989a92ac276145bf46f32d78548c14642b164148e1654412c2125a29fa1174ad3f30798597d2f90735171b2d))
(br 161
(br 114
(k 7 12 0x184157587f82c02dac55d6c600e6a709942e64350f3718a3206c7e33ae4619ad635071840c81c683fd1b8ccef594e628e8a7191b13171662604e93960607835d12ece8111a83ed24527e1603c0c1109e562e228a95d2b496b384e15d01253d8cac0c3ec2e34228e98c2b171448a16c24e8167e019d549059fa7403abe345e9c3a8e4e82b007de1fe5d8d17230d)
(br 102
(br 186
(k 6 10 0xb844a9370465c8b83c140389e162eda17c9fc16a0e162e0f0337590b21905087b903375704424b59845f70b43ec2d3c01859b8ee472315)
(br 198
(k 7 11 0x2c8de0b1510c1e6e09e871114cd58c6d01c062603c0dca2ade378222a074913c073701e1207350b3b31448ac84da6de0c98a055900c4c1c4707f5575a3ee98a9182f9018381e207d68c53f506e34c502ae4ba060e2551a1a8183b6ac8de3e80c1c4c0618d1fb358b00769819a9b80e8ddd5317)
(k 8 14 0xb0de91ad491bcbee04df4716fb7f095635059fa857df29c88a93701627b5d595e47db175d070160f36f0d3910b598a8371156bf89e396d04f7523047592bf089e5f20dc69a81b176d0362e530363f3e11337072d06e2209854165bc6eb5241703727ac8580f5911396d15c1d8fe87b81e2b9dd58220eca53f6c298a6fefce14dd8ae3201f7609cb45d6436dbe0fb17bb5705a2ea69ea7ea0ed641b1305d4c533f506bb608d677ca60e5643ee3fcbdc050143ea720bb68a64f7203cdc1303f66a36ef956273f359175d0703)))
(br 180
(br 90
(k 7 12 0xa103c44033426b8890c8c6c10c8c6f4c698587a880caef6cc2361681dbb10cbc47191bd3492b43b0328e1a92da00f9490869396475e0bc1f24608b5c68495707b08610f03d7dc572183c3ec5734d0c4f0f1f70b45)
(k 7 12 0xeb70d086da0edb41cd41bcfced1c26d155d841f97f90c8d16838d7570bb5a26de4615cec3148cadbc2b90cbc40479b8d059f87d8c3625fe8a0390b0d3f06a2e05c3a1a8e86db7e0789e2e658071707c6813c5cb5246b85cb41dbcd48e0eb17ad6f2283d8407d838190e828050d47cd240507596f231b))
(k 7 12 0x3adbc5c475ac34256d987517239b60b8ff9a826460e1fc5624525ae3fac82fd6df5a6d0a95d8b9a91c6d9b8148c1c0d919240d7ad26cc72a474c657092fca922790db42c08e9bf8a9688e014ec2ec22b9188e0825e27e592b918b95761b108e231115647660741e128255c3446c208c6d8d112851c0f610b1545))))
(br 105
(br 102
(k 8 12 0x8a4498c91114155c178480a1fb0440898adaa58dcc3e3c952b83c3b8383c0f568ae0f0fde71222a218383cbc246305b68c64aab83c57054537073512a40c140f1fb80a0fadb312a3704e0e6a36050426a2bcb20ac21e1205814031b9a836039ac6a064a92a3636f46051cc5b45c952d8b4229b76c10f281c4c6d470b308370b1127fe2f564a5502621665734950fe4071c87f5fb9a29bb1ad88836b19682711e34890bdd8c0e5c1c1dc541e23484e127076309353b)
(br 117
(k 6 9 0xc60a8d41acfea47434024d47e1ab68d8b8195b634049a90df8da450b64226229fd895e31c6835632d1cd42162a0c6541feb2a556c3fcd0223163351b3b)
(k 7 11 0x6d114056d2108a6d0343c0c522a1083166814ddb40da7484078dafc0cac0b988444d988440da9731521b5a8ad6108ee18c1c6cec07819dc00f76c67609c1c5c6c242105b838d8b80e76017ce2a1a06da6a084ac1505de70a908784805090e6121a03f60a12766688a2b088a0433e579105414229aa3662570f3700c149dd145401849a97eb1052614515050dc3)))
(br 189
(br 84
(br 127
(k 7 12 0x98d959329e0ac4c758c0d959820abb80e2b131d03f23a01f741597ea6cc403ee8c53ef04072280e56e62ec582e18ee07021113b81c6cac0310acc6108a28e83b8e81c3fc03d983d199b24c482eb86f1b014f4018c988b22f1e464b489ab0ad4b6f0a88e8a3a3340c3f8d073b)
(k 7 14 0xd73851a1cb5c7e06760f4212d182b601d299af222768e0925a1bd8a13569883e920f8ffa8d98d7034ed240c37124127611cec3484d42782845a327bb81b790491905453b610323a1f02845110627e5604902d16f9890474315c95c143479006875b1100c57452b0fa8d730701c8d45313bc3))
(br 70
(k 8 12 0xf26d0b3f86d2b08c1c6c351b61c611add80e8d19184c303e34c33e3ce1c80af20fcb0dc6f3f30c14db5a314ac6f7906a0b3f6dbf0b40e8d83e34a33ca080d828161ef29e05a926a0b6d1503056ae7d0fdb4238e86d0d00cecfc912446446ae02c0cc21e2a1b82b4446424c2089270c0c898823a8e76569e4d51d85a560e46364213c6a27b0b0c3c07858521c8ea380bdcc8424189c95e18684f3f2449e084642d072b1b231f)
(br 137
(k 6 8 0x860fcf8876f0f03a2b13021151d910291811d68f80a0908b2b1f5f31906a2b1f8703c73050448c0580c54cf1f31450d)
(k 8 13 0xdc0315864344f610891b0544c1a3a4606a1fe1d4f016240332e23122ac0c3601624f53c3c6f7608e1a160061e9ec20e8ea9e461a91aeb4f11a9e461f201e069e06adb02598e967ba01a7c38623508cac0c604d6cc598b46c353d01a787e8a30fb81e0d0fb0b30a2f488e0bf20600c56653c3c01f28a2a3a2fc543b2248a247c4f2451c3a26460c8ee01813732119350fc3a8e1f8748c365d8c4f0fc0a07f449e32470d29))))
(k 7 12 0x163cd74f0c3058f009d7614f5704cc305370638608a7f8656019853cc33ad5c1418a28188adaea46b16a0a383141114170c74340e9f84f7f507ee575c10484b4114fcda06209088a383d46838da0387eda0ce987dae4068c938186d2d0491a0e426a114c44a88908f38a2b40c422340cae8a560f4c40ce6ab83e183d2ba280d5779613b)))))
(br 137
(br 154
(br 186
(br 90
(br 111
(k 6 10 0xc73b076de12ab24a8c9d80f5bd13868dcb8fe04b2a362927790820f83c59e4a1ac20777c491249d9c3f2981a8f1d1b01)
(k 8 11 0x87121243406e06f50e740d531040f320a4ab806c343119414fd0dc69224041c5ea897aff8e0037a62086550434bdc010050c320082ccd8fc716c89010701600929887e821b820049447a08b261cd0f9144869616fb4821892877af07cf0340e43021e0943425071245e67f3704f1f9e05b7c47dea8a585e8087997a0b0716909d88f2919daa4a184c40d0b4791f9a1f205861bd5119a1ea86961d4ce0e03c0494dcc90be024a1877c9b0f3037166f32d41211d))
(br 114
(k 7 10 0x23908e2477f03b7a07a9580efe0387f8219cac494438f1fc1d3fe946f51c887220379d8991244733e6ba034740a0dc740a9fe112037a7f7f96ff4900469db03a02432bc3d6c1ba899e2409dc427af0f0284b251d0d2f1)
(k 7 11 0x29867a5248686115ce80a530c20a722b14efd9d5c004159e4437638ce1ea105ac612510a484ec89b80233ca82ac805869bab8d8410d00ac348e5a963b6204a963e6492b8209187e021a3a0599d0f3009bc88da18096bc3438ebe24b69fe3c830f1895e6fd5c275facb381f32f1095aeae00a737e1ba19fc7121591b0f)))
(br 166
(br 174
(k 7 11 0x411304c2089ce8d56551430112087a8e823808f8e21e0f85fa1e3a106b4d51ff436510433a08c9621b43133910441ad439360feaa484904a27bf36124bd43b1b51023492506d059c3cc2493892d525df827621e2104221ea2084a3396d047fc1fa087ab282233a0899c8688209e7065e9228cbc6741132d)
(k 8 12 0x11cca863e696035040a376b1966e21a4861271967e863e64a15d2cd65a051a53711072fa0e5945e2a296028ddac069f87e6e1ca5928f86e1ae6206c1a0a584182a0b58d5490270dafa50021a1186c4c9b360c4e29203faf0d8c86a884ddd034c41326a4cd8281fa504e1e21c3e9426cdab8621b073377e26f226a2c41c386a49b81d004191fd51984343c2bbe8142040a3fe1eea30f4d4b2567))
(br 121
(br 174
(k 7 11 0x4cb46c03cd82f1ff2c1ef4132d150277e2a8a8250d0f302fdf4e8d8362a3846c4cb41a894541e5c0ac1823a78b26ca267032361e06d9c4c2f8377ecfe733c6454340bc6c540a8c836012f132d4106707a8db28711b59095652c8646c3c20b891c0321e6838b41671339)
(k 7 10 0x255082ca106ab2164e0d57c4a12d042c5412834d4951482835712389867ed867bcbe93838168203af8a96896259220b128c988260b00a0f3cf25928682bda938153f5132d04a361bab8fc07004943c26de45a074df74943707133967))
(br 116
(k 8 11 0x31c374301f33f1bd638a8e1156a908d60fc46d4405545af1c02b977bb20e6a908f8010a434140b02cdd0c251e42c540fb898389b85a184604c8c1c6a9361e64d878f381b65190d15210a2962f92806d95452c289a88858862fd5781bc4856bd440589ec8389d239c8d58f307211f9707e20b15047de9f8b554402855442c7c231c9a20d44c74270146a26b2620a89c058a8986b389d1fb8d8130cea8a84628a6d0c130d99e2a1a1e604e2c131f274431f71b392141)
(br 111
(k 8 12 0x7d0984e7f151fcc7509397a1ea2361c44c511b03ef7a29c4cb45484002ca1aa20088c250d710dc4631c6c04148cb1c34547c9504fbc10fe8587924b3b58961fa1d9c94ed0ceb25205ac34e871d8f0106c1b1f8215d04c73060998e083716324d0362a0a916ce263a4607c745206ca45b2e87ef38521f026521b1ace3252767870526209783648ffc2c4a6382058c24203f5fbc10b298b190d41)
(k 6 8 0x44fc43f0b0228f5106a1c8cba696a2163e1a8267e5082c344b8f0968d9c61022a20acd87433af882baae30d0f3044e206d64191746c4e748b673921))))))
(br 112
(br 174
(k 8 12 0x230b6127631822460e02863af8b6f211838a9dbf80e12aec5e2d83848adb7354fa0e0462ebca185e606a0f2f3aec56440540f2a7a18c522ab67626125c45b38c340c3481ac2295b0931c018256c5b63ae816521a0a3e4490444859a814110082d97d84d18046dc256c02d27a44841388253b5a5fa3885b1ff09651a471adb184a2f0953c4340c7c061950de74102f095b028049fae634e780207083ce1ac789150f)
(k 8 13 0x6380c1f0fc3e060a04827063cf27bb05e76062a0525e6e5d86e5f220a654b6767a26052b61a0dc1a121e0e57cde05948be020a3e0e02f37030706eb63e2cc7c41031870c4bcdc240c3c638b4f414868f8820bc2424a09886831412309c0c77c540d1f5f37030505f599b85e014b9989b978681eb2062a026cc5a0dd8c1c9bb15640cf4edfc02a68090687df8c5018784b632898a3e98ac61fb7600d2cbc1cf40b6c6718681a58b613e74443ae87e0129390d051f2b))
(br 105
(br 166
(k 7 11 0x8101ed212fa14a050c690690f09149bad8ce06cd80d4d19c34dbf78d3c61e9603c340303c3447140f0e8a410cf65c4309df373107a1b3707fa42c5112627d069b97b8ce078ff4858b02020ce624d250bb2a1f82cb12c494c5343419ee67c573d03462570f3705)
(br 122
(k 6 9 0x30d05192ca604345780da59a010f0064a12494151edc8082a280f690741a49f3c4707a5c080647350293103050d09)
(k 8 12 0x17ff2d150df91013d05f22a0706a69094300e0a02428450488858095b00d185d0920441b884ad803c09280b487908a3030049c07980cdc370945cac9b82809e8e195146770f01fb9f07b98bcc4cdcb7308684b3831010622a1a668020d0500721b7b978d210a8dcc0a97afc0801af2ba8c970431702d2b251b087a281d028a80d154f70027a0d879c81a4087814becccd03e5403fd643cdc15079751a050d097f)))
(br 84
(br 196
(k 8 11 0x6de0a908056f04301784fb977a425b821a75e8a968383914e1a1221a28e8020a426621a0991828360d434023a234035cc38682a460a4200484013f0dc3e21fa38d8854b1080d09579b8e8020c27206ca47d4c4461a0a563e07cdc1f868483086898d83981115640540434a4c23a164c4de1fe868151f23057f0261a80e4515988690a609bd148c740d0264c959f82a131d23054d)
(br 189
(k 8 11 0x834740d008281f0507a4e120080cec4c150d2120e024447c84690230d1d02a2a68110d05e62091b031090d204b26e3a0638204b98682bf80f2425a0e6f1306ec618e34ec372580d5ade0772f1095b3155d140fcec0a5ea179c80a008031a76e60e7a0dc74039182a684e0682873050063e206a38da582d089a4048734868071c8f8919081ee0281a12fea268f8816c244ba2e6b7af371f2b)
(k 7 11 0x541c08948ddfc0d4d0c51e210041f2686a28280e03e405457f0395b98938571305070d05e4e210842d077f8f090d21e884240339073b35c1d9b86f2b9bc18c8893d04df41d8d0ec1d37190fe54c4211352d042540c4c650fc6e06471f0102f90c9e9d9b613010611f0c23e3ea621a57052b)))
(br 77
(br 196
(br 114
(k 8 12 0x15243424050303137050310339b30260f370310f028fe83f310c415cc3425fc0d11239371d33d7a392587839011187ecf0d050275aaf1bc658a84ef764119a96c8838049b8521b0a348d89104c7c47fc6508c4c6c71246740d0985d101e5fe11cb80f73e303c0d470eb8e39710e40c114fc34272ef410e0474230508e44b448a7f8520629c341e2b1a42048a423051448a960480f356a0e88236aa0968094ff01c69084e050140504b7f9bdd2c11888030f56accc6045780802239d91372b)
(k 7 11 0x105a43c1b812d21e5603414034500a6e6b01e7e06569b0a0b2128d0e434de84e58121643ece7543cb70ca130f8ea9472e770f2b0061abca42b21efe3601c4f1a105a4075992f2ef42d01e120d1aa5d87df2968753520b85677a4226034460a9a07e0a4602868355173ccf59043977aea610f7f15))
(br 145
(k 7 12 0x7d0c14898685aa2d048481372b1fc10a0d041256360247c372b9101c07810f50272910ad2c1fc572a3fd9920404408ff41b959900e987b8561ba299e2ca052a6e729127308830440b03a5ba848398b41210f)
(br 205
(k 7 11 0x216ed9914741339cac5998878292210566263a1724f51d1326829182cc68b24e0a19c1c1f07c84b41f33841898f90af9d383a13ccac14631182d04640b59d056600d049e6570e1e93cc0f8ead8054d33885651404052282b19d7cc640385105149c0f9341523721599c0e22d980a0f438bf0f12c7d140c7fc22b380745598f8410385d30ad021acb86a3a2798d4140b41210d)
(k 7 11 0x1096a08dc1d02c37741d1102c0db30197d1d0ac16e4c2628670111a581c81af89bbf886a05a0877410d0568246649bafd9882203412ab3f931012628dcad773ea208dc461f3ba03a769fc9883a209fcee87f8b3dd0f98f56301d211a8882f5450d6cc35014a48e0c835678713090d00c42b303ab6259020609d9989581e1d60c4c0f2b0d44424dc0fa2acc5fa9444054f32b2373))))
(br 166
(br 174
(k 6 10 0x4596bc81c1cc94ec46129bb3898721181276ce08c64032f073d09119219b814ade8836321a1247a5a1e9c8084a1120918f8093b1cd8c1601c048209690f)
(k 8 11 0x1042c20948481b510134ace4a03c9a07361cc942334c343b09214a2026959c960c140bc47c6998b3862068219e0d1603cec670110a7a1f237325043c1b381c670f3b01e3ed212960440c796580c87013731d23072e603c59db392e2800c18447c258f8d84e4198b383167071d42f1114a81750feefe7206502765e0f87fd56966206216940c96dd6ac33d383e671907f330a961ceedda338b6e6ea7796cc4bc2426873970a0da0c85235107206b7a8f885734d0314a9f6493748c45a9534123973672537))
(br 171
(k 7 12 0xd4441119cc40e444753ef04070846a220fe1ff1ea62c6014a40d9dc748e01604a43fc03e360a520161c2da7fe38530a3b82338844b3104c13673563730323a0894a08a48fe1ddd59cc53ef04770147fa4f59906475cc113b9221d13633703e0e0d8ad150f216905b4382ad21e421f87f363721c85fc04e0d840e43a484e6131673b)
(k 7 11 0xca64356367310ae0b8b006ce621a62885a40c59c39108ec58673101652218b0d1820ec5b3918039883e268ec5808ef0ff0261ffc624ae4a434638b499071f01d348d7c141b97c7c07026023e008790c8879038038e5cd8cc703b4879082d55d08c4429496c3603be803c500c1c4c19038c43ce59c628620aaf8e4dc0c2f81e722241217f3b))))))))
(br 139
(br 162
(br 161
(br 119
(k 6 9 0x6086bd21a86bd2005670401c0cd4122e532f1df3c2687cc609edc8e603320e50e930f3a55c741fd5311)
(br 86
(br 180
(k 8 11 0x7493203949785eea29492e20389a7283e5924bcd4450d5c48b20c4d06b981cdcf0c594839550641f9a95d0e5bc0fb45172f01e878949783f56f09ea90f5453ffe9c9073c945a590e2371508830f320c6a06b9e4835269ff8461e6398b492507c3b2d4c90f105eaba8a0203e70e493b350d3643ee64a2a68923243d42c1c9b41996870588c3f437914bd49e231f53883e4397da14830b753911)
(br 187
(k 7 12 0x8f8292680aa98e571644b261e1be4a17d731be4192abea564c463e8ffc0175778018336e485807b51b5463cc7dc710585200f58386a1d4e4a42413698eb78231f102258b09425af7326c9f27131c9307afc907dd40514a11181911898553f33de10241b1a00f0632237f3b)
(br 166
(k 6 9 0xc9450bd92e2071259ed610672920321a930e118340e01f26678f87d8e2cf6519a50af2f50291621dc67dce70632234b25)
(k 8 12 0x6a0947d425054902f02f0792960e26d088b090f81f0d193762a9a9214a4a920b364920ba190526ecb88381252b4cd445a8b3d4a4b42279609e8a161d8387b420582f0b1261f6365647dc1d14128283e8404a51282fd902d36a5e90709b2f6787a84629c180f831967ef8cb225cb0d4236989a3f3063d12a8d089ba80d45a49ac073831a84c58aa5c8046435249404cd44a1ac7116921213c4e7e413d3a10132a49868a9714f0b87))))
(br 75
(k 8 14 0x1c40e0b95232065e6b01c135bcc1ea5ea503525af7418ca4bdd53ca9cf0bd4461480e9c898fc8570f8105fda0eeef7a781f10e1e29b0f5becbecda720f84c130f514c011d3f90b0f4023b0064c460eea2203ee1a39a2c74444d3a45ea5133a44d2f5f10ee0d9e89e9d08bf207a985c0d9444fa423248883803a6d7e5240b83f57e4bdacd4458c8398073facf198b050e62205ed00222459167fe73076c68749a6c0a89b7d888cba8edd9073d95294445d4026a21fb421e61641f44e874c2f55f11d8b3525)
(br 64
(br 229
(k 6 10 0x114dd6b01c15c5a5876065074e02051aa492807d20aa0d296d0340d0267e025253a731c35093b11)
(br 240
(k 6 9 0x9275088ae56529a1dc340deb1f0ec0a0ac64530a008446d7081ac829050ea99e800574740b3229d3c405e31d948722b9f13)
(k 8 11 0x7f1e97a29c46d3280efe2284ada939604b42fa0a3ca178f66e85d44c118380d6d0d4369482812031ee278d57f525dc0bf644c248987de6c1e8ea2812a486b6818dd25458bca903e49583e0043680b288a881f035082a0efe2b0a4ae2e9c2da3b850a95d050ea99e8538a8e9742878ca534275f42552365f475bc0bf6403e100fc2659b1f510ea9e12b0761d1510ade3b297d3d13d3)))
(br 218
(k 7 11 0x2b87c5d808aefe2a3b81476022520257a7132140a149d9e80ca030b3e42aba68ca3e2769c13432034f0a0c8334e00b7be8980bb68ee141f515852fa1def876ca261d8154cf67fc0d8f82a0f83e020f88b2a889f2ba69581f035082a0efe04a1fee9991d82a3a1363f5a1577d0643e2251b130fb)
(k 8 13 0x986a233a089dc031a098c83a88a78823ba1a81e3e60780a7d84acf29c289fb8028a1e22e609ee221fe1542c831ac9a7d8161fb8332154ae9a1d9e801a7718ec4ca43aa29ac0660d2411a4ee853164a0642a025309e0980d394811f7a36745276221d514d61fc1c0ae3e63296564188c23dd0143235c90642e53064a62d24940701f493a01e225b72d0681c044f09b4e3782c1c97aa4b6809480f01530eaa211c580313393b110fb1fd))))))
(br 105
(br 102
(br 171
(k 8 12 0x4784a0957fdd46c250fe8059f1dba899dcffc310041f0e7735093463da8d7f40f902707630fd75093a20f3b81fbf6a5c7c391e3b11f5e247bf885d0f70fd7d0021eec623fb55ae1a92b2f03c760e2427b4f70ff02c21fb4be3c953b7f10e1270f702c0b174c5f4c69615c6c1eb21fa2227c0a5967c5d0f1b0c607878b7880fe331e880ba829010063ca30087c38452f00f5ff47e78c40f01e7f71e5e963191e5e605ea57fc5700a7c7e494ac0157c6e4f6a37703bdf350083b07909721558c3f49d6cef7b1173)
(k 7 12 0x4e5fad8b65f6058bec0c894f89c4c01495bfc6c3b8281ee760f05c089ddcd244a8db240f9004061fae21df956a0f735f35f70ec2e574b312225cca4143b0032f712a5cc16bcc164040797d81946ee0a16dccedff4fdd1405e0a160ca066f7738298ac84503438eb68358b93187b87e9885c1c2589514742f01fba5ee1d36cba36c5e689256b05c5d892f05a92b))
(br 77
(k 7 10 0x54139fc143a1e01c3a2627e817a9050e879583bdf80fd09dcc0cd6620e662060b0d050eeb23ada0884b111fd2946a6697c58022840eb2261f21a845524b0035eeaf501e24e6d630045cbc3f40d84b2b6d270a91650cf80222260be1c2b45002eaa9a10b23643964052c59110f7309)
(k 7 10 0x88fe1fc6c840bc241a1eeeb54958781a24bb8fa2d03f60a9ea3b8a80d7779bf13946095e45903259887b685b1301516c944cec16452032624825af9d90937e03be8f8899382fe3778151316406ec3c243581a0a0a4bc240415776d55)))
(br 154
(k 8 11 0xae4af20f01c17b783a4628c52f2324a260a83e921e456fc292ec520a0bab2d61e4384af2764e8a04c1c0d8980d492848b0fea489938110104c6c4581a06c28c92828a1750021b0e0ea034a24978893b99486f1b0293f31501f7e156f16c149f98a8c899d84809809e0f6938c9280d874444dcc09812dfc5941d0f3250f1907e4a8983a0743cc643c95bcec0a49414028c8684a4900f3105794d6b2b)
(br 119
(k 6 8 0xf2b8e8060b6061e3ada15c753c0b8283e3a028b23ada0740d3eec13d7fe6407934ac0f0bf253e24c93981e6731580bed45111d8f)
(br 112
(br 146
(k 7 10 0x10f48014d6b03b928856c641a76012ed6f1ac7901202924a0084ab7da4f5e04875111904b39809fe1d64f41104239dd8fc04bc248c8225e4a084bc09775ceec2d084356c6b9d791529)
(k 8 10 0x844406b67a0957d5b3d0a4644c0224e05738f0543ee3928d0e259257ec2f12d7efb425094496f97f904a2b96e64e5207ab619131dd2c2d8644c9415c2a4e7a063275b1505cbaf0939e89949d8481f395f879cd018981e00c3efc4cbe89899390de1f7e038fb4a3bbc898fe87b87a1f704dcafa0983e209be9e9cdc8033d01a06e6710ec3d29ed02cec9e89cf80becf4a40e2ceb1f274f))
(k 7 12 0x33321a8ea78da351181a01a7f4b1835428095b2f6f1e88c119581e2d9ea5b7f81e429e8351187ea14248134a563a9c8c928635b0687a13078c97b7b8049a88c7404ba812391101c4252a343de1252b19bd07eda3d1bc4f190f813b1b4120044d3c0eb681e9e04c350d4f63e95d))))))
(br 122
(br 120
(br 154
(k 6 8 0x888587e145942603420442400664ce843c851255f6b2b0f13e890127c6b3f2904a5a198595ed7320a00429112501f369d0030631516b6d)
(br 166
(k 7 11 0x145727cb275f41393e741ac153dc051f3992ac3243c483312f030a4032f6b5d5f132c6ab0473204aeb4b8912022962f09990321289ab0bc16d24cc7bd837cdf0f15d1714978027b1488829c908858522f64b5805290df0129112533)
(k 8 11 0x2e06713d86b006ba52be0a058f62e9e2640a8f8815291f501050d6d51502601159b0990f9510ba7022510b00a5206cc854afd868b8193998050b002121ac140d7c02af80a0762278148905f17016240cbc3dec065a43d218082df25749c0c5c54b48220224894220732009524e1f80414a4cd14124cdac13e58078c6cabe5e0a4c44c87b4889c8117b044cc0f5f510527e3da745f3f1707e15650149036d)))
(br 114
(br 101
(k 6 10 0x478cc478cd3c5fdc15a70547b8945127120d4cc4c5c15225267b0baea4babbb24d8d1e0271f10304898060882d3c54cc045d13c2235b14982205007a26a4f330d)
(k 7 15 0x7e1a36824660202ac669011a40443d409089781801034549803b7044e41ccc0d0660f503132b270699f3f4e82a35b480b682a2c5942ee8808673e260b320249302ccc124e0c89fbb016d6900503102069ff1a4300ec5261453a561a86a4e0503330d00e41d441a87a81999393c4c5c00b2974f63d92e5ee176032f821e9267b01816d0bb0b01589ed3c012c526d68f0589))
(br 102
(k 7 12 0x16512da04c1d3c5c170509ec607b4b881480938743442c04141e138124d40f176c6903c4afd10103c49270d7142a725741af274405140d64811383d5c018e80703271317330da0cc0c5d64034cab90200c3c036d17697b)
(br 180
(k 8 13 0xbaf817b727330745f3f0505e520e83c2464978690f11337f0140797af83a0f7b023b607ac8149f828699a280f3901405e043a62cd0c4157d74173a81e1d13dc5cd43f053305943171f834a197912221ef6da1b41d27c157d74aa0024e05290156ea1990fc00816ec3245a11d33150ea1a50e247f3066beb3822e092662b1300e3450ebcbc33369a8b938320d03ee6618b68622f878958b81913068882fa4b4542666a3a0ff4214c48e976290891f3179926417293f2f17d320be524ac93f6b05b1)
(k 7 10 0x21a48348ba18fcbc4b21fc5d72388f9ab942098011fc4e8474cc970041caa9e28cbe3a0926652020a2ad6a9243004ca32a48665543070d21a00aabfb684fb113c290e809983a0ca64b92901054515)))))
(br 127
(br 154
(k 7 11 0x650de3e62bc1d94fc4970b09238a75646d140b48954842b214cc1d42c8a184a714e8360383b2539714e9084a1db8866919d851300b121c866860701466dfa0b80b135ea2488cc4480a65a5c4339d1f0749d0e9d83a006ec14af169daf83b1ac764a0a0ec8a281b1d3315)
(k 8 12 0x389d83b2eb8955e4094b57c540e56cec1d00ced66e205afa3600abb7a55155f03a22150160612b6cb46c36dd45c0306d9474f4cc1c2ec8814b11ac14970d28a34afaec882e660e3e05a0f6257862ab5d1f006ad0d32216cbcec1d941d319a40301c060c978b594ec4c132cb2ec61020299652eb48fb880360e263a224281c8a130f9299959566907c3a05b107a204beb319153b550743b9d0263a060c8072d1700c2d2286f45a1151d25337f))
(br 112
(br 174
(br 146
(k 7 10 0x2cbac0ca22b60442564f40b6eb776e0bdd40a3a80e0af20b6c6937511cf15290b2121f0a6ca593d0c6a60154c31dd94ef8048b6eca6dc54042917abbc4b0e3465f025c8549439048b2148a96ba9660fa580a9d88928148ec9447b409464b40907382523b11755b05a4a094b42404177b69)
(k 7 10 0x2f949783913070bcfe089cc98d23e28cbc6a1a6642d804bc6aa6121e07cbec9903d4c04520a04a848a89a987a08823be0be5e4c31b0464b6262a532203c0f0fc9260f81750fe2a079eadb482d9784417cbc22b76e2a932918c1f9530440f0a978b73d5d8153d2975190932fb10695f1107dc63292f155b0aeca0335133b))
(br 114
(k 6 9 0x4e0a24e16662e8024e0784e0ab609d3c542e022b7332653dbfac1c09062061e4785c1401878880d992d7f0095b7701b32026280ca7eb985d09390b696d)
(k 8 12 0x19f22c6be2dd24860b19e1ee1dd257c1db46d1b43dd47262cc075f3b37d8e7991087660fda740215622ea3163bb014efadc7e404bc21af8cb6bf86b5b9386f09c2d3c540336e2a76079310fbf0313bdf0be776e2a5e0be2a761bc6234878df8788bf8181703dcedf4335c829d9ab911f49f2e47c66d62279dce3b20e4cc9f4f032704a920720e4e0f0301e06224896bf8e532801abb5164de23f390b0ab3f72cb78520b1100838278feda2020ea21c90f6a25dbcb71fd82fa2020e088224a077f2d6d3d)))
(br 167
(br 154
(k 7 10 0x6332c10e584efa36763581e38899daf81625c6c5dcb8090b680ff7301fee63a6309c2f932899d84809d0c29a23e3e85abe0fd9af2c5f144b4163ee004757ec13139d8d9983a039d9b4070f63f51b3696998e211216841f07096f)
(br 146
(k 8 13 0x1dce22153dad740e8f8060ec432d035f17b13d81f0b038a20695a160fe96a497e6b01a3e43adcb033300b152d066163be28f9625316262792c50f2c05ec57c12ebe624aa64385ccd440bd883b250ed654c0a83e47ecd60b8240f906f84b6fccd240c0f2eac4010b6b2911b53218d0b15f8b8180343cb1660a839687e214cc5c0d243dd981c429981a8b780ec46b42c1d889085a02fa25a19ba8d829e48ccb404220e08862a21d822c6170669e1d8885d68198bb58f6c93107033d)
(k 7 11 0x59981705998d8062db12c5bc53284030f502f4cccf4e90241b8d3a4d6babe74bd8138b807a6264c8260317b702e026582c4d1a089ac267a748742e0bf5b7a786984eb49616037ad2413171b331f12e3b710f72e092be5b66091f1ec3c0dd9824172b87c68a6099d807122775a0f53093d21)))
(br 172
(br 102
(k 8 12 0x2e9ecad3306c9b3a65e12a65ab1c3e0186cfc0d8185ea4cc4c1525ea10915a120ea6025ec7c844301f6863f510854333031ec1333ad04e0bd3ea65e29616a3654cf81222a613eadec078a187ef6a67a68a2e9ec00ce6140113331f2b03e861a6453eba0ee5410c0cfc07ccbc0f441c00a28865a072b25e073ea609f1b00a9848e63900ea65e02eb23b5606f60c806530a8290e0241a7c2f070903b7519009ec44710ad2f0f51c8183b3f154f336d)
(br 87
(br 154
(k 7 10 0x8b72271d50641b5a883383710acdb13a2827078a28a92ee21582a5fbc92e5d44c41a47db42f45cd1b4273325c660ea5c661e33a0e83e830ea023f2660ffac311f0375e2ecbd724065d44970363e01337111022a21d444e413cb9159a1a5d4471c00c280774445cc11391fa500e0045e6e622523b2f09)
(k 7 13 0x218d838560483b284f09d56360e66448249e04908ebab349583a90a28ad740104b242720cea2229eac4f923601844110939086630bde89c63650443fd3c07f57d792037ac44acccf63e076ac0d6932814869f81adf00d3c543f0a9b21fa29387e8636068690d0372422ba0352468869587d8097d651f3307c860907c2e43037b6d))
(k 6 9 0xac03ed3cacccf60283e431a4357413c7cb401b5b925613cbd240ccc124fc8606054091b0521536d)))
(br 177
(k 8 13 0xb8f98f2ade71a7ce060a9082b6ec08425780cac1400ac52baf0aafd882e00ff4f170d7595998f842150147c0b8f80283b145f26c404202cd2f7dd0312f7019702a985a1f05c0205278199b68270280b968d2b010c0c48bb6842450292f7015481405df2a40118ee812afa80aa65ca905510055254828195801029581c07144ad2e05316d5304f171302e0eda2ac2892807d3346af24bd4040a168afaa0b59e2f569e1473c53c9a92b333d)
(br 119
(k 5 8 0x80f72673211f726f430dedab2012debfeb63a03b2215c24cdfc4915df4861d2b53)
(k 8 13 0x56261f062cae90030f375b412bad20c72209646040c9f70407065d42f31635b0eb29db880f990097f91012fe07132901c3a3b3888703144ab2284813872b81bf85cb9819587e0eea3204d8c92571bd0eda074f01e1fe812e800e1db6140ac0eeade26520266008b6d2049885b3b0043c847103c0d2e21c04cc91568920e0f0925402572545f8c58d6cec1e8afe18c92b61158cae22a480825452441c2f7048080fd0900ff2f3633b5b312b53)))))))))
(br 143
(br 162
(br 112
(k 8 11 0x3f0fe2c138f046060fe67e2e26664d8b41f07f8d2cbf0ff587a4d8f43d7f33a899f958566b07b12991fb07c3415a987c0330829892e54cacf45c14629581547233ac0aa391835a08ce64344e443b625040c4e64ac65602c6626129586878e32b0ac0a1d6067e4e3e15878195700efb320a47ec3f1903c3f7def0647e0183f7dab991f9833bc99eb01ff322ab2260a8e68f02b2a0f17226fa1ff320287e95272918aef02ab8ef2713170ac7d1389847d5a580a270361014052729893d4f)
(br 161
(k 7 11 0x7b3260826c61d1482b191487e263d475704e279e8182b4d13dd727aae0f4fc019ec5a981e1720a067ab21244e1d3f98929f27e1a7df421f019a898b805ae9581a83a384b12f246a92063e1a8980705e872c24ce9f42901652998f7a747014d60b2b0d417748281a6868133f02637de248347a1a89ce877899f8d45c23dc83db90f44103d751fb0f9273f294a1d335131d23)
(br 119
(k 6 9 0x15aac1ea986497f82c486f895ff074450425792379fbc48fdc7878530513c0927ac80513f57de3d5c1882a99e83d17f9e46c03f71e8242c217e8a75f6748371e53d51371e533d2b0f17)
(k 7 12 0x8fd20fbb00c118e87c82399ab6300b74b1a380b470d294f031b9ccd588c290d5d12a124d0ac0ac136ec6e61e1ccf41e01ee6620fd04b160bcd7f40f41dcd74c41402a6827c7e4bc14f42f085cc3f74ac01784273e098380a1e1a8478d0f90144f1229383dce2c1fb98e6778fc0abfa5f1e122e019841e0d792ba2048d05c94d2b0d53))))
(br 166
(br 114
(k 7 11 0x5b91c054d30868364604c5c3f186bc3f470d00d02b5818243f04c6c35868ea3afd887e2d00d34c523035acccf61a56c270784929050d264c60d6b60a0f0d2345cb3038992f034feb55)
(k 8 12 0x16839bc2d3090d88c20851de42d11838d807c7542d441a42432163d8f73ac2421e248298b8297880d0a65e2e0a069a0155c11f120ac22e00d5ccf2183da40c5cc7e4e0425fde1e2e81e6122534bc145d4c03e7df768f0132a8f0bc8e62a62e11d5c530f03f421970425fa822ed2f600a06ae1fb15a40b1726c96c523330156e478050ea4e965e060272fe34b1dc14b41c6925814d60b0f553d))
(br 122
(k 7 11 0x690963503069850ba733061850b4f0853f006bea61a3085d3329ba417af98818b8280d09c5c14a713c133499938069399818a88e05066ae04db212331727079e8d21a82d17a73305c14174f1f070531501aa6315a45e9ccc16252126051e743447308ba7830d38c372a60bb6f2f0314d845c1462b484ec23d0f45)
(br 174
(k 6 10 0x2b58c8c01c5c26c4a60125fb1171d26b02ae8c21ba8a3a8f621a48918f8388e28234848d87b6919082d27a16351d2ba478d28a34a3c254c8f7b610f)
(k 7 10 0x465baa8740a19846054d84f5527031501a1706616060b96a383533231b23c0bc9d54d21549c5c24b1073569111fb20327554f2acb9628147e7c211b281b23014361a93a781999e80a4f13c2ede0bbb81b1705d3d1c098685c1e8282e4eaa5a48962554f1de8e17332300a11c35757caa03e53ccdac0d13c0d08e1a9ebf620293d542329c5e0da344f47170d33351f)))))
(br 146
(br 172
(br 171
(k 7 9 0xb4420d0783e1f868961eba05a7b4a12e8e4296a638b340570e3639194193011ad169e8b91023346723e1c854394121551147114a391175191252e2e892b947c901116d908e3fa72060a82e010d454133)
(br 191
(k 7 10 0x154b4452fcb400a4d148f15f96afe8a8213910c9a0d800ac8da196bd807f57f6d4225a4a844010d4533471344f90346cb5c48701e1aba0f5343d590929a5e03c563202e877e3d4d397b036860683e9a9226823f08d80f349528f86958db3f0563236034647c2ee986543af3d393303)
(k 7 12 0xf61348eea5510c32f65e12c4b0422d972f1983025cbc1bb50c9af6e20b4cc17f683e4b0e242032f9707c3903331db023b234391f3375191024793375daaab607e323e3d003391926879da0c8328ed7276265c9d2575ccd0dec44032a8e203430074a0390c135ec0ce4bfb5ba155265a073bcd)))
(br 177
(k 7 12 0x154b6960b55432ea3ca5cc4609fdb74ea0fee0c3760e0405345515402e61700c7a551c2739b0557d354c5537c5c219be9b360fe405454f74170038d3140ae9afa6c0a9cb989288644aaab40384a633726079af85a1268a5a8612714c97f4dddcd05cb24b0034d17001034d5d5f4984202551191f31002a29a2f8be9f2cf2d5541)
(br 187
(br 112
(k 7 11 0x10e0a8727a325afec5048392f0a4941f0122a1e9607b87306811d825d42f0a77c3d1941047652ca1bd8b21d42fd3981ad04a2a3ee094f20bf6ef289753f905a0d2503cc7f683065221843d6848f83fb025d483beb7154b5b21)
(k 8 12 0x810319126620380c64a43419448662bce232bb320bf6f330a1e12546121fdbc1c86334f6873a0387b409c843ef0f686325e104341b43330301a5e427e8e084b431148385e2564d881907330ed395d064cc0c93575ec7b2109a6613575ec1c3cd705bc14705f03ae334e43b4e40e945eba1a6fe189c8188595c4228c503656d8ff807ea081e99989d211040c32967053a082beb82b68ed77b433d))
(br 192
(k 8 12 0x3eb9ec7bc113d40ac08ff4eca4086a981e9477c94070902482062e0cd264a2dd123e39aee040c810e6a62a0e0205197c291f92f28c3fcdaaf8c8abf928a37316a1ab13b877ada303432be2b6637d9465431247c652c9e801bb104bc094a5241d4a49482be322a42aa12c192f833a83ac68ea025f664092c712f9790670c583bbd8d988be2be061c4acbe428200dd1d69788550c2f8098286061eb3c0110dec6c1f34218f41c5fa983453430968633498087ba8c03fee3069641210947)
(k 7 12 0x3e0a851388c9c8e2009045434841c9082a0d01f8caf802193050decc41faf89c40a90f2d1a661a060e2867242820860662036021d9f88fd83b3d3107cd470fe032033620a895928cd450702e40a9988015f0620203cc4390743ed0720e0e4057ccf34270020087ca499849831740316f64087e2e0f07e271f015f41034d)))))
(br 174
(br 106
(k 7 12 0x1cb88724a0016fd739cb1d74c715410547504ae8bf5b5318e9d20aebd83209006095d3c9122a82aa221285d5518eba2a82d6068e418e5ee28a220ad5d08a8b892e0e72e32e296120e5541c8721233260c8bdc5042c711d8e282208681f4520e38208583e22ba0440b08a5aea98ba058c88222aa0bb161141930961)
(br 121
(k 7 11 0x209794c4659b1c5f7955032004646d84462bac554024821aaa4704a0e462b262281c070455b11532abf9e85a169182097a385a46610f4237908c1d95c40a804155b3d23a99720bd7d662996f9454572dbcaa823250163223419313)
(k 7 10 0x971c6040b5c42e8c07c655401119acc21a07250f63e93035c606058be61391e4b5c504c7194496fd004547d26110aa9607d74aa14472332682162285b0a80d547c41945064d84242f3587a15130e3020bc2e8c07250464980816867249868471f046e3265a82561044b24dd471412d4702a324712c82015d2980215930b01f01710325d419361091b)))
(br 160
(k 7 12 0x1248a9a071107f1261534958417e8f8431f2b1844da29e87a23850ccf63eff221544436c441c567a133b0f41346514190c4ffce606fe03e324a5610c0c229286641031534525045b7610329b7e219e9c81bf8330663ffb61760466f67a0e220564acd53003412b556b0f)
(br 104
(k 8 14 0xd90b1f0be461d88f27513d2680b0d53d8235127198311331f070aa1e2a9d82b4349abe825082681c183e699817ae818078c83ee1a4d033642703073301ced9e226b7f35c090aa3819d71d9182333078aa1571c161208c1c13d786c2ccd447c330cd4405a88161e9a2385931ac6bcf02d370a06c178dd980d1b6b4106c4d2f2dc36d64a06c966c2f01a360d8485a58209297882d79ea21549b0626809d54347c9b06824183682d606f31f2bc3ce41f1b410b032b)
(br 188
(k 8 11 0x26142c129e615843dc887b11889980099858480908e749c0e5041216610f0125a230712d410485d3958f802c047d2456038e4a22b4500c0b450441c2d24800afb082d142421ab85e0638d5ca70a1985a02e31f2b270f6a718417c6058bcae143d3443034860fef08216611505527289980b2702ccc56365a0b28635d0c610fef1b08c0b13da816615115452746621a764420859b2c21e295040b17c045d9d230cd346699a3d3851414880b1b33151f93)
(br 195
(k 8 11 0x15d349c114fe049587b0829929585604a287a6c28121147cd6e22abf6c4ac3da287b1f318466bafe309acac3cf405adf76eb108d0cac612ebf81304a8a1ec3263615d340928e5b260f1842b0397e5d932d131b24c079581efec20a2f20f12b024cc3ca287a6c28071acad1c129591832174d1fa708a660ecf4091f26838be55274764650862094561930414fd044d661810f04e91cba7e861930f41e0d532ac0c881925337f15)
(k 6 9 0x1864e456601fda10d968399e682323cbdfc1185c9a084e0cd330f7470583830a471c0133479309))))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, true), (159, false), (165, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x200030000108000000000000000000000000000000, 0x9249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3.result

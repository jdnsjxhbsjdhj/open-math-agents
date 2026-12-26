import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 16401 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 152 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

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
def choices : Nat := 0x1089c4a237abbdd8f642890362d110984033768bc522b23b8dc4b0749105832720c4eee56db9cfad8750edaeda68bac7c2a7337072531b8b9be4f1eb4c983a44b50e29b708d07ed66328082744597598561ab29a48f243217ee060249785f21b4152de441708ac55b9956acd3818cec51671f19e552c1007868372793a73621fc9a9f3d15096c727365aa7965a84d4a53696d5e4660a5ca4675d140c0865729cae362caaccca25ea6964ad61168c2ac5330cc4b15b2f968b3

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
theorem closed0 : ClosedState 279 (0x1030000100000000000000000000000000000000, 0x249609e49240200000000000000000000000000) :=
  (br 133
(br 115
(br 106
(br 137
(k 7 10 0x308f5a1e06cd832210843c4983ac6520d41c352f330d071450f093530b0349353a32f0a1af0a9a81a8a0aabc525662065a1884515ac838621e1798622c998c643474914292b310ce9eab19d3ab50d2f0325)
(br 177
(k 7 10 0x448ec24b84407610785e66863685e6d3308f8632228eda11d0172135470f0d015372382a17119502b2ada0a6543c19162b62e2c45c3c86b42284429470f05ce2da578d41499cb61fe35953103)
(k 7 11 0xdb52e2185ec2218dc12806f6e26603f5a0331619502feb6103e4aa22ad8419d592a6958889bbf28c6d2386929082a4d92e7f264b8037b24c366c1d51a10f6610c29aa60e18baca23e1785373134acc40c44951281f5e2101a3968933f0e95a17819363f93116b)))
(br 98
(br 137
(k 7 12 0x34331560a7205d560a1e120380eb6039983e2f0e4990a89993293309050243e0a86809053901d5b0d190b2670724c8a2e1ada83e090682819880e030725e07a8ccdd390905c0c1484090bc331f03e662109050663e028494c0c3cb4188c8ce595a829835556c140cab052622f050f25)
(br 162
(k 7 10 0x26c518f62e0a120352a31a88c9341f8680e1dca43bbdb18b8284d88a1194d8198b81c14fc3e0a4ee9b7b0bcfc34296f80aee07814fc07d83c2e0b821496c6f82caa3849681e4703f04330a37b09390525)
(k 8 14 0x3ddc753ba880f09c103e970f3f07c0603cb4c3d600af6669ddc2751f2d12a8805250b56131034d0b531031561e0a122211c02949f8780329310743f0f10c293355c1716ed5cc0c00d35cc14c4441ece40970c5fe8e660a0e974239a81ff07fdec742e0a521e018145a8181eeab0b82888079a94a39884ca806018290c0d269280a3196c661a3ad60fc2252390120a178883f05c241401c982e6a0511290f87)))
(br 90
(k 7 11 0x3136849c84d071344416d0856222285a0bae62057ae4a4316c25b40c3718c34db158dc4a18874375cb1128e2a10d37c7d448d31848c8d96550b04220870e28958881a4d651c43243a55e425b58471194a4511c655aeda0dde409051d33)
(k 7 11 0x9a0f894657f19710bc3a051c42e1d950b4864d653310c12af1494aae0675d4a067640604b5a1e3a088ca3f8881d2abb89884a84995ae6e0c8e44d33a503fae09014e4048783e3735c29090539c105b366091c2420c980e6bae00fb930d0f9684a9a276ad4e071345a259513a2ea3210905331db9))))
(br 125
(br 157
(k 5 9 0x348a1100928817028b1e0d212ac452d0245083be868e8660d2841a458f0247d0d43a5)
(br 87
(k 7 11 0xb440b4cb47c214093481518f048121b425840943134420907a620b2d451f71a7723b34c54408a809310610979159f710733b310c454cc18444429a334433e07e080feb77090c28f110f4b54404ef8219f3b810b4f1f443a51c411cb4ecccc4d3288fa61711c451e1331507e1e0784839c09d8743f0f2d16c660120b82813b210b0d)
(br 143
(k 6 10 0x65a01a141a1222c0d2d214243d2c07848090f14c1f838680a069f9ec24ecb47428435447e00c667f1e00c1f80d3c3f0d0f02e7639050b0340f3b4b0921)
(br 136
(k 6 9 0x2584cada0a9143b0ab28ca661d8222b2a620341c30888b608a043d033b2d310350188b081f20434fcb43c2c30888612f870b60887a0676622f2d4b)
(k 7 12 0x611501ee6170e0ab282d11e54c409066854d43a503b4d430e8113b31195b42d2115014f287a765a11310b42d3d13c443c8f0740de52d210b01856d8d3c442056cdac212076e42a430c433a50e84b29424088e12b62642e0e0681a280d450256c74b5640cc131e420a82c06984567c15e9870669ab90443a6d15651b35)))))
(br 160
(br 134
(k 7 12 0x293b0a9ae166b83ea132a038778e3a8095b3b632305a7e4d0143ea2f90901a061d848675c219d9c43d6b858863a8585f27646fe5635c12760533b43236b88612118324304bc8862aca9e23c86a6d7bf8d01a161d8bcb5068c91850b89025714e08262aad919d8178b4781c0603846761a0ec3684131ead858237507ab6018460e0182869d8a6bb308aa3f2b45152db1)
(br 146
(k 7 11 0x8f069940cdc832461216a049a16cd80a32464fa0e0388c0c240683846ca64819c923091b35064118069aca14c0c1d0c4d2d2e4032302c0b050fa0a82570fb03720c96a0646b212560530700c250c7715f043a819196a788621bf8d10c0591e09235bdd0061f2d304a1016eab6471e8a0a82c0b21d087f075181d949d6a47f7103230d6b)
(br 102
(k 7 13 0x430b03b3aad85c68459b838030b2db122cc75c83e0d7f656b956916a8492228c6ab1c90d06b0a3e0e3647946120675c01ca42d22121520e1a00e463c6cfe565f85a3e0eab69e1205c7c687f3e86435ac0997e563e8f066ec3bad8b37e13c6e1424a33b41cfe0f0b4ca321a6a0340c0d019683ea1f86c78062b5d8a23f0d19b121)
(k 7 9 0xdc124f0bc1fddc34a4641905c1417073b1af760906e0905153926c5a19015363f8f164366b095b024292b01a5206a884206969fd883f6b824ac058d00e032db15b0e65db32b9ae5e43885b30b83948b10d21350f))))
(br 175
(br 90
(br 158
(k 7 9 0x710a4ba6a061881b2210b1a06f6ca09a44d3099a80d614d070a6190fd86352e07d23a619a6928884a8f49414851b0accc2f0384f3f1b09f1a9737610345935034ac19a7c6922ad2cd649105250309)
(br 134
(k 7 12 0x1db098c22090447503dc0ac73b2301c222ccec258c046760a12048892819130140e60d99dd39a83e530efac19130cd34069d8224ba60fa822c61256064c2761301b99985367d940ed4c6e0613de584322227a140525098d08c5a3c864453607961d9028f23923370997)
(k 7 11 0x122229704605090859508e4822e266328145e0bddc1c38a9814532f110d4353b0272c13e342456f232835a93b0d23030d65932e388d09bb964ca0e027821204834b4350dc131a9a0afa14e376508e486e0d0719a5)))
(k 7 12 0x13d912fb21304c79099788d9182b0dba974e238b68667334c12520881c0a4b81812970f7231a65a4684d9989d8093b0992e2b4d836120ac6ab61a81a5652261e16034ac6b9b05a2b035acef4c2601407029dbe97e1d88c340c26940dc0e36818495813070a50a59214068e12360b4c40881c0cbe5c2f6b4b))
(br 139
(k 6 8 0xd7122463111034a37b210d41b360760f624b01b2208cd56409add89082c919ad295659164ac3bb13109)
(k 8 12 0x8f3db5cb109084b225e7cb10f50564299592c43159092d27c5a2c84b09ae0d8631ab10985024d7099a9ae4883c3309896b5230f4ecc4b65c2896846120489d8a28fb89b210911b049ac84f415839ad84a529456625281262408ebae2da042351a51456a173135590174ad63b83dc0b0f054760a8ec5c51b531972d07a5a1dcea470994875135b1d4ba76421683612098f3ca2e9d82615a8825d4848c0a826162c809b53d3b2d31b10d))))))
(br 137
(br 110
(br 154
(br 195
(br 162
(k 7 9 0x1b014535827228965602a212c7f20bb95956549fc046efc0accd0400865addc36ca009131e1ad39b6be002ee523607d47ee0c8fd3b9ee3936b1301208a1393b701e303f23600c481b019b4f24c893584d940bc482f3a1b011969)
(k 7 12 0x7c902fe990397baa0213baa99011320236921323603360d634ccbf8d7aa3f8137f991b10a8b35a2902a2459ac4cd20e020384e2b7103e4e1a78e4c4c1b19a26d30aca3212dac03a5902d69b45215944f9583e8a0082f9f0b8151214351887893633e3c32d702262780b0719692d))
(br 165
(k 7 11 0x1a424323486469092d066ca4f0ae332ad1226cb0b1e0d831b48cc42b212109fc2f1f7e3381fd505c1f167991b14ccb00b6909abe6ea83935348ce64145315f3465349320939132e65713cb1fcce9c3f932348f8ac8b81f1590d8720b4e8ada41471954b25607c9fc7f9d33a72101)
(k 7 11 0x5585a3e04e4c192b032563e3d8223e155301034df8485e330f7aaae021e03669bf090241bbf8f2251e1f07b2b771dd5e6420f6a74cc6909012108901131c897335d8f94e0ce665c016b8f1947212692d05)))
(br 98
(br 174
(k 8 12 0x6b9ad2128aad2ee35c09a25f869ac0513e96106a502a249898692c5805251b635018d6398d86808d3a233b44398d8692d480d6b81450fd12d15fa346ae680d01211b14c062084c3467056b344551f99a2090ce853cd13c841405a433818d58b26e740397db386c343b8a79baa5593c8414979c1a6247d1e02fbcd17533f809224a1fc6c55250731b7fab1a45f44b311ea69e1a4b40f96a808f9224f250511)
(br 134
(k 7 11 0x3b03b30098068b679b4eae538e676006560543e5a5cc445c288e4d2e629c226a52177b6222a398266a460a04c8a5a0070cbf8906ac85a2c8187f01c511434ac0109c680d356dcb80f0346422020543c415dd0896b48150519c34960cc14670d510341505692507)
(k 7 10 0x69b31b76666384cd85695706725510ace4d2ba0383483d582834edab8ee22a0998b869771a817774b0442e8266904690930169177705290e5b6770e45969e500ced74841c24aee352308c0e2a4c9b62a2e18c5682348e4115d899a80e24d3844351a20111690cfc25b07c64e5eeddca434f28736e0941aa2689cc58725b3b5d1b)))
(br 91
(br 195
(br 162
(k 7 10 0xcac833160e2084e1389ab8271fc4d5cbcc5c7f0824b8b0292805936b0546cbc5f348023b92c361e625db95b897a20b0c7e49b004fc699fc8ac4f931b5b5c8d2410d978d6129acbe82498be7f22b1bb75d)
(k 7 12 0x72e9c49419c1c943392d9801968941409959a41c541647e5a191283a5803aa87e4265a194d8b9880e33a6cd6694b8a87e0ae0e7e9b9722c94931280ed5016b4b2f174060152b01190ce025a38a2cce4a0ebe152465e03ccac5bc88810f32b237119b6e178798b67626cfecda2091af986db155d1b))
(br 155
(k 6 11 0xfc4f9b008da488d8bc24912462c01a9db41e2f054142ac99c4ba369e158cd9c942f8785c4b1d97e7417c0c361e2f12c883d2dd55b2364b03d7d02188d3552f152b1f)
(br 171
(k 6 10 0x1e0a838935d2117c2b488d926330d21e1b17c76ce56e219cec96624885419c899d2cbc0c3483e4f1321056362124407ddb958ab88e613c4400a983ef54544f212f0662b153105)
(br 177
(k 6 8 0x1097c07278d8764b8a87a361586c84145f0be4e011701f6364fd6cadc45f2fc6d740c1793860968064c2acfe14424e32cb69)
(k 8 11 0x10b403020320f8a01c5e020a2a064f556164c4b44b2f85e2e2456c1525e19a41c040c1ac152b170bc6c719590809761ad6cacb41b498d65f5702f21010070c2d1ac045b8087aad95e28219d0852e6b3317c5f9d05ed72216e1a982f108084b1087ea603861682f151fc7a4202b656061c6263209c4f13193d0227e0bcd462325a0427e3302a5ea63ee2597c38c5d5c8674b72b01691f)))))
(br 84
(br 82
(k 6 8 0x2344a1e13804846b0ac341c11846ae06e9a88be1b35b291a6b395b0192b428031aca048c7012b3967)
(k 7 11 0x4a421b5103692720e485a421288212700a851a04a191f0090ceb48094781f2b012139e700392909a211868d846bea20a83e094490b44e62c2f1a4690d0705b7703e03c2461221e6ee2a36458051e34848d21a05712028f0b23f690936c6a3b904ac27690d070b669410d28d419d08c0239005dc8d16c1e24e825635802d3b63e4270b6c693848c018d415f65))
(br 182
(br 70
(br 195
(k 6 9 0x12af823271b22cca4208d7c1b29c9084bc273292c1b9703f1513293af84ed2e209425b34b311432603f44c042c95989161947832916b2f48b4b012717)
(k 7 10 0x2fb2815adb2a781b10acdf81702652bef615c5c7c1666456f60921010c412cc8d86203fc7c045c3b4045c841444c78244b9e862109597d956c2108426fc339652c94198b852be028f6b2198ae2484040c0c939dc270909cee352b004365f25b98715f0c4130117014855c13a581705213369))
(br 77
(k 7 12 0x1a4692b0a76c1ad940a423b0f30b44a068c80dbf348840d4b2f2144abf1dc261a0644c72d201a09a78c8957c42fe06826d352526a278137e16425a4590289e19692539c651309436ee1a1a41a96561282a04894a5a409358948f171a4ca321bb64e1a454964b9a44b25c30ec9646894328cb48aed8691512f7e250e5b615694b2b31)
(k 7 13 0xa6226723c022505012021c80fd4f008944cf42c8263305255123c2aada781a9cb84278602cb9e04c9425bfa104c534f5f8bebb1982730f8594721489a980c482e084764ebdbf10a76776507742a20ec3f400b2af8313b97130d0c432214d4624a468aedb130169)))
(br 189
(br 70
(k 7 10 0x16662025b3110f354225e961880a5e07d38ca158982719b4a588856573b170225e0be4417ab2959194e111184e352b291b02609aa46ca42b93b885d7c45958cc120d024133b958017b0fe0226ae32a34d613b4998b87f01002699d0304abf8b1fc36ca1a13ec334f9d5052f07e21a8d0b64ebe697121)
(k 7 12 0x259a4279a88a5c255f9d826099a614d13481b178c9a8c454311a49c85259a43ec32b48cc981b290b80a5e31730ca0d029099ed8d1651a2cbc270944d1650fe3621bf77042e2d23543521e706a362f9708a582d6901e6352125df897a27256045b4352106634ab938b8be0e4266a0baa76c84a4270d26adb210cc25272a425d5354b2f066963b319d))
(k 6 8 0xbc0cb689ce22f25c4a2b6d988a817310548b4ba59786a3bcfeee1e6361a84e3f81325a9351b5f29)))))))
(br 115
(br 98
(br 166
(br 96
(k 6 9 0x5e7b28c943e27b44a325021ed1d0149002f61f19d661257845c416848f67690808e81f112f051c45e1108e113505e220245a903)
(br 54
(k 7 12 0xfb8c021fcbd466a4b8114f0e82366e655a8c09d919dc65586774b3265180a09466a921f964a3188bc471647e23526a11d9c9928d4c6f123f28cfea95901030fd561f0483e0929808376304e03ceb2024d4092980a3e2800a4c48fc073f8f80200a4896646a809b87b0387c51bd9323e23a023b8c45e4aa63b82e1dcd1c77f966a81c2e4201cc41f1173d0905)
(br 78
(k 7 11 0x3008640147c4060285dec05245d1788e972c83a0af6121c4ba1d7b224fe5e2e898f8622f250428239b14069604866cc2c81814949c3500a4a02cf81d2135e500b84d9894176c65ca817982ca822057121415b)
(k 7 11 0x104a61aef926250040692108f8cd27532b03fa214c5e0a0362809b86582a38e4470d64f7c1f93c84320b9e938480225ecf7c2b0306e210104202e55923e29b21be68396349b7f94d5745381cc4039887664014245c09238068a048298d986a011ec3e2e13a14f6008180a111f310e9b85312828fc53ab2a47c093445a0280a980a4a3fe1296a3efe192f73))))
(br 134
(br 103
(k 6 8 0x5a9b0c8032d0c66a3230cac1d28b980a982201129632b2d0d402323e138e535015cc53964e567353445a3d05296309)
(k 8 11 0x4d81f551e8b502878b7434b4ed12a9229888292a02955baa78a0200aa42d66c55254fe71d4ab00a98aa4104aaa0ab54f1109459490fc24892c8fc1f504896055acc8dd3c477c0c068f4241501cd82203490b2a62c84455054f252703e5a2d69c9407364031b8a60e6b121bd39484a4e1ca759501d6a1e20f8880fba5a05cb42731a79ead83f3130bec6e15a141c2c9542206c5170e9480489733ce1103df0119))
(br 174
(k 7 10 0x3331a3831b9938cc4299819637347a90250d271c8aa2981894679c170023e005cc72a60b99818883f07e7404448fc040c3f23806aa009fc4a6b9d0d2ac5a2501a02255505c7c254f05210cc8910442998a4d42b5232051d)
(br 154
(k 6 10 0x9d33014d80e5a10429357f164d6498d6b63194ee8041c640525710a08d405fd244909c663986e094c948cce42553c9c20ce9985633049c9080803a79989209392d05)
(k 7 12 0x1d401948d8170046406520c804ddfc034725a2e14c042156cb427010d1909fa5919088b20a54c44b4670932997d94ac92818386e17004014f030ae32008ae338a174ea02060d85c010308a0bf83b407145c2c868c82d265522ef680ac8183833002ee0ff41e215264a405d4e6ec009321272168fe0206e200cb424a78397b09c35543e020f8415bb309170521)))))
(br 106
(br 154
(k 6 9 0x491d266249c8a37b0f94692499263bb194868c96833e10cfa4392b0664cc728e746e4e1aba44e172073520938c8681fe915c2a06f49387b5cc98070d27191cc272b39ad01)
(br 91
(k 6 10 0x18b9abd8c090240c17848cef8090f9e8ae17388010d2f02adba9b9988182f18b1831af93192f501e6e21a81e7265e66104bc070bae40c9298819252f73007b72f305c4ad12f5727)
(k 8 11 0x198ac391f59033421a99c98120c8682dd4d640c590d2515c25590645f2e111f2700f01ac848a60f024e4b42a96eb2064a0ac2af64c824030aa9834b40d2dd5a1481ac928c80cf785d465e1501272188183c0aa54c42f01ff5a03072519296706e0f4443c3f27b706f5e044a4ac16aa8227ae6720c564552503c95315c9e8c8fb182a0a8a46450ce80129110f1c8411713a6a274d43cc825e150221e0697948da4e8443c192f572787)))
(br 122
(br 104
(k 7 10 0x410a946370ac1d2701a5727417f0ba45ad115fc33a093b6946056dc044f0695a4a0127071910403abb581e649a0a282e949b2ae410701030824e2b0824e19c2514575e0195a5e2415d0f)
(br 90
(k 6 8 0x3141c0410834049c0d4c90113290309c270095c276d1d44ea314c041c4c647543875010739)
(k 7 12 0xf38503cc4c06c3a0f7303c32b79313290c501c98e4a6e40a44c6401c684c3c7320826064eba0980226a0e170e94898c83a0d5d61401128061283874644c9d5c730e61cc691c06e45d1b84e2080d8a022e1382e42d18c8eab80c80cd4a4351049d75b4048047413ec905743149c241d15827648728d745bb1b2c562384d4874d411eb5750e1d01290f95)))
(br 134
(k 6 8 0xfdc8520dc3c291b8c8e6e474d9082570f00daf410035aae323ae21b82437208b8222b044dc0c370dc4c077649c3763711915)
(k 8 11 0x24837ad12666291ac9c37039a868c83905027091749bf0145fe1c9de0503999a8191c8f81704b45b9398e3702409e5a98286e53ad0f0217f03868423715c6ee35a32158dc37ad0ac6e0a720871d4e371526a6386a4121ed0d33476a743c6bc0ea707215a0f6a748414cc040c9a832250377119630fb36405411981a068cc39380a3300549bf00e525a3b40a66022e09c261a0341c132b2d034563719daa5e0701191d15)))))
(br 155
(br 122
(k 7 11 0x898e0fdd8ac910f8487549991b01509450587cdc11483538e1c5929e1153ea48c2364936bafe338fd169b371547e034962db40c08ad83915b931cfe0b411700d1607e525d0300b38a7339280c2c11b2816a22da28bd870e47c471c85b9a988a1c8af11aaa28f802328f9f982a808f9e9580167195163d1f370f)
(br 134
(br 136
(k 7 11 0x3543ccc1f233716a060191833e381999d8633312a0a9b172d43e12845368a0798ed9c0c541e8e402a6e039b1299b3b18039b08895152c089b822968a24a6604844e414150241536111707a0ecb67b6a4a4907732379b07aa606e7ab6028a8d53c440c131586a035726d9a6e26d6c6a41330f0b)
(k 7 9 0xc8b1b878580bd90221682044ec0780c4c078f9c85bf9584600766ce661500a19b381805339a878588a16a0629879a85a38ce0456a1645a281822a9b983e561068c4767330f4b25))
(br 158
(k 7 10 0x1f25c035a929d83e29d3c3e1e07b83efe32914452a45e824e354f031b09c8a13c38062505e5d040186cbcd52c0aa9e17271b04c7232b18e28a561746c66128555999ea59236066a022e266179715)
(k 8 12 0x8a061a068aa45914340c674d83e0b8b22999280601cb83d4f07d4c01a787c3e49407c8f9b81322928a265197847245532a61c13cf4131c915541dae9048afe56371f1b01ad7a2a98aa3e0f83e82870bd14952c28d454c571981297880ccd6c292b82e66832e14ce439229981b1f129e95825b54c81f3923bf86751823561f7f2f29c390523e7a5665cc81540c3ee67206d4472472953051252f33a9350b0f))))
(br 160
(br 122
(br 179
(k 7 9 0xf83423bb1b1b8ea0242c3387fc394878520dd450b122384d92118c8683836371950e45c9024538932422e48c87513170d0715007754102e0f750b01e07aa241cece4174ea887f0781a09298385a380b753887107079798573f85054e22351455b)
(k 7 9 0x380985249a812228cad8121c5047f1b1c41c643416ce40e038dd0748ad878483e16c7c3c0907193d19206018242284ad879460b0ec3442d190b5242c4834d43a91c2c2385f688a0b855b072d))
(br 134
(k 6 8 0x2d40d1c075d824e42c0f034120e96004ec204e4042c0b0ec8e454b08a06191c8aac9585324df82a2d91c15390b018d)
(br 106
(k 5 8 0x9723897f420e0f0046cac07114bd42d601607012f35)
(br 102
(k 8 12 0x13c323a85241114bd40b751b5083224824191f1b5b2b0b6071a1e8561447d6c041fc7c0e06190d6b075174dc6b0d1306b0d0483a38825d650300404808351c5d65190922e90401751f2b124dc4f2c849c9a89eab07c040f8008f8d8397e16b6560ec0105ba91d6e341b04c8413176e432908edfc7d0e004b26e1b82484158f97e12360e1fe75da728365204c7c125fa9bad487f012f0b350f)
(k 7 9 0x190ba2937049c8a2bf1d4008294904e4ac23ad85b0a90404e6341442b390e56c7c3b1396c3405ac3d5f8e657012fc39012b0093d06c04a43a89821e54739c3775395d0537f012f350f)))))
(br 165
(br 80
(br 139
(k 6 10 0xdc0c7c8c04436fe05390b0994f1b1740db43701988362106e460c5652d8c1b91ae836279b95346338dc0a02161e25805013300372720214c858299c2137010f1d)
(k 8 11 0x1d02c3a96146021f0e155562640c99a34f0f10e0b0f0e80898421d06c9654858164206c0b0f755f1fd725381f47363a0272064746d0da3236046beba1521b91ef0eb5346161e4a0dc962eaf946161e1c60a166217e542a1b83d2c0f0b0154618d3998e80a88be0d86e620646c1ebe3e368034a46e157e1c330331e04ccc33570a04c64340987972720146ea7b933011d65))
(k 7 11 0x3e1c261881b1f258c40518867590f0b255100b9702c972c082b3be977b7e0752d0e17c5c4a26074acbe058323a058323a5663af8086d188186d1b1925510742b3258ebe1586f8e051d01391b41331002366381adacebe4680272158b92e323aca1091a074ce5cdc2b1b00a48acb683e620602c1b0e404058f1d2b03a66218d17bf15))
(k 7 10 0x8a0686a8a961092e1e160a68ab22c95816cb114cc9b0d973107d1e0753509452fd11d1a971d46297451f70679725e6cc41b3581c8434f406c8c9625988f8f60d9b0c426fc068261c1b16a7a0e464d851a95914c1488ea644f42c8b01c16b27106403b3998a903b38697a581dd99e819a385814c3e5448e6676ce1641c038b2764533674b3125))))))
(br 139
(br 110
(br 162
(br 87
(br 161
(k 6 8 0x2402095b4141f86dc3bd00adb6e021a072b705010889e44964b71f1f87d8da48469db88ee0d814ffc2f53b5d03)
(k 8 11 0x8d6e020ec1c461cdb929240282c3a028f2851e5b808f808c141c940d0fa6429d241a3b6e02aa2603a25221f112f60e8687c041d082463f1ea207c0c1a49b0c2312edc9c0ef58983b7a289945e87ab856fd63e02448fe1a3b8e801891443ec7e3c1b01a49f8eea101b622e58d683ba1911423fa2ae1808179aa78b2020686c221e82d8bc83a244b71c808292811911b00a16450ed889849b7118b23fa12709))
(br 177
(k 7 11 0x771d97211dbbc82977124cb6e0391938130b2cd76119560a49d5351b0b28b0700e7a361228a393d08df40d2d8390f52d83404e366d08982928ee27938925588a68ba162b49eab0b88956a13b8e89b48ba24a849c5d791dc1b3b8220541792315a171102c9a0705036ee051d13b1)
(br 195
(k 7 12 0x1143a2634c8c4ddeb186d17828744cbd34c8c275eb18160f8ec8a17b8e808987e9297a650e5274d9e84a54a446db41579ca416eec62323c05012ec23a90e8d8d35ea28ee3a4a266a28544929b268771d13691444e2889af246118ec0123c3601771d13b1)
(br 96
(k 6 9 0x37163484c65098f8083e1d8f09ada231343a264a479629a22922f2709e4eeca26b1802263e063289b8f1346d8c08dd85c011d1349)
(k 8 11 0x46a68280805110ca468982808f81f6b109a1305011940113488da49160580aba0208c6913011f0c62e9184c1494170d8165d014901341072c7ca6a02d8cca06d2475dc492d8bdb146bd8778f1283692c6655d99930fe0f8b8fe0e02134b11319469131f012c63c11a68daa20aa1f0155dd89928280e58a6a3c174e826fe3e2c5345958c7cc8182e8f11a766505c4d050e89808054d034957)))))
(br 127
(br 178
(k 7 11 0x981f2191bf8914910c7de449125fc138862796468921da189bfa9b98262f13493325d026ee520a504ba0f90c9b96472602314898fbf89af2562ea1413cb08c233515bc8490a1a86a52158a8986984e447c274303c1c8c340100d345105463296589a4849018f8069a1d1133)
(k 7 9 0x4407d3866223e46838054d2342692070029201a1b69c6c509879d8112705e9cda1e70c4e632b0262221b680f8290c44be5c089b40e9a039b42f039b6ec8353438d150242b0680826c13ba191a46bb83f9ad38988817092340553898091e1f11491d))
(br 172
(br 97
(k 7 10 0x1f4500e571708cc4ec732b85e3e014bc9401f217cd052f290b2ecdb0383d2b053104a864b829220f959819780580a99240f54c14923e18848b8a846c701c54331db1c1f15170063e5e0047cbb4d05c2ca46c0554c043e538fc71a78f8ff1e920055a3e20866570ad48027f53a713a3e2ef8c7f5325ab431d)
(k 7 10 0xe62f0ee5e163b824770b1c4ec3e407134c6522485ea903912ec5e16361447c1e4147c4d031b1449a2689a469e2761447c311792858ee7928855ad25134a23e3a0f4e13351006c3ec7edd34030979152b))
(br 177
(k 7 13 0x2a0f4d582730b00b29d50798924da70f41c6c17178d52f198546d140f0f492372e01454428b8780e7d2645c7d151b3b274557b1ab3ae6a1608c10087838c5eeceee0e02e080a03b559c050be553333a024a1a01436a7ab03a1801050da9ccd0da9c5d24740bd4141e7617858451d9384d038280ea9971300e7ee0190c152ba9791b23)
(k 7 12 0x57121586928a6254309a562a1124a4e09624250d510b02bbb25628a68669944346c2f3140e81bc6892ab847c3c042b55804690d4d0ec3a3ddd8361586d141b3b0e8698e035963f22a228ec0d4d0c0d86976055b54d0c1b9710c1503d4aa86fa760d82a39a844676fa0a07e41fa226664c355a2c436844c94c14534cc481f9eb0d011d2513)))))
(br 115
(br 162
(br 177
(k 7 11 0x591703c34330033b2a0a165240a2a4398c54ab6e45c938b8ad170790e63030759004a31645d24744d31a3a5803fe8c02ab059d034bd1c88eb655a549c145c255645c010d1648f8a2555d5eab04d2a2e0ff8382878582e82ce95a1e1c9f4ad0f6383)
(k 8 13 0xda0269e06220d01d150142c4c5ea682a15a582d443f2c443a5f5aa97a2df9c8e7e564e0a81d0f0b130d1342b58a880e99dc8062a0143c2c4c7c0401a780b9d4186cd81f2b00097b8f899443304ce5542399a68283e89e58667d002aa4f7a1a4a4389ec64a82d4487003555906c3403154dd3d8c03a0bb701552789e7e564e0d83e4a4f827392b0109f8d1398d3c0d341c8cee4008287454029c8050117044011d0f0b1349))
(br 112
(k 6 9 0x2884c447206938ab681143068940d090145c848ba480b1582404110142524e47400a175e15530689a2901a0e2afa248130b9301513012b39a5)
(br 172
(k 7 11 0x7b189c2c0f01ab821b68a81f0bc0c2e834a1d0142882978599831150e93a188b83c0f050b09009b91d2e69409288664e2a00a4a4e165607482ae0069b4a078e4663b720e80c5401664e403e09290245414c45c0105c2421825cc4305c26bc4305c24a5ecab25014293d1f0f0b13)
(k 7 12 0xa2198889218531d250f87858020f7540205271b77acb4711c472f4b0974102eb29723b1a583ddf32d1c05c14f49c2cc40705a74ad02731a3828587c180c6cd24238582ce80a2e2482f05ca7bc34470bd997a792f5968e0a1e3a07a7b29170a4ef2e0a72d1c1509c720165ccb470f0b310e402dc998170282e67722ad0c559ef3414290d0b0f1d1309))))
(br 155
(k 8 13 0x2a82414bb0bb244405889883f3381a6c0bc388b68762304c2c3c3184c4418ea727432487c8d940288c1a2799d284800c9c364443866034fa511086078f91b289108d3c057d0145e2e1181d2849a8d81f0f022920096e86a62487c27a4d389aa8a76d12594a51886c44fc018284462007220b80d3e946c24ac0162f3621815170b113119417116d0ec09bd85843174dc1f1b23650f97)
(br 160
(br 162
(br 143
(k 6 10 0x340c4543837068b838ba3ca1c891f8385b511f03055070d0f2300d8f17078580802d549c0b85898084f370349)
(k 7 14 0x25cc8466e06921249c0423028c9a90302c3c54b240c3191878ed4b7d07090ae288fc8c3f0b0102e01c3404fc09fde062787c881e05010508d6652c46fa1f93c0c3cf193c3c1c2564ac3726cd31f0109e06046269e0292119663e34230787f0f1f0462b911f41e3cb901a1e16246a43f60044c7c0289a791a484fb91f41c518f8c90307a7806e48783919564f0b091b))
(k 8 12 0x4307c6cd6940d8531301a1d2962620b27f0ff4aa6860646154551f0b0553703068b11301762a2f62a9447c8cd314c4d0c3c1c34d0c923624801a69d854ac11892f276158d3101f4d1b06ec17d09ad3230343a56501c27da818fa1e644794f0a64e27bc8381d28960b0f00f660fada887b9119f42303a508c960b0f3504fb91e48c07126e5f45a8f29e46074a2a41f91279920e460be54d5230b0f1b09))
(br 165
(br 80
(br 162
(k 8 11 0xda661b47d05298708e66ae0749c091d586567202b24471c38672131d33b901701c3dc8870dd35f414876d1500d760da06b2368dbe81fb591706c1e3a965185c4d8570214899cbf81317135023a904b72913390502e125487401048b89878581b4d21c9c54d19760fe4889765d649b801bb6482ce827898fd82ca956a8d743c04d48ef29c909cad4e9fc4c9d02848b24f375d0323)
(k 8 11 0x5cfa360a81825051f46e941f4143923a505476db4e0d84d1b00c55b4010dc9a060546e2686621c83c1ec044ccc75940b85801bfd481b0fb4edd83923c921c5e940dccdfc1e0f8b8e8171304d27819b91813170b311110e1e4e53c6c87c90134f1b0a94f1b0323164f643be85987171f40c1402ce81b05171d0267d050134f370304c3a2e6206c8c960b8e9222c84c5c177b0b0f09))
(br 90
(k 7 10 0x2b7946a69222b270741d6511ab1370769c6d1b213300a0de3594c54a1b04a0a014069c268ac8c6c85f4090130521b107431110da6e431a0759405210627e220e8423386c74146212562e0260a561125d1a4b8480a171b889882b656d06f6213cde34648998c6d0bc38054f4d2b2103)
(k 8 11 0x588d0625c4b2b6d9120c21989d8130b878582f4a1d110ae5e9992a34811384ec40d80cfcac8421834f6069ecfca62980310939f80b21bd592b01e266702e430f62121d8cd064b04e864608d3d1e65041330113613331ba78035703a26671e431a1890626988480baca08220104c183e0d8057b034d2321b104c82570e29509310c61e0069ac61fb2090a58130250d04528842574588187563394d232b79)))
(br 175
(br 90
(k 7 11 0x7e276981053e77538d4d13b4d940538d376531024ca2344a0b4f4a328246c8d08c941df404823250705eee1311a529ca61284b2309a9838133515a5c24791e84c44c4b31591a1b650943515a34054689a98384a19c6813532b116d03)
(k 7 10 0x106178274b1db6c8813250474a0b2a60d254b0301ee02a98987838033b9fb4c02d4c3ca5031311023ab0f0461e6a0a7221e258c54a06560260efa0057b0756d28181d0a52e540ea595216260221ee26d3230f2509))
(k 7 11 0x362992c8b681b9192c3c0d097320d891440aa94144d4c09ab8343dc941c230c4ec57158cc622a03dc95374a222c6250e51c5a6c891fa2d361a0ba8c28d887e56023e420d8760e3186a8a965685c3f0707e966a488d90e7909d89086705118e3351283d28265915ac407253109)))))))
(br 143
(br 115
(br 97
(br 177
(br 180
(k 5 8 0x5442de274222cc5c14844bae8789d02844f4c42c115f)
(k 8 11 0x220560cdc08a0cfc84360b805564f0f01e155f01c1e216f04229952e8560eb4058780e420bf4fcb4550e86f21039f80966551bc161d1f102eaa37bbb0486ac03c19bc5515484831d484e4de0b81c7a1e161c9bcc11bddd5475ec142d89c1e161d0fa6f5501662830ed78f880f5f064de1487859de2f0a55475ec03cf57c33378ec280e7d0143a2e19150df3a37829421bdaddc6fc11d07e321995abb3a0f83210d))
(br 195
(k 8 14 0x1d00e86f3e247e1e4d0079485a382b061ec370521565f7bde7c48e8c839060361ee0a42b460702b96379e323ad620c54038ce052f00407dd0f290b0de9d029480a2a19ef60e01890f6470705c5e94ce80aa8e9681e01e7a47070196924174dd9c65a38399618d746a57471d195f03f2a8380cb49a4909dcf6b04741e78380fcf1d8901cfc4e938ccdeaa0202d1c07830360d724023789cf1d1921)
(br 165
(k 6 7 0xb8050b2d0170f09e6e6216220889ee61b0030611375f0235620d3c059b81554041743934114f3f21)
(br 213
(k 7 9 0x6380c0e88b5d58af0a839686e418a80601888035d0f5f05c070f0441e0a17805070f05ee63345d5c440c2c378deae1511028e809560720c075f1ec74418386e3a2b5a044c4075f0319)
(k 7 13 0x1d11016bb052d07417c3d9c1083cbdc41cc8dd779e0e0cd26cf991b8ec4822211bc6e3a1f4deae37051f4df8aaa0203b5b762a9b8044a41618c173e05e5a3abcc821c5bb20c3a03819be781d99316ec6e1b8758aab7a0de0c4183af897088ce6e06161d9319)))))
(br 122
(br 177
(k 7 9 0x10e4d7902c1b02a9e6eaa087bc4d370542d649c03faea2a720798d730a0381a1e01888aa07aca49380f5901eb2925c88deb981e2c8392407078682e0781cb201c7dc7eb40f02eb29d210d273d)
(k 7 10 0xb42d08f58255ed8c645a05917ad1c490881b610340d1d34058c81f193d00c3e221c857712eca914390b01510449a4498a7e02088a61f1900f10d21010045d208d8dd25541b0896e3d1560dcf47190fcaa03164aa3600359cf2af788a4b18320184eaa8690808061f116b27))
(br 112
(k 7 10 0x495c090c9481272498056b0d0111705092b9382cc249ebcae1395dc42705903a90d40a2e12521e2e4008b8455c9c112bc52121e960b4020a0aa024e1a09cef0f0d02e5213859420f1b905091d)
(br 92
(br 177
(k 7 10 0x142a0e8b2110e8060a2a620421539750842aba0aa1415758d0f5664f0602a2941790558c2b566520a8febc8b356948558cc4ad0a48407178a93a58612f0782d5d4c40c2e8796c0aba974e41634358167c82751980bbf7a0c40caf1dca504e5150061e2ac14c40d2f73270b)
(k 7 11 0x4b1842c038c87c844b18453df0b2d0964745062c2c63a86618cbd851c2fac0cb184b0bc2d8cfc1505e3e961785875540d01aaa0205a49082f0b01a5e96068223f06d64e18811630641386808ea58270358c641cbadbfd217938080de907a1129632d0b5103e0d1d0c20311310e46603214d))
(k 7 11 0x7a163f144511f1441f3f0d1906422831647e550b490e40d034d15a170ee53329601554413f2c85949068b2060385c16642c2e878e60c24151ec0327e4e1a016ac270d09210b00d291d23a58ab0447c1a4e0684c18a2028f86623938693a110e44e0a121351d2c010f8340d088050b015103534274bc340a123a1982c3346848229a198742a0b2783af6b)))))
(br 125
(br 110
(k 6 9 0x214e220544451c848e96807571c80b0d51211e4fa04a281272458223e0e8544202229989f408085e5a210890193110b512b)
(br 106
(k 7 10 0xa6d6090fc3e8386824b48b168243f008123fb315e8e1ad65e0de048b00e395f0e079408086a88810d3f2d10aad3f2162c243c2701e073b238683d02cfd245501370bc3f010043d5c2288e45632703402a2662d8bd5a6b0921)
(k 7 10 0xaa2e027a4e15cec66478aa024e8e05c8b1e2258a05170f49f890301510050f80a8824e449009147214a1c0d00908b51c069682dcf4085a910313e41552101510067e27964e4243c110fc0ae242d44843d88c5817a980835ac079f4fc7d0342d44b403cfa7e8a0b9f5ac1539091d)))
(br 165
(br 97
(br 193
(k 6 9 0x1e12378846c0f0457c813248c840c088846c210b9c61e1210814319738c440e7d3c5f168361228c243619210d022de0aebecec60560c4203cd57d745f01ebe6a158785)
(k 7 11 0x1cc0b570575f871cc1b190343c2cd43995c2c0b1890a4280c4636128343d7c572680d2903d5c2c84d40d814ce4a010be2193198dd3c4f128be1b9080aa81b4f132bb1b254d3989099678d80c0be7c78060daa81ef1eb69e0846c488846d541b05c3c24343d848121b0a1bc6c51d48a35f5d0f253d))
(k 7 11 0x8405544889921551b4d011f7bc8d863790f0171f11e7bd6c8417c2f0e0b0f02f0e420212084211106e9142bc8da789417cd6145612805549e244f0b49ef2488362108cf8b41b108b4fe042b0844f0f88aa9390e4397e80a1703d9c0f870d093d07b5f16884345f0581657878503f6078fc2cd604008d5549c0d08c03b90dc36be31354d47))
(br 160
(br 121
(br 195
(k 7 12 0x1e0de0a0593e964fb7c583306260a85e6e459582f6107aa86c8c1c11d2c0711b797b581aa0c546f0b3100e030b0f2d1064711c641c3638823e494ca82c3a839187af91e0fcaa6f070de7a065a16cf40f378385d6f0b09e1c045181e0ca1471921)
(br 179
(k 7 10 0x3c05c7cbdac0a95e162e02dec3cb409b7836464b1840619dec3c236f14cf6308f91202a981d08584f6108a62562a0e016f61e08e6a15892d8ae15a0915e41d7c48b742eccc483815c48385bcf557b2845e05844958191ba84ec8954f455455b1f21)
(k 7 9 0x1c4842830f58f05b86a1dd11e8b072f8bb8b309131e5a9e22c33d541c5a7ec20845b5f8130cf25b23084d62da11f043ba169acbe1f9087d85b6b0df742d0846cff3c312f85f06210f58f45)))
(br 97
(br 195
(k 8 13 0x11607e41c427e01e2c21015509a10808de5a7e05c1e2c0767935ac3d40396906320c80719cf6b0197b1b83c5ee801cfc6f5501211543c1543c040843cdeaa0e032d3d0fd1bc1901e2f740718602aa8b3d850aa421f41c5a1ea1343d5ac1081707e799eaa0e0205c040602f9eaa0e5a7ab6274fc5f37b5803909186b5b0b03d7dd403be83c108160e7e33065c816ae3f1f4039f9543cd51c33c1c64070f05e17076f8b9f)
(k 7 11 0x4585ab616912550b68157499f8c837070dd7e2e1422e7c01cde2516723381dce0dc1f0f773c2646f133e1beeaa8085b0c9e9bad68b268dd07043ba014ff04245a11aa7b075b0f53f3ac832f803072790c9c4802109bf749e278dd2120c8ebe0e0fc4f3d5b1f55701cdf3e3c5b0328f3d11e5ed6003072f8f01cb4fd1405cb53d0e13e8e054195624033f070153))
(br 161
(k 5 8 0x7d070e4c41c91cc41fa28e48e00d1c341cb41148c6e475f1b)
(br 193
(br 109
(k 7 11 0x1e197bc330c29d62fc08c3868a298533083e7884042152c4fb1918385a2a4a41dd6810b0d02cd60ee0c164b0720e1c05f590d080712d85144c83896c20213e7610a048ceb630720c425f870d79)
(k 8 12 0x21154560e0fa1a0e0781c2e0407634b17c420581b025b060349e1c14ce71f0139c349c06a582f1f016c20f0702d63581b07232f8b20ac362c0d008f8178f9160e1ac696319760c0362d2c421c4050abe078860e1de4184b47c09722c39e0b5853c072f884d63efd6001532fd02591e7b08c23eaa0e2114c2f5d9847dac9c2d1bb320e086ec6e3e2f9ac5aa617922be6b01e07832d618145))
(k 6 12 0x8b3d23916476303e8a00816d2c2096d2f9c840434f4008341c428eaa2ad843d1f07c041e88fce022f0d6b27)))))
(br 110
(br 195
(br 97
(br 154
(k 7 10 0x13d8392c5902213f00e5e00e7f025a02f7d52ac5839281b448ad354e9fc99087a9860020f172640983267e220b6c038c89477219324e043f48185e300710c4954040105c2455094042507865ec1e2c150cf5f10fd81224369d216b0bc3215428840fd813f9f)
(k 7 10 0x3716498a5ce0949cf56c10a0d2e12c5c9cf84217c2e1b970962ca43f45501774173d8062c090b44aaa8b3dcb0579f2dc9805c24f56c9c17bb854352301c2e22c1cbdcc3f42c1fa2c1c3f214d))
(k 8 13 0xec0040a073f2d10c084a090aa8283212727c3bf393826bef38163e92c747d4d9f816b06c07079357c25c1cb4427a17823273e8397410a7c249f811d0fa0e038842535ade413e0fd810b0740f425a0b6ba7a425080f039d814811d9f01cf41b27d42772f6b2847a77212b1c57c13e37caba0d801d7cc157484274085bb80e0f574845d1b3b0ec2dd741d7c095741c6c3b1c4075d0521412351))
(br 190
(br 97
(k 7 11 0x16d0a5a42c584233d13261610843323a020393440968e884072683cc0968e83b8ec983aae433202c811d2d08ddc78550f5076247d00f16891d990aa1eacf09a4267a4c1e26ec94478881785888085e0e8392a987e270427e3d1f7015c3450ec28ce1683842109f8e8081d8b2509)
(k 7 9 0x358b402d44855ca60f574453cbe8f272123e9e41b06df5143ca68c320bc849c8360bc2d4c1b002254121bb51231f404bca05142509534114f70cb679093901e25b25358449287cf4b40b178891e38c7c04910f88239892521512b))
(br 97
(k 6 8 0x192823b9722414afa0889160db2462229a11844239305326ee0962c760b87e5e22e616198fa2757499163d024ff0c189e85e67d23cbcfd6c930fc671fa9ab82e7d09a145)
(k 7 12 0xfa038073b7d791ac110489c0d888641b6104c08bcfc3b0f2813f5f7d450226b45a68590717c3c111e8d87a592108c235f13a673d3b79093905e162103f454d4893c6c3c9180dae91a2af82393143220b5730c16c27622c233b4122c76ba338225e161f96c8167452b51))))
(k 7 10 0x11c3396a887f07a4a01a9298700e1a38dec223d2519c044c164a4f43d359387e8e229c6050f5ac3407dd4f51202a238d223f01e24040283868990922024f4ec16024f40f4ecad44058ecac4c1c04eea7a1207a3e1e95809ca1e9d81f3d750d51004c91d80eea1a2642463c87e8a470940b110068f9e9d9be670ce767a165aa223c1a1f8231267010b1331))))))
(br 136
(br 125
(br 110
(k 7 11 0x114ec290b0c45e34b18097145058a8408283f112f1510262160e5cc1485425a6ee811d045114f5cc1c428b95c3cad2041c74ecb40a808ee1107404bdac1781ccc710bc52044bf64cc6c1b429c4ec0b88822da076e2ce3603e09451dd0c44bc542d03c5e020a83b0985491d65)
(br 106
(k 7 12 0x1705c598b838161eda87a0e06621680a9bcd9242908ae7660e8a81cb403f5a2ee615113110cc22750c2439308ccb4be54169848601984861a0e8097b580e579c42eda2b95e1539308da36b082a5701272f87)
(k 8 11 0x5c710ee121dad422c2ca1c40d2f61876d0744a968619f650ac0661111515a290f0f4b52d054440cec0f082452d05ee6ca2a125940108b423d172847a0e5a7666622490c068a45c1dc24e414b430b4876610186e778b94861170f4ac5444390cc72a208e510533011350aa89cca8823526c7a06765a6223862389986eb31594889661d006eaae0252469110094c380a09018050145ca40557010886a0f8281169b33f2d0f0b)))
(br 115
(br 122
(br 89
(k 7 14 0xb105740f1b8c203928c72b308dd0c27c28daad250184f781290c025605b0d381e6d091f10d409569e8419504a4d186a5d058da821a520eacc1283a0849a31b84a0e6a0643d25076f1c4110703571bc00c19b84143949c4bada2a04ca425410190795d91764c21886149283b18570a89ae832433a8da3d1387350361719219740f63c38740303c13190d070173)
(br 97
(k 7 14 0xde6a950731cc83467ea01950a3736320841070eb783bd4636720f730b407e380dbc381e166a523a874060041c3adeae21ca4ea2a0d416010300e6a0f41c2c0d99db4830701190da14ca9a82c83010f5d)
(k 8 11 0x318f8c83215878bd65614301a0e5a1680d01218787f058894638bf8050d87ac670b4c61686821b19bbd8c8430f21a02377b0f2f421de9a805be6c0a9757d41501e02bae60741e9200d292ebd9ab6de86e0f16db439379e835852e8bab61cbab9bc85d4a97f80e0207b290f95350060e1a8785a38487b1900b3f02c7c4432c203946926d25168158501e07291bb88060440c1c290f0b0151)))
(br 97
(k 7 12 0x10055c013504e4a16804a5dc75bc0482b87010530e5d196d0de0c37310634e6d91445bc54045dca50601c64264141c945a3a0641702808b5193d090e4de1901968024545c141325215174104f991bd780f775150505aaf6a0622620e86e0f131224010532d5e0331570d45e2ba03a0a2f1af2e802114111cd41d77290f0b)
(br 127
(k 5 7 0x18af44f98c6848876d271506636150742a0e83143158d090bc3a15276f)
(br 112
(k 6 8 0x1385119145842f0493b6805492cc3a5704f6e521e160be8c1605cae156d184025ef2055b40100c4443092f274b)
(br 92
(k 7 10 0x1b4622a0c8c6c29b05ee615274b02e1e05c29373505c54291b8298859664b02e0c014a42c2a6202c3c5f361889230988221e16a25a00a630605e3998b184e8252178822db198d7a58af14a082d8a4dcc4470f35092471d0e4c437d1dec3c142c0b0023af23983098858023b3f1a0c5843119630c45e6d271509)
(k 6 11 0x1052c3adb85816a20c4546d104c4432f4b2d42cfc4b378af4b05854c40a8023ade0390155184fd42621ddec3c2d44b4150742ade1c5e48e2bd1d8c4e960b09))))))
(br 155
(br 127
(k 7 10 0x48cec219cdc65c40d8dc641b87061091b430ba2622826ba6e03e4fe06361e462182e1e0464e133ff19c265202ace1e63393b88db786a9983e43233700c3d333788cec1909cf4e6810328a43231531061872188857710878e19c65b45443233710471002322ada10d048a0cae918411a919c5bc6cbd4a9c428a08031b5d23035231f130f5f)
(br 121
(k 7 11 0x6415616d036462b85879b24884cec31150fd8c20d91a0e1c831bc1b8b9a8780523037409aa7899885888308ad180c150442c5c198a9760d08ccc2c14019d8258b26c0c2c3cb4010c91e2202d84ad0d008417104c09a791ae818790a4508c2c3f0544622c618444920111aa81937dd8461a261beec012486c88d803c8d753c3d8cb38e21aca8fd87f350b375f)
(k 6 8 0x570a6061c570226a52266385d2c114381e2706013c71141136ae0cc19b832da238f25ea38de6c0694835299505916375d130f5f)))
(br 110
(br 127
(br 154
(k 6 10 0x1896813138684e86ee04ebcb384968bc13a9a18a24293a04c35b898680886a70241436026ae150515c2a29a70149)
(k 7 12 0x17836922493c1124c287f188be4eb60cc5cbe148d80a08f8360b4ec08ce28202be061181b3306c8de502118bc324e1301b792319a1419270ec1b0113cb0d0701f2f1b0c40f88978a8088db88233b0a98859888a97818073101c2e320b878e23608c6c2a5e1a8a188272f1509ce2be0a84e52082f2772909c5413ad91b8841232f1b43))
(k 7 10 0xd6228884936af88a0285888460b0e8565719818be1d01646f61a0e4a0940e8c9486836018321a16460282c442f05e1a3ad60a44c461c4351415c4c34757c040022e3e1e04c14151d8b98811118a9785f0b808c41c0461a0e0988c14c42ca10cc040b5093e7084e04043413491d2d))
(br 165
(k 7 11 0x452c07898584d87a381e260686e060f795f02c6d150021f221888813c546d84064546cad51879283a370525d488a8d8ad0d09eba35910f015f00a999881474b544019d8638086e6a3a6610cdc011a8d91823046821e1a06c6e320301282130f0101f0a3686ead0f9501e26073a63686466abe0071c461b0647433b086701196d04c861d311565)
(k 6 9 0xb47c1b808941c0ea412351710b1ad3696088233b19c54330b2d3103357e9a582c18b08640db0e18da368c5e418c285e6d4f8d0908c676d271543))))))
(br 115
(br 127
(br 90
(k 7 10 0xb48d4318c8d436104f87fb8bcaf43093efa6e39a7f6c6127dbc30cfbea1c68487d045bcc2f213e121e5cc0f19f377d00fea1cff48433f79618d4d10c7a73044121921e09387a0be412578af83a7437d0ac5a8e9b966a71daa7d9374319c113)
(k 7 12 0x26540f87a0eaede099c4851f426852ec18864d3d8263e2ec280e540371d93709a1301064441310c6091d8c649c6101a6ca95e4100c2381a68224eaee34a06efa27af03dcc135d04f0a16e4e2b4dc0afb5e2782086262084878260b83424665457be8644ee20490894c29a892ba04d2413c2886ab1311576f1d))
(br 97
(br 167
(k 7 13 0x378ae95a530414a0ca9bc746f0a5cd08ab818a60450411351905553110308e32b75e37403a53fb08e6a23e6a0c170280dd47fc14e17cd3529c2e821d66415ec35028f82e050311290b30406a281a3a29888b88a05088183a0ea4907420241705f41d20cf41dc1086490fdd94e1753111915)
(br 177
(k 7 12 0x950c72a05831bc5f640501f2a6f431d0df96669d40c0e4172ccd3a81ae88e078051103431bd8a3d8289de7088180837953a86a8e832546e0a0b889e9487a074046443314016e829e9a2321e81eeb51103df0f56c43064f49ebc2c00c5517054180a3a025080a1d7d0530f7050881a180a0b8883719833d15)
(k 8 11 0x47419063e15e54de0781e197b0f88e33aa8140c2c1541a539f191501074ea4191c7d5760741e1683370de3a065ec061601864543495378238c8521ef6030b284554d0c1ba1827af8315e5421abb785aba8188205c3e820281ba87a7514a171b81e69a949be07c3c9919410861f0f050565aab89c0529cd0feae14926643d534103af0b05ba995809da410300e43248863f7607cf4297247d4e86a624b44834337191511)))
(br 92
(br 177
(br 90
(k 6 8 0x7503308011927ce483618d1be3239ceaaa8361bd0143a0b874ff54e104441247f5860c3a1fef20bceae6c127)
(br 98
(k 7 10 0xb60d4a6f44e15c1e201504a6f405273d32d7a2dab8b75e0070c05633140a41bd299f03cdf59002b6395503c2e5a8188835750063182aa9c825558280501ac80efc6802f2cf80a827500386e91aefde8cd05d54920b9e8293b980ad91a86402b98d4321aabce65703df1ccd9af2747)
(k 7 10 0x4187984dd2a99c66b421878281fe05030b8ae0b80f83b3731a8862541028e88207f9658c2711d8c94371cc74791e57a1fe82355b39a16603553f56c87fb1948bd41047033f50068fb2c635af4b)))
(br 167
(k 7 10 0x2cc529611ca42c0d1912c2a20c2ef584bd06406bd530021d076bc3c47191148e061b360454cc2248c74b058891c0d3407216f60ca48e9030c81173391f2b01d290f0c868453f03e030b116151)
(k 8 11 0xa9c22d8fe84e824504a0631c0d0d8d2c1c9a91a275b01d4e5a8181e07c81829a22ec6160c85c431d1046a161446454a50822e34736d42c0d5c9b051350b1902f4407b818649a0649ec64e866e0a5035343032863e4c816064a05503028580a881602d540b1f01064a527433f03e2539073014a43e56a1600a581a6958630305d0441af06ac6457309c1f1fb1875209f99e5069a2a0fc2e021f85eb751350b61)))
(br 172
(k 7 12 0xe21076c1cb1807250f9380647c9edc07893a799a8032dc7c9ee5cc5e84934a35e963a9041449eb6aea0602e0a1fc140dd4a4c300544029bd3d45113a798ea4110414a47c0480b1201665549ca24a048527e3a85e824e3aa881b9806df37c249a05e9675036fa8801b9ba8522f4127af0b1345ba6825e460a08f4e10eaab6e324e0d41d734b5115)
(k 6 9 0x2cc70fa291c05ba8aa30556f415791d12d1c240b0fef46f790140692c123a681da1285bc963a83a1cbacfa84e91f8640139730b51)))))
(br 127
(br 101
(k 7 12 0x748766a0986e9a4334c82954094e6a3a020869e1180d28460267de50a2b88c04ef1426853c3158380806efa0a9a098e80a481bbe8e4c29a0e8484627e0d84fbd21dc2827d4ce4c21867df534e9d30f6320ca983f44c050c54431e4860e89a090a69a3e84a18acfa782a118f492433b8504c0e2e8ba2e760269b8603ed93e862a07885486491d016f)
(br 87
(br 90
(k 6 10 0x9a1ce189a3384f5f79f2d84bc9d20d2708c221924a887302099c26704606228c899d8860998c6492fa092e6c13341a7)
(k 7 11 0x3a7e51074241d01134235284e280267cedc4399d998f9811a78a04ec248447d023ade21874198e8682388ab974b99d998f98119f50e95b230695040f99c648677a20cc742303604edbe9c19a48260788fa05bc10f148e945707ccdee223d9134134310c4349629486f62a1e38e6698412913c11bd8a463e08dbe0449218dea2124cc5b2291aa89e014d033b7f))
(k 7 12 0x1044c3b49c13bd4a3cb84263a528755c008ea08c609099443d1344dcb471f3087661d493b331967646098ec1690c04134921426223ade043c1191311481393044df4608f4b4320ea48ce13433b150932a4fa0454408ab79c2c505451139de582aa55d23052f20f992534168f98b60080fa5254415273359)))
(br 125
(k 8 11 0x2d8470baf28454c7018030b17024471ca683b98c747288a28a1c91d6ccc6f07ae616728fae60b9963fb363a399d393e450b6966e16d2d8439114b6814b1848aa25a004e40580a384829cd1e83d08ae1e5330b2d0f40788edcae644a6c7a5222721d8723315c524299f28e676168f4f2a18d1c024a42c551e8a91c150047a16a222044e44726b4d0c332382afa7e1f9e88a09238020540424e43951592d2b)
(br 87
(k 7 11 0x94068087646de03202818ea4602178a0f42c2581b787a0142c9524443d0340e86c4b787e3d4907c05d9c0c810d6f0641701f4a4ac83b05c48b207d427a0a338ce154ec14f4340341c698e4f414ec3b12de00c7a7d0549252d)
(k 7 11 0x2349110461a199841a0601a49687ad1005a2262d5ca16059d9182a199d91e162044c46de1ec261667d1032331e8588c23e247af676088744d24b69c05e889a00ed41cb9835533d050b07a764b00a1607c9db7839180e0cced9c3982816059e86a84058291b789e0067a76ce146776a45a8c3c3d050bd10067d05492d25))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x1030000100000000000000000000000000000000, 0x249609e49240200000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3.result

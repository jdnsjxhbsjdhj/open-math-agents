import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 23387 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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
def choices : Nat := 0x86404182089858260900aac350488bf858187f8640ef80d850f6248583e041d7cc203d0511c0dfaee71111ec287a41c2e26128c82a2a7a8b9f8e37bbc04ee57907ca430769547431743bc5a461c215f4f311319f6e11b34442e975b69acdc2b13890d81cb7868db58904522f3b9650ce015b3078ea78901cc42680f510a95e924763773b207cb51a8cce84c2a32dc8af3e93d9a3f6a2e5be78289b9429e53a3c96c15031cecd74db49b2455b9c54aad3a98cf2c25c274b0d36eb396043651e8c066399296c505a248b65a32974d45c26a8ce0c44c2f8a6d531268bc5f59aed8a7253324c847602c97857349b59eba30afd5cc3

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
theorem closed0 : ClosedState 279 (0x32000140000000000000000000000000000000, 0x9249789e00000000000000000000000000000000) :=
  (br 171
(br 123
(br 146
(br 112
(k 7 11 0xbb7f9a9ec0fb8c89db4708c82e267a01a8b8fb8c82fda271fd2d6307a3f35104524439490f120b35027ae09888b4f64a2898c07c393b6818ae252dc06da3a8bfcd65737e82895abeb8516b0d3d53)
(br 109
(k 7 10 0x642127889595a469f82a13eb5440b57115b033112b0222aad053571915c440ba798554f94fbad515b771b40a298a2d6468a8c86d1513d444427a897c0166cf54c1527c82abe0584f1a9edb5ab200b516b4503d02d48d632a2016a43211572b0059b3d1ad569e07f7145f4f15595d)
(k 7 11 0xfe5b456944bb29777504d928452415019fcbe800d44bdc129ec7aa2135a234f50e52eeb20056fc5cff24289fc8a22a524d87aa35aee13c647f21503e64f2f713c241ea7cdcd6ae8789b064ac4410626b4438189b41d911087415129750fc159f9dc0f4ad748100cadb42c640b4ac2c0193c2db45b77ad0f57)))
(br 174
(br 157
(k 7 11 0x15c3607fb387938248cb0d8c06af8fa824e21c3641270bad1562e251c632d999d0d4c33df4ce1fe8646c049c00a1cce4e160728b820bb5f3c10524642567e1b181a0fed3dd9e19fc73b8667a4be83667c3a293c4888c1a76788a5b39022922d81a9ff862ac3266c3656316686a6277f)
(br 152
(k 6 10 0x1a0a2e4120a4a046ac21928175b0eca6acde0a5a058143f87a903ae7652832fe050d04d0f449d17c9d171670a1557c42439dd7a52742fce8b8283fadb131f)
(br 117
(k 7 13 0x328220f30502208876152411149089806e16e4120af62d19424ad8985a2202a26f62d065ab2af257dcaf0f1207e941f130b05a372a03e220d2100d4ff871516492248d84828b855ad089941b044cb8674a8828365a254147c034641419044ae0b120d8761b5165875f00d9fcbc5441b3f84dbd42405f6cbfd2134953)
(k 7 11 0x7d89c30fb866505025ec43036861450f0d954c270290689058838905ef8b30fd572405b79c0eb9499244b0472921f20413493d0c6fe228ec968885108a19254c0643d87ae07e3292227b011ed632d253b))))
(br 181
(k 7 9 0x1ee2a044ca0db7ae968b7158ed4c3447e6aa4a80e287b8c52fd278fcced0893b2b6603c9c53b149c444595015d1f06c4e4f0cafe6283e8bc493888a81149c043b9608672a21f68c4339278d536d)
(br 188
(br 76
(k 7 11 0x2e05c140fe8bc382ef6248366f15f10360a3fa17c942c1709614f54c0d8b8fbb885054a9ec2543c6c2b430fc161a01e4b0a173d5302b0fe5142cbf43f90686c1b01171f5d10c4962addca121f37)
(k 7 11 0x9f66a13ed4c051577087ca6f370946ef6054beee054143de1c0e85cbeee5b97c0ac18bae8c5b7371f20c3d10f5d4c1ec283b750d8e90a0d87c754c048081602adc260c5ddc0b83e16562a87e0088a9811155147c2d0c0f858dae83b750ec3c3d84a19bc083d1766d4c21a98763b8aef87a82a5b3fb64444301575079586ddc2b1ec6d7443370949))
(br 195
(br 76
(k 7 11 0xb8480fe8bc38a92a3e1acae06e54966d4ddc1b068c5170c5e9178705dec545bf49942b0bb94df36a6115da03df146624046ce9cb3c52706c872a3eba05a347302e4e0371624445413bf98fc922f80e869f8c82b7f3034fd9449278d536d03d3a13aaa3e10416ea12ae6294c2d094337)
(br 90
(k 7 10 0x86a61686e6d114de0ddbcda9f38299dba86c15063e38514ecc2d176fdd904ac61ac865621eda9855644431cd87aa60d8368a0a2567a9b5903d63177b7704f2b0f15a1e771b5d03c410882dd42d433709)
(k 8 14 0x4fb1a8176e9381c86f2adc7ea6da17d8cb438694dc5917d3dd664e3e2984a6d651b80d6d2703e3529ed8da770f5094ee123b83f536d0dad027da986b68bc40861aa6da0349c7c5f2d1f90ba37ba36c38c8375306e3f2dd2723f4325a0863f2a6da09c5cdb0e231a1746f060687b8ae22b09ae16ba4343dc0d77190dcbf204835deb433c3a7fa192d43888283b3504a2209533d8ad2714c6bd193b7f8218fc8fe94a7c23e0250c435d3b81f7633b2d95)))
(br 202
(br 90
(k 7 9 0x6d57631680dcddb81bb36f531b4760ed8cb49b368a8b21b21ed87a86d1bdbf45426cdb66de2cdbc37b7db53b92cc551563cdfc59a9ec876378a94d644410a4b36b23b8166e1b9143d5c592e976ee364309)
(k 7 11 0x2c9a8545b9bd4c7715050ee545506dbdfcb76e96ea62dd4e34035bc5407ddba9bfb68550124f6ec606f745715c1f67fa13ba60edc561c450760a4de77646e8de34371673bd20abb6e1b89c436ff12b4a27e1551f06e52088a55c051bdfc340fbb19d8fe6f2e817633b1b2d))
(k 6 10 0xc6151361b21a9ed86e0b974da2a5489b172b1f53ade0deef366ddb53b90e50f2501592cd87ae8ea0f219b81be6eb415129ec5b2a560a5d55c191b7709)))))))
(br 115
(br 167
(br 165
(br 178
(k 7 9 0x7703c025b2fd8f981f3e10263e60224c05740accc05dc340ac4c01c30fd38c1cbc8f9d3810e187ea9ddc390c44d0a74a7ae807998028a2398e483a0129d449a3b9c61e5e601fa26a7513119412f)
(br 174
(k 7 10 0x375093c109f8dfe950a48b90a5097e8a13fca48e899298e0f14e0b0517e988b950a486e5a1b87e34e5e02de0e82f21114041728cf34e3cb087b380deb03e74e0069d04be143b0069c4cd4108bc4e2fe9ffb0a140b0a7017f7709888318e48a34ff2fd851339)
(k 7 12 0x953c6f13d34bf4a10688d4d2e80f5d0d50d98415b1d2bfa2e97987875d5bc90ef90a55ad5dc7491a9a32137a4a2dbc94103242ba5e05c9a1a2acee1f30fd0169c6f03f78504bd8cd407dfa4621a17e85b16f8cbdc310d0fd1dd0202e5e20c9897b8343cbcf7c274dc7f54e159245087834bcc1986a867d40d8a5b65ee2d86a853e7a4034dc1c195d3101e27d851a8352f7db41b32d)))
(br 179
(br 93
(k 7 11 0x350a8083501396342fb4808445421e25e31acf360d22e2fb7968027f327916349c804bf47c3dcc50d426be3905a72169a8580fd2d8d02c22036fc410f50bc79d3f4e702afe6b30beff606bf627d087880c183fd8d3495469bf0558d115087882a130f84f118d7d0e42984f4f1395f3004d22f90f18d6fd1d)
(br 113
(k 7 10 0x15a11175b413e4343f4110d4a62d93b314e8413038301fd012fd186221fa17c442d88c085d350ba6a3f2766008fd4a703c02163e062d9d42ec1888ba1f43560a84ce32da041e0be54c6e2d118d044115b2e542ad154443cab011f1d)
(k 8 11 0xd0ab04cbe40c1e040d4169ad08cd58780e4705f20e0681c828f26037248e0e91c0f7070f17505c8e068a1e306a3c98474103dca11907752b42ed087881f7a107eec0f8e85742c2321e5e76a0743417997c8383a0ff0383444b54185e03ab1a411179788e89e8f02374234205c3dda414f7686ac8307c740d171543f2dda1b50bc0fa7823264f91d2e4222e0b774ab425e21e660688e8281007560ba8493412d0f3f5)))
(br 116
(k 6 13 0x2ce4c1bdc83672645db03583d9c9914342f83d096b78be59968be2141cb4345ec6179425a386145e228d4b43dc263e0b845675fb0830a22b397849c28456717070d15)
(br 109
(br 207
(k 7 11 0x419a843111a8186f1a81b681f705e7d41f75f288ee0f2321e774f98906fadbcb41e44e4c00df9f51419498f21e2f8a28380673da85f15107a81fe528aee28a24b33cf585f7913111f0debe6284f35b852d16a313c898f8261e44f31616f0337)
(br 228
(k 7 10 0x4482f5f010e42f8e4bc7c140c0bc7ccd42ec61b837317717c2d376f90d407ba2d5dc0ad3e5e43cfdbc3a5d6725e1f9743f2ea882b4deb0c4015f0cc3193228297b68ba728d4de0a38cfcc459d5f9b5308751758df369a15a1d74771dc7d44980dbc47ea1e1f88d531bc016fd5f772ee4934e30fa893190f072f4f)
(k 8 12 0x5a81c05e0f92660f988d3f50bccd740f319835a300df838c878c206ef392335f89f0eba03d467920e8a2b47443add581de3312b4336a56801c90f503dca5140083dcac178fe8020fbf03dc1e0e3f2006abd70e01fd6da378066f74cddc07fb0cfd445293941f75f07dc04a3ab06b463b7e0031fb360371fb37ba017ae1ccc44171e57f437c285d7c37ef97d440bb180f17234045442b4cfdbe24468f89815172282d1f51095601111dc425588c7af382a50b7d38ef1b3637c5)))
(br 95
(k 7 12 0x6e098dc44370dd1610bc8b82637b7df1041f1303f6f2d37db0b70f53b1f41ee05ee4130bedbca0807d8061eaf27e1f43d4ec1fbc85eaaa2d078114c62ee3e8815f8dcfde47d0ff03f1f7917c5afb6e51853c77d07de45c07d96c62418a78efb5623dc9ee5e61fa0e0462f206221e4fc06759680f7eb0bef2260f392225e3e1680c131f37450b)
(k 8 11 0x1f3598c61b8f9888ea1b9736f663855474558883c7d1f9acd54f22fbe07cedc370b4bb26b7b309b660f80954743a47c849a2fb610d36a6748f8a722575bcb684179a8e1430e45bab0ee0cd40c18436de35036d02f6f03370172f328441eb274decca103c1701889fc90625bcb4032d8b65e6890f982601f86dc45239660e56ba1b82fd627f899081ee5a0753c5327d982635032f1f0b))))))
(br 95
(br 152
(k 8 12 0x1fc9047bdb3454c4507b8fc0e29bb817a529ed8f8a602eac02a48b87549b70908aa7a21e79449092d1dc218b07f6e0e3ebe09ee40bc85a988d10216f2a5b72345c241142f1aa7a2049838d097b05c2147f83831051ee35dc090862c025e45c1787e8ac5faf702163e260ef4e0a08ace0a4a3b80a09415bee1412bc8ce0ac20968c0bda5a02cc744089571fe0e770bf4a050154a2e130b1f03)
(br 117
(k 8 12 0xbe942e8efc0284ee42f898425f168a3ac2f3f17884998a5a30c8454deb2d10a0300cc4090bc34cc5505e6509858b92f090fb455f05b4d0d2e49252a6a28114e86998bc381f3178980a13330355b0bc844d14210923ea5b33007d607e8244d145dec26b18850d82872c185898189a13415448d0580a8d0913170ab634696e06dfd40c1424050b5f11a9a672dcab031176f1a12144262e4589ee276e55a143613030b533d)
(k 7 11 0x1168a458f813a2c59682e5b96e22be1e4b7115f2d05c28cf25f036e2dc2c030261b031aa5f6e17027aa60e2980c0e29a6807b8f827172d810422ebf61ea00b6145213440b0f58138c7b212507c261ee1f20849aea19935142d0f8a21f5307bc0eb89a2d0f83e4683de1c9c2f831250310c920ba6a99e87d172d20455071f0b113b)))
(br 87
(br 109
(br 146
(k 6 9 0x620a7a0f4fc66ee2340dd982a980b8d0ac382b053d016de5aba053278daf80a2413b7b80c43b28324e9e16065da156cccefab614ecc33e30fb8d84f59a98794f172b056d)
(k 8 12 0xd35d1e81142c9d747c156d0fc0082ef23eba1e97da66e260de343f43828565d34c3d4fa307fa565d2cdb4140421a283f5d1b5f33014053d0ba163e0b5ba6616938a1190b08624048bf77e307bc284da9aed98da1f73b43dc5c14042dc8a3ee420b916741269e6dee5a16d081f71507d4b5bc46d7c1c21c1487288647e16ee029bc9d279af8175f6b8f9b80217f749d12084455f270b6d03))
(br 179
(br 60
(k 7 10 0x7a100167f6b681942b72843ea68c408080e0a03dcb41b8fc8f86eafdb83600a481b6d19999e5317882c0f717c02c075c0cdcb50e0ce068905809020adaf21680ea6169b80e5099c048901e02ce87036d7d)
(br 74
(k 7 9 0x30f8717cb49b134be5a098868716e0e16be3eba012be5a008f87b82f8480cb4330be33b3010980c7cdc274b4c64f5f00785afa7a686b97c0433a4d5f69ba4943801354110c48451f707d0f2ff67072357d870b036d)
(k 7 12 0x1f46d2fd582a3526d7dc6d83010cc330123b379b168086e264d8d01c0997c90617c8dadd83337fb4503dc032d08a9adaf226cda0efa0a0032d072fc3de46d105bcc6a368fb81fe870f5450b41f010993a091b4b40df42c00ebaa66a03dcba0e5a0bfd860e629674f723e2982e2ada0aa8d1a871e40b531b8f898655300b5f16f1ab6a68a6370d43608a72350b876d036b)))
(br 186
(k 7 12 0x4c49a843c3d7510e072585087de6a798069b12cf7757cbddc2f9e80bc48082e263eba6e8ea0f490386f852147c052f9694ee19b0107c05469e8980a35e147c0cdc44db9265cdbd98bb420931242051701f0b3905c059eae8de344c9a07a2e194f50e0a1e85bb83e6e06d60081f27913018790140c795f372d0831a1346c50d39446a4d2f059b2acba0f78761)
(k 7 10 0x22a86241f0a8283f7219b26b7db0b684cc8d02a1c171f130b4250283ce31b6d4d0a67a1f2243e5a0a7c23f720a105533d16a481e60634e1391f1306ada02a98b534130f43e530b494ec2d1ebb83e6e1bc1b25796d030b))))
(br 191
(br 63
(br 165
(k 6 8 0x1343ea16eb8940107d4025f707026011f0b12ae8010900c4e01d3803a751afb838265581858b6092537)
(br 93
(k 7 12 0x7e2d0701c5ecdae88312d39bb085e9d1741ee0e17c99c00e8858372d8336837ea06bfccc13470f7612701cceaa8da3ee5ea08389d07bf06ddb5080836124e8da0e167e0980d1dac2d0383e760aa0e3e6e17d8c2adb760dc076dbf0da0f76f1330d)
(k 7 11 0xd2dc7a5f2178c2120d3100e0b0d01a250913cd8fe63f1c621070b1f194162f9396ae85e06212c2bb470622f519c1831c914da25ea160fc674e27070d3703a3106f4d4f074038c98a9d982c344eda1b876049bb79805c7dc1d6d3e400cbc0e1607d746e123e8d68e147c68e7d0727b781)))
(br 71
(br 117
(k 6 9 0x3db58380e2da4c4b2f0d042f63686d1df8018f848359089aaab5077bcd03e42a843e872f090128e3769c4a5ef62dd263fb2f0d33)
(k 7 12 0x1f807b84a388e7e6e0fa3a7be32a8091b238f65ed6ba2ecf7ae761f4bb4f9170244e0606216ba5f9e4bee6ef60e09c1f0b6b0093d310d04a8e0d2081a069e8f6f27e07a5eb4e27073700412bdf195420c4c9bda1027a1617bd8038a07c24188f8622f53d0b05def6c1dac3f07a620bd4f5ec1c35740a8082c7d270633d1d00ff07b3310d6d93))
(br 79
(k 6 10 0x91160481228588e0bd425149404a289423bea041f16a285ae87d4d00687f8fa96d342f5014508b7627816d0f636508c201b584a383607fada747e330d77)
(br 117
(k 6 12 0x7a8e21c85142c116fcb305f1bbfdd9aa83e8761332f16e260f81821158fb0a384853894ccbc330707face2f5477b14645bf0122b0fcbdfec1ecbed40f84bfdc7c85e4587330d)
(br 93
(k 7 11 0x68b389b5f72f90b4db0621d746e07cdd1c2f070905e07c2d7f5742f02f31a713b08390b00c624abfa6ef603f892107007da1ec4c067e8607cce81bc08986e068ed6055b400849bdd8da0704dbd5ded03dcda07cc7e49bdd07330d)
(k 7 12 0x1e4bc2f3f3704e7b2f5d1df681e89ae8048f99742c1ee3f1e584dcda8e0483fc090302435f393db81e85ae82f95f7377b0704e0b1f1e84702f9ed4660f8b5e4093d9eae85f23d0f25f2831ec9416bfe17c9ec17d7dd065f2f2049e88e1e8398d388379273709c310d6d93))))))
(br 79
(br 207
(k 7 10 0x1353c20938181ebaaa83d0916b5832b50d04deddc4489c7c384047c4c0929a4809c3e1d3c0d2d4d5d14c50f0bac7a123d839012d8f86b1f3dc08985e0c4040f5f1e84a481a530413916e94b4563f165283e26368017d1f270337)
(k 7 11 0x4e4c5a870456127b84834fc09251021fe915029ee7e0ff4668a4a6e11c24171bbd8661aee01302be2f9f894629561207fda622a084a7b9f824cd84929b85a85575459b344825a0183f75553d09036be019b86bb9760fe5371401115347d03276d89))
(br 71
(br 207
(br 105
(k 8 12 0x2f513e45d421b8188293049374f9170de840c25af26e06aa2e8dcda098ea846d0303dc2d5d00f72d7937003a3a93eb6aa80ff05a2e823ea1780772920381fe6cee833af96aa87637750f3516127142da090f8926f7601d74376880e9e7e3b88b372e959cebf006a1533d07510da7e01838fb868262504c098392eb826ee039344d270426a15856023e26ba0984e10c492b251303377b)
(k 8 12 0x77116159f9b8090ff01fe569aba77931346488316493736c98f6ee0f9b40dd7f4fded763b8ee5d07a824772f4f00f45ae051c5fb347b179893cf6aee2ec2f51e6a41c97ada8121fed62e0da361f6b0309e2709aebdc08098fae8560be041a7aa60689db64c1c85284135acf54c1c4d1ec1c358b80fbe1ea01d456ebb00413257bd73b05c168bb58b587017b5875507c5ad67bcd771dcbb3f0a1091f1ae044c530f425241f8b07c62cd1acc2fa184b4171f79033775))
(k 7 10 0x2701012925a0fc1ef02268f7ae1e761281ee3f8101a7e04dec964c3d1ec7e3db0c18941ee1eba1f847251ed167f26013477b3f8137061470a18fd2f330903c17aa80f554903f74cdec10ebe4f2f330d77))
(k 7 11 0x5161168a4e5a2681ea667607d141ec3cfc1f4504e163d0271f0b7b81130f68a3da3a4828a6cfc3c9b0b5ed1d34629ba87655114cbc7b131ec8730c183dc9ccd742d87b3f2f069985f490f6662ddacc27b811335c10898f94e2d1c22d1c3c4098fc4804c0a3a0c2f941b083dc9c1f425841a7b334537)))))))
(br 143
(br 117
(br 165
(k 7 11 0x9826062a924ec031b1463e151c23e15010123e048a97a8b10503070a3131f04c0e2c5c07ff62265624b14de130b27e66f1c97a8388b170437653ee9c2021210898f801b11ac0ea33782819b81cb78182f0f00e0f95521018a30f558058cd417d5807a36483a0d8fc1ddf0f55cd6ad82f51ff011597)
(br 186
(br 154
(k 6 8 0x17eec20527634a5222c85d401cbfdc65ea2fb180e17ab58af143c5380c4124af83892298b47)
(k 8 12 0x4dac3c134709402132b458be12a78429f997a872adf8cbd4954c07fd7c32f19297a8a83859e10980c4700c941881b5b984a1300a4a0656166cc2e07b780bf0c18985d887864c47595f0142ff530216107885f492ff4ff0a202eb06060e01cc6130300c0323949c639584ffc03ab79615654e2cf4210857c28a9e0d4a260b20f959838c5370b20ea71ea5615f585b85e4e0484bd4149d40759a507e45929c736617515302e3f227c20d659510501c3559a5031f))
(br 116
(k 6 9 0x726b750b7ca1f0de634905459a869dbe5cb46c0109847ad149d65cac00cd95a931519cc5855992e2a3f9145571837cb26de5a2943ec6b28ba815590bd6817550082ca5b3931f07)
(br 102
(k 6 9 0xcf40083cd41981cd53c970941c566c0bcb9625399828f80020e4aa73601cd407530140cf4ab3583d93071f0b05f530acd95ea58b7f92e8b01ebd40cc3cc1dbfc3e40f3e91fc5)
(k 8 11 0x423e2d015252e45cb4041507cc7c4c15085d23e03af41076ecf741b06c74fcb65c4081f2f210701b412d06cbc3c1ea98b4e15c8f87a2e8f89817f3d5853ab1ff39e8e5c739e835211f0374a5a062200cf403908bc7c032d750b13fc2162ead4c0188b039097f85fa352ba51f1bc03908196822ce46b461ee1a4b42da98fd5cb815838be5297aaa82e6a81c3e62c7c5f0df572e1093cc6f818b2dc529)))))
(br 121
(k 8 13 0x7810d4c4c067a0e477023e019563b810067a92b22200ff3d5a8e5d72491125c1f0dc4c695ecbaa879480acbcd80799f48f86e2d2dc1baa87cb9488b1f0de5d6714148cd551104c3e2d0f3722c433d00c7d64241833a09019b814853965f9d18d0c44330e8bb561f2e5a0166e86812dc333265ecc6b9b818063300f250c0e9983b0276222accc2e9ba6e670608858962cd58224b1d970f1f27)
(k 7 12 0x5912c672e00f9509681f22f1f97bb930ec441da984e5a1667427dac94460e28594fb21a9f19d8fba827070df8a0ce74824e3592c5cc983ddcb97404eaa0e198087b8598386bae5fcc16beaa4e17c1d65741087c82c62aeac84b83166ac9cad02e41b94bbb971f0f)))
(br 155
(br 117
(br 95
(k 7 12 0x1a2028aa697e336c82b0a2da2d144c090c7565f96c55345880a86f582b38247d0b0302b065511a5bdf0ab44246b0b13170a50b313e8759de285e1a6617854422d0240d94330669f61a0ce940676aa098062f09ec9462c268ccec215c8213122a682ac24fcab4ff2f330d18c036509c587daf82f53900cc75606a4cab03552fce607d957961c98956fe450d5b0725e138b97)
(k 8 13 0x30a28d6c90ffe689a3243ec068243ece42abefe02c2a260a912120b2940c5ec419ac807d8c99869762fb81ea451563ea0f733a30dc997045198a868fe41986b581200e8c2f8c9b2c328a359986e494a6d01272155f7f015344245c4c048b81d882fbb0eb4f1fcc41ee7200b7ece0659c0454365d2c0545c4c012acb826179623614524ec0c2c09b58036b1b092745badb54d6a21929ea20d65131bf11965a28ab3681a5dfc7522813a12b330d11))
(br 113
(k 7 11 0x40ce0c16521e0731a660e49d2444611123e0fb8a8b3824d09e9a1612409c38905594218f85fa2a4ebe22ba078140d5dd898a0a80d640145534061a00b04ad258878617d2d2455d685819388b68068ae28160a89e2e8e457a715441c8180feb58890679291f05237ab0fa47c3c8f2221a2b8a2618c2d0863415e9af70fb0f26a13e10d6156156ba8930d4bbb97)
(k 7 13 0x31c5005165c05466020beca9e154d5d07f60287fc18cb0ff02ba6214f7ab1d63ee5123464c65c4402a5b760d971dab20d002d3c34129acac55d066b204ee4661b2e221e2c5ac115913435d4608febeba03dfdb40343f165c026f2172e52168a4518b35a163a5441513c5977573)))
(br 99
(br 167
(br 113
(br 166
(k 7 12 0x16cab11306ec1b97a82e0ba798b46088a7d887a71407a9080edf01c3d54200c041321e76901a72070b5ac00eacbcc2db30877dff4069c9ac0ed2c22c93a4eafaa902114fb16d68585fa0a800e042f7c210c8441cd4020842cc206a59a4e60c628a80d4b01f5bbe69391d041aa4444347ce043520f690be02beec20bcd02020fadab27)
(br 188
(k 5 8 0x6a138a8066e021a33908401492503074166335082e60d01b13d203c923fa1f72b157b)
(k 8 10 0x2fd58942a019b8161c9384a106cdbc2b8a5a003d5894c5bcb4276241c55ec378582a6f7b0de1a056ec4b0dc50a9030a92bd9fd83f2bb089a16f0b0724a284b5bc2fd288abd8a1106ccb41296b194c008b8ae2b09ff882373186a03ad956221a0de3fa53690a6d2c255b06b42c20dd82a259b274826f8a0e44a9e0b43f462de0625ade18a781896b781e9f3f766095bcdf158906a6fab15abee6901637b85)))
(br 117
(br 165
(k 7 11 0x6a2d02d0d1937d8ad3f056d73466b60a93c56d5b7d856d5b7d87e875d5e487f6f695687603a090a9e4a6607ffabc92f15ae68782a96cd53c0c9281d2545030a9095a1903f6f12ab4bc4cc2b4bc4fc259b4515a2fd15b501)
(k 8 12 0x5ad591ee625ade214b58c310b5df6f03f6a725ea0a63e723a0fedf761d36a9e3f561a03d6b41280de866cde307b8261a9bf746e1159b962284bb9cd1907bb1cf6a00a29365680235098fe9360e3f20566f74cc359c137487f0e8c46fe91924c7237d58076f31bb2d16ace31094255f5dd0964c5ab38c41e6c5d9887cdf14395585a451161eeabe7a30639a0383a0f739450b5fda439013391a9bed417a87e8c5ff7c85168d43faaa2d7e8c03712fede1fabad0b))
(k 7 11 0x59ad01f5ad4fb9fd7f328c75a7da9fc7e413ecbe14395fdd10c0ea383a1ea1a026f23e3729146c31f6b0b0219c81f70d2de95109825dd02b6a7f1f79b07cdf14408788765e606eac5f19b7f2ac03f260d574621b2482079db481a41ad332705a3ea0353ec82b6034cc3b0f50100c5a0d53ceccd0bdc3c415c9410f7b)))
(br 117
(br 95
(k 6 9 0x5f5dd98be120b8ab003ab5ff7f095f6301249127ac2b2f030df5a2f037ad3415b2cbe2d4c1bac4249bb45fc24cf12bd803250e50325830b13)
(k 8 13 0x2c24f79633042f601f34a44988394a7244e88487896a0499809070991c6792458420902b831ff8e4244c06d62a86e4210924ac5310425441c3c6c4530c5fc3126c5e2021606213093706212a6024dc5f68a985da867010dca76a0caa756fe660e4261241d7c24090b85bb784afb18be2fe184c0e26b4198071207a8160958e272d840183c624013f99b58480bcd441f2c296ce8c097f330d11))
(k 7 11 0x2943052928b2504af602913032509252a61676112162602466268b293709a22bb3d8061f0b0030f290882908b1ac9280b89a68a252088681349269620653cd62c21216a321617cd8868385233826c4089ca4f9090ff144ab850fc085aca98131f002920d0298b4fb02b8b2935a485a98160583f31c83d8808d207284ffca1391309377d)))
(br 117
(k 8 13 0xbebbb317c240247d7c10bd87685338420e1609394a7095f06ce504a88b8182803090b8559781bd612bec6006621587859d675a680c240c412569a058240d942685b785e34435356c4fb6c8ac5582ce58d0900612caa203d021600f2c56125e125bc566f16a607c12c2a984d27f90a764a06164680b97fc18381f6b07fe32ff073ff13fce403f29ef1aa7a2121087fe390900c3e46848b80f2148fb0b2103257b13)
(k 7 11 0x7592a2c28878432485889d80f19898a7166e728440b0f00622448140f6359250920f186042c09849ca418d616130204883b3144053c8997985888382b08dd90b816509a2281eb5953056059d70a04dbafa981202e063e40484634ac0920485790b6913377d)))))))
(br 177
(br 123
(br 160
(br 183
(br 184
(k 6 9 0x590793a012321e9d5d1b0b29f2330ccc90897dcf812394b04f14fd1ff308da5d4b09d5e3311164565d191d0d)
(br 195
(k 7 11 0x590181a3325ae80d9f075140d610344e37330dd2db4278a7ea8c0a690ee366ba181ff1d0d4ba518c72122725f6960ba8666294cd1296d2c1c910c1f106c5d435fbb96b82a5f1018ba721a320184c6e07ec154c12c9c34867221982428edb84ec10286a3bca17c49ca5151f1e911)
(br 85
(k 7 12 0x2e9cce944244e574916d2263c52c3bc102b43590974a76520ecac74868a8c310806c7a8e87e859158690c247cc37028e41f909e50d61a2d77c0d8f1090a8f8ae84b2fb18f7c21a583c8917dad43475b4649d0fc1f3155452d0c0cbff93c45275224ba17e8e952cecbf0c8fc16e3f33b7e191ff4af5f93f4b0d11)
(k 7 13 0x5b884751dd64190f2b18c19a7e8441518e34ba323a158286a091b85fa10afd28ba72961a1598c0d391ca6d529c8628f9b9574c6189cefa58962e868ac5d18db4642bd12967e4506888e81fa5d2812ba0a16ab2019dd28853518c0db4e55d3f30a41a43174570a053b61b7ca6a22763684b14cccf812033f435ff8f155))))
(br 191
(k 8 12 0x5d2b056ba862e8d80d153945dd710601891386ecac803764ec177752ddc6ced068770cc34aefc5df68a5007874712270dd959a90769d09ebb2561a0eefc5dd91b0970a394743785d915c6e06618aa668a862184ba50661a2b7e0180601f1afa82a0a818f8b976564440ac84ec2683f2b213b8317e36592345f25d2846a78bb8fc1125b9fb60c0840c4d0f9a53f33ba901203432c95e5795fcfb603febc3e45787d889daa815a1ac8722694ce74ba53b4f529)
(br 179
(k 8 13 0x36d13d40d590eae9921d15c64a510c437e191323f28a0198301990d57a584a0c95e3aae1600c5d488cf5fa54b2fb394635f114e77c12c7e4b2ba01b6b3d1888a9039a3ed553b01f2760fce8e7c6cf2a8d2e94a427ba29b2b20390d5d1f107f425ec459f0b3da2c94859ed078591dc1a28cb481e07cf8594f86a7a829ac8dd4445013ba1e03fb063f20febd86ae8c8590d354331945111d8d)
(k 7 12 0x3a1b55e3b8a1307406cb2138a630e8cc68e91d09b5ec61d86c862652c68578e84c642c517682cc28498cce320498d2c13c189110540dc2485391960c682a262ba358c469d8849602c0da694a41327e941d1541d610755c6461c18915c774fd28039f026af571d110258a13190b87))))
(br 166
(br 143
(k 8 14 0x7c8ae3a6f87634dd10d541411a7d9c218793c5468d3081ff0f30cab8e83b1fb20c3a594fd076434f1a313c47eae0a62a7c0a105ed3e2350c39571d1f1041751d028ae362f7202155bfc5a1c4d676433310c4341b9c11ae3f430270f0dab82b2ac2a1a08551d70d0d643f9154b61d474040aae0890415b91b77032742d9f8aa3e68606496ae2b8d8228480d5464a28a4d94b21434105b00baab8ea36ee0f884bd98503e607aeca58e85c10d2c14210fb27a9821901453baf)
(br 191
(k 7 11 0x2a11054ae10454640d2187eae220614a158505a362e0213a1ba7c832b6ef4e4e8b81dc85a2b93bd3da07e474158523072ba57270764323c115c0d158a8b4dd1fb00d1f9572710cdc04a510b4e2a0d815a714ce8b8199843290a8554685cec0f9a18a501ec9d94958765b01bb20376404415b19036a55c0dce8344f89fc8172d05dc5ac55573b11af)
(k 6 9 0x8a9f110d29ee07f54a3f6571d8d00f90e888f880bc4647634cc04008888911e127c4b0e88d2818571d948ae528451d8d3b11af)))
(br 165
(k 7 12 0x950287981e43086bf61ea7683c8c642d0ae2f322547456e41a856540a056540a1e60c63b2a0519330c6fe0056b2ace0ac54450ae321e9205404cc740906676068570d335d2d05130d346570d3124a1d9043157046926907494722e0a1240a8ff97d9c51210d058c7439270868a771dd5c16540c77052eeb23f878ba35828684a028b974638d3b4d)
(br 169
(k 7 11 0x1831a15e3f2018d2704606b93b4db08c04645729490500906bb8a8760160aebf843036db13b95d00b828c807fab829481b1fd16e36c72b5e3192a262ba576c950f502e3f2028091a49d96857030032b170a82ca4056762fda1645459115da360d17190571749290587265722182fd2d491300aae10cb4050ea9cad7895db0337)
(br 157
(br 143
(k 5 8 0x440651425111d771b02a9258d043d5c259c4fc632b30472635543)
(k 8 13 0x72250766a4e1b89c15e96578cb1b38be21abdc7042f8eb041a8eb058e1c26b393c4829ebdc61c4e162218d321a0e437240d0c6376e6b8e56c442c8690c156150e3d79c1129e2223a3481e1ba28a6320d829adc798c35b85450cc7e7fd0d111d8f50341f1318c9826b8e23e23a225f67ee10d142b0f015afccf8e86821c78aa9bc21f280a5876259a437243b218722147fc74d21a320e52c71c107feffa087d29e23fe2518c7fa894b1d11a77f))
(k 6 9 0xfe47714412e250444ec940e8d969290dc149694029d9bc19c46242599e24241db648252d21b83fa3890525571831225074860e8dbf85f8907e64d891710a4689a70515))))))
(br 115
(br 167
(br 87
(br 109
(k 7 11 0x45e72bc3fc21c7ed8cc9198c92b3f1f303fe87833c883e71180af81e21ab241fe523f6f30515e5248b789157c9cc189e28367027d95307d96c7754147541fe1e2489fa587f116ce41b57f3c898607790bec0ff1ff12f0d5e7ea1fdb540f4f13319)
(br 95
(k 7 10 0x7087228a1c85b97d8fc8922de29c198e4f141b3ea8060fd56cf23e0ff84613c683f5030bdf16cde1ff3b34018ff9fae39c8c8535b2a879e707737912fb06445a70dc0ff1fba31ff43c285b37d7e50e3f62e3b837c2d7e50e3f6910fb0305)
(k 7 11 0xe819b86b1e074062f8be382e721c8723fe12dd432030a3e11432ce48906e7451d07467c6178cc4b45552728479008b80222c18e88a4e05e72320d4bc140c4ce1faef9c8c8168c69ce46a0a061d0b01f2f05064374b17001c71c8f818af748bf438b1afd8bd2c10d8c5e7e1e600841013f06c21dbaf191d916b)))
(br 99
(br 92
(k 7 11 0x7d4018d5ed24515b9686a2d18a01c88b93c7d542103b120d5a43b965a6a80e96ca9e4677cbdc2901f2fc2aac88e21f1693825b590818c0c7e45576c2713e4a77c3d40fafd8395509251555fb031550ab60bb14b88dec884bb491f1042aac880e37c51f02abfa0d40c2b96f62f72239bec4b0f6a28f926cadc2703054cd759e41faa7357b192f)
(br 112
(k 6 8 0x3f1482e0fe463c5fc4511f8a477553905569bd0fcabaa2dce41e321acfcc95833cef97b81f85948ab2200d1c8a4e05c6b8f17f1042d64aaa9ced84e29df0f5)
(br 97
(k 7 11 0x289ec6166dd8160d1381f2ecf6736acfaa0345c06a107b950b5aef803509ec2c02015511f170a25b427bb5671900f145176ce0d790103e2f6a9657864965f0f7725db543342921383403192169)
(k 7 12 0x1d950a4321a03c475141f70bd451e0c7107ab6cbbcb6f8321b6a067343c112cbe71798eda8f205e2645a4690ded3c60fb8beec1a320e4179a8ebdaee541c97d8429c97d8599ad2527e508bc276e57c5e3e2a87ff07818742c178c91e45ac355142c03085122f3791291147e1fb9c5545d50c869aa228a42a8eca9f83fd5015951d0f3016692f47cd16a01951d2692fcd197b77))))
(br 117
(br 195
(k 6 10 0x2f4b1f019cd0703cc0f19332f405e2d39a1e32aa669140f30c99afebd8bd0292f2422ce896361ec8d421e1e20be44663d838cb583f1988a1599878a588a0ac742f4b334fd03fb2f33190d)
(k 8 12 0x155ec259f817a7eea998687e259c8966e521482f190d1ec1f915b2440db50b5a5bcc53d82f1388fc8aa8d2450681a5fc5ac1c1e3206847cb0cbd99922488f80c8be3b4949f8af9823c8b5895c707e32a2e03229488d02d380b6a1a9742a2d3f10a2e215c77bbd047c90cb58340307e54214529014cbf56dca422ea864362c0ff8321a0bcf7c192f6b3905f22169af340d45696f08a2294ea81ecd19053aa078caf98520fbd550b))
(br 93
(br 195
(k 6 9 0xf6d22a9ec1bce069760d0f10f607f42e0cd43a9fa0a6583d40a2fd8aa2d32def6d42d37a48891db6b36ccb1f97dd88f9cb0261e217a7e87a8078aae584fd7fb0f5070d4b)
(br 207
(k 7 11 0x1a20aae58d20843fa7e206a3f23fa5f627836101a1e23357e4a4290a5847e1963f761794cfb8812917c292f3f20f2e3f53f414458f81a720ece4a41ce3827398367116830f11d32407f44e9fb07960681c821e22969d50912f30fb1ede5162e86e1b90948372935afd87a86b5da100792615d97a3885690555fb43b9076520dca6142180a5ad6208eca40c5fd1a72def6c07a1bd)
(k 7 8 0xbb0bca4331d2ec528e172821e3aa06a591634ea81d612e8ed1c1f2e8ec1983b48ba3b1dc75f303b6791143960a0fa442967177465c94828ba5da7e87652d27e21550c814717f5125ee1550ee43fa1c7bd)))
(br 105
(k 8 12 0x3343c4055ec1a3a6606a580c919d896254e44e6905cf76a320e3d83cc8e0380f761d26ad2f6327e2be608c41d90aace2ea1bb2d58e6307e39ad2f77a1ec0d0e5eccc1ece60e5408376732a0340d421cbd8ffb38c82e034b334bb06a58178bd999e465a41a5ec64273487b2f11f88c998f68d951d01017ca3866047ed200c64fd4075541fbb00672f6332a06474d63491c00ee72c692f197bcd0b)
(k 6 9 0x27e808a40fb308376b5d1d8e22d0274f7116aed081f859a9b2060597cd74bd1c151a4157f11ff06ac6050d5a43f4b55e86a70a540c5a16013907))))))
(br 143
(br 165
(br 174
(k 7 10 0x3207c8c0ba9c3d9c04388729fe3e6084e69c2c539a805d54d70242720a039861f3130e4393ff53b881cd38c863388ba9c740417488d417bfc81f25f2a739057706ace35dc47c1a9bc4c04cbee0dc474118e80847352702722459a829b8460ac744c45768236d9459c6463118230f191d010a27203c64834735270cc239a8e6a4d111cd48539450541)
(k 8 11 0x6fd4b571c0aad82b076a174e23e161c8be27935050a90506a0aee04a0b18053903f42c23ba8425577410ac725ab38210b470846aa3050710ced211c4bcdc7e2c37b88244f01c075b15b5058473504828981c43ccc5f1071f11420baf6817a0ea41c318543e0eee0d58c2a038f878cb381e2332dd417c09dc1ff0cf9c3c77750f30b93f750c66a1f104543c647403f4bcd4451168c455f11f0501))
(br 166
(k 8 12 0xa2c7402cd5040c6b8184b03004063a4eaa0082741036b02e0e8bbb04b89915d8a4af0350b710fd49c0d84763b427b9030bb1d3f23c583a6c8191d0ffb506406bd04555d817b567004b3da8b84e063213a583ba8afbb00c2cb702cbf49c02838106a41c16bc1703550028581a080a0eb602805410141c0de41d2ec4e8f917c8280a283adbc5806b62d5d45f0184aa81602d785b0b0305c3a0b4880b595e23c580cdbc58e2a5030b2977)
(k 6 10 0x26826b01eec2044c7e49c292a8055113847490eebc760cb68a09d040eea0e954d6bb0a75e03e49c4c068a02ce40185aec1c5445e640e589938eba9b88a4881f20f11c550f3927036d)))
(br 155
(k 8 11 0xd14123dddd4177523b1e3c952cd31030f1ae5b17d8e6405c7de642617e641206f224664122a9235e3b1e0f21d6d030063209244763c2c4412b484cd4a2dde3c670ecd1147531eeed216208efa207d806771f8e5201741113b9282dd3bb8a81d25a2e8817b9dd4a2c36b58a41c9887542219742f89ab69f9aa80d4fd0798c4768fca10d6d91831105ed61c89e3b25214a8c8106a8cce0c0d8b778f05)
(br 87
(k 8 12 0x4f05814a30034672060257c02014dabe114028cbcc49282fe3b1816440e6405bc8aa0d50ff45a9384724550bc83af83a2da2d781c47c68ea40b5b00ae20b79030060f03d1942247840f1c8d1d2440322d1a58335f9143463f20a023e00c14010fa83eb701d4d195e768fa85d0d2f39100c4b058f9b22fd080c15e48d0be0ada025547fb8301ea96023f203fcde60a01c341ea29d50b458f)
(br 95
(k 7 12 0xb19820a381de4104b51c2f32c3e65a0f4752219bcdaa470168e11ede6470f90582b088e6cea816689ec21c08843ec3e447ead4c18169f7793b019cfb87c82d3f4a9d5125168e828a34851470b16e8e762bf5449474175)
(br 191
(k 7 12 0x35c1f2073025f2f28e5b8345d07ccb68c177907a93b4f61b75da20ce7f43ec37185062c6d7900cf623b0cfb87c99665b7991c2c30f6a3e42645e0f444eb081a4f1cb6f30cd2c048f1743f98103e5836d7d87ca3e403f3ae1f33fad2660fb2c5514434079d0f16f323c038f80d5d1d81e3c7e4991736a588317cc085e9ff2643f26d0f94f147a945)
(k 7 12 0xd528c668a19a2c3b0d68abb1e8e00aa447d481d33012a4027600a08785d8104107e92784c70e59ed42ffa085a7347520e1fa8ec01a3a080628f2cf2f60eea01cb691fc29f20670b9dede42ec791e1ad1818256741807e17905ecedf07fa068deea40dc3ce3d42033f50f0b19)))))))
(br 143
(br 117
(br 165
(k 7 11 0x37454079b35aa8e56389d87f2239cc58a9119fc141c2fc679f070f03f20e3195ac8038fb89d8099816184611901147aa588cdab3876308b149d52b0d4a1398b4728c45b882a2616baa1ea0d9fd1f381e6b50e2b51ff01611d75)
(k 7 11 0x1c5224a3199c6391330cce758ba831ea8aa8be758ba96cb827e4584041d32414a502d89171a14c6ffc518a0e0fcdb8ad9c55158fdac8099802c6bb5bf3d5a301f2162c9aed402002d61e6471ffe71060e3063fe3a020b86baf1db561091d5c705e6f13f315b3916b547b1751f))
(br 125
(k 7 12 0x9c1e74440597682ea2edd4df443b378ea6a0e8189f2900f3a4513a4e22961246a429d02ac2a7ca08b14507bb752d970a46c9080f3a9604e060e6c81e740ff6c9d888bb043069f0480705bb0f94b0084b2104b39079d0961f2258e9d93a280e116720312e9504c5719b84e0e4200862aa9bc889e742285d0414e025f54f94507151551707bb751f)
(k 6 9 0x3aaecba006961e00d0d3a3b75370724e08968469993846963784e6a2d373187cb84bc1a58cd3e4888444009996a00c8c3a4e961e13ec0197ac81e7400a441782073b751f)))
(br 155
(br 117
(br 91
(k 7 12 0x346d00a222bc446c940914434541181d8cc8a9a30a30317032020258a37522a0a5782e1503b1d10da18d2bf81a22528034f302406be00d7c546c05149580972b14052e8534abe3662959fed48a929099113119863520b0600c6745064fc44280c554b460a52b1403997f018f0e3a21680fda79a2c77e3fa39022a9008fd818b81a06a7ae81bc52d85f105037142f167011597)
(k 8 12 0x12e4bb3ea94a971d3343f868a8c8724c812362d86819622f835528b3541aa31f4a418cbe55b097515b0d15116623553e635202bb259bf0182eaa8b970bf4338316e631642a0c0b37ebab7e118198869d5a5a98f2b290ce1a274540b929d8051511251c357928d80503b19901505b1970a41a2b1bec203cc6c941ac7494ff6a4068280be3cc1e6c20aa931831ac1b9908b92610d018f11))
(k 6 10 0x4eda06fe2a4fe2a4134cee5cbb34ced1417e36974b9d0990fdeaa3c6c8a76072060960a571eda0082582df9582ab72e1a2234c2b221c8681a221581597bb4175))
(br 117
(k 8 13 0x2d8ade3589a45a6f4b10aa1e25494b4ea91e960a6713f3a907e7525b2b06e5229a3d662c9102c293f3a9091c96b149599a298b31471767b3b06814785d23f227b9f506b1c96c8839697b03021690a25de6b3da8f80c81b4bd838cd23b48fe315a4bcf7c5d838514b0dcb0d607698937171540606b88b21c75434d63e2a88406f7a612c74c528deed4915ab79225aa447cb17b5b162320bc562ce11e7f6320f1914b0115)
(k 6 10 0x1927f019bb07451143a20b4c897601c324b2d0d0fe1a279ac1907212b0fe004e64434445c27d8687ec5fd44c88111d8f3153a05c1eecb548868f8a80727cde7407e74e243370dd3))))))
(br 165
(br 123
(br 152
(k 7 11 0x10cae9e15c9523270110c2e0690d752a5ca6ce64db7ee484e9ee1d4b95b570b7721a279d97e8988609ea6b59228688a86ba0153c049293abc78055105a0a1a07e4671c71380dad1dc7e5238b342494ce87e860db31df2c155c2702709410f1de740f091bd410ff01423913f439503)
(br 187
(br 122
(k 6 11 0x199dbaace0fa664e3a01f1df084263c9c2189a5efbe230beb1e122a0263c9a9e320d91e0263c9c04c79353c64140fbcd88a054131e1e32fe04c9b8f0f11e9ea8623c661e4f51bef)
(k 8 12 0x29414e882cd1722aa2361dea229750a46c2934874159b0f2b0cc20878c81409ba94ab806c0c244d8d510c58f770243a023bc0d0c4d13406df21dc529a3f2006a2125b91a4b98a81fd0a5dc46bb9f7bc14bb8297d0a5dc7f414bb9f7bc55343e949de29230934e0b848281827029489bae0a82a9a5ee02b6d8a04fa2051f127b284c795ac81f74c80f9358f271331e9e037b2067243d94cd324c9e7d71712423c7570a9bf23f65942e114bdc29235705033b))
(br 192
(k 8 11 0x6449950f08dde13572fe1e56015b904b08ef0f230100a809187898d84e150c3a215b901415b91309d34342307208cf5c58c041eb18b44f1f13039512bcc81fb8d1a8e4231595cf58d3489049a32327034210d1eda914a49182819d8234d08c29890e24d2bef03001a0aa87812464040dd44f3b07169031b9509a9e07a12920ac8d358c4906ee41b2ff84819571c544340c14ad498ad0f3aae41533010b44c055641e563b4d7f77)
(k 7 12 0x234ae2689a1640d94ac1b066561aae0a158024d157f01fe01e6892c2660f03f2b155043d5c291b9513c0f43e24f05033b452620f44c0289232c69b1a560c8660a0984927124140ca55c4f0fca9d827a82a7854270a82a9207cae4e153301344408091f32b0f151fc249fe82a7899320783bcfcac14353c7f154d5d))))
(br 119
(br 167
(br 195
(k 8 11 0xcc4a0503ee3e2f209575fc17cd9c49f1d5cc65868282e65958070f5d2bcd96b7870ae8fa798d358f1a6573504c398bd055dc58c128e8140da844c6e26a88b80a1f5d41d0f4104c0a6eae1b84113430fa0e43a6060cc3c11b18385b0d04a678e02f0f4d2b2184a0ecf3e0785781079982f11187cf8262c97bab983adc836ec7501f20d0f32b01a7fa759f130aeea5e15d7dcc525231d15)
(br 115
(k 7 10 0xfa3e9b81d847e02d615b02b4f1f55d0d16eba3843ea5e828e2388e3ea7f260186b476108e1f67e284350a97a3ae80b470fa378fade8283c081303074fc794d875849b0707d931f705ee666ba3a8fc3ecdc989b9333410f)
(br 187
(k 7 10 0x3a7c0bd86a402d88be4c61754705ade26a78fa817c28569a9e4685c516f2d0fc0c93075d4cb0764c41755f71d59c3f8d8cc297577155b0fe613acf93e3e985ce8f26421cd743aa182f618b47013108b818262308c5e660ad747341b9151d08d6f2d1f474ef8cf96309fed485a0fc95ad956236f159b0f)
(k 8 11 0x20e353c3f47d42b698591647e43d4ee2ab61dc73511df2c541fe7c2f73392342a3aba1e1fe3c1cb886e13546cc54a38721e5e6a9e178a90f833c80f0f9a88bd6c548f0058d1cb88052b069aa798e1ca385f7610beeb75a3a2b2611ae219c5b050fd354f01d830f09a26dea8ad8a99da87f2c4c51da64daac3eb08e9fc54738a82a17b1c89fc26df42d2362bf2021d3354f0f31fe03d44b1bbcb03c735b2f15b575))))
(br 152
(br 175
(k 7 12 0xe7a0181c941e8380185928b90a37e0f960206406f43c0707a82b07d51f47d30808fa062f43ea560e32eace01e04158841c038486bb8281215b4dd405cb44c4c87c59283abe8ee66560fdd021f1603d74752b07019b0860613d42cc3164581cf409ea1e6c31613d62dd421e48ca32878fa420f27d0f361318b932547)
(br 183
(k 6 9 0x1321618404ea0e26594156bbe11f10709250512fd2d000ae83a2c5e67440c4b64d879a8380f358f4f)
(br 187
(k 7 11 0x5d22dc4328af0a260bcc91e6a1d4fc65dd13fc20c67c1c0425e40983835b2878842e879a8de8d1bd94263d3c0eac20e121c59c26039f41d0f31067094ff086b6499843c7c45b108f21eeaca560f2ce1219c14c42110c43ce21d082bd71c59c25951c079044c470d6ca1ec201e56c2c710a6242e384815c404f0843090788594fd5c03c7d5b1f14327ca33f21d303)
(k 8 12 0x411c2d5c02263e097908eae331a36a0e9e188794708c3d5c03ab829066f15c2fa335488081800edb8800898f826124f91d3dc0863e217131f04c18428b85da1131f01f95189780aba6a7084f54fee96a7e3f6558144c7084f7dd1f8fd8c82b3107ec677fd959f01090779106120493dc4684c1c08355abc98f9e0d47c4a92f5050703c052b8216b5d99083b502c68052b65098f4f3d))))
(br 122
(br 187
(k 8 11 0x10d3d43147c4543c628d43e22a660ac3c0bdc7c43c54144821b150f3313027ab8fad48133e178dd388a8c8ff361e0f2cb9f21016ce016cf973e9b0f1315c03ea4559c0f9b0c4660543f2e7c041c1ad5c092b470af26771b07d42790cf84f09a9074d03e22a1af1862c7a89fd12f32b27c596f16f091c6cb072113c15a79a81f12f71648e46cf959bcab1f5944f239b150564632e88426f15090f8f)
(k 7 12 0x30ca832951f12680e652c60c4ed402a54ca9e0f80a9e5ea4d007d4bc8f899e87fb9054cc1fc998af720a89f611fdc958780d33590610fb903c7e66360a8f43d7f0cb194d87d883808074f16a262b8ae4fb0b3874045423536d4b503ef466101157f06626d843c9b9301b100a121f3d232c402839a2fe23d8b097200e321e1843d27376202032054f07570b))
(br 117
(br 187
(k 8 12 0x198a84c210308372291ce2ad37523c6193ec247f0799856d351c6c388184dafcb08a344a7f7c10eab38a3679bcb150090abead82a360190e98fe4f908fe4fd4ad8ab7f611a3527f3d470709a1206626cb620471a3eb284c791e1963c24210253ecb2174d4f01ec2108cab626146cb3621314263ca92fc32cdbfada68130f8cf808a851653553e4601e3f7148b93f4eca1087dcb0f1d130ca122105032b)
(k 8 12 0x26c3e2e37f254951326da81501a67a76200f51f0d584accc20df96404acb083ca80847824090247cc1f74e04ac8191f1a561986c30aa4153e0f2a09fe4207a67a5882a58998fe11c4ec41c9b6a09b8d2b6311a669f150332bbd17c41418cac1e6ec4198786c0ce4a7c1e540415834cc630487c4c159080506f0cfc41f88e80848180284d8cad340058c7fdf63cf8109fc959449f95050097fab47073d17))
(k 7 11 0xcc3c27c68756707d98a022aa20a80e03a4d3e5e6120a2a961075b24c4784855843cac7502f618b932a4a245c9807a9384ad0bc3cf5e4cbcc0707e0e8b6122dd44300e2e4f8c2400d86a48b935b03cc618b0f47)))))
(br 115
(br 167
(br 117
(br 178
(k 6 10 0x178a5405cbfd9c361783e69e70a07f5bc40e033f10a4bf65691de92a17e6baad996230bc17f08369b8e323a81e66e6064345e231d01)
(br 174
(k 6 9 0x136f51ee0ce8c04cd476543c14e17352ff670d495392553e14df0b899099a1963abd454f1013211d029f869950f01)
(k 8 13 0x5380aba6a005c40f10a5e026a6e538118ce686e23330b32306404ce6cfc4106cc8ca736d3bc2025e25a00246490140043f7850a825e6a009223a2343c85013571082008297819d788295e2e141234d63084468eb88213912a35345bd99bc156bc4bed6a068ba5e174bf6e4cea1e11927be2f0fd260ead63217e68fc0fda376e4c3eecc073a8a411a165f67217acd88db3b5db552116a16755b354f)))
(br 105
(br 92
(br 98
(k 6 9 0x25030a8926f527268337323816bfe49b7a9ae48350327837d897343fc1e6ea0d40c1d268a89a4799aed8150986c0d4404331a5e435951c66279bf9319)
(k 7 12 0xb32d6f0746a46a6a78eb61098181996b78269af589b1a9e558947504c63263a07be32c5dbf98f997ec540d4aa9fa3a1925426b6d7f4aa334e0c92a0c76c65a5e4331b6f232e607720aa4c3fbd185262fcbdc079c9ee99a7e82a0f318c2b3607fcd3263f66de80ffc9cdc683f1d0566fac5519b987897e1477eaae601e3ba55cd1bc95094c40c2a1376d8efe9cbd8d1923))
(br 122
(k 7 9 0x426b1e01601358f2702b34f49a8334d8d96b78160e64e1d1f5390aa2acdaf98bea109c85a4cd411c68a272108930d2b354d4f12b260463f736de791cc67399c82fcb0563262211d0115)
(k 8 12 0x13c8a5e00a4c284f1d1306a1ac286a26063e623c9c03abf25e6a9e05e6a1196cd879cb0ff824d996f48512d3898b4b78623c8496f316903611446f1bcfdca20843ec79013f6904f391ff138624a0a8e41513a6e38a104b9ade617eb74437e72ce085e4389bb798c30f08c4610d8b81b48c835630942f1b8ce2e6a9e1a833231896b78de2b360e04c0c714f0e29e3e81ef809a8c7fc7de90d45c62060fc660fb2f554719f5b31fdce2bfa9e13c637a0163233b)))
(br 69
(br 97
(k 7 10 0xff919064e0de0b47d4e48c3931808ce3803319a879e9188467d3c82ff71311908c831880deb7b480ba124c390b2f13a385e05ec35f21bcb479210e4df5ef7a16df44f21930fb13c1abc9bef43f359564c7d40337806fa350105)
(k 7 11 0xd6898183887da79bc032352a9e4204c0c056f013f09c710052f0fd354f0311f887d80414118bc3f46201696f1223a1227e21f601050046fd969036108e423a80822808186a9e3aef97b8030114919d80a869afb5f32f7302a3abd0ded2c7d54503ea9e1c479bd310e29e09dadbc3f6840be69e1fa6a152f475d))
(br 99
(k 7 12 0xdee913c84168016f1a40e7eecc16ad872439616cd46f244740cbd840c495e416b78ce9e032064f171bcde7eecc0086b180f37906f76ab3bcad8329b21015b5190953f19690c66a2d9b01cb070840313ecdbe5ee761e41cfa2f40403279080606a3ea9a9e5efb62d817bd1256c4905cd4840c2de58adc8326aa28322ffe684d0fd1f524c8466ab43cd6d1c213f2f41)
(br 75
(k 8 12 0x50f881a97e8e898187d0d0bfe428ec22540c027e0bd140a97a382a4da282a01e311e4e16b780b350c58ee29e3ea2296e8e421aba0db8c3ea2dbe843b9000e49acd97a28dd0355fd4f612108421e124472151aca89e3ea5e8e823585e0fb4a95504513edb8d23180c143516cd835691bcfa35050825e2d9be32def4040c77c5e6de2ec780d2f30d4bd3c1ab886a9ac63ea5bae419239f4356c1ac791e4e0e53420ae89b5ddb354f0bfc051311d840c9b152107)
(k 7 11 0x5089e160fb81c8517ba86f4790b5bc0be0d1c0a9e161fa13c5113b7b8e380596b080296858397a82b6014fc9b1845e8ec75f30140fd84bd1c2c4f1220646a7f3ae6f484691886abe22788fcd26582a7fce3a0a7e169030ff9d72a1bd06a0696b782f35639b01))))))
(br 143
(br 152
(k 8 11 0x1f97c581587e97838ba26388711f18b05fa0e11c3c2c4c31c1c64049c83072020e10682053520c461cb1c0a0e021260c490713270903c0398825e400f19830901276f0740f3508c24138484e04829a835052f5070aa1e712451a12269e0280e01c1604691dad24e1e248bd0617c2808021ae82ce4e050935046161783a26022491ca70487f4e3852f056f0c58e010eac2ed693b40c6042c2104bba382c88230f14e461209858049d0165e01049a93835a7051f03)
(k 8 11 0x4f3181083a797b89fae152b3074f03c2a40292e20ec6460980149104258c0104202122a0241d13075c404210482818013303e2c04a08120a0e0165ea925a8141d3c01d9c1fd1d011514e0ebd0480eb602e6a7ff1a60c1c8414e3202ce07982c4ffc1808e97a2a8cb4878191bb826790020e07c4c702808385938230f06a16032de3020d65e6a56460142c05232f50700ec08786a0e16269e03f2c0380b7e81e120ce0427f063a021e0723155d))
(br 179
(br 152
(k 7 12 0x3483e6b621152478e34c4c11544b4e23e410fa1e04c3f60402c202682615b0c2b74721290c21e05de1391f8f0fa1e610f8182d5b108b9411e43c43eb387f8f2c21e26321611c2c47186b51406b7b83c43d3ed6c988e05e1fa26b64784806a6341e51c2c118c91e133d3cc98b6024951c4908e7e45b1f916c5c1ea40b084124a01d7c43a9fa9b4505)
(br 122
(k 8 12 0x1ac3f6051c0e38e7a3ea084f64c4d18f3f37e1e9060213cf484e40f60e84460ad424d3ddf0fd81072e502408fa847958788fb9049949051675f303ef975217999ed4cf0e23e2a1159377cf41c3c058043c7d08c7adee11cf43c64c83129020c91c3c2c2041a1fa1284a3846238587a681e11c2449027743c942387e88e1e171e0580d4c6893071287d9322858460b08c0387d88e31c2c1c7d4f4017d931901f6d1071460e0f41c3f47d4039191e4a120348c1f57c42c2f230701a905)
(k 6 9 0x1680c0f4d0f40a290700107051329a01e383205010bd701f520f904c452105a0e8d0fd72501f50b071483d3e80f103d19f6fc2c3c0082d051f5070070b190fa923)))
(br 152
(k 6 9 0x174e2049a9478d16c127540948038cc981625284dee907a9057903f352f0725497aa8c141c2ea04c41e234e40b320284c7842aa87ed6c10c6b88838d09134f)
(k 8 13 0x79810707a3407051489e03005074f01ef97b8214f01eb81481eb8109ac793c09878197b92803d4828a4038fc3c03d4828a40c8c0923c411d89a785210824140c269c7a429036060aca18e344f08412060a262e0567e07d6fc1c033305016b4d5399520b052923770ca711946a1f134f00f899febc80fd0489a781c42c4d3c663405e0f260bc260f52f2099261a826a4940ca6b1e13470ca1335070b4f055d)))))
(br 143
(br 99
(k 7 10 0x2a1eac43c152102a03215f522d9e34bf87e8218b2d401b1b4e984803038c8d63183af5a469b18e8631f9b010458b84c7c49124ac0e1362359240e9e0080ee2066e18c9ee201da456878853c0f2ac058cd458908d2020637803dad896b5ab6011597)
(br 83
(k 8 11 0x936380905012269e6e02aa526460d65c12458f80f0bc586a71976301cbea092a43c0da413e0e12b23b1179a27d541ecfee838780384d883b131fc3505074f162b60f03370769e0ac556c3b0d2460e1f2e1f227c9fdd072b42f8b154551f927dc4a70ba2fa72327cdf741c3c0278edcbdad0060180646135b162a81f630a8fc838c60a8123e462c424dcad6403b89d671633b01)
(k 7 11 0x556c120e2741c1b03f54e3713e0e2e1f96022385497c828393e0f2311c9e6e7a2c5ce8e6900e23d8899b86901e7c0c8ca4970154f305e9e153521070ad2e8b028879d8cd8387805b102f905071301e0791b1c5807210841d0f23033d0de236719bc4150bc7c418c3cc1433c6b2033634e4d9a908388d22c0f8f3e9b057728b1d0f0193)))
(br 99
(br 167
(br 117
(k 7 12 0xcd2f5885ab6588c6214d49a9eb60953c8404c0cb44d16ad8064f215f50252d6f06a82c612a787e829dbcb66c2a43c4dbd035100c96b4b787141633a41e04d06f442079a022e0d9bc17e99c248f893c4cad0fe8db7881d5f50316b360eb60c8741cf481e82e6022a072c60200a482642124041721031d601c972c248febad3b12b64e80767eb0115d3)
(br 121
(k 7 11 0xb620878e201a686f1c87dab4b44100341010f506a691d09e5ee4bbe16df476208bdc3f6f340f0b4721f71b87ea38b80d0105ede21f75b2c95a00c7d8c9b90f41151245e041e3e12480818b60d15d3)
(k 7 11 0x34d56251bc3f718d845da61bddbc3341cfdc3198b08bb4c65a41895b4c8f34c0c2abfa27d98ad2b0574d8c27854ad03d84c4ac64744f268b418c1f340c4b5bc9e632b17698412b068258907159b05b66084b624315904210927355b160c6c41ea568205792e70f901f66221b10322f9b09fd86a7d80fb07af1831b10f3b47)))
(k 7 10 0x162020f024293b251240085d684711e2c2ca4248c91c0f626e14862d304d0b6b0065eed725173b23c13c5949bb989e27874049167e527f47656981f1322c27b895b296a093621227a66e448048189624a4268251dfc47b11777))
(br 117
(k 7 11 0x4f0fd08c2403f5c49a1e2c64cfe122e27c3c4f2108c6e1222d1e46049bc6826bf87e82416425fcbec1f0180646344258da42686806423f84828b9580f1089e030f900e43ae0284b28e2013d604b889c6842ca6e02813215f50847f2d87ab5c3f4bd0164c637f09174712407c48c262c07d2b631711a9e6e122605c240b899aa7d232103d3)
(k 6 8 0x1e5e91e2b0158c8c01918648e1e761a6f24693b497a0b498c8160f1840f268e6e34d5409b708e9f25023135445d543cec2353ccd1e8b3773)))))))
(br 123
(br 157
(br 183
(br 100
(k 7 11 0xf3bf788537b5c7471378869eca21b18881a2b4861abe53186beee0ac94ecfdc2d1b24abe0cc46dc308a90c35cc19a188a0547436746c8c8e2159d0555ec351771d815d92b5240f8a7a89eb5a86834e2989c5f638f)
(br 155
(k 6 11 0xb201fb1ce4ade7514738c879d87a03a1f6829ea13972a21d964e741190f39c01ad45431958e2305f5161b282769cbed94c40ae38e48e7c342d868410f10aa9241190f73)
(br 210
(k 8 13 0x61822b33a2d9643f90aa3295dd410f05c8cf787958330cac86e248acaa321e761558cc708f04c1b3a7479cc630328bce8f045ccbfc410ac821e27cfc105bfe7d26bf6594b0ed14208e6b78671dc80f92533116fb0c35b1243c5cd6a29f8e619a2889fba18151d04b3f198e91873590fc1fa1f7ade191e34a19b83b2b154433f5baf02b1698fbcc43199843710b75ec65f630d8ce3123a0fc758e0563a22599304b435bc323190d)
(k 7 11 0xf1104643c9d2d8551e1a2184360ed821aae38223bc19da7478864b0643c43254321f5a0d7308fef0f05a599d00f1510cd687b9856db015c31087dcea3c358430e74155b23cac345b2a83456269d8782d9243cad453f0b6e64511433f73ff))))
(br 143
(k 7 11 0x4e1fe22e64502b25770c6276708c4b0a821e0ca1e630a58921ee6b2609cc39608093a08b6c1f22730404fed9c4e889fb82591ad8084970d6c4473590e5820109ea1f625d7b7d863e718dfe4e65fe830a86399bd49ea77a18b90a9255c86824081ee6b215da4065a5c4c64aa5771b)
(br 119
(k 7 11 0xe81e0ff83b5a69431a46f3c0f0d81fa88793d422878201b5ec6530d40f310d4748c218c811430fcff40bec461f1d948523cf3d041190f2c83f4b0459f8202382313fb6703a9eae3578828f2ff19f827f70a07844fdd0c6188964410f0ce0c8e8885e2714b771b25)
(br 207
(k 8 12 0x21a29ce1e5719ee200f3987429a820b990a7e1f9e467a0b6aaca105ba2b0f0db89281ca0878fdc0d03ce62481e9aa2761cc3d061c364e105c40683c64ce1aa3fc748c609ce245cb2836e2324a0786c1b412733d4a0dfcf3943411943ab30f5a19e32e21a8721d33dfba248c398ee3a673fd16437121ce25c40e878a2694944488c2746d7c72cb9e15c76961c39b284301c10e64f70ff09ab67eece15c653f0e14602bec11b2711)
(br 87
(br 215
(k 7 14 0x191d27586512b5f7040bef0c82c60112c2043d5ffc1e2e607ec396735135bc748cf46a87d316708cc78e32010d55bb327f6fa620fa629208cdd313fb8515ec6378e3b91ee770115ec62bd8e3c7d06ebe9cc59d2c0fbbe0d978df805140dcce7e081bb906524311fc8fa8210d56670dcc943e86d2ce606d2d3dc2583c7051433a59cd82020cb041b73cf27)
(k 7 10 0x67e580211e78c83f1d092861b0f10269fd9dac8492b430efba363208f04c12f808430daf8e623631d08f3ccc947309d6501c10e71ee16cfde7d9c734f8716eb9b2b04d760e78e6c1011b27))
(k 6 9 0xcf04d6f1d489e84106e675cc739918c67111867193997b8cb72624a271942cb2b381a3a1147e4a638eece7f61b4b0ce4a2773274864121d7e7d59c101))))))
(br 152
(k 7 11 0x572501d1176d2c789d292b47488f3e8c37ccea588807b5858aa822f9ff4e20ea9441e10b11570033a35951f1bc43255283aa19fb85f0510cfdc45db1efe0579db494877697f0e21a0b4a1842c068e82ab81d1243d04db4395d1)
(br 117
(br 163
(br 192
(k 7 12 0x1d078b2c398e2624611e794823258e84631290364617e7ff012fb17e36131d4b0cb83014889a46e623120e88723112123a08f0c755173110acd25f84611a7bb2545cca42c0d2579f9b8ec8d85f611846cf34404bed2c216c93e1ed2288133f928a68e95f782921268711bb9052361230c2b4d510d0520e805bcc830f337a9061c7f704934568fdaadbd482467d1105)
(k 8 12 0x137a54c6302859848da9d78b25503696820784a96d5291ad448c0ed45d4b62889f15fd91b02225949d8b21fc944ec8ca656ca07881cc44c48c23cf2903611010c42203fcc4a4940fb01e296620361e2963a0e8208d878a59cc440d989491c48cf29053292511ea85f90b6470e223a324a5cc2c26918463a0fc8d5e160752c0dad0a72fc3cf888846408594b28af5301bdd4b012975a0d8410f3bf110493b812923310557))
(k 7 10 0xda942096eb44eaf868ca1470c8c6f5f1b1505424a9802374b1e1c80d7f1500557cf1715cfea55f00a2e058148ca3022290b23a51f011651b0155cfe0ae93d2279967b2cb4b1f0e5291e6206ca457190b0afbc189182b83a9e2e32161a43a36036d22e57df0e4783615997f036461b2369d171f01a322b82ca61c658f05d1))
(br 112
(br 192
(br 163
(k 7 9 0x2bb343d5d4409187834230ac3423068c8284a3108d079e3984663120c48c143f3367c439ab4827550d53407aaaa4b98460a1652398ca2718f6459ecb8827829490c083f9511aa690e1fb9184c57bf0ead6a20e42c1ca787886b757f1194911)
(k 7 12 0x140403464144f9bdc8ca61c1295c9c04a1f3da1b2b938ae67f381187ca8d19a2170e521c904c1873040da0928be4489b47da87392711344290f9043a2511a252ae460d087392713a1f63f9c111059906d3ac11c4aa0da74b4af21871f))
(br 187
(k 7 12 0xe44f1c74e4f1ff10ce70442a7bf8d705b44a426eba88059075f04469476892364eaf3214a57bf90f90532b432f7065670d8594a927f364cb82231e0a48c1e03fca6bc7526814cfb3e482227c9c5af4e0ff3f5e27c96cf925219d0a871e56ca1fb5c1e050161fecf15e1fe62520c89a1fe12d5499e132595f4124ca330a133f11573d)
(k 7 12 0x44274904e22871e069aea206d78432688b280ad70338e0531c0a7e5b99419317311573d086d1035acf420464527a1c83643c102af64fc4e53f305813d1165052721f0e4110a4815788f08f9380ba20c83f49089329fa186e0444b7248fea4b02c0949eab93e0d7a3271168cc8398424ea1c0d19380b27291fa523)))
(k 7 9 0xed7f0431127651daff4b1e1188621c09344d2b6503f10b610d8b9e8dd0544efa0f7302a3f9ff9fd94aef364a2ea36861cc2b4d6500573610d8b9e8ed53182863bc248656ca0d822bf4a3a40565c13b49d1b27158f25)))))
(br 117
(br 155
(br 158
(br 157
(k 6 10 0x741a3fd8a5828879d81cefbf8683b51208d8881e2080ca1e79a4a6209475fc64447f0def)
(br 192
(k 7 11 0x5284aa5310739e05bdf97d98a5864d498b392c480d92e681eae0ed4452b484ae6ae521e8ca4a0e8d8ceae221606c88b2e18235e37de118340b0c83752ae06d5c0951037ac03fafea7aae46520363f64f9669fb567a6f8741b1d989282a4d391105)
(k 8 11 0x1340fda68b69c4f2886cec2c82276ca084efae94728b74e41025646c540554bbf2bc66240a4ec4414c44100a227601252338ff20a22634e16ae30c6cd7748111b650efae947f0694ee51b150ca17fcc73d4a1672824155d7c02544a40db281aa218836ca01035459a962a078525b0d074015fc0551c3208a83f9fe1b28d8894a1e988cecf1ec480e44b4e22076feb4e52620a0f4443b290b5723)))
(br 186
(k 7 11 0x6246178814ab1a42ed6228d262ae174a04cc6c43ff2c831571943c650ca565e055870cffc15592505ea50b2379ecabf1e0a4cdef312ccb26b98862ae4a0155d7c144a42bef0b15cbfe0a18d88be89aea71185f1b14e4a56ca1185216678be160a494c4155c2344822162b814c78bf883682bfe0ab1173d)
(br 207
(br 95
(k 7 11 0x11114053d5719e2e1e1589a0d04cac5c6a9d834a93f95d29521fb55147aae420119e877a27e63551171fda34a014f55f941d83485022da041db881a9a2ea200551c93b00b72c90d1120402836fef53e04642ce17a05a754ac1ec19165b22842458f1ee7873a5015a28f25a95731)
(k 7 11 0x9a5600ba82b0f06739988bba8fa03cd843c16928caa7c3208926f874b45c6c2487892ea76222283c06cc4142502de8cf0959c2f05311911576b0ac3127dffbc195707f9fdf2c59c83017233d3f05110d))
(br 109
(k 7 12 0x7a1e17908650f10bf8d612f263d2322dfc3c05f25ac843fef81e6174b82889880283dfc9d0cc3e5d2dde17e561b0511011474a04514660a0232e0a01544f45ca583e41094bbe4c4b8288df9886d1a45e5ca504617189e88828080a0d63311236552831396d7fb3014044f48c4b88829881ab68d22e15970167)
(k 7 11 0xbc8744141fa5043463d230560a0f0ca7a439e19485fc691e840a7f9790424909d918823b9705ecabe2488c65bf25c646526a88b988292308cca6202b234b9712fbc041b398daa51d3bc04159499ab117a598c08151591856520549a57de1e029de12e5c4befbd010a42b4b5b0556215948cd2bef0f6759)))))
(br 143
(br 163
(br 186
(k 7 11 0x631181e2e920664ad6668231f09b587965cc0588c473911c9584512a926b62c03e35ab209a98fd88e23b084917facb388e24acc292958050b0089f0111c9428ac9268e0a6205cdb39350930b0cda67c3c2887c14b7a926167d648c1c02d08d41d2999c26922f81c2f92682e61e755504a23d53980b91472957)
(br 193
(k 7 11 0xca2f35981d491780994e15245f1eeb615835298b0a55c84028581b111d20cbcc8307cd9f282cb3de9cc119f01036d65e8ae6bd5752b4409782292d68e778618f317c83646233e2c8922f5b1099222016bd1fb1cb4822b147812931)
(k 7 13 0x4210b484f13587b9893491cd3b7a62461a49242a76f48ca79e27d7a025b036460380a2db1c2aa80e5e078055ef283e2c671194c0a02923f6b211c1cea084141d39878549fb981c05475733dd44e8280afee00a3f6350f8fe8a6fee5e1285e7235711048445ac42899c462338d42185cf1ce0e087557ace02e6a421a98b480f557323290b)))
(k 7 11 0x50100384998e2ea1f202809b88c750690f2303cb63aae2041e667f18810ab9185948673508c1fb0a808fac8571d1d41357691d4751b2d1a4162b988ea0e6cdacb29f011f91972941fe45c35a7257101d25199ca8ed607ee4a8e12a4c6e7e443fb00584019303c671fdde8568b4933596d))
(br 119
(br 163
(br 136
(k 5 8 0x1546b21084d6109586e441b9900f236f50a656a261829929acbc4173f4f31b09)
(k 8 12 0x716151024bc51178d8538497814e229cbe5caf1aedf2712f5319c3f79f0364a960124b7f65e21659d0b7a53b8919581f2558c5fc29358d85e0d0465fc30a45f6f913ccfd4c6c4409539648f01f61a09a70a212b24637c8591b4d06d1e12a656ca2c8c3320269e7421d53ccd6a2121ad4434090a21215ea2135ad9611c423091f1421226560298c11653887e118bc47e9e612362e11dac36178ac95e268dcc86b1d0d6d))
(br 167
(k 6 9 0x691662ed37505e2467f188ea16520f86e561b5916c109ab584b3a9887ee25a7cbe404ac08a5b0c00a5c09645237221992c1a9981b132d010d)
(k 8 11 0x1601236171e08ec20e0796c6e649107c808b289713326219a361f444c41f3325e271053b0b5b88412bd841c0cdc36519111b990b6d02c056d2c2166e00815b8eb84cdcdf59b3c5c7c5906b6805e1928cf4b0b6590701786364aca02ca6375e1b41da66f33620a636108856ba984958213ff0bc59a9848dd28563c34c8ec220816b659850716c342870c44a66181e092ff0112f319750d50fc3cc7446bc946e646916403cbfc6d5f324a034c40db95be56c61214b6d7f)))
(br 115
(br 167
(br 109
(k 6 8 0x32220a08bac53225f8f52217fd6c3f21050b1d67e6158862ca75b1d03e2e22f382605e1836be0f48c262eff2114973a2997f58351f1f88968a31011674b3da701)
(k 7 11 0x623d130847c132747ce49ff02603c237b6875193185022215504f13f1495b0178c88a7886688f494d2c470452d7fcc40bc77a4130f9c8082d012ff83c709e8b44c179c4f45a36005540c98978b4050fef43519211f0b6b0477a214fc4ea5e89e20a23221e8188fa29ca313d0504c73029e842311f910b29))
(br 191
(k 7 10 0x31112f3240898978482397fb38412ddfc2807e9a46237e3732498041f238588f5a19d7e122385d480b130240b172f906cfee3fb9789dbf1f9084f31b0923116b05f1d0585f10116c745c9308d2cc6a402c7e1e65f25f8740b1b2367e1e646221a2f4e6231107c7e237c9c57a37caf4fc6a42311310427e07f8130a0b8987f24bd088381f87fb653fd3a4709fe261fbd810b29)
(k 7 11 0x751288c6b1d434740d0e83391826641a9602238584608d9ebf2339908fb231d0b132463f0477a0c48c992659c052c231dbf031bf3981a3a46ffe2587400af9cc3b220d8348c3c624443a988427319cc48c1091a673c38928e60986d2c8c31bfa85c0db8928156f5bee14111b2331890264a230a613cf2748ef404c08124a8e33c469ee0985b5ffcfc9730b29)))
(br 163
(br 95
(br 136
(k 8 11 0xaf4f12bf56252e4a07ee8c2fca5c491858cbc89d6530b8280912dfd7ad5e04a89280938d480561110ec7fe44b08123e25f84635985bd233104c46b12f409932f4fa231105cf092625b07830a5c89085f490d8234b08d661425fc10222e51cc3dc76438988765fe55503c11b098813a32cf2a48408da7985672ed8570a206a4b636dea2ca48489f6a93b5e6461253fc760153c5c4c3beb210b)
(br 192
(k 7 10 0x130f2bc3e1321124361200ba33e91d798462fb08c16fc449100983af30b470ca4926afa8e24de50484d5f5cf0e4d25b00ae248a6f28224fc84ea41b0172cbcc8b0d4223ac0c98c213493f1090b0e61a269d8924d3ff08c250b58846053f115404aca480a9a7fec2388f8e2091b3151)
(k 7 10 0x1fe0a4890ae32e17abd4c0683b6707d3fef5ac539123e2124a0ff23e21220f6dc41f07ee4e158c8c110489a409d84f3531283f5a38422c8481e21164248c0f984a981f2531afac4d51470ac2b1f30acec9f10ac7cc213b230bc761b5f0fe360dec934752f531165)))
(k 7 10 0x1c65d44532f0ff5129747164d6012fea656035fc3380ac4992997dfccccb27c57e2445943f1651d96075fccc24abd8c3fccb8af8a238eca98766b3ad665f4c2380981008ec481604a442fb18011fb13c326546244409c4d882600826578fe88645acb20aae24d510d9717))
(k 7 9 0x1d170362f22d629054320d8986835a3b492248922ce7ee48898263a2e1a43a161aec59c248d5ae474cdc1082e62160c4347425ac4d263220e45c0bbfe82e16d65905117eb0eca717130d011f))))))
(br 105
(br 119
(br 152
(k 7 13 0x769090136b4403f743650b7900b310b8490a3ff650436711698756717c1991b6412c8fdc0e262ce5657610bd10d26771185640c2ceca161994c7665b49419d9664d10e3a2ea26464992662d1c942c0265471171f4c80d88166d6022e098d43517690b01a3f62b858ecb8d21f9ac9ee97061b96b7523c942c12698d3750cadad3253ff154825985997f)
(br 157
(k 7 12 0x25d5c6dca8bc470bdcdc494510bdcc1e70e1281d43399e81f171bfb08690f474bc41e8c83ff2a7f0a056339e22ce61f60b98f84761c256725c17b0928b123033622565870b5925d620351f32f971d10e33731ccbc3d072622387197f0d0a6877f07494679c2ff0e3d10a7263258919e7f8733cfe7a05abe6362db78843e31f303ee7e4ff59256599)
(k 8 11 0x625e16c27f4c83fd7f01a378e2ad867c0d184619f02e277a12d27a18407fe2e12025e2118cb9e4a809f9e8429fa1c511587e664f83849e99a1100eca3332048168e21c440921d8222020bef2c2870b65194659910eca122b1e4ab23a4152317802054061d9d640a22e159f055cc0411338e8681e784bd2398b5ab90e2b9470f7e142e23e261c49b0e359cca39f2d51170b97)))
(br 115
(br 207
(br 167
(k 7 11 0x1076ce42f96db49cc027b7925e8e031db69bd255cc04046fc25484d5a6f49573230f42f470814fc70f5031f61e63a2fd468a3d07982e1d188fd48f30769cf4089c87ed2f2321a04cf49573105428e5583efa3f51563e7a08d044155951927)
(k 7 13 0x1b4c82607f5b612361c6a109268de39e8924386cf40383d07d70c2920723510f23f503cc8fb938128ccc88719359e8e6154793eaf98798fa1fe179b798e730a483d5107bf1927113b3441fac788f03e3566bc23e4e6e0793f193d0230e05c0e411b956b01965250651b31e1c64f664ad17c3569191e40f311df59d841ccf4f2330e022beca691b276d))
(k 7 11 0xb97da9ccf2e090dd2a1d8957513e4d041f9aaa0c465c9c0dee662fced2c156fcecda324e36819173693c488a573c991983e1b46c3e324787c8f0ee64da32ce19b99383709673116d278900e6d2795374793f0229636b4d98660cc16a8bc8c838459c0fbe8fd48395279701))
(br 143
(k 6 10 0x7c258961f599d10cb808809380dee929e81b0f99d640a8b69e011d270f435954f4442e5c5687a9325c282cceb20d4bfccb0825fe66044feeb404010d7ba22591b276d73)
(k 8 13 0x8f216208a81b8edac2c208a93be89905c9cec3b056b23b0d3bd3b69056b2409da3859481d11008e5a88642c044946664d30552f31117273b04ed30c9116569bf81928ba85117550b3b29733d02e1a0542f2eb208ca41988b2824859484d3324888b9d816008881988b280b29025c482e6524445ced2e2882701c1011b10093a5b6be80b970ec1485cbe692e2a1041d8348c3a6608e644e0d197f6d7387))))
(br 99
(br 167
(br 195
(br 109
(k 6 11 0x10a582bb3a5988633e06b7351108bb4cec7334f8d640a8e5567f613a721fb4899c7f696621f464578b855cc7e4895c27488f83f573d0f31d0cce7af9f11)
(k 7 12 0x1de03262d2fa2ff441a2b3de8628119571059a57c08be5a608902ae089d8bb982a3080f98b485be8aa4904ace124447ec5c2ae6b216ec6be3995c5c7d07e3a428faba081769b98aefa7610ebce6348758e18c2ab9b842408aee60ebe888fa108ba0821573b6b2743b730d42588a1f7cf8619f075f4250a82a2ee6b32207654411f156151f7d34c2ae64181f914b5727))
(br 201
(k 8 12 0x3d117334476590f444343106287617d09222e62d9ba3f110d1fb0ae9e0d0363fc0687a2206ada7e3858823f7037ac076d226ab020ae5e6e2ac0f28575f5026631bab9ca0fe8b9f9aa831afa8f8c7d3189ec1888491a86a1b068b3943517552104d1206e2bc345d7e624173d110735755415b9120c0baa8ff43983890f47fa834f07c7da91f4ae7fa0e7742b9ea4c1afa8488b8af4b890e44a9e2215a2241495f55b2bcfa0344674af0f55d3c8495073122e37e527)
(k 5 8 0x39255a7958e0898d79a6148d2162167c8f2263de73)))
(br 152
(k 6 10 0xb1f03f50b1f1d0650b790aecacf34c2f8332264074469cc9320362478a14322d1da732ffde1384fafc80f4e4eaf086f3de13ab8083f57fd195)
(br 112
(k 7 11 0x116514b327ea73022fa589921ccc889fa8b86c889282f8892e9896358e83b8ee501d5103ad63222022e09eca2209a22ca2fa2f4c9435808a40fa883ec492506a9a0e54525ac445dccf400664d67a07ab5c9c19c94173207d190b6b0659f327a1f66448806645c03732e22aa4e7d18639eb9802fa164e221f71c420471e1c733d2957)
(k 7 12 0xe60e82202fa00085b2e7be9e8630b87e790461d94f4009f80880b2858263c1b7181fd4fc446c08a1f1b29120077f6c888d821bf88f1b28cccf7802c9d5e64ef016fa1882422ae04c27bf3c7d19d5c5749133de0d43013d0a5013fc792224597bc04be8653fefcf028b28cbe8067343d415b0a8b280f2bde0865ee22ef73013d5953))))
(br 183
(br 87
(br 119
(br 102
(k 7 12 0xcd0e86640d39b686e21e181a671e2a80e9e62b13e960c48cf6f41619b0cfc0de3c3cc0d21e181a667f6004cc39c9928ca39b69e97fc2836a68da5338e170dcc0a93cf0c661a4f85e628a867f7c0b056083b091e0fd94f413cfd951e04bc33f0641d9664952e0fce64a3d6d1b00fdb2928ad340485494da0f8a1e192f3e0d87)
(k 7 11 0x15e56059b412cc9b8392e871b4f414a98dc3d6181efc870f50f86d623cdc6b21e65b52f7fe1e213f232e0ffd0f32da3e24b8890bf86cb32dbc6861e8dc1ea1cc65c0b67fe7f6614b1c40d8c94453c3433d01e6c7310865b314b876d0d))
(k 5 8 0x65092c93b3112e1d8314b0e71c35b6be1c73274591aeca3927094162743736d95))
(k 7 13 0x10809f8f94ef4c3b7307604686760738e464e31c72460727a3e6621adb5e0b73a03c4c435b5cc530e4b84b6daf0012725b6b9ca828b29bc424995b08e7a130a21ac20f42409610f43dbd850fbaca98b21ea385491d3970c213310ad038872645b09892a3a5406cba674cdfbc9545))
(br 93
(k 7 12 0xec2588b6bea540a42592cc888520f98e4b02cc88939d803eefc2fb4b991388a55b55c1dbe83b04f8ec16d02e5df44413cbca836b74452c8f1d8dc142736ca83734de86a96259385a254266582906ce177a07aae43f110449d2dac07d2c1c4b110d975701)
(br 119
(k 7 13 0x2a6084f430377e1e70eca439e80dec817f8d82cfc1bd921daa1e9fd6e18861fd4fc6efd9664c14c8e2036ca7eb27aa60f982b19937071250fb0e16d61227e0b251ea1d640e9c5123721439ac8db292831c3febf1b2fb653d03f0c8b786861b6587996d)
(k 8 13 0x71959c645f31954c1441a8c6276e6056ce44b040413f343e6396cb2876a4ac85f30529173b10c6bc493821b06249d2db5f61c124160ff5cfda008d938ed27436d739509a2b0bfe7e4191ff3d0e6522ff686c0c90c4929ed244f237320e346023e0b83f51891c784a3c8d98e052999871d6009191f6790ce0e4b39d993d184647d8877d07c1ecc9c140520e0b7a0a4fc0fb5838c852e6167a762661cc91cc6c730645573a3ed276d57)))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, true), (159, false), (156, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x32000140000000000000000000000000000000, 0x9249789e00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.result

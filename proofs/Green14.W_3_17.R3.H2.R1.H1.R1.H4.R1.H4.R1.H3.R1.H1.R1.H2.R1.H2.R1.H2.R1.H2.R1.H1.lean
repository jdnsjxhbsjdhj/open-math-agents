import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 21229 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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
def choices : Nat := 0xff0643810168a402040e43068261784bd400f98341dd90510bd9da150c441fc261887c24f31186c490889389e8f8180bdf41c19ba450ee0a0e5ceef6ebadf6207e0e1a6f0790887a2c190ac86d11491074cc1b879363b6d8b9ac2d78b85d0972014d96713d37daa7444b7082ea58391bcc12493c54d722a79cada680f1b0d41ab3552922c398683e6495174472ea7c7e6565380f88b3bb64b84c4d13580c86212ca44e511556e7d48a3c947839308bea53cafcfed24e964de7050b1ccc421b120eace61af0d26062b3cc6c62b1416a463729ca2ac5c95cb6be5da8164ae36a996267599a96c733417956b4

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
theorem closed0 : ClosedState 279 (0x1030000108000000000000000000000000000000, 0x249609e40000000000000000000000000000000) :=
  (br 134
(br 105
(br 102
(br 106
(k 7 10 0x3a22324e0eb0c3ff5f9027a5890e9157c41c8e85a693a058178bca059a84e114dc48188270b4f2c2f5370169b0a02c99cbbf136144cf0ae554148515696840b4f8161f84cbdee45509ccb3c9c1483e47c620833149c823cf9fb33f0b65ea41170301)
(k 7 11 0x6a020047447d924055c5c1d08cce027fe19ecf669bad047323383a04c055c5ecc239bd300e5dcc938842ed054a5fe72042ce321d45c3d410b383a58695dcc852d09d4fdca10297ccfd4bcc509d596276716daabb170166cbfc06ac2900c9c16af8a7c17050100117089fa8012905c0e7cc5044d4bd011f502ea85f8527c9c670045c7d4058b828e88226d286a1d11b7b9))
(br 117
(k 8 12 0x67ad070be5ff2103a0c7809070035509d7c4506e40bc79785ee49023736647ae5340b9564f72820a0464c054d568193155ae4274d0b4b926df89e2c0c832795c8898c9a0b99263cc581f070a45a45693cc7926051e40549afdd18ea33d281d75032cf4a5ee5ba4c0b472a0e852ad2f02a485a184c5e505b4074464c05b38242e0e062aa224d8ba08f6c71f85a2e0b7203ae4412e414be6c20bb8f0297c8382a8a02dcc4829b935ab51)
(br 137
(br 106
(k 7 13 0x1908c290ff046d6d53f0326c5e0a49c44ac111796e350b0d4a4ec149aa4ccf0526fb350133cac113b0be569e23ee05a56be5986fa61ba4e7473610263ed401b08522d91caa3c3ff8c5f08daa067f8a04e5f656030066623b30042c0100ccc0123934104e332309e64123087435938f80611848097a835cc8749e6c27414d)
(k 6 11 0x2d0b48c2d3e807aa660eaf803d505a6aa10b31fb0b981918516d47db86d479782cc8e6138745ea222029d2088fba885b2f315546ac0b534dc5b16839322d058f09))
(br 92
(br 167
(k 7 11 0x51d510b317044313fe9617321409a503aa22218a0dc88227c0cb0b99f85c3145c050425447140b417f30310a3a1d45473a517e17140fa80c0504ac1f9398957f739f19c26e08a0b1d00f08151d51c94d0d)
(br 177
(k 7 11 0x503b7307547a44400d5876ab510914411052cd045c0930823a62ab7e84e82002fe6b6b92886101410305d4a2f50e6ab0a26615440be282e6a73412b1050a074bd42a80aae1414228d58485890ea880195058120485b8599551ff1075c18ca9485b4117e14d0d)
(k 7 10 0x7b1ec75b4628680693d2ca9cce91cd180d410661b4a56322e4840c40d5912ab512147b5d08dc93a42844d41f269a7660205be80bc50abb652acf4c556fd0101f88d9e281837a517a81f95b854d950d29)))
(k 7 11 0x1a602904a5168416719cfdc640d291f13909f1d6f882109fb8c8a5ec31c4c744f4a1059c5b87e87444ed03b5fd62e5a560325e8e1791eb941210309c168b8f2290e80b472d0d03a1a391f8513e121f9be0b1e43b2a5fa2cc2c05db88e578c3694050342e6c02e14345b8b908aebb27414d)))))
(br 154
(br 165
(k 7 12 0x3e720f8186da2f0c72032105e3e522a8771603832d2c51602fed09050f1421a06cc99c4f03c4565ab09007212843c270d34653d88a210f07ca4e404df82d09373be705e0aa105e0a1e0b835415b038150f005db2113c34d04510b2878a4e40f026fc09373b6304cbb18c13963e032840e2f7b4b)
(br 125
(k 5 8 0x12760c25a4a5f110892916928222396af8382b26808ebe0cac6d4d2d5f0d)
(br 115
(k 7 13 0x1b8f94ab8af00887fe1d7845af047acf79c54995c9487822d587c45a287f380e97760587a3e02c1d7c00e4a5ee1696060076325ca898014f7af9c02ee9f44c5426d79b6613d0583c055980afa0ec96544cb408ee82269accbe54128885a5ebe178152c0c840fab8aa2606b39760bc2c0d7c03898171d8996b190a9b1780e0dbbe747)
(k 8 13 0x22c6d83015c3baa2c4d8c0b494f77c02b137581150ec2505f64f525173d2d04ace17055dd8d234957c0c2c8b04c2a0300fca5a162f8b6260316706350038325bfa8570b5a028060531412d12c2b2589841c52d011c5251057c9607a7b622cbe5a329b44de4ab8221f343968983e8b0f4b77c8707f4c69af990f5b061983e5abe4b036100c161043d3513d5d4115f2d34c110225a4abe4b03db4f21))))
(br 161
(br 115
(br 106
(k 6 12 0x470b18b2a020f8b62da7cd985e0997eb6032a52238215fdd1a5f65b9516d1c0405e54044c098082dee80d99121893e26058c56c0654a64c295f)
(k 8 12 0x1cb192c0020e5f29f63259798c63ca5a8d583b0425327d22684f8089e529a6201fa32ec494a88634927c7f427c04a68e041c0b224a418c045c77020943c4295d04e9676a14d05b900602e033e018b33701212d01c221b81c04913b29250763ea50ec8d17143ae0f71305db32307b9480c98133b1465d011d8bb18a1ad0ec236e468ba4603d522ca2d1750c9865912dc10c8c98912132842064a196a4ab10c897bca821d314a48210931f3290ca898271329a3074b6f))
(br 125
(k 6 9 0x5d940f99290bc411ae0241931705c962f118b0251799004220b85f324a524b270bcb941104392f0d1461e034e5464b2d115f)
(br 110
(k 7 10 0x4585adf06f3ad1bcf1407260cdb4197cd3290d09c8e136a68e21c0ecc271d94e8f24034185270ef96c94342c9b249d7be29f4cdb36d16735a37982de9e29faa99461fce8cfdce622dffcb351b78e2b0c18531324e2ede9288820d78dbb4c48c1c3906c22e0a5164a16af83b1375636f21)
(k 7 10 0x172024cd58f89317082020f89c18635b18e66ac0ba5dc9080f8b59c2d00087ba9a4b28bdc94849b904e4947da98367c0084e0c010a706273e02dc908172701aea43af9685942490b4e41316cf81a18e7a3e12c7b5fe1279fdf13e07f85bf7c632f968174c9380f9e8bdc457c4c8430c18345f130724b5f2d0b851d))))
(br 182
(br 160
(br 106
(k 8 13 0x39c33c9ba8aa4a4887dc17c89893751570425e52d3d4d09e5a330cd1c129687c958c5550101f23f304e655405706ab323840a9a3b950dd4f26aa8ccffe4401f3c29e262a4cefa0987ceb9283d15009360980a989a2b5f033ca9ea3857dfa14f5f400ca814092504efc2b850f92d178d0be563b2982a2d4d077ce07e306932b510b534a6038ed3c409d341c5fcf1df18fb8304e5549c2a298c807caad7b642980ca969289a190ac3e95a8869f095ea3929a5a531723)
(br 146
(k 6 8 0x28c122fc28854b0509cfa19dee154c2aad8a31101ca6c69617c1ef683553dd55a317130470907057c68b9a872bea6026440925024138517052d)
(k 7 12 0xb7488d604bc118485a16c29f45c0a83e689a302bda6f97d91c8b4c4487d6b46f54482b83229e25ea24081703c614bed4c1e97b690a07612840a2bc7de725a8b24bc5405c5f7020e0fb9462ea60a25f612d7d3c1c0bb054ea25f920fa85170561131925e052dca611a642f118fd25044b60f1305cac92f1f724c2be545672be7518414e307890a5646578952fb308266a8e79a3172d83)))
(br 125
(k 7 9 0x4ea216c1a58610d4358b0e57e0cb45c12d46ac1052c44252f8bc183818853224a4b510a23b1717c5a23065e004172d03d0087c949380118a794a154d09930b54a154a4232d234192bcb48f84ac4195934290c817612d8d395f0d)
(br 115
(k 7 11 0x2449e008ee04bc2d0505fe0e0a8bfc16ac8903119270551cbc4483d5a884b0a534149891c29895107f46214d1c0838251fd558bb0209cc41e9480e254416e400c5b2601f3aa8032739c195c928094825031d8851792e285ac90061407274d230760980dbdc943b1706fb25031da880a62444632208db889009485e4d3c890954e0216df8270a1480e9915274d8d0d)
(br 110
(br 106
(k 7 9 0xa4942b01819b081a388203ce589440649c8f8a0ac025a824a0b4068e00d1f14030060e4e0141e723062a0929684125e70940b818d325552d0b4173753cc0d7d1c190089dc7ec88064bce5f278d)
(k 8 11 0x11a456e488ed3c3d00a84633b810533217985262320ac9e2dd150aa1f21f2d4751099270f51c541a87ca04a252698fa0f901214173d472d14403e544995327290a67a01136a68e0bd39696e6d94c99011388839b32885b250b61f27ea6ce138272387cee92229d18fc8b81e481e9982b07c898cd8c962a2f83e19cf44f37ce061fb9460887ce289ea2aed9bdc2f91f72f45c041f05517dd0f9472d6183))
(k 6 9 0x5053565e601cc40a02a9dc833d180eb916a0a586341298788874db3adc189e1060cc212a7aa8a413ecc0733a09f556343ea69045553230d)))))
(br 91
(br 210
(k 8 11 0x956cb1d28d35f978d609cbebf9ccc1384e9663a5df01263a5020868f89c94a560247d2d7c64134821bce032df215f0833210d9a2cc10d10e3ff010a9364307ce5e24dbc215f09a1bce12060cb7c41459be6fe2c183207c81b79082f03006de42120857c12f64246404d78be1e3bef205dd4c3034e57ca5258609cc192c7f21ee2584baf8ff19421af4f385df1d02b85551bdd40d0788aa5f217e9980f11f069fb583792d7a2de421dce2c3789fba2e0cbc6f314854d0d09012d)
(br 196
(k 7 11 0xdec74a2bc740200d511daf00f3878f6012de02076eade3ac6e70757c64a315a0c0e9c83a5617904079c112a994790ebda5dd806f39780ca5b784818151a84860b7a8c978832f208e1019795e12de4227e0d720daaa1a825cc08ea7915a158b2f2ec25bc040720cbd020a8e18349b6a8893c31d4ecc3333d806c984809af75016f1d2d)
(k 8 14 0x642387804010f7138c65f1901abe3ee910025a7397c6495f41979cbf767398c2b5f190acf6128096c2829010a8dbad01d4c84290a8e7c1148c8685a0acba42223a992521517c658dbc0100392488023b0b06245bc12e28094b69780ab1878de0dbb096deb91d834378094296318b4ee3c71c0bd45b407b90eca14b6f911726bb79d9ae0b4543c42fe70d2502a1f56120f68a3d8caf8378483844272f86948220fd7c340d092d79)))
(br 84
(br 203
(k 8 14 0x29b38670f104d6df414d6c116f8516c026c3462b116f7d1d0050b9d7410398803b935114b006189288b78a6319282235035b1fb05da0a588bc818c5b983f010b41103210a85a0b4be06420094402d881f54558425158ec169587c89105a36d830b10562d04a6c6298277d509e94202030fb065622de5e00b565e645a4c35ab510ba9e2b149846d1f392c445f00c0300819112a93d1f38b34900c2119954ba16f09)
(k 8 12 0x8814933516c20e8445bcc451144c6145ac07312e4d4452c19cc40d6c7ec0830fcdda0a588bc86a1a8179c966d28807bc9d080607d444214bcf9c9742023fa69943664fd898b7849720f10497231c183816808b1a14b091460ec60c44b629f284d615bec188b78e80b42a6316e6108b321b10825a0b7676a2b16de36806076c615888d6cf925a421685ace0744c61016315832f))
(br 167
(k 7 11 0x4c3202e062dd062c852397bb7908018f8c82d898489df381b790848f633012c2025bc844de449864c580e0d04840484206628a0859c2109191fb18639af1e8452b6c82b5f677b042aa16c84244c7400c121b264f906da0241ee6041d7240baffb6c1835030d410428205d549406750dc0d04dcf525b93096f01)
(k 7 12 0xbe8ac29f1c20f8132712276f2107c4e0f44255990b7321bc9c74f21bcec60aa88624da13260b849b7ee84a5898a83d1d8487b670b86f13094b0279c7504b181d7b1cd47863c826da453d1caf8c81a11738ce960b6cfce20c442e963f639ce7510d066ca83c98b712e4c847f4459098b7848be33a248b27e72f03))))))))
(br 137
(br 154
(br 165
(br 179
(br 162
(k 7 11 0x4450908c410a084b78451500915bfcb0d264c61681b322217f628217fa2442da2d957322a126e186420e29c2316538c60981c30251d6c2a909680956c11850472f0433f5c490861c7fbfc925b4218b992f)
(k 7 12 0x1b456645bca015162459142120a421122a21370425fe2842486620a28484365e1b62b12214dc30078520b14038b5166e2082d1802e08d85584ad983322a9bca07d143701f2c0d77e48ac488a37213900921ed1951c0899414494aa2e24653790a2811212d3b))
(br 183
(k 7 10 0x1f6348622a58424497bf84208f78a977050fafeef0d4960a7f21ee228b406cbdfe641377ba2fe0899d2d3cc45042de085942910c497bf9fcc28c7b52484386168bdd14f3392645a760892fbd6306e642f16c441a249fce3976dafe6e0d43931451145a421b87)
(k 7 13 0x116244535652643862473321b92c725a3e522285b0f30fd566410a28f80545084eb450702586010da9aaa8898c5d097f5b6508bcb2108664aa5a261dd141f444fcc31c9fd540153476396d4799043323f021910a91191cb05451f1b)))
(br 145
(br 169
(k 7 10 0x7a116d43d89550075d2a69d540d50512664483888780d3500e23de114329e0bd2433220763fb1211434d6ac15ec02a486c45a085a9f93cac44cc1e864bc2aa786e785e17e19167b2218804da98a682fef2b0765)
(k 8 12 0x1e8b2d63e01a3e2720b11787dda9f82159452b7b0fe42387d8acbc421e0c87e17c59d2b706828bae9099904a0d5eaa81a459eb29983d2f1cb5e01e24f4340c97a48422f0bcc431178890ff0d5e821038994e7bdaaa0a0ecf4450c843a326ccd783d9913090e58601cf4039ec4a28e5390fa227a67de1e2a18c4c3a4ae6466ca0c8cc7c3903f4733233344643c4b0147f21ee4c81e142be64990fd2b09236764c9c9b81f6d10bc5f41b5197b29))
(br 115
(br 195
(k 7 10 0xe40fef5cfa2dcc836ca264d8b610bb5bc350d4135c7d7f53388c5d5b2f0f7f0bab6548f8355d1b58f9ecb761781f2a17816d122f182f19005359d2285a7da80d3e99d053630464163b2f5fcbc9422dd83e32df0ec1a250fc72d)
(k 8 12 0x31dbe00a8b6a165a08b56ca1e8fdd8fe0a9ffb4758a82b86b600539eb07a1feaf31370ebc54bd2dc55559bf5bfcc81ea483d0d7f154519f2a2df585e05534fe1a5ebac111dd79287f111da787f95eb122e3968788a328639b8fa9ea3a4bf6d95fc4c2d9e89f13d005d53d1cf582ae0e18c1873d131516c9941039324798c9796e03a24dc82defe1e0b72a1e1bc9e1ee38787e88adf05d782f9cb19664029053cd174da8827f2555132d21))
(br 110
(k 8 13 0x3c0f2b077323326432029e878a807f823626ca0d865ec2dc4503865e86c25ed5b1983632129437a758dcc87bf8877b04c33922f816d40ce0821d3cf4feaa8b0b0fe4f11d1350b6be2d84e2c03f4acfe261283fcf5543c1baa8b22f4f4ad7fa4b42d87816b86563bdb1b0cdd80ec2d7d4d419e90ecbb30d7cac3cb41b22c178998ddb81e17c641f7a35db96ad11b631ac07bb4c57682ce1de1f963d0da1e16192d416178a78d8685a4586c8bd3c91acf407859b7f47)
(k 4 5 0x9bd2225901e2a2d05)))))
(br 182
(br 122
(br 160
(k 8 12 0x8f960c72c1cbc1883809220d6d0f0a613ed550a0e07e807c942f5d5831b897a3eeeb070105e560bc1c04198898ceebc53038ee0a038447d0d0298964f43c5408d741c352150eba0be46d159421f2c7f6c61780bcaee01c0bca028fe0e5eaa1e2621c143f93c34a63b012113d050114f05359d17e0e258287c4ac383f7e768a0461ada057bec1b6f09d812c39fea842561d3cc1c6761cff5bfcc917d4ff4254f3bf070ec333d050f2d)
(k 8 12 0x7a924113f03422020c76ab656863bd0f8943cb41f999383608c3c3406318be630f2d472f0b421be998a9a10b4534e8d21af8332d83b0f2d2f20d423fc883b1b8826228232f470f03fc495a028a1e2a29002a1028ff80e5216dc76a91254948c0c0d1c4140106ecf3b1c41674d43fc480e0247451122bcdef2a024a014c5c43cb42403cbdc13bd83d241c228cc3c5406a281baa8bc144703fe8e0a1b2203554f61ea004a7e8bf72c951c3ff01f2b057149070377))
(br 110
(br 162
(br 179
(k 7 12 0x36c606ef4447d090cc6d11154da15095100e5f3b70060f07b6199d60fdbdd52f48e045547466318cc645bafc5ee5aee0892152872e2404a480838a7bf284fc4095d6d1545a2114d4e8e298ecd988074d908c942f5864749b0e8081fedb2ccc2f99b6a3918664da98919bb343)
(k 7 12 0x1815034f9328f6448ffce207620214f21cce586425018b66c19490471b5fd006aa4da388e4daaa798fc8111b06ccd9674d432c6d1c1b07f6198fee7556642aceb28980c98b1bd8479b084240d741b099ec4490c461a13cd8188b33653f))
(br 178
(k 6 10 0x479d130fd4da03884c2394f264661f93a89480e87d787e262a0ce6c1b83a982f12f34f0650cbca9f346499919bb8ca5b1ddd6955d248d6125dd32ca2b72d6f942799ad741e3f334703)
(k 7 12 0x384921468c920e2a0fc0c19ce8662d05032dff6a4838ab08830553ddac00947acbe0eebc143db47d62868d54f4543c1074c5400f58c82b060cc5432a2bada11c0c5f11c0c642657f43f206438035fd00c43819ed3cc7e5bd43314b08cce8c903082062a0a49cbe23818c9f829eb0e402be030556d81150f0d)))
(br 106
(br 162
(k 6 11 0x48556d7126c0ecdce9a81d1515405140900ee201dc6560c131b89c45078e80e1536b88da07095505325358e99988aa0c8e82a03a084918229b0447fc47330fc4329b2343)
(k 8 13 0xee6e277b0128e23809479d351c4fc0c130241d2b1d812025a3b9040c13998e2067e2a80e9e80554b400a081a2855004240377230fae2008480101a7d99ddcc41b82a1878a86b1f9381e3a2f91c3f27410337d1d110132a0c2d601848d67417dacc4867e2d879481203c7dc7e5ea112091809d60a4fc9c7b1ece47b015f234ca438cc94408cf8d35b08d6741e45b3061a99d078611f4541037719))
(k 7 10 0x388d41b024d4e2ba108835977389f8710300eee03b883a519241c0ed1a8cf8660e2a101550fab0099ff2bb8746c549b00ee20bd67467074d8e8a80e1a8f9a6c2111a18ce318f9b880f72954be3e6491d017f53))))
(br 112
(br 158
(br 197
(k 7 12 0x69bdacad2e9787d044347ec53005bdac089ac9ddc83568477e1af3c0eba5fae35843334c97f80cd193286736d0ac6c770d3113cbc141790ccc23072df784fb0cec41b8b030588d8181a03322b4056da40f70294800a98bc6ccf1dd4c05810d1935)
(br 206
(k 6 9 0xc9f830b73a008c8f634a787f97669b51b20c6d13c6cc46a0a1b86f625a8523ee9fe01f737a96b0226e12023586bad40d496f15bc0706955015bef)
(br 89
(k 7 11 0x1bc83025bd7d42de38efc7d13bcc203812b73a06d4c095b06cdf453c631f5ec0f8898c1f551f45b477b9d00646039b966b7a3c61e60046cb62d83277ada7da86987065847dc37ade3899a31bd8e01b08072a5fa7eeca6b8242f056d)
(k 7 12 0x227d1fb015deee0c232260371c0c241910e36290ca78323ee34845c38081e38122671c15b419012369e358247dc990256f1d948b0d73219b51df6a9e01a06ef01c70d60d0902b6ced48b60096c325fa4f079876138096c00e38180a520029e00da8d85fa0d89f8c346744069d8191b530b6369e008365b06c64bf44388f6a369e5f20f73fc63305236e399011c70d19279d35))))
(br 166
(br 122
(k 7 11 0x498fd8228780da445772343e61b4da98839b104672073c3273903c0fc3875107169780d390b784e14d038070feed82d43d307e662d27514e6b42d9b8ec0ede01ddc1d9696c0e129e0200413874d00234c3a6826a204656a29e23ee03b4ca3c65394eee4984807f8780fe1450d7d4f1d)
(br 106
(k 7 10 0x3f7d20f0b41384e3832012300f091940c65dc2db289c1fbb6635c6c2d050b4b66b88636223fa2185a5e00c65dece5436aa8c9451f8d60a05e56226bd7270cc02aaa7c84311951b0663f6770ee1e0217e084fb10e5405140dcc1694801cf3781d2fd1853c1554148cf54d62c46427eb82f0f511d11271541d067a20465516d53c01f7e57938eaaf1872013f1b7d)
(k 7 11 0x603f64e13ec040dcca33e3e9ac1391404631d04eaaa2808e63a7ffc608c03a75af5c04fc6c07c0c645a016c41c2d124661d0cc0f260c0c8751605731c61e3f516d00f1de303f6a2009980251193f1b2f08a2a75c05ac089883b057d1fb00c031ad146b33cf03bb8ba1ac640776bbb667d2da917400d24c5ac5d115b096f)))
(br 174
(br 114
(k 6 9 0x1af9f989903a92e8c6111fb0b44b17cbf47dc01ae92c5d4f10445b5d2fdc70b6ba1b88f1848012700424026d4c4037601e6e020883ed656be07f8497b0e649456bc70377)
(br 106
(k 7 10 0x1cdac0c6b1b048291fb0ccfa3a5f0ec241497e8462be30243e998ea7938880d51f3edc23730ec561af186b53818c2198fd8d68e567ea23d9b25a0b48d840908d7db604030bedea29cb4232bae1acac81029d998fa529e5e158d69e06bc27612115ac290e88938d60f2048af6be35821dcd14fff8c39bd845736bc70377)
(k 7 10 0x588f8180a6b5f2041f8958286b5f02b986b31057d2749d21fe9e1b9acfc1545b4b70dd4c11c2949052b4f18c11938d63715a787f84974938f65fa18d253ed4330057cc1033f7318c292721cda3f61ec9c3d9387ff18724b23833031fb3f511b)))
(k 8 13 0x75b57437110df8c088fd837db16ce5a4fc088fd82216c46d4253c1a4440f57d1fb044061fdd8249f818080ffe35a801c3b7f801494fb3f696b0470ed3da6d425bc14da6643a01ac40f0a4d2920e125a66431df9ae4e3a0dcbcc6a0d6ce63690dca74453158dd26d53c0303da42a87f68b127b506d13cea1da423538ec9e34d69ff95a4fb5991a24aaa938ef18470300ec451006ec37690d68e060e348d2149a8089f611d3ecdc218703993f2f1b))))
(br 105
(br 122
(k 7 13 0xc6e4886faa0ed4aa81b6ac8a75ec06ad787b68a97c16829cdaa3e5ea16846663faf978067300c1455d506c6e2680e1deddc34118381183818150f3b92e8c018770347910370f7930f501476a5542e8540c1bae829bd150f5b029bd152d09014663482eaab48787ed6c1520f355198a8f817bfc882b0529d598e919d0054d15870f1d15466016748a638731d910f152d11)
(br 106
(br 174
(k 7 10 0x2401cc825c409c507c08ca87c240113af9485b1685f701035f03f03010e8224f320e63fe6fd030b4ac598ff9d8f9183fe297802220d5ac2b57889381f1393f8f602be0fcb6460fdacb7323f86a83aa06660185f1f01b585f0f1100c1b08a56be039d7b77)
(k 7 11 0xa42640cfc4995f828068700601299da91dc0602949ae68094d1d8710f0ee549302535f482ffe3e82751509197e749399cd833bf03cbf511b06732233b81b990e089bfc3c15cc8745b7e488039133169264d1da905150ab3601985cc11cd8130788dfe58e917e55ccdc330443c557b277f))
(k 8 12 0x38932196d054335669a4c31510d5346cab0040f73bb480c6c26c0d44288043c0882879d5802f2804fd56362a2f80f7b711cc82f8492dd466e1ee6a7eab622fea602232629b09105088cd9826c0e64562c4c9480a4c84e671626544a45420828115129196d073ad0d332a201161917302322a383661220a4888a8949c6089fa98d8537d04e06461accd7c35c886a19cadb81b51509226a47320b644119acc8b6a61183fc7e198bec19b39151117f2f)))
(br 91
(br 196
(k 8 12 0x300c18515dc09bba08c801535f4743ea69042465057839293882121e0c5cc0ddc54341c2e6050d4281aa22a194060ca7e39e1a875cc0e9a1aee0682a0e00206363683a0a00206920e2a9a028cd3107ad09ef08b61731622a608c8682505a2a238dc5b981d1508e0637060d8725b168af7d68272384592a3818d81c87bb8a38300fbc9cefc34c8b43bcec3c01fbc3c4c7454398360db3c119512f)
(br 210
(br 110
(k 8 11 0x6ff3f32df818d8139a8cacb64ae81e683b99163da5b043923a7b49e640c3bb4f2477bf1173a019f8653901f493998b4540da3804470089b21198072f4c03f511b4713065628da381df81b01c244e140fb9980e68998193bf8054ec7c1a00f146c330731ff6f31f03f1f7321d3c1003cf0d08ee60b4ec343eec409d446c030d2901b65369086619819389210848919d1b36465330d477f19)
(k 6 9 0x76030900369e48121980ddefc01bb8249c54314080620a39626d0109066ca3a0ad94450377190d0140d77034cd070a45a030509ef))
(br 110
(br 174
(k 7 10 0x2da98b7532f3013928a84d4dcc530d5624e47511b074cf00949d2204264e4735c10d022032853a496527009d3c12104e928db1821c1678485bcf0d4700f634c8de2350d81194d90f511d7f)
(k 7 11 0x18d4035dcd1da1d255082484f460e72a200f5139c90d01c1624e720ea20b426b7bc130ec5207547bc3db454db09ce4db0dc152739ad11c851d0e5821789493a88271d00f27150192802bb019fa98d87d04808b65fd18d751c51208074711ccc5dcc8b40e0397a6371945a0887c28e633ccce93543c766c095443c65023c6a10fb107277f))
(k 7 11 0x3b0b6bf23997bc2885e97f530721261e4a2a4e04c4464088c9a8680a9386f78c64b01d73d702f48289388868650dcd0221bdeee558ba3b0744b3b050c431ad01400a4889317f154d07ef38c417f00b02df63f8da05038aa68ca2d3b0d09))))
(br 84
(br 196
(k 7 12 0x35003848a84c9f445dca96b06f5266d8848fe808ee04818090325b48ee326993f661dc460c54c5bc16da58c0df12cd31a102acd310709ef20c0601c586fb11901fcc8b5be2c3243c1c63368e8b60c038482d0f0b40e02c7de2a07e4672512dbc0faa8edd88c2392646ea2078013f07d98b51f5b16f8b18fbc19e8fb4ed5b2383f0333831b2f)
(k 8 12 0x5b3f1b4495635d9c6c047ec05770491b671256c746a9460c320760c53370e439093627ff060559d4c9c19dcd4c646cbc3b988112b259780416c45bf496d20dc240c5b2240212404fc514db4987811049bae8a86663178c603de84bb3e00c9848cb781597888a61f412022ff022378adf621dc12de3113316534197ae85e6b9a03f62ac62441c150571c1b0ac885569aba109ef))
(br 122
(k 5 8 0x635bcd010c6777b1b690770d15eacd553b848d818022e8981172c3eaaa77090315)
(br 114
(k 7 9 0x2109035dc8a368428ad201fa999010cb21008481e68e238806ef821c45f8366094ba03261788a2d714f86203848bce3b7623201809030e606dfe24a24427e28a1944c1b8096810e5b581aee27c924240ea416d944c0ed9e5bb309035d15)
(k 7 12 0x14424154554101d101855010833a060182a968080c77139da9073313881a28a836a7904b1712c4d67420b68d49f06c1f76acdb1d10e3ae2c40ddd146434368c86c068c89e360da4d88321b3506d1315304416d1901cc145c8832b14f1b5d2f)))))))))
(br 139
(br 102
(br 182
(br 162
(k 7 15 0x1367e170dc0fd57ecd4433fb17ae581c432842a17ae5c29427b36064dc25670d5f410c0cb7132f10c81d6c2a1f0947a12c2cda3979060cb383e6070c8f855c41904c1307150360e191f1062f5259b1d27427aa9a8d93395626aa0d61ece57492505e6b2183a6c3342388e29e197501)
(br 146
(k 6 9 0x98e82f4cc0dc4131daf09a5527ccc0c3a3e0c8061247ca5ac5e8182e11294313e263a0203cf4ae190491f01204f4a4097141b351700eaa1f710377)
(k 7 11 0x1c8927716d1c23ad83fb41d6dfe48df22f11368f3a6e06040babb8e83b99d981868c81383a7c3652138c81a034fd0c070dc37471b2f03cd2fc77371242f752714250de83e41c519f08a3a71ab075778d0149e621a7a2841c27095420f3e1d44c2b6f43b061e9d7ca5fe1f562344c4ea110c432303ddc14340417d68b60e1c41c71519f0d8ee710d0315)))
(br 161
(br 162
(k 7 10 0x22b206d08b2ba068045c1b1563e5226eac2ff5f126d649b3121284362387dd4050c1f8db6442b386f063e078cd1c0460c943531e0cc75f95f119ace039bac8ce2519c89e119f2cfcc4846f1241cc92481ca417062920e9b9d012f0621e3494847108996e52ea11c7c892905d6731210371)
(br 146
(k 7 11 0x6c44ec290d8183e05e2c92360203e763615bc33e4901092020987c6e1474010181e225c971f14f725cbec0f174ae8f8d8639247c041f32e8490dce80e294e5d31014177f105e04032c85d74d4a5dc0062e3311131680893819422cd041404a50c0993801390371)
(k 7 11 0x10c49eeee4595a7209c94393f2fdd1802394106e5e642b78372f322d7ee8c0f98084e728207ce58642c5b9da82113104a403da68c694f920c5e48b2619dcc63e018045d2dce83eca524bc3187c6c010b317763287c6c40b78015d1b29770227e02d80819f8d94956112ae5c7d0c569fa852de07c825e20d29f37e858b1b2fcd)))
(br 119
(k 7 13 0x3b8ee7e007880b59c40ee4030861ee7769cd0e20695108e266a1998666b07890ddc64bb03c5ac0f171033a3390cc040d9f81a18a8f8030d20f177016f0cc21b48185569086aa363b8f80dc94802389d20d431507403725a3880fa2af88d21d38ce83a69a1bb1c43c4068a27e27e5b9430a4108a283dad9425ea020ba08210300f769034511352dc151775437f)
(br 112
(br 203
(k 6 9 0x1f9fd75a45d8a735dc2ebf869250dc3c46b9f8d10fc9ba78ce0f89b92ae8d979ae5d19cb71a4f143)
(br 217
(k 6 8 0x116e41101ee6ebafed200c3435cd06a2e98948033519b977334771746a237200d6cea9b00c45fd0c030bf5d12b389bbf0c9190621377f2f)
(br 224
(k 7 11 0x3fbf00cd2013704c524e5e1a28ea26f006ee1a3222cbd3e1dc6434de139828b690036b3f45808de68ba43036066a0d8e832188923e52ef720788c371b06c64bd0dd1c3a9f9ae751a97e895ac1beb9d45b35430106b6a20dacfc4a12e58316b114026a1ee07b90c5e35376906c25cb04a027a191d7f)
(k 7 11 0xfec7236049291b1f10ba32148ba079a00fd0f5d297f6b092450bcfc6c064fca5fd0c047f0d86474cd0cebacb002d61ee009bbf833bf8493f010972efc14ae8d4861ee2185e26a24979b8db481f290df7629cd019c7f341e4a92031977))))
(br 105
(br 224
(k 7 11 0x9e8c062a0013f7051500c64340999a3e098f88099b4607f36d4030663e29013f006262e361a4041b03004b40d8094dc8149540624014500c0d7508e1f0f448068a5fb8e08c6c1aad7aeced21a87b6775013f0f63a16cd4ea1ecfc6c045c33ba81ad3ec9faa3471903717f)
(br 217
(k 7 13 0x61a168ea22884ea5ae61d44c722d80d58751300a025a1a2acd16c221f8b611b7290553f012db90349b0cd993600cf8ea2a1ee083ae0e918fa8343a8cd98ce38a88465fe1ee03a6c033a8ccf9af88751d0427519b32ae6c230d03e06019686ab6008880f1f9753ff00d2f1350fa9a35cb003918797a99a9a35851d4645117f87baf8afc912450d421030bdd4fc064440c1f7571317f)
(k 6 9 0xb90d8eecd1c45409c4c543f534ab034ce7132eac7cb92d390321a04c56ac24aa99c558f1558d8053f16c4c0f1a96dc8081a0e9181ee9f35f108c325581a7fe6ebf23a83dc3271317f)))
(k 7 10 0xbaaf099727f3f904c6425270eb8e0074cfc149f9880d8544d3c414afcd5bebb812838a8193b00b78338f89f49414809f8d88e7d7f2f04efa01b0c89c05bdf4743e84602be80b7bb82a0c82a02de0c8323e131b2fad))))))
(br 112
(br 110
(br 162
(k 7 11 0x16e1a34d746b80724cf037b7ae1e11e3f28e01b7a73710c4320efc7319230020b04b07977e05804f435190dc501ae65387423193514e8e1d1368e1dc929f4c9b1d86d058992dfc181b69037a28e6ea21b8cb5d14e426e5386ee8372ea180f0d084de9c7e42ea9c73231ee98231287df8063201f4e4221869be894e5d085162e8474f977e3d9b81)
(br 178
(k 7 11 0x760106101350ee0f2c610fce49c25036dc03009a8c80a3705c193fa70dc13c3026d2139c92d181f370376b3f05c373fa719c951c0c0644e3fa276a20722235c1c5c029799cd74dc1a35b386a4786852212396e720137a71da783bbf138272e838bad6ce01b4427df230d6551f0e69e010becba067e1337ad)
(k 7 10 0x17629025011744606c2e634c721dc0b6803e49c8dd206c3060f82c1f05c08685e9090e7e338f8184637124133093b983b2f30dcc4c33a4ff47e20aa2da026ee12408049e219d938467704e68a39f9981868c8432134802484b453bb94a79e81a760a594651f459a41e8dc2c5e8587c651c0fcdef4110df1c24371f21038f)))
(br 114
(k 7 11 0xc311bbf8742ecdc32cdb33f8088a0f09b9da900cfe194518e3fe870f012b0dc1bb5cd86b8c4847198b5c04dc4424334941cb75684a22a7e84cddac0b95809babfb68217506e42366b80e4b9a0306f21481f03210dc290509cd20dcf4a45715dbdd8e170321b906e29c7ea405760240901813094e6892098481e3d03e7a560f808ec9c650eb6b451f031977)
(br 146
(br 82
(k 7 11 0x63ca210379a06d24fe43fa6826db26d7afe9e426a07dc2c2704f0b173d351d18c35250444b2a0940d24136431eba64f00ce5cc035173d0b130763e521bb48163f902e17ca0b9081d1bb81a3b98e05a78361d256d6b06e6a149e83a727f1179)
(br 94
(k 6 8 0xd4030d25fafe6c21343ad6094f04f1d6b1ac24019f89a512fd439b06a2e2183fa4a9a00d84620585c754419058a430908263ad629e342107125acc42b0adac2b3b354f77)
(k 7 13 0xe8c4350ea68d2058ecd8192a928240b0302c120c88db70b254f334df0185a6bb851a894e9eee4d8121b4d26c9be55131034a7b590d7400c2c2f1638c9386d7f6911032552b0a4f40b0377351a41e9a958ee0608a72d69b0fed6435d30d8e348f4064de99fcf6c519cebdc364dd99c812fe229a04a120e3f9dc1b790ba9a2503f69c2444691fc2c038f6b4f2137)))
(br 106
(k 7 11 0x36f21101606ee3b8c46a3c96c384fda554040966f6c721a8ee4a7e0bc50550fb48866f5030181cd024463312a5ee19d9856e61387544794f1103f6dbb04c2433928ec452042c26564e6f914236a46b661606ee3203279331b0ceaa1206d0b1d00b59e60c2b848ac0ce29450c28a1825e444430027a976b9b7f)
(k 7 11 0x38472ee0078f9aea3bc82208bf80d93fca222fe92d215811293d02c0ddcd40dbc809071a5ac40b4cd50d741fd34d4568dbc90c29d3f1c6b8fae9848888e6907c0ddc844d0730334b5c18696110877292a5a404e635c1b68c21f1fa0d3630a681f80b58253c6c048d26aba1f987c122189e125fe0ac2b3f35b8b83f22b4f35778f05)))))
(br 127
(br 110
(br 162
(k 7 13 0xd9191ec27c604c65f40c8da3847331d44d846719e34d92313d41b4701f981a11b2f71a03d1c8e7c53f47b11ccf3c2d28c8e6b0feb0fa6a1b3a898587a0b0c81a94bd8ce1f120ea5a3aa843ef40f1098f81e364206aba76b387836268e248266a2fd9c3da63c098360ddea15941bd9458081e1303fa2bd3d06f421fa42142421e1f6957)
(br 99
(k 6 9 0x560c692ba482934e690e2a02e1d7f1f162b41323150de46323d816bec389c7ba8570ff0fab7c23bf0418b05abc385daf1dccc2632418de37aba3ca47d0b371b)
(k 7 10 0x643594c781606585cc15830650e362355a1dd9422ae369e7206c1408e3c170466854943615da70a87058b0640b6d0560c411a7ac771755c446ce41dc9444290c81e2a820b922410f1053da302c8b3495a61158315c3204e1c55bc098335a1e68702e9b82a86cc14b286e3e921bc6cd162941571b01)))
(k 8 11 0xae1fcd45c0e0ec6fa4052362215dd4efa5dca107888507749d3023a09aae3be9078bb84ae3722e6b42ba3c5da44115cac211a9d83c5dc53852ba0e4a82b491f0d3ae15bb988ef6e220ca1c14a485d91ebb71771050b41502a265b0e3eb48267503cc1f571b1d3641515e1e921d852560a758f0142eaee215c04209d44a020e015467a1a4f71a02037e5511b1291e57052b111a43a899ec8d1e03e521b8d573b776f))
(br 162
(br 82
(br 154
(k 7 11 0x5c0e6f0543404dd435e415054151b6f403890b0d710460e0f98221248dc8adc22d3c45bb7471b5a448ee90c08460d0346d1f50ef44a71f947067890472efc6750c28926ed208e146d247057ccbd0fc490e294e1756cce33a4928265394e16210f224a5d4292242c672103712f)
(br 161
(k 7 12 0x1a04435e40634e1e296f31c0d1f033ab887a1ee284aa20f495420ed0b9603495427b8a06c441f6923a89fa813212484a004f525bcc01717305ac9004427b4f361281e9b8111252a20e11844233b0427a231d4366f4e0f9160221a16f2f)
(k 7 11 0x1bc750d7909fa07142df93a61d4a20e6e5e1b454136bfe0764e98cf7e6626f14a2265ec201dc4098e836f203b884dc28e918131d3c80ee2621a2ff833cb2301b13471087cfd41d9e9430a0699285233f12842250c6823467eada5080ca15b0729c7a50c283d25819b2f0b)))
(br 92
(k 7 13 0x2482062120204a0c084f8d4b8e6860065c1f51ba1867090e8130913c76352e1d5cd0d547fc793310409bca5c753fc8dd0c545c2881315757902c04d85cd2e2a3a8daa2323a461a065e4284048212ae3cadc5080823151d0d976f)
(br 77
(br 110
(br 161
(k 7 11 0x1b4e043a23fe79251425f20048d04083c2420610d09e8315b2048c6910c06dc00b3a086a8f76e81e6b61980744972f4c0456d754e239181a3441c23224b7e03e52021300fd21651b85003420a7b48f35108481f21030d2220ff43ccca3ea0043cccab60083f0fd21d11b37)
(k 8 13 0x131ef2c5d3704c64136fff96bf0c998060a30a7e3626c20d942189a9e764094fc5b62ce0d8377e109a8650979132446a3dc28ca32208c404e78360921104226a7f64fa949fa86bd738b980e315bece2222d93f4217141d35d8f08e3284818065f203f851b7b16ec9625d670337d0468e09a7350fb3ea0da38173fb095d3c898580b858186b033f028c888adc0d741b7916d0a289b8b7d34285b509b827967eada5fa166c5f72d8c4f26288c782103193543))
(k 8 14 0x695b0b8129b0ae12020e002ae120c50d0415d7425c41f09a422a022423569418f37082f29702113150376913111c5063c01889e4004defc089bed84abb78030ddd50c558fab838b64ac6b670740226160fc514c175430008f9c0b346e8626c7402163eaaa1363686710d5e4cc36a0812973355cd92a858084302f84bcc04c742c7543c115170f6131d1046a09babc91912208541900c56f4158971055e4013b5629a889b99e7215698f0d))
(br 110
(k 8 11 0x19c511319c338ff90b5c4d9085d6b4733311429fa3df199c7511cfcf2018f266160f313230b612286dc1a3c91ec9220d0ba42124c49fa6907e7ac3d059c154ccb68e306ccc3358b7826242271e0d8040d9fee5801cf22cd4d90f037ae458b8d2529fe1fe1e4f4ea0076491218f70841a9ffba08a843d3a87a1f4e13d059d6c109483e2932c7a421e331b6d53106809221a43e14cf1181f113fd371bd157)
(k 6 10 0x2497039c42e8481e3cdc794b8713486e42271e0b82ef20226f4e12aede1367a7e23519a5c1306413157100f5b1333b4c7826460b9c41709570d)))))
(br 167
(br 82
(k 7 12 0x2f001372f0745080868025ec24607c8756d7d0a20536ba9e4bc2c540e9c55c1f73acaa3a078d40703710bb9076143662e6703bd0f87207c0c5485359f42c0300a5fba30ee54fa177a0ceea0281de87c85c40892a2cb704c561aeaf20723e5200ef4111f21698f)
(br 87
(br 146
(k 7 11 0xdf0342c1bcfef1e31af2103fb8ff45ebd5c04243707c0601849081605aa8215709017110205eb2bc9b0089aa8ae123a15c04da1f4176cc31f309e0a45c08ce570103eae06421893601d5c060457373969)
(k 8 12 0x3c809af0110e021a10821230f33061c0d0b2f1908c1d9187616da01df18ade48d2f5e3c879230f31520201c687d792387136f0cc09aa85c130b8d4b8af098e91868a95ebd0260a55519e8ec1f3461c67bd030a7b30bdf6bc1e8990e37edd790848032f0bc2c6715006f61f0bc2c02c359c56f4019788d132b822560a42e202676de28cf48b049d97bc8260f818727b09a28391f29698f))
(k 7 12 0x228082e00e9a11984add5e43aa882e9e08c1cda3af0815347430aaa84430305c2404547925c25cae147412056ea469779156f02182a68ec410309039550ee2c0642d2048aa3eb6c284305111d0867e028864ab6c2d5421130f01412ae05c1439a6868883e86aa8574f0985086aa6b4101b9)))
(br 172
(br 92
(k 7 11 0x21979945b4185de8c017d07c8d8160841cdc6d0c83282189bc4a20f02188134602eef460cb1aa309955702eee4626a182dc8ee3bb082d84908132d908d85b09cd5701b0f71aecc056e05976f)
(br 110
(k 7 10 0x273b032da2dde5bc04de5bc6c041e4e4026606c044c3b8d81b0802938fb24138487dbc089e4e4105a744d56d8798087e0fe8c937e1bc84dc0c6d5c510bc40e1561072660087b68277d018e46c2c7f10af123ca341912504499133a78660fa3773d03e120fb486f1f03e92418b77038f)
(k 7 11 0x1dc121c80d46dec5ddc0e045a7a403eae9208cab880fd795ce45d2b81b4822025c41c0497f91a09711777058f20c8f0362e093741091093714613020e05ddc2bddc0c01bbc7831d1570905b9004cfccc20e023b792de5c7734819bb9e80fa4bb81c4c784100bc8760313d058d03b080f02ee03c04170309576f)))
(br 146
(k 6 12 0x220422f5e017906c0082ed843051f30088b82c390b480d0b03e68a4a8582e05e8d2a3f24d211384201e022e16aa2893c6c14743b43f07aa80a18554300ab30d0b7703)
(k 7 12 0x11201ba8aa170ea9e60d7cbb82f3511d53c2e346983aa25612814059e47545348c39814ac18545cc75054d43234017848cc509c3bc2865632023872bed8096a4ff0e8290e04ab908771d1930401aef6a732f3010e83f449b9b484138fed4024fdc5e241e75a3c80175770eaee211d4f26b010ec385b1dd98752b0d6123156f))))))))
(br 145
(br 122
(br 104
(br 74
(k 7 10 0x5d8720f9a5244380a0d1f69cd0105f079ab9580a9615f34a6050105e9206188bc60abb7c8ad0ff4f9343ece46c0b8148f4392a9cf48904de16487c38988901029c62f253441c80a6919f88a28d49d403429284318c3a3e9c70958e4079d2808028903239f15)
(br 195
(br 41
(k 7 10 0xa92b8564f2982857090b8ac940185805c0c980a5623011f5204013545109030bdd05404e1c162a561642c0c5d1583444d69180cf8218a8b8d55482b2286468ac5c142b848ac2e4a30c0421d4afe82b0a460ea868508c047443710132223315d4d)
(br 30
(k 6 8 0x430022a54858b805816022f5202a3fee202c745cac1400734245605809a925c34545c941525cac078a9c84d4f8a80809250323)
(k 8 11 0x12848182a1282f4e7a0aa3c46657390942e0d862160a07220249446928b80305c687f54d09a1e071e12ac9aeaf4e1a1760a98a69c82f518a98050774f6ca60c5be4e534040fe891a4a0646207540a8ec883a31590131ff6ad38314d230d37425c7fdaae20a9881f3011d4d052b182660f0ea262687c3801a68aa28a93d0ac1703e9cf454188ba0571a905c0571d50bc940c2c0e91887150e95b0c69390c45e06360a73e6221c540f9a794c72df205524150b1d4d01afb)))
(br 206
(br 30
(k 6 8 0x527e60245ea4592b0a426888020b1721d488ab9062521602d3454ac144d0a4ac4f90e9a2a02046356a026349459170323)
(br 41
(k 7 10 0x2c805a78482ae22f910c42951031039f2140f7714da903ea9f110c564ac2f3188d2f144c4444f8182a1d18a684c8ae8626e84a17055c536a48106c850facb82d3c05a78553644408fa82a1fe14ee8151d1aaba629a560a0acc407d4bd46202a60531f502808e88d09314d23)
(k 7 12 0x2355c59a71a406ba18829f9817888ae131a234bc5c47b8827c6b881ee3344cb1a622217a709a720c4440d7429cc53c1d4d055030b0e455c416442ec88ba25592440f312449418e7ae8881d4f13d023ea1487fb74310c40c0b154d052b0562473c0cbc031580e9f88d8031bdb0aa69881f52f5188151d4d0123)))
(br 217
(br 41
(k 7 12 0x8801a28d26501ab84922224a04c069a4626a052626918911f105534032f08a06058784928b92200c5ea42040c1d4da9050fc268dba91a1821d48b802e34c544440ae1613224a0ae2b85a7c882a580c43f67d943e4f0249fa92b43e246020361ff72439547d43104cf8188510b524391808e82e050c62b22e2119d41363314d5d)
(k 7 11 0x54340169e3f8d112182a0484c2c5ea42145c344d218020b17a90500509a92046680a68682b808689a8502c26a45ca94b2509a0fe94044d7182a4a071a268ca0f0101e090b031723))
(k 6 8 0x398103ed39a00a3c309c902039a52154f69d5d078068081a57020ac340fa7ebc89490227e7574092cab813890f030b)))))
(br 146
(br 171
(k 7 11 0x3e0a920c2e61a7200ac246028257a22cf87d5c1706ab40a8602298b23782e9e0a0290c46a69252035db4f0501a065119d5735b513aae02a636298340d14c1b977e07e9d267a1c9b82e6a88c3438988354cbc453acc363c2f67c5eb40d60a2421c081a9f2214cc494370486552c6844bd3d3517050b)
(br 172
(k 7 11 0xc61e1f11e624306bd84f93187846988d4459402a181f38f0d7b0fd14c49013baca22036ce9c17cb280b8f0f1700a220443411b3dd249581a878282ea60982e1e23467a05c17cd9300b3515889bc146524c46221aaca6a189182a9a584985869b4de21b3416185ca163e9bd43ea3f311a497a8f60d0b80b174f125568953350501)
(k 8 11 0x220799aca2e3940121a6d5896328ba782802119c9cc296353654340e83f47865488d2c72618e6056f30146e0d0face80a9822b09648543050a286a624ca672cea78df203d3f94142c4c8b117869a0f9c80a5301c8966a22aef67e068f8d85ad48881e651725c973f3218e543b28b8368706cdc441cf09b455050d3f25c3082868f808b20e8b8222c83a1b869a0fcc152c43011369)))
(br 160
(br 166
(k 7 11 0xb21e3302701a55dcf94a21c05a20473a02baca15431994ac3f493c3870d33a021e26022672e0284407c9814ac03c440a4a02d386ac9e81704c1ea60562f261267afa1a17a8354e753ca509aab2387e9267a1eda2cc8a12b569a0ba7ba8a9cb38a4d290a04f84ac49153977e2af9614040ffb941775a93d0f050b)
(k 7 10 0x272643068025da1806a69a95cf46507981e686260a25c4957bb09a982c926562e24e34bb3a9e366953a0f9b7c94a854e9561fca07978285802cb8f8530f321823a792e742c4c53028925609a46a61247c170c07cebd3eca124147d2c4ea98491f0501571b))
(br 83
(br 195
(k 7 11 0x33429936a46c7214cbdc46099580dcb9f897ab1f392ac06ec2264ca65ee2305c750d2b053a9118788f0d29a6831136d93c4786a895e1823df43c4e973f3914c53278f98a62cbfdd68160d12f52235305011504f0d03c1365171b1649f3fdd68140f8f150be51e47b291e05751d57d421aa9d4ccbf08617dd758d0b03)
(k 8 11 0x5002523a8a8682f05b305f5078f8fce41f9c8045415037307e720125c0d4f01404a4194bf67e724e808abe8bb5902a1ee2068c35206a46f2b5b260bb4a7506e1ee0feaceb45e4c5d1b71cad11974fc2eb2860547eada1d4153f23730d02c4bafc8010d317356a9cf8bb5902c01159311e6a7125cbb2b1b8fc9f4144a80137179307e2a17594300b1a196ec0f0fb480a072a1c80ad21f8abe862d51350d1e0e42a9a4605730d45))
(br 76
(br 195
(k 8 11 0xeb406f443f35a72009dd030b4f054c31b6f24c5d87984c0ab8a684d690ae18be0aaee5ce467ab554316aba8182a1800f5574bc1580dbe9c3d019845fe669ac982f1b15c328581849525fd0f4dc1ec789dd828b8da0bf52862a63c0ffc78180ff8185a7e782353c2c0c8f15d511e2a2b98a4fa90c754e5ce9c03d6fb39558fc95a040b01f9030b895582a8f4beea788d8910c21d59b8154f8d714d050d)
(k 7 11 0x21871d51124c972182868228f378389c8aaac2f07d87c390a88f393081868582d98cd0a815113d2b01b7615390540dcc0c7b43617b54362abb11072520e5b51e2a1afa055bd2629c69853502dc4149306e40aa9ccc46a0ab882a18376f4995647c482a47aa9ccc4bb0a82dc41444268294e8f134144f04371054d2f79505747d3814e5cc157d0d45))
(br 69
(br 188
(k 7 10 0x16008aac82ec2a7e1ee5607ba16a41769a6b5605b89b828598311e1fe0371a92734d050c515930d4e20b520287ef26462200aec016908e16060a27ee397300d1e16198e74a7e0e6071a8f3d150d)
(k 7 11 0x860a11d55d81a9c804a40f150d01a9e0ab7a3c119394e7a0b661c806e09cc7c8113dbb0180100775643d0f3112731e2ae60161a2b3d06c970d014ac594ba79c8971b011d44b9e9521e10c1423dbaa1f844c6360f5942c9e87868a80f3dbb7d07b762996443050fc479e87868a98e03d0f0b0d250347))
(k 7 12 0x298a72314f76152b1111e032b9286a4662d38683e079e92e1cc7948089e87981b1e2a01f4d0508cba3c594b86083d2b3153e2434e63ca49701ec49c86c78ac7cbe80a25c460aa615eac3f018d80a8f150d47)))))))
(br 146
(br 172
(br 171
(br 206
(k 6 10 0x4a164ffc21408bc1818a0a583157252cb786ae93798ee5590c557d5458b24fe2b28ba991e2d52e444b298ca6ae5448a64f01c71940d9a888b8271f07f42459312505)
(br 96
(k 6 7 0x5e2ae160580b0d2f11f23c62ab8c5172f10b6503fd61050176e2c6f1bc240b1bd5c5c1705c3296250521)
(br 63
(k 7 10 0x2eb590cdd64058b80b3559530175313e6ab2ca21dd0127601564a60420a122e4a028b2067145d4d94351262505090d459315d2183614cd6dc5c46540503c54c029294c650fb5ac86f029080a5365174f9)
(k 8 11 0x585747b28b847b2ed864610b0d2dc10828481a1082d9ee8760245d940bbfc8071f13c68ae0f3d01444828389f57536525094868d02fdb6e328d80e2353c145d6f091100da705c235365a902ea61b71e0b650d2522c5a98b280a6f2111b3004c69d8170f531c2e46cb5219674095701409074b0058f2ce886509570f111e32ab848b929d208c14d486096ae4e274c46acb1a17111fd95))))
(br 155
(k 7 10 0x2889ec1ec14054c7b4b057a490c46ce9288d2b4b057b02b3f25008f69886c152c9e5c213d80a7b4912a3e65e8497b078f99892b6f160ae8c24a5f68249a884ec10d1924f6dc7d0d2712a7a146d6253d270959)
(br 183
(k 7 13 0x7e00b6a13d7ea58f41b010f34783f0501f335054b338580d0fd01a160201a0695af87e92e7a4b80bfdc091e113d71e0b014361fa56128b26a76015d07d2b00a3e296820353412cb9e849054bb501a535f3e80a3149890fb12cb26d87cc62890826207e9ada87986ab58f13)
(br 179
(k 6 10 0x260899459630dc45e5c4826429a1fa098af1f04dcada13c59a916af09c481fa427618ec6af092ae3ef020282431ab8fbae84c041b8179402448ff4898f0fb14e108bab9131f02133d)
(br 187
(k 7 11 0x97011e8634b9d84947ca7e81a56020ec14a6960026e329383505974daf164350504aa66386abea4a8799dc5803587840d2f125273d5700b2e3280fdf494165c0407c45f60a7f201dc8ab80f557329f9a482cba5b48c612d8c3cc0d8f065d1275913)
(k 7 12 0x3f47a25c1f696016901a46848082c9a885129f74d1bc9a07dd267dc057441a5a2429a58f4c43ec630118d078956bac69a03ec3e69203e66b5716273d0c41043d4972f9052fb0620a7fa960de2920e24975bc1b9d017f15712c272562d643d8f13))))))
(br 171
(br 157
(br 182
(k 7 12 0x5681b368d498e5e3093c6dfe5704c1f605c3d56a41c0c504e20d8bc18625e8481c1e2170508e46aaa0868531acbd090511014e20907023928df6a94aa2e06bed3923555048e1b977e238ed3d9cde9be3e32254e4393f727e24db26f94950c8d63f78b14e7c2aca93e7f3133a6a089ed5cb10cab489054512a7f6bd0f37)
(k 7 11 0xdd0c2ac790846590e432164ac3d17218f14d9216484dc5923884650c3c8f042b2458aa431f522c811218f0fdf03f4a0fa274438c448c3cc12b5f26324a80b1238a5535266e860327f26a4a9081f0506b0aca2853491caf42f99f0be47c0a77e5a9be89ee2c6c4087a0a92394503e4087e8803f4442e1e8abd0f9e81f457b2157))
(br 117
(k 7 10 0x41189c81f18ac8411109ee6b21fe17210250749062221a8ba08581647d3c04a0d88820731216f02c0d3666235b51b2c80b1b175306c1b108af96109e89e2c0d82e3fb2a0855c0d8b9aa084a048ba4858a607aa7e43fe20ea9ad3c1a9d81e4473251f05)
(k 8 12 0x6105108371b014342c155c4050f457259fb0648d2f102a080b661a237148dcb1b93e1a9b8d8b85a984527b8c82c4911464170b02f1638c8fafd9a82a9e93e02a7f89c6edee5e86eaa2e17ca1a245192a42c3463894c4158415b78226e089ac6b1f4f01462498485d6b9b0f4aa191f0fccde31126126b0526c3e6edee014fcc0f30959161f370ff2501ede1fc706f478982edc379b172159)))
(br 165
(k 8 13 0xb86abbe1b653015500a5f602aa8da58210f0aa021b005940507d91492088222b82cba0bda5c58014581a36ae0ca020a0f1970767f2084ee1d6409053209fcab84d3f3970502981eb7e8505573f90a618d7845af1fab82cb8da58f80fd1e18042cb292c53011be07e9ab24386010b2ca960a0021f5e07e43860165255521c865321c2e9b214152c872382e0512caacc58a5af1b13)
(br 174
(br 157
(br 179
(k 6 9 0x2c9c44214c4521590216b591645e8cf453109c8bd5901359313f93887a03d4f745598f212b24c860b01)
(k 8 12 0x3f33016618710e611110e613f010fc06859a8042c86b09c9981a0064e1c22b0ac80217b20d4364ac358564164f4a0d403fd3c142b25b7a2ac800df9f8b2df2042ea41c1ad9c2c0f884cc5654c45105d640914c4417588e4125df4c47c4e411ac34a3d452b0ce7e05a280868f80d8747840a7a98884117100587da7a98884c105816a6e23e2724988ab21020fbb53f0b2428b0e2296a7f1e388e42cac22a487cc0bb51a8852c0b02cff70245017b))
(k 6 11 0x19982130b2057b49048a659271f18c2636005841ad2e5dbe3e0fa49b215e76164b08a0f278e38769eb23e12058166609216a61145d3f3131cd5647c9c131ba5))
(br 176
(k 7 11 0x98c5e559164054b001393f3ca54391387d7c57e5c89012aa008fafa812ebefada1af20eb5501050f61fa3907c057cfc2c588580d5f810967e034862fc29f8080b92c9c59973f2ff05610be0a2144cbe860732a4eb20a53dafa28294e5c12b4a4ebea790b1d)
(br 177
(k 7 10 0x2ac450daaf6c1b1f30501e636a6279bc54a78290c2ab2b08450b2de1ebf0e420d69e03d3c5d640f0705e040eea6744ecfd684a5d0783a980e1a116bc7f604b89355f517c368b4a4e91594550f050b)
(k 7 11 0xf14b81b5e1c839110fd0f01c860e87dbd80e3d8cb7ec91625f64527411161887d8228aca12e824907d97dbd8762893c1c7c152c3b08872410701c19405043c4dc1d8dc07854f3076120f13f9056304b1cbdda92602a68e8251f3641d0f25c7cfd53dc1f00fa7e1da8f63a1f607dd94459a80695fc4bec1943c43b42b27a58ce91f5d53)))))))
(br 154
(br 117
(k 7 11 0x111b071ec07690190854751ed14640d687223e0c6edec1fd1883fa31910bfc620163fb123191510c5041c0302cc42ca2908c828e66f0c2520b01f492915c2fb504f20f8060fda858757b3f192f)
(br 127
(k 7 10 0x2f0bc3d43c3b694707636108a88267888de76d28a0272c7a0a5c41897424dd34078a8dc23ae979d8381e8151c2f7507a26121e124721e8e4fc750b7b0ec7224de879483901187d9f9795bd81ad9cbd467a39042472f2b0f5f19)
(br 112
(br 110
(k 7 11 0x3cac4ac2e8340c5f2b19b707e25333cc183fad30ec0b0319350647a3b1acd30c918326e065f8163fa045cf4c5f192bad06a0647fd7c4a5608425490701e4a65190304925193b8102c5237d1ec41e88bc80f5da48247b0421e7abe1773c65b103194f)
(k 8 11 0x2ff102c38a0261e062dcec0703a90933fa01d89590827a6858151cc657cd84150cb971401858b151408c9a869d20cacc3eb72b28d661f04a7f80e07ca406c202594de425fe5d8cc1ea63ab4cf07fd62569e326a0a1cb7c149c858b51caf80c390cd88c7191a5768b9e0721e320cc5f65d09b28261e52f26a07b0dbe1e856f61f4503f456ae098121e2a1143c26d210e7c66190124a1707032137))
(br 157
(br 171
(k 8 10 0xd8380e19df09257dd0440c87dbd9fb8582a97834cc51408370b0fb02d541e24330d80e11c3e1c2c431982e7107050cc10d4862220e6e9a23842890421e0885c8822e2660891c1738a49cc05b8885041e0c028bc1a02fb43d51c2a6742c3d2a879980d1a9242c0fb0721b021e324484210c4e88e240816aa37d3e5a3625e92028ff42f2fb13cd0702ae44844de04cf455bd2b0f0725)
(k 7 11 0x3e1c87866f6115ec2287f71a44a6bd87e80e0517e1ef807f6727a1a660f46d137901fa72224e4f4cc3c12534492b4f8381e87da24e4cdeca41e8684c3a958e47a3e2281a02c347c4e44503d0fb22da91cfcadec228672f0f0661f467a0a4160a3087e0f1f10d3901a3e2281eb0c3ec8b6a7ef60ce7a8ebd0f2b2519))
(k 7 12 0x722689a3b112ca063fb2a1aa0905710ca065e920de5e921b9c4e4c2829f0703704cf4bc3de40927a393f05bd80e47e65407da4849edaf01f75f2ba22082e0549bd65030921f6156e95e3f23652473a21e32079fc4078828c2750d3910403cbdc8207be86ba9e81e890333)))))
(br 114
(br 174
(br 112
(k 8 13 0x158943fa36b0810ac387852f6004a4c46b1acc415240f1d92c0f80825a94beb029010f490901e761081f51d7809b81fdd0785d130f9d83a96194a4b73f01d623e02460624a3b0947e740d1d88ab1038fb0959386e03c84f43f229ec1e0fa3fed63e0da1e45210ea741fbd287d84f4ac73114ad2c0c2563fecf03e4762793f1ec6b1f45037812303f3a561e02be1143fccf250be1e45c70524e6507d158407b9b241f452101f6517c3e74588fa283f29f490103)
(k 8 11 0x1f546529de1803a5129494a49d183e02035f14a7607e94058c8d1fb8bc3e0ff753e138a94f3d932e8d288a06960196296046cc0708d8b181d17930061b4064d7c2f0ea76a3c300f269f016305f6617d882f26964624c03110463e03075916513094b1ed4ac64987b2b00fbb57b3d2041f61013f07110959e87ee068abf1b0e014a60089c0fdd88292948113d07591b7ebd87c057c3b0564ea50634aca7b114b97))
(br 166
(br 112
(k 7 10 0x30fc938b013746d18a3916fa6604bc609211244f92f18279ba0524240428d6815a4aea7f988381b89b584e252b0b7653a8981d2c0f03d3ec1b84c68974392826136e04c1c0f6b7501790661d61c7a1ec63987965b5131d)
(k 7 10 0x961b8f407012582256c61d80f9603938a49601c4c1d0d99b1815868980acf03a992c0389807370f06ccd8c3cc8c4881c791707436343abc8019f070e9183b910b94a0311116b4a5234b002d20380e46261583a07230f638709413a941d65114b97))
(k 8 12 0x1662eec0687c047a3e9062ca4cc6903f306ee83e12d2021647c0d2708c08e54931bda12520e06eb21f982494a5e431ae8c64b1114d76031046989d04ccf2520194a0329612312c4b6917c0e1c004ccf2532e0036a3a070bc0192b0974a40f1d4f656579ec04234441c0d7c3b07601411cf3ccc531d0372f74907d5048d3b07630742500c3f52128f8a7b8208483b08018c48f70fcd8e09088b1f905454b571b)))
(br 110
(br 178
(br 117
(k 6 10 0x2551911dac35100aa25ee9215c9c02c6df8be5cc8d6489c0b870ae4e2195bca28c6dff6a084603ab505e40b02d2405df89e5474106374475308a73a86147043fb18719)
(k 8 15 0xf2330b0dc067919ab94e2b929441e43eded4a1e55c950407ab857d914c6a7875230f7beae01941069cc3ec0f3137b0a2934b1a398af5a2b5f5460cac510ceb40c94c6847198595c940d7c0cc4f07871950e327215c6e872c70c7266648e90e32560c2e646ad1fd61c2b8179e664186612abc6839b864ed8c571383a08c7c41c27839b8164e19390ae6e074448cec058380e7f5c903d40e6e190353))
(br 174
(br 106
(k 7 10 0x190d0e12b4a7b39018587e369848c079ece406160db02610b292501f4e17c3c9408c9c1fd2afc083e22529e053ce41f4fca53cb088e7d9d2702212c09f90e129b6043d7cac528a21e409a939d8730ff638d40b0f0359)
(k 7 11 0x25918be4318c1f5f23c11ac029f98270ff3e98958198fd98067e646b200a9200a472a612712c4b8707d857d642194870d19f4c457fee8285837d93c58b5a6203c241dca938a87e2568fc4fc2b0f0559510a4630eac6763d06bba96161ba7fa3f119e569e0a0d435492b3b592f36d))
(k 7 13 0x11659df0cc8e01d4c0725a8938524a3244fbe0f94b0c18b21e566ec39295e4a5b401c563b81590d14c05998163b5a08c940bf61fb43aa20990fa28e05a487253730701c319980787137361007a8e48764eb2608513187858e8b2f230c7205ea8758c0ee19163e91cfce564cdb40e66f16d81007c9130fce4291e44db43f0b51590d15)))
(br 106
(br 174
(br 112
(br 171
(k 5 6 0x3c8a12b1c0b5fb3506b3a058783e8a024093b520a73db11f4561)
(k 8 12 0x2159f8949e09584471d01e9e720f8086a144d784ec243f144be63e1847c3cb6902256102c74f53c33cd60429fb44702531f103f4e0cefc953c041b8746200a6adb0249b3f167408cfe0426160e6b151a5229e584ac61061a51f4507826144f422a52f712fc73fa6a764e3081e6d1d0df2be60f26b02da1e4753ce4311b4d423ce8e8050d67ee74ac2563e90c4a1f1308e66c87d3d14b51ec2c02d2b0835056d81015f))
(br 102
(k 6 10 0x17c04cf031d59eb10433327b8f8a047c009f89d7e5c0f7c20539018069ee3e21b2be026e84efadf3955871b3004766b3f02130b)
(br 92
(k 7 11 0x184129889f2e7a0581813cb8fd992294fe75840425d3c006171a974f9f96100b8d03e032e9e1848cc5432b45114339708c7b61a19580b31116d445610310c0b453643f330187e3ec2023e2be005e12306173e1432b13)
(k 8 11 0x451b61c08b04532e1e5bd48a37695842c4719c1fb099d288a02c756a1f6f63e27207cdec2f94fd29fc43f1e47f4ac20f82d14046d014a52361185020f6c514db0e0fee943fb7b03fba50fedef76cca53da08ea8e16562742c8a063d8dbb1453698a0f802f6038d0b20458b9905842b0080c2c8c006048af63689f27e3cdd63e27205808fcb83100d84dd27ecc8d7d810b1943ab08f87ec71374fb021fb7b972925))))
(br 166
(k 8 12 0x13c07afb62660cdd41ea6878e828790741426a783879730ea9e0ea883c3c6841030eafa9f2b0c2e60fe82789510703fa0e1d054d2303a0a861cd623a03a0a161eaa62609a820e1581202f20e20b661e80aeafa0380b25054133291e479950664efa01864d78e8781d238780dbdc3aa789c1d5853cced42c1d01d0f87730163a0a3c8f23fa731853e8e0e2608a620103c95540083812e4808786151a527007614d753f59)
(k 6 9 0x580107057714f8383d273325290259b002360b620587e0f06702ae4e008d87aa99be014d52a7d2905fa3f2bef9a407290159)))
(br 102
(k 8 12 0x6fb9aac0f14b8d9561b1904a7ea4d8a5773eab18c6c1b19cf0fd4664d8cc335625ccc3236165627e10ab8aa39c582e37520e497ae473e1ea339444a19dcc715112cf8be60152cc4570ae3e2694a4808d8380b6f307a859ed238387507049015901d592504dd6540fc9f5c1d750f373164279501c66039387989216a33e0cb3c4f8645c19050f5014ad1d475a9050b1dab03252cfa59624f87a8860b0709f170f5c5e503a9f8387993f2e023184c2503c8e13170b1d1b15)
(k 6 12 0x590c22e639107111630bbcf6d59331823e609ac596081f616b1ff1873ce6516d12eacd121a5c6c642cb989e268a4044b311b07))))))))
(br 122
(br 115
(br 89
(k 7 10 0x2b8b8fe87228e118150b9133c0591430dced14a50088605e6afe461e00a9a46028bc8722363a1a63417a711c1e06efeaa2686b6308d2154fda380982d583a47182ae29491b03c8f47152f702a261f2244545e179c08262da380f8945317f07)
(k 8 12 0x4d038b802038071f155fd01cbd4134c41e150c09ead0ba52580209d3c2c545c1b87b8314d25d69021507439308d85268bdf42691848c688d3f49c00c6ab8b842a8ea446020b48c17150163a5ea2a4463a11838bf2f791854d25a1828d2005f42798baff8879e5a05c14138a8165a463a073b03d4099782e025a02e9a0a3a046861ea238867f03d4afcf0b012d370be1fa550862e050f510c4d1b1b40a163a1a2b8ae1a3fa1c88470554a1e86135ba7))
(br 109
(br 120
(k 6 7 0xfc19ab948021b50cbdfc0ac0719646f4bca63c2f14a665b292bd4a2dde82701646bccc0c0acbe3c475eab8552f432d0b)
(br 110
(k 6 11 0x29b5caf01a19b8ac1a1bc164447958a4591515a56a382c89980341f23f2168e02e1c04b400bf8a621c9d445453346b46c1c2c87804591515c6c812784ef09faa049eda050b1d)
(k 7 10 0xbab6021648e1ea5b150042badd58535b1b35014a63644b1fc06f402c1a396858ba1a65459d9033478f308e54593d27157d1d0342a8b66aba4b1b12c8e0d8548e0acf87a9aa0e4e12e44ae0b5ec1f522ead82a4382cb4054b552f8e81d7f0d83fd5581ff2d1da905fa5e6b77a08f745b01634be2d2f52e8a62b4b550143)))
(k 8 13 0xec04fb24676fa3a0d41d233b0661d235d02b8ffa3af802474e5e02f2fd0705eaa021fc9c748c0085801232f5f43076e21d815409782a02c5536148c74159fc7447119c4cc1b1fc0f5277186bbfa38b23a9e5e245aa16e2bf4e29c7cd20b47c07c80b47274f4cc9c23d9151d01d94b8c7827999dac88cbdf44f70567f1d231fc029583afe6d85528fe5ebe861a164742147f915d0771011ec84c232b3b7d00e198aa3833151d5d2f63)))
(br 154
(br 125
(k 6 9 0x3f908383915331aed64b17af8b225b787fa725978480a90839bc16958ec7f02dd92b3b252c978b82602d345ebe18455647196808caf64b45c4a826fa5a6615e612b235f830d)
(br 120
(k 7 11 0xfa2e6705e2e67bd02b2f170565ece0bd332111cafbd0b1733c196803d0506ce5e19c6a8201ece5e4a0172d6d2f03e8e17061afe1680a0c868f852058fe1e9fe34651d04290a5fc19032cefe4a5ebe14864412d04c5a082fe8e32de04dfc520d64256059d826212142dfcb460bf8c77f47192f63)
(br 115
(k 7 10 0xe29571f00a170b2d18c3c4327cfe0e2e81c5d435901e322d19c5ab24b2f04c0983ab8265f1907d4f1309e269ea5a0a06e26fe1fc7646175fcdd8c5d590260e30416852dbc840a8ca3e6264d8034e42cb5357c0f0775e5a3289b181e2f175beae02cbcb40f16ab66513155947)
(k 8 14 0x5d590ba4b59051fc0adad9c71b78ac5cb47f0de2b173396928860cc880ece960069ea653326c6726d7fd3d4b564153f8328983f046409eef613bf17d07e8fed60fccac4b3f98c7a8a1812852c1fdacc56e569ea1fcadbcb58c0983c01e09081d97d8b85968ce29c3d52207177f003adc0b0d2bd91733867608c8ad7c3e8b86a87a0b3bf928663e868ad6b6705a9e1fdb40bd385c09bac83f0ac4c540c5acac765a1047d467d102b0f417d7f63472f))))
(br 114
(br 162
(k 7 11 0x54ac09ec97de4c6098bb260044e3424713ccb8bd1702e02c6168212d632f0b422aac7c5ab867d120bcc4bc4844c10a29a29f072d8d84ab81bb1ce8b74b0ec0793c47dc1b90a783ae848b631408425d01c2e026e09902109b8483e42717157959)
(br 166
(k 7 11 0xc61374296120b88b49a584803c197b1813258480269638d8718c5300456c65e318485af21e47904c9a0cb420cacbd8e1c056f22e092d0245ec6c2469703e0209b1827172581f228cfc378b17017909c3b0f04f6a13a481f5d370100e6e02885b416d57745d4712c6d5d0f9b5130959)
(k 7 12 0x17318962544c8418c7dd560e09ad8084ab804acc58116552c244c15d2c1d8da415f058c28c255c7c6112b0a2f575f1d1464b498482f0ba598c2584d88121d9305f7917076e2c6076d72daf0b7642113098d870021230c7404af98c061c0264cb4be3655e02c6c2469719)))
(br 110
(br 162
(br 112
(k 7 9 0x288fd40f728bc5cc0983d45b4016486e5e2648ce7a119bb6968167306cbc453db815831aa881e00e98f44e8793c0b68e8102e6be864607cd3bc82710804dc1ba7836a20a6926e9fe1fe1249cf220d2404813986e9243ba1757dc46370e47f9b524c08521b89d3f5f71b5119c5d374fd107)
(k 8 14 0x190316b387641298b8672d09b18a1630c635b38fc86b637dd50a6832a8859c6c8cb1ae9880e13928240c9080e0217c8eb19ca3183a03aa2fa5b250b6bfe1d833f16d0043a32161059c1a08464073e98b18e60783612304e8201d045c11adf3cb70701c5d4d0c02cb4bc419d12425ae60f8020184e2407d9c0d2484129224ffdd2d87a5b0f518c24b2c7a82e7b7fda03e92025f252275244e83e029200524279d7fd5f71b0757))
(br 178
(br 112
(k 7 11 0xdc696d03e34e339283b6514c045c01a3e78178d39fd8998a228ce8c41488c9c6e021883f4901053279d00bfeafb803531aea72e9ba7f292a0f900d1ccc1c1981cca8baae3e5fcb64df8be0093a72571f271d043a3279c846024b79)
(k 7 10 0x1903504a24619ab8ae2ba08ae9e0648cae562b808022b95c1af8f231146b4ae21802ae218c8759c218c8ba583234c38290bcc64043a460e85801005ff57dc4180f280266428eabb18b650b183139418059c31328c667012301c0201cfe7403ce8ba1810ad877940c51c0ccc2c4905f0747d24041d1880e02ffabeee92f4a527335753))
(br 174
(k 5 9 0x18c865218c637d3111c14148085c414b002fac65e616da6a9821d230d)
(k 8 12 0x12cc71601c139f57dc66460208eb7240700a4ac8535903f6710e7e2a2b20e1682c5b25816872d6704c16439fb183a3307e0eceb35a18c8c075913a5933192dfa512261cb6b5860c8b0ec158ba8858a40e9183b8111d442d8c075442d2c3c9f8ec79130eccc05c860b464b03a1f276a2b20cd8d0e31918364ecb4962e0ed1d8c2c35d183a963b59836d0464a094cc0f92184ace061cd02fa433b590d))))
(br 106
(br 162
(k 7 11 0xe7253b525ec41ca2b98e78e148dc161192846978d09481059b2331a8201eb2726c813d9790e85c1b681ea9101c240331a534373038332ee203ee463202d547b05f233d6470a05c18e8f8126925c09bc9190c614b90c7f6248d489a4190901e2e2c8486d270f979c51a4730464e1f2f207dcb20e12624a91c1eb6859a46d2d04e0b23055c36d590599573430f1d15)
(br 166
(k 7 11 0xcc423610460e1982c480b13e4e620cde4161580c9d840503e41e264ca44d00e9a087931219b095804d84ac8e0de4331b2678d11a7a9a2b234ec2c74b4268b48509c1405183c29e7a3b0b1d530e69a3b0291ea6da98812690bfa9e3588d35e5849f0ccf412999c861a68edb4665a0337d4f3d1b4d7053b0b1d59)
(k 6 9 0x56824b8e45617cae964c71428432d08672be828e25d0400d04a64c1f18a5c860a6352f62a61988c3318a5d3c232195af938721c8f815998f823498a60b4f39061738d2ba55f1d)))
(br 102
(br 162
(k 7 12 0x174742c715700eae1196c037267f0a1525e78964107e6242918636f2a046620d809f9c6741d0d9c5b4b8157d1d0ae97017103aba039a45f973209740455274fc5a0aa1e3b2a2a1756e0e0f54b431703d4b60c59d3a0e004966a03dd6c5b1516d75f5a43d08c9c2eb989d154f7d12cd47403dc3c5c008bae8b7674b4359)
(k 6 10 0x45015901fcea287e33b567dcc1b4ec18090616d602e945a31a5c09c5df497850bab00049df5647c16363a08c6c3483eac1d1b1707408c2e0e06e6ab0040f1d1b6743))
(k 0 0 0x0)))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x1030000108000000000000000000000000000000, 0x249609e40000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.result

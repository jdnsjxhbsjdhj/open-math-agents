import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 24075 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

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
def choices : Nat := 0x83408270f8081425034e05dee0f7e3b02d1177bfa290b04c54350801855ff00790b0361e1338dd0ee7c861f614083cc32f51687dfa247b3d20e1d1439c4a27100c870c675388443e6b8fc68e972be86a23780c4522e10978ee304f8f596dc1d3c5dace1991cac2f1e1e072d1241090c2a6f111484658399a8e46f8ac9cd66d375c0885c355a0cd709817a7d5e1246c3b3d3ad88af32b61a4bf26140823762b3180b950ad49ea92ab6c9ad92d31d94b75590d346a6134ceca222a615a735b17494852894ca8745d33d68a32927590402c9b8b8623818ce4bb5912d92c15315cbe79539ecb0ae2da5cc8665f2c5867534accde61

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
theorem closed0 : ClosedState 279 (0x30800140000000000000000000000000000000, 0x20024b789e00000000000000000000000000000000) :=
  (br 156
(br 125
(br 162
(br 179
(k 8 10 0x9107a1f020fcac021d01e083d250e43f230304a013d0018b0b27072100cc06051c064e0790133390f2027a030f150913f37015032109606c2721227ec26a0864e765b90c13a187f87e4916f477104a5779072663d07f4d40cc9c7a1f225b347f55c3404a40f0081c079c83301470610f39305c4fdbc0711ce42b9281e570d05c1c04f407984e4371a6ae661e95c343d07014b45)
(k 7 11 0x4f54081625bb0e9783a0ea84bd14259483e26dd685c49af8797bc96e002a227590036e521e5d8ac43688ac9c1c8180f6f2301606ae1d295f0022c90c5ca5e40ad3d49c1d004543d2c7c1e8e813d6918de00f903ad0b2751591c405e44bc610f510ea28711c67d45c239c85c4608eae061aae5475733355907446c20b60b550b928d42866416aa1710a1f21fd355701290d))
(br 167
(br 166
(k 7 12 0x6c72c20cd6400ade19393d21250035bd5682067235234108586a560a153562e1ae28e0e85c075d034333f30cc0363d67dd6eac8cdc0ceac34421981821410c8614fd3301ea3060cc3c4b150cc166ce42ead87b436e99b880cca66d84d421073b00adf82b02ba5483858175910ea51a05c9415c7d4bdc0b7b35290d01)
(br 194
(k 8 14 0xa2964420b21e8e9308e960f37005370f0b266119ba59faad92ebf108425600a4211c0ca4e46a2c838f2025f60fc8bf460af9c2cbc8020a661e002c23511a681e7d054b3fb0b2f219066f60741cdd2d6f640e8177c01828757c11f7d4416dc45c768c388f57d0c0b92804011b9e86a01470f810140840d1c123d5f2347201908052c5447259cc258a8968af602a025a17c046e7a00c464219808151181aca38783d370e4ba23477d0b)
(k 7 11 0x48e200846c213be1c43938ca94cf4011fe8022a14c8dac2402858c21f42dc50c7fcab3e83ea38729ea2aa61f5ff452d7c25a29023d5192eac30849486109a9190b6191ff446080b9407d80a399a586e1a809b21d01ad646008ab08482b068b82ac214c0cf48d9281c84730bf39eb6185cd74dc790686999bc8ae167ee0aa58470e40ddd1b33e7013d0f)))
(br 166
(k 8 12 0x867a0ade0a32199b88b8412921821d59499945641c998d66ac2145640b0cb351fb438d02dc7b88ccd0c11ccd0d46a411d6c171ef4c5ee664a34dac0b0cf4dec2887b88e0f72f10f74e1c5903f6eaae5ee6a52021a0763552004140e03234743ff2e0e8e2b3d1208488fc76340a118ffb7af8fa3084607ad16f4544410b984747d0505bd301290d3703f6610d0c38a03f5546a610da909)
(k 7 12 0x12c1a155b455570901bdb250680d57093d0b2610f012023d01202611b0d6123d01ab9481a12c6cc2060a04a89c80e96b78f5c4004f4960a0e0487e028380a728a061d1230ebea357c038e514bc8d048053b042ef1d8283861510d68d0b053945191ff))))
(br 115
(br 123
(br 167
(k 7 10 0xac1b4e2106a0c63c7d0d5d10eed9851be9cc9c7a2ac5c3799abcd2fa96204340f664343c6c854d2fa960849c7a17ba0ded21a050640a1fab94343c5399abc7d694b1f59b03d81b50f5f409da4341dda85c1dda85d7ed7d0c330f9f)
(k 7 12 0x4887d3f0d370690d413b07539c42286871af0349fe9b372701ce23d6907ad201e1a765ad793cf85804c185f3f1e27fc7fc0a4e1f94e7133338e33ed36e03f810d8f15e0a3881e6e06756e97d3b0d2709a1ec087a8a0a0f574822085fb0f05f49f86b4818a738a281e18a581613878681e07968d2334b2447fd14ec1a4343c2f51a81eb53d910919))
(br 151
(br 173
(k 6 8 0xacd42fa198a96060a52d8a17ca8022717998483e8fa9bb56be558049c015b87601359117c2ac07245584beb783ee59c81201852f4b0d)
(br 166
(k 7 10 0x7cac019107c1f0083f6a6b0b350d6164b0021f2900714140ca9090fc1f72456a1e17358081e170397d05d59f8861710dacc50ccbf7d20d2dede7321e02061c8390f0fde656a763e85cdc0b1346f30b990de7321e17015d264437d05ea86d6072de02134cc2ac6ce5bcfd4012f50f090d)
(k 7 12 0xcb1c858166b22244bf3f008580f0135025df808f4712297e027e16060a01805c30100f35013d02c07c89a834e14a4fa5b882de00dfb542e643eb78de1e005bd0fa40cfc0180e504de7eb42021e1a87ba10143090d0165d5f174052f8350d79c3c3404f43f75a80f3b1b868840b0680a58334b1baa9955f096a95f0460605336b5413506a1e20cf740fd394d010f0d091f)))
(br 116
(k 7 10 0x320e4349c0fb03d4e58c0ffd38fe05ded8c17d68ff8380e03b18323ff068a0356610da4b58c039a807350501c7c6b01869381939178ff9d80143d9c1fc5030ba7a6faa403391f00c1ad9938725a1cc0c6a7ad21605207660a10f73a9270171481b381f79d353d0d010d366348069a97ab99380f8686db1006842d9c07dc3405a67f353d0c3070b1ff37)
(br 95
(br 117
(k 7 10 0x1952020ff909521a0343ed61f435a421036ad220632ac50f70680b1a184b6310a44318086a6922348780fc4b532f763c309a3e1f326c87c46714ccd8f24299983b5f7f03cf633396b29)
(k 7 10 0x2cd43f036307f4293f0d006c61a83fe520e61634a981908f94e5d0d74e6a268bf46b43949640c34ec3903c3fa1e8fc2c52d201f616ce1ac3dd7d8c33b1b146d31873673d0b1f00f0530c2e643404910594e1a2759cfe6a0ec7e1a1f0160a198661e2c85869387d0d0fccc06b981a7e16c6060cd3fc018687f5403b30842c21911ff37))
(br 88
(br 200
(k 7 10 0x3d41c01b1b88e2398e74e0397a9c7bd140cc1ce216275c20eaa0cc9ce62fb1866b301cb5a47c2cf45a41fb1b98d266067607c1e89c1485634d030d281b564952e616349662040cfc7a661a020f6df006a604a912c3ebfaf8fec97d80343ccce71e54939fe86619bd83dafbfb78bbdf1eeddcd8c4b01c1f0197fa4439c280b18810f8c43c037d0d6909)
(br 207
(k 7 11 0x96321c375d4d81b6a01908039d1cc9c318196873033d010b05d2fb2b0090093e481ae7422191274560cdec53b194e6ede2eb4be83d998e407252c0a79b81090d1bc3d05030020a08a1a027ad2073b4e08081839870042c3b690d2702d83538e9369383487cb39e8081807de749c04d4598b4013ddd07aae82fbd9091f0f)
(k 8 12 0x1b804d41a52c340fce60c034e664042c0c259d90a6e3fe1a43c912143e64034092a1e8253e48481603d391f0b030332a4299848be190652c7ff64388ff87f3703404d434858270d0f0030a0f54b03d314e3fe0fe820ffccd38c92d010911e1e117652c3f008581e281ea173983c4101cb187fc2cbfe740d00bdb0d270f0cccf5bb4a59d80605cd8070aa93703c5d03fd696287acf669f2747a72061609c3d950f0d31fed9a7c3f39030b0d0105)))
(br 67
(k 7 10 0x28401508813f2b3503e4b29c3d34163581f026a1a0e484730e59d2a306fd02661392c1f8a138e617e7724f45fe18bec608fb166cb42c0422ae8209da5d38693d1ac3fa4e1350c16c6021a060a41b4e539080b813f1ff)
(k 7 10 0x1ce2038327e7200e9c0fd390269069f9a83fe03f4061605e46dcfc1cdc1f9c80d3f35006727f01fb6e2289c0cfc1ebc4383f2d71538ff8139fa18713f390833b4e061066c413f353940c80cfe833a10c0cfee20e760380593af89605b1a287a628fa8333682c3ce47c0c09796526a2281e09c3cfd413a192f2c639929030d01)))))))
(br 120
(br 121
(k 8 11 0x1fc0fdadec646b208fe0fe55addc388592c657c064c58c08a192a2aee1202286051ed057ca70624a096ffa25a220e67a165f01fb7de1c4fc44146514031887108859681605928220e238824a060a5b89ee730f77029911dc0d9ee2879280f05070f43d393883f6b110b196908e7200c14942381a9c0eaa00fd21e9cc64944737a83d0f19235b01b072502a11dec02b7a58d9c81a08b1388449409230244b4e2ad0c2505078b1f)
(k 7 11 0x394522c01cc4b5140688c061e2a121a4547e0a844bcdc418e357d5e068a4e6d213c46d162f50fc6ae34e0511b1f4f8431b552557816daaa8883814b79051c0d58c3412c6d04944b06ac6208466a1ade8ed208e72410b450359))
(br 110
(br 121
(br 195
(br 97
(k 6 9 0x3e2aada2d5c2f7365638a25f14941682b3bb8571f0b4fc01533625ee3f00b82452d670300a0dc16643c16b3846118bc91ae0deb60f7c18b057307)
(k 7 11 0x1884703451fc579d0328a16e45a67c1be7da43dc94fc0746cdc4a0e15c0c03cbe0a323ac4d6fe90c8f88e2387b88e36d24a720031597051349fab1f0643982831190f692514c5e203aa84afe6e464682f8d250fc17c695c17c7fe34bec959c2d07c9ea29979188e0dab85e0d8ce492bf82f9533ad1c5788ed2a7c21a654323f05a5f247531b0311))
(br 180
(k 7 11 0x630ce12771e4ee0e0b7921231bcd280879dd1bd9c3b84f584621d34178b9f985edd05e94b4454c0c0e93886d97731c680f678085388d9ebfadeaa62de887f647044a79fd6156864d550b8fa52a9eac142d918eb78f89ea2d401171b6906c1b7f6787f6078db481f1972f1119)
(k 8 12 0x7702ec613bb8f34a0209c7fc6590e4c230450c3abeef1a02902170a5cda4793b8086929090c418828a4fc692711193245701b57134a7ae060ad246938be0442abe29b4eb8250e9bc6bb845110362fdb2edbda464071bc320ec680769051340456e34af14081f05deb6c4038fca4c6f951b6e6219e432d2bfe01c22b63c865a6b78408cd834c984a0b2a238e918f2690456c1d5c1b8456c399fef383bec9e4ff4115b95c91f0f)))
(br 111
(br 97
(br 195
(k 7 11 0x7e0fd696863d726db4d44ee1805273181b86e60ceda571fc975005289f8ba8365a132ea070f901e20f98efcfc44cdf83d8b385a7e8a3485f2b8f9621a6d97c0d99b4cc8786a157623fd60d434ba4d8b57e4cd1c5f0661e3f922a1384abbf38c7565f91efee2ec09f9af97e5f8ca3d143a8fcc9c5f770d8d)
(k 7 11 0x25cbc8a0a8becb63290d49727cbbc6823b382819118d15ca4eb159d00a8a1a4cc7cc1699ab8d8029f9868f235c1435a51e0687f669791f00a1a09fa5050d69375dc19df8ee5a231f151dc39c3dc22159b1dc8c7c35255dc3634075b3731b4f87c691905450f))
(k 5 6 0x6312c651445870de19450443c5c0d27f5e2a4571))
(br 117
(br 97
(k 8 11 0x3b93b876a0c6b41998866521e28e0a84637bf88fa8625727cec8af63920655a3ba18138cd54e4270cc66c534c46309e94a119299129419968aa463e1a9dcbdc3b9e47c2f719d9046ea0f9dc198a8669a625a01ab6334d214a554e4190f81a111224a3ba8c4e5aa216d5c0777233104e1e2068f8ad88782899a39cc353b86a3997c32ee3ea5ee198b6471f906544190d42a5b0f7fd91dc4e8fec5f1b0f990b4ab6a4739a9)
(k 5 7 0x3ea40cc3c545523cb6a47c08a28c891a91e42d8e8552caba91f37))
(k 6 8 0x176bc322e8ba4a1ad785806ae8fc5411cb8940a9a9f80b48bb91687275d8d0a69617c965b45071f37))))
(br 105
(br 175
(k 6 8 0x461debc44e516a8801112f3035aa88946d41b0fea26e08b5c58461543f4444b8c8b7772d076b67f35510109)
(br 180
(k 8 12 0x77d5cd112184809883207c123a6e058143109014502eb60256cdc036825bd1759da195e1889c3e43be500ccbb49d96828692d8d84169b484d8fcc836e1675b3b1d16c171f013ae3209d5e5a208480832eb05ae5694103063aa1887c8242d8b90795fc4484211b83e3103f8b3701bb86eaa2a8fe4234bac2f34a08182e0bad9ca5eb5fa2222d8fe221a4440c17a9d804349d8d9986609e74bd42f511af4359)
(br 190
(br 117
(k 7 12 0x1f05b0fcaae68884e23d547b770d4316ef215c94348f2d13edaa2dcb7dd4fd06c8272ff227476dd4fd0cce43e3b60b4cc8ddd441f0d86b45805544423f349f60d01510ea282daa8f8440b56cec3bad88a1822033c21b5b3b1d21)
(k 7 12 0x7cfe4aa2b23acec2242015a428805647c0b6d276006dc448411198770104a2f117102ee023ea2b2625a044840fa1ac81d31064032b6763aee629dc1484068b74f704465dd45643e42b5640ccc6150ddc16c448414b49c450551137593f))
(k 7 11 0x1681cddcc404240ee6202123f801692d59ad04e13bdaa8139d84484641b8b9149f09d54139d8c90d68e8324507fcb74e8163f24e420a03993ad41aee12621ada46bdf45076d20c5a44f5e004b545641cc243ffbe0d6d262ee1d839ad822825a026b05dfd8c1daa8ee026b272143))))
(br 95
(br 175
(k 6 11 0x3e6e0c4a45f0cc9c35ac674ac581f955007d196999e403cccb7141a62218ce0fb82a5197330f102f5ef0f1cc3c47f6b0d770109)
(br 111
(k 7 12 0x2e14d1c20cfca45c3194823e588edf6628cfd4c051bcfccc3454dc0bab8350bc2836377291c2c3564034f22b0a23a34bf03f7e1a2a7518c151f2d0b18a4e319a4a4141fe82c34518bd4c4b86998abb808393faf805b36901f477b0151f473b03eb39d39eb0248e3b8ea0a02349fc0f473b07247cf1782f92385b48889fa1f707fdfc02a1fe161d6f547375321)
(k 6 8 0x347f3f35001530056c94840fe359c210847f55474dc0f9b85b03a3ea66e112109715770c9372503c34238fb81e20d0f33310109)))
(k 6 11 0x2f9b8375f633505e2f51109ea45e788b587e5506d1605282be2a6a6e12806989dc95d425851a303f148f7931055dcccb403c7ccc2f70d350109)))))))
(br 159
(br 180
(br 115
(br 179
(k 7 12 0xc8a700cbe516e169034d282348e41481d68322281e18b82769130069e1ecc49ad22f8651524ec3fb38fe1e62a83821b90f87cc06db847730aa61a70437a2869290d08ece143486e18550797033702e1a2117c136900c9cfc0307af)
(br 157
(k 5 10 0x210f62f8507aa18a44c2100c0f1a129491b122324106fbe2e131d)
(br 223
(k 6 10 0x1f42a93867240303cc55098504c3d4154320f507a729c6787214d064ad27064094f54789806fa04decca01d7e4948d9224107c5c0fa3f36c3a30276eb985530697d0d030426229191d)
(br 91
(k 7 10 0x19292140681a79b2523600cfc036500cec5307efa4b94819b9181a0f83ea60f90e1a06fa0f864c474279c8293909b48a31f0669e1d11819d81f018d876bced07d4c1f91819bc7c841b38d4a418c280d034f06406d306764a46c01b2833033b0061ad54b9b9192e8507c1f5310e1a06fa0fa0f2e4f311d9f9)
(k 8 13 0x7df449006dfc40df492721369833b4721c81c81bed79af8c9293e80f501a7a4b289248864924e07aa7b4848fe29c8c2385ed08d4ea67687dc0cdc1d668843903af1946eaf0392d8f925bc5f560c832361789204d7d47f54e0369232703e3b1e21449a3b75c852035a5f45f49034f03236043aa6e460a724378bc7df4018d806469356072cea7032520636048139aa702484348e4a40c8c9c1d14c796ec900ca70193be87b006136e5291494f9f99d)))))
(br 121
(br 111
(k 8 11 0x278ae0a028b86f72541875053d5c8d8162cb8414d647c5e6c0ff54d1a14505c924a5a1d44ad30e220882283044961c050e88223c20f8115596505145c05d144983670723eb49d85de8a483efa2282360e08822820246cb2be3e82f11630ef1c7c304143ade2197a2817939484a0907ee168636285046bd89d42c0f88da4888608dd08c1451f105076823ad2261657c7d1f42c7c1712824fcab05da7a4d5b0594025d492221702b4802f06fdd42e7d1f5323)
(br 125
(k 5 9 0x36098292802a993a0525233708b0d95d04940df241b1325b12481b3b2d07)
(br 90
(k 7 11 0x2787b8591a9c0d9289802d4cb70a4610444464a6e0b8188c9fee818ee8891823095791a23361048d19110f50b69e62f13a23162fb9cbd452da2c6c94092f8823d8c8bced4eaf889c9e9aa175182ef2048eebe3b1919c0b8b21cc60b411244f175b1107)
(br 69
(k 7 10 0x419142debc6c452f2509d07da1c9444dc3f064751b2509131948a072ca14b49283a121a4a4249ce88bef62297888c87730414949903a0ed19defe6c5c7cf4771247cc2496a68240587881d830491644643e8e8bb9b171f07)
(k 7 10 0x34928ca450708c1d838f4263a1204688cd9e8b82f1d077119b17070bc3b888dc0f1610cbcd2a605c1c4706444f4eb375b2303a2600985532740a4a466e0a7c125050a74e3a0bc2c371703aa3879e082919e805b10b70a3a0ed6d36251707991f)))))
(br 133
(br 105
(k 7 11 0x171b06c3d4230d8182e09e5a36133b4572fb8b4cc5c0cec05a2eb60a25c5c5a7957af14e03231e4990305370c9550faaa362d8644da5c9c7c777f173d04c7f17a8f6339dad8bd7875aabb9b82e32868168aeb02e4e0b9785a177d410311)
(k 7 10 0x1a08cdc6915c23ab9484f1e9a11c22722387a869e9a86e0281f3fcd83e728e3711a168530e329e210fb272aa05d8c8f877f113da7114112150c7c09c457c02eae464ed22ba29483487d1cf41f0d8444e3c50c390ed30442623178505c29751fb3b83f68fb11813d7b91a41fb87ad050d03))
(br 100
(k 7 14 0xbc0d09da55c0c284dc745e61e80e87371798b988af21cdc745e605e1b0e071a0295703b48182291069b7272d684a4252401948ea8b0bbd81d6f065a41d8b1be1f1193480e84a98f632072417b23ab81c0dbc6f5c1fd1c037b1b0066f1f169c137c27d9fe5ec6413ec647c5a4c42903e30a861d2f45)
(k 6 10 0x5381dbd142288c38af29228b8180e1d47a52046d41c6c0646c1d14240901804838d9edc86a469f855872307f1117228385245091241a3f0221d45070301c4923b937)))))
(br 185
(br 115
(br 174
(k 7 10 0xac3cc2b14bf87bdf15a28292f1c4740398852fe0576a17711d650842e0eef8a21d2b4583074812f1fcc31d652842b310d03af604c74ad14ec8fd0776c04ca46c3a0e826360e098131f7a5232109)
(br 201
(k 6 11 0x8afe0798d6e4c907a81e70a3ea78620a1883474fc65167da6e0ed7906450865ac1b48c6ca0ed7dbcf89e6f8e9820a0e9820af60285aa81f2830bc654f2f13048a1e6fe6b07)
(k 7 12 0x2f0be544302b48b952bf8b99561ce9826a9e025ad72172d20a636f96ec83b13e52a6e5e047726eaf0fc1d55118493837d30fc4612d20e42437870fe720e899f8262e07985c4246a6228c516ee21e6d26fa29d8455b9f82fb707af2d851be9e1ac9c339b8277c6b1f8b8848c6b0380f3a1b9510b98527979428f0d04cfeb704ee77c768c27adcfea1630f5)))
(br 121
(br 105
(k 7 11 0x3e616a68244f2f8ee0569178770c415a45f6f3e045ec9e2f05679027d645a08ef2a22f6befe1b82420af89c45ac271177c16895a416e407535a4ca04c7424048e89c5f02076171da304a0a1d8e89a295a458443ba23fbac9f1d4d0442627053119)
(k 8 12 0x29285e62308a833f1196b88322301fc64c4b4fc09236b02f865ac44fc5da2e7cfe4ae21ea1159c0bb559c943f98b58194513e4a5e600baa4a1aefc40a057aa62450b2d3f7108c7f1d08c224a6e129aa34a7422a646122600b8ed2119dd7c21815a4bc10cc5dc0ec797bf8129343aeebe2f13c682725b905c9a3105c9a234fcfe632a0bda41702b2916673f8272a224a11826231d09193d))
(k 7 11 0x2f18711b0e6e0b6aa7f1fcdc5c0b8ca28381bc6c392e8d1c407110fc7f07af0fcdcc45c0ec641d144c032d2a22621d245545072f337c60a7bb8524fb5052263fa04d5c8ba145090232732c682784ef815242f3026ae120e83b160ca64098b570745b9)))
(br 125
(br 200
(br 166
(k 6 10 0x35841282908d9692d03410c098837cf8d01b9a06b0884378ded16d18028bc4dc6ab20ec1c84099b82676c256035841041cec46035a4d5641f2103)
(k 8 13 0x1dc0908072104226566200f02268a2c8c262450d04c4a2f8264a56006823f717989c2871474f2f1c4d2205b40461ea0a431a1886b1a56be085e40b086040c61588c206565180b2bb1019280e03ac88614bc7ccf27886240a2c283a5108d3fc1f86f071ea4d3f9509563e109565081605161445364df0dbc1c4713b57dd0e2ae2507157dd3b0c73f3db235fb104374731dc45edf2168629a7f2688268e7b05ea8ae32ebe3089ab2094fdf))
(br 210
(k 7 13 0xdf3491a33efaf92e07898a348d0d19194d213af8095f027062769328be6e9ee0681ab249670640f90b68335617ef49e77441d4ad3ac2019813f1d43584246128464856dae26232ca9e2288a59164ad5c59070466220cd43535c3b086a88230d00d4ec39bc682f53f8380ee201837a09b8ec1c4d140098cedc08ae84df15989f8509aa088219130d611d)
(br 205
(k 7 10 0x29943ec2455a9581d2f1177c1868406d20a34df80a567e09f3be6903b1d132f450a21fa2886e0a06b20e05e3ee0fce9348c9e2280313e4062b2722daa752f251f00f16039680e4a129048eb61c84d2513750068e1323690521)
(k 7 12 0x90f1009b4c18946e3ee0fce908108faf8590707c846407064a642469a0b24519114b256ae0945ab20ea20fd8415b88c93113a0d5fecadc6346594d29e0952e4e109647c0be0484108ae0565a403c08178f8b4806072acec8b2519214505))))
(br 195
(br 115
(br 121
(k 7 11 0x127e321c8760e0b52b3f01b887e3ad040ce5d53c071143dc04cfcb406ea0a104e42600ccecb0e4f8721367019f812190f9fc2f24ad5933e41906ce060e361b81ea1ff8c642fb18bc3f703daf59fe3196f903d433b6098de7424098f8128301ff073a0553132c9093f0323)
(k 8 14 0x20c64d41f0531f7339184818ac204250e1fe40a1c836d2905f69e576a0063e7060461feda00d3f04246d13cb117edd4086825ed25a0b426f88c450503811023203d48119096d05f67aac5f1923092281948458507a8451b29007061898d942731d7a7806349a8328d5ff704521a4d605d414acfc4f95e328da786557a78af81648290637512fb2b25c811f2284eb24267637050ec099f6fe0d0c6c3b03e61c3b06fb131fb183510307106a23e8fa1f1b5f214a24fdf8f))
(br 110
(br 121
(br 95
(k 7 10 0x5fd107bb8c246e07cbc26caaf81bcaaf8676c65194be12374f71f70813b87f993aa1a67c1a606c407d599ad251942acdef5a4b7e32e2ba828195b15d4c5f1f87d1d57c3e5ea60607cbca33a8eb1a775f7f11)
(k 8 13 0x13af053b57f11038bd2342f32465fc44fc355fc441e2c0984826860481ea863621dd4141d66c590dd8ab8fc9b71c38881869bd1c8ca295710e074d0cf7a3929064ce7f9b0329b62364ca2c3909ba8e22d459d41689ea9f840b7b91a7e37e87069bfe10b702e3320644f540cc6c580cb7bba8d219991961c8d09eaebd8828254e57c5f1a6c917b60bd1fb7e4695836af2a324d864016c4fc4499b8d6711ad7d526dd4920622c363201f8bc9952f7f1125))
(k 7 12 0x17d550e221dd54dc089f8ae03af9a68ce0c8e41eafe0b50ccb3eea6a0ea14dd46c4ce23f03a28457187136229aa751f574715c2f130232f129ab8a7368e15dd48b0e22b2061b803291304a03134509))
(k 7 12 0x658700e8a22c38180c89a284865349f822bb1d4aed41f1a63c0c128181b06f1da55e1177075908c311143f8c989686218969189b190196b8b230911032830135f7f0c48ad6227e4189e22c48e7d6c03df55768b9f3f9f92b88220d8d623164f928f635a7ec43597883e09b18b2307106723a8288a228257c07053062601694e5a46c694e814093f230321)))
(br 200
(br 115
(br 167
(k 6 8 0x34bbdb22571cd20613d41897c083959be270521a14a3f1da455e39a403235fdd28c04e3f1da65c3e8dec7136901c135b46df48f135f0f5)
(br 111
(k 7 12 0x83021a5e0ae149e07614a409e6b02821ec3cd2e4517098281b37ae7829510e84f2fa519e361d7b411f59435a4034de1c0533c35a49c29e38078125e1cdc278d88c2450c2a5d868bbe328d22f87ab0cab4f6d0ce1a048268a1f868d88e1406decabd73ac0914850d0563)
(k 7 10 0x2f8bc012d21a2d850bc10617b43413dfa307a85e2d05faa4fa307abfbd85e268c405d94a4621a33cac9e5384e14bda4136bc141582b49385e1793d7c04949f5a427af89ecafe09edabe159f40d29696763b7)))
(k 6 10 0x2b5651a10bb88a71025710508cca11770e253d6cd81c463e4208dad35234f60ac67700c0e3eb2be0987731edc3e0e01c8c13238d81ac8e2670460a0611814c7771f2169))
(k 6 9 0xa4a23fc646824b7468ee0601d896f423b8465b637b654f056db6182852d8b58122481d0805d17b4f00f94b081292c614c2b6f2905b702040c851c1401c4d6405211fc769))))))
(br 162
(br 125
(br 151
(br 111
(k 8 12 0x30889610ec84211e4fcdc8c19ca40529aba381052c1e0a4903e29625a7f80a9e2583d449532f90b472107e766993c490b830fc2584e48907611a38762e86660ca2d43171951cfdc412a084aa605c7c0ace1b49612978f8160a5604a092903adfa59295a0824a580fda5a48494823e78295b3ab823a99074c01f7ca0a274125014c702c15bc0bfc2c149c1f248aa25054b672112c564189a95431352a3387cdcabea97a6096cf0e5d1d8913)
(br 117
(k 6 8 0x10042c06e8b2901494b056263082c612ba10040b0e89bc978c20985713c70dc57135f2931c25968612fbf9702d930b29011f)
(br 123
(k 6 9 0xba0506247e6e5e82f9144ae83e5fc485e74644c88bb884a1b978824dbc9d7c5fda0f5047ef217c971297c892281895d13)
(k 8 12 0x1317108f86e1044c133d21050ac8115828da04b02f60f05910b5812b2fc0797c080807cb808eabf05a2f4706e529993a080c0902560a102ded15f2048bc71028ef60a67851a3cba7a88eb581002c2265f2216ba0f401332f1143304cf4041402ca0a580998266e0982602173d2f02f0fe96fccc14c4c845704f141310ca45e5287df809e88e01104de266e0a4a097592b04b474f507c88282580df84a4b9102eb2565e895d79))))
(br 186
(br 106
(k 7 10 0x158d6f208e6af21ade4b47e4051e6441d0fc0f067405828159aa451e243d403f702b205d6c0133310d0275baf504e6f5901a3e6628e138c4d621010506a560d1742d175b1348c79011745a07b9f815c0ad9cc9cec3c89a566a135d40c4e8bfcbc417ef1d478943)
(k 8 13 0x3b5101aea1690620cb4fc2d57350ec1c5ccc531a81e4b1714c8917dc34ae6a2347030241e086a3126a458241dac0152cec225d51ce439117077a03fb2d5b174f9d83908274f109d6c1f64ede8e70906217850218b98c2ae8685f51f90c51286034c43f61ef266145740b9303cbd1717b12d6f20e02034243b030caa233126037a0052c1b66c7e560a03e04340d1ac2e5712766a448061a010753f0ac3ccd40f5d019d8310d093961))
(br 166
(br 179
(k 7 11 0x184911852e1448989871474208c39e8621c88ae3f98b91342ba16504d1184475943cf031861e321a30807c8681ac87503210b0842d9ab0886ffe1685c661081a096e390b6c39e3f25b8d9cf4351116170714574dc02d65741eac9a8b25101b9eea068e1881ca095c175b0721252b)
(k 8 12 0x248e286d5f0b00c22c4d5c3088227a296058c849498a6d85a8814db858162b148743c851596e430b2f003d1379480da9327a216461d5f0620591a18752c7c5f4892c910c813374b8515c480030baddb5102c1711c0a1ac815832cbfe145c76850e24295bcf61fb1d0ac2b12d751c4686621a95c0bfa2e870a2c86f6561a3ed009e897fa08266106a5eeb39e060747ec610b8f8c21ec319290d))
(br 201
(br 116
(k 6 10 0x831a8188b839b97a23c494c43100dd40197a2c5d141e91d0e244c750388e13030f2050186ad4790690c0d0f570052d3b05a624a0e2eb2049ceb4cdcf57aba4181abd3b3561)
(k 8 12 0x590061671012263b07450f8b233c4d14341c9288e17225648906b09a825351086212878b81f504a7a03a30cc3c5c7c1d51c47713508e7a0781886662e1a04c0c190f4346d031745572908b0b9b838db6101733594735018dd9e81c8494610df0c377300e251ba58073b1ba18b8199aac8851d6c3892ca402e4a0e62420c50c198ba58624b05a3acab8893502ca39ae78895d224d5350c371121a26184d53d4309a8ffa1b86963050242304352947590b7505))
(br 191
(br 179
(k 7 13 0x3c8745db7842253d031e4610d004032d184027ede00434c453108424a37009e8780d0f5b80208402aa5b224033a8e3cb3c027ede23800c2a3869886f713a47e626099280ec4ae9b863b7c87f96f2027a8605a023f811861a8a1283d7503210b04d0df30b86621a035842bbc80948f203214b)
(k 7 11 0x32121c50c6e1a0e28a1a0481719097ce5ef2228e2389f8c48518cfa8b8092f010d29570010b491e4bc19bcc48188080dd42f1449a8ba57174045c009e81ecac21aa22b83ff7102617e8cdc45cc45d10ebb1e228f5d3ec049789f6620f81033d252c21a0c6443702e8ee21e8fc76471343891d))
(br 211
(br 179
(k 7 11 0x40914021e5d97d8e03d76c6e010f007370087e1845790e81d5d1741cdc2b975e404fdcf42e83eac311614fcdc3590c1ef202122b26a03c52b25d224d5e4e71c4cc0c451d476f010aaa68381771308175d371d31)
(k 8 11 0x2629038e8131d910f4130290b570109490c4214d00f175918a887428c1edf4a0797f0c0e8deaf0602d5c078ca5e4428e8571d00e3a16621886285430c48c590d404bd17510e313451d792f031071e4840132a18794731cf2ca9a4617ef2020b9247931075101e2e008010b5735063f3ab9e8181fa0042d24c212523e018350b918ba0b83a8bc83f033c90a4d02e8e0b9b88e26f286186048117911d89))
(br 179
(k 8 12 0x41c3d342e9b894742cab80c42167ee01eb6e228596e860dd0403a28943ec021e7e0590c19ac80e6e2500879ee1852bd9e9763f25f803dcf4268a42f61601c840b03c1004012ecf211c29b9f802373d03d462e1eca387b7812a090891628bb347401c843c01d7f4850eecc4311160e4207624378980339213d19a3816305127a33790107425e248c0c0bc4ae8171196c3ec17d307374b)
(k 7 10 0xbd00c9109130c5769a0b8618fb8985ca48b0137f33151012263a8a0132fa209a8976728594a48c84b1085810ab859886239cc4a4310c4a48c0f44e941709dea887109a28ebc97831230181723002431751793bc37818177971470ba6225a685d470980e311779371d89))))))))
(br 120
(br 115
(br 117
(k 7 9 0x154e41c8696e395b4f05220c4d8db4394f230bb1e2117a8f108fa593e07ce6743503e72caa61a2a2a80c0a59edc0593cfc0d8c03a7c2d6e05ba45d76a081868e125c781e5631f14a405c7884214b068a8f808e64bb67c529191b)
(br 77
(k 7 12 0xa76fd268681f4107cbe43f7119c7e2616ba278c667279583e14b1858c61aca41cd387b28a1293f0d350971231dd8be632b0563f891129ac69e0f8233f630b01511be814504e6bcc3d94233f0d0313e1f6390063e2085f4069a0f87c51e4f007fa59cac4cb318fa42b17d87c5040d34b401a79f8d88900712c65a655107)
(k 7 11 0x44959a80a89030410f2fb9cab41fe729c1ca9ae8186b290154e1e6a1a01aba0d8b41d8c1ace46d07053f0393886ae80d0ff0e59c0c1c871395b0503ed441d97bc070141aaa098266a2d83db816cb4ac1c7c02c5d0d3f1b03af)))
(br 121
(br 111
(k 7 12 0xaaa83043150daa80aa38247e0c2d9c3952c5506238961b2d552513124c105093ce05436820df38787505c12502a8e1b05436962a86c5575c14f0e2ae0951c5541a082ba38292d9c540259cfc46c2ce4250092f74f03c0fb101432c25763ee1e964aa64602d831b4107)
(br 105
(k 6 10 0x221b128091b550712d492364b3e13ee0c392dc6c241ecf87ae2390be61eb71ca62b2364aaab60f883239f08c235e88b58720d88e0c1b09558b00d88a481f6454b8296906095567)
(k 7 11 0x5a3d03216e238a0c1fb5889189f0b062492b12c547c8b190641e60b983e8ef2028645b8287c32b602c588e2a864fc738b7971251c45eb5888aa6b2313e9c83154327e0867f3e769e5556c1fa7c2c03dbf5d5463e193d2577036aa2a856f4496d80f8a8593e4a1e460960fc18a9280f1ac7dd4c8c4c6b19cb48b03e778b6b23110bd8b11304ce551ba709)))
(br 133
(br 111
(k 7 11 0x1f67105a3638b2f78318d9c53c4b0d02d134b05aaec6650b8305a2609a981ca58d8152d13412500f0b029c8230ff12968b10d0524a8314574e50444906ae9e15dbec4603c561c34d406828aa0a968983f600a9bce0d0f23f04bb0f8be4636d0b3920c8f44a6815870d356747)
(k 7 10 0x8b1f2a8750b01a14cf85a38e6638581316d1d0c3210dcb0639a385cf825c7148ee0d7b55713519455026df6e1f0aae2b604edc3eaf5e0f81fa0fc2d5c3f779f07ee21b55250b4195a80a1913551107))
(k 8 13 0x451284aa203888c96e0ee2b0b4f70ac5326321f0752911662a2328a1bd5e1a33db89647e38347c54240907f4941281d62039681206a5ba8da289615d341a8f12112960291e9616ce31c2bf6b7a390667ba9dc6a121a479c221c2c050d4b9b12c82ae4a2a060961c165502c08e2a1b0e6a3f037108c92016c6ae8a3386a1c8d59434540b3b89e3fa0a464ef1608a28350d15096b))))
(br 115
(br 195
(br 111
(br 89
(k 7 12 0x29f988c0d1d08220d9868e46c22804144ff0e32a5f21a082760e3a035bc662fca89e0c80b965f21e1ea09cc6fa43980246c6da0037e0a1753fc0100440aea7f8be6141dcf8022f99d10d4d7fefc71d50d00fbb3901c0700d78df986e7103c6e03a6035f40d3f7014df702455d1b19c004a60d8c4194802d5150d2399)
(br 99
(k 6 9 0x1746c87150a47490f962a1b36054341b17e4552e3cc3052c68f4f26c1d8981f6d6ea016051e7e62a1fd4340fb6709c20ce9ef4a8809afb809d33f39d025264b3b1b01)
(br 84
(k 7 10 0x1f29b0d5d0093a368a4053c0ea13064f88a82ba720961306260cf3a132786727cea1ba808a82639008d8192484861a7f90c9c10d949cbf4340787f88309d3210ec2797bd987fa2f707f4c6b67090123)
(br 69
(k 7 11 0x49194872115442aba1cd642a461a0b46caa00aea1b55392106e0c7665f96e085a8b06360e01f3a0a43c6d8c2cc6d3a262744c42a5c4c6dfd50c4b028ca090d02407d9181f6a213ade20787dee8dd9b19b8053d04827d9c181d8c637304e1a41b189978e62906d24cb1506c1b410190f92706cf41b09136d1f01)
(k 7 12 0x3706102599b0f4bf4351eba169deaa386cc972d83071740d2eba81f6d3069180d970be64923bf742d03776cc9ee636020130647815090d5d13036511082a130608a5f97e8a8683f1eba7220c6c166b108b661f2967613b669706365a1d8741c92e0dde36ca0e05415db0d3181b636d144dc0908a0d3fd03b1978d374b2c54196d1f0141)))))
(br 93
(br 161
(k 6 9 0x12766002da2aa64b2ec13ed9f50cb51147cc744543861dfa28eaa80434db07b8ea21d01f283b50278e0f01151f)
(k 8 12 0x681d8d876a20e916d1020a08ace9f1b20c6ea25f656006444cb7d9d40213e3a1e27c74a25e1b020fe7c0d0145a110236da902023e13f7e75229f813bf0be0404143eaf8fa0a04d542b9f0391f351898097c889142d28ac650f0048100afc8393e8866fc35ff42dfcc81f3906e12022a85e027a8206b023e04bb49d3b9f07c5e036a0fe04bf45105236a1d877368306b67623901130d15))
(br 105
(k 7 13 0x3b552881f1d2d01f21f05195440fcb89f1b4f0ed442043debc9f3b052d2b0374d218d944050f8e85537070bb47fb6636aa189663e1fa2cf9d80990a3c6c47d88ed44057c481076364206236864f20414ac1f8f2d931065e90b68560a0083615c1806c407eb68aced446d1d19)
(br 99
(k 7 11 0xa59c0d47da81591054351f0e106531e15856df605f3edf702c107d1e0acefa5220f8cc6b3b0323e632f16d299b0540c9fa9b4a40cf48681da191b5090a40a7685232ce2d4250604e0c13da4e83c4f1133b9f17dc068a89b59f8092f07c5f4613a9f62a47e8150f70905436140513c0a3ace8a8f9a9902910c6863726d3e3f8a0d91e2a120a87e66b2f167931440a1f1901)
(k 7 11 0xbd1197b0e0765a267e3a1489e72055bc41d23c1a2a262781a6b15393f0ca2a1463e32868acd8da0fd0a9f81f7ed13e37098fb8921ea6078c909185e69918c6b6148c8c60a9782a3e5a118928f2905f0a1f34f124430de8c34a31f15530109)))))
(br 185
(br 174
(k 6 11 0x2958d10d00717ad02959781329f0ff510840f0ff1b4d0710a5212da0da7631c1a6816ec068b842daa10360c0d091d)
(k 8 14 0x6d6304f216317c284835531423607a881ead1d81e8a2aba1a24946bb159784d0ec6e560e268e8283a2b03d154d0fd4609e7d7fc757434090050a9e83d155ff51ae8680bd81217475c41d13036a7934ac6c3a0ad3c141c090341d37418244c31834dc138309e566d09350052136c9820ccd3c9a3651029583b38ba388249d2943cecd424c9816c6c3d0cac1c0e87c8de123b034a21583139f02f2790e14242e8a8680db80680d153f83009a8bd0091f06a20e096b))
(br 180
(br 111
(br 133
(k 5 9 0x68283c037672f78913c8534269386918169cc1811d9879b81693c1d04b3333b1b)
(br 55
(k 7 12 0xa14c296734e544e8da784c2805037674963bf18c1c05319080fdb3a498ca4e11e84c27ee8cf3f33a4501b01a505894d39c1dc3064e41d1c93e7ec8f108f9dd8023ea7874291f53c8c006146739130781f34f7d1b187ae186727e2f80948260780a6805a57d150d)
(br 224
(k 7 11 0xd09a0a5d8343cbe41906e3b057d0390d1506c763a1e82112729a015348c8915491137ebb0022a1a2e0ad040d2310474068f466a6199d8a867d74e89bba008f44e88d24decc0720800d9d280e5f20ea08787a2f2e36dfe066ec56056b47d050d0ac1a01aa6cafa5f20ec742a03474bb1ae7fe1a2a1e0382a72fa821181a2a44aec1a3a2e00566009ca688c3315498ff)
(k 7 13 0x3f6a1142130a1475a2fa8281f0a2aa10fd8680a034540a4513021038d82a497e0717c841a1e9a054340aa99042ec074d491b1188906898ab381a2f1f20aa28920b47d41c7f901c46beb12bb0a1011314a82fa1a0a27833e0899f401428fb2e0a01c89dd4bafaa553400a4a78d88c3e908340d5fd1047b8e09ca82e0133156ff1f3))))
(br 167
(k 7 10 0x538846d345b1080a628bc48e9461a1761e3b1e0993d4071f72c5d1541fa5340725c03a4c7fe589216bef4829582b0ac2baf79b05f23e8afa5321a72076b65d7425c74345623092566a010915)
(k 8 13 0x4e631e491bc3433c1cec15ae9b8281239cce9c1d1312430f2cb2560a0e01c270624848076501ecc126e2241b1f20682afc84d93024850d5fb0241a3e7320af07054d09a652b0d5906c1206cd6bc3ff9fc46d3a0fb299be5b3db81f35b03cc0d8799690807cd4d274a922292446508a8491b0abd8c6491f365c28480f99aa980f4789e2e360fec3cc6e2f0bedc4d0f9bd8aae8680856014ce566a539320105071d29929090a48a891d19)))
(br 200
(br 111
(br 177
(br 39
(k 6 9 0x2990432d6914521a95a022a1e048122a299389846214fc55ac2e8fc0e2ffe90250407cc7d54a4e4f657d)
(k 8 14 0x2cc65ef2cc0733a5046e10153059339f12165429b58992c99a7ec27b595a05508030a1f2a11a9d7cc7d8a620be8a2d62989d18257843c26361d0717c0f052510103d9746cc328fdf4a10f950361227b1a097fdfa88595002a60850fdeea0ca8230153af98fb0d6023f07387ca809e8820fd808484f7d2dc3c276f165bf055b3014fc6c1c2706c1fe511af2ecc7d319430aad9518c1b0903c0f953d412ff9f5))
(br 189
(k 4 8 0x2ac70c3079c0914fc7a0a2789e5fe4d63)
(br 207
(k 7 11 0xacb49e0a71f24f713caf74270fd8fafc48563dc98665f8840f8200ee7820cc1db4ac3f70d7963793dcc3e45114cecb6249c73809e816b3c48844e8d83b28287d1b08c851bb701c072f908995d319c28533303e182803b68dd4f7c17314a2d812743b5f773894f63)
(k 7 12 0x178ca93278285e04f813f09f420236c613e240fefcbb0207ecb021e645051d8518f02890073b0519d2a3303b7fe5863dd2547c2fa5e92c8108f81fcac48aaf81fe7050141c1e8d814ccfdc1993cbc1b1b8ec173c1ad9cbf1212a4f6d1b6329427879a5c7cc971f05652b))))
(br 167
(k 7 11 0x2909c51b5341a13b2c0d83d889ea0141f65dfd21341c6ada560248cbb31e8cb40684a980e0bc76405a5299a9583b009680d009aa9d99761aa980d3503b052d072b9f1f50da560383b1b08f14242249d9c757d8e1394c078a94afaba07ef2c0fe92b0ddd24c072b08f368493577b38e09c1c3a0a09d75462b0d97)
(k 8 13 0xb58c0769f0ac61207a2e178983db30bfe143d74345d85d90c28e8294607a825fe1ed2ae8680a2d05d8563090412d97f87b4aba1a02f602f26760d8318156e4cec1c5d5ab8906c7298981d2f09a3a26838280f650d5506d1f3350e82b01d953414832687d1b0b60c258c4d3286b386309012a631ae8680db804f8983015d4fcac098ee8c56530d350380091b1801530d096b)))
(br 177
(br 133
(k 5 7 0x1f0ac640ed3d9405047860edd46f1ba54d2703)
(br 224
(k 6 9 0x63031f59c6aa200e84748514a06fa0030a195d1f40e84142e8d4247a2ff07d8351f0fa830ee7cfe41dd7036502f5da100f917aec294a5303970115)
(br 55
(k 7 11 0xa61746f03efdb0230353c30df867b1bc013d0a74eca9b4a2e94346192840e5414edc73461931d2a19528b74d28657749e0a6025d05118743780534570c0e7ec039d81d01d29381cae81d946f6db0c9ecc00c5f20ec79d680601e709b4a8aba7a0ee147d118027d15033f5fb)
(k 7 12 0x1a65d01852a119a503eba030a4665405774a76fa570a980e1e8044d158fae852050e8c89e150a57d3f1d013f0a3c45ffdfb61e8c7ba40b7d288a1f83ca8d818528087d740e8762a9e378c7db37d280e1fa2ca8d81837d28d8d5a51d193f5e9))))
(br 189
(k 5 8 0x1f8282904b6b181803371d8830481b1bd91e2b1f1c6050526607636d19)
(k 8 14 0x7cbc61986659327818281dd38ba03b6d03810f3189f80f33b21050016d12ada52008f63601b6a7b184c2835a7b1849291901405191dc503e420f83e1e60fafc1939c14f416f7f820a4e020284f2f7530e43cc419c84e02ce420602c8ec641da081b682b28198c8f8ba528778a320cf040c149c1d34156590a3fd6d03e636702a516795054cc9e06248096d5a8fd8c65b39972a0a4648163331f350be3e3da78621f1ec033b6351072b)))))))
(br 110
(br 195
(br 121
(br 111
(k 7 12 0x11cc95c2f98791c6c00cf81f67371801056f164029a260029e6b31305e0513a500b4a35dbd8e194b0658f260044a2612877d7dd1caf9ca878db380daa9c87e075d61c440d8f84b7ff3faac50c050415c551c2b9f88d89925130924a3a91c1b250f02ad34705f32328a92829181bb11fa1c471f82f75870ff08f96e5251153)
(br 83
(k 7 11 0x150a41694c945423098e80ecd1dd3401291e4563fc3c071dc8c1311a181187f90424a415928a8120ceb80e1e3ade2025151f92f0ca2886290eb3867770e87999568993fd70aef22a4a182f2138c808d799250705)
(k 8 11 0x491602b883e20ff2f2509722d141c4412249aa1b45eb8bc959c0462c111d3f044050ff2692a789160af360a5a8881fbcd82cc856d8e0b39282ba9878252f705024115729978918f81c6bc125a0b4257a3a7e048382b82a38a6b103cee3c8ab78849185bbd0e77a13b10320a96b89f8776f135cee150523259f008d883ad8070501d7c403a088c580bf4aebe2eaf20e6ffe0a4d1908e0fb5e95c7e49a224a188542c5050cfc40499c7e4bc078ab5405d38b2d01)))
(br 133
(br 111
(k 7 11 0x78ab843270d0ce1e4114c9b1d53f5da830e0655c5ee228fa1ace262243820938ad750e5fa265742986c3c7808a0a58ba23539b0e63393044416f0d4cd2c1aa08b54d5d1c23a88ea169bc6c46c1b0bd87324f93e36e64d9ab628e56b545a36d889b383acea1844d4319f88ea3a83e49fb1510390f95111f0732a4aa89784b9d31c4781b1434101)
(k 7 10 0xbe61eb51b55110ba115537011550bea3e25aae03c441155014b5dc0411005c30f90576f5d715c08b7eda8a86aa80bd0d4c11bac9a3cf8e63398c3c11d51b4029783c55ab0a0aac4158723cafaa16dee3f70c0c87b96c93439f0135))
(br 111
(k 7 12 0x21c6d5c2e8eaafc221c4b2094dd55c6d149b1d5740fdc1f29b0d47a5c384122ba8825387571502b0e2648e2a7ee22697e0a31b68a2052f2740db112e5e823f430fd5321a85a8719c3e5d55c0fbab6948ce057954106d9c3c6a0fe534527e2da258a45f63b68fa48d3350bc8623a88699f88be648e491b330c70f11f17c168d999792a17c7892bb64743411501)
(k 7 11 0x11e8a1561c43aaae806d7ed91d3e7e2a0a915c423d14275040d1fbe91d745554dc290a811455522d9a291b4569f450af320473c936a0fd6b0a1fa6c252d2b3ccf8a89858bb9886d19490ba8b9911846239a05b0a5e08a11477b022ef62628601e2f25e16b349c20aab682abc8fc79485e25d26c6a23110fc44b8b31c63d1c58bec70f11f047414c95c3dc0f332f2d150109))))
(br 185
(br 174
(k 7 10 0x1a0b89aaa0e00eda0d170d4028b8d5b4058b770108a3f05e1c312292898e8311d0823a2e0bb3827268380873051782f05bb2f409bda844ede4d1d252107436948084f52cc3c6d5a292109)
(k 7 11 0x1ca68340516c441c251144c4b8b8415d15371d0483a3708c241304cfc1fbb9da4eb64a425982b3e05e17b6bc8b80a15aa22eda3725d0ddc1c3710c2543c4407937b770daa505116ae075f509eef60162cb715e4843dbb82f1306d68134d84f3f6217b82f13cfd8d2808adbb91462f68618c1e30a79290901))
(br 180
(br 111
(br 100
(k 7 10 0x26c477f531c476fd314e0a84ca8150108b1cde1a1d41015572c97b86f26a3e981bcf2553011953f909e72a3f23b445047f90043c8ede6383a0295b7bd9820041624dfe004143b3211493ae14d1e255c4759cf0878e0b31ea2201e1e23f34d01959f367)
(k 7 10 0x345c0d435044101c3c6c29868820e2e220b446e7d326c6553378680b815057415d3fd04d4cd1c37b8d804e98954c8c29afa81fe2255a92cf2a13cc8e82e51d11024d98d8890e1741072104967e12381c82cc91c708feccc3d82ab4345c29d359d246c0382a0a8299bc8494ae98920e11c1f6ae248d99a6843c30d54215ad0d4101))
(k 8 11 0x8a1bf94dc120148c12988380b2a02e38c1056f210ad761a86ac814a484807115902431251241641c444a0ace03bc22f2504cc908c847c48415d15131322a03fb1e2a26120363c0eb200599153c928aa12015541ca703807552f6656c27671d211f00d80a822e0e599abc82a112e868820524808c7c55c0e621ec1c4157057921041314308c332d2901e624b85aaef61f150901))
(br 111
(br 97
(k 7 13 0xe7092c72a12a9232228dbce1b5241c1534070015b6fdfde4c6f9015fdc0e17896ec99bc8e147b86ca3b6c339d0c28b38a2665e20e6cfce0d996820e23b4cbc7640d8dfa3ff7f707164ce4c0fdc098c0da681baf41248a228ce87236b3832aee05414ee031c2a1a0e59ccbc4431a9a63997882b7e0705a50a40515950d)
(k 7 14 0xae4904a1d0697a280d0911c8253571504a262325cee03b18533f372828882507444465a071dd0e0954c8c2507d71b08c410e42742025d75f773181e6751282d88d8262300e8223c38201405570172cfe4052fdd5d963f25e69a7c821284a1308caa98a908050d80a2e1a0143ece0b843a798e655041c13083362e1066c8fb3870d110a6ce298689b5d0a6ae51a7334759))
(br 97
(br 117
(k 7 12 0x3dc550736c31955283caf8974940e23cd00719493148f791160eee63b2a2304417b7703514770354a3b8fd8809bc8fbd98a190a8f0a333422a88c332d571e5b4a4128d66c7908918f2772d15)
(k 7 11 0x17e7bc50cc1aae0ccee5a6a295e44e295e45c051c6638fa83c45de5b4971553cc4d08817b151dd12a0bed8282e8b51190321ee2556c44171b16c5a8b517b770703292310945a0a62805c5250145527cb641176d0779099e1252c4e111071b29569e299c1f9269280a10c6cb44111077b25c1281b5907cb05197721))
(k 7 11 0x5925c17f96a190bb8371d0d56434471b81a069a81d6425499e48414450888a1232dae2f110239f25c6c7424130d8bb1bf2c6d9c09f08be64139f252103403828268382b388ac8c82a0ac0aed4ae5a2a26123b8342a85c4408aa9b83ac8ce0539f232a84ca85f122c3cddcbb1edde5453e72508ca74102e222b7069d9c741ee4c18aabcaf8818ad9287982b171107211f))))))
(br 105
(br 180
(br 97
(k 7 12 0x4910c609096415e4632a9661788e885e8608243860f050b0033f10843ccb5340b44c1096a68d862231e2480782ac8c43443164141889b0c1f49d10b1120a019414c9082d7d86a9082eb8190f3118206929a4e10d34136544473a4818f989211d94f)
(br 121
(br 111
(k 7 10 0x4f492ec0f8d958871103c114189883d1491b0b0ec4b89366763616637b210f4b66dfa220a0883209a79826e14fd3b1d670ec709d8e9067682f9e88644eccec6c390fc81e891f10b7b444ab964640734afa0a1d83ec742f960e414393fb2ec7d0bed20c1f6391f1d11141)
(k 7 10 0x1397a130149c640dc18371ea02b780a44a4ad806c9c44747c490884e3a1589c760a32ce1259d160db856c6082bc9a63b1c8bd5bb7031248d958f879824a68d88c06f94ac17b45b0edec43029e44f02958596826029581d1f0cf413b05271955))
(k 7 11 0x1f08aaa5e6228483a1d8b9244c968220d92f2a28180b91554741d1045c921f8443a8a066e02d570b9d8d83e0444d56bc1f01a4e083860a56aa6e088fa36044ec5c0ecaa2226104447d1f55427879f6c4ec6c23083caaa6e161f46c33208b8dc21cb5f42e10f4afa174111050359)))
(br 190
(br 133
(br 111
(k 6 10 0x8a278143680bbd988a012d6313436d98e47c77d6869380dd702e3e016d65013a55983b172d633bd4a4e4f880a0281b5b62579552b2a0827010ec631380a8816b7a85d8c39271b33)
(k 7 10 0x3192605cec364a3927013bba8928c81154444640685b662686f67ba39271f6703e27209d8251b33014111f044bb6f5e1dc0a4e4987c0285d280af7ca029f9baa84a35126760c8d80f721ad8881fa33116eea20642c197721b327072ae2095c2e2216cae7609a3eee36660b95a459380f34d05eb4c5dd44118884c2f3b212d0635157014844f0d126a551796501))
(br 121
(k 8 13 0x79e5168f219011c27613031b38483168d9ac1b1399404442baa8aed608a7980a1d8e95e23c209c64f2098ed5c831c83ec4404390b44c04bc84e22027084e2606368203b0f9d7022b3cb379ae323603e75c2d49012707c0c93cda3601056506caa1546c74259c499d810e7e4cec3b11e10dc934f9d8d86b8c5dc19b32706422ca0e554240b95c441e65a02b63bc4437168826b11b106bef115706404eee822362575f70dc6b16dec6bb1110f7077b753f5ac170111e18b)
(k 8 15 0x2524048581d09158c80597b181a28175522824c10d87e8a066e45822c1450441262d619a7f262248581ff8875acd3f9317709a2464c21c9d9bb989383f9791b5259436b181901f52dc105270da4f6318d945a164b84fc1637749030dacd288586d47bc825630686d2b888581f52740f71f51fcb687e8661fcc9ab9271ef3622ba3cb40f713e46863da781908d983dc8b0f3254465aa2ee620b40cdf85ab8934f77490901)))
(br 121
(k 7 12 0x111d8892d5f31dc3e65cbd04c491b2d83036ee1204e4c2f790b443933cdbcf8a3ed0145e5a7918eee3c82db8ca7910d47da03ecec265af6aa1242cf20ed6c133f117a2cb4130b6ee2e1dcfc46e9222023c89e1e404155c2d2311706393848c45ac4d0e8270504fa24ddde103ba20ea6d19764185e62d4d11104143b1d1319)
(k 8 11 0x24aa811551308bbd2bc18898b116b06a496d09a62ee249dc205b4c5341b534ee621f24e2decd3605e886b6d4d1253ef404775a8266b4523cda0355d1e5685a114377310c6ae27bba480848aa2a9b89f1707633120133e16368ca2898e8021d8041427b68023f2e10ed0c6c7105cec4fdb8561ee0a04c95b75505c0446bc159dd5477013701a04c44659c0b92cf84596bb8772d17015159))))
(br 100
(br 185
(br 117
(k 7 10 0xb7359328b3586d1d194519c9f0c8e8361d2527c12cfea86b435323210944598926b403754da2d310c6da93a24589b513523c5e5a5208c3bd53107f4d4772547d40b088c5ecb42322811d531b14301)
(k 7 11 0xed6f04a96aa01370aaba139a862b70624a18a1c4465440ab78189ef948eba129faa9b8e833af4b5dc05a0c43772d014ee2f156ec95c4089547901250e9b908352ec95542a13864746b0a14f1251901d45448cae8bd3517a9e202b7b628eba02a219c944482e8a32ba0da4e6a7901527677701112f3))
(br 111
(br 69
(br 81
(k 7 11 0x4487ca6897150d1589fa2387d83a76268354d0f9ad87065664704839d35243e61c238e8a515052249515499bbf2242907f6cca6192700a1a2a460097e2a01e23f3a237a384115e5bf9049212cf28928e561bd1c1492504fa00e8d9b19ca0a8049c6f470f9055aa05406c43975090b)
(br 133
(k 5 10 0x2240290959331e08317b96ca81a165602e0c7c4444623c7c01051bc8e1fd0d15)
(br 68
(k 6 10 0x4a128f8817fc38843e29b6627883f2be042161d1f71f1410833fa26a788478fca79af81b4f34f985e43216947dc7c6543208e423608f0f360927ebaea521156f)
(k 7 11 0x280085baa2805758902d420d95a48236f31d3c45f02f01cf2b50d3c42c17a788068de3e79be942b07ee5c2b084bec2f745434c048cd100654444497d8920205908d9128f1548402cb8c3431785808a9660082f954f310643da5a0084b7f8f98390101a5fa39d34050d0a4862f0b011b224890693918bb9504d490294a279c1a034051e0b4151e42162a225348f451d99))))
(br 123
(k 5 7 0x439741dc488f1092cc8891f1e503fa9fa3b5741)
(br 87
(k 7 10 0x1bc846f944500524a503774541b013362115053ce2e84915090b0430b150d3f5990152d1fb02a5a16b2a60b21a29e64b20272908d9ca22056160286cd93a390117692528281207df285908a89b097283ec0b43f68b356cd9cb0e3b42443e50b4fd5741)
(br 78
(k 7 11 0x2d268f9a6400a4a2454850123efba0083e20fbeea6d99aab313a029a83953771c008014f3ddd509fe8f6608c566dbcd4430543c2bc1005126e8a821157d02a0b73a3e081259beb7f8f9805c120c7dc418a9063eebf614bce7e2373f59900246168aaca981f30109d9f3015703f3aa704a0c6c6eceb5443cd937062b84be849951fd43e2ed0b211541)
(k 7 9 0x45148447d2aac4542c43d29ca160a004b21f5d443b1150b06f6227405d4154c5915a9a3ff03f386162a6a1db9e2a2c9f988e021488e9a049f981fd1f77091c054c0e4ff46c010247dc599d827b55c0254caf368703975090b15417f5)))))
(k 8 14 0x2e8580845006f5747cdca0470d55009a80ab38f95429aa805e48413cdbc82aa22454423e3a6e1249e62a2489306a60ab78f24513a2fe88c4a5246429cce3a421a87f4ae1826a936a1a868311ff8fec78496711908a8f8251c9245a52231e43e3c858a82aad01fa52110a96833ce8896239150b1240b15230b4861bcb457a4248b4a453230934a2484fb25b105a3f672162b327ea16892464e9bfc44970bce4547cc0b0c40b4923039530f72d570109)))
(br 112
(k 7 9 0x5904a42aa124240402d24040502c492553210cc3b12060183e8681e58013b08803a2b612424250933fa16008681a98120a6fffba06664e004243fe8521a0a02a640d0fb7d0cc19beb283ed1c33172ec210b490315)
(k 7 11 0x11c44189248e22020c5321e471d524cc1723813cb54d1c44171a82e47533b08e708d347708285cec2ed3ce1238587f88e4a22a6420a8b40cc5e1eeb32056c51c1507e275c39901b628e0a03cc352e0a42a1b0a2e13c2f996b399614b7c99a68151f0b490103))))))))
(br 171
(br 120
(k 8 12 0x194118b07711242a0617cd407af23c4d868182573071f5906423416ff63f4fe304a9205f1af843028963d15251f06b05231ac44051900b0519730fc46b992871554f8387271034f652119bc6730469a0f78ee61951492d41a2a0609183a7a4855ac078c5058c8b61e923603d24e616e3292735b231cd0c4a8f84625e31501ea60551c36720d8388b750dd388b124f64b0ff7f1820fe36b114f2109)
(br 110
(br 123
(br 121
(k 7 11 0xfe1781af85b2738e34dc733f9c632123984773e11fce75a08d1cc1671cd040883adbd8f87f01c78124e31dec0aee81e21e497057ee647be503211bdad9fcc7474f91f4b0bf1e468220919279109c71bf98818f1bf8264d9181d54dc2db8ca6031c4649c2f5824b8e388cb9b2807af98b8cbd0bc649c530cb9848075519c1785782ea298acd92853c116b835a31231f0b)
(k 6 7 0x3f0fc3f8b8d2be243f16a3e122a2d45522e201dfc2d838fa240587d747e2a0798e38bb54484ee33f8d37))
(br 121
(br 151
(k 7 10 0x160207c3c00888591809f4c05ec00afb8c71809385968012717c5fe32fc5601270b14c26b50034611298785629ab51c26298443d2c7c9423e98924a2be541fd30255e136c4a63e4a1e2bc1943dd4c8c1f04d4c966c5f01005aae33f0b03)
(br 179
(k 6 11 0x2eb5e0021efceca2f0f6ca321618fce3eaf0f7315e1f5b3651a199117fc06558e407b94d970c21afe9cdd655a992ec8c365190b03f9e17c2dec5baf4b27)
(k 7 13 0x15e1f2a29a5afc78004b6bc06be1900e06194b2bc3d24190ab272227b8643c964e0581c0fb23b387f012d000af8783e6e54b4916c9c944428c4ebe02c9c7ec43f8881f3fd0f5301f1925ba8e7464b8cf4b1f006449d6c8c17c787bcb27065c773085551cc056c1707a9939187b096f6be2f8f23407b80a580b5fd5301c0353cb271143)))
(br 117
(k 8 14 0x1d2d3524034bc7c540b134fe2d5fc2d241f15370a23247a480d0302f2bb5068f8a898be730cc9c0732fb5b2503cb5ed0c07b984ee301e4e735b4d23105c68f111024e1383eee61601c27332d13f266f10dd6c948f23c940f161ea20648f0f0fe5a0305a9f681230885a68329138c39ec938643d45246d09c139cf642d0c350bcb41a8f1b24e1e23282581cd1cf646546a45f18e1e22f2583c7c05a043f8c3325aa45b174cc33e30b271501)
(br 111
(k 8 12 0x4e2fc788ac85e46939c618ecfce15495f00ae63db5c9c2a8d0d07fa63bf1d423361b59c8c0701707b14db383616a899ac97e1c6beee7bf9b118a8f8083a86827713f1500e22b23989cbe1cdd47c0cb2834219f99380d51e38d0475f6719c6a3f16d105fd245f17c11c368cbc7c51aff182ff332715010b05432c48b9368f00e7233a385c456433888984e0cc9c929a2490c8c2c8c91e27cb11035120a069944f91f15014b)
(k 6 11 0xd1b8440109c3e225a1b85a39a185bd92e8641f730507c0f2d09ce31f1751010f600a1ad8021f1911072bc61d793801271512a960b002160d271135)))))
(br 105
(br 175
(k 8 13 0x1acc44f045c4d6ca288955e04d540e5965cad6a93cc5ac462c6dd8abcbe2bf343e4132fde8b7270e716a203c62d3c199389ee686ca021ac110c89ed6be63ea47944fdc668584f236bc10326b4f0d635aa93924441cf847626a36a16e08878939cd0c078a184f71993924e63f20c43c361141047aa1956cd5fd3c1fccc77aa0fe67266a13a2c272f2d51010909e1102d010f512759)
(br 180
(k 7 11 0x7f32466240d8442401890132f03d349e36458fe16cb404c4443f88af4123a431e044c913c3c240404404bcc0101a00cf98b9fe81c4817311ae8b1f20e586e028ff584d090f8c90833010ccdc1d8dc1d8bd782ad8333b03e6602371b0645b3703e5eb5e208188ac9382d11844042bc3ccb40c031caf6360c919085b83c04425a1105c9901034f49)
(br 190
(br 163
(k 6 9 0x15a262d9fc0c89adeb4042407996855cb939096e0d8985b1b210640c8fa8fd65c022be167f38202129a10abc113f8364222c221648bd897271901094f)
(br 133
(k 7 11 0xc4b5440025aa238c0bd692a8b18fabdcc0042e067637215b21927ad877a4c331f033b072060e47ccc046e360086ca4c6e64173b0b6362d9d8e4047c6ea22d86417a8667c7bc0c9c85eb5fb2931127)
(k 8 13 0x3947cdc1ec45664e03ce4c4f2881e69a2f991968974f3bc919351190bec2096e743f44419c0844335103f4161fe044e329fc61546c2f507e918b6169da8b98f609a5f65a3616a885f638f6c9e1fa231e12023c8d622e310622e32d3183a08eb88b113af7c5e6227f183ae61208683aa208b836ad1f50375a06d6c5eac105ef541dcc83e3613dc2cf7ab5a1c83e231782025ec009bb98e42d88d7eb96e430e8d6194f312721)))
(k 7 13 0x1d03d8023590a688874c57e3c09032ca2bd9414279464f0cadb291908a2af597306411a18115516a6808b6822869a5e602134043b1205c51b65072cd70ddedcd542d08808171108dcdac04c74246e8eb28c908373300ab60150cb404398e69eeaa1353dcd905010b0235f6e19592709c2ecb4224200a8c51dd969160111094f49))))
(br 100
(br 180
(k 8 12 0x11e5e0a6028ebe14c5ea4f5e02e3c1fc86220509c5494840bc0b3f218f05ea8e29976bc9c74dc2f0bd4c8feb4b81d8902a423dc493811010aa4af889196022a4e1a469640cf0f0832e5eb3361a01b36398ff08e1e1697ac808659c91c3c2b2f21151f030cf1dbf820bfe59c8781a4a95978226a83a6242a98f0455202d4c32424c83e5ea6e85e3eb7cb152700231ca6411ae791e53a08d5ec6c469a154909)
(k 7 11 0xe90878210912a6218a6888423abe04a42be9217984951097301547579b832e23f15e2219c4404bcc359c444250e9b9081e93268e68649046861d2109270dca20aa620ba670b2701112f323dc60bc7e49c178085e36271fc1f923734306427a30651e5e31c04d95185865cd441b4041e20d271509a9))
(br 95
(br 175
(k 6 10 0x6b066d7c60866f17220d047c52f103ccc910a6664887cc833088fc866a28e1997fca729ccc7e5ac9c066b49e35a199b989e914901)
(k 7 12 0x4e1469a16c8f7e012707cc03cbdf051b7e3e4a4225c1a21150be7f2c91321fca3808a85b03d4cdc22424e10a4524240bb257c0172f07e5823d6a34353e4044bb043c84547c1561a2a26c49b80ad905cff41910ccd4605d0f2e3405c8f2ea64b998a80802d1cec6fd60fb144b8a84a990938194129aa6420fe9a4f5f1ce72ce33014903))
(k 6 9 0x357181e00a88be0f115001334f01e26d8c80a8b98a14f13c5aca914902fd118b06b43112049505879cd44a34997c0f1314f018f09))))))
(br 177
(br 166
(br 115
(br 117
(br 151
(k 7 10 0x27c933264989329879a83fa990784ce9b55d1f08c518f85e2ed29a19ab58cbb306a134307b780f06f7f3231acfbd581ecaa606218534399264395fd599bc39274721e2a62601fa163e01a1b58429ca98037fd0fd5962f5854303953a307e64c6f031f0f01)
(k 8 12 0x64fd56c0c8787f926a3a1478ba008fe8034200c7afc80b02f6e6443cb08c131b1f708e74933bc64498ca98787e8030b0576a9a0599522018fc01cfb8936f652fd4307f5348c00d0dad3c2b2e6f4163afa39816059ac8d0c852ea4c3f5178df4e329f5214cd4063b74d8a360ac2c740f0161f325e8061626006865f214c3f4063e07d3b591802118327ea10ff0d4023fa067a400e6cc86b354f90fd5b29))
(br 97
(br 111
(k 7 10 0x21cc943866d6863592c1ed1e7ce0b9db18720e415d453598fc8ca2d61e648fd49f220c8cd31b990b2914c33618b84c336b0142e25ce44d2c29df85e261d47dac2c06ebd4dd603dd5f4ade699962e29b581bf5c3cf4ceb5399330f15)
(k 8 12 0xc4a218aa45f11b17c45987ee6a8c983a736a5442e32144875b2927454098a80f358aad80f35ada883b1ce756c6f1b0d6b6a21e614429cd0fd1463c9d13b6a1e6b2bc4c557c64c0f73a86ca32f63c4379d06e766b0f75b5302fcd27d485b0f0cc175b1f04facc92f29193517a2e0280bd43fac869eb603cff51e171b00fa102e3dcc2ea2621cd3c133985d46a4135bf50af60b0ce645fd2798de7321e16c5b7b8f30cf9c0fab170d1eb3913155d))
(br 152
(br 111
(k 6 9 0xe61524c029f9fb8e30efa161ac53c3150851517649ae246f1bcfca61d9263653337d4307dc723981b733f02c3d87537d07d4af87150f)
(k 7 11 0x29fb414772b6e3de53a9843b985de9920783cc3a07d38c87c871d81c87948560dac0da74641b50c98365605b768bcd9ff9d838b594c1dc9a89315cf81d931f145ac539882d87d281f26762781e0a6196d47bc641c4c8a871e50e8e2873e0937d154316a2a16318722a1e3e0c42c5127d4839ef3aaa4a7310f1903187731597a0d5ce1e84bd17b95d))
(br 112
(k 7 11 0x72e9fa8175d15046ba47838245bcbf574f45d01dbcfc2c0aeac93b307224549f42c25be8af4ae8f80bb8f7b4c8721c2d76e40158c2a861541c9d72ae8367e160a837d39e02f0c1e06ccdfc4132183fa46e9f50c1e4bb31f4960f1fd4d0544325800a7ebe6167ef32fa14c1e2864b170c659330fab03)
(br 92
(br 111
(k 7 12 0x4f8a943dc143a7594a1c45cdd1be7334300f1b3324c13a5eb0b02a7e3983fac079fdb84d6a639809d285f5f4e78c34f21d46070b25887590f04b3ac3d98d407337f101c33431cddea50fe94d00e47e4be5f4d60a21f2b2e61652a1857866fe25f2fa298cc5d2c359fba1c2a0ccfed643eac0e43c3f0b2919)
(k 7 13 0x174384d4e1f87c3f9f032ea5b34e9dac4195ba41fd0e6df2b2f1769121e756910563f29448cdc9a85621c990e0e85aa893112fa57563e014c61e9144aa4641c5ca643cb9730870b5503c7c5b15dce782b1f4d3ac155500f15eb054366603e7d6c7c731cf3ee7a4931fd8150b550861da1b9911b62b91058eb395387a2451a9195d))
(k 6 7 0x3f50716d7407075740707575542c0e83d5be95d1f0fc711d1cc05d59f9746c0d9c4160f3f1503))))))
(br 125
(br 97
(k 8 12 0x1ffa14d413e35526a3f62b89e469d54494c4062b62e0e5715c4e90d6d44d42b807cd2531033290b39cc5d41b81d0b52234943599ab98aa80f94eb81335a1d49aaf881991b624a62066ae199298aa8a26a1e726288627f227826128cc6a2ea25e5480cf35d433172528ca94fb5f9a948f8c86a2d87a0b7d32667022e5711aea1bc5d4c45082e3439edd49a87fe85188ba88a93505c17a98505b2533314f284811705e242531055d)
(k 8 11 0xeae8338125818a10ecca87026a06a061d711c4067612625231d0469e8ea0ae8104150e240cde1c28c680313291ac77af6adc51c03b58a31d13a5e2a516fbd0dc59416c75c526359447133190cfb40c948ce43a0899c40cecef4985bd1218ac1c854d80ac7e16241fb40e9461c3fb17a8ce057419a183343890830e52066e2e2ac820605c0c94431e80e03516500a0b8bee2f219ad582f2266398e66a0b93f472660145c3fb3906cd5040cec0141c0c07233759))
(br 105
(k 7 14 0x6c726a35aa825035a1e6af886422aa620210e33178903154320c8b82e03891d00a028081e9fc828c8b80201e480fadd78cc3303174b021d335a006950e81d7554d852b44b8180733ae428078a971705004c43ca7a904302aa9595a00b7f6aab1d7030b59)
(br 110
(br 111
(k 7 10 0x294544c15056140aa166cd40a021c8179b1cd951c22208870a350280ac8179b0048c11809fd822048980a022a0894dd70e960884ce22390e262a126179f98e756ea521bc7f69d411049f2bafc8eb5ffbfb1027366a2a0217e846ea388e68eca0be1c446b88e21e183c56c4332047c8d2f27c939deb7501590b)
(k 7 10 0x23552b8064bc44e53e002320dd9c031a522a8220f0115a9350dc1f1505f923312a45d0b02c8dd4a90873fe62aa02c541f5a935010905c150b1270e118d0c8a5258a8f8870b71022160bb222a0b1c70f1aaa02fd0b155d1f371d))
(k 7 11 0x74dc0c43c04244711c4455a39d8860b9efb433dbd54cabeb47054ccdc7511c150f05015475300a2a662e0206016550109a910eaa033430e1591046623442c1d1a8f8a84a03e863ea6b52124482c33d968265a981dd7eb2f873ac02cf1d79e724b82e2b432f150313)))))
(br 164
(br 175
(k 7 10 0x17cde508a16497e68881b8088ee40cb28044606edeb6b21bd6d84d401ea1fade3591d586f5ba1092900092ba8c45d17194d6e449809260bc73d15d373d0df42cac200cd08092ba83ff01350951)
(br 195
(k 8 11 0x6f254bcdc746f1c596e48d5c988a30bf349a0c65eea520605eaf9a13a4a329aa8c68620bc4243157cd06575251ac694dc8080600544aa0bdd43a808883f8bdd405440c5d3844ce23a7a09f2fe5f570041303510edca28ca0900c5219a121fa03ab231cd7a278a4c39ae9b9e8ab73655102ea0ddee656a1650732b6511eba7a0ac935f72f9559f9b82fa147807d50cb2f1070fd1fcdb629352b091d61)
(k 7 11 0xb24500366c6803ad59510053c27ac9428a07acaae530a2e0045c03ff17a17f01ad03dad018d03d29655935064650487d091c595d53c32be9197a1cdfd9545840ca6e522e0f22ee28a17809a11947eaca102eca20e863ceb417ab2906e825e9c595f48745611d)))
(br 161
(br 115
(br 123
(k 6 9 0x159f824bd86006767e20848781f9d83fa12aa7f3117a07ca6c6e7aba0bdfc06019b8be48979d9f80b5500f10f05a0a45fc260417c2d54fe0345)
(br 151
(k 7 11 0x303cd45b9acd40786bd00401031ec02ba7a1066a059f81fd39e00cfc1fd352ea080f1aa9a852e0b010916e6a03176f40101843375d3d12e26c900c01ba44f3c1f04c0d04972780a1806e908a068200c3c52e021e125e03c0405808187b179b82b2f00f0c7f307db3c3cec03e75c1f1e6450bef43fa02ba04c1f9e2e8fc3e17c3c0d0405bf981e9f64f01094b)
(k 7 12 0x9333090f2f87b3121442849fec087b0ec72f07e760101f527d2dc020381090409a81dfcd67612ea46202208fa819103d0a5d498084ad83f4103c3ec12cd6a462021ae0403e900c5fa1a80e0504030109754f01c6e17406f40307c8bb5a27d526a372f3d51)))
(br 123
(k 6 9 0x5cc90574e27a0c43c999111a5e96263d8bc2f710079e7f01e96915f13626d747e7fe96912f1315)
(k 8 12 0x548c554bd03c0a899ba580f1d552be54952865e220791a1ff809783f3045573c4b12f458e9e2be2a7a6a1e41c0b750f211075502c0883aa80a33f4a4d878979ff9ad48131ec04c410c4dd42c04404f40d844041d5514b70043d5f0b096a91fd0f43ffa901351509013cffe352c7ec0f404540b35a1e7a568031a03d34552e1cd406ae201164ad7cf407808028a21ac824c4c3f3c017b154b0b03)))
(br 167
(br 151
(br 180
(k 8 11 0x2fdad05e6e263a04d643d0100226df61745917009e823e78786e02a3b78faad32cb27fe2c859789cd88e2b898099fb8592e0ab211ec4470982819cfc6165c5c048c0c1b97ead41789894214bf4de61e460201f6a5605e273609da806141304c042cd4079bcb52f131d090e42b3eba8ea1e0be241199d58ab17d82e5fb2e0bd4f69b81597be8de61e7602c0f0e5357fc4da35d01f9607a7c818082b2f1064baa675bc972fc91ae2b5d11be84d4d8bb6ade61a8fa8a90b010f0961)
(k 7 11 0x392beac219e06a33d0af0e68c0735843c236b66c4639eac56160acbec3d0ac27743ea1e852ab0d4ac242c00c06bc7203ea6a12561ec204d4af8bf4282f5a42918199e3a16a2fd5d1d0b2ae17e57f6235010304c3501090b19213524984f93d0304ed1859526e7aba159f4ad97002df22b0ce03922ebe85993521740f19b5ab7988252058175297010f09612f))
(k 7 11 0x3bbe2b052cf2f0071cf4125c89b3d37c56fac21567a06b2160e97252468080180aad1a7ab22884d81809e82b1d09610f5480c3637b73468d023176497afb5601c6a58c22e4d63431d5aa4059346f05ab5946a5878812043d8429164012c94d18b2610fb954859308dd610bab46e3b9829b90158430878049856ca6a694510ec740766a1ec252892b1965))
(br 157
(br 174
(k 8 13 0x6f1bc3f6ae195bc31df5105b17711bc1d98ef898e81bc95fee41cf0c140330b1d5804c0c3a7a0edcba87e0ad63075103f60e3a1fac2560e8be6fb98d0b02b9507a1f65b3fd2bd8c2ca0c2163115a885652c6074531b610741db9009c31d6131df1267ab9037c39e81ae6940f74a0f86309fef81ec7b998009eedb99beac143c5c8b81d5701f87e1828bef80897dae4c22e0b6e22e611d184221dd1074070743cd8534ae4451a9)
(k 8 11 0x50140c178b8edc8055f214bd842eb0d48055792af6be0265c9c818280aad0544d84b9018eb7a583d8b838020027aea16120ffd0e074b10e074b8514a1e1be1cab074b0512c7d05e960217c14373362378bc0df27e362022fb3d750b0306b0594854fc12c0f10f155301016366fa883801a100454008adfae8079cd4202ea0bc4ca102a182c699482c0a1e3602c3c2f41511025f8500f12f850f05e26c30030a050f4b15036163))
(k 6 9 0xecd4512f4b73b4f6101ea9527b805030ad842bb96f5f0326a0b8be0a68464d6e40aaf94232c3520ac5c5c9b9920e569f45dc9610372f97f92b4fa1ce4e883f60547036f4b65))))))
(br 157
(br 123
(br 115
(k 6 11 0x1754e563882f5a30183c1826518384209e18429feab02f46132b2d0cc030996a580e039c4ad9417bd3b084e65d0985d908a43e9c03cdee639a104ee8c3b130709)
(k 8 13 0x8302e960187888e1a30e1a35b4b02406a30f3b0550f1b0bb992511655090e736b5250b0b537bbfd9c3464b237a1d52e9c0b84b17a35b05c1fe05c69784b0b7f113d010c5c6929461705c7b1bde2e34f6442f42b958bd1c185ed18b9ddcb8827e959e8312b03848ec0384819dfdc84218d1d516564a1589424f42c04b98e662126561232c44f4bc3c0bcf4445ea897ae23b4e22e38908ac878d3d2516a56036db328b570764a42132225c0b379587c4bc097f4b13))
(br 179
(br 111
(k 7 10 0x35afcc60eda1bcca0f763dbbc00999e80eca9a1bc5c3da56f859194041c6300e02cac2db8a3aa54bb178f88179085e027b1a1e98eac2c08b383d80356360b88839fc826610e4fe328f4cc06fc08a7f8264a6f37dfc3ad587c4e48400d58d9c5df294b)
(k 7 11 0xb468167e4882c4cf486ec388bd05809e8912ac2cf494842580b7b2f9e8080fdec84f496e5e40955c2e263c82f340f058162582cecfc3b1361134279a6a587bc918eac2cbd097be008447c4b44c842118af6328fa878db07ecdaf62f223d83d229a22c842c1883cbdb6b2c8865210b0cc626319edaca1fde245e4162d2a81e9117115907))
(br 116
(k 8 13 0x1880c0998848148bd590995ab8660e2ef215aec03339724b8a04ca8030101203726636809131f51acac1fe11612269204de43d0307f2b650b63195889eac8b8efe50629a0f98cad95841c3c0901379b90dad907b1b19bcd683ac8b8590ec4c1d8644167641c2e40494098b83bc826a40041ee40feaeda0212001b107b919a24dd4ac4c24946b05eeab11303833849df9f899ba88d0fdfd89e808180fb38186da4ecd8c1dc9de80fd01b6876832b6507610b)
(br 102
(k 8 13 0xcd090094d910bc19ca4b40c178584a58980b1fc9a25a4416f24a42156f400c59542c240925b8a964384c3f211fc042c0cf42ec94845e616a2c243d405908d6ad1ac021205cac0bd697e85a12d6a7982d83afd21a31f85a64aa8fe56c892c5c1ea458b41fcf43c962e42b203dd042b0fdfc01390f1240d9585a5818212d15a2ec8524b6bf416908981e24a5818312d1227aaab29a05e61e07e2cd5030bb10621e0f8592f52aa00d2c030f17cd07)
(br 193
(k 7 9 0x2e45e61e8a73d0119a1e496118acebd016ea4a26122ca9c7e308080142bc862cc80a4a586cb1808581805ecb1430809983f5eb0804f4256c0f45928f5416acdf998bdc875015397a27d9720b75013d0945c8be164aea2d130904ce25c8786685005252c5f0027e2249685e3d75630b0357)
(k 8 11 0x1e82af78941d642d01d5400476420ec2260424a7a5d8181309950120201b08932d8067f6027a6614ade37c953ecc4159682b2d30848983125593bc3fb331e8daca060e1e3082481c99941c01a498476658f725d5ee31f5c49d19332e79bc7901307df3119a12128c60e004e59c66069217606920241c4d85ed2c558ae0f80e68021eaab68483df590aac61cd123b20b21e048990b0b68395611afe1fbf011560fbf070e41cbda0809396721030b))))))
(br 167
(br 175
(k 6 9 0x2901d842703853720b24e0e1ff9a076c26c8ec221fe0eda55dd8288fa83802f36d4022200a8878800e281fe179a17f82d01c5a72909)
(br 180
(k 7 12 0xc5120fe1eb210988033389cd1926227ab2624ac1583874042235a16b203824211d310331d3b0f42f0311892704216084240600c044216bb00c0101c8494211584956be0043d21250845612f610984b603f3c992bbd9c8ccec6d340847202d05ff440c7b08f340110e884888212b0549)
(br 190
(br 105
(k 8 12 0x3f6d402160496a569a0cd510e95b2c081dd5939940e8483aca158569a4fae1e82408e8814614d656d210740b055cd850930f12ae6858480856205b4561d0b6102fcd1119a2b5b6503a164e42620e5344d6d062130ba892816a88142c274d011fc721c9388ac876108a3097f1c888bb0ac7d4bf40ac244ed40cc0c2c05440a186d497158f4098d849083d15c421216cec93332797014d49)
(k 8 13 0x2c80b0921092262ac2c49859481602e5d7e92126061652120219822198277536858081ac97602b119b1181803550ad24265415cce0206019549f230909d564a1608c245591928447484f407eca4ac3c948ae54129b69312809e86521030b0a4743c82404cee414958270671b3fb3d0103687ea9c9ca4257604812525666158026a046ca421e8b43a87b97b9742303c5b452ce02060840436008848c242c1ea0cac32948485b273b1d61))
(br 195
(br 115
(k 7 9 0x15988385db510ba8076d15c18292e95ad4b5196041c328180a0e42760aa924223084743507f8ac06274c61fb6a2748c84a42404613b69484813b68cb02a20e1fa1180a0e421fab2ccb23288cb021ec9f24e521ac8c6b516d0301)
(k 7 11 0x2c80329025b5564204eea6d0304437af80826018084a4815b92ea6d01035904907006da2723110ae67031cc920e0232554555ab68c4550ae2246921212534e37f0c49256499399273023d52949ab25213d0eb9a8106a22cd734daae5201c9c1201c3f4515f8a55c05240109c0701b6b2ac84a275164605070ec7a650321b9))
(k 6 9 0x25cf218dd804a4cbaed34184acc40622e4a0e0159510acc23a62809bda538cbb49ab09a12796d1381d9b07276255703b36c2212b29)))))
(br 152
(br 169
(k 6 8 0xd4c2da05ee5e403b09c4223a14d486696584ac0e958b806019853d4de1499e48354d8d4b)
(br 166
(k 8 12 0xb251a7f4c35bb6b08810843b867a0a4e8f6342c0b00336c25b53d84189c944314f070741d6104ddb102165fe1ee02f0c2ffdbef00103c518536941c14059ec687818839fc826838236f50a43fc2585b41d075841eac83a420e0a08b350bb98d910da0214b081b4bdcd40408e14a41487fa7b0e282fe9a9b60fd07e5007e83c7d87881253160087e07e80848a211006040898a5c61090ff076d0ba9)
(k 7 11 0x21c44a01afb4b8b8c2791841b6e405e4c4211e8330102b99eea1eaff69ee3731a162ca0430d1bf85383b694742720c41c0b614f09e620a4f400e82727f95515979165723d8d0f03fc2217985e7763fe91a1616496ecd40130849481253a356a520b9b41c469b42c0f790151a9)))
(br 117
(br 163
(br 195
(k 8 12 0x2b80fe4ba2a22661b52b01fbdfc5b6811d1279583833b081ad406c5f8bd11889ab9487587e66db7bf8bee06840f0bcee42f36300ed70f13cff7732e4be68fecd17c0f636dbf14ab83deb12dfc0c046f00cda2a97cbace4039e84cdfa168fcc070ffc57f36c5f1f70be971f71b674fdc930f24f448c118182541338987b631fd7cf4a40aa3623396105a36410ff26b60e9e0080c01231121)
(br 175
(k 4 5 0x50c0e294e0e09ea1c55f29)
(br 180
(k 6 10 0xfe57624c15d1988bb077bd1112ec216301c379ed8cc5bb212ff4ac6c01908044534110c267260e6f57c5b0c26695637b29)
(k 7 14 0x5d8a14b80a78015b118be4f757293141f55383807c52116e0e3b0d60e225616cc2023928c1c336c957de003a5e919b08ae2107bff3b03680ab8841c444f13c840107d5b4110459c841f6e5c2926b144dd700eb60089e427f22b3114652508569e4b948d8df2923617b0042b7500e4219ae40e0253b09380a4e7159c4a30a781829c512822510713930f))))
(k 8 11 0x524f2113cab0179a0e0236d3d843cc42b8c93d2113c2788908798bc8a11936a01cd1106293015117c1f1310226293cd066c531a75094d483341c3d22621358b226b87a62164207b92362f09ef6da0c4da9e1e03d9252498c4bc911489ef6da16c2098a17796809841787883fcda162784a29ce4b4046b61c505a026106d9560407342e5c28808dec20db6d01811485809a8808290ff61c593a927))
(k 7 11 0xf51a14a342d521420a1a39633ab9c9fd340c610c69e0e0ce0df3afe369a19d8ca4f40c2d248d5483d635481c9ed5dca06969213c4a07211e83358c1c843a1e1b41ea4210042d1fd2c7f0b2107490bc3d0d76a2c5b46d4d012f303c1616c3dac841c7102f91134f11d273111))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, false), (145, false), (143, true), (165, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x30800140000000000000000000000000000000, 0x20024b789e00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.result

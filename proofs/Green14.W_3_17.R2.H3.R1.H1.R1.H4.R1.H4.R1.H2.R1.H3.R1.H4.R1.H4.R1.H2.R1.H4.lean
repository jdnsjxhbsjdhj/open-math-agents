import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 38741 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4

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
-- names the most common cells. The last 11 indices also take four
-- more bits. Soundness of the case split holds for every cell.
def choices : Nat := 0x1d000145209018519e2a0a04c1c24000c436221e843e820ff0a006160b01bc204f80b011dc117e3da13036dbe5e4f4723bdb0ed11081d87c133f82ef507b59e21909b7838f76e055c60d72ba05ae20d3f5d4e60e8c8b6fb748a048d416381981b220d860f36d31d802a3227518c61d084d2eb61094e2cd1a3745c23643404e2968b3912d73b1b91a881f23d5ae13913cd4371ca1476336fb48947b41a790eb62407d48943c26ca0795bac8ca6f18af5ce4e2c914785f47328f42b1f9dcacd317b3d7eb91c228aab864a70805d4bb653ea120a61aa3d331b0c64228af0b0ae1a9a16060621d0bcc1309f56aa0659197cc5432ec864b579c0924d5997146a22a30ca6473aa9524904d188b4573f29d08ba58aad4c4c292b168a8

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 117 i then Nat.add i (Nat.mul 11 (Nat.land (Nat.shiftRight a 8) 15)) else i
  Nat.land (Nat.shiftRight choices (Nat.mul j 9)) 511

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 117 (indexOf a) then 12 else 8)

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
theorem closed0 : ClosedState 279 (0xa0400300000000000000000000000000000000, 0x2042012012490410080000000000000000000000) :=
  (br 103
(br 120
(br 154
(br 165
(k 8 12 0x5095984357c06c2fb2b30af8684f3f93f5ff02a9e6229fc87d4917daf878881650d56e62c9269255cdf09568a2a0ff40ff8a95d082fe58af09143c134c85436444904b15730f1f807cdcc56840f98af0c8808df231ca4434f7d0221aae228444f22c08112fb49184be13cfbd1413dfc3febfe22fa2a17d8e1cb03cad2417d75d6c65e39969e363ee2622836bfe35d6c0fb9f785e29e372e1145e2120f63ee2f14571435505)
(br 177
(k 7 12 0x54020daf8482a01052091fc8af2236de6068bf4708ac981b62be5e18eb44601b9f306dbcd06841f3730071f34101ec43454d4308382a36261186256014c51408cc31f96eb07fe16a4574900afe1ffa10d9901a3e6450543f4124355cdd13273f)
(k 8 11 0x65829ca0d53286c60878e5d604d0c04dbad0d3c1304f95166414c41cd562f4bc58cbac962a3e8e1493e975e38612709c248aeea3e6274f410275700ebf20fd151f3733f0124449111548a2fb8fedfe2a2aab8156ff8f0be9d6e349049e51131c2a581549cbeef40c27da4e912fb318fc82618d3e53cc5537597a3e602927e2a88c55b310c02e5ab8634f3236118427991aff85f1f90aeb447ca224283ff1b9706c4ebcbf98ae23afa87f23fa1ff3ff4313990d)))
(br 82
(br 168
(br 146
(k 6 8 0x6d05eea1bb2af94a31d24bd6445f50dc1a5e639b29f83f5ff0fbd1e25e60fbca57d7ecb112806161b80d7c653f85)
(br 167
(k 7 10 0x1224a2b9f891250bccfcff45fb082f32faf18df2ca30c89fea5812622d9bc773782f7fb02afcb9c42eb07bc6e07cd94ff57c1ef1b8ff5fe42404812bf27fa5f8bc3fc05ab61e507e1fa12e44cbca27a995b402b28613fd91ab11)
(k 7 13 0x15928fe89c090346e1fa25295cc159d8225200fd2f3056f0222eb5eaf866730529afb07dc7fa02805730b112ef122de1ce445588af9481fbb9f2844253bc7e5940b69fa2f751a9485e3515b883f3ef194444ed1f782eb651118977b8425b43294a5c5b091c412624b8b6e209e50ac5b7ff06f0a489de6f94056d1113)))
(br 161
(k 8 11 0x368785407ebe2a22250da6f0668b9c2a07de7f30a461e160480497a8cde8bd4f06c7e4da114fc5444228fc9ca4e97a84e7edb060398da5c98fc7e41f7045c40897794a3612da1e0540a9fe95d08119704532869e1d8193ef1545250504f9111507ee5fa0252c0991a11b40db684a28784b0d4bd5b4bd6024bac6d2f53fd2445ea9375091d123195b664dc450ae4c21251ccde090df9d942ef2446db40bad1dc41109550531)
(br 119
(k 7 10 0xdb891868183612e3ee26523684c241405f6e3a206368ae52264342414cc06b883fd9617c0df43eb781a120a2a068261fe0687e80a0d1c3261e520683c330371311128a39b788916ebf5140f73090fc0d034facfbc2117b59cca45f03ff06060440d54031500c3f0d6d710b)
(br 84
(k 6 11 0x1b44b1501fa0415f15394cd54bcdf41798a8295f25230305711afd8872b384a52beca162446ae20659424132903fe6a328489135294f31)
(k 7 12 0x37aaf9845f604d7cc3ca1852c5f64a0e5bf9371394939ed013bf936f55f3958454147103c7dcc40281efe5031505e6b30555328582f3230aae20aa7fa5de1b0905f6e2614d0365c17d8984e32cbb6c180490979812ca0bedc4c29a1b9268b2e2a0a2a8da2c56c3de33b2828482ad1368db061ed290cac21b94a686549af8cada1d237069feaa854116d05970b3f)))))
(br 163
(br 168
(k 7 15 0x17c5f2f12f1ef0297f35ef05d60b31b798243fc3deb60bc7bc3947fade60da5eb3eae5050ff0f78130865ea1227c82bf98163dee21b5fac4f5058f781fe36849fe95a2f4bd417852ce6f2fd8f95f1b4147097a84bf9af7ad88803f424bc7bcc42aa18cada0597f343150bd191397ab6888710305fcb52b79835b42caa8aa5ea875bc60da0ab64986b866165ab)
(br 119
(k 7 10 0x2f506d2f5458326416113106c351b46c442acc98b1857bd25873272297a815684455e643435b88cb6f0bf94161fc45c56c216d5b42a06b6d117155e316c2ca643e6fce125c4cfe420c443ff0c6e898db06e2291b03)
(k 8 14 0x620b06425570632e0b550c44ce5108a8280df2d691ee4297e93ccb07bf943e4540df2898180175a6d19098da22626e3685f6161b444c499dd0d12655150aeaa2b72c1ffe5150f906cfe43688b8c111bd10309cae39447741b4ada222620443f936bfe8e37e626e15ae5718eb308aa3b3587fc5b1b46f44440d3c13caf1d6ad36868e3551caaa278a83df5afa0617d83de22160353203ad38c525f6c6be5e2598c160c65eada151181)))
(br 172
(br 119
(k 7 12 0x2c223103d064484e761329cde3f2329bdc542f50827e2f56f70fcecfb4456c151d8aa6f3103c2721885541a9778a8833f2f4bd5b4478c3f1cc4cb7a4c7e59407de1282450f059cb061a96c05b43f15ab19506dd09b2616d0f2c0fd07dafde4b6d2145f2931541c303289cc98a0465156f00f1f7dd286049b07e269e1fb6c1948fa81085122a7284424f28984f7e56d83091b)
(br 161
(k 7 12 0x83279585ea3f4502750949fbb982245114ac06c5def27eee64c862560647bcdf9d942b13d6c1ae3c4ca63c61ad274208a0c5b3f7090d412cb56088996f9088994519311146e228823f2905322127ee395141fecc9bcb879260fe5ca8a5ea3f831b6d11455a58095655a588a224a2a0453fd251b2f44a1faf48406c7ee12428a2206c23a1884d5c4350451fd191b093155)
(br 168
(k 6 11 0x5b16dc6bf639bd813dfcd0c5be51511debd5b6dbf1c22b036f56c152ff9b78e5c44653b8da04b2f19882b252f47ee1bc7dd3b5ca2683f42b491f9650b6ca32811bd5bbf6d0255b7d15ab)
(k 8 12 0xab1f78bec728beefd4c655afdee810b8aaaac2c44b7e922f255ab9565de2bb7d8a810cbafd8262107b1877550b310711303045b10aa5f69e86ab251ca088fcb282c5c50cbec4c1139422ca1b93b6c1806b6888cb5616114440b5f9224455f93ef1c5562a8428e225e61144594540955413dc5bdc54bec2a83cff4194bae0c65dde51b0831b1f90ad5a68770c226e2e32fb07e506368584707ea28a8882b560681fa0451594540fbdfe49c07ba35c9c9365831b973f))))
(br 73
(br 190
(k 6 10 0x6c1b4dbd0abc61ba50118f9e886823e507819f831f180f111b2f18cfc943706c9b7a0883e94c408b182317e888466e08c45143e04310478c35ab01)
(br 208
(k 5 8 0x2ac2c099b83cc4059892825e32f03c02c0c2b2f5770da5046553781)
(br 217
(k 7 12 0x40621702026b404ba858e327046f57c04dc1b8829a0220c09634a1e5d61026226dbe42f8597587365bd013700110d682c448a1a5ea08b021e47b8358c9425094254f0461606c8c957cbc0586d281b938bcc230b1c45b29ad6f3022b6e35f010302c07585f4801019063a80975f49b80b450055a6d37411bec0fd0eb08b1e21187af4868271799942c2915cea112f01733f)
(k 7 11 0x451285e67fd09d6c0ba500914bd400a04bd417daf92b185f712045f4784e13a6ac8097585f2f0c604155c46471af938097a9b8232509a4b7aa516c179d68462f15fe3010305e646250958c7281ee8325580d5c719493808ea2f046656f36f768877232f30b3f))))
(br 46
(k 7 13 0xd78c3606c0df46d2f8719788de8fd8c0437d1b01efbc62217c0c8cbc7e4a03c22c702328e6372303de3ff4306c8e5e20d8365f7a2aaac374a1a04c6c7927998c0ca22e72206c47443c7cc23033fdd03ef0910c478c089ad58085e0fb9bddca503e040187f81e575293978d9026f0bc36009a948819909e331)
(k 7 11 0x47c61b036c62a0578c6e939946ef4319281943cbdcc6e09f443774fc558681b0d310cbc6328d8ad2811a38271bb50f18d1431878360246c3de0246dc73ee82119b664c4de04770d6ac1aa7e92e5e60881fc20d09e301)))))))
(br 110
(br 113
(k 8 12 0x4b66de1921304ca02ca86e2cc95cc6e9c13f042a0a3303303bf8a80ddfc541f040c007d2326e062326e0a00ddccd54d700333974f72c40605b312a07d7094b010dc15179b4c00eb86c264cc108a3fe070497c4f0458a8a0a2a4a015dc15a7985622360a3313b4524c313b37195581064de0149405015fcc46c07f8480c848a92ca8f829c6d143ac0dc565495c10e2aa0ce0bba18050f9fb8014446ecc1507014029565a7733f)
(br 125
(br 141
(k 8 14 0x1d178bac128ca4d14894b8268e02404652f11054015f0544f0d0302a0aa7a08ac1a261f25de26f84c54f05fb28a1966201410823a1c7a57e65a097a28092fb14bde4b0117f08a80b453f2241d0757c47fc13dc51d7ec34ec6ccb92eae02f3156c875cb85e1276062b32e20ab820a2b846ea58ee2f1ff0d973b5f1086dfa89a934c163f006bd0eb15930704c13d900dd316d8c4c1b031d0bd13d317d8c3b229262a9f17c9e86065e1650c2a570133)
(br 85
(k 7 10 0x27787e01130329de2778ff8075dcbbf2c1427a280503153300a9e62799081bf4978185e620ee234c1c4f3283a10644bc1cc40212708310884dc20e9204c028204ef4cc0bc0e3c53afcbb4277d3af889deff7bc22a1b87f15e119c1)
(k 8 12 0x3e00e5f232fe4e97ec660d82b88044ecbccbe8c1b10c320d85e325f2f2228371da0bc657c41b493b07c36ae12065e4bf890381979196df041663e32f207c3b336e135210c6c268287c642081c6c03af22f905039b8cbf8e326cf866dc0a862bf6920580c2f310bc1631497ed2241c310225e06660bbd52260653d129f64ef02eb318116eee018c46476cc15c40f9784c9107d8c1f196641d2f505310947)))
(br 111
(br 190
(br 134
(k 5 8 0x480c6cee13150110521810050303a9a2766091f403632f33)
(br 85
(k 7 10 0x2632ca04f65022f0f90bc442f1f12e03fc3e4bdfd4090fee9339735c6741a7650e10f9d720df97c92e0bc2f4f14f5f812ca220bc442f1ed05784bf255944c3e4bbc2dc4f5c41538484f8487f9d241972f07)
(k 7 12 0x260265e65de4bbc86b656f2f005a61204f91090942a0e86cfba0825bd03614b24097ace8810599a905de3633b586632088ccac178ff80c3e601cbdf417a08ee1803d08d62f883a7a0ab866a9b71ed0260343f4563ee5de179b182f218084c242f04c253e451d994e1217985dedea652f110260917bfa87d40dd38225eca0740c1d1307c2ef2f11b30f90024be43ae9d5ca7b70773)))
(br 154
(k 6 10 0x11c9501c05cc19ca91c630884fb05198c83cc6643e808e127cba9ca029e60572cd9a79845d4175d980b99ce4f93125)
(br 163
(k 7 11 0x1d0743e447af51c3da4788e1edbd2fd1641ff9456f43e50439808740fd4f82f470f68c85e875a5ea2742b7a2b5640adf93c056fc4c1ef5342f8980859568c854be4c5ec982bc73641d63590326c89c99cef57cc59638199339de8fc9283a0bc9f07199302f03074c4641d574799)
(br 172
(k 7 9 0x328106474940fd408323b320e81d3140cc85720a7834018c9b9fa3804d981d60e6bdbd38fe2504f5cb71288e07663ae609e4a1b9fd38e1973846f4e02a9e563770a6977875277809aee120cb8fe5bf0904d73895a6837b7a70793)
(k 7 10 0x1fc7f2feb0e64810753e47f77251041d2067c1d772530e66a42b2182f95f1056a504aeb71ed0c47e1881ff2f0b034701f97c875ab8a729f9c96ddcc4100b8f12f319644d738afa696e9f2f1a60bd24620600f14373f8f12f30bd1e9f1bafafd809de62067092dea6a049f2f1ff93)))))
(br 123
(br 132
(k 7 11 0x92c74084140e3b5203afe96e66583b03dea6849050101c740c514ce64772fc7fc1d12292020a33092020e4a038074d0bbc772c070901e5de092f4b9305ebf818a8d900c7414d963330cb991d3147)
(k 7 12 0xe82f0e998185ed34b00e6601e4c49ec9780a3b32007a7930f07d0c028e8c928fc8be8524c1c1ed57797a5e6085fad7ccc360ff0c473011bc7cc32fa084f03814241043fc7cc1b03cbdf70e4c5e9bfd26dea30047de49b784bfa5876398e67607b4741d425fac5eafa8393df64c3ac51c98a3b3737f00e8f993c32515))
(k 6 9 0x1d403925d5d2221943fe050ac7dd43c04ca8650569908c865191947eea0200afe2a1f03607653883657a3a773)))))
(br 125
(br 111
(br 98
(k 7 13 0xe15bad4bd18435040d14f85068dd0470bfdb841b3061af103071042f5ef4bb52f949007a9a97c86b7e026966af2821247b45997bc1d1c106cc9a4a008c52c050335b51502bc20312f326bf8bd40a9b98fc2f2dee31f8435a09b97c828e1311f0a9d72cc86d45ef7f0719032bded127)
(k 7 11 0x2f5ef1141142823606977843205046c141306835b54305f6a7f49a08396a188ff82ccc3ed0bdc6bc64b8d8821b2f906a9a810d4356f7e30500dc78cecf8062a2733057a21ed1344db5350acbdc10a6815352f9307612d41bd72dc00a18869e2565de5b96e5ea0ac986e7e0dcad2602158963f74c9bc0828033124c934dbd40856b749809982b9324d6e5e069f85ee93810777))
(br 117
(k 7 12 0x2fc509098961103b6d182fa3770bc2f0bcc4e8c2d71c3ac1b598042682123a328323b520bde0e4203881450519ad84a058c42092898651413331d03a4a1e4657c42fc1d7c43ac0e9280ccd874400564947e1dd0dd28a4080a026e0083d461b5332f70013f0fddc0292a0a78070dafd8218d898053401e949a9e627b831a510cbd7ec4405017700296e9610d29)
(br 113
(k 7 11 0x1208a3b2143a304d3b215b1025608999946c03db2e8a1d601a18054fa0a869e37054cc040ae74fa33710cca4084bcdb68e05dc21114fc064070a0537054cc041da28041b0963f71911218161)
(k 8 11 0xec2290f181daf788818c788221ff7fd4be30241cbc03a08674619834a46c0ada80315411240d036743b452f90413b1ed0cc0f262a0c44c3301572f0c40ca82762a3da363a01866020ecbcd5a202f028085e0bebf4bc44fd903153b1ed5b066e200dc6a4b51d91221ac4ee8cd45e9983b2fd93c45f29212c3ff7a15a4ab8694808b7e0e1d71204da65de0bd43414068a5c41ed408ae9499f0d08a6f903484e3ca4b153b1ed77))))
(br 165
(br 111
(br 90
(k 8 14 0x4a5c018a840e2b7c9f4069e1f2178881de10365c17da38adf27d1c23a61030f907d4f81178897780de70c406462f718a9e603770c41df174462bde0379c5f3ed00c8cd4e70a03f45e816f90185efa961c3263f40a693e0eb2f2fd070610fd6f90069bb22dd3cfc05ef7e0ac99586a869f0234c3da9f60687b4236b824c6a4195b95c19386bcea4e31087c9a81f6b0bf81d62707855e5cc7414709881d7317b8226ac2498d5d47c99318fbb2175a65b263a1896e10d5f3075067d1f933)
(k 7 12 0x157d07cc1f15670bbd3c2fc1d34010f87849bf15026a5cf8bf4d08199bf4f107490925de409032e4d07154f2b0338ad3d0b982f2f90c83c4915e113c4f57297cc07139f13c328be4bb43f4643bdb93b3e5ba79b2990fd5733))
(br 113
(k 7 11 0x35d84a735c64308ff4a2822be9ffa7432561845da3e07fd3b9e5861749183e2a33007cffc56fc1597612b930961f4ed0329e0aa282a02a78d1029185516040653c8ac23e561d82ed611f0be42f92f517f48a774ee6331b)
(br 117
(br 90
(k 7 14 0x3e1d11604078ed484f00a468b02199dc41652f0633289a58e8046229e8603c8c26822486a58450fcc08823a0a0e84ccd3ec074bd4bbc0e408463a0b53a21fa0c015e47e4af8e03c2ef4f13410ee3f20bc7e444118fc97f41f4361104bfa104bc47ff2e07d850c4c34a4790f8ca0a446227eeb32f0767f37cb080fe5bdc7e5e43e3b0f1d73)
(k 6 9 0x252261b20e7503c74a48c1d0962623d14503ba232846261fab948686129069cc2939c7580d29061058100c77442f0eb99183a0e94817dc799247172828422fb311dd113cb))
(k 7 10 0x1c3c03dba481f0f14f6e922607e8c543109349071f0731f072303e0e2b9616e6a1aa6ec8c537697880fb25e1f1b15c150048cd42b8fdc7d4ee61989a0a0f22ef03d393414d46c29c8c2f8a97e8384d1f91948c4506d3cc45a7268a828cc13cd7d4022a231f93ab))))
(br 175
(br 90
(br 117
(k 6 10 0x287f1c376852d046e0f83ec6185243e30e9a5868291d8160c40a5a29040fc948523e601a4b4c0ee520b53061ba24197b8c200a534a1fdd04c0fa601f11790f8173)
(br 119
(k 7 13 0x418eba61bf463994841a3107b2e23994b79b7b80a8f6d1873d9711cca40f6d190652bfe9fa6998c39875b7683f4ab7f098502b8add0da3ee5fd3374368fbe9c2883c512ecba6bf60e006c62a088df910187ee80d130f6e9a582a650870624c3ac8649a0a2e182a4085515061213c1b06520a394340d4a84f381450f1f)
(k 7 15 0x2c984120e9c9a0a6a16fa20fdd6986761a0b280f097f06bbb2a0a818dd0f901fba229534c0cbbc34c3aedcb7d92dd94430d505fc1c35408540f09efe2a060688ee73ba78de0c14086c2fe1a0d52e547f04d3205bb5b207e60dfc830db061d66e03c7c07eeb4c0315a7732f7)))
(k 6 9 0x3da5a9a8d121c190514d1df00396248f682b83979df44345ee1952c6e1252c3409a281d05194260e1ba22f727))
(k 6 9 0x152b37011a21a1788621e5de228311d13050d10d389067ff452309839380c4d43f7c07fc56621e150057ff1315c1a29860468a4983d110a922f51ed0da5))))))
(br 97
(br 110
(br 111
(br 99
(k 7 10 0x2ccea0eb27163a9f681fa125da01d0526499260206024f603b314202b70be43ac1c94a3001e737b728c2397c838759fd38128f9b3812025bb57d401c98ff8c2a32d7f510433875928a1a722c0b3ed672ed05a025b9fbfc8fa2de2c3ac5bc58ea3e5dadeb661f502a5e9ed8e1d74e0569e4cb3410739)
(br 163
(k 8 13 0xe83a2dc252ed8ed3778fb8dc4112a64c436494bb46e0b4bb5641f67c6f335b8f1617a6e1653cb7370341074b41651da5da4f1d251ed03a062f40d0413cfac4f9f2ed01606825a0157a028e908095f507e9880ecfcd695a7da431d4c21607326c8c6b21d4742c951c3a888063da1300e060314ed471bcf82641b7bd4d0c20612d384593bc0cdeff21316796fc4f0b54c750983a68084cca849d47c591653200d6532bd7f52f5329e2fd62083818e28143bba93bc0d1c99b74f3993)
(br 75
(k 7 11 0x2fc86090362a009f87e4a3da0c4050315021853f25470fc4a0c53401929cccc9803877ea8fb407931d41516825314f0f503e36755f0014b0ef2fc9a030deb62c0793213eb591b27e990094b310d084018a84d7cdc4b008ddec0ffc58bd4b07ca643bc1b09a3835a5977837160262c1c7b42506e5deea010f684e4d3e9c9107791d260e85a991f2fd04c3e0123a78896475f0fd)
(br 67
(k 7 10 0x1f07c442601c78b00a0253802ce7e6e498026e05a38018b0f9a622c844e027d78e4591d26ce34c7c3f4b41f13872dd649cf83f5308e725de1cc588e3e7d624c04991f0fd0472ed3f09b423f250c3038b93a74f)
(k 7 10 0x2dd8e2dc759c8b27b9276f4fae0b4042449b38c79324d1ee00bd8038f4f629a07787e311224a09804ff1e2c344892a647e63b180eafc97d41fb3262014017eb1641c976204f0fd311d9917d48e008f69f9b83e34d654c7f903bd640fd3e86eb6f01074de039ce9e3c581fa03858070fe392a38073eb1ed2d0eb)))))
(br 120
(br 99
(k 5 8 0x1c7e13bd9c0881d9cfe8c59b080f2ed091f1040380acc9546016ac3ec201fe3fa1e0b0939)
(br 83
(k 7 14 0xf12393e40e058120b563a8061e018c84cc40b12861054f0164a550d374165a3e8aa7d250127da16be721956c6f016060be7f13fb0596b7df8134e7da29c241c28c9e07220dcbad94c44ef0280eeb56023a8752d6f015844c868bc45a10cc4990d03475012d6eb03fa07968081a0f117d091f)
(k 7 12 0x18aa9125a224dd04238069e3702d5605989769067c01a7875998a71d92b740b02e5cb402859b9f80c5bdc14768609ef2e7daab039685b7d33012b613922067da31016ac413383ac1cdc04050080107584b0d0c008010eb5f4ef04e02125a1f424cc7c3e86837a70030b6e9bcb9f800cfedecdc28cca092d7b3ed0dcc40e020757d0109001097d0d1fb1)))
(br 125
(k 7 11 0x2005be4c861bcc4cc00824c50430802122a134249418848763da862980e1f930264a8e5a00c422a09de614703a063da4216058243a62024062987798a4c3da026e32004dc01772cc260c6cc640177a3062021208813473fb07c310143005ae0f6bb85847089f697a1680f1802a7da38d353598778e90b7821930663da93c571847e339612b)
(br 117
(k 7 11 0x672ef0fd18b3676f0058e2fdac25ecd9c3d4ff7c1bcb4f6ce004266f4e008cc013701ea415903d624ff7c048090c1a29cde29c04243acb304a1d881f3f0043380b7d8efe3c59be166135a03c044d0404f287c0d01b10dfbf058e822c4cdec4370918bcbdf410103162191d0f92988d32d1fac3edb32ed00e04c440eceb73f0027e0eb09a773)
(k 7 10 0x5be12ca86cdf75254191b04ef01bf1049f60043f53be5c4ef1f4ace58400925047484984add64c69909840cc0495d4011a6024a3f191ed02d9ef0df3de7ee1f27509df474e6980b661f68df49010043fc6102e5a7799661753973)))))
(br 120
(br 104
(br 166
(k 8 13 0xab005041702e5d60213a1876826e0dc04cc264017ba716a087e1713dc1e263013700fd2007a49ff4e3b0db101b4927da3111a7f9d82389e90d0342eb0133a50cc07ca08de37d38829a0217371240d6d18cde640702834664a2d9163b199f68016d0021e26f560e66c9a0e5a5601c7cc07412aca5079306602199f6aaca5072d05272bd014044917250bcd1071b4ab3b0e54e68b383c287b07053f73)
(k 6 9 0x6e9ba5581c047cc1fa790401371987e1700a07370680d884483189a1e90d01aaa674a28cbc2e156027e1729007013fa57327))
(br 108
(k 8 12 0x3e3632ddc3602c8c63d26e1f4ec27c7076ee138d875972a763f48683f49036641f59bbd82e1f5901a2e7682048251103eab2d011700cd1e67db5648838be583fa03c947fc65d58ce414983969c85807170413ed05def6930717cb03c0ff9f685a0e167206e6002b6120293f417ae4440a13560045c1c04868b9091109414022bde125a023e269dc461785e0bef42e129da374bd36ac04a529b7a26808b62687fe445c1c2c5b134c446148b61ff0c644938b1707032b)
(k 7 12 0xb4be26606d0c7d6a7b1034019699d2812e894a8ca70de277cbe389ef4e0210f1d4e2f6204ef55156243402aa999381a1fa64141686e8858d12d7d13bc02cb44e1eb960593bc260e51b7436976a641355331b1cc005553f40b0f50d230aa9fa0f53103a577)))
(br 125
(k 7 12 0xb781b720cdf40b25dc8331b11866f20185b180d910cc334fd030042cc5dc4b0b26266146c6760eb00a3f28907e43f4a4344302c8b0105cc4dc0fca41d60ba187e86d88b216808e507c989b98a1a0a5be45d605e2c538a4a0b2bd313301bd243f4a4bb4224a6f493d21b4a209720762cbde2eb25989b8c882006e46f0b989b829c708b49bf1243c4b929208b929430fd0db16527)
(br 165
(br 111
(br 90
(k 7 12 0xf82d1d0741dd15ef03b8e43208c7110d19c580f51990c829a21b7dc80bdb875b9938b9ab0cdd4198280a33d9066eabea7da036441aafa4764751082f3922057709e0ad104fbd0e828c3b342104b4c707eb9c8a5be83da1aa4d84379a2d2c0a860b81fa5fae6088e6c21a1a8996f3932c85d7a27293cc321ed5f313d26d1e73303)
(k 8 11 0x1f61035397d30a7803b0bf88c31bace43f4b42e6ddd40fd1340e72b7611d36e5f807759f0fd2ae9cd53d0407e93ac53b7781db94e3b8bf53ac1f3165bbc0ce5cca12de745bf49325bac976b778e7bd2c83527897cd65bbe7c13386390347003999f7d0310399b74f1b2b21c89f4f410e4bb6643f4cc45972be5cb7c8e8039f58eac8076859c13d087e84b7d03b164f8e1d60be4921fa825a02da10eb672843783ac87425a0e90c42c7687cd05243f409e843ac1d2edc70db1))
(k 7 12 0x16a48488f6be86fd90b09a150500165a76cf781ed070eb2440a9afa2685c9958de1cb092a1f6be8de2f0cc5c2f2dcc026978682193986396bb9d4688e9d504320b4d601f37a2762ee7961dc03bd340ef6f0fd410630fd773a87596865c731c653ba48075c5c287fc2f14b2d0fd0db127))
(br 95
(br 175
(k 7 12 0x1a19c765bbe1dbb81fad10290fd0d063dd8b02a180a404b43f58fbeee0f9bf8eea0118b850fe4220a1603da5b1ee77cbe40edca6808c729dd652712cf66399cb40109dec8509203ce0589dee9c03214a602b26e002dd1adcb9e9c430032a272edc70dc1)
(k 7 12 0x2cc58c40b42c37448b6882fc077f1c1707f605c70137000976a487e86bb8521163a6e62ea4e22cbe222c743bd9cbf0fd0071c8603c35150fd410044994e7f58b017708b01770dba805d3ebad41ed0a88b0ef1381cc4474883dbca161d607b42c05b7cbd862b20084c014fd0557c3f50474dca73443f401c70dc1))
(k 7 11 0x5a7303a541680f4f7cea01eddd2f7ce6063986e980c6866894a5ef9cddcebba4e12e540681d2cc7270169f7cb81d2c0f4c0d1ccc70d2716e3e1a81d2cef2a0e65f2077718d263598d3472c207ba3397b2a3d81ed3eb4f0315c1))))))
(br 110
(br 113
(br 108
(k 6 7 0x2409a93716f4e0486c3d7842c69c55cc6f268e20212c08713f729f841c2d4779021fad0ef2b)
(br 172
(k 6 9 0xf856ca1cc045ea030dc01733f530fc1ce066c1930a6926de4a308c21253dc05fdb2062a30861179ecf08021f03e029a00c214345004dcd9e1971955)
(k 7 16 0x1680714c7dbc29d3b9e787fa7713080876114a8ad810230216420229d65a2b3282119550107cc20ac19888598e043f9e1fca8298897d47de614a9c5bce605a7fa37f28384d2d95d70fc6b8caa8534d35efcb67d408b88a72a1f4ed01095f08629b99f830bfab45a562fa822ff272af98bac54298cafd54711694c0c93ac632b3718cb5b22a554ef0103)))
(br 117
(k 7 10 0x9efdf8dd1343b1016c49b82637194851301b18b6328c7904d0f0c1ea0bc37055503e4fb051b07c41bd19caa1ea1b0906e004fef8dff40503d4050c4c640f500a7e1f1b01202ca374fc8b7181c044ec73c1d80ebe72086029d65e1841203029c81f0f2f1b0140fd7c1c6105dd089791d8120f0a448241404670749e2fd607331373)
(br 123
(br 99
(k 7 10 0x1faa6390f801530a60256392f50722997697a8532f04c2a3a1e20a9163a1860fd0153a701ce64c0c015fac791cb0c1c54942ed0d76f388243c47429a7db2c6714cac04bc2153c4ec0aa7899a240f507392d)
(br 93
(k 7 11 0x4a804b42100aa80b0548fb2720f6808550b18c54bcc0c0064c0d321518a0600b89855414150a63dac70102e640b08b0fa7da7cb180fe78aaf926025a2aa0c0f10b01e2561854d540428d0d55263199e1ed010f115032f20c11c0c14c62a1564c07cf0113)
(k 7 10 0x64d32a600fae198c64ae261930cc4a8e2603da02122380e721d13551faca6008f9adc0429f65e9f201808e8020553e4bc2d5f01e21d15031ed05e22210532f2b0d8180e829289a383e388083e048a626023e61784a3e8e0d8be051fcb00ef14d0c44091f010fdcfc3)))
(br 125
(k 6 8 0x200e7a08108df8fa41db0a0815530063db46238bdc50c641303c41b432f1026e01a301e25e0bd0e2dc40f1612b)
(br 120
(br 99
(k 7 12 0xe503c444c3f71f02415e91d4fdc0919086a63a886122a02011532fa8121fa0286274e024fea76050147d43b89026092d07390a65a0054c8b3ccf7cd80387fa4265583f5fe2441a14e44fff963bc298f98a61de1311012d6f24416a980ee80714ce2070f115002e2561b032f)
(k 7 12 0x54cc13430143e008fedbc050087d0d04224b4bc011320c0c0982206ff60035a06133fb8b0152f0081a9811559799841f2846043780c440414610221a0f1bc04bc5314c34147cac0b02d1c0467c25f406e062a226301c2cbc0b2fc81fa028986c0dba7e03f7942982995c58267d5c6b417959940fedbe2c4c0c90d7bc43710384888085e15b78dfa6ecf8070d01091fb1))
(k 4 5 0x2f0ac361f828a62513e42b5f2d2f73))))))
(br 120
(br 104
(k 8 13 0x2241bc3003060b08141050060c6d4080a7da00d585e19585ef05c9fb060db081282c08041cbdc0528d56e30041cdda1d83b11e355976975871976998090141bd0146c9c64418282c0594824014fb4378609a720c172e7e1709c459384efe6bde13f192e150701b10cc208564c040241c151400a7f3ba1a38e2402af7aaf0c049c910cca6021865ea226181a7f2e618482c18069fee880dd13a9f692600b7d586d15070ba5)
(br 108
(br 90
(k 5 7 0x1c207f84a4bdc7200afa015f6043e5ee562fc761f6b6a4347d2b03f7e3b41b1)
(br 154
(k 5 8 0x1522816848687dead010284fd5ff029621222fa27)
(br 82
(k 7 10 0x2a7de120a1385c6f090247dc0417d3acac0480b6849af9688ef0f2eb150b072de031273604b789ca303011bc560badbc062a17ca04eb3fd0b2b00a5639b8425b407abe80ff350180a9946890a50f1499597b8004bdc3c400cbcc2de614a605731511)
(k 7 12 0xa62a529bccdba2c504b18306d2b2f7398093bb17d012c45f98b02e2d2b3b28c2f72b330b2c4a6162521602be8a8063682a6d7904b3e890baec60c4e02050b9530f10012d3b37baff8010f11d93e40087885a76da120bd42415f57bcb12c4395884b68097d5302c057d1501de0220b9802be83ea9f58301b10146d53a067ca5792f72b7111))))
(br 113
(br 99
(k 7 10 0x89d8480a2a3ea981d8496b680f091768f9021f1b47d530a6fa2a034e1c65e606039a8298f21f25e6061e21a816331e4540cac33688d84a1f01c2c09d7bc0e220a8f80848b8161f309cfc5a00e12160cd4c5afa27011e4860779586c039bb4a61e2791503a5)
(k 8 12 0xb82d2ba53306e2c159beccc118b03979818031100cac01550fc6ce11585281838a902aa5e61fa7d828171105db400e940cc3d40c5c44ac0cc0c5c6f447d350021f4305a123e8a827014199d289300c1f0801cfa9d5ae2ab20c37021f2bc31bc06128147c49c080f1152a9b82a0ba7885add0b794bb4cdc2148cc03530174f7179818aa18c8179afc440c07e88831b058107d1b051f1c6be718bcc0c2505f666060bd1172b61))
(k 7 11 0xa0ac4006b61536198bec02afc88b8aac4110401858b18ccc3eaf8029f23e5a12198410f121d2953621a27ee8679731b00400c2c58397120444399c9034a360a0ff75023e2602ee6b11b01554399f83bb1550df60a330b435b13b0065e60e561983d40ae5efc9f60a36388e3060713a577))))
(br 125
(k 7 11 0x37c590c0f68ace93b890ac2d430de1a77634a00212003177edf62087446402e2434034aca05c0dcb85ea4dc17432dc1c4dc043b17b11c27626815170343191f406015f6043e9a84a3303172b7703c48107fa026e760030ff0779d8de1e2268c80f086303033850efbf114330ef0cc09a2128c70ef3303172b612f7)
(br 165
(br 113
(k 8 11 0x9a8623610cd940f9808ea3e1d40e1240c14043e47c206a76077700d8403bbba958d90d404ac0fb083e1f3c31dcbf02e8a1e2c25605f1f31f5902e8a0d47c7ccedcc572c6c9d8fec017453b0f17305c074ae591c018bbe958a856114edcc8ec4268ea3fc2126ea0a00c15347518f4424e9c322a0b02006efa22e126c20a3781dd47cac27580c1f590f101f3096894e0a9d6033b731b)
(k 6 9 0x45019c9188a032b00c0281c0c8c11d727246376e18e68ac9198ec3130c72f52c87888b6f1a2b9054dbf65b10b18bc7194eec6102de116561e880fdc3731b27))
(br 175
(k 8 11 0x291065326c33a9860a4edcdde9400ba21f0283187be1907989c373dd2715b0641bb8050300f740ed144e1f02e65ee4981b04a49d876ee49aa47610425d2ceca1cf0c0fd6fd1cd64010058c65418cbbba37e027a38637745941cdf30d0c21a6db461ee89b7e9a2005edb4c313bf0518eea3e4e20c6c86003cabf2038eca606058040f1528022e06460a5860601ee8d80f129bf8008fa1afe816953b09732f7b1)
(k 6 9 0x1a81586808f68419584f45dc45b1883c3d139938ea015d69c830ac3b7315a500e5614dcc530f90ed24545c3714c14a7e91b98ad3ef318ad5ef1f798cdc17732b012f7))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x800022000300080000000000000000000000000000, 0x4000000800028a000000000000000000000000) :=
  (br 95
(br 106
(br 87
(br 121
(k 6 9 0x1182da6d213b6ec04e41f66b93c4d74eb14ada52bfeae46c2975c2e92dda01e29fe920fb0a73a03b3b52b212a4afbb788493ff07d87bc2ca3cf88e1d4ed393b)
(br 71
(k 7 11 0x32fdec1f602d949d61da1a75cd72768423fe120fb4fac42076fc2107b80ea53b59459dc8d22caf5ec8d9c817bf05f24ff3eb0fb14daa2997c85f30a4ff0ed00bacc28015973c7bf69760481200b79d98fc42df381af58d7bb2fdd567b501b5906eb6fc3eb0185c56b29086cfb40f99f786c0ed1b95a024217093b)
(br 151
(k 7 9 0x7ee8ba939590dcad47006163a006b47da098b00e8cec16404dc174700e5bac0cfdd46163b1205c84215ec7423ed42c5c0c1d1657ac9437329bac7b5b23c497bad07b971ceb8099f717590167)
(k 7 13 0x125fc450164b2f5915a4b503e719f344eb9ce6a401823d4ebac9ca27a63c27d9c6bce9529ee6ba3c4aceda00d94cd0f11d3900182af58bf52459cdb5007fad21f2bb0ed490bb4129f6b385fd70f135c6a12da73d33603b2ed6d05c3b211d9fb02e0f1082ea50768185802033f32d41ff8dea417493b096f153))))
(br 82
(br 93
(k 7 12 0x41e982e02108fe065c98474373d984440459a5d666bdcf8dd3f43a40c1ca7b869fba8dbb40d0e6a439a1d50b1d2cd670759fce90023e21b0d393f32ed0e13dea43fade22b48417357f0425e67f3909)
(k 7 13 0x1f9847030b00dbb3bd7324c98309e6fe39324ec3406f76027b076bf8420d148210eb0689da52126b8022f92763fa01a4967024a5fc008b884e7a40372404f635c433e20079f24ecd7106162eb21df720778061b87e70a1a1f9bd83ec14c0c2c3b5fc068521da068fac034fc4a47f6ee7c40758fe8481969e2be21afde0dc7f6ef24ed84167243bc4f1390dc0768fe9fe9a61fc93b1b))
(br 92
(k 7 11 0x3b55390ec5111c8ce75c01a8a8e7211ce5ff49d61c8ed55d43253c4ec0fc42e9e276120b21de0d74b38ec3d5840fb764e40964993061f6869d803b4ff4fb4289f6ec9c811c94181257df869da788da7b06dd939591ecb2529f680fb6bfee49d8778d89a4187a8d2013901705eefa50607a8878f390dadbf0428e2769fd7cc47af3f313e762fdc4171097987fce4549b84217477f0989)
(br 142
(br 77
(k 6 12 0x11d6d9626c3ec1da07d67da3d655591557e0947acfb4ffc4ed0788aa7d624876dddc81313d203b513d21de4c186d2798ff86c02b689fa9e601b906d72760fb0160655890d)
(k 8 13 0x763f8ec06b383b4920359c1db436a890097f1d9964903ec1db436b72898f1112fe36626d477769f61d8760edb502624dc032f875a30ce49610f55cf285add9d412be41b68b809b91d82eb65dcdaa243b42c2487a8370d85276949b7b03d40f51d4294f5275b6e43ff4eb3daac85f85b258403a16c94961cb03f517bf2c90e599490692630b05c175f506e4dc82778b966fc1b53dc5c49a5c91b3b0ef))
(k 7 11 0x681ef3f36a1f60360fb0f5c90020db97f274bb14b1fd22969008bb1f07d86dab393620dbc54c2743e59c1db5004a6ead0aa5fc36245cf4a7409db73d2276dac7868b9e90085cddf48050752b24e8039d0d0fb001af9b4fa63d360131fe10af98054d1d8f0d8939)))))
(br 108
(br 92
(k 6 10 0x15f8a1f4d2bc61518f81728ebced164d594fd28d5e8b2bd34fcc389c95e9a28f5467e90f528c1a873b3ed05e63a4bcc460059e1dc4715d3928ce9177f5b)
(k 8 11 0x4e8cfd20163a230ac770ee28e01e162e05934b74631434161207f474235181da06808481e0300c3b42d1ebc07ac4809617f1a45607c4772c62ea3823674d8bb67e92143736d4fcf5c05d37a402c7adc4008f584a38090768f587f0d0342459e9177d19a3a4720c241363c1a8eba7e6723a42c08c34ac392d824048e9187ae2c74ac877b188767368479616c8c1f0069a090bd7136460a3b9a0f80d1d0903e164480fcddea9586d180d011eb4727))
(br 98
(br 155
(br 82
(k 6 10 0x32408a3c041f763fa0bcc2073a146610f16acd87f077b0a8e1c3f8ed949d65232014248f1185b260c0fe567d61fd077dc8cec21f883b093fd0761e247bfa8c0f5670b890d)
(k 7 14 0x359209b230581ce8898f28c56899b0dd717601ce80126b2905bf03dd0e05398f0d20c29bb7b670b506ddea97792560de2fe390d0361e249c01b38112bbb4e813ecbc4eefc0ec8dc6a47f74587e61ec0c2d343c400c8ce459b5d59b03c0b0300f5c2db687b3fb03177ab475a0037ef6bb4da3c161c05a7693ad6a3585f2b7ae519340be57ebf36ab6329dd6811ce81db360669052919))
(br 134
(br 87
(k 7 12 0x26b481ba90ef1fc590080ce4ac0fd45c36bf24ed3b2a4179acc8c0b1eb07af566c0290805491fd9bbc940b2f936da1e07256b6070e0e4ac3480c2cef25c45a99c3e41db566c1fa9dc3b25268ccb06dac671393b62c008285b3db38ec1da065e6548eecca917e3ebb50ed2f29)
(k 7 13 0x2117821710eca46c83193071e21a416ec1de4a1c0d64c19b806163688d927e600f76d7ef076aec7f41eb0bb26742b1d81f3121afbae06b244487bc23048a4fac36bc64ce85eb7f0d7d391fc1de048a417148778149d84b247f6e422c3c4fe13120e148bf29448ac3402b88b36729004248c0b0bd6c05d98fa5ed64d8a40144872561a122e00826b960c8367395901de390d2bc927))
(br 176
(k 8 13 0x890f78681f0dd71844a3f10597e1de0a75eec891f883b4ff370face41f91149b369ff9587786d78521eca6ed0626953160ef22caa04a2ea624349c3b0ee6c5b26ea9470e3f836779206ad4cd94c8c5b2a6be1dc4490cf0e1f3463f8367793163d965aa159654c1ec85c42161870acb3921de2c89d66901810da876836773f609b16721a46ceea4ffc8b2d56c4d09a73520db3ac8ca028d9d8461080ed43b57ac5a87686959bb07692597b06c0edb50f2fd2919)
(br 78
(k 7 11 0xeed405b24ec3bc171c89dfb40b22aa4a7060b81eb090a42c004eeef275c006ed9c2b076bf800dde48a4ec1c7f41eb0b81f20f6022567005ca253b5eb122025fb0e2fc725792326b9ae17071924a0f03f3292316725a6743b3265c4d29002a34be48a67f48a322e80482c4eb8c2370fccfc47215877d78298f0e624564e0585f3b7ef153130a174bbc0ef2939070d4b)
(k 6 8 0xaf0391e592703c0ed6903b4dc07ad43b40ed1fd3ff9d1643ba90060142da47e454819a59cffc64610385a9cc7938ec070fb0d)))))
(br 110
(k 8 12 0x564e2c8779741d8380b9c417096f13b191380b0d04b92321387f2b1d8ca481da7f802b23221c64bb58cdc1d92c1d76e4b502ec057e1c64ec62808d389075dcd01a5e03dcbc214dd9049b20ed02cdca3fa49c1a023d617c02a92f20cbe26809c81786bf84d8697877808a7883bc342cb48c9c9583677920841d74358d6be9de3597872a91584876910adfc3b0d8ad2441a8804241c17b8ba441af9440212320ac3ef190d848088780ed0f5f0b2f7d1747)
(br 100
(br 134
(k 5 9 0xb83fad68c33978848b8c84207f2512ef0483812322f72648c5210fe0e2e12a32f)
(br 155
(k 7 11 0x1f118a2fb2ef326b45c065a45c9d0f603178fd5438b917c96707c403af797cc04c490e3204839fe83e5f62e07e20f2a5a8e487191a8124eb2887c06d680838bb3b6830a78ce846058bc18230bcfaa4640bc49845c9193fc176d6f10d0161a0b9fdc661c30a78e4e5809075d)
(k 7 9 0x6490e420fe8c91fd07024645c64a0c8719672715e5e2109c2a8b2a6c917190ef05519170db5e1a05e249ee58c1080171438bc484213ddc41f4908c3ec62e3207d5e1a08c9c3f10f86b488407ce843264c18081aa31f17b935)))
(br 146
(k 7 12 0x3686b9076836be234973d219073b21ace13a74d90da104a7fe1f886a584e8181f6d27e23487680734011f3034069f883b4a43b03b4a4b900800dca799f883b59cd459076b19b8291b07b80600c7fc14c79d801c7b8958d28359d93902451af059398f19010a4d2010ed47)
(k 7 10 0xb95033b28e1735e02121641cb3809ff8023b0d073b22e4b72aaf01192903dc01a7e2a50b07951341d86836c6524a81a4907b906c1b3fd0ef8cd6bd84238c8afd91f88688eaf1b01ee95d91f8938f58528db48d707010bc2cc1ae764c50147c9)))))))
(br 93
(br 106
(br 77
(br 151
(k 7 11 0x3da903c43da93fb0d0065f1d50d9d50106d08b98b09a02120fec0c6d013da92d01575614dd68231dd80ac93e0640f34013a43684751098ad901001552eb6868ba6c8581942829e81d4c780f1a1549428e5d0ebd21927d8333e0c80f14ed47a7d81f359f2a47b6b1fe9ee2e975810a7c80c7421474d0f)
(br 171
(k 6 10 0x1aa450fb3547e43f385174b9212a49fd50e70f9d90f5058f14285e907a82d4ff116167cbf40b59c3d4478287e64721004c2d4ea976418ed07c165d6bb3e03e6d65d3d0f19d)
(k 7 12 0xf1164ce01f578c4183f5575d40f3381eb26b171b2cd0f51543e607a87581eaea2159064677ed01759e313c7fe43523a81759e3a1d58f084750fcc858c0f50eb2a8837501885742117685ace550cfc62103c67fc740341ae80302c23595eb025b4abc62e474841f920d641f12d42e3d4b9855da900f6d2af180b755da1d59b)))
(br 125
(k 7 11 0x5980917e34380a07af180607c80c3eb80fbd7f4c3c1d0905c0f51d20c1fefae3c348306b78bf785d751043d060dbb0b0703d443a083d44159bf1441701093517433d1878a7ce93b1ac5180c3bf80f41a994601870eb3d)
(br 53
(br 92
(k 7 11 0x1ac011f3f30022e1d09004f40061c24013d03e36818ba023190c7a6c0fdea67c1ea1a7e70a03a1a0fb48a61f1013f307410808b848f6ec0663f54108cbc8192080c380979025043f30f50dbf)
(k 8 13 0x7a0081ff5e0243c420808fcc130a34c34cd01bb0710e023207b9a45d013da30050d6687a80603d53cc5a1a208b3b913ac243c417bc143e43d75ebc36c06e41d67a01a7e61ea168343c400eb0101878c3969041b0a3c8176a3ca0802858fcc3e43d6ec1c01ed6a40182884217ed00f6b53365d84fd0f43c43e44fda96f153012e6da75c850d77b9b01ffaf1f7e060a2140c5697e6ec3c45cd9a7590bc8372100f90f154c287eb7669df8090a3345a669fdbd86eb5b8fbf0387191d))
(br 59
(k 7 13 0x3fa03bc600aebcc7a6c835303a71d1d082107a8ea8c3febc2e8081db6a43af889adb36dbb450ea81d8336c4420e76a543aade2fde3c83fb429b28d4c3b42c5314dfbc2980a78839b043ab430a7e60e21d7c4f223cdc832f143842b37e11cbabe61091ebcd5021a1d54107a8e9f99a83a3728ce23515e1fda30300c38d23503de8dac02c01b91d955d3d)
(k 8 12 0x1a50e0fc6b49d6420d3662105277833c68e2cde4070c93bc19e3ad370fc46ba3f188f0f46109063cb1821794f73703fc62105d0e211f31e4dc3fc1e828090ed0bf18850e8e6a0030b0487683804bc8769a92a7aba0195f9ad269b8328e21d1c0383c684de8c1f021bf6327b9b8219f0c73e6e0245c7ada1fe0dc427e63d021e9d515bc73e128e6a11f0e3207ac1c04ea9a80e1fd10878d08049a81c71eabc807d58741a91d7f)))))
(br 98
(br 151
(br 83
(br 155
(k 4 6 0x1fd068009fd964038fbf19)
(br 211
(k 7 10 0x3ea87dd8fe87b478353dac86b1faa0219e0e109aea87a0863010950f8086ade600afaea8796873b75df8791c816011f797eebf7faa9fe147aa723d03faa6b1e09612279c802a75ad838d4013dd5850d)
(k 7 12 0x1760d630351c06b397c09350345a2c97e324a9ec58466ac608de73c5f844852d0301f4b754247b0a8f0d03fa7fe0d07de1a5f8c9fd80b195907ff1e4287d853ff15b0a5fa2d5d42f765baa0b61419bf9b0f47a919c6a0c809d70032a7a1e6fb43fa4f1198b1ab1805be8b88f3c2107f4341ec286a19bf03470f9)))
(br 59
(k 6 9 0xb210f416060f839cf2385878bf0f906a420426b7ed501005dfcea9c8360f1bf0fa1410c648e7809520587c8181607d1f69ee4da922c910581fd5019f31223e015f5a10f2d)
(k 7 12 0x9ee478350985d507f42733c1c0935d5a17f0a101594781352855fb382680f8bd5bfa105ceac5ae8634d71a93910406c28590106dd823d781c7b0b6a0b60f0a82ce5d85a3d851ec214345a5de1fd0fa103f35fc069fd80da12d04d012d5913dc9a1e721e247952a33919a4e170c21f27b210f6596305f3c8fcd0103187c8039a7f63356e3efc211e80f9475b85036719)))
(br 61
(br 53
(k 8 11 0x20c3d4335660c3c4d708e2cd71087a8c80f50d03c60cbb4191049b197b284590166dec1f781eadfab25e3060d0308287a869043503d75e0c230e7271140c8c14663efc0343c4275bf88c8178f7ed8ed165369d354331e1666baa0f10da90641ffa082305198f0141b87c1cbee1e21a1f22e90411c181b9a8695ea80e7b4e89fe1a2ec1878d0c2841ac86a23c6034fcd2a01f3d9a160051c7ac143506b1d695172100495835dbb)
(k 7 10 0x8c35549b8461ad0f18038788645c841a8381a19231841a80e0c8cdc6a83f186a0358fd5410cf03071a86835bb1917212b0d4410fe8b8b20b906467e609ee407470be30cd0307f43e7435412543523835d0eb))
(br 171
(k 7 11 0x5f83fb4201c124281407e310d0bf93a73aa01dfc5d3907e50a2101447852141ed48201d7403aec29cb38788ba2ece8b6108126105097ae071aae87c85d8fcd670f501ca92fe7fdaa51d99b9662e59c1fd6ad984812004259c7ac33c2c1c350961050fad6a338121e2038fecff867c7d486b43aa61212b)
(br 181
(k 7 9 0x643d0cdd89e41dd8f40507f4841d1c190acfe0f9e0b974d45a95847bb670121eb032422e5605ddb4f070eba9042fe01eed065641875d0ea80f947a8db0f90f518c3087a87c8e35232ce7f02c7e603b60e84db0f90eb6f1)
(br 191
(k 7 11 0x7883d400f9eba1e2720253dc098b0127e6391e8420f6a4581eb10c58788e35232065fb43ff168ba215eb0f90f7079a1eace6687afda0f51680a18d3dc3dcd5d830442133d76a76c3ac8305c6471974e4169583d41719677ed0060a00cbf402cbf4446d88acf18f580933c1c845c2e62ce40f8c581c3ad76a40f34844830503c23835d0850eb9d21a1d5)
(k 6 9 0x2ece05d9c3d406506ce0678efd14ac2b0243d617677ed07e7160dcac241d5678c7ac09027958e56504845ea41878c42fe106ce0ae305c84ac051842fc6210eba1))))))
(br 110
(br 134
(k 7 12 0x648f392103d0597af8785b05978f434348768ea020087ea86226b1d41b0e1d43b4110d09b0ed7d691d41a020a3d6438358f434bc7eb521ed081e213a80e7eabe60f39a35c7faf8bc7ea3213864445c071e8021ff0041c0fa7687fcf43ac2b4b6a4221ff395d)
(k 7 11 0x6b4381eb6b438f9e58a26e3fbb4d54955d0ff4d24a92a3fe1105c64dc6b439d2871921cf5544a9eae87a172bd46173728c01578f47ac2eaa5d8b630222e1eb02fd2870eb00b1090c445c3d879f03d69e1e4ac870eb4f9045165197d8111ebd31f3cb03407ad3e4440fcde9838027a1d274a7c8881dba60e079e875ae81ea1910d1e1a01c862205109a63d5de911e020d8755cd))
(br 100
(br 92
(k 7 11 0xf6bc00d78483e0167883bf1b33c24008f985fb3a7d5d6026ee24606ebc8e3d60f88108758433e1da3d0fa3ae821190080cb1485e4670867c37345ca39ac0f1c405747c2305a1e3e046e3161223f1de1765f73e3e69ee17c7a912d0eb018717)
(k 8 11 0x118722e5d0c2172bacdcac21db4aae2725db913e0f50ce582e7201c3d45d0e4bade33e1a0c9c621cb19c7abaf21c83ac06cf83e3fa0e03c7cf417318cc3e68af37185f4af118da2e7205f61d6118066a875839c8baee78320f958ea1c8d80f58e1cade47ac1e9580d07c39c8481aed57cc1c791903422039083f0e5608434075cb82d0783977c39c8b805f2c72be607c3adc639cf0705c09953d5d47))
(br 108
(br 134
(k 6 11 0xb6090f9026a40543d780a5d3f3d72bc0f52847184d4eac789d7f0d0125a134b6be1ce40f9187ac9c4d2bc2e8fc8a7e89a7e66a03dc140b5784d0eb2ccac3c9503873d)
(k 7 12 0x12a17043969fd7cc222e1b8e43d0ff01f870eb07abed782ec621dfc40b95ed82e8bc5934175783ead09a86eb2cce84706058460a2113e0e355d0d16c0f9838d56423051084fa7f4bbc154445c7cc1d60ebbd228e7c1d639017090f116c17095ef026a41c6a0b82cf61f341c80187a3af07c120b23144461f0ac0095dd8567de1f1c8383e04606a2008f83ae85b1fe317cf))
(k 0 0 0x0))))))
(br 87
(br 106
(br 53
(br 61
(br 165
(k 6 8 0xa50c63dcdb79ad80a6303fb5eb22bdcd9e800b1a3852b4b698c016546d69d705f695eb211d9b59)
(k 8 15 0xb29d47afc8f85006ec05ed8076e6cc1d619d04d8e9cabd75205a7cce80f5978ac86de70e5663cb3659b2da470f4b365858ecd87ceb8b3b609bd959391e8db482987cebb6c0405cd88552cdbd9364ff0331f9379cda7a8de7433615ec3d85f38390b338f03050160a05818599b690b25e25283b54c19c28fc402f3cce9405af58cc3b66c3e40fc4fec0ee6a28234a5e23343f3851d52cdbd8a62d98a2e164cd1c370b1100ee6bda28333d85cd83f55f08ebe64d87c8281f3add35969bb21))
(br 77
(br 151
(k 6 8 0xb42e4231524109a9682f1e020d56494043aab65a4912800d489fa7ffce006bcc5b8f3338f03)
(br 191
(k 7 11 0x2ca3c4ed0f90847d7aa0fc594d5b529042292501f2660fb14b540e3cc1a7ae52d20e82e52060b9291b690661f212a16671e060a1647ec03d43fd3f42d1fb1d0035f32f78747e407cb4ac9490a7a802c7dac2175e3c15a4061a45b0a199643e4840f87d92ab24ada0e80a02818843b48f09da0a21690d29da4bce03e40f9d36903ad263255949)
(k 6 9 0xff81ce89524253fb021332d0364206c143dc051eb084d566ec239b5a4031103f60f71a87ada41997581b580f5eb86da402044dde453302c0b4ede703058f)))
(br 73
(k 8 13 0x7b251d05dae1d8f1fb074a40d75c046d698ec3800ac766418f1fb0cb3e520b81d7b0187ad03490bd8ea94230105242872080b80c3806249690afcd69f6815f5a4202ca0045c1da6a108426ae33a526942426c758c6e136423a2215a1691f52086fd266c747ec65e9074a5a40523b36f639c763c53168768531da5030b047d7aa580b66148dafc8369da028086e299ec0b8f0503069bb9b253d)
(br 65
(k 6 9 0x1a487031a48703338f07b2d872987791e692940582a1e3c0c530ed00182eac785f7112140e1ded24006fea3b6a0740c3dd70deec1daca0ccf7760fb2f91ec5a8fbf29)
(br 71
(k 7 9 0x1e85e6af5598ecfd81ee23b2875bc41f8b285e63a03b5953f401da7db1e28b6500ed5f9389f68ed9ea80b40615647b07ed5eb7b859b1ae5e6042beeb3a60059426ec5eb0bd607ce02e16d20b80ac803053f38fbf)
(br 151
(k 6 11 0x1eeec2c87c8b42481bd80743e45a02b3520047b031dd5850069202c2837011251e07ce1287b6d0159bf0f40f7590008f5acc2d49761e83ab30baabee02e02038f6ed)
(k 7 13 0x3ed1da901d03050170b6900acdf8036b00c14fcc018e7031d0502ed27381f1ea892a3214fda10d490a1de470b34a3f149650c22210af673c781828598f50b42d3f385211d17f96084fb40e2f784a3f3bb364bb43d41b21f2b23f303e43ee9577524787de04765641697e9643ec3e412a788fecb2f77e3a3f7362c83f6bb1663c040e80b1da5e706ed0b9d0ed0353)))))))
(br 88
(br 77
(k 7 11 0x3d00b1ff3f819983d6e95909405819243b0f9d0665a084d566ec019986ab31e5217236d23509da5fa1481f63f6276d4ce81e492a171a81d0069ef3a7ee8b3b00cce1c018d2426617e81f67d616484cc07f818232fd0ce74b2d3ae52042b2c613dc52b20edd74901f67d610b182db48feb84266da10b246903fc84179da8b94869e705f6eb9d0fb25442661a75c2e21591fb1d9b)
(k 7 12 0x1a83fce31ab69921fb1d000e547724bb405e5c07caa4bb43fc747eed40db6cec598b80587690b28d76780d965e60fb484fc40ed0841da5f2a9b31db5290032f1bf148be40310e92f6dda329eb245f9487d85acd1bec212f92933194495307c7a092063a650b290ed7f))
(br 74
(k 8 12 0x4eb033302ed6d650436607085347407886f52cb3e0fb4be49b6680f9d2caf5ea8213ed0b33ed1798eea9987e238876876a4a6d4290425a08e071f9a0067db6a0b884be4a4cc24a7594c298583ec49d55f94876bf833035c9526d0469da20d4a39a8339b439aaa90fc6e43fd9405c7ed642cd49ae3de4fd05e75233ea43ec663f73609dad2b39269802478199c38e9c82fb48cc0b34d69082e1085e7cd429610d29207ecd29da7216642ca520857e4b34eda51d3b)
(br 60
(br 77
(k 7 10 0x9b3305f7361da6b83ec94031b4061c6b80ed9b216503b469331bb90f20a171084a1f63480c4d85908769ae0300e1c1f9059367e64dac90998e84d8fc877836211ff80b87e74906ca41d1ef04a8e08594741b1094bc9ae198d8872fd014063f2211d4ed3b)
(br 65
(k 6 10 0x1090f9a0e80edaea8be4fb405b2bc94998161242c843b436b28742121efc7a21d9400dee1c742d9292194743d35293b)
(k 7 11 0xd479cb076d2325a75c95031d09b118e9fc5640ebc87d928a60e9d85494d36b25782ccafe25a8fd8ebc9086607ad9cba9b532ccb211a4cba902cd4c7c280376666ef33e03d3502e92617ffbb0d5bc4db0167da421da7613acd43a0ea7681b2759aa7b83d4f700b0ed21630f49595e400bae45909c402bce48e99802cfb5943a421da02594276c5916d7791da9b529)))
(k 8 13 0xec19da8eca4337f01d1b6fc010d8022f5272b23306c04808b9dbfd8349fa8160a3a11cd67c1a66c16ca52148521dafe09b2d1f90db3616c3c29988e00a04d6b1a68d4a404936b46b0e1a80fad3186a3a9200abead2db36b2720789360a4d8030f5a0d4793f506ebc41e20edad3ed05c39470906e0f16b287ea3a167601daf21bcb0a61da976501d2f12ed65e43b53a505d859f88b50b0ed6516a1616b76167e23a521242c1789f999814d3e47453650b0ed7f1fd21)))))
(br 98
(br 151
(br 53
(br 180
(k 7 12 0xcc163d0ccbb44ea486eb2b047a92495a7f86efcd3373c79c81e9fd9281c8ecfed3fc010179a02f363cdc46ef39359981ea3cfb99e03cf1e738b4375a3b366c00b18461e85e69fd82f15eb11f9c728056c0b3b2fd497bbf07f6465787aefc0e0cf7bb57119a667f0b4e6fc00c78af332d31424b882bdea87f6110fee7f6f623ccc3fb7b6f3031af5bda74fec018fad795b0f75e473d85)
(k 7 11 0xb3a1eecc9c2e1989202ede6bd6b376199a67f7590f902e0285af580b9af61a8cf0b3f53086a52628b969099a1e96c1ee99f784b790f9d707f7a3951ec7ca32d91938b61fad79084b59b684b5b35244fd45c0462f398af6319e8bb06a7f77ef7220858c1b53fd2cc65a6289f27b635eb5925))
(br 83
(br 77
(k 6 9 0x1768778a30f07ec1fb5f72d4913c479d5cd3243b71e312a36059081faaf9b348ccf0b0300597981ad8067ea1eb177fb035171fb6b)
(k 8 11 0x1ed6fe07783fb9a777619ad6fe0065fa9f6351469f79a05c9ee5f9614b8779ddf801171086ed0f90bf5eebdc3b8f90ffaa0fd726a6140585f3c2517c3c02b890a381f9b7602c3f9e17c3c422f87f4c9b303471aa5fa1853c66f340bf41def79a05e5d468e26e7b7681f00c2f3c01c79ce928e24e6bffdfda91e0f0ffa8b3fd9fb37d8c9970f57bd3c42c87ea91e10acdd86aa7bc5936fc1a8080fcd67908f68f0c72a2385037fb79))
(br 163
(k 6 10 0x10afe6114b18850c652f6422218c5a319fd9926b8fbf34e148f0c652cd857f19b1e720666857b196a3ce425caabc25caabd3ac25caabcb317b52901)
(k 7 11 0x2d4f25201deb65e7f709bbf296b3905fbb52cc12bfddf8d300d9c2bc9487f78b042f27ea67a6b8c03c5c7ec52d67352b21eccd1f68080cbb40f0912fdbb39c35b7697edfbd8f79afe06c9ea233ed47c80fcbfe816ca3fb80c3fc9cbb42c8d811afa480349e70bf5ceffe5f23ff92a5e24f7e520df6e2cd3f71e62c212540c2371acc05340a5279c1087f83c42d1b590ef393b))))
(br 88
(br 121
(k 6 9 0x170ee0c2318e54940b07e216139faa680fd9ce784eb54702f3172fc9c2ca66c233569002e79585a546316a4a560fb2303)
(k 8 11 0x238b81d918bf22717677101eace01eb6acf9ec20421de2e33c8c018778d59e2ee20ce1de2e00c8c2c8778d59e2ee267b0b78a985f4702f3c0b1eb08427cf6133c2cec8b52b0fd59d1c230423f29d0bcf00ffbf912d8427e66b3612df4088588f3c2f9b42d1e3c5c7ec0fc6fc9a0fc49a03bf0ff0b08f7e01858f580fc42f5c36d2097aeb603b6740a1606460bf8a4201918222ce451c690fcc0d2df42719e061fe0063f65e62ccfb6a43480ccc9b0ed2f919e5e3f1bfb50b1729))
(br 74
(br 121
(k 6 10 0x9a564d82fd9b2b16ccc14139d8d30b36da86a136a53ec0b1fb395969394161fccc2ed2b37030b6d20b89e54450b40596afb9583ec02ca99818881a49ceca42708eda3fbb52b25)
(k 7 11 0x2d8598b2dea82f33fb9d87e657eac596e6c3b5309b7e2fd9c1dafe679aeb76a059d948033b00b00e6dbc43f676e20140d6a01897b65f8f46ceca47ac2d8d2b3360596d4c00c2dab365ca9cb86a1eb33c1ccf1aad8fd8b62db89165aadb1948b833949d86783da86a293b3ed03f61fdc6c634d293bbf0669a14b3c1cfcc4d26f340c67e2fe9a07d2c4d633b290b61))
(br 144
(k 7 13 0x148293b3ed3fb95e598a42d358c0179622b29d04f911ad2f805d9819fd8cb11597b1643c45000bf6d6954fd46ab26687dd80e0bed56ca403c6d41c19e5a032f1ac8ad81fe7ea07ec1c390d49eacf1fb3f5b316c0f901f381ec7ecfd58cfa0b4f904ef619969f9b3cd99e635317)
(br 60
(k 7 10 0x6319e16c2318160e579fa8b8023b05e27e6018595802b2461e4cc767f02ed22980f98f330100b338f032bc91ae1e4fcc6da4270133402e3f35e4059c9481857a7ec882c0e14a6b0833274188f27010cc0bd72e46da400a381e48289b2301f6172377676521e46c1fdda87f6f206272bc925)
(k 7 12 0x1dcd8b213cc3e66c1a87cb363de45b296909c043b0379af20f7379a52060f4040da3818f584edcb6b80d43fd3f644167602f359e0ec25792aaf11c7ecaf0051de469a7a8b25797e82948f58059b1e403295b2325))))))
(br 104
(br 151
(k 7 8 0x18a428eaf0c547210ce8e06723180b0310a38954b318422d81a39cec859d902c3c4709571470b033d19a2b5b6e4d913b52ca6545b0ceb67eb4918c5bbf372318c25bc87c8c56321af01)
(k 7 13 0x25401b8d7c0f7719e99e7e26e6785b9506ebd8c2548452c6cd6785b080b0f73365407e2d21294a591c3dc3d95270961ee95db38cd623abc3b54a0252969af3d1b2b59a9502d1c0c7ac6b0b9a93ff02c3f11cb4af580b5eb530020a25d50026b5902897a59c5b0e5a4026b00494011f31ac7e23487680a250149290d7b2165444a02136060a1da8e159657e3c8eccf2b3f13723))
(br 100
(br 176
(k 7 13 0x464708e469f603cdfb3dc8e41bb3d1918b3b91ef2706e3cdc9187bc0e73c8d1f6c0f7b8984842779843d87af2948c6d888f8d8024799801b50030af23c802b33f2566d88e4608b9af6598f11f24792fb802b26e861c94c2303e7ee1e2c8b31ed23f611846d283c96b00f595529811591147f6f60f2986a07e75ab28e2caa8ad5937bb792117)
(br 155
(k 6 9 0x174f911814425e201803230503dec2176b8f0c200616662ed736006441e08c05bfc1f7f71b403473387)
(k 8 12 0xb8254651a9808d9e6ce4120959e8f5411c779fde1c1c9d82e579236c8caf118d821ad06e42661e59c085e59c3e4076a98778f98b8b91a46c8c1fccea6c91f30228621ad17493510f5e0d2ce9237230d42b1643fc1f356b3a4811516d0466a5a959b8be79b23d0768bb0b288b822d91e83b412a56221605b48bc77821791af247cc0ac5c0b66118222e15e4a180f7858fd82cdd85bc90d680b908899217690843987033347)))
(k 4 5 0x19a1af251c551ae9255cd61)))))
(br 98
(br 151
(br 75
(k 7 14 0xa30b83f6a3473901e72077ae52c1ec1ef30ad70437272085bcc3609f35da5a01cd972da01a4af983dd7696925fc3bd8c0a40c3bc16819ca3d78720b82f72960e44a0e4b434b30317471ab6a3900fa1911f696de73c1c6abf803bf006959c177ea8b6e2720181f10f92863cb2022dbf88b616c953caf0f896fca408c0f86a5dcbfd8a191b3d57935)
(br 171
(k 7 12 0x793ff0c2f239e7017c3e851f0af20be3ce7542fbb259c0d803727a0bef0a4fb90779172f20fc83c67d0b363f54e4faca17384faf01f2308b7730a5c9726bce9ef207e50a9e72fe213de4a43bc3b05a0ece3fa23efc8faf92fb94247dff383de74f2e42680f7f6d7a902d5f727c287b1f428e39e3f37543cc282d855f73548fbfe7047e7034f29b5)
(k 8 13 0x8f611280407a38d747af1d54a4f071eda80083b3847af004f42133dd400ba8b83dadd8fe8fe18d375e0437ec2a5350ef0d418a7fe5e218ebb57dc940ef0101de1f5afbc281e48cf1ab084372fece0bf540eb661faaa93eb07ec1227d8b6e2fe21de722788bee4f0f6fc07176bee935da3fa19dbf5520840d5254cda787a7ffbf290074767d7599e33c1dbf46783d7a831d080e92ea9abe6508e45c8079e0e3d5f77fd5b52d)))
(br 144
(k 8 13 0xa4ec1ea1df5e0f893b1b3459b181ea1a6a2bc1f6da838124e1fa824272fd01c0927adbb1fd2d413bfad4731e124441f2250071fd47678d63c7ec166b6ec1f99ad28355906f521ad0c7eabc86ab51397e4a3153e3c070249c3cc89add94a080e355a86a4e319c847d48ce927201d1d9f6b3609c728e1642f3c6a0e73cc50fce44d66c7ec62c7a6c35bf01c092709cd6eca4b402c7ed9e319f99cabc3f53141766b966b3c1c629ad3c760fcf143f391292cc1fad9bc922c57fd5350d17)
(br 165
(br 121
(k 7 11 0x7f6004a1b5bf49164509144f32fd672687ad26ec7f41729f0a1dee33387f76a4d8fec3c4371fd8fe8683a89f1eab21de0779383147ae143f50758bf4a11eb595f701eb0afff6a2953fc42b187df22c51223e4ae9b153fcbc46d05fb936c2a58119ac2e283585595f7672d)
(k 8 12 0x35bb0778c27608acce45183d43d1fd47b508e3d60b69609e451d9efa2e00aeab631ac9186c8081435632301175471eba10d4048467ee220bd9812c24e08acce40b83d43d1fd47b50d1fb03d1b06a12c2bfa01246176705c1f613b270b75e071eda9481c97dd1c1cd7b181735a501cb335294108e3d62c8bf42470607b0a8a0f6e79c50a2a7f8115b4887a8be9b1fd972508f78c3db34f290d79))
(br 172
(k 7 13 0x200dd847bc84e52d20101a0936136ce26d9cff4d3724dbac294c4b8f0d0221e818d8473d07a8e00f942d9dd47ac8f1a4249bb59c06ec0fac8fb5670f52e4b51b8b51f92fdb316a3f28f67d507e51e3fa1b922e4c61ded70249c296783835af33424579a83d986a148d4ec0b20c350daf090820202d040c6785c180789f593c44ed2fead5ae4f1d5850d076719a7e6678393603276b61)
(br 179
(k 8 11 0x11819f7b240125dc8479e01c2c23c2cb57d0dc92bc160443df47acd732c1c010fd83d69ee0080f2c272ed8f323470b5295cb5c03e4612f13f1290efaf2d5927a1daec11d680cbb49d8c20cfcc8c01f185c0fc40ca58c1eb4767858063523beb5827a3be80e2701cf20fc6ec9cbc42caf14b3c6ac20060e1601c2e546901c2cfc47131ad46a9abcd780385a3b3c07359abe8b802045f4165a33df47e61b92018035d8389c910fc564d60c168680663833f323b3)
(k 7 11 0x3d74213c7b181fdbb53010073ef0b0f5823af858b87836be86d63af1709b5f3492316a1f2bb2b4b725a43e8b83f706119362e13948352dc9696b0bb41eb1fb6781204806b6460596c5c1496837249c61027887f63cc3bd87341f10be7838172080dcd07f3d841c05948369f885b4cfb3605819380067eeb37d1741356b11))))))
(br 100
(br 92
(k 7 10 0x5f8598fd969cb2408d982fb611c1bc849a30b31fb2d21e8ce4598688706f2bfa2cf2423817bfafb3790ef01baa3905c5fa187f83e8ef20dc3947790efb90d56ddc86c8c1208f3c374610faafe1663f6926721c3e0fdf14851ce410a380200dd9144a6337791741)
(br 134
(k 8 12 0x64b6c5aa786978425182f2088841a364969fb841113f9925b660349f87a364dabe9c90627868ea10c6ceaf23d638cbc241f006cfda97a180886a7ed4874139a3af28c21094423f6a31728c831aa9da10e7da99e10bfd98ba083e2d73c5c169ccb95e05d0f3de46c17048433f713e7ee1de35534433f75fd072fe2d54179b90738c17b521c950ba7884a87b52f0db795fd1d47f17b5b93d)
(k 8 11 0x20d763fa06e2e0f1e390012ef17b51225a1c8120e830e1a42faa0ef294673d1fdc920c208bae41fb00e1c3bebc5a82ecf727a06c0db9af6d0170ffb906c0baccfc877857dadc9e9bb18610210bdd8fea0d24068bb68381b1fd3dcd0911723006d904ab622a20b8f86e46ce24544461f0ff0022101c384187390873921c3fe8c0bb1b0da831c3d185db40b9181c87b537af000c38368c0361af7dcf)))
(br 104
(br 134
(k 6 9 0x859eb93a800dc838c9393a8e25f8a678e41da0b2fde4a02466a6b10e866b17833d35fbc8f64230ed1b)
(br 179
(k 7 9 0x92af1b1475e1eb01b08c21183d6c22d4f46d26e400d792a7ac61381da11a7aab49b5f9e0bde36308c2ce0d94ec87579034a4649681da1acf475e5c8b97f0695fb9014d07699e64a7a943aa293f12335)
(k 7 10 0x1f8b08399e375e2f790e972a5c80334829f8869050ed1842535012316ac25787211da968af3fd1ca0246830e1fe87bc0123c90d4a56100247920054282018f491628bde9fe025b0ece108012daf0f65400d8441350123294907ac085ca0d07cf01cd42119e1b0e375e2947aaf87956d)))
(br 108
(br 92
(k 7 11 0xb83e6d07cff4469ee210c93b3240b97d9ebc928278e49d882f30e5de02e1b9216d069e2417911cc93249441871f2e4bfa104061c5eec173243e16dc48c2e9221ebc2eda0f59222e8721f351ce464d783e00c38bd2b38c91f4e4c9a51ed789a1f1ea384f1c900f86a78e4c381de3541dfc3d793717b3)
(k 7 11 0x438d567c909c1f5c9eb19060b835b734045f724e338c13ac45443ece0e2e00ce42d07f56d44241837a11b46efe67d60b81c03398ef0032d06c3d6b3d7e783de304a3e46718f45cb507ebc7b0e8e07c9c33a1ca59b0f5a4dc81f2700d871707cd61))
(k 4 5 0xd7925e09ee449cd611ef))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0xa0000301000080000000000000000000000000, 0x2042412012490410000000000000000000000000) :=
  (br 154
(br 134
(br 177
(k 7 14 0x2b80d352b8f98ae08cd6041a3f807fdbde341c262841a2206c69a94839c9ac4bc51a3ef0fe47fd840ff8886c7de122a9609846e60988d141f91184c36643747ce440a0a87e88a09b98ff82a0a888739b058d3f0e9b10d76c0adec1c46a588d4b9f32d922e26a83420bf4a42857c7dc7f5b0905f3f735717306403848f7f086a24ce20e58c4cc8c357634551)
(br 162
(k 6 10 0x18c6d44639905761cc82affcb8130d14d320a068998ef132135a0a132d632c67fe014640bac4435f413e6414c6df206a221a3e6fe6860680ab663de3212c7ca0146433570b)
(br 171
(k 7 10 0x614b0444308829a82f1353842f82c245302416beabf2298fe932639fb8b77efe2286fa5f8c39f8b30cfb446cfad8de0e25825a7e2c6c0ebff2e0552cbc48530cfe5507cec54c06636111f3534b234fc65b58fb48d5b0383f90f90be4fd117d7f31863fa8d3ff994313)
(k 7 12 0x13cd44140513c704f5101f7b75cea197581166cffe5c4543059f804d04e67ff2e0b13c5093cffd3cc532bcea1cc8281be4fbc5f6a21adbe44f92798384f32ffafe93a866a0ff4fbc554f134b531caaec61ee6c110c21ff4b06c450d3c04e3dca40994afd81ff4b61730ae0e4f453f158d))))
(br 146
(br 166
(k 4 6 0xe817889cbc3d7c0901e7f2010775)
(k 8 12 0x13cc3d44440f13cc039758986c8813090a26a4f3098380827984c364402156152887826a90d455975898386c88df156de67f2bea0ac891ea67087809f7a68272f07f21e6a074344c01f30f572f10749cbc04434544f337981c359bcc6b4f93f91d0f3503fe2a2eb488987f8e11509e66a0ff898698c01cbc6a1ea29a96035a59fc868044c00a59e150d2c23d3cd2cfe4344c01a7eefe09269a84c1aa89cc1a4e1e3606b22709fc878752986a4f94b3f90d1d437c83fa14d493501abdd))
(br 132
(br 94
(br 177
(k 6 10 0x5a848ae5206e1a58020340505625883e682a20d929789c22846d0417da5ac81a031a0bec341cc240454508fb8fa2a49511288a0d997f07441c327)
(br 122
(k 6 10 0x3f037b7c96456442fa8fb829281ee0121f3327f223d2441128fc5f5991f70500e7df221a148bbd9607cca402afebf253161779bf2d7c042657cc991f7058d)
(br 67
(k 7 10 0x1f312cfc541f70508f1f705c705f61f73f08ac7278fb82928559117fc44110ad3c7dc47c890a2fb3f4c9f785d64c8287f534c9fcee82eb2ef07f9fcc1f30c2d617d84975ee85f7220a63e69f1a961a048089758bec272c469f84b2eb05d61bbaa63e6138e21aaa13c0d2eb537d0c770b0f762c6197d856c35f903e7862b0ff0905d6122ef0c7094b1fd680d531f3cb1f701)
(k 7 11 0x2f987dc1415299cc4e0204fba0a053493ef058d31d3e0e63e6330f915138081a034c33e01a9e5de61157f1383ee0352c053ef0087fc6aff80f98a8e6a6c70131cdf25050022991414039f7c897591a914b0d2f15fd))))
(br 158
(k 7 11 0x287ee3ef38868e21ed6124141e1fc92c35843e80316092b00b160c84e5825868fb81a175bfa84bab2ef2910f2dac3dc0fb828fc175888966b6104b6145affcb8093f9429f499139ff85d6615ff4312cbc4340f9a58fc0a0252c2b11510f1b)
(br 70
(k 8 12 0xbea0a0ff9886b2b114015beac8632234432eb056bcb0f701e29a7948993db1c14290f2b1b1320a2f1004054688adf492511a0b33560f1d132560040a3ee970657de1396234c21fe23ca40f2b1f71b0141e991d0d41adbc3664093fab3ef06b1f72b0646f04a5eff41ff9623412977f50fc1e1fe2343fcac0784812be60ff351b00543d04de52d60c424d6ac469480d076111a4fd6f31bea65e32e0c47dcbf5609da0e82610f1d4b)
(br 190
(k 8 13 0x6b1f7024228691a1ebe60bfe4a7e1171c3428bd878fb86994b2d8461208380f416184996d65f6364680a9483b091a4fd2fcb8be1ee34a4c25a985ac97469841c3c740a87cc921f7e9b0986070be71a0df2e326fc484e587b8912ef0477e9c5cb9865de3ee4588b451963dc5affa183cbbc510387dc3139a607bebfc5cb88807af981e4407d2b5b08bfe8f317597cc619f83c7de346c8d27e8112f9b0c889711469841c1f73081f70f8d6b1d0ff)
(k 6 9 0x185ac37e24245e1ee01f4b6a46e5856cb23ac971f746f3a3e2c6c3a1483f2997048911758d851975ff07888971b0ec68d33f6107)))))
(br 135
(br 125
(k 6 8 0x1fda8dd97218c87406be8a64ba782ad89add0640b0440286fa228349d6c970c8015711464c40644414110d7d1ef09)
(br 160
(k 6 9 0xbe056b0d52c3535ee82b40b59ba5e1ee078c60f0e20e8b3ef0ff03ce317d9f784a218c83c7dd3402e383f746c0f056ae0fbb5d4c140788d6eb05490ff03c1113ef416046384414530f7d5b)
(br 181
(k 7 13 0x46988d32fc9fd1a626986df5560163400ef87c91b367de1fe03aae02806acab2289e1a00efb7a8fe801ab2f1005ab4f7f1f4092fc9fd1a62048d6ad2c03ddbcc029e4509203be0bb496f12b0d3ef4d0221a03e6498dab13c732f13fbe8083ef0082fb3ef8d490fbc1f7034bac05f5020ab60560ade15e180c87ab795ca7c3091f473ab2f10640221286fa39d5e381202fe0016f49ab8d1ef)
(k 8 12 0xab21c282821aad24071c265f4933e42a1868048129e35635a10f1f40d2701c82450fe5ba1a1e09c7d7fde50147e0d4300a620d0fad1b1868a0368637f4d88684f6392434ac2d4071c7fbe11b567e03612b3077a4446f34cc4fa1ee115f4d34bd5b08680b450687c7582c43e664921a338d406cfe58070db101ef0393d2434ac24498340743fead3d04638695e180506a3fa038e3fdfad57))))
(br 94
(k 7 11 0x1199511154c14398892d62088bac1443630227de7e2a07b82a93f284e7d43110d02a4e1fc54398a81464258a93cb8fa0fdcc4b0d154307e9f629c68d6ac040354c24398497e842868aa080a9a86d8a64153f0f)
(br 110
(k 6 10 0xf06d8607804250c188538d3944455bc12cc65c241c0129e67fe43050de2a02009cb990a3332e0a62264243c645100456510351a2ade09ab)
(k 7 11 0x743ef3a3c6c5587b848d3bff0a3a63ee0157fc1e220ec6838017d1880a8283cfc74051883cbea028c41e0de70341f1e360054c010126a5d62b5609943729883c6c0f1d002a651ab1f74d03c37c6824540f00ec30f1d3501e364e04684e58c87b863350232fa61162b2e054a43e3474350c74c350c6bcc9da078d1b0ff11a08b3ff158d9702b1a1e3a078631a361ac313509ab4d4b)))))))
(br 166
(br 146
(br 82
(k 7 12 0x7de38b28e21207de1e2a1b8749cbcda10242ee004c5947703494771de4442d6295adbc489f787de8ac200845e9158216b6f7850547fdc4bcc2c43a5e658bd8a8ca622c6443994b28749cbc0c1fc80f292ef2f8e83f999095162f6d1064e419881d282eb3109dee131030969da2f17c5d6ca1f0207aacff44328cb7e0249c09274a2f75)
(br 73
(k 6 10 0x5e1ee688e86bb287b85e3b0a11c7422c9ba23aae625085e5deb527384914ef0e1491b88a9de06005fadd62c1f78fe4bcc0f7eb0743dc1253d40cdb17a2ee0ac324b0f01f26193fab)
(k 7 12 0x19f687b84e37cd16f50ffabb58e817878e8be1ee271aeacbbc13744cb561942f32f575587b81940cb5d10f570b1162525de1e5e4e3a5580bcdbe4741ee29625dc0c540929ea074a11e326f02623fe00262159ac2f32f570f70ff66b17b44c42d7445e1e1b8bcc3d13157064b12f271d1945ae8829d10f76bab1b4cb22484290c8df23ef0753dc3d40f5cb4f50377858b)))
(br 134
(br 97
(k 7 12 0x162f606194074b7b01c7fc3c15c581c331f681d6c15464dc02a1eebe5686484dd0445064dcac0303dcc4cd36f41cd3b1a398183896038bdcc8a1e16c440e039343dc14fc4b12d3dc3f07c680f1ff2f1589625e1a297e01f957ade35949b8223117b5a3115b7a5f0503331d)
(k 8 12 0x1e810341e409881a32818458d01865032fbd0df2e54b1cc0c740612f37f854981c08e6b5114e7267e2a0e146f41e019165e1540c3742b68ea04c41d00c961c4dc7fe2c07a881e962aafc398ffc981872df6c99f8385e87c97a26de43e5041d2697a0f2606662a0a8e2aa1cc3fd032f305eae29f60bd4ac716505eae2ab7a19622f2c303f9baa97a8cb32e30a3a0482a6d4505442055c40cdcfc3303a6fce188313722b8aa8710315810519))
(br 144
(k 8 12 0xa954ca320051971550559371378a83837f28381e623f571ef154db0f686207192b0520e0a41d5c1ed553f00cab0215c3c2b1eda57700c0143e464297734c5e0e5a9f8a84d6f00ab63234dbdcd32f07651dc2f4dc140ca0a6e324e77715505f37c337c0d1502a7dc3149b8ff8fa1f65c3fdf850063f1bc5849974d1ff3b0dcdf2f34ecc1c2140f3fd37032f41a45250ab2e0dd070c37296f9f8282a2533571d)
(br 141
(k 7 9 0xfc49a75a1474a20ac658d1d093071d151903c03878f783f290f703c561b52d14bd1f8522fb0fd11d570221a008f7857bd0a20f4a1ee158540692ab8ebe855cb03fe1ee0a64c1cac7e0342fbdd05011bc890eb01c53c20ed543407bb7b8ec3b072ba534c4c9b4ac3f57d11d77)
(br 135
(k 8 13 0x320f16c0140e6e329a022f0136a70cdc647416c040981ab031191166e4f6a3ada0df0f06819ab07bc759875a9b7a06d1107efe5837412af7f0cfc6ead83fa3de0564b0f7d1f9368080e3a65cce2b4b0d116a3f36683178601ebe74d6da8620f1ff03f1ff42d09d91a1f9070329a3b264a10f1fdaa5ef8eab8311ef075840505b22828c8f78747d7771551dc770b7560f74b8b03dcab5b3b9d84ef3704ac4812b0751)
(k 6 7 0x3f0fd94621f87d585652abbb87e1fa4926320795893190dc620fab650c44759f8b5a1990f03c9ee27ab5822194503571d))))))
(br 134
(br 160
(br 161
(k 6 9 0x4b1500a327702371192f197014fa350388d0c3b81c54337de50312c04a5c7984b0c8d46c3ef073fd1f4efca03ef2f3354b230f)
(k 8 11 0x280aae072fb0637eb0fb8180e5f662028090f7026b454bc4630191b2b328af2804c6c0e97ca0252c0a0246407ba5a08ffd682bb18ff988781183dfa2c31019980391818a8da019983b13630c662031500e8b1ff298038fb826c7ca961f7a3940c2641b187b2b4bc47d03f2818a83fe01c8d4c71926970483f280e35234b0f5f2f0831301ee263fe76079342fb971b4132fb1ff04d7ec1c0bec0c4c6e07b9a991a6d036c60255eb4ad3f72fa195a7f307a681907bc1cff4032fb97053f))
(br 172
(br 161
(k 6 8 0x44114314c3c0f07bee8090703ee99075ff08aaa31a9a18a61e6201c742fd8da580241f8404aa8c97a9881142554049f8a8c8655b0553fd3f709351121)
(br 98
(k 7 12 0x54570c80a87eafa837c92c5499133ff2fb1bcfbc1cad04c2094bda580e659903ff5a7e1f1a154640e13c0f32da4c87988190fe6a222a1a81e3415634d42ac68387137468ca66325ea07b4fbc571106422ad8d3f21)
(k 7 11 0x542fb06dba0c97d8ae19313ff9701b5a17dee82b67ce4cbac2fb99310f01b1986a2b7e5f60c989095a134e2094f30f697d88a1fb9a8093ed574b8883635038ad1fb9ff8ad2eb7f3432b411454641b57112101b5a9a07de0e7fa0996c465e3403dc240365d626127ee86569fcc1e9a97dd3f)))
(k 7 13 0xd00e3a06e22a67e2b1a0860f2fb236b40c0d1d902a605ea5e426622fa0110465c5f6103330223fcb85ec2062afa1343a2601c1ed308197a8a7e0ae82b52901dbc7456342ff9021e22e308d3f131bdd04d03c744c450070f701d7f41f7a9a0398403afab68076101c6a521e3a2b1a1f9021fbad6960a80ff9f8181f0246dd04f6d1d4080381073191)))
(br 158
(br 148
(br 119
(k 6 9 0x2ac3da0fc1a2208bb897570fd0c3dc3b8880f98894a58967e1954d320b56260ee558f987f86bab290d23)
(br 161
(k 5 9 0x3603c56a6ee14ca23f0fab0966b3ba18a64b191f83863c106bc4e17f91b1f3ab4b0f23)
(k 8 13 0xaddc1303409cfafea5cbc403068139705e500b3da510f1b03c0fba581b8d0513ab04b0d131f417886898110d271b0261ab603c17887ab89c0452c3c4c6c12c344c3def4bc052af7c77046ac8ccb0456c110462c0863e622caa632c7fe854323ac9285e51964e0a47cd943d2c39f2828d82f290574129b10bc4b0bc7dca49737c30f72152e31c7dc0fb948771f7cb4d4b8280dcb87809e7162f957291f30d4bab133f)))
(br 160
(k 7 12 0x2acab8103ed1b730ff7dc2a61e0fc0f1ff3b2042864cdf2f91dc087a581e079f81f7a15e80e040fbad8082ed84bbb86d4a01051f40fb8295877a5e10f1ed0c606c1ee961e07fe52b1b016ad36f4728180a1e7e16c6b0f71f46c0c12ca47cc35d581f30a4ffd2c0ff31622969e6363ee027ac58d8fba5be87d28960256c1411530113)
(br 172
(br 132
(k 7 11 0x3706f1a56360de34ff35607bb942a975a18638fbb588d4187c9875213569707bc20f28d877cb03eeee1b29ab4d3f1dc07b8f7848ab372ac7dc55c68dee37e4d5b0116c091b0d65bab07b986361fe0e19ed1b0f14cbf4532f51ac4bab1365d62ed1b3f29027219cb2e524bb9584b1091b55a5)
(k 7 10 0x15a0497d8564baabb88d7d0afcaaa362a87d086fae35a5697dad8080ff06d55dc0f29bed2873494081e20d0c83ab2ac6fd5ab906369a7e3287bc1f75b01ad06c3b8ca369a408056dc40c8f7832431b0955db))
(k 7 14 0x1562ac8d4c665e9567e810f6956460d3ab4dbd09a360f7559f81fe2acfc1759f87821e9a98ae1a559f81ee6f9f8343c7cc4337c3d3d4a4218daad289a5835468fa1201a362c019f8ca55012ef1c6fa3da0b10f2fbd007f977975d583e94a53300a6943c7ccbbcc60d81853ef89aa51f31b37c3de34fc12486bfee51100d0f1f701e1a3e6068ad243dc07cc537d8b11ab01134b5b))))
(br 146
(br 190
(br 70
(k 7 11 0x2603c9227a28104c1b8787fc612f16b150310209afc803e46944dfcab1ff6b01dca033566e1ac3756070f8101ee1b4a03ddbddca4d9330a22c0878ee89882f103188070f5f094039780e061f4a03894351fe49e6e5ab0f8151)
(k 8 13 0x7688d41d01ef4a1d6b1340902205fcc0ebf878c25e2d62a0604f6d1d0da274a816b00f078104dca6d2043c7744c40701e0f4a13c0a88309f78a83a815298822c4d3d502038a57f0f074bc4540c2466604038db160369eb163fd7dc8898be94c5ac0e9380f7a5134085743728bcc4e0786f33021bb94136d10b3242a06743c746d03dd3d4ab0e83dc3694c74401c9409cbc6c3e9401c0c5401cbc9c68b592e3756350f81510ff))
(br 102
(k 7 11 0x1f82b02060540c4cc0a94c54c0fc55ac3145102d6455f30e149074ff454fbc084a40d3bc0e80898381ea36d286d228fb9f807a507fcfc940386d07254504f33fd4ea987c080e07c894c29878e82454e643694c744019f8135c514fc1b8fe2c011a88a069abf6760ac811ff710546d2043cbf43f1ff290703c2287c08fc1aa682f32907015351)
(k 7 11 0x4c98a9893a51f81f02369887e07818083829c0a94c744298d81e00cfc0ff81c0804541d44074080410cfc328392898533f90198e88531b0031b4ef03cbc1d4418a989313d4c546202a53357109808388131d10a63600fe1713507513ef4d)))
(br 162
(br 110
(k 7 11 0x102234543f42f2100ceda9c090229afc80f132ef10c42de1080ff5e9784302bf6e201e8fd132f09079112eae19064650f0fd154576521154970781c4c25211d05f63ee38838860643d346597090106e0ca7a980e25b287e8ca03aa90c0828060c9b8449ba189801466ad340c8481b88848c608affcb83fe1e5e277a1c41c0707dd7e4737f2fa84807370fd0151)
(br 102
(k 7 13 0x6dd17124420c6dc41604018881e0787e46cda550506f4418c969402a21b4146dd1004319281ef334aa2de03ee432f79555346dd106e02a2e21fa688c74a154de042b344747d810ac058103ee0ad11d711912c0292b887909a62ef0881b811081e445e83d4acae0a2b8bbc03c7dea71d62d5b4a63eee24f6a94911d11d1df)
(br 190
(br 98
(k 7 10 0x3ee97468da0bc3c7dc9134eac451ad601fbf160997785de09cb8fb837df09826815e878881ef1ba246827c68988ddf0f6b0da09cb8fb9ca09b69be1f1ba29da1be3289cbe8804f440b569f61147e4d31304f465c7dc3702b94df0f8d4d)
(k 7 10 0x904f4f51337f446c99245a60914f58b6989977d2b58056b1acbbc37b0e4c05688dcb80a03c3f402d49087dc137f9bd094d00f0fd0706b1f7a51300201c4e95440fb90c1e5fa21fe11a074a010bec1bd19705de128d2340a3ee1e028bbd2e03f5fe4058109ab4d0f7))
(k 7 12 0x1ac0380e5ea203f4bf443dc0d32f51307051d0152e18c143c3949f2376304a431a0a3a01d2f51305ab0a6299fc80c74a20d61b0eb03d3e6fab8a7023280c9d581565f9556328787e855252134dca2643dccb564c932ca0f70f131d051f74d))))
(br 190
(k 7 13 0x360504d7f1b510940226da50e8292805f40501405443f4050dc121281bdf0f8106a9a5b0151db0114517d9282a25116223797780be80ff1779840eb08283814ad43fc741be429610ff1d116bd308b1b07d1b5f4fb06e5ca46f7090920a09525321f4a03fcc588ada7da5c05444c01b3bd28fc9b4947d07ddceca07b6c08280fc7e4a69abe11d321)
(k 8 12 0x36df41452cf6a5f44050ffabf6ad14b5a09bf5c5a88a26f145c451136fe8bb803ef2e0f1a0bec4cfa021948604140101c37a70089a88f782997a83a7f020cb0d2505df963a1bf2c1bc3dcbd62c044c054943f5b60afa01ca62a298a7b617ce2c4c042287e8540fdad26400e5824bec65d2874023ee260b1a12a95028d14c3f212377c1fc685f64a260ba268804d19700694098d803b609b6c7cc0109b6ef54c0100401a5132076c141333515b))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0xa0000300004080000000000000000000000000, 0x2042412013490410000000000000000000000000) :=
  (br 113
(br 137
(k 8 12 0x1505906a28a49851312f514f6cdc609440d346b05403b2b057c2c3105ed96206c0c22be0cc5eabfa19c9a7a89785b065fd4c2dbf89b47ba9ed8fe17ac7bd3862a9ed97b9807033e83eea2660381883e080a0f98e509bbc553db14e1897697a831d73bbf80463dffccca726a26e02004330cdbcc4241151c56341cd7e40419979880f458d5109e311362343fe3ddcc054f6c7c2543e020543dd150c01406540351373f)
(br 135
(br 122
(k 6 11 0x34cb3014d0f804d3d68d86f388283f1a408d800effe029b8ca68081ee3e562341ee3e12a606ca7875db86a743997ca48b3b715878070b0f83ed67343c1)
(br 102
(k 5 8 0x16f8202f04bc1c2b2ab05376410c141f827e0aa866e7300ad6072b81)
(br 152
(k 7 10 0x3f1416be06d6f644f959ce042da4808494f588dc53078dc538da2875982e6079820d9f2b0717e83371035a360121d68aaa0de5c312107a98c86e0d002816f1590201f38a6e0212a600865541b8587c1f6b03e072f73c143)
(k 7 10 0x608fa0414731020a7ee7fa399bc2f09670ac608fb9ce81ee60959ce8c0ff546760b0935891d90de045301070a6dea30774629b3848f85615eb86e1b0e226af9b95d68b7316b86c0b65da766ee2aa158e6210ad0dbc07710ce8619c3ef66d79709530519))))
(br 141
(k 7 11 0x23876867e551961ee0fc2e3417cbc0ca20e6867f1a8e0e129540c8758aa860357ec8a12f4c51034d16e4a0c90d54bf64398f9ac4041cc45b166bf645070192bd34d20c06aaa98450eb0720c55530ec6458a9a18030d3983af8155512c953cbc0ae552c0caae281a1602fa2880594765374c9725e4418a58c525d91fb583fc10b063b203808222fd1bc7e48ebc74f512f77)
(br 138
(k 6 9 0xa97bea586377055c08a9288d2f99c64fc24141f9d83f0905094be810962a3fa980be846849fd5ad85e179287e25191f)
(k 8 12 0x1ee13c3fc312fe97aac42d88aa978258f8e61e1f87bc691a1440c3ddf40245e3ea2408198838fa01df40c031b049838a81803055100df43dc2a89d43399f8a8398d8e20884d39f87c163403ae4c1c0ce4f643ea203805077100b021f095531190bcd6359888b2f1029de01ee07165f82a2ee1825f3f7388c994ee188625e0184a0a24c4a620df06ad2e05acab5b045ae771837e65190b21)))))
(br 122
(br 99
(k 7 12 0x144b628c07febadc6916ea06fcb8b753f71f36426651c4ee3ea04d462cb60211105b3026be51d7145c41c008857cea2d81b21070581004260115313518b2d882599c4ec38b383ae4c1cfc0c49daa260ed8a21fb1a00fac5e0e5abba8fcb819622e27e0a5b4a824e8d2c4987599cfc1c4c134c81ea2098370519a880846a8d18996efc11f1f5a7)
(br 85
(br 70
(k 7 13 0x9de9fe828bd054f38d01bde82a4878d3c50066f797744d2a0b8e1983870654277a0a1f3100b1a0298801188290a54254ee65d90513252f46e416f81d6098261efbf8e01f14216e882212a69ceb2a0a1f4f33f0c431190a69e6021d40401311f500477c50773b1de2d27640500b64c44d4413004b782ca829de8489a7d83053eefc1427dc589bb895090a30f75113d74b)
(br 63
(k 7 9 0x1160c9fbfa828608882b58389f92c14d64237ccb4f051960903ae2d3ccb1f43ba78e5c5dfa8825875b7d9c37d24148b6ba58083898924b0c544289880f518d1f01e37510103cdf013f1f5)
(k 7 11 0x750eaae0c83dc247d495096d642628ea0a33258751d47d435d2e8c4d462cd704c94d707d5d544960e02468eaae3a87e8fdf82a6f90415e9111043c085ac1412320cf5c09a8c5826510267151d70701013ae751f06477025d7a40eb0076701254429e7d26e0dd9c3a9f6804108a944dd3cc084146d2d04e9df3f97)))
(br 162
(k 7 11 0x195bc329a03f4641b8100fd0f76f36c1fa323e1205b6491258a60b020123269815bd3ec09d704b53dbb31f6b0e305014665c0dfdb536082c0b5851177a98386743eb6e30dbec66f415341f511ade6d848c9a66d87bacdac7ea40b02edc51a334dac0444d446b4dd90ea0de974626a202012cac1b70d86510f0415ae042bcc804e0946643f40f71b2dea6c1db1f8b)
(k 6 9 0x1b1837e432b022dfcf958011343c300a210af6d0c3eade608dd1f5a70c1134d5909a517f1fa9db83e056022600ca9281ee69ec87c60d38df671957c5bc076c0da18c1b7a73f57))))
(br 111
(br 64
(br 97
(k 8 13 0x4c95261ba08936b4f701d682198de4c4a5d6db18aa202d2c0eb0512ad60712ad607af72f334c09a3a8842163fe1dc9ee2eb5103dd8a17b34e7e36dbc07411bd462083df80d028cc7f4dbd9a70103ac099286809e63b23fe4a01ee9da5dae9933301d611c7ef0c1d05341f87583407e9299831508a8dc02a7996990d69e961fa3f601c7ef0c1887c88f420ff4cd362a78f6875a08e84a1b33262822083f5b61a0c43f46cccca998990fd1d6542eddb731f)
(br 137
(k 7 11 0x7f2c8f861ade40f8d80eb2f90db7fb31792fc31458661a3807fbc83a0b322387454c53d0495639b662288ff420e3b21f2620bd4c71c3acde0ff0d0c7f1fcbf4e24a8368ebe826e364311ff2f29c5397aafe8370ebdbb70d7091f7f73)
(br 132
(k 7 10 0x9882787fa3fc4fe1bd8f2565e06296fa054bf4c2dd274c9324d2df4041f1400838063319d24decfdba6828430bcae8c0f7470b7010709e011125ddcbf142de7dfec860ff73ea34dbd09b464f9bc867fb2fd905f1da00f477e564d013151)
(br 102
(k 6 9 0x36737f09afede17a3770f48a85f2384bcda626828abf847070149e22f88e9bd47828a99cfc99b6e136dcc255cc45c2749522ed7f493a41d61e5f24a88ea20b29c370eb079fb7)
(k 8 14 0x3fa497c8062a01814155eba905bb586e16925f25baa67c0f6a58a87c80084e28311d0085862db1f4f904b2f1ed510092fecc7c6c2b6f07b4d60f8de1a180249b9843bf39ed8e642498f6805210a95f71034702eb675a587f1fdcb6d96e20bfa497c81b1fb87b42b4903da9e6e9857189aa73ff0dbcf81b7f0e2061b87e87b64c3c7f2070d0cc4731fd26498783dc7f096e98fb9301311082b931ed0065f1b471507)))))
(br 85
(br 82
(k 7 11 0x2f05e2bd2398785641104fac1b878567f15e90106233e930d04647506402810529c2fe907fe9371929c3202a480b842c84b73a67c0aa6958f68052357ec3e1046cef032e1bc3dce29a5ba7e9cb71d2673e5e8e3f93c47fe11c4ac7e2dd444b8292c0f751310d3d70fd16e5d74e476cb8650fd5ba6e28096e39c896e9fc52f13)
(br 154
(k 5 8 0x254254242a14c24c4cc04a3f08c813532132a667357)
(k 8 11 0x40809d3975a0424416b0260b0915dacbbc70a58ae5de15d9c56e16b0e6e11ed098ae8e7097ca8a98cb4729dac8104e9c24a720413a70904fba95bb95d34bbc40a38959753b592a3f408274e121fc641941026ee561fc678535bdc1481205bdc95409034e0672eb3119099784819810ce325ed609818a59446f0281bb8a89e2bf3a67c1065db960afe2789d33e2541462fedee322c94c254253c07ba38285ba79768986f74cf8ade85f0957df7e532ed20895cb4f1d9574d33)))
(br 99
(k 7 11 0x132385f38b2e1fd4c02808fad3875d72dc7d465c6841cb75571f2dc3dab32186f5ba582f535116e3a0a26075fc0eb075fedc7d46de28fd4e14e5d60dbd8758fab8480fd7c65c08f42109ba097cd3875809acd043f5bc091312f92f00f377ab76cbe75cdb0e8266d8787d4bc243ac5fda7b707)
(br 134
(br 82
(k 7 11 0x6251026a29e60904c42be0bcc42c0fc4d440a0985e17cb85e12623ee0fbb943632d443dd7c1518832158da88326f6182c691a00c54845b97988b34d5396e5e1ee173e21c25f21d7f1043ea1b104bc33860ff3fc21567c36dea40dd7e42326f00dc3acbcbe5070c41575f1)
(k 7 10 0x4b829f87703810028c95f2e34ea3e5b86582db89813082625ea21e5bdc7f1fcbd438b7bbce58286f8d1325e623e3207e3396ae9a062111f1b0360ff0d3d041b371f50339f17db8744c4c998794d0507f2a2f4163499311f1907e6e189980f5075bfa8bd2f8828195f11f1f5415709))
(br 141
(k 7 12 0xfc3f21f30d65d62a01d6576b414f708e10f905e822b5b95c570b090ae822b6b2ef15c0a815770ca88bbde4ac19e1530a256b72b8547505e32a21795c242ba09b24ad6625b817bb25da9a26a7ddba8899982a09a4b7e5617f5350c5fd17c85f2be207d53c2b528202f9a10eb0fd7c5055ca701fc21d6a9b707)
(br 43
(k 7 10 0x1f7140d279943ead607d424d65de6d9325de5107d45da9913f6dad4c0fa8e82b190faa05ac1d03eb6e1d0dea627bc8cb7b82b6f0643eb6edf69a0a0a612861053d2a3203a0a15411f51f36c416b8e93e7f6f05efa250fe3a261f50343f41f5dbc300113e1055219f0db707)
(k 7 11 0x412f1a63a099784808a787d416120fab597782fdb34cbbc0dd344d444b3657f53240edb5a98a213c3f4178085f8a2612108192f0fd6b330bc0ca79b4dac0cccb6c2647e53c3f43ea123e10e7c9f075ab85e1043ac860ff37408db0eb1d10c821fb862778241d137f07)))))))
(br 125
(br 141
(k 8 13 0x6e341797da88010057c015113026b631805476774751442f457707e3b80a88a88d4b838268bcbc42fb7710be5d44a729c643606904bc244c01971d3bd4d3842a0186978ea258480bee28ea0074d75d97718c8fd907df2e7e3b8e8a98a235376402fa16071434f1df64bc4b01058023304e5c032ff6e25f6e2ba342d340109e5e1d15c419d8c80e28021d0b0916f8a46cb83b19a30cdd24108a0991107153cbc22f944d0b1345ea2e226cbec8030b1d0731)
(br 76
(k 7 10 0x6419010bdd217d98040109f323e326203f668301cbc0fbc8ec1fa91931db0af8e298040b2606cbc57c72f4330106c83a7e50bedc1b07f802832f278a72adca345a4c934f2f14c1d8ce28320a021d3113044360fc3f1a3204f05191ec1e345406979d51afa00a360e5709705811142a991f19310fc3a05d61bf298e280e31512f1347)
(k 8 11 0x134d04c1c136385e0305ea226631615c0400b842c8427260035a28e2898050576e92260774d17a289e2e38010b0ee190fc1d24845ba88a21783e289c9817db89821770b02c0087e8840e87e9964232042323a260a9a0862410a98d90ebbf0bede2c13014864c1cc40c72c641604f140ca698a887d028c8a226b6178131ff8906c8d0988d4dd940c4d48a20504e2c9de2f93074771)))
(br 114
(br 141
(br 98
(k 5 7 0x234c40aa59f56c34d1aaed60454b138d09c50ee2a2352c03ad0cc96be1f9570b)
(br 84
(k 7 11 0x3743744d6d2c7d06dac37e8673e261212d4c7d150be963f1307c507e2a0063ea238a83b28582262c7fccb534314c3b4d2d843cb037124f9f8b130766f8b7717edc24531462498a9b2dfb1e278452f96c93cc4d92788ebe2a967703fe90aa2b8415339f0751)
(k 8 12 0x3e82c05c58ca0f32082aed646a8c8d45074b1d42a34f2df425a0ab8b62581f971626a20638a0339f07652b85818130496ed6621885a58134b1141f8a20adc2b709043cc4079d8060e16a269a347d5b0264a46a5e280ff83b28be1f9570b1a686b70780f138b08a2658ab9dcec8d04f254b030716e2615edc5b8995cbc40ccd47653409c6886a2145141a162791451058a21e2f8aab87d45113a704c2bc68588206c3ac771ff4551973f)))
(br 134
(k 8 12 0x27962b85ea3162b8ca0a0ca8a68a2105fe0425d9505669a026a2825e0e0260e31c508d4d430ca6589a6db8280bdce1503076506f1a00d37643aae1609adc1601e34260180f1a134dd9408778b097158d058397a8b782604d341403b285813073280a03c683ed22d37644f2c09a69628b498397a8b88816db1a3404b138d0f3f17a9e68d18a68ae3a0a0382f650a8c88d3f11a3ea3aae161bed5c53130265302d39fa040be0edd68b132f5109)
(br 85
(k 8 12 0x138a2b82414191d402a984ab8f8312f0f80bca0f1b2ca1602a9e01070c4a615050c431650b030120add0047cfc059798620a3589a01658d1ae8a03e404058087cbac468fa2d380287c808314f91f4d082ae3a12963ea3883fcdf493ea9c45b8a68e25e1f9340ff5b979a63103c762ef0ff0cd5c74241f70fe9c1d092546f9df957f41e0adc6dd34144f00801c51be93b22f4038a32c5e3ba6c5ecbfe9788822b0f0129a2fb75113)
(br 162
(br 64
(k 7 10 0xae16063a8ee02dbc1cbd442f3b81221b780bad1bd4f0c1c0902c0c0aafb603a0600e5c1c138a0e828a64b2b4ae21a9cc8f8375700401b39bb2858fa8120512e0f26de92e2587ec94611015113)
(k 7 11 0x51a5c51028786f9d8cc0c0a169a0a62602050142c0fd0747d47c2469a58d34fb1f014064b1f501434dfc6c5f5571fdb6b0651f54d05e63f90d443f42605ed83826328582bdb0fab58bf6d8d8975887eb6d94bd008983b788d07051075ff970043e44b3a18ca17be0a6022607d43e44087c8bd674008987d5052c0e899280b19db09a9))
(k 7 11 0x1ace921d1f01fdb00a483fc3b2a4abb892371f5096b6056e86ea226024de1d1f00a3602abbe857c50f9967ddd1f507f49196860aec4bc41fb2a21971f69ee17afd8af744c07f535f1436f075466f5795c7)))))
(br 132
(k 7 11 0x18867428313e5e1d99000ca87f917865e053452f9b70fd65f21e3a960075cc97cdb8e8b700874c4195b8751c38ca824ee1d934d0500262188623a01050e262469782a8d188e817a2d2df462038a0e39806a5c6a3ad847c50136e620e28f965b0c5376404b930fbd16f269f8a6283d1cbc08e381f6e0fb81f6f8a07dc1c4d09310151)
(k 8 14 0x12028fc8094b159500b4b15288f68816b0f8423f2024e603c251c3da96016549454096225e3daa2860112f511f42f43ae4c2c543a8185bb2afd8b79f4519537643a0ea069a02623da00dbfb7818a8e20dcf8a396628e0e04b4d5a007112f1ed5104326086043f240b29451c14990484be5b58246c0165004d90fa3a89888e30c7b47f474109d6de1f48e121d6258120f6c7dbee1c98c3930ec7b49454640583fc54361d5b2012dc53792f1ed5177)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x822000300000008000000000000000000000000, 0xc0808808880080000000000000000000000000) :=
  (br 167
(br 121
(br 174
(k 7 9 0x358d6b13f51ac47053d07ea0fd44714fc465014d65fe46086938a0e87a8f9a8051987991c8f03d40fb0f3110a57c7c03a0aea1ea0e86a5fed63283fc1f65880f1c3cc8c4c4701e66f538087ea2e1d2377)
(br 168
(k 7 11 0x1eb04c09aedd835510ff110238a1e8f581177511700f17503c4f5bc0f3b11d4379ad1ae8f82eb8b07e43aa883cd3d72c47d881eaee3a11f3eeaba0d71404946ffa5107ac7f87780f573e39758ad248c2e87890c1ea6281a8f05089fe81e8fe565bc28b283cec41fdd8fe5757c8f3f83d6355fb17584219bb43ec2cf281ea9e7d60a5769c3bc574600e3c052fb6280f38f113347)
(k 7 11 0x2291817dafa3a88b10f1218f83f117f91944166c4babe2193a1ea221bfc3d4871e3e9d603d47cd407d8788160587d7c1fc54301f67f5fd3c87a868ee0bec7fb1e0153ec7fabe8e05ffce7616958852d03cc2ff650b4ae3ccc2c170a22f662e83a17772d09c446b2ff29c6b01eb3e1e65fe16d24fc45b0ca96d60f31d132303)))
(br 171
(k 8 13 0x1ea79581e6723fa2d89c35a58f88d67a521bc3ec561d8fe85e20d67a773a521ed3bc81f62b0173a07d3cec1ea7959481ec7a98a4b2f14f0ee5d9f9da7570b4dea07c05af87dce8008f4147e71f9c3c41c93d7c154447bcbb8a6380fb4f74f6ff4289e27ab85d2dc513c3f207dae3d7c8f00f8abc88892c2d9dd74211f1c54f6ff07a2b85d6734e9f0b1f26282ee2a787b7aa1802f9d6c1ef570161f63eb0e6243cf3c771dc7ac6a3e21f5a24c7b12246f1316cd42ff57295d0f5)
(br 201
(br 79
(k 7 10 0xd5be243c9bcfd46f538df12aa3de02d6c14ad964593eb02ccc1cf48733f121e79e0e85c0035a1f173f50ed6cd42243fc24799307d6c4d7412c1f590ff208085d1f1087f14bf895a1cac87f80e382e0b691f1)
(br 67
(k 7 11 0x3d14954ba07bcfd47a44ac4661fb02ca47c42e9fa8ba3e22e9ebcaf81f09ae81e0bb48f882e0fae9eb598e32f1e3b4088b8ba469ee2c97ec0f7888ba469ee098f4c75398e523e25d71f20445ccd441a45c3d63de348f88f40661ff3eb1c708c3d17035d45)
(br 187
(k 7 10 0x7f178d383e23d1fd0bc434bd8bc69c34848f47f47ec3d6f03cc460bfc4c7aba0d27b761ea7d3dbe4c15bb9644f16f003895d0f4aa5d6f31d667c08a3834a395978d381753964fb402ab4b38e69090d23e3260be9606693d1fd79)
(k 7 11 0x29fa40f52da41c856a23f62e9487839538ba17293d033b01a45cba3652762383d172c949598e271e83d295da7790d27a07a062ea202cd27ad61a417f9fc723fa0baf9d3a52067a1e62383d67a01e67b3eba6f9306905879e789c0ba4e7c05ad94ae851164071c0b691f17933))))
(br 81
(k 8 11 0x39f1c0fd8221e21e6b20f4769231845663e46f51643d48a5da2c9c80b81a7b1c0f1219fc456bf7bd85da393da298e10c019f5d2312256cfae88a787d8465d1e81e2563b496ff01ea62bdac803cc7cc05651ee00f10f301592d8f902caee2808912e91818171ef1bd48a69804cc16405fc43313f73d66520bcf87aae88a797882dcf9985b0739cf43c40844d6c7a0bb3e662b791da29ce169985d379ada447a8a1f6638c76f50478fce1e20f55c563b4549bb)
(br 71
(br 221
(k 7 11 0x1607dbc87a0028e1eba018581e3d6760798030f33d00f3119d2cbc83d2d57330421e95d74b49d7ef0ccb30a07808b7ab9ced24089996dd87880bb483d6023e2358ae3d67a03d653a2ba145fe5a0f8023d603eae1fe0fb588a7aea181693c443cc0bfcb5a41eb07f808f881988a7863590453dec0887dce85b3517c4c2ff572d5d0f5)
(br 231
(k 6 10 0x42be5f61ec703ecae1fd01f6233a6608cd3220fe8009798f8d8889240447c47ad60f30fe4449743cc45e40b03ec455e74fc2703c5d119d0f1)
(k 8 11 0xb5884458f3a4803e2227e76f60ecfc3c1118a0203033011f1117b01f12bae8887a1a794e3307c43d417f87a83d1f9578f5588575d02ea208a3c41fe022f8ba02463e20147acf50f1c198184f02ccc0c223f203f22eb5f030f4fe43c9980f35d0f89d88bd80f5035381fbdb48275d0f6167a0676922780789daff38461e95e9c08dad7c175b47c44ecfc3c2457ec8c5d1747d61ea331139c1e0f5fc3d797b5fc79d)))
(k 8 12 0x8d3c3c852d0ec5907878f38004453c62b182e14b4cc590c6b2f6010e299c2846066221fe3f95d4f9f07c4acb43d44337e9fc3d3f9d83d034f0ecbfc2b807997f85d7d4174f9211105c46d3761580bbbb482e43761597f96a2807e228afef6bf10cc3f90aa3de07e7d7444fe74117385d07a8cc453ce70babe1767d4e869e1e033011f37ef0770f5114f02fa808f9b1bd89f4307ad0a1e21eb205d23034f04f9211101f3ad1769bb452f179))))))
(br 175
(br 121
(br 117
(k 7 12 0x2c4a729013a7297939d3a39e747e4af96280453a3f23fa3eb0225fa6ece8fdafbb58044147e4bf4dd9d797b3b01e292078bd87b294f314092f31ec09bdb7e83e2132f96ba705fa27cebd999ce9d1bb3a4f1f939c1e271b144eb4a9c018fc8feb5afb808828fc9bae71f58dd1f91fb9d07883a1b1fd797b3b7f)
(k 7 11 0x1951c00ae9d45fe463281e6d201e6f6d20798091846d3457701e70a5c97c0a5a4be5ac2ff0f39d274be6b3f938c499f587987f075734e0eda4a4be5ad2469453d1e4236b0dda0f80e74ec6b2f94905fe1ea03e1f6fe930f307de40071d4efe63c9a4cf80fb23002be8e08dae146b490ef00f308a398e63a7a865697b03eef606460ad34513))
(br 171
(br 177
(k 7 14 0xaf1ee08cbae740b8db1fe4ce8cef381e9bfcbe3f611ab85f60bb6f3ce9d8ae7973af4230469fe5d60daf3ce01f13eb294ff57d19d89052d67907bc52ae0234f757430472e1147d80f895f150d3a4ff18a86ffe5d652218fec482fb6b0bf3a9fe07c6749d4ff5701f16ff37ec7aa779c03d6d73adfe1ad0d3fc9de71fd3b02f99aae8f5ac21ae85ed5d0f8bbe28111f10f88d1f12357a74f)
(k 8 13 0x57003325d629e1674995e8113c8fc8238a07c455eb49c2e87581da6a076a7c8ae3ff83f1ea9ea350ae869f2ad4f0af4e0ed9d0ae1db7a31da4c71113c10a7de3d688e15d3c1a4be55f9e9c345a57c6de708d3cec569185ff9156b4e3ce8fc81ea2b829574f2c4390ba52af3bcf4f0a263685fe9fe07c474e9e08f1c1da851cf4e8911c4f3099e876ce822ad0f88d3e646398e2fd570f30ae3b04e0313ce16079a9c27afa445d9d139d81e78e8e10c5b575d231f905))
(br 91
(br 231
(k 7 11 0x29c3c0781e64607991555dc4487989cf8133707689292fd575d0239b8bf5755c09816af3e1e69d54fd49c1f902c0b2e816b43d68f52f43b49beb1fd03757e7d279c1f601e6723fa03eef4a4ecdd17a4e0f2907ce7e24bf45684c4757011bb1a0b69373d)
(k 8 13 0xa7230f0761eae2b914538fe48c3ddc1ec8af20f500918899f0f307cee00a3ab89ae831ca55d74154045c167ea4e6e99607f32a02dd5f171947ac01d60af6d22c83e649bd374f20f37b010b1640fb21566f4dd0f8d3d0460f066aa01e6021105237708c891987989811e2915dc268604901c70507cee02a38988d15a9e23ba1eaeba0051dba349babe2e3746c6eafb28f59ba6ecab192a5eeec69e855016e83f23cbdb1a34a7026557913c43c7579f17c3b57295d276ff))
(br 231
(br 61
(br 179
(k 5 8 0x273a19c280f67e241db3a02602670b3209eb46913bd)
(k 8 11 0x551f303c551e93bd8551f303227ad0228e0a3f37e22a8551ef13acc0f58f78f5df5413adc07db8fd955ec13d680ed1913828fc8fe80f7b5e8951304e220a3f2520781ef607de8b71f702ef65702f9d1e640fb459f2fd1bb1a6e878130f31547bc6b3d6914f3234a28427f3ce0f6dc271e87881e6ae19aa8dd8eb1121e6098f78f5a53e446974427f21769c3f9e7c19938f4272344c3b0f7ef1bb1a1d878551ef17b1a7ad29f205f74e1e10974fe79cfb41221fba220b779d))
(k 7 13 0x7a11a36393d2f90118f88be0e4f92fd09cdd2409c7c4348ba34f5ac3d0ed0721e1e73a004d208c3c3d692fb03b43d0bab6dfe5de35c779fca4f386e876de89246ce898220a271f93b1744e0fe6346b44878139d249b9e8788bd15a6b13028fc8463b08c3b524bf48502e97cd7cf39ce2ea7f9d83b524dc3757444460b09d61f101f74eba223f98d9d57))
(k 7 11 0x9206160a11898798ae0048c3ee2b88bb81e6263e203cddcae3b81101570507c1f14e017f235b08c3e1e60f8f889ae82f3358b8639fb8372e1dc0ba39da75d572707b690087b3b490b13e495007757c2b8085ae8470104f95f4907ee813e5ecec1da92162e1ba36f24a9baca1e60ed1eb3d)))))
(br 183
(br 172
(br 146
(k 7 11 0xb95b04411e50e8913f50798bdab602ee0037f0778e845032aaf6ad898dd06d1ceebdaaeba5c8bdaee2881953c78aabdaf2b65387c771dd757b55c9c7510cbfc1d05ed5107983d52405dc01314a2fe10c05e49c4301e613bd9f8a283f17b3c85b5d3a87a80f54922879a7581e61f8a2807475f0313c9)
(br 154
(k 7 10 0x1317b58c1759e89c278f0ae0f33d13cc8683617b44402da3ab3c0f7af84f1e02a2001090f3470a407cbfaa253ad6c4d742197f8690f3289e81f721a74012f687dc5ed5f47a4a75898566ed17d24038097a9fc2fd7927c9)
(k 7 12 0x2883d2f8444223c221da3d64e8879b48270798683d03d13ad5f510ae2202ba03cc0798997fa7a93a9e1e81eb2b481e626bea22118a0988a482203e29380e4815eb5dcf4a23271422023d68e07a1e61e8dc782ff00a880799ea489da4124f44ed23ee00f3493d13b4afe4828f2c7864afa887a1efad011eb05edade563dd)))
(br 132
(br 171
(k 7 14 0x8e0268b482f5bd4bd5a52c3497a9bbc3497a9381131846d25eadeb2217c0491951187cfe41097a81f907ccbd50cbd0bbaa5ed2f507a85ea525fa119b84a88e443e5eadeaae0babda2ba1cf97a1e22e87ab7785d1f07d7cf22eab93d68076c891811a7ac881af3c3cf457da45f193cf6247c882eb2f5111f9d)
(k 7 11 0x2f6b193a211f8e4b481fadfd253ad207ae81f10f83cda44b0faeaf91e17cd6c291f105ed5d1f0f30f01f5b325d43cda4440bda6e1e6d2c6a20dea17b55524443cc110ae2209c1f149116ff290275a4888faf680f54907c7ae85dad2b57c1b95c9cbb22461184686288420faebc938475f0bb4eb0f10f317c1f1115100ef4eb930f549c901))
(br 177
(br 160
(k 8 12 0x39c6e0ad177759ea86ed15ea8f68b3e5fa1e81e79e118bfc5dcf5717f9c9d17687886d9d274e45fe174ee3f633c8d5d3d0c0bef6022dfe9e598ad255cbf7541e3765204f0ff1b011b9233509edfe4905c45dd741dd5d741ec448c39173f527059dd633d5ed011bbf4a283d293768ad772b7384f770c8bb4e8af22e83759cb76af59aa292d05feba3f8e5dca7271fb4307a1dc4577741eae8f8046b4fd49ca73d175ed8f)
(k 6 10 0xc62f6a58bda9d27c8922d21ed7dce0f10f657e70788c51f309123574f4305f1255cbf7541e3765217de429f55e79c17e8fd83e21bbcafa1c78079ee9e8571f2b45791235d5ed01))
(br 117
(br 171
(k 6 9 0x7e462975a7455112f518a461f07ee403f51743d112cbda791755c7cbd44417a9b85b2f51102eb2f50fce29185d2f51f01ad)
(br 168
(k 8 14 0x14891115ed0f67fc508646f39208d5d1e144467214f2246aebda07eb62be05d7d44111f58b1179948e8bfaf8a21bfe4a48ae1e8dc07cdee7cbf45c572901f15f1716d442f5b7f8598c96657aa5fae712a7ea66045bfc5fae72329c7a0ce7d6d75e63c1f0094f92899639113f51702e5bb5133e1e4bd69c44fd48c570e82e4f905d4424092d8460eb07d2a2b91cf9fa88aeaf68090f88fc437588892dfa478a196ee22a210c7c1f5f08f14078dda9d45fc14dd93c43a779c9ad)
(k 6 10 0x6482ec9ad02b444fdc3cc78c8b87eeb9c9695100fd486b45f14c60289fa96c5eb5e63c43374fe4956e98c791c8bd6af68a77fc933)))
(k 7 13 0xad1f32b5245c45a41a22ec91f7691bc5ea8f07681d21e51f8b1998568bca82f81ee9983e1a07ad5c06abb7a8ae1babeca2f6abcfb778080ddcaf8ddad03c452bea22f9ba158ad2ffe75f5117374b22c8fb8695148c784ab7ac839e7d7b5bc1743372e92a0ba895c1fdbcdda29e717b43c43cf757c052451453d)))))
(br 207
(br 71
(br 177
(k 8 11 0x166ae03cc7ecaa573eb03cc0f303cf3c7ec2ff573b0f43b8b8f6243da717c79890ba474eae07dbacb6349e81b07dacf42e8f8d27b5d71de1183bcbb7b34d69d94e0bfe9d5c1647c47b66144f4bfc0f30351ab79e77abce0f883e21e62341a7646acc8d6b893d07c44e469ea141eaf846829e97dddf387885e21e817744aea29e761c93e25bfc570f47627c4b7f89e09ebfe3eae1adea1e84f1107c40b95d3dad7cec07c4ae9ea3122784f1fb3b027a88f8aac4c78570fb0d2fd43)
(k 8 12 0x6939c1a83c79da4dc0d1bd50c0587d80fb5f5989f0f1b917f86f3817fdea3d9206037ba2ed2667f2348dc15eb4ed121a4e199920cf3c468dbd6903cc21725a4ccdc01e6bf92d217c0792a201bafa8447c43cc7abf1a1f606bd10f30f88f5a4076f3a583c87d97e8ba1eb2201f642975aec885d0fb111f0d1311a1788eedd11e48187d85f6e82cc923034682ff0b138e78d3d64b49b873a241dad20b0f301de462ff0447d744e17e9a217f8587c0ed47e73d0d05))
(br 79
(k 7 12 0x1764b4866325a68a346f4cda46f01e71b921f61a21f65ea1a21f61a21f65ea3e22035f09e351f113d752c42a785ea1f60ed910d131143de03ce349f03cce4373c110b61f131d17fae88a353bac417f87d87e22ff3eb9fc905)
(k 7 11 0x430ed01e3e27604d75bc0263e2be13b5a18681147e4ecbfcee0468a0a0d08c3e1f626015149f241c9985fe8603b4e407e4151466b13bd504e663487dc3d371fc74aa8a0f43ec1e24685d14115a73c4e677621869d308c15140dc5c9cce3de4571a2d203b5a4140e40ff1dd169130f304c0a3de01da330b030cc431985b481da08796375eb0fb8d3d6f19)))
(br 95
(k 7 11 0x3cec6f06837899bb7a87880b6fe9d61e29347f49bc07dc680798e8765fe267769c945003ccef543ce937b2515dc1487983e1a10a02129307c7c41f5b5d21453808dd2417fb4a2e4898b6c927e7)
(k 8 12 0x108179f1cb480f885e2af7aba2288d2ac608b137a2158c8a66d25e8fe40896d69bbcc90bc5933e8a1f613d748615c7c407ced5d74a45707d83b67c046b47c4e4344c3f52a879245bda40e5e452760fb0f0462288a1f6330f36913cf01f607d9bc683d6630bdadde1f615abe573f9370105ed7b1b914ec1ba287d9ba1b9143cc1617336901e20fb693757b43d68d02c8788798087ee17b43eda5445c3cf43ca7f80b9e949d84517332719))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x800022000300080002000000000000000000000000, 0x40000008000088000000000000000000000000) :=
  (br 120
(br 116
(k 7 11 0x728687b072103d838e85803cbe0e3a16fa28c45445c05ba8113ed2ff4707e61fac88f616061445c048c2743ee440e56dd4cb10f22822e0205b9f7554a782ff290fb00b870eb0729ee7b9f890f00e96d3ac6a73121488274a7f81648a2c0b4ed172ff390fb0d1f)
(br 126
(k 8 12 0xaf056d65b2ce8cfb44434945ac35048bf424a4600fb9125351f016560a21248b3959280f85e58ce720580f86b3ad81fd07118495c3ba88611c3ad0421ed4cc1921b3d181f643c49c8438f84a469ee43832f6ce6d03e4a01c38851c43144fb467075838a14f703ad3c8cdcacfd41f11f42c110820e6747ec5b290b3f111b58fa4a2448c05e60696b60b7d8717c691f10b6f23d94b543369910fc46614852322d7b0b211d)
(k 8 12 0x1f496bc0fc43c4c643371ae7e2476b0b02f303d227da5b1f0cc2c742882d1d5f4603c5e8e02cb43eaf97a943a8380d784c38290fbd8340d0090cdc29818561a0901672016073a111d296b00b1d03025762bc0c0cb3a4bd815dca254c34061c63289b60206dec7b27d0a185f630086ea2124a4608e8c230f9585b0a6bfc341586806469da5fe19c014edaf01967159b91b281f3516c17461b6176a43a50f761)))
(br 134
(br 151
(br 177
(k 7 15 0x658cdad17e97dc7f61ca4a853fc7280c2f9ca18fb07781f5098a62a7fc89f683fe084a15f1ff4ff2ef9c2d342f883252fdebb7b17c50a27f57c59b3e2d6841d1749f098ff4f7314091ff4d398902f3eb0778095f1892d0250401de9376dda79192b)
(k 7 11 0x280b3a00a3a12ea07eb223e1d47eb22162e0b82ed0474241ed242c5c4462a7856a6e2998cb093145cacb4842d83d67198501789f7a7a980b3b499d02127790eb47d28ad8a27b0a5a05c2d3eb0f4fbc17acfec645ac70a0bed42d3eb0747a7de9ef6060424bc52d18a923fb033761fd8b615ed9c17219b34207f63e248bbdc89d88218aea5a7ee0fe879a148a0dc80621192b25))
(br 116
(k 7 12 0x2983c0206ca4bfc4496276a62267de4537603c752f303c7fe6c07ba81e5fe5e200b0f95a103e6c27878a3292ff2f13ff0845e1224a0a4ec3c5c425fe009621eeb77d22d54c5201d65e2178ffa985fe52fda03c4ad1b2cbfd4c07c3b6ff088d97f948fece8795a8b89e27ba67c72ea06b3e39e91497fa08016225fe525e233800ea87d9c87ec5342018290f1f9b2d)
(br 126
(k 8 12 0x1614a881af42125216d22980c2b0f19c53149dced88292f102da45d94924a60203a56521e6e0ea3eb607bdd4121614216f76216c7c36ed9222fa457cc961efa1783f67ea16d60f596c3f50786bb613e754c7c1ef284fd42d0c44632f8c63c8a4cc2d42475f6442f10fd4fcf14018e87bc0cbc9fa859093a4b0821f67f613de6ecb112222f24880c1235292f105b4b16a5b7b917d2447e6c004d52c79004ec3f53abd83ee443f551a125)
(k 8 11 0x5f690018e9dced88066e0765404af87b85f032f1100bd72778185fe21ed81efd26a0d9fa8251d3a4a602124d8023708f189b057b003424af2036ceb600c042880dca559405cd80409950029a09d3ec6b97721a8d212363a28ab40bfe76850c010917c06161ee524602c4f433702dac3d6907a178bd80f7299d051eec40c370a61f23add828081ba10ea3a12e84042401910ea3a0f73d251eb))))
(br 155
(br 171
(k 7 11 0xa472174a4bfc0fbe44972a01f7223f3a1e17f807ce0130e7d6e78513a52b10bfd743ecfec14ac4ffc19e14143b5de79b055430facaf541f04b01950f822479608655b48907c1f0f3b08c3f6abb3e096032a02eb1f942e29f782ff854b230363a1f587b8f82ff216981ee021f1f1294f)
(k 7 12 0x929b125367fe27a6c1eb439ff878d24502369670879101349da4895a11750e928912a3a8faea787dd8448ce1cfec339b0024d9ff8087559ca50e5693764d878c88603c3c444978cfbc8030b2547ac0323290059da48183e1c2102ff0b9500e9da4c3a6c8c0c491268c4923691363e1eb4387bf6842bb07ac465208dbfcdd68919cd8060f87199d))
(br 176
(br 71
(br 105
(k 7 12 0x5eb2ecbf4dba12866c7f607c7f65e205d09681b5d0844b1da08c966c08884b492284fdade2084ba36be21e9fe36e842d5f705fa329b0a3425a3fb6706d7c5ecec4db684a921425ada0ba4bd86e10a4a7f850b69685a12886ed257dc211840a38d84852430919baf89582336928d70bd181f2d1b5d0fb2ec5d9b33)
(k 7 12 0x25424c391808950b8c8351704f0f2b7221ebd2a367a0fc5ac6a2b02ed02ebef7657ae4e119a4236d90faf2a210428b0d3aed67e2b3171902bd7af1183723693942d670fc80bae3d93b6e54422d8bdc81e03e2cfde395d9ff81e1187eec9b168229bbb677b07d81e205331b1d))
(br 57
(k 7 12 0x5a1f903567e94901a19678ed0640fa59b0332e5db10b44396b68069f885e8479853714cbb16c3a487513848879b790b40f91b74a5e336da19d429b1fb493ff2b10e5a21cb50c0bcd8c832228a5490d5fb6842eb75a866fa412cdbc8004bf401a149bb52c39d90e4dbc8253ccd85b0eda508412fd16c3a495bd88a0b70b0e5a03a1606699b33)
(br 78
(k 8 11 0x250f104ace3208822256d1ed27545880f19896f1530e41c878c48ce6d1b9580de8c3c442da946873f12de2338e4390fb19c674ff368dcaf5434210ea9bb50c872195ed9ced241f4ab6842abd20350c4238cace3219c87bdb0697684225676d07e6421ecfec239b251d2a90a0834256bee214ad3fc666ef21288c0c9fd80892308784207d09ff8fde0bf401a149bb08695ecec5092ada17de14dc341b93fd9c7f4320e8842375412b0f7763906c4206f43aa9f0d858900f92d013387)
(k 7 13 0x654210dd785b1d06c750d8e84918361386d95d70dc38078c4823694ad0eb83e952f13f124f9d8d86d183a1b2195e0d8f78495e02ca9e8f58211f10f83de4b955d0862255079112b370795103ecf63e22ba0668c28c7f4327fe08fa5ecec569207b0f15b2501a427e63a2e075015d308f81ba306c7acc35e0569ee67490bfcdc3a465788c5b330f4115b1f0dc0d213f31735))))
(br 92
(br 211
(k 7 12 0xa23e208417da7b882720a444947ac047b0080fb0780a581eb4525a45a4910f596c45f45c01022290d611a4a27480faa3086ca4947ac17c3ec940e92808129a422bf2bea2097884a5afa2e044142095a24061ebc2d90c941497f895444eaf8140503ec9b24bdaf92b4882db1b29ee39870fedb237250123)
(br 197
(k 7 10 0x2f73d211a09482543f482ffdb0ffc4a62ddf4948118b97fa1c6bf481de246e7a6ec0447c5c5d97e806bd6465fe52f6ce0f6523d97e80f87794a7bf690e3788874f0ef17f949680267d3e1d041704a469b29cf817b924584a416d6a461fa4ec5302e5fe5203b5e1f872d05c048fd82e099f87412b)
(br 190
(k 7 13 0x9e82db04a6e0f9d36c03e5a9ea0496c445c171eb2901f4f503dc445c47d25e20da3e0881e9ea0e8456df45c4f5239b3a42788eda995e0a4b45b411d07bc3805af09f0a07d93cfcc03dc0d6c948c4891886671743ec56b61e96c00aea1c3c4892dc85d16c44bfc110f7434f51f0d)
(k 7 9 0x3a0f71743d63e2004241486a1d8421a7a81b91051ebaf009c521244223e3e8023e109f42403ac3fe44441ba090e5b5ebe203deb4af3d07c211d579f98af013e84a7a8b801d75c8008f8682ede68634848052e8f82e65879100ab10d3f323))))
(br 78
(br 197
(br 83
(k 6 11 0x3394c01d17eea8c87f6ec230b82e5fa5fece07a2e5febe2522789e0bf59eec7f405cbf59c6405eec9ebe2394187)
(k 8 13 0x1ee5236ca47ac298f852a22e0dcbb530100287c949183d291eb690030e45087420b112b536004bf4dfb0e431770e3204a2e232ff2991019230f5f48a5a5ed9c190a319bb03e754c2304a46ce294259f17cb0968c73d20583a1e8d87a4e3d609674096ec64375f7270946c8c1457c50a8b68fc43c5ca405023762d0f6021f5a17c3c2c28404b40fd69840b4d0f0b120d0802f3de127fa025fb760ed2bd85a214f91873b))
(k 8 12 0x59d053294f13c3e45bb6508feca643968082d20b09369d230247a0b1eb6921c0b17f80ba15f9fd01f0741f616be2f521e36803ab609054f5a1230252202b4c69a7a8fc83a0f75f3d1eb16cdb0e4a0a4ec0dc7be7e244fc48b1a10fb2740fb1f3af72ed03ec256eb03e3d4438781eb1f30fb4ff3903f5a3c82d2f106e5abee2687ad3fcfac457395abee1de560174c5b8789850612b9ff0775425094ec12b395886250fb292ff1424a3f30ad8587012bf4c3f31f4f0d))
(br 105
(k 7 10 0x941604b5e1f0d2542d842b0dd9c00d24a6773a02868675b01b0f75110c1684948c2d87887c39430ac7d6f31f79b81e96cbcdb43d2d8185b7d28861435f3684928b81f1705e646c207c5e8c0781e1181ce8fe92a1f2d1b5d)
(k 7 11 0x1f8b08236902246118cca856b50e401be84a029e825980b6b3f1191701711d981f2d5d3ed0d25a0f08c44246c740245f5c1b8b8c83d65d0a26e252e8b8d9e9420fb00a1f6160c866d6b6118230903ed0e84006d6a22e7a0343ec2d7c0b11802a23e21c83ec6608e3cc111683d2f107d92a7aa78fc80d852c47d61b034660fbb539670f7))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0x20000000000a0000300000010000000000000000000000000, 0x2042002002080082082002082080000000000000) :=
  (br 59
(br 112
(k 7 11 0xcda78e085c52d6f9f92a17060773f47511ca2fbaf330c75fa623847c52f145dd2a16065083eaf1c7646a03e4e5b738e07f8b5e0febdb63ec61387d4bdc37c4c3ea3e60cae6808aadb5081bc671d5455659de67842f50c78eaadb30e651461cc85eeaa663065400a7d8ff44c2f7dbcd31)
(br 76
(br 77
(k 6 8 0x750bc323fe2a48415d9ba96e180c53ef347fc41899075e5b8231cbd4230f79686600e3aa816d4a871400d0b18012dc72527)
(k 7 15 0x256382f9bb428082db1bd055450c7725b621f597c85ee1fe192f096949d9c63a0cb41b07bdc2830fa89cbcbdc3bc0c8bb47c5e1d6f026191f832519380cb8188f7f08bdcc731ef46101274d03bc76dc6d82f77d5bcfd59725ba6863dc8bdcb67c156397c938b33eb1584f12097c84e13e09f597adc3fc17f5343b726a1747ec7d60f904a678e0948db6129987d61f5ae85f3666f2da919c3))
(br 40
(br 77
(k 6 10 0x323bd282ddf4483396e3aa4649c3a89dbb4250ba32462b3eb2fee1812898139f5d083bcd34189c016efc7af28454b40f78087d475108a8191ff31cdc1)
(br 119
(k 5 6 0x5b623897b8778412f909cfaf0c6109cfac77098268a151fb89)
(br 98
(k 5 7 0x182de1d786dc2e8cc482a09da1fe67b88fd82d256388b2da93eb19c3)
(br 56
(k 6 9 0x998894578364e4a9ea09714c6128abd83a84e26de4a08b524ef6f13e24c55457e0954a31541641af2300ee3af055bb61b88f789808448c8fd912bfa0ef3f)
(k 7 13 0x1b62fe8339eb6f55310aa660f78a8094617b8c5277f90543e40abe82a8e2776555bd6cc6f1bf8ce2079a083928751387f3b24a13946e217b88b121e6077e09882725319b6a6030a1122a47e2989822f728c9c2717bec928af25489b6a6029e6086db60958e8aea7e13b0ce12add43dec1304da7d5b93c7e81fea33519c09c04633d6deab7a05b8e4e01bb3672cdbf49dbc27b70cc2701c32ed)))))
(br 148
(k 7 14 0x67906375eab30c4c210450f3c505988232760818c34f224b42ee1ce98e3ea07c70d14639293de85a6ef0fa9862f79d0461f1c317ba29fa69820b4949c016064e5a993055764c13f3900739c11c41f59f1c21fe0e5ee6985a4a33279a62d36e0c0333d9272f031cf0f303262ba168e4dde20cee08e80b210c121396ef00b031096a28252bc2c0c25310169fd7e982c62433a27a5)
(br 31
(br 175
(k 6 10 0x3eaa9c3df054c1bd6381cb7de0cee6867ba9fc84f56eb1080f644189aa4b70ef8515386c19d03bc54b444d8b0cdb2f745)
(br 166
(k 7 11 0x274cc8345054af0543cd9e7fa37aa582327632d01f12db102a5b821de154ccbdc0fa82d21188ac88272500262bf61091c5ee2fa98c2e28ee1f50949cc13aa38de12ba879813dd9297b89912c7e84b365531d905aee270087b993113b5e005fac7f24e4ac7420bd030083989820152bbaacc11f5cd)
(k 7 11 0x1280c304b494846f9f6cceeea18b4c6fec92870ecaf4c58e744aa7f8bd106669e620615426638a0982f704c5787668931634507bc60dea68c1bd1f1c8fa8014192a4a5a69a0c552545154cc9c4130c4a9392b7b625a1d43e6410d49ca9072d0671f36fcdc115)))
(br 166
(br 22
(k 7 13 0xccc49b1f505a422ab34c456441fcaf48408c96bc04118ca94bb4e84e197b1f334477a013163182e220cbdc21474f500f3df19ce866dde4c9824b4207f24a837509404c1952d8fd0464b36008274c854b42f745211c3420ca298aaec8288898d14af0a95417bd5abc2b1fa5a00e69f87fa631149c22a88fa82363af1bbcbdcd1983283453103)
(br 37
(k 6 11 0x4e5bf083e3be30f3c1e62f71561f2fea0182f74ef6ef3049532153f915415a10543e41df6609e860cb41c98aacc11f5cd)
(br 52
(k 6 8 0x640ef0fde08273f72ecb8720fd84ebb609f5877d18ce39104c14d0ef6103ea191fb0b41293d09f5819a939c3)
(br 217
(k 7 12 0x146561c86554671c87ee1df823385ef6e0ef6fd0cc105bf6dcce13afe87c8449cba8848327a10e734ab0e2b97f57eb09ecc270ccc60c3be2c44e781f5b70f330d1247678154fddd4e43ce859a3397b83bc197b8664e1dedee07781de191c96e07fc4afc8798339d0943f010196e18ab2e44986890ff03bf04895571a9)
(k 7 14 0x3104b43b218b1859a24ff489632d0622a1c928633342bf60b4ac27553304e608778bdcb41c9287333425587d7342717681df4a5bdeb7e8ab1384e1de1073a278fd2f72d017bb383bc9c724a1ccc85a2b420fa81f5bd31cd6f704e1387cef8278fd04f1fa5ee0a87c968579cba88463418549e841f52f4c7362c5590647be0fa93aeadbcd02a39756d9824e578183227552da96f5)))))
(k 6 12 0x60809822a699a60600f65a65780b3c0abab6d3bc010a91b75823ecc2a760cb49d0db3eb1f507c8519da9c3df06d251f0c6c717bd7e98475a7929b30603294131f36c7c40323115145)))))))
(br 69
(br 123
(k 5 8 0x1e61eaecf8106be64cd2b0efc11773e2be14cd9a11d0636cfa49297b85d9f19)
(br 155
(k 7 11 0xa82d208ad2c48ea2eb7d81de1771e7d3c41f541b101f52ce988952d1536c7d4bdc030774fd0e42ebbcfe41282c0c5c4e93a17aa528036fb394fd0700666072d123032512a027e260183101c705cfc7d40fa7e82c1cca92a9fa0bc5094016fb0e45da3e61aa0c8822013f15c1)
(br 163
(k 7 13 0xe45ea4f8a30f96741270b40079fa925264bb4f42d20938ca949f27d727a2ae7dd4af0c6184a55a32b2f70aa4e09d545423894aa72152b1330a2ab778dde321500bd1d7aa93976815c341c1)
(br 83
(k 7 11 0x7d42cc46d8fae393a4a304c27d25154783aa8d881f50162ed81de609c92c183dc317b83dc317bc2857d8906dbc1850ef0420200c05bbc01e9842578185cc963061b27fe18cffe64fdf0a2bc2dbbc94e425152d02a252f720c834d20e6c2f703c30064a0fa85499129f59ffa3c1f583c14f)
(k 7 10 0x2c6be1412d2ce9521f90057ac9c47abd2a0203e4d59e42306a494541522b4b865284a2b820fa83eb3207c43bc0f8877c2928af6715b1a107f3e890fc1d2ed06ad17f1a5c10fad1da0ad080067cfc2b120fd0f934c09c3e404fc4a4d862273515a9c34f)))))
(br 57
(br 113
(k 7 12 0x94024d40fea7e8d8206dda60875256d84b789580fad197a5c951ef19c41382a8a7e04ee25e159e9684adb14d62db851c5b7763f013f736cdb8519cc127a8f789cfecdcc00a981f38533144978407b4f51416808a85a450f58c070a02a4b8a1e81a7982733f1821ed07a5cd)
(br 117
(k 7 10 0x3367c119c253ff056845eb796d8a08833f04b5220cff44c65a07c60c1fc18fc8233913f49465899f96d8ef809cbd182e00d987f803971ef18d10bb8cfdc056f4174fb4b13f406cd043f00cb4032ccd4b34eb253902fa313b173)
(br 89
(k 6 9 0x771f1df20809bfa8de3e4d06f01131d1ef012899fb8f812a499b0a023aea098016689b795eea773de1)
(k 7 14 0x6fb2db32b0036eb7f11423e69e206cc2ce038e942997b0cec20a8da7a867953500e3ea13118633206df79b820b53c404c0c13752ddf25c0f781b8d84aec400e3fa039a9d6382a1f12500e77b337c3fd3ace337eccd451144c10b4f5175829603ff347ee190985ef2b1fba66cddc3d17a83fccf4b03cce205d983fd3d404c13883ff2c0dcc07a3e3c6ce5d82b7b823999c208f8dd8ce15bdb16f))))
(br 53
(br 70
(k 6 11 0xa89f048a0aa4f8352296258204ec46f03635b339c16fb03fb8d9ce0976e6809892b05a4e098632d27b1df224d167800837a8ae2969fb849a8b12ef0c63fb109b92741)
(br 62
(br 113
(k 5 7 0x154bb4a5295bec5db9a0387d43d5d0c4273f2e47c272fa307d43f27c173)
(k 8 14 0x1540fa8f781bb36fbcd0bc6681956ccaf040f79780e12efa759be0712c6c1ef2f01c25df4eb7b06209df663fa2f301cd07e42a4b360df250f73544263f607bcda4a1ee6958d305804bb59a5ac103735b8cd2d055042f4c5142a6fb0241ef392b5506b721302e065a5e8ac7d4188f734e400ae8ab9c48aa14a1355c12ed01a8988454529a929681a8c8aa2982668200cb77c4db7c012ed0045da3fd8fb3f0b451c8944542d0063ecfd04110bc03394b0672caf01257327))
(br 64
(k 8 15 0x17b82b8217b932006bd6132755c12ed1bc3fa2544c019faef41ef3f58098a7d9a2d61eae41ef130c9fe819315581955609e8586fc112daad16b0723db30c6e4c1133fd2acc13d0b6fb0196f0bca31939c12edcd146e3c117adc09892b0394189d887e27a89eabd62502da3065a4fbe0f4bcc6a04f52f9a3ab1a8f4bdc130d44cdda48268a5f21e8a865bc1aa5c5cba354bc1f117a306b5de0ba77a87049c00c2e3c2fcb2ec16022568cb3e34fb3973)
(br 68
(k 7 11 0x6419c106413aae09768326f2c439c16fb031190fa8f704bb7348914a2a14a6a4a1a8a968173514a13728a609993a086796938679693d8ef8008bde473457809f8950117b9281f517b8e40c150cb78ea51e7ae427022b6722e9d6a206a2e4e39c136c3d2f71f173)
(k 8 14 0x16e5be680fcc65a4f63be2b183461ef156bc121385827733f04f3e0704ee6df304dda161cc9c27c14fd09c24fdc1553f49cbb47c17bcb836126f9cdbcf489224b5834bc60021509d7ad5704018fa8f426027461e8de0b7de696250b34b77c04aaac404f340caf551ae095861019fc9829eb0b26c071e0af8c158f0ad82138da5a7d80ea30c14f5cf885826c14fd3f704f3c25a101733903e2c12703cc1397c9ff48c261f160e8827a304e9d6464b8981ad193e0a7e99e33d724f62b70941)))))
(br 45
(br 60
(k 7 12 0x2a1563b4bb4e7043ae38ea1ed2d0929ee1aaa8253316a3e0adc09891563d0f7cd872061d4e40eab08f527a9b86560633f3446b525b6e228b42f5a4c1d89b614e75fb41f212b3a3ea0d47e5a4f5387be02b3d9f89047754b9342aa49e97c83e4d22cf67edf842f1581f1b16f01ed03f495dc029d60cc4c25159b0ba5de15d19a8260d968ac2395a64474efc1033973)
(br 64
(k 7 12 0x61b04448b927a9b1451862a0053bc9ea152700327b1a90f69680aa5da5e7382660d131d496db8273f709e5c5e06a4e5a73621287f5b609675fb41f50f902701090944ea70f7c0990f93d9f8909a3d2f91341b3d9fb7e105f6201fa3e362de00cbc0389264183aabde2ef774ef4eb3973)
(br 66
(k 7 11 0x9fb11ce24dfc337edc44f193bcc31ed30ee59e2c5bc1ed27d8060272e65e60032a9769ce082d378e6c40fdc3df13f13c20fdec458bbb78614eb06c25159b3040ce5cd7bc079a7e84fa203cec43da61d4a283da5a03da73826609e0c0609b0c3cc0f8e1e7ef8079cfc4adf84156c29d69b3040ce43d6f7397)
(k 8 16 0xacdf8206d3fc36e07c5870c1c89f7dc312004afca5ea53fc36e70c481ed2d0b58266005443e3be0fa95e1a7698607c4fdc0f6e1a25342e15a24e67209c3de7ee2e58e1edc31be93129a07be24c2732209d145a7307c77cff54230b85589394fd05dc34d0b8ba8903e2e6c272b630e2451ba9ddbc2ee1dc9e80f8ea85527093f73056e6f856e7122e09e24b95599e4e07e9ae1a68b7e1399ea768b70060173159cb085603a75a6c23032ac48733d6f974ef))))
(br 47
(br 93
(k 7 12 0x2a2947ed1417404544bd8d487b4b4db26469e3834cbc6f71dbf5551400cf4030497bb7e81f139b103da1601552d2b0058c6bd2a7b324115e020f9a74c43d990c5a601c755e136c01e98e115ce8b42e641740cb4fd064d9bf5965d0f9106a693be528550b15524d302e952fd8185a29e84901130fa88a393783de1528fd80b092b0477aaa620645a9e24115cd)
(br 89
(k 6 10 0x5a271909cbb59a00943f4d417d1a9272d410facac6f08f668b751bcbdc17bd78cd6f0642f76f551f9722c5601366df525d0aade5ee9a06e8c578d8482ad4a7699a55b36f3de1)
(k 7 12 0x1be4e0cdb32d3eb0851c72c8e5b9a9e36205a4a662a8353f786b76abc25ee1688f9adfb16f01f51fb0ad480c8274a3f7528a07e86a1bc543cea4559f59147b4b46f10fd9720c4f4bc16d487b5d4facac0acfacde5a0b9513eb2b31e6459b7881ed4d0ac0cfacde5a5da0323f6a2254b43e223a8a7887d6564a09cb42e8fd8c87b504cc0c9f594c5603f47ec3e42e76cb92d3eb3784e1fb41a9dfc3)))
(br 43
(br 77
(br 62
(k 7 12 0x4499a320c80f797b997c8ea175140edf73528df67968fc065bc5cc949d3ad3d4064970c3f07daf1525739b1be4e224b40b4facbc325da0c92e1837796ef87e0082cb4bb437c7ec56a24ae60601ef6f12b8955)
(k 7 11 0xcd1cc7ec176ac4749de9d6551639a336277c0acd8df1fb0d81b9af7b883f6710bc1fb71d51c4f4090247ee3226c067d65e3344c1255715ef0bb1205e2534b171046ba58b8bba75c583de07bc4c5606550c8bc9de0b86c25668ca68b17eb2e8be4cb2e84eb12eb78a758261b9b05d1fb5107bc4c4606557197))
(k 8 13 0x5e1fe9e2608fa85d0ff07bcbcc6452a788132d87f9720e35150354fc11f50030ff7fb054314f5d191fb0b4059fe88621ab180ed087c86a5a2a00a748adf0d4b4fc24be4b1168159eb0570c97b16fd03b2e179b886b160321e65dc35287f8fdc4832270be43200bc29aef93c94d12f9272d065c23f76e035bdc3150d1971689da020d70d6f677a4e0a8fd83de2ac570c13004269da04d996f2e4f3d659b044e0b86a9dab3092f96f))
(k 6 7 0x1d4be6dc1f5067854b121f89e07cce8c82e8c8f6a28063137cfc663ea1980fd2d0f913c7f1a5a115c3))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, true), (91, false), (106, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0400300000000000000000000000000000000, 0x2042012012490410080000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, false), (105, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x800022000300080000000000000000000000000000, 0x4000000800028a000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000301000080000000000000000000000000, 0x2042412012490410000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, false), (103, true), (120, false), (110, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300004080000000000000000000000000, 0x2042412013490410000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, false), (151, false), (155, true), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x822000300000008000000000000000000000000, 0xc0808808880080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, true), (167, true), (99, false), (97, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x800022000300080002000000000000000000000000, 0x40000008000088000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, false), (85, false), (73, false), (61, false), (103, false), (91, false), (67, false), (55, false), (193, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000000000a0000300000010000000000000000000000000, 0x2042002002080082082002082080000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4.result

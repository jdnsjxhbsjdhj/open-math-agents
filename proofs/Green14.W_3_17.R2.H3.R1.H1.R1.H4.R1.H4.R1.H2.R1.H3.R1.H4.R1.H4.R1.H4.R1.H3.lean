import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 40849 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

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
def choices : Nat := 0x893f83c18023d1f81c87c161010090440e0a7700622140740a09098abe9d02001be02c0b7a825e10780c021a260d055d8ff0cb89c82209bca062e123781e281907c601715231f2c2703a9fad03999d1a36373981ad485bddf6da1a0e8f2866c1c5ca2514b705a237797542d644bb506eb1c2e084c917875a4f120301c62c37b2076c62a11042b91baade66420b5cacc71e86dd2dd443644e3942b35444f259953a4a3b8c598e168b6daadf3a96cc2ce2f0f898b25f9a136ca42148c62b3eb9d0e483023d88bc19a7c8c355a9b0b0b34510d82592f940a6bb3493596bd248f15ac351af89c97521714ed33b2619e3f22a9560743f2408e624e2e8ae9a381e16c51332398a94492bd687a351c8aaa6502a1629e2d2b96eac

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
theorem closed0 : ClosedState 279 (0x22000b00000080000000000000000000000000, 0x8080040000008000000000000000000000000000000) :=
  (br 157
(br 179
(br 174
(br 207
(k 7 12 0xd93c214ea5c16122774453968abfc82614e9eb66139f30840f716796d14717e30ca1e6130d155b30544e7cc049684f14f21e38b05b4e15491d112660c99fb89334f94e85a920a775a46f107a89247c91d03effa13527a40aa9d741f2d7f90767f75d3444f652d372fb3900fc8a918251f9cb130fcd5468cf98470713a3f2f3c60fc8239fb4f934a74cc5c02c1d3c23838d29d3317212f)
(br 231
(k 7 11 0x664dbe43fb9247821378bfd87f8ff43d40e4b43fc2f113926782f60337a01c5cbd76ce1087f8292b1fee4d1c1bb7c8becbb7f905256698b0422e8514854be3c14b799a57a448ca7f72fb3905c17d84c98bb297f905c26f65e66758ca085feca41d794ff02a26154bd4439e3822a45f77f92b02abeec993474923)
(k 7 12 0x14e69dd4f71a43d46901eed21ea02aea8e0f51d02a2f690138b690f501fbbaa384c8ca7691d8f01d472311f74163750e1eac169490fb08e048a7497f923225ec2324e083d7240be25ec2905fe5393ba22424c3dd12ff73e69ee13227243d40fd85b1272328a62c048b8a717212fc16933)))
(br 177
(k 7 12 0x1f93d9a44eb951d2c05e24fb76199241790a5a380d6ff6929fe0ccb43fde40f0becc69d10f70661e21ae4c1e2e54b479f34f71ad5e07887d88e23c786b21499d011390220f171097a3a5d082f1f934811e7485ad240fba4aec089c84e072f474b3b)
(k 8 12 0x1682b17a92c7c858c348ac642e8ba72963e020a82a3b5d03f24f02a9722725a2229c6f149823228e234f705e9ee1d0463b1e14e914f74714e8e46921f60b4a48e233d81f010725a2382394443c4cc5380845a47b348112d15a222a08979985e93119a5242b45415171688e081f0107f7330a8f88d7e283e0244a399317b183e0547c247416a485bca05c2b47ce4b67d4cc170271f392d15114b1b)))
(br 175
(br 158
(k 7 11 0x7c64c98f30831963dde583e0b60c07da58bc38a89605a32d33a1279f67917151738e0af248f2c1408e1c08e1f7cd7fcffb923c813f05e5bdd244f9b00b725cc387db4811bc93d76d33a1a1ade457a385cb4bccf9a7b90eeb0d6bee870541f72d9fd75bc8bd4712cd61ee3cb3cff25b73424e88f16b4b3b0b)
(br 172
(k 7 12 0xdc641764793721a69cdcc44b04296162e4ba96363e1799bcc48e4848b7b9a705242b9dc7044ecdd891752482b360bcbf70e3edc87da383b87d9269c2a27920fc8fd47f92f524da6748c176385bd62303e46ff20bb390b91969082e93914b05)
(k 7 12 0x21310d85d31574b0059a63c929f3a0a80a868b8840a9fb815758b2ec8f9f1e0aa487d80d171080b8b042ea0abc9fbc782a933a9e212f9e4b8aa0e9e15054b770353606ce8421b0841091e49c3231f050bb43250d4f115c07eb867f9231f05f68e42478a1c21b957054b27)))
(br 191
(k 8 11 0x885fa0852e858cb10642b5218d38963e0207e7f5220f83effe914f7086840bf45c5a9ee1a4962e2da10f7962e715744d5c29c846434c38480a87de792ccfc51f0131c4631f3dbf6960725a461c8725a2609dfd9981f4b07c1f4b5d0f633cb52c7c8c5423cfe8872216a7b8138f9691e1888d817893993d427909da48f18bfc5d1c4f50b409210b4444b0552405e40452cbe4091fc83e3f9013f1024220fafe43f96b01e547a10b)
(br 199
(k 8 12 0x1ec109586286c6046118ae792205cbc5a66156911314c50852e7ec10a5b153e4c5cf631b022091b0122e4898a180905f053c0bbbc880aa78bb89c1352564e8439da1274ed8c219dc4e220b936ee62268d20b82f0bc61f6325a4cc07aa1b24478a130e1a3e93d44d959751c9d7687dd10bccc5d92c0f3309ed9fb1a4fe4d73e61a62c472f0f212778f0433fd0f7238f2778f9d0ee1ee479b08ec697420fe4240fe424f63f2699d3b4633f94b3b0b)
(k 4 5 0x6202090d08e1204a7b80947a10b)))))
(br 177
(br 166
(br 99
(k 7 10 0xbb43979767b1764fb67230ce7fa33dd87a8330f70cd9ccf1d85a3f776965d8f219eca7776be24f5515903dc0f7271e49ea1f701f74f9670a55f13f73b2d00f3653bcfbb0965e610ef30a1ea1e54abb672302ece0bbca7d84f1cbc84f79a55f12f1d09c1f0fb9beecbb00f332f95da5802e880acace460786887a92ccc390bbc82af8978792f03eece3bbb4f81)
(br 120
(br 97
(br 179
(k 5 8 0x755289b4286876d3161e53c7dc6ff152dfeeade11e6c4ea3f183d0ff332c53f7233339)
(k 8 12 0x1cb423a61c2393824be48c19c8e97c63391e6d44072673f60fb2303ef36a219e2e393d01f6460fba884f681ef5bb624fa0d31386478a4e88e7d9b1060fb47db951d2e843c4478f896dee085d43f7a511e27b7e71f612c479b51e50bcd3a9baf152048c84e3eeaa509e23f061f63a27b8834b3b0738f1981ea3325f6cfd83a9d08f8696dee348d21b8a460e6641dc5a7a8398307eccfe3754707c47391f75159))
(k 7 10 0x2048c07dc3c54053905999394f4d21c3e22c98791987c245c2b0cc25bcb7c0878cf1f07c1847cf1cac8c854d7b987c57a3ad4210d8fc18337508e3b6f07e2de45c152bfe85471f5927))
(br 106
(k 7 11 0x119980f32f27a8466603ccbc324e92d3d444919982cc8052312b3cf4079a973c0f301e73e69ee52d081e3a8fc8ca0aa25e9e48c640908f79d10f2f8508c419641b42c087978a9a2752ec5db78bd9e4f8f3b21c06c74659e3e4f0f717643bc978756f19295079e4f4727)
(k 7 10 0x5e191d07887d827510bc7502920fb91c9ea27e9ed86959f320c0fcc0832b28e874907dc078c8af6a584e4f178810bc4e1e31e09d442f81493b431764e2ec0167dc8ccce5fdc409b80f331920d764e5e1b8691add8fb8393b274f21))))
(br 158
(br 118
(br 99
(k 6 10 0x2f17fe8acc3dc2f76867a58ca0d6b4ff47ddb381e6154cfd1071543cc3dca500e92aace13834072f795f103b8f70705f66730f70945e194ff5daaace9f65d874129d8fb83a87494f5)
(br 135
(k 5 8 0x5de49c0351421438b07f78f791f7550841a1384e8eba9ccb62c07cb43fc2f5431f7bb)
(br 189
(k 6 7 0x227b421f69d85a571084e10d24ed7c43dc212f883fc2d3f30150de403c53312e604e998f9d3bbb)
(br 207
(k 7 12 0x1fa8bb1f70de2c7455cf07dcbc7907cd9c0aa7e9bfe1c1a90adc5e26ffbb01457870ec0e81f187a93a679f99bfea42a8fb8423b2f0ef3c7508cec747cd1c1c37fa1c210175f71b978a7e9bfc8a8e563c8bd9e5d8e82cc8aa2a81ee6b3b4fb32c7622aa8851c6ff8749)
(k 8 12 0x79a105c42a210cef195e1e4867410ce9d81a03c43a8e1f62259cf33a471e13d4df366211621f76f9074857fc45aa83f3a91f72b2c427ad9e5954421ee06068544e129547dd24552bd0c2d10817a8d6be2a2aa0e90a4ce8552f67e282a9fa884212f6787b826a8aa81e3ee560633c2f9f3c505e223a2aaa4833d3f72cec28a2aa83ee2f21037fd1f40fccedff43cbe8053f3219d95851115ae844ff7d0f7031e410bc82d798b1d086425ecfe301f420ac146e5ee1788fcc86760ac14453755490fb07)))))
(br 160
(br 183
(k 6 10 0x10b783f16f0502edf0a07a90a9b9e0845c21070680517852f056511990b7a324d17dd962e9787dc1f0fc809d82387e614bc5c540d5ffcd6e36f1373c550d15435212b2d)
(br 199
(k 7 11 0xccffa0af18664d2b056a94b0aa5a199b0bdda069fc99cf98134b47dcac5ecf2145a4daa86a88560d02e3607bc2c790ae39d0b41ee6789a568e96168543337422a98a4b671551c378bd3f486f20377ec4d97cb5b7d8bb7d18a36ce37856774d42a39fe918168fc87f27587d8dc782bed4b3b)
(k 7 14 0xfbaa85439dd954b42d1905e02b0e361a46178a31fd87067a3877b0348c3d40d918850320e5b739e06c8cad2c216e73c7b0d154ad45641520fba8bfeb59a8e92b0bec56a2ba1787f20ac6aff6a35e6430bd0a2da910aa22a5bdbd6e49d0df367f21fe8355490d3fc1fef226df47776dea034ac6aa29fa4e93a5e6b03e7ea1a1086cacbe48c225fede40d28c5ff0ace0cc34f2d50ff7b81)))
(br 174
(k 7 11 0x8536840fb3d8054443a788561f605cbc2f677b231ee042f03fa0f53f514406ec011ecb909e2461a09e2ea5e6ffe023fa1521b0e1ea2e13a1eb9f62060aa190f5b10045acf2a879571d4d29b07e61404642bc04ae9e20047e5470e0390978b84f1b9007a24f5eb2e41fa8fef5a882147cce8193b0bde5bc4afb50f500fcc5bc83f9b5752d042a3b501cdfe1dd1b7886e219d2f23bb1d)
(br 146
(k 7 12 0x3a2e0040c10a465e36225552c40ec741eec8413f49c6c5dbc06c9c5c541d1bc3a7ea171bc418c845aff8ddd41c68e5f316f3763a425a01c1ee07b8b8b407004362e03d18b6d6e4370968e3fd27d8fe80c8e8fef58a31d0040dac0300c3eca25ef5845139664a1eed77209434371d0f53bcf)
(br 181
(k 7 13 0x2e0f55ca88d211a58b90b535acd35e3597217cef48cbec0c04e7153a2331703d331530ba22e0608cbcc5e9182b660adae28b3a303f74623850f5590d0bc046de29636055bf57dc15178647e403938bf3ec194f18307e56625bb51c155985e8e17dfeb7e91f5e1788e460d7b43d7445c119799722f317cda2469628c343d5642d25c6408c7e46bbe6bfe11958190663c3ec96a37f9bb1d)
(k 8 12 0xb56209d3b0f17ff1aee428aec0b182e1a0383abfc9fb8791f903c58b96a0391ca36f104ebfa5183c19de78370723c45cbc419fc4419ec79d80f59d67191d0fee3b7ff0864fd851bdc8bb02570a50f5b509cde2762d0dcbc25588c8e95e1286885033fb807621440d6405cc85215fdc238c81c01158343a8fc81c745cb42d1f700e320c8211dba8b96b780e0387d80e5187ada801a38385eb32779e01e7a2179905e14428fc8bd41d37072fbba9))))))
(br 160
(br 151
(k 7 12 0x2e93bd027d8387aaa89107428ce79a94a53d187dc19dec17997d9bc40e9c6a0e00c1c642fbd3825d3819d82340d38b8a9581a11e7815cf17415230d0f50ac0ec413c4f0d2d01ca501ed5165b9f76147321a2d550ac2dcf191f)
(br 179
(br 182
(k 7 12 0xf11ec17de4cbe4f7063789ec932f93f12a4f611e6ca90fe93f57dcbe48c0307d86a779b0f19d0bb236f5e913ea0c8fa95e65a07dd3f41f74fb7d14adf7065f207885a4f913a8fb27ca7aba43ec1fb332f9bb274579a76ffc3c42eb7883f60fa4cfa87937fb78192149af31ac051b90ce97ca3a58354f00d46ffa0479ea518fe8d69fb3a00a151fd2f9035f70ff65f217ca38de4f9bb4b0554f0b4642aca7705a9e157d9b51)
(k 7 13 0xcade5397d83b153441e4c1447ed52de35a79a81fd07e2ff26a5d05a1fd192fb0433a3f107f52c7f25c80be88cbfea8c9b783f124cbe411dfefac3e23ff97ca88193a0cc337fd175187fbd9782a172a326067721fef62e1a0a1a23ee0d64c9328d3c435553c01e7266bd16f191f06a9ebd068030721465075500a0e68b7dd1865578d180a0e85172f25))
(br 183
(k 8 14 0xbb1f74f0a8b44f29c553d40fba7a7d82a2321807ac38fea7a84627b5af42335b786b1fd07a934479e6ba208c791533c64144a05421c99ade7ac154d12cf647a237f8762afa05c762a2d07917052f2df3c12c286c480807a87b866a33fd924def21fe0ee246b0f73cb55cc08d3c57dc866192d8b26214963fa6b17dc6a46dea358be4ad35832de2feb5147450339e1f75381fc5ffcac7cb426e4d743e0edaec41f70beef34e562b0611c2e4a0d47dccf074f264993b08c2e31899472b3ba71577)
(k 6 10 0x2a56351ec7b1f1ae88191f831ac1521b791f9e08c12c7b59bc47b7de79ae881537b3cd4498ac7cc1f4d87cebcd329706679bc9b1fd314d41ddcb18074f4f5770f1))))
(br 164
(k 8 14 0x422c4de22517108b41785e25cb1706a9e42127160a5a972a10e43471713c844710e8e964309e563c9cc14b42f2789a911921a1023a5a6cac13dd4f2969b052d0d20a2b1264b8a1bde4ce30dc6decf474b1751af03b6f128e79bfc274f064075c80ebee4a57a8424dacec1edacec3ee3c0151e846b3b4b19c052f71264a9e347962469ca7064f41413d41ee30ebc3d91470fbe3519261f948a592a88b891192781775052d09c57939784e9e19211d)
(br 165
(br 69
(k 7 11 0x7c27a6819808a93c323e06128a217c859ed7fb4b5d05101268c83e2a067600e0a5e2c4f46e2c526276f1f1914a12d9838fb2e9eaa13cdc071c974029a0ec6c9e3e5a02803b107414f44f0519381052508327cf01a6f503b10ad9eba12c673a579fcb94150ca8c98157fd02da50d4f10b41455ed1d1f17)
(br 237
(k 7 12 0x3a0ec757c5e4068bfc9f78a2564e0407daf886e1ea478ce8eb391831a7ba764c0ae4c495d0ad7c59daab20ce0a79eb07a8ac00b86596728c1d8fa7883b2505795f1231d510037029ee95cbbf526cfe49b5193589360d53d24671d8b8ce5a0959c2f0f7a31d6b)
(k 7 12 0xa2be2891449f7aa358a72b09b5e0aa2ce13a464e81ea9d236f70ceea75bfd8ac3fdbc91a88e80cbc8ccb437bc8cc5ebc12d389a9e0a8b493008c8f8184a7283e05515d08dca12832bee0c8f9369d055193810ff09de351bb5444f0b47dac2f2a86e4993d345d1f2daf03f1227dbc8d61ee35b341f2dd50373)))
(br 156
(k 6 10 0x1f1fddec4f14e9ea2a31683201ddd3c864c0c90d882d150f8554905d515902ac5a48105f6a2b159a34f0d08b5d968285a2a0eba2652ecb41464151f01)
(k 7 11 0x3175453f9c278ac2aa791f3d88913d8b94668ab45ea40fcd542f522145e45fdc0bdd98a42a8d46a45dd1c8e780ba3a88aa922a85da4538b8fc94b469e4a01ee4e2e07bd1803717534e2e2a51aec0f92728d553c8b10aea3f5271774601f993548fbddcda7968f81503c53c4035d028ba1668c0ec53c0293d54bb2c8bca54fa3254d)))))))
(br 97
(br 183
(br 160
(k 7 11 0x140f34a3ee561a1461a79593b80efb4e164c49a034d4638110c1f73f7375e424ac3c9880968020085a1583be82856010dcf0634e1892279170d05f73215856120e0559f509077d05de414bc0da169c0ad7dd2702a7630bc07cf0814ba74d8e70a498dff0235076f0519)
(br 158
(br 182
(k 6 11 0xa24b6e8c618e42dfa31c672d2c7d0c83410e79edfb9baf2ffe14b8e1a054d00bba0049e19cb19b1c083a050c4025a028353c0d2f23)
(k 8 13 0x178281d3d0bc2f850317d4d210b96f0c65c6404145a8fe3162611e260fa99b481f53323890d31281258fd8322f912fac35c092f7407edd52f1c0cc587dc0d2f234733c5e007c74dcf17aa801005371c1f7232d7d6fb7fd2142f9959885791661a4a1910a32022e0e98c9a1660a32025a67804321f414bc84b31e9e4194360d7d2f0f40185192f708719012d13c3201c14bc877cc3787d0fdb797828852f0d6f5e30041365f3c644e828cc170d2f5ff))
(k 6 9 0x149c85cbc2e9587c1f24f2452a33492a782940829b12c4ad653d3445ac85f36a305b4e1680801990045c5affa6f5e331)))
(br 175
(br 156
(k 7 12 0x146c30d431974b0353911049685909702c626e942308d941c272c1184cb93604d19aa785931007915926437facd1868b13ec09dd8d3e9c15e57ce92ee4c4316ff14f3232d2d1ce4b40404838e4a701d6402625e00fca04b4b28de465388c9703e5aa87a4f50de120e420a7813f729e2c01fbc9e561c7bab7a7a81c31972d19)
(br 168
(k 6 8 0x4e8eb494a371851c9acd694651f197fe9d3c3957fc5c32f7cf8cc451b8cc69cb428e04a31c8ad6917592502fc628c5d7fc2495312f)
(br 158
(k 7 11 0x6f19056cf1d5bc64d4f43c95863a595ae73c15a59781d71f2c6f0fb34c7846699b0de078f71bdfc48363b2a58c8d87f92fb01f9378d61c35694b07ef2e195fe5bc8c640475effa65bfcb782bcb5fc4665c04c700719cb232b05)
(k 7 11 0xca59283b19690c365e78b25e4a3629ca7016928cee3dc30641747658193f767cb8426392b782f4e960a09414178da380ed2c9c5a2f0761327191b0193b0f315e5a09f44bc2d197513b1268a583302260ade0324e12c6c1c95cd96908942d3d3511))))
(br 179
(br 168
(k 7 12 0x5cb169022461548d641eb8a2192e14c58263ee473b1e0b9960bec7dd3f5566c589b9354e345947de8d3c090dcdfe265bfc4e22052dff461225d10cce42503685232b465052511264245cbc090363e37112743c1100a2e12020287e9c26ce444a34f4d2d)
(br 166
(k 8 14 0x169c85a329603e25f3a0a09b2b2d10cbf946c170280b8de4918119ba582e17918172424f24177ed3e4191465e37ca03f7161fb9e49fe1fb0653d9989392d04e0a0c9b97b481f713e41fb8df289a1fb44b49c9681713828dcbe7d444968720b4e42d195f7079b8cf13903fa460859704dee5e0b3a66076725a0fc9b819804e4b45e198211f34fd086543f232360e4b42d4d05cbc8519056f13c67a93f4b40fc96a689b11ca4b464e4169586e85196f35)
(k 7 13 0x108c93a25d3e46613fa592ddcb4b2b935882d05066560a4b69c2f051910ade1cbfb8f80825a1dbc6458959b8cb4b032963e361b80856037fd1a5a7c932d228c2ed37f61662107939d332f0036e2d05c19afb9a25999c983978176ff0067465bc1424008d4966e378bc2f43019dd078a5b18d829d2d3f69f224cfdc333a5e0c82b4f70329ee4651c906519239d1bfc9b194b6f050f)))
(br 173
(k 7 9 0x6a1f13713a190528c3ba7909ba58d2110d89d3b288684b2b28856860252d4e0f67423a8a595969b87886793a4d2c1392888321212819c9091b0514b47aa802049780e1c8bd9e5232422582483a704b19b9012d37af)
(k 7 12 0x1a48d2c446c58ab816db9bfcc4292a834b598968c80823a591a8c5a226e0b4deae1100bb079e32b2ae113d02e960cd780cb5808782ed78cab837918643c43304602df5e2236069333788874b79991e0df139266d23781f73ea96135e0a07b36d60bf4f392690313fd9b6b0fa51b39883ebfeadc5590660fbc90ac1396a6b4847b591822bfeadc50f10d87)))))
(br 87
(br 183
(br 165
(br 247
(k 6 10 0x26a39bdaa0f7096b41e45c5e4a25825079978b57dcc69c11988ac860ffe0e5e0d0bc17595bc669c159896afb82bc311846df6dd350f0f22e02b1b5da7008a8b440958012331191f)
(br 207
(k 6 10 0x794900496d7ebc8fd8f31205f7810fc997c81efbadf637e380997fa48378aaf88fd8be247eafd87b8697913c45eadf13821babf73f600fc1312d4947)
(k 8 12 0x7c53afd94e5e1e817935fb24cbdbe4940cc0a68c76e9fa85f15531c4c191fb0de0e3d6f710dbcd7ccbd4930394f107327838607eeafd848a78b1cbe43270e4f0409f2cd93c96f315b26b1127321e9ee64ab70776fd46ed7b1c3f624cf5bdc134396f917c57f64f75bcd7ccac896e95a17b7d89982dd472259a09f2be2892f9033124fdc14f13747ea5eade0f45ca715024bc9324d3f40781e9fa57ba13aff712f65af205ff5fa5239a383e17795fb23)))
(br 168
(k 7 10 0x9cdfe1e87b0165165c68e29c02b21ee2e0b21f4e01116629a1395e21e2911307959a7171501b151bfcc479090109c1e31a716534b40f02e1e0a2043c295925052f6012a4dfe0f3593101e63ea0783eb5e21e27d146172379092f)
(br 160
(k 8 13 0x25c090c1788b4f2191501102c60172b7ff790567e24b810c40cb98caf25646034e0c800a9cbdc54bec009181197c8cc080a808648c9a812fb012320a80bffb78de0acfe815010fc4debd1923055340b9695a2a12732320b96bfe82393126327e25f302565384984cc8c817011508ef20080382225becfc48c5b9aa6969880477e62652f60a8892317010642e1506caa22f74841c240b8176510838557dc86108554e7fd1335a212f993812f05)
(k 6 9 0x3aa1c498c8f8f40cb98d36a05c547c04188c85ebfe004b4085340ff79072f8b049e7d9180723792f0565a0bdd43ec2f51bc809323d191705))))
(br 179
(br 165
(br 197
(k 7 11 0x3e4b69c090a9782f671bc4996a8c0beeaf8b381ead133fd01e607e8af895fa5205d46df6ce014bc05078c8987fa7c834e09ba34e087faf880d1c969c62e8ef21929ee0673c6741f53f29620f8ba0adee0465715bd43fc0121fe1f92f171ca56088696a386f190321e5e0c809088239fa1fe1f92f1717419112dc189)
(br 207
(k 7 11 0x169a42696c78889227ea03e139622464b64c0ce324d2d1103f24fd0ce32225a048be5cb97260a87c3f217c833cb22ba7fa24794177967cd3dc47cb8c5c9338c5fe565b927289a38159688822c901e051307e8f2e4c0f704e24133497f82f492f899215a225a1f913890bc5f2690944cbff3c4131fb5dc1)
(k 7 11 0x5d37ae089f484498c132fdb7dc9e082b5d6f5c903fc190224b829101ff634fca0f21fe0f71e41efca304be8d7c408c89820a267fad24a8933fd0f519a2e1596e08562c49fb4e24cb5340896959fe83da7e54f729c933fd729e4522485ff9a53f2a3e48052f09f5052f25a3dd)))
(br 168
(k 7 13 0x1461edca00acace47230100aca4aa71704aaa2388e23cf9a7b88f9203ddfdcb4f722724090f4448c045dfdc01059110123012049f987e4054e2e2a0724a43024591bfc3c448c4caa03dbfc569c92d1832828943c2b47f46505251100b32122e5e04815050dfe0a1e5182e1e0a85c14240409d647e9c0018b0539114d2d)
(br 166
(k 7 12 0x5a9a168c8f41c80864195f7066440842d4917a58c879b81912f28152f0cd684a04246de25c985691a5958c8785a25045e48b8a808079e48421091a5958c8f8d8190798e5341fe7248c041fdcdfe02de07c8940bdc87c404e4bec171284ebfc9ec8c064cdd07ee5ff824b0179d0a9fdf048c1c96855344a0b8cb4817b9c9081e43109160f231304ba239a304e4225172f05)
(br 160
(k 8 12 0x2a3e12c0464dc2a54649e4a5b18ba2f054de2f2fb0244b2602a479202ade2dea7e211b044fddd4b2b011b0647fa0a97d86ec78a5819653e98312461a22e32118fe97d8688b854040b7249ea3fcc3a58264ce69829e2872319936f32411e6727743db7a9f885a8f11265a9204e2419653eb7a582e6ff15a5a2a0cb32676f5e8c919584e8988dec005945c2a0d9541c24931267ee7917212f05)
(k 7 9 0x10a8c190669c0e62cb42a1905054fee3e0204b2b1b1f02a05cfeede363e0200af43fbd889317191462e02de3fb8031613b243c9ff4046c5cac7f70420f160321ff3211275792307172f0509)))))
(br 151
(k 7 12 0x1b11013193fc9b80a58178480836ae0c4125a0b426462a0f36611a3849786c389ae52b407bf2d3b48c714e1adf6ce66832ce2624c4c13c11551cbfcf2067b408869a436b1c105c00f296a3c49191e2c1174ac9107c6c0133fd4f96711272f33f656460634e0204c5eb4ead2b694b10c9619b4e1f6f7c912adea4b13031016711eaa177923af45)
(br 191
(br 165
(k 8 15 0x2ff550b92c188949a6f5259fc8aa07fa24cd47170697989031e317fcea396b7be480bd64f04143264f053f6564b1ec5d1fb1fc80a3f518e3202093db7bb7a8982f0feedff3f76f2fd97c89d2b0026f9d05c1017c36f517c87f969c1ed0c39fb5d086111fae1a788912b028058b2260cfd4ba61c997c927ba27bb25baf60d222360ce5a132ff30e2417225bf5e4ac034b28baf887fa3de4339684cbfc178bc482e0b7b84f7013de281a4446c3fee6b241be6264e74936905c13f923)
(k 6 11 0x1bc4c6f230df226d218817e92ff9780fb112926f6f7232bc9051a41bc152c4b69135709ad202e5f64619008d8926f34869270ca6fb313480e48288848928295fee30963))
(k 7 11 0x14050df2c2f0c908192103dc31892d4f75180a0fc9631fec0512b4856050de1e224616b1a280174b6f348c8d8882e09a5e6d23fd9f305c9b2dc91365a0497898379fce480497e69bf148c3425b7983d3739630f1)))))
(br 67
(br 92
(br 165
(br 207
(k 7 13 0x6ae5a5cde3c8071f717c5e5ab9607dd3c792da717c5bfb4014c4742703bda4907cb4b82d49a719e815f16f3fd25c1ee0fba9d2ece6fc70310767818326783ea81d05014204dd243f68ffcb53838b72f56fb300aa2048c40c1f9119e3a17c095ea51038f133c1d2f933c7cc1ea467e62787dcdecf9747)
(k 7 12 0x3553a783cd9e3a012324d8334e5ee4d478113624c1f6363c83ed25ac74097152537027fa01d24f212406be2de00a5a05e9201c7fe582f2ffc307b305e4d6781a6cfcc13f3c0d372e0df667519064be40333c750c1d1ea6c3d424dfc44f7ea21a4d3f4cf1d998f4723))
(k 8 11 0x191bc3a3e1258a078cd9fe8476fd007442b29dbf497d121116051912a0e9f9696c60321f1b0312cdd5880f26060a26c6f0fee4f2bcb4b816333c678d80c0ade0b1b319050153f2c33d2c64d4742402b4753a5b19b8378c9684a8605e064a038cb18d89b1bf249b3fd03f3196f4b81032de134241c0ca38cf470703332076f230bc2d490750747cf05e4a0fcf742f981196f4b03050f0817f7678bc94cf2709c1f092a393329b4f0d))
(br 120
(br 122
(k 8 11 0x3706c0b0e03779010d4452412c45e5be0406366bee9303e4966a1e0289b232cd2649f799063f60c5e6a52c3c040c4b12c23a5a484b796f811e4df6c70c4792b12f4b3e218e8a381817dd1e262c5b9cc0c8f9e019880f25bc81e06de468a1be241abc81ac3a58227fa9ea0a7874b0620a7fa9ea9e3b20f8a799d503e12114f5830140557089361bde48c673ca5a2c98373adb81cd9d5591d)
(k 8 12 0x21cdd050a4e62b8ae02a2eec581e2451e477641f832b0c74b1648d140687881b0d0b21a478a0d8152e1c0d11404a7be2bc89fca06e451511c051549790fb82ade970200834454980d730343173475904f733ca2835b70d41c143c8c2cedc31070f015b7090103c9e0918a2a581a683a0049f61e064088bc62290243e49143ec0f1c58f01e45811b3aa22ba8ea49fe83a07e041b248ea2f28620636e0a1e014755c20c7ed322a050f8067931454ba7))
(br 148
(k 6 10 0x239e02a789e27c080d3400f26960f4fa70863702b78c44e00f4707051ba7978126de3a0e1bd2d4e1e21dbc446c1d2b9e86f1118a7fa27a81d2d8c6f1d3719)
(br 71
(k 7 11 0x22e7e4546c74ff5ac439190200a2a0fe78d8e9fe87d817918e8c61e207885f02178e87da18191d06e451d3fd03a360535c387900e3326591149477b52c57ebc82f0502f15050f33ccd0ff39a284d4f3c89f60ff0f30d2901c0f22ee88a12bfdc480f194fb6f0940547c6c740a8f8082f8b49828320ad3831a76304f5154f901ee0f9e03b78287815293c84fb0f7c7454b03)
(k 7 11 0x13c74ac2706e560e5e06abee074fa709a9b0f81f7b2b59027750101427ac86a684879a702a0a9a1e0280a021e7b58e07e0cb2134de2a0f8c69e4d1d140ad140a2a126cb451bc1454641e465bc31a78ea2a634e1e9607d144f09024042c8497803c982804b717a2a3783828782b0f138547a8a3202815050f0ac15354509f62590d4d2303)))))
(br 197
(br 37
(br 165
(br 69
(br 71
(k 7 11 0xa8a71d2d390a4bc138ee78151d67f6a589d81054a72d1d8f1865fb4b0b4741381cbc5b02920b47c25ad274acebcff00e3a1683a0ebf6076fdcadeb4fb24c6fdbf525c75877e78207c9c012b6f50bd9e1685e3a00f3f25627cfaf733c1ea9d0b4bf57ecbe413464e40392824bc27cfdd03)
(br 92
(k 6 9 0x9dd63d1f235acc0c832d6de920987adf1e5fa09cbed223d2ff007af148a7bb80317598196f8f79)
(k 8 12 0x29c5e0ea0e5fe1c97e9dc066741dc3bf30bf75e40c38c3eebc00fc65e528cbaf7a81f54cb460cb51cd297e80ea71d49ddc27188e44b139c70a0253bc60e5e017442178cbc32eadef22e038313f7014a4e43127d28024e17f86faf1bc0de69c033442978e3fce439811bc0cbf401b7bc8c968928f905f5a1340aea4e5fe13bb81fb9ca49061f56889272de0e4643a0fc0f297e91e178e83bd605e3b820763c19039dbf31bc0bf063dac2f1d3fd7913)))
(br 55
(k 7 11 0x1d80c96a8e043b2fd8322f27df5819481bc5ca72d6f79d003b7bd1978e8698f4d85f47024e803c98e93ef0414cef5982ed10c15e0c9b7b8f6de7860a4092f9d37ee81bc84f00e15832f00f4226dbdec449831901ca32f28d3c947424b7d79826f05edf7d61a5bc1beb6f70c72fd1903b82f20bdbefadbcc0c4f128033900dbc640c815bc03152f8113)
(br 237
(br 73
(k 7 10 0xad2c01036c5ac6b12434a31ad24e4b1097cfd2eb59598ac86ff6b1243405ef273bc613dad24e4196f0141bb5ae80a4f53c982a0cdc83415094a8797c08152f07b86321ed38925ff092260fcaff8cd8b64479269c4919590de260ecee92aa378bc974fa3251d)
(k 7 11 0x4086b3b092765ecfc12891e478a83fc9381d269c7435945643b04c5fe0486422765f02004b546bf6520078336607e897ee0c080f359b44bf4741903cc3ea32d98bfc75244dbc2d09329f7fc4dac02a5e07b789c0e080a9780c97a8fb7898ec78a33903b1ea32f3b79))
(br 209
(k 7 11 0xf39925745bcbf40197aab53e63c03cc4e5ea9f27701e61f559b797ea48cf030962a3ae53b130de96096de69206944973ab20bd3e42f37924bf6bc0b69c5e1782bd6769f64a81297c84a7f3c649c32fd1d67)
(br 223
(br 85
(k 8 12 0x17a7d91e0aa7d8e9a205ea0a3a03790bfd241ec792407038900f39903f463c0f30fa8070c97ad9a497eb78519fb8bc746f34903a69b51241dda126240501f589a74f1691634e0f03dbd491078920e0fad3a7897eb285fe29e3c93120920a0fad3c4b480cd9c780e128ca497e97ab797c91e33d9401475d40f4e9202a76720a9782b9e9f7d626ebe41f07d925470224849190158f19054934f060799297e812466c4dcad11691de5)
(k 7 11 0xe766f23c168180a8e81f682f278f002b7c83d94bc138696d19dbc83bed0772e6f8f02f1a7065bc1985551665fa3b2d49003b2979dd1b3815191782f0aa5856b28c80e5e06760d8043281924cf8f190e4934e5a1280d312fa329))
(k 6 9 0x19cc35135811678d85f25696b23ad9ce5479bc2a1ac1f69212a5d3898e8dd793ac4c4f13e944e253ac1eac3192903033cd5248f24c4f589946550c874a381676fb))))))
(br 175
(k 7 11 0x325ff6c8287c6c97d8669c58d38bc013102d1f03ccc69c970a5c367a325590d0a313248284a960941674092962615a26d2326e2a01494259d0d079672501464594188e7f25f86220d81f270113c9405478272e098a82ce86c44a26de320280513151469e050d2f09)
(br 183
(br 168
(k 7 11 0x45c25e305e1f2792bfe83c808bc5c49a79284827bbd383c8b828296f53103cc5f779092f05e1727afb928783c8a93e9c0e6b594ea14a79283045f25f34f703e47f44cfc423a7b869c11fd792f590122f0a8a9294f59007c94d19a53ec424cbe67b294f254d)
(k 7 11 0xde37854363e02e32622682632de0f28e2e5e0a538158c8a82a365b8c1792b12d380877131482d555382a054a57dc64c41480e8e4a2398252339e065a2f21037e712261d5940cb7be89dd1dbc099150913891e4811365015ad133ce8813151942a1fe47292f050f))
(br 179
(k 8 13 0xcd395a5ff1bfc6ff6fb1050547c03236de3e05297ba1382e32de05dbc2a5e0a1207fb9ea5397c82809052f00aa5808d80cafba6e740ad38bd2c15bc3c37e082b17a48d402978a805270260a5ede9605e9e0f3704e5f62f064212f6f059d110aad67281dbc962568897cd1e0b48e54ad183ecfc45103fc4d97dc3c49b9503c43ed1c971623e20a248fee0dfb97f626824f7bc9a7b81f3f7974da7e80f08978fe97c8f20923fb82264da3f2867171685e292a47e479698f305242f9b3fd9d0d)
(k 6 8 0x2a56096274edfe6e021285e19371101413d551c261a035acfc409014120202a5e3605114b87)))))
(br 27
(br 165
(br 132
(br 183
(k 7 9 0x1d9cc1c969cc15969d893391895a3bd60fb85b6e095947aaa17f8569237ab58741d7ed1c310757fc25ad131a4893297defd449b4926929fa24ce424a395ee80ff4f97b2c46201e5a92566b6f579)
(br 175
(k 7 10 0x3b07a8eaa015d42d551301c34c58698b0ecee1389bfb1d4260b1e1f60b44c4489e68130542da819c11542762250fb490196f3b0154fb3b1bce24316f130f60ac640b22de60aa24b54905a62152ffc1670f445bfdb5b0c9391474b)
(k 7 9 0x5262a3b582d29015c4b7e0b385612b7a3a58b19fb2c4b16f330d45241484ce4362487dc52132b4b05a5213d54312d670bdd122c4559c4c3b97d89f22588ca3e2ac80c4b4a449475fb1a421a78b525e449062023984f36bec252f505ae6134f16faf)))
(br 122
(k 8 13 0xdc2a8b5e524253906e5a6212d62b20d81e78f22907655490aabf79e8f8601d9c1da7d8171d897909c4c752909e4f1e1c8499581b15242fb819673c0855adfa9fed8e09bd5ad1f2c6e818e4c55780f3cd40a40e963c819d80e22ce55ee5201e536e076701f16f25a0c4e4ce2262de44c5403b380e55473982a97eb384947aaa38910fb317044ebc1f0380ece7901f30544d086b6f907dc781fbfb03ebfe27df549131d6f)
(k 8 13 0x1be7e4fee3e0481a5501ab23ee3e07ec72c074447c6c3d1bc7314e782f713151f0127005313907256034f04f295b81c03792d01c4c5411cc5cc3fb98c883c958a8780e59644a3372b4fa50149e59270b403bfb80a5a6209e3c23d7828353d553406d68568eb3d18de1bc1d1ca56709de45c47b38053d475508e056ca124bf5bd9d56bdfdc0e43a4f9624c863ee6a519463a030d4f25)))
(br 175
(k 7 11 0x1f1928c0c89b4847a50644d2e9c27116c3018f8b2013700315772c98d38ee07503475fb59250d18636238143e02067a30d5fb250892580b786e2a32220280a0f22e0a8e1f2a80894096363e0512f7d5bc591506d524f013c91705cb1909)
(k 8 11 0x4ba72fb02696326e0213e94321b1101f637a58282616e096b011b028780c8de975e0a0c8d888b227027aa87882aa7b3ace2a680c7a62c07e53d9d67169c361c150578095938314f0aa6817bd24cc464140261b1915054152b01f9791531a7010641906454bec250a4673c9311dcc7713064a4ac16aa89315190551277a731050f0b42b079170109270bf63e0dfeee2a4f0f13cc69c1f10a43e231cf05559470e439c95194afd92801014c45479152b293294f4d0d03)))
(br 165
(br 69
(k 6 11 0x9c1ed3db81fb8a862bf74e2f0709d0c7f712412afd81839d94e0c5234f6e5a0dff4e5693ec5909575265f618c897838252f728dfede4e2623c9f613c9ebc4bec32a7c886f253d55)
(k 8 12 0x1acdea2fd2902483d396825a789f021d49556723c2a968bd24588eb78861b002b16b6f50544ba71deb1303a83cc0f1276de1563c07cb45fa4fb55496702a96245bdc0c0c6dc0f4e5a1035ee1b4652278de0e29d3ec4cf1f13e6960309914978798224f1e2a278237babc9b0a68e04128bca453a7854152f37898187f837c7a6ebc29378261694922dedee0f99a6f7fd56e2818138f0b449f293c5e273601f7fb6fdd036b73))
(br 175
(k 7 10 0xc43e0bf74e3e0993fc8501a39280ad8d38bcdc02e2b4eee53ac8176f0aa8c04c434658286c2aa7d8bec044a03c4340b93ec5f60ade5e12013470533c7c041bc5d46bf64a0a82a6e09c271513051829209ce8c913a30d2f11)
(br 183
(k 8 12 0x15938936f2f1557a9f60072f6f8b5897d8f4140d9784b4e0a86c37f87cd3808212f0c69c1794af53ec0569ddc13e64954e03cdbf4bcfdc09b28a53ecbec03898a43e4143c730ec16c4b9b79226b1685e17c7b82f7301f24b825fa079664ff07f814e64a9f746520a4bc2a51b985f70fc109c5987004120aa9c2b6ff59c13f101f821338adea5ff01f82732b896f1316437a9bf15dc15849dc3d5955470d)
(br 179
(br 168
(k 7 12 0x4e2dac3fd4f70b127894e08fc46089893278e094e4d1809b59fe85f933602a9265faff67fa16e0a4b384ff1fad194946268225e7fa014bc729789bfcd716054bc4a56ff4905e3e347822601404ee1e9244f9b55479d05549671825ea78d1948129369e5f6aa8e00ae087a1ca3ad112f13c5)
(k 7 11 0xf80798be62d6200e566f4d551bc172b2702b26dd00eaf16fe9054becbc142407c04dc250942a023629dbc03e4a69c0ab3d43cd34ac17d8480994cebd97828785e0bc6c07e44cbc1454026020a4e03cc14bdbc253511))
(k 6 10 0x56898d88a580a028781b27378d4441f2399c591f880deb1692ceb38ad60125e4dc50f10d87)))))))
(br 207
(br 47
(br 69
(br 165
(k 7 9 0xcc9c0874271e89f22256bc9381195517ec2629e44131ad22defd63a1241c4f17aa849f58fc8a44e05740997ecdd6faf022378220f8b192b810623f707e469c74b44c83107a7c90c70c0ca470c488fbeeb78760321f02beeb90620c92dfa8fd4091d93eb03)
(k 8 13 0x30e87a1283c432871b6303a3f717d8ac9c5e0c47b0e9a05e040be4d7fc2e06320a03f181191b0151b2069c6522060567e63240d392ad14884a1e24a8570209191b6304d7ff034094e2f3f7204bec196eaffe1aa68186505f45be0464143c064b405216306c0b0e07c414755c095ca3a0fb87c4128fb84f9604cf178661c6c18876dc16b7a7a86f87130511032020bc44a50a62c5e0302538e8994f0534e2562d9e31192d0774fa71789ea0719216337))
(br 181
(k 6 12 0xa02ab8314d04e2695c1e0f9e326a004132022e260b6a2bc9a0a0e028320eae032364082da888048c8d84d0ec2633020a1ede028950557a7)
(br 41
(k 6 9 0xe13a7dba807b18d80c7ddaa15e20f9d7e9b29f60e760bd54139a8af4e0f461ee2047dc4ab183868b1839db38118114e420c83137a72d63014190f0329)
(br 223
(br 132
(k 7 9 0x2e4750203256421dc85bf44f6c8772b8bcb6320481030ac36036305e6f81050f0b95d2472c755c310c8629e158981f74f0196b813b0744d7402ca98c0f8107c67311d2d0dee76130345)
(k 8 11 0x11078b1827a8cdc88a1f1911d0180f1b2043a0a0aa32c60420e4f5191d371724a014942ba56f100e1ee29310a426328b9627852011f1025a2281a680f3019d85c2695b9e601828fc8068a265e0d2528a13d4ec0c17a297422878189833d16cca41173c3c1ccf03e2c4c3107a7a968c8a8450f31144c40874142e82a28383a0c828440c9d99d147c0658c339ff77416041db188149098ec140c04c66043b03450f6f))
(k 7 10 0x1bd47f26e26024aa285f30625a0d8d484fe65413dc654e5a3786f4e421e2c61747ecd604c6445a718c7f20cb58051953b2811172c939dbff8b20bb1817633f905d93456b911d14f2653808728c8e8040126b2c14240ddbb167f75d05a2a16d3c9a2822c649a5a2a01e6323ede220211bfcb4a69cac0b8a978631b37414dd456f0f81)))))
(br 132
(k 7 11 0x1f810dfe7ee2cb64bec7424d3c84936ca0cb58c18818239d40cc58c1bddc0c2f21dbe04143c630161c4193c27c889e582aba02968eab86f5500e622e1c823989d8182e81988983e1e40cc45c540aa0e56921b9c82e056a2030755314f00e3a8101e43dc1cc4ec0c1c928ea6209475742e98818980a00ef21e4a03988b978721c8a81e0a2e8f8591fb9573ec1f279312d45)
(br 142
(k 7 12 0x28c755c222b9740f031b017e58985f463a19eaa2f05e5f70a33d1cdf32061e0d502de21711051240f7338b8724f0061ee5f461c867077f7278130f903a0af25f9601c1b4f717895e0a72139780317c3154133f704f073909c3f7072f791ee5a382aa7988fee4f399719c8e2683c0a5e7f76f45)
(br 152
(k 7 10 0x309e9902a125e06054be043c0f1880a82c38480831875706e0f882c086f1789c161c44498546256054c64440838c424cac0c543c08c08dd47af05014af03dc8e06561fdce4152f814f45)
(k 8 11 0xf0defee3e1badc7f71c85c14c481090240b848cf17470533c2200f3d147c054047c4f5707c4400e8e0f7cf3cbff8520b47e0c2f0212564e08b2c212a863968e1380509076f01405450181208c19644c544289d968e2145c4ede01805791702e0a2e88898a8080a3709e6f96026726e0293845050068b861e55f2c1d1c0f2268e22b383b782976a28038481e66503879d818450f11e0c37cb03c0c4c00c3c6c0a0ec3cc69794517152b2f)))))
(k 7 11 0x1519064191f37032ad09462b78c8f8d8d444250b24b5a129469a9e009467f727928f86c08913d0940670c7c441236164bc20674cb49c11033a494d9fe8c9b81f01275462f28d3a079e4a792868e869122761309524479b03dc2513a36b1d14782911622604a2747821366d1dac5187b8929b47dd8145))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x22000300800000080000000000000000000000, 0x40000008080088000000000000000000000000) :=
  (br 106
(br 157
(br 163
(br 193
(k 6 10 0x468120e08836135a03ec060884e8fe9c51b9f0998357027ed1b20c83430332fbb53fb9903e4fc840380c0f5333b13aaf3e1219866220e42b87aa473f63dc5551433d05)
(k 7 13 0x1d388de2807678d3bdc25789fc301f750d1c0c0da3d67c4f938fe904579f88d38e021a6ec00ebee41a6741ea66775a911d414f4014fc5c413e3fa9143dd1f88181eb2dd9d48231c3645a6fe418e7e24fe18dd780ae207e1befbb2451caf9f038f3e307799d693f868daf00fe93dfb714668d1b043333d0571e9))
(br 73
(br 159
(k 7 12 0x475b2140e47e653c42641d3c5c5dc11f1851e31fd0aee20f511f48ec9c2bc3ed86a26b0107e562bd882bf38489088e647c15c40788e281388c38ae0a428080382ab81f98721c148c7d40082147c391c148c7213abd7f89983d7517b)
(br 187
(k 7 10 0x6c7b208583d371d22b151b041073110e7a4a16ae104253293c644d719d684a1ebb0b631860cb335fe1f7c64ceb8199095fa53e4e0469ee9b0af3f3bc64c8659977d709ff0666f61742c9b6bad8b539333d05)
(k 7 11 0x781ef6165d809513f3188680e851f80230d1f5cd141998d9221101d8e6ebc9d06cc305691ae477b07f68e8f11f5d4417f9987a85d580a8d834a22bc6c7266d7c501b47c300fb510b0375f871e7c63595f8a146470c511470da4fe402a78abc9157859a499d7771d)))
(br 43
(br 193
(k 8 13 0x2ad78b2b8c9fd1d735cbf48735e7f344697f9dc776f31c4778dc7e11318a03e1f73e2660d1d79f059d715783f0b0fa80de1a531406d287d5bcfb44103a7f82dcf88288d8b3e0607e651e0040adfaa2628d620e2b79f689d5787d80aa38e20b5c41074ff8d6d04fce82b8abc2ac6c7a020ea42b6391982843c50d0302b5a09dbf48557628787e37bc01ed76fd0b6b5581069472232f30368223c5010c434118e4bcc140c3f2d41f3920e283e2143c4448ab8e49d2305518d47)
(br 183
(k 8 13 0x49cea3d5ee847874fe2807017cfd6af47510230fb4738800b69197981d6b08c8e710fc5ac3ec36919799de70dd9228ea37f21f89c45e6048ef5ffc38ea8c79f181f0281fb5b90148d3e0f81a053b4fa789383e820a24a1a1443414f4029086c6e8d851213bb94f81d8f1410901f987310f8ab1b06848231f08e1c1404fe40f700701c7d4bce7c9f8f09f3f111979f6b6808db5bedbcc7502f1515bafdbbe177)
(k 6 7 0xc5c71d01416e221c6ce90baf2347e269074341f9b8911d8d1a50e1a7f21775e161221e130b8de96b)))
(br 173
(k 7 11 0x4ef4f791c1c5236a41ef0cc716d2ad1ded3fc00c1eadc538f780320e2aad1e3cc0e29fef6776d04e41031fd9bb567b0fed56ee8f9ee23cc0c1ee75c4060a388333f9030f066d7b507bae735a001f0f6ba9041ce1005e757819fc93ac57bb56d0e38a0cfbca910f0c3a92eef0818c5ef0330b71e1e9385deec031c807567b006a201d5bb80d1d5583a25033f9476fb)
(br 183
(br 13
(k 8 12 0x28f79c2709053fbada09f23aa28e388dad64f9863a0036a4147232f303435e18ea88092f31d5446611cbe449979e188747511d8f3e30868706c247403ed53e7e4fa18c4342da380f1fd2710cf4cb0363b729f09051c24621c240a1f1d0fc4465788ceb8a660480bce430249b318706c7c3dc04fe400a5e647c227cfc43a0bce7c8db403e83863a104bcc8d1c02aac040280c880e36a3a087bbb823f842ff47cfb682f3eb472308f6a75337b)
(k 7 14 0x3b7bcc528a387e223275c4232f30288a23fa6bc31d19f78414fa7fb68232f347bf9024663bc64f7dd91d44763cf8c2ec51afd8f66b683dc3f101ee82392f307485094f45e67e2a28eee08c66da1a3327220c1f67267de0f41a0539477b))
(k 5 6 0xfcd751ab578160473ada27bb0c439def0571))))))
(br 142
(br 166
(k 8 12 0xb02cc31a43866c1c731432ad8cf05a474861642c07e782b2c23a438473f3618d23014161482c670fbe0580b510f50d8419aec34758c216bc2c8d24d0a178a234a546545b014b627e116c9f428ef9f27cff2c92aad4f93ea53fd0d33e052f3296d07eca1f81f27ab60ebde6bfa0fdd4cb9e65376069390f93d06d0c3f15ed27b9257b243dad0d2c91850d96efa41338426861223faca75c929335f)
(br 175
(br 163
(k 6 9 0x11bc2bb013a3b0a3785762341ea3b0f0aeebde3cc10f1db4c7bb007c300bdf8e660071eee3cc2bf05a477b68c37610cf4af0133c7cffe3)
(k 8 11 0x3f0a0242bb85de180f95b428fe83fb1f5df0b3869c5955901d2a9f18ddc0b01023611959b86ce1a4bb67c30d5902c30b7c9c58c750873f933390e1c37105c8b39eab8850d3199c32c2800818583dc805dcd0802cbc41d72c2ce7667d82c0b0715d6e7c24003238ee24885802772331c71c52887f2013c20e729fca881fe511acb5d0833c70590e19e3b788c759358c7597123678d))
(br 112
(k 6 9 0xd030f4685fe1f55f2913eae27d7c0b21878fe803af9da541c50d7e7fa49c0dab83448a18357d64428681b85b903403dc8d9d8031b9f09)
(br 94
(k 7 9 0x65906c243b80e236710e532a031a0a40b238d31827870531a6b2a02cd4850480b8535a902d440c3c0716f444a838db3e4e235c40f7332b46d0ff4ff78b60d32adea66199798ad43712ff295f)
(br 85
(k 7 9 0x61199ad2b0e37cf43bb3879652a163b8a49f00848770b008713504d4816a21e061655c870d09529353b8290a02dac59710721cd6be64280d2aa2031a0c3d3c20a51a5ba97113e0e01cf73fc0083acb681c4bfc3df4407c9e87b525f3e31dffea0bfd553c43d08ebfe9e3525f329335f)
(k 8 11 0x11e29842c8727c0cc61206ae20b1a4a803850fc9c0182948fe8050300c2cd4121e1e81ab24383de91c5dc2d9c11a0f0fd2599509c12c6ae30c2c0d8d0f41e81868933524cf4157c02806166a1e015c48712a0e9fe9272c90e174157cf55c0162f157073b02e7c24006ec16061858c050047a16e295572547193eee16061e035710500f084a9a8292a03016d37c2e3407bb7ddeda0eab60701e3cf8c32ad81fa43f29bb5f515fd))))))
(br 122
(br 177
(br 151
(k 4 6 0x443d0102348c2bd82f185670f)
(k 8 13 0x3084e3d0fb0f7059dbe1d82635c74273f27a142266623cbe88670601f5217f87aa543e49c13f084e1a31f76e11970f712a4e5dadb391ebdc0f0087e4bbff8cf5e1b830041ea6f9d84846d487c8ce1ea3b27e38f309cbb5709c3c4ff386ed8d2a17b96d060feee4761204d5cf4950fced49d9fa4d703ff34d70b7c2d707bae66df61983e4eb5face0483fc3f428792f5a03e650a3eda15aae7a0fcccb7a2260220fd1230020f50907e6a31a0fd58131180885230f03b50a3427639477b))
(br 197
(k 7 10 0xd8f87b1b1b9064a8d43f7b290d47b87270f0511af68321c9c459bacab81d5909c520a0e8d80a391643f3290ed1f51b4293d4c6888694d91ea1f5418d811df0de54a65c0fa34220f1b4d93846f692ada52278501)
(br 187
(k 7 10 0x138ae5213b5c572543ca4d42743fd0e0a1f1d4108095ca6ed6c050a32a63370f57c0501bb56d9104c2edaf69cabcb87a688a43d013715a7abe026522fa4405393db557052833f0377295270f3305937ad0143f910b73505750de543c2cc88917b051f8d)
(br 172
(k 7 11 0xd70f44e1d6144e472d83e30c759aad05972f3e10ea4a91aea530a468ed2a4e1d4143eb60f4ba5705568063f2eda22c9c8b1366eeab607c8449b1eafecbdd8520ddd4149b00c5e6ab29970830f707c8eee40f95272ac02d7805b5355f3d33)
(k 7 14 0xd703de3c5917cf43b4a9383a6100d1cb65e7c22b82414bab08d414c280187816d49e34016143d5087d40782c2dca46d4768e1d4156db4271d56eec4c81e7b049fe885e62ff4c96c3719c4475633f290b599570ade31f15f3d03e49ccc63aec9933e303a6eb24696c1f9726446a3ab4fcce0c01dd9ac18ccdd4bb3961014bcca4176c2ceffe95272b)))))
(br 172
(br 87
(br 81
(k 6 9 0xc8d01e8d2317981e28df319b8035fd4887805df8d710cedf7101f2f38f96f81d5886716fbbcda01676ac1c979842e20621a540571135f)
(br 39
(k 7 10 0x12042460a0ce460b32d20261c1e20dd4720a77837711b57e8473da06dcd056545942b909991b004a3b54da3b6a172deabe7636a0dd41c5f01d71570424f148ae6bd7c1dab0500a695f113d)
(br 193
(k 7 11 0x23cd82d9fb97f4cd35e86d44e643396bde479b1b48e2fea7f8b5990fde683c1809a5c16d40182cc8057f01e0a09991b0751a07b8cd8091b11a56097f2d40f2f339d7c141d94118d81f361d83938710d45ce1d7af828055f113d)
(br 235
(k 7 13 0x114890ebb0786cdf2da5e6c0504edcb609990cf56113dd1007315cad8559e837711b212554230dc437c7671d11aab2106ee2ab1d8b0f45097f83ad828ab1b1d8481d9b074f445944a99ace0a194143e1b7341d6c071d848125e2d92e991eda908a19b1e88c1836d48eee4676f9181e079527)
(k 6 9 0x3ab2340626c7b6b221e9c9372b8a13865130dc6aaf1d15c056521b57118a0b318890f1aab0142f0f1fc0d9082c681cb3b7c16adc4028f4375e0846dc43d254ba2105695fe9)))))
(br 97
(k 8 14 0x344d11f59700aae00e6536124e1e81336b6136a2c51d558360d33abe7a9b6fb110062f80d3c436afb494804818fa83803053d00e6c388febe0481b4871053d00a1e099b5121c2fb150baff3ee19612060e3d16c13363a348695f3d0950baf0ecd88afe826f45949c38d9664659b5b0b6ea0e57cceca520b6775fe1b40cbfc1cbc99365a20de6c7abfa0266e3ee5c118d8f4119b2708f2fb054c85f8f0183a227a254653a8e9bcdad92a63558711b02af8be09032921)
(br 102
(k 8 14 0xb0a45fe7103dc8e670bb500c7611665b9090116f91aca86537c91e2c1f372558371a46436a0a00fc9fbe385123878d7f21c235b417727602d1d1a82120e208ac87017727621a08487b11c68ed2a38a561c143c00c2e840b419c41ec340b0a10aa46db405d09ddc8031b088671f5007560d9a445b6d46d339d91855b1c6cbc4068e80db4e2823e31c3388f42da1f7c63b48c1602d45560bea252d0b487d85f699d6d8f07c4607b88091f90b039f)
(br 112
(k 7 11 0x27e946c119b09f099f95b9a265b5990558199cbfc8c01f6a0aca0157f4ce2ae20fe15038f90557db4a4131c45ff0e142d29b652843fc8e0ab60117f04dac3875290be1fe235fc136aca0a028243e141042c70d0918ce3b1a01efdae204858fe2084f0d7f8fe3682c269476e28b606015c46d9fb39405715f8d2ff07)
(k 7 11 0xa13e17fd7e918e41664b53d06a0a4717e7dfc090bfa04c7c818dabe950597024195c42995b5058501c6846d3626292b27c6bd099c244bedc74419dc4d4a6d4144cc7d821dc4d4a6d4299fb703fb1b0f0915)))))
(br 177
(br 97
(k 7 9 0x26dc2208ba13c6318e2cfd223cbf42fde17701261ac8683fb071c4f55c13cd81c092c9f87d483d8f300ddc1fde79a55643d5700c3fb208546b2cdab3848e81e410e965990071e6e907092c9787f609d84f4c60c27ab3be9511)
(br 112
(k 7 11 0xfec3ec7f59c1109d3c40f2e4c695111fd03c3fb673190a06131e60221e4e00f073fb6709e90da4715057e36d0af3e28e0e0ae890408879fc9c2b87a80e761c2360e829f097b00f990395a468138a1f42f69559)
(br 102
(k 7 13 0x4fb6d88f83eb28d03b053d572d53e106641eab706c76c419c761d3eba2b80757b900eae7615c1d04039fa9091c4e300aaaaff0167c6bc421848fcbdc19dc7a4b39b523393edaaff0fcc7d46d57f8834a20efb90aaa1da7cfcc3b4f81e6883472148201cfb6cf8bd823e67c57f43eada1f9b3db8781d5111b8a61214850f47a88637bee23684c6df4acf8cfa89f8f52343cfcc7a3fb11)
(k 7 10 0x33ad0c66705b5208495a0902c687a0999e1c090250c9b310ee593f911dc151c6bd483e4653b4ad68ef3e1a3d80a098500a42e6d487167130827767b706604f68d8775f743846b3320249fb424ff05601a7e9af0cd80a09857b150f))))
(br 182
(br 102
(k 8 15 0xae16d948433b8a0c3cc0a5c4bfc2db8f08112f1bb1f50af1ea00dc4be6a0e8fe91a030681e6a1fd2346a266347f78e3cc0f70fe8d4a43f4583e40ef607acb68da0194684ce1ae845d8cd859c0feed945727d83afdc9d81edb6847c22570aed646b39d806c841443d486c682a0d484143c1b3488846b69ae840fa9f9b3abda9191a0d06abe1aab8281c5706dd835050887ca86d5f0746d5f17c3ee3c0f61adabe022dabfc73a0ae3ace5d8fedabec20bfa5f60f90f039f)
(k 7 12 0x8c7d866ce369d56c054881d484157d6c06cbcd7c45ec0156c52da331b466f7062d8c4077f0aee24a918aac8b606eb6db3e122d86e422f8881f5612f83f2fb6f82fd755b5103adaad828fc842bdfd7c44d41d01bb82ff1adb7c0286d7c073e1201147afb487da74118eb7c115f6159bb))
(k 7 12 0x5913868292096434c4291381e8d7b0528406dee3469027613f94fb428eb3a54447f00eda3303f4446c88aeb6520a03635052115eab91b132360a431f01be435af03e58ee6d414857c4f93e1db107abfa0f45ee0f9b52fe03d0f9b52105570d47e1f0652128da814c6caa18c646cac3810dadc90dec232ba7c46f4842852fb9535050f2771)))))))
(br 112
(br 158
(br 125
(k 6 9 0x156372c8a82fa180cec591320cb3560e164542fa1aac29368183dd80546c46ac1cd8794ab334327)
(k 8 13 0xb3fb2ef9c36b4a14856fb2ac1d8c07f61756c202eae359c0bd4fedce0abe5582a421a24f56216500cbbab070075a27725f82a361987f6c2ba0de6400e398c1d760893d585dbff38fec0c0d93899331315a2a00c2a21e88d93b28c25f17d0c01030ca364e2f8cc5f61184be862db7e4dfa061d35fa6757760f722ec1cbf03c4e2bdd83b380a468ae0a0ebe1ea760178b291cec1eec52b281ee17f50c067646d58393a081ec2d84beba210824e8509841276501b3bbb07034d))
(br 102
(k 7 11 0x18142c8589f5b5d11bba0ec1437a2a58f510c7b31d58781e0783e44f14fb82b36ca0a1c82a4f18301cd79b28add8461e36422203422ca0f90367f65b5d03c7f606036ca764a9cc5f86cee7cfcc0282fb09f98d9dc7882f9d81f9572fd48d8380e0d32fdfcf487c5946ce50c9410c1d52152860f1a022c81fe87d46d0d94345587b8ba0d95b5286ab65117f)
(br 151
(k 7 11 0xd3fad95a562b81f2d10d2502a5601f2b61a4aaa00814db9890a4a1a011950bc50328885c2b0a344c30858c501089b8c239c38743404584e2e71ab6460617301e54dc4a8e861850b0d31022072c20ebe364a97c3494234e5cc11951c441034e5857dfd0c509881b5f11ab)
(br 116
(k 5 7 0x16c2ec1cdcc459ad8015d088ca075b39002ba11bb7f)
(br 172
(k 8 13 0x2fc0d1bada1416eef9c5b3702134c0fbc5bbbe70331d216345d91b0c42e2ce6e0a176b6ce5d5585bbb21111526c9b470731f2672916a1e11850b9050f1b838046e6ea0737055b19022162dee4221a1fd8038701cfdebd40566cfeee4ab1105010baf7d78bf03dd8e8b68500eb776043deea073971373105b7505488cb0a01437650ccb602b2d78b8871290dc22cbde833909b5b37076ba4311bb7f)
(k 7 11 0x853ec44543fa185b7f26c5446ec08bfea8e6d1178a7c3f88da8194356f44752a8eab6fe19032e8ad888add9ce110c9fc7f044649614a4e7088150f19045fc039887c86205b6723affbbefc44e4098a9fc658508d7e11afe4c5f71390e35a5f9c4e7bc02846143ca47f022ffaa042222a7f39837b))))))
(br 102
(br 148
(br 174
(k 8 13 0x569a22ffcb80f5ff9903e37061ee03d3ed320f8d8abd32d5c4fd9433daaa562112c42433e98fc58360f4682423be0fa932bfe0543e0c1f52ffbb839430e5c4159502b1e4702acf34f12e8478e0c0443e6c7ebfaca4b99552024fc2362329c82f80888a867d30ec247e2eec03cd5541b1f53b96a11eb6abee5d974c89a3ea1ee4b87e11b10a8763f176e00934731424650dc827f6e7fdd7f4d46311833c7be9dcd8da9632a7e1c63473d30e31a1a4ac1b23d3b51f0f9)
(br 159
(k 7 10 0x1e2277074e22563fec4110f0f73845f2ff07dac95678b0090f7458fc8e25207ce52a360f6761e7ebf64390c61187b43161c8ca53623be1c47d7e0f82fdc8887ed52a362c51c1e4ab98ce431f3f0f9)
(k 7 10 0x1d176230e07c1e0edd84819162f9f9162c62ee44bdd9d904240117a8b11c95b0889e88f198c7b9031f006b11f15f62c7a607d0c3c158d4640c996ecbb07959760f353f5f03c01078c762d200f4c5f0103e02692fdadc80f5f4d091855613c59d2a3a5687295bb5f111b)))
(br 155
(br 100
(k 7 13 0x852c87da82e47d6d4140527ec4f454dca7c4f9980dd48d36769b923b106c8201cf9a879f80c9fa343c44d9688697ff0fe2c691b54b68e133b4aa5a200e3ed3f23d8fe516018db4aa5b4031161b6d9f9034c9358fc6da40d034fea48c0506b7c0fcc3c2c0a0d670f5b50047e33dfa086b28594042381df80b0f3f9f1f)
(br 94
(k 7 10 0x22dbec0dbe3e07e355a215b40891d687b8fe236e4248d1f07b517c08c2d840733673b2343381cd41fa187b8780e70bb9be670f71f4105545c7b68a445999171eef07b822e3dedb401298f903007bc787d46c24febe3881dbf69c781f7133679f)
(k 7 12 0x6d699dc18c869c18041c0083d4eeb4241100c047c7100c8d720d1c6340180b4cec1f410f0c633865a6d2338587d82fdf9a88e740a47c221f607ab1872be66088fa11630fae2bec21fd8830ec3c250c02cfd5a61e0dafc047c0eec46a2c44e200c3dc20c0c7c0d8f978918e41f4101df)))
(br 92
(k 7 11 0x92b409655fb830871ea4d08316136e001e997ec4f4fc3e44d0492a238d00f4c01e9895518d2f8287646ca85f354d34c5fd3a74d94e5cc329d87f6595ad0461d590060d3fd306a05069f8fec90fac98ff290d4fcd323df41f23686bf3e4a1283cc953f312a7e64a879afd904651dc128212a4aca0f95fb3506412b20be1a81cf836359525430f)
(br 78
(br 190
(k 6 8 0x3bc3c5a385fb292b98222bc1817897bd2bb8439920c877e2bcdb281e88c7a87a32d48391105010011105578bbb0af06110231eb6e259f)
(k 8 12 0x1cc947c25018d03e024681f2b24a1a12ab81ce2e34a40fe459c1611d1ce36fc03e4151c1c92b987e14182c216b23080d651d87d8eb48888f507edc1f27ea0958bbb7f0f8083e7f03ecab70aeff165f625404823fa1fdbf164fdbc7a87a1f0f91101f731d918e4bb9507f6fd572fc7a1f21ac7acf92a18468f8821fd093f517e1210e2c7d41f8510c3e40d21c7a92809026a6ecd307e4261c3517f86a161ab282841091f0103))
(br 71
(br 183
(k 7 12 0x1e5623284bfa6698fd43e9fa812d31b8303fb1fcafe9f424433eaf843090fe98080c9fcafe8653519be87dd80e410f67f1ea1986d8b03f08fa84bbebbd3ec0fd7fc9f61efc2e76e34d5ef1e6699a6164f85f9f8f50d65f6069e8ddfc8d35fcffe31a623a8d08b70f0374dccfe43300faf08fbc7b8cc1c0d8063dc67167183f5fef1cd3ec43bf657d25)
(k 8 11 0x1d061b38ea566c39dbc6a884a023760fadb9582c4ace0b2220f0b2220f7fb3d85b9b081e1846c44b70f4474c024e83aaf3316e365b97f83d0706d161e83dca7c7d584957c00f427f63a2bc41afeb4ddaf82fdba7043d0f50016f505094028b19b06a5071baf5f3301ed61a63a5751075aeee6c110deaaebfa02d64bb0271c113d1d671f5761fd85b996e5b99833b706d5fe4a7fa0bfcc71ef1afe92e2ff7dbb5f615d))
(br 64
(br 183
(k 7 12 0x7e07c0406e1d3e4a1ba61284a06da9041b6a40db52087c896847e344f80807ca1cf928438b039e83fb1fdda7d357c082da07d504bc694269fa83e03077607e4044ff786717ba1a86ec6dcbb034ad439f25090092fb54858340497d823b73db4ec61c0d13404b6a0859a83d858048c0d01f2da173e10ada16823e0166a094103f1f0b9f430f)
(k 7 10 0x6c45edbe05fbb7f37c7c4403ab82203d487c6c94e40b01623760be7e6ab10f410da0f950bd8308d834759c8f32f1425610c24a1abf3e0e21f9e281e6a36034fe5b23ea4a43a7c119f1094fe487d97f95))
(k 6 9 0x7d5cc3dcdf50f91f37c1169b99281f20483846db9f87a087fb70781f53fc8caad5ffa9028031f500c6c3c96540f8885100abfe3601652539)))))))
(br 104
(br 142
(br 92
(k 6 9 0x58f7bcfa8bec34094fa8becf4344a6650a0a12a46b23d0be0a07d47f51ea650dd10c9f8160663fa260f50d957c5b87e1a3fb1a097f)
(br 85
(k 8 13 0x3c220fb80323290a43ef3e61a00edab2770fc4a40100e02be7ff21641c521641db429e19f30240c2141c047359238d07e3ee004e6140d45b447252086fe12234bd41f050115c027a0eca0191a23e10e63e24ac389f29f4a97981d0d256340646fa00cf74c59164ef0a429c60e3ea03a169401cbc486ce95d70b470a5cb1f507c0a39c141c0407e643410c7d41dfc24218eb7ccb2447286be0527e435f09f3f1f5d3033d33)
(k 7 9 0x850f290d1fd11b0a0209003097f2647e1a0bc6452a0680459949a60e7a73c2861167a3ee2386d3d611842c1c15e7aca075f3302c6707a120ec24aeb8676100b5e095f335d07e1f57cf594699e8fb843d317c040b0907033b)))
(br 122
(k 8 15 0x234440787ac181f858784fdb1089bac8016ac7c6e0e0217f4e619857444c1b889083d130f4841e898843dcb76b83e554bc6440902a091e87e4feba078240c05404dcdf07d80c3c8c4c373d816b23d0dd3ee1bb4c165ee1989848110f022b2588fdc7f6026e47560442a36049b8bf67a436a03e35621012c8f4e40d8143c658080aaa6e1b90ca800903d383074701e3576088077b8306e0e025911aa201c0416d610dc8161ea13be2341c0384b44cc013847d4e17397b73b)
(br 157
(k 7 10 0xf4cc08808057b0142203ce2a0479c022de3cef7062ed076211066b9b101e7c55999c87c9e9f85592e06360201c04ec02bd8ab05074063602723e0384c420380e085b73dd8c0fccead9c7382af87a8031f001070300dac4e99afdc80e6700e0abe1ea762f807e7039f09)
(k 7 11 0x65b5df970df131da7c1c24b71d822723e0dc84220900e6f6a1c4130501df4536bce2a024e7d103413627e048a837b10279dfc048a80aa84f83d973ba57f2d43b5fd3f04266722c8120607aa8a85abfd595403fe95fc113f970fc3f3d1a2ca1266088224f1770456404594ed3e122a161c80846c7e641163642725203e061e099b1501bb))))
(br 108
(br 92
(k 8 12 0x5b8ca4a1e9ce256511b6e2f92948284a827da4a16d30310f31fcf887e008721ad28692b2c8829135dc941dcfccfc05b2bff382a3835412684d00b8f358fbb731041d709aee06a5efae831f60712935d7b5b7150c84d09064a4ee4a1e6981202134ff9c290e1312338535dedc0e67e45fba5650cd657080b6547a5131b5a71634d1c4ab6c7817c2a2054e085a3564348d01230247a291d43f4d77032573)
(br 155
(k 6 9 0x4104831910243c03058fd283db53ab686d291e808da9d5b4b3be0f9190b262191647c04af86be7cac8a4d74167b7bf)
(br 85
(k 8 14 0x1d42d8f9db6e8220ade6407d079e940179c5417f9cfc2c859182a3f036d0242c859187e0903a54d03eb6016e25f4d1cd28ee2fa6a543d39e107359a517d352ada11bc78e29235dc36b859d2a0529f98588835851ae6b2460082400f7656f13f9ed0078c534a3bd949f607dd49bc6da0e78c7f2091e86516f8db41fe177df90da0f80e3f4d4af08fa8293bf0d7f88e388247bc629a5cf703250b2ae0900fc51be22c20ae7c858a48c290319)
(br 78
(k 7 11 0x826d0770f91788f9041ecc47b1f0f939bf19c7b2d49bc6da0fa08ce0951e643992b68e77eee0f8dc309281fc52a5842d0e1a19c9427cb3dfc6ac86136812c7b9dfc694918620ea3e0238af80a018d04928250b2f83f312a47e4a1a9a01f770f9311263e258d0957c01f9d3482137e1224a7a0fa08123d20bd8b5ef0944d736d024828fc61cdb48722c1f25514777d303)
(k 7 10 0x16e1e82694151f8023eda01c243b8f9c2836f7e048c94a3916e1a2fc34d40f4680948ea06804e5dc7a0bf60f72124a017a8483f0a083f390e483c3323f8329887ce43e4396492e9e217e3c73972f5b7072c92788731f8db72f7bf43)))))
(br 114
(br 97
(br 148
(k 7 9 0x1d0040c01148fc30d9c76fcdc22f447dc3f55009653bd2d084588809c8111fd134d44d0901cdc8fc580c18d8e7d3268be0303d34d400e7f4c4381a6848618eb3b7c695f1563ee7030105)
(br 155
(k 6 7 0x1d34d5f2d208c7c4d3699d17ccc632c4b2110cafb081e60973801a904603a60097dc01071d1f03)
(br 92
(k 6 9 0xf992d830afbe9481486988521e14808093f9b8ff0e2c600f51094103770041be998809510d44d9aa7e936a2fad30f65)
(k 8 12 0x671d9b26dacbe0ad7c15b1c0fdc1cf883b3b081a069883fa596fa54449b0663ace08ef808e22b81d693783002a22f86352fa0587202233ea0119f1372b0cc37c508da4071c0de0c2fc1beacd44b30246f063a26e0c7e2f50ecef4a2326074be03a6bab60240b3f0f07e1f520240951837d0413f0f04d982080848e89f0f848043f024021f1b41d30fa3e986a4b33ea88781d1660ea3421202506021f6a43b7eebe760379c04c9a44c469f3812d31f015b03))))
(k 7 13 0x16c0565ee0ac2c4c3c0d34210055b8d0acea19b68ec3c2dbeaf81df8bf030bf7e425517e1e02c4c4c87aa818418b0790c7d8d7b303addb89b0f007137d01f36aa022c8033b7d19df0844bc594847e3832a843809ba0c039bac8c89f55004ab9f22a8aa4600123b319e1198ce4fafdf9497eee4f83e2f94b5efd06dc0fe981f26e880f063501bab1f0133e739))
(br 101
(k 7 13 0x1428e761faa82381838082d84c1c24623f4d02c071d05bbb3101c0741090ca3371308785b310b677208fc68038f864413f2f72a878b74d0343a8212df60618a1f23a01b223ad616cc401d06ec24070caa27e1e074207a4a720f61e7e064184739430fc403aecd48efa01f39a47617b035b0640f95d83c1f987c8e414fc842d91eec051fba87eca082423d3f0f9555fbf)
(br 117
(br 163
(k 6 9 0xa9109e864015f4d468978a7c028cb767a72864a00db48600a8e4217f4844a6b065920854d5d8821ad8c28e737658abc8f175106434739053d3f)
(br 73
(k 7 10 0x621a0b025471647d3e41f6d8d0590d3f551c43a389642c398d0748d1f01a3a4a469fe1828b085861111d7b4300ae22b844743f8d2108d3f18e181f1b03d33c3308283f1ae2005c30f09fa90d3d3f1521a3ed20820e620046a05070156c7c2c868b2410f3f0bab)
(k 7 11 0xbdee3a62b823c1bbc84447419034d307a192870dbcb85ee0e0ef1a0a0d5b1f0189aad868df2095f5066a1b47dde34410fb8cc3cfc0516c11f0eac7b2f305d30792e07f523e0d5f42f377315b0d8f9031b4b2088e83e5500a7e431a0955c3f35eac1f18ad86b58b60d63eb63f0d0427e252a4f677208fc686d07042076d2089f3f3773f0f03a1)))
(k 4 6 0x1f1765b031436d07d33f)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x22000300800002000000000000000000000000, 0x40000008080088080000000000000000000000) :=
  (br 131
(br 102
(br 144
(k 7 11 0x5b919094341d485c445d8a24074583d4ec9a32289f4751d25570426f043724333269f8010dae81b8bb1028c9521735206fa10c0c74957c2bae81d8bab906a407dc0c95f417dd5c1ea76411d06c3b2510694fd48b0b8ac8424230de12c212db41a611d0049078312c30e077525961077520b6a7ac3c42dcc0d02c3c42904b0b181f207ca1972024d5f11)
(br 168
(k 6 10 0x69e110447cd11cd124639072865ee3a994ec3b045323f75172d9282e20bb83ee005742f1b7f1006647eca2d09)
(br 174
(k 8 14 0xa436063e043863a12c6c9a011b0d96245ddc1ca5b190b8e98721a8720fabf5ef930fbdc4d4fc1c6bc7169b917215f1345f010946c1c9cc8c9a349ccbe0242223a838dc92e33079bf888b3adccc8b908e29aae0023ea17a908f98211f31f918c639d042c673c72f1156c6da08624be2bda87a80bb29088b1f51f9084970b8fa86ae65e2084b40e8b05d95b40322e9f25a0fa838631f58b0846d01653b1a64201c5c018b1f90e35175858175710b4b68168713720043521034d09)
(br 180
(br 158
(k 8 14 0xfa7e96e2f7c703f3607832c8942f10447cc1f51f903eb1fe0bb2b6d7983e286d45e643997883f9b11f31acc6da1179e6212f10423e072f723c591f3b7836920c8f6d364e73200f1d7c630665eede418bc43ea0e20c7cce60ba1803c75f8b0e63e607d57c333997884a3e78e6d2180f06ca76016da2e22db506322dd32691d1f03c4664b01c3816044ec2e4ac3137222ec40e079b645d0400db403c75f4d)
(k 6 10 0x418f9b58c7af5031f15e25abcfc4ac7a61a8c3b9158d46421042bee329a01e2763943255f0860bcbaea2e4aae21e7d41a5b475bc08c74858407c3ed0c5a217310c0d2661f672b9215f11))
(k 6 13 0x1ba020607e4c622571360239ab8990105d5c570f5b50744ddc808112d558176502ed6895083dc906890f5573b268ee7d0075fd1f3529d8069700c036b8b6d41090b)))))
(br 105
(br 177
(br 173
(k 6 9 0x1be8610ff6f506181879f84881879283b61115107e3d1101fe6d5f71d677721fa80f526141091ffc0bbd67613722a4fd043c3c41e8c8410f3f71)
(br 183
(k 6 10 0x340f96a6c250fcc835bfe8acd41c41a59063fa61aa4d4fc3c00ebee3f2f9a903d57cd3f61f83c3c41f94185bb92f9801b9eb6d1d09)
(k 7 12 0xb9f4763a120745d5c1e0ea5e26d3b3eb58960789d81a5718645440eb09183d190f826ac558684aae0788782e0b86ac5064302e7a3f0f47d4308e83f42fe23f2221f60963a120745d5c11b7987ee21f8617e8072fd2f138db51e1576f1efad6ce3e99c711c7a4fbc24d8a3c620d44e3d21cbb97e96a0ca6b681c88812115d5b0e27e089ca18190f12d8973)))
(br 172
(k 7 12 0x9703068ce4b81a580601a5cc80648af8bf320957c346ed21c8091711ee9f7045beafe3165b9f5d464b41f0245c09876db6e332e0ab21b71f1285f64fbad6ac5e646c6b19c096b1d097dd090681cd83a2f86d750577ff695f11170392445da57c94971b83ae3b1d593a2e9445d35695f193d)
(br 142
(k 7 11 0x2f9a824573157c2dcbc4cb724d0907044c55f3f03e42a9f81df40377050171fd03344d10f90b9a81b99090d011c135b081161630ec190765f743da8bab8611708d9cc6223a28874479fc82f1203ada3317e3695f3d)
(br 122
(k 7 10 0x786e2203e0e198d807361f20897eddf4598381bd125c0e3ea9600e3eb6e5ea15c140b8bd46c6f736a05e5c0dbf8db81e1bdb83803d48be5ea0a1ea0362f57f1b706f6e0f72760196ebe9a1211eac0747b87e5740e8ab521203a9676ae2e162e248958258c079c8ab8711b5f213d)
(k 7 11 0x1e7e0f8c66f0601c575b1701117892303731b703cfc57088bc881d1139770c63a0bfa72421063a72227e7a00f172e3e842de76e170900b59c39896111c13581a060031b070915e031b3f5f4d)))))
(br 112
(k 8 12 0x45b28b82414156fe2320209370e403311d426abc1013a239194ea620a066fe20c5fc5d4009c865958cdca408ac86208dbf4cb2fb188c80847148c84807881988041d45c9462b22699424340dc644d8cbdf67ee26dd51c5c0465458482ad825d10240937191f70161e0dced5c634115cbeb22095c630bac23a6e05d942e9b8ab3b65b926801a3e1984610b411b167a207ada956018932f16fd0c65ea5fd0cf4eaee419c9954ae1ea764d050907)
(br 106
(br 87
(k 7 10 0x328b6014bfaeb2e06d8c71672fb29b25f057052171890101b0165065d1b9b500f1207897d9433978b8c18b7881e22312ffe07897c3d4ec24c100d6347338250c56c36243c408cbc472ce0d3675b16f3ee47ccecc828fe25c5dc388c88725559c55c63548064a0b09002420c8864a1d415c6a57c21af8d2020b113d)
(br 90
(k 7 10 0x5759048145ca18630e9d848d2cb086beec2ae7a078beb2092b152253d19c6a412c878dab503bc60e8fda080eabadc33f18ce8766de206761575fd5bda9d848589632d9467196253c41482348d372258d8359db7889b3bb50b09d3)
(br 96
(k 7 11 0xea0ca32dad2c488901756d005217516f12da4c97c4c3fc00b4dd40f6d4008427b6aeb12da1d7b4ed5f01898fd9222fba82580cfb9a2de313b21d5940180b4c06c38023a0b01b788276a3e600c057c571182c092b1a4be0301893b)
(k 8 13 0xea618f0020aca1d43fc3acec787eda0480f8f9879da9d859322f80d948226e24b241044f6940ee6424820442cf43cc18c442da60285f0517c44f46202ea8e1a82c77001210fc8aead03e4841115ecfc6ca96eefe212f4c0317da4034b010ec2664338887613360a065d11fd004c63ec2c9293602d3e726c16015a8ec2434090afd663110a903ab00642135f017160963ace34afd4888086a5f22d5c12321d55d5203e57c231f609253d5b))))
(br 104
(br 98
(k 7 11 0x670d2f852034a714042f8c89461113d0162202c3564069480b980f352a386e459e9323d015b002c600af949d863470011f7f14d8227e117128f660047c2208929fbad8220d29770370f11134c114b14bb807c44c957c0587897c44f4c13883d255f0133)
(br 71
(k 6 9 0x2907b627e01994035a57c06525b25016c786ac81bdbcb9169b5b011f29404c06be7a661ecb8835707e42e969e86f3602b62919)
(br 188
(k 5 9 0xfcbfa0f49694078ddf4e60081316ab97cf416d5cf60e24010262d573db519)
(k 8 12 0x6af95c940957dd5c64f41fd4a941989d886e088b13d5f1f10f58c64971f82629250442d8082201b79a7c85d47ad8a5dcac0f0b44401d31fd1f0f4022d83fc1133066e22dc1b79a7c81b011eb182f899986f2e004dc29112d0026eb63fa33137216c9411066ce0301190290d250aa7f622c8b60208b6fd5b013f70295b012cb98f87a0f452ce0301192f105b0b1f16c946e00e982d0b018786654ad874078858b63a1f616c2dcc1dc1118923))))
(k 5 8 0xc43f188383abeaa84c830dd2d320061aee7eb63e8120a319b8382a9c4079eec65f29d5))))))
(br 155
(br 151
(br 63
(k 7 11 0x188b63f7e058a63fb4982161a5e1e83e20fe583e6fb5f9a8d823530b10fb118656ba9bf690d0e452a08efac2308e3f042c9c06b4b1f1013704e91d8a99a434182229652a0c3f38a712303e023e20888d7e71691b02451259d8a2eda50bb161187c47f4e29e2068621f01c10b15)
(br 163
(k 6 8 0x5ea36d38a047143e20a6fc1b2f5698f0272784e33627a0d013827113f4e2d2048397f11e51b61)
(br 133
(k 6 9 0x354b7f1038e8c8e20252c7c4041633ac53091a99a434022091f14b0107c0fb1f8a4b1f23531b)
(k 8 14 0x1b8f23314963a0ec3f6c20076f10aa5808e9610ded023971b56c5e3c2c3ee280d8dc7c4041b8f41b80f6be8ea5807a46fefaa6c22743f52f9b95854c0684edb8e3a06b4c7b581a8e88cd207f7d1f6a4273f50e8f9f583ec2c0397f43a1ddf858539ff6b9f34b0b10d0fbd646a60ec3eda40ed3e61f3eb0d07613cf98a23e7d61e16c2058d20085ad8a406d3a61235300d27ea43eefda42ee0a4400df9d85d681b0d674c2461d01aa90fb0cb483b8b0b278f67))))
(br 81
(br 112
(k 6 11 0xfe3f8145d0c03425ff9c11ea3fa015b096ba2a0bd62c337527050bed23607c47f692f50088c344402b48963e22080441096337)
(br 102
(k 6 10 0x3f8215b1c5845c008482efe8609d03712963f41065f24606fa7ea068eaa61ace203230f880db80205211f18cd20c6771ea2f80484145f0086982691b11)
(k 8 10 0x67318c9b806809c8a6fe6f98c64440b63eaa63fa01808ec01809c8f81a1f0e2926e03e25eabe2218cdc63111939c2218b9ca91f112362246a60f883e2059d0220a1f58c0571374b07c0c04541b088cedf0182811388711c9bd49ab18e21f107c53a1a86d2d8c352745f6d21d483d2f94e90818086a0d63d44029ad9818df89adb8442ff07f9be034f900d3f2992242f1df07e4c29d67a98f235317)))
(br 71
(br 221
(k 7 11 0x1b848440da58082f59d25e9b1809088789440523044d77e028dc28ef97c4465a43187f8962252d8c0fd5bd52dadf43598ebe4e7015e71bcffd7ca485d63610e71f907e527ac350d4bf58d2d44311fc4b3084f381ecff8125eb3a008c2121fe8337c10b)
(br 231
(k 7 14 0xd405442c0e5eb2f51aa8858bed231863510c7638216c2001231fc10bfeb0d0f1030d30f14719d0806162c216002463e073fe23edca1618da68544630f11a4695b7280487a81805c769d35f8f8917c11b4da63c5f34cbf1e01e2861fd303402473fe07f4c5f869ce1f013791d0819fc8d300b1831a880fa480e0cff8c6c1a10b4b)
(br 211
(k 7 13 0xba17822243e16025fc47f20588e25a47435b7da6d211e63ed63eb3846c105d8e242ebe47381e3e1605e082e8a91e6899ff0baf9490dfcf71d01f07e85248c11c8e085b0270fd838fc97f073e6ce1384f12178f99fed420f8fca4f58581aaf981f935eb0b634b1124b1758201cdfac2d9c0c97aaf8095d6361)
(k 7 10 0x35b481d690fb0449185e083c52407da4fe41ea0f13307a37c7c147403e3e6ed7d0eb58244047c01939ffc10b4b0c413df83d5b1735002de27005ba2e4b8fede7f95fa0a18ffce0742c0b6998e35010507da9bf0d1f03))))
(br 61
(br 221
(k 7 11 0x66496292c5f0833fe92035e38f8d860909ac7cdc04109b87c152dc40a68292d61cee25f479981517fa7fd1e82933a06a82fa1a8fa5ebba2e87f412f50f1c506ee21d4ddce361c5f420a4a89aa5b180a6b09d49415f01aa7e8f98665e372390a2c696323598cbd41c905245f337169)
(k 7 12 0x692486707c43d637d0d4630f134c4c781f11058df5271411c7ed8c18c1e62a6e13e4e15051f06ec68292960e45dce07a2eea9f284ce831e04149eb72b88c975b191f8e060e4cc0c62a3ead1414ffa48ca13bac7b4c486333071010798ca0f32f37738376341494b9d))
(br 51
(br 221
(k 7 11 0x32d20c858ad691f1a427b91187c6e338bc4eea1a53fe7c3cc3a90d7c1d6249f645fda9d5f65c0be5e2eb121a627647f10864f323a9eb38b8a60b046a66305e28bec2299a40893b0ec80bc4b78651f707b9e74a0f33a93b380f36f0d91f3a53b89fe1e64e06d4cc669154941)
(k 7 11 0x3be7989f2dfae502c632242c7e593322fdf882225842f9ace8b9e889224ee1f63589e21f6d2e57f139c7f3737c7e65b4273f8afc1d02e7abf67885c79823350c66b3a076fc4602e9b49fc83a93a09323d17896701f6b0b2fc7f3dc50a6c6af9617d0d22a1f04e13888ded40b9f0f30fede008af380f36f23fc0b77224ef4a3f879938a50d154149))
(k 7 10 0x963e6ce02ec20fb86517074b1f31fb37c4101e72203a08f9b19ce4bc4a453e18c3e6121958dfd0585f4150682a6e4194a03e89b62400e2ba23f220acfd986e0546f1a7062a969f3221f42e7c3cc1f70161e6960597ce23f607c4178a03f7e1605e2f48c603e6942d2e8407e46ad6160f88c6178a05b7c35634b7d4149))))))
(br 163
(br 165
(br 152
(k 7 11 0x5930407ce4f0af211b2c8c8c21a86a3682e70900abe958fd40c0073f73b41b701bb7af6f06b6e31ebcfd755741bd7dc2ddff46f4f13b61353a55e0d49c2baa36427e0095e15b09d802260558ed214abc49eeb1d84ac0fd84d43215632d06129122dee274ed855e7e0ffb8f3a14e28322fbc169632111)
(br 172
(k 6 12 0x19017df69cb4888320def5e3610a7f4ffe41691115e659d93c5ff408d78d8f401b799ceffe08a0b4bfe38321e39cac05a2a42d2221a8f466441832222d27100d5a774844417e7af05)
(k 7 12 0x1501ae4d7b5484fc10dc90424e701b18ca45484448f10a84978d51f848354fd8c611d11211908413d8878213f010f4d0eab19cf2212466435e0ae20bc5ccb6101844031ce3ee55610af1b5d1850c45fc15e57e48d888b90c30a1ca814b94445e463d416464ec17b94a82d6101c8878111b092b)))
(br 180
(br 151
(k 7 12 0x15e0bdc71404f6e3697b78823922e096dc225a09c912f2511c1d9c9388a1b0815b5b972c17af0a18f885a5d0b43f12d484a5d0950c1f83854b53f5f412824b471136bd741392a1db861388b814b09945ea4a865f86015ef8aa484ac2266298225611ca0880b78b68276f1711704a2612db84a225a1d256222686a136e0e45c2b15135d69)
(br 191
(br 183
(k 4 7 0x431fd20841e0eeb0c8f337e271c041909)
(br 195
(k 7 11 0x111ca23062685d15045be0c150b949a89a82135be48e120bd415d78f484232072864a2e484ac44ec8902253c210b2513b217a8423204a6f7ddc972889da7c821f0888394ae2444edcc36db84f8be390f84111090c6d17c90bd426d78f486402b896f39fe5113b8f27)
(br 225
(k 7 10 0x271f60567c58f0609e3ec13054be27b40fd345eadef42135047ec134560c0babcdb42d839fd02a5a9fa0460c1208ba504089688486158b9387dc78273f04ca6824fb86f3f209388220f6b7a81141530fb11e65ea531486bce05a22b710939f8094d416f749021e7830174705dd64443533504821086bd4227e172733)
(k 7 12 0xfc22012678e2ede21687e2636b1c5f2c088082eea04e998e63eeb049c841788221f6b7a8422f14803dadee762e84274a7ef080ac572c2096e390f844d18e02dee761f71e07e42730945a0c90a7cb7b843bfa09cfc0941e10542127053dadea39c04412dcfd343fd36f73b4909c42430e45c210bc19215f70041409c73b33c3))))
(br 221
(br 195
(k 7 12 0x261fe1984c7ec137d03ea0997bc483eae1d93455ad51c80f1c90bdc4e243fc39179c24ee620d345695023c213c1298fd80b49cd63fc270715455e12547d415aec18abe9486a0294f70a58e54a1878f68b82f3ea180f1431127251042e838544e7ee74d087da6f304fda9ee27ea0f04acec37b9bccec548ff5bdd3f792134bf5c35f2394470427e9a8444143538f)
(k 8 11 0x8c7b7ba48438f5099e4b140d6a55f2bf769e289fa490858f8ad610ccc21d0e2878b189209e2c5209df43f39c9543a914e4ca784cc1e9fac4157f1a8354f70fe878652174546a330d4435dedd5c57112eedc5026829204e5a7e10f38217117330c121110cc71c56089fa83af91fb0088aa483fd3f41fae98a9eee3da521084441490ba138238e5e273c1e0999d8218327e84fd5d0f10ba2111c18f69))
(br 101
(k 7 12 0x21b187a011f10c529084fe542208847ec3f21beee8437dc70306610c0c7ec01c9c79fc926520a84783086e4fdce209fd0df70c3b03c41098227cac77101a26009c53dc7c71410df71c1d8f9bbc8e1799480a978a0f9c86fb8607dfa13dd8ce231e28720ecd42207f8c73b4f931df53dcb404c9e5b088f120ca4837d930213fb9dd0273fb9c7036f3)
(k 7 12 0x35c96b3ac17dfa9d44327c9610ffe1ab7be295f2108214f93ee7b8421a928263ec218869f2767d0fb4f7610213fb9094128607ba027213fb91064c10938e22e6a0bd1c250d09412db884fc9d0f0c0d0849dce478c984e0c21ff3fa71173569)))))
(br 174
(br 101
(k 7 12 0x7629af4915e7666125c42912a93420a4ee3ebe74eb044a24ffe90e22fba168ae2f86025357fd4f107052aa0d494125b7e154d4127e14c43a9e90ea291dc7832fa5f8fda89eb08e24310c1e8fd97e9486a0d5d5c486fa10602a2578ac3571211b41e9ca1d4ee83f8f300fce437dc703)
(br 126
(k 7 13 0x2d8f50e22e39210d11da193e5b1ea1c45c653921e901f21a0bbf83c489482a9f4ed4448c1d7b789c13f787c92852af15ee37e3785c7d07c9395909a82e1a407a676168662e169382e27290064a43319dce89d711731e2916905c7614c5e3d87a44925c0c2aa4494a6520bd49403d33b02a8cb0b789c75178f513d084b3116b5d321b902f662f51593a1d3481ea07a6769f09)
(br 136
(k 6 8 0x17e489d4177fd1a407825237821291703454d4af05dba075f8182a698b83f7177505e7c638bc8b48093a0bbfe801b9004ed1c03a74a20669d309)
(k 7 12 0x1c9e7f0ec2b090389f033898c71dd2906e9d81e99c572185bc5bb227a0533a1d23d45941c4f4d20216ca4ac84951842b145ffd72d33a766a004009d93891434a949284e277740484b909af1712e1294c25dd29af4e812b1e4afc3b548a6dd293d6108f1513b04b069720ca4b4374a40484037bef8cc21ee38018f004fe23da19d176911))))
(br 168
(br 189
(br 77
(k 6 8 0x303ec20b781832a7fc7ce9d8011acb86a4880c4882353f951274a2105542ede60071f3e0bb2a7f806105948f75511f12923c6389e583fa2e4f8562e275d59)
(k 7 12 0x56164ac5913cb0fc0c129a968379e89cfc2d590a40a949680301e70aa7a7e0fe8020fd54afa458b7bb5ac978a7e859179857d2ba0a9680fee2808ac5c0556596262c96a7e84a2d03fa0200958bce87f88239ba63c08d4b9d7f20899e24e73f9044699e9fa88560470407a7bc26844f41700f9c04012c53504ec17c944ac8f104fd6124a895dfb8cb2b6f559c7))
(br 185
(k 7 12 0xc760afc08c79f183d6f9009fc86a1fd158046ecf984bd40467d3fc9f07a9afbc3fd27dbdcbf443e101c784fa1f080dcca443208f4110101e8992807142b03efd0064307f8752fd8f299dd5011219e9222f512aeb616f935251d69d352b0069dbf0151)
(k 8 12 0x56a22ce3e480d52567244fd1050d470c03d8f5d6ae2e3821c7a8e18e82974a19d25f8a4d4ac1d0ac2b5d06a7e5a9fa0ac5c2b5d9527d7e65105ea4a1ea20a54352905ea4ab2de607f524a1f8299fb15313e1e257d287862c8b3922082a9c894ad64fc166c54cf71d849d09544e71f8573a1286a561fd6d056fe0f4ec16b799492a1ee87e1f803c6ffacd4ac3fa1f87f4352b9d2f101f27a32bf8379cf9492a1e183d43053513d3fc703)))
(br 144
(br 186
(k 7 12 0x10ea7bcb27e410fc07c9fa98725b2a872420e4fc3e4b50228e725a3fbadf84a09a9a7ea86110cc6a630f2c78c21858e74edbc5300c045300c0414e285753610ff9fd094a6019d2a4024892a1952217117)
(br 183
(k 6 12 0x3e207cdcd89f8199f9c90461e98c3d39d3b02e0fe7ea218b0393e18274ed4ee9480ec5f4c24271ba762e4aa21fea40253d543)
(k 8 11 0x94108f414307c5643ec67860754421ad8878621e5ea8e2b38a0f887e113f55886f41439d02f6205c698bdcd89f80bd99282e89cbd8ac80f880ce8520a49c2f3ea0025e22f3a6626cb836f198e514ec49db788b48122a41793b13f0bb62b25882ea23b17754b214d8cb1bf7291342552220b4fcb21fcbd413a083f47139cd4df8594f90b1c34f96f303f27b12a4450522a60a4b2499ddc827b1390fe4b15591254361)))
(k 7 10 0x2a4a609e3fc267510cba105bc271fe92bee04844fc012a90efc208080113cb0564f8088ae8570e928225625d5e78e2fb0e56c4ecfb1c44045da427eb4a42e3502b9351374209797a8ac9f0b92a18482fb2de1b74af15e9e210f1cbd5ff41c6ae1820ce90ea776fce7690103))))))
(br 83
(br 102
(br 71
(k 6 11 0xd294bcac38ae590b00f0521024431f010307c04868fc0f228f8188ab2d6089958729114220fac1894aab84395118797058c490a285fa290819f83f5570583d579f5961)
(k 8 11 0x290a512461f8592565390b2cb2a3880cb33e07c801c529022c580808c59eab94ac829230fd41f25fa6c5202063e0093d4a1e87ccbad82891654a43bc5b29457101e45ef0e28a52063e0e28a3e11654465c0466a0609698284414df8bd408d7a695ee28a7e420c30e5329002b65b97f4331e2b83e43cd643903c233e078a60d3f510847bc3f5088714521291f0215fd0a7d6226a049644d11190af51111f9720cb7072c222bfe8f51141e07c5e2b24608cf87c80345213f2d))
(br 105
(k 8 14 0x863fb88583ea60079c0c05a7f22078a248d4c0f855353b8aa7a7ea60fddc0206a31e018ee5fa24b684cd6d9a5c1faa29fc483f6544968921fc4aa81225c7e47e188667dc3e8a2669801394af48956d451a32e089f81f32ab56c7238a5cfece253fc0b65c551a9dc8a7ea634f9c453f038faf006fa01e6d6939e23094ce207a465153065ce0063f65c7ee2ff60483f0f04bfd81c4c392a34c040c1312e024517e81b583f450c1090b9b12e124503613b)
(br 104
(br 143
(k 5 8 0x2904404029250d870942216c2b2078829195f8bd4590b6145)
(br 98
(k 6 9 0x148a607c818dc29113d00652023083fc530f102de96ef081fe103eb712522d81f5b33ef714509d5be31120d0ec0d89e35b116b62d296159)
(br 71
(k 6 10 0x6982dd7cc7ac8020f07f8e379866e4240c07c2c708580105d7a2e08b743360683c0f145036b007866e4242c0648d5c1a04cad14047821a119707cc5fab616b239d7212450361)
(br 188
(k 7 11 0x5fd528b2530894a08ada2bf8060465cd13f530163bc78528fc5531fc33360351114232983fa6fd0b59610a4371906e8a577f06e8a0f3f718905203c23527e316a4974411e295177006878c7c7e85266cab61656c4dfc2d9f8b72e0372f7b72d29194f9)
(k 7 11 0x16a2228022bf78a8d78090b610b6c2b207eb6975109701510922819a61f878e95d165d23e2b57a295dc406f1feaa7ea5164a6110a408adc7a2bf814ad8088f709b4a5141ae3e75647c12e3e0245af1152e3f01984008f54d463c0196f78f5b032cb2ec2b20156c5a0314d9c71e1298923)))))
(k 7 12 0x532905b054f128e4090a4016b09ba12443c56d94768affce0feaa3ee0897f4297521c24d990e53ff61d63c43b5a487886adac8d6950530ee2090035e15b5a54890853fc1bef0aca5c514308caaa521fe2c5f65fd10e5f61a755b59372f))))
(br 187
(br 67
(br 101
(k 7 12 0x2988321a82a6803330a8350304206664a8a8282d0709c3507650bf404dbed2404dbed25fc5b45466161e010cac3a58281513168d85fa1fe550c5a16ae02e5449218354b21630c32a5fa199be19b1e28ba07968b6429742058c525e590c4f5d570fe9602266e0925b5d09229e917c90b184c490858e84179a7f84d4ff6d31815210f8d774126ff7bc4d4ffc30345)
(br 151
(k 6 10 0xba011d3703c2c8a0d82c1b2281e161f69225d5457df0bc14ad938ae0dea4636a62a938a438c30b0f1745aae454b00a9bcaab821e18d84e7aa64561)
(br 181
(k 7 11 0x206fdf4238ed4ea5fa2089aba580a9b8786a10cb9055e54152981896884555f7c109b80574c141537214b1d27506e3e712a20f55c15372fd61630822d9fa687a6312c174c0aab47c058fe8426a7e0f8d32f90b410f03)
(k 7 12 0x738284e6a378c95a005945ead377f0ad0b0f1f1860a10f0d4c430028a994ea966e42c60ffce5e17aa89226125acb425b587ec6428a254dc1b87da486b3607c7cc6349c500ba60ea492163374b01f05d30781a8f7831a29b866570fd4c8a4e47b86e321bbf88a3f5a0281be59484dd8c37c6cc203231542fd03c3533bc4663451529))))
(br 101
(k 6 9 0x1be05249055707a88a6055bec03c542d7c5244ce32cc2eb28fb9666d15491dcce844d244354d07e16821e0870c5d098741fafe9fa83f63212f94503)
(br 106
(k 8 12 0xca96e30725c7518cf4cfbc0093fc2c13451bc13edc53bd2c1fe883fd1a17799d78269902671b3a59841c133309682e30de07b24499a7f83d33ef873b44a9661d670712aaf2e960bfa135d074bb0ac8c600e1cc61e4504d4c1869f26610cb82677158908421971545413338f991005b309a99e81d7a484a2c65730d4f7c2cc4ccc0fa89cb80a2f06ec645210ed9f78913651929)
(k 8 11 0x4c9fe5908a3e0fd14c65c1f1151fb5eef0492d3f559bf06e3205943070c6ca523337313f979121695422a481349c58fdaf096d60302ea4aad989e3f21892246bcf113876f0b426490534100a4e29664935853415503f74b0521017c8794c0c4e3f61c1084dfc445114bdc7dd3233ef1141fd98bd5402d99684521c0e2492df1315c17f5458cdc6300c91e18945212937c0b3586fbeba03d84925fd2887e07a8b7c86e0f5d5507c1d312d5915))))
(br 195
(br 67
(br 151
(br 143
(k 7 11 0x86220ba9e1b571740a6bd43fa4a860aa3f42f0a8fea5c8c361c1b0152b37570fe4611df807c91df89c94347406c2a479ea21c98151b1faa82dc5ae82f9bf8da188858749d84d747f430113707ea1a117f7fb2345)
(k 8 12 0x86394a2aa2d2b50d4c22e3c8f5a01c823b432f1d07f5a039785e2290ea90d5b2321c452d93ae95a0241c324e5ad608287863adfec08f62aa56a1e1b7a9187628f580cb7cf5918253d0942437a91813b7a9192868aa56a1a9e18e87fa7fb0ff4ec0d238703d4110b547a40ab7c4bc406d68fef585b383d1101897fe482a461b0e1fc4246202aff22d0918878208aa582a363d110b0363d11048e822310d8621a3d53df))
(br 181
(k 8 11 0x466e0ff42441571f303d0f9b248c4413be02b3b895f3006d7bdfbdce4b182a73878211483cc9c466c178d41fa6a09880bd5bde258c0bd58ebdc5e792dd090a31e6c931847ba1e0607815376aab8424f11010b7c9fa6c4404466b411068a948fe8111599210dfb80d3f9234d153507e07d5034540fe5cc4ae0a88858bd045b08427fa1ea8fe82ae0f01aa7b867d276ba117a2036deebe6fe3fa037b24bd28621112795)
(br 211
(k 7 12 0x1175823be10c1e1488828564d0d0bcdd8c1f904241918dbc071bd1e7e2a20824bcdc2a53c454a789d91847d611ca847be0acfc7ac6223a07dc3b1e0456c3f07aab386a05878163d11df10c1aa6aab1a98933f06810d7e538fd3f35208780a0d058863f910efceb0b8fd01772411d0903)
(k 7 11 0x86c610c8c23df31a98270aa08951501e5fa4e7e114579c0c0eb1a5495130443a5a07424048e8337ff1688a0d29933f0248bce18d34932b135bdc2a774348b7e2f9a99a81ea8174fddca7617e993aa15c224e1fc83c6240350c9754ed8cbf13458919fc8edb31a8789d827aa8b2a13a5c994111267233f18db20f10865fa73ef9fc9481bdfd553e9))))
(br 151
(k 8 11 0xc431970c41c952a8ce5b7e13f7f54238381a298521aa2aa0fe3ee0795432f02dbe02474048e8384c5306a8aa809078382259c180ebfa02382171202c1d9cec167d3c21611c2f7c4d742ccc447110b0088c5051c2f7c078442d9cb4540fd9694261863a4a35b7d4c1eef85968090b1294a2b320228e9583106c885e0c481111474ac110b95970671b570748a562c52a8a0f0b1ac70d9b3b7d4c1c0655c1b0e15a28b1c3532917)
(br 175
(k 7 11 0x2e2d3b6f9962bdd1f258c20848181e95b180b9b9e9055c4b1ab0605a0bf88d583209f8c60fbd4a7cf44405cb80b5a9d838162a05d373b072f0ec83aa12a21a4445325444d423cc442c1118a9a0816479a08492e1504f1c32b1991c5c26059da2d7815b19b8af8906793be57ca837831eb1888424118cf55c059ac5e7821ad04ff42b05af99722bc90987)
(br 183
(k 6 8 0x455f94c0c57cc428a18d1fa130f8201a2e5209abe6dd45af03c1b0fb202cfd4870d09ac60f4367fd7e43858486d8f01712762900b893b14cff807cdf8682d090b8fd0f51)
(k 7 12 0x114157e0811510ee0c0acdc0944544d45ca58c0375d588ba2382d93be90fe42104d742111c1af4506e0d170112a8852c560c10a884a15864a45cd40b4187027d2af0a5ca14829df31d7b7a87f8598b98ca425e245c520f9eaf4817149a9041345afd900bc7e869488fde9759d78e0be1b38529ff578523d8fddf0226a3d635153)))))
(br 183
(br 181
(k 7 11 0xf4040ddff85f21ea07ccbe4ec821047e4044d0837fe96d363090460203d6ffc4fd2f907e41f92f9d30b0f05f207cbc4418b0c8d878820b310f5354c569f8ea1faff87f5a5e2268bcca78e14882bfe5b17fcb67e620c504363f950d)
(br 211
(k 7 10 0xfd42da60073f52f90b07c040f9d8a9e30eefd04742439c0f51f1f90dbaa03ce3f4ecfcbe48b6180abf88fc8da7f1fa6aa4f5878bf0150fef3f1a2153f0f8f985b29afcd43e5e38e0f904e7290245307f415eb0b0f054dfa67eda950d)
(k 8 13 0x122a3501a109a939f845068af39ba451f0636d4a8687e31e9803a7fb68070d6a4bee7e06f38830b1fa10fc0de7002163e3e61234cfc4c8560f26350b0f3b2f903f412fcd4340b0f02c039d773427602d7fc83bf410901e216c9b9d3f4c91d4509e62090821205874428a0e81f3e20ec7cc99fb9c0a64d7cc09228e83b20849167c40eba97e831f23fdfe008015f82c6fdb9a13b0970b6d03e17068231d4c350b0f2f9d5)))
(br 151
(k 7 12 0x1240087ab62d00d2f52d0044ead5d8fc31d0026e1b1f103aba8a1f60ff71e17a49182ff230150982aaa364692a60f983e60f999c8e3c4591a4c382a55324b41d4b47cfb477141686eff6020152d6f93700aae95864dc36af0e00aa4bfd918da987a174246c31174240ab7c82aba026e3a27e9743648809bd45d1d454b)
(br 175
(k 8 11 0x1143e64b0cdc059b97cea8210b787de4883d2b2eef8560b4f13b37510fc64efea8233fd8701a132de3f26f860f85a882a56d326faa0f8378fce182cdd443ee3c1ab7f2413bad08ae4f826826e169aa1a9fd0c7c3e280fb2c2c2406eb9b5209d6851c1f0155b03d080913df3719213509b97cf1ea8312ff5083b5d03f1537211f301b1507fa36de21231c54dfb40b6ffc572f90b0842ec1ab8d883ad1781f30f31fc60c3b071537e3874b)
(k 7 12 0x7f3705d2b3757034ae230b05e1502cffa5aa8a04f9c231f10e4664974873391aa86a0d91416871f32d02dce1f0fb10e06adae8b4232ff087235507e1f7a12d0f1c58f02c23c30105abd21e27ea6b920585de928f38823e1f6118be5aa2e846dea0268a361e3d203e465e204c36bd5170f8a92036465205ea807f7f85832571b874b53))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x22000300800020000000000000000000000000, 0x4000000808028a080000000000000000000000) :=
  (br 163
(br 167
(br 152
(k 4 5 0x279621a0944c25550353fb72d1b)
(br 116
(k 5 8 0x1e0fc3c3401c0c4f625893cfc43113d026bf608979da1309f648f29177f)
(br 98
(k 7 11 0xa513610aa7a2709c9e29ee1307b3f13d03d909ee0355054ca26920f67a06133312413f481b3a1e81ec8173d09c238b9ea7884e3d3f33a101a4a0981b01550beccb018d8b82f06898b62f3fa0ca02aa178344c8304ca45dffdfc2944d3c14a8ea213611ec0c4733173d1fb)
(k 8 12 0x2fd03fc4f0cc5d94522613cf40c3d15466ca01ebda38b99c1d08149f8ae80156e0f2cbb4202f068e20f341fe52a216e0c41e6948f40e3c2dbf80e0d1ea78356d06a0ae22afa0f5840788d8ffac3ca288f417ab7e859512b0d7b0e247ac1828f43d3684a011e87b87adfb7e21e8c9f881e013389487f06c24a0a2f982927e929f886804b4a3f359fd173db50a228f28350d14415ed840600c6c15328bd43d3f053f17591))))
(br 117
(k 7 12 0x1be894fe1d554fc0fd88345a38ce84015fe0c1e6fab60a908057f22e8554bc28c785a3a95b171e23cb43fca416b09da9ee2cfb40f64210841a86cfccb4bf430b7de7d40ec6814fcd44e71aaff4713f10545bda078125a5b6116c152dc581c269f96a7f81bedb821470b442320fa8305210d552218f706452b0f1e9f8390d0e56c23a860c1906cfcc8d077d2d250f9)
(br 187
(br 183
(k 5 8 0x1d63d44f00ddc9593829080d7acadd43f41488781553cf67e561b4d)
(br 85
(k 6 9 0x25494d4020a0541cad330955b8a17534352c87b08d8210501b910f108c8078d998084f2b4d4500a4845c14fe5e3e9bc4593d87c4013f1cb258d)
(k 7 13 0x1787f9dada02fdac3b2114378a2a80a86c20d48635f4468fd82f49290d409e9eecaaa0fc4372ca89a9eeaa9f62794b088617a7b80709c7d4bfaabda2785e8621298d04e3f701c1fedf31a087bb1a9ee16f520f1b0287e2155052a862d8d6f7497d2fd07d4e828055b4549027071f83f830fc0e4f3a0a05cbee0e8a4a84f5a1386d270709eb4fc40f451b33a1)))
(br 87
(br 183
(k 5 8 0x10dc8edf43b1797a98e179481e8a5603a68049ce0a037207baf0501750020a724d2f3)
(br 85
(k 6 10 0x170a87e150a1149287a022e0b6a6680ae694afb8027b6607ec520ec7ec045c1c02efe276560f4bc56a0b9d8c83d831eca494051eca42bed6e52a362bc7691173d01ad)
(k 7 11 0x7c4c537a82fcd2f37b0bfc6c9ce68b42e14a7c99a3f6c201d7ecad0cb325694afb95a365e0f403939595e02bf609fb7bc5cec4712a360e0046eb40fc3fe9af0ad47e520c13a3f29fbd82874d78b9e57b053d9d03f0ff96bc147b0020a00f2d78d9f88fe2701e27fa15e022e3dabd1c140f10f1b0af01053d07b01170745a1)))
(br 77
(br 217
(k 6 11 0x4e2bde59224f3510d84f47b04a4a9940f45efedd49dee741e92825ed04e4b1ef60cbeb0828ad21e28250b84f2c86c2360789da0b8ee3dec436145)
(br 237
(k 7 12 0x11a19a5207636b3da06d55f7ac1d87ed64049580e4afb8e2183bcd2906a1b2192be9f8b091e0de28433b0297d0551616303d255cdf885d3d19026ba478b91a436a0081aba0090ba9047c42e8789ac4f9a7b810a6878d0a7f85d61eb45)
(k 8 12 0x15e1840a4945f15ec1709a288a920f6be21f88be2f6263d87fb09df68209353f151a0945c03997b44c099287a904115746413253b01b13cb01a9eba9ac23f601c4c3f122a4828aa885ee34095640701d3ec4f2c03afe92e4714c18570701d1c0d295b5d0941ea4143617d0140519014941445e3c0fdd7c68560863cfa5e0047e245005ec24640ee417dca4362fd807d64e56234060a024697495d4ed142f71f2a412f3)))
(k 8 12 0xed23e28771e490bf45b85b93ecf69f9da8fb1b3b019651fb0f9825e9ed136100f028fc5463cc704a263e31a002122bb90ac02ea4103c0d4f4d03004452887e2078a287d89f8b1e0f8a484fb951785a320da6b0f280fb703d7ec9e1850c437207881ec32a0a8f4b727011148d054bd57dc10938422a365e0c64372168b61fb0f554bc40a90dac888f00ab69f6c276323181ee285b1b22751f10f44e21a783d13c1d1c3d295116c4c8f700eb69f600e871ee0d4156ca43f8f3b61253fd7d))))))
(br 131
(br 152
(k 7 12 0x1542d5e05b421345009bbab828ebcb45c161b8a481b02a58122bdc4144f130591f3615d16a294223cfad7a15535d6e5a16f6097ba085b5444bc10516e2a1f4bcc1b5468423a78aa2afa9671050b7155516858789e27d88682f336d081613e4d2c910783f54b9312f7449a78561ef73f6fa0fc3c2b4f714503)
(br 98
(k 5 9 0x4a223640a8dc3e27da8ae207f8322a88b4b43ae161ec64a3b18881f714533)
(br 80
(k 6 9 0x88f87e1f43c15542c018b954088f93808370a44c7d1baa8a88a2e0b8884727ad8b22a0ce6c0405084ddc4c4bc02f5c19b1e48b8070fb8784f5b06ca13d17575d25)
(br 188
(br 62
(k 7 11 0x9e6e0f0c4018b99808420f989a14210b456dc1f24f03a8a1e9ae336fb630833d5703f2d830f03f6da33451f3508b8c80587aa8873d0356401cf55c1ad6069aef74263172502ff4b055c44c452ca0db404d256df416c15137149292f)
(br 44
(br 122
(br 92
(k 4 6 0x2e91c9e628a17416b7e95a28d7a10b0f)
(br 65
(k 5 8 0x1b2130874b05ab8268b42115c5240f82c1f714503)
(br 77
(k 7 10 0x2d10b180c0c6e515ac1bb181572a5a2e3824a2b59ae1f37b06a1e0605cfc3521634f71ac0da28114b7ba12485a21630c45d0f03eb11c09a2d09ae2e8f9bd8169202c3c0c210b82e5ac6dfa00c7cc03490f5)
(k 7 12 0x8ae2115c40b19dfcd7d85171e9006678e02c3c27e580d14331102cc228b8f486671c71241d38b180faf7e43300ebec43bd80c0b19cfe81633afbaf04c03330451f7b1140dffc02e8a3ef64db180ebedbcc115c52cb2318e80fad3e41f89935e1f350bd802cadbcc3c0c1680d2c0122b8b1b7e80b490f5))))
(k 6 9 0x3c1753cdc1edfa13cdc1e560a80317330105c0a9887b80ab898b7e8136262ae263720b85565152b2f01edc8ac5d5c0b0f0c2c63318df41f0b0d25))
(k 8 14 0x31704c331725024beb94e2b662098a802b2998b9787105bd8830f03106477fd05e6c3320c8e0bcdb798175f3fa0191cba19cdf5b18060eb7e81633af00c3d402d643af64d93772c6036f31241d6301f5efc80fb7987cd42f620c3c0c02f36de605d7cfe82d8316ccebec8323974339beb63cf90c622418782e8b7e20c40b0f030f703fc06364a47d0ccfa8edf60cd3dc063e6c61170cc603490f319)))
(k 8 14 0x1982c4185be83a96123880b097d450dea1fe19ec86d0ff511c40c4b11c0b12eba884b0907ed140dbed8c6ca58bf4d720f64778ba7cccd3dca26b81ff0603fc65944c098975c13d96b1aea2c60cc960b091c5140c7cc1701c13ec8f980e2f3649cbe45b1fb831942a00ad8945e27420bc570f987ee0d743195c224e422d0195b16454bc4d240cc7c43303fc4d5c066b1f30157d0b00c342208d7843979744c5a2157490f5)))))
(br 187
(br 67
(br 85
(k 8 12 0x27ab83c2c195753d144501c7515f8d6d2c05646d483ae2782c978ada84a0a93cbdd45317a0a4b581f0d8a4bc40a65fa529eea02c8adf23f14d0a7ae059d31bda826b85e6742f61fcbc610012f38f38709a0b8e0a30f1e6eb0b0f0d7d61afadbecc28a1049b8e17c85f38e269799f8a98183e0940721a785ab94c2127896377c27825876104a03a7e590c2d5c1e0957f42f1f93c011992b7c8054f758d95)
(br 183
(k 7 11 0x2a681f330a827551687e66086dc5e2a0a13854438aaa8b42c3c3f8b7952cdd4163d4104d49c1aa786a2aaa2d0f0a6825bb7d8a6922d2d8f843dd08295eb104bcf0c013f1087ba02979c381f1b0924e7e4187e1fb7bfc7218d0421fb90ffce5f8fc881a87aa86a420fc3c314f2dc7dbec0f6130d4dd41764d3dce354d45)
(br 43
(k 7 10 0x15c6e9e0e8306b520fdf783f69fe6601c2c1ba0a556d0c529396c2a1156e0c179b8c68a66421c6d747b88ab60e256fccc3e4b40aa58a94b1090d8ca602ac60a0a858787fa13ebcd3f2ffe13d7437b52bcd3f2eb223d83f5d634d4555)
(br 211
(k 6 10 0x5443a790c422d5724424aaa6a9828c609e2aaa92570b132ffe2ac89045710ef84e2d0863f22014841597885e25fa30d22a79aaaea0090d05240d494425505008557f43958d)
(br 29
(br 239
(k 7 11 0x772aafe87e4f3f10f80ff2116ba81607c8635040290a680fc6372d545a03d540b5483d6d41aab83eaf34c8082d6f31fea2bab5a482f12c14360b572989eb1084144b1bbe07810a5c382d5c051689e42054c7fcfe93827b78c7faaf480727dd438d95)
(k 7 9 0x1231a5d1685d91175d5ac0c9b8ba0c5050c2f0c16ab8871bbe469740ff1aabd2865b96ca872b79a28217507d063400a4227a1f4c6ca8363710c10f4e1a1e377c4504f2145c310e6e02b7fcee8ab6298a9522d2550c09d3c1f83e9218d497fb))
(k 6 11 0x46ca92a4a8e745635d5b2c55ea931a80727d8a5858c0f09e36544f548ea5e921bb1b2a864a80aba97a4aeaa82bca81937634b0146a19dc896c6494503e824902adf227958d21))))))
(br 75
(br 85
(k 7 12 0x5cda8aa72d61c83f9607f82bda42f614c5ac88e465ac1a87f2c42f617414959b016141717ec6c05852f301f1057b5101650163246928058cc89352a5fe0973e4cadf237d2a2eba1c8fac92a1553d249f65f12902f427b07f7c278780431535503c8a534d41)
(k 8 13 0x1bb1a0da982ba37ad3fd3dc14c5c550847cdec0722e3e6f649654513c451167e6dd6403edefca683de164836e128645c3fc0b741ef09b86efdf539b15c775305058b7012fd81c8b87f803de2a8f9bd9d6105570d240c8ee4abe3bf1aa222dde0ba7f9981eaa5f8a74a0794d550405d4dec570154f7c0b9986eaa0ba9453551f3084a51081f2175fd1f3135bedb58ddc3705ac8bf62fd9ecbcc2aafdae81fdf87c93c842fdae8842fd88555ac550ccaa3e648d798aa33397b1745a1))
(br 116
(k 5 9 0x9e6f89e597409878c40c0f00827a298a9aa8623f4d0a6fe5e03e0f3f0f9bf)
(br 152
(k 5 9 0x5a14f7c4c00aca33130dd6c64bc2c978a883125dc140300cbfc2101e08c6035d454f)
(br 98
(k 6 9 0xc13fe2c8b42366d45e0bd0c1998054b17994a495114aa62a8cd951446ef94bc617bad256417a7d92467062604d322981c7c8299789a480613df29)
(br 62
(k 7 13 0x26bf01db2135915c330923fa260fdfa281247f44c643f8d09980b2807c8380f2d8b8c8bdb407d09422667061b2b6922bef948065127c80f8cb69b21336449131fd27cb2a282e2d6c84d6403e632071423e6b6da1083f0f93281e8426662e2f830eb176c8180bfcbf4bc4d2413df29910830b318782f832cab832bf450f5)
(k 7 12 0x3edda331480b6b20dd60553c5f833fe2287da48c3be4d80b22ada4807172cddccc2dcd8169200b36f6673f62d81ba580af62e663dbb97e278a8ba168a1f74203c7f40210ae42be70fa281810ab8283f0f0b0a43d94afe801533f10fc6a8809f6865d95f11917afc12c7d8c307ab1c0c7ccd1244c77a1b3334f9)))))))
(br 195
(br 67
(br 143
(k 7 11 0x4f0f063321b08efe222ab86e3a332b2f0fe860307c80f0315dbdf821889788b1ea155045f86ac9885db7278365e6e1609eae961697998c08ae8b42c27aea28350d2281a684b179828441b57055273fd164bcc342dd6434740d4ff50d8c09ac95c7f110b0aa2d878d25)
(br 133
(k 7 13 0x3a532183a5313f2c86aa0396d065a037832c8e94c86b61047426aca980d535d21aa83a104d4b2a6832dc90534121ad88d3f34196829c694aaa882f0b468090c8971c09eb1d0b2be627d9344fb41c73bd471e497ebd841c7bfd07b224d13ed07954c4c0d058a9c307c6abe626bd89a8d515303)
(br 173
(k 6 9 0x6e8728974862081349545756c5d21887922083c2446b7e2dfa9aa2aaa617ecac2f4d17cca2164997ec9324d7ccfe40f515303)
(br 183
(k 7 12 0x3e4e565e6bf0be61e1628a988b72158be61628a9c882f987859b26cbd81e8d51534102f34f0d10e0a2f985878a2a69a2987c53350935ff0ac3c340b450f100f209269b86a67f2017d68a3a04d0f15ff0d07abe6a67e2134bcc0f0b870be6eb0f03c31e3cfe354c04c18310f947bf516fb)
(k 7 12 0x298530514c4f2c0c431bf115aaa9ae8b42db904c09ad8fd8161d03e971a16852261ae9edfaaaa65e22980b298173fb7e22895aa8b40b052dfa1495a989bac881d0b07a15434c5bf45d1683dbf34309e7f45d1687f2f51fa1b7ec7f87d4d040b2280501d744c511464401544badfade2aa2d534d)))))
(br 75
(br 133
(k 6 9 0x7b1ea9875441909aa7921542c7285a9a8ac859e48524a19170ff04ff7fb530ed55532f8e4ec83a0e837a97e80f2fda5eb590b18e82165ecbf49f627ddfe83d41e55313)
(k 8 15 0xa62604a20c7f8394c4c7409a9ec820dfdb852412d14a722e16e9fea65bbfd811fe9fe722e5fd13fedd4f27640eb6afd8530a682da5fa1641d7c45903a5553412697f882250c9343fc4c0f444948a3a4ec07a2e3225eb130b4680ec7c5c640f45a5deb59251d14a2e105fed6fb213531f37b24472022967a4a0821dc9105445c4f707252410aa831f393b2a6c6104160269eba8a9a31816b24abf95))
(br 133
(k 7 12 0x9f614bd6b3da1613ef240602d7fab207bf18b29f626649440fe5d3be39a0328e182ce493fcc9af7bf3364d91328f4bd94a98590b192e52b5305c290b4bd4830b191280f191287a85a0584aa62f236a01c245e1883fa8b1f53410054f5301a6b682614cfe4f63ad933)
(br 173
(k 6 10 0x3640bece48ec097236a3b6d3659ac91d998e80c22b7e83a512b193b232648a2df26cf48d9291e81fe168f9c1b7e99203288feda8a23660c7a6c94b7e852d98ff391b2aa2d4d53)
(k 7 12 0xbf6a7b22fd0bcbf65fec9d88320ca43fccdd91b4bf45fc68743684117290ff13c293917f9a2941d953c900e7487f948a64d14d05b54403ac8d92ccb8da36ac83f683a660347e26cf4a98a65fa5226199b41d0822e196157ed4f645fa02ea61fe017d6b2daa200e0ff0b59468da3a763e6f60458f371e094c4c3a05fb4178fb2787b531f3d903)))))
(br 203
(br 67
(br 183
(k 8 14 0x1147572952b31d0e438d8f404410e843bfa08083c499bcc75152c090543c75878f6835b50129e0f414ff06a9e8e16c261c07806a5f2da1e829fe87b703c0f412aa793820a3ec261cbc2c20848b70d06412031a48b1c1ac887dbcd16fc011547e1f0f0354f5517988dfa37986adfa5621c3c64278b7cc4350fb501a98a7aa8fe152f759107c09cd53c7e1f0f0357fe80b516fd7fd55314153)
(br 143
(k 5 8 0x2f68a036ae970e0dd924507dc797e25d71d0bc9e6b8574f3fd4389862252d0b)
(br 159
(k 6 9 0x9e279615afc841adb96816bf0d42d9153750a21617fe6aa2a682082a6f60778e96084dfa48e5e39fe8e84f00e9e2796129685ef80d1f100f55510b49)
(br 167
(k 7 12 0x63ae06a9e27962288b06c4f0d8ff5ab7e8371e2aa055244d745a02d2431d7062322b5a9d406a78314f751cfae0aa4da89e587b0d1651574152d9101a6207e1a0b31d70c44f13cb01f131b00febffe4aa84c3574272d41)
(k 7 12 0x1b064dd2c04010125a0daba5c382b7b450255710424216304f0fc1ad819cb07a14fb01fb830dd56851cdf18d428e20e8437df3fd04a360b016b93b02d04240a979b83b932ca2a5f1805848df7c1bd69ce0825f27fa6e9e228f87d812a7e483ad79c1d0e2c789fe47045550544e8409a2b7c06aad0978c897eea41d71d)))))
(br 117
(k 5 7 0xfc0d5159988d950a99685b452100fa4a9a0853c9d9b7)
(br 122
(k 7 11 0x3189e651d6d04c2c12db450b69fe8e942160e8261772761147445e508a3a0eb6a582c1307b85de90c6ffc596fd555308a3a0ef281147db4752c1603cb4131753b50453fd1d059dc88a10b02eae315339)
(k 7 12 0x37c27a09beba2608b1f339a10820fc7cce68474a1b313672279be3f682262e0e81204af8a58208983ab4630f6d1441d130a336228ed0858591a988319f914b7e88a1f98c7887a27fc655135310f4149a98bff9c822a782efe1a3d078496f94964c6443d0785d452dc5a87cadcfc34166282a6aa01d1b3f20e9d91a06a9ac8b2533d25))))
(br 173
(k 6 10 0x1a2945c4f0445cf4250bb0cf60ba58285f20ff03107a53b8227b4209febab605f37fabe220a7faabe8582d0bc88e4649944f3f315503f31552cc5e94354d0d53)
(br 133
(k 7 12 0x1f11b4fa251d08d916d0b2da07cdb44cfa1f6340b8c81a5987aaacaf89fe8eb3d80d59aaacaf8806aaaca35f53fc2c17c55ee2496e594ff77e18687881a12c681a06a3644725620a187d8d0c93415ec55328190f92f510448cf8acc5c0f9bdacd569452acd6eaa1b522ea390234a822ebe2394e5491f30b2091a1a5bfd412f97297e8982aa6a785ba5417d0b53)
(k 8 12 0xca09eca3b59468580aa1a9fe8d7d0b01f897ebeaa8aa0c55482fa1f203c4b4058fc5f556dd4f0c07abc5f8f87a09ee1fe4a3e605e443f421a0387cc0c87c8855517a10f590b00a1b6443e602960987cc2e342a87c85c0fd5506dc20968a539170ff154860946aaa9e3a9344341b77d04b5a4f294e44f4d295de5f107fa089855175b94a1fe13f51620aa9f894a1fe263e62c8228212839072bc4cb42518aa882861f20fe2ca26752080ba53917a1537b))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0xa0010300004000000000000000000000000000, 0x2042002012490010000000000000000000000000) :=
  (br 97
(br 126
(br 76
(k 7 9 0x34aeb63cd18812e826a3610d3ff0dc2e9ba28a36f91a8398ab7cae8783989b0815cb2c5be47e481518615f37316d4736a21a160bb8ece17e71dcc28f1d9c615f15f78ee6521a81faae016df2ba6e1ddfcd461aa2a60312fb0fcc281fb967ea06e5205a8a995d74408997c9b0fd0baa2a62f83da885a28d929365454dbe40fd57354d)
(br 85
(k 7 11 0x6abf2be0ad7ca32c5cc2c3c0d605cc0d46d357c09c6c272b4d4500bdde48c72e6160bdd848a9f50d9586c28317b08ec41cd842c34046e6a21c8157d237b2b0a2e6168a6e0732f7365d4d46c0bcc8ea99ff11fe4363fca89ae735f39f7294170abe96c751ff5ff2b57)
(br 67
(k 8 13 0x5f9329491429531d4bfe1e056feea02e5652ca1a362fc807ec4cc833992f1328b80a95a04161a158c2ba0ff0aca54c08caca43f28af6228eece51a48578ae87ebfc8771702e56b6a31dc15bbada8c455f9afd09ea2e054acbfeb6a3ef12302aba5f90ba8dfc544dc26cda8c1aa9bf983bcc958b80601aff808cc56c2e7f361cd1775c26819fced4fd43b958be1463f28bfff123f9c986e0d073292b45c70e639a7cb08e68a26bb81bd801c2e6a7ea4fd8a982a225d4715b172b5157)
(k 8 12 0x20cea1d57e57fc3c1a36036e6be3f986c28778f6b8163701c9b9582d6e245114d7e40b7f39316c454d058ae0b6f701b4d450795dc40dcc26502ee2b99c79a215b6a3e4299bce83086c4c0d1cf8bd80d1b0b66a0b66b4a8a16d4a8a620902307ab0ad86c2829bf99775c32addaab85aa2824391a86c28975ff5aabcf885f068d813b0a684d735f1fcc361439abc4bec3fe034bdd2e0e5ccea975ff0e6f65f655b57cd3f5))))
(br 154
(br 114
(k 7 11 0xf250ec229b88165887e8b3610d114452b03f5742687ecd873230d032f704d0311b99ae42a94852f773a9134b526e680fd57a97d1be4435f307d43e35366b62dd3ea1cecd6f8ea600f5d0699a0806c480d5f79a6503696cc2eac10c3c2c59e6a285585a98568adf20e6c21657228b33902d054d744c88203d6d53e4738e93530d285ab0b0d13)
(br 116
(k 6 9 0x3f521a8c2ca5218fd72ca502e0be6bdacc6105f762435328c2c4e643459d181fa9a03f47fc2c3f50fd63dc13d584343fc559fa9561a431f5537f)
(k 8 14 0x52b607c50c9a0b29bf86c96c7c41c5b0d14dff2ecc4d0269b2e4faa5c39530d570bf2ab451567ea9f7c11561fa2ac1ec3d4d7af5ee6a8adf25589a1fb36095e4ab390d8500fd1f12985809b5bfa813612268decacdc9b03f5370a198943407e97cc09b59ee7d4acde7c7f03f4347f26c4f5610d1fd0a0fec8c340cbdc27c87e8fe0d0fedaef66b9fae686691c98a90d577d0a79fa1fd9488921b7c8fad9ad822beade240ff79a3bf)))
(br 98
(br 114
(k 7 10 0x228085d5305db36b0137036a601004dc599673ef5600436e65ee214bdd66261a2fc8576117c6c4d36c422d7e46c85450046100c6e143416f36655c4fbc19b9587f31b0baa66e1140c456f91149c35a9ae8080207ffa95d1767dc04bdc8210edf21601b30d7f)
(k 7 12 0x530084e1ce14343f8809bd885e2b303841b9ab939285593ab8b39901f9b32f72acfd6143457004fe7667f53706c8a5f0feaa6359fd404dd7e410f1e2a66e17b8dd661a0f880bf813836655d662cc02bf30a4a3fe09d5cd100fcb0cf8bdace647f32144c9c343f500809b0c7886616010d7f41))
(br 168
(br 138
(k 7 11 0x1791dc1f559b9918ab1f559a48ee06d8556e6558acab23891cc019b0062407d566e646076b9a00e257e24d9366a77651d4b37901fa3e655c491c58655b15613b5b34905623890c2ab6bb5cd1ff17c4f5a30bdc0159adc58b51d40cbdc1367f71372750fec8d6f36fc13d8952610f10c23fe336f905d99510baa228aa4badf7d22ef193e2d91be62d854c2eba8ee098d917a404a3bf41)
(br 178
(br 114
(k 7 10 0x66bbdf86f9b306c0cbdc2480189cdb3294a601e11cc850db097bd581b55f08ab2305b9802dce26e455b991826584ccbc5c2839a00956465707d444f789195d663fe2ce64231b017724791af9b98827b0d849415f3338b13)
(k 7 12 0x17e5ee52738510666cc3f8c593f9b2e1043cc09a7c5066409c282497889a0c5938998903d53ea429a90a4f6a005947fef2027d237019f03fb51027d2024e8210734079e680f3cd432f751dfe881fad5c287f565136930af20fef35477e217846694f85847771bf9817883ff9a8b61994289a0d28ca5a8025719c482fb53067a21683329717))
(k 7 13 0x23228867921c8d844c87d44e3c42044e242a7848c0c6c3ff27cac3ea8d56462ea3c485a90b0091e33e3d82c0203fb032f72056f36a6ff4400c788ee7f5231fd5d47f524bc81fd91ada8efc05986ad06942ba7cac01d581e1f98f1198fec045c24d106cb561a50af1244845896d9717030d28197ba8efc179f25)))
(br 182
(br 63
(k 7 8 0x4e5b2146f6206cca4e3fa84cdc9f0ffc2d28be2b514fd4457d00fd5d8304c1bbeb28bf9ab63fefe0bf2369a0f8a1c1fa53370775d7f307c552b60f88be3626ae0d55c1608ddc3e22f80702263610226536b370f15)
(k 7 12 0x2f7002feb6428dc37a50bcf8f68903f6d77bcd0dc449b8b846fefa1b97cc449b8b8befe6bd2898ff81e572682b8fc8ddce7c43bbf986ebf21ddfcc375f90570377355cd6d4407fd14dc26bf9abbdbe8fe76e0fe26e2fab8ff847ccab81f38fd47bbdfc5cc22b587cc9ea0daf99898a81facd12e139ac7f8b62e0d63e65f657f7d01f15fed0befe4b96c5dac85a51305ba5739f6d))
(k 8 13 0x4c5f93f8015f92c5523f89a6b59627ff3ee17e6144d3c80e272e5fe28d366c3e83825d43465c970112b9cf90a1fccbfdfd041381f8762090fe75e27905bfa7c0d69675aa55da956f6026b2bfe97f89d7f3437619468f9b156bf2f6614d7c5f17d3c414fbd7dae5c4c7fc078a801378f110b4a4a0026e04c0614bec09e5a146f4a1709114ae228e2af9a296144e7ea1b8bf20115b30be3fe4d0dc0a9ba88082c4ec43fb0a69a01770245f011ff7f8b69))))))
(br 103
(br 114
(k 7 12 0xea5e22313cc46927f31244f32b0a4c57d4bf21c51440be8e8751b0d63a6ebf21307d495f501b1d490e4dd7e404cc04e0c7fc1acbc55ea711b0f00d8795afa807bb28d8a91b335f94f30bfebf299390ae265f5314d194530d05f93f71d2798780d2983ed4397302692391ff01092bea7f30a613490a6fe6265fce1ce4ad5c9c14ce4dc0ff8d87f6ba0d958685d0d313ff)
(br 111
(br 98
(k 5 10 0x1882f159b79a9496642b8d8385f9010a6bfe25572706c175180bf87f32fc99899a33ff37)
(k 8 13 0x2e3c9c4c0bde1695e40f88131b14f7c4bc43faff0607f8f717e75c043f80c0998ffc32c240b4694dfc049c00ebf2138d30d4c0409ff990b5ea124a0a3c3072514628f65972c3cc28a6026a0b27491d07fef20852f1271302c09978928ffde47f304f5c12dcaf82f19981333f700dcc978a149ca51022f32679a1a067976614d5c3407c4942ea6b7cd9bf85f96b0beb3e5f9a50bf22fcaea99ff9b8a3a58531))
(br 125
(k 7 12 0x1883a1400f27026e0dd7d40076f11a9fbb59bafc80998854f318a681257d4158dbf9b59989eb3232cfdc621b0725134bf20692801afa92f22c4fdccd7d44697cfdc4c0d5d4ca36bf2021c6c41a04d7d2472ae0983f997fa58e646125f98527)
(k 7 11 0xa5188537d13cc95fc2503cffc3429d284b322681a313ff37095fe8c0d9024aa62cec44b32079635a06a7eea63a0d00eafcbf8a9989b89e601a5ba79da83b66030ead06c261893cd1400be8ea9bf9984daa53cdcc5713cc17b9788ac346d4c279836bfe02570f27))))
(br 85
(br 111
(br 142
(k 8 12 0x46b5d02024084ff983685af52147d1151e6a0b3f98ea48977f06c4b87bb55ac6bd7408e897d70cd7da62c038f992429bd88a3fd1354daf5c8525d0b260fce5c972b6b7300d7e213d28a6298e86a8b5b464292e361ec6cac7f314c7f43fd68a6d72ed2beda0bf96fe2982c35458531057271fc2fb47dd2cc899cd972f129457971f51dc6da31fc632f6614a5e2a32308de402f3584a91b81850d)
(br 152
(k 6 10 0x15e644540bb885a5a30360acfb808b70a57270a5a30adcd441b518af2e2b34af8857309d5f62fcb79cbb5b681e0d6151428d96415d537f311142fc29388a0ba33f)
(k 8 13 0x25c0babd5ac993b869fb8be5f51fc5ae6bc08df1695fd5205de2c12c0c2fcb5b4afb6817e62cdb2e36008395ad5a111742297b018b5bea58ad6b55a064d7d41b25c357c5f90acae2086d894651e7e93e5210a83aaa35131a55315c292090a2154506c4340e90a7e1e42868582a05ee2ad61a14b5a1e17b86c284bd89f98362f1a50e6921d5ac535285e2fae63cafc58aab9581ff2d7e2c2053ee8b151b17dfcac7f1f997d40606d1afad63a08e64be2f728c49992c57d04b1850d0127)))
(br 99
(k 7 10 0x34ffc06d889afea61ff83f9986a987f8264fcc627fe1a21d35fecc26d88b34d7f13cd321629e63e6333f99fb938390a735684087c28581b9d67de75025f103c28fb38461a5b30d3ff2145702e163ec0171f70b4a6d73038810bb34d3f)
(br 95
(k 7 11 0x1024d0fcffc0dbe86e4c89d4a1b02214e4bf241ab531343f3ff1f40d0a97d6045f920d5a987f81a532695631067021abea3fb30ffc5315cfecacb109cae2c7f5a125f431035254c15cac9c314d1515c454d3f73)
(br 113
(k 8 12 0x569fb80a4c4d0fb14c53c9036a73e7e22681eea647e89f23e76a248feb4569bcfaf989a0b134fdc4f309aa6b54fc595a078fc47ec4d6b3f7d6109e69a56c983f301a25bc4279daacd343ecad04f3e0309e60312de24ba692e06d3cc7f5b267e3021021e7fe0129d580fdf24a47e1a13cd4c270f568daf80aa7aa481fb0a7a80b4f327aa5e644f54bbea68494ca3e152e4a2b8170a2b80f8f2dc2a4822c94bc614341b1fc61453cd02c0d2b86c0d016b0170aa2929e606a2ff0b853f2773)
(k 7 13 0x491fbe85fa0991fe8a94fdc7e65fa1fb87bbe8a64589a533f71fb01ad609e6367eea6fac20c54eaccc532d96a4e0d692a6fe07f47ec1cad0c4ffc15e64fa9a0997f4b0d8ea999f7010a656ae4ee6668e44d0fd83ff8fd3fb6b8598fdb09157d6c164586b87497d3315d5)))))
(br 94
(br 117
(k 7 12 0xfa7f601e7f79a01e3dc2afaee1ec22835edf406c0e6bb88107e14315afa03fc3c4c86d9bb8373106f9a0373f71d2cc359e86042986af82a9f0deb40d008decdf4cd7d41b800bb4353c49eafea61b8781b849fdb4373107a3)
(k 7 11 0x7428fe6298fe69a3ff77150068fa92b992e673e125ccbf23114b0a0a836fe9e6314d2140d0dcc68cffc13cc632e2a7854b0ae647b82046c354d268c940a9fcc40fc928681f99fc94a61b660943427c34947d46c1513cdfc530a65e3320ffb3d366158fa868087fe990fe7ee2fca98e8fe1a3137335f5))
(br 106
(br 142
(k 6 11 0x1b036a6ad334f81d4b8cb3694c818d1d7f0fd42f9f183dc743404d93683ea1ccc9b32e1aae0d70f707010891d012bb6866abcb9c87d6d1c87297cd0d1b1ff)
(k 8 14 0x1c7f01b321ead5f51b2393e81b9b5203594fd4ab408e8ff84789b83e9b87b378fd6f13f987f81cfc9f1204ee6d7da305f577518373f077d052723d838beaef9a3fe2f99c19c74f66eee0c4345186bfa08d6a103dd7c7fc3aab82e9ec5d1d8f73f3702fcf293ccad945e21fd4854e6869fa8669f9be804746d7d4cd4c1b05f9a51582bad02b7da33bafc8fa8d9f8246217d407eb7dec8a79a3fe05d1ff0fd299f8ee224fc7fd45f4558ff8515d1a833612b537b373ff))
(br 67
(br 95
(k 7 12 0x3f5347fd7e2fc543f87e97c59aa20a83ff32bf7b36856bf8ff81ff57298361e2a925603ff33164906c0dc999a98ffc448ff929024080cbdc10425fd6c1ff5f5bf1d0135955d144d0fdcb03f5fc21d372d263289b2eae6a2fd7d4bf26e6201fa3fe0f5f503c2fc9b87e9ff81b0fd4d0dd4a810dd7e41b4d533f)
(k 8 14 0x39980b15ff2c47d46c3c6e7e66bea368da8636ad81b9f99afa8ff80ff443129da83f6126c811d87b33310e620c534fdcd7d431368ffcb8ad09e63f1b3313cc7ee6bea1140439c59b55c0336b64747e3fe4e14c55c786e7ef6aad5f50558e9b9fbcf8075b3fb018afacfa681ea3fbbf9b4f50a94f318b0914138dc36bea3a1143ab67f622b989a4089a456d11524acb101cfdc416b408e85f537311ffd5))
(br 76
(k 7 10 0xfccc1f854ffc3f331ff17d6fcab00e99ef7f3390269f99cabcd335f51b47226988ffcb8720ff8132e6a2fc97d4dc310c56cfe6ffaa07fecd1ff5fb48bf372fdfc7410f969b2e7f1b9881bd89ff807ec7afadf8cb354d3f77)
(br 175
(br 49
(k 6 8 0x2b5aa7f635efc56d5afa99808c6ead4c5fadd68815b006ac1ddc81023335306cffeac7f6c97f1209d71ff)
(k 8 13 0x1ac041949eadb47fc0ffc08011ffab3307ee8f55999dd9c225e4ab6d1ff03ff5a2facbb54cc3ff5f8663fb01fade38e2faee8beabe6be20ffc0e1c5315636465f84bdbb849bc827ab6d1ff05300d58ff99f79560ff938ffc5f5bf1aa5fc4e1836d58ffb584ebebca6a813a98ffeac7ffbc1ff87e8fee1f657f46baaccc894983f61949eadb466d71ff0bea667767089792adb47fc0d9ff87f77eee6b8ef56661fe356d53e036b5a7c85f5791fb270fd0011b27ab1ffd98fd))
(br 58
(br 193
(k 6 9 0x4ebeae6331141f55314c4abe3fe398bea661b86efe21b84e1f5f639918be123fe1281c0ff81db48c12ef9a0ccfc2f8ffb697f2e3917c5f53339ea829b68ac624609770ff)
(br 202
(k 7 11 0xd9fd8ee49c10ef13865f503fe66396a83fb492fabbaf9800b68ff882723fea86d1c808ab030fd77dd1aa061fafac39aa03f72cae07fc8c1fa364e01dddaa07fc04ae4e6a8ae4edf7ba3b8ffab0fb20b6da3fe0da023fe4e0d9c86a7f0deaf79ae73004bea1ff330375f62339039011ff2706c1bafb1fdd42b56cfe6fe13aa1b47fc0e46802fe038fc6c8c7f0977cd)
(k 7 10 0xdb1207ee38ff81faab07bb830858ff81f149775f3004153f97b8bf0fd3105f6d1ff3980fd6d0f98e7c2efbfa125dc5faf8ffaf8ee83fe6a87ee7d62ac047f43c3355ac375f517e1fa431fc041cf09b44e3ff03f6fdbef776439afa8e7aa35473b235785cc3fea8e4a43f9566f5a1b9c89db47fc5f8181b5cf970c8c010977cd)))
(k 7 10 0x1cc56df87ebea66134468a038957eae49a9bb853732f83973df735c7fe2b92c483995ab818d7bf14cffe4c7fc01498e46209e796120123fe6aae4e1c8c45407c99f8820a877032f709e6ba155b017f09c2693cc72562a00bf81503e2bfe1f5ad0f3f1ba9))))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0xa0008310000000000000000000000000000000, 0x2042002002094010000000000000000000000000) :=
  (br 117
(br 103
(br 92
(k 8 13 0x6af2a3b59dc6aa483dc4599f7c08660f7338727799e2c3f4779989ee27fa8b3c0c784f50304f523b58187e9cadd374ce9fe339fe87fe047ec3fa88ee0eb58ff021a6d84752c71fc346777c781e9f332cc073f3478b2cc7e6720ff83fe16330a2868e3ee22942230fd06abfe81a9fa568a17c5de1ee04ea8e89fa11187eb58fe078484fb31f9edc08897f23843db0b08907cb1e9a807859ffab435463df5c4f70754f00c7fc7ec07ea7cff789e6fb13c7d51c1fb07d91c190fd5bd)
(br 148
(k 6 10 0x2f67ce4441aae3ca670b345d75d05d0b07bd39db2f44e15090039dc2c3aa3ae0e42c39088e811972b71022722cce4eb26d7bd06adb7511a3f6721b7123eebd1ca8e2939770fd4f)
(br 162
(br 64
(k 7 10 0x15e568a3543d55e770b07b2b456b0ead52b1aa0e623380f66d5397120c660fcf247ec4f37d13ccd54784f3f3d739c309e68606ce4fcf3d403a7984f6f31f713daa27d99ca7ec080e0d0ee0e622cddc7dc470ce0f66d5390fd09c7227e8876a0090e2c652707bd)
(k 7 10 0x17604310fd0394f895f3072e233c080f7ade2188721f503dea6871e53d93dc2f8bbdacf6ff609f8703921ba523f313ef734817b2301c026701c9f01ed4e4c4071ca7a8eb916092788109e0e279cdec7bb7881fa81890071ad3f43f6f53415a0e16a202d442305b89ca1faee0051401d447fc3f5ac4f81d7a1))
(k 7 11 0x15a0e3907a839d5af08c16ee0e89f1dc5bd06f5e0b04635c42b435fc32bfc9893e121fa078720f110232208d4bf82aad1521e69e9f09810a440f787e8ea816c80f34f4f51fb062ee3b87e8f702fa11f544f91f35dc0af781883e88560975cd1fbbd03))))
(br 111
(br 193
(k 5 7 0x3b82cd61ddf5842cd6f5dde035ddf6040eb0d776101a3f60c435dc778f92f303bd)
(br 183
(k 8 12 0xef8e1faab1e49a85bd1f407e2df63f60ff08525e6f407e29f21fb0fdd91dcc2fa03fc3f68f979bd5f15f3077230fd0d6428bde3e5b418a6bbde8293691d59b2ab04f0d1f882d847ec11bb84d77617d07ec27c9389f30a01d6e3e5b424c8c2462ef7abe79a6a9b64e4f02dfcab0db1ac7e4627e23f627ca3e5b6f57cc6d0da9f27bddf1ef0792f70d63dc359713e57a06b6ca92b7d774f15c06879a85e9553f43cac0ddb1915a1afe2ac77bd912f5e4190a9350fd074d31dd)
(k 6 12 0x3f1cd770ee17565e81756106ee6a80d178a7bbeee6bbe0405979828cfc87ea3ea175782920bd090bab0cd774f812ad0313866c8d5d766b657a926c80847ec3f43a4f7a1b722410fdd5a16b)))
(br 101
(k 8 12 0xd901f30ff3b6c81808f07cb9a123cad6036b5a7bcedb202276f6458efbe06840eea73400f35846de6c087801e84cc3f86742c2779a0187fd98320640c03710fd91fb13d424944436e16f22d6063231ee9ea579ac2f78149b3ef077510fd9d703cd6e358769ea5bd0836dd73524b7a10fb00d03a127ab0d982397b8db275bc7c818188e885b6d62b817b636c7dcda9f26103a136d3d41c01b79806ee0f50f6861358e6fbdd062eef606c200d1fb7b0271f52f742c7c8183a03492f30fbd)
(br 104
(k 7 9 0xbe2d7187566645a045bbf93f5c24c08935667de1976c3fb6e3dd6c55849b624d58c8a50d2976dfccc4bd281fa6a1b694240ee9435fc1bd290676b3db77cd074ab0d13d5601c0c925ee3d9dbc8124b8ecac4ba786bb82eadc35b6fe13cda26adb4f4f57d)
(br 102
(k 8 13 0xdb001b0958063afaf2134addc196d8a90906445b6de68502d36f430ec82a196ddeda8ce4f50ceda6db284f51a59db63fef53fc0d6f43cfe0d4ec7e632de81fabd4ddb0717a1e65ea68c9bd0f53d434de9d8393d4355888350fabe9e4697719a061a8fa95666b699c47fe69db4de8482ba50ee82675e97b9376e7c17d8881e653502242022775d8ff3d0218e80e58216535091f436df62de43d95bbc7eb7883b7d1f53d52c36be81fa47ec80efaf20cd6f32b3b772f74f)
(k 8 13 0x2787e9db38db5ba0d3ddc673481ccc01baf84d235c448b3135f6d3c10c37b601a7ccfa86731699f1340187e988420b1ed0f6c1ef46cbb87ba10165e6937a01fbb2ee074ac120c96e123d87477b3315b05b31070ae0e1ef143e7c4188383a610fcd00da931b33bbd03364339da7a8a93100effb2ee0913b31070882d43cc543c007527b5b2a43ccc41f3408bf8112f531b3bd430393b673b807eaf9988240f11bdab85))))))
(br 111
(br 122
(br 177
(k 7 13 0x1e78c4dcc7f50f51fd474268988f95f36d36d820987bc8181ea0910f556df78b641ede681a07834bdc0fa50ad226226e6a217a3f60608818e58784d230d1373611e4bdc1031ef550bb5bb6e61885c2ed6a1f6dfd43f46680f556df7b98497f50d7bde400bfa9c206529fd4a57bd703c565286b989c087f9ef167decd6d00684b6c8ed4eb7a09768918684b6cb93113ab)
(br 197
(k 7 10 0x1557c4a406d58984b8fc808fea1a6681fa8e137d09f85cc099390e3989f689f2737d0272e099af7b5a5585e2d6aabe21ee0989273bd0feb7abe2f208a7ea17a1e35a1facb818697a6b00eac12ea39a3e22f981b98097a6b1d6d)
(br 207
(k 5 8 0x1cc047b02ed7ae3a39aacbfcab0088f8f784c05cdb406206e6a2617d)
(k 8 11 0x1e40c0fdbcaf45c3c8e93cc01a481fae77a4e04dcf540310fdb3ef731421fa737f501fb39ec81d49045cef49c79509ec5cdbd5e1e50e7ba3fa8db0fd40b9948e626398e6aa0350fd1f173db07f50fd73470a20fd7f50621fae61efca03f6fea1fa12424d6c489c080e80dfd47eef42687e8567286c0b9979be80f145026a8b984d736b011f11ac74735583b7a7d1ad56be22f56d579a559cc4c03b7a9e6be6cd0be78e3f1132f3036d))))
(br 152
(k 7 11 0x16c7f4feb1fe1a0587f55e8981c29661336c05be8fc8510b037706a16fea850731081350f02c041fa2f484442043c81cb5b1024083a799a809b9954065603a053cc2f6c9c5e898735e89aa821cd00f30b7313a520c07eb980ef4056470292bd137d1cc026179ae74baa01f0226078fb93cc007844c4211bd2707f90b0248c4c4208ed826790bfdcc9c039d76cbd217d7f515)
(br 162
(k 8 11 0x5a780e152b00f1f9150d13f3724f839880e6ba84cd7315d509e66a86bfd6826bd2f5ec773c8f9875bd3bd08b80e1ccfabd077705d0b7fad6d22c2a35df53c5e9a90cac0721accc55a1275f546ac581c218fb9ae0b074f7f513cc2889e73ea8e21902564f30b0fcc362c0302e84790fabfade8baa840e5ad8962a08c2cd6059ac7c6f481088d60581878805dea04bddbc49629544d60fd56c5d150fd1f12b054979818063e37a1fd47c57ad6087525ee1f1814f327)
(br 102
(k 8 12 0x1e111023a3590a1f1734f37f0d63a07c4743f4118e8180f8b5b9a041fad2122043cfe204f6ca2e90dfc422210843c2528847d413528817f904c8e2cda214ba1fb7ad2708e6c26684e053cc5ea7c81fa3540d847ec74242c0d4855c3c9a92c3c7927c133e97ade61e639a5878a843017f06f1648bd575fc422202e3dd0a1f10db7a8fd079a146b4092d0abe25f202e2c5e211a1bd81e5d2b5543fabc8b81e643ca09e6e6960f30e7a5731b479e1bd8513092b)
(k 8 12 0x22cfcc0fcc5cb8b97a2a120fea8b0d5d53e5c0913cc3c133eba8a82a1fd4fa9e1d5acacd41cc42e868435d204ad3cc09d281fad60750413236fd196062e86d484bf817a503c6a9e13c4562197ab6478a4c516f18b5d0d7f0e6a2ab04f3036155df880795ba93ce950e13cc1c0713ce2efec28a780d7f8b03f41d3f44f35d2f5312ac0798687e60698bfc58feda0547c6f40bcb8eac7003c752fe15ed05484136a85c1d3d9ce5e94459f99172e4f881aba1b7fad090b)))))
(br 103
(br 118
(br 92
(k 6 11 0x36c870798b313ff006cfca7eaf41e87b63ee1881e02e3dcc4d41acfc80b8b171c60f739b3db0708a420c8d4240043f44777ca297a83fa1a3a9a98cb85e9a8786a12086172f78fdb27)
(br 137
(k 7 12 0x548c240d310721a06848185e93878b84f5ad13875310707e6ce034fcca4e421ce4a49eb420690c07310347331b32b4fcc0729fa3e6432b21cc41f70d3fb2f70073fb311caf45f6c3c9a86a1e1aab8391503ad94e57fe5c652735110353f33900e171f32bdb21)
(k 7 11 0x17a3e2e6390bd1f1731cc7f8390e63ddbc4961480bef7322de40f7391f12117aee458fdde45c07dc5256ee13fcd416f25ee1e4a4bd1c8f24e598998d3f317aea38974e684037355f1b31f99c97b83ed8329b8f47243de9e4a4149c8623d75971719)))
(br 114
(k 8 12 0x3ff0d2185fe058c89c313ff13072cebd211443adaeaed8563101717b60c8752b0c8ba17b78e0e6d82bdb2ff856098687efb76a7fe06ac587ded9fb82ccc6db99381a2685db50d2b8983ea0ce2f544f31583ed8cc380799580d9626216d842fa012ea2e4d0752b07db3302b810f35a9cc4f307907995bea7ca880f3bd17a991373692700e521cc521e7aa03ed80f3311d4310f349166d2d503c59da330581d6b71bd13190f)
(k 7 13 0x189b63d4736c07f6661a622f4a43707c6f4cf6ed46da5cfec1fa8f0e0021245959b83f38b174cf6eb42b2f76c40be86840849f995ad924503abb61ac8d026e66279af49c3c01de49c17bba7b79190332c04a65fcffc345cc245eb9bf938317300f2f30bbd006b38c4bfc3cc4e2cc3d5a1396035da2f43c2dcc8c644c090249c18c3818b38799e446b882c0b3ffbd0f191785)))
(br 101
(br 114
(br 160
(k 7 12 0x57b74a39999b6326d8315d19156dc6b9aa751635e847de97bc269fd801979f08cc0ae95342dcf343fb13cc279a885b9819d7071d71f37b019ae409acce844f32cc2dce2c6d816034da11f70e7023304ee602b0f14f1eb01c0858269fd819aed6e292260e8351d0f6e6065e607524cc01bc934733d826b9bd819798e6c2160e9e10335d08272697d84ddb754971bd)
(k 8 13 0x125719a1394204ffd6edf7ba0c8ff27feb752f78b53ff0cadc2ba5cd0812f3e1133fe21fd17d873021605873027fe2605de87fe1ff82c0c86137844d0b0621a7fe26c2e618967b6114c40bdb1306421dbbd0065607e988165d0c41ee05dec5edd480195a681fa62c20e07e8fec04cfeccc40999b66d999c6f6843ff0fdf6d25ac09b436a1a5eedbd8133b9fd8db71bd0336c394b36cc20fd0b09a1a0fec4d5c25a04d627b67fe1088bdbb3337387))
(k 8 12 0x35e846b826d79f2309668b09c08db3f31e838e6c0b2b5d09982798fdaf43c9c138b80593878482cc3412aa1617a0f228701001073706844ffdfc174e51c19da9b209de93c397a270f2f472072176aba098161b4847c6f49c1f6d042b3f8730f3310bd19ad0d5cc240e7b266de958f212321cd667fe76458e61e63ff3f80fcdcd949c241d8fdaf4570ac97090d73191303026fe04811bd1cc4dfc9d0c5e8443c07e9b8c4127fe01e70e8e044d63e6a1b304ca1bd0f191785))
(br 95
(br 108
(k 6 10 0x2f44cc40798e77a262a18b682600bf8158798595ca91cc4c0439acc3cc34c406affa644d1fea5cc3384d6e170b0f56849ff856a7c1de885c3da47f0b958482e1caadcc179f1127)
(br 114
(k 7 11 0x621e13cb701bd552f407eb868062187c5ecc76c313ff0ce9e098db7367e100e8eb709839f081f6d9ccce428a68bd4d691a403f7ad9ca22f44c71676900f84ae7c6d8bece4676903cdb6f11b68614818f895a78727d386f407cf8ce721e65e845de87ccad3f46dc58512b0f1f94d7327)
(k 8 11 0x25cffc1f4ad6f6c1095834338065d540c4d65c3112262391f1db3ff170353b0f8ed9b604822de236c0d4214873c2e63e37a5f6088e37f60ca2f75d116f106d01d96e84f5e5cd1f1691bacd033353d41f5e50d9c090ceda2b887b7171fa21811214fd7386aae5eede22f5b47b791cd7a5ebecf84210b6e2c97d9097218bbd391f12b2701a021c843d70ddb1b63ea2847c53c0e05d2f7db4f067e1db0386746eda797d9c82f4067c2419c2d3c179f11692741)))
(k 6 10 0x55db170711d05c0bf2cfc88ddb072b7d270fa4e8213c286d27aed85c35388123d6f1025b63e24e6d89a0901f6c9d04db1c85b8453e67d471692715bd))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, true), (163, false), (171, false), (131, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000b00000080000000000000000000000000, 0x8080040000008000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300800000080000000000000000000000, 0x40000008080088000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300800002000000000000000000000000, 0x40000008080088080000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, true), (99, false), (91, false), (97, false), (105, false), (101, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000300800020000000000000000000000000, 0x4000000808028a080000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, true), (110, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0010300004000000000000000000000000000, 0x2042002012490010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, true), (110, false), (135, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0008310000000000000000000000000000000, 0x2042002002094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3.result

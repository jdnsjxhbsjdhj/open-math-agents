import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 8 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 40016 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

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
def choices : Nat := 0x224160403bfc07040c04a290786c183b0209c20121102c2c20fe818801c167cbe01e0a80bd84f000e3edfa7a0abb9f81a84bd5c8ec76ba1e4177d0781a197a089eef10f89852ef798b50add10b6c501b780b9d2e719388e023123acf83371b99b03418345aee143b95d4dc160e1102a7037992ad63b3918d44eb584a73220f59a586f8e8ec371b0d542c81fa785e546d0acf0d06a90570cc200ec948d601749e391f109b2d265b18904532125728634b3cf2c3481b144314db4cca7d38af48ec15fb091eb22b28c787b2814d146062148c25741a9d74a4581c88c5937b28dc742f27d5e4e3417c968e3a9dd78512aa50b8b552998d44d4c2cc98ae4921176be5027086972d2acb6b731ac58ab4561f93467312d94ca8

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
theorem closed0 : ClosedState 279 (0xa0000300000400000000000000000000000000, 0x2042433016490052000000000000000000000000) :=
  (br 162
(br 77
(br 146
(br 120
(k 7 14 0x3e25d88c531f1990539d27aa67a4992914bbea1023be7dbbcba92d51f7b1214c520fd8041ffa9df011030ff0ff94c7c6243b5130e74a5ce801f4a583bbd193a37f2c5de587f853150aedf8f5799d02a5fe0477f2c040c3b8a8043d554299485e644a3be8eedf1f47d9d07dda8075b7a2e061e5891f0a7320187d1e14a3c4d187d2f32394e47bd1718429cc81811610f5554d)
(br 125
(k 7 10 0x756401ac8d800fb6f476b401cc89d034785dcfb5bd25cba4caed7dcc714aa72e563b6ef2ea45de1803bb1ff097038b7d02776a63712075540ac4eecc71d1b4d001a70d8c8a61fa1f6b45d56a1853c31b01fe225d1f8967)
(br 119
(k 7 10 0xed395841fa18e221330ba82ed7aa38c2aa2a2644eec9c031122e552f328cab5207e8cab324c9322a31e5d64111f45c159dcffc7e251cfc9d06c5408e5c3873caaece72b0f1128e44818897e849358788973949120622262f62c5ea262c1107eaf4238bc4f7bbe8062a9fd788cb1bc74ba7)
(k 8 11 0x14a6c8a2e1e46c1cf160614d9453dd599d00c045c9c0573a4ab2ac9383622aa0f83600d3801a77f7990fd4e0d2364e3f0fa034f3f210f4f065d29da67cc640e9f80199004bd69c3f59c119bf53461708cada903c5c11671f011679d185e7417af48a4151c0aa9b1c17e95844309fcc1faa6073a0180847439fb8bf44771a58293814888f90e86238b953aa07d0f94717136d7aa020ffc116b67043e7052220f6ba9d507a789))))
(br 138
(br 110
(k 6 8 0xba891ab120fb650abaa0d14fab12ea066d2aa07dc4ab8022518e4a6387dd81e5d93ec43d7897c95494a407e55c8c46aba38079901f1c0789a91167)
(br 155
(br 111
(k 7 12 0x1163c7a9f41a1f0f2d23e83b591a0c8fd8358a83f3b1208c68334f5192f300e128463d4077d2f5022a61f570042a1b323e200efe61f707d4667e40657de66346c46888223ed7d9ff8913f707a81ea8f430051222dea0fa22430ff3c83ffca1f20f27ef0e1ff898a6d2d68e5d8071514a05e68abfbcc807150076be9131905dd78b583c483ebb07e745ea190ab3ea32c1dac3e1ac1cbd4530d990fda9)
(k 6 11 0x1f00594a5bf988cd61f01c9752bdd515460aaba84a12a3fdfcc3f225f18f80188afa86faaafaa5a6c0447c6c1147cf574d))
(k 6 9 0xf8ae754d3382e01d552c17750cc997513246a91f0a6ea8e0ae3ea3e0447e1c5e242a91dd4ae71846550bcc83fd67d811afd5ff29471f4d3f)))
(br 143
(br 125
(k 7 11 0x1f9859891b154a9d50d814d4aa829a9d51651239c4c3a9a3656a63543cc55870d844d4ea9d6528701d898b1b2b074fcdf429ba48e01a3eb9a591b676914c449f83f63a3e20e91da4568eaa802ad04c011d5dc4ea9320c2a65637cb9e26ec27a898c3891fb1d1b03)
(k 7 12 0x771f2b9d4470531f1872a524d72a248aa871547ddac0d9c9500c5caa0f8eaa608eeafa532b3b8360da381c481ffc722802957d0a68e165cc6da4bb03670040b9fa9839d4c6eecac1be46c4717bb034d2704e358f8295713829a32aba95a98aa1987c012a94cfcc5df40ac78343e2777eb))
(br 141
(br 73
(k 6 9 0x138330157176319e2ec22840413ec9c03a79d08ec6022e0ff8dc487d02f9eae0034b7d1775a70ab5a2e8f801888ff843e7d3be8b938aa1ba14d)
(br 85
(k 7 12 0x671f45c3ea9976ce00f31f7d0da6f6e38ce2ff14ca415338d8c20c2ca2fb8893a8537b46700bb1afb97994800a7ea853417677d7f7067532901f4d177d0fd990c746172640887fdd6759e3450c59425ea451428a07a9861f4563888ac7fc33c9e8c36a62b61c0b93808cf4fb0a7774236fa05cb21f7d6389)
(br 193
(k 7 11 0x11236448f88aa7d813050bb962b91bb27067871ff02e334459e1df40ba68c71167533f013c383e1faaa0ad0ea6ed1b4d00c1b0ff81f4fb1f11167a707d076700d172a938ba016723224aa2bb38f8b18d31f50c8d1f672a8ce17dc4403bb891ba1)
(k 8 13 0x5c8c17e70fd05c3aceb3c680ea7d8ac4c631518f7ec3f50b7dc481733c694e538994e2a3f894f511ace44d195446a240f4c5d09d18a577743120614c9d0aeee8625146c1b2a826be938cc4d1f17112053f6723cb35413ec9c7ea7158903f7d1f13b12c60632ff12cae245453c4ced7b8fce3e407d9c1bedc703f00ec74a2a0469e7403b187d0703bb67176c74621eec1101d08dc485dc4b1801b9c077ffbb89a1d5cba9))))
(k 7 11 0xfde08e5151feb06405152715c00f538e1ece00d5c07abb1d9ca40b9552c0bf1ba8f2ce10f2afa33818471f774d3f00763d50ac1c44dd41f994a5be8e31f774d1ac730080f2afa0083f8e7d2bb48006a6648ee2256367a708f77c105231b292f9463251f0a40b94be98c05f9dd21e06ae1f78c7dc538d8ce93577c257d0375ebaf)))))
(br 87
(br 120
(br 146
(k 6 9 0x8ea622bbd1811030fa068fa9045ac04531120653a30b857031997a8a121f612ca42922b588b1e719c671e7b091474af88528f525b0853c657110307)
(br 144
(k 6 9 0x120d472bb8fda09d68cbb044a087b1d18633fd17082876b029570f63090fb045533bc791e13dd8f3d0431d3ba81e8f5707)
(k 8 11 0x11e9603d4ae12821f62b838bb550d0344787fad746552b155f42728ca4d612c54031e0d7702c0b87038071503e3407bb2909c27c911855ac240fb0680d57c90058493879fe8160780f35273a809181492ba81eae2ac7260c66b52070586a1aa98af761a14f1cc7ed104351f1082ef53ab465e97afa265040d576317063774128cd40c757630f4100d2c3ec0c7ca821e250b055825707094f7)))
(br 110
(br 111
(k 7 11 0x7c4078d15c8dbb5f101c0b5f10f01f1990d05928a68d02eec0112d399841024fe61c41c31121f643839ff8890fb5f100f4ee200c1c96bc468082901e1075534494b88039761a526a4a729ca3f6468d4bcc0924d48020fb05a387c98d205152660207d9)
(br 126
(k 6 8 0x19ab81a8f8aba7b8e22b88ec823209b23e26cdeab8825311eec35d93355094ea27458470fd5e84ab2ae2392403239a7b4d9bd3317)
(k 7 12 0x1cbe207c504eb160f02c0e4a03e1c1f60133052e20f95c3ebca321c147104ccc041c73dd41f6457027eb8ba94816250793d184fab261c408ba95e2c15d5271a7d9330103c45f095c440faf27b87d882458826706173e3a9b24e08fbd335551d48a9650535e4f7410a746ea1f61385a8df4e3e2eb061604f7bba3a90a4228e1479f8a2d45393291f1750761)))
(br 111
(br 155
(k 7 11 0x1f5860040c1b6d06cffc4407064bfe021e31c44d2863483e23ee188d53348d2fb9a0272aa41c4fbe8dec8349f5ae56bc06c380e488d8060d3ff110d60202e3c52ccc018386a4c8a869285e6a900ddf0dd4b2811c70d8aa494fd4cc8360b474383)
(k 7 10 0x419be1f10fd3667c3961c246923a98748283ec0e5e938931c07938d3f1a469051646bcd010cd5ff1ffa5889e5871b22443050083edd9ff8d978d211e34240a43e494141ae540666430114d1221c685821c7f28030f3471b9327))
(br 113
(k 7 12 0x17bb26a0d83a87ee1c7c4375f61f94abb24e09f645e15a243ec752252c2cfc03f51e025e1ac223f31ada40602096eafa5eb486ec838ea47caf1ec700d524f51d7646f12c7c63c04752b86837b0ba8fa478081b169617074e08f0a938639384a0858820fd5a869589920b78aa4410fb0fa56690d03e2021043ec8e3cd405fa564e4f55a8680562e0c8b694b0ba74f7)
(br 123
(k 7 11 0xe3c583752a5325e365d45e8e02817f284a8c3ec0f0b1f176360079a019fe9ac0463d1809870f31bd901447298085fd5312cc376365e5d8ac6b06cadf4238caeddc0103932708e0e07c82ca90705e0e8e3940f2f076bd5a7)
(br 116
(k 7 11 0x1787f9447ad39051e0c0c8f886c1fbd01d76104ff40e1fa8eee09c7c4bd4f70fb488e00fb42c0e058a629c98d93814e2d920e010ac1b8306d4f1fb45314c6f553de8c030dff7aa607aec841771f4751d5bfef54c2709ddc1f1a78fa923c8fa74985847c18f880ff0337e3f0422f7c3ed4af43fc0c8b592f0755)
(k 7 10 0xbc009781605929164c9c0fcab90e2baf88791407ddc3ec8f0b334f701f65e005356b0d978161b094870e0663e39fa235393273b43594ccc24929ef4602c1aa7034d53dc22ce80fa7012f03f7a9327443012f7755)))))))
(br 82
(br 135
(br 111
(k 7 12 0x11c14f941e627da239a422a482ed2a90d91e7e42297e84d43db32238a9df5d899bebb155a8020f0351417117f7394634cafd4e54f5df5d94e2a5385ed7b4640bf2d201d4c37ca5e62610f7435e52301bc10d6fcf941aafcb75a45407d9a879848a7b500fb35238f9f)
(br 113
(k 6 9 0x695ee836aaf682a0695eeb7c9aa1304a160d2ba929c08c34ac15eab4e9cfe53d467f88cad4f6a1240943fcfe40b8bd5238f)
(k 8 12 0xcc5ca705752a60347fc29f4c2e2c8c05ea84d094e079a9816461421e20928581f0f0fb0064a0e1201c1ae60340f6a0383f51c541397c444209fe87808b81e31d484a1600e84ae0e06aa7421aabd60afb47f714c531beda31143e570112b5d82248a2a98682e85540fb93f55c00918222a82199149c25b40a75266aa18a6a46a30fb1542e95ea838bb5901e6463d1a87b42bd51b61)))
(br 143
(br 125
(k 8 13 0x38cdf2388e3d256f1ec803256d44844ea9fe964d2249a40d5d765128ecf3a01ea6568d0944c9287c8aa09274895bc6ea17987ec47aa826f40940d5413523a161b66353d501aa9b9f58532522b6aa868094a5d54ceb550481294b9b659cd589072a40346a38298fb9b642534729a832d9dccd41fb3983f6bee3a466386401b689247673503f6063a261652e9207524478936a7f889910780f25d48e8a6613683b135e60e98403e64515b41d896ff8b1329223ea7948947c32b1b)
(br 160
(k 7 11 0x33922da3ac4825d901ff47121165f24c87c92b68285fa75a2d2c11d28243c556106a1ed60aace6a15584054b75a9010256d910089618654c7c60564ada8905750b0a60191554ad096d2641aafb919cb961548ee5351367001e5f2ddc48d85608e521e91bb05c09019489505873f4d)
(br 165
(k 7 12 0xe33383b180ba6ab82eea34b3a389a38fa4063890d7d59c0551d352c04d4a65d4435781f64d01e121281b38fb80e4d11d9c2687c8fa7e9120d02a8e9a96027ac052575cfb134172680e4d4fd5708e46156719d120d095af1f75a6a5838d4e268c2e7584bacf89489a44834051f4b1a423476702a520345ca389e37587)
(k 7 10 0x47c30f11c0743a7e92b38710141a4a6eb0ba81f2c80601a7e9970c3c017111c9fa027948eea4ace520690e1343ca4ca4b1f154554902e2a0147570c225630688e238b833d4f2f94154709057528f1963a156ff552975eb))))
(br 146
(br 119
(br 165
(k 6 9 0x5e240cc1090253d4112240c1503d3d40fe0e584979822448182a15a7a98396135214814e90285f13f5291471206233218e569d0f00a0a656ff4cf12220c37fa520f1547)
(k 7 12 0x565e8b812c240c742a01dd88a2fd04789170311044c253d6174445da7e8248dc495878aa1b0ac24768411044ac3ae24441f7641022262ab0ba81b4489fb5ea8e30aa95a628a44c294b4fb39eec549c38db68ec22d4263a4fb2c8b29154b0540ade8b829152b1104789bb02ea52303d78c0b9f9a38a8e7592b0fa7))
(br 98
(k 6 10 0x1127e1ad9c0ffd1c5dab134e048e58919c1f13067e5cb12fe2260923608eac49588967d1a10112b8900d1eaa01ab48a2e09eb)
(k 7 12 0x156704727a31d4a12bd58907caa228459c4505fa7e23120a2a408b3b5d3830f3ac913160c2b270d6e2d4912d64e2a8062fd6023382e61848290f1f89354718fb38465d07e24268401b0a3c570912c223f917eb0fb0bb0c8131963f683e12ce1deec27d8040a2aa7129f27015ed674fd381d32f148c3ff27e845c318567144c6aaca7c1d892ba11b)))
(br 138
(br 155
(k 7 9 0x718114d6501f23d9445355c3542c0f120d95c044a73c7d352c074f8308581f54071789061554b08e2f9e439863c00c44fdc45aa91d2c1d35d469076d4470378a1e61a81a34c88c979899320441ea408e7a3ba8a91b1c6d62b78c3e40b3ff471567)
(k 7 10 0x135d43ff5705d9c4fb59c69a01747114d5713e57227051c89227061c4f85389a90b0e329cf13216297182a68fa5801d1c12e2c3848998721d1e8e24a915664148f8adc5870912296148881189e3474d04d47899f753f))
(br 141
(br 125
(k 7 13 0x63aa39a4241d33aa83ac48d494e222f48e938d6f19c664a2f0829a6550488d44e9b38383f1a875b434690499f1179cf8095f74fd18e3a3508a0abeecbc52313e3e2449139a1f10f30753f4d50259c078ecf83b138a266a8478d6a87980fd8798ecf80880717920882879c4958d807e9185653070ea2be32243c7d1c1d5511d8e0e820879a495c48d81fe23d2f0d5a14cad7ac11f094d)
(br 160
(br 119
(k 7 12 0xdaa82b81a394eaa96011570ff05068aa062a855bd171313e3e238b81517552fd0fd0adc5258141107fb84ae5fa3e17a2f1604a1a983fbafadd8e18b2fd007ea485d3cd9b16968f9e23d1caac2068db9e05cab7a156f6bfc4c0f0d89f20a11c5c451fb92c14a31b5f52f44c02b69172bd3da2b42453a32f45c5dd19128e3617ea57a49505730419f1be587)
(k 6 9 0x14cacaa891a59c44a298a4a2262c44140bc49846ac4d484334b390f12d602025a49f613024698d6718f466783e2e5870f38902fd02e78f954c30fc3cf8d833171b43363550d))
(k 8 11 0x670347e4d45e97f5345c38b381c1a094e20e0d291c602070688b18e34fd3a85184c4982ce0e0d0751115ca43ac4e0a38138915a17e3751128ecf0e4c86b9515f180a4ad2c14247d34fc4d01e114d6503c4ae3135122203a7e9121c4279e074d65572240551f040473ca4e7591f4d4b05c070cc355410e477a2e00ef5543f36382b7a35c4a3a6ba8c63189f038718e3de3c46991d34151b3ff0ea4c91c453436dea06d32fe60d81aa475476b67a7)))
(k 7 11 0x2ec6e2415c8a684dc525435570302a2e550deb01e1f6070c2023087d9481512a3e520ac38ce1f23e0a69f83e01f56244483821ab5ac4c6375016708b4be31d430bac797a815e7c38aa676bc50e2ae67055151f9264b221c7a980ae59f9e7a594a6d384118c24290a8eb16891fc8b87d8ae718fdd41c1f2257a2e47aa91a14b98eb123a6b4294b15474debaf))))))
(br 135
(k 7 11 0x4858c123013da0143f56bba3ed611846921b3e142aa1a34582ee306654c1187c9a68453a31b6d08e450d3346c0542c360fc34362332a629ad5a2470db4806bf98a4af12b586bc3821be1a0fcd1042c04470d8ac186a0b04123010d455ac609798541c151b0967)
(br 125
(k 8 11 0x1d7403a080e521fe5a81f6070de280e0ad4c6c173ca9056a6371e00795bff91a9e242ee1b3b581b17aa68fc04a686c07025345d938561f2379e07f8fc7fe04a0f0ff95cd6bc50cebf2269181b4d2359d4c2687f89bbe24789a1fe961f88f9ace121b46da4141b03f4088ad4ef53437640d918360d355ff40d2a9341ff076f46c8c0d2681a3696a6023531b6d33b495a14cbf201e50bf2d61b47670993)
(br 155
(k 7 12 0x7c1676b159a403c488e9aee068ac11d34cf9a269f8750d0fc8fc445ea395a99a76419e746c0e045bc04bc0b0d84b0b0dcf80a8586867a4a3ba84749570168e0d77aca99df1f4d0192f3131bdd491d904c29750109a6b1ac2d1c11c3e4d732362ace0381f91fa3475bd474d8983)
(br 160
(k 7 12 0x24d8ea6da3649a692600859269a619868e1be4d4c6c72aec36ddb651c0ac4a98d82991d741f09d949a6e780ace806240117a4d9c19c4f65269ad78a1a46d77002ce1326521546d2b5bf51e3644b597846b3a25ac04c393ed236174aa3f4b06cbd53134dd92247734b680109679305)
(k 8 14 0x6e681a3f26a01ebda15f28d9781a06b842a562b99c6e0c438d984bd4d770c29a41896ee1a0a6fdc33948282c2243fc16520a6fdc171e1482a69120e1dd344d5733868bd17c49120bc3f4d2a6ced68e0a69e27f2024fe5341601e12ced60136a7f2024fe534166b290bc0bc259dac1784817079e0a3a99c361c148282f47e28147722424a4fe4160589e24185fec14b2fae79480b830169e21fe6fd050529e23bf1c7a6820c2a8f1609ec87713c14d24d3a478525e1f605896b1f3f))))))))
(br 167
(br 82
(br 146
(br 180
(br 166
(k 6 8 0x112679d19d6c0bc4ab41f9a3c0a6d38c230c189a8b815519409e7621ff3f605c170fb9f503f2be2ad0ff3f5e92a41357c6bd1c5f16f8555f1afcbc5eb)
(k 7 10 0x7fa3c899441c8867275560d96e4135543fdd62d9c667a9627eeb78e3e3843ce32f902f725565832909a5213e38ca021faa0fa4142ff47f8a426e1ab7a4293afa475f49d3222187eebe2537f2120fc87ee5237a93853cbf395e2f9b1e95b026b5d7d38309fcc18d786aa13456edabc1f3c096beb6520c5f1eb07ceb16abfb5e2be2268836ac20b56b4d1f3ff9fbe3c5))
(k 6 10 0x14e0200938035e248b8c02270eb03af00d78b095e0c265eb1649f140a025f21f84ae28093f08708e1052f527ee4fe0c3faf0952705010f))
(br 138
(br 155
(k 8 14 0x13425a6a7989b82568c5e34e80361f9d6dcc21c7885f19fd2b53f7ba06a1c089979e7154b0b2b448b98155340e9ff969d1d4b09d5512534ac1ffa68bb140ba697c82e03b0815dfcfa5c68e7483cd3eaa3385c0f0e7fe356a45b4ea3af8cfd888180709e60f908a5c797a8221a1c67ea9607edea26c0a5838be211ef290101a068e93eb6730340403dc83445943a4ca0e0d1113eaa0be58ce9fe95b0301c06a58be6e403a6512ce9fef2925)
(br 165
(k 8 11 0xa9a1200a960487a694a7c2e4be49f052901105290109a9f2328ea403a7fb3c521b53cc6d1d05090f08999a3047122e0965f5cf291b40f890ae3e43a0a12170e05a1c0200a730e9a0e87c66c25e9621d239f5502ab6a2472072925012134144d6f707ca9948089fd47c828564f51266477a6a7d6d2c12e3cbd4ef290127c708fc4f18584d531344d874f9585c1344c5ffc64f5890f47)
(k 7 11 0xc29a0141aca4a0a78c0410c4ad652b9024143c0ba695cb1029849a9f1f1338180aa58589a3c8cfca05110f072ce4a2c4ae220043f4011ffa58220e03c1408ded8c3a699c012c44d32097147f52b096c48e7c79022f26a258d5dd9fd04b86af65b12bccc07afa9bdc39b91f61555b)))
(br 134
(br 156
(k 8 14 0x22cb4e036d550489923f68259c031b41204b394ad83197cf789508b3e38b62d9fbcc8291221c3e3fece723387c3b6559c0fd4cf9f8531f4f8822754c259c09892703e0307c259c74eac4d087f2648fe70c1fcf08fb1858047269c0472c7c68447172842624248d44cd0e08397f744a4c499929a904b383804e5f20a2999550064c93fc66139fcf7866a6aa176303cd491aacf806072aa177f705cb6c7ed2324ca799a9670d)
(k 7 11 0xd1d33f633c58049fbb3a7d7c42af49d2914fde69ce56da05d8c910cf5273dfcaf8b8d54344425868587e708a896e10d0cad6052d8cbc50cee7af1650fb006052db58476711d16121f6da05e1cd50ba7c1f671ff05c9f558b0d11271954e0880711c50220e5b956706af281eaa0bc699bd222c60601167c1a791af))
(br 144
(k 7 12 0xc619e9cc625650330fd2581d541167910d03cce588cd8401c4de40bde82534ce2218a1a5f2713098a21e2f24871b392d67783ce8e33287c84c6a87986acfde1f62a86888351f16586ace0d555856d8c12f4b8ce909d47ea3e287ad8178ff3081a4a1f201fbce22ab08d5091551ee092f3354ab5226a342244e5c0fb79e9475f111eb03)
(br 141
(k 7 11 0x2a9a87824e3f2fa44ef787ad8145087982f0edb19c2f967204a2455048d3a967a11542b09eb070319e2ad0a681e2515445ac30b0c040271455a130a6b6c8844a588822d6286b4116b0513f7a618a71311a913f6d7d2088aad6bd30c235396b60aa262204f582f5a9a066a8663572c29c3ded88110fd43806974eaa0aef48763170d27)
(br 154
(br 168
(k 6 7 0x1865714092927254120cd5434027bc94e253d61482eb2155244717eb07eb2a29c30a6aad50d63)
(k 8 12 0x3f52f9eb258024a5c41fd60e6825f21d6ab92e20fa11d12c27051d6aa16c14e6c69fe356841763cb18c342703aaa09a10aa09a10120a4f3e27e63185bc51129f20a4e00981c487cead0839b184f587984f50b9421226315046301b98b605d1d3fca3cb054f903a1258875547317a5870da0a01c09cb0522506842987c9de0485ed4be4c3e96304497ccca08092f915eb0da12e905c0c9d2b5b2925))
(k 6 11 0x244619b644041541f25228c3e49dac65d096a3f707c938e456b5ad871630cb35c9074a6841c0c0b86d3ac46dfea636d8fbd5463672901f2c60d4056d55a1030d25)))))))
(br 92
(br 138
(br 155
(k 7 11 0x11e0d4d910676b2d81c44bc6ff08ecf6a4f93ecb6523a685b4ce2811b9134bfc67cb6511206b7f892cb4da929df0238a4f806a9aa85fe8e9aca4f93e9a537a4a0c31e5ea67869be2f511a5eabe3386b28533f05f530767b7948089e219f221a5f2184a5bc01b52ab3e14d542f5474d275320f998b629cce9932c747674b0b)
(br 165
(k 7 11 0xa327c0f8909007e0a684a7c7c00a689a1218e564f54d0484d5313d44ebffa5c4dfb87af4090b12b2300e61c7534d0b47005ccaf54ec426918874d2f52b834ac26ef82c17fa7c834bcc0dbd1d55)
(k 7 12 0x90d60a4d0a4077c090053c45fd1a89a0d1d0c2ffe6fb08d1c530348f2ec596f401268782984860dea9a3a68092311d4d9c6acf89ab5205496874d0524ac37a0ceaf53a91348c308798a9cb01b821e64621d34c2a77a33926d59fd0bb11c27304b7a0fe701b7a0bb1232b0ced60d35555b)))
(k 8 14 0xbcb925039670391f6727b9039478903f52ce5e2209e8c2d82d840d6d552695e09e24aa16c3c4e09c52dfa11ce43c94250b67b900b672716ebcda5f2a628144aaf07e62a71c3d9c5eaa872ce4a449546d358e59c9ee400aa9b447072461ad1e9f56242e49eb524789672f115307e4b1544c8bcca416ce4b720ab233eb9af0ab3e044521e1f85b397c085491e859c23004054443ec0f013f890024e54a243a04f971cfd9cbc13c48252701d250ba167b909))
(br 138
(br 110
(k 7 11 0x8d0fb5f130b2845b3f8cbe4c21603eefddc611b625f26605f3c57c7f8cf0d8404398381f2d92e7bc07cf31c020d3f531c1a5f21629e224cc97981b7a054cb234f12d96b323e20a521320b6239b0c0ab61cb12449fcda83e0d53290b250e14f90fb12804b53982e02b608e7c23d7c482d9fe87d8e47c871feb4c012ff01f7135e3e263ad4238bcf1d4c00e9f25e7ca478d671118e7f2533f0f)
(br 155
(k 6 10 0x2f99bc022be648e17001a9df30c5f216ce01a52020b9f4b13eca19d3ecb16018be4674fb2af8888018930c00595d229a9df670367c946b0a4042f4fe4bdc355071862a010b61)
(k 7 13 0xc365b08041a02b658b9f050e404f28e59d3e095b42b029c3b1196e7112b239f1963e20bde857e5ef82f7a7f211c2c99459bbaa3e20d7bf62e9458a7ab7b8600803e9110f61555b28caa299542ec230c5603f0e1c6b47239f05c094ce190e0ff03c04948082f0c2e8e09ea1f61e0152c530f0b1f893f)))
(br 144
(k 8 12 0x81318682d8791a638788b393f02090468e7133a27dccca1f62204ad87b1dc80f95224ce225e99d3f0217c44424bc072f43414ef4bde9615b03ec74e591a1a5f22353e4cb068ef8d9d5fd652740d7bd3e43ec3c9f03efa49fbd0ef6517c88c6d886abd07adb182206a9f3622504789d511e90355316c9423d20e2cab61ab8606af89fa9aa0d6511cbdf01a3297991c463413a6a0e0fbef0d42ba90d5bf7c5475b0feb03)
(br 146
(k 7 13 0x75b15c2610c2d62b03c2403ef243e04fc07e18050f8104808556b1ac3fc6a8f8987bfd63687c3f23815e24fc3ecb63e33f7facffc0a61db401eff5af8848c71f4485eaab686b29eb5f1458bd55615300da60280c3f4748fd70c0a2387c3cffc16c167e2c14d1c125e61ae7c7c49fbd5f18111)
(br 134
(k 8 12 0x1a3f08167034357a47c41adaaa17c8142f67fc8d1f15f10d631103063150d13e121ff9858c1ff985ac11cffc243edb44387998d161a224e264563516c1b4eaa13ad5614f94eceaa1fe0b60b615518ea71397994e066f839c70f11675313fd2bd0e40e5227cfc2e0427c2c9c2427e8fd57c40dc30138e1fcad6641416f1532526af48f888939038a61b7a4e8b672070f22458c4da856893f9187d244f385b0fc7530b6325)
(k 7 12 0x16c33c27ac1fae782917c99e183d8c0430c2c1205f216666163012704ed614d8c3400b871244958249c0f08cb2568102bcf292f84f58b62dd8a3c0513a4e1e164ad6d4d8c2c02fbcb62d70c530d29631381928064f8089ffdeb18680a2d9c8eb570725d9)))))))
(br 172
(br 87
(br 111
(br 155
(k 6 10 0x1107a873ad889b454ad81176ade392dc80216c7c4360097983f3ef2998e3f3079e59729eb5209e21ea030147112f0525e1a5521bc731ca9195bb9af)
(br 110
(k 7 10 0x3580c94161ff82c27ea9977123525b90646a8d1136b76314d56c07d87fa1c5b17a9941add996a48386026246a0fd8bce362c460c5b1f809078d08e5214b98fc63afa83eca221f60d404350fb2ee360c4ec684a46ce8099d653503af)
(k 7 12 0x3f53e4f8834f50876f1e5095f720cba0910fca461a67cc8ea78e0ba9f22e899a48e121746e7cd49f555b0130e470723e475302401a997dcbfc4e804b58be4bf444bc1c8454ee71e2449b1ee634fc9300407ab682fd6b1ac3d47c44bc278a3821a78b5815947291c6c5da78b143ec24c703f4d56c10e7fe22d60fa7fe43111b6d043c7051c976890b1daa6091b25b927)))
(br 113
(br 91
(k 5 7 0x20f7c83d905b1fb911cd95b7d03f72d909271f42f81a7)
(k 8 12 0x275d0b5832f3f1726d2718e7e5e2205e3e220bcac5d358305e4f76d07e0c13958d40f97d388b5ad85e17e1815a709cd53dc4129cbebc831391234d397b5805f869ea7f121387e5f4e03d53dd5e31c19ad48088210444de23f615c451c11c46e49c05e3fba56355b12c5e0bf1c2fdd2b0441795807e95d4a7a8fc49f815104d220848c509bf5df05f834b208224fde6a9ee1f6004bc830834f53f89538f8272088c3e9ad3d4275b0183fa90fd1cc4125dfdd2b003814ba74f70b))
(br 123
(k 7 12 0x15e725220c046e62ebc3ed942381f63e30608896ed04b92bc3ec02ae02e0cae00b050e02e0c7d2c3584aa49d0723e20911274815d9c8ba3810c243ee0c0bf41f22a1f6223e5e7e2bd5cd90f505f58012f05e020b17a70120205c982a0d83ec07d848f8882205014412fdc3012f0141f603ec45b40b25b927)
(br 120
(k 6 8 0x3ef040380e4bb20a43ee1f61a83d7ab801d90ee4ea8c249d3dc3d405c947701410049c0117e83eca3274f70b)
(br 114
(k 7 11 0x1dc061f627b8d8a920f28368e359242e57fc9c3fca46038700fd1042e1cfe4876b6913f45e11cbcfc06444020a0d87a82ff0220a4636032b646d7724e0d43f20c194fb461bb867ba532484a7bd180fc44bc9eeee13800c043e57c4c25e160b7724e10f9200cac193f110d4057fc0cc08e7031100c057c419612f6b55)
(k 7 11 0xb663f693dc9da5e0585eb217e1808b665208473156ee49c940882c7c2f3f05301ed06f553de0c1782fd2fe55b05e355b05c180b27029ef6e5ad6c163e4a179062f3f90bd4db217d384eee02aa03ec8cc607a8822fc30bd64041f13928192f0223e0ff47e3d4bd40fdecd81ea4f702c3e3363418317))))))
(br 134
(br 111
(br 77
(k 7 12 0x1125d914b6362e83ffde07ea991845890a18d1f51b03e3fe464486915ae38b0f31f51b14c3ea1ff239f31fb03e660fc7ed14837795a53c68fdb8c8a3604d4c3ea0f8ff8a61fa465e64194f3f22987ea4c028f8195d31cc75f72772c468626a4366763463ce82f3f058947)
(k 7 12 0x2243495f82127f220e2c41c58f883a914c24fe42c05b0f5cd0524e44979f8f888089487dd78524ace83f5c7050240f84ca8592869065556ccd0742d3de0dac18e132f3d3a70092f36892d0838348fdaa45d88a3f083fe091ccb73fe4607d4a74504f281261f29189efa3960a7dada62a4c944f783131b))
(k 6 10 0x5aa81d0b0907c1b0bc5315a2ad63eb64185aab0804ea77aaa114477a117b5f49ff16cfe5a6846db423ae80397a3a98d64e0443ed4e36896875411d084824823761d25a11b89))
(br 158
(k 7 10 0x1799c0e8d60c1b5860cbc1ac16ce07da6c18fad80d59c07641cad872025f4e02eb41f91c88912ad36808da09888c2538980ec938ce19d4cee1f61065e3553cf85e61a4359f309cb29c56afc88ca66a8eced60bd46da0a83ec31d3d5965e64713671b4f7)
(br 182
(k 7 10 0xad1274844195b2f8d93dc9ca11293e095ac36ce17c6db53dc2c3f0da4e708dbd23fce39f88803fc4684e408c49dcfc04bc54a24bc25a68f8aa4f7670bcdd08d35123e094d931419cfb5d1f5b013092507d8053dd9dac02dad9ce1385753436979f827ec2dacc71b674f7cf83)
(k 8 12 0x9c0121f67f29ee3f83003422717d42071d2cfe0c090da7b85942049033e07db3a7b8125b0b7beca01f73e9ee82023351f5b0b6352503541cf0fb4f767836b00fc3f4a7890ff11272224e45b3f6b1f06db44401fc7110fb6744d7978894b1121f65e27bb382f3f19c369ef9e0496c0fb65009893f2f13dd9dae0ca4089faabc2f830831b9f26a49424f741865112fad0274dd904f8a1683154291b2f6d5f)))))
(br 160
(k 7 11 0x691b050268dd68042458828887aec8a31b07dad6b19c691dd5477a36d1b0f5012ce1a46db42d3dc05224e467016243ec0441441c5890103eb381f713c21ea0500ff89a91747fedf058de2d685d3bd485f333888ad116918a0aba10e334689771b6d2f072ce0283ee2405aa8720b6702273124a0226753a96db9)
(br 165
(k 7 12 0x26e0a58a5055729004628353646bc0047ea5f02c183e1b22014675bb901a2f90fd8889992da581a4d5783292501f7723386a28012272c012ff9103ec1105292f14ece0c50258b3fa3e9a970625a7b8c5012f0b)
(br 155
(k 7 10 0x1fa724767b90460c0988978362f3225ab524180d550dcfa2415e0d5536f4742f718ceca10632ce13f56e7c6c4fa244f8db3c1986792f3152a0f991cb097062789785833a9b7f839834d2901)
(br 135
(k 7 9 0xbc6caa07701191dd33da360bc0555b4091e41d0901fb0246d60d5e40107a9ac8c367c1071424de0125e63a1ea0483762350fb315c60225ffc6290f5082de37c373453063792c29950b0167)
(k 7 12 0xb957ab28681494050f51d19c5e19e0c37b297a7885fc6022e52c0a9117c6d33d49480a19f155a0de30b067b9450ca225eba20d7c2fc520c25c18586833cfec1948086783053b10eb3dc822871b506c25e1ea04183056548926522578c2c5c928c503e72df4828aba044bc03e72df4828a09aa706e30b0fb20c2f08a0ec404dca0c744d770f51f5b))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x2000a0000300400000000000000000000000000000, 0x1284200a033094010000000000000000000000000) :=
  (br 90
(br 103
(br 142
(k 8 13 0x5bda16a18e26380fd92baf15f3e436b050dfdad94f9c286146561e0bb885677e52bce20a1ee02a7c017858ae276379c514ff56c0f0863fa0cd49fa9747516d225d8791e38af1023fb4a7f22e4f80f85152e85eae6563f902e2ee1f6102ab450bb89ba6cf68c1c31eb7b85ebc1c7135c8ade1164c3f52783d58788432d0865a00a1ee62196ef9e3873434f81f5752559ce2c6f701c9ff2047dc7d45c8d9fd70b)
(br 144
(k 8 13 0x5b02f2a40958782b2749a523a6f052562a094ac07950fab0c1abdf1d85d3e0a80f3d9314ac72d00e5adee9e603dacec2e9f9502d7f0f107fe2631cffd2c1ff2743e4d347b364f41cfd41bef67fa550dead2fa529f394f4ae440b644e2fe0b9fcde1e409320a8fe27234a488e816bfec85f3dfabc73f50e1a50971f7c12ec878098c8e80981c3fe3bb38efe6e16843ef96bf88298981f671ccd40be8529fd0a77c2fd0f8b2b05)
(br 136
(k 5 6 0x3d1ec9e4a0860e1e01cf41ee23e8d207432573)
(br 132
(br 162
(k 7 13 0x2d2cc8d24a838781f22f501d2a1e07cc891b3204e446f2ed3213914fb00ad203d364c1febd839fa80a6f7f382296643b49e2e72a1e022afab9958e8540a0bea1357d657b5cc3f7d402c680b320fbf98703c07c8e8bd1377911f70cd1e478deb7e21a4743c6740ff4fd43b7f34f12fe45eaa906e4b17be0a1bdcbf1df3fd097bf1e9a094fe69e20f03d1471330729)
(k 8 13 0xdea23d3c5ac1bd77d3c40ff5a71dff643fcab7d0c776087f434f309f77f431d8c71b98e6387995a79ec828e143364d95ff1f701509a18ed3ecbb83221582fd2b9104b2f563959be6e0a524a02aa4ba2d86e0ffe390e5ea2f9ae828c89e6a323c143482b59db8815ad8b6de2586ded2557fc1c3dcd14c712e2c1fc14dea425f68d29f22991f0a60bb898e6408cc37bf9c11dc7dc731ceee1c6403e089e2305adfc1435efeda5ce950c07e8338f569c13b0b))
(k 8 13 0x9f605d3c4b60f050da0f31f760c886e524a0b7ae150bd47ea950f7345014078916947426b78e20a2685471256fddbe0a9e3323689f21e6066860a97f227be9f63f5c10e2151af877cf6447101c3b4d950f03a55e1005b5e11fae08ee389fab98079109415b41f6d5dc54a6ae4c2d87807a798560a914318e7d0507987d05297b2508c7a1a7b49afea709b4c70f7125344c6d073724d221141f263d928381e08d25832603d0c95341cefde7f46d03c6fdd3c437df05abd9)))))
(br 148
(br 162
(k 6 9 0x2f2a017295f395c902e561f612c520e148dc573a3a1cc1c149c8524f3645a43b99854c1e540fb0da523d072b0f)
(k 7 13 0x708370f17e25f88ba2bef9f717456beab66f0ba2b5b2142e1f61ea38a00ee4ded6c3ee65470ad894de0f03cde7ea05b721f2a4b8a2aa288e894119023fb4628ee5544bad83ec979ff258b87958dca431d3f5c5605d3c54e228a7d2a5d00e7ea9f03c4f53dbc2b4a89f950ac9395390ac49eea5e54ff56c1705cfe4170acfe7bd761f610c5aa61e9587aba0a75e295934f070f73))
(br 175
(br 154
(k 5 6 0x15856f627f5d441dced54c10ae1c9a77a32d)
(br 156
(k 5 7 0x5dcc2d9102f269e19d4d74a318e0a3ea2f5542e521f45d733e560539323a377)
(k 8 12 0x17df3d7076a53cee1cf6c9f24c5d3d4ba4f92e13e70c875e701eefb8a2e561e0173d912b07a3a8eb7fbba51b4476d63385cfde4428c742f265ce387cad783877cf6440f4a4ac278d897e3032b5e06d237726d18da24dacec2bdacee4554b448efe8b12ee28d76f54897ed7885917384edf40ee5c7ee0b0210267c53b4f8e18b174f104ce127f5cbf470cb8289f5d27e07167dc709fd946ee013e755bd2b295171)))
(br 94
(k 6 9 0x9f912b036bf8ff814a4d19b4b414dc550b827cb8bcf8925c8b92b1b949c93e1b94a6d1928a32d0b)
(br 193
(br 176
(k 6 10 0x4f254054f3b89f529f205b5eab950153cee5580e3311a780751777f12ad024fa92f513e9e288a2523d77d7)
(br 178
(k 7 10 0x6089b3e2ad35f42d3b05c676b1fd1542f7a0a54c3d177b27cba4f158a3c114a9876ee254a4bd9f173313c67532bd8e5d85a907f67633ec8173b0a562ce1fa5183fb553b2045da409ece9ff8e779323)
(k 8 12 0x4b0b096e629251f4252f5ab15052e205b024a1ec7fdc53c402cdd7cc374b1c67f4710f63fe4a1ef1cba0d374f1df02d9f7251ed3e6d377f06d553719e3414b3a98e20b495749f0568cde16a471172162538d18f40dc7df7c1bd1bfa186e399dc94e2da4602eaf9f7127c940ef463b4f12502c372d02c952c2d39b8cb86e429dc9457993c4b5c5b44b12c2c36869b84285c4cef1fe9fd25437f305)))
(br 76
(br 229
(k 6 11 0x3e1d54ec2ad847d45c0ba78aa46075543cc14465fc1e259bc1c8387c688d2545c3d3cc0b878fb8fa86d02e04742a1b5023a0e41e343e1d9c2aee89ed3179f)
(br 220
(k 7 13 0x77390bdc10b43553b4f8d90a9b8ec06e1e6392791d8849a7b98eaa8398d2a4691c8eee8aa43aa4e48c4353816724c9f29f16b9ae0e8ac3cde339367c47ecc121c77c18b304ed8b9f105d730c93cf050e26cf88fd91855c89bddc458e8bb1ace3fa1b8768fb86e5246ce1269ecb1d55a9a30a256079b8511b8689f173e21443439395469f163ea22c430dbd9f17)
(k 7 13 0x118ab91145bc7f68ddc54d18710d01e861676aa1c81c87c389e5396468638ca743cde3f613a1f0e1b94e5979849a7d7b8dedf609e52a613e54196fb1d8f92ec4687a7989e5397520e63427a4a98730215f2a37291447d40dc3ee61e8c7f59c9d1dc9e49e5996559bc1e3f65e6054dc1be9b0881348541c1f7463fabd04f67070dc357fca4349798d205d1a2c43611fd5e8fa8afbd9f17)))
(br 67
(br 220
(br 102
(k 5 7 0x1221ddb35637cbf4dc14ab578cd05374d08b17710d)
(k 8 13 0x60c7aa86e9a0526f6210cdce49e2786d4301a87166ef622cdc07f62cdc8b4f291710c432910d7405a185e2e059c125759c2e032165a05a1aa87124d8e1f2a0e21a5256f67621c7fc029ba185fe42958ef7e603e1c7ec931593decbd493134ac9e77c707ed7413ca4df877fd05ce41bf0a1e66e77c109b0e859f10161e279dc560a3f63683ec163fa26bdc589e05d88d95c8fb86e52ce07f432c7563da1e66e2e43ed76145d4da9a3))
(k 7 10 0x23c1aaa0e45c3886832870b553b0d2f60681e1f62e03f34860d553d0b93f721916492187b8219bbf8598524d543dac140e2537f63fa158e2bb0a1f60fdaa5722a9530a5a17462e40f1af9507325934f035740b0f48d01fca71193f7368250f43053767))
(k 7 12 0x9514b886b926fe69e32a29ab02d6971731d1cc322a3891afe6128e12971df056e22504a37291586f1afe607a3f6bd14c568d7b37df4f115ece8d01f71ff218b4dc65fc1451bb975bc7b027cef79c21f727e8c8e94d541eebdcffc4f6b40827a7ff4f1dda03ddec37396f18d0731a1d947db8ea6ce4f875d36730cfb470a1c2a270d5c98fa6e02f9cac02a7fa345f5e795170f))))))))
(br 80
(br 103
(br 171
(br 132
(k 6 8 0xb052b3b985a1836bf9bec8e68a13c4fa453a4fa454f32b01c3c07cce87d22b7d9589d8f19e94c71ce7527a45f39529ab)
(k 8 13 0x178479487882b5f92fab00a269a43b7b5f93daf0141e20382b7b0f1ab15e85070280745030564ac283875074d384960b567bb21163c0e016df8f03a4c581e0f71c41c7b1a68bb22f4d3d0453fb71058062fa948bc7bd928d5878b980a0180b9a01784f404cac179db66543c4503c9af08a065f88bcf4d9c9d7065ae388a5f48a02c769fa901f2a717d0bd15bfc2fe12576714058ff4ec0b431c515ce0438d58fec0f279780f37d96d))
(br 131
(k 6 8 0x40387a6ded0f03c0fb6d0788ad58059c546044e9ada4f4ec0a80802054041f8a738113a022ac1fd0f75ae98692f39d0f3d43)
(br 163
(k 6 11 0x35c64ab0643b9d011ec2d5795a693a25c0c2bd7d695b32af605b3a8a434f156929d07f68da6560e1e10cb43fb2acb41c0b0b6adcc16e4b340b735105)
(br 187
(br 182
(k 7 12 0x711ec1e63daab74647b2ad4cab23e907a5a61b6932a607aaaf64cbaafc83d7301e7bb20bfb2926c9e968ab2d6d7f10e2be6079687371991ec38af98fda64b7d257a5c597a82bc3f64f43fb6d18b864f57c0be8da5117803ec9b96ae93e369445a162be7c6d30c1ee07a507cec9b8e61e944ecaf9f71097b21c5165f34f12dabc7)
(k 7 12 0x2bc1c1f68a0603e54c2d2f5135f44287da2d58a8960ed45c42f116bc0d6c1cc1cb405a1fea60f56366bc2bf643987fa28396a485e2d6d08b920b2bc0ce62a98a5de4be88ae652229784d1fb05f93ff6e9fe9aef67e040ff5ed6c3fd324dcabbb0fb00ff249a66cb4c3fdfc47f465ec8deef6bf30a0cd7f1851fd0ebb37a37bbdee838f6125becea46092fe36a5d854d3d0f))
(br 203
(br 67
(k 7 12 0xea19e55cd761e2d4dcb5e90ec0f1ff0ce3f6df60be7d39ef4a2605adea5f3ab294a5aff1305b9aa255b98af9f0b6adc66414130ab37290da6efe0a16abc1ee1b808f6370b0f192d4d9cb32d74734fb0b42d1ea7d99c3dc3d87a6db5628792a038603db24595af07b0f454f5b)
(k 7 11 0x7ab6c80f463aa6cc956e92acdca41405b92ab0b5cc1d14125d604f676316050c3c1685851c5278080780e1abcedb22043d156c7487824cc9b8872a5590fa4140d995056fb130d62afa43c416d43cc3644c24949b9b26cd5f48280e6f72187bd8df655f487a9f0f7585))
(k 8 13 0x403131ec437485dd836e2ba41c033a1e00c1e3ae5806fe0e5585827de2a1808a85d2798782187a7895653d203f648602169bbb23b03c4dd0743990500f01af18a163985f8a028600ec902712bc0d156c1753b7a1e337049236526f414144e36a2e89828cb07f5336a0b7607f414648c1bdc01b7ba4838789917e44f64860af6315d221ba66415d401e285a6baf988ad9c5c35784503ab1585a5))))))
(br 111
(br 171
(k 7 13 0x586dd70b4deac06d071fd3de3ca86d2fe90f1fc160166ee2321c4dc37099c65416878a7a4144f1c4172ae63689e6dc706e0a1b85c586e1a9e2461c89f960172ae65e6218ab2d07408fe81e559566f962ac64ab731fb09e0e811fd4f12acab1925956e69ea6601f2a1616b8ad816d5a07a4274b6ac731fdb8a78dd1473037815fddd1cd240f6d03)
(br 163
(k 6 9 0x190454b191735e3701c0eec370b9a53322ca80e743c55ca80e6e558020f321b90228d7d51f34bca2ae55cc8cb90305)
(br 195
(k 6 11 0x13e9432720e2780a19398113d546ccca9827adba83739279d7750ba62d81b8fa828c801d2b64fef3293537b06e3213c04e2035b00c54952e8fe3fd29b8966d030523)
(k 7 13 0x2a03957a4150134c152f3055023fa2a87bf380107c9d4543f8fa8550fd23059900aaecc919027483e42191828a82aea3fb0a07b85e7da1143d020cd0e8c7f4364fdd6d26f60156a751fd851a6559b8051fd1d524373909f2f37d2787f74c7e4f41fd2993cbb4607993c029bc9bd93e22c280fe90144cb78621656bc9f4f8123c7))))
(br 101
(br 83
(k 7 12 0xb4af00f32d315efb527b0f61feafaf9971fdc08d90103839a28381ee2bd141ebe65c2f039fd87b7100a4f10f38919568ad67a119a27502c8e640bc8d7dceb520bea4d60c85807fe19b94c1ded242f969f40b230f47f40e20a466e3643cf45f2da96d)
(br 131
(k 6 11 0xbc3dea40b02a0218e5f2a4ab987d2802528608cf4ec6d119768da50189a2b56548be3fa266a5545b01e5e020b2319)
(br 95
(k 6 8 0xc8fdb4c35a7b2ea4f632ea7b43d2e84f6fd1907a3f61ee27dabc192a67d3ec44fb2050cda3a4624c8c4991e5847327b53)
(k 7 11 0x816b7684e8e8787a0b1a006b621829e8e7024600e3c23810e702f60f70c799230be9fe431fd0edb2f6724cb4c368e8fe822d5a7bd83a984969c983dc10f4cf4dbda1b807563fb57c68015ffefee04ba6c807269fb11761e058d1da0f72f07ecab99d903dcb4ac8c2071c8c11c9cf88369196823939f11fb07c4372186ec79323992acab31c3cac431d1fd534d))))
(br 113
(k 8 13 0x4083fb4c86e1b020a46057b27ba60199a6e06a886e7f61a6f4464d0034b2286e9ec89f17d0147f74c89866eb522fcafec02dab6436829be89d6f40ad444c86aa4dc643fe86d88fee54cf982a46544df067e42bc16c53471288a3d20300b055137bfb23818510cfa42aa406fa257ba1f4de16f411eb63256146a438a88680a38a8a7abec44f02cdc748e0405004ab0d3704513034d3d55)
(br 102
(br 95
(k 7 11 0x4b77076f405230040a9ea0289e4601eeb77a0291958e23980bbb7f80f734f048c1d3bd4a693232d320a460ab6fd851ce5a66a6ec0ea2825a28ede8322287549a58500c740377a907f60a5586919b876029145b19dd023d15f908c22978fed7e5fdc23bd06b397f74f9b742dbfb918c9589e0b5bc43ef7a24c98e845aff857b)
(k 7 12 0xdf06e77b1d34f102320ec8c22b9eed880d2feb477455a288dac7411856fef328d16246374774e4d34151274437018039f514a5603735ff01a7f6490fee7cc39a48fec7f745141fd952935fe01e2bf2228ccfc9347f56422868fee0e1f744ea1e600cff43fe7501abf103cfa81e7fa01b9d2cfc8450dd3d9857b))
(k 7 16 0x15407814710d15e0e259145b710d530bf2117449f3ba2356b7f65f92bc9313b123814d7b0779759248bd5314c53bd817d132e70d3a2921c85d869bfe540a0694e8ac80a2556c4c86b14154d7702e21dd641d811253d4408edd857c0dea987a88da17aa602075cc4a87ee287c0a19329301aa692157329353597b553b))))))
(br 190
(br 97
(br 171
(k 6 10 0x1a474a04ead14b62ac343fac9a98748fad296df654530da8a53850c95846190a6369189c9a795e04d24256d930309d197f9296ec9d32c00c1efcd271f34a045cbbf35f97f51309)
(k 8 14 0x7a031b8d61909006761d9799467ff852ec0637e70dc0d08a26375f33aa88c25e06e0b564f2d990760e12a74a018dc228788dab29e1bc286e1b879982d208b4ad1930ca7ee8e7af500676a3d117e7262628e14275bc7105af599a553b107f9098181b9e87b8ff36251a9d28a37f900edb961b8da0f4afff0a14e3c4ff213b9e71e2092bf25a26fea092d6bf203a985705bf306e5afff4a1204829ddd285307d1150920e1e0365c29cbe88a626b7ce0e674e75f73443443c43fb597f70f77f9192b))
(br 73
(k 8 14 0x17dc1d8f107d533b074244c1d9f07a120300905ab771fc4ee1dd245116c0d883e83a480e6f10af740d23811d102a2430edf45c3f4590123b031e0ec1246228ec121160e260482d585e294ee545624cec25d5f40096ceca51584968ee0487b9ac30c5b753a1a86a6dfe1e8b41e8b9c8760247f3227d0f70a212d60a1284a860265702a240984f56c51124da5a3d0708a3f93d00a5b71510def07f62f430452b5704a8845092d7f2743d0707a0e2a204f4ab090537)
(br 193
(k 8 15 0x4fd31a48c395c86e7f6278f8bfa806bb1b832120e48cd206e7f6469e2e1d4ed465589e3701069181bd5e0839078513c2544d9c761144c6ebe619d25d5446fb5d9787ed486e070953a509ade6911407511144eb79c6bc5d3de9e0300a02f7be81cdec40be5854168f8b49522a5fd44d241bd185a760e3de4d064dea4467a720c8323ee37dd886e1b9e9c94c1b8f6c74c592302557df1642fde371f14f77)
(br 49
(br 217
(k 7 14 0xc67377f70485d9cb386b6727b7d81a3050c72be69ff15e14670f7e7087824f0953a506fce06b5919d153c8c0686e3ea721159d3d4e4c6f134917d14acea72a3701c2d8803c2827a4061573a1bd16c64d3c7414cffe1ef4a06f266fb9d1223ee26fea036143793b177)
(k 7 12 0x3a2617dc77440ea785881828744c018ee8dff800b78157dc8fb47883abee9f5ee37d4334a294060b6202b853a03fbdd32a3adf606eea0c849ce0579ebdc1c93c4dbed4e941304d2413390320e27f4491307ec26bfedfe116743f62289f7c9a78ea03f726dfe9f5ee01f7934f9d17dc7eca5136fb1d0329e06694542602d934f9d4b86e278386f3a335ee0a87ed3a136fb778f9))
(br 205
(k 8 12 0x721b89e39a55f1f4934f030fe3a8a1263ea065f09a3a8ba61cf631f60ea28936d0311ed6430ff486734a461dcb477392786613c6edeebe2743c4f1d451ce7a4f03d309e378fb07514c106e3fd19b590ce694259e86d934f1b8191815bfed1b9413c1099f30e44f1cb4ccc065ce7fa33999c9185613ec5bc09b493c132b1d451f407ba7ef85636b9e3f5be462c64d3fa606014ac131d092f3)
(br 217
(k 8 11 0x7768968d6724f0773940a8c299d87ef389e28ec54e4f4c372c43b027719d460567f67222ce68c3ddbec19ce5461ee168dc3f79c533b85fe22d8a7c9918fea51b943d0f57cc1b8991e0d28536fb096df73fea3156ebca561205c1ee3eee71de4c339c81d04ec43f47dc159c82e58b381a572c59ce43f79c00ec43c458d28281d13246c434571eadc99180eec4f64f4cc13b80a8f1349d4acc11d092f3)
(k 6 10 0x1ce564627ea787e827d29989e061584a48ee7381fa930f56c170f56c930def1bd2919c84f29d2874e72bcf70564ea787e81d1314a3e256921dc7c42b1e852f782934eca56723396fb)))))))
(br 70
(br 220
(br 131
(k 6 9 0x2d05005666a4f745bc004f41ee0d230bc550c0d3b2f42d1fb00e1e0f44e462c1a12a0e1e013823d1391a9ab)
(br 171
(k 7 14 0x2f5d8168587aac643a93e270204c8d3c9d09911b50203983261202864dd3e4277a4321e05a2557f489a541f3222192209f48480a6e3a886f72a9f316017a47b1927c86b63310c24078dc8373d16a1bf886e05a18a323b9024b96dab8b0329f8124d3c6e12646861353ae05fd20a5795e5f22ae10e45561a178070fab45)
(k 8 13 0x9f0347fc867a1ed7e432120348d741bd4514763ddc8a202d5a7981a04d78097baf503495ab4f3c105a760203556a2430db2af603a797a9d283d371d451c51d43428c08debc6f48a7ee851af0a20f3914f310c27ebb7814bc27b780a9801510a30237af05443910d037a99f4f23b103c42d6d014b9ab1f513c0364605467c024df2d791af244b607513d0b9d79108ae13d13db4b9af0f2540a15ab2f2b)))
(br 200
(k 7 12 0x4a5c8b4da1e2bee6440b4ae648b56114055b1d014322cb7ebb8fb8218481a4aa798097baf553a51446f6208af6d2810f65789968480a6e3a0a8764606ad88612ef820ccfe55879568ad207dc984bc3702291a7b78a323621fc1455abf8644ab0f2b014ab7d2185e9e3b3e09f6431d85e516f53a51452a0b5a53c9937b109157517701)
(br 210
(br 211
(k 7 11 0x26d731454320211f256261560e5e0bbb2ac1ea895a74ea115a4c25f2a1e1579fa39c103cf43fafa8fdc0fef752ac774f31e8040f9f139106fd24887886e012d013992f548928409bcf89de13b0f050bc1784bd8072f4f2acabbf9009680f0397809af913d6f)
(k 7 12 0x6f0b6440599174169dae42d6f532bc6f4f235b22d88122cae55c55d7956a23ea48aacf47083cfef1f248a7d80bbb3e157ce192287979589e1b43c911794527c2122883c2f95378570f055b05fc20beec3cde8a3a0ec3dab0900adf191d85edeb6003be323b9977))
(br 240
(br 211
(k 7 11 0x1565d8ee27225585b2210e45fc4aa8ad8ab910d2ac0951133766bb89685e08515b059221b3e116ac2bc26467495057b495b8c8ad9221a7a1fdbc279b47bae4ad7aac3cbc5b076d2372303295092e8326f0a05522864a9d8072d17945bd4c09c88de5fa218a2df8a957701)
(k 8 13 0x23e519ce42d698769f232f3244378023362ce3b123633f520324655af455dc04c3ef220147ec074ef48795eff7f20ca7a8e83b559ea7c072f2b090bc0ae743ead143aca9744adea98a22444c355e02922de9e463480a913d4f81e5e5637819933ff919be3b69026863b1503fc3d0f702d3c1ab2ee1d21f2a06545c46bcab781fb9527cae560647dd3e2fe9051d5b016315bcba4f9113c16c42d1227f67a014df25b519f2b05ea0a122dfa3ee1e600adee27a27464516f017799))
(br 211
(k 8 11 0xb78a0ac74515b95710272e150c80857caa8895af25404bc24f8676ac2516843a9810b0f0af9551314bc384f676adbc0b42d3a1e3a84d2a2fd0104d2a7ee5f3016d78d484b161615e7a133a128265ab7d20a202de128b50c0157cfbfc88010f13d5e4a749f47f572e9ff89e7b17a83f7713343c5f4995d01d1f5591dabb484a1d968395e369fd843092d373a4ab1f50ee5eb823a5c4af0f3d9305)
(br 131
(k 6 9 0x1d87649a182b5612008349ee8b78931543034ec5117acad8e227464042f04c574f516f99)
(k 8 13 0x9e47225e6278ed3e13c5466a48a15efa69952e8932bdf4d32a5d014916f4f2305a5d4ade98326a6b64e9241a144029181cbdbd3e66c422878a8c9155ab8ab2d091447d403d6d44f416c1ee46a33e5584e9eebaac3cbcac0c87dc3cc3ea571d8e99103f75e204dbe7a43caf7f2aebf4159d8d2329ea12058afe9910afe10f95145c4912553e4ae07ee575dbc931589fae19524c27d20ab6628bbd7ab451d)))))))
(br 200
(br 40
(br 168
(k 6 10 0x3751145fd4579b85116b790c093b53037235117a50eaafb028debc3721a88434f2db1102af32183d443b2d77)
(br 113
(k 5 10 0x1442c1591aa532218fa2f7a30833230fd4f505e3c4c8b9b868fa434d)
(k 8 13 0xf62ac1adafb162c824ce6601ee5a6da3048161d67430b21ee5b115569a5586ab83682973236206832b90b1d04c3719016bcc058caadbf5dc7dc0f72d8ab2d4d1028651013561d2d0b025a5431d85793ab0d0742a0cf56164d06e861a462648ccba939002d286d8bdd7a8f60681bd2d20903cdcbd16c7eddd3cc370df750a16aec673716c370d7b1d0ed564fb771f7c11140b199561e06a2b481f721153c3bab4b0ab677d612f)))
(br 60
(k 8 14 0xdc4ce988d0cfb464c8759c5c9189e66ae2290c241ee144f23b1173525d865ec74132646405af3025bf5dc7dc1b82426414354e9451014dec455a180f1097b01e2125a25814dc7448a184991d281e21203ab77c11144f07ea5ae43ed5b09786d050583723511cca2860bd34510d7d1a6048fec8e3c7fe05c969ea995487e8166e9f3e118a2fea0a2326e184ed4c371786ea22f4a146942d8ff1440637df13c06374f10b4a23733b10765a0761fa2637517701)
(br 30
(br 168
(k 5 9 0x5119372bc86309d8c2dea74a0eb3f6051bd78434f2d28d883b2d034de4fb5177)
(br 146
(k 5 9 0x4501d587880f17b0121e29ede215efe1b67ec3c7fc39330469e7b0f16902b0f17bb91f40f17b61)
(k 8 14 0x59a9331b50e8c489991433228eb3886123988b56ae0da0a00ee646c40282cb47f61bdc8e8914355956dfaee3ee01aa74a28d886e1bdc8124f922968e89f655b7bb97a0350c5434a88ee4a8e9682c93eea68cce6e4632ea4e40d036c5eebd4078bd8ab74bdb48861228bb9566d374f30dc37dd428725e87ed7dc058e4dc8603c424b72c2da7d8d2092303c775ec743b5593eddc7df041b53c6e0a27d7ae40d519f)))
(k 7 11 0xab24b34ab59330126e86102120e4759cdc37b91f706e0900a1aa74a288dec400e4dec952d0640c99b3816126e3a21944ab2d77c104086a7d7ae40d519f1029eab13dbc445b91f4f6c25e03b773321a88b4513ff02f4f01d89dd2c51370b46f2be954c2e776101))))
(br 60
(br 220
(br 97
(k 6 10 0x5a11a78dc1f9056da3dd101c098fdfab01f50f100e3db40f13d0131edee55807ab1eb9efa2829eda48131e76049269e058c12dab3743)
(br 73
(k 6 8 0xb47237ba1809431e87b7ebbe688b41d978050d4c0687302a22d156162052c350c1031ee1ba603a3de14f7bc06a583d9d0f02e0e1f90350c5421cf83fb853d0537)
(br 49
(k 7 12 0x177ae9508c14dc1b86ae8ea230909e9e6076a21a04d5e084f992f00a9d28ea27f4d3c27c34f43f21699c285a2f2290c02805445a76a62079c93014dc34012286f3e9e4762588325fe1c29f3a0b6473e2783cc7a07cfb7d89c7c805b989873e9950bee13e906e26320a3f6219bec279ec983d4f6084e58e85a3703d4f9d0983d09cb0647eeac4c9e87e4ab2303c4250c0d3b77)
(br 193
(k 7 9 0x72fe63f2214e4cc0a886a74a4f959dc241e85c0553a502f961bba82e9f620bbb82f3fd2440b92034152caf4c2b13f29339170dcffa0dec7043b92cffc53931b9c86836878e882e3fb394f23)
(br 37
(k 8 12 0x4aad8c872065dc3b829f1339472561c89212093433d3923dfb2747fd9f13a9e923b87ba607d4763d9509343019e89919cb7d92e05f8400a7e8cbb85b178f53f474560067a2dcfe980f6046e72322dcf91d8a7a81e919c82e694e48c1fbce0e48c1ce99ec9877e507704272c1c9982d3b0328a7a27cfe983a4ff95848b90f16883d2e73dd6c93cbe501913cf765e086e1b8c8053d9339231fb)
(k 7 10 0x9e3939c0f100cf64f4c1bf50ce45c80a6f826fb852ac0f44ce43df9c430e4ab0f13d932310c09a1808f40f5fc4372313c10909f5b093da770b8fa9174c21e99a2c10f11c9189e429c84fa34f8b639a28dd93033dd303a729587993c246b972e62624d6e54158789e5c96ada584fdd065b493034dd0c930905239f31fb))))))
(br 210
(br 175
(k 7 11 0x1142f1ffa4f6cf422a8c08a20096c78288bf087a028ca7f7d7201a287883d73ee85a135c8ee962997a2e5e61eeecb89e7f607ae526dab20e9469e602803454f31f50feca33e4a80c8a7a3babc5117017d)
(br 205
(k 6 9 0x130e8563bdcc322622a587837708fdc3c6d2313e5612008ab4f15a584f04cdcbd496645c9b93c3b0f0305)
(br 55
(k 7 11 0x9e329fa907416d8c893e565e60e6a47dbd01c1391159798fae70af74373fb035b48c73014ac03a48027f66d0f1f5a50ac17a68da0e1e8a249f400a3ee3ea017d370451f5934f123ce30978851f560c9bd8189e1449e2f4a0552c039282d88570f31367c258a814bcac012c8ec51177799)
(br 40
(k 7 13 0x1b2c24ec4ffbca1d964e53d439558729e2586cc801c743c3d030a7621dbbccbe812c886e1f4a22818054f12c36648c0fb818a60581dbfc0f37a50fef2c012b8a2769f4f5097621dbbcc99d487a3ea98ee1c9f43f457536ff0033fd669e9bde84a2b078b2465885e573203eac0c1cc74ac060387a2bd93e6b82da513911de6401df4f44d9f2b09)
(k 8 12 0x39230485fe2543c972ffa50fec4f09cb04fb1a50643c27ccec644bb2ff4f5a9122489989d950fa503c0c0f45bd049878187a127601c3d15ec01e5c54094bd406be22e4b99fd253fb05014ab4b919913e5c9197989f911d47f65ff52095cc052b094008999c8d281e89d5a7c1d0f1567a5ecf95848962541c54179587dd1128387a2802ef8cc948a1787dc3c0c0101705250b40409bba3fd2f7c12eac540bd205c17e74b824542d913317a0d1545999f7)))))
(br 175
(k 7 11 0x1cf2e65ca802261d43403af00726af24d3c8c288693d4ec49f0bd647a17ce87a9f4f1445e1a56259646100a4b268616834eddc0f4bcc7627b2c9f2f34c89e987f61ccfed2c51b90863ea3d932310c2187e88601536ff102a240a18f7bef45c488985fa9615807ae10c243e54748992c0993051d)
(br 205
(k 6 8 0x8a2671731d02c9ea058054c00ca82cdc4501a68792649918409ffa193e56121b9560653e4dc4ab098ad2e640f0305)
(br 55
(k 7 10 0x75222b2f309e329fa90160b808781601910145fe01eac021e3ea1b42c02498291d28560f45124518fa9ae5efa1b48c2e75c7d402fa6e00a3eb269e428c25e02c9bd8181bafb84c64011691415979a58a80b4b05c0644e93886ee94b0599)
(br 40
(k 8 13 0x2852f39ca4f2c26f294a930c9ca7a87205d58169e3892c3664031c3be53275bfc0537a51ce5fa9524c8c8a172ce6e22a781e585fe4513e1e0b42c032266034f500153a504b230d00a469f6224801195907e50c76ef3352018aea60187d1705c1c3f457536ff0f4def451878ab3723228028054e9422a7d88e12f2b990961a0ec941e45af114bc0dec9f2050c4fca8009283e944e4455802a74a77990077d3d2b09)
(k 8 12 0xae96549d2fd17f89d0f12e1e5fa0dd3d78407f94e9424a58e97fd489117f8e85e560df842f00cad2bd88a3d8182be117f8919d0bcae5696f470bb922e12b00ae2e10fec069664489ce91159197981d2ffa900a5600895013391a514a260e878053d1467cac2439e585402796e69a1e8a049b403ee265e6cb5ed59c81217e97988b529e11654452f0158326f606005ae7302d56962a05806442597a87e4d7e905999f7)))))))
(br 210
(br 40
(br 97
(k 6 9 0x29be83d7d00fe14512acab87d3d0bf5257005f4945f12202fa5a0f5f43d0745df0927a124f43d0f7050f4b2391647a1eeb615e7a561d4d1ff)
(br 73
(k 5 8 0x5116a9861249eefdfa80155be8aea211424b4018b9eb7f86d0700bbe1ff3d37)
(br 49
(k 7 12 0x482d3b0113cbc1243dc1440eb8586e020f5145a0f0b4a1979afa27a4845995315efb0a0083fce7af06e8a1a4fa3cb29e47620f47f6720ca7825cea780148cfee7c4c2ffaf727411cf89b7dc7c89e9503c149f6893edf6263f609e8ada3e84e58e80f3d0cd3a16ef8c85ade04d59562d3b77)
(k 8 12 0x5a5f0051f71f500a7df427afcf98fd8773900fd574f33055abbb85c7d417014fbe97987216af8493912ed2494f3321425055147d4859f076ee128b80becc87d03dc495f929958dd29be8e8497d772f30ea53a5214acef3212135f426ac84f5b06935f5b426f389e7ee27848391700a729e12869fd81adb326d876660dc341b869fd9b5642c8fb9023ea17e4e522d10ff4763fe7a26cf86602fa164cc4d258f2f323))))
(br 205
(k 6 10 0x8ac0af44df61e322dcb81b9587849ce8ac3d6e54205dc05e9a8cac3d2c2d2acf5bc2cbe87d27d3c945917c5f43c5b021b4945bbe0f4dc6d931ff05)
(br 175
(k 6 11 0x451fd82e812040f22a4cc23fe03ef9ee98a260804b63c1eee97a7b14c2e5e61eeecb8fec7b07a467b1ff6d590064f31f52067c0300c3cf451017d)
(br 55
(k 6 11 0x170ef023e8b82f2e01b6246770bf397984fcd609642d1653e077448868574f813fb1f407f928b77d0227d3d55203f646657a669207fdec9e2d6d)
(br 220
(k 7 14 0x3d1fd8da1e848ab239901bc09197c7fdbe33a907fc57cd19de807531ebdc284f990bfc33b10272213e74261f1f2429dc774f3accd481ff3dbd00189afef87a3fef6920b57cc1070374d068ff9e809a907a1fe133b8ff85a6703a61684a2e96ef9843f9338f)
(br 250
(k 7 10 0x2c922fa1f4948aae009e57da907ab27d013539ba60af94029bbfa876ee264940d451323810bc07d487f6720a078587f60fd1f5a6c2029ba688a7f0d1ff15ec21bc1d146d13f34942f809227a5bbe048015ca88dc8c0d00be881a92042c1a1259c120e9e204fec85493933)
(k 7 14 0x39c8c1212d241ff3f97c42d33d33447247320920f70ca7a824075d0e49e62f00a9d28da05b23ba5114c1d3d4bb02ccd880384c08074f6d1d0ed56ef521641fa495703cfea1ea88ffbd92e2c892faae1ff0b2fa2d33bd)))))))
(br 49
(k 8 13 0x6083dc2d7f7370481aba368ec9e65780a1b822f0ec054e9413f4f340f34083ee9e9202a9f6670ff00fde781af06f82810d13f020ca7f353c8c0347fcf41e87a1e66e5d49037433306effaaf27d821a47030a578ae1f52bf053cc512f00d6736a18067602a76227821b38f4dc13820489e3eec1122127a5a09253a50270a451fbd702f85b427f0813e104e963e40984e5805c50c8fdc08e82d050f5bc3d3b0241f96dab0dcab934377)
(k 8 12 0x1b437309e8ff85a66179b419cdc2cb50c0dcf4370110db47ec00e6886da0ff90cf66401d25b47af65ea13c7a06578047b220da5681491b47b0a0aae0f43dc494d5d1567a7f08195395b0bd3455e08f41d14390ec431c48a3fe7ba673a4c60e98e405014dc1e82c9877434b9f31fb2051e0acdd26865e60054421a887e87f6961e9b98327324615d44299d8022e8607fcdcf6f4437b0d)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x22000308000000000000000000000000000000, 0x2140401004000040000000000000000000000000) :=
  (br 112
(br 138
(br 174
(br 121
(k 7 10 0xc1a87b5e3401dbc349f89ac81b0e426d20e1c81f3f13b79b971371a0987a8c83f9a8d29fd190f500742899a8187f1315813428882b2f504cbc47e5cfc019d8ac0071f6761f360f88ac1e5e20d23e2faf1af20d8198fdf81da4c509b330f1fb75d)
(k 8 12 0x3fc6975bc6da2d5c69bfa705907290f04d9da705c1f907988ef2126a08da412ba2607fd72fb8d00e03f19fcbed740fbf87a8560c87974078c858e86aa506a1e4e8a948b2156f017c55dfc3f21237cb9a81f9495d13031b0f2960882087ea6c089abfca9c4dfc3d43fb18a4130aa080845a58cf0ff8fc80f162226060ffe26ba17564963a3c89b8d2e9fb8d41f1e6fd413c1354f27faffe4e93a661fb8f8a81f6ff45a5cb809e79c8222907030f3b))
(br 104
(br 156
(k 8 11 0x3486c3f15f50fc43bca02ff49a73f17902e023f9f88523a14819987e971a86bdf21f882fb5931b487e23f4b5f50de220e4ec1d9b290a7941659406760e94c58382829030df3626da2f276220075f7ca018a4cc1fcec1406165fca41c745406cc69f2174414f98b31a481abfb18b808520760abe61708bf9f8360dc78b956e1049b114d14e93763f2210078f135022f21b8b3b031300508bf9f83605709bcfc4291d2b)
(k 8 12 0x234152343a41053b04913069c3248662e26cac618f345fa6f01c798f707c9d82908265f0f8131102a0282002fe26de761fda47f1305fa05118d07f1ff944c44329dc580b99bfb1809087a88b3f92c3e417bf02f7e660136fd07fbf88823ca08c5cd809b7ebf87fc322dbe072f88b79ae04e8fbbfd7f9a898b8d8b26f3957e2e044974e25c5aff5c5d7282f7e2e97efebe204483163f202e237642269225807fe18fe3f2be2222584fa97cde70c7f1f90ff8897889600ffc3790fd118b3b03))
(br 181
(br 166
(k 7 11 0x1a7457dc3b7900fbe0fcd7524691741d7cc9736d77143facb8889823b4adc2e8ff0f105f6178c7f83af8130aa765c2f3ccd2df5c6f1500bed9ada6dc4ccc0541dbc2e0b96ed623adc2e3f22f11385)
(br 168
(k 7 12 0x2fae66028386602fae66bee46085242e03d4643c10c282bc827db790844291d1501bd107037820db4848ec0487a81ea323798c1ea055d0636b0917ebe3642920d64a615d0bf43c11e51c840d84869d1071e4ef0c17f87a81b0f51918c090f5077820aba0580bcf517e97c8bfc6bc121495f318d5f608c4f5d121cf086145c1ff2417210f51113)
(br 158
(k 6 11 0xa809bb325fc4cd73f11e46a85fbcde054ee5c3b5d0cc658452da9e4d4790be5fb5f50bf64a611dbffae8763202469175f526d0af24208822ffe1597130f)
(k 7 11 0x3b5f0ece35949b18fe1d95384de3f934ec1404e1a6c09909851c1509b782a00ebf8792778a03858635f362893051bc66567e20b80a760d424329fe6546b26523a3488cf225d2422c51318cf21ac140b63022c51337af83c2805c3fc178fd9503f42d8ccc04d7d594e1630c7de0991813ef5ab48266fc9c50709aed7445af095839926289f3a2b5e11305cf0f25))))
(br 90
(k 8 11 0x1fc9a7206485e4618576621af34b01dafa829581db590f24e41daf9af8a054b0fede73d98df090541c843926c722635f68cced95744d324e45983bc8be1e77ddbd46f1d8196321e7185ad963403c84b310ef80f214d3f02e5607ef8e8580f03ebdd0a26d840f3b6b39084113b7900b6f3b05426c221b10fe7e20a8bbce856f0f2329d13a4261691846f5d7ff016de61c90ec3b61150f650f5)
(br 83
(br 202
(k 7 10 0x19b3108c5070920e42ba0a928782fd82e1ea336625079071e4262e32088a908084a0bf28c66602a3ee0203f7c2c0db2cbb2bd137ce4590bff5454941c7407e7a8bf40d6263ee0e5ea084542c17358788bf1c9e408af8afc4c1b15075f03)
(k 7 10 0x28bb149407056149649bd51507251d02e1d250322605b300e2a0322fc62642020160e0a378a817252cc36222606015cb879fd983141d741705c64de7e1e19a3eebe024204d2b3f0e8b81f948fb84b949f877a41c946f32c3c2905174fe2f105c59167a40f31f7bf2113034b))
(k 7 13 0x4ec060a378fe4d051258a0ece4743e7fc351f83790878ee580890814640100a92c50f18b2ebb035d0793b9700622c5210f32ec3b33f1304a6f030a4d602018078a1d00e061dd10d51d25075bc021d81c7881d010ec0dac54252b0c60f536c0c5f5c1282f144b8770c020b054023f8e9294852efb668de0e94a79b5c0fd743c5d6f13034b33))))))
(br 154
(br 174
(k 8 13 0x76f20d8fcb5414d1421f6f1f817379f89287e05cfc49534ac5ace8569c07c8288a231788ec24741b01b133b01b2f12fb079b03c5f9987f81b031f8a9d25e4097af1f7e5f12c1e0ef08387b81e090e1870f3b6d08a1ea0be696767e11714747c2b06cbc40540c6d34079d84d681e03c1ef6aad151f888a3a4b2e138029704e2a2c87a09d813da878013b13b30041393a07a8b9dac9b43ddc0fc96a761e1f882fb3f11f12b1d19)
(br 168
(br 177
(k 7 12 0xbf0c642661dd089ca700e662712c851c18c84cd4227afb3ff0f2bf614a581b47b9dd08424f1e205e4c172101db1208b8191b5fb0bf1b18c5ebec13412590998424e3cd0e883249feca0f55f31908215b81f0c317bd92deebfad8f85)
(k 8 12 0x1bc7e47ab419c7b78e89d5f70429e615a5fabf62133b1258c805c213319d15f70428e17794103a2e259da9c07c8bf5e407aa08170f9275f7190f1c67e07ec966601d7ec3341c7d176521851905f74f90369f243e2bfa908c356a7c8c85690e88be18b1edef1ee0c8698721d14f105c21adbfafb0173b93192763213409c309b9e2e9f213d57d7cd8a421f203f5b35f3190f20ebf62f117d8a17ebfa35a1721854113))
(br 156
(br 181
(k 7 13 0x3c9f88170505c4c2f51fd05c7e406f444cec0c6ada8375a1d8bb894a00f8a0a0b89da878c52d58a5f24b6b81813ad5ab885f5f517d3c4c61f2e11e5ea636b809b7ada82b898e70992278a1e42648294b711bc667e209a7e2926d272b02995332540a029d87ea520e1d82b9329711d)
(k 7 10 0x1705c97c14b138288f2b0ac676216a0e766fa11d12c3b828766f2b273f100c1d29258973f05c03ad3752e3b6215a9b3f517d40f4f1cd0765850367607cb847978b78291b23c754ec76844b052966f2b2715))
(k 7 10 0x2111eee0485c84fc1985fb6a7f20798e30a0c9585fb71458f1d1660062696421e3785fc9142778a1e2f94f1fae3a01e14661647c01c289d7c6c036281fab70cebc783606c3e5fbc22589f14ec56b404a580c4734825dc3cac44e0a420e2963ea109d043265e840c0f13908a82b711a4461d81f3c3b33410a42fd0f23c147c3ba11d6d))))
(br 158
(br 114
(br 106
(k 8 11 0x12d5b50ffde4191dcfc4e41f88c4fde1c0f84b0e5721bc9a81b71a103557b8f885fa72620e7569c410e6840c3c50888ef7e6256b43e20a8445391dc7c4453c40f849f82392f7a3e124395ab22ba870c27078f8d8bfe2be18e20f228fbc87fd0fc78e757145457579a74391f0c3e5570c43ff228c55c7c791b63e292188fc7848f200e3c68a0e7ce282be28a8fe627fe007cac18f0c4d1418730421e5571f1064315d391b13)
(k 7 11 0x1dd0da410454641ddfcc468b4a0898d9aa1fd0115ff792f10bbaa2eb4a4815451b03c9a948fe807a7d4a5e415e61ff36f21b112f12510c198781e430566c6cd2320575c234e42ae2f881e423f85e2412502a4eee1382a4233362f883489a09089d1c178ab89c57254509))
(br 90
(br 174
(k 8 12 0x9c13c9027458b56b289771019978f1f7831bf999c4f2cbae064bf40d6d69dfc3c57e9965c2f519065c6066ddfdac14e1e76e5b87b9e65cbc44eccd70322e3fa2285ebc60336e208489bfb5819691a845c50cadf622a4eee07823de0ab281e089144e0887f78dfd7f31fcfd43f52707f87ad2f9cfbb2f7e81e0798c47cd8e447bc6f138f22f9b78728717ce6e5c3cc3d7ccfb8e2c6cb1fa0d49c2089bf897a70f953b)
(br 180
(k 7 11 0x10832c22e139dc0ab7e90c2852479850dac130b9dd14ad013addf229fe85ea298f0fee722eb88227151fc4dbc4d90dac2ec39202682e23f82be5bfebc6817ebb9849c540b82edfb165ff2b5fd66610fef0e238e59e5fe41abc97f83579043ca79a70f05fe7e7109fb4e1e264d88aae0f1488b2a0e5dfe570fef153b)
(k 6 9 0x1a43c7e05eb96656f0e4ec5419e36de2b923b40fdf199878beed19b782f519776cade04dffd6a82e2309ac972e8bac25e2192823794e7e6ca1e422a1fd6677c93fd7)))
(br 106
(br 108
(k 6 9 0x10c064c61d42720251c87170870f310e46a87271b150090fd01bcf49027043cd040bc38bafe036ff21e68262a113)
(k 8 11 0x21c357f1791ab4e0d898152431171432a1967d41b4fad0a7981ba10ca9e6ae7ea105fe45fe1a87841658fdc0c4f141383e65406d5c4c37ce8a814ab8984e9d09c5c54fe53cca1139ca22c6c4c0f979573f509c350f0093510836ba0626022066a13908ae280e18362083c5705286542965c306adaa0878ae0a9218d5c5c1c8db542b87ea1de4128d8391b9d7fd3548721ce46d2422c3c649a4d8e51f18779173159))
(k 7 10 0x27b708725590d6275bb61395c0ff04cbc5435afa0622e4a0067717ee3d94090feee2e1e2021861217132840bbf9a8545f30c24211713c925db1aa92198b8c595003574f905f17270c0484d1c2bdad388234869c9335717257d63))))
(br 166
(br 114
(br 148
(k 7 11 0xd71e06da7044e1e66c2ed09c8088dae8d582a113037422a7603e48f3f129a86b49311e436cbc5e4ec26f0c244d978bcc781f969490937f351b110441b6f7094351ae5c44bf43c5f5354ec3f93cd93b636045f4c52ff0a435114f38f1557)
(k 7 12 0x6c07e1f9c111358386b3109471ac050ae482387f8aee20a9f223c24ad088d899d82603998970983d09926a8e43f222af4e0cc7e41f99b0be441c11243a6624d654f420e24b6c20899422b1e0c754e4ec049e47e52612d3ee3e20f1107f9b4b24c04741a9d8e4051f949572936c35291160d9e55c93393b0527))
(br 106
(br 156
(br 177
(k 7 12 0xfdcbeb86fe14813c3055f30111bc304756843f8a4d49c9731057070500a368a1a804171b13014a72405098532ebf30a64c2bc98bb281ad356e66a113284a65426bc89739d507e4440e5af5474b704efe1fe18ac8139a84e68b82e1badef)
(k 8 11 0x2ecc33241cd4bb650e684038765c790edd8cd630532a18f37bc1cd4c41b177936a1926bdef2820fc55dca15ed45dea85ce43fc4cae87482e205d5c1b0be881da122cd6ae720e0221fe961c9386aaef20a02445988dcb80b82ab92cfc3e8c311572106d76ec3c91e26b070f21b5f318c0882a798fbe1aba8447bc8c68e176542bbcf783989a82e0df2632e122f85c491b0f30372e324c4d66af22dc7c40f31bd14113))
(k 5 6 0xa11b8bc9310042e98986020db6c1b39ad1527))
(br 98
(k 8 12 0x29538171b150f32e0dae8998818d99245d1b13ad104ca1940feabc5e498c147f085945410dd831bc989a88b57050aefe2b908af78311d0c4d42085c579b0ff25c3f60fd3b9fd64142570e6c1887f8b8312f1255fd6454a41a976caaea10d52e178dd98d38773f7104ba62137dad20926c20d9bc8247ddac0893e66c0c51cbecc6ba088625f663ed17404aed08095d310255dadfc17de68170ff017ca7a9897de6f78fe0c4dee5f79b2a3f2044fc1751c2e237602ecb0a5715211325)
(k 6 12 0xdb02e2a0217653ae1a96409470b898c317017c357b115e84174115c3fa799659a10d889c822fdefa6a84e2e0242e27b60d4bb9317cd9525))))
(br 174
(br 106
(br 156
(k 7 11 0x105747f710382735790f23cc7e9a8975d25c74079da8c9b57935590f26abb4bd3878648f34e1e6a5b9921202332720f31b5d130129bd50fcc1f9971abc809470d8ba726fad1340d849a8b8a82c8fe84b3f98d8f897dc1b9708759258d879ae80d4a6d43fc92044d472124d43cc5de42483859ad04eba923601c3fc92f221d04873f1174d2b)
(br 160
(k 7 9 0x6a051f05c641adbae89b1f21d65e42e85fa351f0245e23faed68a942352b6f0640a62bbc322a0d41faf20d9e534ad0409158f207c6c139e5fa0a8ac8a0327ee5695418701b150905c452b8fbc9a96a0f392325aa34bf46a0a036b22e22f3c35051f159b77)
(k 7 11 0x1a84ce20717fd53a4b583f13119719e720d958e82bafab59c207574178d9f7079058d38b7fc38a18bc959079970f0f32e7e3c87479971bd2e770972ef20a1ca363b8f88c90ef2571a2566c7fe4daba1c21c25bfd7fc67cb9e47f3572561f85c44b50a1c4d8a809a14d8565ea0f5f50ff036560486e5c1b4113314679fe80a7fe33d3d55c9587e1715d1f)))
(k 8 14 0x1f80f1a09864f23f662c96e3e2c87ddc9c05dfc4cb70b958ba2c8498b048b8fa821de47d45cbf9b2a14ed609b7abf84bba6d69c2e1e125e412520e4a1c46c388da28695711c25dc09ae82b52a9cfc47f5d0f70bbd2790ada4696aa4da8563a092ba8e0e94a9c441ad74fd44dea8119fa9cb4da8ba3a5391ea2fd45115700ebf9e583afe3f2044d4ba8e3363c131f94509036ba4d012820acd68eba26a7ad256d))
(k 7 11 0x2fa8c8117f04bb8f20457d41171211e43cab8484d1f0099e2236ee764e1384e8e074a41fe2cafd81d29074471fa80fef0ffb541c10020f4706d0e841c03e7892d61e51f5e6070ff056070e83a9252b20773fb9187fd79822ca86ae3c83c7e220b883607e5c754272bbc8888fd51d01ba125b88011b13097825779493b25))))))
(br 92
(br 177
(br 158
(br 106
(k 8 12 0x4d01ecf965816dc9a7fe0dadc1f1cc9d849d0d81f41b7131a83e368ca0256b993cfd84e052b6dc9a10904053c73429052020a4d421e50274f39b479d1b15435090081413b0813cd8d8245fe6b976e0fbbc579987d8535bc27009369a4b9dcc30147e6edcfcc30375eae16e3eb623e0f96e568d9783e9f70e0010f1b2f07e825d555c451f053ff0c31b2f002aa618dab845051f9b1330cb11f07c9c2b46f1d3a012f6139)
(k 7 11 0x15c1843c84612744e4455109dc691b0ab7a471cc6d849eb41304e3f41f928bdac1abb93db96ebf604890b4ab9c820ae92db96e12f376ec2211f045250d39a42aeda5e2418d62f09aad2777134847c3589843d64d02f113410bc4cc4e2fb72b43ba08cc4e2fb7695f09))
(br 146
(br 106
(k 8 11 0x3583e6245ed01d1c10ee82709c1445e6a41faf9ac61095ad3a0f8053a625f1434a07f83a3efda2f9521fe875097f829caa8313f358a67923838481be3df75741843ffb477bd550beffa0fc3f51c051fd485f076945fede3f8f70943ff20c3fc141f8f98f6cd95a097ba02cdb7ae82717c45bc94179cff9fc4fc26dc04e442fe89ad94e412e521e22ad0247494368281cdde1ab57c9c194147431ad5d1b)
(k 6 10 0x973f293697a4d8ba36da0434e0844c10d39fa888aa5f7221df3e4b70851c3fc63b9afa8c9cd0976eee0979b6e1b732f527ad5f0335adf4149c04bb7cd0d2cac71b275fad09))
(k 8 12 0x1376eba5b9f8f81f90faf0b7cf7790e0a3e03e61c6fa10dfbe21cedfbcd6b49c3f9c81c474d32c9b5e1351c027944dbd1bcf134b75d27ad251025e209b474d273b06c0e3bcf07e8a1341d1b3b258f09d273b1de4f5abe0653b5725010a3a686c03eb369a8e1fe0428e9a668daf9d9382806eb49c1b253b316d0956e2e8ba4a1204a36be576d30818ae87814b7d3852269985f394243e55c84040f0e96e0d7aa3a526614d7c7f05004a55c0d829e5091da1253b83)))
(br 158
(br 197
(k 7 12 0x30afd682f5f090105e5e2091d8760c80a753f4091d804649a8d2333b9ad60bc42f11d82ae82d4bc4486ec2baf8af663b19391746504592621be424bcd436ab8766206b69012b7253ccc95ffce87f696488978c9927ff1b4ffe3fab486119c911411b29c831d83e3b415d05e2178cdcb836aa2f8ed7469093507c915f02436a73b19b7)
(k 8 12 0x86ec2316eb2721dbc8c821bb1e4b7b519017acc66753fe7225c4b98cec7dbc818cbcee5cfdb482c9ca7e992232dcb7ff1b54107cda1d9b4049c4e908232e4e99222010e70f31b1199259395f72ded464bd8406dfd55408aa974310fb8225998cb8b3315d0c459bfee496625dfd4bda4243cf2c0ed3b9ad62a8d2122f8ef4459bf8eeb3cb0265c3ceded46b0251fa69538093f2591b7935))
(br 146
(br 155
(k 7 11 0x1112e22b7250bb2f1cd192335a0209707ad111282f1cd23c70c039cd6809fa8bb03f6134f319012f55f0c71a83da86d075b8e83b2d4bc41c1fb711292b44d97dab45a8cdbd98b30708b6a6a038e978879070323555b73b31)
(br 165
(k 7 11 0x2f11d80cced2bf9c812978b49641c09cbdb948b33b0b35f797096767f29ea0ac8459b48e6972ea60b3c23e0ca7c8b369117f050123a2dc452f15916e072f16915a9d134b9731095590fb824745b898b3130fd1b77c5bafad68c84b022d24b13638382b5a57d44c04842aadd64294b00fbf4c7d9e42f5139d0625e26d0569975f)
(k 7 11 0x987456afa92c6404c3b3f94f51905324da1a9b4a47336828763c88432afb8caf8093805692c8fc4052d4fc4ac9706b7d0f3091e479090120f6a03cc25ff51fb9200abf2e15ab75f0f33c84b492e17c1ed564d42fad40559550bebea290cb295f590e9cb5f69971a56a23091d25)))
(br 138
(k 7 12 0x25330da04208c41983e791a17ec7d7564174ccc57ecedc5b94b08128dafb687ea103e0ee79fa583ffa12fc7c1fa58ba3e17e8e095d12d087f85d41074ca7fd024095d074968470aea0e485fb5d4bcf0500187c1192ba182d7924a821cc6c555da15f0229d970e95e01e5e2cb507ef2f5f371a1fed43a0f80f997b50ea58b70ffbf5d313b)
(br 114
(k 6 10 0x1c3bcf023a686c2687f94939d81d7c0e79213cc052cec9c5f0922f87f8790ff8fd3fee49d92828ad250224a09d4e1325ad5f16ae61a95abf92a713426e7e4a9c944d453b31)
(k 7 12 0x28e413399ac0e9c87fdb84b09e49931a259fa9e041e504e63e2d50435c90d69eb49c03da81f2291d0724908ae95a0da49a892509c8e95a0e754f21ff1fa1a8cb24da82622ba0ad741259c98ebfee496e1e41eec073500e723b4e4a01c744bdb9a80e3996a3a96350d4961376ebe2570579e367ef2f1a0c96a1aaadb81f9a2a96ed344f507a7af))))))
(br 106
(br 98
(br 146
(k 6 8 0xa69c1fac595c0c458186b03813107f3511006aff113f8303503112ff94e13e42e3ee6a188cc58086f150565c044fd724d44b9fa8c4b529a725)
(br 104
(k 6 11 0x7100a9ad4cc824295f250cd3ff45e4b0c1fbe487f8538a538926a2e67a92fcec511041c117e8bcf1b97044631a0590fd2aa6fbc7dc626535af03)
(k 8 12 0x4b8d4330601ae4e281494e30613a372e129a8183fa00c7f48e9a27887e858258325c32162d494119703c14110e7fe8b29d162f120d78565a9a9291624acf9c35c5b2e7e832a710435038329c59966deb6a6a4abe21294f6a0194e4a2229c9403834933404ef9163f21fe5f0243f266a1d8cbe7f35f821fa9c0887f8038b491045e0c975385abf89fa849090fd669a9284bd3d4a649709664ca8e12af806fbe5e344e8236a97ef3503afcf31)))
(br 77
(br 188
(k 7 11 0x205cc45bb8b2813f331b520c17af988c8198300cbcd94212347dc0fb9f98c906235dd6653a36ff446bbacd7f4c6d7745da75fd4191311a636a2b492345601f0b13236d5ccb532914bc65b4058a93a1f9783e0fc58921f810b3103e7f0616b1aa731af97)
(br 143
(k 4 6 0x2b89c03fc3f2e2a1931)
(br 197
(k 6 11 0x1f94eca04e8acb8fb8194e0d8c87aab81fd3a3ef1f24f515158eebb4bd381b06e5d661ea32620c30f8d8acb80311009099202908fc1f2c8543d46419a72f)
(br 206
(k 7 11 0x420fc165c0090ea81f115a49dd544525cff408978923f1ea4688a56ae9a031b5998d0b5318d1f8ffe2b2e13f7bc3607ac68548db5199b03d4ca27044193580978598fac819650fa8cd662ca29fc83e0a87a9ac1f10face7c98c3832018c47e0a02b2e0aa9c64c42c2bcc4992f19010e71a06ddc452f190bcacaf32803112f0065ea08abd14c48b57974dcf)
(k 7 10 0x23cc01afe82f0fd57bff8fb8acb8018fb8636b3a2d4c65e34734ba344fd210d61f27893cfb6d41f715192ccca08a571a07a8c988089f9584187aac8c9780f5b3328010f5270190f5a709564bc05c451f5957c683e05f7c5642a31d78c8190099e9aca45a7313f787)))))
(br 119
(k 7 11 0x1da229585e8fba0841330f87e898198f70fc323ee1f95a58320cc6871452b0cb2e07e5c8b038dcf0adda1b130c406961280e4d5c0c87c191f7ed05432360311f9978fb031990c65e3ecbf4971b36049313329cbdac5547e87d644124d943ea3306caf7d0c4172f2f50ac32828e15e3638c08ed47173145cf87)
(br 80
(k 8 11 0xc45e02262ffe595f82846848139e6213a33661ea012cf310243d4d40a848cd48c123aa82aaf096b0119a6b0f315e3ea17a28af190901ea1882a280a9383d464267cf94189380f5970cb291a1043cd366249b28fa8628a3fa06f1bb2f07fe3ea67a7f98f2a38d8314b18282129384a5f860647c43618df86296a74900cd7f98acc13ca49033cbf4fd4378e797a8c98a38b859ac9f854b32a7744b9d311f0b)
(br 95
(k 7 10 0x829b07e4c591380c4a6a09863260c43d44e6b3a09d8fb1f104c01cec7d96635a0978b7c837c89a081303771f73501ea1f7ed01eaeeb31f107c5ac5f71263e31f75232020f92406704c415a087e898128bf4be5ced199b0de2b51831eebfa548fb8ac640fc181f6ff07e2d02632e960418fb1f101930b)
(k 7 11 0x2718847319d03ee6a13c98bf27e5084af3107fb863127cf0103e339309f94004bf49c4bc99aa090fd411ffcdd079b06d417889ce98e785896a701eb8609190ee3ee2f130ceee532c61e698cfcc3f424d40d40ebc2fe1978322745d866a1ea7fa609271e62f8798193504e8fb9a819fff280070c0e7d41f5f9b0149709e751a6240835c3250197bdbdc7dcd6bc0c0c92f3a2a030f5cf1b57))))))
(br 110
(br 121
(k 7 10 0x353f83f2330625f60bbf104620eb200e3f21315ede239192fcbf877f104f5cc41912fc3ba0027fe66aa828e016623e17d827191085849263904e3e18818313fd0185e781e602c9cff40b5f1695f0190b3107eb)
(k 8 14 0x126a5f8265c759aa9c04af04d4f7e1a84988208410f717350105805938c46f415f00e470b9a84a4928be2157c5c57079a5c242f9d6d73a0957c6f2145e241170f735829060e105fd51a3f8c80e68090aefe8d17010378a387e8485999082e29c0cc542238d7d607fada431509045d7c01e84634e2b83d5422e5e30215c573fd55093170cf1731810b15c730398d7df88e0167fb87d600f828eaa0581c5d7c06734c4415a9ca3235170ccae271ac5f01dacff40b3331eb0977))
(br 114
(k 7 11 0x37322087ca72f470853214f86eb6b3ac7e40cbc475a0c0c07e5be22624a4d8250ff13fc033a0bc69c36018434f3623be0fca44d9f8c80ca7c8085e2234f865ebe3e80786178f8004ce6ca401a72287fab85f60712c2b0e0a5dc330d8a86eb5c08d61bdf1247e41d1c24b4a282102c54970e04ed6eed20824a0b4907eb09)
(br 115
(k 8 13 0x109c8b88111188f8210933d6659b4df875ce87da412084e45d7c2c0bb21395f1714e020043fd86be590a79b110d8fab978b3bf1f41fbf04272be2f0609436234844b3652468845ca12fd964255f6f0b3eb37cba9c1517d04842c26df4d62d4c45a98c1d98139b1b3acb52925352069c291042cf598d98fa6b8115ede372e25a84840c3f1667e29095be5c010fa2e2217c5c94d4098232e7e420430376046d4119735a72f07)
(k 6 9 0x210b0d61f1a72e16bed220824e0cb85ea24a39a98a841247e4496b972842541210b0708421bf0857c1ea0270fe97ea843d41f2f5f4d57)))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0x22400308000000000000000000000000000000, 0x40000004000440000000000000000000000000) :=
  (br 112
(br 121
(br 99
(k 6 11 0x19a89f63f11f84131388311f7149f9587e01da807ef97c2fe7e18818fb9abc8de21744463a421a6d4098384b070b01004fc218447e3e1ea01662b20feb263b616a5ea41311f2719)
(br 105
(k 7 11 0x590c60c18c28321489b7fd1987db033a26dd7c82ddb0f38f1b08f2e9c86c044bde3c7336320c4e42d8f6f5f0630a1c615bc079de99e933924e140321e6635f20f587591742e87e9fa38e23ff0a42f7193107e262f78f032262317bc28193f1174c4e66c7c25c297c0f97c0f97bd28ccda4c0110626d2c7d7cc197f315d43)
(k 7 10 0x11c470c85e2860bb9a86668b216174c47c646eb44dcb826420029226164fe21ee5610974470f71766ce5a42b4d89b2f7191163a0670c043e00227a283260e4c4860bdcc465746c011367e8e009c4bfe169663ca40fa5cc4313f05a5fe02de0492f57f20988fc66a48bedfc301197907)))
(br 131
(br 90
(br 174
(k 7 10 0xef02af98070505b786f1bcbe446e6f0a186f4311265c66c471c45c348c8d47e86012323f17ba1cd8de0497b86f191a93c597a835378496eb226adc3cc684a386f57117d7027d8bbc934324e7141)
(k 7 11 0x10c0fc45dc43787f22ee247858e89b0bd89feb8048ec6804c6b7a9f87e1d0b1bc04cd8a8350505f9b656f19270b517150b5290937c5c75c4b446b781ea3fd17a096f90ca4331f92378356f6382fd6b9b271bdc5943f0e143078cdc69b63fb7e8ff49c29710e29a0142f7df79b8d6f6f511))
(br 98
(k 7 11 0x105fc2f54b31021430bdd1c6c1210a923242b7bc8858b218c600cbe49716662e1a77cde198be180819218d8718440e2c5eb40917b81147dcdc687e17e223645b4c6b782c3ccd91c3f9bf6dc60b17012d)
(k 8 13 0x430b5bd7c3884e2e623f9c41927ad5904eb237968ad8fd4d83559413109c3a389682707127179b20ac98842ef8b8dee13084663c059734272fcc47108f6e0c8b9396803271c56e6bdf988274fa8279818cc5cfe418ccc062f8a1e2186336e0904e2a13df80c5f34041a5bce22393db8153f90cdc41a82a33364e2e5acbb60bf8f053f0b22e3a2f97f1e0cc962d171e49b7eb2620cc1e22e0c83c419cd37df85f8b878b1809198f010b)))
(br 151
(br 176
(k 7 11 0xdeb1a0b1d1f822c0b1adea4d86ce2ca3e2201c440bb7a89e619088385f6f5038282e318e85f0711658d12a127e5a05afe7e01c2fd97ea7e8fe1d26c45947c2fb481c0a0397cbf4b6360c62831c7f8789fc8b85f173559e6ad0b1e68c60f123f342c5f0cd8e0c5fb2ff8494f117ec462c47af88b17db2d0968b4f137d8c68a4dfe6819bfb18713f54188b2d4f311c30701)
(br 183
(k 7 10 0x59b1f111f82c1ea3542ec60667f2cd17db2fcbe630bfd8266d6c78580b57f3414cd0aa58122b7446c8f1428b8983866022dfc324838d8794d9684842dff97dc69134f9334db332f9178301)
(k 7 12 0x5680c7e150ad4108b88bf636d8095a1047c5fa192823f1e222e90a2a063f04411049f80ce2c1eb45447b49a2368202268e00ea5b841513cd65014301687dc78c1fe6cb41401568025f2963a0184b33011501f1d08b8866194cf6c07841e504042a1a76c7216a483f360052cbf0fb8998ef783fae88083346e0f5a022a3f1317)))
(br 166
(k 7 11 0x5d4d8f707ad05ee12922b63d0630edf6c0e3602fd6aecab6c0361ef5b2e0beeb5741cc45f8dc1ac8093c9a8745fc184c4d082ca1d93a51b1712f2a478092e1885f9aa4b0c049a87880b2ed82fb310bf65cd0107031351100e5f111b836f)
(br 171
(br 91
(k 7 10 0x5fbfae988cdc90105faeac98807849b4980b9b4983817b98cd84948461c4ffc54089a2cae20b931702d1a0aade6c07fbcfeca0b9303e2230a8188fa7d97bcd84b783f32fb81fb0f32b0ae7ee344b9895ac96502eca0915ac965395f706f3f1652b0b097be59048a1df0632ad14307e37ead590f310c0fa5d7c808a5d7c8384fb4b099b2f719)
(k 6 10 0x12620103fa691a4bc41c47c7c57b6e1f88bfc266ca42302f71f9bb706217aa062166d97bcd848c817883b480107d526c5e224c447c6dc0885eedea319b096f))
(k 7 10 0x2b7105f36507c9c64b400f3fa3f1b061388d13edca804c68396a0c26938419715b886a190165c074d8d1f111343f1970348bac87c649c4d1a849590fd4223e325ee05d360e2481e619268bac8521fe41c460c070a66c5e2508d75c7e34c409f2331bb617ebe8f190b022bf062fc9d0897b8c879358d0701))))))
(br 110
(br 99
(k 8 12 0x2843a105e4ab02073ba0077504cc0a8ff747c8416c79421d0cd9365771080842830cf331fca0c085824998b604bec21143020049ddd1c79108fdc5510d2842926609362666dc289c0c3c6fc0d64c04d31d142160138501935081c78a1d3285e410a0282162081c9c08af0301973152717b62273f7700f901410fddc12404b4e46f1f80c1ea3e8f282030a42be05091b7a8ec7819a3c04b484004d49c712d7709)
(br 120
(k 7 10 0xb4842d8f408d3208b606dc17da085f6fa8f00b0f02cbed045b02d20f3421f24801a13321090ba4600bc85f60f7428262b410161e05d693819a480bcaf83a0e999044113af84edb09dcc7e6dc00169235d2709b3)
(br 85
(k 7 12 0x41ad130f26aaf09a48017341833e4c05042c1260232821a74cf2debf0219e022d50df86fcd005422d815f02a026f01ca10f1bf2fdea8005746f17f1130fa022a07f2e1fa0046467baf25a3cd0849081f0194ebc84969f91a7101d78aa248f3ab7e065e42bc65e4b42405dc20c082b11a0b4811808fc64410caedb90a2755b3)
(k 8 13 0x910bdc0400666fc0111af82f87c80ea908006a61400c991ea83e22feb55f52aaee0470b6e002830a270faad986a81038a1811430242142435ef25e205a5fb1421e220a48090df80b10404857c2f1698845a178803a74302d22cc66dc008b3072ccd596144e01cbdcbe5aaa1aa419788ec79aa5f84c6a07557701c1cc3c6fc015f690a1399d0382c178afcb15f8501d52101fc183db81a81d96144e1f55b3df6f))))
(br 108
(br 120
(k 7 13 0x45ee18af8020f98978834afe6809697d01e62e135f6fc33d073426d8beafc78188547be80573406157c8f03f2f90fb264b1f47dcd1301855f17039678330f89c8980296bf0a5e201e863e12421990c2e02c0f9011a4cc92fa125e0048407e87fa72e0e90af87d390bec0e9c85afb48938f127a2cf2183ea2ee69261672bf6e00601804bdf5a417d8fa18486942be832218f17b3)
(br 99
(br 94
(k 7 11 0xfe84e560aa3e20f7470fe8a8154d1255744550764ce40706c3fa0f9930543a962a9af781fd1243cc47879934aba36a2352cac09d941ea8e2a239c8c80b09ad1410cd854715210105e4211e4d045535030e50a3b98832212f3f13)
(br 82
(k 7 12 0x4ee31f51be5e0603cc922687a9c99c5807a9c99c38d1211c8688a97a6a380e4cf7484bc42103fb0a0610a38420f707880090a3af534cefc0d2265e1d2103d434979f8cd9817a6a38362709c1d0b2d01ef0e472f6909)
(br 98
(k 6 9 0x18b213451c72a17474c331c95455d32f11ca32469fc4ac01f287f45426b3cc472b7e90e3ea5a019784daf900200cfbd7cc389fe498b33d124c1321391b)
(k 8 13 0xbcc1e6bf10c4303dda45487219a43cc05f93163ea47391b072425e2234c4bf1d1c4ac1b3945e647091502147bf02a9a37a2390b2be2498822f1cf3317d802724fe45e074fe592166624c6b923eb160693f93300610b899e7c882effbc2b06607aafb9c91a5605e1ea022a364691a1e62383677e515091239e02ccf46fc64031779137069b3190b017ae1cc59046ba38a9080821417105e4241344d40c59999666234ecc21092f3f138f))))
(br 92
(br 197
(k 7 14 0x91780de4c5bb8191b5b9350417d8111b7f2f5d025b990ae878117920f31b0483d46527660bdc6c12ee6081cfbd1c6c1c8a904bc6142fc896908324588b1b150be3682420d824115f5d2f010b7099705e124201e77ac1097734c306dcbc311a6bfcd6b72d09b33f)
(br 204
(k 7 11 0xdf108aa03e9c097a17e696f020bc5a72b7e84dc134e6bb85f702fa1217b9ac17b9883c4e3ea0225eba0bd749a5ee0e1685b5f233c752295cd2344ee616c0800aea38e5150917b97be8d80f1d33589317b974c46c3917881e21242db8f8d61b49831f95fc41f395d17be98382b3f0430a3450a7eacd2f017db3)
(k 8 13 0xaa0ab9a5e8e00574aa212de3d025e2188742dcbceed207c851c54245d07327150bdcc404be81c05dc2f70c5747413a1d54120becc402ba5e362dd4c012107cba1c80c996e13662a91da60fc0e39d3b32341f737043cc2df06ccbdc47150902f37db48ba0e13c984e6e178d29fe975f7390c51a1793fc6e4e560bc9c179c827c900e687a8a80d4c646cc5906f0b9220988e8bea912f2f71b19)))
(br 85
(br 197
(br 82
(k 6 10 0xd219a365e2a0851b7f0cd3485740490accfc0256234a0998d70a025a4b4840843d46c4d348497808108dc28015d4b1a41b4d4101202112f03)
(br 77
(k 6 10 0x2f07c00c7e8b43e4d5f21134045fcc5740fae8bae20ffb1f2326b8a809084be480464c597ab5c540441cc4150465cbd740c6c19b3)
(k 8 12 0x9192f0428d9798ae85e349080803b490807b83b4d99f83f0b06cbccd04202160480c025f1e102d28f2d1a63f887bb497afe1902b3086fc0bc0c540be5c0cc46c10df92626dfd97f623ec01df3d70c63d5bc7041040485a46e3c2108501215fb1a45e10404848f50c42b1625d55040c6c0cc2819851bb30709a5e0f0bc215a5048404b33f0225e0025e3fe0becbe3d4bd5ae10b2f920141035fd1)))
(k 8 13 0x2f1b150108a8dc28211b690311b2f550aa362f5983e8812e620eba02a6e3ff1f211b04bdb8f808ddb483aed99c801d34015d1b1a424bc8508d371b3900264c58446da4841bb37d0021ea039d36901c688fec2a69860043d41597cd24aaaf82403d4051f6722b17b80b0f008be090d43d49c546cbc0020fa37e5f0482a850229d8d13f4bee150147c9c8d9083f2b01ea1e1a5760f55f70139b319))
(br 78
(br 183
(k 7 11 0x2fe14dd42a3f4c5be9acc1f5f690bc661df46fc0e6a73497493bafaa81fd650a83fa6b07e23faca0752c7e292131c65f1fd150f309fa7e28d1384c194bc9c57440e81ea7e2ca4bb8c3113b28fa80f5553581ea17b78afa8d63fa0580ed61f975f03bc207a9765ecce4073c263661897841311d2f71b)
(k 7 12 0x4103078060690f31c8d9087ae839cb978aa6a7e0bcfcc97101bc91fd961425c6f250417d8d97818a8552f70ba361e60bdedc77bf03340e3dd672f6e5e205e061e610574bdc6f3c134ac6a5ee599f92e66869972f4fb0ff9aca5f8c91b5fc59042acb9788381e88be599788970317b897035d1b3931))
(k 7 12 0x1ce983d985f59c2967a6d21244b27d81ea57c5f7755092aa24b4817b2e782f65d105f9f1f30a1785eaa66b59c8398be1c5f598bde173c7cc1026fe22f7c3001c77f13063d48d17bc59c817be98170fa222cbf0c17b974bce7fcc0105fa21fd2f73f107057662f7124150f5056be5cc59b481ea2a5e1c3660f301234690f32b07f45407ad98c977c5999c85e5ef1f23982f2f71fd02fbf70f5973f17d1b))))))
(br 115
(br 99
(br 151
(k 6 12 0xe27780e53fdbc53ec019b1d2743b1a0e774119ccdd8858cd80a09985f7013ac1665808e8759cce873620e56336267e5e0e53ec8d0e4ff743c8fe83a721e47f472df76f51ff80e1b819b1f)
(br 171
(k 7 11 0x6388c565888e6cc70f888762082cb1e432b0f307f7219987e3ce4020878e78feade3c3cc2f858189798382fb5b81f5c782f27f8440c1f03b882301cbccfdc2e066ed4e507ecc00839797a50e8c0aa818c78bc7dc3505ed247f2cd89b8f70bdbd4eb2198879da8160c47e2176a461509)
(k 7 13 0x622f59966e23f05f8f3441c0c104043d4b32700ea1312fc0fdeeb0307e5e007e51bef031a401cef2d98fb8076af202602822f6066c1f83d9aa84dc7818695a83ce6cbc9b5eb96cc24d4790cc391580f339795f1b0480de78351f7103369f666f2b5038d)))
(br 98
(br 176
(br 151
(k 6 9 0x8d0e419c2d89fc193a1d018cbb18daf3a532031f8a1cb8d110b37fac29c90af21c885b1799b0542f0be7d4fd4bfcd431435e09e1846d88766c6cf2056c4151d85d101)
(k 7 12 0x6897bd08e8b34d9be4d44ecd8e8485098b893a285e40cd40907262160497b8e80f8cdc0862013c8dc6a7d87e1e66c0c818d2ff143de3103e20888c6ccaf0460c6c09e79e2a799b02ad333d18171013020c5943130c457c6e340b227661e47e04c40f8a4c47f112f3f0bec310bf7fef21c8990a31159b2bc7f11d10397))
(br 92
(k 7 10 0x488e906043f2f0fc4c1f97948885d05ef36d31d810f256048e811973f074df198f8748988c0ae978f234d363e5ee0fa9576ccc4408eacc1944f348421a10439a10b3404d9e4e1817b8ee48c604cc5d8bb52e19c80da7ce189ae8cd13212f01)
(k 7 11 0x1f8d6cc022272e7e5e0fd1a2203c43dc6899a170c048405848a90fa87e6797a215062b10d999c840988053ec0bb52f71d006ba779f807c85743ce20e393861ff26740e0c03af0bcc4b2f71c22eaf987babf44b339311c41d07c182f747a04740676a965ee5e01f2e7e2f7b3312959)))
(br 100
(k 7 9 0x1741b031a30a4202f731591b002d61b214334c7d668182ea0b48bb0b020063c096e6031e0099c290f5802005a7340fc29a6850430bb7a22aacc0855d121b6c3e2180621852aac8d80b088c47c058f87ee61e65cc5645be783ef3d60087f7ab7438f6f)
(br 103
(k 7 10 0x1e223234118fc305ee5e2dd86238f6f8105f6e5b833db2dc7cc401a1023016b17d83b6e5f02861797c0b0788f805f66a1e7827902c230f11fb3690842df6cc44e0fe0a620f11fb30bec0edbed8e36b1f2f43eb)
(k 7 11 0x2ccb309ac839976f0bd0c2f26c00574bc4d0c9b26cbfc59a7cce5a61a4731a150fc4e6e5dbd7c97017e8b4e990abab2026473f2862d474330be29cfff70ffab105504cc61acc28c33f2fd1979b8126c334ded81d6daed983f9b2192e0eae9caf8d210cbdff4851787f97c310ba8231730431f5e908dfcc2f7332fdb8102fb312f066d219af9c85f866790a2f0f70153f979b438feb)))))
(br 105
(br 121
(br 98
(k 7 11 0x11cbd423bfccdcb9f9825e6262381ee7e69ae95807c666f3c10a02333786186022947cc4bb36865ee16b042b19c285d2fec7b87c41f16b19cd83215b75751c16aab740cc2a6f04dd0651f36ffa47d3d1006ee0c9760c29378640f8c5b1c7431154741f134e6c64bdc23f08028f988caebf98b2478139)
(br 94
(k 7 12 0xcc5e0bb1e7260fd03c40fd339bd100f16f775a582f3f2fbcf0747e012ffb365ee5a02d0f30af45cc2f70beb34cd3d134cacd31b6ffa0118cd97b8c8021643ccd19b3f138705c1e61643f4590b979e181d186b2323e20c96e8aa82ea987e8b2c15e94c3cc09deaa8272eda85917f9f8988f330f04097fd192f79b43097eb12faede7e202fac740ef5ae80883d47c63d427e8f8ae8310fae980fd911f19b1939)
(k 8 11 0xba5e228357ed95eb20de3a5ee0ad2e412587ae81311979f8dee23e12f1e67217b89f6c5d0673657b98fab345d2f012620f50c49c9b3f01d7f315ddb431a3a62e80c7e49302f7bd2bdae3de6d0e3fac4303b0a43a085d1f52be0c05678598ac83967988d38b1a71662418502cb63cd324e142199b3d04932cbac2e99a18d3d111b3c5cc4759f9c4b76c3921c8ccf170e51c23431f81)))
(k 7 11 0x1e2be67df89b19618078cd96574078e6846d33304462019b195f2f0541711a568e4291f448d430675e57ac91a3e477e04b0f127730bc8d1f1118afbb873011ccc4cd398184169e7b34d133f4c76fc0484de7a08c437c696afb983101e6225e6cb47482be17021a41d233308e040021fa7e6138469e617bf497c66c652e1d432feb))
(br 120
(br 74
(k 7 10 0xbde840eb2802960740684841fc2cc42fb0fc83fd74d9747da43105d7f270f117da1d98274d17d81d3317d858fe3f83a1e20748ccc2c3f9f97d8629a3e02cbec01a18109c277f0740408bf8627f5d2fb432f)
(br 90
(k 7 13 0x18e0a46165e8bed0c1f97d87f1938c742c0ff83fed62e99ad67d0f105136ba5f61be4645a97fb8c742da43ecd818a79cdb35ac3e8286f56fd1fdae6c3c43f2fb431bc5d314d2f03a1607a83c50c8d4d2106a0a26cc4bec09c143f43c45d078897312fb02f7f189f80a1f41794742e1ccb07a8c7192704fde0fd02c4e1a97bf92e627e5d69b3)
(k 7 10 0x5f363f2179420597c0c380788bec165e3f2d2004843996d9801e27ef36fe7e0789382e1d012f4303eb3f04078e0cd80f1cb5487ed9a1816005cc16421f8bdc0596816621e7670e004fa186321d2d0bb3695f)))
(k 6 9 0xee3e0f88d7a2e1dc7c39878817b98bb8fe7815213bbea384b8aa35bc1911b0e2e92be001a3aebf88982e9785e428e2a1782f3bcde083677472f707)))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0x22800300000008000000000000000000000000, 0x40008808880080000000000000000000000000) :=
  (br 118
(br 156
(br 132
(k 7 12 0x6a628e98ae238994863e1c4fdc07fd546fad90b8b29d81fee9429c7417100e0fdec43ccbe407ee9ff6b4a1fed3fcc2529197c8b5a54f31f516cd4fc5cc350f78e150b1217b5b710d4fc42d8b60a6f211a8ec881a918fa83f20e092828b07630b6e6769adb8b6529f88745b0fc9545b35b70248cc8b6a5e6155f168838aa49393b31)
(br 152
(k 7 12 0x5b854990a4fc7f1d07ee0e6571050fc43b220ff6463e0fc8398d6e625a82a30a0d88913f7249a80fadd8b7dd249ae481f2cb4a003ee924d7241f2dee017241f3162df6d8fbc1a855f415072903)
(br 117
(k 6 8 0x850fc8eb0d43244328e9467e0b166ea8435a373244c61c83c417ae2858c16043f83fb336a5b0fdca3433f026b6084fded4a13503154033500a7b430a47e69d65211d15)
(k 7 11 0x42a1815b3fd07b84231a05248f073491f5398b3b196dc730265f3224d9042444c0c844db0884bccfdc4787e23ec2ca5a9620602cca0301e25f2b6c23b421887f3c914c88911d244fc584ed0e48c19f6870a087b8e48c7411bfd84c8fa8fb9c9f8d1a18a87e325f40e10b281803412d82165258a81f21d70b01c463f0548403c587d0c8b65056f3))))
(br 165
(k 7 12 0xe63128c0d6f30863fa0ed3fc87462a8a0210f15bb9ba80f4e41e2e6fa1c4354b738b05270a3e1730e9d63b0e84a9994877d61ddf86bf89c4ea4922c503eb7ae42e21afc2e62fc35ba2fc35247343351c45943290435ba3069eb7a8818f18e8669e82908620601d3c4964abf8c42c4747cc922d3cc7d47f2dceb4a6a29e30fe0a8fe6bb62ca2df6547f07030d37)
(br 171
(br 154
(k 8 11 0xa23aa1d191b9808dec5435847f309d6192113c7f5173032bdf1b0871d7210c6f622d8d3c7f51734f31f52f5bfe34f6984033f9c46f3d7210798c21c75c847d47dc07c98835ec42ade43d610c3e4aa2138c1cbd8de862a3878cdd84341ffadd41f07c558408a2ac23ef607c1543a34f03f243eb0788236f1f51732f90b70ded11902311f910c43552487c80fc8ffc66e1ac2068396f3d7213f3)
(k 8 12 0xd4a2312dc33226e5a93ae61ae3f6423847edcdbc731881ea4b982a2832908282f9096c89bc6862248310d0631676df9eb2a2862285bdc4b8b0d0a16f712e2c37bc3ebd9fd14dc0c0eed4f4c2124147a4f730c4dc32837c7e6c1f4117ce2d9484140a482929e21fef7431bfda4f18661feccf4cb7df07ecff7c6cae65a38c2d2908d547b6a4eb141bcc7d975c16eff77492274e40e6f3652d215171))
(br 174
(br 166
(k 6 9 0x16e0b0d4547a6bb0cd7618f68c0717fae17022fd14353c0d02d7e4b0f90822922d884e7fba5992fc4e38bfdda96e073537)
(br 126
(k 6 9 0x132fe1fe64fcc07333a67e762118431f95ff0fad29321e8be433e107e56e974a6e14b62733d0f53c0fcf58cd7e266fdbcb13adcd2c1cfaf6c81497f518d)
(k 7 12 0xe6a31a4cb8904d31327e74a0d532a31a1fec3d07997106aa22d2714a5f77fb5a807b5714132c11846bfe7e63ad447d69407e447360ff83e67aea31a00fa65fd5296b886acb10544528c8866a4cc68293b9d182666caea31a288b49c1eccb881ee6d16b722ce5463436e3445b72d2708d2359403c6d2c596b8b980545bd12d0714a5b2d7fb71413b)))
(k 7 12 0xec95488b7c97361753743997e6f9c30c8a1b7938eb651044110c89b861187b47dcb63f8e78e4f328cbe48147d9f9918035944cbd3f37f50fcec4842c1558d0402cbccfdc3d653782fa91e387fb2d0b47b8ebfae7460b5041fe3dd8ebfae6761682c2fae383dc75fd73617113c22b5ce67ee31b5ce69fe2dd0c08f42f93f97ed73f899bc05b248bef14b09b8417b450d0315)))))
(br 112
(br 126
(br 168
(br 151
(k 8 12 0x1fe544a8161d94079857d05650f6061f61dfc336d90efacb2a6e459c70e02316874f914b168721fbc7b76c36d962c15d962c3e433873b5110eca7508765950c6cb3ee7f24a8652fd02efa3409c2826aefe3fe05f30ef6be214d2c6194cd0a03fcbe5ee1c431ecebbb7f4b0603e4820cb14219f7bd5a19a54b3312c1547065b11514aca33db0a04d6c131520865ec413f988765cd1042957d61d94bfef43750b)
(k 7 12 0xea3310ea2ca3eca8870fe8fd9445fabbfc18762140c232a05eb9a7d37658b0541058dfc969fe4320c440038b2961cbcfb47e2a2cbb6052a2ff22fe0c0c6e7a3a8837f3303795db17603330061fe09e8c3c18be6ec3887db2fa185bdb087b1ec7b37e708ca90e149d426ff2a30f7ce43a5833f))
(br 166
(br 180
(k 6 9 0x2b875b904226512288e5baf87f9fb87b965db0b1ed01fd8b7fb79857d17f0a42f390e6f11c8132120add8826db308f6751f9b783)
(k 8 13 0x15cd49fe0d5e56e1097f6c7745b308b15b21650c27ee1eeecc235653743528b9594fd41ed844b2167c442e6aff89ff0f942c390866515fddd0f6c21eeec847f3565b136c00b8baf36b87cee8fc8f60b61b71d063b110ab7833f74ff0765bc1bdf39f80f97504276f65707a760b11c958525504aebfa9fe2b810aff8fe946467f575e70c207c87dc65c2f79080d7bc86157f6c4614107f7d1d9fbb9dd7746dbf843bfeddc82c1ac28dbed7b450871321256515))
(k 8 12 0x6a222c60d2a7e35c35051103e15113f450b12105042960a2cbb6f60432a5165148f888424a8e807f8485945207c843ce859511751c76e148111f05c90f62f303e468b4ffe30548db711953f371ce4642843ce2a00fc5b2bdb08750f90b77b0f96103e4e10aa09d421ce4479a1eeec870f943b121e31d0b0540161ed47e40fc8f8b6f6c216cfe16c7d1414d414c58057f0be86526a00597c948abdb0832caa590a385956c14847412dfe540ededfc148303e7bb711293f25)))
(br 166
(br 180
(k 7 10 0x27f9e68c15c4c9c84f40d9e81ed3d43c5841b3dc9db1df461b028f3e2f243c6e5f42d96b92ef153a858e69081fd8b23d1c286692c5ab838ae07f486141be716d36a330d8809e6a8e14ae27ebd8081bdbb783)
(br 202
(k 7 10 0xd71ecfd421b15bd69ae7f2fcfd5630621d146697c97db5c5c8f5b792d7ad15097461ded8259da8c5816830f03cf41d2d85422eb544878304c9cd4843b02ccc837b13b080887070ae2a7610e77b62d5fec43bd95cee2c3c17c9d89c6da1cecbef6c221d6c10a3ef4adf27958dd8b113152125)
(br 213
(k 6 11 0x761fdad0421fd4dbdc195a2a04d6c16c848ec50a12d455c3f12705cadbdb082a43ba22d7eb60848ec50a41ab9764e0842d06319dbda7f83f1a55887e24e0847f4a323570b179217b2f301)
(k 7 13 0x15418273301c76ae12b16613b7b25055ae2dcfe0c2fb13876c5185658c94150ae2a7a830fe1044f158c4e4a3bc4cbf0d2fac65fa58260f30a09983504d2c8614418d8ed5c10a6b2a264e02bfa9fe01c07c5984ec9421ec48421c84c36306208631dbd89d840512c74b615210101661630380fd109d14ec96ff48301e03e456c4826685138081e15255fddd))))
(br 138
(br 156
(k 7 9 0x4b20908d40b51e20a3f2613f110a05590ca42021097f47ee07c8594b47414ad9bc22136ff0a0a7e325e4b21b71fb9221acbd8597b1647d94028086a11dabc90ab28227f895410a6ec1ab1b157f41ab1814fdf745f652d0f)
(br 154
(k 6 10 0x1fcd2b08750c682f6c2209d4410677e633f9ef10a3241105d77c0c21f2829f22f97b2101037afecdfaca1e42079fa8c23790d887b61144416321011d)
(k 8 13 0xb46c4634573f003e40a5a433a1ecbf3f5651c66f5de5afc524d82968ec68217b074429610ba9f8783b1ec3c741d969d43191afded8451b79f831bf8112dafd18fb417ab197cca8e563396fdba38d8c5bbfe70cdbf13112fd2148611050b25a330f4be5f2ed164be0bebfe9f3921e8b21f2185647b92dee0fb9a26228e288be7be70c680a1d97cbdc3859d5064753d8337bdd0648ffe53e40ff8cd5fb42d0ec7fc3dc3b082357332f963652101)))
(br 154
(k 8 12 0xdea851d210de421bb7e0e3bb8b0e423b5a17f4ec3a9d8e821f74ecc6f63d84ebe630f10873f909eeee4275fcd6100a9d775ce76b20cfb4c5070415fddd739d97e3d833bf29f247a90b17da19d6aca890a42b3cd94bf4ff3950d7c0cbd8c2330f101e760ca5fa3266b2c642021381f8876d6ec863f216c4c1f01febef62ac22c482e23d90404d957c540401f3f7e1054118a3eca3a4216b4a7e23d80a07f157f53fc2558c0a7ee62afeee8be8682036b23e07c84f6275f650f25)
(br 142
(k 8 12 0x449c1a88c691a351d1bc378886f3d65cd10a41379e83d18e20f47ee23a0079c00ed80246969eb2b79d83ae68887f1104634113f6f0dfce0653d569fcd88cab21a58c27cb28f968e879cd117106619a7cbb42397cbb45f239073c633315a8eed85cd650d25f208b653347ad05a5ea57ed070838a15b9eef5b20817ca5ad9057f775ce4382f3d12b775ec4f9234be55a8e1be5a5ea57ed653b0121)
(k 6 10 0x447e0761e3a611f8081913ff148407a08ca420ef7437ced8ed95bcb43d1aa8c95610bf2a3297e7d03d939b2a7a10efefa5a4222096293b164753f395610127))))))
(br 117
(br 97
(br 151
(k 7 12 0x17d0f76339c112300be7bf00400f3c5806fac61ef1e4185ea8b0b6104ca627e84180c3a7f9fb8288090e06262201ac412ada7e887150d42feda1c3e40408bfaba89b2815030b6a60f701e70d0350f78f0198f0b08b0f7330d610350f7010642c250642c358f740f858060f858688b0d57003110d3d9b)
(br 171
(k 7 10 0xa230c187880e74bbac60a40cf63c6edf81f3f763812fb01ec61cccb6203e7f2ca3f632dd91e8f122937022ac2160fe1c3520cfd5c0591806db119a8231799fb903ba7ec6008458d1148711033f9006a23722c59e80236c0d145d8a9284d97cd89d407d0cbe5da0f88716e6ca160be1a8faf1b99c61606b63dea50337610d)
(k 7 11 0x1a80df87b81c787323811061e20061e2b6462fc041e21eec2094010dc703f0dc704a1b6a6a18e0400eec34d41aad80d018ddb0357e3f2143b68f8f336c5b2343dccc3cd85be42db185b004d40e3c63812143483003ba1ac34a3fa17d87e1a08a7e1161c0c34f4831fe8040962e3c3e1602dd40aa29f8871f9030d619b)))
(br 100
(br 151
(br 77
(k 7 11 0xfa540d00c8a8857018307c4e1605afa1f510ea2a1d434042c2d006962d04dd4ae03067ee09d5fe9fe6f50343e405a7f80b4ff231f47f37b0200b0d337d4781a811f3f70640ded0963a15bd5fddd0339107c1800869987c2d0c16a8857018311)
(k 7 10 0x73bfb918c3ba068874ff3f7034440f930817021d42c3776f40d15c04b64791e5e67ee0a8a608e3de4079c00c18344403b5eaea160f9d437747f40cc060c510b60c3dc51066a3aed50f10eb0623dd44e021608666025101f209e9808b10c854052c3e1f9874dd15750b0de5))
(k 7 12 0x20d840058413b09c9180102c5586f40d40d1a1b1ee7e6058c6005f4de204c4034b1e06142030611f060216c20529f98085585d45122c680ad09d5840c08c79847ba20c0694fc347f4006466a3fa0042d84019421e24e8fce5440f9fb85c083fa04c5448a0fd448b1a155f47d510be722b955642cd095c060c510aab20183a522818a1551a6ca75610b0d1d))
(br 61
(k 7 11 0x9fe4a0234ff7d8f32103c860a888397f13e9cfaa4182dbf4840f70d40d0429fe737eafe201fb3f4ff3914c3de3cc0f706a7e918462fcb4f943e3f34607880c5b31daa037218eea2a3a89ffaa02163a839ba9b8f83a808582f50137a10d61)
(br 73
(k 6 8 0x84cd0207c8f310d7e61434f4274387cd300ba5275f902baa0d21e504f221089c272f33f709d940d118f361)
(br 67
(k 7 12 0x188d08681d13fc863cdcad5630a1015503dc488ee3c79828644743cf54108742c1f076843794b904e9fe0ed0858ca1f0768434e58406c7981ee0d067de6e50fd4e73cd9406c7980f3b10667cc036c43cf94138cc7997f42fccf9b94191f98062b1e6ca729fe0c7878f30f719aa2054b404b6722063cc3444139fe8d38f505ab68a1ee0d2f3a3)
(k 6 11 0x6e8bfcafc830cf88798e40d07fac29fe390b5550ba22a8fc0dffbe51d0b45f9689c8c27f106f29085916b08cf2f3154e57e43ae387b800c1ba807bbfbb98073c1fe3998ea5b2de5a3))))))
(br 116
(br 97
(br 177
(br 154
(br 96
(k 5 9 0xe48f9b7397981e4df381fd23298231d394dafea7f90c56806e61a8f3bd8c01b9dd)
(k 8 13 0xad0695a0d4f10362c4780df80d8f6301b6f11fd0361ee538f306c42721fdc366c5f18eb46f01e2fe061a18c3c4b3784c52be24b1ef1e20a404104747d5a678de3a1a5091cbe4a9e216a3a1a58b1ebdf8c0748c3ef4206128c75a1f00c6f1d31ebdc212fe8741de9afb0d65d10ca3a45837afed88bb3f1651d0d01a4dbfbade1c1f8c7c58291d078f92a28361f084375a1080c349b0ff21fd0d1b15a9b132101e7))
(k 6 10 0xb70b7253b030a132ed818750094850b7bb9856ca9ce876c0cdc2852a65db0307e4bf224a1a26c08ad9221a424103b9))
(br 132
(k 5 7 0xcd42199fe80adc1d896bee63246409a08093dc847918fc88f4b3b83)
(br 152
(k 7 10 0x17c5f3fd5b833db0e7b67fab70dbbf013d0300fc0b986f701295f00d5fe63f4293fd733f4517c39318fa8651d0cc0406e94ca3a18ccc05cf6c0c34b71c6043300c7d45f21947c6dcc330a516bf8f2fc1180c34cd8c635f010b)
(br 172
(k 7 11 0x128e41ee06b60e93cc209283e3a5f21618c2c0b1f1e82317c8587a53438dc19fc81906c9417e1dde6823a170201800e1ceeb47b720651ff3d31df8bf1ff438030f9393b832e40e819d811f26b502dee875f04947a8ee3849e7d51861f26ec0a0b1858081493607b70626c0cec018d83f377263b7)
(k 7 11 0x812f8915f1d8096e029531c67f30ee61a23c23376e061d81a1e8661b2265bf0183003724e0978eb173046e610887a7625a9f8807c91b9a0504742fabecca866185f5f161cfcc7f80dbf0ca663fd036ff3c4470dbd140e4afcfcb7c810f385f21cbb11a6922113530921d10d88422603e47426698744919c741cf010b)))))
(br 106
(k 6 10 0x13809427200139a1831b0a9d43fd1d4648093dc814bf8523a738d03fdb98d0132447ce8f98dc447e88b76e070b736d53925832d)
(k 8 13 0x59065c8de198083a1523c8fcf01750d0b4301f060076d060608f8375011145644f40109403e4961febea509fa8085801004cd42162a5c806a59bc548f34cd12153568085ba80113dc9e819a84040c7301821230b21f97343330041cca4074c3f342718b2523e1a3ad7e47591c083e1f948b99220308642ea2a5087dc1049eb7f9b22054134133105d484042cdc070bd52206f24220127b92d5f)))
(br 120
(br 106
(br 142
(k 8 13 0x6d9995c1b6966637d6cb774922b45419bf9a5b29c808b10d7444b22dced44db9bc82396ccae7176e3f873d13ca586989b63d0b773db1e8874425d88d4211e843b796086763ede40d47e6961aea031a3a82a11c355c2139ba808eade0762d361bd7f492722fe94de198e5fc34c4fcbf084540f03d7c6f254ea1e663a0cd041feccd25cc24a08782a04ccd04417521010b0be7301116e76e1f8690082662323f733927)
(k 7 14 0x3a88d208b635250f1c44e7a01dcc3906ae76e4e1483f23fdcc8f28f651f50998d6ab98496d83a0a396dc409b7f4ff5fd32ed87e42f8d4ffa694916cfe354c86a5f50d4fe1f7950fdb3440fef103dffc7e41c33132ca4cd0ed924e41d03dba4797d976c3f216b4a7e214aff6a3a92ff64a5a620b6bfa62108422a3116c07cf69986301477d750b))
(k 7 11 0xd0426e16035318d0d511445157084209986b1be85a1e5cc4e0b511f90430b0ea721f404170aa2420426e160f6154434408941b944cc376c3f36e1681691d1a086e2048c7fb49511d04e920b25019809b8581607880a890b1af8144e42c840b02d44341f86db80d5157bf))
(br 110
(br 125
(k 7 11 0x18849791e8922602060d0463a0a2029206be01b8fa81b99021cccc9644043503d6cdb1fcd47b1e1ee1043a1e8f0febb1d490b024bab9858fa3d01d0b1b6fe0666e66e1af61282de9858781fe87bd944054947311c94c4a20e5bb6105ec7b3f90712dd10b5d41c7b0d493b)
(k 8 12 0x428266104cc2a06fa6e0fe81fd699881602921ce42490b7d00cf6fc198085e9980be9d81f485fc5f6060137f031ce851301210b2ec915fd084fdc940860efc1c716fa065f616401dec39d92828196fe0c5f60224854db0a874bec0c3f92fc1080b4c32669216ea22cfc39cc5be7f330fa8009fd94cf6c6dd680f747fed99be8183f8099800c8dfdc26600f6eb5cc398e8190658f313413301210b377b))
(k 7 10 0xb0b60c1a0340313a48fe81ba6be0582d498302c43b98db032fb05ba8036db98f4dc35ecdb03a067a20ce41d082028b5b0b0e4f43c030542d060352449390e617b6f60fa73da17da39eba803c5e489c71832d3b)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x22800300000000800000000000000000000000, 0x40008808880088000000000000000000000000) :=
  (br 171
(br 106
(br 132
(k 6 10 0x1c40133054717d27cadc1b08152500a56157102b4b0a9287ee2b61740402b28f69f224504a4957c25456d1bc3302a52b64a0a8cc7b369ad6dc425451f3)
(br 142
(k 6 9 0x7ede0291f5a53296cc5c47cc0f98584910b89580f98580ed4388f995f2f442b909c8ca4910c3f3495f907f5965218213f349ed0ff022c998827d1f1dd75b3)
(k 8 14 0x160133016b202d652400aca0776cc2c869b46d05306dff160689707862ce1cb3358103172c20fd985f65f85ba80da2ae8052ba85b4911f3250b742298f9858aa18c30d01a8a0cbdab24a3e63884afe12b296cbe07ee0c5ac59281834092de21b5925416d16ec21e15833710197d8525fa788de2be0a5040c2dd42985bd1dd1add8e10b08a16bee5617dfb4ed1f715da8abd80fcc84043e00602c222dc5b5ec0300c0f5b71a1831b4bec7b00671051f3453d)))
(br 134
(k 7 11 0xb68d5a3d61114034ad1574750b1d40886ab81a7af805bab0df807ec3c043d15d3d1457104e6021996e3e570f515d00f91b1a883e9e0fbded7635bba858ae0055d4407ee158c0108ed47d0f901cd55d3c0ecc325fc7e62168fd141b68c0e36878a78185193c86e63e17e92a243810b1f3)
(br 148
(br 114
(k 7 10 0x966f821f0a425912d5f0d703372ed3c030b4a42d11b7b82d290e446defdafe13cfe62d605afd838da9882c71732b1f302d98c7968dc4b2d454621ac89281c958ff4368f31710a3230f9126ec478a7d8378b9959f8aec5407c8839fe0fd8369f646e66e1616f5c07cddad45407cdd83567f91835ed1f71fb07f73bb18a9e20f935a537037b)
(k 7 10 0x1a6e3d2b85bbd9e83e16016f62a370d610ae3068c92f67a02862bebf0b062be6090c0ae0afbd8be04fd6f1c1037b3d015032ec2deefc353c01881d707c85a795c731cd6c1f1c5cc14018fd3c6e1a159ec6e0860a3e0f94f0ba30b40d308018e6b2cade216eec7bddb813f596e60a563f1940a1859492e6e26981a497b033d1f3))
(br 92
(br 154
(k 7 10 0x1f2b65f35c3e8b0343febbe1015765f29230340046419d4d2ee8cd0ded4fbf03fda17c46f6da055d4d63daf8237b0d610de1a0175c847511e3ede0f9642a0ae6015651fa08db48402c3b062c3e47ce8c2fbd984189d566cedc2d87d5ec379f98156b655fad)
(k 7 12 0x309f9740beaebf4f03f63d2961052beda4202368fcbec0086248f0aeabab40f83fc21a3f378f9a880539bf83e7c6069440456a8807cd7e74c6d234fb5a8fcc6414435cc0d31a57537017d2d5d3e442fabab60c1f905a16c8deca57db41ccd80f95b2f8681f913783686af94d1814c8a58da9115571f325))
(br 176
(k 8 12 0x12ab8be5fbad0ca2918a2daa9e162fcb35fc5b547f1f87f2101574f511cc3f0f475a94f92ba882c2ba78b4947ccad30871830ca3f60fdb88fd44ad195437e169e0fd44608fce8c2c7cd643dc182c528fce0c00aba880b1fb7b4f0a52928b889e4a205829eb70b1f39b0b35fb2fc187ea20ea71194057ee0d8429035447cc094357d661f35705b6b0b4a2bfa05895947cedc0fa8587a0b5fb04b060b5fadd1)
(br 183
(br 78
(k 7 10 0x2883694734fbe3208fcc1edbc46ea7edf985fb4fded4f09fa9ea2289b808618300f982d2bf8a3c66e7e1dadf2c6319b43e66e51032ba86b18bfa31f303ea2fd91b296db5ec314287ec3a87c9f980d65bb1c60f1f535f040f5fb0b6f675014fd4f0b)
(k 7 11 0x60c16058235f7509fa16f6da1f982fdb6bd858f98a20b03f3a30b1f30169fa058fdbda784fd12d940a9e08f14b3f327ea7a88da6e18904913f37520c51373f1b4610f981d57ee8c8db4dc092eb66c6a22b5841b91b6bd83db6be80f4fd0c646bf0f95dd788755fbd54f0bdf))
(k 8 14 0x1a48348f3d016bf466106b23125bc4bf61fc2c4a1af6c61e8253f55baf8528185f0f7a347805251fc2c35bc44951f68160169f6de3462fd87e63c8c250580e15031b7b6d18c7a0ae5f6061d58c2d3ca3660c47a23c14b5c438828da5a4a3e601a3f6ae5a87ecf4570e2a27abf61e82c3d5f0063ee41d28060bb57b6113c2d494b57c129044f1fba50ea0617dfdc8c3ee03f60a4a03a5b57b6d07a2dd945b6d2d71054b52d0051fba3274ca15574f251f39b)))))))
(br 179
(br 166
(br 117
(k 7 11 0xc41f227ef07ea4e3faf98086d7bc3049bf3df6838ba1503c7b7f01650f67e108a86d5a92854575ad984a095fe6d47f93f1fe455ee6ca41e97d8075701e2be1fabd9e802124c566fd442bb44b2bf06de0572ff010696d7e4008961b4646188f983f0bfdfe43fa54907dc152ff0047ec3fa5a37b0c485a30447d0157b3b9)
(br 142
(k 5 9 0x2d4c4ec206f44b8b310d6c5068df27f10fedf27f5d149130157b3)
(br 152
(k 6 9 0x3fbd84a12b1d98eac2328f984a1f306cfe257b6d0013d6101abf25fd2d4df3dac68e00d751512b080d730a81a4f359632907b0d1f307cc54b501af63e66d3145)
(k 7 14 0x761ff241f231a38a9490f886d6ffed3b326e5742fb151b444318622e8f89dd983b0b53b311f142d987bc8262fb1b444250924a3e604cfc5a803a0dacd9481a764a03c446e5b41412805843c253082dd17b47dc0fba2898bfdb414ee4bfe8c131b002b689af985f22ff0441a2772422af601e153ba1059899088ba82a632fb0442905270da1f315453d))))
(br 160
(br 142
(k 4 7 0x1f317fb27d18ec17d988443b01b3)
(br 134
(k 6 9 0x1b4de210c9191f968da03dac16afd7dca85a6d651132c753f34880b082badc7cc93d1101b3db7310f43d1f50f4ec239101b3)
(k 7 11 0x9db7790ac05ed17b6e3e7b66108015f30f6751c61808b4ec32e756a371e8e6594fb331630f4457b13a7a761f83997a8c84c057c21d1825a50334a46f606c32e60e63202421492af82545904ba3ea20af9d82822b9af8f64a0282cab46d7cb4ecc5b416ce83f2d1fedd5cc4f1687a2db73fd9884a08c94b42522866bec31e904a622613c5a1de5988a3a53f73051f3)))
(br 156
(k 7 11 0x1683e60f9a78761f32d3100a3e615c7ce945b0a85f6d264b63e65a765a85403e43ee63e65a8a7e204f0d7b5f30455f6d4b045911d922beda5a13cbfc4fa502a5feb5a303b17996898a5057b27a48f99f8bf60ecb46f4f91010b579b30ec2d4eeccc58c2d830f)
(br 165
(k 7 12 0x6e1b66c01493b0f61f30aa296e6e288a2be5fb124ec068dcc5124413d26fc7706b9288091451197c6f60197b10e3dd78c30bd87cca69436d18a5051f37f370d02fa7c897ec04124b47cd14518a50d491f3516f)
(br 159
(k 7 11 0x3fb25bc035fc1e625f601ecc264fe1a3e60355c0d3bb331510341fd3e70c134906c182d3ac881fbb30fb913c3a9d803e695d4ec11bab19989e08cfcdd55ecd440407ccacf45a07ccf45a620f45)
(k 8 13 0x235f4f570cc4608d3d7c765a04d5d5a082268eb3630caa60cd7ea5a2fc7ed2c5f3db28c97e4b0be0f421ad5d95bd3d445114451a543034a217db50c189058d1c4c289083464dc510653b3f317c1a3292208b2f7ac78b3910ed95bfc1d879cccbde260355d5a0df2bf2263b63510101a621476c31ef03e6a28fc21882886b981a6286010a7cc8808c58c3e68e261ccc451b981a422a5202afe990d193775))))))
(br 187
(br 159
(br 91
(k 5 7 0xf43d0921ea2af6604e3e7a2d610313b2d6d)
(br 51
(k 7 11 0xe65114566659fd4cb1f9afb9d9c8388f9d98da13c4fd730f71f3a328c4a13c7cecd8ca903f1472760a0db46bf6569d97d81ea2b7851c90ec1dafaa79c38bea732f9045898f9a29e988682d6107a71511f37fb)
(k 7 13 0x2fdbfd8ff353ba18c343d61230ad65529985a8a309b43d6323aff39c4705a752c9dd4871757fba50fcd76738fcdd5bc46f1508de2eaa607cc941f30d854903e6239157ec7c5525304fd4f3683697987b8f9828da5f607cdbc1f3310d172c2388f9bfd91d196e708b731b95104eea3f8342950d46dccc18a893c7cf74570a2ea1e203dc27873453d0f79ff1f3050a262750d23b3)))
(br 164
(k 7 12 0x166b60ff4465975731448e220dc4e8f996a08267853b225ab64a04a92a31f30f43dd14ed981f36f02366592dc52767e6ea5b2cce61681bfe941bd17f97ff3d1b5e6743b1b48ed504c42753ed0413c57e5cc18b2a081eb08d89f683c27601f30fb6d1b98316d2747cd05141e82d8405d1a789e1f1f36f15)
(br 160
(k 7 10 0xd898143b30ba8fc49d279443e6de2093a0b2d414fc49459a88756116e3f67722208b6b6606e54450504f459902d1805e713cfcc4f996f073b7dfabf893f40f85b31903c9d732ccb323b54131)
(k 7 12 0x6316c62410b006d6ced84b60c6d05ab2f6d18f98da1f3a510c5b7b168bf34a760491f37b1ec7d4168f9aff97c86c0f9bdafdb780d8aa183e66d7b0731cd7fcbe47ccb514fc47328814868880f99f986989b86187146f65227ab57ec56b79f984fda313f45fb99a51bcfcc644c8694a9227ed181d86b26643b733f3310b75))))
(br 211
(br 91
(k 6 10 0x2883d28e885d5157b304e820306f9412d87b865ec218084a453f10c9b8689eced045b252d6d2e4833d03306f607b0f70ca0809b85d832d61)
(k 8 12 0x2a2032a20d6161a86eb6e084e42e9caf832f6085457eeb410a88eabf00c6e01ae5d5ec340c5d43aaca39b8230151b3630bade0308cf61908d74c41e8430d516f0109e9cce8275f71900d3d5f90f67a92260a7e0841a09cf5bcfc399380d742ea48925f900d766402cbd5ac3f27e6058c98ba8f981c98d5a3e2bf20ba06beed02c81e88bfcfd76197b490fcea3d8f6e732b78f61387b0f765af91ed25cc668c15c049c1ac3dd64aea375b34f))
(br 91
(k 7 12 0x42a1a33a30acc4c1b4638636d69c85ba2df2bf20a2dee21a226f62d251ec0d4d6c51184dc05b082d8305b6908c218b6938c80c90a881fd11455ecc0cbd8dc0c938f7065a1ec9416808f64a7183065197b0b018ab080657c04b65a2457c0601ad842325d156d7f5)
(k 7 11 0x4ca4a8c7c41cc5fd7f94908657318081f7b711b3130220887c8fb9f9ba84ba309ecc1d5ccdf46b38fb2cca31d6ce3dd7f4640d3b401835d5fe57e4631bcea3e6006bf3e2ed0fded3d243ab1808a1ad62a7e14816deea3e607f724f90c8f88ebda9f46004131175b32ff))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0xa0000300010012000000000000000000000000, 0x402042002002080000000000000000000000000000) :=
  (br 162
(br 135
(k 8 13 0x3224b4c3dc7f10dff3788c80e991e003321fade2f34e37889f61e601def590aa7d95837858057fc49ef0075e9c2487b821a48082b27e70ff1980de7056861ee1fa026c61ee31b2f544f90af9d9733426a4610c31b78ff524630d0fd1701ee3fe07ba78f23fa0067e41ffd53923c23ce5c3dd668c6c0f5e47f43d0f62c331063d64dc198915ff1bf7bd3d44c914f90e16f59afd033af3039bd66e4791e62c7a0dfce4ff24d79ac97fb18633311c340369456e41657fcbf407ff9e21ee26790d124f259332ff8385)
(br 155
(k 7 11 0x1e4f42207985d8c0f987b82b95e58638b9d8d6923c0443fcbd46f17eac8af1e0e0b2369e3e601c4e92198b8d6f2c65a0d79f535591e4f48f1e9965a03eaf27a3fe22691bf4b2330b866591ebcb1dc80ee9004bd411044bd45901c6ccebfe5fa03fef27a3cdcb084880b18efe3b93383)
(br 165
(k 8 13 0xf72699cd70c71746f206667269e63456bfe3388f07f6bd5822cc3e3bcd18a334e389fc2e71a7675c8c126d3b22cc38726cb49eeb8b820e2c57ce0b3166615e0cc6925a198ac3a01b07c6111f71ec7faff81a2d20ca206a1c06ac87999803cd66e45ac606c1a4e788b93301fa8b591e8ae92c6370498b3306c1affb7c8d3ae23cb4f21bac86b7923d721e25901fdb90ce38b34b5ea3ea3c9640f34987a385)
(br 185
(br 138
(k 6 10 0x1d331c63a2c8b6359c0f41ea3d7e8be773ba5619c6bc8594937e859513c868f2591648e5fe06d699c281be67d6bf40db97917)
(k 7 13 0x2a6e1b9646c1a898ccb22e0dd640fd2f99a435eeb1868696f10ac6335a13d790cf1a0a8b86e633306a7a2b16435153703359850bb18995a1be082ff35152c8380df27ea6bc60f632349939f24d46b6b8266b8e2207a5ea6a6e0d43e26f106c35a1df50be66a27ce56f3263c8931e5a63444c6a2144d48b284ac03f5e63c45a4576a92446879a1c6b37447426af217632d))
(br 125
(k 8 12 0x31b74d5e44f1b0369e371643579639f51e48d1bdf95681b124666af37223e340b53e3d34b903ff261fea880d63b9350ac18dfc4fd4e70fd35237903c8c99b485a37dcb18de148b165b2b9373481aac96a78de480c958d90a0c88c1ee379e22687f8b98506f7236660c7df8e42922413aaffbbcac1ad8ee4d5e49c498c85a7506c65af8e3c88c168cc28323656318f41fe18e441c8ff6ba8c681ee430ca140931e461ff3f51c70e1ff19793511)
(k 7 12 0x378d0ff06f1a2e5ad2a37357906c67003de35170ff4fb0f23199c680ff9658de524868e4687f32e4a27eafea365c83487631705a325c9450a6c8b59c0ff87990a3fa0cb4bc9a89751091df0bf41f2d77febfe03e67471bccb89e733de3381ff0f323da5e4d428f3851d3d9d78d4f900ffe3879bc8dfa91288a332de207fc6a07fd7f4ade77420a346c87f944d59c1f792335614ef6b8519d35174711))))))
(br 154
(br 168
(br 110
(k 7 12 0x24a38934e6a81f236d8467bf29f209fe3fec203d7fcccbe45c24a389233170d024898c992db33c3fd3dc8c51918820f777922c17e8773be3e44f841e5fe1bd3dcbe77e14cf33ccc3fe1bc3e4105244d3dd3e44e1dddecf1309f627c20f2ff07749214ee662633cce9cffd6f2f9d31c69f73f90f887f63fa4299837105de5ff130fd491759)
(k 7 13 0xd034db03ac82353bc81a2e1fe23d63c7fc0d38d64d32681a06cfb8b87f91e3fe9f60bd63c47ac8b47cc1b2a2887cc1a7ea9e1622e82190de0f0fd44d646ba483c419edf65fe260f59194f702ff0bfcbf51e1f31959a712a1e21187fd2ab2b6ee13dc4c4f7193736c8729c1c25a3d4be65ea0921fa0e5fa6602a5fb4e7f6b22141725a4d0c2f587590d83))
(k 7 10 0xfd44434f74f3b80cd66e47fc514f2e4deb4138a8691713dc6471b1dc9f819e31d0d07cd1e1f87654190b86bf192e3e9d3c0f772d176a72ec6634a710b4e2aea2c885430b8985a32a71d014170b3160d8501bc71febfe067167186c2b7c8b985a33f83))
(br 178
(br 168
(k 7 11 0x1b8f986db09df1e7ac66c817631fc9fd8686e06f7c4b97c8b81b6f03fe5f22e9ea07fc5d5aeeb60b9f98c06e788a88c6338930ad6348db3d61086d61a068c666068c72ac39e2318ce24c2b5affb7c86f55b1869f5c63a383)
(k 8 13 0x18466ecea318ccc27e1fb5cbb12646853f2d510170d0f43fe5607df1d0a170b6e48505da434449e7e8a0a22628ec99f7222051c58cddc1851191e6e44634dc3673c340d23fde1a037b39ea222e21feae4d963569b6950db1ddac647ede3e637b8cc1724edb1968d93f172663bb597fc633bf78c677cf150d07b720be44c60b7b8152f51f50791f5b96b1c47fbc8f0789823ea479fc8d9711fcf0d1127))
(br 182
(k 7 10 0xde7a1edc9ae2549cb4022ee4e8a1a0e2dea2237511f077591c47d441c010349c8b7e2066ec17ad19f82222e8cfcdc3f17a87fc6044bd40897ab8dbf4bf42197a868d61102fc670c69f8176fd0bf5130fd03fe1c6b072f54f73fb0183)
(br 194
(k 8 12 0x9c5fe4789cf40f5a43363272d1f50fc5a1bf5dc403fc3c46f3ddb1151034f7915c47c34459f9c65cc680becaf99f88835d856dd42d37c84299dcd19f878c61fa82c89af9835fc0be57cc1e2c97d4be6fec7dead60783f130347fb217ed3f1d7e816c3d847f67a2c886d61adea1e4e317fd3e45ff2f917630694e5b16e3fdae0fff79e81924af88bf42daf991eafedfa2785c430ff330b74a490d592f50183)
(k 8 12 0x2e444113f1afc2318db03b7eabf4deab22bf58c09b5c3f56785fc6baca3f43bd396ca757eb1807a72dacb7e94653eb8faf18850654e9277bc8134f917c8bb19ded73d07f13ef0fcb60d979f38131920a48d7133fb592f501001fdb114f32d076f114076f3f01f741117783e0ee200d175b31df882e11044fc0dec93e40dece0adc18083f9f8b9e78d371b35a0735cd9111f711bf5a3b8dd657e2038d601d6d65fc078889fd86b5b338301c951))))))

set_option maxHeartbeats 0 in
theorem closed7 : ClosedState 279 (0x122000308000000000000000000000000000000, 0x40400004000040000000000000000000000000) :=
  (br 114
(k 7 12 0x15a10c7c1ceb22978862188c8428e1dc4a628609414060fcee0da6c863a0a3e1284bc21286b4597aa6ddc4c32620ede604afa0a1f7ac0c3f19484eb31514747c0e8c8496b89bac8a02fac8b2e19790ee1f94705ef1e03456f3311d626c546484311fd1e20f91891d36320566c00dac3c4157d69eb772709)
(br 110
(br 120
(k 5 7 0x3a1e1663020f362063c988380600c1f0b213300d2427b309)
(br 99
(k 7 10 0x31a1d4fb3c83aaa247740aee8f89c8403091331d250234fbe504e5d9699ee9084850819422d910843dc040046484a54289c0c3c42100310b9878a048cf2177e10a1462042066631256f3)
(k 7 13 0xc407aea922124216b097e0fe147902c17bb583c5b5cc6cc2505807256f309c2531b3292fcde632b20c43087b8a80bd73e9fcb825095f9248a1bf05424846b98d9815215984ebf6078542cb331e103ec22100e4ade6128078be9990848628101edc3e9aaad9948020f5488fa05407540064466497909211947)))
(br 154
(br 98
(k 7 11 0x2f1eb1d0eb053f0032f1eb1d0422a19010025202f675a6f3c533b115a5fb99f815210c80a58b11bcddc1789bcf1484fc1c9bcf14747c0edbafc0873c2907415afac24b4076cedd5a076dcb32f1390bc5e417abb87429036f331)
(k 7 11 0x22988b604812f10b58407880b79816908a964188e8428e321589642132fc645eb4049bcc6f3313f0ad258149c5411cbf6b46b478482073c27143c6f3053f210560f3f0c571b116852210c938ab08de6309bce946f319004b891c0984de68a204bc46f814630e6909eb1d1f))
(k 7 11 0x178928bdc3c809a87449d98eb7d5fd683c8422ad7d65e222c2e29256f30016f31300386008b9bcca4cec43f06f33525290c509004bc5f57fd617884ade70a0fc4c0129334b0755a2f101ed697178bc89705e3926a260d62c250fdac94b7998897b71095a02a9a4fd60a908483217004b5c687f191f8549c440c833364e45317701e8d11216f30f5))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, false), (136, false), (142, false), (106, true), (97, false), (137, false), (122, false), (132, false), (102, false)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300000400000000000000000000000000, 0x2042433016490052000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, false), (160, false), (165, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x2000a0000300400000000000000000000000000000, 0x1284200a033094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, true), (102, false), (122, false), (142, false), (152, false), (132, false), (157, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22000308000000000000000000000000000000, 0x2140401004000040000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, true), (102, false), (122, false), (142, true), (106, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22400308000000000000000000000000000000, 0x40000004000440000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22800300000008000000000000000000000000, 0x40008808880080000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22800300000000800000000000000000000000, 0x40008808880088000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, true), (97, true), (166, false), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000300010012000000000000000000000000, 0x402042002002080000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, true), (102, false), (122, false), (142, false), (152, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x122000308000000000000000000000000000000, 0x40400004000040000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed7)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2.result

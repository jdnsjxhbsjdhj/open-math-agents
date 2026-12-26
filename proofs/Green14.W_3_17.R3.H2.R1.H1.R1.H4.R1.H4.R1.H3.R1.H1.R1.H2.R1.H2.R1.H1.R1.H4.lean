import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 20555 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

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
def choices : Nat := 0x10388811f01600bb213088202202fd093fc18070d3f81b0001ba20cf3088981e131c039eb070ebb9c415783de2a207d879daf616bd1cd0579064281b120c9aeea11b6d8ce4709ddde76383459ace1109dc6dd7886062fa163ac50e91839c52710f8cdb8b84ea145625691e516216a379b44358380903a43355be5a4d8f07cd83a8b9ca34152f49e5e68115acbb4913888cb4fad5886617b3178c5329b56c4c2b2bc8c392097110d91b9d146352a125529c650f5a661642e46cb13eb04f67239ae8f04b5fb016e6023b247e4267b1d34623d14cd43b31934aaa42894984692ea5d424a5696cc8ab201b922be37b0d4eae2cac968a02817cb0b35315d1ea5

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
theorem closed0 : ClosedState 279 (0x200000030080140000000000000000000000000000000, 0x40249709e00000000000000000000000000000000) :=
  (br 97
(br 111
(br 173
(br 165
(k 7 12 0x3806be6fe0ecbb5308f6b181ee2ed4c0ff336a73e79e01cfc7dfac156589b15194853f43bc840e7e3b1df36a79e00c1c1ea00eec1ff3c0c1cfc7df6c740ab285f7ad4d94eec32838530bf493feee64bf501fada9e66f75c10dfa1e210dbc682568845db7fa88253c0f0e815ad10f58ea1fc1c84d5bc128a81d1501c843f404dd8c9d203ff05767f0f6d9b83)
(k 7 13 0x96f0e8530ae582aea821490c1a01e21f5a65a1db6839b6f0a4860d0d43504a18521a4a1fd9cd5eb13f47595ea9a8122892b76a303d1e1e22eea6b4566b06de42419ac29ca9299e6f35a0dfc3fe7825e1eb091d0701b5a2101d042ffacc123a0129e642869e2b704568dfeed21bb6717f4bb0e377b212a1fa424e2b83356f11))
(br 166
(br 89
(k 6 10 0x86068d41227a6c0475da01e56b7808e89e66f430045880824012fb1d1bd0c7c70421b3817e64050f04531bf5c155fb1d0313c060d07bca1eb149c9b0b255b)
(br 47
(br 195
(k 8 13 0x2c42aef13e640926d5cfc53cc09290cd62571a89e120a4d93c092919c660977a48099b298adbd6fac6f012ef9b0253e6495255aaae01004254901336536f5bebc11fc0a568a8d62992948fe8cf2133cac1e808013935dbc1deb92c485415e597ee1597fcaf7f593a0b1fe44009fc3c7ec5315afb807ee7809e84e809f87a3295caf7ed87103f5cbf6021e8ff4d78903e40595ef259903)
(k 8 12 0x66c00f68523fa42128ef04a48689b0840f14e454ce81a9d8f04c01cdbf85b784f573af04041c9084a229ccd93d7cd6c1fd6080c1a2289d09c50a64200c27641fd14dec4e5f61e7201206ae4d93c6d448dafe078203320947f406148688f1590857da036f03db10341809a833c0cbe60080643d762120487f4658981b386f00647ac3fa274de252113c4c1d9e93c040d5c33d7dc7e2060733626113ff00612056c407ac9b0186d038f303b03016599c143))
(br 61
(k 7 9 0x843410818082d6c8684ea2b78a614e3dbc2d2981869fcad80d0049c7b9e247b46f5a0681bda378dfdab6048575f741a49b8b10d3781909a89e01908033502fff59a81909e94aa6378aec1019b43)
(br 229
(br 110
(k 7 11 0x123461a2541ab68a728095ba99f05ba94504fd27a8781cfa393e48968062d4f53b4bd40753ccce8ab64e13e1ea90143fa031bec8670f2fb0028aa95b990ae766a20d6c07849b82a3fa03c05a95f7031d49)
(br 82
(k 7 12 0x7f4c8a5b135024137f1d0ae76677f11ac6b1ac767c114305f032d89844347f00c24046b1ac6b1d9f0be22863bc4c221a00c2404fcc4113c44571fc74067d43f40f00c354a6b0dc06029fa012060f0d52803090490b370f019d)
(k 7 12 0x4f4da798150c0497f87ec530d0052bde3a1142b0bd703a027e008e24306b7d65281aa57fd034d411524e4059073a7f2de568fc356fb4350a2dee1fe289080bb1146925f3f1288783a03d25bc9e126e1094c0502a3a0a9a87d68fe8127f03456264d8842fc7fbfd82b9fc8eebb7814484fd5c7fb084569b3f1d0103)))
(k 7 10 0x182d635a186b490ad7e9417c3fb4609f818090660a189fa6a608eb78711aa66fe4032b0754d5a1a15812d62fd28c12da297c045f433b40517c3c7f41d0081869e8cb650ec42fe20681e9910938019953bb0bfe0d1bc03828a2281a7a0e87a4a7e80250c0c7403010b14f3eda59125)))))
(br 110
(br 229
(k 8 14 0x3a98c05150a00a1fd0190ca8367c00c8536720d02b36530248404054066ca6009718389254cc6f11106ca0901213f95b0759f0f01b57520699c528a0ce8405ef1d46e0389d909f03573397d83fa00912420619c125fa008467c7b56e640901406c615607c63587f5ec2d83fb6e9e61981938dee2ae08904de036743012e90f7054210a812a653121eae43a86b2a08418a9e8ac15211117cc754f3043d663092ed1206023a0ec4c1c6c4767a00cd8a96a330130f52711ab35)
(br 89
(k 7 12 0x82298c6449fa9e8080bbb04e429b91130e9450a6960f1c5084a7460e8025fae300c9e127bca004bc5322d4d94c2c20c04bc4955c99a163368d3e2980c88e8306bdc3d44f36bb717aa18786a48882290633f1b5495ff1d0b69e6866f13c8229cd8c13f52fd8b62f120c18a809387e8078a6f144117e825c67bca145144f3d13f149c0f1009530f10052e443c60892c63e2030a7c64f91a9cf)
(br 47
(br 180
(k 5 9 0x1e9dc589e15110861ab7c9e8ac48848126a426617efb41c4761fae90f7bd7ed5c15c101)
(k 8 10 0x411d0ac7a9911ab01e221047401d8809e81ed880cd8a812331c72a8217880a98120254c3d4ab8c481e0fc89f34432567cf4cc0f73d89ed60ad8808094f0a889083d1d208561e93c841544a9809d83e263112e332879cb52060020de5a90323a0119d9427668487c8813d7fc9f3408b893ea404484ef7f13f309c21e50fd0749b01924058cf56c0f72091207e424cc8422388ec895301c5cf))
(k 7 10 0x14d160aa087a2b0248444049085404228061a02762c412222ed7ec044c0350ea4450ac37144529524490d3d001c145002060991182091d490fcf0de131103c152709f067a048989e271e9d80818362bf61fa03361da980d45137520f00c0135e0bf887a9b3f94301ee1ec1809788021135cf85))))
(br 180
(k 7 10 0x362c3f3110da9e03010542d86948860fed29986d4f03c424f3f3110b6120840d5c076c0a4362c35cf90ccc1d6099c434f11007da17ec0d5c056273d4db82036e4d8b6036c4d4a4c13a5bc52af8adbb0f4f111620913c3f035721304450d43f3ceb4048797ee6c06149b3798e0f5291acde66079bc059fb9ed3c44750e95b0feda5e3da122d87a9b43c10117)
(k 7 14 0x208820d71c543c3536a78cd10916121ee10c481808de12acf4a823180c27d189e7f4a8c609e5212709e3e2728182a42993d03d492edad1dac63583d3e609c1530100601a18a601853650f40e7c75c530f51b60c3c042213fc3c4e50880642a2de00822891d1bd0c532f16bcf17)))))
(br 105
(br 145
(k 7 13 0x268de3604a1e0e0a1bc6e0c11431b7950306c069a003bd97cc0d6c652f195112b615c0cc5c434111ac1c14fc0d00f70302596c46c050481b250f0371a0d8aca816cc6543171b1127040c1c2c4ffd8c36225a0afa35603654710e81bf80a04dfe6e4d61217883dc6b3284a9867ad6843a12024c404adf5868957fa5009051d038929)
(br 110
(br 47
(k 7 11 0xf46a691a0a26c183890c48e227678e24238cd83887950210ff893284a994806298442b81f7a681e568889b0b28c3fbc9b236b67dc14cc0f01e364bfcc5957221c1f21e5c98bfeafb80482c490460d28394a03908d87f92a1a2e694cf63112d)
(k 8 11 0xc01ca892120a268a60629e563434a40327c14cc20968b614a68d80494a68524f101c24b40c8d01c225a2684d09eb03a9206525c8245310f59982812030d9f90669a0bd45ac6b600972334d21c049498d24b40c410120e5a1055c224854c24a45c81857314d33050e31227895e3446c4d6807b90ca8254c8d0191a17e8480d24b4376c125356c0a83007fd0839055cfe520429ea9a030bed220fc8a6622f14d0533c9))
(br 96
(k 6 8 0xf294b71b4d03dc0d8796d691a15818189da094a3e818396ca85228524155b142936e660952f514c6db8d81501036f)
(br 47
(k 7 12 0x3177a697213b587814884fa129a14dac3c0b07842632bd6298b45314ab8692a46878925a1fe54a4493046f4d4333a5084d127654d105675c444b8af9ad865389bc84a66bae6b4c44a94cc8d84c85a685b3a07893a6207972620a1b4c4b6540ae55941d016f03)
(k 7 10 0x2992a0652018068e03cdd720a6619534065c828a61a7e027ac530d0189fcbfb28d8b1077accc0e7e40a6866637ada683b43fe552437aba68280202ca9bc0ca114cfc376c4d0cd3d465378189a0ca9ae2488565349950ff0511a42530dc9)))))
(br 115
(br 87
(br 196
(k 7 10 0x2b704364a8eb230d112aea50dd681726d68862f10d2fd850326b1b1040e3b4859f4a118da788220748c1dad072fd5f0ae210bfdb5a0255c57db75918380e84f5846aea6599fc1d09892909444928bc10ea898d84a2f1123d4717685f54eac7a80bf57663d42f5183c7ac7e48487ad0735)
(br 222
(k 7 10 0x449485fa22424a403fc3f6421267d60a24330838da072fd8503eea61b839321d89295700efe15ca46642230465e20843fc5fcd61cf70c13aa7ab28dd1203b59f98d84a1b44ccc2249484e91f9898d851359fd59e5623476b48f1fb97ec8e420e1084a2f1f901dc409131135)
(k 7 14 0x1adb833eb1a8482f5303a246a1a034a46a1a8449285f3c462f299f53f50cd1206d7c0d87a9ae683507b8973c461e20388c1dc3d941707ec3e840f1894706c3dc068bb341b0f16edc95bc4891986a0fd619846221ab3c198707091ac3b890d4751a866118da7ab28763bb8c4b788335b01d94076b066b713d6fe2099041b9a8883511893f53f3)))
(br 99
(br 151
(k 6 10 0x10a5391a1e4a2ff90c0961c2fd54f51b21c214da181cf95a0a994ad072f16e14189b92a291a6a97883870bf561401f1a0faac2be0f891e012f0bf0f1a07c59c3a00b5d7c2b2f70317)
(k 8 15 0x8622654951414c3e55a274bd45f73e21fe179092acbebb700593c55a1d5b1acbedc1c1787b8da6b87171421eed5615f6713eb6608678b81f047ec299ff90d6edcd50a6163041e547c57e9408c2c33ad9f085230bd47c7042575023832f51492b0a5f6e06b23953a8f884603c3fd86342ff0c84f1956b03dc04bd7c6ca501e25f61710edf0408c1e54bf40753d41c74caa1c1ee9e2609ffaf89541184621ee6c2c5321d7e541d9c03b6843251941e5443013303))
(br 93
(k 8 11 0x1187f84642090a612627588a1fe090b136b4599476c3124e4a1413f59266924d4f5a51244dad2b60cce4c914ad4d290a6165ea118bc05ab54c4971610533e11a690692629ea3650a148519a4842095b01287f846120e335b0b0ae1d17bb3842661f20656806012f04e90b889a49ad1304954a89084dd1ad078500c0f4926b080f90320c5e92112921e7e60524e9a448150f0567d76c5e927ea0983fc4d090fe4e421fa016921e06292175a00ffe3150103e266c1127bb2535)
(br 69
(k 7 10 0xb71b234469b1622fd036f92dc0615cbf42d91c18687e94a83124230d2fdbb8502b4f117e81823e903a46e22b3f3047d20b8032fd23510063ae376be13fc4c3b54403cf8d15838bb832f3501e0d8d06a9ea03f4347e31a0d80e5fe5eca1fa81b3510ab61a1fa027adda0d8d4beee3c0d43634288381a4a2300d0923eb5b8929)
(k 6 10 0x3e22f50d4bdec049ca42a21a9784e145701918352f214035f230630a33084d497a411bac340efbc1c4b4a01c1d6091af8210733030764a1d842a20e6b8a07b8be92ad01fa0ff352561)))))
(br 109
(br 87
(br 95
(k 7 10 0x15d6c2f1a5225761516236ca5fa3a9242f13a8d82265090174a2fd1d5f013b11b0bc8995063f6c289894bcc44650e813da10e3fa3afa0e6a01c74eb11213da5e63b41c8d251acbe5416e27b423eb5729)
(k 7 10 0xb1130a176b09b0e0b4c435a949250526307582be92358315fb359283cc0705dac563bea4078d48fa621e4a933f74a2b8570929013d6578915c76968079a1fb57cbf58c44b11269407a486322ae0e461288c258905afa3196c5e22a22168769e28260a6417d3c45a1e74a0e0fca3fc1d11d5edcc1853377))
(br 99
(k 7 13 0x1e4b4a0a46c8c1b770ed2dbbb382336888be5b0163003db8fb84d941f9d80829b287b453646361fa867117d0ec04d401f6e7e851b0b73f1b771f13ff04a5bbbb38467d6308c75771b0f717dc03d5acf49f251d0dfa4a6307ad626929abe807b70364b36ee3187e9b17d37da291b2387)
(br 81
(k 7 11 0x7919dc004d41c2daec6cc107ff82b6010ce8349305067fe36c6469a06abfe562ffb5830ed8bd244f0ea10a7ea7a8d85ec6563181cc21e0216cfcc61633b6dddc60bb56c0e838fcc0e87ddb38c13ff1b6b6c14904fe55bed63235f)
(k 7 10 0x1184517a92dc89e096ecc7378a26f944db0bb80f525860cad7c07c6174401e7dba2bf8a1a1456c0d918794a07a48b63d07cf9287ea20d7663350121427a879e8a24925a50071b8316d9c8d34316146c97989276c202309581b31a961407a4b0b587e20520f06364185097e87f6b189e27958490b061d92f3530f67235f37))))
(br 125
(br 110
(k 7 10 0x42ec82ac218809232d3726c062086c060f7010ca439881832dbd281f236030f95471361695035a49eca80391858a91e90cac2a788a995239120dd7dcc6122258e552431a488c03c38b6936e625a26d5d2a093305)
(br 114
(k 7 12 0x4dc11b19f80d98d7c430e869f89fb72fa3e8821448d8316d114632a3259ca16508c64670759609eb08cffe24fc0b19db4126e0e07e0e4e034fcf4040c0b46d3d130c657ed231101fa7a10899987a049b8c227a8798c8230b1fcf6246d08c3fdd64a9086f5952d650705)
(k 7 11 0x1c47a21ea0832878023283819f833c93d9842e358a2ca0e0a0280f12b610060f1af454c29ec82b031843f8c3c400e749c5a2243d4cc41c0de098da22241c0c8d1e54050220a2e0d80a7d11234ff)))
(k 5 7 0x7a19eb593fce97100e2180d4a67723bca5030709e0343333525))))))
(br 92
(br 105
(br 166
(br 111
(k 8 13 0x84a51097cd6c86218e81381cf8ab7781c8803990259e3a92ba0866f09711de039900c75276c1597cd6c06c58e90c37cf81d039100b37990fc53bb0c8ea4ae84502cc9ffc1fc028aaa14c855c0fcd8aac388fcbf8e818341084f640521cc8966f218fc84edbd8510b25853a307602130b5b0a7462d2ec3228a285982034b1d0069604caa4b8e81aca18b8574a9cc43091d0246f71211141f22b1fcc2c7143010fe875908bde967789cefbb02c436f577113b7)
(br 115
(k 7 12 0x2eab88d33a500164ed99818020087d8baae099940301d702f5b78d7d0118fb806429e25ea320fe861c3d18fca3405879a98ba467f262042325ea528020666866083705090849f5d16e437d33031d0a2f63100694951b2dcba0076c017d330361)
(k 8 11 0x2a77948b73f16e88d1131b16f9e10decac10cc5f4b4248e9a35646060079d98945940f3fc4858ac6f50c34289530b78da5194523632954148943861a31f703312d950b66f5188687f0b01b220266462065a7e6009970d4b3942c00c373413a2f60521ba20a47e1a9607e6623b7f0985e180dd11fcc29468ca8955133da46fe175fcc6226162187f3f05828352c164faee037f00d76108cca8aa019f5771219092db771)))
(br 145
(k 7 9 0x91ccb355a789fc379084c480cb2854341512a5b4a588124ff5b064c436262c389bc4c6f192545437848c6169bc7de554c6c378d86f190a818425303dd8c6f1b8306c388842a065eeba1a21ae2037749b0f74ff3f01)
(k 8 12 0x33d1005bc0120a42661ee06087fd299808a8641f3bc6ca50f8de3600dbfcfe09298906c7e018f8088d21abe48d21ee90af4cc4c2e8497a04d7ccc4090fc8ff7a3a25694061f998903a13898f82b4a012b63fcf160731f931db296f41f433302a831fb18de33a506617baeb78199e3b009551d0fced8159b8b136961fd8583f2374b9168adf321543c069b0b25eade863e022e008532d950cca6730cc242e8c821190a87f8153355016f61)))
(br 111
(br 89
(k 7 12 0x52a7f8534901a6d2c0b0f41fb0b470831f90fdd40c81ed8fd891db14c093bbb0ccba58783a032643f24e638c8b2dd0971d039100c652d0c0406a762a0acdc58531514c51159b01e70e9354ad488ae500cd52a4e57d859d24a8120f322f29382d440780f19e5010abef1dcb83ecd4e50b4b6f)
(br 166
(k 7 12 0x3fa03ec4dc389692c592582a5ee1f625ab8712d06eaa2d4bbb13304db370f4962656032ca9b0f40cac0240d2c428592c3c9b1449606567e278ae7fe0a93c16f229f73369e612eec4eaa07d8549e4b0343010026dc754c3415edd4c428a04bcf0ccb8ac245327dffc5f647aa43ec1fd17c62d5c15ee88a17ae03f647f68b197b0d45f115c643614dc3bdc6ec38908c87b534b436f)
(k 8 12 0x29c579c4f22454040ca569232cf8567e43015d0de6e378124f0af3c583fb5d0f88567e258ad0c046f18fde5666068150d13c2bcf160fd4e56664fb6c22d5cbdc4e3e2159f90c04f43502a1a0af3c584b1b84e86aa2101851305f7503e147542cf87acf0aa7fef60157bbb054652e7d0c2b056f60a9e8fc8152a8180b0f02cadeca73d751ed1ec1056f6b686258340b053bb0ca4a5879825b43853f012f)))
(br 115
(br 99
(br 80
(k 6 7 0x166e07f516dc1cc22f85ea0dafcf85ea6e418530d29452314c299ff8f8833030ec2a6bba1a80d3e058717)
(br 47
(k 6 9 0x8c73ef2a43fd7c0097d88c670a3a8064c8db9cfbb801099063daa59c1ddcc102feb1b8306ca48d141d32a3e219b9a5d9c33066e6ce1ccffc3387c103016314633e23f7ba1f1a517)
(k 8 13 0x6dc48c8d07452245f94c52795805d7e97241b23e900297dd0a15dc1b0266a061cc6dde7ce710a3f6284fccbdc0c0a2e27cdc030d803a14fafbb8438fc8ccd45dbf574003c3429acf90a1a6e18bb85c2933ca2ce8a0d8a43fa0f6ffa8a0078685359f1d3de1a6e1d70cc22301adf611f4c2bb851357392ece008078722544d40c5e7d4171182e237ff0c8033302e06021b0fb00602019986d94198337713c33083646e200c0317db00c36461fd076fd21)))
(br 93
(br 100
(k 6 9 0x2ba5ee2935c320b33eba094913e180f91f124a3dc1db5c320fc206a0e0fbd70ec65944f1352c4dec2897b8920635cd65c730517)
(k 7 12 0x3cfec35c3118090797c2807047d2148cc843e4241b01952275b02bd24b82a061e0b81eb0a5d1990a1b8321dd0b70a330f9010030a10b082797177a45c086375c1cd54454952f6316f505fa461134bdc53249340cd7351341401cf85c0b9aa6b7eae8893b559d2a6549245355bdab8a32f317c489237f06246265ee0798ab97a9046e69bae19094b))
(k 6 9 0x6106bb80c82afa92c2860468a434b0b201172b73046362901e8a02d4d0c89268ba583fa4f8ba33a17701ef42038bd645cac951a81b57bca8d484350f01f30a03a19d28917095105)))
(br 123
(k 8 12 0x5c0a8b918b118839680f0b08cb51c32839583f0d05d7f31c4ddc2c0073e0eee5ae205c3c01948048c559987619012b116260ee2c8c23010d4ff0093386233a281f731430307230b2e21840f331036883bb826230aa290317c232d4301246026244cfc1f4fe2432d11fc1f70f30245a7eb2ee0e21808681a0ba0907037700e0602148321501175720693c15e7818132905090723374b)
(k 7 14 0x56669fe034fc6e038b46100547dcbfd4c6c8c3102c1418945974402e1cc4e55103074795009070120e0a5a0018fd87f5fd7d07dc641c027e1a0980e5d04819ba58e509858b472858b5f40380e26160a2ed16be20fe0fca0389858851ff280f3e5a0603d03b290bfe805cf835642ecc8089e8a3b8866af802566e0ca46360fcf42f89f815135b85010d4ff77)))))
(br 102
(br 105
(br 166
(k 8 12 0x16be83ec4e20b440b22d58218fa562c4d1fd6f56d0869503eb4950fb6f501f5b561460f12c9684f5a820e85c0b1681886b21850dbd46494543fb684507e8b7f817c30069a618cc0f303456f51862e20a6d7f87d86d410875ba35696458030f02a181e1fad0d61fcb0143e3216a22f8825b7894afd82219a5a281a020fb85b0e4a17c47dd5fa04e1c910449c7ddfd401c7b9f72dfc2fda58ca3ee6d4100c4a03fa21368196ca8975a5f10fb31)
(br 145
(k 6 9 0x2a1a0c8546c25856ac58d29621b17120c76e1543c559b5b0aaba069a17c5fc34040d06b053f552541debb6ec61b04f0e4305ad1511)
(br 110
(k 7 10 0x2f2cad191081603c42fa43eca30fe8fb8ab3301256998285a02998c61572cae09055d7d1187051ac878e101279b136871fcad811871040a923a9fe468e64e3fde8a502998435b0647c066c2c6dd282e27b10faba1f574feca31772cdb2ea7897ea0968c6228d8b43327893dc140501736870232207abeaf9ad8165e2434dad15)
(br 96
(k 5 7 0x133312d925d003735d151cc4c04c900392da1541)
(br 89
(k 8 13 0x1f5d69a1f4441541730165fb1117ed0441104b56d8c07e76d329a2d0302f14943a58441445904ad1501056ac83edcab2aa79b045413d6a0888f80252a248207c64052c006fedbdc55ac9fd86d010911cf04b056b0630e21d7ccef248e8aa7f83eae88a94198882d6821998443f73d887dfb60170c590b0fb911861e22c8b42e9c0b0ff4e2a0aacba49c7c4c2aad8b61981a6856950227f69fe0a3753fc195f10dc9)
(k 7 11 0x137bc1f0f0b55a344377456f7c38050f538f80f50929c9bdf33b2114ef4dad0ad9113878162da71f5b053123bf1c44c7331d1b58e36ea8adef87310b61981a685e8aa7f8284b3f0dc9))))))
(br 109
(br 110
(br 87
(k 6 8 0xb4f39c267fe189368a0cc4d372286047bc054d7be8407a6afa2a2e9203515e71b074597d330fa16165f4d41c619e819beec988624f7591187)
(k 7 11 0x3e914ae0558cb25ea023d75b07c811eb9fd90a3e2369a6e0080f5151100e160049c54220cd067d150429e2c9f454459d6c0544ccc6c110ceb633a48e8b115010b62e16db88602a027a2e92164862e334d7d35730d419e849a6a1ea188541487d994f7bc22936354421a28450f10d614869a122854f3a51f10433e9aa28fa1b4d8d3347))
(br 100
(k 7 12 0x1f4ab1333008da4f13f2c1c3e898fe98e1f9b681333ab2acd10fb0deb96da03fdb4ca9e0e6a0079f8906ac1d5c7d0cefab30e1141c460834eae55a9d14f5b40f813ab055500f0b71a388759057dc70be05170be5e217e82eac0508743635f6d2315c82d1084dae127074f110330f130022f416d02666178888ba8356015f44f7b1b5041c054d82e6141194b)
(br 120
(k 8 10 0x11193d46c6a1186c07353f1641fb270c9845f1268171a5ea2093c3501f2fee967ee198bf44b4fd0bf58c044f0b375f3744f8706a5e230234b5f1a87a878a10f098c71e8797d984103abe9e0e23774352f50a50fb651f113334708dda119f84e1987d8982a91b7d82a81c8dbec4cffc22898fd0c1b0c327231fcd54fa223e86a4e19078705c03c1d641e8785915bec01e95fdc86e7e302f4ae74d4905)
(br 85
(br 160
(k 7 10 0x278b31317cfcce2a0a9fc9101fa34a1cd6c0afb5609c3f41f91b70715cfea0909d4e00575f4fec20c88be0f289380fab21cc4a2fa0e7a09d7c6781c5ace18c9d7c16d65f4d5cc4fea9c545b0f09d3c7c5c1f8face555b1141453b1836dfdd659c5d19facb133edb18a84fdb3182eb2a7555f23)
(k 6 11 0x595f4f701e0a5f4b0fcbe160ee71545e2278392c1fad84fd5b0748a1ea243a4eaa635f14e7a26c745c7c5427e8171f05d7ec45e4e13f4569c01eaaa1d174902eb69a477d3501))
(br 80
(br 145
(k 7 11 0x50706cce290152c050bcd34ce225ee03e36e360646cb69a2ddbec9a0a7e244458705065361429d1cf49139c65345b6882c3d2709e9c0102b1222c60b51527112584e16b207b0e0b22df65f15f)
(k 8 11 0xa1f85f6c322f81799382c5c7d7fc238385dbf40ae3ef566d03e4ece0e0b11f7270d4171f2f3db07d5c4e940bb986a3309a6a7e8e09b3f70e2ca482be84702d0887a72b9f80eed8a80afa2211c0a2789f8a86a225fce0615d1b02eba13354903a6a18cfedd1c6d05d747d2b8982baaad8fa6a0e9a1e8654e28865343fb29e843db0f5cc27edf6be0b60e6b979f8b6a70642d0a0aa3d9e8927171f01))
(k 5 7 0x174f5b0229ebee614565368e03922450b8981525838b21317c5f6fb1f9118705))))))
(br 111
(br 89
(k 8 11 0x410544c5e0fc8174a2084c5fce3aa4425d194e7a3f217c49c4b1985010f1ce20808025e1389a7f8022f09a5f487a4526e1413a29ae1eafdd289b2c8af39692817c646147a9fe0ca59220883cca7e5590196868590f16e8c1f613e8c2ffac8789e1f61156c5eaffe4ea71543f62792d0416c053ccaa518fd8251541af70f526c139284e029e1389e7622ad281e62705fe4e7a82b2bf609cbe21e4fc743)
(br 85
(k 7 13 0x29cbe0789d4e014010f278513006c707a81a3d04e190f53bd9f8080f271e816097b112f04e9e04e3f3b713e4444369f83d4043c028911387d584e9e222444f626d3d80a28417b23c1fd583edee44479edbd464341c1e8fb93c16a6c54640f0bfce60a84dd8904549e9e607f4cd547c5149c2a80cbd402edc0f369c01517a44507a78a34110af40f9b159125)
(k 7 11 0x954a014fec3419929bf40301cfec351401738e715434120b1103e21fb7505fa3e20adec653ddb1f9009db91139365f11985012f02f410d02c1a07d95808385615b9c7b36808782d15018682b4533dce1b42c043c5748868f88070d05133f)))
(br 123
(br 110
(k 7 11 0x169d208206b11d151242c4f2b169b8118721c41491501c039a87dc11873d11b565183a7958278aa7e6b762161045409c1d3c4115dd33c1a86b1e39e1ad883c3968b84f170bec55a79a95805110fb9e1a8331e36218828380f5150882e3f57d412d43)
(k 8 11 0x2d868a307089680bfd6c340d0101c15dd23d107dc1124b68230e562e0d45c234bfc5b27171100f1e208b69180e1f45c44ac146060e46107948e11a28896a18226487a1513008e3eccc8115f1d23370ac19068355d64be888150f30100463be88918ba7f88e18868060310307232d05b420c9f4fec04888be2f81839186a181e868884f2b0102183bfaac0c01c3ed56310d0923374b))
(k 6 10 0x1910d5666076b0cc0a898bc453fc16884549e10c0c155107294563ea94f47b2de940764415277f2b8184fd338188a4d7d35433325)))))
(br 112
(br 105
(br 89
(br 74
(k 6 7 0x5b0683b890304453c50649c0da10f311f20218c140712318ba07421ee37811a132e2414330387)
(br 118
(k 4 7 0x77d208c7ef2412a8277d2c7a301bd2c78b)
(br 195
(k 8 10 0x6e0a009cc6e1a1cca466066680a92cf0fe2a2632d044b92e7fbb619013b1f06e0a398e61f9db1823f6e7991f036d4c7ed25cc4701032fb0161e20f8781f6749f83c9c0d03c37a71f01e680d254143dc02c481a6e920152432808fd84c4b809d8fd181dbf806c90f11503d4c6f708c7ef1c1f913223a31fbe90f3bfd0b11589255042215a2a2207987d072c0a88bf8221207b81a1e607a7fd9e3b1f015b)
(k 7 11 0x14010303f6023e084a46e088f8534108d8e239618c3e22fe4584424030bd43cc214d8f8082304c48120ac4c582a0531f44444da9b1c057cc1146e5ea26e8c7fa4551d801555dc71043f60b53995b))))
(br 110
(k 8 13 0x89ab0c8162a536e8a61ee2b72c965929c3856e595a022a114554dba2987b81511870541553117d21ee518167f1505216a6234bd40b2de9490461cfe56c32c390e448fb908870f7531123601209d882322983ee530f703dc5fe590cc3af98651901f6423b894391205b287b9fc9887d1955801d28220bd21f6064c41fd25f48fb8230e0d80465b2a09d8a7d903dd2c16a7321b8039f4702408adb189549a52d25412244243dc1b9982a551187064116373a482829d4e24a4db2d0d1d)
(br 145
(k 7 12 0x2c883631c1664111d490f00b224480b325281475269c033791c7f05450fc2f887b280c04c494869d2295243c03378225b4e0481eea6112c4c6a50180817a80a3c6c54aad1b4d0ca5a1a2039e7e02624a436bfc174ec1ee2b8c8d8de295301a320687b8081e0371d54de22f6084ca108c8d81fcfe5946f9c042ca36321747e761ee0207f8eaa6f11c3)
(k 7 11 0x1df0e150056c3b310cc74650cc04330cc1dabacafe99433019f9af102a3e0f888cc0f9d80ed8c55b0ec3c009d8022a00b8d387662ba2965c012098d4ab60e71a660628d1a7e1a0884d8d3305c9))))
(br 109
(br 95
(k 7 13 0x3e8fa8a57852f84aa297894428841e26250226a672fa103e20b0797894910a4cefa7b1a1491a380b18e461eb217b9e80495cbdc41913d0241aa4a143d647c4178a82652e26e104ec111c4a44c2920823421e81e23d0f172f1f00a8988e24a417f39122609c688c6c150943c42f0f4108c09024fe49e2b62789787fe2a93c42ae397e9782fd55235f0f815559781e0913351105)
(br 100
(k 6 8 0x1310e263a1da080fbd583ee0987d909e9ca13344853c0e96c8c553e97e3888011309e663447d3d5511ab35)
(br 99
(k 7 10 0x26d348a0236668f7a69a32b3e06bba1f0113c2a220ca7e025a888e3150441ea334f13c300ac895cfa26227a04c7e1611230f00f14def06f0e66044863c8d03c4ccf4304133ff9f71f114c1abf99dee8153301915e311870f25)
(br 93
(k 8 11 0x5ee823661689e295fa709ebe2e06eec229a0e8bc03ba3569e538a8987621cd41aa9c54444c328f62abe0a8897f3837ccb82add65cf8f8658a9a86d34315aef6852f5f0106c19010c78501bb1138e6e9bececa61604d3c448c3c079a81aa487cb88250835a10f52842524355885329099f2d0461261f393ee2e6182f8a0f5bec59970f490510e12970287a6e90e1e089eaf9ad84f11990ec293d0b57f3d15354d25)
(k 6 8 0x58aa227e03cc236f55f4b863bfbaf8472e7e6c82e6204dff431117f703111236f505770a6a108c3cd1ee609e270a00a845c1b1542cc711233f0f)))))
(br 125
(br 95
(k 7 11 0x2987a08191f729808821f808bb0eacea519410fc045cec00a426222078dc0a1db98f45f1064c45d040fd83a7f627ac29f80e49161c41242abad8552131110ea7e02260967e2f89b8d86e050157cc02be885716f5b032e605311123)
(k 7 12 0xa0108c2c1502d4c0b5b5f316c0619828330f90102253050b0ba36208187a05a982b9cc8162f5240ae600dbc047417062c61b03262e65a118941e9284625d904ae65f7320182ebe3a6e96104023a088fcd6c1700d87ba1d7467321d056f044b43316cfc2d9ff86f3b0f7010921e02a68bec5f1d73372b))
(br 111
(br 89
(k 8 12 0xb02c1535e722d2e1bddc64e3f2024294bca42c894a6a95e9076e54a803ab0a9a9382dbc6f0581e020c841e73f1bc2c5f03f3c193b011d0122201f2f22bb26c6404bc1d8a81517b9f987d8008476c3dd3226a962594e7a1bf9c658ea083a6f225761e027644844032ec3d6ca75da44d44c99006021100a1e41004bf4ca02b3c276c7e418e7fb77060ec0556146f0180a6f11106021141752f0d)
(k 7 12 0x28e2b04434fc39cd6843b078244f210843a049adfd8f8804cb8892e03b607ae9b85ea463c341f85a7f21ab62ec34d6144f888040d00d1fb01753f056223fa0ac4407e43c22410d3f0b6450d046642a8880fef5980ba9bbd88a470442f886684dc15405945502849f86c2978452b27c3422a9cac4129d642f050d3f02f72b450788207898ae5ee00427b62fa70d373d))
(br 115
(br 93
(k 8 14 0x122ec8c2c2914d1a2c80776470a1a084cc01b982c290dc900a220108a960dd90356c8c731705f6b61980a1481764b6121f20d8660a559040dcc091486896530b259905c0ef740c042081f69929e34cc0dcc0ba5819cbaa8224624a99285812a994868e8030108ca6161d6477683024092f7671486978871309b8b174048b5d8124387ac8d899d81392c38aa2be90bdd2eac3b03c14335fd138a7259b1535)
(k 7 12 0x39873d1158299a148c40199730a41434c117e817c286c18a51c42b0c140d471fd18a967486912521585fe92846f98f10a3f7d2621ae623cac1ad0a252c18c7a2434140107d81535270344797f4f65ee06019a9fa88f1d179420cc79883f467019fab7c8760f70165d1d09cd6240187822c9c3e1cd6841ae28c4bfcfcc0302c022ff09e5f71e3a019788f0f7439899e9b35bb4717))
(br 123
(br 89
(k 7 11 0x1e7a1e8a9a86a010840f701e9002064622c0c43d5854d4951c0504411551058c0608828e80087a80e3e40157d87e8028b3f31160608b3c8ad8d4ace92388b3f1fb18e23e637a5bdc08b38a47ec539f982776bf7fa0463e4010fd004017f11d2ce327e60471c01e9bb216456c088227eadf20c8e98f9225fc47ec19473f30322201bb310d)
(k 8 14 0x31f436242f868081a2208d1c0641d189e88e48311b0620e8c4f624444c025f404bf8988891869f821c7eb3e0d210340494014a6245f0113c448c099e8024a0891800cfd67c1a018092833c0c0a53120257c044f1123d90039f009297dcc806c667ea4b3e4f8882a026a03444260d4040d113d2242ab657c04224625c0a1ea06d88ce660cc14240aa9804ab330c65f7494103251d37))
(k 5 7 0xd44cf4284d4f7a4089a958151788868333525)))))))
(br 122
(br 109
(br 99
(k 8 13 0x440121cacf46f0739c3b0fc542602728215db5036ba26220cfa2220d833898880684f419d3e5a3511250046743004faca2d90c4c1c3d43c111f88719f8500422850703cf54405444360d9be14bc19c450c2caff8ac867e3e82bae88c8c69ed98fa01036d606dac5f2b0bf1a1e7a05574ab0dc3ec84153456a238f86266085dc11102c1f67d6f358875f2b03a1fa438a8fb821e0e10edc339aa28a71b9f2533)
(br 93
(br 53
(k 7 10 0xf8d636066af7ea864f849050f8b8e8490504c0759ac6876c6b2c4961402a68bd2858898880a1f2fe704f109528382e84ab85a0285e6bebac6222f9a1452428a4140ba9216510f2d022b65f317885205995f1b23)
(br 86
(k 6 10 0x11968e61446cb65c3d738f84bb58f8145c00b98e6de0b4bd4a9ea169ce5c0b1e8f81e0a924b8a24f505e2472e36054d1ac8685022162e03bd915011a2f67111235f)
(br 42
(br 196
(k 7 10 0x4a05918573ff3f90260e5f3310a6165e2079673e172f1441f172a40b879e880eaf8b85b582f0be88285247c5c2c3c0f02e92164b1ea098be0200a2fa20b6b03e2ede2a52c1703cc974907af859181e4b321c70c0f4f9785f0b03cd448c0f25d9)
(k 8 13 0x2c2bc30c43a6b15839522f11882e9f985b58b6562e0297c1fa2882c56b2461892846549fc167f201dfc0f2f8bf3ffba3a13f43fc17e12f04a23bf104c2300822ff7e27f2084fe4c40f4f96a2e50a7c6717bf12faf3084212f3084fe421084fe4c403afb954210fc41c4474212a97c7a81741e2a0218f44448c0f2507d3e5fb20db3c2f072ac6703cd24260e7f220b780e3fa558847e2368120f072f313c43e36b397a88cced81b6f0f81f1508298a0f87b7a485b0947e851b9f4d57))
(k 8 13 0x3154206626166f094d113110f02ca33e1fa68e3688943c519f00798da891a68820f808378583cc7c0a222f761446c0f42c0b97c252cfd42f10e87eb584d3d0295812330145c944d0311305176f17c2f0f302e5f420741c67062250b859fa88c461c6f12c8c2f8dd08be0b3203cd1c3111bd3e5e27c3c9425808a22247b3762ff8de360cc6c0f1f0a38a02e843dbd241b21e511b9f4d572f7))))
(br 100
(k 7 10 0xde438be7fe6f10cd5cc022b22eb60b22e2292088bc46a9a0e96c237302e3f24e119ce9d7cfc2315622073f39c3f231f104e1e0d70c1f2219a2826275f4301359330b3960e8bdbc960e1981db53f715cbc403ac9388c39220463b22b20224742ba2c8b21f60fe8d645943688b185f3d0cf0c48af9184511176b4905)
(br 98
(k 6 8 0x36889da36cdc7801070f50c630bc40708ada68c66f9394df2b617885eeb69abe467e0233e8a039f85e044bc46a0565c21832f176f1f)
(br 94
(k 7 10 0x218234d08dbf1408c3cc440f3478081ad0888555f1a80a180b80887438a08d1417f9a8b8798871edee62f81380a5d7d0c01cbfc44072f808ca2bb7c86d0108b1918786a02e3f68d6f926afb59f823d1644be8610e84025b4444d07236b05)
(k 7 11 0x3f08c11f1be879a1894110733e82722b27f609d0828632d6ec44fc3e1e0d534be0277602314452286164bc1f6178130108e2ddb780f7699cbc1f62a76cb247be2c884c8bd42d640f54b0f16edac7c11c890efa1be8448a491d481f358388a22330f0517))))))
(br 111
(br 106
(k 7 10 0x39c021e01c7aa2d600107030161f76002061f228e860a60ebe35986de8a3982c94dc05ac8530b008e8071d08804bc3b3501d97378942c358942f5c3ec21858536b088a603b60133208ba8e90e3de4404c3f7407b59f83b0ee5d3602530bbb17)
(k 7 10 0x1094e8c00e7e3cb5cc1d008c38f39f36446dd8a28052fb07a80c129201f8c01dae5e8c5c2c01808a73a7750c26c0d0cd5bc08b9cd4b4912f80161879f813e187a194a369323f60200a18a6de03af4a666a152e7ad62e168e01c5a3d3f00203aff80fbad626cd42f05e03ca089a93872ee8232eaa9b0b6f1751))
(br 115
(br 99
(k 7 11 0xcdb40746858e666a342c7300c2e7c03453704a6601002fa0e0040c2710a6cd514a50185e07359f00c070b013330301b7431cc2fe9aca24387f858e61d18afb38b70b00d280b0adcc1c0999c3ae66610f04040c590a8042cb3888422b073517)
(k 8 12 0x2943ca72182653c7887bb6b87d198897d92191e2987d1b989217a8beeec00a997b88a1724eb89209ec9169c2c0054d0c6b0fbca0a2e00dcc250b003c3730942e17760054c01964c48c049fb80e06ae39806620bbb2f703cc0f3730068a170bd7374b02e01d0a860065ea1d351701cd02e6a0b052a4ae1520e3a2a6ecbf5cdd441fd07f414350d404350d63dcce5059eb877305170164a2300ae605ab97b85b2fb1980ba497d8745e2e60b88a0f490bd7372b))
(k 8 13 0x35e505823d20988214c2c3d35076b4b04322999a928030bfc1e8f170066200f6491a38f07806970bdc4ba4eb82859b8034709206351f56c0301cd51c1ad0828b8499703b2f1a31252eae5ee0233e012fb124745e3ae28c0e44dcac94219188601c8cfcc407a22010f0040d0d1c910bf222261922be56019463d2b059282e818081204af88826828aabe120cfb231990e9a27fd0eeb81d0b53cdfc1d0991030723374b73))))
(br 82
(br 109
(br 86
(k 6 9 0x880d371cf4404cfecd40fd01f756b2220aaa1b83446524103cc463bae82f147bf285e1e6179885843f4630941a6f6a1841fa92871315)
(br 207
(k 5 8 0x1f80e22529a84d069b87e73d11dc460aaa0fedc1e1fd08a081a2329)
(br 64
(k 6 8 0x12424c29653494128aa389f269b8468ea2079563b6b03c55838edaf6c18bb8054d6b0fbd1)
(br 218
(k 7 10 0x8d1dd6d7cfc4f9c411948f8a68521a6e3bb982b4d3b8120ab126bde5f3b868284caf4a4348e23b89cc1ff4ad341ad89d434164437024cf9ba695846239ce23054d6b00b05311ccd1474577014232925d7)
(k 7 10 0xd034465e60bd3d79cdc591066a870f036351c0688d2c0f724a1cac2f06ca828e623816941a9d83723b28a8080b15e72ac0e4b0888a4d1367c2557cd6c5e610f15230352b35d288e05e716c299f02b1a8e5e8d4bd1ab7da3414340f897b8345a0357c5a29052391db)))))
(k 7 12 0x96220052cb10285625c3c2c5b3e4a6ee61282e859292dcc02c2f75385ee4f3e044c4270b23372506e730fb4b2d29ce21ce4403574b0d132ba0700c3ec9b0995d0f9035714e2a2582c4b1f90ea7e3f6539681b880273254777))
(br 109
(br 202
(k 7 11 0xe71c2c3936435c45685304069fdb78956f05783cf865e0d4721ab7856ef6e0c654e21642cde57860e2c4d404d09489a06b428e8a1a86b792ab12f46b420d486379cee0c52c5b0b432628b75cc42ced5788676e3baeec9c92813d3b889ee4287880d8503cee5bb24a07b645d8643cbc2d314b05ede4b2b23)
(br 72
(k 6 9 0x1dc7706ade22de73b1821fbaf397806b8b79dc346dd6c097db136e62720e2ec541ee259c42a220fd84c97eae809bb555f16ec41c1dae82403c5575d429575323)
(br 59
(k 7 14 0x448385fce05585dc05929c85a2ea78918325d39c0376cbb774239251785753054448c056879c30d0bb82d53929c85d63359187eec9ce6c8ba9e22e9691815e70543ee6b2e98c8c3f40f14cac03c8ed4236b3705415a70cb0d7af191e20aec8128581fac21f602cdda20ab0ddeb8235d911746594158381399d1047a22a0f627a38e1c84b4a234bab)
(br 176
(k 6 8 0xee9b1dc3fc3b8fb877610ff31c23530fde30a6ea3baa8750b9108464c77182553d9bb6504c997763826334bab)
(k 7 11 0x2f87159910b2270a22a467fc5ba284722720579c17f3b880b30b289756267f61359417f38ba5523af308ebe4d0f905fce054448f64fc0d036adb27093c44bab04a6a33d9b714c61e304d955612309de950dc7023d10623eec2dea118883f236b08a9b3880d71953bec861713bf19287f80f233787eee0c5dc456fd139c0f11a295ea0aecbbb087f653b8caab130d3ff1f1)))))
(br 115
(k 7 12 0x521a01cc2a2148ccac7f447289fc40fd91cc833252f10470a0642c2b739f03de8585dc1843dd0ea6118bbe3612282358e68461211f786a58122646531ef19816ee1ee23532a51f11781b0baa2c9c465d70acfe40b5fb06ae2119df1a63870e4a4f8c40967dc46b92cd9a86a1aa26e0fe41c092339)
(br 105
(k 7 10 0x4b8588d0b7101604dbcc80dd1026ba1605e187f0886226176ee2158af103fc3165b7a50885ca8380dd10352c510b1fc116892c3fb07c8584b59183108ec93223a3031d7a3099495d29edf6654312f4352c08c275c8d570094938918bdb72e97b88d0eef6dc0496a357404a491ebdd82d23190b25)
(k 7 12 0x168ac4ca157a8e0e08cb4d9023b3a204ef451230b477101f21619a850935c2e7fc37037bb0cba8585185952fb365461bb94a3310911ff76190b9f2d257709617d9b7aea70ad4e158a45a7eb3e1586929b856308b4130b7110a10a8f0e0f79f2d257773))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0x40030100140000000000000000000000000000000, 0x249609e00000000000000000000000000000000) :=
  (br 115
(br 109
(br 159
(br 77
(k 7 13 0x751dc1c1c4fc5b41b0aaba3957b32f067570ec9cfa3ee11cb73e0296aad7fe3ac6ae8751b6b01d8bfe1ce258a859dd73e47de43e967060e9305a598df2d519fb6704f9e1599597f8519171751937d5e3313e47c07578cc28acc5feaa3f5f207d54b3752d758ce1b3ae3879671ff13)
(k 7 11 0xa212ab01f21c9d46ecccb3682bc73b0ea361cabd98481ea07d9d8388f88b684b75b37931c11638fc94e2387b3d583605e383b0f4788f590b1f134f0ed0909a7d81c849e4270e3fe4680f2fb0fd082d2f9d39303c1a2506c5e0fbc8fc9c41b0e47c4d5414670985497aba86d173ff939f4bc111447dc1109cfa3ef1e0d985ac135449c7de41e60c1c4f901ac25ea439d8a247277519df))
(br 167
(br 201
(k 7 9 0x3d4441f1caa8388e4a0dfe7f2835111c5783b32f0f23e3889f2fa747a38160702c9ad2728a09845478d00fd21992abc807abd83932556939052ac0fda90906ab157079638bab48278aa89875d7418a8ea3aebbced826ab14454158fb2ad543ec0e5172cb37519df)
(k 7 10 0x75070589ffaf9625b1600e8b66ebbe1065e0647c310caf839cab9320be0d3272167bf06439dc1dd41672e0e5a0e40fdf0bc39372d15830df9f315678b1020e3289998e8aa178664a2a966ebbece1b85715e04dc75204851c813d8f9783ee0e8336a4219c7dc32ea3fc87ddff7e0c210de26e620155d031e190779))
(br 179
(br 87
(k 7 11 0x2c1c4a3f8544b0702c49b3a3b08324aff21743e3f230b89f8856130ba2a5e4e2e8f27d408aa813ed7dbf82fd1fa1698268597c9f40779733b0c225eb1e4ba3c9cc7e47371550962e0b2770e77071f2f307347c8bed9c615f2f90ce538fbfc087b07349c88513103264fb0724d848525a157)
(k 7 10 0x1f07cbc0441d7c373985a28ad8d2be72aa0ae5b793739803c5abb1d1d9c08f1d7b51070e5a402f6cec1ff17f8a2391f90f508f3f11d8589952e22e3e9e0dc47796706ef2349cab83e2711c80b0f1538ff407151d01fb0a17791f81))
(k 7 12 0xa816cf9efc581f0fd0253fbeb17c9f984ab2f2174541b9028e3a5e0dd5425670dc4b171f00712b3a38e4071785f7fe3e8a0682e3f02069d78203ab8337f39aa82bc8f9805d30ce8a055d15c0fd50ae9c875038c8ea22815744c392f1f06405137393))))
(br 123
(br 92
(br 96
(k 6 9 0xff190fcd94c40665cc4be4085bc4310ff1909ee2131654700ccb9897cd188fd518123b31017a947716502c4c4867f78467068091c8be4c47d5949300f3147210ff19dd)
(k 8 12 0xcc07c81eeb88660c806a3136906c0fc7df270063e602f744e3e2f5e34842077b1642aeebd8b83ea7065649c190d2ab8e0420e063e6a9313903ee373101d968ea43c26232548708c989083326f62a5ec7b59384391319bf194211b0652129c70b43704c7dc9ddc365525ffc20b78c073113328cef813bb8f23e61903066fc5d1ce11b42a5fe1befe5fe4e2fc817790372ff7b1fe86f1e613c2653b0bfc5703eebf7593be137ca33b65192b))
(br 122
(k 6 10 0x330bd780e169b84e09d7f566bc2c0583c938f8bd787ee31372503c07cced7f5641d40b7b4457e45c25a429d3ded41b411db280f7b1464b6a41012791f33b372b)
(br 117
(k 7 10 0xdd0b281f531191c6bc1dc37baca077dd2d02f523bee90988ca3b081b270585fac8b8321b521c65a32c24a0a9528205c3c48747eac8c87db5208290dda83682dfa7e21c62e2087bb86cbcc8b3c8d3a301f7e1bf59193b032dee044322e5fe0a9dc3637b805673fd19b5272b)
(k 7 9 0x7aa5ca9471b9281b1947cc1719a3143528e0b83219cb8c929c7312f96107d41f55909a3ea148b84d1f50eede62e7f3ae519dc13d18facb84d1f50b3462e33bbbe9584eaf01f37270f20f8993e2813370b0591747a92545))))
(br 95
(br 117
(k 7 10 0xe2209c4b4513d98a1fb97987ee8b6a412b0b43c8d8a4ac290eb7e292d0a4ae443ec05e3a363ea8b079451663b2e360e8a31456686fcb42bcfd470d1bfadf85799f34b159bf452b75190745fd0ecb8acf20765c23e0c74b456360569ee5e3af547f610cb8e25a2b7f2981)
(br 87
(k 7 13 0x12c08621663d186137c9fa871c735c8878850cc848148faa7d839022f9c9132f21f50ed1f51d848c8a31f5570f21f0928c7f65302420fa83eb4eab2e5f8316b6d17d54e35c0bfc681f37902f3205faa1251914ae523ea338a3b52063ca5e65d8e0bdf958290bcc71c9d58507c9414d08520495d9f54be4a117c071784d4451cb18e622147f61ea6b8f09d51f593)
(k 8 12 0x15e05e2ca4250b95a34dc7519c17298b02b7519794724d421f50940197b85742ae01dd465e436948b8f8f2169263e1fb80c0f92edc3ebc2f0e306322eeb7e2babc7b614680e560246dd5065e41f57b2f08fb73dac8ee8331070eeca1dcc4642ff0cd4b0a381ab8af63ea5e0f78a3ea2b865e41c7c01d7832f2478ee59472f9bf9d0eb0a8b9781c4a0788e20f123d4614628a216a9cd2503f5220bca65c292d171f81)))
(br 88
(br 200
(br 100
(k 6 10 0x3d8f6761ae6e4abf08a8149ed23ec423b67102d20a9bc5da85d0247cec3e9657451928fda9fe838f7ebff4c314fde04b1028f812223fe598f)
(br 91
(k 5 8 0xb24e3111e3e0bd787e6271743e7fa4fec7a3a7837029fb8c52c277283e7fa8f25)
(br 190
(k 6 9 0x9c7c2fef85ebc13e28c51c538f8291707fc1e3bf5e18a384ea70ecc4e5ac348d87be109c3cc7e740443f6a13c79b96ae58125)
(k 8 13 0x489651d5e29d2243aca3abc65e48371672d60c4d28e04cdcba7207fc4c7e7406c4d1e6e4a1fb82a0fd098949c0717eea26620bf8f123aca78963caf0c51e8e11d745f33a05cbab23734a586e4a0bf24038b6b998d11f2e699382cefb58be07c9c3363c57f4d6b2d3174f07e76bc198d83e66e3d89c7c4d18865bd8788f6628a66aa4594ddf6b3913dc620fa283f3a335ac6e698d13dc621b8313d9cb5a2862370503e377b9d974b55))))
(br 179
(br 97
(k 7 13 0x4e862c8a747c5c0fc89293a0f8e4319d6907c624a03c5ac0ac20d79a3e2e1fba3d960fc88d33a309c8fc8131f0d70fd1d942263e2e0f9293908a10d8f83e07da43c01c7d4ce0a038fd8eac981f0d8e81f01ca3421fa1b06c171f837913e4178540e321fe13da94968629fb8ff784c91d85c0fc887fa1fa4b6a0cb08171ff8f2b)
(br 87
(k 7 10 0x1542d1597989cfec251ff1e42fb3ec989d0c3567cbc4e97ccd9fd5930255115afc80f8ffa74ac7c5347d43d89b7e18b48fc83e4d126b24ba4cbed444c3df283cc1be11ec6227139d390c23297142ba34d9efc66cfca5f564c1dcb8443ba92d2f9)
(k 7 12 0x3080f9c83e2e42a21a51c472f902769474307c1f2d1a4790763f21ea47898fa8847dfb495811bf07f94909cc8fa38b825551691e566e9e1a48e0f99743273ca0b81f5f80e21cf18f3390f301cda07f8517b0f52105cbf05c7f74bfa103f7fa65f97e2e1c85b7ed31e677c20f83ea209cdc4c8f8ba38271f04e3e7e20f962fea09c7cfc6841a49c7f54551b39139d)))
(br 207
(br 163
(k 7 9 0x10b390347660ce961d83d41c2eb78c3d99784f95f913e43fc1fb559d581f510e4ac2f91c9aa598d8fa829aa07f56441b309cc08bf210f0ce8c9aaab0641eb6632dc20f53b59a7c8751f00f810fa8f9086a82df97cb38470f97e88a05395d13)
(k 8 11 0xda03ed2a225b51ec1b0fb48a281251322c5f8de7ebc5f207c1f6b4e818d6178fa89c81faf1a75e288a23e3d8c5ace514145ec3931699ddd2fc28a74e5a404d4514949d5413af625790301c07f838c81fe6112bc80607c7d4b53955131b05e75f201c643fc6112da949083d9d87b39190595d0f9d872327fbc240b08421e4ecda19e10c306bf69966ce3c371ae7d1f505027bf347b48cde32892a28762449c3fdcd25052bfa196181b52b))
(br 193
(k 8 11 0x2fa8f2128e8d9b86709b48791f3171adaa0d8d6f2d53f3810bbca065e78419139d4702e812f0275517790f39ad705faabf2204bcb54bbce2818f615839064a3604f358a5d0ec98f96ab3204ba204bcf23f8a0cafc82f523bcf681feb53c8ba79b30a96756598b383b5191bdf2cc3637db5566fd99782b57efa3c07dd0ae9ac09d7df1413aa8ac7c47de4870ae8cce2c4ace103ec874f937e7ed9d4514289dce8c85f94d6385a8b96a4c138baa8f9a6af1913bf)
(k 7 11 0x2a898574c2f03fca4c528853a71ede220c7e3161f8978224e826ba0f9afcb48dc2f1f7b03fc8f71327cb22d7e22f848b64969fa8038b9900fc2aa76598441f0f9e7d82b188569eed2149b8523f22458dc66d98443e6ba098f9c8bf21fd3b5)))))
(br 179
(br 67
(br 100
(k 7 12 0x2fc8e2e6b8539a6e0ddfe516720f83757c51c8db7e0ca1dd1c3ebc2f6ae761fcbfc9c5ff099466742ff85ec7bb547832761c88f4d1f55705c3bdab7b82f1e4e0a038946939072370de7c65c1f07c55fec74270c92f1e521d83b2f30760f9fadfe47b683e8f7f7981)
(br 64
(k 7 12 0xac7bf86e260bc7d82e423486e8fb17cf470b3ca0873c41f4bafdfc3cc5f98899cce88621e7843dd03fc54773773efdec57e87ddc039f6903a06026eb42ddbf1bcc064245a04d30500d9fe0e9747c46f1e79e34815545d441b9e4520def9ac5a71f8125)
(k 7 11 0xc92f30551518514f0e41f5290c8794720ce55e740b21f5399d6955dd05e2a0dccc6c17cc817a728e04fc4a41799b864308c2fea1e202d1c0bc81c9f8a7d81f131d872b36120496640953de05e55c1f14817949bd389d391babaa81cdf8b88b57371baa16953817ca3d08dc2cc89a4e55e745383e1f5577f09f6268be6655e841406e1f3f1795ff0a41779a181cf97)))
(br 74
(br 97
(k 6 9 0x24461390168c1a44aae33b20158405a30946d0db4ec8832fcc7802e3eab2e7cb8050141ccfab260953afe01d199fd7f9194bcc6cb4171b8521b6927)
(k 8 13 0x1a49c8544539c8aa2d1ba584a16a5a3a797e05c52d237511a46e960f98192d9705ca11bb0d49c832508325f2108faee864e38f2ee1bdd2d1ec2e3d85f84fe38465841765a906e1bbfbc293cf21727479d03c54611dfc57d53568c6935a58d7a61843c4d5a30174fb0faa385f2d561a9210d672ab2e04767d52f90a235a5ea8fa854aebd9a4e64c3714afc6912bf83ea1c87d4bcc6cb4171533a72164598f317512705))
(br 87
(k 7 11 0x94f607d65c5a6a81d672614735a7be23249a5c252d8f03c5462063c47c08be43ea425597103aad3103ab1e03aa4968f26ae04b2f9673547d65ca91c8737e25832b30f567eac98c73b5fd6844b7f69969d877064e6740b9a484b6c509ebf2c54f55127)
(k 7 11 0xd634896722fc5c864989c1b6b3910c0db59ca7aa8896144449d1d3c10d44974209d44960fa94b481f5dd0323bdd2d02eee4e8e0f98b496270b4870f993ae9262d138c9cce801c6da4a40c8d6cf9749ab8ed521ae9c9d1c0193a511b693981))))
(br 186
(br 74
(k 7 12 0x1c81afc8137cfd4726f9fe8df471ceec193a392760496fe2fdd5320772d9207cf00c8754bc5d1c8d32ea38e47cc831c81c5830a3b3872aa11dfec1ca29328eba6bbf21cee25bf887af310ea81bc87f8f3582aeec7e8859445b789046117b88f98ca8fd0cae2438e01c3f50e514ffd546f31bb1fb9e078bb329)
(k 7 11 0x7fb2ec58e41bc580ab798e978563f51c8546703e8aaa1faf23e6106ba20f3c83211d2f4586e5d37dac754c9beaa3ef2063a84c0ef243388acdd73c0fbacc82204f5e063eaaf211d743e5f7e0558b4eb78c78aac931e2ed410b3a2d04370bd8e22e5ecd7f467072d2aaca1f7129))
(k 7 11 0x2e8a9d4b07109a28073a2ea37e05183791b3725c83030646e1340e04946f3198b49a0c935020610e327ea552041d19275e4846d477c0e99c084777c21d5830de207b306cd683215d2f37c93774087cc4c128bf5d6697e5aa28a0c22d8fb074846c2dbfdf354ca5f8c3525feef0ce8c806dfcd761c5f968386b0309c199d1b217947)))))))
(br 121
(br 111
(br 110
(k 7 12 0x4560d1243fe0d01a52fe20ba81ae68a1ca78721463c340d7f11e56548acfc1581986f6171663c34c312626b53f735c642b7b47858486b8491fb59cd2b73050ad260eca7548ce68524e010f91539a0ff93c4903273f05c34170267ee27b8ff4ec04818a46734498ff8629feda98a26064f270b81)
(br 92
(br 84
(k 4 6 0x289262707c8fe0440ec98a05a30d)
(br 174
(k 6 8 0xa32c8980e42f5d061e65205e07090f319c43c23a8e6421c8764c4c0c0d1c81a02af7963e23a7365)
(k 8 14 0x13398fc908584b977f07f3cf13328a242328aee8074bf842616a30a2062fa872d2abba28cbc0241c5e1f201869cd5417b283fee13f989e7cb8652f070ec858181ea0480a789c98ca051560e2f032bcb081030247fc4c13026123fe0a3b22606079a7e593816271b2c770bd89810b2c3d44c2f1275e213c27fa519ed94008f98a20980c9834cca042c498987c8722aab8931f907ca79a7a946ca129e1c2651d091ff3b)))
(br 100
(k 6 10 0x240fccf8a39450c7691970e1cd52b5759c5170994fc14bc068180eba82c1a068a1ccec0903064595f96f701b2f1e0a0e168a4168d8a514050ddf)
(k 7 12 0x9268623c756aa362b481fbcd6298ada62b4a39020328f2c8286805290264e3ff020a4068a59539c85b589e11cbcbd016b45ea41c8ff9260624c3f7ad0d051a53c2d2c05818a40b0523d3c8f25839450b2f0930905025b404809050f54901a0b0e62814fcbc2063c4e12628164c4e140d17a40978e80ac63e6009480d8102848b881058e95a2d1b19cc50129df51))))
(br 123
(br 110
(k 7 10 0xc206d8b8c46b084f5e66318b21a2e2d40f9da9fb8c4340d939a6bcf4194a42a06a68e8c6220c43ec6309938d82c9686810819cabc2c310b68c16c21682c34b18b958cef87a0b00c2e4b98868718c8c42c1047cc1719d718cc68d840aac9ecbd4100cc659166f464bd0b3460b093b2b05)
(k 7 11 0x9b1c2d05e8c64190285452af2f902c048f9e488b0a8983e792d2058898c81989ca0f307633c2b20e067344ec50cc0b0331df3915211a06629a34c16628a54ce9c814989e819a3052f902a8d57a281b8d579e8d2d30642c16b58461e481dacf08384d3b0320e3b05ad0440d82e68271b384ca333a0c8681d8ed48271dd484fc6321117df2b))
(br 119
(br 106
(k 7 12 0xb33b86ea8c97f290050d0ea389dc339062fe520f5fc8e3f94afeac8c95f90eb54016bf2da3e652d2058a43fab564770f9b49c81b4d134141b3b9ea3ae89d069f806dbf5756e7a8e0ada41dcef840b13c300d849e01934ef3a7201e2be3e601a68e52f1b5878c158c20b08773a1d80ac8b0a09e83f8507f63864eab4412b694f01)
(k 7 10 0xd28e71ce9463d0a644051020253c6c205e56610515ec215a780d6845e294e81011654f5a315023fde11a6d42cac27baca0469cd2057c6d18c1f3690c858180307779d093222087fddc6d036139))
(br 143
(br 105
(br 95
(k 6 8 0x93054089605926968a0ccebd903a6204bc1212b7c64274fc641c59908812109205fca461319ac2d696d31)
(k 8 11 0x204bcc9290532e5516c59524b096620393ce84e560858db4fc0c829ec2d40e685ba61a6744a4e0c8fdc6902bdb342dd30ad3a4e7e0280a690c7165b3a0a59470838cc0988481f363155ac064131f3699d0523302138bed528100e4e9a0a120d78649b0a2a04c39d031e12c44e74359881993cd24c4e2b1f34540b481d849ee4c59e4a4cc4b74080e9a4e0aae4080e3e6135641f3695d02b2718a68563e6c61084d45556b7f0b))
(k 7 13 0x1ff0b3f821d64347cc320cb3856ba120569f612c60a108336a08414340557a04050d7f2040321eb023e6d23f81ea2a5496a32420a12523d90440d9988cf173f03e6d29301f3b57b208da625201a2e56c60a961382c210d18c46a6b08d3021023a421aea0529a1614881218f0daf1a4ea34858758f0d2bdf))
(br 139
(br 105
(k 7 9 0x2494a4150254d1b05a4a1a529215c6caf630ccaf636902f4c6910474ae24e2ca4351409026dc2a898120e611b05212770d9d1dc197b0c6652b35e18eed206849a904c2c2409331ca0b09512505)
(br 109
(k 6 10 0x208576d4f1436217b68377a0be3f22f89b490ceeba0a0d8741b6306c3a17b1a783a2f8c2eec60a8e0c68f5e4105e6822a2f8c63a6d4f01)
(k 8 11 0xbed3010da2fa79d8c4154118da615831093d0d2969104c67e0c58606c2e4c6d2af34ad3c149040bafb70da8272d7e69ea38935d00d5734a68bc13068264f54768fded482368126f136b59894809694983145027555d8c14268488108435fc0d279a70212d20c50d69669e99a6981010cc19dbab8a22b9486840b2988a3ca24d3e46b510d017a33ad24bc0fd0356534a415ae84c2ba363090525)))
(k 8 12 0x1a069583105322812bcc9e859b52095a59a6831681264809589a00c69665f322b94efe01ca44f02a698c2484e44172882af6100b476441d195115145077c0ecc842094fb05009c31477c7453959ca7d68393555414512cc04a4050120a4b1e02d68054f016741dcf4340ac200a16ae13d8c1a020a2be9e6182849c8293d034d53e8482802134ec2d3d2c0dd780e8e57d5c391b4f07212068e57c43e305ad4793))))))
(br 139
(br 109
(br 122
(br 110
(k 5 8 0x7973b91e4dc733ca5d9c75025e43cad8bb185a16f19021202dcccc6c0985816a94b05)
(br 166
(k 7 9 0x21d5a172c47c08788151d15396da0abca88f2156f79622561887f133788f2675987ac7807af1898c72c3c93ed64ec2c1c6160f1302f52f796098de3666d31002da05f0c743115e8457c3793b4b)
(k 8 12 0x7ec08480fc747cc6120ebc84b1f024f2aa17bb696c67616c0aaa3c8088e805e43d47e3e1a5ffc053cedb1ae8b80238903723d80a62014fdc621e9607dd57a478a85afb842338ab69620f8dd74cb0ac682a8579002d2a717551306c02aea480abea03a3e9204c7c7955042f2c6dfe2e18d6c36102d2e2791f001491f0d9f88791f07e3e2e0db4b7fa88550103f6e491706296157b074ce5d369d40dba95405a6cc31b48c60a409021dbc87902a23c8fc5513171f092f)))
(br 87
(k 7 13 0x9610ae6122597b62c6bee2e0ec081b0c313038f848377aae011c30aafba642415bd1d015b14f902e4b7ac67203955090e6f55c619cc2474cc33033c35569074179fa19a47c7730e3d402c6d3ec86773f630748619bba384a06d54441b4b09404c3f0d542c2515395d06c0797c4d5ea1cf583696085560e03b688aa85e09e9c4c21f196b569605832df263612442e33251579)
(br 97
(k 6 10 0x4186c0d80c681f03f7f20ea261039008dbc8ce3b1a0ca121d0106ccef2922a0ce5f061b0bc841b074da672f154101b0f81f4fd3f7501af)
(br 77
(k 7 12 0x186147919866d20f884e0beb8223e2f23e30b983e01c7d24258f899caa878c617aa85eea1858c1c92eca7d83cbaaf4ed2d0418d44690f3f036e62886d8c2f0980ba8cebc13d380fe34b18c491d16b080fe325855015107036023681d010fe3a3f0628b3bc978721e51dd41b05d8dcc199521fedeeb7012515)
(k 8 13 0x7f753ee1413016276a0bcc059cabe5bd8c40088c7aa8780589b98d20fa7bda86d6c8882e3c2ea7c803da335e27d97a2f55a5a08308c2dd4186da46e30b9aa878634709f626630102c22e75e2397a5eb697b5696822e80d254f7258010d2fa8cf429e63186e31955a404e7621d5dc38aeb18715d0104a0133731b002a21b8861ddb910ee360d6b837221f6208374971a709437512779153d)))))
(br 111
(br 97
(br 163
(k 6 11 0x43f43a0a43f57dcc5028d54f91300602009497c2875190042416206af56018496601290700c03670161ea3f4f9130ceca031497b483214a78e2d3050059fee2c18199a51af25)
(k 7 11 0x2f690ae067901ca4659b47445292f0d04d460f31a44fd0f101e8e3ee400c1cff4128387c82911efe060e160380ec243d41c3e47f9e34894da349f90938ea20c0abee752f05f3201abee5e2a41839480492affa7c721480c35e4b42903a3983275fd5e0615e060e018a4bda47fb005090f92d42f5caf83252b))
(br 88
(br 87
(k 6 8 0x7f60d0ac4e8625cdc27433313ed2e15a19f893164275c878e1898511901e36e4e07984dec1c492539)
(k 8 12 0x5abd85a5a9c948861c958725a1cc98183993af006af0ec4efe1e60c80f84139ec3ccb150640c4e7457876bd4b8d25a27179909c7e1f24993dc933f713d087e12f323a01172f44e86f29e00c5ca30157f174925003753f2645c990022eaaf25e19833d51b47252dfe03a2999171989d0f3359ced97bc20ec3fc8f7f00f85e41c258b82743395781d55168a816dc8788182d6d4f1345))
(k 8 12 0x73069280b9a43ccfd4413e4ce219cb0a27e730f31e710d159d30c065cc5c17cba305c73a611b903fb05256582fcbaf00a5e073f0974c03d145abc82aa889583b9d104412b49a282a8ba28773bba0280348abbc8d2662b9b86e09424141304c2674e43e4349c8933905034c98fc9260397390a4d22e8a1a0f6b53580e7fa06054bd0514b5105ac0f0a898289d7b0fdc825a0486d1dd72fa95ef53cfc0f1564fc37b02e1e099ef0ed4ab41b94b)))
(br 105
(br 110
(k 7 11 0x85219db95f9a165496e0778a0ee5cc7955212961682d130b524242c140c70f64b501c5a27bc68c85dc8208dc184200c6998311ac36a52605406345b05413a605819394801bcbf800e3fc3d4498329092d81)
(k 8 14 0x1642d724b064ac5581ae401cea593a56f601c0c155ef751b720521a0b0100e7413b94b15e2e464ff42685f67fb736a39ae59724af0c8d15674034ba5992018a4bec73af2b69082ee34ee44159a5857021e2a8130193033725606c2bea1882955975e841bd0266327722f45c147b00c642a8180e8b294500f1189644f0c0769050b00387983ee407516924d1ac302d605990e4a760401424ec05134b6971))
(br 119
(k 7 10 0x8b13730025e00a8d84290af6d3f013d81034bd9bc68027e00a5f1a3981e3fb618b2b0a4e60e9a4dc34b19f9690a290dc61291d0b11961158827a0303721d43d81010ea00ebe2c05a45c83d0d298105093435d09ea7eab92bef5263fd8ee365ac6055727a93013f4b)
(k 8 14 0x473d9d8093b313d0174bcc1ff06da5e9d9ea0815610fc0a8e05ac29d0dc47e50dd84f40d2c006345407e7a13aa79051e43a9f9b46183010381710f48b6101ecbc589d780660ee45c63af07a13cd0f424191edc9b86500c64a3410b36a7a25e8cb9c3146773ee594f2f4660a6eaf0ca823b1e8921dd18a36f34f9a4fe41434a78192911a590dbdb983172b22c0f33e7ea5f7014761c8d6f3370221579034375c8f40e2d0cbd459e40d036840d7983172d2573)))))
(br 109
(br 123
(br 102
(k 8 13 0x13f41f07e7d7dc63033862602048050919465649fa6308413cb0279662098ceca7d8338faffeea3f60ff024d7ad0a1de97a551d4ab962fef47a0499d7aabd60cd15be9f69a0982e0b87ee8127b8e106fc0e07898fe984f1300f1f1309f7e03c7c4ed4fdc196261eaa124cb134d7d7b05ef18fd807bda6b8c3fdf4642c3fb90c5e8793c4c0fc71607982c090f6cc252113e40709cb09f2421eaf61e988676f97b7e077d1911)
(br 96
(k 7 11 0xd81e9f603f8c55a607b4c2b5227ba355e1669aa51a06cffc19dd0f34c19630da4ef8634fb031a97d19e986e18b18642c1438e355f6a03c0f7db303c4c05b978c541df4c3cec02f8cded5ec772be2c13157134c9f6502877d30f313d)
(k 8 12 0x17d40261fbec66f98c36028e1fb80e13313702102e189c4c4fbbf00a86e5014dc0f9af3d710c44de50362a4f2702a4e2bccc6dc61981f747e50555e4e9a7a2d40cf1899b8582e4527812194f4cd1ea49419c376a0da092870aa5ef2c1c08d5acefc0dcbfdec8b59269d8760ca1c5ade8a865c354909286f12fc965bdc1c144f72fc9a63bc5b287671ac809594f70ed7e6f76a7a1c265631d2fc0f71b38c87e20659c9c44331bdf2b)))
(br 119
(br 163
(k 6 10 0xe9840a0bf42f83319772ce4013c30b395d09f3962f038e8f88a1107513590ea268a962bd140fc279786af0503e263fe177e0985e3a1de2c7eaf610c21e4f3901)
(k 8 11 0x72011d51607ce60da4390e4fc439b34d16807cc19f8723e2e867cb8b0560c3d4168a82b176209bb85e6517516aa419bac215892c31fe4b15b31d117c60fd13f5b41f3901f3165538c3e77836902ada34b7d06729a368142282f8ceec25a0a86fa6be83e09a69caaaf42ea7c9dc3607d3e77dd42ab49c61f23b9c61f29e6df1746e2c758c7505ab2450729a56221665e598dba82b4d0fcb6f52c974192eeb41a685f23f2d0bbf))
(k 8 13 0x158280e1568207d9454e2a7a0ba9f62a26288b383ed3a83a38d8391a68147610f205f43ff261590449a58ff811bd208681e45208151efc0c8554405aa22b158313555e40a408e4eb5d00f5198ee589eff16008669e6198eba810bcaacb32f4f0cd6e2d06656610672e1f510f01fba1f056fe01498fb0e42d7f00d7989e628c68a27f49211583471441a0ea7c9f5106a681cdce980fd443dd47d550b1f43eaa9d47444b43ea7d80fcfa34748569a093e8d7d7547bfdf)))
(br 97
(br 119
(br 117
(k 7 15 0x342f91a63a6e02588de66758d9962674fd002de61726e02923ada53162687d01470ee8e36ea194044236c68da5a4b8db1a07886d972106d975c8788b9210b8d0355e715c9e98a8f2bbf307ebfa1f8e8da52dfa7e21dc6c15808a8b16d008416d1d8b01afe0eb6804a4bcc238da3a17c80c58369f887acc065e7602cea6d8f358c7712bc8f0f2b0127c9)
(br 96
(k 7 10 0x195b72445b69d46e00ee4da723a0da3682a480f2f47c949ea83906e8ba6c927c729e37217366de6cf0ca3b9203cc6f5b4a469a5ca42381ba81eaf02f9474c83eeb3cf493d2bc5ca0a495e4832c64fa29d50f0b17f5a169818b36baf9301)
(k 7 12 0x13c2a0086d8b579798022a1cbee481d4f3ec983ac98e84775498081802c9166ae6dbd0026db33fc59480215df464d98699202522f46d9233c064c4c1f64f5407ec98081fa6d2907850fc5ffb91b8036646b5c9f8e482837997e4a4d1f540fc0d1d162bc4e4c07a3e48085ce68def406367731e0e2e438a483c051c3f13e98e6b0d05c9293d)))
(br 143
(br 117
(k 7 10 0xbc1d797f0721586b2ee4053c8a4052f1a416b93d08f2b0f15c852421afe3283c14b2908838d1edcb6e4823c7e4e3e3a0e27a2727aafe83e23a9a38b244be0972178cc7ff257f4330f8eb48bfa07c74013f9d70cdf40f8e8321501834775)
(k 7 13 0x6e3a0ddb5e41ea38150f16907a8f165084761839301016b91d20c07c928e9e4241589c2ccd1387c86907c93842a38fd8c100bc88f071d0f92b169f82f1d0ac060c6683a4a1f20043e4713f6916cbba98a050191b751d09f6ae3880c28122855ece5e2bd9c4c0ce68164e02c3f63c1da40d98a0bafcd388ea0dabd7e4130b2725931f))
(k 5 10 0x417111e4c215c85a1725621c90d69e338781e7fe27f686f3838d75471bdf)))
(br 106
(br 119
(k 8 12 0xd836c61786efc1c406cc2f00889dc6d18c525e611e34bf1d55fac67e8a3b2dc90b939c90c272c60e6cc1cd9ab96ada522686b6dc94303e13f4fd8db44f30367f7e17c8827e3eea5b7a11c7236008da2f631105a0083687cae8f880187caed09ea3bbc58110f8588213b91ff03e0a2f55603f93f70f7f327c89da8bf3dda8de60fa7c89e5dc8589f81ff2f07fc4f36fc27c9f88ee7657dc93cb91df24368a8e09f665e0ff898fba8076f10c27ae2659c44c2a87cbc77133b0193)
(k 7 11 0x79171c5a43fe114fce32601926bf24c612d03712f43fe931f01a4b5b40dc424c937b389f8ff8fce8498186869857790f9038b004c19d81c9a397e3facc174b51f948d18cf25ac206e22f93d77))
(br 117
(br 157
(k 5 7 0x9c540c5f5054697b23c147c2c5f50b47c34819fba8791fb9)
(br 169
(k 7 12 0x1a10736e406e495ed21b71ca40f5cc681e490761b8a5a1b4042d1d09f8ec61f2bea2fa87627671c232c62fa84ece1b8d0835f198783252519645e63b02eb227c8cedfad720653b835f1482777330f631044e3b67d3019270f1037620ed65df74192d4b50f1077624f95927872d73)
(k 7 12 0xb62c6afa82f3b90529fa792c5f5fc636dbf2d4774108fd59193b0322ff5f91a41119b5277318c384658dcc0ada99a324123c825e6668fce64e3608f4f57859cc197f76f305e9e411d064343342c7e73197dbf75)))
(br 119
(k 6 13 0x1f20d9f4575234413a9687fc1683cd349618bb92f51634e4c431855e1f3160203f74f76b9faa2f1434da87887fa0a9d0b22c64a2f84cb3ae62f5253a1ff4589b1a30f3d9207d3b939)
(k 8 13 0x221fe9a4c08968a9593f4ee48a91703c5800cfb0e32b207d1920e9de9a6cf03c59b97a0871b7a9ee3290422106f465645c5eb291693235a65ea1a7bda9e8173a77aca8205c6f7a76023925a8b16572699bdedaa79260b5f466d30bde829281ce690c4d0e5274ef457ce8164c33514fc05e27cba303a0bf3784ff51e167e399307f4607f272f3f152d4b5270fe3c2c7fc0c0324c091ffbf771f)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, true), (162, false), (177, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x200000030080140000000000000000000000000000000, 0x40249709e00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, true), (162, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40030100140000000000000000000000000000000, 0x249609e00000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4.result

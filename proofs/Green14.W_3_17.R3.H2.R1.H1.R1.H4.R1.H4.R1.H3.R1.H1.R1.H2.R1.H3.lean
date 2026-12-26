import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificate has 86540 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 189 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3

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
/-- Keep the higher-priority candidates in each lane that has any.
Else retain the other candidates in that lane. The outer intersection
makes the subset property independent of how the priorities are computed. -/
private def favor (g M pool priority : Nat) : Nat :=
  let flags := Nat.land (diffuse 9 (Nat.land pool priority)) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft flags 279) flags
  Nat.land pool (Nat.lor priority (Nat.xor M full))

/-- Prefer the central interval [85,194) when breaking ties. -/
private def band (g : Nat) : Nat := tiles g 0x3ffffffffffffffffffffffffffe000000000000000000000

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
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
  · exact hp_sub i (bit_and.mp (firstPerLane_sub hm2)).1
  · exact hu_sub i (bit_and.mp (firstPerLane_sub (bit_and.mp hmu).1)).1
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => twoBlue17At M u s.2 d) 17 0
  let m2 := firstPerLane g M (favor g M pool2 (band g))
  let mu := firstPerLane g M (favor g M u (band g))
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hp_lt) hj hy hz hm2y hm2z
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
    exact firstPerLane_uniq (by omega) (lt_of_le_of_lt Nat.and_le_left hu_lt) hj hy hz hmuy hmuz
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
def choices : Nat := 0x10e0204a160a890441a06821e2021d0ac160c0c09c422d0a7ec1c29037b85a04a20e3f9ea0e0c86dfe1f0d4204afb7c401f2267e09c5aef103e85823188a5ec2279bb5e81877079c6ec78ba056281908466e91c3c854dd6db944830758e46e3d17b89cef06a8fdd4e122371c8751d36876d120b9892346b8b878454311c86b838971163e2a9286ce069b513635263613cd03e2c1bc8927908facd6b191be4e54add989d4f9750aca2f14d844820291725226964e4d95032d18c4679c0e8d25f9dca0983d23d6ac660961224b629a14a5f639d8b6c851918fe9a6495110922d1955ab6579a8f25653af4c6515e3398097372ed56a13315cc0ae589b58667562c8deba5a2f8e662349854cb3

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
    trail [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 279 (0x30000100000000000000000000000000000000, 0x1249609e48000000000000000000000000000000) :=
  (br 120
(br 162
(br 139
(br 171
(br 195
(br 200
(k 7 12 0x2045f9481891567b21f25eff625823026781cb450a04a4b2ca0a48a14a087c978fe8671b213bf9d0969b96227113501fea647dcbc3e4593296bc896228456f54b6707c8672c9c8ce59e92d490bcca629945efe62157ec4a3349c1db4855986a11175e4ff67b360f70c24845160cae6199c1399015903)
(br 189
(k 7 10 0x4348d0233805c30d4be507c8ce4b4081897a9365fb32066e30d1416b30066e6210c1a960d48c9903376b1326e03e60a25033d908e972bfd87e26a1a021fed94f20d1364e163da6d3f32866d04d403ee7e7326e2f50311d9)
(br 211
(k 7 11 0x148500ad216e7839381304cffe3e4fa018b61401a041c1b8189302e2264dcb5a63c6f25807692d07dc521f2d60276617e45e2730a6e620971f207c8dc7dc4c258987e86ed912604494b69d11665fbf6c86a49379689b37031643349813442d2f14b11)
(br 90
(k 6 8 0x964e9a476254300a1fa59e79a43dc16ce88c49044352c11810b17f431127457cc339b01f20d9f2312c9f0297ba80d4b1113)
(br 79
(k 8 11 0x4fd27f24c927d2e7cd0c25e48225a5e200802649edbec3ec5aae5982f1376ff0dc027f61b8f203d37e0b41c599b9885a4b00b0a16c99bb580613b7facc03294364c65590bc524440f70381ee0703ddfd43ec3e8fc41c0903a19283f74301ab27e2bf0501cf106e0e3785e26f1e59988de139a8341f2429bb589d270becc7910c364c072b90d6405fcc168385a59a140d07c8b41c9c49119922d07698f03e485373106a6f259690a1f2429bb58427906886b22184d240f709d986f4793894270507015f9)
(br 68
(k 8 11 0x408b5e5862ca161c35999a21a6cb946a22961381a33017664cb26c84ecc0408b7f8d41a16bc9480ed10b5031e07cb94042fd7288a484796d287be500764840307fa46424d8bc00ec939a9981f7a51aca479010f90c42f20926292705003d2e5004d6cc35fcc08a0eb301d900f7a52d00bc88f3596804cc0bdfecf2021f2168c4ca43316cc2f2140e4e0a1a08a0ed285117440316c7866e501495f9)
(k 8 12 0x86d207b9c90b6a125a462761421f76a68ce8920d2fea6ce43912d67a259988bf3707cb5cf8982d0b5a42d6b9f1a49da20e1ec1b26b306f0a621990a290d0a43e407429bb5837a11bc6f9371684e3ee460fc45e243cc9b8186f021683e4be3c01bf8037910a2966072709426128397808c3692cc9ee599267d44c1fb8fb84cfa8500603969b85a92d31e05e4a690742b58179839280b932c81da41f51e4920375130102737b3315f94f5)))))))
(br 200
(br 105
(k 7 11 0x1142741114bfce5168452713eca07ca2a0ecce84932a2807d76544e45f4527190594945209942d27811b46d6517fc864110486da4e044650fea4aca28aa208833fe023388a416908f088a41819b0303a4a05014352b89206ea26028950c20dd67c56b3dd49c4a1d61bbe5d00307ca6c04bcd074e0a8216524050f9452f)
(br 114
(k 7 13 0x89a83a28942820a0994464345d2c81826251c82225868b23d03b52d4a14100d14810a11ffb50313af94f70345e138bf643d810b3410d4b01eeb2688d60b348283dcf40c089a8bc0fb8282c343d03dd640e7dc1fecf2067a19cd43d59819b806225982c2f258286a7bf08499a80cdc591104c8a0bcc30313050d406327a5e209872321d0130d3d05e26b20b7a2a902525965)
(k 8 13 0xbc13d08bc328bc3406aafe6068410d553f30765e270bd57a40322ac8450c83b452fd92b87c82fed104192f6d1b28a5d0028a062197ac845492e80f9454110d92690f5c4169ab593827432f154191cb6802b2067f6209142f4307417c22288a879e10c0c49819b83e46905a4e69a217a1de9fb9281259554fcc24867644906a58ca5a24a4c0db4651943294ceec8b43e40d2480fe8bc43c52401034512595644401865fc07ca480d140c8144cbc04cf40c5989a799f884b59899661ee178b34ca7e207b874e9b34f771026920077e92aa93690829eecd3351455650b1f)))
(br 165
(br 105
(k 8 12 0x2909c6f651bc6e8a12ab8b67465028ca33d7ecbb20696cf80abf0f5d39e05c1f237dfe78fb83dcf5721445692d2723174118491484145bc3d37d9650e4528fc8fb8a1773c211f5372319d149c6433968842d79002265f9199879a503ecce7e3c8087c836414070c6f9289fa0b921a968697932e9169ba226c9e837f4868c30d08ec8085a4f509c7f69314e4fd39e6183eece229860bb23a83ee0a45993d3703)
(br 186
(k 6 8 0x339650a2904f2632ace785a4b4f19cde00c4e4cb3ce26f645a4b1b26e061c8370305193d)
(br 114
(k 6 10 0xd41764f4841bc5cf5e42c8f7644be50d10a0a1d074ec5105f70182c291da817882c29c8bd6f0f52c0d0113332d4721c8345a7e08c5cce688132f105033d37)
(k 8 12 0x1e4b40feab9d2f21f23f990abf2169f9b8b2290d1145e42afc8660d2ff06e2d932ce78792d069f8960290c0c5e193d0841f200dbc03673709c5e19333fb0cf792d1caae00bc87c80642afcb3ca13f370a4bf24297f93d9e1a7ee4a02c3bd2bf0c9d2bf0c9d886428867a9ee05877a4324a12b453e0c87b7a0a260327af208424516503bd2bf2f330062145084243d65372145205864242f590d3f90841f200c5fec9fab7872ce6e077a57e190161de90c928321d39333fb0f25a0fe83faae14bc87c88567bf98161cc2afc8ce7e6e2c8a405850d3f723))))
(br 205
(br 186
(k 7 13 0x27cec8709a7a83a0f70c85217a8b3b30e76149244dfd429099f88b249149c8ca3e9a4324e0e00c1b2632ac9b26cbc8b266921ec1b2613995246559cf1cf07ee320361cde06d2924b42c869252c49814f014133f1092e27ee24965669ea1a80502721267c24a0828924e0fce7287249008030587d93d)
(k 8 12 0xf72f414043a21c931e313b0641ee1d390e43a3110c7e2069c8f40413a18524f51f8e9fd85e80a1874fdc941c8e82d5e998521a4387cc78b30f92ce94de620d5ca0144a7efb21a2cde43e4048c3d07e401352104f75e9f8fe89efd23503dc3d05d901473ca1a0e63c626736094bfc7e749243f24cf98ca16bd9fde787e17f8fd7c4740687de94bd0683ee1f27e0657a660d6f1022d690b406ea28914824e931e1e80bd40cb27bb2420bf23f790fe47ee7bb29207dce91a81ee841251be5e0bb21a0bc940d050f90107))
(br 190
(br 115
(k 6 8 0x225a43ecce84da0e89b22296098c4640144c8612108caaa6d0f66d040c5d27bb3c9b050764309d123)
(br 187
(k 6 7 0x111b82fd371a8b83f7171881ee43111f700acf3287b82286d20882fd3707e6129b35170d211233150411432707)
(br 133
(k 7 12 0x50b144c3a190dfb2378192c390063e0ccd9b246260c92a7b8ff8ae2bb78af4990ff9cce3395c6cb792e7ddbc4e7cf0dc977a7e20bc8c351b8467f33601847b27ee075041ff13663b2460e9d232063e2588a7bb883207e6d971233f704c2319112d476191a36a71059b1f705e26430141210bb49c8c02818a7052f4107)
(k 7 13 0x12ed48f1f23cde7e2088fb887378b3e4c01590294c87889c447ee3ee118293f71f708c5fb24b4f77126c6f2513dc7da4025bc0c478085d2320b7dbcbc1c4309ee0cb3c0b3e6460036a3d059b0f8ff81e9282b48324310f3c0081852119065d416f80978283e18439901782808990cf4578531))))
(k 8 14 0x180e4e3d80f442d5282d3f70cb784e6e2e26cdc9b1700c440042e6eae248459c2d7912422cd9b806229eee22292c0f72d0aa46229281b4892164248a06161149c3324978aa5903072fd21c0321136461180e8a3fa351081619cfc7acf251144e461b4421227070337019232708cbccc3781889f890e16bc87bd10089ccc070b4f71e1e44227230861309139140f445f9a9e45a918864a138381809b80c9fc882433f7250bc0317a083a6c0213f77103939b8cc274dbc89eae721f3cd48c5c2d1e504065c40e4619e95149c6eb65b4455903111f7))))))
(br 87
(br 166
(br 189
(br 122
(k 5 7 0xab61c8c8730a5a864393a827dccb5f082898523ab8414c5d10b)
(k 8 13 0x18a10f14b28a3642e7ee2a964bf424690122e597570cd83fe098f8325204c7c0b29b50192913429c84b1305e885e4543114de830dc92122485ca41d9c0d9388f27254c43c6c9b88fad07dc64215b4b51ebf21474c676c9fdca87b58361bc792ba2f60c2865a21817a2ce9600b5e6b629d0c267f6258867ee538265fa7bb51f71365faab04e9cc403bfba54433f78f00eae3d8dca40ff849c8c809a80702c321e22c8d642ba1212aea26349d50cbc1c90c0e424e09d754207a7ddbc4131cb7f8439079b33))
(br 167
(k 6 8 0x914a488606724a404c97b6703a160e87243331249720f24059c1d5c1d157b20d0b062290b0e4612907671f)
(br 79
(k 6 10 0xd41dee3c23ccc8f357b2544a9a8380ab8967b12a2615cd41c046c0c95f9950f10a1710ab90cb4218b7872610cbd6416abca809a84b090849c592f336b)
(br 68
(k 7 11 0x3dc78f64a84e4107015718e1e4b3d8264ab0c1c046c42884b401c9f745582ec82d2903b08080717e584274d94968a12f17f49c0714cdb787b582903cd8864183978856b0393b388f30842d65e01c849c6f1708f60f36660d81d010a43dac09c156c32358ce363a3e0c90a5505137f)
(br 57
(k 8 13 0x7b1ec020f1e12cec0107570420f6f15c52cd03968b207034a405ac45005fc7c7b148c41f15d2dac0fc7017260fdcd4a422ee88bb2b202360f813991489601572cc7f84258d8962610d2c2d0f10c5202d6058fe681694998133490c04d41d84430f8023d8044c4b07805ac3e3f8d66a9ee3587c011b9f76f107c3a898df084b3d8046c1fb9bc3c02d61142c7f343d9a87b350f65e669f60ebf20938a24aca2882428020da4ac8d60121451433e2412ecd9a83600b58161063c623a3e137fd3)
(k 7 10 0x1b04d2c0d86aae262b83808028990d2c039680ece1e10e4c435910c1c05ac0ea2926b304e55fc13671f09636258ae022610cb4be114866a47b380838432d08ba61be6a583fe981cb4ce1e1174c590bca7346707016b126b37f125260e864a42907671f7f1))))))
(br 146
(k 7 12 0x3f092783e114a526020a53c3905864240fc91cd8683d3f701a12661ed14d484a108515243c4090d6bd059b214168a1c97aea262f5d41f3119c1ad6324e8ea320eba0e8861f8eb380771118033a16823881fbde692183f2919e4c741dcce1ed70a338bfc459d05fe72cd190727)
(br 161
(k 8 12 0x7f103c2d39b05a0eab8f8ffe5f70145044120583c3dc92041e368a921a89e224d918230906a473613c449b239f76f106a11136ff08094fb11e9868fe118026a126f88e6c009ede4928aba2780b0d3f075fc5d50cd942810d43d150407b58e22288fbc36219048a1f91b59de1b01a02170d43dae7ddbc44107517840f467bc2b83c7432d79a1c9047b45072700a435f7063425dcd034ea03c0286ba460bfe85041707c80a1a02f09425dcd05c2e9a8083ef81f20f452f)
(br 151
(k 6 11 0x1066c5e04e549500a783e7e12138865e208bd54352858e3504c161a82270d4bc24315150c953e86a7d011300d010bd583c2d74f4308b9ec273f1fc1a5d0750437271fb3)
(br 181
(k 7 10 0x1a4f42fcaf4b41cbc0d9bddd42e84906cc25e883d350102482239226138435d2f034422e9d4bc4e6606acc13346f72694130bb362f1397f85e27cf03ee8f013d352307b920f0d9de1f8ffb7b8b25fa04d3c699e87cfd9c49092aebdc904f9e4f1ba50011b1f706da71e0b23ee03caa16f4430041c6f3cd90782619013d3545)
(k 8 11 0xe2e858482ca943c5244210a95051420839383eae8ba45931ac02b24601a0f903485748c0f92c97d1424273a8397822969087a1e0f43c17e78b83ee7d1dcf486f41ff8bdd145e598f49d2c154bc8b26229be2318514bd6417fb3cbc1c271be4136f2f314b28a7a026a0c23e012486d9b33c24344c2cab8b202005b41b30aca952514259ea4c9204a19381ce7849433629cf44e86368939e1b52584b34f1c435a13d454111))))))
(br 122
(br 111
(br 114
(k 6 10 0x258643425828124f3a8cae80bde7c122ff05550e1050a4667c2e8287e80a12ea06028032c8a4156aea5e1d824810a4bc0b617e13ddf07ea4b2f3a7030541)
(br 177
(k 7 10 0x229743682574343aa88445d1073a1674c1eea3ea8a92409c4459d1748a4906af981233a28147c504053a8b28a5e0c83600a56bcebc43586c14bcc16254bf52e6b21d2a1e49a5585bdc228667455bada90e1b4aafe812757f16fb1b412049d46463f0a049f5fb3847c4ab5f3b56703)
(k 7 10 0xa7054100d0305092ac1f235aca288a0f10d574820fa914bca72c81ba8056b1880ba24e9b4aa411d0833a2f03a5905037500c4ea28fa8b5029780082afeac0dd57cc41082ea76090bccb5346759d142da0806c21640dd4147c46cc75288a0d0f11b48a738f41e21f5090302435d38291405228f881f2a55f34111)))
(br 99
(k 7 13 0x3c920ec3aafad4e0eaa967361f96c47ab9ac091f193903c411669387e5b324d6320607f8a1ee3e8fc2c1fb79844749b5b412903a0d87b9482e0353ddde1b1fb33107b3e0eaa83a1f52fc1d03759301f0f72d11e7fa0e868782aba87b82c1f1d030fcd61f1929510b21604504b20fcf8221f931d2f47ee3d8f461bd111f46c6127b8fa3127bf782c7d1b1fb345)
(k 8 12 0x32510223a8a07b81b0fd1d00627cbaea094f71ff16662511487f64ff4781f78c8a2148520698d98c8c55101432521ee1140ca21f886cc40f0686ca474769d43a8a00cf4526216e23e02c3a360e8644400c16144501858a231191f100c0a43c964a92c0c16144b4e8b685031d0c4790683f27d2729016bacd846140c64e5aceb2a85b3d9b07a223683abf61f31b16c323e428327b367206e141f1902c33be03ea121603f47c363a82520064f0a0a50a9d07dc7143dc160a47c5b428d8e8856b0f8ca883e00f14b21603f46c0a5c4fc5f30fd1f1d45b5)))
(br 115
(br 97
(k 6 9 0x611fb580eeb27888cf4119e846b29e0063e2d6b5038956b1ac3e53b15fc79c114f0229621fac0c327a2612046196b5107cc469b581c0c078859037527cf8061208c5c3aa741139b)
(k 8 13 0xc43676008384c290983a8a311f0c4520fd5cec4314838990255c4303c78089812130880dd31f9840c3f04d9ca429311f0fb0018f884b5806918c4bf21d2d0c24c50ea29d82b9f81838826901e744134cd80eca096d2cf1f10399e678fc90f533a1227a2031bf14a28d8291b3b036520e0d8229b0398a651bbf34408e88da58984ace8984b03cea88c40f290674a898381e524adf81b59ce194ec1d718723cafb06b385fd9d012499d67529f61c4c0fd1070e8a06b0c8f2fd032b5df76713030e28a61835049500d9c4ca409311f9f))
(br 143
(br 161
(k 7 11 0x3587c09b282e3ee4607d4353624a280e13651903e0bc7839683c0b83dac3b1f5b0e23d0d9d808c7df87a2e260c45c1ed601b66320883e42e0d131fa1016839e9ac5c3b0c5acbf168387806b88c8e219071f27)
(k 8 12 0x3e72b5074ec07d654a2c878a48b520cee85040fcf8740eca076cd0a2483938880f9cd097e1c4e4ea3f3e08a1e2411157ecb3e325642ca4809b30d0f102504cb42222627d143a08c0911a104611bd9f130253e3a83dc508849c5574113f7a112be799ed24e0e863281f130fb05e09ae9e80f9c898482195c4c042f034640d131fb32fe16840f898641f452fc3ecb3e0763f66852731))
(br 164
(br 111
(k 8 12 0xbc689a848fa89f09cd0bc57326f4d61282035eca168ab9a20eb44341d15f4463937a14b591868de80d818f7b0701a450f64b0d090f134d0650ab8054b0d03e3926b4541032bf25e492ad6ca22228bc2559445ac7c14918465e23c79ca11f503411af10aef6df79e120923eabf2e74509565bf30c773d8f89a2ae3455ebcebc41f0c41eef6df603ddec9625e38c41fc367cd0961a0f92ddcf631d96fc32888eaf60f92d7e3abdd79d7883e4b0623ea228885eeaf6df62584520bab2462f6cf061a2cb7e438ca22961f2f31b)
(br 106
(k 7 11 0xf77a3d8f87b07124209247b339397e88de8f20afce5fa223f261e4424624b3c9e27e7567ce224387c47910918962208ab9d87e3dc781110bdde83e483a850f8312f30eda84b1d32dbec4b3f73b0a4f60e362f4d46229083413290a9327af309c0741e7116b)
(k 7 11 0x6c19bd00d8fbbd0457e376a06424b2b33b0098f9f6885d0ce48225a08df938383e0c83f42ae0fc081fdd1a9a60ca788968d60716c7d041108f2d0719ccb0c96b58b84e428dbd81b0f9036ce3596bc8f919482242bd87bc90d9d9677a02e4f0ad6620e8623f09ef4270b6ca27cd12c7ec6cec13de8382f3f51da4c6d17ac85a52076b43)))
(br 80
(br 199
(k 7 10 0x7b966291d074511907461068c8f9c803e52b672321c8eb5807b968183a0f8c948271d31b50248a34824d1451b02403451113e3fe0f716e7455d123064d218acc8c193a848b227d583e5147c4c22898651f92e8eb41750527b0f900d65167c491f9ec5122afd8d907a880ce4850ba464519292707)
(k 8 12 0xc41d510a42731288f8852139883aa20060a1f53a978a11f50b26a037509131b1940f927012ca26220fc241a9093819276f948019c93a880b829c50219090d4d1032f130700c9e003108fa9767d4232120ec26b6084b20629052f17a178b3c6ed450c2b5828e3f5884018c8fa80d4840c5247bd8cae839380d0dda8321d6b0cfd109149647a260f79fa223dec52519f0a21f22127076523))
(k 7 10 0xa21f11185b69144463ee02e5cd8859b178523a360c96c0fb2d8fb89b69032469b1f73d07206290b6ea2d5104e1ee86311b3b021352704ef60249ce40c7b5104ed28601464139cc29483807272b84b093900a3202ad948010783a883a0743012321d316b))))))))
(br 143
(br 171
(br 121
(k 8 12 0x42120b5241b08ac87d8d21bc7e2d693916e5e378cb8822b71189d080b9080e1a12209ca57792482e428a088ae3ff23074d20ecb3e088420384434245b81d842e312f00ec214792462e167245a221e98b297c8b703e786d0903b48b74f01db5c49c5d08b0f1208691e068b804842428c3c482f207ca48011b214502e422cabf42cbfb8087d80f9069f88624219d099781a0353e4fca74f2725)
(br 109
(k 7 11 0xb203e181f24d85f20e09b7b86ba8b7170b285a115e7c3e51417cb280f864281ab2497501d157c0da8c3e41fa58bc36cc06d5eccc411039368513d4579f076b164ad07a3bf1940f91fa8caaa92b303409a2a484a5e65590d7b2b706d5ca4ad3684c2f94fb281f20d3f07c9)
(k 7 12 0x1089cbe57e42988215f18862268a1883241c8f3c625f2ca368841c9883e0701daefc9d09b759f1283e48980d68c1a2e0688984b4570f9882f11fb5181f24be46422822969293d6845254d0bcc951d68277109e8cdc421781f28a367609eb41c5d1789c274f26c0b878bc9241a273701f20d291161a3e073f11746423226c641745136324a26cbc36c9022521f0da113b3)))
(br 161
(br 167
(k 7 11 0x5f2161a168612d371165a1b7a138b413f51e3ebba0b4623fa37077a504343c5d0243405b5b288ba71dc1b317116c9fac21ac7c4bd4bcd3068f20de903405875dc2317988d8b60b6b1fd0fdc1e0bcc46c1d05b597aa087c8c20d8b31e6175138163263c57771b1d49)
(br 172
(k 7 10 0x764318e76b62d84e325f216dcf5a2d9d81a272d03a5bad05e1b680d3b05f21b2a0330e76069042c0f907c67d5ca0d951fd2540d2085e18985a2d8be4b7e70be4b6b4b717c8587a64c3a8c2f92f121c311f0be68c7f4ed940d0826a794503dad3f30b6941d6d27114a323208d74a6d6537)
(k 7 10 0xc90dcc4ec0d0b0f07416058cb1e0e10dc40fb3bbd23c9b08b0895bd2563c3c4efc0b02c32b0ca96617c858d87c85b310138f4f7b32cc6c131058e4fd870be46c2c3409826e32a1436626361a61a261b05f2d631650b6700d71034dc6413c344e65192f90e2724d28ce25f2b60b2d1f)))
(br 151
(br 133
(k 7 10 0x4351de8b81e7e0e2bd16c6e8c2de58b636af6a15c72b62646ca316d3236ae9ea765484d8dbb81f13d0da18f22f57a113011369a1460d71010392f14f1be40ddd372d190a10d010a1ab41069425e362622956a3410dc9c01b6f9aba1b12f07d422410d3b1f)
(k 8 14 0x16d62f91377e2606cbc1e5ea8c5c1b194be42d2ac6d6c163e1ac5aa3170431b130102c2042c353432d597c8fcc8328d63272260797cca84805d18b8650b1f003404950c0108c3c0d1f5b2f07d95542d82ceea3218782f91ace4bc45f4303d57462e0ed2f25430e56cfec50e4a112a189808360d97c8025a8dad81a650b1f091dc254316c16430f017462e1368a0b2dda82f22a1929421c94e864a260206c4c2f90b1f5d3d26c6b2701911b59788d7462e14282276bbf85))
(br 186
(br 118
(k 6 11 0x2765fcf80e16038e8710b06484ce88cecd6b60597cbe534452c8936e0b52cbe44b17c89c1d0c5510c249707c2cbe4258e86439e740e963b99c7c2c0bbf9f13)
(br 102
(k 5 7 0x25ecc529b56c6d1d4d1275a2feb6149b27d9a284952a789204f6cb8713d6d43)
(k 8 14 0x69a05644d3c4d02c3252d0898481847f4362607c034396b2a5451437e40809fc0b165677e02d65660336499649307d660cb3216fd5c930d56405140c8490c1902dfcb305cd825aca9684863a83f663207d3dda61612262047d362054a40978a7875190589a5c25343407d9d44c2843ec1b7513090c22f107f2c36b2a545490f100e3a2d82c55498ecd8a1132d800cba684c2cb70384d0c24259284a1b8da134b5f9ff9f980e89d2c18370d97d2c1bc99427f64f807c9de9d0ccdf9255c0906ecca193014541)))
(br 191
(br 121
(k 7 10 0x461b9d04fc787d8483e2364f918981fbaf8f886c494985f21194422e12465f20e2963606c4c1731da6427abe2c8242cc788feef40dcc96386699244535c93d01250ae272109e4a0213c485f4b0b825090d4c75f31ee57404f40e85a7727210132e1b0149b7)
(k 8 14 0x1927850b60b4f0743b5b2f59196320f89ecb1fb13d9672b613d43f64216120e87527a858f84f87dd464e11fccd106e425d42c591d9d3145ccd802b91f190e9c8d6479ac8c852ccd9b209308fdf8980fdfda827c3ec7efcecbf13eeb3a17c94939b39130832109548edb517675fc9b5b83945d7e773bef2e6d46b9d1f9f0b2fc130846d64a31ad6e3f612e3c53e72bf931d0b7ef7708efc3f60857c23bf398545))
(br 121
(br 201
(k 7 11 0x477008d8740f89fb95a0b230bc4e091b2f9009750e81f602360e918985e908fcb4519eaf8772f62914bd45848924e362c8594c87d8985f3fb0fc593a67a024a0364a0222c86242fa586e027a058271b2109c06cc610e8364e08a4b2e02936e22c245f22b51612659f1048b164be021d2f251c4ca6d2707)
(k 7 12 0x1c1f9deadcffc174dd2c2e0941c84bdc1252c6c5b7204e84ed2c8849405142e4ee4209a58d82f9215c80e1a5a01c17b79f17c8580eb72d81b13a11641a5d20845230f4648494042412ee46cb92d01b13a123cc0365cf7b42ee586c0d975512e1fb2dae81d97452133c21455925012f294b70946c1b1f1210ed1b4b0936e0f88380802038f46c865c076d27))
(k 7 13 0x50895141f03c66c4b93d2c3e2587c3c424341d01d14528026a02e7c4a5bc7ab07c80b4b0d0941064b60fc74b6b20e8be41c678742619a12dd9978855b0652e4fb3270c52722c284e65a2838738b6d40f462d8742ddabfe96272131b06d99ca0f95900f1755b14e4a07881a26ea322d83eb3e160d7741f27599e281e2cb450921)))))))
(br 133
(br 171
(br 111
(br 114
(k 7 11 0x1a20fb8b842004f5e4bd3300c47243db6484db01888356d80998ce03819b8d94250a0832f208ed8a1332f15f29ee00417840507036108c231d152048fce8812239f12ba8390ffcf81e24a3212c0d46dd453cca0819798324b019281c43c4948c0f1550bdd47e4141ff5c841b501eede2bd3b03c48229cbef165e0a5e6209286a0888c1192c162c3c46887fed48b052f1f9a10d)
(k 8 12 0x15c494b084115baaeda788202c18c2c903e4b2373e0881c07ccf8d81f2c23a0146e15141b8440c23001030512838436e11c90442ca5add2423210444200ac818d8d1458452c00ac88407003b23fd20622c7c0e3643c44464a13a8d1cf5d0c91868482cd0da94e0a00fb83053b05d8f105cf2301ae207c8d9420de7e21f70d03e46c169caa3e07c9eca7a1b70678fc97994e1f6ea179a3c42f30e3d63983a705072f))
(br 115
(k 7 11 0xed0b503b0a0bf8c3360ec47364f87a4a8a3622a6cb509114b5091b0068a41b1ad09b362683d250f15684946128da2908d1094d841490680dfcfc0c9d8ce3f0cb893a1937c80d5f12493a36464a1081f26149b74f)
(br 103
(br 185
(k 7 10 0x1181ffc32509a4af6285e49b031080ef7be07fdc56a0ff92a783e0fb8806572503d687b0719e0e3fa22dc56a9f21e95a1f757a9bc5c4af50bcdbc6d4179ba9555a830799162c903ff633f25e601c0e5403ad0e31fa1e9347e40fb1ff1f72505)
(br 205
(k 7 10 0x460a8fb3b0444614a3ec3feed07bcd9c8861087b83d9d115160a22c250cad1f9ca7980a0284e7e1f6ad1ff2517a1a1363fe9e2666c16c4004fde3c4307b9fdadc84284fdc1449069483dcfdc43fef88a7f13d6829e0efd47f4092526caaa7990507)
(k 8 12 0x92019b8464e27b81c791f7010066e0189dec44a50f3366e1f8908b83f1039b69e0b82f01cdd085eb20b624d8a11f72ebc9249b032b445d382939b85e79248aa594d93600ac83819fb082300db24a00cfcc92269847fb27209a8b25051f74f30143f290f8521f03f5fb0f127ab4fc4e41fafd8bcd5a17dc47b267819f88118287d8fb928ff88f4f70fb8114f23c953f10867ee268f8fb82d88271366c14494f3703f13f78f211320fc9480f123459fccd8de20fbf0892d94f71f3f712b42314e4e098b05070d)))
(k 8 12 0x1369a0f70bc9b035b8e8b726c0d340d8287b96e06c7f36063a4a1b86ec2015847dd923d883053f300a060fb83f5a5b1fa05f620a2bbd8fcd181f7610b40603e53dbe41828fbd185a033708c0d2f0140c046c3700e6ec201dec3321c91153a072187b47a653d44a1a8dcb43dcdb07c948ddb9d88f11d8d8cf255ad1867938d82d25a32799082d2909c3dcfc1d09ba141119380da7a9d8571b0b68c9516b4a31048a365191637420da586792d191667936bf272360628c1692a0c6cf413dcb59e4a3b1f7230585))))
(br 151
(br 179
(k 8 13 0xd25c81464197785fbb9691a46c5199d344d6912efe58dc92e02d8d18cb88f80dd1ad8360de7af60c1e9623e33724daf49b1f4db501b271fb16d3413b484e337226865fedc6693a0c0f92e7e79a014f43f1fa08a3e05b14b9ec7e40ea285e70a28fd81f68a28bf346e8c1f23f4be29e373d84e0f97cba687901834dca37b0dd560d9701ee2fcd1c41ee9b17a08ab07cd6a28dbf9d8068f9425b688db382338848ab338f978bd059b4d0230d090340f70f9b01f34e07baa8350f03ec05710d9b2fb913)
(br 177
(k 8 13 0x6109bd90d2fd33a680d197f5c9623701a323ff4605e21ae238bf99c018063fee3475a1c47b6ed59726e1a4d9fcce34dcb086e06e9788ffa7ab4647958a84d20ae247ac41ff3725a32d00d27bf79a475228fb97e806a5dc53dc614b8fbbf86ff0f90183b6200ec4272d02fb1831149efde3f43c8365c7e68cec0e929562ad7e45e35a1f71844fab6fb3b01787caac4e0c61106ac959c6912ad434ab5c4742b89cb5622d87c81e61033ba30c23713b91b)
(k 7 11 0x2dcb42bed8bd4626c8cbe21a763b84d998d9484bc78b422cf83c46cee8c0c1dcb4361689b031349c3cf64a7a04a331b0f906c3c4cfc0321bb892de864d6bd8d12bb8de89ade54294576fb03ee7a574ffc97b0a54f737bd0dc3eebd1ec7e68cec7b1e8cb57064765e37a07792f6cbb72d17)))
(br 159
(br 166
(k 7 11 0x9a2c27a90a28f60f9b26c424e508244e16cbd36271fb30c2d0dab821e486c849ce103cd929990616ab821450766c94b60ec9f32e108788435a4e9a04a422e458056c558845c04c5eac3f212545074179f02446b7361609c53cbbaa68760a701973b1d0756c008e85c2d04c70f6ea1dab457f)
(br 161
(k 6 8 0x3bc901f25e0783fa1f24e07ca49f8612d1843e402c4d859c7cc707c87ec770fd843f7c94d0f676197f06a6e2dbb83e42c043b03c3e011314a5b9652a6c6169a09924e6e16804c93b7b17)
(k 8 13 0x422d0082c0125c8405808b6433fe7e60082d7c49705a01c9211f90040b211b0ec1602e5cbd16e486c84169d82c5c0b0111669210845c9950808a1692f0042e1dc5b921b2145139aa183fe3a947d4c916c6c4d03dc7fdb2c7248f89a130263e26584cfccaf922e058c79722bf80a08fe0b71ea5ee52d8a78961f00a2ed843253f82d80cba693888d220c4e3213b4825331b0fb03f636558d5929a7f01284123f9934a8a1929ff4a2603b2536b4036429ea3d4503f646433306dfc450423f203af8e4d29361a8b43c07c94d3b7b)))
(br 167
(k 7 11 0xf7a1f1680417d9d44c0c8fc5926925039e8a5131fad0461604a5b0a26801397f128cde89a3f8010d67190af5710d0b1f03e1b67004366619c7c2c4ca40b4940e7a09e9caa3e0047cb67ee0324a7a0715b1e308946c4ccc5b0f4ad1c4047c65fc0a46ed43fa6c34b21d0703ea5b2c849a2019b130b26c83554241d7f01adf63f79b1f0b03)
(br 127
(k 8 11 0x1962e521924a269dbd9e86752bd84d1ff1fb91746061460ae26c89a3fe4a0fcb64eca47c0345839268180b51819a6cb29573b0447f268ae4d3b1c818373b291f017a25c948227a2693616ae0599d723e26021a7364a095ec4c009720b1f573dc581f5704da0d19d84e8b257b002fe720589818d8b509e884b3a2687e436721394a26004fe25434243c482274d1103909ca87d94a0395f10da52332534edec1d8681f73b07dcb41105a3fef32a3e32cec4d130129bd)
(k 7 11 0x457b082232fe2c6ed4072377e061e88a36f6658c20f3d95b7e36527606ce44d0152c13bf11072053b7b0277e537a3386414bfda81480c248a1f647e89fcec11033020654a18387b1b03f42d167007d8397a6f44110063e5ecd97e8bd9b35054d05907c34243ec209dab5362b8440613a2160141c68978d9364dc78ce3e0780fb052f1b29b91301))))))
(br 137
(br 127
(br 140
(k 6 8 0x1d250be4a114d04d6d27014bc160600902809297a18ea0052d3a034104443ba99eba460282c0c241b0ea0525012f13)
(br 98
(k 8 11 0x134e22b5a49b05269c8310b2689ad62185e9b7a219c55a00cc42cf4941ac040c9f310062ed48b2189b2e0bdfbd42620bc946d23cf0230d8b7510f16268188203310b3b1937a326f47f12cab88713592b937a3fad035a691e79d4ec0f9881f7707b3a08a6e7d2e1c2c9b0ae3ee6b5fb07fd924e85ca8167a03c2c11c9490103f283a53f87b4f5278e27a4a38dc838bad2e7c879d0b1b13)
(k 8 14 0x1343e0bd34ec0112c7e0580ab81ec9bd02c7c6fb0bfc94650b1b1317bcead064e78161c625e02cd9d813871885826098c5c42589858f6313b1b016060980e6c6d01471059189b2802712859e765eaa13421928d6265e60218936075a1376a624306c4dc44b08cc40616ba7a1d83e1399445343b4325c16009e87c0c1106c22274ab921b23650ecc9010d978360fc380c41117f1349)))
(br 115
(br 171
(br 98
(k 7 11 0x137b223375d05d671b4903e4b15f186b157170dc7a1bd9210be4111fd9365fa3615cbd4954cecb5b2822109b4dc19cdc232a619eb596267f3d1818c34a8989513d909b3508899d716738cc3dd91b27a3af4e79a0a586a112f91b43d9b0333c9fb3f71d44f1fb67c3a6c4aa65acea435d230d)
(k 7 13 0x36c06fe9b0d646ca11764652f930cce964d818039b05fa46caaa1362625d90352c5f24d8197f23297e81f70d4f235d3d01a968103626fe3348d948a9226896239b08c068b263149a335533a826799eba35ed91b28ad2315a4a671744e75142081a0454972995d139d9b07))
(br 151
(k 6 9 0x8be45712a0226119940d55818f87ebf0f97c848023b8f82084b887812460371725a300fdb88492808ee4b8fd8f8181fb1f2f93d)
(br 167
(k 7 11 0xba1a46121621a131622a0c2589914dd160ec9f0f88980d254f14b37516e22f91944aafe99c348c261c07d3482aa498212fd583a28135503b28e9071ecd83b8f88960f1e098be76075701aee1fbe486d49673d0efb207b38dd770d1f0903)
(k 8 12 0x4f212509430240e47a4888213f7126820fdc24855c5f20fd425ae1c36848125f209a7ea12d601265cf12ab8381807b3a12572543043412508c43718f01d9c440ec0f1e1fa3588f0fd23d341f3c1e9fd8ceae0f4250c940c036127692114ee4c3240cec176750c8a03253d8713a230904b09435708211b2d699267951361a962211a747ea770f52e1c553a9b49303a280e55650ba7a258f52a0f3619e54ee01f3c7a96619fa9260fa488f3517e99e543f53dcf501a17629a8aa9b2fd1341f9d67af309031301))))
(br 151
(k 8 12 0x178e9298a0ff856e2158d828985d2532825c51ec022b650ac1417a2b141f15b2c4829d7497143d81b7b4a2b26b28362feb882ca8985187804ec370fdc35465617c3c17bd06e0f91b2b89430904ae23b0ad9403e2e29a1c57494245d0ed5b3e8a07dc40dd2d69720211a6cad944d9fa8365e63b00423bd2f4fd5c4144cad07e127609a12762a83fe570925010ec0d110ec1a460fc34b1a32505fb2811b2b433d)
(br 111
(k 8 12 0x3b5f8f60a4180df4c18467f229ba488b2601838e857a5430741d67074860e83d6784a19a85684a18759c9432e789238848287534126fc1b7b0524c4101838ebf85e0902f0fb1b7b0937a3d1869e624a643ec6e1ee40407194070da2dc89212c06ea2593a816145071d0444ea292809751ac04b59fc8ea37860d8db268a468600c1c1799181b3d4c92a181bb501c463ee01cbc0723d90923606f641a0e97720fb84d9792c341c2a97f81f69e391ce0fb12dbccbfc1c6f501a3ef867a36f60a0d8154166dac372a49bf2b)
(k 7 10 0x1328610cbe465048fd4ad2413a5e86572600ad68f0309b7a5cc7bd83a0eab40fb65279a28820a560e05e3fa0e7a280e0a27caa92930ac9b7b071d14b26528ac250c430742f4955015a2a488b3286120568a872600fd037f050ab037f33e8c67efab483052b45075f3b)))))
(br 115
(br 86
(k 8 14 0x14e29c3ec04213682b9d04edc3e60fba70fa8b94ed20dfac0faced38220da57504c3f00948ba4e8695cd8110b958fc751b45c711db73b42de7c75b495141e846560a006b083f5a9dd40707e4b07b71d9f0018ff8033aae760888c4c63a58ae290980866436eb63b4040521b4801616780e7e3a4aa20521328b8878131115802a296158022b510ac011d3a89ce8220b9a94a9205c4c0151c7b70278e55037f)
(k 8 11 0xed443b0c80d1640c3c4035d0513059cd0300d724ee6aea69be5d04d542e9291cd84309808262e09802a22308ca3d604c8c0980a8ae86886219a8862b231dcb65f1dce923f74043544841f505d250fb01046e10f9ae87d45c09f58bdc3ead208856010d1541a63af878aa748684abe6e2c87f2004d5bd4845dd40c245d1d52403bd73bbe833a818175d037eb754901775eb3687eb2073e0085a2e493b42eba17cfe356098c27eb26d032545))
(br 127
(br 146
(k 7 10 0x7208424b941015fdd44c31d24422f405753c1308c222e92deaddd4640100346b9ed34b680d0f10aa6d4901d081d8dadf3c0ecdd2c1eb77502a08e85d330182d0099802920cd2c071e78e63f68ee3b9985a01e39298e17cadddd34843083e844d5d6d27)
(k 8 13 0x5a94a6d25271783e042eabe2db7005a5369388a68ea0b9d424770b804bc230f8e4a53f82c387f0f12088898923685d23088c84a26120047c45f1682602460fdae46c118482f3a0bccf65e9ae199e750fb01252f4300888c3c424347f0d425743684a098e2ef6a944d6d2702602568ec039238ab4eb07d80ba95a3b1f804147b5b87c0f198348cb4bca419f0e2d170640413671b68c134d090b59a30f3c010068c145706839c3012d250b534bc36928cd6d05d1fb66b691842734607ef9e422eb6a69380a028e82430c177caa5e277f03))
(br 119
(k 8 11 0xfcacf64e461d5fc23a108c9d447f17e75030eb6e5f51271d00c5117431c6c4c3c40dfc118788a23591aecd8132ff00f4e0600d7c562d5101e5fe5d50cda082d2fa88426d0308cfe17cda9b233702e4206564e0a0b8158291856baf203c238e05cb56e0f353ca08351bba94aa175905a4b72896ef63a208daa50f1114902b373f0642b0ddec1c3b5a26cdc9b0f5106f361ecb694149c35338cb070ec0e2ae0c957c7bb7a331d56597f106b26d2b0345)
(k 8 11 0x4d8143b09a282fa8a78a12309849728a322dc7416b58c900d9eb47614944b6dc10a7811757f08435018b844240fd1c94a21769193958c97c82b1b1181c410f602094e9792856050ab0345250af4a22959f9d82d00929720bc053a2287881bb5818492af8923c80ca536a4a282abb43c53a4a5e002064a1080c1c21069184424ac641b01b0501b902e8c848ba752f032ad5945010bc663a9159d7c9422888179f029183a849167c2f05070bccf00c1aea1245252b1343))))))))
(br 171
(br 137
(br 158
(br 111
(k 8 12 0x17b88859858f8945d2480a8e078d991832c0ef80f10d3291c482f9a04f567bb6201674de58aa42ae28788fb98b02229e0bb3ada27e74ea3a3a95415fc07598811111c3c1b498f307b9d572588e074a0b83b1b7b0ca1fe8b91874b9205b3cb3a8e420184735e100c461e2085741b4923ceb6a283a0502c7b2e4f73e0a7a02972670b0700c1e20140c3f4229d474160fd435720b3a0bdc7403c22aa5ee0a03c42119f4581470820f11f7066170fd0789a8462f6fb39b)
(br 115
(k 7 12 0x102b1104464d33062e22f9128d90199ac554588352c0503134be412a2cecf9e8fe1029a224111a780dcf92a2a48114d13c8c4113c8c2110f025e29ae26e9023622909284627a697ca388e0cd4f39d87679d810cea28da0ba79192d98ca335948c40cda09bead04f5479d654507)
(k 7 11 0x4f13cfd42f9470740a0281e1130a3ba45db2a4a2838aa19ef68a1d33c141cec17ca38cf0ea28141c2382914070ed99286783bdafcbf0b8cf1f77bb33be308340928e8867a12881ad0220f40d6b88de6d205ec364a3a2f9471bc1ec3f7a436819a845278796206de4a2c41fbd21c4461e23d87e8fb89b71353bb331)))
(br 166
(br 114
(br 111
(k 7 12 0x2288a1e83c3747122071f95fb0ba87980058645548e03f3f3a975071d0aa0fc82e0d5d099d1ffc0d32a7e8382e6509e2121b3e238ea0e3a160016135aac880226868481e661bd838960a1c3996130c343ccc37b034c4f40f4fd56b861e81750afeca81fa2f3b50d0fd465550f74705022c20e8821abea30836c412dd4343a661a9845c4483dbc40fd08e0b1722cda1b3)
(k 8 12 0x20f72d47407bd981459918e8238287b89a59d88fc74c49402838255aa381c75a43904723057104ab547002b0988fdc43f25b31d2b445690fd4308fe2e64733525070f308a1d0828f61928fc141c0799284f3e3870020a50b69461e66366760da09411182a9fac38fc6206a3a6b88120fd5067cec598f4488f67dccd4399a92d041d02988334dcf45c8c94ad4e8650fd1faa680fd65258ce253f541070b))
(br 186
(br 94
(k 6 10 0x8a05070240e7611c6e7b25e3009696528c8e6e621667ee871d07b8720e1e6338c40b73d1e67074f900f3cf1f74799e7ec1ba388e937e0367f43321870b)
(k 8 12 0xc5412446f5b102e0c02b144cb10b0109066cd04e8594fcd542f712734374480b26492706f134dcffcfcc93014503ea6e0788689c2ab09326e30a480bf9221bce41eb10d139622652a3fa1a2c765ba6cac4dc0443279fd096d0b1410d03cc0b8305fa2fbb10d091e5221cd06c4589f997b86f58907f6443904cfdcbf43f3b1834502c621bd04920684b480bac60c1efc62c424344d9433f19266783879926624f4a043cf0f35ff32813cf03cc26ca0041a260a58922d9588ed9f0658809621a161237aa24994aeeb641b878c886f5a5b14521))
(br 122
(k 8 12 0x3f3370160a0e87984de40f70ba6e7e62709ccc1e1c8168a31791747e62ae686e0d1bf4fcc3d488df3774a3014e67a9304cda8e37981ef4366f27f207e72346138684ecd370b3cd13b68792239814f4539cc164c5f750d9bc9fb928da18999224897a83448df98c23fdc897af581d9112c63639a0743cc9f742aaccbec0f305c980f3af31791f0f20a074fcec6d22893259fa0858a73d8280a451d1541d6d0b1307)
(br 106
(br 174
(k 7 12 0x9598263fbc11ece60bd45ce9b11e4e9b1488fccc87a05b98bee0b874e67e243cf700bb3731eb7e9a9228958a59284e174125ea0d5bd47f3122e460f46fb29106e2d8111c5cd435408d24e0de3dd93f1348b97a84e17a8d45e24a3077323f265259467335b107)
(k 8 11 0x4e1e13bc849231241cfcc13b08762b89a4c48ae3f30735f5a94080e4e6e01e2beaa39101e6130f158a4c482eb1168b303f191cdc07993ac68de6941eafa87e72217d6044e6e1db04462cc74170b2503cc1de407988cec138e87e164a124fc0fca487983c4d783b07e44c7c2fad0924174bd5e42f704d5e245c8cb117d58201244c1491bc5cfcc3ca9143667fe0179067499d17b81e221c87499d3ff024bdf0c49284c3a3249fb8e60b1f5789256d))
(br 98
(br 210
(k 7 11 0x793827490781a2f3fada15f868313ec86d270f30d0627332bcda1bd203ebeaa391017868313a490627330da7f21479e730f33f70da519e0aaf15c5f50bc182e1a7f221906167f604c14cf432c502170b3f721)
(k 7 13 0x4e0d03f00dc13f7134913f480580e089db43c017d646017ad5e0fd2039460d395fd29981b87ef0e2e6a15cdc0f6f05cf76433d0cca47859180b0f1c8399908a50693827e902f9a276d0f0340fe45c35b20b89cd4940b8580da50fc84e6a864609dbc693515cdc2b8b86839097a833e8c1b4a663044eda1e0347a05e09fb89104f3d0c3d398e66a4b0b2504a0a0b0721b1))
(k 6 9 0xda368e80fb4aa81d9403d29b49c095b49c188f894556503e8e36d993bc8aa27013552f15595e6c424d29b40c496bcbc6d6589a1))))))
(br 174
(br 106
(k 8 11 0x11cde6cf7311c7e4890e8ee63a03a1e258dc2d6f5f07691a4732f9283f251d1cad64082f5652d2b5ce943737af838798eb0bdc021e21204f373bde3b30cf7b33dcf8c488b5ccfc1b97ba0d7c1cec1fb1cc4612b303c4f1ece892172311e0404acc5c4f87897645cc942f8bf1f9e0f674e64a16a041e8e119222d733f070b04be540b597e47e303cd7224df85e4921d37028eca01e3c25dca067c367948c1fc63a12ee412a0c6e94232f6c40fc918bf978dec11c7dc8c1eb5847cfe32f11e043f99fb84635bb0f1713)
(br 114
(k 7 12 0xe61ee0a1d075a41c6820eb3052cc74ec5f22dac3cc4e9d81c2fae51c7ee2398e62d37522beb5203696c417a8d5cc5c5cb889f3a1d81dcca50053a5eae92ff3311e0504238fdc4760ce441a2cd3dd722e4a461601b73665fb28474d1f8e80f74705d7e07ba3b5a94bf812240db30661b226ca04f41eb7a3dc828e3d938caed92302ed6b90f00d9fb94b2fc9547810b13)
(k 7 10 0x10c43b1017068982817134308ebd3c0f35780fce785f73fd2e6c69c4c1458835a467afb88c4d0c24278257c05dcf092307072d2861e60d6221203a08279687ead61246160442ece89240a3e791a78aa038469c3d83847870d63f2babf23cf091365)))
(br 182
(k 7 11 0x1ba5912112d2ee040cf8139d2a28390c3cc092794a220441d04872799e1246450b0259f9aa84579116243e445bbb911c218dab88f034a2602c3e6bb1140f051b0bc1c4c089048a1602c3aae274a00e82453b01c2201c6d046d450b5f7f)
(k 7 12 0xbb1a82f91798ef8be5d9fa085f1f8583f0b410919b0b1360a1fb85dc89878e607e8169a13910371ea7497f80fd2d39a75e44b26c7e6b11f7bb41a503ccbee303cc0d0b2f86bc61e0b4e6f2189380fb879a085a62130da505f22617c8585f20723af8473967764312f9e301687de457c4b0f4be4c5a407bc8a4c0e1e648a4c079b0820f621639644315f97c92614e13cab10d4b13a56511)))))
(br 133
(br 122
(br 166
(br 186
(k 6 9 0x3ef3a0b8a38fd90c664dc04a68316f390141d0f3410d0727a2089937af3f30f701e35e02cd9b49c0dc1e67e75e1bcd932316d01)
(br 198
(k 7 11 0x452080e9a03dc94311f0384c9b8d86e019b0047c008de3c1e7f5bcc9b038ea27189283a3113b798e91f0724d75229281dbf5bfc0f9c78bec0d0e988da41171060a1ab6ed88f3507c0e5ea0387fa4057dc0e9d84a8a06e0f39b352146ce40798fc742519094140f703dc3cccf053b31a1)
(k 8 13 0x76bcda0fcc4f5e6d4da690a0c8f8940e5887eb1f2428d86f479f881e7426b36723685a9a0046cde720cf03d7df9f595e6d2701c3d9cf0cdb083a310fcc1f2f5019106236610c5bc5a07e73fade61f9a6dbfc4d8fe8e67e6971e6e165345f33f304a07392700e9a0e9d504314283ea7081d7464e66c3774cd139bf360b8b13f34d8e89d041f038429f9d79646c370dc6c02c280a32308799a81e69736722dc361f1d2b47e0f32443be1059b3133)))
(br 158
(k 7 10 0x2146f7c1c9d8da129c672f6320c83f40d9cafbb7c14c42fb9fe8d40d0fae40bba1b4d53a5180d896e1896e6a1fa9d28c05ed340883ca5b1ad15e32709c203c7a8eb4ed0af642906760a1e4236a3b0113ffd9152c24d0f256d45)
(br 182
(k 7 12 0x4287e3213dc3c11c90b46c3cc171cc746cd788ef8b78516e6e3f0b07c4ab7088ca68730d8fc57044b43cca40f90880f91f9ed847b47162ff637776e0bec742e11a54103b5e5caddb44f9838da2c87981e733f3f70fa192fb4983e47c39949646de4272dc743f71b6dc5e246d184dc8f1d5840b011b09c03260c85a079abacae407b70f903ab297760d8db6ea51145)
(k 7 11 0x107e2351f503202bee0640644e4a4bb1a8bb3f41170c41c98c88319b0e63a37c8b8c5e4258e85c6376834a06e39d893db84e0d516dc48d788a4e07993434a43c39bc81f7410c5ec1e61b4a22146f20d1d072020e832029a2ecd41979450f91143dc48457bbb350733f45791759))))
(br 102
(br 166
(k 7 11 0x1146f5a228290a7e03ce240f09a7124232f51e45a399f925142d15a6e0f34911af06ebfe0d45d14191ccfc1d4863f25ea33d0cd45c24841690c5eecd110480fafdadcec41024e49685b4191bc02610f300a4283cc7ed433242864de2070d064cd857b2d10a1905186b4610f3170cc3341049162f20b081ee07373f9b)
(k 7 11 0x39a28b88b9b05a9f76f105a438dc5c3c53dc0e8b6e00d9b8b228cdc9082e07b93cda11828020f707c76b4c417fa2b859e578f75a3da79b734ec2289b17045360888514b4d43c4114b46ca4058b850235ee94d88a42118f68b5a08e6c1e8ba282822454f19db))
(br 157
(k 8 12 0x284898028980f154868cc58040bc4c1416458d406f2918c8bcd8575b8de1e2e8a420998417f2ac62c0fb8c8087201490b4960645f621682f3f2586f2c581b130c80909b2572c445078bc92442321086189132f17592144d9089f5205e6c0bf183564146403437360a05e6c0f456d0d93d9b0b41e8a4237b8c4e918596221194f2501b05590840d592a962da9e4502e1e0473eea050d9b13db)
(br 97
(br 182
(k 7 10 0x39725462e5a73452242245c34021241805140c09a78f68503b06268bb60e4860e81fa028a1e6048258b46ce516143f10684507611062e08e0f6e8c010b846ea47b7e4e5cc643b1798212fd906c0936e0eec2296031359)
(br 172
(k 8 12 0x327328ce68a2188bca5e0460e9ab9a2f194a0ec2125e103a2806c482fbb111a50071f99901b13260041cd4842461084d4356f110e7203de7c4824bc2106646a0f3606118b1bb0d446428a09802f62290cded89bbb26e2582395140ca2d0b040c9c2bd231f708a32e61e2f2114676c22919465a06a8a32e6427081c61f081d141f89a8cc2212060fc23cf0f3073394d01c450f91ac18c8bb199770f921060f12bb61132f59)
(k 8 12 0xe6f203fb5e221a32068981d4723cc24a308c27919c584439c881c04640084822015918458b080cd8991245364e90d090663780687a4588696202c33662064d9d26f250021f7e13b01bba19b95ed623227914b23d81f9330d9b13db116019b2280d1d1e41b163c80e038c84cbc3e4064132fe58b0640485640930c7901450011d452266c00c89856400834245900475143f137992e6d7d6a409063860f70c4c21b36661cc3a8a08404244d03dc1245a0928022f048fccdd88919b588618b0de1e0d31890bd49bb1114919b5f5791648b9b33a1033f)))
(br 167
(k 7 12 0x1ef1603dc8c5c3983e63c0721c6ee62e8a4205cffc39b6e1a0c5f51cc7303e183dd7fc833607e2320721a7d858a24845e0c58c58c4214d8b8684818e6198195e2fb1d00d840d39484071608ce61e2491cc840903175903a3cc58450bd48de45c450043a4692b20e21e60c4023fe71130490d711d21a011ff191f03a45da8027232e60c8124a860833646af0f703a1)
(k 8 13 0xe65d2306e078f257d93573e300ddcfb6be53dc7307b7224b1ad099121c8113f3e13ff03cbddb499118e66a4203cd631244845b46caba0ccf2945eb3217d4896f557351f90bdc5ea89930dead94f767919084818e60e5453573e32dc235709ee46e74a208243cb859a466e6113405b6b99a81cd82606a9dc328cfccffc5eeda01e6a9a3d21064263ca25ec43360cedcde26f9078f6229091a7ed873750d407420843c48c1a8440ce308c9b4611b99084861130f2e63cab8ae06f61e90e4910e06d93573214503fa1e22c5cd2437c8c88f6c0c89246ae73214f59))))))
(br 139
(br 122
(br 111
(k 7 10 0x2e0a4814111061bb1759351ac812090382220bacbc86b9d182da3a368249e4dae8bc644b05cbc293587828680a1d036ae278794a947905c3b76b292285e4790cd7cc6c1c876747905250ff7d61b43f346f00985e47c5aba872321d1225fe178a458431285e46b18999e82cd94a6d39c91610a741053d9b1103)
(br 109
(k 7 11 0xa58506ff2705cd48f7973291101ed62150694078282c2087c894868254b0c8871f9c8963f731550c418bf997f8aa3f561115cd1ca31fd88f351b9bc6ce700f72f1af36b088c281873a50733f7004c2361f0f0e66e01110315c0f3f2d47237983f495cca5241ce440512e440ce40d2487533035101b79030bc3e40f92581f97379494559)
(k 8 11 0x9ca1451365a3f13e220d40e6dd427c7e07375e32628110fe6ce466d400d049d6a358036b27250961fb92e3c46c178819668c01ac91ea31486b59c8281f3769d494164043f711451d859012a412d64b3a1ac03310fd1c4290192ef86b2507efc23f5259da082805ca4642494e2ef81cebc44244f33b41006d6112b53a028b6a160444ea262a08275100fd730541b524c26c0dd44ea218803473f5314473155044a504ec078aa90a4e19e36775e1247cf140fe6c3e3fe7119390f7)))
(br 152
(br 154
(br 186
(k 7 11 0x2d088c9e1068a6b821921b134f0616c8fc87297063080a2a489f1b20a7a51e79cc24324144c169e6e803b225b679514840289a844607ee4b616cc19ba2faec80a28b11cf660c39ee99273d901090300ab50b066790e44b92e60bdc031641a2b08e9ca03ed147306228083916390f7af)
(k 8 13 0x66790ccf23a01ef5ef31601b2f3f306cbd4048b8900f7af8b2bf46486ebcbd405e44730e8c5f128cbec74cccd1068a2f893c9421e4e6bc8b36c20601c075dc183dc2283b0b4845731e584742446ccc05241ed0c6c0f7c907fe0f461cc140b22c78e94602af898664ab947ca9ef1611645d9a3013052282f646c1f93c917ca4d8fdc131bd9c9012121c35472c46b464588c11cd90e43e18b4bcd6ec4581ee475e57b0bc808d865e0a7a37ab0c17460e66a468b2d8917))
(br 166
(k 8 12 0xc9780fa94aa5e126949e26840145abfe42039930b4a2ff97cccd49af1104281cbd5841f98ec890a0c8388d78472748a242460c1b27074288d281d47428a30bc07646e20888390a280cc18074301110d9830088d78028919f482737198273324c48738310c9c46942f5198360041c365ebb20ba8e241710c06c444b660c02219388908483a20829873e0283dcf40b09014161d1425520b087ba381ee1382c2834d7824e435450d2c21a909e41b1141079b)
(k 6 10 0x2745116feec1d0b89e95240904e12ca39873078f1cc448f12445ec09c1d7c4078f47451f80387d8c5459f00e8a4f1e4291e2c9b17bf21)))
(br 102
(br 166
(k 8 14 0x451fa95a3f54726c9226d1c92ba08c44a3261ee0a5369fa88a487633c8494250c16828230f7710459eb49ac14940bc41504508291da8d6250fc512d0b4fec8c529a8dc5a3628c926e221a99a1b9789686e7f36730a10e94da295041ca4867bad2a0e6849370094b16bfe2207ea85754104a41058b9b33c4613f3a25a719a3f27210918c81f939208283f210234a1f909c81121237502d1fbcf430926c309e842667e49510c336af52832c53296883ad1ec613d24cdf84fca5494507)
(k 7 11 0x8a23072d364292d1705a22294450c168071173a5454918a0a16948648b4a5e4fc05e7421fd2284143ada066fc5b760655c5a03b987c80e5d8c92c5683b9afa4a8846589783986e5eab1194e6be239888396a28bb58c385ede01d15257c3d26c349b172149b0e75a1945072d6b21))
(br 97
(br 182
(k 7 10 0x39822be8a20c1a010903aa58300a281811238343c070eb98b409475cc96be05f7d3822a9983b1206a209b64df28b98c18f308182d39c78d9c9010b9095e229684f510023a8ae6f20265fbe51061831d45bb144c95da44c29603c582a211c7515cc398481e9af2805143900516bf6404c183dc6101031159)
(br 172
(k 8 11 0x24c8b090dc3708f946f1b86b5cd91201b4b120e74a1a222c494133f70883f6f58a4c013507210904107991e512c244866896111dccd66c0c08c3c49ef210e6f1fd4f22c24843500ef235df05af20b5e6646b161983fa5097abc99e00a1c0f133733523af03361352646a0d41ce43cd287f450bc97a99e6a475e1a8cc2212060183d03130d48737ba190e0f625844f7c3530d07120d60eee2c354483583bb0bd49b3533232f59)
(br 167
(k 7 12 0x5083e56207c07c15f50d05af2458681e2c11169e090d1761f61f60917125e1f2b201b3624795144c86a8b591e0b47dc2d6f6b1cc460207ea5e4be58b59210f2b20ddcc00c8985644dd38749b04b98019106acafad48c9790341e795f5a10022d02cf4c33fb1fb928163e058728b1f99b04a7ea10c05163f20f622881a121885e207619b3303)
(k 7 12 0x1121f25e0043e47311790049628abc910f1110d5918459791644489308a2f2008881a28bc8e64504512b29b9100336c2beb5201ee8ea5790785e201ee8e5e2beac3421bb369f2a9e8247359184de3484c32020f621bd173609164619b513303))))
(k 8 12 0x528d736084498ae21afc9a90e7816e61201d866c0c064255ec3cf01c611322c461a9e4c206dea1cc1c3b86ea22c1cb4734d8929eaf0b5901d0d075254422978a21752bc834512ed1525642c8e90c232166c3dc0c0250c7303cd8911cc1f239c8f2b5a2908520587434420ea4a8822da8585222b98e84573114bc1c10848428a04212bab12f43590730bb51c869058f89200acb98e802cfe6b496128607e5268a22c182f191fac5817d8c8fc8e67ea93090703253f)))))
(br 143
(br 154
(k 8 12 0xa456da8edcc748603492034e602428606873af17ccbc3e44549108e810b9abc22c4884bc743d887732145431725064191304cbf2108d9448929782e11248117b28c5c85150c329991279172bc4422bd84c7965491477e05e8c6f4745211d810791125e1f249451d02e32248e89bf8ca05eee511655f0211708a2ebccae630f3c08a488e4245b0c35d40d39c8842089351645d7bf295c2bc4535161a5a3222f0c8b0fcdca2e17988e481a61458ca2322860693c4610895ede607c834223f32208d165e15c8d973c2f751d2f9)
(k 8 12 0x2632148e81f8ea08be1d130f0bf3917c84c64b11cc5caf13c08e8528ba185fc90a4b4621ce44073992287921cc8c734d2750cb4499c90cc694be594441d14a861d811145bdd8234a864e023a57908e2684448b8ff53c270b8496e154fcd76be09b06272da5112f907b451d04d7c131927e3a52fe922dc736b4508a3a22a19f8ca11c766c23afe14010885d0c5f8390e6f471d4581007ad450ad9f451d04a4f0908c0481cb445949f03a2a1938174330c17c2446441717c0da5112d652f921))
(br 145
(br 115
(br 122
(k 7 12 0x6f901981af1105c22923c95e225cb3c08d283e440e1a004221f61d0dc7eea9202207af0fb0e9d40d34578895a3f36818afdf569b5251419b5803b7cbc8b887050d60e7e1e00e7e679af1223aaa1f87ea0b360600ef22e5f83c3f791d4926c071b2c400d8dba1eb49e26c2d8f43928288a08452e852f20fca4343c3f1663c6606009d460a2b14ea411d4951)
(br 146
(k 6 10 0x7cc04ea60904743b29c3a9bb512a56e4868381f704c783ee291d35819075a80929f80a2501a66b10f1643a012107526e44f04b3c2484d3813da2c8fc66d61d2f9)
(br 154
(k 7 12 0x2105d173e075351656a286b0ea68d610f687515173e084244388c847f5e084929a9e07c04248091b287dc080ec38fdc41fac38015fd17d87dcfc6503eebc648c4f9c6be2c144f007dd78cd68248c0c8885c088cb5a697c87e27d9093c4f174240fd4eab4da1f887b6bc8c01924fc015ca043967e68c923c80976e5870b41f3873517214525)
(k 7 11 0xb901c17b99f0032281122037227d242338664249913ccd41c5c94411260083a0928821ac2e0141253f07a2e1280dc8822303c0cd8b901205ac0fb0ea4856918a50fb4d2f911650491b64c5c07814507e170501e066c36926422e0fd44a828b051ac2e5f2108210111810903))))
(br 103
(br 117
(k 8 13 0x844542458da215722442110d0460c4e120e88409032940a6968448d2e6bb4cc2684d8837cf028737e9222ca03e5241aa484493033903517490184535fc0a4fdd4da08884240f1069464203dc45253c11647879e03e4fc42ea368812321bf01f2728b204110f1459182d7803dc8ccdace507b88b2ac9166b1642749124b21381e1e789303e786b235dc905511393581316038ed4e4e0a0b22362018f83a2eca409591149bf51)
(k 7 10 0x921f87a0ab226c0fb0e9d4bc9535160459440818866c03c5d4945fd1e9ac15648c6693824ba92bf81fa2494a2cfc139284e7507b95110227490949e0909d94270fd72048b92a29088a04202125bd09f8010922c08423f32938185ce1e780097824940092dc86f929799606440bdc82e3b45c84ed3f25455943))
(k 7 10 0x1f6ea410e82c87d82e8e4605d1d04140d5648ca25f212414249faa4c9c0281c080e28a484a6782ac9f85916494fc0240cb27f020493a1809031ac67afadc45948b1bcc45d7f4ac48b3f73f59074bf0df3d942705512f93b)))
(br 115
(k 7 11 0x59092a228925640328802b27e0fc846d454d8263f08c85645c9405c0c240880c2417dc5c8ebd641080cfcc100d052544210880f21179b051b40662217215913a6d1703091a4aa1885c2594be407a48b20603c3492078194e59798f1240601868881a4919c1a0601ac80855578198811019b8e19d00c24a7411e4a511754d8981a033f177f)
(br 121
(k 7 11 0x4f04804464b4a13f022da17a8cf2502c4908b8482e8a060b8172f92105ca1694909e32490176d1d9884c03ed4e5fb834f066178309192f911650e4c1690d2c203e44266d60c8897c9066101f242d6064141301c649404fc611e49203720460708b4f188a1fb828988f505046fc12bc883051145191759)
(br 117
(k 7 12 0x1d84c2fe944450b4819886d509fc50a893c285e6500881ba868222efe4a8fdc1eeb2288331e4f45d66e44c03694a565110344ea209e84a27f1b4240cc414508422e270901e242490341721095902109032c883391069e09132688b282480d7cc037908ba93c4efe01cc2d201885ac621429e1e224b2888d6115b81c9e2390edcfa123275119)
(k 7 10 0x4a00c4951273f9c87fcf146e41cb908445032d40e39512737cf61c9f945fc6403ee462f362089c0f12e94342f93a4bf850b58a127b90f5112c451915e2e46b20452407011a5044f2b3068a2e3c8475e51508211711270fe4271b09c1ca5117f0305)))))))))
(br 159
(br 133
(br 166
(br 122
(k 8 12 0x7e1b4f40436a28479a86ced05ec21c1ef1e026e25ebcda0debcda8a1f926578d9b87a004fdc77e93b97414903741ad0ea2718a09e831372491c269dbdc799892568f8363111c027eb1e0650a8a4ba4d34627a4b8dc00685b43f49718a4d34ad36a282e7b01c0207b9bd685f64dec86c17d808dd265d04ec44089860f7378f1983a311f033521a9144dba88f350d8ea09dbd8209fa83e2973bab2a47ea1487c61993b1101dd075733d95a3b5e2143ec3ada2beb41fa3ebe5c856d4d0f)
(br 102
(k 7 10 0x26c7a24a24427626c8c860b485143c2f54d914894d837494535af00401169a824d79b445367ea3496ea426eb52e6d2fd0da2e22a48f65a6a769a089d6af108f884d9e9361e46410373b114dad33)
(k 8 13 0x2bccc3d87e3ce33da51a5162bd4b528a22f0c1ef360c94a0fc859f88892d1742cf405e18787b65d2884da7636816e9b35b63c2947c4da167a03ec7e6da1a90878f66d0d484ed143d168bdc0b03c76dfaa1c31ec3f58f02cf49f11b504ed5c2d1d87bcd8b92849198883358e6877425e07b3557250bde943b3688c2c2b806842f70855ccebe6c0b22d7dc0be197b87e2318301f62e3145ab86a0b01095b)))
(br 158
(br 122
(k 6 10 0xd93c07cb6962225683d03e4451ceded340b8a4851d88b688f408c94a0f914a0f95f38f409d8731492c2bda28960d91c3e44b01ee36204eded1c444f1731)
(br 102
(k 6 10 0x5cce330031e3d38c3c26c5cd466761e20c41a87845ed1c4dbd8bd695e11c4535b40b82e112fd4d1768a06d1c459c8b334f21ced4d8768a6a2a4764f113321)
(k 8 11 0xc717b8423d86a431e3d9e8f621cd484ec2105a3b357b0f450868b5711642b18732ca42d7186676f69e0d9659ed1c4d2111af05c170d8420fccd4451cec110b886a4338986af61ecd4843d14059164b8a084cdec07a58228ece0b4949a1097652162e9f023353418d5847df1ecda628b002f60ecbdc853446bc19ef876628b09cd89611c0444266295e9b1607c5cc419c45841e39444928e134bd48b8917294f5b)))
(br 174
(k 7 12 0x13023458493c3ee048b2709f1626bdad89a5c81ff770ec7d6c4c4ead80f1ea927c5cd81d911341173134e67e24395d3ced1ccd4528e66aae1e27610cd43c5c17b92e42186f1e0e9ef76a49f923d8dc3bd91b1ed1c7b0f8100f9af875c876870ec443b278dbe83f1a910c3c694389ea223d82ed91121878892251f13b352745)
(k 7 10 0x11445c703e470677cc4475283e21e8a2383d4a0fcba6d784bba92f5e9a05eb5149c3da591c1b276623f2e163a6f74a1ecec9e2e821d80293258daaf35110fc42c788ed3449dbd8960cc78ea273d0795a6d3b114513c4f470d86d450f2949))))
(br 143
(k 8 12 0x58b80385a0899525789ced14430163e10c252629172f96503b2787dc086943098763b420f4114f4327122862912c2e225f206f7c85007ad3b1d45064110b114744dfd241d00fda4f00bafb8ba461e4a129a4be4250c092e6a4432703212088980fb1b00e09692d2fa197cb283a4d4580fb9139b0079f811380b21cfa787707412857b81139d8739110e4288b98b8ad852705a778705c771d1105a0e09431b292857b812c45a57125ec1fd03aee013f1113a6b18f91b9a94521)
(br 145
(br 127
(br 146
(k 7 11 0x11550037226d18481e0be4764e078167602927e05a1fb63681d8883dd465251c218ef7426c882c3c0b1f30939ec705eda2c0f1b73c33c70121f2e4e062b90c27330b48f7b21819090ee6c4e6a13999284301b904e5a139d805345736cee014d0b21)
(k 8 13 0x16274d0149dbdd2b288e13c4d3b0fb0110c9c078883f54d297f4916a3b9b0474f04809260ec3ec5e61909114d0a53b0905f2125e86422390a37a8ca5a8e2223c5822860458e17896a38da16e59124d99bd8b94ed89bef62809216582f94dad01ea33f80b8c2f7089eb70d747f09d1612179fc138e04f639aa13f84e8b09c3cf26c4d010949a336b0262e4426809ac4d2745cb85a9da0a2c0923052ca1fabf8ae01094d0b03))
(br 115
(k 8 11 0xe9dc371d5dc4901a9215102e860485e1d3614ed80f4501e8a3a1480812074ec008e878f5145c0c219080f031bc0221849083a2180a49fa89282e0ba181fa1dd47c53414a7ed82488a6b28030f0916b0921512f924c499ba488f1e8011d0f49004af4fb126a400cb8788a29b61b45c7e925206c4449da87eb8a046d4247fd1483a081f33a9e893148e87a291e03e2200c7a4d48925f200524521e9a061ba060205bb6356b0eb366d030f0fc6d0349517f)
(br 119
(k 7 11 0x6d81a92938db252f95ca88521281d443f54d7f1722f9510a4755126bf8e803094d99a8b2b4ba66ba919381faa8935d5fc6412e229afe0449c8b2f93fed8112717c8824d7f03af0f7b61d818353b211f9523d0d5464d0f134ec9c07a885a437209f64a073d07e93521ec949a76838e2ad1d0f7f45)
(k 8 12 0x1d512f901d03a514407db3c740c01e59b6862e4a124fd526144d46d968db2d3f52903c250c9c13445941694ed822cd5087545d790c240c1d1359544be4ec25002a3722e6844d28928518b2713424a79d545fc3dc4187da7c012519e75092428a4a2e2949c4a7e1220243728613444297f10c53b6285944e0442e8b1f109aeb0652938482b5d47c535fc0c090423f32256b8cbeba2fe79224997512f919))))
(br 166
(k 8 10 0x940e938321143c75fe140789f6369d8da1e8a2e4787c026683bd61e008ea1d490ceea578e87e994a55117f0b0c4289381729518480f7757f190bc4e3abf8e8fe3387ecca0ea5ea8f134847c45c242cbe46d04534136c735425e0a10f6d3109276a11d510188e9d935041d34d36bdfc0b2b80b1f30100467c333c010b0fb294423e62e1fcab174d6b0a3911f0445c295187988484d2770f3cad085471c2f904534b4088b84d6d0f31275b)
(k 8 13 0x8a076ea1d5b09b5a078985a088a4e0ed6c1f2f902629505356c1323d34be45d9417c8991402cdc447b05a281ee7b03b410b228889bfa485b1fd88fe6b352843a0ec287f9479dd8dfe350f9135b56c9c0b2d82f876bf33a1dd7c366e0e8773a02b601e8275349b8b602169609cec07c9973ce9d8ea9eb6220d5b55616d85567e61e8e03804fd25440095b65114d09a02444be5944c138e82c0e99866a325074752e93a68da248cd0477090b5b5121)))))
(br 137
(br 166
(br 139
(k 7 12 0x391524a179fa936720a08c73376a12f9cae393b010c784c889e23387e9e867848947ea3fb4f119c0f0fecf4947ea1fa8e1604abe2bf608b1f9e2292ab8d22282494e41c452aa4c830fd42c1e908e494250c11024cc04e79427a12cf59c9b332526c67998370092e452ba6259e848586984ba9428a00803ce4991d844b0091cbfc25928444b9b3d057f13)
(br 127
(k 7 11 0x5a42375753602399343c0b719365a0014d6d7f17c0336aa21cec3e199084dc386a0c3c3f8fa6c0f1119c6ba602132230c2dc62589b35212d1fd363fa6d740d484fe5361ae9932e71109013d04e223684c24ff26006d42617c5fa936cfd44534113f81e129b0b47)
(br 155
(k 6 11 0x38277e0982946863f9367f0141c088b8330be783387d32120cae1e132a047a6127f34d96441307865c9213d0b)
(k 8 15 0x124a8603ee5426811997f0501470130209bf81267128ca072040d1be98489ca8a99b3f873454d8cefe0e0fd74c672d099123c9b6f5024ca0d4243c74c137f3d08103dccf34331165194eb10846040f170c3e96f439866e1112a3e356661233b14ca21de41e2e8a034cabea8107ec13653306a1a3c83c7a3e22f360fd5340d0b89bfa385926471140a0e1fe5410a184a4c4503f4141cec9b3f937220ec1f7e63f713421d33f533c4a2e83c1107866430e7eb2a1208b1f9e252681990c787e8381a07844ab08cdcfed3c437b86e7f71e1fa07c382f95fb478c9113f54d470b5f))))
(br 186
(k 7 10 0xb131d80505899f885b2684c14167a02c26121c8385f0b474510e07a38596c2385a281e65b14f8229e75042c0f03f049d0f68504144dfc2f838f43f82f14f81395028a160291419c1a9f0216268fb6058690f32da181985f22e8e164991c09235b4d05f26600a68bfe30954b390f3a50fd4a99d13e9e962f90b1365)
(k 8 12 0x8e03d6c4d878289b0f0b91047cca542d3d0f334d9fc6122d88a0e2d82c24229ea4c09b28262f92a284a1ab86a21826099fe849986601b3f33309136516c52ad8ad230047e961627361526ba61a87a3f20fda942d3f7ab10c267e7ca8b22578432d999fe8af8b10c267fa1228c6687562d855848589b283b5b04b91238589cd823cf92a47246ace50f45d027fa12168b0e422041fb251ca2ac1a9f0216268e43db)))
(br 139
(br 122
(br 166
(br 111
(k 7 11 0x35e51c3cce808da02cd8780a34c1404250e4522a82cd87c789b0f0c20a8e0bfc7a0a966603d841c8166c05113d1703c488082233076465433255ba8f912543c7d74c0e644079c2ac891d262fa9be45ea0052a1fd2525fe1564437ddaa551cab93611f)
(k 7 11 0xa01e3b059b4103e47808285a168b87c56c7808c9c825ef03c4b079284e7ea0a20da81b05138ce32053361f1e053361e4b2d07a227087a5e3362e730a0c83b7536b15443af74258a3b41164e68a0fd85cc50b82988583692878489c808296d4d87c7922850785231473300fcd250a66c222e0c81e1fa1cea4944a949d80fd4fc896400c8c98329529391f1d))
(br 146
(k 6 10 0x5598e220b43e52850d970450584c471164477041cc284d74d4731fe8911d4504c4536c2d0bc885570646d0b0e949366d130d0f)
(k 8 12 0x3ea518eba368fa878bb4105a0bd074c0420e984f2f5dd1f97016ae0282dcc5a2e2fb9366a2bc76442fbc889e3ea26578fdc372457d45ea3e0ddfe4ab7615e5eb223fd1acda0879480c948f812854b2444b41a503b422f37c645cc434cbc3e40b5e47c69868bc3f71140f17519790f905a2b8fccccd4cd0e7361e8b4677de45ca5641d0c8b6850045a32721da14730ec3c2c731d410960a0b0e81a270e6bc64c47301e3e3a0943c392d854512c4f0f02e321bcbfc9e1ef20e49eab9d09e2e962289e0a1f820ec0f0504d08550f0aa1e3e179d411311)))
(br 127
(br 166
(k 8 12 0xd30b444271a736272ff0a4867a13b98b207a4e421682d213dd30900f0516d086f05169386e0f168bcd9a92986911687302afd80a1fa22dc20a520085c011f004b4e4fdc010782909d4272024d87c783957149689b37078525a2e6b5e2a542dea4d8449c3d2c83ccf1117a301c82866bc3f5084ecbd641c8fd80ac306f05c31f12b8345d272508d162e89ea731e829cd7cd81f5d32af9c2125e78720d414ff4b2ab3d0933)
(k 7 12 0x52cf168b8091467a42ab81f7d04cce466e2c1224a125e864207e948311016d7e99e45caf2100f9783f5fa74a21910d30b91a841cba8720a335e23161b53c130920d4a1e93c94bd0c3c9691c4708c3202223281aef88ccc8b0148f4cbc3e44295e0a463285b5e321a8cc23d32f172959))
(br 102
(k 7 10 0x10c5c04a1908120fd49423b519ce61419ce66c6711070665208c9808afd8c8941c7caf06a4203f346425ea12214d66c6992a673d371ce429ed197a888b81803c14730a0185a1ece4a1e40c5b4601cbe1d0857501d75cc3a4a1fb213351)
(br 167
(k 7 9 0x71c83a0a0380f36455708a4a8634e94392502e1c82c84955c084332f2591430167a3c96822bc8bc943e4a56407434d30f1741a038643a42664a078bf63b210a919bc8343c1ef280e43005cea4c13321250b51)
(br 172
(k 8 13 0x6756058e46790b4e3cd3089e849464281ebc37034a41217360603c413c10ecbd39af1107a322d0b5471e1a823af79472907a9b0b0cc3b230ee2c51e180e5a735e06b201286ae08cd81e909e6ac08654fc417a90c79cc1990b4c31e568cce227a126fd8073b1ca7a91ee61757d40cd7d70c7e66e132ae67567b3606016d78bf4c16d7bc86a4316ae13c8413c107f7ca05a155ebc44c100ef21e8b74ebc3519847a65e520c28e661111f9f460e53d457cf2d1a6c2ab3d035925)
(k 7 11 0x4d9141329514442bf4e94a50f34a9e2613ebcaf451829e26222780f919d329590611101d7d6a542188674c04e981d39cd966a42c50965bd68c591643459c3330302125e500c1e1cc840eca81928c11d1fb3351))))))
(br 143
(k 8 11 0x17c3e4407c88e80387c8858e60f902c5c2396cec1fa08587948bb173100b1f2f907d2eb605246195b03b310597aa8c075f2f9170ec410b0972f91925c74c4970e6b476038ec2c1785450648a0a464341d0e5170407e742c2ff1d41137f11066172f91269e095b0470b819b00902444be59536260489707e456e6e2c0f57c8587171397e1de144f8943e768f0e7383de7173b807a92795fe1fb398875f71d3b4711814521)
(br 145
(br 115
(k 8 11 0x1b621811829a2503bf843a292809050300e040481944be4372289606517f5f1520604a53b603936526e9a6218f090307903651148642b3021fa9146f0f8054126c78187ea07bb603df2529006b24783a8bf809226d8050eb20f504b5119361cb526808184f598b09a0252b606ed44a210840d8b2180d2bcfef21f252b20bad3199fde4d3199fc343c074183eaa96f0097606a474c0de50921513f)
(br 127
(k 8 11 0x8564011d8cc8300839d3138496b280288a38268bcc14b44d011227e76b3162949a049790b6c3f0d89a02329daca1826ce41436e9aed34040c80994444b9685e28e0df7f05dd3289a26bfcb80ed89a21c5d3fc3f3b026e987c9f96819cff4c3e432ee8880ac9481fc145c3e9fe0442e1f4ff471ce0a760f91c1fad08e813511d226676362c91e12028324a06da60a0c80b364a4d8f352d4914ba6b389a029c773f0b4c9b9139057f0103)
(k 8 12 0x17c9027ee0fb8a31e472180e5f26610d6433513f144511d97c82151295650c01c09fc86194a2667f2f95f1905281470fea27e01826debfa880610f7afea35b2a07b022f9470290f95910944fc6cdb28826818b89a298147144fcec289983719818b8971100a964703810dc0788a282e0f0328bfaf8fe09c94fea21ff74428b05e6fe5209c2735250e4273f517ca688e0f7f510507ea3b214597a116d82e0e5ddd30f93f5929af2b4273f83851ab11e422925c422203dfd44bcc9f043baa539ad2509c11af09d3421a53b452d85)))
(br 166
(k 7 11 0x42be4acb05a0a2715e4d0504c7937254585170194d4719c3296a69882e288959c2d064862f47c65f206d27af0f5589a135b49c44109780e829185e720b45d36bd64c10786a42110468410ab81f0604d9c074c07e18622d57156c71183171b49c256c09476620a718c81e4703dbc2c82968371117850dc208e8af792f13828aa1e422e90f25feaa0a8209135b7f)
(k 8 14 0x18817508283717458528432b607696b62845f26210c265f3c61b4be405168cad8bb28c13f9a8c12f93fbc83238c76149d440fad90c471490ccc1f23bc8699fde9a6960b426b63f2216c0bf4d6c2f330bdfe444c0fcec09e9808f2d32d5b29002b6699e4fd0c3e41ab4cf226718f27e8605a320be5e4ecfc0be1c7e761196ad948b82e21414135bc105f2028b4656d94456416ad8106668eca5f22446a5e2fa6a956c4c2f90bdc9e1184ad8e32f92949ab6ca17c86617c025e4a4d5b59430fce32f95121)))))))))
(br 117
(br 162
(br 140
(br 171
(br 115
(k 7 11 0x26c21f0814bc01e687cc03551beaa5eea37f81ea1a62803373044dd5fc14427d643e086809b7ee8ce6e06126083399a886cd888130f50ff1463118d4de096ba273a5e338422a1bb15b267030cdba1f8f9842461a121f8844737a20238203424872fc3130061211cd9b86acd11821efe57ec32461211cd908335d0db8219cd8680551f68186d11e081a339b215117)
(br 103
(k 8 12 0x2781b36019da9b2aa893936136461a08e6cd574060fa826ba2883ea64ae91a78090fb1bcd9089b51145da9b5285a07e825079242464e2e4d89b19fad44342ca7a486e8dd54240c08efcdc261547d455a15127110a25f9bcd8b27f0592d3391cd85119c8e6d75e41745cb2461da6679236981bc8cb566ed3c16cc96437179b21037070886e3e65182e424612062ec0e9b0fd26ce426108145102afd8671f550d681fb5d04c7d405a12f323276b)
(k 8 13 0x146210c23f7e128c7ec1ef8ad7b726ca3278514451022a38b9e045458efc852141389a1715845389a14851644f145ee417138df610b8994a08dadbc199af046b2711bf04662e09fc33358866c0448d7e412d3d49f2465fa4f0a0e49a1a00d341123277d2d051ac7f09434e18d39205c11ac2e465e3a854030ab585c0d11091318afe169d40d692f0061baaa0a1a122207c4bc46e0d4240d2f21177d43)))
(br 146
(br 159
(k 7 11 0xc52d02d8ed205a1b395b0438a0d821c5a33929d0a21696301be2e0824843190f685bb8445c9738ac65c8d2a32d19106b91b0ff82d770871c2346b64e07c9c4bd092e4e92138161e1f0309b0b77211d)
(k 8 13 0x1822e0ad61386c4257135aefcb9027d908dfb197209f64237e337b0a02c5cc113dc8048b89fa4519d8fb8166e9635ee4951dd18f8971f04f8e1128ddd2c6c09d3fcae2e1982c271b05c4e7ee96348bf42767518f968a3270ef7225c468c7c4213d74629b437045d08f1c9c5ef56c2d938925fa01d83270f1d64e1d4967074496708492ee17c56d8e7906884b4cc6b03c923a0e8649dfc2105dbb9084b4842491d0b3f))
(br 166
(br 102
(k 7 12 0xa3268260d98c1b23a317ec2fd2d4d5b0b69a0998c32fe7e5684c637f2683913c5356c1858e1eb11dcdeb52e3b90b1d1db8391b03672154e4465fa5a154e405235b08c742d0983f2d23197d)
(br 122
(k 6 9 0x4c7486fa09a9fe130b25c0787a898edb8c2372483cfc0283a7e1ea10df4241c90df4713f751f3039050143a26fa28c2c0f898edb8ea17dbb817a20a9240586b64c23e0f1d3f55)
(br 98
(br 143
(k 7 11 0xb9fc4bec0d08ee80a0b218780be50b84205a7d97d82d21dd1da16418e87e68b20c95a3a72058d60a9a0ff350c7cc150781a5f603f560f86eeb640fca9e25b21eee0a92a1ed625f64e70f8896a30ddd115503e5f32f50169eae71b46de515a30bab61d0741f170b2123)
(k 7 11 0x638887813c7170fdd2c05b382217a3047ca2a3e33947ce3b6b022774b28c2ad6360899a211702b120de8d5cce2ba0cd5acb43443d9c028eee23e370cfa21e07877373f7210b0ec370d858108791e386fa269847caee2a7e1a81e1935a631317670264fd17a87836aaf34bd45c3190e6aee42160c642ee3385eac70f11a3b7))
(k 7 12 0xb6740bb68da5a520586115293f1dcb61d074211701fc2a30d485dc2edc09e0826462d01b16b4b14c105391ac8d6c7504c46ee0f9842462e160fc2c5a365dc6d0c432b4e457231d7d))))
(br 161
(k 8 12 0x5cd4170f8686b1f0a813a5368b9780d1f28ce22e4e0bc4e6a178a82f13918445c35979464e3e5a05af216868f8232f15bd5b0272d1f074775b169822f0b17b70143a8b56c13968282c7c028766c359aae8110937e6c341ab0936237716dacbc540466a12ba011052f109c11725e266d89be2309e19781111ba9cf9e2d05a22569182938bbe8058e8681e58fbae2660efbae226f74469fa1b7a31efc13ee88cb43c7f069be232f153f)
(br 121
(k 8 12 0x377b3a3581710ce99bc37a6a5e06a2ad608a582b68d5dacb4170b42e2e8bdc85ac631da5c385c9fcf086b4e06815ad35a3015238702e466a437a12b605a87611500b4ff871702a211b0bc5ae208d0e179a844542f1705a0388f9c2486b6f405848e20b2f042360b57024920d114b7d1bc6e2f01a21dd0343b8a909184801646121a491f4bd3f4492f50fa5e34f7431ccd640b0d230921573f)
(k 7 12 0x2d7d052dc2c0284ade08388b5f41436c289e41d6d181f249682ad9399a6680b82ea02a781e11b04d46fe080be1230d07de71d3442c175b0fa3a0aad98c1f13d6dc2ddc842409eb6eeed10b0d66a3584ad9781b0f108b63e5b97ab71f5350741b0fade695a6323271820141782ea4f7f2f4465ef580a5b85e0848057d03fe3b6e2599c9a708143d71a55b271113))))))
(br 143
(br 110
(br 151
(br 161
(k 6 9 0xd6028d87d80d1f70fc4e5701435ac770e90627051b3b1067629c4ed40df08671f0dd3ce8142c050bd6b05950034ff0501434b40343f740fb11f859bec52198a07d08865f70d051b71)
(k 8 13 0xbd1c4542fab8787fbdf12e1e6a4081ebe461d83e1601adf3be0a9ab881ad3e2c08c52187afaa9e82f12b9f8031b1f00c1b232ec5fa01d5cea9d740d8f8ff4538bf46cd417e8d8ca1b1f0310217eaf8d91aaa49561508c3e40f90ae580f908e94546c53a7d9160fee8f9806aa1a03e26cbab1f8780d1c40a6b13c6eac7c0db59bd0e2b3201aaa0363e61f2ff7be21c5816652303cd4f40e9c996079022a373a27db745e8697a366b1f300c3c165403c6cd40daa8181e75a94aa364692126083e4e02cbe1e5c89c6d0c150fc583b2b8ff84a861fcd8d))
(br 161
(k 7 11 0xca388231573d6877153b28cb56c61958712b5e968ad2d0f1c55b4609cb46d0c15e18dfad751bf5a2a3a0b48b15bd0f86f4337c0fbb8c5969592a072e29febd2d0f194613bee82d1f10c5a57634656876b6568bee76eed61850c308fdc8deabd2483ddc38bb8e3165a360a0990dbe0541eeaee118e80f937c347c234d8a83dac1fd37c1fb930436c413c3170b)
(br 166
(k 8 14 0x3296c161d304431f3118a7155509ea4d0ad3f480532a587eac07e081f9a05aa8ba46422185a7f34f50179c0d4d16c861d159907417edae74264d0b07cd360b2a1202e309ad7ce41405e7460fcf2339cbe723a0aa64be1868cac53c481a272bf496a18395613b68beaa0f9c5982cd138ee1d13aaa1c68612b9683b9f908399b0ae7e1586c147cc61554b0f868ee0f9986462e00a72434b0b516432b61a3590a3054b9c807d3aa866b207cc47cb56ee1387cc1f3ab0be660cce47cd64099465f392fd16e1b7f325fa69c4dab556149)
(br 171
(k 7 10 0x11e2990d590341e2c5751a34ca22c611b5f901f3166b9922e8c157c155180ed64680a0f163a068093041c340f95180e1a9ef16468216f0711a2c5bdc1c1417d8fdd7b63922da31706aba518bbdf0d5501ad31a01bbe8bc1076143)
(k 7 12 0x5c8759d0b1be120a0e8152f30507ec3b058d0763a04f10fda79dc681fb251c84adabc58421b1dd17123085cf411bba499a8b8d0be23a01f7d841b2f8161b4b06cfddc0d92c5ab8b1612f40ddebb836bd5bb08a81b8b06ddc840f65cae00fbe8bc10daf701f71603a34b25561b90b407dcbaf8695f13091aee364e960b41d1a59173543)))))
(br 102
(br 160
(k 7 11 0xa6682487af888983f134491a9cb357c3c0d46f34222a62038494b0a884d4388d86a5a29cda1e215fcd08a180486a59d29b1510c582a5b878b71525cc8131a5b862370a0d8b41c3f70ec2fd1bc70b43b0fe41e378f4e0fdc36961fb86cfc43b7554903)
(br 165
(k 7 11 0x72b2326e7b28719522c26be03e48c8cf23628460e3a458a56c1544c772fa688803f380ebe7260898182fc2c18be0e461c5dc8d0e41d7e2c141c828f4058d0391d130be22ca0fa2c29428882b8523058306c1707e087c852143ec8f1446afd82a36037748b3b1f0bfaaa2977405c709114f31)
(k 8 11 0xa928d032340da4829881f6248f4b4090c52444989eafa1895310e4a4133505a861a98e6836cd2183e2723046c3eb71303062360846c3ec210c5557c8c02948be29084ac8c7134a1841c2a34162e8f141d01456f397c740c051481d08464ac5c1d02889182b17ce4162c5f15839056904f172bcf194612eb685a5f0571430742b7284414023da5a0a064d056220d8ac0d0c192782ff39278e20bccb4be57060b161a0b40168cae724d5f031485a5f430f07)))
(br 118
(k 8 13 0x1842b69052462e0e705033904f52b170bf9e05112319e2e1d0612f72b694302f828b40ce49a022aad2861a0e0681f11130aa260882f4646060f87411d18b9487e1719a5202aa8e2550d13b9a02aa80555131b1f310b00a720b98e581143188614b02d0db484c1b169c8c555240e5c4a8480a1f2547a22260672401dc30723cf648157cac09c182c330889a1a120af3c570b2685182af9c8381f138d030b79e05ddc1429d46ce3e118b859481a11083233d02452222ebd1c40d3b13a05290b1f316b)
(br 114
(k 7 12 0x7de0858ac5b014df1d0700fdaf7c34541e16520443c658a83cd46b65a5de405e2320eca4153dac3d9710a0b961487a291507a2971028f85869884b8c835839580e3e0a6587886b0497218b0b28d69017c3c2ad70a8d2c82e584586861359caf8285539066eb1632015ade72f9c8c29725c377c741c296f81f3125c42d69a2a9640f29230b03)
(br 98
(br 166
(br 84
(k 7 11 0x281a3a0e1082f70f88f98638a831b06c114b10831dd0c7647c342c2f717e87cc570842a5ef8a0384216134147cc108fa9371434058994e0a21836b092d20e8141c310f9a0cea2246a4974cf897b826211f50b1340a899343c43f9898847d7143c1b0881c310897b8623e203bd312d9063d3570603697b21aa2533bae90d97)
(br 96
(k 5 8 0x108e8321087b4821190e838070fd8ce583e605fa5ef3a28e747c574210f3b48921830b)
(br 60
(k 7 11 0x4fbc487815390ba8ccc5ea0294796078d9a99618cb81e0d6b1ac7ecb0565fafa44bb2d5c1fd83314163e20572c156b05c67461a8151f9c8fe87f698a04415ad9624cb8864ba687d38cb1265ed439710e7110a9cb5f5e39960d60e0a1681a2ddd974b0d63205058f81d3925cc526ac0cc341c16cb59)
(k 8 11 0x1242e628b2215de52244910cb97d8ab06d462b8a0b4865f74084fe60ced891ac21a3c53330c35908fe6d9c75730c311f128d5cd44bd3a483a4bd38be2d2136f48791a47881a7fca08714ab10868432e6282c11518421a2e9f65f628c1fabc5043ce3f4698a9f67f10ddd0d6a3c50ed4798fee3aac43062c816421a6603fb064fe290635ed20c573524d3e388d356d2542d135de246a4202dac831de90fc1))))
(br 174
(k 6 8 0x3207d5ac77750b0378a1bc6742c747287c41b8a13d838aaf16036bf8a0b016ee8b5703c0f6eb04ab2e6a864584317a30462a5f6b2b)
(br 182
(k 6 10 0x1aaa366202ddc0aa3ea2fcfa8d8581796624604d2e3a7701f9697313501636cb19c9fe139711)
(br 190
(k 8 13 0x290b628fa8feee8d41be3fadfa970b111be8bc51348614ae77c2c7cc0b3a63fa811f50141f51929c0f4f707ab4c2c44c58b4f003d88623697351f35d10c1f310161d13016ee860f988fa80e25d0c7ccd40583a72624ba18a70b03a0b02afe81f0b4baf9aa8988807054b80a9f17d617d9542bbb0874e8d016262921852623ea0ae64b229dfdd00fab4a1a58da131701cacd44325c744d07e5bebf226d393c141328c7d427b89d384f6f9df0b112343a4b9ce1731c58bc1)
(k 7 10 0x5c871488c3dbe46b0c43c07988f881fab07c83a310f57dd25e2c25e0c7453c182872a7a0d2c2e0f0b1106b150bdd8cc18cb9b43c430541e623e62742c8c51822d645cba598a6b17192269705d7497338b42f42088c6c42fab87c431b9c70fc135)))))
(k 7 12 0x10c591615a18528bc5a30442d960aa063a0ecb8170ea18386243124aac1130b0640f9a4cb8669d814c4862a80b822616ea0aa05dc43d50c1c0300cbaaa2193a278216da0a44c2919006b581a2e5226034a41949310b064da0b83a1a78ba0d6ba0f10ddf0349286154542a8d5743492621c9da59df0dc6107b68fc55a4cbe6872315503c57f))))))
(br 151
(br 160
(k 6 9 0x87092481f2078480b0f3d0ce361b86f9a7fa03493f09c0a837751602e1c0c24102ee36c607eceefe06fcf8a2ae20983f677710b3d0aa127f0cee70b1101571e733465550b03491f)
(br 115
(k 8 12 0x7d943b9f83f63e5e5f86e112b01f256151b07e5e1e315fc11650fc2a1f8797b1ca8262f521c6e1b7130c951366d5d3f913d3e01ae97ab083f636560347c1f20f3f3d06e3f0682faae28aada36fe07d86263f19a7fa2a918d46cbc550684636ca920fd3d41f1312a56438f8fdc404e553fc371dc4c7c375f0e9830abd312067e1e0a82b2a0fd8135fd952b1dc7c236e9f8694a9583c493f5f1b09)
(k 7 12 0xc64e128482ac18c62a4e06c3e3f6307e4abe138a04c7e430e99524650904cd21f874cae2c63144c093f0f0aa761beee9e61fb250ac15a487d899941f92a18df49048e8bf2b6f81fb1f70562cfc3a65631b2f)))
(br 163
(k 8 11 0x1781c2cc5e292e8620d9461d19467ee32b5818278127c9e122526a1821b5a8c0f3210d9f8635ebc4865a3492b6903d2e2cb584f1617f478a2cb5a5d0c1968f141fab8384b65192ce6e216b031907e1206a8d9409112d206a8f3d941084b3c4a13d425a53cac439086bcf6503cfc04a781251a4b48a365cf2b230370f24b387ef0e2b9f8660ca7f95c41b3a1dac4463248242f32e79a4ad342f09e557f0d43f70dc397a485e4f590114f250c95a4f569849114f690843306c85244d08d3e261c573f09430b)
(br 171
(k 8 12 0x430ba0f70c250dac4c1f31948c13365341fb233d0bc114f097324d219ecf8671b519ce0acc95a1fb1369d9cf467a6976112058436272aaa338cf65230703fc501a1eb8251aa9460d4f7f19d7e2ab083469a36501dc3e1f087ece73381b3296035bdc3f2a5ec604603c33d17e272a8706e0609b2b3849e74c81399150991395bf0cc862a91849ad2589b38d825f3b4d185751c49467a13f4fc4aa7e89f382593f44f854ece3886eaee9f04212313990d090b)
(k 7 11 0x32314ec7f1782144ee842461216860461216074233f85c18fe0b37036c63848c2c244c638b87032675f8783881c658c7f3b9713683e9195366e0f9954211c47c34034f4af92670f090b033f))))))
(br 159
(br 134
(br 114
(br 115
(k 8 12 0x5435f28885c11052da0725c330f6f93c425ac5fb1589f734f169510bf7ce5a958a411108d67e65ee0ffc5c0a675b5ac472fd80e562975c31beea0ba782fb6b6de500e9e6d51530dfb3e5537ed4df1447ee7465ad6d86528b58f99be051cd1fb0384d6832d484ce88e2a4668eca9e1f64f955a5343b01e06120cc1e1f327848881f3b5198845c3b0476118446b41c3b9084ba80ae66b41c9bb606503774f50439bc857d3cc9ee69d6963)
(k 8 12 0xfcb6b9b4803ed3dccec14d1d2f7250b9b4b28762689a15a78dc80310a9842a2e6d31a288a25c81fb7547ad070975f3ba7980f5ad2122d28ee34bb2856bb8774f54ea3b480f2d02175ad47070375a3aa78ee0f3f091771b518661747212f05cdf151a4172f21735363004b18ec7cc095d73094d5b90ed4d3c51052d61123cb0e4520488cad27632f5b011474f07ce33925c66b19351c3dda453459c6723a80fca79995a49723d6aab18382107aa861089580621078fcc88a3891983c42175d0662e3681885d4213b4467e6d150a36303977319))
(br 174
(br 90
(k 8 12 0x1604a18172a82ec7be03edc60e29aa8ee71c88a68ec6ea10c270ba983817df3a84bfc9fe86dea8467dc1183134078c88450dd4096162213be02e5ec60d92c1d4ec40fb02da4ea022161f6273abfe82708a18c607531b122866d9d42d2cbdc7503eceaffa1b25851773585c24078b0c6861922d6c8d7429afabb429afabb5dc23a9b589147db00cd7c4bd51d4c5c11f3f2433910aca623a69689a630b1165)
(br 102
(k 7 11 0x1918c14fb634568ab1b7891a58944b48d150f4bb48c62186415636f10b40c958a87a5c1c67a18a60aa8c68e323a5cff453b101c730278e651205f8e5453471519830a7620d50c4753152f)
(br 96
(k 7 11 0x323f2064c6d3be04b286531b48ca0ede20fa83263150f1da09024550c1f50a83ea15ed02a221232152239a0462425960c07e5a595da3284831bb9ad0cb62a5e2d86414f6d171248878d68b2fab05f43690e686ee6b090654439a18646b5b0332f7763155d)
(br 84
(k 7 13 0x25f34588a945740c6d2dfbda1a42b9b2e0a2d79a0654ca3db0617b80db49dc036babcd14fb45f0b5cc0feb4bb8bed6a2bb1a11ad2ed890239a0cf6c1846b4e6cbb280b0f092c3430f8ae65c073911f9111900fb34a79a184c2e0c244306fb4b1a1812ed037706606436b2f)
(k 8 13 0x2e9943d419b56a62af35da066ca8c1c6897cd08d69515d6d1ac031700cd6173f902c8d00ca2110b3f9830ba860540e34172381551990b0f04935436a80e5c0b218510b00c510b21b4bb88641818030b516b194830b1189090771a18cbec44bc691a3485d16ba21b280cbc0ea9a6fb4a180cbcbdeac220d216daa231897630bf7c6b5d430062e6b8d0065e01878a21f56b112a2110b87d87763ed00baeb7d4eee262eb7c7727e992ff2dda743006eedd63690b09c1)))))
(br 180
(br 102
(k 7 12 0x520248e2a561125a3998c54a41a686241f8dc65b62a564600fae192b16ce652368d22697433502febb245a97a1890c63f621be8129b63aa1785b124f1a47334d083fe0b58dbcd3ec40727f8523fe3684d1c554c1cebc076301cdc269a40ec7635a6d0998e0de78365a06c6f8eb1d74f11092d239b18d2509d85a15634307ed50a455cd6c34968d213f45eabe21107151951)
(br 96
(k 7 11 0x3e798f5c50eb826c68612312565f144b4090ff349f8e32d202743ae43054098a72e8419aea78ced88305b421eeb641a185b2d7197f5dac6b818555e0c83263d70f531d5e03eebf5d2403b2f1ccb158111)
(br 90
(k 7 9 0x358a62e17822121f62984c5d4331b48531702616d602dac7cc1715426222184dac3edff4b50985f61089c816631858e1143696d8d8be773585db66785eeaf0b12563ae229614ec412288c763ae0458ca651afed)
(br 84
(k 7 13 0xe469b5cc5e1785fdaee246ac44f6d883609cc89fe58c4818065347152bd44399c942514d0a29e66d438f05f139129944589246c28e98a22198e64b12fb891f97681bbb480981c49ab5619bba35290cc338903298a80943516b0a18d1336ed9da17bb680a8fa809d8c19447e4cbd719026b1836b858484d37658726951af11)
(k 7 12 0x318386376d881643ab2f02f70b110d2860fd5a40f56b0b516d00b516d0e4c60e0887269514daf2c4d5ab8d1cc51ed02faea9c4c2c77631442686d2016266a02c4c0c5caf0a289afcd02ed42c69c2c4c448d0978903836b80f52bf4c03330b516b09)))))
(br 186
(br 90
(k 8 12 0x914b162af328595811f2d79caca8e013910b4b04cd1866dd1b910b2b23d4118c94cff42a9fe8ab235e8f0203616245fd42fd48998336716c4b99592c265761f63708c265e232cb47491ccc60c958b1d71b16257ac57e664b11b32858bd7327ea3cb4192984e3365e382d5308f2ebc4928ccd951c65ac5fdc6389238c7512bc7fa3605d8a4afea85a178ac5d4af0b0b10ba9384cdbf404e3ac4199788debfb423ba88e16966488e6b2d0268f9e47827c25f0b6517)
(br 102
(k 6 8 0x5105f63b102ac6a23e617febc51190e75a13636911cda0aa884719ad0716d621307319155183)
(k 8 11 0x288c8cd9f0498da46d289941c729226649cd32ebc1919a3263690a2c60e3b4655f9712bfe01fb4cb0903347030a924bf4d737dae1206437631f902bcbbed7cd0939a0965891f31acdf1b2bc0ff2522a03ed19cb0cc92729ae9212ca39855460c00f35b4269bb2c16a4a8d7807af3b4da1b849695108f2ebcbf4df36824390a2921f969af895ff01502a66492fdcd23163ae0c83e21665eb8fe84833031ae12cd17ea4b28f985123015511904d6216120662aa35e6680f10243d644048fe99819ae0b49658355)))
(br 192
(br 90
(k 7 13 0x162ba328381b98f128ef230d884779589fc8d60b2ad1e3f840c27fa8ef2b1a308d1e8b91007d50ca0ea75629d8865531fe8475325996ac53b1e1170a651958a389d52d01cd51e8a7845c58d180b894b011b9d0c4eac8ed88f1b01be1d56111faa8e7718ed2238773fd1b759149)
(k 8 13 0x35136cd62a28803511ac57ac01a88d62b9aba558d5033d6c1a351036d8515d043e16beb1ade4547f411d166bcdab35451b4a4a8814b9bb8732df0b58a97e89201849d6791dcd79a2a5e19754650b464a323b1e38768187e2ae6ee284a206488ac582dea91c0c21f08ab5801b54672ccbb71211c1c29838d5298a8d9ab635a2482f2305211c4b9f0a0454fc0431b238ab19789873d50219fcf183fa6173e1155127))
(k 8 13 0x35cea774908f35b3869a147286462435b39468f4714313229faa668bc3f8b09fe8973125025eee0edc7ca4fd51b58a8b11728417849a82d7351490a4470da98e66b511bdc9fe14944248e0383306be69fa3481c53038a2e63e61494c1f968a6375e25e5ea20d468c545112e4fcd25d4524398f98bc9eb117023e4a5da45f4217bb6c4734ba884951cc88f67238da7ea8519d8b5ac51970e6528d038552f03b798fe84b8c98d3f50228d1a7f873490641c73291ff25c533f925c269faa347157927))))))
(br 145
(br 174
(br 146
(br 102
(k 7 12 0x491bc3e4ee066060cd8ddd770cc50c61f29e8318a9293cf0de87198180937b187c81f704b1bb90e0cc64af29b1b7afaee3807c959f947721a91bd293330641942d6b7e4885e9214870999151bdc4974c190a03c7158cd4636f0bb5d8d092d)
(br 90
(k 7 12 0xc631f692649122930f1548cc2d48a487d91291ed1117ea9204bb44693a907a891090b64c770271fb635a409634cc91150df1a21cb4de1216d602bd21fa46c18928dcb0ba32632340e630b6fdb)
(k 8 11 0x666ff8505d72b1878c49b6390ea489235872e1db0dd96d2ba6c85a3b8b765260ea45d32c2d6f990b52437e4996349b96c4aa80f1df0fc9746fd41a4d8aaa1c926220bb222ec485b580648c1877af0f17d40bc70193392ba9369a90900e161d07d4378581816ba1207a83a92da0ba3fa1987cc80b0fec185a1e9216816dfa0dd257fc6935b6d7626bc0337a80f893764c3d43be78db0f903ddc2c659dda4bb1128f6cb527170419a35a4d63f90dfb254c89220b5ff11ad205b5aec48770b02f24af3196817221e05a440b2d939b)))
(br 166
(br 114
(k 6 10 0x1d70c4e7287f40f713879225e0ad0fcb124603dda44e9a38c892be51949ce40f849bc374ba7c8ba05c24bf7c2c48908aff0b78770f3725cba1fa088b51f911bb9120f17094f363)
(k 8 14 0x8355cdab315262ac4f695655e68abda223b6c4dd11cceacb17685554170a91978c96f22489edb1126fa44a4dbc4458f48d4549c58b187205b1a7d83788926eec7ba0b86f638958878726325c9f65f60da1cde1e4e2c665124d03e32e0f0ba3306479bc2be50e7e5ad71d584e91b1931869f62f70f88324f1272078bb322ec88163489d76240bd5887a551d88c7a317e4b177a5119363a909c649dcfc27b14307e1fafb619628927395505d918918c89a96f51ac3a1ea4394ade4e0d922890fc38be6305b7f280b771266a1a97a80b931187172309))
(br 114
(k 7 11 0x19319261612665698f0d45c93110871bc891e3c22048b9180d6661c5c932788b19586937123a6337d13e1607e9d8765ee0ed7dc0b6ff3ffc3214159bb4dc849b2b4939be3485f9f13cc14f369e16f09f3e27b49b85d4f311ad29e1fa1225eee110f16353)
(br 110
(k 7 9 0x124d1da4f6f07882711e384b182e21c5d8c0a8e80b098f0125a04c38b91958776319ac60f1354184f490ac1df42a9282b16dc89da46ed893cd5270748d8c250c76d881715230549c0b33d8c1e223a460d967d4f53)
(k 8 11 0x18a23aa32e254c227b754b10d4554c5ff015630f1c51260c449c0393491225bd8f540fd2460d0c468590ead34b18de1e207dcec6f630fd11d230646e5a9a78122242404969222d49112b0fa9e091599a470383b4f930a94f0fb1c89c24453411c460c5d2ffc4869cd15416b493f6c984193c9816d2b4c692209da4b51c7d1a43f5060e9ea602d270746b48d241e6907daaa106d31a1737ad20e9e0ac644f3b13c275569094365)))))
(br 114
(br 166
(k 8 12 0x671e199b84405e58446b08847af68d584ccdc5c5d32dd46599c8a380cc8958a3973b113222ea454452c8a8e5d8c31849f596163e659ba97658f84e08bfa8367908a7f83713620d9e472816ee461b893f036ee6108d3e4630dcfe52285df65998a817c307b98e0fde1c36954fd61b189a378dd8c13b1bfecb82f73f302f0c1ee276d0e72c1ff49d8c19c948889af1dd8e5c769286b0f59f0cd630f5c10b510f)
(k 7 12 0x15e9e9725d940b94ed88510a7ec66d8be44275788c58089843c5e44faf02e6189199789cac0fd8cbc4ea6162dfa588dfb4631b91a7816da2bcef2c2257c4b448bcf684ec717922f2467e522a0ca7928c447e5c27074f216939f8f21ad785a4e56168ec256089a299f0b6b0f51))
(br 102
(br 186
(k 7 11 0x1b63fc9061e206149fca503e6c78e076211c2e15630be07cd3b1d882b631b02915b10deda78a50c63692072e6a856d5278e48524912657926ae3e78d5ad2d8fa5295935a4293b2d0d29bae26cbb29aa1bd9fab8e1bf5724216bdac3e2495b54b41be8f5467518fcb883090bd5467a954289515d88cc852d291551)
(br 146
(k 8 11 0x449f8ac169f8c3cf1695a487a2921452eb6f718d3fc1dc18e83597091507e1695a480c0fd37ea86f71ff0c69fa14d1a147f4854ff0c63e6831d157903e062f86faf15ebf8eba1bd45fc70328d86579e9218cce31d8d7dbf54293a47a4914f08af5d41c28a99832ad1bd62d900ddd8c2b318ef3c27fa56b4760d41f909192bc915ec63b00c6c33af88071fc72e0741d83e91a8951ff2c474a406f4eec6a03e57c6c424540a4ef1437c2d781dab57c4fdaab6149aade09632d0f)
(k 8 12 0x9230cf54159abf87f2a70a68c1f9494eec6621aec9f60529e149fb1a9bf8a81563378156353148d50aa9d8815056c436a60dac7553c6688ca4b11343f54a6da354cd976c2fb06c7eb1ed0bb86c94b8ca3f2f53252f634251bf962429f8a82a2abb54b620558c3fbb58cfe51e0ac29f889cf65332bd92c70a9da55b10df8610b5f5b9213fd845404c3852378e7e1770c58b4e49622ada0db8c864d02b4eaf63970f03)))
(br 96
(br 146
(k 8 12 0x1aa15355bd6a41532f29aa358ad083adb490676f195b65baa07f6c850fb96bc54378b4cfaa1695a4889dad70d48589af0d70f12ebc85bb60300c03359a8520a8b615e57d684768187a8ba5a858efae174dbaf892d490f17434eba4b6c35c3c195d790440af58ea485ded1e5540c6492a2a33b7422681c03378a0c1e3b826a81f2551a75d25946681822926a822db4989006356b0e87f30f8c4ed879b6494f10ad60f889a0f7e5db45ae8c1036d8441d4983af33)
(k 8 11 0xb912920d9fc8eee524d1877358dbca1e249911968b8932f84254fddcd722660b99666198a8aa6d0926e65e39134a221206448cc0ec493c5d448d29e66922440e55330247ca503314290cc1c129faa15abc0599d282d05c1aa82fd1f32860cbd4fd74911650290f6d224331520d8a23962f224c53360c45942be24a4509aa17af897914acd89056f4a56b1114c2d48ea82e5205fad4b1215354911511334fdb))
(br 90
(k 8 12 0x3b8f2d6a23b41f21b291dad6a3b61a59453036c635c8978a81569b1ebc0acca4c1f2f224c1f2d292a20b8738ba99440d8a8b75784d5a31448b37eaaf86f0b12937f6e39168958d2ea856476ccc4d065e41b490c6525326d7807054a419eae38336fd01c6f4ebc6fd348563615c9a4a882ae2b7e8152f12bcbb155158f6916056f466a20cf16c43e48b18c1c290be5a1563c51bdb35492390aa3207e83a990c6aa3f6f4d52a493126a95a3b1fbd19e69260914da8911f6b4d6511)
(br 84
(k 8 14 0x618ee3e258c1b6c532b4318e9f80bc36d037f052da05363427f02b427fdb0fd5271435815cd1d030900c922499357822b476d625454774c6d9682d1f98f9192125f60a7349e2639907cc4d7a8825d267d47c4589265e0db602bb60ad2707142b0903dae4bb7a81229a107a88315330665a198aed85a1687a5c178a5664362ba66b8cf2e1596a4d7a8806628df7d5a05ac75ea2fe0f892f06628e4a483530692b83430ac97d5516511)
(k 7 11 0x1060d71d8c6389cd15ac76a6b32f6c356d92e22fe02d294d2141c14858ed7801abe27357a1a42c28d3c42c76d43515e17a6d612348de29048de0e9482627357ab52b4761a85b5b680942d08038f5187a80762077996fd1fae682fb1b02c5adfb6abd49c551)))))))
(br 140
(br 174
(br 146
(k 6 9 0x990df9c1dc90c75b270f916c3b220a6a3ad5b0275d530678f46c654867360cda7042ddca32994732348582997887d32222254c36a305bbb18773914dca11275b2d)
(br 114
(k 6 8 0x1905806aca225ac7aa011652d63011632d19059580b0ee189c0f85d1c63aea4416ee1384477692d6353)
(br 118
(k 7 10 0x15e48b464b63b8b155a52a42c16d282f5417e4b444ad8c11011090fb1cd48224e05b2e4f1114f4d0aa271118a3baad580b5511cd03e05ce8e6a40b55090568e5b4f130aa271107422abcd01eb520caa8324fda23883158ef24272d194f53)
(k 8 12 0x2d2d92e3a16cef9e2d14ec7b4379fc8bec3ee3833923e96f28dc440e45c835505c8c1fb271904da903f65e21f07c5dc8c5c2c27de19520591f289d6ce508e0c4e3a03c5c0b6e83ddc058b9180b110b4162e1d295461bdd42ddea44ec61214c17353e8a73a4617b8d6175d05c0c2d8749ec73463b18ac31afc962de7d030ab172313a9f681dd4dbd8c535b4f026230b04e06b61d08d03772782e462763092f))))
(br 166
(k 8 12 0xb510cab1ed05c3e0dc4c1f365477f0b4a3d50747d449c756286f2b14ba6e71e8f82fccb97eb646e92ca729ae561cfca5e207aee8f8daa5171b30628f746faeaa1218b5c5287894ad7653697888e17e4bf5ca61491b01d4630b645f692529b45ec46d147527691e3857ae6e1854aa31f13f4398f1f61546932e4e2201782da6b8ab4246336c4bc3a85875fc0bb6b5c18863131a3685b5f041447e506321d30c2c28e99fd63aeaa12048321d7f03f19c918831d8d68ff1fb471ad8623a0fc83eb0653195509ab61d6d06e2223cb1a3ad0908e07637fd7270f)
(br 146
(br 180
(k 6 9 0x3041d6b03b3602cff704d70586233b58caebc8da2e9af8246062ce44969df5d3d24a31741ff51e794664c7887fdc742b6338c43b15e487e519583f6536b2d1907792311d27)
(k 8 12 0x28cdc5c9bcda58893c9381d271fd46ca223e057ae0f9031b103d71ccc2a83d474198498c494ea92a8161ea2336ca0c63e71a0c81cd2ca26d9469cdd88ce28c24b71ccc298acc45a16a8c9a16a9e388938ca2301933c708d753c63ac43c40b0cae81ea55659b00f9a35b0acc5724ef3aa2e877a11a4e14898a79998a7f05b8b426a8ad9416d09198a158c896b69e22338b4070fc57c29fa01c64b71e15c28d515d6a0c6a6fa32749))
(br 182
(k 6 9 0x23b5522626a938a536e6870969599a262f994a2395f08560ba731550645b130dd8c33529121b239598a7888194d49cac621b994059ba683a4705898ca11cdd3c472731117f)
(k 8 14 0xd731c2f044b8fa92e7fa5186c6e0b89a5f1c4b0c45ec49c530090fb3485a681607b9d833a1693107cced0679a4f5739377ccda9090669ea1eac62944c2d530266bb1f0a7e8a9d52a40e692859e3e62e5ea268c63c97a32702d1f19c5a574a0980f7e103de9cc4188bf25bc2a363d5550279e1582e8e0b8ec564d09e48392694968c8974d5b0ee1496f092f46c60ae94a50b4ac67aa0267f233e117314f65)))))
(br 136
(br 174
(br 110
(k 8 12 0x1d3b878150f119b585a6f1bddc779107de5413e5dc54169789620ac0bbc484f3313ec6446c408a84f62054588abbc0c4d1b199eb90ac7427b4a18de2d02d6f5f92e4fc45e216cc8d8952da363071da2a09ddb63820a8b6636f312c431bcf132bf6630b4f8d235ce04c9ae717ab0ef020fb84c9c544a9d82cbf605a680e2f102e8cac1f2f8e10707c47ec7dd8c269e28cac9a0fd8becbe175349e151f7639b47)
(br 114
(k 7 9 0x1923c48a223a36e43ba79ab58c3c16aff972635d0eb72190e89e613d6b1878386b1fd1762451318785827645a43c488580e0c82e470c4685a8b58814e87d89d0b0ce1ae440889da2e8b63474f)
(br 118
(k 7 10 0x8c11da63556ac071351c44113f9830358300e4655ab2f736c05c8d1b07579a11da5960bed8902d07a301f2c3b626344d2183b580b9997a844769fe9b617ab28c6f72d2f58f5013cfc9488bb0657f5bdc1b8c98ea4b43707aa0463170b89474f)
(br 146
(k 7 10 0x629961ea65c6aa80e1af6523060387d48660387a8910f547ac18070f5890675e1ec5c105d41c6b481e83319471b8a03c64c60e4e3582ccb48aa98c37afae4160e132de605f5d1922333fe9d7da05a5b58c60b2445f148998fe80b1fdeb0b5bc0b251b8d4f)
(k 7 10 0x548cb8915716ac54c1833c916e28891a072f45a20cb724071bcb1aadd8d10c1c153b8de5ac746619540b2183825331ba91992446e2635ac91054f20f92f5103ba40dd8889108c793acceec7ad58a98f52ecab37eecc86c2ec091c4a3a782223b48351507035150f111c471f1edc509ec60713d1a076b1a4c51105b762a448ba15bb4f47db27)))))
(br 186
(br 102
(k 6 9 0x5502aa2c62a98c5106e06513d690f17c2d1958a079462a9f2aaad632b14d2408dc40978ed9953d1c32e799e4369194a21c83f6b4645117e8c65476307)
(k 8 13 0xc54720d572c0b358e56b9107c506aa6302ab10b02f241b58af9965a0e1680f5dd17d5ca5e23e17b81f22a30b9455ddaf81474f035a8f155435a3d4bdc6ba11540e2a9fb6359964fd50ab422ae987d789657ea8a1af0fc15100e0b14715540701c470f17901c168c47f51ebc6b02a160e0bc47dd028fb69efe4198c0b33c7cc17830701c163591c06a583550dc418caa98c729bccb423dd9af3c2b318d69a160e9eca1951c8500c3c6547691543297bb951c0332b18586d035780b4f65079b))
(br 146
(k 7 11 0x540538a2b760325a2a6a855e5ac9c0b0572c0ab66342ed18393865e3d792227151aa150b3572c168c82c8d25afb5eda79982fb582f566c9b05ad7824d86d4f4dae855234d9b705e43faa88cc16d02e6c0c2a4ccff1218a4416cc9527ea3189d30148c96b59a86b349681d78064b4a60c0b4a49fbc21dc78293b31d1e29a46307270f)
(br 158
(k 7 12 0xa5057c4f0a38ba78c5cb32cbcca4087f5d6253783bb79b193a0714858d85f171135faa1fcb0540a8597c152f73f33549115c307c9115e56b112ab58b79815c48fe82f8f8c4aafac3ff5f625a44b1d5225625787469e660294f2f547062650b4bd53c5c0314f2d4751978ac4362a0da5f4217bf8d602e625e26a8da3a7bc85a1502d8958a7d182a4f1a59415136b3327)
(br 166
(k 7 11 0x1732e845e558a3ab2f33054d23f8380a8dd284cda5e055ac29099946e8e195fcedb1a3332706ded07e7db638262bf8d20a80e6e03d8d685e693f1544c9f2ea340e0550da5b49c3c5f1b43c65470139a9b8c61d1bad369941c054cd8c174eac6375a06d8cfcda5e3b81c52198666b3f32f71ac0713f4a5d70c4738475a329e5384bea3630b9b)
(k 8 11 0xba9e0a763474f0553b11d8d3f14278c98c1c9c6d278da36bcae80e4f363183e6a71fd0ff88d9140928611f40a39160598f85026670889ed810a30f1e50b81ba5817915629e131e046b91332314e9e2946cfe40da784c7cc36aff918470df088e1f8dd3a8eec0df0a04cc6d03a476de11b68c0d87cc083b6d09d387938076b4a56c290b0cd5a5191ca3b11da1fb811b4f03c771b3f639b2f))))))
(br 166
(br 115
(k 7 11 0x834b849940984813093faa878074caee4d21c88864d89092101c2497b888525e0d82ad6a302b225f51c4849831342b12221cad722075bd41eae50bc49082e24c182f86d70f092307d4ca1d00fdd6a7624241d29230ee1f6b4d9b)
(k 7 13 0x8f143ddc64e783832e79190a4f530b3ce68c09042d625e0c44caaa01dac07ee272c0a83fa2221836b07ec07c90f092335c0f3617dac0f35a8f14d215a1e462f9c83938c87604c3c3b8490b589707bba8da40993e28048a6b4e414e791978e7391d8ac2b5d59e72be0e3a1944e0e026d212038da1369270f0421227194b65c0a99a8c4e0246d464209da44a130f2f43))
(k 7 11 0x2782c4c03e089d0c0b659aa2f8bb5a5d9403a7733a323138059190e8d2e2202c4c1a878162286fe9202c4c274304c8621a780b94858360b87a187e3a461a50c9cbc038c8d6230d6ce9a1607e5e523b362a458accd2787fa15550bed20e06d220546d4656d20b094301c4d0b00f163b3605a5ea9b891585f6b4d05f0584b5808a4bbcb8994606ceebe2d97436521))))))
(br 114
(br 136
(br 115
(br 146
(k 6 10 0x5d76740be092b68b24616462f203c1ef580eba2e56149f86807170ff21c1721dbcac6f3f214f)
(br 190
(k 8 13 0x5f543e97d87e446f211c7ad115bb01ff1a173f878d5d31985d941498814a7e81fe1e9e8e0183c309bdca334f157d2f101ff52368788062a4ad67945db6c682a03f4ac8f4afe07f46a061502247e703fcbff54cc6c02f3fa9f522302e9e06cca9f5223790d30f115bb0bafe8d0f3715c368706e193453ad386234de3c8d872b21c330bb782e6e8e2a8aba6038368f55337d2135472f68a85ca50b81e20ff178add8e11d64454cc0788fe8dc5514bf83fc3c03c554b3a61557c4591f330b86e0ff8d213f)
(br 201
(k 6 9 0x38881fe4f978a8b63f592b4ca17c94b67d6d0300e9dc321d7c324fab56c8d2c86f3e7e245544f077d21)
(k 8 13 0x39f54cc0c612053c4433151b01eda00cadd46507fa79b8fc0305f763315194442ec48bc449b91a81bb03c45e66914f210546d1b819f997b88e0f0b86eb21e57446b687f93e5e2a02f792340e66360a65154178905c3db40c2a81c3c07fcf978914d17c4f1475f10fc8fce46c381fe23c080e6e569e1bf4de6dfe0ff259a2054eb4ae9084f978a8c20bea8da1e060474f4d5d0da4d4f9f1bd45d27e981f02aa079740f14f8d214fb05e2a194cc0c34c48e69d03878bc40a36ec0f1179981e3229e425ef8603fc4411174dd643cae8bc540dd6814236d03e5))))
(br 127
(k 7 10 0x8713ccfc0f7234e6b40fd0c47fc4f10ffd1b68e25f0e5540d5906c5a10afc28283882b4894919f0851c1fd69482a0add8cc357395c8564bc0b86844177b41e21a2f1505e2a0789bac81ea479d0f861c91b0e469d22e33e70d164ed8d57214f)
(br 119
(k 7 10 0xb484640a9e57416ac9470460a7997484142693c57c621c83dc6476818aaba2e902aa1469ce45da9af15a721457d7ef0415a4288dfb7f5e578c8be0a434b4141c01574541b368140c028bb5e2e06a5b5e1ea20d81ee5a1b8395d6f5f2173)
(br 143
(k 7 9 0x28780a0287829057f0d2041fe6ab28880e8dd680f756d13c5948d324e65f0705030ec5e2370c431051b06c052b016b5bc0649c146e468740a366613c3c4ba349383fc932f3f1501a0e9324c930577034153d0662b26078aa46722e60ae0e66be0681f6f507432662b49eeb0386274721)
(k 8 14 0xa21b908a210ba922ca2c80c28ae90c687d8ca9e2108650310a45542b1c83815999ffac83ff1381fea2731a0a11a4215730547415469641510c9828b232cfa341595c94d20ebe762245c1e590a82c9b9ce329694a7868e7711d8574f3441eed25a42329da231ff1947cc1b9440c238781fa8b0d210dd02cad237e80a96650702eca7b43c4355e2588c8ded2132a78a22702d6f116500f71f70fd0b5bc6e4326560613317f43c0cdc690393d444f215f190274ecd2cb26221a4765e2178ec03ddbc15a46c2f3f152343308c991a4ec9ea819930f5131)))))
(br 143
(br 166
(br 192
(k 7 13 0x6bb083a118e65216360583a03f6124616375a1741a32178e8ba4a91d342c848f3fb89abe23e64ac07950bf86e509cfe4270f024bc95479abce1a420587371957383a732b2f105e4613cdc62c91024bc0e2f893f5cce46c141193491396901f3ad07aa68ad092a9185b285f05017ca576b918b62f829c8470505477d50931cb)
(br 177
(k 6 9 0x21d1c14b611ce6e32a398292f10a6550e8e313b0ca621083e6a9654d0122923c7e8ec8c2c91729ca5e0d08f560d394bc9923b0bc85b399c82a7323891b)
(k 8 12 0x2305f0e76118582221e70674cc4ea812852108d1c6c06d2f13aa01647122b836450a422b48c3c3987bfc786e3286e22965598418415963fa370169b2e228e0463f9375d178478797218105e0db0a5c540594ea8e20cc2856179182a3891308351c17f2c7f52e2fc8fcd5637aa08f2d2e0fcf546c56241b8f98372e0bc55412072b112a4850552e7383a542fb9cfe646a439ab92e4e1a7223f21aaa72059bc45f05ae809e52f232125c95159c8560b230f6f)))
(br 174
(k 6 8 0xba160282ddc915f1226f5f0bc4e68e561cd94244adcc64255c444732b051cf223d4c84781034cc442d3438a397c320341c747115cec375f5b8b)
(k 8 13 0xc402d5c4d0d0b72e238282de7543fc06f543fc014c447aa127ae0dd5330cfaa3eca2265816de49a24fc273307449a44fdccac671ccdc660282c567e9a4995a2b3902c3e0f9267ef21abb6ec0d33df2b4761f8591948050b672571b71074b6761981b733f2b8b008e64146c051789584c8d82b88df050b6f00a0b2f12ac79611b1f01a9e1b65998ae5d03ebc7122c14a1912f1c49c07e45544899a24240b290d3f3115)))
(br 145
(br 115
(k 7 11 0x2a0445c3f152b17c552c8210fd092b07e4a0fd29230d22217883f432692b08c527e9a0670e42438b8663a4cc84378380fd890912a1a521e7e0066e6607e86ed25a0f407e9bc792864d214c38b8068490812290f3f2b51)
(br 127
(k 5 8 0x2f30525c94b476521a40a829799680a4dc14b40fd828db894a153b8b)
(br 119
(k 6 9 0x4d09abe3216a94517f0bea24a2f41f65a17b9272be9a0a4b80510af818e23b29032e31609a1f61b1dde8690cd745d7c174d45c420fc97a6a230f2d51af)
(k 8 13 0x2ea24582e4599a8d78a21082ea30e11805468ba89b9580a23b286f3391bce7c1f71a9a1991a9a1458430e7da4dcac02a8805152924411ba8520a1a618a8651fb0296959f9d8a219f38ec094580f37108184217515f0a21e3700c5e203f4130e421761d443cae8475e030bb5203f412ba46426e2e00c4e0a07f2ba07b82819b806ca03f61c0f73721186ba4aa1c1544cc6510e9a439190c08230d05c230d48909be8b498bf63b23153f2b19))))
(br 140
(k 7 10 0x510500b87f6b24a0a1d51e302b4d0de567705cb25aa20b0a37cac2e8a83fd2c8ba2e5642463280fa87e824ac85340b4ccce7e174b4ffc635d9c1105c86fc1e5743c651705cbb19ac909695a88c92e135a4a5269db2833d503f60a190e878192709d3b3365175101e2f21be2325052f1531)
(br 134
(k 8 13 0xa3512f82874468e805469283a5602a35357da446af84a0a158e9d83b3d2385d3d2382a34c684a153d390317425478b05419eb53fc0148f2cb494a56c6a9bd6a41ea6a87e2bca0fc5b762e069a404b286a1f92587e9a4ac0fdca86a2042f7a90965ad0bdc3f4ad690114f072b41fb15aae6806110f51029e00e7c3d594ffd1d34439080fd090f01d1a2e02494d2be0481709017accd68bb380f1e1fa05ca40e4a692b25c1e084070f0f5354890f108487e81229df3f510b)
(k 6 11 0x3291865374d695f0111a40cdc42be0da720610c5f18c88e5697c07e9eb9d1c0c550bfa4212560c89f37690ad213683f6ca061087f70fb3711471f8bfa34af89e2bfad07fe8e3f1fb2b4d0b))))))
(br 174
(br 96
(br 146
(k 7 12 0xe6c509c1432429922d03717bf17412272d9321dcc640704859583b051ce763a0890d2b73168c815c484859f8628c8764f8c0ae2e6e566290a0989351070a059e9983fc6e8883285371650a5a08a1c03c49b8b8594f33535f)
(br 134
(k 6 8 0x520d0c5b05e6ffeaa10c4c155b5d3d0ac69e305415737d070ec1d1da060afa20f3c0ac18e8144c0a81a1c22b68e16afc2fb48ba268620da45fc1898e85dc36489a5a155b09)
(br 143
(k 7 10 0x398281b6fcf24c4495238a81fb2d97c87731910722750cc54740f03f67655a07b43b0616120ba0b890901c1215a3a7b280323c08a303158b89c070164d3c1d1120616120162e06912b899238183f23cb56394474a998180e1cf8657330bc9a988e732b152f)
(br 136
(k 7 11 0xb64e0d28e2e812f2144997c8e265b2720d94445b13e26471f926475b2f1500ebea0397a8b607499780e03af81ea08c0a3eda788185214778a1bd3a662d87895a471580dbb33ccc0b0f93f812f2041e207886e66238ae04219f86ebe28e04acffcdb1783c4bdf0c190dd7c0b3f2056d5c078f48dc2d82cfc0b47810d4f59)
(k 8 11 0xad7c260092b695f05f0969e3430593351a978c418b29e66be32154bc4f11c45944188e1a238b89abe06650900c2206e8ee303c308e061a0c97c7eaeb2162f83b354721c593f2fa18363f0cd7f540b05416361da3812be061b8ca123b11e12590b194b23256e6219c622067b4190f12b0b65ee0ac64b6ae10656320b68ce5155b03090b74602464ac9c0ad0c4c430ef1815350062a1e22e9ca2775095b2f93)))))
(br 78
(br 146
(k 7 10 0x4310c0d48b98865a767e07dd1e4a870b2a61a8b84f53336918aa626be0288727c605d7c0b99266be2696b985373c50e85f7305d525db6b154c16140700f5536f07fb68b207c507d4830317c2eba0ae1c1b3f73090b)
(br 154
(k 6 8 0xb0338d0c15a682b3f437310c3f4d10c25a18995c980b03c44f14db76c685ee3b0342f99e2c289eb75e0b61e3a68d08e265b810bfb6518b6dfd235332f53)
(br 186
(k 7 9 0x127ba33126bea1e262a2527da059cd2625c743921d341416fa1214c892f727033692da154ebf6c2725d12932f707d4d09a787d4d0997bd58fa43126faa7daca02e540347016127f232a780b41613ca0665890ff)
(br 194
(k 6 9 0x5f00b7d2f1f5947d1991a09356a87f8985b0ff8b1a22dc997946ca1fa8c2d332348d2f717424d43fd0c470cd3e6fa01fe168e3991c4d0b7d1f0e52fb35519cafa0fb32472f331b03)
(br 98
(k 8 15 0x432e88b7d0d07f8261e83c5a03f4e1cd45ba3009aba0cf45a0d439fc9862d06a1c0d4397d90f525504ede1fa6728d9585b0e81b69c7829ca2c258683f0e9afa06218056289926868b7f91cc8b7d0d37c4310e5c7d43fc0f28d0e6c878b82b2fe19986f171f4cc1c0b0cf8c355f345265627c51e0a0b7dd3394372ab78cc6c0cff48d116366621e38fa1a46ae8860ac6a33435d0ff3f3)
(k 7 10 0x3e3953ec5f63ed48d8692b05a1a2c3e82d941dc69785d9f9d9f4b64ea60b71aa64692246a997b80e8d0d2f081532f11aa7daca01d948b5d0ff056534f886078a9c982e0e16d4e34bc070ff3fd4f))))))
(br 102
(br 105
(k 6 9 0x218e61bc6e9e51535f051535f718a21cc9841b2a7896a2a6563228c28e644af9351617d3c4715537d)
(br 177
(k 6 8 0xec15dce628f1926737d0fb1214e26340329c9ad813111f40c033d2be209f38a86e95115347)
(br 186
(k 8 12 0x10604d1e7d0a04cb61fe7d0904c1bb96a43eb7ee8185aa3260c926b641bea143eb8dc4852b08e857105ade569f60ca9e1285056de2d937f712e9325d269f6e2098a69f78a7ebba24d0b6a0770623b8a7d9fadd832159f6045116d4c862986edd2b3e89b7853194289a535b2d555f30fa12850b5c7261688e855f24f8cfd4016b5f4278491d26b626946153fc29be8935321ada146c9324dfc4e32fdd88e93332547d1b1ce67c65f55135fd)
(k 7 11 0x3509132181ff16678b4469fe927129e0adce8e2aa61a4ba4f2660e350a16c9a8886531060a75090a9444329854a24594c534f14c54a31fe9f24588d4f0aa9946ec2d9c87e5b431f42f5531f424a214dbc7e2a26aa0b6a79e16d4cb446c585dc4c6a9a7916430922c0616e354c5439c6826861d515fb1b))))
(br 90
(br 105
(k 7 10 0x1bc6e8312d454c1ba98e6329cc1fe867e7621f18560a92b836593083652b5317c5f9be1f515932b51190fc861fa881915b9e0fd8f2b106cadb0cb2a1fe8ea6163982d1617fd7d49ff2ff97a8161fe2f537d)
(br 87
(k 7 12 0x7aa051c1225f637131aa639a4c05cfa4c0b17dd6e354cbc43398862195c983215e45765df4a5811dd206ecdb339510c560cabb7857ed0789ba9ac88e02c4c33174ad0c243fc7312c4cc98c968ee24eec365a06c2dccfc24c14165bc6158dd5d9685d4c53335f51)
(br 177
(k 8 12 0x1f47d114582683f51c2cfa1c48e1b9686d656d4ca211e479232ba616aa7181fe176a14d1cb60243fcfa11d654c2cbec4c7d1f4445b8b28847730c8b22789341fa8e160bd1df42f1bbb6e91bacada98fabf14d1c535b344fa3e9028ea61626be60c8a6b60b16dc60fc8ea6171fa02d4ca23616eb5c611c3fc47533e8589afe8fa1265a07fa3ad9f4449308e161fe05be898b716059f47386c2b9b96acad80b893746f0ce579cfcc1905e18de37103130e1a8ea6515fb)
(br 186
(br 33
(k 7 13 0x1351c2c4d29ad9f42d9f5bd2a40a7d87d6f24c3d503ba238a6b67da924c1266bf611c2c49a694d6cfa9fe059f4435b1b17c288491c2cfa1ca3eeb20b9264733650151f79351192b0de1ea811645c0f54080f1e540e7cee8591740dd828b7e987d15b787aa05543ea4d94470ff3313)
(br 42
(k 8 11 0x2aaec644b499a6ca224e32fe9b7a05544ce50fbca9f61f5c47d239d8325672bf8dd9162da68ca27521363f436269d8fa192b2044d56d46f51bd624150696794054dcdea5ea37a8de25cb1fe40a3fc6e03e43d502df217a90312deaaa1945b3ecc82b2a1203dd964c132dac8ca8fbafee0b4bf0e470a20fd0914d1c2c2fa980d5328958c9a2a511d4c64c3a550229a4dbc0bd12b1301aa6b67d2fb)
(k 7 12 0x224957292a7e6660cdd8470b718fabe2607aa049f60ba06ec932c91cced449b7812930f511e04639b912472cb7a812932cf28dea08f1332c737057963fc32848deb232c9eed49324707dc8eb215d964ccdfdc652bc4d659f1060f765930b45b8f917dc60c958fb91d64651942252a1ea161a1fe51092fb)))
(br 195
(k 8 12 0x2f4083d4510dd4e3404e98121ea29c08b60b14c4e340f5408a2538d4f92bc538104d16511b65191538d4fb2fb3945904e98a7024585ea605a8c6dd81fe07fc586dc69da9816a273944a53e94de47d0154cbec4ea448c681ff161787fa598d53086760b51024cf0599efeeb53b14c144ccc2188647533f0ad3f430fc8ea61629be844ed8bd4d6c37037951fe015e4052d82ed6ec5314dd491299447d5540595a94fa5da441f20d532fb135f3)
(k 6 11 0x1216190242f147650933fd33529f423e8c88989f224cce4446b4864ad0c0ff8b05f72f225951d2602cb7122f9db12cb1a099025e76c6aca981905849da718192d2b938d51))))))
(br 84
(br 105
(k 6 9 0x5632850561b732fbe95e048fa1fe169a179943f1978e4c3f7187fa1859af32a98bfe30cd7c153f51)
(br 87
(k 6 9 0x511342a51cd76c687351af093030143fc4c39818a70b0ff43064d30562a8848b62d8989f683432f)
(k 8 12 0x1f40ff530fc0ff0b2da185e03fda3a601c0848994429d784085869266cab9021a25e060c0c2d510903493a90a7261eaca18aa616d4d64a35e05866263f30161fe1a03d43eecc09b20d33038310a5aa21202613062d10ca7521f4e486130f502706c504e4ccd957f44415255f42f16c4192c0c2c253459530b2ca2f0151d2dc98a70b0ff02df4244ca21cdf42dd685e0911c3fc2d3465532880b66965945e058fcc03831f434a21226bfa1cdf407fad81fe2f7d4d03fd4ca21782d9941a1fe167d09135f31f)))
(br 98
(k 8 12 0x867310ce67f202e441911398680af1822568726064b67d1100e325b430bf72626ca2f86492f18c89a130b036b65f15b980dd18362ab616c578c48b4c0e11192b93055a639c5fd33907035561cce6242a3602d34e619b94547c2ae455c48c9f28caaf8306fe70505a5c73b7c88688be8181d7d2d8b60f81a22169a7381602cbec6c0586a0c457cc1773afd8e1050062e164a26224be63606a0c445b099a60f50bdcbb9a164a7183a187f8e343028d90bc18a72503879740dc7a1c7e1a161126abe0a9f83f0b0c95b98e343028112b199351)
(k 6 9 0x5d3a92e2194575b45d9b54400eaca3079a00c2a5183ed8d09ada1647c05a0d265ee24d4fb4443d5947d1643e058b2e67d114d0bab2a60b61403c1af8075f1f8835f857351af)))))))
(br 102
(br 186
(br 146
(k 6 8 0x17e05dcc555dc98c82e550481719075f074671681719bf93e31546517a94231c5d95c415d0976ca3b45f1c164cc420c168417c502f5e2bc5d7cc52b58223af2d7385)
(br 134
(k 5 8 0x569719ae1d01c8e0b9dc8e520afa2389a12295b13c04c18e809830513)
(br 118
(k 7 11 0x52199bd7c268485a52b611d7c431911c4f440baf8c4314aaa932890ac641c1318a3a98032b01f5463ea81b4a664a8f81fd13dfd45e39e389880e0a2efa17a97ee21ae06fa056d20a294fabf65f37131390b41b8b9880bb898815f54c3882e0afa168ed6d340c97cd3f4c96b8be6625ea4bb5c1f31711c63e17051393)
(k 8 17 0xc4ec298625e29e2982a5c640be0a9ae70a398278c8143f47139311b40fd05537d03229e0c15f44f53014c71d93130b6a6065f52649a99b8c219893e739f2bfc883af3971c3c46c8cc3e8adcca693cf57f9364c241d79278e1e25e22f8aca60e69c39197d155af27ba0ab062f83be82b6f0bc99b8282f51265ebba24cbd4fe6e1b2610f12f131527ba3e9bd7eaa8fa05fae4f1c2dc9eb8987d6903a1c82be83817050e96c5b53936d03e26a3c99f65c0c62898369705a52b6134142696cbc2b98348daf96c07c8da7ea55471353db))))
(br 204
(br 146
(k 7 10 0x3e718adbc7e21432ba0625285790c50a6b425a1e3f8ac5d20d954c3143a8c18c681d0b7a20c3e71a0942969a87f8507f87a149897d4f1c5c0ef18193f0fc5b0ae608c648d149f91a29315315)
(k 8 12 0x12e10c632e7fa1884c134b8fa9a8313b3e80e322389a98290f01f2a69e0971f53511848530f4bc48687f819c4d0887a245b981a5f01a8e265b53db0c47d25c266a3ea1d80afa3b40e9e051da527e3223a0c4d4c4316dcc1304c7d431cd1180b16fa03ada0382be88d1b5b0a4fc3ca389a99781bd1c4c0da3ada9ed846ada18057d0bd06715b291f41d132b0a48e0e815f41fc1ad91a4713530ff15))
(br 198
(k 8 14 0x23050ff0da65071f47c730c23e0feabe8d818531b0ca6d690adcc7d1f08efa36061187f8531b11c139f304c5e2971f1aa1f7d1b030b7aa4594c7c69230ff89a114c290fa52551b0387fa787d18b6d4c0a60a436f0e958268e189f47c853e8381bf8e634b684c052f0260a56b8cfe43fc851cf5a00c14adf41c05ab61fe520c414da13530c4fa063e3e80e2dc6a9826fe1f7547d61030c2a604dbc7faa1fe362a24f5429c0d420a1d0f10a0a1d05415e97680f835519231da0543f554ad0ae30700daa0e8a8d82ae30ca1d93311f51)
(br 180
(k 8 12 0x7d05098122f105b86da9709c48182685510619ab6818d744818481afe10a3135a10a6aa29b6818621ac2d7a8e991244ed8ed05098fa2f11bb68da1fd9b7b6246d09030ace6368da5ea60a56c261fe2a56873852d06462aae98333e656e35123086537f0fa520fab3446560adf54c5485db3b4298ca14397d052146f7d6d4b8187e09f2aa3256e35107354a629bf9abb62d9f4623e8131d8fe978b61fea62a0b56c620bc4148f21f0c5e27611c1655f40c31511f)
(k 8 13 0x1aa29bf8e6530320e9e07f8bea60b6a60a65ed0320e9f1229bfed8266514c3548c6a8d9cbe8d51b53050fa7234a9b2f68263288ed51b194c10382c4be848a639afd8fa3e02ab41dfc0c02c580c2d11dc4189482a989e3f22ca60a0e1c21fe7e07f89819531d256fa0987f8291813470a64fd8d048a61347e103a12188a6268e0771428060e40df41fe03a9828d8a80ff6717f1c657682373af15e467197c1cd4214b4be462fb8c1f1c5c57afed8be73030c40dc2b9805e30ff1551)))))
(br 96
(br 186
(br 134
(k 7 9 0x4090e5a2385a6f40acb4859bd1283ad3c633d94df67a1881831d028980a5f08e0a3e0e814cdf4651b4cad2098521ef96408bee8e16949ae1207a94d653c1fb6f8373217886cf42d29077c25f2b414058147835b)
(br 118
(k 7 9 0x20c09c1cf80f583550cf690caf88e160e70a44830508369335f087332b0b07daab6e66b82e576b8f98aed74f0675619d2807ab048bc1be86dc1af85abf106feabe32678985667af81a83470bd1)
(k 8 12 0xc8da0b898585585ab9566de501d1fdc7066911fdab8301797aefa730e5edc71f5475605547cadad79318b0ad110a0ae6039cc0583a9a7ed85181c98347302f105730d62d78375b17e0be30dd7f45262076cae11e04354d3d640c82c2485a10320b29868788b22f76288553a1db02d2605db406ed85eec5f05aca9e082c8caf8c40f18f062f0a164140517058418c83af82e1078e2ebe2d8573af51)))
(br 198
(br 146
(k 6 9 0xb2054ac053b3f0cc7e160fc5b430a02a32ba07ec17064c0b68614620589e3237fb9542de28554b26656a60284c1de30ff)
(k 8 13 0x56f8e75e238cc2e0bf6d58ed0514c7d5ff1f9154ba16e440ae65303a5b3ff07bc987882903de4c145c5441be8833517aaae8594a11784744869cc4711e254d3f6c23ea815a38a43c2b6d8521e9e5ea1f4b75e3551ccf16c760a52074f0520b4a67cc3c47d5a18903c47d5ab0d5aa09b78527e2397cd3f45ba301c1307706fa1d9065ab6520a2a1fe1745d0f708e699f948ac35cc0b0561eee6ca0fe44059480f1408c95b98ba52878c99b65736c354d3c2b0ac2b4f130530f94f5b0861d2be30ff59))
(br 192
(br 146
(k 7 12 0x625f165a42eaf83832af4f1da52072c85a4c8f0539e15e115fa689278286516452890d2b11629053b3f0a459149585856038bb557ccd057ad820eef41b8bb557c3b2daf857301426e30ff)
(br 154
(k 7 10 0x2c3f4306185b284d1c0c5e90a8e17834fca44a8fc2c3f2781eeca3256e6048d45b10c0a265f2615887c601ad9c62550c3a56261fe62813690ff11f5a06d6c142634e044085624bd4fcbcdb0dc2bdbc336c6eae28c2bd2db0d4f53)
(k 8 13 0x3562493cd1aadf278db2c2dc994c4f840ebe9cceb76a9c895617be9a24934f050731fd6ae385b3ee58fa0afe63b624555605eebe7dab6504c1905b280b136591215e9768ae099960d541b3059aaf5603f61797aefa1206196ac074f075a795c48554c3553d12bee7b610c3a5b0302915a787b6cbd40b4a4561e15eab6c131f5c60a09994243eb8c17b40e24d511c4c477d00f8c6a9ae061207ba3add58238fd4c579a284fe40941975fec130bcbd43f099fce6886018bd56e2784ed3fd9c645d08b6e3ed8905150ff)))
(k 8 12 0x16ca6488a526530f10ee5236c98daa62e041f4e98982f750afa85c0d6be9b684818da4f0569fa3b60680dd366d08530d4f28c561970616e1d08181d0914c1ea29e9a053c1a8ad7d41f95e9d086c483a0515c6a8611cecbfab560ff340980f72f55f5cd0523f13420acae50e7dc48861dcd0f5150ff01fe0a3685b5c5d016520742c4d786f0d4b7349e15b8c3e3f0d49e1ae096afad0806db0743fc3d406adfa6da1036d81636a9e08625483c6140b0b615cebc0ef187fe9807614166b82365b40c0b0d6148953af1751))))
(br 90
(br 186
(br 134
(k 8 11 0x2ca68432b1648ea67621f18cf6519e568629828984d732f8660f0240e2e0afa2689b32098be9a550be2d4d093d04c37178a6a38762d2922c2636a985a5f4d595b1a40e4081eab29a1f4b6694daf08e3e83a98a90f98ba685917136500dd3728788264bdf4c3cb3520aa5ee1e2aac87a85f303d7dc34b22eda0b825a39f4bc40f98bb2a681b874302ece05c361d442043ecbdc4183e61a2fbe03c0fd372d481e1ea334bdd060d8101a3e60f17a713090b)
(br 118
(k 7 11 0x724302c2d19ada6872432688319e30769ab61d8562d19833ab528b8c9881f3548b85618b8a444735cac14cc4e4c5f97c642385a68566782d1c4f44191c80bceef8ec1f20c5c64c45f0c9260905130cc2e9afa0be3fa2f5171f47d4d09cf8831955005172ba0c642f53f89c98695f11c2c177d0753)
(k 8 12 0x21b44a6da29b5c43398b72653c7c10bc44302c4f4411c2cb61e2a61a09ab6e60323fabe369356d4ebc0669ca62a4f956840b41a8409828137d2985e3e088673032620289be8aaa6059cc0289be80ea7821a189347d0ca9d7bf84995455fc59c110e160b2165631530d01c595f188075f73af510c50b132185145af83b8b5b7304aa3e44d0e162c81c64ac48aa85ee34d78383616a88277e40a5acaf97a552f436b2b613f47c5a45b2f94cf39576ea04c34e5c50b814753db)))
(br 180
(k 7 11 0xc5f48d93cd10ca146c9c8807498ba8427db683ebba78d5300b2f530ac52218a443148faee8867391064260291df403b789407c8f90237bb470b530d7f04703c4a980b2921825e9c4ea88189530d057dd4326497ab561fe2bf5402d1c4f444373db0499281c641692824339292dda0e1656058e601c3464bb0385f680b0ff4b19e4cfc0385a4f8caf3151)
(br 146
(k 6 9 0xff1231203e3d781fe1baa177da1a34c943e0583d780a06abc2c3fc5c93038623e1f8c40d9fb986abc5416b5496be73db)
(k 8 12 0x1ce1b530ff4bb5317244e74a298a614fb574355e058865ea710a5ba8b6a8283f62dc99ce4402f583e61f249a37b54cbc54290161aa61fe8a61aab170238d9fe83e478146e24343d06d1eaf543fc3f17c7e7fadd0659307f9fe87907cc983ff74ac0d82a7287c9f8560a9fc983fcff40f11780b260ffdd290a52b730792ba593911da1a1fba5ca02b097856769f8bea07ff49a7cb5e2fa81bbe40ba47ccbc3e40ff375359065bf13056cad516e2c3fc6aad97dcc06efc32838c8aa0382a3fbd66f3245a4a1656168b236b64681c890fef580e098d8ff9766a8db78591b255f53db))))
(br 84
(br 186
(br 118
(k 8 14 0x98861589e985904f8c637e1f5c55a188597f541304c6af38c8fb8b2df2314e793dd1b81c84c3d57d4836f53fb0818fa1c94c1ea07bd0b482c93298c83f36b81b548306d289e995b781639294c4a515a1856a210656323105a9968fa07f8e4a4a202df54c7d29988a69514cfa76e303fcfa16263e3983fc0c9f41d84736d80cafe81ce40ff13038304c4373c504c6215ac956064af5f564c49e99cc15e98a26ab22984f6c07fb087e66e07f8fe81fe7dab031f333)
(k 8 17 0x974d0815ff053172d4c4d68996a6b20685f239ba5c570660c4c2f125dbc0a86d3909e9b78cc7f425e0ebf497d78155be87d6f0ae05cc41b5c3d4d7d39303091b78a06fd3a1c5c10cc1a120b4670a2843cc4168ce15cebd441cc6d217154c343c42986e0842829b54c2651db37c6e429cca67d0524c055087a8244c62ab835b40c0db177c26b983117e86e0d4c14a35efe0bff9ada2181a06aff8a71328c18281bc3a19340797b8816fd29dbadf1f30d418985848a6510bfe6e514daf0ff))
(k 8 14 0x1368c8826098c5f44393cd12e13a102faa69cc7e258207d07390530c1ada02df44a1069e6fe6e9c113d3090304ce7b607ed10b4d2183e86ee8fc3e83fa161adaa60a6163e299280b2986e089bf853250a71a00ca63e07bb5c968624336350eac10f34cd1fd8194c94430194c1c11e240ca63e2a037540289866a143350da9709c4818487f81a80dbf416818d734f20fc66018d4b5bf40a80cadc79a3fc49fd85f5a13fdd9b60f107f99b5fa64a718fc1c6718b8c7cc9168bf2b130147e2b014b61457a9988ce93e3c151))
(br 146
(k 7 12 0x1f858384f5c0502dcc0ef183ea05cd5741f90b4cfc606161fe1201a8ba9c28a662e3050adc63a07ea1fe1ea7f07d4ba2e16da0d6141653c51520e87a83a66088566a2e16254ed3f0b12a1a1dde8662f534d4b615cc0c4ec31950c4acc52d8553af)
(k 7 13 0x1b4cb36f680ae90660a5705c67078eaf0cf5c1304c9ea8d2bd35f43686b986d8d20c148dd7938935c442404535cf6c00e355e6bd08836b9fd8057d1f04c7d1f8d30dae661a82706d7d3098911a4184b544c1ac68ae1287560bddb4531b536bc6b81abc24443fc43398867303a0b137d00b5e4291216daa61a01aafdd1b828fb2e29b68169313117f))))))))))
(br 114
(br 162
(br 140
(br 146
(br 115
(k 8 12 0x37dda04ea4246f929183b03999c4dfb50bdd4e261ea0b1330f50104cdf232d476130f50d0f109e62d010322316958b96a130d04602f2ba0b4049d1707fa22ec80bc8560ae7c2b3b0acb45c4799ad43b13010dc10941d0b9d82d4b0ec043b0d007ed1280bc8769f2661583e6ed3d268fc9f01c77520f51f57103f3620ba2801110045f1c2b17e82f3e3b0d01a02f36a13e3a962798ec1d99e385fa3b0d075e4041e808761197e8683b0115e98b89a085bbbb48c95f1ba3f20c9986808b7411180d330f51d0263d5f15c0d639e808ae2d2b1721)
(br 119
(k 6 10 0x5a4ee223b36304f6f1a20a3423250dc1e4e8a0d61e602e4ad65a5fe2686b5d25230509ab9035fd044e0acd6ba378aa6e4fc205cd6277f05cd603939587e82e6b07ec3fe5d270f119)
(br 139
(k 8 12 0xf4360e865ac0507b81c9f05c1a0a32035ae2603414079f138c8fc80e191fb2b01a068b8c8050d13115ae0e0983e3a08a8227196b83b385dc70b4f6f20ff58e2e7b16908b31694814c1070d3303aae04c04560a0ac02322d05c5a1e52139af820e6a4a038642647de807258f330409b581ee575ea0fd5c3ee1ea5fde87e83208c84fc2b0e80a26961207e4e1e04dbe56a2e088b4aca53407e95af47617a7282271907b8d61ac143ec0650434e44e26004960f411d7f)
(k 6 12 0x2799aef3725f03c80b4dcdb80550f10ce3f2821a2219de41f93f8680845371a8844111868b861632345fe2e4e563219d344f33c8080c9c868371a89c420d19172b13b3))))
(br 171
(br 115
(k 8 13 0xa2293a82c20b41e2f231a081e6198d8050fb130d110dc2a2f17e67370325741178a9a8632c8a83e57677904111cc8a9082fd0be9d8c2c8ed2c38416d40e322d414bd04177b4148c0287d898680811828cc008a4d2f27a118689815de46a0d41191780a461e65a8462607ce7d5c33119a9a62a504465fa2288a3fd41118fbbc8461a6e6f86f5791a857e91a96e7fa6682232117114034ed2c5e82035e405d7494bc76460bd9c2308cbc5c4fa58bc1f5230d13d1)
(br 133
(br 102
(k 7 12 0x132a58c130041786b0b185563351f500a9a131c51e21f519c0f30d6126b188807cc5fe323ea7fa0fc714e8bc7d58c3f17f8fe038fc8fa8c832078d0d0641f36f30223e677428205c3f60aa13185d253e8c9182847f47cc3523371ba5fe230853fd1fd1f31145)
(k 8 13 0x4cbc5407fa25ee8fc8ca0868726b80f74519c2ac61e2f2054190987db1a083610465ec61378a43cc0287d89868885bb18383621034156e7607dcdc6483ed04d40f11ecce82f237c82665e2858c460798fc5181ed41504340d211905e0a468bea61088287d89808353306819099abd857192a446261184f3a1330cc13235d350a9411197e8ba31a08fbbc813230d370b40c21a79a90347cd046406a3ee67be5e1f887dc8c3cc0f88371a8c9f8a080a46422e0148a1e605c1a5e4513d1))
(br 119
(k 7 10 0x2bafc2d8d0de2e6b088509187b81c7f01a822337392d06b3703cc1137354113886fc641b9c9821ca09a81e6b90cbc80f31108cdc9d1413a0a8435a081a22960d6277f2e44e6e823228c5c5d6b03fe6e13272305)
(k 7 12 0x228d937055f07c524d11425191ec1bae721782230ac8a86ebe1c89c2f690d0645c14631c4ce1fa09c144c09c15c4641789e840ad21ee104148a7100f9d3a0b7c14bc2f1149c00afb85a45184559c0bf08e44e260b4341f3453aca75487cf4c54dd046402978224527d7070f30268a1a40e1e614e961a1705ee42301f66f31f72f01c2f1b4b7b1305d1))))
(br 161
(br 139
(k 8 11 0x1c82c05fb42c07494046ed404eaf7e1e0e43aae2a058322557173b1af822d4ae3282067be4a5e3e88a4a4e0e11e0e82bf822c78ceae324a02033c23ee638796659ad534057f8f05416255717130b42b96bc82f147898b5ae02c5c151d570d0462e0589474bc7f01df49c7c0759c041e0641e92c7828325a2e0321e2f203b42ae2d05c3a1e0f45a099ffe187e07ec1c3a4aae1b808ca083a132f156b)
(k 8 11 0x5c83913dcd987f1282a27667e03c33888f83db1bf8085a0fc4dcf6c61bb2cec0fa68944c5ecedc078280d3b9d82d1f881a9eee21b390ce0d1f27b32fc0987e7617d6ab8a8053b04d8c1f50886e1341ad0f1d7d01d6e0cda86e2b84f84cb08c2fdf1a66e4f896c50786dc5cb70356e220dde45c19985045e15d6e2e677916a3e1b0d01ed07e1e1785e7e3e055f411869045e7eae0b8bc1741b71d0b))
(br 181
(k 8 12 0x1fb0f3b52cedcb703f961e602c2928b903cd0a4b7ab504a9f203a1e68525bd03ced5e40f301c8d2585274517c0fb81d8edc8f301c3f61427348941b83212737a070f34d16659f383a3663b71e45e01b66120a9bd687f77633f2f9a200e0a27b81c674494038c8360afe35de4028de8dc8083ed105e0ed12cdae666888ad7073507fc371f0176f00f083833a22a4a5e824d7374d06434504645e2ad77f0f313)
(br 186
(br 111
(k 8 13 0x1d152cc163e00b31bb83a631fdc7411380b02f386a580655d045435dfc16de3703df47c3e8171f71b9f74d044e3440a3ee0f8e40afa1a961e62652c3c89eccb1075e42c7cb303757410b17b70643a07c950a31875f6cc1f0352c3088d04543cef406e960a820759c690481cb446455043cc94050640a1e6fe31827071923c6faa45fe0e823a02adee990f3738d7920afa3381202b443c4346729d1e1b8207c0a3a0287d83ea15d1410b01)
(k 8 11 0xfa214fe6f4547d016af6e3e3e8710f50b011f41617008dd7d05e38bf7d2fe14166b822f6146b5e8943cc2503d5c40f5b50b2d57a07cef58c6e8df4c6a023647cc4b8f997daed5df5040f300b6601efe144b1d7d271f405852fc961e60fadc2c07ecedc6b5e87986305db8321e6129d02c3a143a77f4a0af7e6a228a90f99ffd0e99b81e62b98c7f4a10f881e6ae5895d8f4c0f30d4b7d41005b30ebe85e9bdf8d6bd4b0f3274d))
(br 111
(k 7 11 0x5bb4858fa0b1d0fb721d1f43cc171ffda411905e49ea3a163e2dee50a0c875f41aa68021f7f1c5f43cce40f30f7096be05ed21d5f03e1f61d34808583e7f12d3434874043e161e61092c3f10103a964c808d87739138f863908ee1ebed6fa0a03cc35da8e40464711d02a7e06ee4041402a7d2c6eb9434165049f094be9034dcfc01941c33d05010bd1)
(k 7 11 0x3fa1e6587e6ac3eaded57a42b581e0b06e2f0b826a05cd4118a85fb41f0bd590a0bc102f4a3942e462a1e2f21ac3c6e0787d5c8f99b8fc81f3371519600b2c7e43c65878ae380b688c94b6ef202c042a07ccbec5c05b2dfdc1f33733879aa087d1d07b81e378527)))))))
(br 133
(br 160
(br 166
(k 8 12 0xfdb8fc2f1d8087bb701eb6e50898097e81d808e700b88f98d183955e8cc41d9896c0ed041b2f2f31301013771f22c6e367e3b80477613b41216ec4009fcd1feafa6826f6e2a0fc036a0c43b5bef03938378f9880d308f9f8773718c3c6f1fb70fc3b81ef32c76e0f8ecc405c5fc0f8798ee04c747cfc0ebb8de3f6e104eae23adaa3431db88f1d130f50ed6c042c4b364a337b8681fa4d990112c07011308f11bf01c378f4b32ce227a8e44cd94c9bc1c055c3f00e720689a585b571d8720e0389808d84c8abb8d927bab9dc079901b77d)
(br 146
(k 6 9 0x2fd01004dc23623743e7578e1343f1fd0f2707de43a805744d5c802178207a9d4553aae81209a7954eafe33ee33a8c01b90042c7e41bc7dc401b50dd3a01bd7f0d)
(k 8 14 0x8535723758c56dc37486e42082774556c28f74841f36e8a8e2961baac4202fa08227b715032b7017d0371fb706e3f7a0509ddb9f74d041a27014d055a089df6fc2dd045e62a4d0836e163e05f7a92ae9a08344e02262207cc5b5bee8a805eee7e394bc04bcc544c01064fc3b00dba6bd8613783b0da31f1420ef74838e509bfc2eeebfd97d587f63a089c441f44c6c993b85f63ba33d5e8762e4ffba5e3e1a0215d6e1e22b83c34d31855c61b741002bfa3b22dc49c552fb97655416f8dfdd8b2f1531)))
(br 125
(br 111
(k 7 12 0x2d8b716c04ee84bd07ec69fe1faf654211b2dd7a6a07ec69fe5baf654614f9646c54943b02f312b1de86d2863bd0c46c3108c1252037207edc0f8a56d1a044061f61ea02163197e1f0821eaa1010301ec600afc7407db897f0a41a11117a0139317d)
(br 151
(k 6 11 0xe133051f4005f5c4140345e2b7207beb1815078292de8a57b1f4043e80d180c2060d99017d1e4a32d28df4a12f151b146fa0292deda96a0fdd6a141d25b7)
(k 8 11 0x8502edc308f993d8227a0be81f026f56c0698cb56efa07207637d0c6465a872c612b6af162156e8a5b8fd87eb7a516d6e3196e760e8799192bd8bd850a3bd255cad80216a22d8765bb716c5bb71fb16c1e63f03c5761b7250011bb51d8015b1f8f86157b70b01f65b038081d81d5c046c2b80db8721cb187230b197d80163b51091607809855c7df40c4282ab65a010fc6c0ecb4aa2bfdd6db2d715b1f01e52ae41c869296c28a55c9c8ec0f0e4b4956ef401f42762aa50ec941b0ae2e5a010bb729)))
(br 115
(br 171
(k 8 15 0x2147d42a3f17fcbf417e80b45741104de4420059f6d3cd12f0429e144422e326d85e168c07c504ec4a03d53e4ccd11289a1ea0d8dd5ce11041c4d0f5337109d410707e68d7a83d5c4d1074d55104aa7501f7c4f769cf8951a0036e82030f5b5104db0023e0719ca506dc4fa08c80f58f174de282062f136101c9e203fe1207714e8bd8c27c7cc1f76a2783aaa078a9c3f1f50f5714d0cc19212a80ff8ccf955520f507cd740c8fa90a9a3f1f90323ea3f75710bd3a1f80466d504d12d43d468ae929182311e1f64fbabfe83a3fe3e1794806190700c5e23d1130d)
(br 161
(k 6 11 0x5a1456c041e603c3f01b51b004011b130947d1fda8fa4f1f4dc361859c3cc013f7109f327bcfba81e3a263e0ae6772bb8b454371f04404361aac4361bd8c029e019f83677130fb7)
(k 8 13 0x2517d95d6a1c41e2414f1b83cd34258053c25acb086a5b8076c3c3ea586e87a8fb4404344c038086361b70570701003be0fb7370040f8808781f010d210f420869847c3cc73a3c31935c765ca3e0387c3c3307ed584fc08dff79cab0747f43b039b9841d4513ab625235703fe9d770fdd43f1d16c058c6c5d1797e1f9f52c7d1f00ec7aff87a8221f14101610ef6e3f13c4043c7d1f47c0f8e83fa27e09e21ea3ed1010d13030b40ddf87981e7e0579d5b3b03f47e190703feee07fc6efc0f507130151)))
(br 110
(br 195
(k 8 12 0x313e8014e40c523a2d474c6b40e8037f07b70fe3a62c6188fe7d5e9cadd6c2d81d4137ce5f40c7d2937d421d046df057d2b014c6286ed04462f4577cc4eca11be620a3a93ec600d09b20a8cf7c120a3a83fe6dcfb181ffb5a10614fb3f93648c318aee8750733051f92b0dd6c8685401332b07c6c8680854231a8798dc8720731ee1ffb5a106f04ba868eab20de716660fa1057d13)
(br 185
(k 6 9 0x684d05b12d40ef605e7164d052105276b607c0c1dd89481a0cc16c400829095be80bc5ba5f63ebd050411905b537c9e1f6f414577b3b31)
(br 190
(br 111
(k 7 12 0xac0100ec6577218803720533eea0ff83ff3ec62ad093e27cfc53cca11ff039c414ac7e400bd8c572a527cc60fea9412ea45d0801ba84838f5ba90543160a565e60281ff529483fe0217dcce2e85344129d8c077513cce21889d163ff422f43e620f81838eeaedd4a18b2b057d)
(k 8 12 0x3ccb6f6082fe5b03ccc27e7d1f0feb6015c5f6f4a45b1f801070e43f63268fbe81807d9fa6916230507e1182b880b7a720e342634d0fc1e6179828cda992ef0141f0f3713b310e20a015c6b40fc629ae203ddc41f9383b1879803cd8c9c1cad1d0b507cc9c1d8c0bfeea0f16e20afa014c4a102be9d8bee0301fb8ee8fa802bee1fc8840d8c39002db5f701b8a681f8daa798290a47dc7e36a3fe072841f92903f21e7c213beb8a0839039f8b51ff038eaa171058b192b))
(k 7 14 0x6a4d118022d87f191d96d8c274d099b6befba5b8666f13350d40999b7f85a71028a91948b10104cb6270157df74050798bd152e4044cd47d5c8548cc40c6fade3fa1e8fade6a1f4143e9f83cc0ac603ce85347d136103))))
(br 180
(k 6 9 0x2680f3457b03fb1d6db83cc07c14011d3915aaec6fa061343cd441d495723f1b0798124d0100a1d319387e01037d13)
(br 190
(br 111
(k 7 12 0x18ca2031ec3cc0cdc93404258884cc7808023e06fa16414c6025c45feea0e81eac629d0409250bea9e6792c8fc84e8b7d051c55a1f9066de219aff9798124aea06318c117987a828ad2503d5165e6ebae1f6b42a9d49c4a1217f81fb1a03f4bcc142f3234ba5ff1f9a922c117d2541192b)
(k 7 13 0x82fe06105fd4413b187582ba85a4f161391a2704fb21ff052f307cce2b513bf81ffa72508b25212a544479081700f48732b7a0a3f282563228806630271f9055a7e12519412b003ae9a1e645805714e80a960a91f5ad27458379cfc86e7e31e258081e6228232562580fd1c9363c043926802c63e2b47f7fb2703cd5c0f30e5160a6618c9c8b05212b037d))
(k 5 8 0x3193a3f8944fc2828b0af165695c308fb1818612d0bf48b1326eb16361032b7d)))))))
(br 139
(br 165
(br 161
(br 180
(k 7 10 0x3dc71bc6732378fc378eca8a8639788de3c088ecabb8165b2d1bc01998d63c2702d44151ae1ca82508ca9840309adff826a5a2e16a3c5e247b787eec947809a6019455c07f74c4651056f931da6232a11ec3250130542508fe9bc99112d350d)
(br 178
(k 8 12 0xb66e0613e4d42d819ba08951109c6703370ce06663fa2840c83b3968335f31bf5540d8423395a62fd19835d337190c2f2308fe4d4b41b87f4c2ce5b035d1042303392a0838cfde32ae118475c575d88cc75d88dbe461112ecd4b4347f184231fd0f10331fdeb044461e21a19c6430b396ed8e9bb0225ac2829e1a8793f937c82aac20f20d6f9df0072de917a81f353f4e99a67fa8217dc148c7f09826676d2f881afa6b7637cff4e903332f)
(k 8 11 0xd71ae166ece0ae166e1a01a0a39d327e85b50b0cc0d37072d06e5a395fc00c141df401f29be33a0b085868f8309b8aed7336706a1ab08f2652fd370c26a308899968671a89a5d16c7ccbf4dc672684a16c2065d8df23f3611986119110d466134bf5a66e6bf2848063a0374119d3324160637c1c6ff0859692868080d0fb918673d088dc1f338620b570d19022339b97e833339eb0867659889f12b385868180d0ccbd4c27a5e0441a1605ca91e3c8d357032fd23c34dc1f717e8662fc826ec221a6a1a6063567612d17)))
(br 171
(k 8 14 0x4b0d05130e86611174dc0fde889e4d1f82868589e264142e346880d4b35c3086a5a793e092f051309f990fde88c31f88e93f3844e64346f17050b3d0e40f41a9603664044c6f17cc0417a088e642c15641c894140f88285c28e237a83fca7c5dbfc92a0f08259c0681abfe5d01a0a3ecf8f9a09b8fa155524bc2091f67c4c640a8a21a02069beb8df131f403416ec0504bc2084c569a4a925412641f73d13e1055f5bc648681bca0f9aa41b55610107aaa06554066655402aaf4affb08d7990d03f6ea555484d997d0cc25744ca14fae23ff07a0a9f191f3370307)
(br 151
(k 6 10 0x28a80a1e1dc6f1a828780a05c142c0a82e5ae9e82e558f81780c140182d58b9e806d58b8565424078584125cb8d0324d058b8161e034147e6f1585)
(br 146
(k 7 12 0x11ad3960fce41c0ebb8ee09cc82803390244c1c8500b0bde174172c078040c1cd4469ca143a03d75c0644e64afc2090767251de17c14f4128d133be14716b83a682e829e8331a072320b82f7c2bf90a2355c7ec8d42df8260bae81a95066642409a5c6a1414018645c19210dc3c1301070b)
(br 166
(br 105
(k 7 11 0xae00a4ae75fb06e0f57d01fb5fb190e92aba080a9b82a02cb0492801e906655f4e4190e83d03c026a1eb385784941b9bc03c24a848580a0787c378280f48390512a7e541b9087c710bfc940665f44cd7049f425014d)
(k 7 13 0x4d1317805130b39c9a0c894d1028bc4e54242d84c1437d11a2051303f7a2050b5507ec2f13902f44350265b9f76f10d74dc23f854bc415743386896663525c5b0345c025fb56698d4058085cba058f997e8152fd9737093d026109983706a5855610135250645b39098bdfc014d0020a2582603a2088347c2d6426df82fb489828269bb480bc4152c2416a3dfc4a6fdecb3985))
(k 7 12 0xb1f41d0a185044a0b5913c4f8c838613501cc2079e80e9ece1e9652a2a4a778129efe2784aa08c83be9ce0c8387d073d12d640702416542c4c0fb9f43c85aa9e8d10b0646571994a84899716b838351ba58c29f91b80ac80f982c3c4d4127d17e0f9937854d))))))
(br 160
(br 166
(k 7 11 0x2fcec261f15c3932c947cbf0f89caa141502c08c7bedf8131b1363c0e8a9f55c3e99c55b39f8c78fa075f4ce4aafd201d138f04c6caefb32021032a2a09858f838c7e91b855b4e38aac29637902c231fa45409f790e6f30b8bf862610b1f055130397e86e2a04fbc0f7717f09e7b20d0b013d)
(k 7 12 0x1f40fbc8a837078021afe12c020a10af6fdf4573b8057a1e8f8a89815791383e2547c021613835fc3d0814107015fbe97a102832a3e2a260dcf42abf0f40e029a224a8fc0fa0b3217ab89af40b0e40a267a0202e347f2d42cf47cc41a5de261d1f07c0d010703c3d4b01c0534010352c2c55e389c190de013d710d7f51))
(br 180
(br 105
(k 8 13 0x5f805347d5f87d951f134fa0226256046e0d78415812536c6bf0a04951422c0a6bd83d9a9ae6bf0b39282c27980a6a88164d1351e20208f7b1f9b857e90105f3d01352505f0b2c0744cc63a87ee1f05399511e570104cc63fd2fa061042c9a31be8061f46b820d4940cf47d1f2fb0fc164d18c3afa64bbc20968fd8223a4aae2fb944631c819981fa8a8f80d250102cfa3600ccc9a7d8f1329)
(k 8 14 0x3b09806188fa153d8c50446688c4d40103133d03a761840c308aa088c7ce109c00f0babf80afa6da68994826bd89a141f0444c3107223b5331fb3e80f7b50144d347b0e4f70a27a87c7739688965f0513253d690a4233d07a29b5031293d1fb150527abd144029e819983e03188313d0f948a928bd317dcb144013105ca42288ca40fdab8140c5bc3487008b949eda87e8d01a7a07aab949d807e9e818aa8d3101a1d7102e5705c04570d41b5291f07c1fe907d3cc318d015a26882e0a0208802063e7a068014a9e95c5c9f1d29130b))
(br 125
(k 7 12 0x65a310d2fc02360707e0e1f8f8637a0c46c0e3f62a035ec590381a2f3d010c6f43d1085a3102d0d3d510102d18869e86dec51bd3307aae1f1840c3d3103f1686ab948a9281729001290d06202376a05ca4ec2c8190e3f291f0b03ec230888155fde988611f037d)
(br 115
(br 190
(k 8 12 0x190802da9e81c46964140e01a54088281e663c0bf841403d13d1301234b21b144f4570284f889ee889a58333d0755c4a84a4287ded426de7a2e04c01f0929e809483d411bc02005647a063443ab30e265a8b5092a9e98800d041fb4053100c74a47c1d0747ec1e846136a3e7481d009f887d64ed3480137988f96aed34827c2bf27a2a89a23710328223b500f54b690324b3de113990504c4b711c44b133dd1032825ab5c32260e3b4040c8fb8b4ae2e1980a27b61d292b)
(br 200
(k 7 11 0x1da7c84d6f9d81ccc69a689420c082b14a08c83aa8339587ca4253447f018295882451f3d13457410771053be37d3c015507aa689e5d0f9a281f8d0ac1c0cc68560f3200c56aeb207880e1882809e8ae01a891a05128094a0da86d4f8013f10043ece1141190ac3c93cde28202055047e043d345652c591bfd20835202b20faaaaff89e61700565740c0b9e8a401592f13)
(k 7 10 0x1d81c0f8ae64b229b50064b13006d4212ac2b371f0a8feae88a32918e24f8f42b6a821c504b52307a96018f8710f523504044d7fc132287fe714104a05b5235d2fd0623e0109626e512cbf444bb21102b22a25b6c4265334f05629410ac524633a9c0159132f)))
(br 110
(br 190
(k 7 11 0xa9340600a26de104260a02561193426134044d7b0b5ae009040113052b079901c7b06c040568de89ca80a1503a2af6017443a0d87c040c07cc14042b87c54df051d2b5909bae04c04546b81ee2ac607b81c640709cd2260a56378246ba7b81c040c054232b0513313d1c41f158fe856de0fad8560a8f8e80a2081d5719ef928382b8aed8fe25029885d25271329)
(k 7 11 0x70301cac52820e918151d1fc561ee04ed2563082a0200818a4941d8c185641402b08847b331f90c2062b03d01ab109a8f6bd332500401615597a66fe0a419baac82be8017b00f74f7632d9ee543ddd9e80261591513))
(k 7 11 0x6f949c42d047898093200e18b47df43c964042109f082419226c3d21844e65f4ac140c0480a19d04b4a4940f8180a52fa0dd30a08fce48033907c06820e5044c14308c26e5e9aa0969583387fa504df09c0fc9383a4aae82523a437290ac7dc593eaba0898a8c82a2884c9439002f2c60043d40169132b02409894bf4f22d014dd7)))))))
(br 143
(br 115
(br 161
(k 7 10 0x310ec261a0384d855c1d07586dc13e3face2601806ce6e08d5c5e7ed62a0680d01b0ba802b8ad68c0281b08577109ad434c42bb383461036b1f0ea5a84cc58cb62d40513310dc37951fb5868aab53598241131d0f)
(br 151
(k 7 10 0x146a1401519e80146a155c7a7615d7e3d1517f2a3d0f09d99094692a8d5709ea7381b33733a7a022615c95031503d4123d016140f8a083e2071a1ed655871dd0d1560f411840e3406dc406d59844e740f5b53d1f)
(br 166
(k 8 13 0x1e3e2d6825bb18be34b189803b59fdc2804c7da4b509808028f8a085f050f89b5c69022088f5f130de1ea05637527c810a87a8e88d5703467ce0f9a686f5f0079c3a8fb389b583f48aa009dd8c07dbb4ea13d58c755cec03f4c603da08d1fafaba098dd4571d0700400afc3e0eea15cfc57015f8e89832a08293407aa6b88127627efc0facfce8551d05130aee7412689f7513076b95002820055cec1d01a8263750711e570100a3639c755d2c08b0df898010d1f59)
(k 7 12 0x427635b891b6a029331a5903ec07e747d6347ad65f8966f80801994f50f80d01b925cbb3f3a5391abe631856415d45fca964744c2087a8e2b535cf8d6358687f50f502e081e0d2fc032e820087c9f6b654d0ca9e9712c341527d523ea258e9d41c07b580a021f9501cd2753d1844b0d591311))))
(br 125
(k 8 11 0x13ccde33abf1d07f2ba35a782b2e196ac2ac28a05654b20141cbf8513cc297630057eb28a221642d630687888b82164048163410c6123b18d14591d1ac17ac8f82c385fb8b18096302ac676b6038761303b18eabc591a22af809dfab8e246bbafc7d8c5f0591858dc4b47c95255cf7e21c3c07015f6b0500436389321201435651a3e01615ad6c2fd655c5fab8380f6e12e024b83efd5c2f83db8984f8179c1d1ad63a063584c050d60a12639502f854e415ac270a13a0282b535803010d4354115c0c3c4e340aa28c69d8d0941fbb55b3d31)
(br 105
(br 109
(k 8 12 0x4bbe0e95f4b0d1325c974512c3780ca8960680cc8988825a7b8d8570fd098092a25d5c30cb8ddac06fc03f44c099ffc7809cbb5b791e7e02ce0362a016b1946f47d68c60b460d6020a1bce0977c0d0789914358091e1b4b055f0302640c7cc5e2a5f06f2a1bccdfb58220297e82ff052f2b4ca0561a304c4bc3074827d6defce062f050bc541ac6732182960bd2824f8bfc069d2a44a3227921a5605e2ad6179cebf03a30322f150d02792bf0f29)
(k 7 11 0x1fb450978b228062b419f138c80e57c6c5f6b0317a5a5207206c20c8c2bed6105165a1a560a0232ec618c279cc95df8016b03c6c0f2592ad61b11264221d2de064b0d2b5f0504419c0c04be1e26499030112e227a1f39c4b5f5701f92e93817f88805fddd724ac34114a897113257e060230c99748fe8683799bf2b0020f030dcac99115f6b1913))
(br 110
(k 7 12 0x1f614da8620f895ae740a4341e9ee1ffd721a5f8f4521e7e22a8be7a296b390fc4e2188ff8a70d305bf321201800eeba89e7160f818ac35640c436f42b0adac54630f290506276018c452720483e035903c06b88f876d6520ab6014ac5516e2b1ff2dc5746c72a2b80c30d180a1a56b203cfc359d8280dbd1ac54a10fad291d)
(k 8 13 0x3fd28226015d22606099e839c34144c018e81d004be0a060a83cc44e347a234c407da683ea1f12ce852723201e1a03446642415a0c681a520a14ada7b58088f98480c0516a7ae20033a7ad262468e8191ac0111004c6620b2a0c9e800ce98c680503088055f81c68f5a40040c220a31914322fafc221addd7e060d61e015e849882ca8327ae2260c6728a5f888325b5f8186b15318597)))))
(br 105
(k 7 12 0x824d1ad1422a2c740528c568abe76018359c9fc0c2b9ec962d7c647b01403078e8113d8684a676b190104b0d12c6f8ab798965ea54965e1af60a0285474ac4c338344cbe042821fa4d1ac1d6704b594ab59867b922604d9c571ee49f81f51f9149aaebe061f8d68a1087ed6824c99c4b1b0072a672049732c23a5cf3e73b89ce069d0d132b0b)
(br 154
(k 7 11 0xc876be5e8843b5728c0d6c0d8067b0d8082815870330a92ae61c6d6c4c191f8110840c657c009fcbc4f10e4a152f8b0040d6dac00b580a8d984411186a58374b3f0bd3a3f503435614b18464044c1ac05340da581b4f30834044c440fd5cec0d1f0c9571e8081f3f0f404344c412f861c3108264d37016b030b)
(br 189
(k 8 12 0x16c5b036621ed203dae808ac0d83d74c44c14c93d8f67e738c9b10243546023b3119031250d65e626024580c0531711dad97802a58fc4e81464960226008898603c4c2d9861a26ba2d99554040f309f8185f64ff0c20f55251c4ec02ba43c0f2747c70ce9c20a02ba07c6197d88c66021a378784899882f131080317a300a26991a44a5692c4d9dac01aa82f17991559d842652c4c38806267f200c149a663884c8d7433b5833317130d2a4b13090d2b0b)
(k 7 13 0x19132f04226d184b21cfddc434ac00b7c95c010967eae0bf0c96561a1faab4ee362616026025f11018088541a82129180d4b130b2b6b0135b04a6b13192f04635a6958159ff8041d2e87d6be74c018087a9944c2c0d71631190144cbc1f87cd606311044da303331710d095acac4f178618b99cca563299c05ac5706a6703010f0067e088085fdcfd2b0d130b0995))))))))
(br 165
(br 137
(br 111
(br 115
(br 173
(k 8 12 0x1587a87eccb27844f12bdc9e3323e264810c8e1cc89fa13c4341567992b03d99af701eea07aecfd9229e28f3a0ad9c4721ccedee9e21ff82b750d03cc56472f709e0f47a38ce569e223d1c0fd6713c57cf5ee9fa244fc1147084ce1523e410c7c9e812ce950d2b9902108564261c670f3043ca0a8855c3f10d3f01508a783cbdd1f267c9f1e93e3d870132a1e62466410f28873f10786e4b9cfc2101854990d79c34acc32572411085b32332e70101abb449ce228fa900d768901a03894fb244060b88f59e866d50661b220087e63f10d114f05c950d0f4705)
(br 103
(k 7 10 0x13ece950410fd0503d211f932ce92ac32fe1e7f8c0855c917386849326e7e438f4a927879871ea7df288f032650e02c7879524fe700c1e2443d3ee54351c20ab6bdd3f613c6b41f69a022821fa0a01a423f2659d01)
(br 83
(k 7 11 0x81690bfb027103c652b4f10908e078ac7d47e1f64601204bfecc8d43c351c66a650903011092b1a4650d84a3c0cf8465f93c4041c6a40ca707d87a38674f15f8a70f40cc95a68538bfdff43c759a9940c084234e8f020e6184665011ffd7e992670c2e97e93d9cac792ac6c4665479d)
(k 8 10 0x412c85e120a264ac15469929959019d07e02a64ae44210a90e1e4c9584cf8eb79278ce010f19c0099c3e64ac1c4090e2b0bcf202060a438ad020497cf8152c80c0419e453f40a0f63e5c61080cc95cee1f0871071045e0a13c4e2aa9a0f89940f887a381f11f93295ce808a78ac4d15c1b3e1f32015c4a71a97f333effa3c8421b884d42108cc958533f32b8040727c3d4343c7e49d235fd95))))
(br 127
(k 7 8 0x50906564894687279593242a7aba5080a5e624415fc4fba85905049ca98ea008c81ee00a3964120a4a5e0052c08a4491150525002db12c362b2206c960a22fe12e7d6a0693f2206848014b5905534f)
(br 139
(k 8 13 0x2fc695300d341a53c52c29b4d0c68ce508a8ce6550958d2a68a348e4e125cf82788f8b48025f6a07ff15532f0662fb1f91ffcd43d298ae640c1dd4590b81501d3a846f1712c1501d3a84bd172f32b03fd9ee2580e9c5523d082203592502b2fbd4d034178696644a11101bf821176331f7698a9792a0ade8785e3f705e7b6a03ca8183d2f0842a4f82e121a9e96a60a0b82e6a4b24cbcc5900199649e9a87ff0727b380e1e83cd4960bc98a9281a59088ba2f037f0f41e930253d34092c8432604838ca214f37ce29f2f5319)
(k 8 12 0x68e1028e564f450990f2b2053e3426a7b8c07bc885f2a5617892c1ee12d3ca90453dc65423cf3d6a92041519a5a79798d8960fc52c1ee4a4d00c1efe0213ef943e24c88c342f6f308ccb7a4788bced407d97c4de2f15fd126de60fb1f70cade6c87dcf5c43dcad1c1402a2191c9950966715e71029e26b884f4fb1261e1ee01ef22114fad03ddc6551c24c54fc6a9a63324de644540786648ca9e0ac99b899152982a61914dea79242020427a1a1e819323c8f4d45393152654a7fbfe319))))
(br 127
(br 136
(br 154
(k 7 10 0x1b8324395db405eb790bc2feb064d2b58fb3d0644383f47c416a4093486400c381ae24092c7c4140f104daa79ce064bfdeae1b87a9f21873b06e3e088085e5700a365a2a205a4194f00266812f2139)
(k 8 13 0x3c9e4203cc54870dcb4867c0857fc3e60798843da49e0c819c90fd9d8228717a5e208879f382cf81fb695a85f10d1082d2f8b9cfccc389030e54a2f8928a82ae9e82592ab5b4ef0f721c1fa07db880787dba82c7c5a443b9dc464ef27daa381e0b83dfc0787f8880f6d0b43cc3d05030321a0e4cd742586a78bc169b8ae7e1e2a122049e20b4840672d20210f34f1690553ce3efb513dde0b3b8d))
(br 116
(k 7 10 0x3882872320bc541997819d871050c85e4f3b0e22f8a1c941415108cae9e82fbb88941432b5470643313c44144f3b15e250503094e2b50e464873b21090136a57802392f300672877103f4720dc3928281af5aa5c405085bf446ef391913fde0aa7946152f3b59)
(k 7 13 0x9f0a5912107f9e8250ff470160ab505e424a06f581e91c2c14197101a424b5202c7c4da07e87981fa5702e1c843c3d005641276076663f6388eebc07974dc0536574840fd0f32509476ef11c3b591f111c7a0a1646568a3004bebb8e912b4b42d152100173778c81fa0ff0dd4612d21e60b5a5941521c5a01910b44201590011a8798bc79c2fc33d053903)))
(br 115
(br 136
(br 87
(k 7 9 0x66e0887a061e61bd1c5d01211bc0f670863c3d0043cfec3f40487986e21470060d090387eaf88ce108086e0ce3c857cef2b41c3cc0343fe7cfd5c0491c3fc239b818bb199e4dd641be48040dd3d657c812543d1c861c0b83c0f7f0d08e1fe2203f65fda398d92a698cf0ce54cb3a58a86f0092c3cc6e06015543b36cf9324b07212b)
(k 8 12 0xa049340a0287ec38122101e122a04ac9f81fd61c573ada07e849120fb4d4715c1f84868aa0784808c84d164157c092689615afc389a1fb92c595f058f0fd03fc91210a896b27e258e71ff8fdce93410c08124d031bd1e2f10fad470fee8e04a34ac01a04aeb443b9d1c3d08644ad2c204453c210f08e061bd1c84ad7da47c40da7875a0828b22f90a7c7826d69ff84fad0fd47001279087e8c8383f610af9a42f87e80dce84a79c381fe1510964fc2753f9ff0e5fb09f6fd410fd193b))
(br 106
(k 7 12 0x1a7bc879d8d1a4333e2e887012bac8a959006218713a818715f28b2ae9f60ac7ece65ef3e4a128e64ea06467c32c081fb0310ae85fd814ecfa38d22b9291c3c9b88e430e2a49ece2fc39028e22b21f89d874f32b43f4278d688e01884ac7ec475f698d1f108f3a190011923bc81f1210798781854ab8c82c97d3c3f51c442053b327ff0fdcc3f473252b07)
(br 101
(k 7 12 0xc80887215f1f95619b6c3d1c1917e8e0ca1c0cbc83d1dc63ec2f81fb8fd2fda38f890e07d83fb128ee352439d81800c7c8c99c1dafc38a93ff2fd95a958fd09f1fa0e3c83c0fb44d48653ff47e8653dc51c449f0fd8ad4719a9100d02ca8e7fe0d40965874f306ebead0fd11c81ad0fdb48f882557d3ce1c154133242153f2545f0fd0143f67fe8ee2398ad0fd99072b)
(br 96
(k 6 9 0x470abb609f63e2aa0ec2f706928fd8d2398e6bfa4a3e21242560ad2a07e9eaa87903ccf4946d0799dac82f8ac7c5a4321747c4426d0f43cc942417f83f67a4a2a53d4812ff1979c1fb3d1f14703)
(k 8 11 0xc97c1f14711d86da066a5943b07a470fd7903f43c3cc069e8020f881fe738f1fd07e4661b520e9171f919869d823af8a1c341fbc38095c3c841b51e744fb68210b9ae223f61230d1c915500602d729d521a120a4a3b0140548cf80aaa09ebe0a8e0215f2587e829da4b698d0441505ea1a422388e79848f880ff3f1ffc53f082802e64a264e636239093225b99f83f0d1cc9603c3050fd072b)))))
(br 103
(br 139
(br 166
(k 7 11 0x9fe727122c948b07e84d374583f4f67c250f5c437009caa82ee3947861d968b866170dea4843b0b4f52c795487f73779c80ac82f3d09a7ae23b01a895ff2247cc0d448cd74e42422c943aaba9afd86e8b0f42425013907)
(k 8 11 0xaf07257e1078928078f793c945e9b859ef01392f41bac80b8a6807574882edcce4243907152a44d13c4548af792ab80e20f788acc58039aed83d0f146a8c5f0699908078b15d50241e079944419d795e22b22445a72488b53ec0e57c4b49c03af88689a1b87ce40459469222d930e41d5c841fdafd8df7a2fd838e70d139d602e209cbe29e21e49e3deae078a6928bf60fd3b0024245805047584868071f927391553))
(br 167
(k 6 11 0x48d290e91210ec7137ced5c562c00c88022baa03c24b201abb07e4ccfc413ccd045e7e6721785b7677a4cccec15cbd4246e1e2a1c43907e9de48028e15dc4933b2d2153)
(k 8 11 0x1c47611bde5fcf9d8e225cff8723c47f63d05aa6e20f484ce4a9e214c53150a60a066e388ec843f40aa980c0145724932cdf9788532d14c5433d18140cdc36566bc438be48591ec580daf032d21391524f7114c0308bfa9c9b6518cc0936878197885319445641d8f98762eec8395d3f3330075fd01dfdc147f46b687819b8379c9f880d038f268d3479c8ec21c1e06e64a4d350d93903458729a661c8ec1e1d85a724e56ab83b930664a470f0671fa6d4f0153215f)))
(k 8 14 0xb2be1045393085640fd23d3402b883f6051f12b475f6910e0a933b02f8dea98530fd042a607c44ea60a720ddcd342991664132ce6e0623cdc85cc21025021b8bc43f40c14ad7da41f829cc085153cc8d2287d84bde1580695c787e8564a0abe765689a2b710e65f100ae3cea620959de9a7fe136b51c2b48493152b3f17dc8235cdc1fe8a0257ce4731ce3cc1fe9ad22f62c3abbe2c1cdbccffeea30dff7bd4c734557001537317c120ff19f840ce42ff7a688a7ff001537538515cc8b0bce63987dc3dc303e1052b250f307)))))
(br 139
(br 127
(br 161
(br 99
(k 6 10 0xad3d00e8cdb01ea8db770f00c7d0d1f8f0fa7f0d2c80fdf3ab873ed11bb8a9f8e64f8fd8062987d685e737d470153f07e73e7feee1c93fde320475f96efad2d)
(k 8 14 0xcb77813e461e5e4a3fb9dd5ae23a23dde1f48d3cbcc0fd05f7018fde58469e04f797995f5a720787ee0201a9fa708fb97802e66d8780e3c0156f1cb03cbc8befe1c33b96928458e47e4777fd118fd8735a0a91c0f81c7beb88280a33a3fbc36c2bd65e4f07fc1f72f300f7928478e85a8f0500f412d1e59c57b87ed063fbfac731465a0b88f903f5fdc35e59fbea4ef4f710ce0173019869e455b7da654f10a5a3f0087fe3887e8e30acfde72321dc01192501e5e4f00c1e11e22ace0119ef7f13))
(br 111
(k 6 9 0x1fffbc27da8b257ef1ff1c49e2af79c84f4b024488f8a8eb2f35250244701fa5e270cc9e81825ef178db754f917f02f5d07e582d99f3d27c5eb2095305)
(br 136
(k 7 9 0x7e87685571520f711d8e80fd770194f0fd1f07fc1d8fff783fe4f14f57b510a1f1f109c3d1f103c092ca7b7b87e8691f10067e24a3b07eaf882a0905e715fb07e9ef3828193d055650a0541e1788182ae8090083c14329e2a83d030903ff57518cc2f7810bb843465a0d4841fe1e0a86c153d09e2def460f70d128505036939)
(br 116
(k 7 11 0x32054fa9e213ebcfa1fa0a3e83a3e828053d3fb0fd0740905e70755dc4030f837b9e8287e800d751c1285055f10755c9407ec2f0065e4f5fbaf9fe70255cec210a83200c140fc818cae9e83d191cce519c884e15c65755f122a3982b121a47ec327a061209e5f623af15c1fb03a300111730655c5564090b4e63e8182823af198539)
(k 8 12 0xa7a470ff0730a3d03e6634bec8908473b1a61a5195e24050157c4fa667a05f1055d3d23a15e454478f6a4761e8ae7622548b2855f11679c5942abbc88e0f88e61f0fd3fb2155c3c0b8787f65f12d55e3ec1cdf40fd1fbb513c42ebc8dee1e1fa5725eb0747105a915cec8c0fd5b5415a307d05690b5473e07c027e239c784c880d416bda4191975e7f059f00fd1f91913fdbe569282ae8a3171aaa3890699849e8e5a300b4651968b87c3d015907a120559c5a324786c5aa305853903)))))
(br 122
(br 111
(br 177
(k 7 10 0x2f018b2032780d172c80ce4fcc4f87fcec154f2ac2706a580ce4fc44b868d70d55ddc7808b785e572915184014a834c3de2f03790470086c88910d5104e2ac7004344495238029529030f)
(k 8 12 0x575f84a7200c950f9f07a11570183c94a44b558ab1f3110bd561e81bc835ab0246a977600c7dc6a1de54a43c144d0a7bcbf1c87d81d291c92877395f88e152543ca67c55835514b1737d22110bc96a62a0052f6c910354c1706a8878eb0b1741487af5f78bc0c14cc970021bb617aac5c028a40447330303a3fe008d4e4a177874a4006442ff350d075445d3bd540c143e3c7fd217bc1ffe7ed4b50ffe2a33de52067bc190eda8ff82a0b8180601855e41f33deb09f152f019580d0a8a22f560aeba79c208944062e388e85e2ff530bdde4fa10f056f))
(br 109
(k 8 13 0x185214f5bc8575311d440fd290f01fae65603f40f290b1341fa0794f7814c7dbc83c292b2f2500c4d1896a5215d4ca231064a7ade40a9881519290cd1e7903a903fb0fd2ba98029fd87e95d445523a4d34775a80d3f008c948782f05148020fd0ba3c152c9fb995b88ae2b00a1f0fd510241faa60ff87e3f69a0564c1f0931041ef193bc0c0ac9bbc3c056ec1e825e52761f87e9f190647cc2be242401b9ac8a5c45903f55407eb886427bc638b844910bac87d18d78793f41159339)
(br 115
(br 101
(k 6 9 0x1b93fdbcc01df088e6190913e3214c28527f6a03c4dc1fa238089e73028482d1f8fa87cc6252e21f80fd1fb473b)
(k 8 12 0xfd7681b2915f0928323b0ed443b07ec654c554289e3b09310022d1f8c803f0f85b4324a0c9d94f78e12500c17df3105c3692a788eb27b88174f1583c94761faa203f40c4b2b1881fae12527cb276820fa2a9e2580c2b0f1f101a2e384f4540607e85f7e1290f2501e03293b53050243215de41e399582a018df1f30d7906a5a171100206008885a3f07d51c343ca504428280fca785053e32a2029e1178868b81a066ed043e8a5d4bc5433030acae11c341951290f53b5))
(k 8 12 0xf05014c40287a8872078281807948293475829345e829347fc944d05452512540ce100d2d7a3e60a1f81ebd8f1939730510a23fe1141390e6d4640f8958ba720b2601eab1b9520f9712dcd36bcb50ae5a3f39197101faa227883f54c620791e0fb501ee23252065c53460975d49a03f425e13501ea65123c0cdc520a01aa69619818497a4aaf45c03288e2525a3f0a40f038f1939ef))))
(br 167
(br 174
(k 8 12 0x2f077d0a81a662141907255700e4143c405a908c3d645f41fec89925715e4434cf544d244ab488785a9a07859fb8720e4640173070e4764895c3c74073b88d1fb03ab8b2e9730b335103d0fd26828ae0e60a6e730a1cce4772b9d87246ab878ea983708dbc7a06c282f1d05f10d488080f1687db05bc23370b990504b1a244b4230d1b8485764869ca3700c88eb988b2d325321fb97e4b5c45e449320546afb9260ed048b326e32068dd922479c04b52d73072b)
(br 178
(br 198
(k 7 13 0x21417f28463fb2201e2c47ef499228523d505e4107247b4852301e4cac388bc741fd107a5ca0e0663ee3fa45f281d57d50732f11fd0b49173e5cfd07cce56a87f4cc1f1ebda1051f6be2079bcae2296c488538998ae1a10a4abe25ace078ff7816a08385e3b260280a163e8e8195d8523290536aef034146905c770d05cb0e2ee5082c28ab2f11bca4ab1f0528291571d31)
(br 180
(k 6 9 0x2155c850ce820dd07b5260e561127fa0d6f0911d6f1f11a3a8557310cc4a8688a532d0bc1fe2706b7c4922244bc4347c1fed789cd30d3729)
(k 8 12 0x15cdc4e0486c28092ad78a9ed14c249c1fe7e6720fe8bcd574b94353c47fa7c85e0d1f30c44e0ff1fdc36a43b82a448cec610736701d5f941fd612d15cdc08cb4a408f9725cc3713f7555c34acef14c169da4ca40e9c8ecc4fcc53148d37708e0a1a627e205ba65e0387f8e52315d2c34aeec2982a14138361432cc5175e299380e1fe7e6726387f4769f98389488faa0afee1a0a414bd3c11c8f541d5311cc47295e4c1fe270e62d3f313f4e2057f70d17949d8e60a4345e0a850c9730d0a4bc7493072b33)))
(br 154
(k 5 9 0xb3d02f5796719969482d63994cd443d0c3a617abc969583f705af2ce119994866895337)
(br 146
(k 8 12 0x5e9e57612d9c341ee380b469825f105530d09e74b081d27216be4f1c8f238a44b3d1cc5d07a8148fa434cc3d1682daf37f938661cc962333afc70b5942bb385a567384a055f117a89673e9330d891708c0d190ee19250027e6162b7901a91573b81c070f535e34258e86fc707f8b80ff4b0d0533d5007afd307f8de48984cc1ea07e85a5203f5bc520a0387ae98ce2d00f5e45d3032dedfe4e0e82c3fe2401c959c563302945d3198141ea16f20581e2158fce98620b1712312d933029d30ba98525623cff522660a0ac1c070b0f50d0f)
(k 6 9 0x8d0f311f4162399ea86a9981ed57d03d4c563a6f82b0f4100a1ea6161a1482d291701652039587829468e81c2f0bd579)))))
(br 172
(br 87
(br 146
(br 180
(k 6 9 0xb493310de23d5908291feb08190a1c8cf860e03ae9aba8ba01974897180cb470b7f9a70e1400ca50451e19c84c1c14032f98133d254a67c1482c29c24a9483fc1cc15d0b)
(br 192
(k 7 13 0x6582d57338321d659f89c9260d02d93350bfd1a73c700eba03b08185a730deb0640673398f00caf378b097a950263c34af933b0d20a130060b9603fdcc30ba8140c1cc717ea24c212d7c4342cf4230c835070311e1f737732b31c1fe559bc8403828be2c10b0d4f)
(k 7 13 0x1469e0ba466e16d5c992a29a8cf46f2b394460597dc7868398ac233d090d16423094f0158f26220259a6cd7d3b7c4fb2fb0c44f0b08d39f5c7831af2b2bcf4fe51fe9f22ac4fd3af1cc324206ee6a6af0d0167a07521d9340b732bd3c428282cf48e2446a08216f1893088dc74f1045fa4a98496a6078b04d4343992c14161901abe21ff235dbb)))
(br 166
(k 8 11 0x1565e2ba54e58f0d2aca9370688823373081ba0af98683d29039787a371da7f29f220d483d5f10ff91aebc8df4fb0c3da3555a7c9961ca69cc0d14787aa51d59e918bfeed0481357531206eea7fe8908f2fd449ffae8c22f33574072f700ec21aae80e5e7ff860ddd4e93340e5faba03fc1d843b2f570bc6e179a9849c1fec782f8e19ec48de95e911e7fac2618b46195f485fe7e66a1a6605f50d449481ff462ff8465e0ff20b7f48576d611961cf0c286933f083fc1c1f9e1afccfe617b89ce90d6d29350f)
(br 174
(k 6 10 0x5e2a2d012933f128cf444131cd7c48503ab8e6078919ba980683968070d01d7526ae03c9ee07dcf51a4f99050d40f22c825b320ede1fbb0c3719a32b)
(br 178
(k 8 14 0x461206a78af265382b2fdf03c4278ff4f90120f10da90e25ed1814fc41bab9bcac0d5d32f50f104868bcf48e2433ea8ac7e60c71c1fe0ad865ea5eae3085e615f114c5ea37308fc9392a2f522ca6c244ea8699853188ce527e2298a4114b189f98a6169482216b35a6524608a58135d313d05a6f352bbb0574107fb788b0bd4c85236f0de24611f683fca794bd1695c932b1485262c2052463ee57d505e93230beecd44998d5bc803b7958cb9346988610ff0dfe8961034bd5bc0999db4d54c6117a8d4951f00a419513290f)
(k 7 10 0x8d3122c2ff6f9a85e4b5302ff4f533306a821aa9878680b02e7ca15f32901a3f2750706a1f1af201ebfc539d53c24441a83fe1ae0dd8231aab9987a3715c6a5af25208e25a60b585e4a31841f7892d352b13c05931159)))))
(br 97
(br 111
(k 7 10 0xfca86b7a064f57a00d84019e855bc7e4ac048c893048a9786a348a33ede1e07b8e0d51254552c37838242f049e81a984fb0f1584b4aaf7bea45e8232bde3b845a4e4190647dc1eab22c0d090243fd2d3d346f3b8123de7158ee3b81a6fb2f14b471dc2f3b50bcc663c1f1032820f50fd064c14b9f950b)
(br 119
(k 7 12 0x53ad2915a06560594c510a53ec3c03d445231af2989f60d2885f580e2788595da9d614fade43980d4c9a47859e829532687806563e20dda42d5e8acbcc07ef784f523c57c34ed275b7c12bb5e2e8840f0ddcd442d4a9d6df04c781a98ba0653fd1e08def781937694d39)
(k 8 10 0x1d8ff8bc26a392662e207e935a4310627205403a331711fb03f4019cb487249825c4c6bf2c1ca98ac8e3043503410032d3fb396906a065f100682618b51fbe5206a09411062c0cac5303f33e69af39190711ed2168951f13fb07c4760195e182b370240e3c642b1480d0f8a088c9a0603d4b4894b07e26606449125dc11bc0c3d451cdf27f806de4fb8bc51c0f0194a34330647c4337109310b)))
(br 112
(k 7 12 0x188629f61a81e260a9485d83cd454c7340b5e5640f15152bb2d46f130f15310373f94f95486e42bb0de2a210f2b410662baa1cde4372106a1e09a5864554c05a590a0b73012724f0348406a093eec75331951)
(k 8 11 0x17e854d0090333308a2030f75016a8c99da14510183d78299f04a4c19819841eea49988733f922c5ea213307fc8c290f151d2a5aa448188c0f89a1485af95713e25c2a68ec2609839ff852d511c1d290efa4ab890cc240c3404868650ec0c7cc119c42434df4f3300e8e138905214a3cf81c3d442c349c89353ef01139af0e35e9b0a3bc5e520c7bc5e12931d2f50a57b484def00dd44c298ac840fc969deea065f9d544298a7bc0f3515190727))))
(br 177
(br 97
(br 111
(k 7 10 0x122290d0e896b250874b2244521a1d0a56454940db9d2c0f1085efb2078841b150da7076960f12c0c7427c880d642cbd0d8914c81c780601ec81501bc83c211840e3c369d42fa00ff4f01fe9e7e296146543c95039f039cbcc7e61a9e960309042508aa780ff790f2f53)
(k 8 12 0xfd0b272d35e284b21fa2c9c8c30d1865ab2524a2840df43911c0ab8989a47ec0a412e2622f5c43f40fd69af02f1531530525e0a7ac0fda97101e62d24a3a053037d0a61e30de41e2989fa1b1e0629969288f416f80601f7a996464a453001e1f0d78668f1fb691afc2187c25fe5a30cbfcffc1fbf0b992814869cc9f531f9190e642398a873034e65f63f2255cfb44fd1b037d390700fda9118187d4f1064fa1faa60c80f01869651c0d7d2905faa238343c3f311c521a468a54c540fd86812291d03310b))
(br 112
(k 6 8 0xa43c0f03de40babd52c89329074c44b04c3c32a62a0654c840d04aaf0d97027ae19d51cc53192151)
(k 8 14 0x24d15a403d440629af3b00931ef03f7de4a3b13e8a3bb50b09e23c8521fd62b8c4778194d49281fa3111ca4ec3387e9de9325391d164571d074bcc0e7bcd23a4a24ce5f4ef0bccd79fb50b1300f13916a833736b812b39c84c3d440f291561f304cbec25e3fd3e4131f304ccde4130feb073257fd094a427523b00abcd48cca300a543c94457d3903070940fd00e7d4c29499c8530ec54241840c1f915ef054bca421931d1763379026421484de6a4298a4543303176431e0a454292a8cc0de4e42880ce41912948a67d130f0727)))
(br 112
(br 192
(k 7 11 0x2a52310842a0a948c7340790b6c210843c4c6d87948c4d412c4c844d09edc88323101216074d0324205ed83a0d1513d501a1e59016130f003e09a8797f8d285730c9081e27a584e32a11553005b9864040b4bdb07205130581a32639e4ed0d86ebea81a0144d2c250020e1d6942b981a4f192151)
(k 8 11 0x1cc560cea857196b8a8188d465ae2b764b833aa114a6311044c65ae2af22993e2623f4db2498fb958250b03a4a075373210541a42ed4210c83958ce2901cad1413c4fecae2b2106141930f4d4554c0b32c3a2a620a4251ffb50d21ff709285fe0fc8ccf8383f20ad3874a60a261e268d214b9828d36a299cc37930a26ed272268522b3845610a882a2153052500a7341054990f2905442a60bfce642a36a16056d407a0928c40690a8e581fe1cc9419d045464a4590934119150bfc37192153072d))
(k 7 11 0x7334828379d799535c469b509403f6bc65c40cc582432a897e066ed2720ce32450962c75928654d7ec0187aa53400de51c2a2987948a6290420f35008a4441fb4283f20d298c2ca320792819c80fd9ff8376f32f35692a1400ce437379fbf0ad55a105160a1cb28fdb48210abfc82a6e1a824258b03192b07)))))))
(br 143
(br 127
(br 166
(k 7 13 0x571354660a416a63c009295a0bb506dc41d5ac7d80a00928290571a9790052d40affa5f602c02de8f354132cc40105918790e0da1dce479f07596128d1cc05cb8505e0b05293b17c02a5c863c1e329d85e17c02322f86c020ad225ebec39e1c84027e21fdc78be010f0906fcb5f067aa47908dcfc882789d8365f05cb39c282f3b2939)
(k 7 12 0x5816a61e1481a1f9880b0d530f0521e19d5852f3aa1fe148360f0ff073aaca220f98f2ba4f005392bb88120232c250a771613ed40fd050bce54c278125e1fb99d82ca417d685e02b88d8057107e1f6a160fd7dcb50946a14ecc4541ebb8ba0f9101202214e57c050157dc4054e4250a77160e5a40b9f0e4f48e855321))
(br 122
(br 111
(k 7 12 0x4b07e6f9117c160fe87c0b6f19cfc7e4bec914b1bcd43c0d19c7c0107cb8410b04e32050781110675f9c893990fce8021be657e560e32079671f9d0df0d53a08385976113c85f4217732560b3b956621a0344e1e13e4cbd4c1407eaed71ff0cc7cd04410b01e820e3a2a001672fa080f5f051e40d2b078e838760ebc88f378fc8676f350f0b03)
(k 7 12 0x8d0066e01cb8c82f818bea60e01f672365f730507ea69725c440fc343f0f070fcbc0191ff413f3b290bcc405378932f3f531512e5e264375a0ac735a3b054b83818e8389f878447907e078cc7f46fda35411503a2a621b8fc22079e4de038146e1b331f8aa98333b06c01239bbc80f88fe8de8f3711a738f97410f030b))
(br 152
(k 8 12 0x762217ce0ac1c878514c130e95cadf8163982e15dc1d93d1403a9b2e764f110763a1769a7f74f1d9861e16a601c74ad1c841344d710b07caa05848983a0583c7d48cb05e26ab220bc4c2400f397c1d8f0708614e4092580e3e0fe9845e8e178a9ab9721024c26c8040ea6b9d1e5c444aa8d0e42065099d4f858f8e511194cccb8747893b06e0a088dcca0660a5e423a4681d110717899592e0285e3a25e442d54058f8063409df9cc1b958ca023a25d042c1c21857903)
(br 167
(k 8 14 0xc4340bd51566a94c3474d50154c2c3c12ae20a624680380b3b24640114c1a5607db9ddc17a987109148698828981f6ad0d5188d9799aa1f6498beb5e41e064e60e07d9795852930a407aa0c98ffb2c73691041c01cbcc14bcec741e7943b27e98788730a54d3cccaf07f85320e98cc343114bcd48623c8461e521ea1d8621e148c5e6342c5448899aa5495a01790780e0bf9c260a0987a9dc880e09645ccac74a915323aa5301c77d50f50b21)
(br 177
(k 8 13 0x2543f4711dc390e0072b0ee23b0440672ee10e76068e0a0ec110187dca806361900602006e20a0fb95bf00adf61e45e0601b560a2a36622608495150527601a3fa061e3f3a617cd3f9400ebd43c316a8440d0aa9a780e07cd067ceccc0681a1e1fe1c53426532114c520d988a89e60a4c48e1a5307f4c2ca30e5522e6075201a1e2204c44624c948a80f9d48ee241a0cc45aa9e421e7ac4489a1a6d71024522607a913eca03b980e23cf869d996130f030f51e46a94c343c33988f20f53150ec8f1dc48c20d7904dda310f038d0b)
(k 7 11 0x354058987815dd806a089bc8cb5c18858ac3c546ad48acad0587f3d6039580c8141c4d960285d4bc8050589805c8b6507b405b68179630efc4cd40b659887818260342f5409e6a440e8361a27aa074c4a927ea8ad040b03fc4e26a62a00e0a651d2b4eb548ec142c0dcac140e958386fd50a86e3ac0fb1f9411fd0f0b130135f0fcb0333))))))
(br 145
(br 127
(k 8 13 0x4160244e8d3f808788e4b8ccf40d4bbc83fac128081e9647c4142ea4573b0a9711b06e08574d4942a023b2d42c8c3b08485151b017982bf854f404e45e82871ef0943dc03dd7ec940f771052d07f1c979837c3250512e4a3919010c3e10fd828588e015e89f194101985ef01a3f6195ecf918bd009b82d3b8a9f9c9d94805414e40a828b36abf65a1645e75e0a47c56a1e8a4e454049725c15372d0136a00ebc871fb051b7102905af07eb34a0fdbdcbe21fab86e97033de1fb3f29153b8b)
(br 115
(br 167
(k 8 15 0x421e4dd640df29574a443d041fe1a264dd0e03824b41bba504461a04804893791211540dcfe3ea1bd4a0838245419a088d02122822321091224202b2560b81fd7f0f2143f87848a8379f01614b58d2153005e23fa82fe1e1a0dc5d645d8cc0d0f3cf688c54a45d8680407faed125a2e0ac3faba165221f619a47053c0496c48096fb00ebe2660383fc0272aedb212561a42069220fc86e98290d489984237824345c0d27c0f1208c975233a44890d1f9d303406a0c89984c9083704be21bc841b122e4a1480ff1fd070670fd0d090f500fd6f070e2250d297f0f51)
(br 171
(k 8 12 0x14451d9528214100d44945909461a5b480fd2587212d00f32871440fd051919c360659d44941c3861fa4a5ac39686e288796437198a21e071efe01cdc01c3f4dc06fc27b1f227c0fc21fb864a07a0a1fa30c165464610109e6670cf4dda403f544141e86f1e0a3e216816d41e9b87a420d5647aa24b0e2e0dc0c050d8ce6e222585a1b8965b864a1b8b5a401190091f11649724b52d872181)
(br 159
(k 6 8 0x19103084293ff006293710aae424a2e0ed0f6d0300c3700a99084f1689e6642a31a02bbe5203c7e46a9a1b4554c9701c2d290f517f)
(k 8 13 0xa23b92d14947603d442103d4453864b1d82934129483828819983c23c9544d914494cc44c78530fd3d14d3dbc8401a58a61efe0452c110f8104392a34854c07c4ccdc87157da233d210300e4681ea63c12c681d3c4b169d8d2278c280395c970d1e3fb0fd05fa4b0e7aa22ebe12b520610a9822078187a96a23c149a071d87e83e23b1923d6a3b690cc0f03dbc0c0310a2842a6108425a6d99a892c6829b51c50e00f4f51078f0fd13fd1e28b88c91e2900c36019ba985f0fd1681e667085f070fd8f51257f25c8a10a982132bc8183225298101))))
(br 119
(br 99
(k 6 9 0x532884d11288a4518d2d0221507cc0cdc53210a67a4709abe0f72d0e49b7aa22e0885232a6a38237a32884b60453288472f53fc0f72d15293f)
(k 8 12 0xf889a0e0b81751bd144fce42888f0e5bd4464a6fe810b30e513f710bd393f0393fef711e4721f63603f49a29071140fd2681ee520a4a13cebcca4538406a9a59221114de829c8ca00f3f7052517f4e54423c14940e051bd055fd39530fb0147bc9e6bfa9b5e0e53594511fa04512745712d0668102302044333751173f3391028e033050308c0a585a332100aaf513f851184dc0c372153173d042a6014dc2117030f5f))
(k 7 12 0x4e5a49853159e8255193038b88e3283c0af80eb700d1695ac81c510dd64ed118a949f9d86f47af87105479589303af80de3cbcc1e9b8fb9870e4a07c4e2ba4e8de4c14ac5c110431e25042ba55052b810598703c2a5210f3b881c5e454a4040a949d815290342a0e0541a464b592b3f19))))
(br 140
(br 119
(k 8 13 0x1080f895d04544d0996e19532128817f829283fe053b0a62a2990842a2725a0a61ea10533941191514c84298ca8b7c689a29935fd405370ad64310c86a37618b42f1310dcac1454578c8951a198762b190d4afd3230ba118d25ff5e6a1e0aa22f8518def02d2b2719144512983b1ca89697f8a62b1905a4d57a894c220fb8b4ac8c14845c190561e2d0514c14c8c148415828a9b863967e01ea35e26c680ba88783b05ce4b4510f2ff01e6b420a0dd4c2a1102e3307d78f2d305a0bb79c87882e0f0fd4151197f)
(k 5 7 0x1d02ea2be2f815053f3b0744c6a95e578b4945d44028b82dad8d1531))
(br 134
(br 127
(br 161
(k 7 12 0x31fb0514c05150537105e7ad0da4a0fd8bd0461fc3964a0a5a119b43a0b40fc34b928284a2602023a1cb0770ed0e5bbf34540b6f4ef964a1fa9805054fd2e5e4f04e1f9090fc5b3fde3f67603f64a2a41fc2adef6d0824a1d13fbc24387bddc6ff78fd9d85a08c080c3849504e1130f050b)
(br 175
(k 5 8 0x5250a9520f1d80f15230305405258b0bcc0f7029280a16260f826ee0f8e9de690f753)
(br 112
(k 6 9 0xd27a07ec4a0bb50f03d56a3b25c01156939072061c9282c4c1cb48eccb778060f691512ed2ef0e72c940ff783f6a166203cdb6a0b024e35682ed4ad4f9df780fd775183e2ad396953)
(k 8 12 0x4f10ec3b230303ab55701e6e9e20787ea982a1104a71050f312d43fe27828983b034e40c0b130663f60341494d50343c2ce515310a90f0d354330f0309c554e241fb1c813152987b8a6058d24f537ff0c42653a7050763f61d9c8130b0be720f89fd8e32f1e73844d4c167c0064a530a87b9181eeda0e2deeb1fb04c2c0dea80f06f54341b153134c0c940b8780cd9449081b2538dbc554c157405da818f7d1a7a876298c6d47ec37f1ced6a13390e40b06d2e4a62129c216260185e710d5305093d))))
(br 115
(br 112
(br 180
(k 8 12 0x6cd0da6a0fea93e11cffe3c0d342905d9d0907d55417c13529cbe0486ea81a1f19c1ade74984c135170313017153101a520a98cfa856311bc2e8113350663fc711c9e22ff0dd50310fdb79f986d3f3672f85a0fc9986b1ea3391c6f133f30d0845c0d04032ac2f700a79b38023f65f05fe3e2098955c5d140f9bc2ff1687cdf86da00a819dc3024aac11fd1311ea0623d5043433168a9b81a7e0fe86e5db647f447358f52ec47355f530cae0d892153)
(k 8 13 0xdb0345c1f02e4705330308e8908e0a6606b714c10f0842bede299983e609ae8bce96e068c20d334481c7d48ab068b85a2a6ca5c9d1b2de061a42228c45f135b8c2d5031f8065b122693a12054a23081e18e1135b8c20d036f44d482a1b88ea207d6667a2fc3f76a0cc0d020e2062451330273e8927c348674ac299bb952e2894c34108f98340d97bb184750d33034be04b054c450425a3f511fb893b0970b9891e74156a82a176105d7fc51299147cc288fdcbdb842178179))
(br 152
(k 7 12 0x2622478ec332b0301be38781b3fd4f11990442b0389090088bdba980c3f03ec4cac1c03cc6ac411a9149d0388a3f6564f8020ea6421cb53562aeb4ee8f1d8ac840385fa893f1a901cac76660607ccec0f8839585e2370f007537f9134a65ee2fba2a788a381d0f0a61e168bbc823999d818ce0fee585ee5e21b1129)
(br 167
(k 7 9 0x5e1895c7ec471f0bce10e87948562905c8e0b83d9d441c2902a5203d5b8819a883a58536e01c528203ea1f90d07510560bb6489675107450f0f514c21c343d44150bb54532d3540d51298797f829df066962d07a885a0f53711be2603c2e1a15532f05)
(br 172
(k 8 11 0x2887f481ebe6098ad6e290061a07a8a3cf8510f00ca2be611d47a41c08a88a29e144455212d441447cfa40ccc340314e1f90d510f0904c0e09974692a44c257c33078c30f2909f52549980d510f093107c452178988e29a088764f331743d44ab018a21e13c3ed2c4d1c144eaf8ac144c415749d0a20acd5d4714e82530144ca737e93ca95d13a3f2035050d4f1a70f510937cfea0bde470899b43f0c2d11c354aa65864a869887a8948b713044666e04cffc412986908560192c5d0f47510725)
(k 6 10 0xe95148081e12c060fa98900ca4c41683c440e996a40d1c05ee0d474d0670f072dc1e8e26220891cc40703f67621c343d1c0c0adb861069d81815990ae2f1410d0f290f5)))))
(k 6 10 0x7dc6988ec04c3f3b0f51d04f51c98b48ad31138d38c620a2a11abe014f41262d23f62d4d2627180f8103ec8d1496b8c5cc4142389b8c8d311d25)))
(br 127
(br 174
(k 8 14 0xdee1fa2a476bf7ce0fd83dca905871031a008c87c44f123576b4c1768023f21b05390776a036a47627cf487850f050b214a940aca3439005e41a91b0426033d0d352391fd5d06c5f17d3ecf45da91c91a1f33b890ec8e23516770e0192c6c5546808691a15e14358d3b18677872385887351baf8aa8d010fef03c40f7028d27202982733e7a47001330045b027201f682c1813b592f01e2da19234ec1ff131dc1ffc32341e21a46a2d020f157b5064e42f8b67c1b3d204811b8ce1c0f19159054f)
(br 166
(k 8 11 0x1d86a230a7bde405234d51a848a7bc3c150581617d753e8defc313046763bcbb8e1505878162630c2dce354cc1ebe1c9640f09012666f3de3052f1054150581cd0c282417543d1135405817548f1e40824eccce50becaac22e8bf5415239abc8d8c208c7ccc21186bc88f5d1774c3d0f4bc4148f5774cbf43908e3e676c26611e7a008b4a409f781667842fd2371ce305b785f51f9f19997882f13bddd330a0a82c5f053d0170e2d29d30f37)
(br 178
(k 8 11 0x3c1902a79da548668d4f0907b76790dc3c3c4342d0cd2c08cbd5bcd3370f01b36c49e82d0536879a803c43dc4c8c0f168280f12307b6bcae8374f3083d4b16868c20ecfc340d0df4d3ccc2797885a36f202dc65e2035bcc2149bc7f4fc46a7b86a5e2d3370f410050f0900f3d055d0e476ae82415a48d234096f18923584e32b81b3d4b0d1127a5bbcae8761b40a13c61fde4e148b2090247f44c3b098121dde86f3de3050a4129e5e200a7f078dd8cd64123602905334f0a41276048163b290f3f2f)
(k 7 9 0x4b12c1f94978b8e32f11bc527e1b4bc4d43f1a88e916f148fe89e19389b8780d0b05caf810dc3fbc40cf8253c442f4481a9ea5869e4bd1a85a4b0d1046a6623c485a4089e460247793707f472a780d2327bc8788351b1be08054faf1159))))
(br 115
(br 122
(br 166
(k 7 9 0xf4bf4c21d45f63f22e9a8370123f79ca1e91c5f655611b790acbf7154fcd7e261047cc5fa3ab09b85f112e3f5054402958ea76366604735c36d07f43d239a8981f341025d4da6e07cc5fe8275510f)
(k 7 12 0x4b331a86a790f05af23c9bac8c7c1110369e1b43c130d9b5e57461184012ba781fd4fd3333c81f8f8e195c3d049f2c87e525e2a03612626987ed3411901c41190fc365fe33ce96800414479d3f11f9a79a67a1995a583fbb0fc366614d283f29172f0bc40513ca4fc23b68bc4d42397888e261c432527e3fa1b5745dc1064029d0fc4bee5282a20471fd5d9fd07cd52759f5370f0d))
(br 112
(k 8 11 0xc706a09986a1692c345c258680dbb199e4dd64090cc1e07f53de43c44e8493a0f1790b4d57406a781a63b4d3cccf21f98eed0343e34ea9370f41153942e20868820daab0826512a4763fa017041b8f89450584131054434cc130170413288489f2556d89037f7bb42d35c36d0246f351307c4369a969bcdc3c0c2a47f47cc791e89f9d2b145db12548feae80f15527704a9410d0beade813b4a9413705a6e4eb7a047f46195d7c8e16809a87801b73b4650211d6f3216a046c379db9028fde528952c1f3ed9d4f21)
(br 152
(k 7 11 0x224f2111e4dd6433004374700747338fa9224ec09994e5053318444ac16504ac1ba08bc05e40c4f17e560d5dc358705cdd1c1ba1cee8f5f63e21129e8e11c7cee9ea2c8ba9f479d214140dd1dbfc961f107c301d0aae01d1c4f590121)
(k 8 14 0x3cb2208bc541bbb87c846d034dc293f01eda06984dc0c850341c841fb026742d018061e52338acbe0780d1c1d445c0244c54875900c4f210100f09148a9880485e266048a74c343c375900f1f1d301e3a62583ccc345e2a2c8d34fb2783352de08d3ccdc6cac80909f85a1b81f862b0965e2622d05da78ac1e120794869f8a8375d0381f0a424389e07034f52cc710b32290d32968169aae83d6f09e2ba1af5848de6521a1ea201c0fd85e332409e72b1bcba070ee1451095f031705))))
(br 85
(k 8 12 0x4caab40e40c14a3c60720a06be0783e66e29049d95a0a805030fe300d7dbc3956b8c215f2941f33714824ec10af9287603d44c40078626ee03d44c78c0790944439d912613d0781af828b841190452c0b83e68ef2072ee0abf2397ccc0c510272a3b4702651bfe306606be1efe2c83163878a8e31d8c8197f0f0d109f8a163e0abc110f2ba6eb20f4768e06077860f7472181)
(k 7 12 0x197f0154b0b215392d062169a8a8357f0d45d443c17ce4cc1c9986a6f0f7f0b86f7392d03055d031192de04d18c9cc68720c87bc08815f168814fb0f30413ee64b4945f1f12b09e25a60899023e35200dbc258678c61819457c5c193f1165fe378dd167fe4582544b41f18139056902181bf1fc6432959037e03d03511740af80f030069f7ca07e85fe727fe10873867f0d2d0507))))))))))
(br 133
(br 174
(br 127
(k 8 13 0xbebc1793ebccc17008a9962fa502c198da272dc61eccc3c0587b8ca59763d509c97a90bd2e761cc3faba6582e245e3d87919c60043b17df005b5cc01971b43d8c1b0554a4f36ff189e6e6004565c8d0e82201afcb390311c095795e3b964e9124f0f704f33af528f62a73c60e4ea32e513cbc580f2f29401b9970e4891f07be58010ffbb92e3e1626008766a8cc6c9d1dce43cbc630fc55c8e0f0b53)
(br 112
(k 7 9 0x3981d960087f46f9703317932b41076e615c981e1f36d85c2d341ccfe574278914a76190ac2d3c0b0a8e6072b5c87a281d8783800a79db98208089c649d09cdc0277260085a98170b4983b934b8f81729c980396722685682078bfc7fe19ad0713)
(br 102
(k 7 12 0x5e24175de300f1790cc7f574056c65a3fe51bc5e25cc06d8de41b39047ca00e36c666560b8ccecbc3f032a61105647ca5a268f22558cfc476a6224373f1632b17932e65c00999dce339c3839b1a98070ff2b6f0020ed501caee4730e62b0e398b16f9228395b5439b79819f8a601d8c8a53ad03ff07636d14c8a6d0a96307ad0ff2d0f)
(k 7 13 0x19722bfe9303dc3c740383df8e2cee0567e2e615a3818cfe4467e2e620a2cef4511f191ea8e9e13c5f69f627a7c8de25d27d4857e36582b373787b3f11ef95e5cc8e2431bd8ae1f8b1a985ee0cae95c9802cd40c05b7a98af0c1aa1c0329b7b981d8c1abd80c561ee1e2e064c716158b8978b03c5c940986d139629a384cea94c042e1e97a9b9))))
(br 166
(br 180
(br 111
(k 6 8 0x3801076f14c660b5b04a0e0b17016520f71c5220e7e1df3f34e08d6c2f270f4de779f91dcde9fae2468162fd01e9c3d40b5b911f)
(br 125
(k 6 9 0x46429c90ae30c42e5a0b234b69ff9a0085c7e05c8d6dc41f8d9325a27de1b5c0b01b505a72310c70dae1281d235b0f733)
(k 8 11 0x2b1984ff630320763396111233e91bd845c5f737f8e85f6065cc0e9fe0203d47cb6269f80f53adabf87d3f9c87d0a9f9fd8c009fa6bfecb84d71072e3c614c39335b3f811e6c799a2f1710ef849cbc149ff82f8613fc2fb8f1f013185848b187a83f33ff6b80634a907a955fc1da3e64fde1632707ad3850a29c06d4c30090ac602cbdc021782c0ec79a3f804c76a9fe1f862b661c686ab53a7345e2403f52fd4fd630716c771e1284def3b0fa0ec74e85276d)))
(br 210
(br 127
(k 7 10 0x19ea9ec709fca44546c0d836e22b2e0ffa741ee0f754ad153d9cf183b1f295ec45cb8c6da2ae607cd53d9ad784a1eaa47639af331ce3e7b0ecf69417bc9167a3b0241ea489c48ce4572c37c24176d53074cb17230a43e260ef6ce117630b)
(k 7 12 0xe617fe472c0b970ac659ff98c2c39b69c76239bd8bb964a2e058e4ab768e9c6cb8b1c6f63d168b82e1d05c2c130742cbdc1ee01f8c7b0acb80b3fb3e9ec2b1c8ab9b187a80f7e3064f64583fdda2ae609e583d1fa8ac72c65f427e04c6a9f8d978171fd69b78c2f03e1e8bb1b6b982a048fcb9381cf7f18dae60edb429f1d684c1c170b04c8539cb8d))
(br 192
(k 7 11 0x2a7b731979a1383a3847adc585603a387796054e4fe8d1dcff8c7cc7f43881fe821bc7f184c1748c76b7965fa098ee1d8fe0fbe4781b3707fa0d6f182a79478ac9f206dfcb637fa8415e53fdf730c75a379845cbbe27e8ae6341130b039209283820abad9de5b08320db18470dd684c9cad7f15acb3f538c7b0a8d9c8261ffe583647df3b5b2f)
(br 216
(k 8 12 0x32c3e6c20a82e5cb12e82a7b971ca39b7eb08f63e808362b2e1ea7e658a67365837088fe85f33b610b1f302cbe604873ca3f204c046352ba04cec5f3b12f0c6130104694006c50454d88483a1ea2b2eb6658150b6026e7f2ba0541d9627fad4cb5709ae80bad6584c7cd8400be83e5b15978d01c03f19be16731f3061010b0078c750dcc202e6ba27c81f3413a8fa6f355ad036ae711340d9858c1d577c5553a3db4bc0f8045f6e201b410161006ac0911b507fa47d5808c2ab1557977f)
(br 198
(br 160
(k 5 8 0x7b0556c4cc384e7a7b22c617b0d9dc54fc57016a59fd1f30614157a92a88ba52fb1f)
(k 8 13 0xcb02e268e1ffb44e36b2d5dcc0d858576f008ae6e6de305c4ee62de585509db78c05c8d6f2d74588df8c262de58f997e81fb88560fc60fcaeaa2fb73027520053fcaeaa1f97d85865a0da84c4e022ae82a16fa7c81fb2d7d4229f25f62b89c0b13a96f104c4e09d1d3e436b2d5c27523f8ae270e44fbfadfe399f8a855574299ff8c27fa7c8ffbee61f88226163e8572c7cd841f32a94a5f608c5c1715c263f3ca04cec6fa7c956be856c7107cc00b0aaa7f8daae004fcf65f6fe3088e728dd684c3196c26de476d272f))
(k 6 10 0x3942d6cfe0dc3616039b78ce62de5807e309b2c7ccbf48f0dafe7f20f97da44058f816b60582b3eaff9bf41dfd55843d009bc1b80c794a155b1220aaab09627fa51f97))))))
(br 158
(k 8 14 0x531a03ca5fc1d94ad82fd50bdfc00ec6fe5603a34b7ab5a056c6fe5b4f1b01c160382a2fb6f1610545b114f0a44e3cbf978d5c316c297f28627345b3faa87f0d8098ed43558c1c9c3db41d8b96cb547046df285bc624176118dc631b6878fe33528b62adf1f3064765b4f730647605c3d46d273fb1838c60a8ceb4190660f2f5637f0c67ea03debc32723b5b2f7b16c670a8f85c5b1b01cde5b02a5ea33b88f8162e1e0f6f238878b805d7897a87b52bc845042b0bc445c47d1c4c334487b230f1146d0389c68388e4bebc136d0cc1f133b5bcb)
(br 178
(br 180
(k 7 11 0x7b170c435170c42218f482e6a0b88a1eed7610f17905219b083e22720f98e7e3a6598d783a18dc811948c6a62e698136217315b052c64d29bf9783e77088975b31053089ff9f983dc3f0985eadac62e1fe1743e6e62f0be2c7232281973184bd4cfc7114c465e0bd4ac375307ad10ac671ae8bc298458c1c113854ea7deda18ddf4e6688ca6e2088f2560e269727)
(br 198
(br 160
(k 5 6 0x1aa8be514ad531b93a411a5105847ccb3762c8b7b184398bd53f)
(br 110
(k 7 10 0x710cd04339106343725e8cc267285ce50b9fcd388baf0cc2e46e20b867428208dda8b0f115686456cdf2997a55a714dc4552baf46682fe098f6133f907e7f255a704dc46107ceb4266d4127)
(k 8 12 0x458177305878871e31b5cc9c098fd040c47f504cc1b3d8821fd3f3f96119632d6d723f3f904d969fa1fe65873659fcf08e61ff181eb96e21e23daad4a2e72c5b1dcff8c7f41719742665514267d2c2823e605c2c6fbd817632d81fd63276d1ec5672984611fd293f731fc7b5b1da418b3fe32bcda0c56c251723cb5d1fc3f9fcf0a9c50d5bb4fee218a2d5618bfd7871489ffa414dfdcc5345f18266d47e50442d0fa3b0811dd023cae2089fc8fe238fae53f41145c88fe8788e611cbf6ac3116c7e03d2188447f4330b8331fd23b7f82e7e21161414f)))
(br 216
(k 8 14 0x488cdab6b90015d7f2340f53f8f983f55480a2c73395d061290107f445169e43845ab2f8e39b2ce31fd22d740ff8b612110145a79161197d34132c1fb987396ba399578e18a2c7f53c8b22cfc45b1dccbd791a5c9960b5b32e347cc6582d6c18e5b8e3574b90c56c318d970ff0822085ea671ee1d83fa6645e98fc872a72259a14aa84cbd477458c5c472b7f9ca3fa39a2f4e443c56c77041612b298a4740cdbfd4c5217ab94c2d31a958094e71317f2f)
(br 192
(k 7 10 0x732719613b78996727e601c9c1fe56c21d8f437057c63fba6399399609b2cec17ac49e8e60b2b0ff1f332c4704f0a1397ac49967f27a01f8c3f732b5d057c64585c22e611cf4d71ccc20239b1bfb87e089b87f4c27e78e18a2ebd3c3f138fe459f9a78208f980217235b0bfc9cec23ad89cf41fd087e537f0375a13272b2f)
(k 8 13 0xecbf49e97d35b185fc2e4b8314f4bbf8914f5baf1ca2fd30ad87f82b551cc7cc1b8fcb938cbb92a4399b958b86118a2d74119ca2d3c0ea68c5172f5e0228b3ff468f81f3912daa7a0f9a5ced6c15c59f863721fe01aea9686e7b17ad368567fc62e87cc30959f8635d6d731723fd545cb938aa22e86e43f32453c18a7c8a63e60b919d916173d5b053be27c87cd4dfc06d8cac63569b427c23684e9c1371272f89)))))
(br 134
(br 172
(k 7 11 0x2097e9844513d4c3c1f7649aa532fd14cd5256106a8a13c56d1a02f0cc64a549b49d4c3ec4a904d963e6398a7c6098cd1d3c36ad89c298f98ce84bc22c82de473307e6533f919af98130b65c6b086a07aa34355f345142264f285b54c3de4033258ffaff0cc253c04c9ebfcb1090f11)
(k 7 10 0x8b1f79172963fab2342d8d9788d61234b60236888582d250586373965ca34310b603bb6207fa4f9a58973427e6f32faa0c4227e60897b8450b01053b1a13f01653011c8c56c589dce46265aac3122b552253b1018d1aa53c73546d53a104c7e8a1b4b444178c60faa03a285e0753b1270f))
(k 6 7 0x27abc5895bc81fcbca79626f9b8f2f7262e0d58f82af00f5a6d270f002931f001711f3197))))))
(br 143
(br 115
(k 7 12 0xd5148a8ed6105624290f030222a0c623123bc99083f576b081331c88a43c6989031f03a2a0e9520f211303a2a07a8c8756e45305a7753210979903c624844604298796279d5184ee011501eea31b48f25a83e261e02071a07e3a5207c4c1529112141d29037f)
(k 8 12 0x195ca4c2b4ca4e320e2e454455c90b983dcb886e43bb5ce4d20703f77392e6740f2e93630967264ae41c2e5c43feae005bcc93f5c83cba4c644c00cfd1ae64588503a290dce58934bbf8736903b2c73659980efe3d857970112ee61e7e0665800e24fdcd963e6348b9130765878033f6591ad26a87e060f2e0a6c4cb4bc0ae40912a91736303861631d83ca4fcbc54933b86303244adcc0f4bc08e62a8272c07b1978135f01e275a3565c910f6307b9211d))
(br 145
(br 127
(br 146
(k 7 11 0x24464768e01d84895b163a33f888fcb80258939de61009f8272d6b87fdb0ff5e427199abaa3878661f008337b078f2021387c038eba36c0215c047ee8cdb0d404964407d1cb81eda80858186e88ef2021fd5d0ba3b96d1ae4db0b89003720b578013aa3a34cd3c473d8c6397718c040f519ed9922d270f21)
(br 166
(k 7 13 0x2d473c651808065e45c668c9cef9b58c3f9fb2f1d74116d8ba4f115cc6011fba30ba6d630d40494336da2c631f10d2c88020cad429319d83b7700a799f8276db1b696a578b539a13bcb150ec1ee3f8089c3b07a2a1dd18096a4ec618c150119004ec65273904f4b172e15d3a3b5aa08299d5a918761dadaef3eb5630b)
(k 7 10 0x1698ce344c28dea8e0d57202a591211c6ee110082163004f45d85171501dbdd2ed89e049f89e971101396971ba127eae1d85eaa3630fe44a53d0ee15ec562c3c8b82e221d83ccb3d8bed82d632f4ec0f7076afde0ec3c4e4fc008c93a769e118fe607b769d8db40f70592abd3bcb1529)))
(br 115
(br 122
(k 7 10 0x1faad58c071ea08c60b8fd04350042ef3be520029e820cca4bd4db649856360c676a094839353d2e225a86e014f901e832e31935b433428f252308bd2e7bbe060a47a0f585e40c56032e2b52b0f4b129030f51)
(br 112
(k 7 10 0x21e3c8b94451db05c6597d8f8c230bc808de3b4fff0c020ee9e72e66b6b1878196a06e8245172d404aced07f52e0f41268ed1bd3cc3c6f97630307fe573b58c5c02a60f98ee015d0064c990d92233ed4f5121)
(k 8 12 0x1987a88690e87852020602948f6bcab83b1211998a81d630755c770ec38b5012b211bf3ecb04246084ac8929c3054cb03088855d3ec158a50407b6a987e14e195d14ffc0f4ac1d26018573f7919948086e0ccae89151dc0cfc49a254c890312689572b2163170b5030f0a41dc483c0c5407818c31fbc89dd44012b2118c1dc853444561e8dd971b5961f221198e240c7c2252642566d94842220f62414808dac61e062e1ea1dd6a2a06e2e011502491372440484ac004ac3c078e89e0dc243ddc07012151b9)))
(br 119
(k 8 12 0x2880f10a8d7842ca1eca30f0eaf60f3303037a351298a5299cb78ba28c980f1630f33218d1b68e148a8f6150eaa26d0f037f1162a0271fd5d09e24579687a88079bb4a990dc8229387879e30ccec5314596661e060e624890cc1e4ebe20cdbaba9707e383cd48e57403977706606cb458272d2961151bd0e21dd63c01b79386e169c8eddc84fc04ff610a46b12f2ba1f9b5961e2a224270f7bdb06e662fd19666c21e9ee2413b6878185393006538ff0ec5b1e0194de6240d515ec06530f2117)
(br 113
(k 8 13 0x2381c84151fd0821b90f505aca4e0018780179157129039f80e004adc6e46403a2b42073f139d82b2106eaf1510856060f31f6377182e3cc5c48a8528abc912560e8781d09f803e1cf6669c56a562b42122665783fe2454009590d4dc95e1f8c8a24f537ae4153f1d7f6304d288c8ea4b8eb1bf82b1500456420785a6f0acc66e42a37203a010344b182b3db489c0c98c0c041c3b8c2022a527e0e8ba75190371ee247e454ba0ffb843aeac617526f208d747b03890fcda1e2389e0f0721451725)
(k 6 10 0x5c80e48635445edc96a512fdc6a29688db5021b9e7bd010084e4cd463427885a72a372bed25795e251702d29153f3b)))))
(br 134
(br 115
(br 112
(br 180
(k 7 12 0x334c120da8315d038a41737bb8984e98b6c4cbdc148c2062e268559f17fb044f6c568ffed44f55a8990fa788bfcbaa9139d31c30a476ed83829ef2d47ec76ed83b78946290fda788a94f52a44e758cb5134b51f027de4d774f5027deb5291340f165da8fd88ec90acd513990701)
(k 8 12 0x156b12ad6267aa1705417791aaaa6635442d20ab54c433db1fd1f30af62030bf43fa2a1440c3fa5585c2a5fa661587f4857404c7cc5465ab84c5c00ede02008f8184a148f2b1991eb7ea84a4ff0269fe3e62bba01d8c9a1bc41d059617a856a9411335544cd846a8181fb07ef1c06ac2d98c0c622a0a8d231d5791dca91d8090cb80a663ef774f518c7ec04d4975db3ad23b582c7b60d2b5cba31347c156a952de26aae9daa9979d3189))
(br 127
(k 7 11 0x949293e551c23f6c60fd70cee53de0a4c69ea0c4ffd5ae203cad3d31139d6d0fd45709cf87f31c4e113c79d63013779d77949d8a20053d40a53c40494c41718898535705d8cad619dca455388a33b97987a02ad4f531ef04409cc8085c1f725c3d4c878083f5a636a109d40f27888134f078b89f64bd483e62f2ae5cec1722467aa9e0fbaac514f0f319d09)
(br 152
(k 7 12 0x1fba94509eab53103d4c26054c46311890901e1ea3a83ec0f0f5091341325097cd312984c3ed5413044ae7e4418c0242a60c73a1e620f8433a5609f46fea03c9f3a7e2519dd3d41f997bb947c451c319340bcc8c68e262205cca820b9951417130eb525687ab19580487d808130f238b861ad27baa98383f09b2c54155844c670f87fa8e174f1105c17c30089e13630f29)
(k 7 13 0x1da024bba9a4297180e8e610a74fbc30560e290131878b815771332e0f010022601d147ec01c043c0318cbec809cf954526d839ff813614b8261e5eece278072eca3e37c47454f0cd8407114a40314e180e3cac4a4046d00c840713630f170f508f560c58c540115908be634f87a19a751c0f53aa066f2214717b9))))
(br 127
(k 8 13 0x1309e276139d2e43dc25066e403ef9a1fbb5a322cb531150126372e207b87c4580464318fd8079a7746002c7aa0307cdbb16079e512622a006d48b19b9ef970baa61c84fde2a14c7c53098967425299c8c842030a87a4a054f54ed78c630944c18949173e0937d8cec25dbec6762eb8d4648cb8c9c99a25013be63530c67ea132b5c6723225c63461fe4b417108fc81e62a6153b9d064132711c8c470c5b4470791b187b9784704455722523334e107d88c124a26048e34628c047ec1fb25b514472291d45429253bcb)
(k 6 10 0x34dc80efbc63022a01da6e514131aa1981988540043ec729d31250fd83ca275442a231b9698d)))
(br 140
(br 174
(k 6 12 0x128e85f3309c68168c938173b8fd83bb1b79cc6c282b132993d415ab97f801991685cfc0f23b2277074ec4c2dd503e3a2d3b9f8112b170f50eed20980e9d63298084153178d0b)
(k 8 14 0x3fa5f50b41fd670bf25fa33b1d50b134793b48214bfa9ff8feac6162e1345c9c02f8f82136b4318b8983f2e8216fe2e43ef231cca7947ab07c4415f121169b1cf24ede18f724e6e02dddaf09431d3d5a6bcce343c8e8e7ad3111b56b11535e658918f5e6533005e5a6e72c0087a8a9650f465a9c70043af3720cf1c69af1523341798d0bd503b72354312bb91fc28f20c58c3b72162f282af7f0b0f51))
(br 115
(br 122
(k 6 10 0xfc11106d795d03b6a5a81e6133630087961574105e28e3694978a83e619ae88e5e01f843ca39da7b3ac204cf45109a387551290f03)
(k 8 12 0x225dc07ba874a40c4203d040f2f01f62370a4fc0c27a3908b85d184630f1f93d0431cf978a877a915cc6010742817135df0c03eac5c222693ddd8c9d0380a390c0815109781e1f90843c40f176d1c2c69f428a4ec178a82e061218ce15d1303c431878bb6841178a81e06120042e06213b9d0527607848e8413b0e80f0309b55b31c417909e1e2308f2334f18c3d04543083c046d1707ec139d69030ec1bd8c3c5c4f01c3c041fb1741e4f9d69218d))
(k 8 12 0x8605dd4623502c6b92887870bb8fe32721f877398defe308fde0851e04fe11752a3102d2170f21b90702af21d4ec139d0eec76a420493c75168ea3caeeaa88a3ef0736a5a0982e519383fa758e6241eef6aba0644984048d49c3c0f98f24f123cb08821a95a124e1fde4f0397109cbd44c630da1e4f6aba2bc61be76392d0641b130da310fc9d8c627de368da7631a7c7148ae89ce809ad1d1504aa44e43d8c1d026633f19d47212f5b)))))))))
(br 162
(br 140
(br 102
(br 143
(br 166
(k 7 11 0xdb300e023a0d404920bc5d43c6105c44118e836be922f8743faf1c3a87981f14b83e22ff75071900eea3a03fde191f50e872008387d8ecc1b0fb7fc1b0887cbc41f91c4dd2ff2f707055503cc3ada0c92e438ddd43cc1b8341d2e3a12c376b0f87981a8703c6d7c1b0fbb828ee3bb18363a1586cdd1f0db321)
(k 7 11 0xedbf79de3e074ef2e5b83fba5be696e82ea5ba29c82f412285d17b97f9346be72305003a0828798071f53acaa83660143cc1f10d98b80c83ba9145da582af9580d1f0343c0eacd8fd6a501aa087bab68b9483212c1401159663ea321a59864a5051708a050f30ceab66c626404ae00e839201b71ac3c028683feef774b1d11))
(br 127
(br 164
(k 6 9 0x6690421350a41ee068291c38b7630fb95a0f3c90d7ad4ff2b6548f0f3ef0d48f6ff588346dec193258f6e0281b922fce3a587ba9d711)
(br 157
(k 6 10 0xe48720f70bebb3a1c83de1c4b23c8202f63621c7cc66e8a23e15ae123298f03fd682020f892d7fbc248f8be638da58a407ba592ed71f8771)
(br 122
(k 6 9 0xcf1760c510183f2833a88811a907e4bb07d78e678bdc515d0bbd65fe679760c110463cdd6ecef4e822ea6680cbff5c7b0bdd043baea89ae220678f8c1828fc80abad70355)
(k 8 11 0x8c2208c79e38b7011452eec1fe8347e407be78fa9755441388d638c79e399a6b3a8d675eb384e31e77647981eed6aace084216fb170baa2be0bc8c678ffa0801216be6bd8f61f06c0f70101ee035e31e14406363587c07841ff4103d17292cdae3ee2ce2e81e25def103fe3f25d09055032fd3a806d65ee03c02bbeb368060ffbbdec85af9a6a4a0d484089ae9d4ffefad03ea1f9ef3a9d99225af7bcbd6b0f30dc28e49accc5be4821e54bf780f876b355f4d))))
(br 139
(br 171
(k 7 13 0x34f6648cd3724b38d7697b104347c47b06928723dce8060a6c93ace68a75ec1a365540c7c402a58e3665f251b01a96d71c43e232220680c03af700c96d23385c1ae23e2cf445f2f7a41eb3a3a87b8367135829180a456b98aa56b81ee6bd9a7b8050d3d85cc7d25e60375c2a9b9868f010339006ead70f507e41f92ff1fa83de7c78940a9f2f31907)
(br 164
(k 5 7 0x3ee96378f97a1f05c028fb86a5888a40fb9bd5d42b90807198fc912c4649453850a8fd77b)
(k 8 13 0xf350054b5f5119e3ea75ae9198e220441b08f5e38460e87a3cc5debbb03ea321d62aab38556b888422eafa88176b1671e0bfc1e55ec8f4a88a32020b91e2b8f436067200d241e8195c05457c7bbd35166520ee891b3a1b5af9a0078fd6556b97f83b39297a7b08d76114b1542fa8908f7ae660af0ebe1d566d78f7b03daf7a6a10a3eaea1d674d04a0192c030f1b03fa960fe8d43c441b08f5e38ba0647d60c45077acbfc03dee3cdd6ec028fc97403755507c520d91fdef607c940cef11d77f)))
(br 133
(k 8 13 0xee02e7b350a59c940a5c47535736e3d80f31bdb38a27b333f06c1751085ec03eb45e7c24101c52e2ce3381ed91f13acaaa372020cdec1f1186829b70f81c5c07b87fcb74f7748659c1b97aa3c0a02e7a15ec0cf5832ff21b762dc5c3f16484bcf07097d236f612d0406230d211d401c0dd434388685e6ce038c8fa8e20fc8ff875e10763022377b0459c2f0dc5550e20e0d2140af6039c40a8563d72b)
(k 7 10 0x19c670300e32637b00af60c8e1ad1d670cf357b02ff071d67250f60a19cf603071d7f036e20146deee4040701d14c622dc80f88d87ea259c8064b2f3077b052b02f3c56b838577222b5cc54f101f3d7c77630b74f53595c7fcb7392f43f5eca8f636378dd06be0e3a3d8d701d2decac4b0fe2b55108182b35d75f0585)))))
(br 110
(br 96
(br 137
(k 7 10 0x2f575ecbd05c04d42e9d56c1e6ce4d06c0dc39ec06e42b8086c83cfcc5fa1e9a808187e2580c385817210d95d6f042ba1097980a7b805ce824347b0f6ba2e0586b78217b07d434211701e919c5dba868da2117872b)
(k 8 13 0x3afbee4162fa8281f8f713e4552f30782f35903dd55757d49421cad0c4a009f42ed295828f6009494a1505c3ad88adf1f40255a7b9bfd25e6004a46d52aad3dcab0a4cc1bd2ba109b43c434f816bd2b82a3eb605870fb1705f0ba1928595f50bb841426ae85415e114a2a3eab6d6218162ea292b4856179a18092f30f337c5d4e8bce941443d282f3b90590e2f3a5c30a40f11f129416aa2197987d82f3a52b45e7720beb5b01e2eb1f1678010f7002bfe5f343552575))
(br 84
(k 8 15 0x38087d8e401daba80b090566a01e0ddd6f5f701f7c0903750159ab780dbeeac24e9be03751cbb80f296b9f01c1ee04b150cc56b0ba8613cd0f15a4bb17ccd4b102c35010ddd1babffbe03ec5fe0e06ea4a095761b4307b8b7352dca4df0902a52c206ee4fe0272294126a2dcd7aceb5f7003ba61df7502a0135024030e03004a5ad6c1ec6c151a972130eb60de3e060fc388919aec55ec3cc00616ae127e31494bb0d8324a6a06ee4163147c41eeb5258701cc5318dbd86f250387c0c0424b3966f61847c0c611669eee9bb152bd1)
(br 78
(br 180
(k 6 12 0x14f9a00b359ffa70174e0170b35a74129f35fe4ff4a729c1be7fcd5d57dc29dbdd6ea821a1a34e36e68d3175f7355d19c5fb91d5fc6d0b451346d0b0e9a7057d03)
(br 191
(k 7 11 0xb63c80a02bf897d8cc5c43061e1050100b4e309fc8cc5c3ec430004d67fc12174e0ad2034fe3ba1fe81a6a06a0916edd40d6ef4e0a129fcfa861480410805acd56ce4bb117a4c214f865615af784d42b6f1774e125a96a5e60281e605b58f101e65630c6ee4050be101d1)
(br 81
(k 7 11 0xc51d57dc7541084924f900221249fe9b26a67be2ef342b3dee86e80a19b2c92b0fe436f66aba53b140d4bee9ceabee3a8378a82187749f233df0d0ab0135148c9490b959722b59857a2f68a186025f252ccac165dc76a7057d03)
(k 7 12 0x482b0b9d9f29c15a4dd19e89d43085cac357b124c206539d4df1a41f6d1a74fb2fb07d7a7b0855603ba034ac017bbb3746968a7dae801584043ec1acf80d2b3d82b486a2ecadbc2fb00d8407453e53dc052196c5393f7be5f66f998b833170944f905010fb0d4129d02c864a13e77c3d9a80e9c15a40f9ec3cd7a3d80c0427c8cf7c309fc8d30d2fb5dd395e88061799fc77445bb75e9))))
(k 8 14 0x1fc24f99d9f174a5a741016639f090b73a6907c7c56e4f839b22db663dc2e00db58494690f8adc9f070be8a4a5f61eeac43ba0ecd23eb7134d24a9f25b81ccf7c0788f89a2417785209395b03e2de0f105ca4a7099f0861f66901e601ab36e888600ad97cdacf3925c51761fee68157f02a0d382c43d7df75d40721e2cd2fb92b6812e7878ba9ae5fe8a3c8f22e616e8455fd2959a4a3f82f4a0e5f61565f6612fd8fadcab3092a7c8610b928c217b70021f57b03eaf6ff60a73c1f5d73fd0733df4f))))
(br 106
(br 78
(br 180
(k 6 10 0x18c2e7b057398521af808879cfb442343cd3ccc65f256718c8d07eeb3ed1670b8277add67d7c2c1d59d245f0b9a8436710c5cbf8efe05c04393d86a438c23d35c7435fb9)
(br 96
(k 6 9 0x9ea02c043dec80cac9fbc215ae4160f18f0221e62ea0c5e656598f21e74a31da5a214b7a6a2f720db1ed26b18c445d438bbecf83e8b9d25d0461c3eca5d18305)
(br 204
(k 6 10 0x3ac0135c22ab7b356386b965ddb2671f19c0434ebaddede42b5c90e2b5f16e9ee87670363f10168856c9117b49)
(br 216
(k 7 11 0xf606f219c3bbe818f9b2671727f87c7036ce5bbb9a8be46b382cfa0602004d5eeac3dbc8ab6b808acd47b0059c688085802fa0e5b5ae56066e3e9fcd725c3817960af658e037f10036ba7b8f6724a7f4f911)
(k 8 11 0x1cb2dae0085f256707c8f010b004611f7d0dc2e2cb095818008b71fd17c735cd4441117bb26a02cfb8a754181d58e2d725e1d961d78b1e67529497d78339492f50e6105c8303790be2ebd0f8358701944045b9abdd58cb69689b20af64fc52e2c9b584e5253ecbec6880623ca16444dc55be8d46e17eafa45c2485c6e15b0ac861256d0df5cfe40ac0c44c701d5849d7972ac15805655606c216e3fb8e791a87f9fdab172fb4f9)))))
(br 96
(br 166
(k 7 12 0x1f4fe266a0f5ccd6d3442e23dd246e1a8bac86925d727da2daba0bea23b21a8b85fa35370775c13e47495b43c40b0ac497d03a178f2f8587a80e97f949f63a9ffbecf85d4f51f854371a8bf5e67a3463d0a5f9508f158063dcea6e0f34d9e23ba02c7a3f8f1f25eb)
(k 8 12 0xbb368d93559110877721d9c7e94e91b5afca3a9ac3b4a2a0d564e537ab65b45b9fc87bb34a2e0280ad612b482b2fcf8145c159b83c2fa2028b2d62e6ad3e2c92b48b27bd106aab590ae940f11ab68bbcae88f711eeeec79f31c95a4a52ce886f8ef2b644297da4592fba8767c1107da43a752509fbc2058ae3f47ac21e38f6591123dc5143e39a6e7111d172022b05e88b2a5750f1083d7e50acfbb2159f4eb52ba8877710e3c22d213d60cea2ff1d9f083d927ef08a5838fd11f549))
(br 66
(k 8 13 0xacdf7415bb1b43c4f90e2e1d9216dc2fbd70f1792ac7f2186ac59528788712fce87227c87aa594b6fd65f64e87deb2ea588767215eedeec771770e23c04459c3d246facb5c616d0442e09235596b9b494fe7f29f2418611f184977c0f175a7c81843d52422b2d703f6356fe25f6308610f33ed58f203a1ea757f26461672f92d58082fbfd5bd8367b1fc6d27c92808da566e1643c4127f030b9c3d405fcfb5623ba0481ebae0a9c25f0b6d0f03)
(k 7 13 0x27c49f20daa511128cb5d6e1e2056ecda09f24abb191b54b6ef202efaa5112ec54150fc7410115b9fca7c807cafd6024ab92adf456a52fb0ce222f9ece4d725adda44ff5ba82b4b0046746ec9f135e0c5fb90f49))))
(br 98
(br 166
(br 84
(k 8 12 0x588d443854d5623d8fa03560de906d56112fd03f836179e03560ea3f1e0d87ddc2fb3a81ea3ea021a0ac7c44b0d19ccf6f939eac04477468bd87c4786f3c3ea0207ddc21c2c7c7403f21e3a6bea014163e5f61f5010d07d4b1580415a58057d5644b80d588ec80283f217b2021f97cf61fcc2c04bf4b73d9a27f0eb9e4a026a0d8b7ad079bd91e1b01670676b0f31f82235e99a636022a01404d61121f44acdc376bf444050742cbec053445b11191f9134ce7d022b62b4e3e85420e7c75a21f8056e1f6163ea0ce5f0b035f77415002de6a0de9750f)
(br 96
(k 7 12 0x2c7d4d15d3a87d0a80d1be8858fa9d47d07c02175600216221a878571fac0087c5c1a0f39468869b959f47d12857a25b350fc6ee515210035602c7d4ea1a1105fb56042deb0e6a2e0040b1fab07c0fa8580868026fd588ec82e8085816ce3d84a026a6eb202f7c0b5d6d)
(br 72
(k 8 11 0x883c110d49a1e2d8ad38013f99c3d350f16d6a2bd638b040f80775749727775fc417e9b85d2e268bafe7d9fda71ce8d1fd0bf42fd9fd370065c0073d7e5ce00c6eef5d58eed10f80b5f13c4af325010027525b7350a887193a61b0de501b7599069a63f917372b10e0de50ea1bba069dc3c73a64ee9ea4d177d2101f5f507c56ea0f97d8688f009663efa43a54ac4406c043f5617d836159f47dd4340107df45623ba0f4fe46a0f4940e0bf67f47eac338799f456222e002165fa0fe404d47b39c043f917673759044432b0651a4a0c875f41d688ba1f9170b6d)
(k 7 11 0x2ad91b8422e10967563948556fe25f60711b012cc163f5637c7d4eb3f8ba9b8da23ba469d415288de9c1517c02b7352101f9173a85b687810959b956d9157d239005352155c38b821c553835abd90865dfc4bec1f9164da375588d01059f40d2b214fb03ea1ea8d62bf8ee8a72510d9c479e3884da1629c140fb8d7d0fc1))))
(br 174
(br 96
(k 7 10 0x18f3e20a87881d4f15988268cf8e791ee21e38597b8d2d11a47bd18f71a5a38e2d83e1f6690170e2bd1175d02e86678e82f99e562e8667acc87151d9f0cd15435b2945605e1c5617a23ea18e949a21be89400a1c2c0d2bd13453a435b75)
(k 8 13 0x2c2b3a10e5c68b7d858561c0067455ec56549bc4528ce1cf7562c41aaa0ac2bca5b8b8c79f12ed2d4b7cef86e31faccc7b0f1773a193d98e52ddadcd1710956e330f3ea154d30f0d0330f62034ac1f563c3ddb7ca09a60f8ccb10680f4f10e5c56eeefa58d2c3855aeac695ec7b0695ee9620a83e20573495829e21e009ecb13dd582ea1802f672548babce962008a81ca7d9281ea464439cede99173b894b76e6a0eba933c731ddc0f1701b4b3317607192b0d51))
(br 190
(br 96
(k 6 9 0x418ef583a1283ef3d040b078ef89f2d907a39e26a0ecc0f11656c5502201d9590f50b1f510c05f08b886d24f8f6b243d15d0161e216e757455eb75)
(k 8 11 0x1be2ed4574a73a819a5e3a8f58ea3a83dc4390e94aeb750e45952d8a594e1f3a17aae3d2f9889a2392503a75a707194114422288443c1d0883ea1ee207d476743647d444644183ec741e0bdc3f21f51d9d0721c8143ec4465042fb095d41f07a8198f07dde7c7d4008797a2b008c867eeb7c8fa3fa375be43fb3f24fd4b11eb550430151004445113f40a222880785d3b3d8a83d6960221f66921f452c0aa1f6163ea1ee2548cc0b0f02c5d0782b49be6eae9be1ea0087e88868d399dc1))
(br 206
(k 8 12 0x1f4e759d14b636e0e41f3a589642f55cbb0111151929ca5b1b7a90026e2cac4441e07d5eab804446455544fa0f3c13d56c4b9e5ee15d65d48c4f8967417b70179d0c8f88321cce9285b010cc5edea468a7d8869ea10da39e6d1d6ead19d5b235d2dc112b00591ac9b96ed93339d1a438471c393888d642a50e7446bb560211a673a2edb8ba462e17c2c5f1b76400afa94e3ea176ff5d19c010456f0e2e5fc70fc1)
(k 7 11 0x558083f746321f3dbe0b8861eba466fa9c21e952d645e8b82e2d9f5dd2c67011f51106eba5381e7101f4f3b9a02db54b5208aad880137077299f5bb01eda550bf69444540034f7622759980c8ad38784b1129c3f0475998195715004bd008cadc758fe82adf296220569dd61f5227f3c10c973cbdc15529b574a57523c741)))))
(br 122
(br 90
(k 7 10 0x323eb76111505f558083ea1fba3b99c14ad83cc5c44a507d7ac0542e32234e838e0ce0217c70a719411507b0b92adc6575e46b8fa872d141061a74135c7d4ff4431c8deeaa26b9ae3ea07d75cff401c71149)
(br 88
(k 7 12 0x594101e061ea1afba0f0303d753407a49041f088b23a0676134d70fa89b3e39a060221a03190f103c19a70669403594113c5ae292de74093ae06bb1f11449401b7195da93353e21d80f0d018287880d2f894adf9ff0066e929abaaa3881f5127fa945b119d269060f54e871874b01fb0e3907aeb8a24ec79954639ba1abee51d70f05c1)
(k 8 17 0x75818779a0e4154b8ed4a081af08b9ae0f6b01c2fbeb829ce086b838dfa2cb5c7d4740c1679404a21102c08b5b44642fc18ddab63b5dbc0f290c23621a4809f4740fac195d03bbe00d869cb2820c2dfa0585eea71deb345740c308445d2ff050074e758bfcbdc7505541c8b74e858ea481dc90a901ab973440f30b7c54d58fa8e85801ab074475c0f34058fabac5d552c8430887d9ac1105d7c10f5)))
(br 90
(k 7 11 0x1238700446ac1100222460aab87d5288a5a083a8788cf2b8faa087b5dab230461e3aef21be4125191762a2b4b03c45d8a8cd048c8441067ae7fa199a487d10ddd48c25e28662fd230af5c452435c420975f1d7c2e662ce0c1fe97b97400a4e392b382eb32b06701790beee63886de250149b951)
(br 86
(br 154
(br 96
(k 7 12 0x344ae031fecbcc0b3473c27c8b82c38cfd119033051ff128663a34867a221d2c771c3321c01439fd9a8b80b029798164782c39b21ea225ee068d12f73457cc7fc4a04a021f60352d7a01d134e38160f8be67f23fe17b9281f7791ad28bae83a19066ccba16cbcc9a13e56e0f3c15ccc3d43f0cdb203a2163ea00c874b1d10f760cee888de20bd43fa3ef7f6dd0340dbfbe9a575)
(k 7 11 0x871598e221d41f61601da21f0b3ff03005ab80d3e734df2eaa8ba1755e3d45d03a99d0c8aa07af5864610dc013d9aee80b4f96ee6811dd02d85540f140d6384fb27ce0aa5d606658e41d60eeaae03a99d0167507198d))
(k 7 8 0x8421cd00cb3710caa8eb10db842060cc84bba7006d2638cf5d4c6897250ea1e65603202860b8056ee45b83a060bdc74eb3b9a16da088840d5503b9e334742c211ad5414bdc3585c3ecd2ba7523))
(k 7 9 0x1bba0f75174837531b49720b050215d170bdc175d0fb34875ce85935d48c0f32196c4eb483f886ee86a0d0f750b6d2e4013501b0e1087aa58673ba4886dc069fe6acaa05909181718756024a6700a1e6563682b17210b03c5))))))))
(br 143
(br 165
(br 161
(br 139
(k 7 11 0xd8051f7c92b87c869b381823670f90674d69c193c4411f87de322f3d17003050d4a8570f900c346cd300c346111671f09ee064bc5c41b78e8ae1b2a1bcbc1d572b007190fb82206de27e8fb38a817786de2e378686eef1e30c5c1a3a414bc18c786f3107455040ff486215bba7015e96f0527950f)
(k 8 12 0x1e0440fb4f91518ebb0fb0f950d8089bc7a2e15950bb3334c345402e987c81ad900f91fd831f7112b06f3be64543ee2ce3206f1407dca86e0c870541f2a1b31419832bc9338e8bd0fb7d8ef29c14543641ade77050f00fefc50c8538ab7af415c6540297af40f9014347c6cc42f0f4bb047261c03671700e239534cae3781b38a80d1b06e64b5779324fd9d671f01b9230f044677871860d4f30b83afe2f950f0b))
(br 105
(br 166
(br 97
(k 7 10 0xcd52233f895207c57c270f32ff0a813868e8a913b78f8f3909ba0f1d3ba07997c3c9d534e2ad14fe1fc79c2a120cc391bc739c840173f493f583a23c79c2a121c8037eca0c8037e179f385fe1d628c22ffa70f339c352ff5f2755)
(k 8 12 0x1f03e1ffb7b3808999f12af8156f03ecebf953a4379bdf95812f4e48d9338fdf95213aa69c2f0449d5664045532574092649dd48abe32019b78af3d682a0ae486f7e564fd8ce4fddfb78940335adf3f6139ff8966404270c3d68abe3a07c1d6f2fd940fd5a2cf88a4a046646d27fcbfeaac21363ce926cc9b8e927cbfd7e5ce448abd2c2156f270f311a7f6f12b7e3fb38f95222827ac1bd2a123ea1d559f0b))
(k 8 11 0x1534e1d1942c0f32f85f190583ccf406724be73abb78143f2a0c805092fd17040ccf8320a0ebf9528a821cf7f3e0c82b281eabf177d6a729d54649e644407cc092c22996045f7e0283f3d2644454d381127550d2641f13f0f9c923cde1bcde5408d389f1f50449d5666fc640d03f1957258a97c37987a9024b2f31944e33920c81f211664de06fc742292a6437cf8148c3784994055f87a3ee378955c9c6429fa40199052f0f32b))
(br 119
(k 7 12 0x62b2c740e8880c62ee304be8a1160dde1e604e5f31103ef042725831d3901fde2c080c1f82378cf3222074651ff8327cca27c523bf114184457d9465003252ff27c502a461b0420f25afc383613879932955f1102a10aff4c0abb8887d92a1e61789bc0f950bc61d7c4c8a8d8185e203e4bc57c6225836be0898cc82723bf2b8305)
(br 112
(k 7 11 0xd818ab010a81e19bb0746d5c810784e651974c7c40fee06f4030107e0df9820f888aa504877067c5f07981e2b5e9892ce8271f100383551053c0f32f806ee3a40e649c94176be774b1dc3e1c563a43317159b94eab010781e08284e85816ee0089d0b07dcadfc380f6f195840f30d9b83fb4132d59880fb0dbb80fb951bb56037e310daab090b031f)
(br 98
(br 217
(k 7 10 0x62058c5ffc0167ff4d1fab12e1f66f10742338afcf3f56237e314c41e6190237e39e7cc1c539e0d5c747fc08d582296188f896741f0344a1b2b1342a06032161a0acb952558317696ab4f1105)
(k 8 14 0x320546c755c5f06cc4629883cc32608eab8be0f30ebb9ca74018583ccab311f06c1b1f1babee7870365e256739342a060a39c741d770f89a6f01fa66f9f064874d1fbf055818fe297c03e3a61b0fbc5310798bf2fb03f7ebfa320034f183287170474e401eeebf61605875fd44a3b90f7e3f3a10fce0dc117cbd312504f7f5c9033064fe7110623e2078370405c7f79c9e225e2157a7837e0a83c0b8788bb8ab77088aa4d0a818f82ca992771144f13107984a32729d3d))
(k 7 10 0x1d01f0887a8182807ce6844b8a128c97839c50e53a320880d8a0888e0c740887d7f7a01934825e20a4e047bc720889f3e5f8fce813c19184483738bfc1f6103056501e6195701e60c83cdbdd5c0798bb9c817d7464941904b99110b9f9d3d))))))
(br 160
(br 201
(br 102
(k 7 11 0x218231f79201e61d49316cce53a628bd0c6c212a84424a18746c318050c23763fe01e554325043520320206ab6e03f1cda03ecfcd54442aa188766362258c120a92cc9013d10eceedc401e6937e0d83520aa9b81e6de02063183cc2107af810a0b7c9147397cf7ac5f0c87fe0ffa0b1b780a18c70f2a97e01bb1107)
(br 84
(k 6 11 0x284420fa803cf8fa86ee81f54faa483a1a820342b3e25509a892220098b9a0587a83a0e06022e2073901c7594392181c8d98d086275252f)
(br 72
(k 6 9 0x75ab00e06da18cecda16e16c63a98c1c75140ed583a421c80e3a318f72ecbec5b81ead765db7485d4ab5d8884811bb12c1f53080846ac1d2165)
(k 8 14 0x1a64a1b08853f48138e920940e021f21fc40444bec0ce99ab010a83e46c8d0549f213f884db802bd07c83ee9960e8385e02c045f6298874246c09110f02442410c4bc8d65bb3ad4e0f914e920f929c1f29f20894e92124043e5fc4bec0e838e94b2feaef41280efe0d81e36ac04096981c84010f9dd01a96210124a8d1c40efe03760e86203ba978223100c07df1598e8831d23dd1e78a72121f822cc9222004c286196ec1e227221845d406ef454493f06cc724e08444a02628b4f))))
(br 186
(k 8 12 0x15613e3bba484cc3a08433d3b938aaf409e54ab09f1d25dc21848864e7abe0553f10521a4acc155263c1cb3324c9493f131d66861549cab157927e217eddbde54c749076f019c90de0c92b7baf838be2f9285f6f78f39c73b1e057dbd0cf4b71f896e7a1540c09195546c1449048c60753d426dc0b3d9d0aba92a952558f030aba97fb588aa1eb022a8865f058c63b536e0f3202126ac07984f667f600e02073203f1cd9ab498fbf)
(br 166
(k 8 12 0x16502fb49bf2587e20b01092cba7820049f8cca18092803c27556f49bf25827551d3922acc9b821990d19299a902556ac376aea43f9a49b2abe955084d9e90f6f01071b4615507831430c2ab322abba48c3079838c74959a180f32aecc1c2aa7981e552ff59a1e481aaaa487f66ee5993e4abdd15612b3a90093f14302aa81d4f30bcd9c09092bf261270f3079901074010503cc4782d99f888f5f9184029fac9432351206d98aa92ee9636008b3016f007d8da180cc86d1855454093289c551b4900484318041d956f0f77b7)
(br 151
(k 7 12 0x17e50e3c1fda3d0c94f41b00f6f4a928436f1bbd151dc1e4903cf499178ee1f255a482f430f1b3f0922addcfef04772510c27698f89021574d77561bd0cee1f822743fb39770358a2aaf8134e864a7a1253a7e20054ff04c0b64ddab9d992ac4904879666284c0805b31e97a18b1124e4bc490f771b01)
(k 8 13 0xee3d23c3d7c1020f076f49bf0d23bba83fb5f273d04a1383afc78096917c1aea1d0741a3b893be6be4e36963b9564c86c784e8d05eaa6487a484f663615439092292863397f132964cdb972479bdbdc3c9cf40407af932024b234ab49bf18ef47a2640400a19e8ef7a0c77aee0097d0cfec944b12ddc854301f32b7e06a02867b761ce9625af82807982c0676645f04b3e69603c394fd491e93b1a028636324058089c0b1d999d1327e202fb9918cfec9ffdf3e617dbc21993f14f512bde72ee3a8741b17fbc24afb89383db90427e23d990143b787)))))
(br 180
(br 110
(br 151
(k 6 9 0x10e846c0de079b425cb349c7c3699b764e7583fe6f04d3828d3350de6b9a3681d0e08aa779de864e75829185deb4e9b43d10fa4432ff5525)
(k 8 13 0x8223751045f00dd86c9c5f07abe24dfc783fc93aa8d22e93e6b089659de8b84a050ae3f10fb0845553bf9b78bf8f0de1a494205b3162deec93d013509c02af8d3771f95086ea39055924e7a03e1a671d28792026c88c7faee930e5f9dc06c7846eeea02a840f899b4f765f8555714308a9dd8c353a504349cc364a54871f2ccef6e1be9c3b0ff46a1e7765fb6c78b94805c12dcb30798f93877250de0e1fd9939080e1394b6800db9663f423a9281ff6157a8c959b08c22bc22cc6d6e598f9788326307275503))
(br 102
(br 105
(k 7 11 0x6f9118be8200dd9861fb397c6c27c837a1e62b8f57c61468be7a02079972ce0f71d7c6cd46307cbf8f0d879948be74afcde022f8de02ae37db847985bc3cc7c5f19cfc7f336b08b30f30103cc49671857f1c6c0c00e4afc318f8b3bb01670b3c90102ab3671f5f8798c931cf5d57e055f11)
(k 8 14 0x63367cd4775e8f4015c494fec1f10a4ae66a1928d806411f0d6de9c775e8827a01904fec460147c42ff1cacc946c29b7092720500c53de3fd78e15b6646015fd4231ad98e46c019f98f8fe76eaa104d405872140c84c109f2f71f517f5b3fe6a0bd49205494d67f34834f9183d354392a3d249883e20da194a0dd802bd5b83f1b31b1bcf4009bcfec2310cfec00a1dd9e86f02afc83f29dbd0c0a7e224bb8d849413148c8ddd1f312cc7f61dc7e178afa487f66363250d676e4685eb6629dfcd247c0c431425f054929ca155b31169))
(br 98
(br 95
(k 6 10 0x7a1631ee46c1b1eaf91a3d01124490110cf41e8157e4814e814fc4ee36248df2823e6213f047a27a4888365b80be91f6f3a404554903)
(k 8 11 0x5facc2e59888e40087abe862b8c9831a62274fc450e0adce41f942fe78223571d0aa320097c140d806021a1702257435f751723f568d8d3110180806be3a0e03ea6a4107402310355074620633e3ea6a18a083a37989241d31cc4d40f040187a83a0d98cf8be087acda723acd406ea4a31e3c8fd35d8bf951f10c536e0e4c46c3ef37148701849672cc3444bf5b8063e2e0283ec01aa98a7f5c1df10f49d1b1bc11491f4f30de3e2e6214e8203a90221a03551340e5ccee688dd408df80103070ee29031189f4f39d1b1dc536e1f81f69fb3571d0b))
(k 6 9 0x149b295248442e1f60a46c3e61ad4c341b79a7f8dade2a88ba8113aa496e523a6093c05393ad82411d07))))
(br 125
(br 110
(k 5 7 0x310c431190e400aa98a19288bc13348bc13308ab33918a7c8723155a1)
(k 8 13 0x3c520cba01e28d81608aa91a0fc5d486832110e516ae9e0cc460a83e423a68205d74d4119884462988755d240fd242fd01570300c318d0d25098aea18b25f0b0509981c18e8ebb715687146c1aa488b570761c845ba48ee3e07121541f57a102c571d9d0f4ae1f190043e00821b31fa9030d0908d8a4f17f3e761e93ed33a274fc4bf4f52b81c4fe081f147469188319d2a4463b062fa7801e088e7d438a3643877490f8187ebd318906aab030069f22fb5da4811494f234248fe53e68418dfc08021f03c12ac6a36819565949a96145))
(br 190
(br 110
(br 84
(k 7 9 0xda1839311f0c4eafe166311f53a8d807d4c764b361031fa110c00d750da41907ad286620032ff071905e60e86ea4a03836070efb31f0bfd4e0fba3ea03966c659e2a08599788f8eab3070327)
(k 8 13 0x17cc6c2fb1051776539fc1c9d4834edf05dd1f14e0a0e6f9296620b7dfc33a105d310f3250bfc15ddd39765d9a81c8f97d9d7757dc07c714008c6ee9cbec2ff2fb8bba7e917043c78f58f88fe26a7dd3baa08c24f907c9f25f614872b3ba3307e018f0c47c14f093dc0e5777be0097e41f18f07c4bf23947c63c84438f8e91fddab05c438f97db769c0c17043d1cad94fb0a5666659ee8d8055993e40c5f600bd25253d9ee8f8063a916057d20ab34fba72fb1d467c93efa69f74a5330729ca71d4d47d4a700507096017f927d9d3f494e9282166ff209a78bbb27))
(br 105
(br 102
(k 7 11 0x755c1f02f355b30aa2392560f80a088aaa741b32bd90fc3e1846a3ea414595ab8c81f51b05fc74145ab8ea1539c141d0285f63392458aa0cd3a0d99596673cc88a5875570ab4e132961f1fd75118105601431bc121e62197c158050f0dd4008ad54db925388f5f520824841b0f80f33927ec09a7198f550507c6e8fd388254a9c24842663c04250de64ac611f55b303)
(k 7 13 0xe81c8182b2829c65d67c1d0f5064e20a1202883411d7f0191d8d0066eab40832ff2018dda719376057fe2cfe22c3a82ca054642fb0b8441400face20ad21c41420d38cc593a0a8c8e8194103317d614f3e2eb5ff2e81ba84d498a0583903056507416589743a390509075ff040880a57d69d016b3118100a7275194f))
(k 7 12 0x7c3e25f306c221f7f14e2141650daa51104436bf604517a6655c8f88ea3aa7982203b300d562e3e12088ea1d7f2ec360141ea96223a4143ea0887d806d2751f0901f050fb3487595540046c3e579d21c9d574b09ee3a7774c1b0f87a84805556503c10ae25e0dd9029d1b0049d02a5888752062e1c9d0c89302620c92c5981111f4f)))
(br 195
(br 110
(k 8 13 0x26431ef598f966720f88b209014309d6d1d988aaeafe063be2fae9d50c079ac97d14b97781747fcc4eaaa1f1431ce2928596123de3fc613aa2c9e59e6998d2186cce4037516a7feb936404c55684df37dd5160ba07ca49677c06c217cdf591f12edbb4eeb8208f1f1597507c62c8c14ef039a7ef50d99de0fb2f84201a4d386655a14302ed253e504074fba7050e4ba249483139551762a21b3c527)
(k 7 12 0x465d00a470645e294a2040496229e4f81ea25cff58ecda46a7e745488c3d53e3a8a008441f2628a98a4f118024bc1c7054d487204c422920761c8417eaff821d901ea3a670619ae833cd2ae281848050100c365740422b38fce9887fe71012bb3aea09615839d184a92ac1818ebf80e07cc4d28b05005011747cc674378c49849d5b88c2f307831d65))
(k 6 10 0x117d61106aba3771c6b8208a48daa9175540dfc032e8929e1643c4bb5217edc9f031751a088767e77051425888b249bf038319d3d0440eae29d3a9e551f6507c2aba83e62fe052f)))))))
(br 139
(br 165
(br 161
(br 203
(k 7 10 0x479fd8fe5a61c86444538ce83de053d00561869761167991861b1e0234d9c7c05ec87f6fd30f844619e835bb6f1708c7fd35d86a221a0583afe33770f05e5f32f51fc1201c7e4da4e0f97d385e3f51bc6504164110d4f6f30bcc3ff27e859fa8de13d39d6a7170e44f4259190515)
(br 193
(k 5 6 0x230bdd4570b478d736cbd9c540df82257f8f0f)
(br 103
(k 7 11 0x6f0de1e1f8f01f23dc331c3dc3750581f7250741f7ef5b01fba61f76f1502f1bfd0fd02a1b1f23ece23cbcc670fd324ce3d3249967110143e47dcac4cab80d051de71f24a045a62ab7920fe6e0635e6586c90d8f07fc779ffc78c22a8a9b411d9478da1ff992504a7917ff782272b669844c30d1f6701)
(k 8 13 0x7c0f91e8e50d1f1bc3e2ace1b8d82a0287c9ae6e563fb91e4786a7e841ef1fc14ffc059d010547f0a83e27e808fe1e15eb04a4e7fe061b83e41bae0ce1b6fb03c7dc03de008de3d0d8fb82978020f9326f370bd43e59c338f9de02373bc38627983ec670fb800b38f8cedf7fe0d811170fb3817b387d80ccbff80ab38040c1e0f83ec4aae3a03f43ec571f3850a4bde0da3c1b00bfb82b0f90a8c33d171f705b5))))
(br 171
(br 105
(k 7 11 0x1e81b5cdcbf0113ac21ffa75ae6e3479c07870c051ffc2f055d35c41228240c3d415db0370087dccdfda8c208b79d22640c27d76913e46d785375f03d37378041bc79bc7dc8cbf218a7e92c829780d053a63c676fd7bd0c2370de7e4bcc27c3e27fe07c53e4e5e7060de66749f1bf9f847dc1ffc79323ff6f0dee996f251334e59050119)
(br 189
(k 7 10 0x1beeec94e40257c394b2543001c3013877fe9e20584b9fc3990729687a20969e22228061204aa97612e0d8a224e3e25e8994b264070cd1066647dc94db6b86e06018e9c30d4bc11d40ffd7c9f1983272305)
(k 8 11 0x54461bc3457119be9833a5868deec0a938d801724352c33888cc1f230c14340408d74c1315540b41918fae98169a6f3217f326e4c8685fcc9b8374c419b8c537bbc105737d30ae1b760290cafd219cdc64a586cc928579d0df5c0510c0bd296371a0dc6cbf6f2597e2582e2872378036f5f5e92c160e142fc8d8441f7bd17a3e207caf49422c2014d57a111333a12a1899c9050d4b099259d12d0c03724fc41b99050159)))
(br 186
(br 154
(k 6 10 0x46030652091c1b1411a0a780607ef48d3dcbcc20996ac010300dbda50aa59c8758486883090327d94c519d5c1a0bc43ef7a0ab3846de306338542335014119)
(k 8 11 0x33813c1b38c8ce00929357c4b09abf7e3380be72693c0464242f50569cbe14f064e0a03cd4dedf6259b61eee0280a9ee00e0c4b4f3913a3902a79a20bcc9c160c64242327b93a720aed93a05894249f1289c539382c18c86a150d4be1549d059c3c1e543906d2a3f8fb828cfa23392a2a0105e32a1b9bd9c3c1c3717d2c06b6654371ab3879060a97cfec151f7015512c9ee0197ee96720fb82b2a014fec051f70119093d17eee3b92c6c1bc3ddd9c01e7f66a4a2ba69fccebe129060a6fbd00b8a06a1e0a029cc182a0f079585))
(br 166
(br 105
(k 7 12 0x1567a3797f2a422549c3c0c3331e57010f4c21e559847d9c37878be020bc127a254f4842f0f3308afe20784e025fe3a9de37f0879eb3928374f9ca8be029a179a3e48322994199087c2654c3016d433a0824645fd024fd654042c06c9e543a4dc2419276715)
(k 8 12 0xde424b330dcfec3f868fe6fa6008546c3e7380d014d0d3674b0f856243705e42660a9fd8010a884df4c010a8d87e542402a58671706d2cdc264dd9c4a92b7878ce339063a362b0a254ce1b4b0ce308da59b9563e0f83092e484a738f858688f1fd9289a466e02c7d59e33a65846c056443688de09a90255405059a24d0142f4f0430b04bec5d06a8b821e2e86e135221b455425a5744862597d2a0a7f6186024780664140919d2d0c25b381203a27f24a09a25270503c0233a5e89184b431b3d))
(br 146
(br 122
(k 5 7 0xff80f056f17c2e4a7a2a4ab0606a7c68250f85)
(k 8 13 0x1b39042373a0040946a5dd87a460a31c040f0d0146f76f5e8b8384fe09c8033a264041acf89c3c1c0f06aac7d9ca10044f215f31c9521171ae9e25848682100e0221d95f085dcc10d09c0e0684a345cd43d01b1a219ea58990715c8603a76663404219e8870a5e9c3860e1e0641cab8d1f6725024092fc0abf776364f40f8512c27048507d932bf9f074148c0fb0267c1c23c057abe5e8b8ae00cc868964a87af5dc57096ee729d03b392a68010152c24010952e340da54846f339072a1e5aa54251901070b))
(k 8 11 0x373782bc3862947dc8f377708c852508cc933928081521428da581fa2585fe8d016734c36febe09c5f9a05e2a360388ef694054685976258d8960f17e0bf82a1091a479e8087a1ebe1fd9320fb9e809d21fd9c8d89f76f16987f699428f7359d2c04e281c012fbd253505e2a0f0141182cf9b26f1a40595250f01f7056f153d2f42a1b8f837270f8d0462e150de4e1f0a06d375586ebda523170ae4a528aede462a054dc67ab1f0931))))))
(br 160
(br 122
(br 177
(k 7 11 0x288c2061bc354f3e31e1c0283ddc5de0213c483613f7cab1808b8938221a0a8184a3487018e201f799a162880d3ecbec710fe46d3e48731cc7270331c443c0183bd78e1db68279fd7a949)
(k 7 12 0xdc387a491103c922488df849d3236ec2721f44f40d49f1c03613b83587d11b4b0227ea06444061205c68128d153a603dd4862292ae17806cea7a54242f23fd3e41d3a90c4c8197ed481d9909574573ba658c3d24a90593e346c2e8269c755f32436ef5b09e02978d86fd107bb8bbd8cf404a931c9218e9e08490107e20262318fed5c9407e382a1a3b95d246c4911bd))
(br 178
(k 8 13 0x19295c8109cd41ab08e909d1870aac206362484b350d5249c4b3740c241bd540d0e5e5d803b11aaed3dc3b9a8bb2f3fd1d4d1cd2ecbd3dd8c2f0d0456cf4548370324aa84806351767f79a4a925d41d2da193966bb344b63e2071297ab8081bcfc494951b3106fb315e549c46f43d0f46149670aac23609e544406c9cdc59b7d8890f01b4b786d4509eede1b3959c0d24c4a9225541d0ee9eeef075a5bdc048eb7d9ba63f4b3e685e24b883a360267c54e4f692f31246884868cd091d0b871f)
(br 115
(k 7 13 0x1a3b20d9826b8a344f41d21f446d2c59e881ea190735c5f3262df807c1228eb4b2d5b24b9d04604061204accbc6cc10320e8a1269d8a1d09094bd5c2f009d14f3d91c4322fc50bc34f40446a08c119ace9f65f60f54a489287204441259c1bce01aabd27a06123459cd1668d1cd550316a1949312f1f)
(br 101
(k 7 8 0x9c44044b044055c038064a11013d5e97a1e95d2c2cc1c0183ccc780e2fd1fd8bd5c059c038090e1388df808c7df982274b05fa75271780ab8270f1a44e96178139a048bf048327013d35)
(br 87
(k 7 11 0x1dd7a570bd2ba4a2803ba3e1240413d24c24e3e221dcae022ba5819d31243c9600ab8fa88572ff15d2c248c92d2a4a8072717a497f8c26f4a9e8f818089e8792a339e877510723dcd431b4b0869624bb82fbfdccc78cd4512a5f07272ecaa8d091939e6117f97ab8834517976121dcaf76178785e092fbc112ca22ff1c9380910cbfa45fe51553d0135)
(k 7 10 0x9c457cbb0da580e132060f1e0d6ec221ff83eda20eae598ee5749144090308cc8d808365fed250449451161c2595d240d2487a88613d4a9ae17d83f1d244413a493e4277f1548c113f49aec7490f13e4e2f55031f))))))
(br 180
(br 115
(k 8 14 0xd18734422ae218220a1eacf446c0d2d949146cdbc3aa8cac79b24aacf146efc33b253260846fd251a046fecc07aa8838fea68a64ee928d1441c2fb31b0a2928d0385f66ae6c85177c50c4a2110d1fc02ae81d445cf40408c383a111442e4a023a80a2531046a27f08ce1252f173d18aea06b6a3ee953118a621d0301f6df65acc8fea0a70ad494046ca400d2495291d0713ae059d240609eff26d01d1bd69e6828a2d4c50e018a418daacebd53dc2ac38621729d33444931cd2f1f)
(br 110
(br 87
(k 7 11 0x819b6f65e9892a52008de0574655ec1529054c6ff4009a8951f1240e1a9e8081867010f988953d08ba20aed83bd8626d8c65464868094f48625d254313d63038c30101e54a45c1a80d242a8182a35313d334ba750723c8f3ff0fb80b2a0c87fc9ae101292ff)
(k 8 12 0x187f6463d80c1c149fe8c26a031b0063e09e6933a076f30c7acd101846308047cc47fd9ceb0a155811ff1541f109c1dbcc312a88c7fc4111862174ff9af5c194e4fb45ec2e5b0a417352f43edee3fe0a56c31308fa7f8189e948951b7b04e4607bd063a630818fb7e68a8b3c109c1cc11183e214acf05bcd3fc0718aa135c13148f640d706ec0523038ffa688f7b004a400eb875616d8070c3d151b09caa3e23a803ef271f1746345c17f))
(br 105
(k 8 11 0x629a99c949b82338957b15002cea29e0e60c0f4e57f046093f853a17c44f6038367042f636dec6ccebd15450847b27ea345f81ca9fd87b6f317cf7d611aea7e26f31d1b0de021f0043e062f889ed9c296e80cbd5112af60c8083d3917faf8877a6a05fe6abe2cc5f6de3e468ea5fe02ce4a022f6044a4f467334fd47e544a9b6def63606bb66f7bbd15001b3ef4685ed397c9400d98f72a5f11754d27)
(k 8 12 0xfec8c1f133c8c6c3903dc1f1609c93982bb306ac1f28ace00262b35110c17fa1b8bbc9c11892fe27a36a7a2820c8c49033fb125ba17f9180c6c9ccc36e69544b0f4a704391bc51e6cf2cc83393dc111a2872432cc432ff7177939a9282207c44aaa2308d042fd4f0e4bf25af4d7054534138d8f627ce5a236689e96608a28229d511f670064e511ec4b3d8d8967a46acc08a4a2966a23ece3d830a5afc9667e236086be8a2f939e9a928f607a22960d514352cdbc9dec6c0da1c9c7c547b235660219a4a11273d4d69))))
(br 115
(br 195
(br 173
(k 6 9 0x10c5fbfacf8864a008020627c761c7c6d868138a1d00c220f570ac8287a5703eadb0d09fa923d59b39587ab32c8887a6483ea3d35184cddd155987d1)
(k 8 12 0xe8c40bc3e42208d3ec8812cc525e1f211c504596fc81014bc2906e3ee87999d1a46d82b461cfd423e7dd49d4f9882bb64fa761cbf69b505e3ef6656438cec2770ef3a43918de37e38aac2063ad12d44f892292f3b56fb3113a24c0da80bf332633b6a56276d61c40daacc0da47c29408bc14a7a87c40f3a1d5d20a0fa7e82f053ff3f5014ae029ff84eb6815fc9d091a33a052f5fd950bc3c85ed94f3312889ea533aee14964292c85259eb0257f60469d70145917e8ff9a48cbf3f85d1ff2502978cf279a7a8d21d259db501ea461a514695a84c0852d12fb301))
(br 190
(br 177
(k 7 10 0xad0e33a1c4467438085921e7c0e9fa77026cf44e70061eafe6505511e98fa84b0343f390e2a123a12cac27e76d449771652e1c6500b1e21f5090369004739fed040692290052f3b513cdceee190931)
(k 7 13 0xb808c7dcc4540533a545cf4d103ec219d2b30fa2ae96689a21234853c24a11046a26881e182317829882f9900ca20e0b2460611d121c7808074127432121284b7607032126511551a2962740bc24a074f05701b5c1a85db7765fc386014bc53cccedaacc0766674862661d923d0513d1249599767ba2978237a3c292503ec3a0a1e8e9094b0ba122fb3d1232b))
(k 8 12 0xe24df97e01c7c422022ca5ab8070645e4a0268a59e81e9fc833764a14964445da083958558185f6bb4945328bc7c175251a597f0b20619c3bd6258056505065d4514e594107ab2d485601258bafe0cb147101d060d940ac7c6ec77809299a65314c5cd32818f97aa97e09302560e0ae920207c8ce92564a124045619466fc594b1102ad025f68ace920b9786fb1599f7cab11651f4f)))
(br 110
(br 195
(br 171
(br 102
(k 6 9 0xc67ce81f90305c100a965f2519e66dd0040c24dd95504b3cd1f133c965f07bacc8c2ce9cbeea5397c14b36307)
(k 8 13 0x154464f5678545a93d59e159f58f701d6a3ea0393caac227a8b240a4c7b9429f1f52844a0547b9d2a11f5012fc0ac2d237966022aa489eebf8f71662aa4af988c7d4b36695584c4598557e21c3e42b3eb1ee00664153d0c44315491bc2ab180d98fa99a5facd558744df05e7768a179ee842dd124d10090dd83501c7804cf040fe87d774250fa93e254fb350bbc217983ef86661035507b2fdf8fc8943d2c97991ba8490c5af3f7320cd24d7077b0a6fc2f8661b820a8348c14e90fb8a48f91ff87ddbc0501b3db))
(br 164
(k 6 9 0x1f87148869d07b8ba0ef600f775957b8f06af629770078313f4433af7b65f82bce83de540f7491243ee95297b31)
(br 122
(k 6 9 0x3b5a8bfd16d8da62c64f8dedf12b18a53c18f44631ee2e859bb45750348bb7824f86a035d3648fb6f12b1938c6387bd3aea329d865db17dc06eb6a2080261032755)
(k 8 14 0x188f8c2066f8c3b209010b302ed89c8c00c39fe8212718404d406661847c034b13c43039c2525fe02002eac96bbd80ccc325ec84e94b1741dd247a9eef22181c525fe1490cf7d2026a4a438c4032718d54db13919b60148c238ffdf3744e01f443eaa2c918fe93e05092f31541f13fd1a23fe4fb477c9f0909fa02bf6f1a3be13f40459c7ddfb79fe80207bc383e629eec6008c23ece04ad809dd0db81556b884ccd1344040097a8fa8de4f76f79a1d2966a0bf4040c495e9426301311769ee0d49ec47512c9fa4dddb7b2515))))
(br 96
(k 7 11 0xacd2017a4ba622c955dee07d9884ad2056c63f2048957459ef5d15f50bd0f8ae7cc44d15e88fa83e029582a312f30561c0af0c2ab30fb2cf44528298ae8b9de6318c52f4828fc85e78a3789429a504ae938623352801c318accac0515db)
(k 8 13 0x14a82528577c833f8f89f4105e73e1582ef8384931a3f77c9435cf40c2507c47d41f112a0dd87c53c18bfcba17fa0c7d42ff418184fba74107270992dab8031e0af6cd220938f88bee416f92dd93e6d9a4940d4ac7d46353a0802009bcac0c9c1c7f2cc6f0098958df230ee8a8faa87a1584e02170735c62159385eec2e929a2561f0626a176dddafb8319f50bcc64e8f4a1cbec311701431bbdbdf027cfc9005e9fa53ec01c309f24ac14a5107a2272bb309f25f6552cc5e6b16ddd98a091e199e8f601338f66605dbc2fb6e80958387280bd25f6dd2b1f03c1)))
(k 8 13 0x252693e561933e5627d83aaaa914ba21d2359410ba5652e3811f3e46f74a4f95e4b5d94374ac66069d408e29d0222b02195516656055bc604e29d0e43a3de88cd48321559b3cba461200a465740b5ccc6b99929ae9a07a02222076dec0129150bd4a88b6dee940fb918723200eb95a7856158562f14fb350f29f190f74a3769c560504a91af3fedfe0c848c95985464158117ff5d54440913e5e65601ee368f7b158bb7b4a4d07b5fd2f105e619cf17fc12bb3f06461099cc96b8866a23deccc949a0057fc4182cf8b32f3432b0327))))))
(br 133
(br 160
(br 102
(br 157
(k 5 8 0x2bdb86f1b0f9899a03add048b1a814cd06cd5c41b836936e82622583d350f5101)
(k 8 13 0x1d451ad07ea231710ae0ebb06b9a75178d8a23e020d804b8dbca92c07a89f8623d884434bb735252dc29cab42e3ce01825166b9b83171670976e6b2a07c80e039e822ae2ddb9a849018f83b6e0729dae225fa029a258811b1ce1b37248f9889218e3662df7a08171e70aad7637b1dc0c7c3a58e83026bb1c0c6cfca72ed04cd0979a6bc203fe5e625410d4443108e6c094ea92a84a2c2498842f62a81c1db80e15dbec7e5bb70827601d050c5ba7f8aa125e5e603682033b2ecbe0c218123e2361a888ee17eb96a411264d6eedca906a37babb07cd0115))
(br 110
(k 7 12 0x14040100f8567edc020fadeec5ab9425b80eb7014d22cbb1421f5bbcd1a26aaa022af616edc6e8087eb70c23602aa2a16f045b550b03092363446c043e00adc33808fa68688174cf43bd0db87768d39546c2a808fdc9766ed381fa7cd102361f0bd1fd61b7551531)
(br 98
(k 8 12 0x2e42bd61a49002f6420238fd6210195621015b7217f1dd07b0121bb0041af5a48f6422dcd4a715030fcd2dc0d675c96e6a00411b70bdd0436e3f2e4b7046acd406ec03ea21ac7675c96e62a0c3d26d3809a87e0807ae80f1c0d1d46706a7996c3b8fd6174041a16e6a920042c44335fdc0c571e9c2e46aef6e3d82a06024352284042258a843c5b8aa08a151088a211eb0155fd81315c432821a004d45b80455ec840e9a2b6162b8371b01150355)
(k 6 8 0x1aa4aa9a124c44901b9017d65caa8c7cdc54102c75869ae9241670c403729e00f49675c8a10135c52f47e018bc1))))
(br 180
(br 115
(k 7 14 0x3e03a12060ea89f8ab479193c046b5063e21d450063e46954eba91f1003eba907154418d1cfbfb8f17f78503d621909184c81f7771e4c90919c41f6890d3c7042401e897808120488863f5954772109031dc8a0d9dc3501090ef3e5b2f29b7)
(br 179
(k 8 12 0x6cbc0d979a85e462c44e6a23311320ea2265a2360fed147c390f9a4389383a8b398ac1144229e0ff8ce2207273040e121a846671a9880cbd3469229b26f2f0365e69038cfa946e584838f58cdd90867aded24e4532458aabad3fcc10f88f643d11adc36de5e1183d43689a849891e1f0ee1c7146fad3fc0f86cbf640dcc86b8a03ec7c4739612523153fc27d915a0f5076f3041f10fb48721f10fe584271070951b9)
(br 195
(k 8 14 0x16e1c95c3ecb71fb180191e6a3eac709138065f5e23d85e7fa138bcd41fe389c5e065e8fd463ec3100cfcbcc1fa88d13fd05f9ab3fb1f3167006120f6be2293fd1180c9cbd1fa882fcd5984c4514b27e5021be28bf2a27ece0c51431090bf2d2072735250de620c4d5b68a3ac343447d5ec84c703090c73e044dc11811a97986a0f1cd06a6306266dc7e1b9bc7b3531692647e0e4e102aa6268b6c3529dbcc7343f1841f3f312f32f1507156e2ad8c26f06f3f2179812d22f1f71f31b9)
(k 7 12 0x17a0f8ee308fdbaf4543fb2174cbd0d306155c8f988178f8a9f8c109139725c8fb8fc5e65e07c55a6dc1f19854ce2e4de671f0a5dc07d99da596f76f5a6981f4d2f43e2a62769fe1a8033f189fd82f03b70c4a2ce2f4fec03b700f7a6a688e23e076725062a260848135a28adc1c149f8076e312f4d00c6236c428a0397f424078888a40e4e148c4bedc13949962f31bd1595))))
(br 125
(br 195
(k 7 12 0x4210afc293f0ee99513158e122f01084313f25330312f32f03ea122f12918620893e625e653b5c953c204c5b7db4f374dbbb450c7412486e436e03090633e5dd0812b65f9a2a22c3a293f046030f507d6c042cb71897e11b5d44993b9885ed72901b9)
(k 8 13 0xbe54547a4abd8308aca803528fb1852167e074622a37d82a5e6b9e709fa55ca28320e9184916312f0bd8407c48c241cad9786b182a2dd29dde94ab9058172f4550483031ec8424310b978f6054d431491ec84151eccc0c240a98875140a988162e5f12055720b2f61b708c5703eedd5e22d95c3db76fbcd16cbcc2913d55c2c295e8876f72178b72dcbcd3c5445178596e2fb96123c292303854018f8582909012531e1fb90d01))
(br 115
(br 195
(k 8 13 0xc516c8c1f91881a920714459587a1516f3c045f818a4fc8d650407388536e8111a793e08120d4b0b788d2bac508e0c7c454b08478a3888e0c75145d27b0421a908406678229e01aaafec080d0100fb6907ff3c040f52b4b164590e9f902025b0303d6dfac03a7dd41f18b0af445b2dc7f3e3ae2159a37e2a83fe3a1ea5d230917e5710ca4040107c47657a23b8527e0a76c2ae28ec13a2573e5b2f)
(k 8 11 0x2215e2aca085601106dc2e906ec08808ad66a514018f8b76e01f2573e01ade09782f0387c49110107e338f804a4236e0cadc5e569e08544248840cf40eb39ce154bf4245e063e0cf234f50247c50c41278320f509070243fe430474409073d074408481812223e021180e1161ea46b2822181c32234f3440768b89a25d22c221ebd62a818ba07564aa1ea460443ec4303ba8a7a98b190907c5de085dcf23d12f2b0d))
(br 110
(br 195
(br 171
(k 7 11 0x576d179b760263eccd1ff539c5546f0498437a7b9862c03e4250c551f313acbf210a5576e7c07fd4f7633831163fa092f30ccdb1f9072c2756dc1e08ebdb230503e44204e688c41e090646cd3b3742f366ddd38e25a9c4769e66f307d86a6c8082adec6aba262a854e0eb33834111943163fa004cc1f103aa801cf23d92ec629988c85ae5dd391f61ff18c1d55bc7511954bba70927)
(k 8 12 0x249f804a4017b2ac7fb0f91547c090ff80988249f91e774c99c04a45b3341ce681d7e49e2d8173c05ec1fbb9840ccc004cc1380ddbd80cbb2ef3d4e20a0554c43451602ae0336cb61985be96bee8b63793dd80bd836e0557742336d543e4df09d3fca76fbb31cd0ae7b6fb185b732309f8ae139540c4ff01425ec04a707c89ff7607d3f40fb0c0aa989798a8390541a27eeccf9afc040ac596d5c0909f64a455157bad7185547c236b80d0aeed381bce5c67e4394fd550131b9))
(k 8 12 0xc11187c15528a40fa6819f94a155174a1ee96ef04e713e05a5951ec2aaa1ee94ec8c151555a3b4d5c8f9885dbdaf41f6719c180e1181c671f1ff08c3e07094d03e5372021064f761ba0a8268c594ecf10da25e614e820b077782379ba3ee01934415db74aa3ee13e9caa9ee3fe2a8aa068b0bcc3f2b9dd711f3140858ccf0533dd67efa463389542768e7ae80fb82d29576c8ca701f7d6ea14f0782230520c831ff22c7f42a80a0f64a72ab78aaa70927072b))
(k 7 13 0x5698c0d99818ce35c96ce4a4d512f4479980c6751830240c84a8dc822094d011e46b87aba84611aca09d6191180551d74f00401592185e6ea2c818b27501b88590925e6eb523207a918484591683bf5191d28206d77907e4c62301282235702f3410e283063a1129c252dae07ba3c425e1418240dd400b85042f30943272b))))))
(br 115
(br 171
(br 190
(k 7 11 0x8c3d2fc81d68095707b823f887c10957e102109c103057490a705013dc107a49c13f52f0495734c9f323a404f7842f1741ea87093f523c330404e093d5c0634f04bc2f19f3f6870843d4248e54651770e0f50901ea0757f2bfa3f5e909231fc74a48425dd3b19788b3769ec50e0f51163f25d0fa9bb4fd213827083da70501f55f33879c9e6133a264ec499d36cf8b99d074f4b)
(k 8 13 0x17f761119c40d692e6408efcdc232a1204787ce6192e649510e37d3c325b39e80f95d037e94aa7eb392ad911a0497320e0f44c87dc033a0e039fae18ae2a818cb035a2ee1c08cc838f44cb9cceba33eda4a584b1b40dfc4ea080f028a5d9559429f058c33afeec671f552f9561099870793dc1d9266042ba483ee7a5e0f59c1f246048ce4621814bcfd70c992488a09d905fbb2460266493035a07cac5b20bc566432c08c65f7f2a738937203892861d674b1b))
(br 151
(k 8 12 0x771f03e2570103c770341ede370341f563f121201236570f02f0f2045e2a377e1789ea1f1630fd40519a9e73abfa12196743a0d8487eac6ae032a1dc0f1b00f1b09573f1749faab408ee1e3150c3a07ca81eee1957010cee72fe74bf9f01e123a0ee1d691e06f38c8611cebfa797fb5d39efc0dceed83ddc7d240d8a9862e7485e1f20f3f00b82739e41f101ea126088d76770f84050170cfd40bf47c40c0f230a7c1099dad0946404c31cf5b7fe005e437e7771f3d)
(br 179
(br 186
(k 7 11 0x2c5644c838be6e70903d562bf595f9ad01a12035fd532e73d0cf2e9219cdc656106ac8c80d091e92406cc8651bbf036be635a79e486561e7594b006dfeaf98093b2c9adfd44bb5a3d3ce640abfa9ac8f91bc925c0f01c65ad9c1ba5c3d5621e807976b19e795)
(br 166
(k 7 11 0x54812aa165948a0683c243b9e87ac247878d95901655acfef04d32486167b5ac819436480f3fb1fcbb9e92861ec9e83d090f0ce12619e80ddd05fa126e108df6565ac8c0f03c2430bbaa8ee7a308ce1e759b4d955974904be73386ac8f8ae3d30834056b0641f255ad3f4951d670b31e3d12c95676bc907)
(k 7 10 0x55ac1b490324b6b2b49636b211446324b3d01b4b0cac8321b00f9e9dd970903c961912c3fb773d25ce91b4903696b286ae13b32b240b65ac6c92f573a7a1780a467ea77006b5e98670d1f00a7ea27eb0d8c6d64993d4b0cf3a15414492cce928120500dcf094d231987)))
(br 167
(k 8 11 0x352c1fa3700d231919267e91241abe6e74b091dc2a3b9080d41328bc5f30dc1bce08c37a4252e2c26a2cbc8b0bc67a69184afe82f1f2bbb89f250348c0fd4f8f8c8215f31761bce0681abe606f3afa8b27284c59ce6e035048a4fb28d3413282a422feb04461a13d2970e12a937e77258953b9fd8421539d274cc9075712c0fc93b9e807cadf8494a9e44b0cf4a080955069857cd9c87096b21bce248ab2e61771f03)
(k 7 11 0xee3b952ca5888d6950923eee41b0c77570eeae1f13eae1f89631860a7a0373ada0e8373a460a82ac99e1e8292a07e8be69e2ae0a8f9327b3a0344469ab9ac7a4a359327b8227e82b92b91b9f094b87)))))
(br 165
(k 8 12 0x2642400c5447ccb9a929e88f9033f8c525044bcc541c00c94031f20c456407fe640c0acc8883b3808c8ab06444379509036663f8190622b23141b050460aab2a577e0082a5606a0cccb0c9404e73383f9250d91e2478656ba738259901054ce6281a9f8603e4ce0dc33d15abb3256120824f03dc325e4a02b28621cec871b0ba128446406641fe1cec11438d82a21c064aba1d84809e8467f00246ca004770e12338553c439d86c269864b0e03012f595b)
(br 160
(br 179
(br 105
(k 6 10 0xa844f4ae2bb38c8ae088cd3aab84b1e06ce3ab90149525e785e6320141f6634b4080a5e363285ec61d05efe15195708b9e052541eec6155762ab9193d7b)
(k 8 11 0x2688827b9d8e28376ae3fae42f151b1c47f1f1fc2f151b0362a27862e2fe3d95c3e9a12268191f70bc6c55565460867032515444fc43388e4877250ee4a9ee1ff042a9792e999222ae03ae2fe088c72ac1818089f8c18ffb38f9a6178c706ce548221efe1ee04960bd5555c547b3961c4b079adc8da48552f03c3212049c47b6497f48e42d8aa321206424d53418cbc6c43539947763717f00fb97dd8f631e04c46d7ec5d9f88223ee1ee045e363e25393e55209152daa76306a5eaa4a2a0632a9297a7990e69aecc5c461c39ec3b87863b52f311bb93d))
(k 7 10 0x6482a1f5cb88248abd8f63e2b883e97b0d409155cc3a58d80c7d2de491b7b1fc15054dc2433b082a6e7a1a79c408a8da48f988077b1c47c0d80ec64a0071f5a01d058c17988dc1b380e0aa93ce38ca8f896024bcc449124255c6c54070060187f4c18c6073700e32188eb1f0371097f3f))
(br 180
(k 8 11 0x41aa98c9c0a8d8484ae4c3809151b2f0091533c38096fb1a53fc091781e540c631becec1f707dcbc830483cabd9f9022567c408db1a28924acf839835531938305c53471259509e64a361227f87e0aae4f49236d227f8ec232f49654252545572365e621549c60a6972171c8360cb189ae29e64a122b86c3398ca9725c88c0cb892e4972627a19c0c4206b726236925e14e1d67030701)
(br 110
(br 195
(k 8 11 0xb30e1f77201ef730e07d4ea8af6c6166e4155cbd82892092c8c34b07bb1a1808c62ee4801b907c495d40a048da105ed0eaa4a2ab62a80149004959c63004f45d9540525fc3952406e404ee82563bb10d5454c4c527d2ab54516b8b721152432a4bd849c522dcafc3ec07cae8543d87bad4c57e5fb281f23d90a2b180ab1c482a313d04fd21d5f870c810f701b86154b494317f45de0862467a30446c6765c9ed7e271240e63231f10074127a7052b)
(k 7 10 0x18c1f112dd815631f053bd95828382a3137c9424988f802029583a780e15e18865bc906ab9012e41f71babba7077b2b0507a491f6e8fe4254ad8eecc704711c61c7e00edee0a0ba3fe4b865ce4809726210f0c43310f4e207052b23))
(k 6 7 0x1d01802d285655ec15324640a338182a02e180a618c9e99e1798cc7bd808c6b912c2593ba854740304e5e6b9036bf2997b4b052b))))))))))
(br 174
(br 134
(br 127
(k 7 12 0xf235522ba9e3b8782308e694407ee026b430f314e424d43be289e8e64b58032e9a1784b553149c5d629197980f275492872f1b2e24cb0f0065c272fcd152cc31accbc3c9d47359b66b2cc072d4c2788e48878ffbb88d03ec26a4b52cfbd3c7c8b9d0b)
(br 102
(k 6 10 0x1148d25d248925d2449df32500e8a4087743878b8aa5e6414dac174c878a9fa182a02ea68a106a68b620b82f3214d7c4fc543c0f70942b6f070fa38fa1597b3)
(br 112
(k 7 11 0x78822a5ee51086d20725f69714c3eac3f150110daf3405e682187998ac170b09c119602f9a2a0f6612871c183c5c0f339914c2a7e860fd0c1f301364be536b4588a22cc80f45ef170ba9)
(k 8 11 0x5996600a1e49dccd0061e1201e5d0b091c6ba71c1809430f45a9114457fd044a7de9e2e0247cc660f0bbde651983d3c23f799422a18458301d3c1e17335201799070b12b926b3245c6b77433f044a5e648f521dc8eca089a5164b91c7ce653c2c7c3d422a38642b128fc9703d525515994318a1201d14973585c171109a905c2b08a3a78588a11d4c3ec47db11c440f17b381))))
(br 133
(br 106
(k 6 8 0x40ae48146c4853815c972810b178d82e0f705c3a0e25417524f1ff4ec7d1c1bc9c3537928b86a538109c53c7008a62b173f00277631dd4c2b17b90f)
(k 8 12 0x127522b1bc3c5c0b499963d8fc8de23605ce64ea634770fc4763e499cad805c241c3c1f972a45f60f1f4562203df4172b0993270ac2a1a8785b058d8f6910f0b61ee1eca6de0e254447d1d3f6c0dbb8562e0a93c3d848765515162157b11c36a69e1f7021d812025dc150155390eb220f8e54d3d6c4ff378298d9c8ac1e1583cbdc07a7f91f3454319594e5b0e58c3c24a707cd4e7fa53a0a2c198d91ca70f534f272f))
(br 143
(k 7 10 0x126378787c773f0f508612628644b8085d0c94bc0ef2f735203fa9934b8492e934f0f56505d020edc80481c76e46c1ec07013b8ed4821e64f63b53032e0ba05ad140aa19620dbac98bed62e4ee2a1e3d8650927932220085f993d889b22fb7745491dc7b1bb99727)
(br 140
(k 7 12 0x1520f324945c773f2a6342c1dcd5342fb7876ae1f3b858111f3bd2ad8480085c27b1cd027a5269c8489d534f5b2f09c090b2b4be049d8134a0885adb284e14f2c171a139222be39983a23888beee9a088041c80a79de4d324ee7227ce93a993a770b5b51)
(k 7 13 0x32ee4cb62ad9726591d6c00e591c3785b5c691a4096c6c5b04333911d62533158d6b102558f8583e9d5b47db4f09e8e01d448d6b432701ea16ca1c902b90711c47128b8fc0abad47a9078101c0f9a7cec68589e3f11c7c0041ea6e48519f5a0fb07812755277a7c6e5a28430e49eb62d99a4f430f63205960e2042c4f5b472f)))))
(br 180
(br 134
(br 102
(br 127
(k 6 9 0xb128871952c46d9cd52c444d5330c6094311ca4d4944f17fbd34c912a879e3107ecd4c37334a2c23506a532f2f518dc74e10f8c11f3637bc2f3c54112a62350889fe95297115)
(k 8 12 0x17fbc77632741fef07f920e322c4c515410440f46d2c7f51edbec0734cc958ac08091103509c91884a8b6227c4afea4a8f696149a8c5bec4a83a3412639915170bece7d00799672b1dc38a581ee56ce228b9aa1122af92a48f6318ad9c4b4cb1cd606f85024ca1c527b415f1153f430560e026c41b150440ad3d4ec41b314ac553f466b194cbd784158fc3e2a0b87c469c6ca39aa2b6704445088fe8a63508d88b9aa293f16202296a82a67112c4c5672b1f712248a05d4c441c4d207634ff0227e65f131ca87e991b1581b3))
(br 90
(k 8 12 0xaf5d066280d999a20e9d9d8a160bdc440b450861f6e1385ff41252b6222962988a23de00863ca888fe8792f555e188b62624a2e13322026b14c7b4b114a7322e7e01d4c22b3894014d0223ea76602e0e29b1274bdc1482e0e1f68a170218cbe4e8598851088594c08e3813628258c08ee0b29af8f989a26ad53d4014a9de163e0ad6def0b167de5698a69489153430fb0a6361294c5f4d31395b)
(br 78
(k 8 13 0x53c5811aa18a0e286298a0b544d918d1b405a4e28897b8078d03d44734913b9a48101b58b662db1f6ac2f818723134c88b32f62a354ec68417d6cd46d911426216dac6f09306b66207120d4040b1f511a17a72f91b22ba17e1daa40988015b46c8e3a86ac0ba071c5b03110b60b1704f18d0b3105c8d3f31f102d8a18c6c185b9d219c6693963103660a6342c409281bc94c9fa180b3b178a686b603621201201613221f602629c8ee430a4ee061f315b51)
(br 96
(k 7 9 0x2b4550d98d67e144220fb01066cf0a6872ca1c5310bb9a0907a83f420099b5ad8c5178a81f914c471c318fc8c63ea2b9a0547e4151f50905fcb3101ee86d218b5d082a5309531348ad98112b0ce626915434581)
(k 7 10 0xc4254232002134e1607a967420542dacfc05444bdd420a8899166d09782a01088253120c44b1014302ab13108962021613021740bcd50b68a202b02228244bae8714cd018afc4a6d0978392888906d630cbdcc5510e487066233d8aa11ff1c8a6860212b63ac2a5ee1df31ea5ee2181d746b1bb02058f988ae68a72f81869a72fa054ccb3bc43316991a18d)))))
(br 146
(k 7 11 0x37209c76141333a07b93fe0858d7410928246175e47748a4a786ca4575e46a258ea8e921881e08620e50462c91f91c57438aa9b458bc8d43e5d49d6c5ce088a5b10b82fef21b56cfe065c82a7e6283d238af19c271935b2753)
(br 158
(k 6 7 0x28450aaad825170ec1f30240e0a29022f5134562215a286d170a47c5507cc08a9382b1f0b8115b0bb8855333788eb72202cbc415290b652058547cec6716c111f1555814f)
(br 166
(br 102
(k 8 13 0x3afe26839d77f5b14eba18554da2a04813d6a7c70308abf9aa87eda20c25d604d3e3a1a98560a9781b15848382b110c70131c6d4c56120f8fc57840db4c28530905453c7eb0543f9d88f82a7eaad77120c2f2f50ac1735090ac44611f8ad3d99ae049fccc43e3843c959b68b84398e36867ee2f13ba48b32905519c959838a76318e5402eede1eca40ce499c1c6705eb9236867e3b9ec0af09df4e71b31f7d)
(k 7 13 0x161ea7585c173fb3450b617b30fdf40b87a8a6935bc7092b6176d092840bd988d83891f5274e01fd24c1c48b623d61f4a71a29add3e391a1f11f4351ff6c54c05b42405c684b668b8203b660b004fc0b20c02a60a73c010b935b0901c3d0b01c292485be807a8eeb8751d0b937f55))
(k 8 11 0xba0429c256d029e368fc0f98113ac6095b270b955a113caa4a1dd8c038a7bc64b91fa193be881170a1b906d2b0262aa05d6ca748d089531814f0bd50243b7c82e8127d82f9a6a2abac8ceb3687e1fa75327b317c162b04e3a5db25ae6bd881f96b962ea4f8eb6117042c44114d44184914eb8f8224f1c864e1e554711b48155432715530071d41178532f20a78071f500e3a8203a9938673b816930dcfac38be2b149fe85213a19aa489e2187417820e864076327117d7f)))))
(br 186
(br 102
(k 8 13 0xa603fd6a9070ef14178a5496ef174f07c1f070307629a7c085692278ec563fb7660b96c092041c218e49e12b6a601cce5f191523b1cc181c75f5ac4f839951e98c1cc193a9e12b6a7c61aa37d28e23bcfc4e4993b0349086e24f18c1dfdf65c0a78faab63882f0a529356d943ef5966daa50ad660ee7b3f1391d8adf5240ad84416d0af5ecc7c63a98721d8492f9b4ab6060c8172f501f6723b411d0723b0a1e8b1a531dae07523887fc9a132e2ea199d3b2782a8fc8ff83f27571395b7f93)
(br 90
(k 8 13 0x1ee8f67b66511eab10b0670b6102d1d243fc93106be61f4565ee239fc8f988a01cffd0617521945ee7e66605216d6e305ee451fd47250ff1711c23838586729a3d98a627d144a3302e474553cb23d46282e3e6699f01c3ecff5620020e1f68a161ff020ed34632386d47b3db0cc2a91f6d4d44173591c6b23c18653f33fb98a4a661482f7ef32a3a682ee30f5ac8ea62d4b3ef1f2cca48b9d0b0ff5b11c8631f040fa04542f83d8ed80fb07650b194c71705c754749930bf2e07ce741f3070b7d7f)
(k 8 11 0x2ca232c64830b0ff328056b1830b0917fc412f70733e138a1ff0215c032660a4d440b650123e610c7213060d6127217b9de287fad883e30383e6049960c2c1d1acc216fa32831654901f5b310008e87aeeeb8be63bb89042c0e4dfc07fa38ca5fa659f41ff0628994b30ff8908a0726017aecf587ac99061e83d64c24853eb28b8228572c3fe04086763d83531b54add1e8a6772651328218a60d8ad607c578c67b587aa931cb0ff5b23)))
(br 102
(br 198
(k 8 12 0x18c1cb1f19ac0f8aa38992df18952505664b6d68624892176fb1242f32158e34ba0a0454fc6aa5e84a214d54c69e4b88d83538c6e33f2237bd2ee3154bcfe4556c3fc174550c1d6b043d53f01924019ecfd722b2efa0187e6a8fe93fc540f703e765e0f8170ff074507e6624908a2fb69e07c925e21b15471ab424f019765507e6141458d43fd50ff0e9413f031597b31143520915fc5297d9d6d752a283a0ec299e00e3a945d556badbf8183a0f88e9200818e229f583e40fcdc8729d5355d55b5193)
(br 192
(k 7 12 0x1f40300daa2b66219f42350cb62a1fed61f91ab610c543ff8d2614c55b651125621fe0a967b624d6d45fdd3cb302b668e0fd4f8c04a19f42d8a87fb5a4cb3053668ee310cfa0a87fb5a4dfdcb3007668e29f18fa16c543fdad267e676288510aa19f40056c543fdac00ce4039d07fadf1831f556d464cf44301c5739054bd6cc01d9a381ffc6932b)
(k 7 11 0xd476b61f2a20159ed9a38bed9661b657668e0e4fa8a6b8d485457f0965f5b51934900d9dd478c5e7e3587253a78f78c1cb194e125eb60e4762b3f0e30d9f89c812473b1043f75eb89ead87f87e1a83f410ff9705292148ac7d1ecc3f0d4f72e6b7d15)))
(br 192
(k 8 14 0x59c18cbb305d4e241025b7f975a98eb5bb3152f3290217aa06245e0d65fb56189adb7134216c0c474909224e3359f831cb810528e1e51e2c621d9e421af89eb5ad8a87f893b924d6d440c56e4cfe1fc4a2aa05174208b8122e443ed6c91a1b32ac7f4087c903d6a65e2a0391a46bfcd58076b0f923420664015f0b2073c1fac006742d96aa0874b0b6112c563767b6062b6921d62af202dfc2ff5c6eda9a88d6589c40b23a091722b6058170265b8cd6b7b61dd8e366ab080f98c096d1d2432bc8a69f911c2398e7da09de2398994bd6ace3b1170ff4f)
(k 6 11 0x499267e3aceb259317023add98e50bada054c54bc35beb29020ba06cf6c2dea88e92284479183284fc18e58bd6d022a1fe01ea22a4c9dc88e935b51))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, false), (123, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x30000100000000000000000000000000000000, 0x1249609e48000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3.result

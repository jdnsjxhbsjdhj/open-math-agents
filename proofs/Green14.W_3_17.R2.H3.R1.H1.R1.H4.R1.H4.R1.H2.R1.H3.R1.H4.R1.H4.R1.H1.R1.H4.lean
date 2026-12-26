import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 7 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificates have 40065 leaves before up to 6 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4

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
def choices : Nat := 0xc03118201e2cf808419dc050b43ded0780c2dfc097e3e8141c0584e12e402045e0f27e851eab8093a02af17bbb1f21810069e8e20f3a44cd87003dcc2239c0d18f31836dd40d7689c48fb6b0b82eef71b5110ad0cbadbe1f191f0501d1a2146ce76731c5ade68395b4c0108b0541b6bb4452dd6e354d277631bc889b5c8dc46e13b1f59238678e884c838094827a449e466653232ce28d509d0dc40159a05ecd253307c3969ac9a46c2ba3d7a352c12184671db107a5361954ac9e27a74c6b52eb2862d9451c88cc13c2d87eae4c114be9724af94ea32f140a4923aa0c9cbf33315788e25935206a2a1310cb02d9653eb452abca23c4218140ac5d11d48614e169764359989449a2e2dcfcb14a2ad50a6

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
theorem closed0 : ClosedState 279 (0x22800300000000000000000000000000000000, 0x40008808880088880000000000000000000000) :=
  (br 83
(br 117
(br 112
(br 126
(k 7 12 0x1ac04a181c0401c830f3ab08f0c0d7828b4818085148747a531c627286020b78e42ee0283c6d411f1705528c3e68679443cead0fc22d8b7560191c0781adc3909b871b48054400a89dc9486348dc63010757)
(k 8 13 0x5c1fca89b8572db68ae2bf5a0d045cc1a18081f61cdc06d158783290521c5c947c08c4846115b044340e018450c071f1070e10ab8318708d5d6c1d8255c1c8702a6e0ad1839419b8722f9e6216e2f0e3241d7a18082fca42e2a0431fb0eb2439c988860ff1463401a350c1fe2a1b8af1a6b878341e12bc028a80cc697d414440156c0d0c2fac694cd70e5210404035102a06860f843e1234319f15018717e5))
(br 101
(br 121
(k 6 8 0x6990d140721b180183448c6160060c0c5c02a3f6347206948ea4181912162e3217ed2b20280a3206c081f75178301d0e511a407010b39af)
(br 97
(k 7 12 0x55b81b988668e24310065f939882cbec313f77b15c05a305c2cc482af8928162b08d31271128c0b1900bdf898d1a7c8089882cbeded6c01662a30f505fa3e633be24a1a0642c153110f0643844c56c0a95cc42f505e257c4bf0545e8c95043482a6f0600cdc9c160245c13d512dfa19a317ef65f63337014315e191fbc48afa34f907bbf0f89bac86c059b868231b0907)
(br 94
(k 7 10 0xeaae0162b1fe5910ce43f90c0efa111fc7f390fce0c2ebe8c02d3d0c477183b477baf1fc2fc7c534dc0500481bf31f35ff331f517a3e689144518303cc791d7f4d07c072fcec9dec105144e867f0308d29051100799569fea2fe72015fc7c34bf8363927070b19)
(k 7 12 0x26cc40e938680a4a0702e820d872881a0fe32ea0880175810241a4f475e57016325704d1d198fd8d09b5e0018fd15afa307ee172eb21587c320383e6219370555c45022fe335f0609caf5f14d02da26e13d4dcbfe3ea4184dd100a1f681757d01c3e161119330ff))))
(br 102
(k 7 11 0xce0180a02a7c9ed6c844798c8321896c5798a08090cd81933a880ff5f8c81c1a5440d9c14108380968ee4181f2e0e078bf3706cecd20e10ce41e4e5060a1b8eccc1c640d2c8d200272ca03c197cf181a194fc40f5ffc10597670022bc82031e64a430608b3624b1217ca7c829a40cc9d9425313707210b)
(br 104
(br 121
(k 6 9 0x749d25a05b380b7518d78010573ef2d22bde4360410ecc069a009463cce915e62022a520720a81a180806561fc7cc9f20161f7a79c51fcb415031f17)
(k 8 11 0x510b42d47040a2de8fd985a0045c6e3e2a1b9040f1f0b0ff10e3e830fe3e2a02933430121c7c0c0e4043b0e5115e41d1878f85b385b8b8f8553323cc010b5906e008be4828553327c1b7e07c551e605c042d663d406df8278085acdf98f988f305c8205ccd0c0c040bde8047c10c045c33de882026e169f202e3e012021f17024dc2e8c10620cbe6c42e7cdcb74193c5c941b47c5c2d291b42503f0724c19f37058921))
(k 7 10 0x11e0b7280a4c45794199b40408d28131e61642b60443e5a02c9c0a414644457c7c96c579441854223ecefe01847012d05aa5010cc0c2c08968290115e54310401703430133044b4840300c536202347360896e387f21c7886218fa9d99b387f2014458ec6144008bc18fec62a0f31e5b9)))))
(br 105
(br 121
(br 172
(k 7 9 0xe9450d6a22a689a2a2ef1d3a49bbeb706c2b0d041871b6906c0fd9de8ac5c0bc48d62fe8d97e8118ee089b1b920a621467435a8a28519d778e86f1d2d87205e90f10c036741ef3d3bf6221fbca20f01534158b9a6dc396baf)
(k 7 10 0x770ac1c82dacb5440e4ac77a4510042c010f301ed77a35c3805144e40b0f6b27af182b71dc56d7d26f8563bde0ad543600eaa0216eaaf257d20186cdfcb08a2b820de1f601d9bfcdbbb89f7927c0c0a01ebe2ee2b5506c561f6d66202c3a87ef5b856776baf17))
(br 112
(br 126
(k 7 10 0x10f343845051118e0200e9f09016ff00e025f2ae14ad30e0e5b4af4115f0ec7430100fb39693a4041c1b6dda403848098e06ee368420200d780a2a80e38f8b8a2288020f87721019ffc7bb26c7ea038e855770733fe0e51c7ab034acafdb5dc3e005541fa4393848307df8184f84821bf556d1f0419f092bcbf2155018737)
(k 7 11 0x2ece71c033a4e45c3955ba4dc010027fe4517085827501d34dc1443a2887450154e41c07a50e4a2e09b0701e9083a51092c39b8f8432bc431f54e879d58444e96c86025c86957394187e1))
(br 118
(k 7 13 0x2d05de80a224d82c3483e5e2159008bfa2828bc434f5e4e008d74e07cc60c2b0f978038f98f480580ac802038f8281f59418279bc725211706b8b10df835f1df8086fcfe40f3628858d6bfa0b4e021bf3a41e6c510b050da9a136bd47860c5f8bb836a0a8a6800babb94554058ff40b9da5008480a2d07c2c8564dc00ac803cfecba740701d060f84008697983070b57)
(k 7 14 0x12fb59029098e027855c0b02f8c045445e0fc1358291609d45ad6fc35e26c14110bdf7f03fc60b9284e9b8bed642d0f8344559ac701172b93e690040f7e348f7633a6e164a22afc010442db4110d0548a2b8581bdf8bcd83829081bcd82803829b84fb07570bdfe9))))
(br 101
(br 112
(br 102
(k 7 9 0x1180838c8a33a0728632003727eb3a10544861eb5608c2307012dd0d8c0700cda072f73a82a20e48c041a4e41c109c81a18a93a67a0d3a01ad70682521c8e33e20e60d04160612a749d410187)
(br 151
(k 6 10 0x43ad82d81c38059fd110d10f72439c82d8540d440133e6b47252dc3c1a080280c3804c380846e40c65f6e565c89fb787013943)
(br 88
(k 5 7 0x2b4721a46283250050c2c02e0c3cc59110d706438747)
(k 8 13 0x1be166482c6a888a518f03f507d7f41f8f90b830068fd01e0c2e3464bd86f85b1c59cdb82e50c470b0f3ab022ce68c0721c185dbb18395c808a821c180c39888a10c2fd64efc88c156c39b721c1f4384343a28422ab60a219c90e06d144d1543b931290bd720590c016e383cf0fa879a38022885add5841a69a47b215b00487730e67adc5c808a85c8a8090c1756016b6430e620eaffe3ac1d58415187043ad87b71937))))
(br 118
(br 81
(k 7 11 0xcfcb079077d0dc4102de5bdc3dad8da881e627e8e80a36ee0153f4bc640f31780aae81040bea0a89fdcdd340505e3ab60220a0b770d00b810281605e89ba8a087977027817902cdd4407d8297bfb58366b068bf17fe7de427e856fc16440164e1ea152fb3721)
(br 70
(k 6 9 0x235b2100ad69882232fe0645c0b371fdc475dc56875af3f91d315be16114206fcc777c64dfaf7f51144bea23104167d0757)
(k 8 12 0x44571506c1b1ff7b034938c855f4138ca7e8e8577f0b00405771fc1d4fd1442c1ec84a2b627e8e938c8057f046321518d3f475c4028548c10b149c2a0b07570fe4fd03aa2160e938c89d510841d5e3f6345715c27eabe58d8160598d4411a7e9784605e5ab8484f2d002163738ad8f6ae422b99e02d5f2c6c0b13a6f5a57a88051f88a8469fa5e1181796ae12349c409370dddc372f1fc379d574d0ae0a0f8dd5e18ab8590dff8213703a9a21af0121fba6ce8073121578fd59)))
(k 7 11 0x6f816ce3a0e20a0351e502b8a944233abea145c796e411108bc0b7702229405b4846b052621977e55b003515772842570b15db41b8586ce842e5430814f3191455c110ad5ebc2900a22ee51e5019b7aa382252014a51e632a211e4e015ec0d1e64fd192f677fd3)))
(br 97
(br 112
(br 126
(k 7 12 0x2dc04a0e038e0721c878a080c3ab81547c040183943038480c682d81bb80901018fd5e383e059091cdb8380f48b8016fc445ac092d8650b84a1808090b93f79f5107e2822b713d50e11510d0b63f75bcf85d540dc40fb689f09012e428acadd586201cc51c5cbb87d6fa4311b47c0b282633e33df56c120214b060f5b038737)
(k 7 11 0x161cadb70075a055b07cc9fad0293af6ae0aadc0bd680f915055b1f0b60a3361cdc2e34e1cb60d9a62e3fe089a70f5a21c548e09ee8d879f707cad8283120808315b5121dcb8a28ae16c7c41f207eee2b6577f305007c71b88601c8a3dc51cc7014dc0782b8ad98eaef62dc0428abc68ae51ab2bcae2a11ad9b))
(br 110
(k 7 14 0x3337107103110b07e6028f9862f73601f18f59f9127e81f101eb5e25f9bf27a98bd99805110fb1e6048f808582d0597d88a1dcbf15fd0314aee0216e20a82cb78f5016be2c100617629f2116c5ec9fa66aa088b40308b8803110b0d5b1ec2d05d880b7b09f27ee02ec5ed7e6440d0b616f7463d89f1f0187e8090f8081fbcf84822ee0616e33a1681769f71a509010376b45030b43)
(k 6 8 0x660c4cc123e2d03779510b0334d0053f4b41b8095919808385ab83316c380109045dc2c0896afa8b60f11e65a144dc71010b9de9b9)))
(k 7 12 0x9ddf1fd9c9d6f82d7f67d315c00d4405114106b8f789db90b20a0a21674e6a78bd885b9d069bbecca4c43a736ccccfc46c7b1d475a6cd190e43e5681886520a4e71c1faf031ad0306b4151008028672e22d80139438b80039316722ea31900d088581887433971df1de620d1af7c3381852f28622abc57948a95e3d677fd3b7e5)))))
(br 75
(br 105
(br 116
(k 7 10 0xf87f84e8f87fa680b45158e1df02336436191525ac3c046bfa133e0381f96038161ebf20175e65072fb050546d24a280b1502cb674496521c2743058792908432110d241b49c8c5615e6a9dbd1f0ff2f)
(br 88
(k 7 12 0x3c512f0865e05867791dac8220aa25f602d441105b380a93c63b43c4267842b2108297d80b6724f1c2836d3e089a06e6a1270515445e2159104517f218297d859ad014450b510920a5fc61fe21c3cee0d8d40a0b7120fb1b3b51e5)
(br 165
(k 8 13 0x3ef4560bef4012b6fd00f1e8297a48920503697db3a6929080ac5d54059b168a2163681f2502de8adbf403f9b3a1f52502d8b3816168281e0da16dfa9a0f867171ddb40e173a4a4204fa7c8fd683e070b25004011f591443e109b4042f070549e913d4126b424aa1dc127a3aa689d4d31092ff605b6e3afc86a3bb48211f3b8b97dac85e31e107d59e2185e0edfa419377ee5f11b4929bc1c705b825f131050ff)
(br 172
(k 7 11 0xe16f98ece03d17e8297bc86b05538bd42cda5e56545241080ab167250677f052d037722505e9f60fdc8f2b3046e4c564338fa802d62f05b5f14792908428d07cd40e0f809880fcf70bf496c41527a4df16adc07f37a4921e0abd2ce00bd2d20bf6bdd96361f6201e0a690b87d4677579076ce0ec9d7ff1b3487958ce51cdc7e5)
(br 179
(k 8 13 0xa5e924d81f453d0780f252185001c042c668081c7c9485be01c0456004f35a3c858147d27a49b00b365e07c545bd200b7919a023f3a4a421fe0b43c9587f4f28ce0abd21f61fd9c01fa59c2c93161d2b2ce17a48fa8e901029097d800817a45a06fa42d9c07f978560fa8ff4a4f181f05f49241fe2483fc65809ac6a69e99d03c650ff0046a69e921084491090615ac4e59fa47d49407f89dbd24bc879692be9e5c7)
(k 6 11 0x512d00f516b0b6702f05514902c07b59725e930a002162d210ff362d1dc0e16ce4b894015902842ca15b6867790fb49e9049e9124bcf4ce059087f83b15a886d67e9e5))))))
(br 101
(br 116
(br 132
(k 5 7 0x27eb6a499c4fd1586a3e19c7c1d23bd0ff02a930e1242b670343)
(br 152
(k 6 10 0x99d1101222fe0b82404f0a220b2107f828381f2107f8128a8759c4f9b8c66275019083fc2c09116d)
(br 117
(k 7 11 0x2516143ada2207c382b43238223bca43822070bdf02c051110c05116f9074560390c7d44300da41f1ba35f11ac7c59c42b180b5f31d02c4a82016ce1ac4425b43c014461400634142c1c0d404e41acf848166e1485f19f09034321)
(k 8 11 0x670453e8a088e8111f0ff08c1281d9c1b476f43fd0e3e13b4a1f21cf8080391ee812d68ff8744300dccf81b03e78359f250511210033a8754c1cd295a18090d83a0397e82888db0e044748300ca68d9f3b94321290da018507f8da2340c3c27c32096d0302c04861c4f9098a07db6867493186fe18587cf818c6dd09000a299d24840ff2281fe03c50407da0ef9e1842108583fe3ec6400786daf615670f05116b))))
(br 81
(br 117
(k 6 9 0x1fc32c857c5a433b599e0a2701fefe0022a1fe145ff7f3c5c3eced2f8c0819dd1be195f19f10cbfe6f8657c4be409ea86322e3e2007dfcf5f18137)
(br 118
(k 7 12 0x1c9c1503e1ee4ede210cbecdc039b82207d838360fb7f057700785f1897812d6902816277189a5a6e1da19790f70d9da88dd371ba6e1ba94153407a3fda364d0072fb3721150460a3b4fd2f002924120440cb816d217fe053f49b3e1b0bbc81ee0fb051022302d05445677376b)
(k 7 12 0x28826bc89a06135e4bd25fc6708a92c6011197f677702b7f13f41d9c06de46bbd4fd492f025277d35807050f80edea0306c1bcf6d03dd3e038d9383e227acfa97fc03e797d8bb78800a48152f072fb372185)))
(br 151
(br 118
(k 7 10 0xe83b7a5e5f17c04d47d02fc49ae7cf8817d0fa3e6bba6e1dc449288b583e0fcf808486a08cd443018503dc152fd17c37931a3f8ff7f23fefd8b67f8d10e141f10b3e6221e32089ddba0797c41d032221f9e045fc1e3e27f207a808e787a28eece4adfa1686d6f91dc7c66c1f04e32e5110f3105)
(k 8 12 0x28801db945240140d473794113340281a4a8bf84f86d2f50da5fb3e6a0605f20627cb5cf8487f8d13e8233bfc19ca670f0511052ce0068abea4a3359c2125410111de5338c43e1c152d83a33807beb61092a083a6901bfa8af85e4301f988a287afa8a30c879fd9c0a9ecdd5fb8ce3e219d3ec010ff99d7d7c56c089a88363010542f6fd67256d01202864203f63ea02e580a631207a80a065fa13f48406120ad9f3511118adac4fd2f4985))
(br 67
(br 118
(k 8 12 0x3f918480b6b1dcf8d602c3cec145ffc2f851d0ac3f3c3b18c637ff8ff0ee343b0f9d1b01d075f01e16a23b690bca201c116f90bc7c66c110441c7634110bc1e141bb8a9facf9325129a33c6c37ac697d775ec443c149f6e90a0f05067050f3d80b06fa2883eb68f904fe33e37f47f7407ee8bf414d43e8f80f514103859b81f7f288fe01e350a0f277b0358f885f129eadd37351dc563b80a7e87f01e6e82a21bbb87f771f0b17)
(k 7 13 0xa1751e507421cd022b607045ff7c3f117e80fda6874fc4052fd6f9016fe1b88a02147448a4e8610c7f8fd8d0d2171b859c80a171bc1dfb88208bf81dbe57c41060c162e3e2cebe03b3c045ac3c0e4e5f500b7ff06b3f1277b0f0790b77178380ea6811777b277f6701c5f56f900e0a3e2038161f9e16cbec0587e781ebe22e0ee3a0e00b9ebe2338580bcfcf917e5469a7b0f272185))
(br 60
(k 7 11 0x10e0bdf00e5f6008bee1c0701e8c2c857c35a4807d5b47cd4020bc141c86147b0142f0faf9a81082c280e2f0faf8a80e0567c0eee161fe125fc07c390d7ca43fa48ff72059cb0e3fa1af80e5f50bd244f12489e2239f885e0f131af98380b070f21850422f0715827454ad357d21054bc1a87af8f8fe83004549fa01cdc6d1f0b770ff17)
(k 7 9 0x1d46ce0069a5e6b490dace119a80486142d42828b48ebe93e6073500e3a2a03d04ee070b0ff2141d01c3c3fc0583ef80e9701c8501edfe2adf22d87d57c68d9c1a83d4959e339041f1432fb215f))))))
(br 97
(br 106
(br 116
(k 7 11 0x8dc3380444140d5b4ce22870da662752a18183a1968c0b7243874fcc0043c4148733106037206520d4ce0ffbd066068606b77070e5e00a1c250969d475a4385f98725050025f53688803631ff568258f0958c1e0b0a19c44034309f714f15280dc84607fa0c7c1f4fd00a0e67111d09)
(br 122
(k 8 12 0xb02d9c3e8f9a80aafca8c17251f5c8079f98b23ea6e160081f350384e025207cd4020737053109fa3e0f8ff81104f1e602b372062021f370b0da0203844791f0b404a45f5369b83ea2e0b8e0acdc11050037206a6f50bcf80858dea22e2844becf8f8828fb88020503fd4f99f02c95469d07fa5f69a6e1582a5f50b86f16f50b85cf86e29dbc53f44b8941c7cc0f54d31033a98f9c7993f49a5a0283d46f1294f2bd056f50451f315172f1f33)
(k 8 12 0x40129001095f90022e02e77168c0105c702c9ea01606cedf61a4a404cc11710fd08a02af99e83e070f0f4070f0bc12a6b3b7e9b8020500372050902e0e5f8e13d46e9a479b7d93f4348083df46701405accc05e68058fa7880760c163efa27e97af99e8ce1b4063e9fa0b0f718503f5a0b02805ac814c4dc5686a0b0a0bc707c0bc148c0bf47d316f51f5b4147cd402be82405c4230f86f3a3e8381f7d01330ff)))
(br 114
(br 148
(k 8 13 0x690022e3bb485e9b80b37359f03f9e351709cf2d29f24a1b86f11b06eaa2f5f21a4dd3e4cc74b689c2e791dcddaa024d4351706fd2776901035170db78802009a9b8fac83ee05e2b5e056bc945e9b998f800929381127772d0942a0a6021ee1bd4da024e170a602349fc9bf48c9053691d078bfd9bd49c3fdd28a6590137032022eee16088040b05f52711190d33e2fd01770da220109d505)
(br 134
(k 5 10 0x158af0175e63d5251983909710cc396b00c71397d6908da5090273439151701)
(br 92
(k 7 10 0xb09a671a04a1fe3e1135022168a018030b22e59825f12686b8d228161f13f5c59f2ccc1f2280ae09edc59c955419c9c0a2200cd505110b11422a941435a297dc0c441a40d9cadc4050dd1a8a0cd340ca2b5402bd99e580a849f5c4959c0959cdc1f74483eee23705351f6d)
(k 7 14 0xc7c8ae2388019ab8cf8011f0023ee22e4a0a52fb151eb88151f0b1c46e00c5ea377135000ea8dcd56444b58014f887e242407cbf57c51e2227b41f35f19f507c2f35818f89ab8cf8712b0a7120097c9c47c5c0b039672b71690d468b187a91fe1ff4503d4ce9e21c46a1ea225c51694338f87f807b80c3a3cc27e25c4dd351f5f305256d))))
(k 8 11 0x7b88b60706e0eca1980f4e1e160e811438703c0e0790dac2f5427c819d212c38f887450014114405876d152571144054ccdc6d28b8818da1ba1d043343010148233878f858331f0d4b403cdde43e161ff9a1aa1bf4b8ce80b2fb11416e20b411d57118cbe667330f06f3e17005eae0e59988726ea8221fae33aaa1e4336a8a99c445f504eb8cf80eac39aa16820b88734401a7fb0e0f1c04090dd6b330311d543b9)))
(br 117
(k 7 11 0x3681c380341517109a1571072021f0b67cd02e05f79ed217a30b10e2e191e50f5fca0a82208858cf81c3aaad90e43de806221e2881222fee3be04ada8ab903f0e51cd0020f30df609117f0050ee4331fdc443b8b7c87f710fee23ea058caf881f56b197162e3e39ace6a8cc4fa0822fee21622ee2df21accc045fdc4657c41706b3e19711f1df8f)
(k 8 12 0x2e428e68ff72ce4e89d090570a454eb5878051115a88337900f557206607170a5e92748519d0f20867517f0fcc9a0ec2c008581ef961d8de18761b33c3ea293882a6a883e0fbc80b0f707c16367e60ac7e0c0d8f8d23ea1bc47cac1f0ff4de94901d85ce90c7e61d8e9961d8d83c054d495107c06d247c2c1f470ac19a48f81d37a73402e3f8eaf790ec0ed7cf8022b175102e26b4bc81f3107d3ec0187d69583eaf1d29b7e5)))))
(br 87
(br 163
(br 121
(br 174
(k 7 13 0x7a4a4748569f1c005061c535e570af298f30fe4161d82f16742b7f1ac3b0547c4a50f4c37c2c059373c741c5602c13564839e3a0e13dc1cadf4b3179f48a60b8180333876b13466268bcc7403a960419c38591f50715164bcc3dc59b3294910c0ea899f02c3ef3ebf845982b8b1f102b4e43a6e799807cfafdf5f)
(k 7 11 0xbe4607b94b58a60931ab21491815e35042c1c74272b3b33c2f55980b750c82f163e20082f3f7c004ea1f6d62b21c77bc07dc387d4560955caf3a55f3c74bcce47710d4c14a1958710b02f61c2dc67cbf41b57c730e431142c171c90c2fdcfca0c2c946d34c3349bd1f10fb6b03))
(br 101
(br 43
(k 7 9 0x5f2104e058b87d82f9572f8be673e062482899a4bf857218504107d78038587d99efafbc90a0be67d0266167be7c43c949c4021ee3245c2fabf887d6043ec4833519f5104ee5f33ebe6e00e28a0efaf8430a0ae86874110e8231a0d0ccd070103dc1b3121ebccd570bef39)
(k 7 10 0x13e02d3e62ca31fc92625722cccfc4451fcfe23f11f50f985ea2d9fc67e2c6449124190e90c28e28b0ed8357188ed83016ea623e642216b44133404e41633de4a3b80b02f8d25fc21ce6bc21570179bc602d8ccd8719ef9d))
(br 117
(k 7 11 0x593e403303be16661f880105ef859e6b38ffbe7e346211fc65c40850c5a69885be660229c6f8b8643ecbedc60854e19df330b21c2121d056c1e69b7dfdc47c40cc8401ebe8c1d6041ccf7c2c107bf347fdf71cf)
(k 7 12 0xb1dcdb3a430061693a6388021d250fa0286058383a930a02c0ea49b97d80c6b43a6e923245c06164a02e7c412c9b88212a19cb8f7882084941c1df5e5f79e29c7e23e229d62639ee3590008563e2f3d23ec287b821371fcc58f5a1d25490a7178b1df5f9e013d8bca89ddfc270bf1879cf0ef5e4e3b8b97dac9d24e842622e08493d2004e42117ef57250b2f3))))
(br 179
(br 67
(br 117
(k 7 10 0x252f9095c407ef07364a2ab8f784272a182340dc59dff4c712090e43cd9620dd35b0e2a2ffbe2c40fc597d88931252f90043ec20808666f9fcbec6fad9fec44a06e39a6f91b06449a852c4cf801df0fb10fbe2101ea57cb920610c042c4f9290e1a411048520c6331390143efe1)
(k 8 12 0xb9103f3e0fb7117d45110c0b02e3415a19c879d5816c60397d40301c04571a07db486ca17f5c28cd0b00401bf50f71159a0f80601cddf100c3e6680dfad2c3f7f08711f31c6c5c219b8674862180097ca4401710bc70e8720941c7fa7bc0f87e8e362158165f51f0392b0fc192b68e22b0d1a602860dc7c278879af91ad2c18083c290801870042c750ec755c02e343cc0b6302c1eea587e1144862269e74019980217be0e8f55c1dc2e3417d47c6b46b0b83e1d3e5))
(br 43
(br 121
(br 106
(k 7 10 0x352b417861ac2c03988f891ea1ee3ea5fd9f44584a9f6ae5e656f206b5fb332b0ac46b594457a2e2061eb1c66205f41981a89ad7ec02e25445240a25ad7f44887b944790703a5e65636761588a054c5e4330795f4801e6313660f779291f)
(k 7 11 0x2c0ba716d4e2a02b0643ef9883aed1143b4600bad7f08059e9880b0f31ae1f84104ec72036b15001756b08243009c95abf783cc1abd3ad63f9e819d3ce90e87be4e8ebbe3d57056862bcef0e983a005dde407f4958a72fbaf0e917d9c825791d2b572f3))
(br 97
(k 8 14 0x214826e42bbcac032f41c330d8ef1f10bcddf3e2bfa56923bd54061604a445f6a30b38e92e111e603913312477a4d680e2fa788674a2a7093e2141c24e1030b8900c038480c2c42849e48503494f90164a5e6bf61d29f228818e42dc26a0202485070131d25c20021ef22660a74c05a4a74bdc6def3bc151942aad49096755415166245e6da02058bcc2498e1603de00c283afd8de22141c3dc12360538ba605a74bddde3c82c1d7f42448525554f9112b23fbc8cf8b2e17fd351f)
(k 8 11 0x9064ae3de2887c0c4042c0171efcd0021602aa20cd6c1f0e062b00b8ef80112801af0e857c38087f342fbc07d88f41f6008f403f628a7a005e594bed6402fbd7ed3a571d21f624a925e61fc19a8a0af8055e4cc16fe19c2a49060f28b4c57855f50bcd62890ce4be0487fc433910600d2c3afcff8390100401bf50f721c1f21ce406940b77af03dc01d13bab86b0107c02009f987b81ca18923e03a27731efe1)))
(br 59
(k 8 15 0x1df3a4ff8c41f0e5ac54333f90c331e50f7c14bc80657bcb58ae98513b0a47c1f00f8d7b8768f50f715291f5790523e0d9da283e19819583579018894e8d9db5a4f2866062189fd808f85845008d5240f8e8b47111471a5010b9dd3004011ea486e0e009243307c10d47183251c4361400b88010a33e06e2fe60e212023881858417106d010b9d1c4947fbc841b051008345443de5187c41bbee2be4e83ec4e8f83e6a58abec7d564109a92815d9ceb1c9dafe52f3)
(k 8 12 0x386267c332aaec59c4a043c5bdc7097c96424f28bcdc2def9ee708be435c08f89c312fe22485e602e77855c4ef0d781ea4f295e3d2f30b2af891df5f3bc23eabf6089519f17d540c5f2493fcaf239554e44934dde69afa81692621ff4a4e555c710e535e3e0aa3eb207c5657dc26e6a3be741559f35debe1240c1243da606d62b95f2b880b2f90571995d991277ca0cd1f676f07cbcc5995f2aa8f26b1cb66563bf8489e53b9d1b))))
(br 187
(br 67
(k 7 12 0x35710439b05b880f83c8846e30a4880d2fb0663e73a4371d32101f5f5d308abea08a4f4633218502407bbd82cec024be59316720a47f3c5f51968c09eb9d022561bdfc20a62414bcef8760b570ed0614c7982f84439493aae22f0f7f28121e45f5410d2b020e7f0849180b2f917d40b0de11160de1e53b5f)
(br 51
(k 7 11 0x3be740b34d9c38f7e7af867d8a48291f592cc560b0f97c979816111de0e762fabbcac1248c392b571a29266056bf5cf120f79a6beb5f9e03379497f15fbe77842b919dc79124c40e0cd24af223e9d85e6598f35a9212366f2ae5f6560f84909a926605abbe9d89224abc664e19948072b11abbce181e96e98337782cec2af48fa482f9af2f345e5)
(k 7 11 0xe20520e3e0d5243305fa3e6e33ba65782307330468a357185092526383d40581ba68adea4e90c1acae3de421e47fc308b3a5a3c90f7f4c076d7862a0175e333b0333d451fcf00b19bce183ee2682de516752794778843338efe78e21abe0179f5e024e9d7e797dac8b39d2771c4ee18297945afe52f3)))
(br 67
(br 117
(k 7 11 0xdcbe4091bf0b9455019c2b12a9b81f12f4ff40c35c437037940186b88f9838504ac33725c40c343340dc4247117d485efe1378b04111118e1cf12808484a1062f843e95825038771378904efe2136b6250bd51a0904a42aa2205ea82dee2fd510310e8202034cbd4845aaa225103237135)
(br 121
(k 6 9 0x1a439c78400cd616ea438eab80333144864e9226b8f51f31d6d7125a077ac0b2fb570168f51f327624358690c6b7f8be1d3)
(k 8 12 0x3bc042e44449ab880185a76440185b8801613124a5f23683437a9b49cae0f2200b1d4192b68561a073060286e30a04801098915e442fb16c654345022820e5fcc1687361fb89d53c7a8f9813120183e40d6f5219a92b8f7909be274864241afae98861b4941ebea0444fd2b0d0050c8614412455c417107b887488055c6b068869fa4290a9f66ae27207c030e27404dc1ba187d030d71ad0860207b580139570befe1)))
(br 151
(k 7 13 0x21ce42a1be06d7a600b3fb0d744339b036b49e50bc06a02dea7f63e02d240b006166b3ba6128068f500613124fd45072d3430120c1fa0d21924d61403012ff603494920b6f50340e3d40300b4309014fd006218084c4843011368202dbd5240cd7bc84d3000b58aa0821030def02228a08a2ff9e0ddf5f)
(k 7 12 0x124911f5394e52f31ad663585a4cb922125af94d413a2ba635a4f2c09be1d876a24bb5a489fa48e9a14844befaf998c70a81f99285f7b4c84749fc86156fe9808de47d3b51016f2d7861e5ad1527946787d82fb491de0216b20ecee6bc31e44e0f745e52f3af01257ec94bccbe4336986b0a003d2925e65f5937))))))
(br 163
(br 97
(br 171
(k 7 11 0xa217c0cc647c59fa6b66a92b6851030e2a31a07dc7ef627f73a534d40b7a54405248f305219d502d7e1c710c8d4bea28201603aa04eae93d20046d2f9576a8dc058d4c97d310bcc059f5ffd5d94491d270ff07)
(br 195
(k 7 10 0x370b0bcc92179eae780bd502d24be4d5043272f50304fba378a7e97c86e016fee0637cf4f93317e2022f8efaa72224664e0161fe4a3357790cc4a17cefa97cdd64194e8942f9bb542fc69645f395719e7f081fca09b82197aea9c85f8c38bcefaa5f0371)
(k 7 10 0x38e08724a27a9aa148292d3f179591f113d43a8f8894253f159370525f69d3881bac8f89985e619a49280eea9284a679e9f2fea0dc2c6793ea8bec2fac8869ea1b858b13109ea6e5faa665ca741cac8f8b8872374e8030ee9ea59374f9cfe17b)))
(br 105
(k 7 11 0x3fdd20a0297d81bbf8280dd4524169c15d043fc648dc143f14f34925890d50fb7f70ae920a3133e1449c143fc2fd55fd00a590ff374d0c10ff2747ae1cf7af33fa8b22b8ef8453e091253e097f82afe8d8794f913e9de3e1067af3250fb6b)
(k 7 11 0x3da68439f5f01fe21afcf8be06c9c3fc146417d0c0f2f99f00e360a7e210ed7aa13e16d63b0ef120a1fe4a0d93407fcf8ccf6320c357497f1af54814f8ec4d370ffe39d06b394f5006d65f01f6d61bafbda7c8927517de403d6dfc233b82a0eae1fe0a00a1fea25ca68ee15cfdc9aa3122bc66a20143fd5c6c058180f0b7910faa72d603fc3c205d77c0b0ffaf5f9fcfe1)))
(br 171
(br 105
(br 165
(k 6 13 0x492119c1aca54525fc0090ea803d7fc12f08b82a312213589abfb4e01c046a3126a07c1a71dc9a146fc4513589cf830a23be0b7b849cf21590ff)
(br 221
(k 6 9 0xae1fe11e933ed64a0f46c2c9ec4825894fdc11aa0ff11faa424a08407fa8d7938a407f9788757069c570f4249ee0c486cd532cd525afb21cf)
(k 8 13 0x1571794e42087540380ab878817f80e49acc91b14e53e48a79f6ea7ee0c493982750a7dd27ee0c48496a90e494801571080380ab878821c91ac365fa5384392e13041fe9e7124e084d7ba591d5c212a9d3ccbf421c9295ff002ae08596ff623dac42ca030029b5e1acec360380ab93992521ad5c1187f9797a128890ea8c907c4bf48f01c847cc7f0d63e2ff6039f1445f5e4e09564252fd64948d603835dc432fd5a70842714d78020040ff258927394a55c07f885dc432fd5cf5fd)))
(br 101
(br 43
(k 7 14 0x1ee1ab8aefe199248610b956c497fd300887b8abd6c089087c0b67113b58887bf8371508d3f4bccc039b8042726a0c6a3f8a91ab87f8476b178d62fd1044beadf03c3fddc03b291c07fb4cc4cc87540bf553428918446c3fa385fd38f287b580f24ea90dc86b711c77c575f5354ae08afe9c4beadf07c221fe1e01f7ce5046fd73c407f878cd040ff5f5af0b6473f709f392ea33215f)
(br 67
(k 7 10 0x6fe88ae42770350b2197eaf8678d0ae3f6330f0ff042bee0880d0f4c17bf82fd101c8754332b9ac5e8f88d7f232f07f1127389ba6ea21fe3e219c43aa0bf47ccaf5f70b59401f622665a134443cc4d508d5e0c3fc9403fc2dac0ff370feee2101f666710bf43121270ff042d603cb4feefaa07d871832fd5f110d)
(k 7 11 0x7f964dd34894f85f21f60be53e41f60cc9cbfe45ac0fb44879671df545703eccc3fdac5787faf9280cc9c1f2217ebb8ddac344f9baf6420440e5fabe244bfc2fe8397ea246c17a681fe5b038661f549211f10be0eabfbaa7119908880ff5f01c84dc34570bc2fd502d71890ff4d05fae227ccbee5a33d52100157210e25aaf0ff5f251f3)))
(br 97
(br 43
(k 6 11 0x34c0e1f1a66e17d8955c2c01cdcae1fe1496c11332bf4a488e0644474d311cfdc0c650781f19f17ed880e9a2575007a9c446c0fb85c6af80634e357e201116b01ddcc4872fd5)
(br 59
(k 6 9 0x61baa418018886e8816510fb90442fa88938bc7103d303d5da324b418f487494fdc009126b6382331c402078f49)
(k 8 11 0xc95880e1f106a221baa26ec44a0d5065a330ff104138083eaab90633066b109cbed6c374c0661fe0084e63aaae0e1225fe4797e87fa2fd9fb14905faa1db360099e9ad85ad50711e33cb0bf4d36ac78cec5247c417e85fab6d60ff774a22fc56ddc0e6e03145b9d106a19c6e9ad83301d6f2c6a97f9aa5fb6292221a4181601c2d9506be02c6402cbf41c07540ccc49c01710030e2917ea912c9e949251f3)))
(k 5 7 0xc8714db90e9cf1b03a529a9211a443a1187fab80d6707cc6b0ddf8f))))
(br 187
(br 51
(k 7 10 0x1dab82bafc9dce8492b958697c15a4849b19d8f3940729a5aafe57f503fca135ac3eebcc3572d4ed65f25e60ae470e6bc8c560675ef217c9cb5cf80bccbe49dac2f9408526b1da32f65fa773a058443c8a41cecdd0e5bdc5e97ba7d83ca4845bdcffc297f0b9799f5272b0de1)
(k 7 11 0xbcf053a5c8cc426a97985e78205f3224638b5cecf818b13ca5e78205f3ca5e73a761798427911245aa712b0bccec345f00dd5212fab8220b0357c0d48c0b6b9f0de33e3e3b02f52f2b1d8687ff08f608de49d3f8fcf872ad8bcac348f0bc2b0de13bd319))
(br 195
(br 67
(br 110
(k 7 11 0x9d0fd8f0346f12f900cae07cccd3e2008ff82c9c0197eac88030bef75541a819225b1fbb687eeab3a43033c3478186b8908378a19fc7c40b00d7c345b0d61a2b8f8d687f6b0b0061abf1a17d0c578f8b3dfd3bda1c5aca23f8ff81a6b0b15f61a4319dfd7e0c1ae75b43b02cdd0c01bfb8dc796b7f17c276b0d33e1)
(k 7 12 0x3b88406b8af8251982b2f0be439716bd5210763a035832571215f57087216b03f9cb585bb857ed13f5ffc16bb9460c3ff883065a9e6089063fe27e8447c6b41ba886eee163c87c770f858d61f110761da343ccc6dee7f713cdd6cf36b4fd330ff028b8819a99e2537022563950d0e37cfe4c98d11030d5fe1))
(k 7 9 0xe3be4483ed25ae3c07dca6a609bc48d507f9284a1f657f2b597983886efaf8179eab58dc016a8c1df72f9bac81dd31dee4230167f70377d5911ab222440cd637dd34daa9fa662f802d574a486a1a8f890c030d306774c0d02cdc3f70f510c1aca104dc4607c4d405bd4105ac44025103b97121))
(k 7 9 0x1ac3484715f06e3d8561baa4201a4a42beae0ec08b7b869490ed61a8fa6e068edac3fc291b9c644bd9a808ba8bc42061abfc20d5c43e389b86e0d53bc31e3c60526a3e35a440ce1377b3947f4ef09d82f2f82b5717b5f080391066068f71210dd3))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 279 (0xa0008300400000000000000000000000000000, 0x2042002012090010000000000000000000000000) :=
  (br 117
(br 103
(br 91
(k 6 9 0xa93c3691cd89f9e0741300988ff4545f7329ce94116aa0ae69e0e37c8530fd1969e8c4f750f)
(br 171
(br 59
(k 6 8 0xdd890cb1ea3bf702e1e08e321e64573cf0ca32c5cba3cea1a1cc530dbf8e880e113fb0de1e05e248bc973a5db)
(br 75
(k 6 9 0x459bec0fb2a8c9cf2aefe8bb7422eff3dc1fd17b104519f68fa130541cff177e4480444f44fe1e716aa198150f38bcf73)
(k 7 12 0x32cb459d8df82d9bdb6f05a0f3657504d90aae58211fe2d556265739703ec39b7484218b553300fd03f42ba2ea9719ee8c91fd82a0fa575324cc5cb122ccdcf3c156c4116fb2ff264db7d36c0c5c030417d6de48347515f2fa44818462c7535556f70ab1607eaaa1ff0308c497fe583f9991945a9b1620e10b173607db03b8b0f3d1477d07eb124d8fd4551ff20c58188b0fd117319)))
(br 179
(br 92
(k 6 9 0x23bad18229fa9060c6f1505f6de217be307f03dff0d9aea5019fa9aea541a708e261f44c6c1f09c5ea7fb1fc7fc4f12f7033f50d47f03414f)
(k 7 12 0xc0f8e85599308551cd70191b4e079ab78e6d04550a82a64bf8845153fbcf192fe2e307c69c151b02a8a7ee2388e06d74107c734da3879e8898c201e206c23989a2829a51086c18426079a0f8aa09982f5530553c730a9fd81501a50f37f006321d3986a19eb9fd8ea3338ceb328cb38743181875a701e716328ee74a378060315ff1f3c94099806476f199bdb))
(br 187
(k 7 11 0x14dd8552f726eedec411501e07ee8886ecdedde821552c9b7bafa6e165bc2426c7cc7596ee8ca01c056437ddbf6f350aa6a00844fa004aa5a6dcd9a8f98225fe009120847cd128e2c66dedf41fc842626e22e632056f48507be82707d8b74d41f3085cc0a8084d659e129e065db2f705bb776fa03c440b4476ef41bdfdcdd0fddb7d3728ce68f0da7)
(k 6 11 0xaa822ff1f47d8100f0a03557301efab2001ed1fe802df62b26a4d93762136bee7f2cc3ec43fd8bac7ccbfc26d7dcfe3d87d8ac93645879b98480fd0f5e8aa2a87be81502a3e030feb35dd)))))
(br 111
(br 97
(k 7 12 0xca32bfc8c8680d1f90045dec171fb83f7504411c5c7cc8b239fa87ecaff2321a0dee1a7e01d540d151f91a62d8cdf8150309c69662f501177b7300a8ba78fc7ef020f98df67e1a00483071f9009071ac19f85bdd4f7b3d0f60184c1301ad8c8b814b300807095fb1f9b1)
(br 95
(k 7 12 0x8104d03650d9f0ca1a08ecb13b60a205f4bd7589c815503171ec319fe87a07df6b25034a1e9ee6c34fc318184c40834fc064e40be80d110144c468ff4340b5ea238380519034fc7cd4c4084a7c3fd1f902d886e098fc131f90929c14099f91a3f20071adf6cf050d1504c062f501319bf04e34341381ed83f514c544c5ea07cdf43f503db8904f550302b363fb1381178b)
(k 7 13 0x29c069e8fc94e346c5362c1194e7fa0ed28694f9e20cf54ef67e07e128e1ae292c35e5c9a624e4b8f408d342397270073514cc8351d23c5259f99fd8321ee2d8329a3d0270d6d82cbe8ab83f229c321ab14d14f3e05970073d01dbec6ba68f44d6fb3f30d3f2d)))
(br 102
(br 97
(k 7 10 0xbb2e0cc34f6e61580e7b7d38c0a43e66574d4188981fb97e904041c008fc918a9281a8f174650bb16ff21a6f470b62ef61e827995d013cf95806e294cc87c929a8c846830e8008fc87ee38462a04ade04e14b6f7067a064196fb0d0b3070d7b733f)
(br 64
(k 7 10 0xd70cc4a8f2e0243f3051f353b8ca70edfdc1041e0e7e5c1da380f3650e9a81bae327a1da8c031b305076f250d701a704e6abb2e0627f1054d0310f312a683e4d48bd7198f09a0286ebb17661346411b18230d4d8b06c128f4641529c5aedfd800e1e713171e09a3392155745dc98b0d7f17d73)
(k 8 12 0x1ae0a4db3d1936c833d9735264bd0464e631f62f700e4e3a038963f647bb3f09c1900b084e1f4640cc78f42907ed041e7e6b8b321b48c07ecb4dabee7f294b0353b026d9b79282c787d833d0f45a0f0464e627e0e09412a6cb89a26894d5ae331e015bf56feb29c40aecb86dc4948137d0719833d013837d0ab9afc9fd8474f91ebb2e148db3d47268256d9e84a40aec79a8db9fd7190f7)))
(br 104
(br 95
(br 97
(k 5 7 0x668e0945c0c7ee3a8035b2519868ea252053ea676200e3f24a337b)
(br 49
(k 8 12 0xfe4dc2608b7a2712014bd46bf8e88c60fc188f054d3fb23c172f540a7d98811140dc97f1d123c0419f57f1177bc904a8f17814f03441610349c2501f8d151f9bd3fd0305b5d007c90d478285b190a6b6bafe3a219856135b03502c67f603cc5d1e31a3e053df40078a2ef6148064e1483ecd120c953c664128c86ebafa1a024bf3717a97eded1f1223c1402854064e0fcde8ab321a7fa0c22e063781a5)
(k 6 9 0x10427fa0b0af4051327f90dc94d00285dfe63e240b44a9a1b922d81fa547817d034bfe47c48d113c69437245b0f43e458bf8b14125478103)))
(br 67
(br 93
(k 7 9 0xd716c0d8435019382b6101c9c1eb0936d71140c4dfe43c40529f65b03611fc1e600dff1c9dbf436cd58e4e131f0768e0ec7c26fa6d81f23c0929a809c48beb807e435bd5844e035bd44e0bdd1cac050b8f9f9845471303bd)
(k 7 11 0xb5f43db381b5c072d9fc0bbd8135b477d0b12d4704f627b9b350f66604a2e0c47cc34fdc568f93fec4698bbdcd80bd884dfd1c0c8409a387e41fd100f33f70d2502b0f93d8fa81f0f90031f5ff7b04c3f35ff47d3023898f9a78856074c88ac37e21584263f607e41f9ed3fd08a7ee1fbaff94bdb1281bd83db3d))
(k 7 11 0xfcf256c0308b63471e3b5b6813d020d7407da79e7dea2d1c78af58b74d40573ecfde0459d885fa3e60a1ec7b8b8d038fc8271f03eb160611e6a3e03898a835b101e3e0d74849458c090202e8a07460d41f90f31f3f822bf9f9818457f02a8a3f2621f9adc5c781fc0c7c543351a3817331055e4af60d4c40f95b8f214f)))
(br 110
(br 95
(k 8 14 0xc133914812ad888f053fb88b3e7a3d813bd11ab6fb121fea04ab6200813477d052a38fd63e240c5c23e081e64523e88898fdb3d190125297ecf61aba0067fa1a4f115ec7e44fa0b6c097f0127fa3f20fc8ff502ab62013371f5d23411a2898fc8a8018c8689b03db1671a098ff31afe21f44dfddec00d1e341327826114fd5fe635fc45281bfb93fa152f504e3c1169409af4643e73607b71281178b16c4f5d062b7361a3c65db13321)
(br 79
(k 6 9 0x2039f190448e0bb60369cb4278f405b11f30172c1f303f022a97ad8ae908050272317fcfe58c8051900d3807eed54d413d75d8f)
(k 8 14 0x6670d5bc3f8c49c553b01f9478d2cc040e2c7398c0c31ed9e822d7738f4b40186a031f19f313622195fcc0c14818ba6b5ea0b66b620b43f3961a3e31616c7cc1947cc34fdcde3d87e8ca2d9fb9ef2cc48401830d54340c4426f440c4c6fd4b470b40f444b5bf413bd03e4623a52188b41330f3d1c1b46a788fe02c68d4740306c4ef48c13f61fa7f717db06c9b018bbf87e47e3c643d817a8b82575bc843fc7d83e569f98181f2235b0d47f099488fb7f1f318f4f)))
(br 113
(k 7 13 0x35c0de034b4e2e008e493cc7cdc73fe7f53d198280b9ac083612829362f120b8451f99fde182e7d05d566e2c74875cfd99d1df40503088f9b5ccc0f932845ed1037b1e4c83c19e8c825050fc80363295169c02cc8379cd8cb4a8efa214c74a08e7f23e68913fc3fe27fa08de2e6c0c097243d8905111973)
(br 97
(k 8 11 0x2a7e2f63f20054f933b10660197a8bbdf180f5f307a803d9d886a8920cb766de17e85fa03cfa80fbade3e60a58966f60d1f92501d257306f1d253d0d499a516c18e8cff8b66a8e06ec47a25239b190d4731b1468e2e28c5ca30900f25090d8b60f03c945cbd435dd7b305bd3c128481907eb9860c18c9e81fa16cea3ea7a13fdd432e6df61a0fc8350f6fb08f160fd0ab98075b0bef043527879e9ba068fc92bd8056f91be4f40101831ed0903e6b61d05256f3f)
(k 5 7 0x40928830e92b7813af730269e00d3c3c0f03c46942f5144c8c00d2802134f073f))))))))
(br 122
(br 103
(br 99
(k 7 11 0x3e188193ee1f12d0de120a45c6405663360f130bee7f2312d113f30b41fc3042eb550c51f6f1735009b14f707c5c50908ccedeb55030a36f70b8ceb87c94e3d06adee1b29c646f731d7427acfc0e8b40e989f88d831331bdfac13033311f2707c022447f3d6465a37da04426a60f0915)
(br 92
(k 6 8 0x8a7881224888980895d686e11311f015371307e4e56ae194fc195d44454b426dec9c0766fa2fa3e62cc8189bbdb5c4515131d)
(br 113
(k 6 9 0x15ba600663433607c8ba600d2c3ece06f8d421895a3103199b332b8522329dec0dd39ab5c74196944dd0c581b5c65064cc65a1112d)
(k 8 12 0x4e460300ccd2c6b958649391a58e827235700f10f32b9f8462a07982a8a3a065270df6847ce661ce1e79a573f35c23151dcf07a2a56cd883cd109c60448407cc457c464c66ccc119eab8eb230fb5c0aa98ea27230fbe8ee88982609e2911881a987a52961f9d4423d1f07e1514eb49b022a62a62261540c1081989143f294b0420602663363d110c4540df59f8f998ca3f083291fb3d571d6c61f9983e2a0454c4b029e1d8832c3211ff1129652d49))))
(br 113
(br 99
(k 7 10 0xcfa601c1033312d08f4c6400899de600c647c4b4338f8de5a3e6225787c0caa968192d19f4c02060257e0212a7b84aaa0c8b9a8960cf4c2d01290048f5c3e40a6021e33ee1d03ec62f4350f74d8c96988336700cc60bc8986d73119d347)
(k 7 11 0xfe80ab4a8e06ce5714a52a38447cc910beb968c94e1fd124ae2d193d0cc41998451169e0d6c1e92062f68307bafc80104b4e766ad73f31067a3b00e8abcb8034701eefaae5282532d2a6e2ce739e8ce76f0cb4a328e024dc032ca9eb7eb4a618966c0caa94c2a8cbf883e43d4f53f3112da1))
(br 111
(br 166
(k 6 11 0x547cc405cbd6c407cc47f363024bd0df87f22701b681f00c211f2f5b10c6bf0f5623e23f02922cc7c29031f939cab2704815470313)
(br 110
(k 6 8 0x350222cb8b66e8f524b41f046971a8138c9e6a2c47cd9604ec45c648407c0c3d4975385cd4171993)
(k 8 13 0x8103dec8400cc6064c01a584c5411a58650301e06560564d2ead8c0987a914106ea5b46828243d458c99ba0367e9e5c57125becf67e3d9063e6171ef7484d40f39c0d588faa4a29ff8030f026294540e041256c4c1511c840efc3d4498f9926971fd385c5bdd35ab3d0f40197ad8a8493006221e50df8c9320bd6c4bfc1ea48221e7fe8a0425eb6211868031186d59a82ff3704411ab03812d)))
(br 99
(br 110
(k 7 10 0x32460c40c18819229f550923023e3e6221aede18cbd53233b1290d4176f05d4e01a66c6047c3e41f0192d1fb3f103e3f6c603467341a8f95419c30b2de23d7314d1bc62b7afc80307dbcc4c60225b393e52819633600dbeccc6f2c734a7912d1947)
(k 7 11 0x4c3f30a98a9807cd885a4ff0fd81ad787c98b79283f6f069e94801810f4de7e151f1341398808d16f09474f40108109069fccc81201135d570fc01a78acc3e1341aa121bf28c0321810f507a365d6784d21b1350273ff3d0461187d868d75f32fbd89683f2171b19cd))
(k 7 11 0x1f8cc6c418832fd035b04d1d742503cbe600e0542da9e079897dcb4006326626044fe65a3f205aaa461488902260fa6a00cfde05547d6f4c588c47c034b0036518a985d0c81a34045740cd4a4418fc6c3dd31f5b13252328b1290fc58180cb294801290313c0cc7cf3c4647c440f81834de7e5a9206c4eab2b238560089a99062496df4013f16c926a5207c89c5a012357)))))
(br 137
(br 103
(br 162
(k 8 13 0x3ac4411c2be8fb82cd8b785ff46120a622151f701d428880e8c3413dbc0788d1a7c8079b8b09a1bf015bd1f704252030d0740aa789190b7a0a81c88152980f27291f74fdd050999fe866f59febfe83fa01bfecdc882414853311ddeee8fb9f8223f300a88a9de988670a066224e1ec28192117e8332155030d0068e1d02a0ad7e87c85fe330b220de1ee23dfbe83fd4703095d03cc07983a0cd3079a3be842c483cc1cd10ff8476897b879a98a8bd2f703cbb00af40f4f17f14f03e6c0f210317)
(k 8 14 0x1880abe8396a148c16a14a4328397e7f257051a786c2f4a860b83c28087ec52b0904727f9fcaee143e8ff95820a3aee142fd0fd04fe664ec27cc899357b0a89222056440a98994040fb9fcc87e56ae19414cc4550c04460bf4fe64218088c44b401f4a0735991b615facfa1f26a07a7e61e223f2b0417dd16d918e938855511c442a91a22ba1a0137f4217db02755990ba7fb26e7f47e8e13c4bdc910f12d110f03))
(br 111
(br 166
(k 6 10 0x1f9015a1bf0a47e44c7dc6a0380c2114c810315131700ac5a8e86fc2e121e884130fc2a2122c42e6bf6f62fdcbff1201f67fa894d8b51d088b73db05)
(br 110
(k 4 5 0x211693e068fc888182129114e6210313)
(k 8 14 0x813f014654c3f0ca18060163502262a03c0c263f707e5ec8407eae12560a80eae4601d5c43730a89836e2fadcc420847ea562ed504d0c03898ad5b182b8430a0b322309cac408fc80341c85541408e5b4f162a1604845c409fa8c244c07818060743c8e2602836fc368ac0e043d43f05c84d4084150f1d2702a2e260f5602881093f07dd107a30fb3d08527230350d2309ff02149a8bfc0c441341c1442828dd35273ff2846d3f506a1e073d21d58db052ff992d)))
(br 113
(br 95
(k 6 9 0x3b1b22414a10fc8160ade068ec0d0ee7e843f21120199039682c58160182687a64781f99482444fec01624058b6521cd82a82cc8362243a52d19)
(k 7 11 0x56f1220a044111fe9f98998508d2968f99ec6451827019ac0834e6c4c5c23e9932bd21aff803d316d182c48cc7806098ce3c1305a480034fa276561f90167f60aaf2e20419cac5e8cec6f004fcd5c13cc16240111c0911a510e6c21a382c09113f3a308f4a028037f011d9f988736de0874e21c280b334a10e1443999b8b2da1))
(br 97
(br 110
(k 4 6 0x4c99a500fcad8188802031329)
(br 114
(k 7 10 0x582cc8160f1135f30dd37624144e0c990948c032ff2d06a0d4bf40c06aa8f4166405d082e7a234142e9e2756118d846070180302a5eafee9f1171301f909cfabd89ea0a97e82507b36f0b31507a10501)
(k 7 11 0x3c4c2c272d0ac6c02c9caca10061a322088ebf0f502c66341707135d01499007ae9a8e82cac07012701c234ffd6cf417010223a075d4631e0229fea60714adae89a481ec313f1b27230464e021a8039aae868020048c01072d0599046360b80958a117174638a3ead8075d156620701271357)))
(br 102
(k 6 9 0x2c5608cffc069184c09be80a7d4d0040a2a0ebf27f600a0209c8e6457660048c5d0083806c5aedfd81e97b82975fc5f7440a8045d8b054fc4c012e81b2ebecb82d153f071f7)
(k 7 12 0x46de2e8bade9fe07e3f775812645d130d01311058cc782b0926414990880b3b1fc24acfcc0988e887d079b6f490674219bd87ea33269325a0a98d762c0d026ba3b7500b131e012ba5e9d9584c46ba8f9a982ba504df50c44c78341301c09e8ce6829030d1033d990207440d1c527a151304e021343d3))))))
(br 102
(br 162
(br 97
(k 8 13 0x549533f21f22eb081eaa85daf1092ddd9f8549187a0e4e08e1453091a3c6311183a0e4f1203dd8a88309466fd0213838da32c88c44e0942d48475601c6254aa88f14238501c9c6c090240919bf026a409075d0245ee530b2122707017d0f4ba14ef45dc53102ee0b2838006fd941f8c03ae804c49c5508dbf50aea98dea134473479fb0b2025d1c67a3e6268e67aa1af1bf07090b)
(br 185
(k 7 12 0x1fb3f09b1a519e9023dab09c047f40fdad853039d81187cb1a5c26989fc48a8975314cbe75fa25d4c465f32f703f6c63f0ee5c1c2c0d974650201104465ee014ec1501077d730647f9728450d19fb848ba8f268530b0075e8cc43eb683f5f7bb5b930f43d1db74fc0cc7fdbd62a2151c474111c1c27237d0314753076274ff0ef448c6e939bfc468529d7a9)
(br 64
(k 7 10 0x763226804e34b9e8fe811b1a5cdf125d906312f70555d8b11eba32fe20c801075dbfb7d730129a01d093d6f1511e03ae6a88c04be82ec511938385c98419ff87adeeb150157597aa985d2723d70ec3df68d84e85192ec832f73fb02a3d5d037650ecf5ec2a377f60f51c6f150f77da9)
(k 7 11 0x2a0e29b75ae398587e473549b92eaf2f7311cc33a92a75c2449c132603b985bf86ba08780b2f723148fa0f0605309150075e4c0a58e4c371483836032e04893091da3893094d24426c984858ba015feb8c8768510afa8e428275ceb15a9033b61fd07abb52268b6bee0de18dbd34242c5fb6eb86e097d31935f90f7))))
(br 182
(br 97
(k 7 12 0x5a522f714a6315544e139a94b080ca27c9e937141cffc140827fe0b8a53321390a13a14f4ffc3749ca6ac851b87f3034c4a49c6cac932155242969ff81a869296d275603d0d6f7398caa41cc14fec3d27071b0744f72987dcc5b30d5d230bee8225b68150545d8ffbb0901547093f92586523270701)
(br 185
(k 7 9 0x2641071664968e0fe43b41990f0c589259b804104171664a45484e1ba24684687eb9a5ad83a319323036461131e0a7625c54054b86594041880c981ee29ff84e4601091550508c3dc51b3ba907)
(br 207
(k 7 11 0x20cec641220e761b970d76f7010d8c9824191dbc3d4f8c86e00cf8379de0802337e7e743b601c32009f9d08fe83e619047190d7db193f3bfa10f4990f5da9004156d024a9069395831a6ad81e12bee08f4412174242b273f31d0029f1091fc84637c5143522ea98561201273193)
(br 218
(k 7 11 0x17b9682d294b18a1e004146a461040fb0d1de294cc86287d828041682d251eed829181d03a461666c1ed9d8385a01cfe497d62db990a0383fac5b739f7096521d838520b58c1db57dc63023559731cc86323073118a6a0093ff35124bdf166462918ec1e0d7e44b01641c5138c6de64b231520a0289c8c27010f41e8dcbaa483733b07d1)
(k 7 13 0x11fd01e6321fb1bcec0acfcc64f40d5d730024e0dc6c345d80b7c981e99bafb453b7847629da1432bd8462a4fda3607af64e3352076020240476333e0ec3d5908f76a4758fc433eda9731067a009bdcc3702b2e6f1ef6811b2ed9f8d4d38353f8d381e9bedb7b81d839343cdcc646c3ff08c3ec649b8d80727019325c0e9380f8ae60df141d27a95dbfb)))))
(br 172
(br 161
(k 7 11 0x30a983feb24c976c27f22a4ac9c048b97431059016f4d9303f83f67f37613320c6da02967e67f600326de0120326284de13521b4244e321f283062005bd364d7e40db3fdcba90a309db066a6fe84ba12c244f267e61ee1475212270932f5014b1f7)
(k 8 12 0xa92643f24c97b9fe9323ee2641c84038fc81b32010c23f2010aa1b327fa049742b27210275d6109c042a84cc8fbdd8c21fc8838b3202664020020b123ee0380fd6d01213f01c4604cc8a60200f7732498140493375f912e00425be4c3dc51d0b74a3051f7234ce4c8397614c1cbdc0fd6d01214db309306d343dc4fab76ac84acbb24cbb3f33fb12696169fc87b9266ed586c84559395b085a1e8fe143ff07dc13563bc59907a3f8523c423f09d341c0bd6ecfe58432968658ff094b0135))
(br 177
(br 160
(k 6 10 0x4983d6ade89ca61614e4f5c3d0d87e44d1a82ca9d7931cc01937f124c1654eb9fee8810406ec536101ca64f261ee0fdccbd835482e54a98d841070121)
(k 7 13 0x1d8aacc548fced66c235cfe43b5325de81cdb7552c063610a90c7f9fc97e23fefc3f99fbc109c7edbd4108636d3fb0b1703f217b2ccb205486168405627ac42a3a91f702b76820e02139562709493d5bd350dbbf5ea342ca9b300837c9eaeb9fc80e97ba3b55666aeba086d0509c04369ff841bb07dc8e13a6b680d980216214ffc0227350799))
(k 7 12 0x35db3b14cdc9607e0fb89cbfbb35613b4101ff61376f42087fd8420e8de9d87e0b0849ef7655f7a81fe29e8781c9cd4d114c84ab35372b2ac0a8380b070501507afd912714c960c64d7e40fc8ae245ee034fe34e5d351936cb3188ec4fa3537a4607f26aa61fc8d1e1a9fca58413b2b1662e5482c21b3299523ee0a29e5c27930f43d75c4b243f07bb45bea416607045dbf21350701)))))
(br 97
(br 172
(br 103
(k 8 13 0xf4ffc7c8616cc81d66a183cc503cb50b06fa2640de28fa4899652d0125aba7b0657f5d0996566bf8ab014b4904b490027ee659b83b29687c9a8631a75a2798e399465478b43e43706663a70692338d3c36304d95fc611b83faf61e668b12da11ec9818a10ffc2733ae8b3552d657f0b64c064774ce63d05a4f0c8d8e6dd050b57595242e85adf6091e87f4fcc5d168247a1fd830f11)
(br 110
(br 175
(k 6 9 0x3a3e60a9323c7a9e37b91e2ab7c86f2c2e32029323207a931f69e166c64cb4dd1fd0655b034c8bb551f5d)
(k 8 11 0x2d1f0ad7f650e817aaabf968882d3f50b4ca620600733762ec03271f8fb007322ac0df57ec138f85a277d05c07886c7d80f10d5fb0319bf022fe4b0440c1bcc926206035744464026b69fe314d15e0e96c9c4c4465334fd45b558b69e26207171a07d343f8b49c447f1fe87f2d3f53f981b383fb19f463b34d04e623d8f8826278f1102e05e2c7c4178f7f305b655d23cb4fd40453dd6c2627310301))
(br 114
(k 7 12 0x28401a7e6a563346461089a814377666ec21307833d2846f301e06354f00c27929a9ebd863735085a8d0c81c4f353d8303c25630824f0f579e87ade16883073d37d09fd580f434660c337b02b3503f2be609c1839e9f8d87e2bdedcc12bd857af9bdafd9e8220c44627af13fa101)
(br 104
(k 6 10 0xb60351fcaab09b88d325a418616702b55277d59a68ad23cb41cfc27c18fc1f2d351b07c590c8d416cfd53e45ef16060c27ea035847d40c27060c20613ad09c6a072d3f5d)
(k 8 13 0x1e061833d0d589681f93d07e45b625897a80f4d074f776ac1f907e45b622f5011323780b285a4b3d0d55602f5ed4cd5a7f8654f731010bacb16062651a1ea4c839f40faae8185a0c93eac4f07c646c035d358300b5606ae82d3d01abb160d806ba326a0bacb162f51944ade8f01110b4750707e87a1956d75fe51e2e8b33d0f6acba1b3508f3e8d97b8d4648f012cd262e9fa8261f91b076f3f49)))))
(br 162
(br 103
(br 168
(k 6 8 0x5d0ad682a49cd988da368682ffbd30d3c6448c6ff8152f7414ff002fba226cc64d1c1882f0223c897bafc470f10342f705970f)
(br 154
(k 7 10 0x904e46028f8d83e5fd910240a81046fea6e93c4bafa1f912f708e651fd054cc939b01a550504f7b9ff827230311b91e7e8025eefa11e0c024bdcc54c467fe175d44897bb79062998d788fe885ee62c89360dbd0364e0c66c8f7a6e092b)
(k 7 12 0x195bf4c531175d4a11ec284f73284f6e39b0fe823b9baae8175d13c475d4f114c1d0709bb0a77a750cc3fa4e85dd1518c0f1981e33cfb552148c4de883c9c330781c0c8fe83ff5e86f173ed54852307a3abb064287f4851947f41b18a143fb9f6aa1b4ea31c542918822445f14311f884aea389e0751d74344bdc749c2e8e8ba8e1285157d)))
(br 110
(k 5 7 0x4082717b844910319230bdc91110460411011f)
(br 114
(k 7 14 0x169e1e368ac3d40508f7efa07858c812058b839023042c1c055bec059bc177b0fd1903878172f502f7ede0fc85e05cc8b11c3d40f429e0fc3c2b37f93d43d411858c81cf6ac1f87833e31f82a13e288d3c3d40bddcd044640888177308cf42c6408e327a4f0b071b054dea608c42aefc470f1170b0701)
(br 106
(k 7 11 0x3c2c7d07a8fa0eb61262e0e05c1c3f60f3d065315313ed1e1f8c8780a8faa4c5c1d3eac93304fc1f38c3c153f747a78b61fb1963e9e1ea0fc223f6012220785c488f273f4f1904e2a01e22e09ab0b3142efa0e363354cad07c688f0f192b42a2ac3c42c0a98216de16c2c34241d74650ca168f3104427988a8f896026ac5401e25ea2e09ab0b0701)
(k 8 12 0x2c4f374ac1704b682e098d05c0b09810f51122e126162e120e05c1d023f701decbf6e803ba8fddce053c05878a6630f51120a81e217022e0e7b56048660fcafdbd9620bc6c0808d16d158470b190da1eb1a02c3c20c24651e0411ad91c1c3f0fc298baf42d3c472790c6ed7e8f8177e07c7ee9f021ea23d02139e858c9ba13be838d8730d0268409b10b60962c180d97a8b8242c17e86818c83e07c2c094f920c588317e86c2c6634035f45c7d09075dcd)))))
(br 177
(br 166
(k 7 12 0x10c0fea19fc82c0154ff3f9a97f2f71fc7f631fcfe47b10c2850cfe5fe142182a437f3f9a947a5017150b054c10b1f42a0655b5dab0b3f70942a0f4cb56c70bb101ed585c7c83f56385cfdb7a487b350a8157f47a910c0627fe27a10b1706abe67a0deb5b424f158507)
(k 8 12 0x4e5d0ba4f561a62ad4d288854bfa38820bdcdb0aa93f90f02d2ce15b4ffc1e641454926f45faae94532a51ef5840e06e941b5311370498fea3858cd05a380b6d1383c281605e689e2385c5983a09ec28d83513bf88e160fa0e1692ba3e84da1a386a0f0a07cc6aba497fa92b0baa9061495d5498a983f8cd88b685ab08d2dc1b0ae804f13f9bf4ff13c73585fc5098c9d4a380a30df8562e1bf604bfa92ff142c230d48612d495d1675fa2158694a96f3ab0f03))
(br 166
(k 6 10 0x9efcbf6f64982f1a49ccc0823c3e49b2631a18fe98652d018860727a909482438504e0e1382a86111f49)
(br 187
(k 7 10 0x551547ff2ca9731f03d850933e3e37b8bf5124e6a5616c7c162703ee2f7468c85a6ba60d56e14138388f2752462fcbe415e66adeeaa2f90d06ba605bbfcd7b4fdd013aa8fe6813e6c5547d242795c2c090a16878562c5547d243d93a937)
(br 194
(k 6 10 0x1fc805c7f41c9c4905c42d2aa8782cc803a14d49cac218561e5ee08e28222b25d29b98a0adbd58a1e060a8350d6eaa9265bd30b46a2dc5c284e93a923)
(br 208
(k 6 13 0x549690631850171fd2d00f03c0f9a11272d058920f8505992144e5617a5a12c28685a850523046161a80a330ad3184351102326465a429241e93a937)
(k 7 13 0xbdc5c5edf85b6ea7a8527026e52864ce0a3e0e8bd19bf23126910152f7815e8aa562e065884973499260fa1bf28774dc0d1390a4f0ce845429a7cb757e0881e24376d0bf1f49bd48aa82805070628f2647521382a73c49cd4ac13e684f5246629a6a901fcd8154a78aa924494688f0224d1ea644698caa50246a073f4057865fa19bf4086d47a94f10d035d))))))))
(br 92
(br 177
(br 103
(k 8 11 0x5f98a47ad3c41bd53c4fce4c9b02f3e6074882a3b7acfe4eb44cb32cc61af10c5bf53c40bde0d04a30fb8ca7fac29b1347264014bdd0437a5110453f9111365620cc89e22f6152704405ca7af5c0380fdf33e66508e114f1558ecbddf44c7414b0883323280a5ee499d474440a4fe4447fc399afd67e039d6222a4e05573116fd032d1428e2851e25ae027ae3f637b7e86147a35d04c4e0d9ae7f2223ac1a2847991bfc059110c6f27a86fc36053f9112d7f)
(k 8 12 0x5896a6875551d494fc0b1f87e0b6f490b5060c83f365b7864b6840453cc52032d0165adee7b60f4359e169627a322e8fc9ab10d7995dcfa304cbf6184b46436898163b32de0f51c13cbf7620b4ff437b53424437acfc191f9345dcf066c543479a0f5aede0d87bbe68d1ae325fe1607b32de098d5ae328fb726408ea4d07db19d65a5089f027a1d49a0fb63086ea2851c7fd64d2d19013630fb00e3f217ab26408d0828226e032da31fd))
(br 172
(br 91
(k 6 10 0x335520fe8f83fb0a0d80e9a5a0112d318fb05aa9312f70030d9907c4424844061a261e27fa0196c355496a16942a4ca224e0b47f614930fe85b523e125522254ee898fb8f66f075732da94f)
(k 8 12 0x24c1fd54927831254b04ba930f724d52aa0b47f4168fecb892de0fb814ba1687f4ba14e4c3d5ded0f725c912f90b54c7aaa3753c5f2531e8dd488806f6ce6339a07f414ba1e82e3faaa2798f46c1f70d9cc7d018b97466a5ec0763e031902d11018cb9a48920f464b76c1ecb9cc588ca5cb47f41b12e5a3d03e1da11fdcb0c41300c7f6b41d44515fc3b1d18465112d19a98300c5a16b241b05a1b27da31d1e68a12d1425a325088a072da31fd4d))
(k 8 11 0x9307f4930fe8cdf8a6ab24c6e041f06f140d8e93d48118d12464669fc816a68a0fe83855dd0dc531b7d08d4828aa08a4f90b93055bc7d11c2aa7523626d1c0eea46dec9329eb8363987f6bc6d9896e4c2c645c1fd0ac492f71906e040fd0fe906470ec74f6a454c887654ed953471bae1067fe7a6d90292365d0533f3273b4aa40a4465d6a4450427c68ac8f66a4d7417ba09d80143c449ed80b132ea61051c7f5541897b85ee17bd78df82e3f0bb368e1e2123128e7b9719a903)))
(br 77
(k 7 12 0x2c68cd71d0c4090b0340d1c07adea736f091501b160c81b1600c058c6f45c7b986f450c85fe8d1bd142901631be3e4f4c8b23cfc0580b038dbb6240ddf8371b92328b7301cc9037b4643fc86a868e4f3489287247e06c59ba00e5c7f920f437b450b1804ddd38b150d3a30d931fd)
(br 103
(br 67
(k 6 10 0x3e0eafb925261187c249fb9b61e60e09c8c271f03f7361e8e83bd8931f0741cfc1d879856c21ff81c043d01f147d1df42307888f2e0912ff5534c5d16f40c035748c4887b8172f51f729d7)
(k 7 14 0x2e5d2160c8efa0b8182fae053aeba09c57b43dc07989237079d8ba87f450baa587371829af423aaee58ba931f8399986ee999f18282e9e934b07ba26d8f4cc7f44713d3fe1b83cccdd4293b15ea8a0777daaa1e83d295d9f83e0f6248c540789387c272307c2a8281e22e0f8afa3600f141fa4f5ca43d0a83fa1d7d0709))
(br 99
(k 7 10 0x9a77a8a0042400e993c04b7a9fe81a3801f699a3d2e2280e92de2a1e83ee0f8a8070f8fa9ea48239bdb0b19a32451231a46126fcd30102ebf190321f65d451a69643013f329d70f59e8f3f)
(k 7 12 0x33c6f340de7a48971b004236b8ce9c78031911e3203de3c3b2e9200685238c9ee6ed87e07e47d47e7a04809eb1ef686083d58126d3280ba8a8fe8091fd00e23891507f407f47dec8e328100833cd02f56011fd077d019b7a7c86f160fa78ab0f106f143e3ee9200704378b0c8fe85846970670408e3402fe3a20142f123263502aa3784a788fd59b0373))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 279 (0x22400308000400000000000000000000000000, 0x40000004000040000000000000000000000000) :=
  (br 77
(br 174
(br 159
(k 7 12 0x7281b3f593948fa70521e2b29f60a6365e6a514c1e7fb27309023e948552507fd96941b3148d4d647412eb25f62256794bcc0acc34bc6e614a3a154becea1e22d4763f56431298c2121e7f7206d7f47d2cd2817eafe8da9992520a05440acaadd8042c8d9554ce4009d406eac3ee53c9005547d5cc07d8da542ca798b2b601553f33)
(br 93
(k 6 8 0x16e4ab98d8014ab98281f59f048020b6a05f8605eb6821fa3fd9142f67b52b014fe22ff01f636a553950d)
(br 115
(k 6 9 0x9f07db481469b72e41f64a9fb946487e801535fb03c52ad87e97f82b981153ec75bc25ad8ef233bd12d23a7e07445679f1943a7f2e0748c02377312c12d124ad31fe0d23a4a5fe53b759)
(br 71
(br 247
(k 6 10 0x2ca8c1d9d0118ed38e4bcce63ea035cc05a2b4e399f2f30364e5c5901fa56950d254020a7e2ddbc3ea12d644f9f474bc6745997881fa1a0bc1fb1d8ff074bfcb30fd593f69)
(k 7 11 0x2f10ded67c0909f65e66eb20725fd613257e832a1a1b8b2235b48e2416b9ca8280167d6e5fe5993ecbc5fdc532cc481fafbe7880a972ad20bc437b59f01d23091bac89f2fcc27f2a1a1992a96062827f6019369af505e21bdacf80e918483a2f337590aa17d282f536103964c7a9f8531dbf41950d0b32f17f70bc4b31201fa1ab32f195696ff))
(br 60
(k 8 12 0xfd12cfcc1f272964009fa5407eacb49788722b122988c2f14f1a4395901bb01e36dacf9a4950d03041330d2c8882f1006d67c372dc4f973184bc6546c0667e5ff6e299040fd012f1690cc5bce90282d203c472822e54d8654345d848b909011b89d009fb4acb7f85e225a8c61b70d0390db73983486966dce6fe22a5583ea2a0280b4e332dd670cbfc5907f2a1aaa25e4c4a86859692f13f035cc3f4091b82d87d95868b22325e4c013f05b5af7)
(k 8 11 0xf907ab1c0f5150358446ae86e4eb4ac92ac2fe607e1b2a0696eb2d39207c81d0fd1fb2e4da7fd13fb0346e2dc36542f114c9c82178acb48b55d2096e779fac91e182f16905a237f30b47ec15b959010953f532ad44a86f2db807dca8dc6c3759033b507e959cb2a1ae60b33ede203f46c1d00ac848bf2b01f6832a1a7e03c1b4a82ff950de5b706e361bac8e5950d7302947564248c0203f439410d953f6ff8b))))))
(br 96
(br 125
(k 6 8 0x8c0fa828086997930124695097593901069650e9481a00b89cb39f81fac8148c0fb8241404059573)
(k 8 11 0x319707d52e4a5e6096663c71265bd2f260e4fcd720fed3dec4b7498ce7f8619cfc943912c8c5ba5f94b167296506f1a5990fd04a537f8b5af2298a2c3f25239f1d0679f312b48d32a0fcec12c540d2ca7bce99da4a4291107d8103ec7e523a4ae985d8ac09c8b66e8737630ce40b1fe96da465e1c8973fd08859091cc16c49e08b2c7f8078a28185e03c4340ca401002ff60d67394f70763ea9701c98dcb8c9829674a872027eaa03931374a8767eb8a004e71c03111561))
(br 187
(k 7 13 0x19a5918527f08d2c111948e1d4c30e3dda4329d8673b5329164442901459091ff0318fd8d19805535987164da02c6a584f74b0487d55395b54ce48c74a514a5423dce50e82d24082439bea98274fc25045fa3dcc161c8c3f47f0ce6e72c2208bf03fc38fd8d0784dc80fd097f0c2a60d0c3c54f70695d0fb309054c74537f392b)
(br 200
(br 132
(k 7 11 0xe5ccdc179928969ee0fd69410ce1a3713a7e765200fd5b410d1b80692ae8495806d68aa720fd8e35adf61381ae29e6ce0941e5e61c59d6e2cc3cc4f8f1e7281a9f15c8e63e5cd3d407b7fb1c69035c59c0d11530e6dfe671fec3ff8e12115a40d714b03)
(k 8 13 0xed54e404479891234836dd3fc3fb908b4fb7d2dd9471b10f030029608d4b0d174e2132619c795a1e06148552730fac3307cf84684b8804331ff2249ed40d4d142e9b8bf27068caba122d64c7d1f1024b3530d628128483e2a6ba01ad03c04c4e88535dc509d9ee40cac3883ee7630c1ce1aadd8c3bb278a98681872068ee3c0d937f0fc530d0ec6e0139176530d290e3262570c95653f3984dcb08011043901698700fd9f978b48090fb0d0fc8f0d71030fd))
(br 57
(br 132
(k 7 11 0x2586837b50e41e1a0d2cf2eb25e60553971024ac348911844140bf67d02e20d69932e53a1da743be54a8b2055fb0662a4eda81a050fdbfcf00a7202998fa8050d0ec6eb32ee608d641e08d641f3ee018a446818a6ec02ac83c4a8299b6988665615a9e312541fb9dc34f70477609551645900c363e42567deb495314b13c245406819b4d29553393f)
(k 8 13 0x895383f036dc0c3c1daa801050b23e2d3120681654e401118097f4114a820264c5915234b0cd72151775a32a5878decf026646726065b8b2a716a061e5e63787163cf19c9a9a28009983f27c43d74035a061dbf81f849789a56a1386dc958069583b011c424e41ce194c33af98a81f928784ff6788a59c02c7ce29cb7cdd81802a9837553971052121ccdc0272b2018737f24f717606aa4aa986dc804b8c9bfb080c98f7ad050303495058773034cf05930fd))
(br 44
(br 252
(br 132
(k 6 10 0x4619e5c2c8e83cc461d38e4ce158792979807e869587d310fa1ea4ad32600abf79615859293b0fb3a81a05957308233948e882092b0d2ce95393f)
(k 7 10 0x20a58017f0d20082c481a051a4e655d54c7f6100d0fa0211057301ad3270e1fa082cefe01ea6137256528233725b7884618a76298693958483713dd4ad23e20d08c9569c53901a5e22947febd4532589ee72620acbc44ba50729ee273eb492837590e5a63dd049909ccb1fe5d92d3dcb52b03584090fd2242c87da0423bf0953291d))
(br 265
(br 177
(k 6 10 0xfea3a4a47bdb83a0fad784a12b38253fb0f0765e35e9f6cb2f300fd59e314a3a4b250bd75cc0d265c64c0ee96540203ab34a2cdcd181587e97ae44ae29c8fd862938ecad2a01633f)
(k 7 12 0x7694ddf40088c9553871f54a23370052dbc4629585e6e29474db0e1a4bca696820ecbc0eeb54c0d0fd0a63a6d1c6ecbe1c17b4a5948d20109ea3e2fa0de2c69af10404069ffa045e22cb494813d4759c02d2fb5ee15984348f89b63fc25b28179a7ab38070d3dc0118cbc540d0fd6f70dc2c8f89038a762981fa2f59629020141698901d2f1691d84f5410d9539))
(br 226
(k 7 11 0x5e2e4dc238725b788d22b184dd0e09ee3ad2968214e1c01fa3b763f62ce743be53101b768a5e03b029d694b2912a07e4a8f71d694105e67fa0bcdfd9dca520cc75de074bd148c142f13dc7414e2869296711dd8732f09541c5338ea7a840b4c48411197b972572aa62bc9ee3a2f4b39)
(br 180
(k 6 9 0x3b872637b92786af5f3066e716024ac6e3691896bb699d0c26e1f505a4569f83ec27a8f883574ad9c27c54c7439a7ab680553069a53dc02b0ddca8b253208c2aa7f01)
(k 7 14 0x4f55d3884801930745ee60a5b84b292a86d239f1d3081192c7f83f294f70dd54bc00416242fd8fc8c254c1bdb8ea0888cbdcfb45b08c7436978a8b72f096523a9ee08c254e3f5640d178a4ccf014763ea04414765ee612c7414c1474bcfccc36b484b1d2904f72561e0140e848a51d255b414fc69932f01a1644415cc6993870fd)))))
(br 226
(br 125
(k 5 6 0x8708c0e9fb49c8936924c340c110e68a4604f5bf9b1739505)
(br 143
(k 5 7 0x7f530065d91afb806fe5e088371b414bc8c7431c0c3476372b)
(br 98
(k 6 8 0x1cc3823724b3101a0612d7dcbb31534506372c20e57cc0f35f769845dd96c8c39468537696c7312f)
(k 8 13 0x26c0e71cbebc11cd87f8e624fbad14338737f50e5f4747ec3e8e9883fb7f50827f73e8a1ccdd540d34839918285e6d31255001a7ab9828058f0fa6275730d9553b109562b49c88a3b2905efa0a08a9f622a5b6b7886222cf9862450f90d2fa4f547c83f390f913a9e63e615875cc7ed3dc4fa287f2552d0474104fed62695f706283365e5fe1480e979ba926c26eaa188599f452bc9f455f707d23319b05b2f3f876ffc1da70463a721f2258d22b4fb0f5325))))
(br 125
(k 6 9 0x2083ee061c401593f3969082d227a94c0c3401093cf1f958683f01590924c0487dcb23f65ad18b3967e1f8bc060da07a2048821f74b7f2277305)
(br 143
(k 6 10 0xfea62b08c565e018ac3789580573232f0b703530e2465e1c48c743b2b8fd8d0ce3a1d9799836978189ea532b0f)
(br 98
(k 6 10 0xb9862c633a7833c3a7f92619b9f584b2501e6be6d3979f4501e31004ce7206189a27372c22fb8c40fa98b18313f49d18234c40cbdc1981dd846da568c45e68f395f32b4b233d32f)
(br 71
(br 188
(k 6 10 0x1189febee3f96e7cc08c74c48a15a06e693ed8d12c1111978131fa39f6ac8622f3307430d68463a623e9853fcaf2f391cd1f69b00d8404e06dfe674fb7d0f)
(k 7 11 0x501a950409369180ea28065e8223ed1980ecda087872028232f0058425644fafba3ed362cb0b788fe07b08463a1a53d41f25b19c9f6125efb1fe528cc2f390e47fe1ccf9183f68d07ec026603e4bc0e919881d2327d815c7c8eb38fd9cbe82f308dccbc1f948097d231d594f7034290b272463a01b4a9f200c346f92af2f0525e1b804e4068ce735a7f036155))
(k 7 10 0x39c7887193015cc18979163f6345544ac82f2331cb78a660c572ea0ff255e5e72158718f014b2e65e0481fb3922d65fd42311ef4a833e04872621cc247ec231c87cbe8e8089b88c75543917d804dbcfa284f5950e5fcc3fe88e6627f65e254e6673925c3dd434ac8e4b60496f2b3e0883139237d1d53b1))))))))))))
(br 119
(br 87
(br 163
(k 7 10 0x954b0829620a340c20a540d4d14032b01393f3f24a82960fd944aa74fd494e47420ba8591b49e18008b35ef865fe4e8414b7515114956ff5331093cb9fb12a9651c9c7c99c25ba916bd425ba93f3ea1667eccf1fe0b2473e5ff5ee18a8c0f39d00f2fd4b750a6620f1d6ff2579)
(k 7 11 0x3f3787e5382b632f3a0035ee7ede2090960325003a3911f14f5000645e57f73c276465e7ed41c8a53dc393c81d9d090e4209ccfc8820edabcc8918f230a7424258e73fc4b1c87885aa7ca0bcc880ac92212e4514196364474489c8b591792b046720e83a3f16ff072c2629179951b0cc0301f6a60eb08962ff91799508a0314a7bcc8971f81ad403532b0d))
(br 57
(k 8 12 0x25dbe4b8724ff2b514959c1173d3c5d1a565bc3cb907ed3c2e585c47d4651c69c25e1a7ef871ad02b9fd6fb33006e29e03cc82a615dad387972dd03f4c33e60692adf71638974008fb99d381cb8dc81cb88fb998fa92a3b4f159d0e2366f106c346f18674264c199743406c7d4ccec3b0ede4b96107eacb980d55036541b348aa273b0d2dfe12df8764e1dac83ee59026fc199daa80e182a98dcbabc83ffb28124e01b92b01a125b0061a0542b659f109b9613f)
(br 157
(k 8 12 0x57d68ba3a4a2cda5bc0d0353e407504343ecbaea2e806c62eb781aeae6489a4047863a720e83c91c3791b04f61b930c7400c3506b7ac2449f877225ad861259c80fd0f103ada30077e690f3220a6975a821aea7e1c84a79008480ee79283fe7f223c8f2823cd9b480e919a4e4159f8483a27e189e1ef23608b3f2bc96b5041e5d4fe44367434a99841b910943c9d86e443c06b08074973cec391b91c32f3)
(br 177
(br 85
(k 8 13 0xb927f86f93094369ec607e8e6251cc4b9e67ea1d8ac3c42b1bad07d40f1711f95abf20f39e2b310bccfd4970c0fd24d861580eb5841843ed7e47e00b887e00b8e799fa922991d8b961b0808ac3c459244761e17e46b20a61e63fe7786f23c84f3f231737e912b1bbfd29ca70fac8803ad03cc23a4a008915f81f3e1e206e3da06ca7595f90532b118d83aadeb3f0eb93450075ac21d7103f76f91fa8561e35a1d8573e1184f33f3f5c31d253f1)
(k 7 13 0x15e13cd967ea3a4f09536548e225edaf930bac6e60e893656381ea9f865c8058c4f0afbc3ba9ad02b0da900e591601779f89f81e0dd27ae79a79abecf24a3a0ed5459b132b984b079e18915f1ad186aa5f119caa254f3cb3f00ee192a7981d2512d957c418dc497b64dbc45ae81e5f64583b86074ac3c94650a6561e0e84b3648f684a5dcbc36f2f3))
(br 187
(k 7 12 0x48a085fe1bbe45e43cb788721c87f6f2bf03ff314f8bc8e6370c5b1cf7c8918794083c9f99b3813bce1ce9f888281082f3de62636910e122aa3a72461597f225227bbc4893e74a32372c333f13fc3793b)
(k 8 13 0x1d81d519f9d726d218abf69f9910ec734990e4b0f1910100227258e6441a0259d5fb913b290159cd4bab78825bf0696a5abbc8c5ae180c88b50f2a70cede40f0092ece06c99cd53961ee0c61e20224ed49d713c859792309303b52c84eda9670de406443cd481e279330d0478acd48fdd4009f89e61f5a9330042463d4941bdce467223eb873a1bc19e463d4ccff2c1984abf648df84ae33a1d406a661004591ff00129c34f979a9ed3b55))))))
(br 98
(br 132
(br 157
(k 7 12 0x1c8172aaac22a7fb689791dfa514b76df015b54c17c8bae4da30a944d92a5eec3406928ec7391553979039910d37c81af20dae6a90527c9ee1ade231c05aff6f92dc9e489fdb3fc1ccfec15be7041dc88960b3f27953030e6399dc89181f9c8680a4f50fc365c6927a83fead2586db80a06872f205a506d1f1051e4340dcc4f3a8693f16ff0796d5f725112ea3f531a941)
(br 164
(k 8 12 0x959388af290d828095938833290d829881b94b895a3ca2c88e20196f16179e1c8af981b94b88aaa30fd656f2263760ccffd8e03febe67feefad204591b48d789153166ec81c11a6dc7c407fe2404c0beac9c5042cc88e23b1b553902dd2c3ccccc4c72d0e69606d2ccc01a5dbd68939d19a2e988a0ffd68c17912e360dc0b6b825f29e60b27203ad06f5adf60dd653ceec3c988f35e07fce40b5aa62ce446e055b6d)
(k 8 12 0x13c090ff059cdf0125eea6069be5552c024c5be5214cc4036754f7c092b6bfc53c13cb6818881b0e7bf4a04eace0b9aa9cbc9820639aa4731f88d97612339ca6773c1293b2b43ad68fc4123aeb6dea4410f8ae40a2a5d53a1621f35bca72e61d4c5ba4e9f88415c8e55704971b2e424bccdc25d48333aa4c95e4129fa4f041d8a419cfc4e462827e360c5d45f6eb13ee72312504a832629e74a7750966271eba9b769)))
(br 174
(br 87
(k 6 9 0x18ba846012d0da5a36ad80272fe65d92a016fc38b4188fa8be786b6660b40bf5c7b8472228d6cc47d4004e4b463872637c04594a868a5390a50f375df414b)
(br 57
(k 7 11 0xa72785ce187608c3de45169e5c12a5a0a394f3082b2964a5e62d574169d8036bd616e8cea4a7e005691187b9283ffa292cb84a32c8976636b260e6e47e21da342ddd9b7b4310c57ccc72d330ec02723ea029220fa989987e8954b0010f7df737a8375955b97573)
(k 7 12 0x22c3862b64a3b0953387a92a4d21286c127605a9e63325928eb3f47cb80f325278974f32596d4ca8788f7692ecdf3fb0123dcb5912300bf5c99285e7228f70eb2e16ce81aa9077d67e667e2aa47b8760799beb72f7fa0763ea660cfae5cfc46c16e4d73766d6f8487e2fd4cbf34e12c0208e9cb6ecda2ec34af0f73925096be66d23c03be5c9ccb8058708caf392da995c3)))
(br 146
(k 7 11 0x3c625b9c89fe3109ea013adc6dce6bfdbe41ff18e9f74f10ff9c8e64bc4873d133b7cdde0818044c4bdd76061886e7ea07a7dc1f76e8ffe39c96852088e231bb045940c952a8006b6bfd3c41ceb6bfeed9c25eecdc1ff3bc539b9)
(br 125
(k 7 10 0x39ac87e8f052300473059097fb5dd683f7154e1919c87333aa4a52a5481482d2016d4a9590b2722c849520b5a015cf048c2a6548255392cc23051c8480c38e23f11680a6f91684805a939ca824406d64c0573c103)
(br 76
(k 8 10 0x9624f041443da84918014b025da49e0c3a080d93168fc48f4e85e7da124bca81703554250993c1030a45d94dc8012900b82470e176520204a0a9fc1234b1cc3325fb45d92a9c2497952d12e5e6095564f040e4408d947fd762aca422010ed86028c495bbad23870a41ff18aec0287fd97058646960e238f68490ebb950e61239cad7fb7c8978f5c8e75fe12c157e67e41d9798897193c10353)
(br 69
(k 7 13 0x16e73950e56e258e6573fcb708cdf2e7bc40e567e40964a5e63f00c72e7df60e6e4014b0f704b2e0e40681c6cfeb9ca811dd81a06976f820e60f7231d82add87fc8ce6e4004ed556e0ec06561c6915e2c8f8954e48d2c03654e438db836e292c144139950ad0787e624a739505c1b6f5fedf2034fee6618a589639dc8410298afc873df1cd6e635ff2b3f206a24398695a772ab7c10353)
(k 6 11 0x12eb79513ab7a73f503923b90443307e637639238717646014b25c5caac984a7e25db81e082c91d88d86294989b457b1ccc53a61737f23febb392d)))))))
(br 105
(br 80
(br 57
(k 7 12 0x971f8b5b97ff1724e22cb96ffb54b89e676f2338447637cbfd4f2f23860b296f204b971f15f87bc880d12c3de453dc4b07606239155076aa014ec050d9525c4a730f75375025d7d3cb9261a5652c95145c818e4390e623723fe053953b4f34986e95b97961)
(k 7 11 0x9d450cb556f0faf24a3a1524b2a33e5ba827fb3952e6ea00d4f10f10ff8183fe72c20598b234b0e6977f303d4a58b08dfce7ec3f5c9391dad0ecc9370d8a7a9398943786e4b3f67e2121bceae61fab94790f3259501af2018ea0eaabc9d8c33200c7c40e929d434af2c3c4b9b8ec971b09defdb513b4f5212016a52f2a03f2fb3b4f01da799faab781d2fb0963a677597cbc3))
(br 92
(k 7 12 0x6fa7a91bf2ccb076de1b8edd5cc13cef2f0c29564e66f62aa0051fad3cad48059573014121e5f654395bc9f1ef960f2eae637a769cfd4ed4c1587b82405950078cad292de4954108a2097ca8197f81ee090f25ee513fc7e832aa6148bb6101ca85dac9f883a126e0b4e47d1d3b55250bf79290590294a95e4ec37887b86f1791b2bb5)
(br 95
(k 7 13 0x1642436463706f1f35312ca80d9198e1f39553cb12e5e3ac88590287236de0149ea3ea3f752bd467a5fb4eb223b3f553122016f27d883b8d0169c2f1df6da85ff08b9e1f5b109152eb2a4b5a5c8028d7684a72f20735a1c9892b08721361ea62b14f70344a8696645540fe54344480aca9ba86f57a5f945a95b38250d952fc1)
(br 86
(br 62
(k 8 13 0x7720d2f21e209f69ef2a8203c54e8ff0096d31a94fb032f04befc881a1529f72a065e9ee0bd9c964a8ede554e46d12e8f2f525c6c741d87eb3821c8dc885498be8b2720e53cc594b6d2f0598d097cada5fe2346cdb6a5a96555e48c60809a42309c72021dbc8460edbe4053fb0f880e58461da44047569c10f7047223b550ec971f9b48c6c3b0901b2e06d481b3b1d4316fcb86e58ad13ff7c63ec1782c484fb4ff7ff259553)
(k 7 11 0x6d4b052b4e0fa83eaeb961bc9f53620623bc1450e8048d9197da95a004010f1adbfd1526209f6bee1d07724bfbc7d37c88a2f0f1ad950004e47d4c49ff5a11952c92a5921b2a5f962284597046690f7068fac9875313fc125))
(k 6 8 0x97158565f6a13a1ee1784dad38ea09646176a4bc75bc548f98d34e54d8ce8688ee595e1da797c3)))))
(br 91
(br 95
(br 57
(k 7 10 0xaa66276e46656448b90f98b8963e40b8d11ff3cb2dc9f8b086615b38333f105c052ff0f34a033b5f10fd5fe65445da876535a9face9780a01452762b10532391e564045c05069922f2a14c01cfe97d687917b95575)
(k 7 12 0x3b13a76362e674240e5bef34a110140e542d93dbc0d9fa92a2e5f100b2a1fa67960079d2bc80cbcea76026e4ac0ccfd44a5e014cc3f41df18173b06c5baca87839548e80fd953312a673ac617c4fc59e03b95d15f17f52558e3f507eb2abe3d601a1bcb4a87e9985febfa8485e38e943f6540fdafc854848fa9faae4fc674005642e76018680a0b9d891e31920afea01ebde33fa1fb1f30d9575ad))
(br 80
(br 125
(k 6 8 0xf20637cf20796aa0efcb0d691e4aa5adf918d81a016a7ac00e96b4eb939d090066114af203050d95)
(br 65
(k 6 9 0x1289c0a1537edfe1d938468f71d82e180486dc89cac11e1adcb70f518c3f5cb1961b6f52951e4d139ef1d01a7208818a5957961)
(k 7 12 0x3f101ea677ff08d668c0f53399801aab7a8c9500d5415dad197dae856952a80ab705fe1a15a3a760eacdf848395f9d8721b2b465bce9284b5b569863a568b6f2256e58411e18eaa863db9de36006078bc97fc8ca868cec7550913b950ed557c416f0d3fcc71f533cc930f883b79552f901b22961ea9e6660231d59ef4a848ca9d8c2b23e20ae2c096702b1b53ef0792ff91950da3cb)))
(br 92
(br 125
(k 5 6 0xe236d21781203ad2b075ad32ccc3405a995)
(k 8 14 0x2d427e1829db98ba97d986ef6f9862fb4f1865f631d4c960fd43d53ccc5be6796256dc2ba90e40a761d80c6e5e654092b5312acb3b1de628f7b717679955bd48b9fa8e23b0cd6e6384ad7b98bcd4879613b170d1032f04e5eb92b23dcb925c976ff3147bca8ac76f25fe02952d21538b7256549d8610d1dcaa9e1859978f227b92bb5eb00d952d0c45a1792a5a9e672050076e48caa592a186553cc2ee54c5d41fae796e4f8b9dad25))
(br 86
(k 8 13 0x2a45f9b7eb2e43a3197e5875b703ea76a90bedfac5cb092a5f9600d8423019796eea0ef042ff25436dfacb9255225e2e45f5ac71f5cb531f32a4951d6dc7cc56e89d49597eb0973bc75bf221f5a301eb2fd607edbe4eb96fcbc30065923018ad91ae70de4232f196463b6a5687527a74bc1fb1a25effe308ea5f5a737ea5f70bccb1fb1d13a5e0732b469dbfd02468caa992a72de215ea62986caba989284ea0b484a00dfe84803a5eea4a1aa9950fd)
(k 6 9 0x1886f7bc807987fc531cd7fb7c8621e35a0600462721cb7f0c2947fca59f739ad2d00c01b8803719f7390ef030f11e4e4c495df03409272b2f)))))
(br 112
(k 8 12 0xe4298ac35e5947400ccc8b0e0dce42b791d0f0f232d88724dbc928ec7bdb85bd694e3a5e08d7cc3a03f5be41e2061fcc74e40306c8ce2039a30d9511a097cd98a790943b791d2d56e0e9bc01a7dce92c387c78872dc4130c8c74bf4c43db85ea3f50eb861c815f5e4759423de61c9db931437e193a6f7d791d0f2b41c91882f23ac72e437895e4743b07494bd3ee6ea4454384ead5c40c5604919781a48db93a79c300d725643a28726f1d6593)
(br 154
(br 49
(k 7 11 0x98f001c7efbd68576e159525ff860ae3ed4090fdd3059791d47b81d6185b5a122c853290db7a965066a60fd036a62c8143f72c2f1982b091b8e81b290182b18b2331641986965956b7214b940fd9505c1164992c8e8360d89d65cf50d33b773)
(br 35
(k 8 12 0x23c142b6741167c5ff8603c646d6dc0c023b533c3910143f61f4c19ab6a43c86d97866f81aa783264eab466034ccff29d93b76514c0789f986d6fd81b76a69f6061e706e422b7e941b06e448c0681a9c38068184a0b2606c787d5f7114c6a4be6c06aa86c0d02ca8ea0299e58b23c87ba4c031d45b1f50d33b706eb20cc7d434950519c0fd951bc102f613712b0e1297828179bed3e433c90d03ad73)
(br 56
(k 7 10 0xeb7feca3bcb6e0482f731047863b365a8121fba71e0283a0fd0770e6cc31580a1fba60e85a1bf5d4770c0a61cbd45b5a14eb4eb1db765a90ac790f72dc75726082809b50dd6475578fa7f60a2a434c105afbbf30b21209eb52fa5905890dcf20681d7559254149401d6b2ad42b5bc5975050fd4f973)
(br 95
(k 7 11 0x1bb2c22ef8dd8c1bb3b9407e82cae081a1d1921a676e0dd645957895253fb052d401b180fd95c1052a4b7330dafbbf30b2120a5845e0b121b9e4034b2df7762cad801a2d292a5e9ea4a2b5d4ad33650b74533b503695050fd4f9)
(k 7 11 0x494bf816dbe18ac1fa0617647865787ec38e5b7114ce09eb464b2b1e03f40ceb4b9920dc084b7f468a29b38a61543497964c0ea294d72028078a2afb807897be7c81e28a62065f53361d66f4506652ce5b91206a9e0f2c98a6049480929c31d49eaf630033153b7a965)))))
(br 49
(k 8 12 0x1cc388ef3c3e31e0144edc8bb9e0827879bc719da902f3a01a6ec20fd2d13d53dcc05e1e2c7a613ec96c6e6079a64b5710f8f0904be187c78532f0cb22760cd04340fd04f553332f05739513d4e20d0453fb710bc345ff862b63ed42f2ccac5c1e794b4171e436a594252d67c5d096cbcaa90d2446e5983cce52fc94a1e35a562e5a81aa6e21e258ea1f50f89fec533904f58f5954b0d05e720c23e202664b1773b7)
(k 7 12 0x2d0b796dc0bedf4c25db9e414b096b289e75dbcdd480fd03f5be45ba6206dc61a9ca88737c84a556ebf2799b8f2556e17e5bd3a950ea2f6e0b8ed6b8203f65406a5dbd7ddf9847a7fab6540d2ae081ca7a8b8721b6e3e65b87cc4ab501b2b5215cc895ad0fd4f903e92c087dcec751681fb824edc92c2d09eabadf2722e03fe02c22f058973)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 279 (0xa0000301400000000000000000000000000000, 0x204200a032094010000000000000000000000000) :=
  (br 103
(br 175
(br 117
(k 7 11 0x1f2ec2705048884f70a8f8ac23879809c24951c4f70852ca1f23b3212b84550f0034f0915112f054ea04ac67f6ab0904f296b02ec6291f1ae1789063154f5901274b16a0a61f20a173b18c3bae5209ee523a47110b34f7050ec0d8f11905a5376038a4266463a3b848a2d0351)
(br 97
(br 80
(k 7 12 0x2e538280529010ae1501088d86f1ff56ae84617cc85d9487c8ea2a03c4fe4d68e0213a64052580f7fa7f896a50041c4f70c94c0209ead2ca41b0069401070e60a24808e30ccb82a2d24d38d974a5fe4039782e0143e40401088d974a5fd400b58864b292ecbd3fdfec1488a6410f64a45d09013ff)
(k 7 10 0xbd747c1ac3e784e11f02aa60bef84ed45928487a781d73094438f10144f7b530f1b34e0eb8c14e14f2e8acb8121b89e7b93cd05ef601f3f71ff179287cb989e0bce69e9213c7ee3fe2f252e8ab182a334ea668c84ae8225304861b1cd2d47))
(br 132
(br 101
(k 7 9 0x3d8ea6b0f9191d0327e607465ec1d44b964c8863eb5191d0f9450bae6253a8231b3582a129e27823161fd4eab51d0f919c9fd1d7b19650b42d15a369e0a80d76ec6b0da9808bd87822ce2d1997)
(k 7 10 0x231e2128494c3187c91d6622bd80f91f1d73264034cdd94c12ca01ef96a7650e60f707c76fd3c3283ae6322e15801b28c8881ef32baea214fc45dcb3396a3a4c89e225a1ec8f1e201a984e11090f00a01465fc7440cbdd28051b0ffd121b03e426fc09554f730a6365d94fb41109156f))
(k 7 11 0x1ec6461931ce3c1ff10e3c4a601b64036cc7894dac089fdaac0fc69f987430888ff8b511458568e0f8a9384879b23183c5d6cb2c783eed907425d44b0071f98db087bb45b2deae014325325a0a6423bfc53fc11d8a8b76ff638415279a064c932ff6358ded6ac01ee33ba170fe44e5305291540cec25c6b4fe10d629dfdcd6ff3131e01f4e08b9bfb80f73b2fd6f291b51))))
(br 98
(br 165
(k 7 12 0xe5e090536a14852da5e01c2903c4853ba5ea6053566d5d6b848ea0d84a58982853dca458884a4be43e41222053a75f47041a50904d4c3c0ec215c0577d91045fd084a5802afa38a509076101)
(br 185
(k 7 12 0x188bc4e4c324cca5745aa782802c5af89236203575d43658ddcae299784b97fce626baea04e4fafb55403fb53c17bd9984f7f90bc18c3e4bc4fb7ac104bc4c0a0089e1e3acccbeff40bc3dd04132922414fc68c6c43041754289b080f9481f4f0504f7291103eda271e211c4eec3e40f938297fb0f89a9979087090a784f49c4f58134f13c5c895d7505e212d43d3c21a1a309)
(br 205
(k 7 10 0x52a80aed1981f4607f08d9c225a080980e2c943faba8625f7c22e036270f92f055f0c6578b7686ca7279d44f335f7301a5fa910239193245a4010364d5415c9c5e5f6911bed02fb36924c342f30833cf0bd53dd4615fb175feb)
(br 95
(k 6 10 0xeeca470b4de00bda5e05fdb663627b599b18eeae17826c2be118050f918c9492264304d841d424fc43a89f1875130d5d21)
(br 75
(k 8 12 0x5987c90802d6410046ea24bd566262e0a776b1892cc2f5ab1c07c97d8c4b286b3fdc4ace3ec1451af8841301c7a82e3ba94077f1607d0ecc05f425ee0084d94c407c864a5e17ecd8c4848009380682d628dac2f21050b56b1f0210f92f13171f105e1799b1dac224bc4c5c2fbfb91603e268dac252105006ebc701fc21792989b362125fe10acc820bd7c142f05e26422e3668c2ce2ca42f17312be44281336b0262e0500f1c07d19ff409978b82ffb3053109bf3)
(k 6 10 0x90da9cd200617b5c8cb9226726018c20d61ee69132f0f900817d8f8c5d2624cb4932535d084afe8175f00f92f1f6b1f1))))))
(br 154
(br 165
(k 7 10 0x5f00c3c2a8240c064cc3be1d0827c3652d08b8e04a7b8e88a0162cb43ca5440d8280ea7b8b594a40ff53cc34be401b982ae58ed08a5050b4a5943e41b01ee9ee3b87feca0a3ee3b842ca1a32092f)
(br 185
(k 7 11 0x3281e09ef42525e3e01eea820865e3a0f2913084b57714250dd9394a07c8278b1916b4f76525aa2708cc1490810b2bfa87ebf43e41962e8c66219dc0f965e104f7993f9194a63c40b5dc8c16b294ef98c978280f2908bebbf04c6dbfc1b00fb5a3053f906c0a938f09)
(k 7 12 0x3e25e072209c3cc24304b466f708a54741b2978283691244018c868f881dbb0525e5f57e891032f94f300afef586100da5041b03c32bb009382a78b541488061a05f21e862fda8be1497c83691192f0573082090f05ece178e80600d3ccbe432090feb0860943cbfc253c2f83c254206ae85221c78430d911b732b)))
(br 161
(k 8 13 0x2881e1143dc2320379289172841e93295ff384663e6263a81b191263e74346123ee0c97c6617cb58c194780d1933e10ae4e17c24b4690640c94e48120487b8121ada1f225bd8e81f71ff2e8a77187c8bfc911f71b8f650c624c3dd5db4630f128c7dcd6034763a33421847e6a61d87706320bdc74266104e8606d26dac27e61845cbb16121fd603464d60ac02c2123581a33ba2f8de12184b4062868c07b0b784dfc986680f937fb7bfb9aca5445084b08d829135d37)
(br 168
(br 146
(k 6 9 0x2954414a7e7071e2d5f450125fe0e1175f4fc9294dc3c0f278531335b9873212949e0bb9af8788a205e4ce61cc5d3d7f2452aa8341ff093747)
(k 8 12 0x5fa99484f6b1f00aee02648ee9f3218c3e40f1948c552bc3559265fbb01e3ea63841f862483c2b47ab13244478d1484e56098ca21856d00565d0aa81ebe1de441a3b8b8ce4cc9781a2f701e9e65fe168261e9e026137e18efe49eec7177318c22a987bd8a51703fac20e6a7c18a5051dc0d69eb18e416b04e5fe0a04d8c253c27df81f60ae6da0281e2aa2945c31e945dbdcbf078aa8c85a09f7ee68ebf923751))
(br 84
(k 8 12 0x4d444f5f0f637b12100999099789ebe13fc0423270e84c85941ac9ffc3a31acccbcb10f9802c5999b8669e43420944c561e1158c1e1ad8ccc02e88969ebe2845d1fb27ac4f66642e607f2a217c97828ac0daca0a5e1793918c90fbc88760cc42ca0f2f084961ba9938289e086247dc5c4f740374f1096b61024ab691856a6ea223104d6090420f1cd7c258417acc249cac02b98e62789f42653984908ab0904f7309615f01a5)
(k 6 10 0x7dc3fd9480f4f6b6d1f01e3a07d5958bb09f65b5652a2016ecbe3653c841f71586d4f0509990430a2f0beec962845ffd60435fd17f8b87883eda9e2868c4f211f70913)))))))
(br 99
(br 102
(k 8 14 0x37a8c0eede2107093f70b505270840f6f093f307714a887a80408d338a0a14dbc241cc4772f06f256302ea99b938ba5ef600896be10aea69a8ee6118cbc0c6316a9a5ff89004c7929106e3213cd8c1c61010bd9e8c070351b0f7630a6c20228bbb7eb84b1780ec2de2e83d4270712c065c542b0eea2615300cee1e031b68078e7d2c8c0037e7f3c609046c64e0014d096d1349f440c7c73e093f908c9c7ec0fdd0846c731db423276331070b)
(br 113
(k 7 13 0x7c2609845dc228180e04eb80c4c412a827ae09b180bdcfcdbc32125a1e0180fce35140c34238091a99018580f747110509b00c5ea61c6a3c48c8452ff30c7e68c03f30f51f3b107cc951dbc257d840b04e7e651eb823808485afa5864a2d18608e83b793653b18c804b79685faf08b425a7e6220d58a622f938be06f60244c12e8b36be0643c61452d030b51)
(br 101
(br 67
(k 7 10 0xbd9c5b2e1d186bc28cffe5ea9945d70112f5b535ddc17e3e6cb52d2f0f906abe089885f3503d444bc170781f2e17a281bd8cd435a83a7e6312d49b5f26ddcbc9b078b5845f1dd4461a6d7c0d772f034d)
(k 8 11 0xee128a227e67b5102a9eaf066ee5d0cd3d9c7b0484f1d0f9452f0c26703e4751425095b6bd7c010034d9ff13fe9abe0f1340487a80dbf55e5ece078c41f20e862f600d84260081ebe4e7e7ae01f21ea3a0f18abc4410dbfc7430b5c0736629a8b460bc5476bd8c222026da5e2a3619c16bff82a661ea5e0a8f69e6530f6b04ef64d83e40c5a9699c5aa798788af82a00e4e7e62f03cc43d4079381e622d6117ca229936be772f034d97))
(br 104
(br 97
(k 6 10 0x1861ea9a05af818cbd49cd416024c8065fe04d1c4abea205ac66a8600ec47fe01e869a365f01c05841a80411c3d4240c0713615d)
(br 67
(k 7 11 0x3501f6a6861010cc120363130131b610f027a6b5819ae29098d8270b0990f52700d851c20b0a696a882611c23d8cfe9384cbd4c73180213478d04b2f5469384ed4238188d4ce39393626635102e8e23962ff21e20bd53201c6a3b7e899471fb615f)
(k 7 12 0x17c250d68e15336306602510b43c30b587c0b2ca7f63c4d185ad1c610f5f17e40063f9f24ff23a787a801d701a289e6b9ae1226510763a303193a682c2411c27f68a84b18d1014d130634d2d00b09131b51026610f1ec0ff68a80307a79a6b18990f7186940f54f01c00ac4243dc9e00d2cfd80e00362121ee18a780361a58f9475f6f)))
(k 7 13 0x190b42d190b00325112f0a216c60843e66c0241c4c8f14ccc079701dbcbc541d04d845117818b517e4868b683d40601c7eaca66040087d9842d228040fb65c0168863090f718d445ede17ccd42e8e87a80c3ff0fd812350761214d)))))
(br 95
(br 106
(br 126
(k 6 8 0x24212118435626046d602960995ed40254cac050991f3818c5eac27d5a98983b450351)
(k 8 13 0x18c2d1f323c0dcf5204b18f069f88fc89f0906ae9023309989270bb121226214f099e72909601296308c2da594ab81d2b2f076520ec1665441f59874960a25a0105994d351a22645114292d014ed441bc940bc0d8802e9f13162756c63b046c5cd89ae978184222899052d53ca5441fd96852ba0a502355d1753dec42d0d57494bc440ccc53c4b3089629cc4cc1883a789b185d13e705a0a1699844063ab2f54f08e362c4dd583899781944d75d4131fb8c6656f4f2115))
(br 101
(br 154
(k 7 10 0x5f3e2f8bfc14294b54433902369e0c9680fbcfa9480d74bd940b414a406068ac260c9181e014359c0cbddc0104f1296707bb8024162d142f9701464b50c5f284bb160cd7c278287cb81d8d4280a3bb58755f7410f19b5)
(br 168
(k 6 10 0x10aca42bbcc89b7703d536c92143c5944c7726eac5d3bc28ba5f2703c0bef7a232459b132f040af87a9382e3b13511a26207fcf64d190f0ca323357c176953ec3e2c654d4561)
(k 8 12 0x2ea5fb4895089f0906aec59425080a9ef64201f0f270f50b564a05ffc65161e6329442b431d005869415e657c28cb879822466acbc0ecfeca532a23a1780614768a332be2d89965190be9e72e1e62641614210ea8a651d53c64749c4cae8be2657c3abb3e23c645aafe7829da8110a7a699e2fae84cb28b75e2fa2aec580117aa7908011d82817af68f9876ca0fdaae800b29fe724420612f57f717e9d800b2c282f68d817938f8c92f53b17197b35)))
(br 102
(br 126
(k 7 11 0x11b18a63208cfe423270c54e5c2300e26035251fb9700a0ec646bf27f60260e23630d42d4782cb8fb83f604d74a20e67024010382b785d910040e0b2e012276a51197700165318c69646128c427cfdc94190f9b04a197e3650721)
(br 98
(k 6 8 0x1d60cebc6cc5096b580533c100418b1afcb4401776f03cc3363023017765177444fb3283ccb65c631dcbe268bd8c9417818070d135d21)
(k 7 11 0x686c099f01a4a3f20686ece9710ae850c4b262c129fd932eede21050de1e6378dfa20bd8c8494610878c0125ccb321e606414b53fb0320a3ee5a00424962f8fc899095d004013fd2f8292a68119c7a24ac623d8c230747dd9411f687f60ef697a84b329a320c64a7f6de11896025f2e9087c9a8028f04fc5cb92af81e623174bf440f17945dc2f17c2f63250c2ca635d2103)))
(br 104
(br 97
(k 6 10 0x7182a660579c14ad9280b935ef8c26bd9bd3c30ad85684cc043318d440ca382e662092b0af8008a89811db44c541c2cc0c240713615d)
(br 67
(k 7 11 0x28092f5006357c052fa6828c781e9a0a4b01e71a07cbd463ed4c93af9a83b5101f3454f1304a4551052a3b7e928822ec2be0600413b5009878849288e2ec2bee723426a22671cc2130f0b)
(k 7 11 0xcd7c00a683f23084d757d14177b7ac016951ce31533143025287e7b5358c0f0990f34d03d6c5ae3854cd7c01e626029a10584135d0f01e0f307e71c9c1701e064ac2018533fb0b135f4502a6e00ad74a150dc0ccc58ae93e41e6370331527b55f0133ea1026863f25aa34250f2d4cc15358e2c150b53443288154f1363174f616a68c2130b0f6f)))
(k 7 12 0x133ff4fb78168f9975bd3fc8b338355d13c355dc16f2f05c130268e3f602633b89e017eecfb5ec179c040197bb92836044bc86ee1420bce026642318be0443c1f905c0527f92d3afa285f73d3a858e2c0d80742a20140c02bb85f3b78e747077038b07c91d3ec01a89857c01f3828a2610b19db)))))
(br 83
(br 101
(br 165
(k 7 12 0x5e7ee0069d072e3b86cba3202aff80069d069b2e03e43f14da74283706324b9ae32bff9229d340446c247d411018cc08bf4f55980a27d040a9a6f7c900cd61760c1385098103b5605052ae020480a02c789fb80b96ee0be7d76262c065d4340d9485fbdf8c86bd8af2f0555d640ca799d41d3f1a715e143b8c9348103abc1d18112d04c670688bb853610a50c03d90121)
(br 75
(k 7 10 0x3f726c4800777cf0712bfe2d5ac8320f9c5c3facf84c08ce45107cebfe0560cc68c01e68225a08b387f5bf338050f9048380a008b8f8809808b826fcc0149c3d4688f8c4067c216b4621ea18c180a09d11f71521)
(br 185
(k 7 9 0x738ee9a00a5eca07f20a5eee2264877223b8ee2c1ba3d701fc97bb8883f1cb45896179d8ceb813e70fdc17d6ae908aaff811056b81511ab0446c08455aeae04c579c04e70bf5cec109460f54db304f5c07062960490a0bce022a04c3f9052f11771f3)
(br 195
(k 8 11 0x15c6b8c9cf16762680899c09cf22321794403e78b05e4311212d13408c086f71191190cb891707ef061fec28490a1508c8c582a006125e2242ee39c0c221acbdcece1079e0c3bb5cb85a3b998772f700eb80d77111907705198180699814b4442a42bfe09f6325a1ae5a823f61df38d701444b4ba019d9783353069962e0446447c5c48c1858109771fcc2188a7d822008ad68128896974177733211f5)
(k 7 10 0x68b37705036b817036b95802772eb68056f7015343381f3857cb0cf3285c173d19ce4d970ee3bcd83fe4d2d0303677ae0bc488dbb82888c8060153417068cbb87609a9e68a028c96a883602e080a9a0360a22d7018c978069485c543303e71f5c9)))))
(br 113
(k 7 10 0x7399c6b8d8ec3cd93383c1ddbc3bb7a2d7fe7c3337d714c460eeca1fb1d071dc3c2d5c39f8c614fb0c2324733184140c0c8fcd16a3ae0bf29375111001637715d84a2075dc1d99e70b2d)
(k 8 11 0xc20587f9171f3184fd4471fd6cd0c058ce669e2a3600c1501c681c4c0389b0ae8c209a941f918d3c54150b9fd18664612b4622a660200ec616138045405938ee2a3e625c2ca30a8ee2d0b1f31f730c5d55c18020604d745928e9c04547e40f999a0c331527cf6b3004cc0c23014120e166eae08807a83d1cb41faa380f250304c553eaca307a81c130cd3c5a8e1105f30f933151b0032f1321845dc07e45414063447c8e865282a0ec25286e1f9047436d4f15d90185)))
(br 131
(br 101
(br 67
(k 7 10 0x34120ac740247f85e65061b83dc5a84a78c2990d4d09b65990bc7c2f13393ce7618724618b377b3505c3e22444cbfc6a0857b9b270bfc4cbc1baf87b2ff1361030ceaf17f8377b04c038d5686b2806ee5eb511)
(k 7 10 0x1aea9a1982f674dff3c900dc933ed01d9ae4afa3c1f51b99c59ce8f01e6e9b46134631239da57fc198260fb4e7167361d09811ce291f7009cd83cc60c268c0e812df70269214f0b5370fb948111797f83f503530aad5040a8993e0722044bce739ecce75f030bcdc2f2679c275f3b3597))
(k 7 11 0x241c0d83802030328e05c0d150587340326cca328022a9e001653f527d8392848176906812750e97f80abfacb8fb801250c8fc8ca9e261a82c309a8181321a7ee3e66a2ce3c7e53401c7e403354fb6882f0397155701f5471303813470010909a3d886a2ec20663ea2a00c2426c24a07dcbf171308e260e08e02078acc0c240713614fcd21))
(k 7 10 0x887bb813cd6c443d7c4d045dc3519c457c7cc192be0a22d20b43cc13af9a8be671dc3c078296888c8151b0eb37060be223a9b45204665ff6702a0a0d97cd65c0283d49c1593944d405049020f33cf98270f3111191a48209194275f9811276519dbd724156d05a34f))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 279 (0xa0000320400000000000000000000000000000, 0x204200a012094010000000000000000000000000) :=
  (br 103
(br 117
(br 144
(k 6 10 0x67f039a86e9e1a826cdf8e0f141513d1c9c376d8155f16dd3968d8360988c6f7030d0d7a507353f26c1a4db3c11eec54039bd113032c5d29f813019fcded88e09c8f1e67457f17)
(br 136
(k 7 10 0x3eb8d5c5a0641e0701eed1c9c047b65a7e062af8a08f6c1e5a118c5996ddd93a38280e9fceb87f25d93a39d82e0743e4d41736c151c08ee61da54d9a9b60a7e3e469040da8f3f22d0525136472fbde8ae47c7015876c6d18436dec7c97c84e61530f03)
(br 146
(k 6 9 0x324f47271f407a72d0117f27047bd7d2d051765a0ad1d5c410b815fcec5710415be9fb8563f7533a80a768e260dc2fd0ddd09b452351c3c414238f9af47f0f11703)
(k 8 13 0x3b481d3f888289e3f89e1e2e00f83bd03c47140f2d051f15c4d888174f04ae60a8e0545cbd4c40a8b84a23e282ba84a2f774077d530a8449c4c239385a461108f32117f1fdc65d938297f2d37011b30da8f7a0a16ed85afe060180a45cbd40f92118a5b413766079201b6c7887c8172f56282e0635c5ebf4c505c0e3c46434d9806da66878a98521145c9e2ea08e8b5ea5ecfce28bd4503bb1351))))
(br 102
(br 84
(k 7 10 0x4c3abe83a82de609c4c4116a88032f7328ad842b17afa6b036f30f0562308c1406de7b601428b4f687b8178f1bb46f3f1055500ac24b0d20aa21bcbc4d2263207b81ee6d0534b5928763d0ed46320cb4851908682677426597a098e8cba8321a7fd43dc3f06f2c343d1f807420372346320a9e609fe06a2029f577321aeccac1f62c0d2c0a87c8564e4113e3d9)
(br 92
(k 7 10 0x1d2f16500a061b65d08c277314ac6b030c2ca1586d97429e65f20ff1c06c173c1faaa86c375ab5f1b281d750d87f9742a66381394afdbf40bc78d25ac131d650bc44a00c14fe84641ff687f9600e0c833f193d)
(br 164
(k 6 8 0x6e260d4920a5e81849316280c4d443296805351fe28fa4e509940dbcc3f03f64f105750197adb2d4b)
(br 172
(br 44
(k 7 10 0xa823bb20d20e9883b5bb27f8e12eecda07e3751c5496d87a1e8c821052511316ebb2c61320a1086dd9b425ebed803cb0fc641521d912cd7517fa103dc420eb68efb625bf956c54908401138d806d200296075f716ec15ab05d965)
(br 68
(k 6 9 0xe33f27d89826c20fc4c134fb63a887a3504f763d339678e7e1f87eea33b7978ec85a0d6acc2cfd6504c35d91d04c55751685e23fd9bb4b)
(k 7 12 0x2b422d05a3d4b3387f0eece3d68d616ad209978f1938b3e313ecce0a4b2d1d824a9dbc323659c191e5e208b3f1a16f15d96509f64b63096d60b4436742fe025d96b6306d067a184bee960f9e3d0d685a49054ce4b6fd14496d6ca9fe007b21fafbd09940a86f646c97885410d09fe8d9a1143b26eb58bab04c178d0956caa2dfe9f6288de6270aa9ee62b79cc862a7b9fdaf44ea21f201c731)))
(k 7 11 0x4c6cd6144be431f19ff908a26a0998c21a1364a24b1d2f10ac508c8f496267e68813a1027437635b68ab132bad0840a89b7e826036b6504c5ebb8156507e1fc7cd582aab4fba113d900dbcc016ac4cc703513153)))))
(br 97
(br 96
(k 7 11 0x24d69c64a07a80f37314f124c2162ca254bf18de0c5bc4acb4e6a1f22f5441ff7d1840c0f81e3e6ec30b2b343e49b29ccafe6254b832f4bb0143e45eec90d2d44078284fd921a5bea384b07d088f90092c71b19c742527705252f1)
(br 90
(k 7 11 0x12c4b5a898266f302e5e97f89a892f14173e88eff62ff096ff6360de6460765239fb8652514c11194931270f60faaf13fb7b3f1690fc46d7b23c133f11b11c29df50ca313f994bfd9b4169c0289b3f7473dbe8d46411f1db415654fd9)
(k 8 12 0x310352915d9092226c8a8c22cc17640d3c12dbc6c04594949b6f050110d98cdd3820c0eb411319b19044190285c0d3e3c68c7c8f4322181b6580cc4064fddc64e029c64e26ca3f98411331dac1b3682af8a7ec87c98e1f49c7d03611a4413709722056b02b270f50c455f46504e1e2dfa0f8378b273113d9a307ec09cfbb68265617a9613d90a29e20706364fdc05191f8803bf993803bf99389f1b28d97b01d2c07aec8540f5113319b47)))
(br 142
(br 67
(br 90
(k 7 10 0x1b53295e8980b8360a7e1fee93622278a017140b8980b8a1f607dcd717132f4dc47054f1750292f108d7e8119b21a98ffa3297f86cdc3eb5a5811a10fc6c149c1f52cdc994fe8fc1b8dbe938053f13d9)
(k 7 12 0x18e9203c47fc3eb403dffc11c5ad06c9b1131130c4098d907352c0061f38e0de6c788b61129b275364eaf68a1efe6c80c018793c0f5739f70bd03f149e2ea20ec898029283eebd4a54f1038336411099380d94050180e9607de3ec2f774223ee5ee14d3e21e639a282f7bd0a68747377626620c283467318e8a258f7f47))
(br 167
(k 7 10 0x1fc031ffa9d1e3c13c0ecc6f052d0296f05015fc1d2704f6fd94b0c5531711ef44d8c1ff0183727018065f29e63f91c3aa61e014a40750765fc0e8b4a417414b1044c03e524b44f8f03ad)
(br 187
(k 6 10 0x298992c133f1022fe02ea657add8992cc7141d5d92c9c7f02a3a47370414f014fcdecb4713d9014b18ff9b8373f91466be59b8ff97c8184a41c6fdb37bb0dc43634b2d)
(k 8 12 0x4c5c178f1e30d4d2098bbd8d2177fd0dc0a9486e09ac83505a403ac73f2055d4b69c13cfc976152d4f0501141408fa1ad211e3dd9a713e684172c3dc0de6fbb42069f847c83ef1792ea38d8c130f00c1498dd92e0c0d6be4fc39d7cc58af92ff12f1968ddaf90b36daf94f345d0b78284b375f86a0980f74fc031703ade0eba89901dd92c39dd92dd4b417b40067fa1a7fd3f04c5c2507b5ff3fd649e9d42ecfc49e65a23a0c6fd2de303f7af78ba16f05cb55))))
(br 92
(br 167
(k 7 10 0x21f19b23e8f80d3c4307c37036f313f64036c97ca7980f72511e0b9e0dfb28e0de0ade6432d0163f8c09e8d1c860f80dbcc01938dc59d895eca7a9847310c50c1f01b7981abd807071e1a8e8560d88256371347d919)
(k 8 12 0x7b9423f07e5bda029f8aa87e36488fe36184b43b965f209c74612d3fa98a11d3d07fc111f02286fe06e763e3a3216605437f03655bd2d0fa0a045fca41fbd1d770ec361102b3b01a3b08eb6a0749f6104fc1d9b5547d91d4363a8888327d8a34ff7f47611d6d40835f67fe1068d3ed1f663c420cdfb96418ca381edf4676474f42297b87e3611006fe3e8fd1d842f106efa3a20936368fb204efa9b47b55313))
(br 82
(br 167
(k 6 9 0x962d45c4c1312c6c6e026864b8fe3c512c9c0156d1ff1f4303ff76965a0378e0db2c78150cb8c6c0b5c76776239b82805055662f11bb14f6fd9)
(k 7 11 0x1b2967f01f82a1e287dc5751d83e051bec8e84be3015da1ee364bc41f1d414fd545e9fc9b637b99b2dbb11ff258d9684901f199b1ff0dc781f290fc0f3c503cdd4079e78324a4e9613da83f3ee287ea617894ec8e87e1bc3cc6c0503c42e4f0f4fd54139e89ede37da0e6689e879d38e7c636c6cf6253fcb244d93e8270f141ee829b65aa29a2db0f31703dd92b03cf44d745bd194713))
(k 7 10 0x7f06cd7362590620e7dc7c4dea1e65a294a18d76826360444cfaaa0a6d914fe0f92d54a4d63a045fc130c52c22ec81cd802a18fa278a5e87dc525845c54305751d84daabd80a7e2f1d91d19)))))))
(br 102
(br 91
(br 141
(k 7 11 0x1320d46cac411fa8831a13c08981b266fd53cc56159886919408566b8a00cb47a5ee8e23ee0c3b8183f6265ee0986a7a772b0f0bd131ec68262d3bc08566a06cac59959880a98599abfa8023505c260dd9c78f181b671a869761b47b571a265544ece350d4b33107ec558fd98dd8c9b36d010529)
(k 8 12 0x106a461a904da1f924ccb79807e6eca66414dd80b09764c88e3414927142d0b524b6466aa21769e2bd5f1788520fcaf908292d04a42695f6f30ee0a1717e346aa20640804029788fd48f3f6408068501b307ec2fd9a2c208fd8cc6a887a1fb04629631ec683d17036f604bd01b51300fbe2afbba80c1b1484c7e4169dc076bc8c07d82949f99aa3a8fdbfba690607ed7dcfeceebe16909280b49feaf23b36d5b4b))
(br 95
(br 67
(k 7 12 0x1df144f7e0a3b858980b85898ee17d8a466a0a3b81a882e059b8be760ec6c2e2607dc1f7cf07dc9df4290ed04d421030561011edaf9de7c2f9a84616363b91f6bb084ea7a5f315ddf41b1e97cd4145f059d8350285d7c0dbcc7711f8cfe01ffbe82e280c4ff0fb1abdd19f230f305f23009a86a0fb2f4bd5ac010d53fc65b0f40c14940102dd580cfb584c7703d54b)
(br 97
(k 7 11 0x103d290fdaa8331fb1ec78b7834770957ed4061310fda68d868665b09a7ea83057be30be062047b565f1ec044c12dbc25b7c7ebfeb8cd119868d8a2030061a973e1a801133fafd8cb374fab78777b0d0266285b505a70fe1607ec041fb7733a1)
(br 73
(k 7 15 0xec131d9fd82088cd46c2580f90f67ec6cd51625b39f98019f4286a62bf27f600236c25e207806b501770f40e8fd8b44d3d3fb07ecbc4b33e99c7f5a80bb8f9828379f06b121bbb417040192e7c01056b17e3f10bc4cc3d40ab08b62d4b0107ec3bbfb0c9052937981f3a20158d7e4fec3b2f1351ba70020a3b03f11b055f9077825e206cce010577a1)
(k 7 10 0xbe8f830dd8ca718c637b3a8ccfec3ee2e182160042c3e45ac61ddd43f6cf425ab4417f149652268ec2da8af9aa360c2d724a4da1788ec3fd5f8d0febd4b5a8089a26f1a9cd58c2fb08bedb50b7980b77b56705))))
(br 83
(br 97
(k 7 12 0xbd919265025a3798268d07a99e8c0b32a0c945f33d04d29672dab0bf15ec826961ea190ad9c6c01c087ecbf33948bd9f2cc132892efc3d47f098c91bb86515ec98415ec826c2622312c5d8987e584598190a4b15d92901)
(k 7 12 0x1f42f64edbc6b9aebf2de36338ce0a89002160ea2c0d81831fd9e8c3bcf86e6c82aa829670f70ce010b0cf77ae36df96008d927672bc4700a065207bbb3c58021deb83dc01770ce8e338042f65bf041b87b87d371dd2e7c3b858288ece02ddc3c3642d941fbb3c46fa0303cbd230b833d19db32c16b1a680194d69b2250743ccc400c2cf46f3770f198f))
(k 7 10 0x630034ed66c89fe6cea8d803f8d557e4360a008fce59b213ebc6aa0b161a41b004c43385a706c644c1bc658f0105014261b8c8db08eea2002de00c7f181b4109d38b69f0086c642d1f94b21))))
(br 104
(br 91
(k 8 12 0x1b438501cb4258d82d0147bb385d904eda9602428b413958d85a12a5869252045f6405f484178ba807550ca3819b58501f7334d11c2bc53a821b58501f64ffcf4078948c77a2389ecf53ff09c05b52ed0c6402d3c3c8513b1a2c680f1530ad042b01e33f62b5f318d16f60459b68a4960fb83c42fb20e36056b42b53e3c0f30a99a684d752b7642b856301130038311cffcf44d054bdc31e582a9a5e97b97f93259af40cd40e5a20816d225919063106437a787ed16344707131b51)
(br 95
(br 67
(k 6 10 0x1405350229fd8b8144c2c004c61e6268601d7c5f1f17c2dbcc631093e0036b3e6a098bafa58054d02c8e7a118144f369b80ba785898d85e81a280a4a16c0c17130b5f51)
(k 8 12 0x12d6c66062b69a358edbd4da3ea2054abe1f5036664216c15336314b12335fcf171bc289936b16be0b76a025aaf9080ff6d57e2c7b0690f184dc901e6252cd9266bf160b6d6c60056d35bf3c143191e5fea20b54d6b630117e6e5a96b0200f145b51325c48b805954b325c9b5055f05a87cbb596aa1788d8985a3eadb58515535906361ede04a020a2f5036167b6f408170bb5214f))
(k 6 9 0x14de688c85a038a34a8e10ada662a1383e1ea0986202dea0f805b41f1712436c289de859086f30f0d6dea21a43f2191b0b626026e35b054b01212f1)))
(br 106
(br 91
(k 8 14 0xb4031181eac11828d8065a8f8086cb18667b0a3081cb42d10a0a03ab0d8b51f0196a0a02425200a3c01479881fb2783f642578b1d5ad81f0a1356c33008fd90a4d005c7ed6eae2d0a429e00ce187a7c2842b67a1483a4e016ad6c1f03c2b1da83f5c50021d2905c1c1fb408063e43d0758cfd6ac0646c653d0f01c3ec70bb226278f4098c8130c8da78f6342355811051b3505b0f12eca47ea23130751)
(br 95
(k 8 12 0x3e8da7803ad8db080a0321f61f42e16036a00a18f8b64d3e81f7ab0b0a833310bc56d844d8c3b0b90a3b1b03b558b0746414168f83e860324e9e2d6f36b04d4f1b215844c3c5b0f403b780a8b89daa7d580513218b60b807cc42d54153ed404612d4140505d124d4f2140727dadb0898d9093e01ff350de5afa164613c74a46c0601083d58580c5c2f11e85e2c60ba78d898c10da786ac607714067a00d148b352d0551)
(k 6 9 0x1c770401339f03f3e3209b48ab688aa469a1500d89c08c8ca022203cab31130148c133e8387c2d3c1300e260ce9c6d8c0a70513b533011841fb52d2f1)))
(br 113
(k 7 11 0x1c628916bf4e03783e46f2c4bc1d703ade0f003b2c616ee01ef82258deb85ea2e580fa86a2e085a8d08ab6f33084b910020aaa004146ddc91038d4aa1b5108c06294d47cc25117a1a003764e7f60a41b7b4a774b5f3f)
(br 97
(br 143
(k 7 14 0x14af6fa4e560da66fa0701efaee6e2f8353f90f2081e2377050040296da2dad97d0aa0a0daaa0a174f5f0055511bebb8f80a13d6c0549e118ed7e87c87eb6079eaf9c082b36d0817b9bbe85c3d41814687a805a78daac1c2f14d89e1f8d97aee1e0d8053ff3d2fa38c82a070113)
(br 141
(k 7 11 0xc53c041fa31506c1ea3d985984e1e22e0e160fc9b4544c0285bb88e0b988533fe5db2c1f6d04c022eaa15802624e07c0455f40f51c350f2b1662e3e0575a07bd9e933561b18c5a166f71207897df1ebc04a4153184719039e81531011301e14cff9ff8010555773f)
(k 7 10 0x171289e661482399be9b8fa1513a11dc1ea38275f31587899f80a07814fc16ead1c0f684dc061efa0ce840fc012f12d2503f2626d0f050b41e06520041d361e83f8c97b84f17071b1cd7d1c27ad8641ed580e15058dd085607e57c7b66433f0f1361)))
(k 5 7 0x6cfc04d3c403e787b4f0fb33f0058b73b55f)))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 279 (0x8a0000300400000000000000000000000000000, 0x204200a033094010000000000000000000000000) :=
  (br 95
(br 132
(br 102
(k 5 9 0x460958c033d2b003636700c640acd43e41e6019e8b6ac109a82419035d99)
(br 111
(br 117
(k 6 9 0xab1601589131703fd090bc5a28ab091364513175fb7b05c351f82b164eb12f50fd42a45a347fa8a0704eca15350d)
(k 7 11 0x990700f427e26422264457cc3c431f59d5b411838b054423f07fa1a18dce27023f4500b320e7a099428a1182a52811431a204fdc1521d0a6b1c587d88126a79427510d34754f450151aa1bda8409c09027eea14d631343e2269241c1329ff028a7a0ff434813da69027ac63ea06a84a106a86f650a6b193c813d3f0863d7b00c0e3d9a8f434278174f8b138121ab))
(br 106
(k 7 11 0xdecc6ada2b00d1b352911e4d1fd981d084ffe96521f05cacd415d59740c9c1505c1f65d08517020a93516cc0788f40b878881312297aa7d58898d5d03130131e1686afc11e5ee069fe87d9d4a45d034520d561b2cc01aa86ae9a827a98480d5d038111)
(k 7 11 0x3d4560a5c1504c5a04ae87b05bc1305a1f622320475ebe0475ebe3ea0f7041946a679b27bdaf9f87b55b18f4094fa83503bd86af8598683b023d8d8ffcf4048073eaf61e86afcd80257d7edec3d8f6ac0d67cc74b6038d4fdc077b5f0d252185))))
(br 137
(br 162
(k 7 12 0x4f07991d7c7f5142ed08bade478df9a1fd4507a0bcd248cdf842893247a1f624abc532fd054869f2109e93eac3d0a62b16890061b92be0a47dc120262d922b9086aec6885b31ff4241f6048127a0fea7d5c081f7043661f72f7471677a0bd6f47dcb300d7f4270840e34154c1f72901)
(k 8 13 0xb54c0749cd48b06f351ff2d22e1444a421938a6640fe8e8408feb18595cac0ae5ada272303fd5f2709c0fb9a843670a020e1a8421481f3e255e29ac29b66d9343a06b35b68f4a5fbd9809bf10cbf4d49c0f47f59b4a336948c2e641407a318fb36de84f6d0bab09c3dbd2b02da5103169e211fd052039a10ab800cbab92859808fe842aeca07efe6cf1fd214fe6d1cd2b9ecc84232ed83dab2cc04155f1fd1103))
(br 144
(br 117
(k 7 15 0x1ae341705ded7ec149a8fc0c67e71a29158b0526a57c5d897a97a13148312381c686816cfcc5b1067ea8a20dac953e2c5b07a9097a0c8035b8b3f310afd82fb8a86412adc59f997abd82ac5de8251fec59920563ecdb167e67f603c433921497a7fb174a210d22e3f341b4feda2320980c6d5fb1d4b3251f8690ab87e01b92328b0308c8d030bdb)
(k 7 12 0x47a483ee3ff0de69ec684ded0ff405ea527fa4e1f613e3c3fb571604f154509e5e207d93d14231483ee2e34598d813566a92de2cd6c921fd06d0fb1bc6f34379789142f103a9f3571692018fec689b1817bc68644c071896c3fb5613c1a5b491b21052c202f1198d63130528d0165a5ee32149ad58bd231485ddeea852ca3f604a7cf4bd2d1b57))
(br 134
(k 6 9 0xa4368d804d47c0da366a3e0d47ca437aad3cc607c231666b796848783fa1d02b7b5586c261401e159a363e4201f61b042a603679a1021f1012115601b3631fd13)
(br 146
(br 162
(k 7 11 0x5f0625e20b05c1753031919a9a63029838b5f1bd42420a73514d50581f603ed5d4d5606337e02cdfa8e17d1c140bc6bc51fa212178a08558487dcbc4a44707d91f645ab0b2120d5d038d01ff630fb3143fe84a9d58828f1068829e370214d1c29a38c67ff14e353e56cb32f54286fd170301)
(k 8 12 0x17abda24422e2953c40a97a815c114cbd724ff4421a479661bd40f2435b60a1b10abe0bc55c15d0a67229fe86af818ae00484115f8514c17ab0305290a4d50509e65ab19429155f036b00d56018291b852102c5a00d945e96a98da2f56158d8caba1e00c6429052325a0a60cf6ac57caccd51fb05c1ff853d2b1b1ec01858c885755c02eeab12f508a7bb71203914073f0d1578919ed0a40d0b8593fd15cd00d3fd151fd8b1ec070d215f09))
(k 6 9 0x5215e642400ef455968749c1d2104206ae52047db19a81d580ad8d540ef42d07c37a8a4bf05ab0363276b6f3))))))
(br 75
(br 111
(br 96
(k 7 11 0x39d7fe5c57875362c4da36e826b1b5835af5e918c0e5ee706b2f153d1835b2d3908e71aafc8e93173af98120e9adf600f158339ebe2d4673cbd8c080aa6b18b325b5967ce8a178040285e2c9a078ab18c3472141e2a8b474214896d62f69)
(br 97
(k 7 12 0x2f86bd928f9c04350148917e0aaa6b561aafee9ce003474d2f0e8062f35a58471513ab085e7130102f15a726815a7056dfa9a1ea32800efcbe9c54650a7130f154d5f303826d91aa27ce02df70204d1609f64274b0f503d5813d90169)
(br 99
(k 6 10 0x1623d2c4d32e0f5ec4d693f0622a812280931070622a03e8514090701eea6048bfc1ee2a1781ab1a57cd901a3)
(k 8 16 0x1e3feb1631663826c7693f4d1ba5e7a0bce7136d0819f3039785fcf064b83f5027125f17d600b02cc57e684d3169a4b852d7461cf9e7e7a1f625c3c0181227120184e07040bd7deb41b8bcc58c0e99704c60077ef60bf3f746b690f9706bba693feb05e1ee0a43d4eb456b739ce7e05eda65451143c4fb12cc58e868cad0747e1e7a0bc7ff0207ad180f8357bac3109662ea7fe00f9ca12f9f8b026d27e9b560f8c626e900c531489f380869a31e80a4d0d4f6693d3f5f15))))
(br 99
(br 104
(br 60
(k 6 9 0x1a4fc0435184643ca3186aa170ab7f481f94d869a364c98404ba4237a3c1a51c158f8d4b5f)
(br 160
(k 4 6 0x6424160781ede63e130040f6103)
(k 8 14 0x12ef403010c6dec70c81647a58d20fdffac826408f9b297da6f35f3bb04ca302dbc093f7f5116bc0583eff202016defea8a1788cafb89a309788134b1bcb4fc130b5f30f106f3d5f04da337886ff2020f83821d18797d15fd40122d78099387cf4863230c86636f0a30f525c712ebc691788cafb886134fc095ed8e8c078485e2d65f6f7f51bc0245af9f71bc0f8f90bc464261bcd6c7c5f0b08a7e67ff0d5643f058c6058cabcafbff8f50b66a0b9fb8d4b5f36d)))
(k 7 11 0x23ced6f102768ca68989a01c55bfa40fc6c193d26b48196ff03936040c8fe063c110623e606ba7633189156f2f0d27a0184adf60188cb3276904a5f71e9a42018192d6b17a3e03090d927dbac6c641f97d886365d451306a36251fe4f4ba420f8bb3211e5212031101f7455d0114546a05bfc458f1b132fd5))
(br 104
(k 7 11 0x1a401a3c425bc0988206131e20425ce12cb4ffc0fd991a96026044c6c7b5691e0a13898080571c63462d1b1647381cc8ad1501c280d0859b0818026f31f00c0a8fb80367ce26ba42268291bcf3785d0f8f2f1)
(k 7 11 0x33c0f8f23c349780e4797928132f5d3f5f1a46e938d5ec7b0bc0e012f8a9282617dbd9e85a0bd8ee7030136d01928ad588e1102961a3151b00192d1f3803296106d1f15d901a121026251f14f98e12038f5bc5993b48c74d8f0bc0263eb40c049789ae8124d0269b9e6f2f149))))
(br 90
(br 131
(k 5 7 0x17c1308c121357210265e02436cc9a97ea846135793)
(br 117
(k 4 6 0x2b81f54d1f8fe822c681c8f25152f)
(br 96
(k 6 8 0x10a420a4845e078bf564c992587fcfb625c42d611f3897d21184e4bdf81ca43ec73cc8223fe7393814b1b5829a7e94bab1fd)
(k 8 11 0x1089ad56d84b176aabc9825a68296a87a8120eae3fa09b463fa04e47254d5705f6e4c0fcbc55c491ecfc84134fd55c1a8f84f6e4c6c57124493f210313f4d09a7ea0a7645e4aae15edc984b4d03d55c4d10e8e4c65194869a423fb56c605c8adb05f0235571144d14a0e12de2b8c87d8320663cbc4210a4b6c05b7a9c3217badec197f5571b9302a520a6521e930255e8c9915c5b2129098d9975193e5b21e7ab1fd3d))))
(br 80
(br 111
(br 97
(k 6 10 0xd5ba0380601b7d963866a17810470f51303d40e5e0887fc038dd3ec9cb4ffc6e9a84b29070d4af810d417813f701da58c171a852170f5013620e7b56238fc6a148bc960ebe0186b026901)
(br 96
(k 7 11 0x1029a0bdcf060a41c3483b1869c92c5fc515341ce7eaa71545a1a30127aeb01a0f12904e080f12939c042900affc48293fd1a9ce0392148068ce70e7ad0309813f2040e03d140e0a91429079fb7f31ce061383ec34e0936aca72473d389ce7030197)
(k 7 10 0x4d633f0c62602c023f5be73d2bd4239c04f43d0384605bfc9ce7a032eae268435f949140f46035c9eb9700f47424b8fc45a34dab0ae13973b403cbba8069ac6149cf423679cfc0fb94a6d1808037058c308793d18694d3f5f15)))
(k 7 12 0x8f1f80fd898b534de0f4fc135d2b4ad259f8c214a0d2cbc4b48524694780d0305212008192a5c014185d070180bba8e038d9a70115a1211ad0200fdd7ce9dac3e58dbc6ba30360180b0826ba425e2ae001d997016d206327190085ecd0ab83ea738221ee25b4835d581ecd0896d9014d97f5e73f2ddb))
(br 111
(br 96
(k 7 10 0xbe086c60f467387eeb1550440f61152f50e2ce701f3d4e7a70fa9e8b1e3538a7359b154bd434d034838fa8f98520290357cf4e7a421343c42089b4bc211a62c45d88bd8b4d816b01a5e03e797012be6025343d37d86983b66d87a9a8d273eda281f99073f)
(k 8 12 0x241340c17d093634562c290704b0241a7ee9a42108b84b214312c262b560865214898a805b687a8520eae05e8a3f750bd6c2289856b9d144cbc5459825b482539cea75f9350992f09cf98052f1044f9c3d46107213ff006425703dd6c28069642572903c210f5228990a04e7c5241303c0c842357e7ab3d0d27e18c7d44b179e852034d9a4fc540301c4de1abf04039ebf9a581e110987a156d2f215f))
(br 119
(k 6 9 0x640ec61bc24094f94fae9b65a7e15d74db2b96c790a428556157318d80917f92824a5deaab54b42b0f8122f135d21)
(br 91
(k 7 14 0x229a4072657a7fa03b4ab8120ab2e3c4bd176b4973e0980c1bb30d32c2696b7d814a73072d1e29eb46696a5b7d8681b6315cf4bef66a057cb0ffcbedecf4ba5f38e042f9660ade53b2d2e6fb0d01fafbcb17d97decd43d416c79428f0be1a0525570f6253d8515a5a5dcd19052866115e641c8447b18f4631ee68d9092f81103e72ddb)
(k 7 10 0x76f7b0ce680eae0f40309bd89734af1e1787ab601968260992e680f5039280632ae420261e7a02409ab04616367aae2f49623898d826ba08efe6257b04af663ab1468e6308e5b7b3d1b85015a31b04cc3035d5721a1))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 279 (0x22800300000000080000000000000000000000, 0x40008808880088800000000000000000000000) :=
  (br 121
(br 112
(k 7 13 0x741ddf6683353fc565e7960acbcedc00c381f1b0b0ad0ccd0045772a2623a8ace90ee682bb7e119170223e48c390e433137d9a325202ead0e0e8ab34872f3af00686002b7221d87d50365f58d0a232b77504187289d85f2463a08d4734559c8209d6ac3a72a2012b57)
(br 104
(k 7 9 0x5ee795a180e6f43a568636ae004e4009c8b93ff2285e6aaf25631415bc8781f1c07331fe90a45c8b5540fc5545c0c0a022bba4411d0195859292245c7902e29bdc50f0a5291b0d05c1d29433b51)
(br 105
(k 7 11 0x1424f3051439e749593cc15d9ce8b91a74958573505129355fd17c8ae0957efa45e2704041755fd2b0d00427c80bc9d2562eaa078c72957a893a0397d8392bcbe90513b118e8068ede72cad5c6cdf0172bcb0793acf8eaf0e91f8812cdbf997d9c9ecace11d57b7)
(k 7 13 0x4193bba90e3a0186c0256ae3043607e24f65bc80cad554427b96c4d0e4eaaa2c86ce83d44a400f49d23a7ac3c1710e2f43820ac3f2d5465f4805c9de47656a2360ac2b0af4544348214415a898baa843d34cc77d50030e753c8a23a0750f5bb790083d07e2954270d512b57b9))))
(br 105
(br 116
(br 97
(k 8 13 0x49591f1068055fd0160b1ea2182c5d7c404eff20a360220a36df55f11920a27af8e784f5f1556f11c02c1d3c3c0be7cc0153f5edbf4405474bcd8494380217a2cb820bf4d412027051e0bbabd84dafe85fa5f2220443c09070b05086561b4e21443ad05a7817c14786f1bf0bbabd8172b0d07c4901002ee16648bf4441494350680d8397e8280b21a780a32e080a9e02414957c425f0405258d2280a0e9fabfa0220e0a5f23b83e16430098d5501172fb)
(k 5 7 0x1d42487025d7bc0da355c0f88a1fbc740dab8394308f795806b3646930e432f))
(br 112
(k 8 13 0xfad805240ea4c38928607c490380c28930e008ad0c010867c40907c6d4c7712406342c5c0061c864217a48022f00b0907c6d3fc920f804854c430e4650b15724921c814840634012b17c70acd2c1108013930442bff5e61581202bfa1d82101088297c886872907c2ad4c36a99e8f85856868710a0a390117af031eece44256348ad450e8202168843831adaa20a1d9a42c511473402928c725cd5090839172b0157)
(br 122
(k 8 13 0xe361cd798071d1cafe8f8752101aabeefe47fa5fa43bf210b2c12bfa28844025f20a3fbb2c0d0290835210723e0b1b07e2cb1b0d41a008290affd79809084120a023ca857e765f223cde4560ce0e3a3e2480afe9380e6915805d38383c948ad54bd07670ac3579491f1e40a2fd95424559d0121f646aa83807f61e2b23ef292022e19a0a0e0420a0e04e0ebff5e6176915804a7e85621256d24856cd02e720521070157)
(k 6 10 0x2b2f02fb65bdcd8561e42015cde883bb805492f0f20e0100242496ff002ee2497e88be381e97a481d4be60e4e07d7cc3e9c86bc0d824420a248cd09070157))))
(br 125
(br 112
(br 166
(k 7 12 0x428810713b6eb2354d503a788fe565ff424838b85849ad092b63fe01c841ff45c25242c7c0b87fdec7105c7fc085545c7c6b4710b85818ffab7369045782155178507390841203c4256c03c63c845701e29e2a56d094905)
(k 7 10 0x15e02ab81a0fa4b882b81bb82e05fb096d1738828f858820364f15741390ab571ca0958248297c81a43cd04e5c48c0821e71a1508d255c1c83957c78d03fe82551516c0f18f497103510109a8248c523e6a855dd3743f97fd357103017aa2903e03411f4421b49710511))
(k 8 12 0x11e1242770741e07484a4688f8b6465e92008065be1f8ed12904f15f5412491892083a2be612030eae08c56ae1784a003069ab61587abb3802a05342b1b04ab803690147c066face06123c60db3792b134716a87d058b8d026047935232f490ac11a4892071255ef41f02bc978190f0681a0eee0b807bd9eb882b17bf08cd41f1920a256d06617eafcc41524041566d6c0882878cbe82e138882206039182e02844171f6d1ff4a5170701092185))
(br 97
(br 116
(br 171
(k 7 12 0x1b47c03bbc7c2c6d033926e835c40c048520b4187b69de8204a48f85249238709b04e32161a4d813cbf6149c2c1ddc4900c491ff832926c17fa086d8509c2c1e3403eec8848881231c0c129209c5a1371a620fb8bf523070aee169484290a9e25f2b291090701)
(br 183
(k 5 8 0x2c5fa26aa8da497fd0a774ee14816121abbdff48d4f8ae4090b6f7110192f432b)
(k 8 15 0x1bc4139604d3906b932d4e3b8203a526a3884ba81b6f133012ea124863f60ce0c3a31c71a2be2ca6883b8e47a319704beccf009a31d6f03a3f62191d970417c8b836de267961580c0db789980109714d3f17fd21421979c8432910cbc0c42c68bc2434978125f32788171f17a825b4940907218e817d8bd412da4a004241c42b697a6901858798807bef601802219c90e011f124b943032902e4d5a40d0cbc172231b0601094f)))
(br 112
(br 151
(k 7 11 0x44438440c341e16e02728600c2c0ab60ac5b0c818681b1e239f88030b1cdbb289a00caa161e16e16b9030b7820a92088033902a88720587410fa5fa014170e110558dcfd0fa8923f6a2062b0d310875f31f024c12682a48a25388a085fa2b0d1d)
(k 8 13 0x16c5b6516c0280c298805c74380500c41392f9691587213c4140900e0abff5e6190f10e412368297c8098832d466cbe4755c1b41436e180ab63f0e0770c410747c0f1641e5fa18c682ad8890c1ff00663723fe886d2722d8ae0e0be4c5241404a40b002dff725450406d22b0b662e91220a163e07c2c097b2341403049f89be00cc739b765a518e161f08d090b164e6dc1cef81262f62485fb5907054f10117))
(br 114
(br 75
(k 7 11 0x58016d044020e0a014c35f10f15534cc02abcc0b5fd070140405afe8031ea324140b01d7febcc5f2d38e07dc144d6933013ba708246c0f08d6f9dd070519270790b691582b178241c7c430241c0aaa8ac4303c6af983d315780e2adff97ce3d42abc80e7e2dfe9e21aa2463c4ac887920aaad2808b88617c72d82921590d1a322f4bc128a07ddb42fd110188cd405c95b492430171)
(br 60
(k 7 11 0x20e72008480084a48013904839f8bfe815978f88243c825b56c010364e17790f802120e0380ed20f9587bd8014f10029e24a0d4da221e118e26a07df405242300822010f10b88d11b76ee0203ccc6e8c84889383828710660e4eee2b0d)
(k 8 13 0x149c7fd0280a2f8e039981c83808070508c0504838097c803b48281a828e41c043901202160f411009a9141c16bc2288ade2554d330f103c82838f8ac39159e41f03db88d070510c0e7e22dd64aa0395d5e3c8156f1eb9ea0fae5bfd3c477007c75fb09a50117092190ad1634088bc0c4923351547d04b690c05c60c1f15853a283e4a2a4d29c450341d34cc21a283e6907c708bc24d85f7c36e0d04dbb8388828c938771134892462b711d)))
(k 6 9 0x2353d6f1cae2dc042780939c4ae1600a3e0e5b817790296809985b510d40224835bf4228f8790f52295804cc0157e9b9))))
(br 116
(k 7 12 0x56056ae520ad0cbc05e3e29e2e1782c481d29045dc5edee32039432b2904456ee0159c05870ad0cbd3406885051d9f8846b9045ddec2144414768b221190aee3a10a7286112b124238721978d80b01f8708ba87a990a8703225050363c773f105f23607ae775ef0c11bb8e85f12ff035bdc0ddd759108c1f03e238b49872f09)
(br 112
(br 102
(k 6 11 0x2b430d2070e668ac04253a8bc5c8181a7257d6004ecbfa5c82c0d01e63fef6b905c7e8090105bffc6848808496e76b2025ec00b1a1f8ccdb7399d)
(k 7 12 0x492e444012dc38872d828e41bb9430020a1d8d81f0b00848394305db8b85b4316e1c10420a885c68798722468c2d8c5b2fc863b72dd29a61c00a296e5b28ded9431c7f5c28b8c85bb284d052dc2cc5641e2ac2c698739af2145b818242f05492e40a590443c87394121c29818ac44340d36e560bd6dc04e401054371))
(k 7 12 0x11844a20d8021207cbc06f597d5dc3b0340e0eafabb80d2b0ad9cbc9c640ac35dc4901904b6b39240c462b2f71124ea79092fa56cd0793b8f8d6856012fa9c802492fa82988467508ceaf2119795a068f2363fe035f4ee1b392beb5785)))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro c hp0 hp1 hp2 hc ho ha
  -- The opposite-color hypothesis at j = 0 fixes the color at 150.
  have hp3 : c 150 = false := by
    have h : c 150 = !(c 128) := opposite (ho 0 (by decide))
    rw [hp2] at h
    exact h
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x22800300000000000000000000000000000000, 0x40008808880088880000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0008300400000000000000000000000000000, 0x2042002012090010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, true), (102, false), (122, false), (142, true), (106, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22400308000400000000000000000000000000, 0x40000004000040000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000301400000000000000000000000000000, 0x204200a032094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xa0000320400000000000000000000000000000, 0x204200a012094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, false), (133, false), (121, false), (115, false), (157, false), (151, true), (100, false), (112, false), (124, false), (118, true), (135, false), (110, false), (125, false), (120, false), (155, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x8a0000300400000000000000000000000000000, 0x204200a033094010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed5)
  · let fixed : List (Nat × Bool) := [(129, true), (149, true), (128, true), (150, false), (145, true), (123, false), (103, false), (115, false), (119, false), (135, false), (131, false), (143, true), (99, false), (95, false), (91, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x22800300000000080000000000000000000000, 0x40008808880088800000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) (addFixed hp0 (addFixed hp1 (addFixed hp2 (addFixed hp3 hq)))) (not_goal ha) (by rw [hbits]; exact closed6)

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4.result

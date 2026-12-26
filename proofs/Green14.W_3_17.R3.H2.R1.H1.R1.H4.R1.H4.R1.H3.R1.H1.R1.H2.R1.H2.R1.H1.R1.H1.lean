import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 20133 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 160 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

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
def choices : Nat := 0x21c178603dd0167ebfa0b12842d0191577c0c2b0b8a04822037fbb1f20a0805208f57e419ee0e7c3cc46ee803ec4e1f130b5baf20e8e032d2713d1ec1a100ca03070d8a5c648120a042db18b2df4ea780e5a2a01639dc8ed1f089d6301e8ac7e92238cdbe18788e868256c14dcae917b98f42e6a368fab665335ac353b3846ede6e108867826279b24122a8d0a2a6bb3138b55e138784a5fb04aace2da946cd52495180a469910a2652694876d061ae17ac74d2e95a7730170c4b270118ac4f629cce0a754b094c63642855cb767aeccc405f1a8e457649ecb08f25975566e3c940b2972f990dab134984deb3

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
theorem closed0 : ClosedState 279 (0x40030080140000000000000000000000000000000, 0x249709e00000000000000000000000000000000) :=
  (br 180
(br 122
(br 110
(br 123
(k 7 11 0x159426a9eb684d2f05ebfb428a006790ec8a38240d4769c067a508237906b4a3a7a9e38611c7a3a22d3fe060ce2d927e34a168bd14009195be82a551683e46324fc47d40497a286c858ff8c16e8ff91b683d232b57)
(k 7 12 0x840d335aa08052908d6a0058a7ade091d2083d218d4d06623570cdf42b89c84c3133900a1f71a2e124330fb8d07284cb87d85609491d1225e282378de4d498482e0bd09264e725216029e402d6c686d1542da847abc29f4cc2bcde84790ee180b5a07d3cc3298f2303))
(br 115
(br 75
(k 7 10 0x9d944a590d72e6882ed6dec6358164a920687a6b1d01a263ca0c3a7a4a6180a1606022e8490d349f84e2a1b9a4177f36f31a469dd014542482bf985e697fbeb0d95d2f05e2921621de5a6740d218d)
(k 7 11 0x697aba0a4341669234c816239b9845d0585174ac411065c1d0354c9c02858183d0d061c35c86e58ad0e2c0480386e205de5a401c6a1c5323575045d792f0ac152d0b0ff0231da50d24fd2d17d8275d2f45012128a404342286d4ea806d394884079220882290d5310452030513))
(br 100
(br 109
(k 7 12 0x2a2f4547c0ff687dc2a0fde898520984bdfb2218bcde60f173094535afa05daa6e68df86f223d1c412e6e8f0c58efd909dcc290947c277d1f50124e5f35f82f17d3750c5d2816be801cbbd1f50fa5a4883e237f380e5c5a289e3d0538b6f0108a0226da07fb43d9f9828293f3ab85)
(k 7 12 0x29234141ebe8529710e6e7b160f8e77d8ba5368e866c5ad50446bd8138b410cb8b7d09948b800c58e92e5fbda943daaa28992a588f0ebe84c026fa822917308144cc3f017d1d258b00bafa8f9183afa082661d7d1ff17d43febd0662e2530bec5d28390a48d042546f918fabea08f6e511948b9843d9163afa4a8a02329128fab9c17411f6d2d))
(br 120
(k 6 10 0x6d028b584ad2b4145ea2826da50ab48cb40c2147dc6ded10a3ee991d1325e265b18cb15654123105d61edf48a6d01282299923006291307d0454b4116997d6f0f507fc467d29330b)
(k 7 11 0x18456918b46515eb4140c0507c3a3ea09184604bbb97d6664a8137b99229b4b42c2d0b584329682d1f30ec8bc2b90c4fba2381596b40c298cd6445186642a02ad28afa5a17a866ee20ef9185c9848cc969f402e45f4da991591830e4664b49911fb325afa002174a1ff4c882058295918f83fe4c8580a03091cb32f662d3216663642c0582e5a652c1f426074a6d2d152f1)))))
(br 87
(br 115
(br 177
(k 7 12 0x3c0c03fee53c4453116061a298580689f6988a8223580c343487f89357111bcf42c3cc34df8de7a2b86e2546e3b7e14f15a70c0c05af8032f513b90c49503dda42e8c046780924410c80ad618c9888ba1914cac07bbf6819780f73f33573c0b01a4d5c0ff2f8bd0b13b90d21eee5ab27)
(k 8 14 0x1a84a6b0fc1e627cb6f06a5eb204c9c13b5b492a358b89dbd8c058160e4e6285c948709da21a3701f22e1e074f4940347fc1ee250361c5c439fab241445ad24070140e060380e06358034b133920f69c063e5b7e377101c131769c300fd603919122700c4adf7e370b2f429e1c5a950a255ac110945dbc5edc99e1f24e8a0e81c4e00fca3fe2e6e1a17215df81829ca130703a02f7c1ee2a03ddaf947c25130d3101))
(br 178
(k 8 11 0x244b4914b13e1263930145a48998f80bc8b7924098b93f2b42029420bd5026050305a984879da1cb78098f065532f0514d0a5f0b2b01517d08782d2f4c4907a4eca1a42434c89c9f80ee45bc274218aaf221598476fa05899cda838098f178e123ddcfd3c407ddcfc3fcf07dc494fd1557a0fbb243feeb4a3b02caf55f408c662d0cf553c443d2853cc76a0497fc6f2fff08168f773f5719)
(br 206
(br 163
(k 7 10 0x190b8358185a2e1e0b8c85626c4602320eae588323590807d72c8c5e21a1ee2e0ddac0191e480332c34ec5405eccdc3b1bf40dac0ae29c80b868af2ccb27fe6938083be84e054b64c0540c9c16d88b868005acfd46bbd170f0ef15006669e67e637f182ab502a060d0127077b)
(br 179
(k 8 12 0x211c82c4b0ce981e06658376b3b013b785df81bd5c0ccc019d8698e691e13dbc196b0f50061733310333157bf712f1017073113ad6e2138c425039b869a8cd3913dde2e06237394fc50decc7907db103146ae7d071d318561fd07f5bd46e724ed22582c1c81828060840d3fc178be8663c1c0183d98220df14d77e3504a03af115d440e327a33484e5109b8c60628928320cce80e1a3181b588f36b39172f)
(k 6 11 0xbea0edea388b868374f154072d0de5ae201c9e726f4ffb5a1142066b2d407b8bb5b4805c5138d6651f8bb78108b45c18bd8182dfcc108ba7987f72193963)))
(br 192
(br 105
(k 7 9 0x4f0d54286228841f9fad06899b589f2c06b58d4d27e348af42138f8cdeb2a87a46321180bcdc9108573b1543374901469230891f6917d186a7a2242ad207d231f6903fafb5b96352701)
(k 8 13 0xba080f71730b58964a215d4c95ea5823950ad233f564829585511ca86b1f55e8bae818ea0280aea562843c0a97a6095bcfa1d825a1454b01ebea0b789472163d92a171b4f63fc3d1d97b8a14304e8aea6183d160045d1476fa2ac9dce111f1fd07a4a510f70d56459d5ecd50de2c763d8022e8afade061a3788c0a1a63d0ebeb78e42c07868457d114fc07be91b781dc803511c8144a8090cad270f30022e5a8074cd4030f4940cc5dac077a39cd19))
(br 199
(br 89
(k 6 8 0x2501239c30b02c1c1286fc30b0d12c1cc416862111685808f80601d2c39128b8bf2f10e4442c040041d2c0068cbc40f110b0953)
(br 80
(k 6 10 0x508bc432f2270323a0744abbb103058480fe100c7f60205802b908afa1a064e24c2c07bfe94c0d3103097b22c50831016893d281f21fe7a2be8161cab40c7cb93e91e0b571907)
(k 7 11 0x1f52914342fb95b8a2e1e071ec7903dec0c16518c519078183fa722e2e48c1a4c845ad2719073123e9e49c7c1c04090d61a064047c6b0f170923e018ff4159187cbe83a7819791384f0e7b126060b24d3c247dc090f8162d072166133b900f91703e2e8a770c43c5bfc315887d171fbd29c61931f47c03b1bf0d06b17530033f565ad0f0f7)))
(br 143
(br 105
(k 6 11 0x668b809782b43f50e6e4656998230bf7b340b869a845cb1153f9b5a024e1f8dc2f493d0ad232b19b283709c041a0c4769ea3ecc998b8460d22c7666061909fad232b43)
(k 7 10 0x1f0d0089c824174cac088e45c4a0b8443c4a888141fa69606e12028084b2fc306e12336fccd37017502ecb5a1e3daac463d0f72a091119a8bcb5684e0209430d0311e02014e4443c918140c0de3a9311090da1a7a4a007144e24804945e9449c373d0342f068088b585e668d49c0d11391719))
(k 7 10 0x27e8400e4e8a2a01f345e33f5a09f2c1eb5a7cdc3d2549025e3097340303d99b9620d4bf55a0e4e10c6407f28b82b1fb250943a06d64a99695178939c8094ec303ea152d158f94e05e184a0b1f0d03d25a702c39251f07a4b86320045d2a0082e1ee308ab58781901074f423d44645439130789)))))))
(br 115
(br 92
(br 190
(k 7 11 0x18c27090370ff09848d29f166d2ae0997ec687e88d73a5ecc09372349c469590cbf62c10d2e1e2530cd12104d0444242ba4e7c69034451634fc41887c9d675a7b863dd8b3446d0f93fb3460e7418df87a18e349c0997eb5312edfedd03dd9895fcfccb883a312582b310fd83c0c0315cf40209c2fba158d070bf451f0d4f)
(br 100
(k 6 9 0xec1da1c5828846a5bc4a07baf5040e2608a343f088fcaac2504baae2039c49e7e0841c4b62022a89eb1bd01faab7e1f20077a0e251168a6d9d151f)
(br 199
(k 7 11 0x264a0249c740e1581f3160e81ea4dcc217626b17908d17012349cb413c68bb3700e2ce20ac0d3c041c7c13025bdc030387c801c7eec038f96b880e180e6f701c9c070f9870011f2507101270731)
(k 7 11 0xf3c15a082a0e4e011f30c411101898222aa65bdc2081c7c175f2707c8070f5bde64057ba1fa37d8a081c9c9567ac49e1f29ff0e037578d27077b21f26c8b4158ef643e41aa88f203ec92eec219ba242bbf2d01c30058a63005be415eed1c009ab7cec82700eab74030f9cf3171))))
(br 112
(k 8 11 0x140c41002123b2e0e93855803872a33cc40e80e19ab88530f6900c1e4139c7b8207a89787f810bc83ee744a2b83c1ed5c2a081e95222621e86879804b8e18cf71310447a1a020f55c3da92f04411a9022a9315755938e8c90e096749b552740fd531f50beb22852989b7fd15ed310622b90916a23a60a0857229083d481d6fab0d31a09234090300e7c45401c6978076f05309037101c313)
(br 97
(br 100
(k 7 11 0x61f07e27b454832f01c1f03010243f8da9022034700607ed15024bc1d1da2a53114639110ce8180829a7e9ff9141a80876452f1f57ff11ac246804841fb688d48fc822afa9ca9f2aa2bcbe1e6011f710abe35c8a9dc803aaa28ec45bf0aa3b8d890f9)
(k 7 12 0x10a560a8c97c5fed0bf160c97d3d72aa5d88c01a987c024bd4c3fcac08cac0c2f500c54a67fe00dfff242356b3a7fe4e82f9d4f914c039d2bc95719310532b110441f0496b114103a7f9da195cb7b8a824afb58232b1257e343e415e14ac2fa94c4411571925c3ff115f2f8707c131f701d4c310533ff578507c8cac1108d5c6408893de7e60481c638d735f0b))
(br 190
(k 6 10 0x821e614ac129e8110b6c91a1125c7ae2088598a08619295222623a0f190516f1302b3a235e492a64893a0715ed1f02d9e0123a228da9190d)
(k 8 11 0x3090a231f1e45a1183885bb16b8e1832620c83eabd0de8f223e08898684619016abbd08223521a0ff8278607c8c261a01ef4039d0f85968311910c3403ff3a071f0ded0260f16d04c7fc1bc89d96b7b8a83a079b9844acb809a9111e81c088481119b34131009030f032128216024088ed4aac6404475bc4c343cc4101c8c0f91958de5ea44fc6f1bd88622a01c111d6f130d0f9)))))
(br 143
(br 112
(br 105
(k 7 10 0x1360049e9467aae44015593a284607d5be45e8a054a71a2514cccc55c46988d2ef8b0de6909b105357314cb88985e7109744713f08d49049cf17de1fb886e9e4e035e78bef0d5c4238091a5ee09c078c47374f917d)
(k 7 12 0x13a028483a4a045042e0281145750533b88d783ba288cebe81818be8e8097d13250d19a08b7a085c0cd5c4c0d22a2c02a2362ae623a4a3211c560143fc691309030242e156050ff0984818ae4b4611c5606008377d4725910f15e2b0f128750d07804cb9280a4711191dd3))
(br 102
(br 111
(k 7 10 0x3d87e8ae3db282831092b48e4c1bc989e499bd289e052f696bc5295e4c2413cc55c94643ac28248faf12878cb3f3e8913b0bf8bcb0917a7e6b0f66e777da5af128680fd71054327d1ac2ecf9d78fa781feec5e58ca1f507d41f07c7d4fdd7a6202812ad2306c5d291602b8802474f3b07)
(k 7 12 0x94279dc584387c5a657c01b172248d295f9c4ca7a7ebe8028f52f88a66ee584e013b8b2ac53a51d821bb98aba78f8ad2304c1ef2c584e761a01aa63e0f17b90de050f4dc08b784a085c9923c9e0bc5c3f55c947d5c89ee23ead3d726229af4b94788faab8011f91e88f0127a52ac0c55d3d0cec1c643d82ae40280abe251d0d17456b49186f430506a4e0dd8b37cb3d0d0761))
(br 92
(k 8 12 0x4a0513c8c0f928011fa309e3e3f0e206a78f80939a2dd0957a62128042780de9d956312a802761fe5cca18b88f0125ee6774bc46a1988532f07c051eea0ba60c5ec278fc783d3749e4e3e4ca191839589d04828751d45e120b2600a3ede47468050ff0909d1713e54043f300a561fe13464684fc50b8091c2787f84a1879260c50c14258f22c3147a791838dd1f17a04af9f09a37e3741e3a26f166a811771bbab680e253b0d03)
(br 97
(k 8 11 0x65394057c5c8b0447e55613d43f4158b7b0543a8a87881f76ff6481e3835e073f1633af2060f9d48f2303f0a09333dabe2647408d4c680117c58018d657b75d308f1f23072b00347919f844ef0ea069e020885c3d478381f98b68465606ffe0885c8f07a914c11c788d53310461f8a98c78a780227456061e83c687e82e008f51e0e03b15700423c1c050c01919e83a41274c9090311ab19)
(k 7 12 0xbaf8ed2e4c26e468d0d0114f50dfda5593e740e3e13c91b1a51d93abd457d0d0300f307232b01509d79183c4e8253f4111b92e1f88bbb68460045c8f220493877c1186744a0911450d03709ab079581d1107809450d1723a463c801b11d13dc10c2476c63c0544514349408a3904110dd302b791d01e3e09c462c4244474c40c08848226e83561e4010f25171975)))))
(br 101
(br 109
(k 7 11 0x68a5c5f0d02a1939410cc560f0f6ea2707c5291645d674340c3a969261c8f99892322287b016d0d250d25e21789b872079b97a86e590acbc4152dbb0ef69a3138f52424ce8ad2c438f806ca1647d7c34d987a924a660660d18c55ecbcc28cde7e547aee1c93a062f854391f7b058d)
(br 186
(k 6 9 0x5a3ed63f61585ac31a1da3e3b645f4340c0681828f6286948b224281e28b7e0158ddd452d27c0146c98021e56ea1f40f071706d8d150787d23076107585188283107230333)
(br 65
(k 7 12 0xf1ff2514a3a0f5249464255595852ce894340c030465a0d0b4852bef1ff034323ee01c0ca109486a1a709644645401c64066e4689524f5dc2f8c984246743456060a1a6bc1e838b81e072b0143e8388e4a1a06ba00f85af0341f4a2b030f411a88a849ef047df22019e855f43913074b)
(br 208
(br 43
(k 6 9 0x5d12c54ec1c4a01c04ac09d2c1d0a68806942e9d67c39078095df8f6130565a4b076901c8983a591a2519004aec1850031c8aa58311fd33129d832072b91)
(k 7 11 0xb4051aa02ea561292c25030d04a721cabd56a21e8340a063205cd40501425174f90105a4a028187b8786e2f92c5d25a7c80861353d14406260e01cea2e01cc4ef1e37f8680fab03a585e21f90ac258385c04dc9f7727c2701356903201f66ae4c5d8f064da2b75007561b0601b2c1900ccc04d4c1d2cec4b2b914f7))
(k 7 12 0xf032b6345d2b01a7206ae9280d1f0c872260e038e49f27e34493ae7e9cdc04d74660e4f7e3d8062606454260ed211cdc11ccc1c9c128c84b13073904e04ecc1da4b33505fb668f1b22159842a1284702e08473a30d74940c034b0d0ac07b85574943cab0ac0c8d02aeafe38201de82a723206bc21592e7c3c00e452c3400c4c24d79eba803a533194f73f1)))))
(br 178
(br 80
(br 109
(k 6 10 0x31a53681df6b857e5a06222ae08d58c828ea11a7722244eed4b4313a8b465dc3126e1401d4d5c5f1b525c7322769602784250e41ddc50ab9fefac3ba314d22024446439076f33)
(k 7 11 0xea0f33030ecb433028c812d3c39a4032f4b064250969c06965a94275330c83b873aa5f7c585a236456a96488c91e6986213074b16a0e049dc9464390b5a40fbc094bc5a696209d408ab828c9f8d883b0ec4c1c1d2d41c6427c8b496ae4a16b08120263cd24fd0d287eda0be36b4276234bcb5a10645b62026143a8c98c78ab81a78751d40ccc6d2d65))
(br 73
(k 7 10 0x7de6c8d0a6128d93330b00f1789dd42cd3052b053cb08d53d32b2344a761e9603d2c461272405a49e9982b1847c2b7d4f5d1a4920b5f0723c1281d4c41854b044078382d5d560a138ae5eea1aeac253f111e24a9e0137a22490b3319)
(br 59
(k 7 11 0x94b5d9a100c030295ba807531e869091fd89943a609406ed00ebc03277501226d38fefb108d052b1d4b4018794a6d07336500375bb1bd1aee1c8771ddfefad631a92378c42b8cf184bcb4f803999885e56aea608d2c277501ccf54240cf5a6c620f83262ea1c81c32be01c3eae7b23050b)
(k 7 11 0x1206ea01c640703a10974225806bb1e16ba807771a6960309efb102098d28630a3201ae82e612bc0ccc0b87b4d2cfc415eea3a3217308de12666320f090bc4331907d78184799976d41d3c5a841270121ea9b8f1975004bfac280ea79e0243c0d2c024451b260243d5363204d4c1ff7d07330b))))
(br 192
(br 80
(br 105
(k 7 10 0x334cc8827034f62c8bed02c4b7b5ccceee597e50ee846eeb7caa82799cb174b15c878816b999cf45024829eee8021f2da11b3e864791e3ed681c880600cbffc203f41f63fa6e662480d2c9c4fa13b)
(k 7 11 0x8b6b051161aba0b014648d208456ec681a58028691a961612f4c8d61af8907b8b5c829a6321243d07f814bce3449390b5f00a160ed2c0d61006d4b982858e87653c583cb519698960fc3497525f0b41005ab190961a199d12c05191ec0a1ef7c0b1632cfec4343a91dcd781b7932018983d868181a3209a6476961fa03aea324ca5d885f17c3ff34391971a5e646110b25))
(k 7 9 0xa57a625984630b6f01e321701a1907b785a08961709c3fa02abcc052f35f00a5e656171a11d2c35089783e407864ed32664a4e98407cae8c253a4e4a78661be4a2c27cae8f932bf3e2581ebba602f326e0cd0d842312d7d435173bc474faf493d07))
(br 105
(k 7 10 0x5a08c3ec125ff47fbc2ccda107d2f13b48c341ff2d0307b6f56107c07c91c581ae89224f28bec23fd1b684230c47fe1262f942c459184616c2f611b2c233772e2c57313741f2da06665085e31e2acc44c8b7d4b)
(k 8 12 0x11091d098b41989811456586a1100988ea580f2ebd8cd841391b0e3e03157114b81ea6123a0887c1257e35ec046357c95dc09bd825493750a31091d4b074652fc68240447dc5fe121325330b03b98868e83331931740c4264c340253ff7501091db10ccba4aef8af33bb1160207f8c574558c4fcccc240fb1b3a252f3172de0f03fd5c25ddec094465e26608ccc39771f03c2333531303)))))))))
(br 160
(br 122
(br 110
(k 7 11 0x173815a78482a5289b185615857cea53f29644e115813330298ab8097809330a6667f71f107e2601e708cac3f8e80592989986f01030ad7e209893d2ac8172460a3303055055f4452b9c34d20071a9e5c8088f4f00c044704096347cc01572951c011104a032f4e3c85f35356f085681d78036f50931003820937276d)
(br 166
(k 6 11 0x68b9bf1347ed6f4405e880047ecdf44d10b0d016613f09b1f498342f44ce2c3f2d85e5902744ccc44fa5c2c661873e5f25b3202c14178043f9591f5b2b)
(br 173
(k 7 10 0x970b8b1587e0d2d601b7bda264694184be6643316c5be71ffcb0b63fe0bccccc6940fad9597844a6866770731209e18bcbd112c8f538968912d2f900102e2c0f8419c5805c58192ebe32aef4a268c14d8b2dcb6231f2b9f)
(k 7 11 0xa5689685c4699b0802a6a482e023e03f272ca4497e176f02efe64f390118a6f0b0672606068fd431c114da37a9a124692e3916662068e05216720c4bd42e32df81a34048d00bb98d0b64c0c2916904dfe0740c2382298a73ed1bd4d092705c14b484a09974d3513))))
(br 178
(br 110
(br 77
(k 6 9 0x4862bf237924034b9a3461239f5ce65425c7e424727e09452720592eae019fc4c975b00f1f3034f091105e066ba48da51eba787f09378d385e73f8d)
(k 8 12 0x2142dc782ceccc479d81deb80d180957852915c15ebd189200c068c1480c06440111a5023573b0123a418510b1e08859990e0b9a72a098f0242ca46487e15d67d43d407c3815070b04907871241f110b332dd0e088e42c14030788025603e2216048560a061eaebc204e02006034a55c28f9ba85600756163c11005116f012483f85390bbf2940444b1e0885d29f88c5b8074a7e00e948c146f24c244a2d8395e0916c1eac048e52e1f603a485709110b3331))
(br 173
(k 7 11 0x5e92a290031600e497a6800d3cc15bc970282aea1216028a52194b5a3452ba8525e09825a40c2f9b7a3434857bd97099326c523e166602d7a1d1a417174a1bc09970b3b2d08f85030df2e1601405c89daff996058280b913b770f23407a9b48bd352c75136bd4050fb8040287b8052eae00dfc4f3ea617989326ebc582f3051f5b2b)
(k 7 10 0x137b1e060720ef616be859990e6917807530b4b083a6158f896a514caefca52d82a126956c2c1f7299598ba89a13896267d070cc5611b0efa754b2f350774d69234d7090ae620a750b016765a0130a310b0ec0485afc8fb86903308ae16b63482c093100e1744ccd72b43)))
(br 115
(br 112
(k 6 10 0x117f548480469004bcd469183ba609f8978061a48c9ee7e2b1148982b9f1d8292ff15804be2d8c4b93ff3ccf0d0ff44154ea1441992f19)
(br 77
(k 7 12 0x97471a437b98881a3f55ecb848970908d0d471f3525c4bad9588e12a23a63553a4b68a309d112e128d3b19007e16b1d88d1bc5f2e30e1d86a385606aa754178ff90a2a217456cdc114b8bc160d0525cec250c4ab6401cf9fb787e13e56ff2ad603dfc951fcb848379a40c0500c4dfcbc919f8d63)
(k 8 12 0x2356c410d0923e6a0b60d2f7f0132f121ad4c035b0c436458ced04656468bd6e1c2e6bdc65ef004139e461645a1476217b4be4350c6d224033bcf02c1a860682ac9b700644074244624bc642fc4c32120384c2d04e1232160d0345b133101318b313808d6c61b802d221df848320266202b64e81d84858a96ab807013185b430c84c2627a4090680213848ce980701d0c0519012fc6e178c8481ea31632b29)))
(br 101
(br 213
(k 7 10 0x1f4ecb4029d47cac131d40464308fb82b2d0f718c198f16998c21915baa7b8071730ad807173088e012b6501b808bb5817a761861331f3902d350cca83e808c8b9285b4905c3e99aec4632020e52248520ce1832631f39002862481f2901192509c8610d3a0b47cae7c392f638d0b)
(k 7 12 0x76b139b52427007f4ddd40c9dec8d1c898060dc624e524b070103bbfcab5856727084685abb44c49d8c1486ee2d605b433f9010ac15939cc2cf815cfa38060e42c430333168d5752b016500e621cc2e8df87612b442765470062914a06ea4e259a8a52f01c6b07a8dca4ec64044e862520600e754a0cc3d417772153e07ec7f4eef4a5ac9d8d6391))
(br 87
(k 8 13 0x9c1f452413b98271339074f60e89c72260659a54940fe9fe4dc1ba1e2807662b4dc35315f93838083581ca8660b1893b1818f78081301026038a0cb86372d06462770db10564c3718d4c3c0c218081904f0c05bd2604d4c3c2c4309c6405818bf01271307090e3a22fc2ede2fc0c264e04f721707350d3758500b88b587a8a517372f33c9f63587a8dcec640405e06624e0324ac7b9782fa2fa3ba5b780f9af42f5eaad38b80f3361014050b998ee1e7b036b6391)
(k 7 10 0x9222c250c2c218588543030d16805ad978afa213f054eda3207c090f88e859260089c0e8084d884c0dd40c928f60717a622d130301d840244dc403809c2a3092493801838086212860c4258c2ccc5752b340231cf80385d14b))))))
(br 165
(br 82
(br 109
(br 178
(k 6 8 0x2f2f35e8785f6717e04622a0cd3d4be23f0aa18c23dc987e62309a6937e4e07c44028887a8a605086fe3eee5883f116f3119)
(k 8 12 0x86049b95c2fb199a13010442514270229e68ada0043fa280d45a9650440abe25158302482bd64882e69783991651a4933ec6249661cf78281e5a0f8721ee0f0140f3405e42251422da114dc1c5fdb4142449124efd63296839910b3572f7f0563810222e3d03dcc20a03dd312014047f6e6b5130261782bbb18ca1a5945e022bcfa18620798acdc9c758923905089780fb078081e11576d191b))
(br 111
(br 80
(k 7 12 0x1b477d92e48d760983a0cda83e460a09859b50ee1d8323198287a8479309847b519845c1ae9182d7b782fc0516d46d4083f92cee4841c8f9c081b068a8eca2383ca3a2d8896264a0bc16d1a183fb9474507f72da07f863260454c6226d21fca8d641f78109)
(br 101
(k 6 10 0x5fa3293a38566e194846e0097f8f43f911e76c40d7bbb1ec7a1ba3bb90a1f10c840a28bf06745887958660f2fc1f1450d6505)
(br 143
(k 7 10 0xbb1e8195887f862532ff090240dbb57827092c6ec051caf06e122d0f0dd3a17fa55bc7d090d7b02db9091309d18dbdfc3c407e918c86f1bbd8779d0ba5e56fe1e0a07a80d4faf04c94165ec17ac10d1c36f4471682221a38685d7b050f193)
(k 7 10 0x64016dcb632e603c5c31878da15bb8da62320a036bc11eec75bc1925bd027b3473b85c771308c2e48ea5bc63651582b98d81ef1d6ee4078cc14646d0db833a06e7c0da3b68aa19596f01a4e137a1b434171fd859474f06c47911ebbb789e77655fd0153a1b8660ade3b8596305650347f05097381))))
(br 119
(k 6 10 0xf9ecd4154707b597310926f2561185f810d11c46f25783e41a17c2fb987d8d8c703720a4d8943de385d7c3ccc27c3ccc5f0f8a82cb98541436cda049b0d79af2d)
(br 121
(k 6 10 0x4c40af878010f790f21a0de244a1e963381e361921e6602d7c08010f06bc968de0bc6e74005fc3cf26f0009b878d8a23887bcce8f824bca8d7849792519)
(k 7 11 0x452082b02005140e904ddb4653685fe8b037204373055900f012d00199430bc1f014505212b01eb7c1a8801212d1440a9096a0821288e82a829903eda00514da4207cdfd666c14642102b92a2114243d2c1c7063a58bc800bca2868c843f18640051c8514746900f2f92bb88028a420e8470f51ff78f243331298a89a58930f11c01e30f8e856ad792d25)))))
(br 77
(br 173
(br 111
(k 7 11 0x1fccab302de9e301feb632841e697ce8a9fd93a2b24442cb2af6196543f24e996cc4c1ce68373e229dac652fd1f906c2f3903673e36f06c2f3913efc6de9e60dbbc2f7f568a78b29c7d7cc7e4bccad244fede245bd3ce549f05e9fc19d0365e6b2b07f2f2b65b30500ff8c85bd0c0ca5fa1fe135f97084d2f577f09)
(k 6 9 0x243dc7202824f6165fc2f31b412547d2443829042b098147c3c06c3ec149504b48120df589f059d490950512a8226fe429a3d8791bc6ebc2e4cc6c3ecb9073225f3157b0561))
(br 166
(br 177
(k 7 10 0x3281126eb978ca1467f050f315c44bd3c15b281e12b49a87a26958d2ae5e7e058fc7088894e117e81ed8690304fd5690e13fb1537114d011e1b30519df1eae2de6066e09a6ee208c0c9baad200c54712f92fd2145)
(k 8 13 0x7f1a83a896f02bd76501c072cd1c3cd215b29f8212b05a5f223c288e564f1c311ee40b00b129a07c9a0a08c7c1cad5e7c6c0d978d71fd5cbe0c11cdd344217c8d60d1403a25341a9bce13cee8a8037b0d21c00f1c17c26b15b98313c843730c71b96f0bc23b8dc96609b37bae22f574f1b9f3b0474f4d05e6073f1687a9ad201e3fa0540cbf47f114f07f069f69069872f36f0b59))
(br 110
(br 178
(k 7 12 0x488be04d56d28c016bf62a34f1f70547c75c1eb69af2a6f35cbf9c02dfcfc05beca87ede3480a7f7127bd9c490b8307aae390f5245b028197f183d071a4490f77c3cc4915670d27a5e6a03c1c4a03c94310369014492883c94278d8f41c810367a7)
(br 174
(k 6 9 0x721d0279a7134f21e04ac524069e60c17a7915343797c081bf89117c08372f1aa785f107491b)
(k 8 12 0x1e6250670e0ab38383d4d039788e3380a474ff1b1032a4745036925e72269ae15111341ea69597848d3951351c05f829e73a2a6848d234e9c893f1375524f40069b829e3f00a9f0213c030d1aa9e3f7f5550fc034f4ff16a390e0b1ccaa0e048094debd334ec44d4489ba73a92fe02b845e602d382a5b4900e6e11dc44c5bb880a2aae03d39f8ae0140c7c420f547e9203553d1b6d)))
(br 187
(k 8 10 0x6ca85a3a4101e961d9692863bdca98e0d476108791c969859493d01a7607e38a8384a2045b1b0adc83d73208337913d3e36a38e0e0361a660687bb4c02998051b0701c4a5a2ac2be6392c0f2531cb900f511bc7bd03da7510471b3b0f150707f4d29a261280d31dee54055e71c790d4761017f58d9e4ac1edfe0439793bc49b3238de388e7908d92151b610700707b8db48794703b08226cc6c1c6fd0e9642f96d3d494d1f)
(br 194
(k 7 11 0x2c0b7f6d0fe2a18e615f51539039c70705a2ac2ca8e4885efe76408d21121090168abcca92a12b3a3f70b26bfb684d7f0ad1fd95135bd940f90b58e2a728e489ac7f2f3b1f026d7815bdfc0ea25bd94388fc9c85e761940c6f00ce4d23fa0bc424d6f38c031fd69110913)
(k 8 11 0x27bfb687eca2d50a67652cc01a3a7cf8cd0508f4f029f0ba471f90219f527ee6d99fb68d84f2f122de5993c6e7cec0389424c45bc472fd032113ea91117e9a44f019a43f117f4d090b25611c6c473c8f49f1aaaa476d1bc70700e675696928b21e44f1547650880e56828db093e31dfdb4ca01a0ac213eda5a11db71c1c6d1cc573e1636194259f2100b7f6d8109244817f0b36f9f08f3e2f4f1b3b715f))))))
(br 97
(br 110
(br 211
(br 64
(k 7 11 0x389d822404bed5421434502b52db1bc81711f51ce01d9bfaaab68214d0382d6451244174f0475e6489019f87e3e214ccd33ce19dc80e0ad22817115cfc57084ac2615d72f700ee7cf36408360e1082ea3120e523ca532b1fb2f)
(br 194
(k 6 11 0x20eb40415ee71223b79be43404f5701832fbad55043ae6d00c346d0085968028660817663075c89715f9224fc5f990440e3c8b863c1004c766954d9b2f)
(k 7 11 0x57aa8da9fe6997807c0b4c0f572f0b12a3f6d2a436a7f8fa954870629a64810ec5434409fb80772aa26d5464898ae2c0720ccdb978da36d6841b708c7c2c0aaa8a65b6ddb97affa7d96e4916403b7110453ec3c81d682ca68886a27a6b4d261c179b4442c3d40d69ee276388d4870603fa1a3ea60aa8350d0596b680295006cc7a092f37)))
(br 120
(k 6 11 0xa219c1c0c5401b797c18a8a1c5da880c540a9f8160e7bd66ce2f0173071b05f82490365ea30207ede0903db)
(br 42
(br 224
(k 6 10 0x26c1ea452f00d36ce2a20454539b550a207208a85e19e8d16752c3360cdb5a67059185e0bc7ee743f700e7fb362a1f9ce9b6d2331)
(k 8 12 0x7cdb0fb01c81d3511e4842f87c82da221e54c0c43e279b1bb1572454cd3691818353f02c4a90d7cd3ec0b0d48c3d4390d404de0c2aef8540ff05243f013d0df063f1b6d02fd1fbc117edc43897eee8860d26536aa06e64159b31d700c0d531cc3e22a7e5e05e9a120429a121780d1883030a315032143454f10fc10f7cbe44a84eb8214301451553a1a91c186f9df0fc6c1f8798935e1f809eb693a08b133a3f63f02173539b2f2fb))
(br 224
(k 8 11 0x122760ce739a339ac18ad5507322ce00821a30943450027a144bede831f8db6800fa6dd5407b38230e0785851b74fb5ff009b7110f50451414ccd37ce0ad4c3c90ce8fd989789d531457c672ff8dc6745152050ead17c9d0be066d9d5403a98a3459d4b2b403671b42c8c17ce8b69d0f105e7e1c5141ece978fd9fb8039d134af03531f105c366d80e361f627ca880e420f83e1617119b318f9)
(k 5 8 0x268390b698a20d9c8b8f9a6821083804a1a28cf062a99d5ada13d54b72b2f03)))))
(br 166
(br 120
(k 6 8 0x31806073b151843985918bf1f704d54342f06ada681ec558d844f808c6de650481ed86515cbdc50614614289b9dcf889673f1b)
(br 81
(k 6 8 0x660b18c0d0e01985e4308442d64058880b1561002ce0242cce2a07b60241f072b2b5847f088c61e6328ba5e620098eb4790d0321)
(br 211
(k 7 10 0x591081fb7c6c841cac5d1e86e120556c6fda55012e22f8711685bf0fcdc47450d4d10a56012aa7eba330653f174bc33711531042790f002ba2b5a2284501731951c10f3a0d74340c0d8026e1e0081539adab81e56061129e3f09110b)
(br 42
(k 8 12 0x2106c2b0190838ba024461c230b0bec203674d059d73b1845d03670ce9a0b0b4235d0345150831f76db559c41eb99a6a9bcf9d873268840c0379450d0ca3197ee906268035d671d8b75d2b2fd70c60167087b718ae88cacfc31b080163032b43f033c90a28fc906d501aaf2fc045fce8a0bd9c2e97958b30145d7000f386aa8db0d2d00602ce21cceba567e5f62681200d9d340eba0483c45b979d80e62b619d84674d1842d7c4dae80b4d232b57)
(k 7 11 0x16b0845a328ad89a61018a821d315f29062f6a932289deb8f28abe1348415d781d842aae88e5d1503df036221e58c0c65211f007555d01ccc5bae958b64ee0a240305eba9a12175341e561fe60a24359d838568185e42021f8bc6cac7c15ae89a0b153caf84d8fb9545646018473a58aaae89a2b05af815313300c4d0187f803311f5b8f957)))))
(br 96
(k 7 10 0x10fca24836a22a0e1661cac28b98e60e2e0541c32909e427a9c1c6eb41ec54b4328a83b388110854cc210a8386b0936990c69205536e2421187182792cb09259c11a49e479779f985ea30bc810a2b79a4b989b11b0845ac353409eb802308d84f1b2f5c10d7813908bf9e47f134ca26eb97a82a9279450bc454fa487b9161630b)
(br 173
(br 75
(k 6 9 0x2f32f393352a921606cfe929a17a540f6b08a1e0bf042f2f34a8ab7d82e9787f674ca0ff665e56f2066de6705a7d8ca6f315903)
(k 8 13 0x7b2f0b3342b830070615a79b8d68b9912e5959c30b145e65e60d78ac17bf84a7d81c97ab40c3d8a92b72c21ea058b991670f2066110d68897f12c57225e8a0182b9fb82f711fc2818a807720ac2c35612488534c44d01fc8ad4ae59c090cd549d378255cba5e06260792c4907858923f90a68157b02b52b91b15f72568b4560b7b91610ca7e244cadf2a3bf6c9f1b1fc86b48119b8a66d98d8aa2454cac598daea68f659bf909785b0542cce9f60bf5c673f3159038b))
(k 7 10 0x6d0e0e561be4bea929a0589a0b02dfdb4274372caa2d47244069a9025efe7602cce2d8aeb6fc673f07f9dcb09aca26bfc589e26dbaa8682bc51feccbc0514172681c8f8581b04888011f2090a6885572e85dc967274e65d199896a1606e20b92c048883e41214d07c2c04e48092f119899c390b034513)))))
(br 112
(br 110
(k 7 11 0x21ad383dc40f8c0b9c8129f9e4434d9e9cfd64429f81f13f03ba6e2d6ad01e4e8f8ab835268ee980207f947346a0858c023b4d891fb2f1fdc2bc889c7ec4e9b94c5357a309c389a85ad202448d4bf9d142107a87206a460e4112476a78c00dd8029f5a1c9120eb79ce0e026e0d61c1a08c1cdc0b9281c3c07493b83)
(br 89
(k 7 10 0x9a022043cd4c601c9a01ce77cd4003d22a061200807a72f501b026a228fe4388a8184d4f18be23f18c6a008d403632f706a9facd09ae203c65e17a8026a1340424bf4089a17ce8379dbd514c4059f8aa4f048364f01cd69c0f93d9fccf8671531cbf695506a293a2509a420f3f92143e27b205540cbd4c3c838388af08039a8fea28781160dbc540f1281c0ab8917a53c4d09033b)
(k 7 9 0x1ca3e2830d0ec3c2e012f6250fd303b0f83278453703cedc4054ee0c2f3f981070093b0f0123a174d03a410f612062a0242c2e1efa02a12f64d0f61e2e03dc234115104122b0f0b8b63)))
(br 122
(br 110
(k 7 10 0x111f125e40fb1647215a4872223e044547a82160e83a5a042117f13084743439248da1eac8664109110b250f21cdfc3d6f11d490341341110049f8a0898871fd3dd3c1fdb4362c74853409902f21d4d1e45cb38e91867132d03)
(br 166
(k 7 12 0x1060601968230f73f36de18915941797b82d089b9f84858098196882379988a654f9685dc823d988f7609030b83e61568123f4fb3968020907edeb217260fcce02494c28a5a025a4c22d08a1222161a0b26557ea8fe3e0847f144c05ac9e802208275f1230c4dbcca2e27c351c108e873a29f898161f8d28b53aa229825d3f37094d)
(k 7 11 0x68b808796105c936105f8ea49e8c22e9a3e6a0121f60f888581f21d04444117aacc20dc8490a68ca4f19c5a0b773b29a3d85848181281a429a5983ec721634acc0c041ec442c2e49c8441114d0b4b9af90309450349a6a2602a92248f8582e1abdb081745e4eec2d0b44f898533f7b0b150bcd326120609d241d0743fc2479208b87f2e849760921134d63)))
(br 102
(br 109
(k 7 10 0xff168442d088981ee0488812070316422491243dc3c9d86cb2c2be4e164721f60bdcc4e9236964446434d98be920062ab212c608cb2164c43dda4790240e2a060d9658403115e94f591143)
(br 121
(k 8 12 0x1907a81e6e7616cbc0f1a41e1d6401aa608cfac2ba3e21d7ca6a20e2f81aa612b1c4331cd61d4463f597e143c07db78324a1ab98223fae4661c4c6c0341d4c2cdf8782cdf87be8079ab7862cac60c2b60e5f96c3d7c0c64c1c1e321f46f438fc8d22c889fddd8e2874f02fbf8f8a77f251907d1f5fc735138131c638f994be250f17c51af03c94640f07d841a9c8893587510779)
(br 111
(k 6 9 0xd259097b0ba238fc95e4c650ca4212f60c45d8bd52d83a185b315683f21a320c48c63de85a0ab060f8e2a9e1185521c70913)
(br 119
(k 6 8 0x54b4144571c3d23868e8431685b651457f1c55e42d1e4f78e0d047760a86be81bad119767191d471c0d8f454357c4f8d9646b8d8f6b99f3b4307)
(k 7 13 0x5688c5e8844c38885cf94341f5682ceb9d9b61c288fa988c84227a8803c553d45c4210bf1b150f1b544108f89f3b3686f5e65512701e8e1d86e8e6d51715f124131a7943ec1b1b81ba76f911c72caa240843a88fbc8514f3778d879a86220d3c37078867ced0f1c1dc88fcad4f91b417c08111d09af9f081f11d0db7a26621a03c1c1083b88d499432d25)))))
(br 115
(br 89
(k 6 9 0x12f4a78c66a3e06db4b21140dd5a9104c424440bdc405760081f012731d98b63781f0c2f0ae5e6de91b6cea42484229c41cdf0aa4bd29e4fc8ff7660ab53b225e90903)
(br 96
(k 7 11 0xf931c6caddfa7a804a2a7c5b6deb04ebfe4f8cedbd7ba2c8025707ccfdfcd8d74fbc82169075500f1603db81d18e1dc40fecb483b8eb62a3c8613d16ed22a0e0c37603cdf59336e288440dc74ec6f34e8fa4807bb61d95b2f)
(k 8 12 0x54372724817ca24dc925e7600c5c03070102f076101d2417b08b87a171642707d8089e360ed26a079491f8710461018f8bb1837791e85c931cb523b1d0908a021d824bc728b82e0e00c1e4c7e4208b8420e17f91c672fb1da90825ea1711c74e507c30825ea0f42474e5077f8b0ae3655dac1aab9fd7cc9c27c9cecc65e23841a79d838a81769108210737011f05c170d06e2e820ac4a1287e9f882b3771790f24249819262cb083b4f0490eb85c1faa43e02096907df43)))
(br 106
(k 7 12 0x3999c1d5e83c4c9f8c39feb13fc60fcdb9838d80e01f9b7107c3568340d0060ebe64e3681b3e0fba64fc048412868260e1841c9c158389404177363e1b5ef209b071f16d7d84792280ebe4a0487c09130315)
(k 7 11 0x11c7906c3f43e8db49a813854d47c155d88add06d3f7d0c8c65c19644f2f02f0f0bd84d47c1e554045961431e416d65261d7c5c10e7c1f0850cfc1cac4f18c1f071b0314369084fd40b878266ea183aa845a30fe609d9b7aee0c548c024b646c613e43ce27c8a7706861a0601e3e3191c49bd8b63e6ac2f208e1a93099082bbb79176df0f3bf835e5dce83f21091503c7)))))))))
(br 125
(br 195
(br 87
(k 8 13 0x19602c5fd8f191a83fe302d849c4ac88164e7672264cf06556d4ecab09cd6443e868221608894732bee9d4464078880e0f354b8102c0ce28385d2a0897f6a4eb3420582e0e0b89dd4028452c9a044424db305c22a1c54512c16058393898560b5f0ac0d15909350c835d8b2dfa10a184a1a5390c089081b065f752138fc59b516c0a2c83cdab823c4476c42e077d16c1619e4416e46404004f44e2baaefc7f61e62852c4b021384e1e6b210d7ec95272109)
(br 115
(k 6 9 0x11c7a097af7702a3a0825dd8191888828081e4b0223213aedd8220105019111507cbba38e8160f0841e3a1080f713972509)
(br 143
(k 6 10 0x4a9d8254f0f98bc767204f76046cc14740f8b92c334cdc5598f8b8283894041d40a86bf62cc965c412709)
(br 164
(k 7 12 0xa10f5fc70688a1603a8e0ed08da35e84edc57c1ca387613a1450720f3df2e7b439286e454d4b41d9c96a255108ed71d111904c0b5f16a7251088c828120dee5043a1144e82160a151b514a8551111d03eca28232ea1424a070f03c0f1d7504a3e2850228a6adf99c11079a8e89811e3c44741d25194b)
(k 7 11 0x94390a91d7502a88c801064ec752c0282696a21b80af625c7878ba0f50c15841c12cbe51c1a9d8328e3a32c35a13b03c27614707870675d19dd4b4960631eee0a29e3a417519009430b09e6a960081f72e014bfb8a75390ee051d1119150323a350492c09074390735770ca3a30832720e0ae612c740e022323a07478759)))))
(br 200
(br 178
(k 6 9 0x49008532539026ea11dd4fc413c52145673c60093f1329c979a82b752e81612860c80a42d04645aea14c1d2c075d27)
(k 8 12 0x349626039a80d2f19086149ca481b8e41c551c0c9280f350c8385e0321ade66a520306019116b139b41abd894e5243281c9c113908f392d0b574964a8e0e8052d0e83252722586423c751cb4940b868320a09a588621cc80b93a1a7cae838086a2198896095d46754027011d2096ba864dc4b9468a432b12e02320a124204329016b07a6d49166c513034f4048e4a1741a0a01baa05210945d419713031251d0151d1f305e2b83aeaf19094d))
(br 190
(br 177
(k 6 8 0x1a85180948326e04b823243491044a5901e3a129fcc4cba6855808ab016f58f00a8a65076a301435fb264057b034324b2e2721)
(br 183
(k 6 9 0x124088c89e72a045ac5c1adc4060ca40a40a3202421a8290b12b6465642505222251901a4a960be524e00a3aaf8afa7e87d14028389441a65cc051fb29190b81)
(k 8 12 0x6b421a81e97ec660ca419210128433ca42d240b072709a108380717066745f0d4657ec8652020430129052092c148083bd8a1490420e3d843071729010f17c4d02958012c828c8860d23c01052b124172e4140464a445ac088eab23205f3d29194d029411916408d0804a459755f0b032ea2547a321ea6948681c714044c130385e61e6a0eca40e5089306039bf41a13011d194b25)))
(br 210
(br 177
(k 7 9 0x6aee760509abe6e258649a25c9735130f0dc7624886e4814b7b952acda114e4494114ca80ca494a681c949390d642c16af8644b0dc765a426a8d42d43592647f371fd2e76314d25)
(k 8 12 0xa6842c8325216925a819a137071ae0d4861e064a44744088669c6ada922695a42760882342b2d60ee5ab2ad01d2a1e8332ba24b8334e451ab683d890671565244790e0c5f0b445111981254356b62acd09284f3292782d03af84e831937115062288496f604f421391656042c4a9227f8f6252109425864a42d2507f4e2bf2b0276016524e35052950144495259b1dc5205b5195939))
(k 8 11 0xf61eea961d56c110d0027a0a32034f4aeab4d17eb205c0826044346419050147105c9d7c2ca4e405a9d7c15159a83fd151907a9a5a8cb581902cb37a0c82c5423b290ba89a0339e9216524e825a96449009480f808b908ba02e4202524e5a83c922911caba1810271701213702582ca49c4c05bb8160abe053436a028a42c64e41c0b04c1e961c81a0205c19483aa085ee1e5a04c642d640396801134b210ba8e0a482325f3d4d25)))))
(br 120
(br 195
(br 87
(br 81
(k 6 10 0xce2a068981eea0c25abe0c25a03750c25abe1e2d60081603752ac5a27462c5d4be0021a0e26a201e1a062f8581a049a87a8343077d)
(br 70
(k 6 11 0x5cb42f36a8c2d06e58672d04c34fc09a680d168983cd89a07990100205192680a0d031100a06218016700664641c8c0ec511b1c8f8c984430e62e05190733)
(br 59
(k 7 10 0x2885b9b08b58020ccfcb109808d8c8078296b08050105c1a1d6c4740a220147c8c318286fd6b172ac0a121e0618cbe51e6498c61e1e20b83626fa0121e2d207e8dd185823150e41190c05447c19a8898163700b231b3f0ce36118798231b0be6816672d01190cc1aa986867191a8d11543237d07)
(br 37
(k 8 11 0x58879441b0580b091116c6fd6b019b16c0b5fcb009c103878d41916e32360c80b69f8b605c3c0ed605c999821cb058210911024651b4f0346605d93aed6c600ce1075101e6e2d602086d6360430f1b30735808108bb58378ac60011fd694521849fe781103dac5a2e61192360f102e37467d0b07a176b00a3e5f098da68271e85c041fb88ca6a1da180a05f583fc92d191b0789)
(k 5 9 0x541d1341b036b518c2a23e168c42d0f10cc5b4601a8898162dbac462e320340c130b7d)))))
(br 122
(k 7 10 0x42014446421828b5840998474016a41ea3a0987adf6029f826fa363e18ce42256a4e5d042c0b046820ec5a18211521aa23a32885044c1e80904051444c6c7d344ae48461f3df18e31b96804b3918c8e8190996a14a604c8e04bdef91a087b099688d6c0589846c619c54315b02c3f67234303f6723190503)
(br 97
(br 115
(k 6 8 0x2fc285b0d059180b18d9c8c1f0986821c584c8c3c4fc0f0471686118f846115f6b0633601a98674323a3)
(k 7 12 0x11c3b0f108616673f00c330751104185fd1c1e1c05e599441038750ab7883297b1b9818060d5cc341602c06c65edf6fe23a8c08ea3083e1e1103d95bec7707b8223ed61dd18010066c640733510431f10b03c1e1c449ac64160cd84743f3086160eb28011d0f91d48185b4306751011907731841f28c742c1f994fcc0b18d941d6491d4818674317633515f03123031907151b))
(br 77
(br 115
(k 7 9 0xd61e239f8ff2a0683d0723022b60e8153f07238b4318c06a398cfc1b01a8e860bb1ec837463e018c6d5024ec3c01a3ca88e2089971a3ecbf9459418868864604f181a09d500d4651533f13)
(k 8 11 0x238380796c8c0c3319c8c1c70b1859426301c6d0fd144531ab8f40c25a4549501109a281848612d25495230781b1908650c8ca1687b18180c8fe6a666e144fa8eca0e2bc0c0e2e2097c285f514c65a110b811520627cd4860e1840fb1cc75441ccc070f10c2c076a40c430726c43a383878c2218470f3507330c65aab0b3f043030900c5c4420968891f0b0263a319f9818431ab983a894707651b))
(k 8 14 0xd888022e024844117309682a083be152d08c080f4101e37e95d8f8d8581e07aabcdc1ecdd041fbe0b1a91d1b5e82701212c456ec1689839d48e8d89fd9810b40fab00f3f45111ec6d1d23210903265262d00093898d8fa07a8d809e39ac0a08b83ac2048740f741055025d8d8f85802409c9d2df06e366a4201ad3af43d71c541a9cc081a97f8980e80b99b8d88544298687c1ac0837511b5f0762a86c206b0e076362a21bea8e38c7512d0f0733)))))
(br 205
(br 105
(br 87
(k 7 11 0x76ce3123066ee10f286822918aa18013fd0b8f4748787e6e360d6060680c2e4e028a112d202338ec6d0c7c3851206908093802002e322767205ffb72d09f3c3f0b40627a40cd443436deadcb5ccaa362616e27dcc8096821490460206084045c0502edc3266c04b419db66c8c6dcc1519cfcad3302ee613015519)
(br 102
(k 7 10 0x2fd0da923b2f07c230926fca1f60f690d405d44d4e47287d892638de3ca1a899ca893c080be50027244a48fa49155a7943ec15157942f0ff8465f150bd8eb6e672804aba713510adc7513955a5a050f1b0728e0f8351f170115c65034d40d2f811b21)
(k 7 11 0xf23157942da197c0b6a2532f01197317c5f0cb9c083e5f0c87302078b68b43176a2be018c8d8a81fe510c0d340e47ec2c24b58e4538c90c6a367e238218917dcc43471b6505401a7e366a3e269162a861ea042a0d90af87a5b408032315193777)))
(br 111
(k 7 13 0x1ac214088147d15080a026e02c26ea0683eb635a0bb8318d97a9ac14318d82d2ded939f988617aaec9c6da1b5d7b280a06c143c130361e0a358135b27afdcf008f04dc040c908d98c5c0f130361e0ae611aa83ad1502b6ea137b29)
(br 99
(k 6 9 0x155e5f18cd63d9c80a365a196041a89e040f2f833eb65148d968b8896305fd75810c6cbb61c92526524e09e447a361608eca292701463652f813e9291b4d)
(k 7 11 0x4969108760108402e6320021a3e5f4d0135504dec5f198c94863650920f7815f02713e9015cc2731bd94859c81931ccc3c190501534010287226160ee265a02a68c616ca20c842605268ee088e69fa5ea099ddf489490b5f026aa1ad7cea0fde945cc2f808cc084ddd401c3731904c0089f48510d554d09c27314147bd24485e2f50e4ff148927730b291b))))
(br 200
(br 105
(k 8 13 0x1e642348a9181ca38375d9183c6cd47c0f484242d01e8e6a362601535231b1902436860b4d419c55da462d431522a06267b7014386723058a8d8c8289908cbf6024d486f6309eb48a86209c0427471f11c1226188c9085a0597c8130aa1ab82a6a89815dd2f73c65b46ccc67068476e0d8045c13808270133c6cd47c271345a120ae16e7f485ae6e236260280ae60dae76e5a036cee64619c8c2f0463e05670155190151b3300514349aa191b01674329)
(br 177
(k 7 12 0x3c388632608879488210dec08b994e28862d08c9ed8220f7208bd29c50631f3290f1b0b021770d0e652058a85bb63a0a42adb1d042ee1a051146db54750c02888c8f9d8841028163bb6046820d3121930a65200b0ac6361b9087818a60172c8b1602d1500a280b0bbe659162d0c2a94c34018583c2aa98b4fff04413b8a6f40fc7134d)
(br 87
(k 7 11 0xc24d6b3684e72920f864394347d341300aaa322244e3e16720e87f91ec7f654e4053a90c05196b0349c0c042727c028ba199461276b05c31051122eca27396304c138f310c893704cc6cc09a0ae2d62f701f36bb303915050e44f173c04e5f2163e64878e2434d89e903c0a0f969843187cd940c1304e5f23e1b8785b989a5e944bdc0cc7c64c24d89551b)
(k 7 12 0x9a2498d05ac134dcda8e0289d8c268289cdb3701031b6162683a8c85a662e1e1b4649a0a0298a2617b190a861b43e6664e16362386c2e03c6c2c1b0158d3504268c6d6835f120c61618c2c74e42689c3539632ac9a8e82042ea02ed808728e3b8720ac6063699c19c7cb49a6a026ee6782b3b1813375d4010567431b65))))
(br 105
(k 8 14 0xb1026aca04d54010040f351f02c4d4c4d09ad864a4054626ab622d6d0c058a9540b535f16e1617e4b71fb35c51ab2443ce6c6c046414190438e108ba88bf9614e9c1547d46c024046c3cc640043cc6d0c140aaf90c2100b12e505d446c66ac194c812049c84e3904c7b8138f90a05fe40f93824833904f02156e8121f1ee07e05fe6bfdec3bcf0a63ea10ea63ea1a1083cd151c706d020b120282e7621988043bcb573533)
(br 111
(k 7 13 0x18c029b8081dada198c1557e43f60a320dc046b09b52ed007a73c3580b99ec7ed9782520ea43562186444534d044134d16c5fe0c8085b71438fd5f903621ab26ec83480b1e5848750d0c63ea6196f6c6435b65)
(k 8 12 0x43a090e056101b8904baa4c1d4443c0a016257c010044419aa81e6a10c0445ac19aa9c948b8c8111f49807dcd2702be00b28171f49949c8491f078f47f51e283cc1387a3e63e14e2d58278ba189c446c1d044a44162a4f6c416283c6c242c3297d6c532a8088f97fa56ca4051545f1f316c09adf495704a424638497c0297e2405598f5947c0f84d6c298683e6515be904554a46c2fc18ca77028f8dbed02411855b43414d))))))
(br 115
(br 195
(br 110
(br 97
(k 7 11 0x8c1d018683c40e80c456421001e491b380d181d019183c4118ea58211d2d8236703a308c118186823030f1162a7398ea58111d2d80e8d3c6a44b1043a03a3004cbb247444069181d48420e8881a31035f71f916a0e889881b0f5a83a230e1f83ca300762291f3046078202ce2c85ab80f1b04504730b34e22211d02a6b054af230f10d037f)
(br 87
(k 7 9 0x424d53d0fec3d2fd0261a0b010021a0dc3d381a1d2d81a060056a26068bd3a78d482e0187b4eaab5022263d0444a8e8180859da8985e9cbec14c4c3c7a0e85c03130103db5130bd3a78e193603b662603e6c5f0c29c6c9416899263a02ce06ebdbf0e0f64c23cf0b57)
(k 7 11 0x1b1f0d085159300c222682108218fb350a7d607c54a2a23a90904caa2314e16ec7407c50a268210f825103cffcd4af0a82a29e0c7d8b11114c3cffc2410a1c8ee600446c4850c54c4eec752c9503b0fb325c250f171b00626188031f945b436bc0325c076a11154701eb60747f60f11130740e888981e4b88adab8220681a78481d688a8bc4be897b841dfd53d77)))
(br 96
(k 7 10 0x2a8e8111d5b2ed0e5dadc4d04b5128380e034440e86b0b582a2f3382d641406eae143a0b86cec3b0f87a3a4a02d7c4552f1069e4a86c2ec6090f504f3e0909c06fd64098d8c2013d5129)
(br 89
(br 100
(k 7 10 0x1068253948813fb9d81dec8aade0c7c431d3974b7770387e65a9079e1e2511294de81e3b028a44b0a6ac02cdbfa0c28c60702229a71b044111b03ec832ad4034e36a20d574527f251f0537e770537e3191ddf2462085861225c8c22ee0094f18654704411bf14b83c6c0f61843521212eecbf2901d5052620060d14b5773b1d)
(br 80
(k 7 10 0x520b1c088221fa25c6ca309d72d58d041e908312503075d0520e0150614512083c74024e24a2307078ce0a069601801671f01c630328c148599c0ea4671fe303d4014525471b5773b2d)
(k 7 10 0xba07fb56e0e994165188989756c051476e5a4c8593f9cb5b18c4ab55d03a962083a96460ef6e5ee5a1385a02ba7e7ea215045e98823b2075d0ec02ced180b0a960383e3bd90418506c7cbd640a424440346b60068c1b1f01c29a9174ee0046ca47f8c05ee9d96cd82f4b10e0197a5828694b16a179281ae838d91f6385d01672d55)))
(br 75
(k 7 13 0x2e04a06ba0e51828836d03b8a1701083d9657702a381d55a7b844e03414095740c5d1709e3521f905c50a43f2ab270107f0a1481404f45903404c706bb81a0a8e861851c11d84dc53c1b281ee612ac3b4f6a366a0140c214112e0ad605cd401a385ddf643ba092a475b16c2f5d055963)
(br 166
(k 8 10 0x54b63a1b641a286aa846565201cac3f2a93e579068e6cb465e48126e11cdced6ddc270764a112f06f060f083eb1d111507592114fc85bfd505ee2764991c0317039b80ae80d1d0789645ba300cb22dd186a5916e8cbeea402d6e8c5d0cf927723a907e5ee83016b746bee3f2328b70e15858d61187886bf828672d208471ea0c982907904242c0f40c8c152920c693f1285202ba0e338ce852b21c5191b3ae84601a141e27e6b0d05df)
(k 7 11 0x3e45dac54828022e36520285c1e5a82e1f4e02a7c05a79712a0a42822383b0f03e4c176209c3f3762e2ec460917623af0497dd488e3f208c3416fe0a0604814611c612ba4a91ddf643391ad4239d87a585e058bcce5f65292e653f1f90240b057f591d))))))
(br 190
(br 173
(k 7 11 0x3282d049c17014820b94cc876870b6522e018287b582e1835e6b03053144e1600d6c6709e2853e08292e2766ca03b76290c8e2cf6601862522e608636601f087e27d8c6cdc2ce1705011b10405b7a882a606d2eae7f058525416293b036020c8be008c8f99766497248a42c451d878e805010ec97035fc143c1dd6c1b82c70b0309)
(br 177
(br 166
(k 7 10 0x13201c875d1d250d207290b0152f50b0ba0756003867f0b0ac0e5dab6f100d462e864be2e87f8ed49b800a288b13ce37f8fed13ae00b89d8358087983a037f136562d8befe3da5521437042b6f97c1c33834040d115d05)
(k 8 13 0xb6c72eb7a92e76050ce21711a825bbb88d53ccfdc0b01e72e08bfb880669451a9527f0b65d1100e5dc42ecba2825214b9adf985b1100c0f058ea992a769e65fe1089503c312e068a038a4d404270f985655c10bb01088e81c82ba25d9c8208a28d4157c14b88225fe25d14ac02c75c40754c44bfc2116c428a5637dc4041083e29f620e97a806292ff00b36d9016dcac0306ca405fc47cc0f01ea65fe217ac055516cc4ac029b69f63a02d1852050301c119))
(br 171
(br 110
(k 7 10 0x1e45c095e54c3a7a288440626074952c097241fc1b316c5cc507494f5dc0ff3c5601a7e3aaa0acaa7a9e35202cf460945545f0cb7075555ca4598784411538741f0c5763a07c3bf88f987e9b13c3101110343c150681f662178200da90f304626cc7a00c3c0ea7831576b11e1c905)
(k 7 12 0x25eec7a046ccb38901ea7890057734448ba783b8799e8678917496ce5c2265d940703d2c1a4a6a089389827891594eaa20c764a208886e71015d19c6a08b5a9c157c338082b3f0884f6701050ba5b2916ddc19d3c7c762606816ee0eb382e289913c4fdf00aaae8761decad952387348589c30d1700d290b2743))
(k 7 10 0x1121a83222d624c44164eb20c9645f0c8213b17039b81607270521e250a432da2de8b5a4829530f994175c47e0c130e8351301e269e960d5c4174f5d2547a068b94c48c543304642fd9886028c818b80601ef8fe0b9a9122d977150c7c05d25757c1cdc03416445b045c5fc171e9a80a0694af81ddb00c14017a55ca4641b8a40ae20f47c6e053f436b01))))
(br 110
(br 87
(k 7 11 0x363a890bdcf0b090544600d54340291800a29b55434beea4352d5c4010fd85801250f46c00e78497d80122a5f27a0e80e78171ba712a3a069e38605474b7710e52dc3c6ebe1c151548d9cb70b57)
(k 8 12 0x363e0947c3418c28263e252144606f201fdd0f88a898031306a9a15040fb9327ee468506c120fdd542a0fade92868e81e0550a26820d8591baf1644f012511424752c209e8351b0489812898d80d0309474fdc3cc04a781227ae2380186918fb8c90f0240c4ebcb74d8360e80c8ebc1b2501682118e848abb82b0304656360743406d79fa8481b1f08404eb888e8ce0d031f333da20ab52dda56dc105))
(br 89
(br 177
(k 7 10 0x31d4cc715574c40d0aa8a348d4e25ee1173c07c66212f3c630353c30221a1044e224fc81989b64b5300cba0afe1490477a08a49c07a30027a970b42f70d1116669e303754847412ae88cc7551a42d0b1503a9)
(k 7 12 0x9689870445d7f0d47195062581d7f0d8901251940b2918caf10b82ca8e8201606020e4e133365a708ca6208bb96a69089486801895d085290d14e1bb603a5882c70fd52cbd2947d0a1afeaa62cc9e039af092e0d4b47c4b530f508f2e14a5c2d0f351365a0d1f1041aa6ee19d94c4bdc2e8384603ae9fa832c2b890c47350dd503e1a27d2c1b825d051b))
(br 75
(k 7 12 0x1b49b689951c069486e1281a44b39a41fbce2ba035ac1404013883603808680a851ae8a918d83b486b012395603454746d94d44900b2749d11a26e2513a390a4f9180e471511dfe44fd7305124e36068150d0500dc105db03a79029581a4a1366ec369068228fdcdb383ae80a1814bfa8925d41270522e056b136291707ea1a5d051b63)
(br 166
(k 8 12 0x36fb4aac72b074417702cce525a0120602ba014ac3b838ce0a02ed91823412f409a301bb809748ac2c0167292d0a4292f43c51414b180602ce3081614340153d405090324c2e524c84ceca1da41a13c059c8c1c0d255ddf0346e61028ba00eba01c167ef8483bf0dcb0dd370284a9c0d212a403aeea86938ae9b8140514174158c03ae8030d2e8280b387f21fa918039b814049ea9b5d2b8b)
(k 6 8 0x2995ac676281f729171b1384269090a4416b04282008d2423a120b86759051b01a5d317184106d885d4c2b0692b825d05038b)))))))
(br 110
(br 195
(br 123
(br 77
(k 6 11 0x11e2e03c5c0f074f11e1238c3f2e2e062662f2223e1c8f17a71f712605a78461ce852f2625c442d5c243fd01838a8093f00c2247afe87c0f5221c3dfc4c179b9a286091b429351b3d)
(br 87
(k 7 11 0x509d99e47f18d7246f9cc242c022429955004ac17ff085fe4201730914392008dec4f4741623a9639845cf2fb0da91304c2357026420987f48662bc34bf620f26d5226aa04c6d4251b040f32c8b6f43351017317)
(br 122
(k 6 8 0x47801d291f068e0033f7ce17dcce94264c870e6127fa00eeec47423062466608c741f3986d48121f7f13)
(br 102
(k 8 14 0x58d884011084807a73502a0ba9e481a1e9e49926060ba885307df02e6a710f29c4223c1f7c28cd88ea10d0f5f71f90690b38b43037650a780189a78c513df1cc278c239db881f05d444cd418a9817be063cea7920f7ff0c4461a81e9e2e0885afbab81889ef821df025cc1c05cd4874fc910e2e42154fdc2a8687e8987bf840e48786abb21d76123a14d2d1e0a21e36214f156041c110b7d)
(k 7 10 0x6d7f7026722f79b03a018757c46c030768462b34a02e0209210e7a2360ae9f4a00e96fd668c1304c3c13410d42f47dd8ec181341001235ec191e7203e95067609e01555ad381507ea744c1ee7460e02aa2439ff9a8054fcffec50e0427ee2a0173091448721bb1d4b)))))
(br 111
(br 102
(k 7 10 0xa0f770ab3fb10e4c982605084e24f40c99f982febb8b81204bf898de220425cc6b1f050d60ff6ac24843b8bafec987a8e611ab9f4a4471e88e24c24ff45ff563f89873bb1cca41f37dbb8b8ea23188833f502adf792510d05af0148f7d10249878f391e16dcc1694c4310553e4315b2307)
(br 158
(k 6 11 0x1304f7c0ac98e63b760eed8538ff41d3f347038a88e3446ecc1b4f131ebb850ac8e8590195074f42d07099481b15004af49ac4541e1491ba80d96406dc07158f20429830d05)
(br 88
(k 7 12 0x3a131beaf0887ee6366181c8b4f5b96c55dc57b789cc73590eac9af1bf5e0e1f20fac6707e85f767b72db98d83e5d9661f6121d16ece1f988383f0d06ddd8b5bb38df75b5e420a0fc49e3a338fc48f4f19edc176c170295e03be9581e029c801c31f401c38b07550012ff508385c47acaa46757057329)
(br 151
(k 7 11 0x499bc4dc1d5314414c10a6f43cc115d46ec17beba14a147db83724148084212d105c8eda326dc3ac798aca7b82a5b964420db14541442ac801296a4563a364290ba8649882ed81d75042d8808ec783a42a7d83aaa1a527e0eb543e0e9b883b6079260f3f30f43d4278d8471d81a977d9)
(k 7 9 0x36f9c1d6d8b25207565bdd3dc5b2c475b7b201c1431e4949a2b34f08b462ac7615c4fc73b1a0451db82f0a6e08414520202404ee1670cfa52159dc2ce194b7ba7b85b373aec803964af21b7052dc1a7d293f0f)))))
(br 105
(br 87
(br 68
(k 6 8 0x164a205f5a1b5514b0033227a9cccfac19d089933170563d542b4847d4014988f833f7990023d1f520e66d423c07242a217321c1fa932dc04a33f72b23)
(br 224
(k 7 10 0x15731cc3b55330764633370d212118546d9b28edc6cfc0f09936a209aa859232b059b73f1994a2cc19183390e2833908d85c3f402c79ccdb980862b993b920205898ad09e3e4b41d8d85b43522a3db5)
(k 7 11 0x2a118788662351001bf2707e4236b22d4034e0090d18e60fc2a51cd8798459bcd0103bcf04b83cf550761fa5a2b6a1168c76538d43f43832307e219b0542c2a8ada876a321c843f00c19197dd482f3723cfc3db50279a21ac808021f817cd2c80b9805dcf3405542c80dac7f816b50b4a159012fbc3)))
(k 8 13 0x23cbb04c3b6a21d3c8d44439187600d1a9878a206e44915b0f03cfc15013a75104c3c6c7b6aee0549b7303ba71b1edaa88818f0872383136ae7f3b10e3fb46361e0786207b38a21f170121050379f71b00802df3906c118d9b82e0242008e63c23d7ee04099bcd776a1a805810f53f7ce6bf60280d3942d943956559d97d0636813701e8293cbd7ec0242a210ea22e3ec782c8870fd1b4f40d38217d714b0f33))
(br 109
(k 7 11 0x202cb87d89d173b98a0a1e0088808d88481416622e60a3e005d43c7402444059757022b10970ad90e4b82c885fa113d410da5957001131ee19f6d55a048013d2b5ac981241809061e20470d2c52a7b0c09e285fa12aeb2012230e177dcf0140e4b41d11c3137329)
(k 7 11 0xc6421c4b6a206e243bcf213303647a71eda8ee1304f7a336fb06e9c1b1267fa12422221e843c33478021988a3c7f16a7435cd999dc3c10cd8dc510118a42220a3e5783c663983e660f3f16ce617f4cc4e422209d8c09e783fa316c40b66e642020055c130227ee332104c0554e411d18b6550f9a241107a78e194619e1fa3e66fa0066c4607ba4637333576b2917)))))
(br 123
(br 187
(k 6 7 0x1e99a1f3f898cd07899020dc489f9e0e964384c793107e65c039087131790d7367d29cf0078fb1b01e4229018917)
(br 178
(k 6 9 0x8f1f1f11507c5d4815304c5e63fca8a6962dcec5b8eb36aea62f4e2f85477b70ee62d209ba89204c9812e616299d409aaafadc5c3301c0283a74be3)
(k 7 11 0x4b8ba0c6c861b98a9e58a4ca40403f64740e256c47f130d02901b12642b930900412260483c7902199080f5701e1ff017d2917550521487d445127bf89829011446c0da983a58dfa038f78c131e87f8581371108a41f11a23601730ff066421f8bc8a2009c94aa8be68091d2a44c0f8e839733fa5c4c343146c4c7a24d0c242c1c9497c1b331711)))
(br 109
(k 8 13 0x738a590e493561247cc61cb805c50f24e08050fb1249ce73489017144480d98664e22112223e0b84c3c1b8ac1373c1cd023261201412e62b39290441f05138591f3d0140f052263d02bf8e080a7eb8a4a852261cc7c14e4110463c5904411e5b1c50a4970f4ad664c590f091d18c721b1624e66f08093906c1222ae2a5887711875b015acba93824f5041cc0837771b2dca44903d2eac348e78c29124fc9d6404b1b2fb293706d2419f1e2a0d9887f73b7d7390507)
(br 105
(br 179
(k 8 13 0x13560c4853e3c450579435558ae06e7ce24abcf51714b05ee5f91c55cec9bcf01e00dfcdfa6dc055a7ca8a99936ee25b1b7316f0626576a2558cc0c6c541f1ca3c29854cc0c5b8c56c4df1a7815eb0a73662158ae7f73b7711b2105274337d1545521b70b773550a78ab31e0211be99b15537522a839cdafbdbab8285126417a475dd944990573019879f4b0c5c57a1554b29)
(k 7 12 0xc846c16dc2925842031d36e087a50efe360a6e1a932018e5578c4b1430206c3d5429eaa7623d0e96a605d44998f3126c01f48a839afbcca58bf4f0063702aa2677c0dc0b99882814aa8b8aa29a7c8a732960d11b2fb5f709e375619e2bd6205ccc48127aabf829b8995509b4fd678db881b890273c0936aaa78550a94a623609dd3f33))
(br 111
(k 7 12 0x74f2ea0685ca43728d06bf228b04725887c6c7ec0d0aadcfc1479025d42c8b948ea0a4fd553a0fe945909b7050f07cc022fc87ec6c0fdced280d8517b8013f004aecf1fba5290b11dab06c0d80966dc14ac0281fb65d4743f05c5b10143c596d815f15469e0218a190c9848883703f40d02e48f2a35e028aaa7a9d45df4a694053151629930933)
(k 8 13 0xa1edd8be16d4694cc0f1d012425780f8d90d2824cc090f0b6b209b71753f1b07c5130222824c8440088e182a8f8ff8aa28c06259e42fa088b60ecffe143c1daa99ab81e6248426aa720431e3ca88085989084dc7127817ca7ba2e6cfc029bd29980a4497605cd0e4cd21ab7127808be1de253a5f0f112420a223e1084c0d5fc484dc660f83c4dd883c3cc1caba2564512846eab9a020423e7d23a83e61ae60987e016780f1f6b215511291b17))))))
(br 96
(k 6 10 0x2ab2c7b6502aa2289a835814f503e9ebba0e62aa2b6661e40412c185351333d1bcc51335b17124452cbb8142c0e11b509a999e851335b0cc16144d465a7abbe381633051561)
(br 166
(k 7 10 0xb154a405f29062a0a1a1a82e5200cac893b084012b058f82ad8062a8b80b8146c121e7e11e420a5f8840c292ade433d180a353b211701009dd2105f340853c5cd495742d9885735c85069e05c6d062b90ad9d8361aaad3f49f3b9933)
(k 8 11 0xff506661a0e506521643642015d205cecf0a4ff4cc5c3443ccf1c00d0801a14f12781fa98dc6c3141808edc42ac19cc7f302961fc4e923c8140bb3644a4042506ccc3d96e315b052b06c0db7881afe678e00434390fa5206a98d86e6b0133164363580ae8b9a8f866558580f3514205545fcd4cf1c14808240f314c766f150e68011bab71009213305938109a4c4bdc0fd006a4250098f18665103f4941ea60d8a4720f3b354b13))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, true), (140, false), (139, true), (162, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x40030080140000000000000000000000000000000, 0x249709e00000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.result

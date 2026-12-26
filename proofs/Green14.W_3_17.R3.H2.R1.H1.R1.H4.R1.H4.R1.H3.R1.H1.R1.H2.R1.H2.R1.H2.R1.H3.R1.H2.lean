import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 20305 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 172 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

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
def choices : Nat := 0x41a00120bc1df8fe8b441e4ee84bf410890b0260a0c05051ea2045c0a102307bdc720174404161f7d84dc4270a865f2ed1086830260e075e8ec0d97460f3718a03cb07d3ac4a3119345bcf01c3a444db70bc5d42c123906e2d150cdde9b728a474a96e0b9a82f26b748a4115b61a4cc38931ace66ab5c6849739f5a0d332b68ee55383113e5f6fb399a5c508ed1ee0219118c352c215784f6032910cb318fc8e42612e9929d28b20a8593d14c786056ae4f8a7272448c483b1790c68492d5629e5b92db2a0202bcccb64d1ccdcc7309414abd3cb0c947451314ac5b36ac8c46f5d9a97cae2bacd68ac33a99565a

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
theorem closed0 : ClosedState 279 (0x1030000100000200000000000000000000000000, 0x249609e49240000000000000000000000000000) :=
  (br 137
(br 139
(br 111
(br 110
(k 8 13 0xdd10c27d3350064c318d8637b27008784b03b1a01d70044e621a0eaa82763248522a928ea98632711a6f50ff37d54740c840306801bd530166616818345394e361a036f54b0b49e4981a7e676613f1c13ce47ec333f108780a0e8fcce4cfe41d17a4a160a23a4e032d559f00c03d30922a8196a086a1d01938a83107e3a5a666e8122700474d4ad0f0140ea1a5cce4c340f00474350043cfc0e998264d3c1397884a2d0961a2513110337)
(br 166
(k 7 11 0x330a62613998680b711c48c1f61e8661a7eb61b9261f620a144125034351f38d1ec220fbb51d03aa60300e8e664e860250f986c6eba7424cf9227af206b86ccc69eb880d0abde3e262035254c218681a6221e44631e8d4349ccc1c6c530583f3f9330a616331f9a84e3a2980e1a7a12816335b0315)
(k 8 12 0xf5856c1eb3938d8015b002b607cd49d0c330474c01ad82510f4c0c44b44e2a07d83a04d3c9d0d342c5f9184e86244f46c036983567271507ab61fdf83d271b0937f04404b44e2b0e2d8024f93a185fb990c43105ce7ec4411d30449c542de4030f883f370fc54cc5b1f89812030fc2a67aa0021b8d3d8707a35510bd03155b0b7101ea9ada4871010043e236120179e1eea8684304c164672a60fcd41e0a85a79383d8d9181a9c8751d0c068d812ce49c348cfc1e4e4043915513307)))
(br 115
(k 8 11 0x4186d9d030657fb1e46d059d030b4653581db8796ed70fa865034bebaf4203e61e2f33a08eff23e60af3ba8185b7520c7d402b5c35de3fcba81c69c8793918322a60294c0d9387ee482f509edd4c2e01312b63e202704390f9998fa84d0589c27b71ca983287828276b879c81b27cf0d0fd8307020c1f4d8200c4dc46c14050394149274d60723dc44c6c9c08c14c10783192a66f846c107831303412667e0fd74611a7060e3620c061e5207e948307155b69)
(br 116
(br 134
(k 7 13 0x7658838480574d2ab105048388509029a65c368c424d2014125e6027a50a620e726a279a41a6db3a4fe9990310a38a7cce384f3923c4f6d0fc9f092f507f80e9d0f80f827201cfc9f1f0fd8327c6b1afb47ec2b4701cfdfc0901c34134b8c5a4844fc702189ca958d60215030f)
(k 8 11 0xa60980eca664693c0c2fb0ac04240701cd20c5b42435f8c4c0cec442b59c69cb8278cac971d26430cce383f603a38099883b099c3c6c084d5ac9b11e0e1e6b12b2540fd36702b35070cc6b6d0f61151a44e819a664159a8385652b58563b210560eef1980c248066e57468e1e860a13c74278880276da29b1c299c8981843c1c35b41401c3ce5a403a247403a3c023ea0120e46fe6a3041c1fa03415fc3c4fc7333f))
(br 112
(k 8 12 0x4f2e5940e0185608436261c2101dbdc0349f4808bd2a818a893331136a108680179004d764090ce4c53019097af480d8906b12125c818f8b9133120e46236664c03a991a12468190928e9d81d9080e1d978c9928660ab58154f35664ec0afa40431278887f1d33073510c1980ee4b407d0c3ee3a1ffa40634152e574ade5442331cec63a7b29a4b908de4099a83926c73b333f)
(br 113
(k 7 11 0xc1930f8827850d01421414d4ac4e624e8e92b0b328182d550fecaa4edba98ca059973c1c494bd41302b5216aa65d503b90226a02e3f059302d223aaa2680527cc68d7054d1f303a05c982e78682a9973c34057750a0ad51f13102e1627248936e05c143e249cf53070edba09b7574dd1961a3583c702a0a057a56c5d130369)
(k 7 11 0x1f18e86201018362a9896e060b2e0d8671b0300a08b903529544d0f500c7ec9c0503a0503d30063f65532a08724e2a1541fce32a7e8271fb32a7e38568680edc06e4e1a1b9940c3c0dc9c346085adb4a7e8270d1940d720ac551d050d7a10d2700d1f70ff5e819c80b272db4c68468289f4c138684b60adb4804e6a0a967f255311821a35530f0721))))))
(br 155
(br 166
(br 171
(k 7 11 0x37d54dd9d0ecee15ac93bd6426e964f407743be77550ab1a2b590f062ca2107f246faadbdc809a6d2c4b319d123326fdc89118cc87865a59887515830b78baa42aad216cf4150b62a421f1ec9111375519194d727f5d47cd7244bfb755210c4719b1c56471693d39)
(br 189
(k 7 11 0x1c9ae39070e5927a24c5cdc49348dc6901ed2720e96348d296348b8779304907cf6a908e82e258873cd2233a2d5232a0172a01b6a4a921107cf047543d1259e3a72ca10c32693713a978a00f3a96038bc9922d52547cc4383a58e9221fd0b80f1f883b49c8361d19f0e460fa0f9e69379755)
(k 7 12 0x2c07e89bcf750b08838498b813820a446741c09396d19465490ca2223d95273c65d501e61725a49c8686ebf8c791a720f054727701a5ea02f3db40b390fd02b7e549470e05a8dadddd43bf2ee83aa816609e81b0b06c245c21c8d8aeeaad30617eea590fe0e6e2e0b88d59393d33)))
(br 158
(k 7 11 0x5d6a6d09e3b13c4f3507bf0b464740b989e89d0e45c0041efc4782ea5dd560c0f406542203a3c1d0b550015507175306e0d4ac1c943e0041c2a9abb8664460808641fd19c0382b577a94f0907a7217330130b188c87959164f4e412ac8b22d0f03c7a733a0addc19712354207864d4ec150721eee130d4434f87707e91b16439e4a3ad60ea4a3e4c896fc2119795503)
(br 134
(k 6 10 0x4202b2a13031f097551a4844907350840c0912402721e520421f0355190040ca58a869e9428b8033912c65e40302da5ac20c2ca6d20360f018309073d)
(k 8 12 0x430f310cf2543530e4cc236ddbe2507ccbf21019e7433791550041bcbe981e86ca060ca24551547fe565fe0832960212328b965bf0d411eaa920e52da0c45aaa6512c24741712d244eb049706127a157140caabc8122646555c45cef8f5940c03848da1d2100f331048e84f2dc9e1e25b87f9b87c0d5443048077eca762210cba0e1c998029102e9a65672e84825070c8760ed4c3ff4f010905c6b0641cf4cc4d05e2422387c4286d610837b50f6504a0d550550d0f653b031d77))))
(br 167
(br 115
(br 134
(k 7 12 0x150a42b1f20bac237969f80329642161a87ec208e596d281c57a4890c44db79989a6b2d3f0bade07035478b10b580820c242c1c543c11f06920b89026a347969f80c29642b10ba5151f026060185816031f908e3fa7301007de31b080242d2c0c04b1b08c8de718c60637858ffa3c01a3b0c5a680674cc418c580898ef190963ee09830b071b)
(br 122
(k 7 11 0x2e81c310909ace0fc1c8c9c07aa4d41a21c67375852c1eba0f8fc1f49058da6802009ba5fa6a06318cbf5d5ce2c6c1b63885ba1ad61766c1a490583a0873a90c45320d49a8316f9b07c1e1a07e0ca63149039277b0b05)
(k 8 12 0x2e0fb880e0f887eb09710b17aba118886203ecc2e359c85803a980f641e26360a0881f050d60741029c8ea11845c4105c65fb9200f264401cfcea6916994780f7014707131b2702ac2012f4ba0fc99c17052300c183226c54bb966201d0400838881a91e58224eadd046cc40ba7f60e5ea1f1820e721fa80e72005c4274dc99d53130069391b7b832258df67061e01ca626366604135237126c0db597eba8085845d34209a83236e33a2e9022204ec636152b4276335416f2d3f)))
(br 103
(br 165
(k 5 8 0xc9dc0ca387869c9383b2ecb9dc20c245c1f50c8327f6c104c13274b0d393f)
(k 8 12 0x28bd0508c9cba21ca43214e441a0a14e44830d270f39055df31810761a9b0875e8688fa955830841a55312f54c14043520d395303e1a1705d552f58f831540f2131417706c4e4aad815bf0411b5b138c9c812550842719390f01a77020ed547207cd406cbc4361c1a90b5a08319b06a42d60aee1620836622096c420d532e8421080d1f319530be60c3c55148323659ad8015b1ac9c18a99f41c97cb2504fcd41fefaecb80214ad817830324e9097c8343917313f8113))
(k 7 10 0x508aa5b043f2e80ccb74bb9b802a4bbafc0337550a406059061d60d5525dc7c1505b0b152103699158100c1dbb83b133f81370147486dc40305130711b0506c5a4e0e22a06b6173a00dc40a378ee0a921a74e4ea68d8615b07a04d32f5c422062a0390f70d4100d0f7d714e83669a05770b1f19)))
(br 171
(br 111
(br 180
(br 199
(k 6 9 0xf42a3bb38b6020f63a3e085dc155b3d4e87f83a07c75ecb6460d83aa9179bb8021b0c6c201775912fc6b77a47)
(k 8 12 0x5e97abea2699c23cf220a25bbd09c88f98bd0efb21b3f3074b647540bdc145e8aad92891250826f08496447cc5101b250f75bd50ff0ea7fa037ce0a5b1f302ab7aa0d82ab6d503dc059f7fd9103ddaa5a973a0dc38de84b2a2a220431f7b1d77810ea4a0ddec2d9097c81d43a909446443f5264428fb0bf4b6445b02a7e2220d87e63b1a71244b4947cca913e4fd4951bcfce453c15002a25488de81f592a5ec71929bc4474a99dd555))
(k 6 9 0x2837a0347d4a72de2d8284e710e4519f16c3dc394f16f01137aa9b9d96814475bc311361fe720a7a6603606cf49f55c49d0733d5b3bc9d9f111b0520442035d65511373b13))
(br 199
(k 7 13 0x138f2ee3b818d95c66741055446b278b2ddd16c1332e28b6462da382732a3cd82a0af385b2f78d16cdea1f32c596ba816a548b6341771c437c5bca888b6b138de6b5b1b1acca9b03e632c5f096878081fe651943eea38ce9223c96c363e6c96f294108fb584ee31a0d8d6bea00a46217ff0015bbd23bfc8f98b677e70f59)
(k 7 10 0x5d4d38f483a4d388d80bba055944409938dbb20d6264e5b1b011dc3ebbee87c9d468cade36b240936ca6f9fcc319ff4ff20400ce84f021fe3b8ee5b591943602965a165b402b687f81feca8105b3a6f0f33b22963f63b8590f10500111150e63a2c82bbb28084056c4d02656bb70f)))
(br 115
(br 111
(k 8 13 0xbfe51bc1fa09dbcd4b4592fc1c1319b8db8de0f01003f28c44ccc48858b31f36f0c68f118d7dd7c5e40fd2cb43f0fc4ccdc42dc4cc42333072710e310fc264e66199c862164e53f2733b3051b2844607f84ebf60a1e4c413a6de4cc37bc969f85a16a5acc44540109c6f4103e8d8c00c38f2199241d1c3e939ccfc5bb7bd9189a3784e2af2ce1f98459ba827336f7b05770613f590a802008ad2830e48090b4b1b4d054367b06f471b01075b)
(k 8 13 0x108226fc0e38059b08bae0c2d0b60c2d40805df37b29088d25866492d65025d098b290db878837535ceb160051fd13e3a489bb707f2c1b76b96f9f8e661052425a4c59be0e341bd24846f0ea17360f807e8fc5eba4c18791a3784e41b7c6908de3782c2088ea49e0c19dbe7c5969c827490140b39194051f31108f0a829dd95260c0c5253432a4c78226088f1f365498300a661380a160299cd8442e8e51c20c62360a776549cf8b07))
(br 157
(k 7 11 0x1d008377f008889c01cc41d87993c0129c7ec7fea3d53f1102f73f4f01cc49c4c1c96824310b34f372d2700237039d9662a221600f87b8ecb505dc0f9545444370861eecf1f19eb707312749)
(k 8 12 0x2f5c2724a99269904e1e31bba399853491d48e028fc4b32667f624813d6a4a984e3f027e5c90fe62eb4cc3fc72802277b2ddca8e6696024a739d70253c05104624e2611d5a721388e4d1f3314902a438d8281e10d1c749c2590a5fb709ca3bb99d98384983f5c14b30d90c9c30eb8ee3b8ee5eec229939ca483e63ba7815d717a232f35b27c1e4e1243fd7a2377390b1f01c930510e3a92378de6e0ec9cdf6f212d55)))))))
(br 139
(br 112
(br 110
(br 162
(k 8 14 0x4416f0a0a1c551ca88cc3449404d5f480a7c0224b1202377534542018686f57724f8861f7c50098ef686b344427849b879789204a3a1613cdc4c240753c2c37130394103003523a5aa202a7216131ef14128e42c6b132d43f65a054e426079687f80f2dc5a11cc0bfcd4942ff0f0121d9cdc539e4744434842785b1428a78a26a098688e3817d83d7a4158e8797f85686044b22b1d31c481f210260621c96ae641f8ff826199fe987b3809e583fe1e339882bd3ad18ca6e50f50d03a5a0b32c4d440f5337b23)
(br 154
(k 7 10 0x3638567c0a83a4c2fb08988412fb0a43c87986824440cd40fcc22061a337b0660875c24c44fb49c78371fd1980f2fd2a869ae4fd68481b3845106bc2084c3c1325030d03a1b43cc4c0c1369290466e0252f51f31f52a4b4232b1d3302b0ffcce6856159a9489f1b874acbe42230901)
(br 178
(br 195
(k 7 10 0xc33a1146f44324c04dc73e884caa1b4cca3262e43a980d4914420f9c3c340d042f08646265507911a1eac986281855018f32ff2481980f4bbcbc3c468132ff012f05fe6e3d918d5a91103b909f60f9018689901117accfb9512125)
(br 206
(k 6 8 0x911012226a1081218c9b188d0c1481098a1c692824ac0307ec5c210a47e40690866721f8d2505e2b2110989)
(br 74
(k 8 12 0x1ebea1b9486e1ba190912038f9124322437211180878480e453442f132a82ff231784878b887ad03c8a62a607ec1c08d0c3c7e4264be241fb13ef448c03d3cc0f6f93f71a21ebea284fdd0c8404668781c460797851219890c6928457783e8421371545ca66f946031f9226340f0065e6bea1187ec4c0f6faa86fa8ea93c48404947cc07a18117447d44c12020044c124610e34128bfc4c4f1047542404bc019294ce309213ff)
(k 7 9 0x5c9e1ec7b1ff5499858f71e0341f6261b85c4a660618c9708c0c3ed0c21c98b213124488c2f1264bfcbc14898d12f5090bfc2fb73931f503e24a51049080824c4521018fd2f51753c4350d4a489216b1f38d))))
(br 174
(k 7 11 0x4cc8dc8407b39481785a3cd4b513db59c13db59cac18848c607d4421abb1a2ec7c4c381a6495407ea93cbc21c3455512514dc61242da21ce3bd0ba88731147fe4c8fe97fc698abe132603e5e413ed04a2b090121e27a0cbd0b250d6fb094120994f1818085500c84a42a8180434229682ab98fc85a024a24dcc2d87175115)
(k 7 11 0x121a81f209670840f904b380921e32b05c820585c82ce2a0930fb593d81b898782f98187b8480f03cfdc865caf141f5148b20261e5fe565e114946e43c601e565e0f90e46207c80f0d312b09870151)))))
(br 124
(k 7 11 0x6e1a8201ac70b09e58262d47625a24a0987f47790424a02ea4417f0da10f4321c1f71d055098b81ee5a85928e81d0b00f2b4703cdc4c9d0c1d0565e61d0b0acce6102d7421d9c2cd4940d40cb50435076846e4e2aa2082a26a31945840d12e9e2272080f330561e1a369489b1808fe099242e4d4fcd3cc2999f1b0a2403ca6fe661fc4c37410d015d57)
(br 103
(br 118
(k 6 8 0xf24ac622456e61e573cec6f615dec0f667564e57632305ca60cc8d27b249994931703e4c71fe0a22327ce4a0649425830b85f20c929ff89e2135f1e901)
(br 102
(k 7 11 0x3acd417a6079586a1107f354702c46d41181dcf118d010a88e2102e8efe152b510ac448121f2f77f25c041ffb6819a92e33368dbaa20a5d958c1d4957046f62b1c23a6ccda380f918460d24119287f7b5fd08f962113a1147232b1309e3a7b0193516a3a47528e0a8840f7f2b0b27)
(k 8 13 0x7cbec5604dce7911124ad84132b5127e6f623584025b43f49f2fb8904e4f5025e5709ff87b969e6c2267e09e1c0357e53d4440904c099fcc39981e9c87866298992869190e21c3d4448d138ad8c0670e7f1a2709f7d20f2b235705c5f24f926038f506a469308e3f1233f8788b8466fd20e48c8d108473323350cf478d93250fe238d044509be48d1c9c21021cf2ff23ac48cac3d44042b1381a820ad848c364d446632902c13d960fad612331868882701e9ea352b61031110fd138390f2b735115)))
(br 89
(br 118
(k 6 7 0x15a9c11938b89821e3ab8259931c5c9d8c07ca2927ce09efd225998308cfe0225fe9551931701)
(br 146
(k 7 12 0x13d7200cc78f34f5004c75fd3ff0257c51418ce5fc63230ac543ce9274941b40e743c1747fc2a0fbff87c49de70f390a7d20fe64942a9fd8fc3d3e0c0f5318c613c4575842ec689c534697c8ba4a264d4bbd22784edee118fa82de725ca6274f7f01fe274f190f0187025355d2646d08d3a18354373cb)
(br 154
(k 6 8 0x1ea1ab383684584d57499308048187e213276735230febf2239181ea15b382715a391a7a856128349e246be2368ac0791974cc6711c993523278701)
(br 158
(k 8 12 0x7f0225ac233843c6560898c744684703172b5aa16017a9b50b0fb1fcac741191c4c0c9ab1c471582e1f61e164e8612aa32f16313d4c6356702787158fc6840b95b681a8fc929722e0fd03cac27859388b98a88a05a1c3c05ecba4870f9736c29e31561c5c935c86443879ae41549f3879281e0783296825c8039d0f170062e675543c324adfa03c8c2901e8e46064ca4c463ea7381e9efe198d12a1d5f73f95819910991735e906494024bd4aafe01f68ebee46150f2701)
(k 7 11 0x2524ee76c52490340c045cc23154459c343388ce4cca3558a34f55a484666128239cbf88ebe21e2e26cd4174e89e582205cdf61a0c99a3a740b83d3c07869cbf80f0d064230f25090b4327)))))
(br 146
(k 7 11 0xc700712c7754508b2e229880ee413cd44c60208bae06a7d0ae8221884a1878c70547ec038d450d58e068566e708e54c0ee4633080aa79a898c04751aa848c352c8ad0c3d3d400712c7754500d4e3700d4ee57f40721a061e01a281b8f40c4c45719884803b927856630250cba1e2d42b8f34f50b4ffd968b2e108720a342c3caa313c09d7310f250f1)
(k 7 12 0xdb06802115f0d42163b380f4338d74ac2843d840687a58b42789c9580f5d2508a5a822a279725f21d53d724a0264d142f0a89efe036341b8fc65c1092eb95821a1068d55e5a1e250835478d0d5424aac8235a5a1fe5cad3d43c054447a29da08d3c4a40469ea1e821a061ab8c3fae830cd8b94c8c4ccc10b387aba19cd44f50123093f))))))
(br 102
(br 162
(br 180
(br 111
(k 8 11 0xc54f91d85af02f5ab0f0273cab850d19662cf0c6145ae587cab42898692e2d494c48d0f69f25e655b78c2922ab0947ea4bef17fc3f3ce4cc4685909ab911ca238fe878f6473502325211067eace54c370d72c3e2d444048883f74d47ab250b57292863252f31897a8725fa1e07cdc7b088223b086942104a6d59282ac95240d392f50e4bf43f3d3c36c74db3d9c9a80d1ff15ebff229d27878c11ecdc4c1b86a381aaf1fab2d)
(k 7 13 0x18e68972071d63ef85583918540f9aaadc4ab0fd04a9e691f51363aaa16d781c8b95e5b0a1693c7c4fd29ac3dfc07cf8571f0cc31581ad64d8b5a92bf4494740355fa29d27e59ae9d85c734419b5e343906a6d3d3a5e21e3484aa904b53062691d36621a618ec2530ce53b4a01ac31ff0f034a909254d4fab2f))
(br 165
(br 119
(k 6 11 0x12e0f94f00e5fed42f2513170a92528d2c472f8ba6839d909b881a9cec82e014bd4e5f4258b8983cd8184a4705e2e12b58980a3e3a0b803da8bd7807230c75635712509)
(k 7 11 0x18f521e29e569a38f32238240d06d648fa231b909e5e21b0f2f0531dad0bc4f66a0141d077bab0f7962f9964140f6b01d7b073587a8986597df0964243517881f6f6051f0720084837960e0697ccb251891370398d4828bf20e9fbb5a38c80492b180e0ad589bc503a10799b031e406c2b5e3a38098685fda39b036382b56215f4266206f1c25aba94d5f))
(br 190
(br 98
(k 6 9 0x3f838f6711344717c75f00b661f1b9a669bd80f5ef1c20653ab47071903a223b2f1fcc3c709ed2158ea14470d2f6b)
(br 182
(k 6 9 0xab4f298e11ff8b8ecd606618d605192946b472f0f30c420d65e21e6dd5978d63e828c92859051f)
(k 8 12 0x1ac4d81a586b4f9105e8e0355e06d635f3e58038c8bd1c1795b58781fba3f0805475900f31daf0bc35ae140fdf6444d921695ac0d4beca51a9fbe5801470f2d42386a8c2afbd7886b69255624ab500c5f7932dc66d0a6582e4bf5f245900697cb4a0bcbe66bcb0fbfda869ca4f01cc2f098d782e1892818be1db586a8802988694c0bd3ce7446c3014dc0df5ec29be806a2618a23b1900a3bab5797879862f9089d0f00ead5e68aacc4bc6b00ed4a21ac0d2229d787d2f3313b192563)))
(k 7 13 0x551da93fb31928d12f0ca0831a09c96a1f2518296a5698d041a25f611d30bd8c3fc10da8ddaea474340f920815f46b510640d00705195300553193539020b4c18d2621a10a7e382a5424a25968281888e58474b05190dab1b67207981e6db414f01e0c9290832721f0d1d49))))
(br 182
(br 171
(k 8 12 0x5d09e564147d5f0ecb61ad6d2a0333e778a5a1ac0f9527f156c0985a5546340b9b5e5b2359b4948abe0203edbec0727cbcd6b63d964d60a0d67ee630f71ac043183acc2e6b135f1b1158a228178a956fd0950b5b02c474c0ca1ef4a5e2228887917178b5af8a88a13083511304a5145384a2267ff1a08b52776a3852ea93b037193bed04bc207e7c27752a25a3a30c0349a1fec3778b33e721f75c24642c5f6557)
(br 189
(k 6 9 0xaf34869130361d3b498303a2608a48b95e0ed2444068befb4ce12ca024a7ce0492819010445409570f42858250d43c742a06c283b429521af60653564c76b1b05)
(k 8 13 0xb8e8921a09b4c180fecaa48ca12694f04c1949530652f1ac7b3bc10457d3c3b32a980e83ef8d25e2844c096d5f8312fbe0d6354a6b190121fe34a3812dabe9f202124650ba2a7849a887fe17af4505c44b409368d2930746026090a6322f955b11544040928807b9fb817eba383dcb407830d0ab3f71953058501f5d051a56c9311150e4196bf0c1f07de41f4d1945094b5451a60c2f4f09570b)))
(br 177
(br 118
(k 5 8 0x36261acac2afa368171b1305c04449b570bad604ebc0f90445c5d6b012f303e4bdc173185)
(k 8 12 0x2bc7437ccf8540ee082a069a26b487f5db9214922156c8500c941409570b0ec4c1f7c310085f7c209b6cac1b54b591a010a8890a1880c032a1ac370aa681e547dd52b60d8a9ab2a4bcdfc64b686d950ed482a857d310955f32b0edac0c1449039e50183c1856caae5205abc058ff8d71a4680928013b110371b13036cb0735982150b950cc0249aacbdc622ae34f6170ab6394cc920e41e0481ca8742d5c851840655e2805e08ff83b1b524a118167ee157d0519))
(br 167
(k 7 11 0x4900c2c5435e286b2f1b1300e14b5898a52f0b9531c45017ed4e98a0c4eac395bcc03a583c0417b88ec6c4c0c442af142c4b25cc425be83e97ca58c44c0cac552483e16154e4c4062a04dfc0de52553601ee278f8a620952ade69b047140c6c14450892e0e048faa32f2bc1125c30b57)
(br 187
(br 178
(k 7 11 0x188165e0cd24330bc30365f2605aa829ce850ca2b7200c4c1c034500f31305d7e181aa79df32b925039330b02cc61458a94bc42b350f2f004622284c0ca544118381f1093280f58d018394800b98034a52d61b44f91d913d563bf9e640118dc92801b1a4e646c1ff24cdc0fcf681444469fd8af39d16d0f2f3b)
(k 7 11 0x4cec135f111440a2f8885f05af31505f2cb5105e266585fa5038af2f2b13510336c0192f683f13503c6d2501511103e44e968fa62aa24ea4161f4c44c0c165451893a37d05114010c402bee008fb948e2079566f4a0cc2d34bd6c18839143100949aa3927978132903e6bf0d44130ae8c22be8a22b0d89988071f8d081f28e11015f85))
(br 146
(k 7 11 0xfe4e818be6d19c180312e0631cb451983381e18c6bedae21560c0c97ba790a660197c03c36d070c436d8caca407c4753cbc3398e1b2801cc84a0faa450715d3557e1807aac96e9413d6e543a9f07aa69789507aad8b52511190b)
(br 178
(k 6 10 0x9e3860db417c1898c34f3b4c5949713c0c92d4da858c615ed8b52fbe1095640cc9ee1e25a30942e44c10b24a970b0940ea4ed1c80988d7ae08111b71313b)
(k 7 13 0x7307da7c04c44ed6cdb13abee4e8fb898450d385b40b1d97c94441d82cca6204cec22eb8ac2c0c039283e0d471427cec0ed06da130318e28265e6220da1325031896a0889e2828d8da130530614804360e17b0407dd34bcac2d6c36c18be1095a241c61a7b2a88aa368116d1b0626e36ce958182ca86d2b0d84a131642f1473008021f2be0653419790265219075b85))))))))
(br 97
(br 177
(br 111
(k 7 11 0x5b028f8a811f48f8b627d3f556475ae20859dac2102d0306c7ef1ae60b43dd2ef04f42abdd01ad3b16c0a0559dac169186aae1524d6dc435baedc2dc9c68ad0113a783febab3b0f12ac00dad61051b630540484c8d05611b5b1c4351509c499fb828db395a4f04fd639d6d59da68015b05435013b05b6fd00a368e123f63073ad3de98247e0c2d30d1ccd473131b472307)
(k 8 12 0xe20f11a41538ad99d34070123a03e48fa80e933743ebcab2ad340fd149e1227aac3435388f87890806d1328547d0690b59d83ea068180e0268ee6464e01a06af233f2d9e81f70f3158ff6215846d8a680305071b630652141654fc8c548e82b3500c7dc3cc1d973b06a1231ad83f03479db880fb2121cfc0283822474d0ab180e088a80a130d4274a710d4260e7e46389ac713587f95e2e5895656154d5b610e222194fc8c7135ad81d970741d0fb093b0129))
(br 162
(k 8 12 0x16413fbc4da2031eb880344cf4330c83e7a7ee2461e81e885a32e26d6021e95623b3812670519005332300533233d0472331998c838d108e3d2f13676b1b19a7e059c40d01828f8a8a303688029684c348404875923eaaf0c49e439a00eb48d3a94e9e1e0847e1a09ab2f2ac1d0ceaf341ad3a7c65c40c86aac6b030ac090ac2e6b130ad0d0ff0b8eee8795e2135827c3fd0fbb5a326a1a442d7a202064349e3ac65a2098240497c387cb8192d06aa226060681f4f01b7a86a020b4349e3387ab673b)
(br 172
(br 183
(k 6 10 0x148e808ba070b994fc2e9a8ba2e9f98385e1612edfefe29655701d6c385462202045476a06222a38d47b887fe2eb8808e85e193f3b)
(br 189
(k 7 11 0x4201178b6012915f0c0ee5cdace328199f13b0130c5b99c891417878162f3d699f3c10398296c1c6cc35d0ac111b1f99c2f0c809d8fe846065340e365d0ec560cd0b3807948b81c29650560ba798422f9f10f03864ec04118bc320a108bc00436b464edcd2c053c68a0207b974027e1481aa7c97f974cf86058cab91a01b48023f453b71)
(k 7 11 0xec17b8dd589802161a0583c0b3d4528ce20c8090e1b051142930c535e7f173f1b43388cba172208c32168aae15c2c0b05c8a9ac203e2522e17864ec056ccc1104622e66702e02a212812a284a5f214db82b68463d18c052329173f0340b6d0e2190b25570ead20e82e261f83dc02db561f804a425193b03)))
(br 182
(k 7 11 0x88146b0f42c058792a288f0ec840a858ca287e3282d16bcb4096339e0985a2f31f733db8296e338b8b50d1daf1821ad2620b99a0c9aa283e4503f56229203e272eab694f1943b1fd01f0b328d626ae32814fdf400474ec135707e676653f0767e0fcb454360a1a13cd2c01176841a1ad5c035f1a1d8041f152d5103)
(k 7 10 0x3044515c7e1ae32e4f88aaf17949e89538826ae3e9fcb81314ad8fead3c0b008544b0bc3802ab02c360bc2c065c4c7507b80baf17cb87ba2058fab822e585e5c38cbcd9f998762e81c166b570520d1b050cc3b0bae23bcb1661a0a2e43b0f32917133f03)))))
(br 92
(br 162
(k 8 13 0x160230e7ae20f59ae21f4130f10519626e27e46375c404190349e8889b887f44381f790388832072682a48320c81e6e27a03cc44bc4c340bcac2229c389849ba0661cf271178320ec62a4741a08f5206153b2723b3614ce61c14cc6c6302687d846a320aa0a6a5fbc3390a6269e43453134f21a1ea72034bcc5e23e7b0e03f69a5edf14401b99fc170cac07cf5f47d1f47e6e60a068fa3e8299b18fa0cf6402cdbeb980e02467e02c21490d2882d11829e40b711f1115)
(br 177
(br 134
(k 7 10 0x1723f9a83c15930663601c6e245d23005030d02ccc611f153d0791b3d19c791b1f0121f1b070169fe02bf9c405045c41fb15666933f94d6102c0454644787f8442b1145584ce3f9127a44cf8553419056451a0fa7bc9c431c483f89311b42b13030ac0f5898f0729)
(k 7 13 0x490521f249610a4040700fb0aeee82287713d0cc1143868c8672b38ccf0e027565ee1241cc444a43ad3cc6cafd88c441569e7c652df2b2ebf8354f30294f3ad5fb0535a1f1103e94f1a799581a0f9eaeb08a8291e22ef80bdc06363e2633190025a39898e24508db4248f3300a3234c78d2063e7a3180611130a822026c84c0246527e07b7c0ac38461632338631d112957))
(br 167
(k 8 13 0xb1087cc3026727a00fbdbe0a9482a019c9e85260a3cf61d34cd198731194898387a119981f9b187e6ce362313713f01b4201a167a294d0232e999e8a41c29044b20a4459c467ae2ae00185bf88130dbd08b89782a8704c22e2248712b13072905407e08582a182c3070e012af12150b4d00c1229073d5b04cba1e82b8f295b0753955bf87e078fb08a81a7f72a3c6c30e09c42906c24e41b970f75cc40ad8a7d150b03d5d3f0520e0bc833d11711b130305)
(k 8 11 0x20c5ee088ba0bb5cc2c7c662094440c1d0bc793d0d5c43d609480a88ce1eb18d97304404ce1b5049511631b0faca0094802e2461870c8f5388cf574fc1eb2815bc9959ca418c1c446c890234b6107217127aba0113d01630c6521f0234e7ace2371570021b2f04e89838d8c9123c8087e44abae8c6469a819731318c2601792241c6cf42b338566744a68212b0640beba2a5b05e47d07295b))))
(br 87
(br 162
(br 110
(br 124
(k 7 10 0x98189a17e8998419f147521083cd04c700b7c9edcc199ce2813a5032269605d48561f7374042189c5042e6085cea4070ccbf5ae961ff420a121876702ae6688bf42187670a6312590c4cfa80e098a15ff4b298fd83fbcd0569213a1211ff4d0d)
(k 7 10 0x6a2a09b5a3ff3e0a94a50846b67c041821f91347fc347ec433ef6398e6c6034feda206d780d1d55dd00f31d00d898349dd1f0921dd30ac1215475458c8734198c6150d73104c64385cf8217b056cf86bd8fbe28f63380fa9fb86bdcfa831d8c359a9e07d412b3c386d58ffa68059284944b53475c569684c6d9a009ed3e0b8583a5a13ab0d112f))
(k 7 11 0x98130d63508163c9a342d63c83d053f231ac7a02b200533633d0fecc6f208ee6461fc4c633319070e61cc358c04c350a8ece5ed6360d6c2722f1e411b0838bc4fc33f1e47c39258bc12c34d4840343c414f23e9207c7430c38bd861ab59c85879730afe7733906a9a1cce5e47c19b187333073f3d15))
(br 172
(br 110
(k 7 10 0x46dd03a16310ae3c840fb0381f8fb8ffcf8c80fb02f4cd41101a8f741b9f2f34c3605f3e5605c165e1f70e3f6700c6d85e1c3a620b8166ee98ec681dcd8f890bec2fb174aca117de08e82f731480e5d2b60cc9822b1447e15b0475b4439882c44158e882233ee05d112ff0fc86343f2b1f79f01)
(k 7 11 0x19c3e83c4ad887890078d3ff01d2c03c4aac60f127e463c80800919f83d67570023ca3a7cf56d647f15d8479034a21fdd184611f233d5d0f423b3978260f52d8430cf8757ff739e81a687347804f5e40088ee64669ad415a7f2c6e6963229071b))
(br 166
(k 6 9 0x153f8ba3b02c547c132a94843f2a482c344782cec7a25d231e52a612df41ea086822674b984a4c40ae983b08ca4fc3099ca46c4c150b03)
(k 8 13 0x7d840e1790e09b98523ee1e6413b0a4119480a91975861d340a9e81cb09194838c63334ca41307d0441391340d2117cbe69d9f814b083e2e854f42d34290706c13068a59cbad6ae00b2f520fa55acd211835e033d0410da3801808982ef5ac1880ef422765e1a18534d60368ed65e269d9980e34c2a9f2f3b1f08c154483826476b03ccecd34aa5c953f104c0c9f614d295b))))
(br 165
(k 8 12 0xfb0dc4018295c0180e7e32e2461e8083a1c41405569fc7c02b09ec1c6403b184d6313156f2488640643d7b839185387053d1b2ac7a55b0c43a59e8a22310ef27a17a92f0c3d4e41d0183b866b9e450b09cc1cf4fc511e48cab051f1501c8ed7b1dac5681b1c7b09824073f35193b0fa9b016ad4c5592846012cbe8484a4f0944b57895f45c1191cf60e050f65e607bd92f34d0287d8074b13179b035f)
(k 7 11 0x2787a061565ed25305f3953054be9e3fb615e463a0f4b43e43d0722a161289a9c28632c86ab73b0b017032500f339533542e075e2612278279d8e84112af84a760626019090bd7988910b894753c2c0f91220c92aa8e8b90c9d8196a88ae0108c8761142a73d10e821ea72028f8fc5403816ac5900803177b1301c533540de4f57c0c9ab1c1707b5f2313033b7d)))))))
(br 143
(br 122
(br 109
(br 171
(k 7 12 0x368161d82c7f4b37d228ca1d97d8ca8e5d094108a4f0edb424071f594bd0fa81ced04fc7d05946f611c3cbe598900f893dde86d95078b2e73a929a6ce644d9798da3ea09f974540b5d4b21e03929a674a50b43b2b730fb4bde3e882ca8e6e0a06e5ade9b01c94972782c241685a76ca1a2cc9c1dee8de5c0725331d)
(br 99
(k 7 13 0x59a091b784652b0876238929476ce0285ad2047076645414fb491621505118ec16c18118ea65cf27bc2287d8468e1e17f8992301b0716454969751bc37d28827630584ba083b70fd0ab991876f61e29620c4187f968281fbc19e4846af08293176645695f01199e54b6941fcac8c5ff673b37)
(br 115
(k 6 10 0x140d228bb1b460280a3a2283241867bc1d0350605bcbdc65076ec0b46c220da46d01933ef390681ad703b035a33d896bc9383dd884eb2ce230d2c23490869618b5d0b)
(br 179
(br 180
(k 6 8 0x3b1bedb7524e0e566d2126a433bd25051247b370cfb61beb849231ba7cc788d299042ba920c9ba7d883652285e19b30f41)
(k 8 12 0x74093130ebd250503a9692828210843c52c1067f6ea0a4a814906b9282be887250ea4f2b08fa6d1988341490418b59414942d04c097b825050332505bd1ff2bf8d2dd0166cbb0dc05592fb28d26a06456460cb950c329bafb987b8d21151cdb320fc7dd8a40b68a88a65377d1a42d1d1a414ee8c0ddfdd42f990b506da065923a106ea3e8ca59c998720166c11c499e1ea410d7ed1d0e8215a723210c196254b86b4b421d74b4927))
(k 8 14 0x290c454b03c46a2bdfd50d020053743a50dceda6646913f46f4a79190ec8609ccc0cf3b7915fd49622b48786522a79ca0ed18da4f0e939980b691a6ec0584816d29e3f9924a69332f90769e0503b12c149c74cc13a0817ccd985e7fa5e9c85b480a4980ac3920280561a309405ed0b8b452d750d30619495061074a118ec3c4f2390b1bd146165cf1965d3c0121bc3f73e053db46145c910205b48941d6dbb092de1b69216d306325047e4508b463083c3a179e4e8766537974f2f921)))))
(br 115
(br 165
(k 7 10 0x240a364373f5098508bef390e437afa5c28f3ba4e11cba02003b23f5090be11979808ba16a70a0b2c2a60a70802a9b0c25f786719537939871bc015ac3a39387a87b5f05f1b19c46f223839c93845a33743f51394d1c8c741b06cbec277b0573)
(k 7 10 0x9211cf7ba054fc753ca391c18d21952c0532f69680a02e7a9826a5938144b0db4c1c5827670dc14bc1f90a82de6914c14640b801417d0342e177611904595f17c2343f0887e3065f52d9c11ee9143fd9faa561404c4105f417761b87e46052fa9962010fc8c011f59c4746708ce23a106a08233f5f317309))
(br 121
(br 102
(k 8 11 0xca0b0766a0069465352f1e1012db4f502431db19786951c173480c170d7b0590b098502e2f8182e1a05cfd425b40382f0a410d105bd24134b744121c8721a159ecb22e42164e0b4dc02308d43700978f083ee06b18c6be60858f6cac3286bd8db6f04813b218c169a509d994943685591d01a9200db6a45f70358c17c86ec065e60dd8f6cac5f17c370b4d064eccaf603eb321a4c81825f38ba144a9a0b81703e700c940b85215905)
(k 8 13 0xb05d2e0b4822e9ade1f818de1a6dc932f8b81828c90bb780a570a1b8172705c15b431bd9642c40b784a0aca077325e2104051c050eaca484d270280e4d81348be3f3705f1f9d9b806643ab693405651dbd81b672f87d24d886c151dcc03dc9e8c2709e8c59b5672f865c3a8c37b5273b00f2d4b2ccb12cdbdf2c1fd992c3da407c18b8d2030dcb49414ac343701654139d82a621b8840206be05c04050559e559403a1ea027600a1cb22b670b09))
(br 133
(k 8 12 0x2ea0818a60a015bd241d6c2ba0a160162dd60a8a6bb0602ebade29829082d6f1bc2c92ff0a0a60219d3cdcfd4004014f74f210537f21911040c00b1882ce164880a06db2a0142da42400838063ea1b8034707230560618cadd45426e88757b1e5664c31959642423e589a729206e1e0603c4dd343775657f0066e0eac83a2c848081200c241700a8e06fb42004240b9380359057d3fd6d1745ad2959ec628484a0a07ac2ac8581d5909e3a02a0a380afa85492143)
(k 8 12 0xc030517328268ba286fd62e9a8cb060b8176f657f850febe0ea62921fd757c1c0300e2c5f32bf9b8ea372f8aa1865370de8abe0cb2a03370033f2308d157dcc019b88abe861200f103053700caf1360a068a39070fe4a41c886e229296b29980754dd70e11dfc06a3a1a48962c51e446904e8e9642a9869980675036e670a1f580206a19220312cd243928699a3d98381b858476f0ea48681b858189397ba4868370b24bebf8162482d04211d438119)))))
(br 102
(br 111
(br 190
(k 7 11 0x349e04010d841a50392d2f4ea693858d33191c6c09d0b0fd471d603e56cc0f4c6d6c3d942599fea3818f62316af6bfa3d81a8e37962985938381b0e8eb5298dec9c1c048e8b22967c11637b272f3b06e9f32f996401a5888d82c84a2d4d88a58194c070370d4b1f332705)
(k 8 11 0x3b2601429c882393a594c34e41cad068271d0304e3b921184e692d005274b0d391f330123a0decc1b9d10b3a72b6208fdc3a00e7407391b052045bcf874e408ea67fb3a219104b020cc1ecc0f999c8683e4e8bc3e725a4e164e86e0735a0e1a0620e03c88b49d351c81134bc08ba8821ed1c6c341d7c02b4b3e056943979ad2d04a0e0d854529191c9ce4347c1bc6f31270fb0e42f907b78b77602152149))
(br 119
(k 7 11 0x1140c35753b52401c6c4c920a87236822ed241208b667526988bc2af836ca8185d034100b2fbb0be2a950e818b8289e910bcb43e8284c132f0300b494d1854d591c57cbc4d01838714f024071303371727)
(br 121
(br 75
(k 7 10 0x2a0ec080a2e0853c5a4e0940c254093f5817050e82f0a33a14990245d36189c806a581829293ac84e0122e4ece2142ab6279d04233c14249c16384050beb93898182e4293234c945c9d1c1d932d370ac2a7480a208b9287b4b2089882924e3e84c1749855f)
(br 91
(k 7 11 0x5f03eeb605eec2c87881829580b0ec4c4909b7d80ea5955b0102e16131257c0bdd82c28026d248e40bdd80c14742c8580d1149035b40ce167e20083a38161311035b4c4098b93a161642dc4393b4f07622028ecdc0dd2c14090bcc3f5e17d176d0327)
(br 171
(k 7 11 0x150baf9a26359014766e2382382d28ecdc3c9b4e96e17052744d8b87627c2778dc3c05048ef39369d1a4135f0da174e92ac8be9337058f100bafa82a74deb6646926c04be122b3015b4dcbdc0564f3627935a052233a2f82e220a09c4c13a39be707)
(k 8 14 0x6e1e0f9a4be2f9bcc807473283b112648e4e03ad8087b130fe8f720151c2332be3183685995904c0dcc97631b95f0ecdeb45c1bb387427022032616aedfc0caed4dc096bfa4c76641897c89b81bb071a29923808dc3c6301f917010f0b405c500527a532a38171ca6c9c0ada0b8656305902171f9ed4d814466469758170da22fee3f224cd98838fa81f99078d3d624a643fc09a6e57c9937ad0d))))
(k 8 13 0x1f51580b9302f6c742a07806ea1248d8ef207270d206d0997b9bcac0cdc299a4afac140240c1721370082b0882898de924e758427f37294056ca401918392b21164751093a065602c0e449d928e829ce0680e640e2b4ecc94180c1dd40d1d5e401ba83c586e159646e260b03524849c03036691b868e60732248814979210653f739cc87da5150feda05a1b0222923fb455a0f11a7167f6537755f1f))))
(br 112
(br 154
(k 7 11 0x5f1da241901046730500421cd3b29015b39385693013b00e463208c4c0201c8ca4e67a1d9963b03938760b9a1a1d994321954c0732989e8c9210c437342401dedcc1bb29e574085844e0335007270d00ccace3c93e0e1bb2b0899181b9ab987501918378d21673b1f)
(br 162
(k 7 13 0x8f334ac18734ac1c0ad8dcc3304b3bc81f593d8491f790041f0064666f60ebe024210d81264210843cac4f018486d7b0da37992f51ef2c37266e48919da6891ff00ba99a2785909289f87092daf6335b46e012b0f0d2f0d4158688446f61d48c42334aca59c5f0019182ccd98b23a0eacc213949891f3b)
(k 7 11 0x61a05616021219856890429602139a043b256084adec2fb66846ed1ca48032557cb5566247c3846e5e227aa3873c50d00cd0f097897424057c0bc6d1fe32b0bb1a8f0691b908f8298d0197817f2c6a3e1cac0fbd99a2341603251f891d3b1851e5d02432b09782161cd2b1505)))
(br 97
(br 177
(k 7 10 0x2738d8a7d610558c03194848cb61080e5f03417c90935fcee045f10a2e680d0775a4d2d811901907065346c3e827230ddb994357c138b884268d8ccf86523a3c8c13a38d846010c2468e1948e3d7c015b293d)
(br 171
(br 162
(k 7 12 0x16e0a7e1a5e074a47c6f1320d0bee23bc91f4e83f554be8243ea586978289b3fd02f312af97be85e1ae1848bb68368283b663e66019631b08c36be0e01c6c5905ee6f6be0a015c6010add601672f3b13)
(k 7 14 0x1d8981b0b01a36260a0b8239d0c8765e267e0c8708bb6826be17864ec441678d7c1292a26220e36d059298a62c8a544c45cc47671b1f47d2e8a995116d15050038798be1994670710b8894ce838948f82f86599782b69f84805150ecfc1942efe1dbbc7cfdf415a0f663205876265e1a0ca2219445c4540517864fc760fc142e2e898051f455f0941))
(br 195
(br 162
(k 7 10 0x3ee62a1fded7c1cc024667151040a175fa50ce32338a8b981028412f175f4d07f1029e9181f35318a902045cc142ebee223c0573338f83f7d096599fe8fd8129fd9cc95ae7b70d2f3b)
(k 8 13 0xaf450743f3002fee0f39b3f6f0870f30d0582686978ed6db787a1a321d47c52134bc321afe5ee2205d7c0f33b0bc8e268ec4c2f1eaf8e23eb612fc6952b0d8450d15050ecce38d18050f7962c052f01b46e20ca6b0902177f05c7a0200d8b3db32bd163cfda4478a8138f3f02c023782c07db882acf1e3fb600a5eea33f07c17d85340afe2afa2f86f3f029a81e9ab7c7d88a23d7dbc325163c143ce147f0fe0aa3059786fdb70149fa353d190d41))
(k 8 14 0x426f17c4b409052405ee962212261d85ba0d9ad858684a0becd4b8f1eb6a445b00b3f58b054511e3e3d6912203e96321b66017c3f415b63c0ca5868f83237af9ee49399819738be03f927eb167f8f10abe671786d299d0c90b785f15e8b6117fd6e18be212f1717c024ac541384c5d7cbc9d408ca6817b9242deda3307e1247b785d1416e208f67c33f064c7a08fafb295e2f04c93605fc13e606b487344d109797f821cd04e9a1fcbf50eea212f6701d81eb193b4f))))
(br 92
(br 134
(k 7 10 0x353248040712484037582a9f69ad201d1ed201c42d23f63e058262902c26cc15055a47c1d4423ed20382c267464490425232d24261a222080e260685b4802008ac4c12ae7a63616125e18402de14888960a826850f5331667c0129530e696418152da51f07c01452919b48165f4c4fc0c62dd439858c8d8d93eb08a82a11d7c42b422901093d)
(br 154
(k 8 15 0x39c06752f0a4f409f34d4697307ee2bd90025c6b5166a30c9e2e2e7b20f99a19c37d410f50321200c270c66b995b18a81ea04b181cc1c02bf22f43412c67e21965ae60132d7e4c7b22209c3cc20938e70bb20a046049d0a4f5341f790cb4fb98883672c9dcc3d40086b183898d83261a681c4d8281ca48b0381f782e209f6c012967a3f203138881eb884822a329d9630527a0202994cb13c596e601291323024309a47ec61593d5d)
(k 8 11 0x2e809cf85c0c4419044f54c1e889c6bd62816315cc4c441c0894a6b4861530a45ed21a4f5742e9e81f45690341fa30a475108fbf82ded148bd490d6100c08ca007864a02b8e8d143101403e32501655b42444542b338f6820520ee61787d8a5603ec8ebf20bc7a1f7507c643d5ec14290240d072f013734b1b4241d1c52ca4f41d20c1c169ebc8f888049eb0c231f110052f496e89a21cd2b1527)))
(br 87
(br 162
(k 7 11 0x3e0729008309ec6415a8e1a0a014328ec65e0e3630c070297b6816e8978f23e922a09f7b19070b46694d98f8010d375fcdd00cf8cd670094816b682dad11671f3344f86e296e49034b5b4cd3347fd340eadc0c091716e620b5cc3f2014b0d112b02d6d7d06416a4e285a15a4a68254903f2579ada01cac2b634f863734ff17c4060262badddb71f9110d7b2f3b)
(br 172
(k 7 12 0x17858322f030642f30d1400c1ace5eca222a30c5e2261a28112f6500e479a7e04cd2019d0da020982c440b692f00f660382e74656c0438fe8b989b4036505c2c44bc2f190560e1f0c4bc870885e3b1227c1c992f01cd3b)
(k 7 12 0x42b30068f3f103f998f23228f80a0044cfc132582a9f6015b9d290960a8521f5bb3071902d92868d85404d2c41b30d1ec098547f870d0fad8fef40987990444ecbc0d1fc7c52035040bd307c3f21fc521f1f70f300bbd2286a0889d83e0c9fc520653c7c84db3e8a4b42e03831413b1ca5ade0b4bc0ec3cc4c644434fc170048416f28f81f490d802523480d41113b2f5b81)))
(br 77
(br 162
(k 8 12 0x291e852711f0086709024064fece49666092e664992921fd9687a99bc9e8068f00c719c8b4f5e47c1323c063e14c8c0b0a668032500db44424018c8327a660e360096f981c30ea0cdc6b4b4063e1c4b416e887d243e9681206da5e29a843e4d18d421f6ea7c0fdd698dcde447b091ee60e7a2a0f60e2f7d2046f4287b4d7d2fb90e22484c1c8c098387f0a36521f44c0b978f5b4241bf249f1e3d1bd0a02be9680c7c031c806390237309cc857247c6d298c6076f3d335f)
(k 7 9 0x2d611f34c1f41db2447a122682e00eddc8613d1f0482d1f10415d3db0f424457c090092f4f650ea3e0fed84d6f7d2d0a45c009bcca416b08f9e9f807003b67d49025b4bc092eca4791f3d5b))
(br 118
(k 7 11 0x64711c40e36cd01b414919021ad3d06f27e1eb0111bcb4773022972f2b0d01b11f09e87175c32d8ac157f090321a1710803c58848c3f6580fce45c13d290da715d9081b16ba884270d490226f1e4b6b421035e75c2d953d1f)
(k 8 13 0x1b4494f1d47bda109480207e4ce5e19490d1b4189eb2848168f9e81f6637101a7a9a068120d23244190d630707d06a0c38ac368487c44549c08b88a40c43cc4c136707bda032e67a120643a7a039c4bc358c6c04c3986c6009f4c31f47c3d4c363410e201749cf64016701332c6222a01c840891c27eb2d3d0c12d3d0278b3d29ed06402d0173410f700e4e267a1a00802b51968c3dc32a7ec84918010b25a3e7aba7e1087c26a481a38dc8e2422ca6b69787e1b04875150dcf8f23e0092adebb293d5b)))))))))
(br 133
(br 155
(br 122
(br 98
(k 5 7 0x3583a1886121bc5a1fd1f04828232e90e0b064385)
(br 80
(k 7 13 0x1a45d1f01d0c2cdb5a848ba5495a11cc7c223d48ffa5c1c2483eda18372a95c570743091d02e7e62ad183eaa81855bb34968f9461070eaa6989091467d5a959743f9b87a1828116560f9eaa450b8038bc0c9418b786ba917a3c0e5474751b86e2e5190c1543c55acbb7b9505000b7ed97897ef65d80ea3c0d5c1d765c54b85b4aa04a16ae550305d2a55bb0951)
(br 71
(k 7 11 0x1f01424970c5062e00b064412eee9c6e7eaa2158d23e0ac04cea30b3120a121bc4aa910f0b862034b51d5089051f01424418bb0401aa8a3d9628bc2cad440903e6141c8182e2c8584a88fe80b0e8180b05090062a84dd803a71b838122a8187a8a5928359bb38ae495db5)
(k 7 12 0x465d2ec4908cfe6e0e5287a191a1ad666435934ac3c5d10c2b9fca8958389e0b415a48510c16ec1fe35ac2146b043d8296d88472ea79a348c21848123a26ad6145d84a88498902e8c14ac3c4711cbb62084868e5d23009510100163cf074175f68604a142a818aa0b09511fd0240bd4546063a319464373054b0ae4943b52b07a125))))
(br 112
(k 8 11 0xdb1e4a47900cac24752c8096d01958291d4d7b449db1d0ea8608948da0309150503c4d65906afe00c1cb203edfdd4750c19dac612b256685a03819b8a84a3d1fc25c58b8783522d7fc3c2b114a145aff8792b288b0f479aecf4187f2aa2ef24782255154c41183170701510aa03510bc49407c184f8303090072e04a1e9e12ca28ae5ac17abf85eeaa09455328784c18110992886519710c131113cda132b09030757)
(br 167
(k 7 10 0x12060ac04839b8314b0acd6aa1e0600c7b620f1b0d6448bcaceb3a8a85e3606860a00dac04cb80083a181978a3008780f019709507b10722a010f032903e06bb06f390318879ead8620300e523db112e5286026060e189eb7c00c4ca4671f6b0f57)
(k 8 11 0x411750b6b21b839a2074149e6e0880dc9782f984c74c42ddc8de110f012910e3600e5e019e80a882b072780d5c3680e2a448046cbc012b8dab27a00d5c0252b602a71072900c1a94ab81fe97b6a4d6d3cdc36883bb1109606ae7a0aef89ea300eae060ae94f202521e004d40f2280755bb790b6b20ff42ad1b06eaa1b8880f14f5735070375b2ba7dc9782a83a580503371fc0f74481ab9720f01294309))))
(br 159
(br 122
(br 115
(k 6 10 0x1bc22807149534b983780ca805805071564d3421234a0c1d4d54c84532fc91c0c7c0ea065a6a4a817032d7951)
(br 99
(k 6 9 0x16243d428c48a2020480f521590ff0021eb8b424d03e5a9b2c90a22d1d4405140501187896a08f89b538549)
(k 8 13 0x56c955062ea55091040c0f81a2caa8a0ea0ff170a2020ff03a10d2aa2a92a44078a01a6c0281b4a685829c28cb929a11a4402c2c4baa482ad18f63f614caa1ef120a0b8032a15aa831c5590902404c5ac96218d6584f601f6b2f2860043d43ca8b185979431f7c5051016fd144ba2ca18ff8a32e2c8b2860a05c141ff1465c043fc2b18d64f62880825551684a06878b4226ceb05694d0b0a12f432245a3e188ba9b53854921)))
(br 134
(k 8 11 0x122f14dc8127a14821178f5f44908444a6040a4459a0a8bd4a6328a0085e3600432e60321ee9ac22a16121e348214b8954b030b09124a4018a9a400c5514258185848c800d7e8017d249fe80abee4d3a99a4190d442163648a0f017d093db1004019541f7c608080903498a8c8221b08655241540c1c915c80195212f1261f6108448e022541c6c04c981ad188835a34d0315190b43)
(br 158
(k 7 13 0x211eb7c520c816222a0f5645202e1c562a0046ffd535128a54ec4590a4359fb87b804556f764bd0f73507dc1d110b08247ec9a822390b6702e1a9f88a34516ec835030e8588b98a8075cd38a6170390b6fd900c979ccd1161f6df1a81c7f790b15422ca1e02c0341c500717c61d4501bf2e4422aae40eb080c09011945015192168494bf790222a1d350b43)
(k 7 11 0x4800c951417b38584879262902c0b279a584b82439584df8067640c028a20aa4f20c9280e40edcd85a183d0ac0c2403b1074077e112c61ab38485243c29a48709b11b055bf7506903eb06bbe0d6242a1dbf750722424d0978a48403075241512203091b0b194305))))
(br 167
(br 103
(br 171
(k 7 11 0x522a91c710e52c51bb96c7f47c3baa414551cabbe80864a5e60a5605e864a221cec495435b090b0641b13e36866b5f81b1903632bf4bed1f0ac357649e27e4618d84589f93603d7647f49dcc6c06cff49d0ca413b0804ba3849d0df41b00211cbd0c6d6c3f3570913)
(br 183
(k 5 7 0x121640898322e9df25342a87c84c5c0aa1e272e19a5f2322197c08434d0912f54d0b7721)
(k 8 12 0x4510c42722474c3d020021b0b093d01b133d0f4059c8e51dc2cbe48413c91f1fd00f293b9083f39122721e3d191243d13c9db0214887ab9ddf54c3bbf864408992e770b01eb610d6c1f2e2d8131eb0221bb97cba8ee1910cee9a0ee3f221f49fe9d2df7f0f37466ef87a7b81744cfec48143087d27f0e6843c4305bb97c909b63b848ee96239345b1589c3dbcc2f0bf65c3f81130ee3ea8a2e01e3ea2f01e365b19090540f1b293d31)))
(k 8 13 0x424d5f89a867e26dde80a0b15d14dc5702a9b620173e9a86720b69caa1ad5d140b05aea1490b580ab5809570b1ff012295b61244a62594cb49d34e43c4d09caf238e012ea0584cb429215702971133f8103f62cb00486d63e829233f13e9a360a02815435b1f43e07b84ab858184112ce21605d2ce2060d96c2b80b528a15d14d43603c6d6dcc5b1de949a71a13109046ba22cea354d150b40311216b74a09e1dc6c4a5084069aee3e16c7e460043e94b1710b68e2d8324e45b080a17030f4d293d))
(br 171
(br 115
(k 8 11 0x7e1516c4e1e0ad887d8b3a8790f270b78b3a87bb8f85b1903257008793819228460ec211c1c01790f815f9482a0646a290056d4ec4008384e7f50020e96002750f2d088bbcdf80bbe8b217160034a4d2d2b9a8277fd0721e074b0b45de5dd443bd2994e20b6276211c1c3c7106d325b16d1c1edc6418904da7e00297620a9d4021eb6008ca466d59950c4073cb68310f16c6213c504c650f231e470ea83b6a586302ae15c2715bf037fb2db915040f12288f07b76d0f1109)
(br 111
(k 7 13 0x15c2da19034faa2b8b651d50703eaed607c122a048d8283e512181fb109d0f54430a46c03ee2ae464307e52091b3f30ae3f2300852091b16c3ebd93a1ea838223e9f812360a06e52020a49d0dac4c03ad812aba9803a18da085741ed1f16c26a1abbe8435b15c1ca5ada08088d8295c05e9bae86b64a122c486ae2c81ce20206a82d65b15510b)
(br 175
(k 6 10 0x144078a848698aba804026242d5d0f7ceb15a36158a9b83a13044243708c0ab94856430510488958a83fab5011a73a928261256af7e2b93626c142a92a89ff9584357b577)
(br 180
(k 7 11 0x5d9e221adf89337770aeee18aeaefda3e0ac5400a1ad95c21b58aebaeefa014052b928ae5e6560bd0c440d88ac486df5b090911d4973c2980ea8435f8a97e0277a902577bd39550242e0b97e139e2210f7c21ac45e64a6b0864a8f5d775751)
(br 190
(k 7 9 0x29ad0a4290f14f70529ee2b8bc5303225f805360f6477eae72002a25e02e230143df0ad3723184e6360364e6e8652144041493a1dfdb8299b03c860d69d425e22d46fc04024be77c52bf57d5)
(k 8 13 0x90fa6e21a99482904abdf83e21be83f41097710c7f31d45c5eee1390c0ff73de493539adf80d415d4ff40fb460aeb4202755a935b725f55dd445b16c6c86087439eaa2873c4449bc865888a856aea735bf1aa052b1f8053f10785545a958fd5ddc240d50efc0d8866a01e6a0b9eeaee3e0530900f09637f357d500495ab9e69e4426f54a7d610c9c960f29ab8c61b11827150db9812474337ad296d))))))
(k 7 13 0xfbba041740e48523bf682fd091dc122e818b63988ee428a43f4510f83f931616ec4ee016c69f1d4c4115c2425208377109d701d4c53408534314ea69fe15c2d85eb8485ee4f9fe98f4ea6c3229a204be40e9fab2405cfa68028fecf83a9ba80e82926de01519261ca949a1e1682105ac10cbdd84053105a6a983587ece426af025a03c9f53b1056fc57813d1945)))))
(br 145
(br 119
(br 122
(br 187
(k 7 10 0xea9e1f2719450a208ad3dbc121bccc24b8d846cb186692863bca0554f16c287c84f13dfd542426f1d143a3757634090b475fcce8c578484d45048bedf0a182aa12822885d5112615840946afe1ee09aff6a92863a62164664508ab36aaf51254cf599b812ad574cd261416aba922eac9989b3328bd817d0ac9d44937431d0b)
(br 155
(k 6 9 0xb2d06dbc05969bc54bfaa81ba18d98828575d0aa0a0f98b10aba1ba19acb855a320c574f0b09042859687c816a3090feaa2a9680755bb07f1d43310525)
(k 8 12 0x18f22325d4c405828ea3e189989a57d18051f55785a090ae50ae86172e5a05a1628992754341095921296aa8287a592a84805250e824cc31e469c2172585340aaa80bed04a1722c98b7545bb06f660f6fe6f2e05e8225b302c511fccf965c4f7588618b3fae80b8b04b5feff661281baebf9a85f6f11bc5cb8668b09eebfa378f234e4089404c0e48af611153dc45252d4d22c8555289661bcb87c82f3f92998fa2d5cc9592408866a1b9109754f)))
(br 157
(k 6 9 0xea3b444622e05c2c17612f8914557bb08d01204d387eb0e4a6867092a83b5e910131a1f914124d88b0e4ba8be148fac2a33f174f)
(k 8 11 0xb56f0dece622be8c150b1463d1411378515d0defe935fa72bd9d3c3513d340af4e0bbb459129c08875d40f0ed3a783a0e87e68caf0b452d00b1d1161e02c769cdcb5076bdd5441fd25740da169f1d7c5d0c5d0d80f88b888226221c4a22162a0a84f3f2883e2aec2055d43f5902a9eaece1e4785c512298815511748f673f1546a0f88781f147da88fb56723dc5755d3cdc01e623aa21d6ec3e20a1d4176442e9d3c25cb7b54f0b1f1574309)))
(br 115
(br 159
(k 7 12 0x5d4406a58a8881a050022e4a98a88068d829454ec402d840f730d112ea3e5f030db888683b5d4b47c521885a3ab30d03578100b61dcc34441514c2dd92bc3c0544088681a4f19720abdf80700c41029f880b8a5fa578411d0314c15cc345303a050ed954777a0ba818f96a1882a889608e96620628e96032a1d52d6ab2120b4741f8936463a2e091cb06c7533377)
(br 171
(k 8 17 0x1f1f95d840977810ee592e8488e3b824cc2b87cc08e58143e71a4b3798802879a094c299fc09686b98331f33a8577d14d025a02d986cf85d570a882232ebb8f8772983cabb9c08682c62d5e0402cdbb8f8b218ab81a2213aa1e0458796869f8003625a330f3f2bdf8004b44b57410f298974e2583c458e8b998176352fbc164af9ea3410f33d4c7ddce42094c57811dc06edcdd7c779b0630222e62990240f5ead38685d77330bea62fc0948313f07e6b55d1744d5c00b6e621a41110907)
(br 179
(br 103
(k 6 11 0xf397716e3adcd6f9e6e81023025e17e06bcc47709aef4e0487c18923923f2458975d79e3af3d34378f8b53)
(k 8 13 0xbcc6225a16bb86fb78c1822108bdbcc445a98df025a1422f6fa2ddc5c39c5a98a628866ee03dc77a58b5340f2a8c59c7e8ae02bb9a80afa165a0ee8e5d8d168ea5e0067c23731fec3f3be3b8d4cf4242047e7108fcb986e2108e12960fe442963bf68bd0c598db8798e05b962c418ae17332987df95e2fd1bc37d383d04b4a707824c2c683c5ccc004854973c712405e502fdcf2d0b8b537739))
(k 5 7 0x1dc2e0110f17511bddcc445a88023bc18012ef6891518f8b0753))))
(br 113
(br 159
(k 7 10 0x15d03a11073b154222a1e0095c075c97c295cabb08e65cae80e0180444ecae1f020a312888adc8150f1e6041d0c1700d0f410b8180a511157aaf2e004be0c2ea562a2214abc0df81535056aa1a155d49fe0682407022a83a0625124019fdcc95a2b061e0e00802050482380ae81e0b0a563a95c1d01512177)
(k 8 12 0x22a0a181357088489fe0365d54094b082aa0ea5a2d38ae4abb87543096b3b70d411548a44b4c57b50765fe576e6a86a0db74b1543fb0fc8ad0da1b77fd090f0c49fe2cfb41a1fa55062ad751de2d32266445ed6d99fd8ea6ec58fcdb94e598c53fc06cc80d8b1f9b703ea6f7d101308ee869fdaaea82f95e9c13ed911f4c516040a87803570450f5117bf0921e0381543155443cd401878b42e1aee157541755e5c1d1303091f1))
(br 155
(k 7 11 0x5700c5454a78b372088220257070b23a08876e45d0c512b92f760baee3c32d57449e03b9bf03c42443c5bc00332a21da903c4178b91094f05eec00e542a8e84d3803b1ef08e914f250777)
(k 8 11 0x36be01a1e4f75503444240ea78213a878a5843b1ef1d4754f00a8fce1eee0045f6007851c7b5f410e81b0358cbd3b552f9f828c05fdd361a23020142ce043408d48033f541172fdd11023f620af69c311faa6a78ae006fcec07e88aece75964150c172443a06258282e9505d64aa12ee4215c2a0bafdfc780d15714234e03d540f11090b100d09f896201c500763de0f7700eef4bded2f66ecc443411038107bb)))))
(br 134
(br 115
(br 97
(k 7 10 0x19530534a45b588b22d4c041ca70020398db8483e291bc0ec9b753190d23c27e34c4174255c2c578f6708b053f1bd5c5d0da68bad6c2012522e2142482de0c838295306a329f416b014506c4fb3988cf1e04cfc18b7ab8bad60a58cba1b4d6105c416f03852d6284a1336b095a56b290f024336b1b0169)
(br 92
(br 167
(k 8 11 0x3a45e9f80488b08a91f204f486621dbca43eec3c4048cd149f0f0f802e247ef42843f61c8d7404f480485b08059fc8480a2810e962216e285b08f8ad287309054cc1487cc3c360646efc40c6f227463c057043c3f245a30e960de360cd08334e1612078ae8a522b82a37a28260cc38db7f822c3e1d5a2a1682a1fa378a66c29a07f5821e00c4c0d6243f41b730b4b11ea70b08f0f07e6064a85a58db988a1b01090498f892907)
(br 177
(k 8 13 0xc8cf0fd0062cef19070671a198c916390f2bc2cc68b62c1e19a501549390c16f6106e34653444806fccaf0c878221cc04652c1c340fc58c22a5901c52d38a43c04131fa83fde3f1903234ea3a8031b4a5b84c0c9a84d342c00316151703266890b7579064055f4bf419ef75050ef1fb98c8097312d1b4e020e8a1482526055d489590c27f2323fa1cb4502de1cc3f2168d2243a9fc8ab081e22384a4c07044794e29013960c3f459031cc065393f4dec213f45452a701194bbb)
(k 8 13 0x1645c48a281b130300312730f0348a05ddb788222e1769ee174d224ba0f1a058af1202c64750641c6dcf4c7f45d99976036ee9dbc4111722407010fc10fc0b191b697455702a466d095935947016f02f060c9e4cc0b016af060396e32621a123de163304479570fa166f19314502a1606c2a169a0c9d415c2d143f5e41907e6323689054041c0c1844403b98c8a80b11890bc06918c8a70f10687e80dda587952818060e3782e6203450a42b94e58524209bb81)))
(br 87
(br 172
(k 7 12 0x789571a43246528f2c6021194e00586853eaeba058731ff0309f23baf3a2d8415d869c0445ea1fab537b1b9bc8ae4f808472f18c65cc1c6c0d5a6244c918320a0027f28f690c838230b15c7fd340ca58afa60cb7bcb98d2110467fb764c80b112b80ca585b49fc975358454010171229684a5a7014715d4e0fda4af42ba1129f7a5019f59)
(k 7 12 0x10a288e3a985340c21228ae0fb808194883031f03cc3f1487d846b134d69f7ae0532e41571ac058c03070d06c6bc580916592ed28329a06a3fa1fad3070b2420db180289079f0d41fca68460e2a0c2169a60838db98024791e7e7a62e86e5c1165d154d6ff1ac0d8985e2b0998ce890474a30a6ae8c230516c29a2a3e448113515044044a9f84d6115232969))
(k 6 11 0xcfd140300c017f36f30069ca4452ec310308a62deade65d976074e121f32c063594e090de5a3e9ad20a45cde6b4502441024e94fb085ce0a484290fdc9ad4fd0435bbe7fa95bb61))))
(br 121
(br 167
(br 157
(k 6 10 0x34406a49081705e0c07808fc400d39b81b7a9e0698a480f210b807baf68be2bf59b122fe2383f2360f01a74f02e72e3312cd7a17031307)
(k 8 12 0x950b0160e8e7e206de8190b23a1813410347dc358c8311310c7e2160e8e06de8780de9842c6e2430c6e203a1af40fb23cac213f88bd4078ff2500e028fe90124f071b373503ee2604834e404edc36f404d99b87cb812c1c358c0a9678a1a0a848593e01cff4a4258a848f88e26604c040083ca8320983e28120041c4c450c04bc5bd1c8682e158a848586b1906c0212e1ac69f10c028e560e26330f03))
(br 155
(k 6 11 0x3721bc041c0a8fb85636001e88fb838aa58070f91b4062b522ee142543c404ae0e03e64c64368a8da1f217a92ec4f80838652d0c4f3709)
(k 8 14 0x7b780dda878160582c99b86e39004372608b343c2425aa8130511005890088878712b0d83b010f006c6040d836234e9b2540732f38f570cad3a6db46b27c88e729b13014302c26278b50f130b14b150b091903127663305c2a1610f662201b66379a1e02b87b780c2ce40f49048ccd98322a16120ce4f9d110ac94e538389b53ca90808ba186d022926d2fdd1044674d2f69d3c06b6831088b82f4469c04621a920e02e9e2116d3940115d34da9e211492181bb)))
(k 7 9 0x3e06c1d1403c983fc98fa980e0384a2d880e04d882a5f01a8da30083c0dd86e9324c23d2e4c7c933701b809da287848f88071f0320e158f8783e084eda26e07ce40dc84ec3f6b450f97017e26368c0d01078169)))
(br 119
(br 122
(br 103
(k 4 6 0x1608e6c1f28aa97e241f9186e5f1573)
(br 75
(k 7 10 0x2f0f8410fb22c3cc6a8a07c0c0f818ff832c20c8452d414abfa878723d2c4bc0b5042d153dc01d8851033d0df7607818f90a28a0825152c4104c0811ec4f45e5a22c51033d0d4bdd418ec4bca1539eac83dbe828370a515f17)
(k 7 12 0x5906b62e62c8030b97e9821f4b8b18cba6af60a82a320be2d36b242af80528984cf621459d653d6ec428b8ba160c60b675907d574330b83e06016c4ba3e24b420be8aa25b9cc24e5074b4cc3307516ec1cdec3dc733dbe82867590b8b0742f9461ee5bf1a88b82ebc7519cdc375d35a5)))
(k 7 10 0x6f028ce05311bd3c0b388256959cfdf4a2062546c2a0d80588d2822e22a6e1c622b35cc1fde8d159ae2222b6212324063e5d841a3452ec389285818481201741e315115f00d721d53c13031f3f81))
(br 115
(br 122
(br 179
(k 7 11 0x4281980c28143dc8502be8b1a10143c401a50041ca30143c4510286f7d19c1e16834ab21bd047d055fb701bd3828b87b5197e5004416582e0afa105642e6c5f00544378146425d38061e7205a2a08029bf6c058739532d)
(k 8 11 0x2fd07cc58d40cc5c31058b0a2026b4a17c245f33005441c0b82d040a08c74593d829980a1d4e405d54d08b413917cce32f23e0380a17d511c057b352349a07af0e4196f0057c459c864b5e5440c105e4530500f389057d0b20b0a3e00d045f05090750a0fb12b20a66152028e208855f177b000d09085097f9be96dc5d65451409001473d9987c8c4d9eccc6d299147c147b2c8360a26c057e143a8640ea3809a8750fd2f819a598b7bc8121daf51bb))
(k 7 12 0x5c360d4640d035144454035654418de4445459034661c471af0448ef2b2a202208320a360087c554ec4008be360e01c6c64dc1701c3d40b9180e1a15f421e450d5b22851cb21e0ea2a7a8538b6c83c8a0e12d4db2378782e8af2a2021988220b980e39b05e424440d5cc4501115115bf))
(br 121
(br 155
(k 7 10 0x3a516b20281b591db90cc020daf83803818a29e6e7091cb20383a329611d2a020d828013b1da94309002a221828b200dc9ddf8db2f10dc1f2478b848db2f90c242f84f18677b0a063a55951010a5dd8c81d0c013b1d064175a8941ec64dcd4372217cb3123685cb28617df49af752086ec0e1ecdc7b1d194b0577)
(k 8 12 0x1d414cddc1eccdde5c168852d0b10c96620a05b7a08010b0ef34246f0fc46044120459770d103aa0520412762600b2eee093306c7610565dc2c0993b11010d8483f138107451010f60a36862081d97d8e99896e1014cd1c7eee0e0611d44be1a23b524290ac83b1d0a2025f17bf01e765f014cc21c742276161203c168903404ee040b2863a02e42b20a161ec7412002bf1e2e6602e8e02538a22f1e408a20d17216d77bb))
(k 7 12 0x11013b056c43f8114408bc8adf8013b056c402d84541d889fc082b7e1a0a82247c0763e24020e761e1222d328a1f0046a28a29d4075440411150d07bf09e068381b722b0376051096aa3a761e279b8482389008141501c593b0151bf1f1))))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, false), (117, false), (120, false), (105, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x1030000100000200000000000000000000000000, 0x249609e49240000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.result

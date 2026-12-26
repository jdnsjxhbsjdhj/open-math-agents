import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
The branching certificate has 20849 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 184 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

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
def choices : Nat := 0x2040181c400e157b861ec0913869e80b42c201804003f438160105df3067f06426227e0960a0a0a3b5c4e577ba0601d7dbb04c1f780b1e43271b3046e90736062ee0d881f421168cde6f1123e072786f0e1b82b738785c293e335d6e41d375a0ea6bac05ee1150f450da440ddb6e6211a8823639aa49c456ab4ce2552221876522031dc0d26fb44ca4a248f16ad64890cee3e2a23d36d41a981847d648d196c13a1d8da4d3fa5cbcd94eb10a65d1fb0174c5262fcd05f67b20b89a372e5949e3d280966923288e0473aa498659509996eb22b1bd4abc53968cece2c27d5abb2bacd7a6328989565b57ac55cac5f2d14c61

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
theorem closed0 : ClosedState 279 (0x1030000100040000000000000000000000000000, 0x2496a9e48000000000000000000000000000000) :=
  (br 133
(br 105
(br 102
(br 111
(k 7 12 0x721fa2e4a0b84a3610c8d369406d2827d2c094a3e629c546e1fe2601b4a5e0e3024f99f0a86e1132d2898188f131ff0723c5304abfaf6360382a4e01ca43f44c3c2954d8c299d4bc59a7b92bd8120d0e2120d252ecbc1718c46964c7f128277f2f0f77f4a862c98e652c87e8c571188a62a4ea51305)
(br 103
(k 8 11 0x461ec5c34d9045ec6cd5014440502c0e2e4d3b0847b17599b27b111b2f14c498d814443716a220a177b250dc226ccb92e1eecf9412bd888287b0de7c776cd78d985e5e23d888d80fe787d8213b0865c7b1dc76638f808dcf817aa978b645c8761f9f1b019517a319e1e67481e2ca9e20a9c69978938281f62cc621e25d0d0620efe054148f072fd90545cca84fcf007b93f70be38fc782e2558f97726e0206e5e2b926da827e79fe94e1be7e581109cdcbc5724db53fb7b13)
(br 143
(k 7 11 0x989c03ea061f60b8df3c4c04d90422e02a6268161ba9905fc1da99781789a98235541d90af8fb90275e6e0208ccb5e57814b881b284ae61f627a0b58880d031281113e58114f71ffda8a60097427533fb6d8fb8250987d826250fd00b25678fa9781301658f55f104c8bcf298ef2708a09fe803256794cba094e43f409a68135d03652fb7b)
(k 7 11 0xca5505f3e4107e69f5f103c4bec4fc70fb056b06c1c8865f620d9878966160af6388f642004fdc01170e612ee763bcaed61c44c20e5bbc84aef64a006ca265e39ebcaf4f706f1568b93b4422d609840888997822088280e2657bb85cec040dd98367fa09f9477e7130778fa909287fd27c5177b1fa3))))
(br 122
(br 158
(k 7 10 0x10dfe791524025147d0403cb905492d2b130ac078f8ac08b147c573ee26e81e36205d42b73b889a4d18216f0de1e3660bcc3c439a4e380f15ea4cf9684f873a31725e60a921e641116b25)
(k 8 12 0x28cc252a694615978710d02928068bc3e40dd905a503052e398c46c40234a5fa7db1370550c81444940103446940cb101f4625830940eb40e286064a20c8c0d03a5177308a0a07dc411163b1019735b1c87e2525281a320aa474a9b626e1c8aae6518bd160ca31c41a1e002ca274a1944c099bbd81aaa4a0141f63e21ff01aaa05112f038b28c0129a4904a31145e51b89bf869241371aca312ed82500ad9b948df4f0112f365630ca56290fc437a7cb659524826e1b85b2b4f150309))
(br 112
(k 8 11 0x18bd8180a172946a1b9589b885289819794a9a014321617819347e412a95ec1c47c5e8c52b18cd89be35142063885805031c42c3ec9422a4865bf5e1680c2d4f9253c51b885a0b47ee0f8e926e56278641b87d3cacdb094160a44d153f7d0424003e39b95a483e2b4b56ab92b411337cdf2b12462d984c242b6cd5e82492101ff1317bafe89c4321711fa30ebb62d1b86a1fe3a81642820fcc8a328f1405131f712559)
(br 92
(br 172
(k 7 11 0x57996decd60a1c812bb8710fb3ff81130b408ed9ca11cd051662f81131fa3186764c89c224a3212844138faee4c13829344cd407d7a450f7590b4c26e1b80f0c45410a8d6b5038c71f28d8f020a2dcddf)
(k 8 12 0x1280614d64463089c0c4c0140f9ab202916061fbe3299a460d6bd421009fc45c177304e3c0e942ad8a0c3143ec7c53673cd026756503065730f0446288b8b34156494341677c4c2314c260e371ca86398b995379b286818c79941c4c0e95341b94aee060266a14f1e940c5c02a18340fb2501aa2e68281ae682d883ed081b2e7c5804c4694041b8192813353341303a5538f2f))
(br 97
(k 8 13 0xba0cfe1dc17838b924dc05c553c039484f074931d6a2a6e12658dd641500f7cb4f270922f99505eb7e7f1242f54f07cb378f132b03e9e2d04fcb531504411e4f960241c3ec0c11e93960e56266e6a06c7f23e0580c4c0af37bcaf0c8e23e266828f92623cad740dcae5405018fb88984d18098262e06218f79f1614c5c5a0189c7978111a8d62e061088dcc2d14c222e138f0d009adbd938f69e29ed8e6551cc1c07cf0070d732b374da5)
(br 172
(br 155
(k 7 9 0x147dc2f110b8320882d986e669699a3e20d67f39a0a764c8762c97b842271f12d0ec454a8f88b30ff08495ffc640ff33c994f52643ef14cd3b05972cc5e044fe5c42e8560e1c41e847bcd4f3b9114a462bd8c5052ea282c5e164a10371b38113)
(k 8 11 0x1023611e5eab2139725b9a669051e197db1e2a9e478becb92d2bcbaca37db3d8e0e6e265640805930f00549c1e040c0dc274f07812b13350d40c705cd9f1b2f0bb9a2bcbd41967cde5604175bd05342fe041c42335be4bf195d2913df073cd073821bbaac837591361ef9a3e25a26cb47e21671c11373fb1659a37a54dc7c46407e68655ff37b81821b3591b0ca42750b236304853cee43f157c08b62129130169e2c8712f90bdb31cc76bcd0525))
(k 8 11 0x10245056266a2842c9411a501c8a3e8ffcee0609226099fc8a57d0d031700f75b3abd824b2899bc58210d84c2c05f38060b0f75b00385a7e8b81603806bfe3f85ad8d8161b82b372ff0064f420e272a0194c6eeb1e5e01c0dc1d645082137c507652b06f4159df1311ec209b149c650de3cadbe5e0269e4e0442e6e03730ed032726427b8fda988826352b8f017cf20a183ea65138ba54d)))))))
(br 115
(br 109
(k 8 13 0xd352f05ea635130142627414082db2bca9d130dc64241b924347b01d044d347c4c9286a0ba3e0fc7f141d144c2489a680a00bbace6a250144cbc0d53232062646d219a8382803039a8060a07c0d34bc0f979ecc1328220a4080d3a0e6a260196494358c028786400d34bc3407c0cc401ad86703317b1780a73c160d144c130260662338c43b81adbd8bc3781aa92ab84953128833a0921a3e0fc3bbd86829ab1835e301bc606a69b9ec82f2025893f0aadf6ec6371987)
(br 158
(br 127
(k 6 8 0x2bc9c0d0340c466a0141f77e1f705e90db828892b584106dd94123432bc213f06b111a87fc89287e1be582537990d19)
(br 122
(k 5 7 0x860823236109d483051345104088244c7c22848c81cc7cfc5bc39068debd0911256b)
(k 8 12 0x19a1a029f91209f8c3ec0e0143427b2d62743c4e87d92cc80f39d1f88725a336fc14b588828580f1b082ba086bdd3e7e268a09894029f9a80f35bd021029f93a82268a0d43ec35e309d07350d44d240383c14432119494fc4301c35838180e0a1e0fb92e686b18a717f842168c86e573e2e8427e07fa08f8079d248427e0fa0b189a6821a30494c9046c2436de86a990303ccac343c2b149247e1088af205a5703b21140ff81ad1f41130ea20c4912b71f11f72647f7ea1254b)))
(br 88
(br 87
(k 8 12 0x66818cf1987005453f2f09f892b4d0330e4d7304c2756e9a26ba225b47083c54d4ef43a482acd0c81f67b49b707b35a489f1868e501626929687af6700a89a287f45074f08a7e3594ed84f6f70540a5227cc859360d72f3e520ccc8174a4fdd3c540c4f90b4549f9a12129135e249e449d10450fb3f77095e5a4d894fb0bd42a29bdb44f20b49403129ac49f9825052686b111be391)
(k 8 11 0xe1ab0b380f35128da158389848f20261a566a1587e6b3e1221b4a137f4d0190d02a0e65090300d5e099fc1ad286d7cf48ee66bc801f84340cd4b71840a0709196d061b13741820a48c80a6a0e026a62a048ce6c0b186e1dc2c25356b02c1bf3c25acd91fabcdc1bf36dd8c02d6a05b691cb85f53691a19020b254119873b44187066bc351c60e5604ebd140ad785849034d41c5286d781b38039ba28520d6d5ce2a1601d7cc076d03094b))
(br 172
(br 67
(k 8 11 0x36cdd3680d8cae0da1e6823f4605e1fee36701774d40b40a3ed64c8c8056d3982c6d328187868065799a1aee1cf343fcd859697e1940c0dcd1b42e844c81946172e3266afcfe0a4a03f56ccd451795e0d02ac62b03f47e5c1c6517908827719a0e1047c2e04072dd5e05a08fce80b02e5c1f2821ae3e8b5e32ee94b68150300cee2b9587ee37ec8fad80ffeb01f6f96da7948051fcd4502a9639d6c9d151f0b5d13)
(br 53
(k 7 10 0x10811e32f016689f99068c36321c6365e6a12e6e560d8b407edd6a220a2a3b8b432818d8c7278882b5889d1334fc3685a0808deb582edc64946d06eba9a178d652ae1bc2fe553114646ac601c5ebe227d893c77e5b8a41595195376c01cdc95cd1b436ecae858788060b1f34f12bdb2e3771f13)
(k 7 10 0x1cbfc4c3502c940a8389bf82515864dc1503570fc6e184af0781e5f607b2e19b8cc384d828585e2d107003794f3f5104561a8a8410f3447ea2a165a0540c01cfd4542f6d2c036ca079970cdec44ccd814352084de599650316c0d7ad6d37ca0c89b05e5c30b60a2b9a31f049d6886a221acab1c54354b0763)))
(k 7 11 0x4e8b7192317a0e1e0643ef4201cb92802b680507869a9524bb192b581dd8c0c3420a1805a1a0cb8348c6301ffaa35a102d3241972519870456d3765c642317a1f429725570844380eb1630da54d)))))
(br 125
(br 87
(br 99
(k 7 11 0x65010f303a50220445c3695342eabcec4bb68650fb06f93a69375014e4942b5b41e4a12e535e774612186127606e84121e5980c760f076121f9143d7dc06d68762e3193c989a6881a1ba88b9d18c175ca2e747dc37c70b99d7305a86b392722bc2c0ca1e62e1a9a05c650f30d03a587)
(br 155
(k 6 9 0xb20b0180d8081ba8358b647ba80818d801e9ce9ac961c13b5fa6dab30140b8ab165c29058e6bcec2409f011b03752f)
(br 195
(k 7 10 0xc0e0882803055f90220a1e609cd434cffc5a6aa621f4c6a233a3384b00f24d4140340e1c032f116b0970a25d5817273509b0a222a178ea0197d8064e0fd8500c9b0e5982ea6bcc28ad0d17a501)
(k 7 11 0x13ce8010dc38d43c0086d282a43ce9280bb4cbc6c1a1695fc6294b4045cce87fc87af173b0bc69978d85d57858bcec005b61ce338d3e02178bd286f58880f0d42827872992869828b49c277b089a825689a80d0505c062ea1c5e0b92028b42f3a22d605e5c0b939a80de301a0a52ce87fc5c44543f14cc20bba96600c3ff5a7f6134454e94341dc38035d851b0193))))
(br 143
(k 7 11 0x88683f403aa9c922050ba76720146f62028386a68352703b17911100d1dc8888193b8b4d0192444534ec48a7a755e1a0209d2bee4441a022e04405e4139d934661c2c0f598bc43191a8940ba99e418c5e4c9147a19a85e0b8bfac5303f691534d14c5e4c449b24c43802c7d2da9b730c6de644cd8637db965190d03)
(k 7 11 0x428ab43a1801cec392db887430241b87251563cc280879ab054d52c170b3921cd16760f371987cb12c02ce85788bcb581db98886f160156724661f9ce44d438348755928308a8b9ec05015a73a220167b29b39393b1e8543357f)))
(br 120
(br 122
(br 166
(k 7 11 0x15bb4583d11c58498b851f06f831ec58490f47c6c6c97d9c434061c0b87a108f8d8173d130101317011ec1d59461e85c7c7b0ab0a1e97a9868793bb38420ff38d814948364849830a8921f77e055ec1505d3dae5c4141e98f44cac188136706a4c18411705fb0a2aca832e18b6525ea2f3cf49c910aba116be78e621930a8bc349209b85be3c298e56831519)
(k 7 12 0x2d89948120053c27cdd89b81be398829172c73c14f534c9055ba095b002d762018978918ce481902407246f6e8256ca4190662c03626e33a840ec5eaf74167523221908b91855850d830026e5b31e0ccf27fa7c8e72b153d73033c26504ca42dbd01ff5f67f360d985e67f31bc11e3b7a8b3a910dbc7ce0dcca30ad3ee7132aeec20cbf4b41f76b490559))
(br 162
(br 171
(k 7 11 0x71a107f0c15ca8f98212b2904386291647cd0c04ca95616d9cb2092b295d0b294148fdb38a51fb433100f9a794988361e9929fe3f61886e7c0d943d0d44f1f1e9384f9d09f30a1ba76ac848507997e859f0301294321487cc066b921689c4ace8767f27892a427024553c7c2a47e74e32554c5cf447d08a14f47bdc8653129c92b07)
(k 8 12 0x546614069a80d2f7b0070d3555a185917958f7564209743872302ceca4049d8212b0cc2ae8f8a61905d0ba9009080e3d6b9781fb1b08434760ec3297d9743484042f068ecf616ec531082b9321c3a15fc3241cec350843216ca4c4e66e062aa327a46218f67a0c83719c901767190c484ac1c34910a676aa71895275307021976ab3a457407ce57945b038c435052708276238b430ba5))
(br 174
(br 102
(k 7 12 0x210fa82110ed19d437901094d4d795f2e4ace10ef63ff20d4a528fa8ba436777791ed4659aec8410d1bb8b9a30a5ecfdc7c6c7f086f2294fcc946c8f9ff8437908c95de74a5bb050c33b8328d0e527f03e4555357916874a2e528f68313812cf4e80d591e8923d4c2e528843fb393a1313522740f3173fb7b2b130474a0ec4c20ea6bca4841504e2a52128719)
(br 127
(k 6 11 0x23c012ff950aea40cb7b88c3bd9009af3b11df83681276be84192780c2527f8fd8bfcaf3b97001a195166a60ca4195487395a103252b74a02e5726437f)
(k 8 13 0x9d5829c8a184cd40989d9c12560b627a6910d5425b488ad6710c5fb2ad8484079589d0827290d4572ab71efe4d84e2ff4d80fba3e7685371f2de6142e2de2e4ac15dcc78549cfd47f1c546ba0e51f3814ed089ca8519d894644b97a8276f54ed0898de7ff274141fd422a56263e6378ded613cacd9054bd4649cfd4a4247c01cb71e350271f56fe0ae0c910ae3dfc8b043431e265e4d8262f51c5dda223c9ebf4fd45d3f807ca787895e275c47ce844e54066ad4676368da21a113290901)))
(br 166
(k 7 11 0x3513045a7a97d80f2ab641a6f2614028f9a60565404d30d4df244cbc0f06c8c008f6230794e4c1c39760526a0f317f961acacf808984f1b97d966ba08f4ff1fb13e67d944c25098266a015956ca47c240f03cd60d80908b612084a60c19bb06c4b8c9083574190525b0f30667c041897a99e5f2c97b133d)
(k 7 12 0x83238702609ed94848218719c350d63dfc4c068774e87f8995809d48b82b138f212f070860ac3cc4c1c8309441d4a7fa7cb98071300f530a04c3c40e42b99e8681e1180a1f8a1523d730287c1c383889436f619098f87b01c4c7cd57a608fe60051fb130f104dfcc3dd82ca00a3f8a5d9bb30959)))))
(br 145
(br 127
(br 99
(k 6 9 0x44913a202f53563e018fc048d87d05d4219181e65209486e6622cd0c9b16ae6624a3b410592d2524416d0b99d9f9c8463f08d540591ae44e5a01c7a721cc8c2cb903b5a5)
(k 8 12 0x1abc6d914a22294ae4292021cc041c406942c14ab848a61118c2958c3ec92a6368843796021a2e02e02420b8b423048288802e6f9642028b44404343888c841b404347601fe5ee424fa19188827044f48c4f9249e2e209e81d18d8f80162e23527a3447dac04858f4044e47daf4c03d5c5593533542d1545e4c4462872ee1c8447a2f665987d195928490f0ec2b86ea888596b006ca20b69e80bb29ea98062286052b2161c829050d8f802ae12421661220f5d66161e879285715d9c0175031ba379))
(br 119
(k 8 13 0x288c3d2fb0f79d5e8c0f0481f5c13294c9e46421381482994ce9e70a99e8360a4e346329c4841424299c82c3385a5813ca4635a0f43ec477419d3ca4b57323570ae2282d6822c982888718913d18710b1cc57a1452109173b0b36a0fcbbb5590babbb53d21045b568909660a878d82582948071f152982aefb53b091900a166b02d2c2c8796605cadbcd606ae0c9640dad566a41b09f2cab203e5f20a72d6071a91f050b0925)
(br 143
(k 6 9 0x358041602602ea960b48c260ca2602a616a3c133d110a606058880381b39944cac398f403630118c7a0dc0c06d4732d190d026222981a220d6c36503132b57)
(br 155
(k 8 12 0x250022629abc5846250f55c2d01cda26120982d948984c58f8171f165d4399b8f439a48e62a06098a48100a4ba8598192b8ab801d14290b1f050a4459302f0c5c2fbd98166b0502cb4940a5b566722dacc0c3d06d2e97ba79481bbf88f83a2814adae89e2d6d0b13092b045b516c48b2820b43eb2056248200a9ad4f484ef0f9de599c92816619c9d8163282abb6a2d130919)
(k 8 12 0x73080e06ce038f48f03650d19c1dab6824903655703080adacc09e3fd60e8aca2cc32061269e52008323e0e8a658cb155f70b5d01c160c202b60c3150529450b605c31485a781f450043e165ada1203ff05098b5ac7cae2a8aedf161dc7a1a042162d358281626120fc8a4217757bb0da0a368980ba93d01626961d81e2ac9a99966d6a82f26220189ab958396b02cea9605a1fe921502cc4340e566a4396b05839592d091925)))))
(br 155
(br 75
(k 8 13 0x3914778cbd80f879af46c7602008cd1c898b4018980ad8321f0ca39dc414f42b4a8092e3b402fe2ba3e268a1c80e26056b6cb130100105204e20e005c656ba263e161234dd43b04aea060b830ec561281f7801958083103d3132f045892b55809ae85cac04a294cf83dd302e012b710093d45032460901272260253521582e321d84c052413488242ad0c8dcc0c9f982691e3056f627b78b8040c555c0305c025e03ecf67a41009a621401c2bfd879808f8d834f4423520bb4decf4178b05c57d32b2587)
(br 90
(k 7 11 0xbc09c8c7c6c04439285e570b20b212509c4c7f4c00bc8099f046e47c570161240ac89825090ae26b25efda00803de83005a60f30267c763e4e0bc7c058b9d80b9769929095800a49cbbc597504ccdef3356666ae80411d30ec2b5b605b22607a8de5605d6cba08f848d324d880149595719)
(br 70
(br 103
(k 7 11 0x1ceee4285c0b3fd87982117c285c7ec2ec2f38f85e178d8ba0a01612ba3e072ae020247caf2e2e7607d040182e5c5c9473b8a14855701fa025e0827a571cb9603b21c52e8238ae95bba3880bc80218e1f2025f6573750a0594f38b8e22282c03023d9065c0381eaff4094a2881050b5d1f0913)
(k 7 10 0x7a42062491824a7b918fd80b230840c3cc0f415660602978916b02cf49401005ec0b411b790478187d831032b9180894023c67a1b3c62612ba0227a1181181218f1b011f0113d0e22612badd12449cf00977a924ce80bc8260aed60604a0c09130b0259e43cea2cb81ac3d53a4a22258227af37a0423e3613898761c8ae06261f20d99e9d3bbd0117ab))
(k 8 13 0x2100496574bd592e00b170997ab0e10f3490471f3e27c5c27d7c6149f17012b05c810845c06ac058182229a927c5e620ab1f64ea0f061c5f1fa6363e338ae6e978286682818be1c25c24145d2b3b0061557259de020faa5cba562f45c1f01871b790d72212c6b9717ab1580bc39c80bc3824e40b291fd3250d792358881c0b8f97407391ec8aea96086f4337bdae4414ae9d841211afbc1adfd45c7e5c2437514370b8081e605a92901ea7e617155719))))
(br 160
(br 75
(br 195
(k 7 12 0x134ae0e5c41fa3f9382f17a5698370b93817a7b829342b978aa45c46acf41a6223ea514a63031eabc38085e1783d668bae21af6028e29a3f0a05cf41b9c95de61e2c0347ce40041d9218c0654be9415072a5c30e4c4f5fcd408e95340bd2c382e649b8c91721d0a22c6034440317c75719)
(br 203
(k 7 11 0xba722385178646c4d134ad5616814fd2e1c89b762eef6ac1cc38fe5e562e295341eab89b4b0e32761d8850fc7ce61c44dd8774a5e6a03c0c570f542730e05bf8065e4a0321b95e58372be303d052b0c87c386a2b95978b9732ec715703058913139250d)
(br 211
(k 7 9 0xac346a2f03c08d5c6c646a1a8cd5d1905d1fbc920c1cac361449158fe6a2688c572bab0f49bcb04482fe1eabc39d8310ac313d87390727afe0c434312152246721c43c710d035725)
(k 8 14 0x5b03e6ae8312502abb0a726481b0a529da690a0f07f96760832e774b0e324dc7a648183b1164a0d8c831e80d0f03c7570231b0ac34bc438d4b4069aa683da543aacab0d6947ec5cec5284b8fdd28e61cec0d0f136ae4a32bee5c81f87c38684ea5350341e4a1785ea53515c388fd8bce71387f82dce5c43fc5f3e15a4c28685a43868fe00d29a94a559574a1f22e7605e1da7e8fd85e1f22e034acb47f178061a0a4a224381a1e00d361c91abc283b00a683f3b87a519eb))))
(k 8 13 0x3feae029a258111742abc18251886806c3b9a28233b39a6902c50c5cd1e1bd537870a726e4289a5e52a14e41c01438649a8ae94bc0708e6dff340ad3694a51cc3942a94392c942c3faac2515158d4350a91e57da02a2e57ce220ec1e06c29c80f8700d031504676830aae32558726a1abd81fc3e78d5676428340b95aacec7c6a1221a7205bf928884a31cf4370c5cce61c664c0221a3f0a3c87b793d00c380625ab0256b08b127afe6a42803855d1cc4185391943d1))
(br 158
(k 7 11 0x1ab317aca123b442084e227a63e0570ff496686857bd091985174b30d34c9401c7c240d1047d2c8557132b0fc039caec31828f868131f0023ee03e4dd849a90606b424a02892421a72248050d455787)
(k 7 12 0x1ffad57732151e725090c620573f8773042ca1243c1a291e23e1cdce6c404d88275494ac70e2c51425cf34730863c85130d4320c84e3e42e49585e24cd45ebd090510a870bcac7c091921cd04b03f721226560c87e3e29815fd070e07e740fba8ff83a8789267ea120a6a8a0e0ad2c2b438486f30bd5ff1c4fd41fbc24141430f524b31250b)))))))))
(br 143
(br 115
(br 165
(br 162
(k 8 13 0x26f1428e298e1812e7f6a38a63026288322364984317cde2862a670d2736650303f62ff9b0b516ba4fd66c54c521a8865c53f070d02a02870ac5f9bd51ae024b07f64c0c0a8aa3ad2e6d043106b1fa025600afc08382a02b02f2962481a6a01b192d471474256c4dc1fd032c407220b14fbc3498683ccbe1a4c376e068b1c3550ba96628223b6c350307f362033751c513636369f87e911f8c98382821f4e2a1c230bfe9e97029482343398c4bfcdcc505dc5c34b55855c593031d636151faf85fa10147ea52017b4975d310739)
(br 178
(k 7 12 0x3c8c64b47224649d2d0e92d02d880a0621af8072710c43e107d8a580f0517cb45f004dc661c0121537323147750252f142a598c499a893352f118e74464dc287c942b10eaaebe4290c1cfec570436351cb12cd44300ec64b3fb151921cc60d7148d0a0a2e8549d9926c7e0f63eebe072f10543ff3a16c298a477a31470d)
(k 8 12 0x21d427505abe050158c07af81485632f0920a0f23467810d235d51c029f863470f870720d9a01e6eae22634ae326681e0fd8d477500f7a3114e8ff630ea0263190b45fb6503f4c40f8a5f142ff07e9478d0fa146f4626f6283570d73074010f03d1c4b0e8c657a5828fa1d122020de547e4c5290557670963202b827d8d4711c3c74b38d4154392e6407949882ba8864d8a80e9625825e29a8c64b99954ea14140aeda1f1211b6ac62a5100ed6354b19046fa118078501bd06f63e98d1bd1a9d99470d03)))
(br 109
(br 117
(k 6 9 0xbedc7b1d69fbc41234034f3a014bca70284e46d3aa91875eb0f49174668fe16aa462e8832381510da2f0b0e6ca0182d548df42f9c9f8ee2f71d7547540974fec75eb0f6f)
(k 8 11 0xaede1fddd9c573a69c1e3f052745bce801ad356dcdd847e9a00d5c0a3143a829a3f85e1cbf8286f3187f12829a86a20a25e0a0bc0b7f051442891b08fd350c3ba9c3c9183d454018e88d84059cd40b0142e99d8c488baeec60a16fe0fc155c9428a18514327402c481cb8050b25630514336c3f6f9763018e35865c8e2534611d43c610bcfe5e1c830a2060df72eab126e1a85f4301db5719))
(br 151
(br 117
(k 6 10 0x1cb82978076d328005f41db4bd65030fa1b072f0d0b655390191855731c891750638d6d0d030f)
(k 8 12 0xb40610c6d340060e2b5b760ee2dc111014078100f0454028187808038a84434961870e221555c5496822585fa618036d5d112586808c84b006961b76205344603a9a36fe00d94156300c86961a821261360454961f217eb8e8050f96c80a1dd72304d0700b4f822a1191a07037d00c86961a026a054bc1b55a680300c1c54340d4dc8c3b504dd3476e281a22069605f2e0d198703a079fc3e42f81135750c2301c22870305f15814d0d0179))
(br 95
(k 8 11 0xffaa0dd2d0e1eabb1b21c5ee2bc3e47f3f3bb0d02f6325a1c6c4497b8961f5490578fbc4b192eec3464112ed4e116320c992181aee06964a258967e601636fe09aff22968248886fe569e4251f9ccb180a070dcce1bc881a58687f6709bb28610cc29a3a074d923670b405e1432f044b091a19da02e1c886809a84e00b67a79d0f50040f7189f61a06d7c4863b2a7d8ca67015799e2f96b807c112fbd5e9e208fac1edf7234f760dee5ee1a068bc1e03c0cbdc2307ea938eb33c8abc0719cdeeebd90da74947)
(br 88
(br 186
(k 7 10 0x14ea1f406ee1902ca8ca1dc0c1c0fc8182b185e838efcd0540e7c5d4511bca31202d24556f159507e0e57a4b1a380d01e46669fa38092a55801af1163198709b41068612923db0a312156c40e0215309b86286c980de961034d)
(br 207
(k 7 12 0x658d0e17321744b0d2f106f449ee5f8c0baf2b02f16f0352454651c0d08c0d41d8437a406c486d56de0357f0b26c49f8846118bc5747f06dbc816f100de97d308ab025e32fc6f208de48e3c91c373786809a2adea6790d02ade8e5e2da15e2ada19007154f66a3a489301a16fa0e0550c2f3f8383a231fd613501)
(br 179
(k 6 9 0xaf793704504640709aaa721bcd05b58c071543723390aab1014a49b07414d0dc4d6d1c81a585e259b46f17c54d50c1ac997d41941d36046101646037d6d0d01)
(k 8 11 0x5b2305b6f070d08c06e043f4bd843e8680f0d011ac6b3fd12fd207b6b781a0f4947030292f8d8212f9802da06c24601a9c018799453c3534058051c0b1901a060b03535b44d0026a190b8104a223f05affede1897c2d0f1eb06475470f391344d6d12a630b26c0ed84a11cb80b7d0786816bea01d1c0541c35340946a1ee7d1104435136de8e0e2a17023f20588e209281a6ada0946a470b81d791))))
(br 179
(br 67
(k 7 11 0xbb1dd021020e0515bb0100587aaee059c0f55dbb826c08810f9bf16d43791b443bb8ae2a4b971dc811500fb6961a325d82ae30060e961a498558d47882d2bc7151dfb601f1cdd2c03c080183b380300d4c461f281431fd61013515cfa0ceee7d034b25)
(k 8 11 0x2dc6c151928812d788bf8e35b94604bc0500d94af2bc544d1b19c811f361070d0c2208411bd511198705206818a8154f378610d357936c1a949aa5f32486123179ad89b87206a2ae26d3452086829a0e18dec4da70f2cfb606960161f10bc3e4b49305184610f9156059cd4d92fd5ea201f361079b9bde5b457179fcd50c4d0ca9a4226c88514d09acec20e01d8453b2c980a65c3030d01))
(k 7 12 0x752a90c01037c3ea9b684169ab12c25743cb8c8026a07d8036a6acb8c2ce8e465d87fc6f8108df42357251f4c600f19950113aea41a9e551c7480f19a16d32b18195e8115ece217d0db5ec2460bb4f26614d0d)))))))
(br 125
(br 162
(k 8 12 0x1b551924cc601e4f292c4711c47158100a6629b3c11170d9311c3683e63a31070d6101093013b0031e1dc89c86149c8811018f0d01a2fa880803a0cd8152c75fc0d43622abe5074532b4018ba98a8464c199cd580801cd8e8330339091ed30c0c7cc152e14191a83a0ebf80e5bd7c07542f07c7605441b986763e5100c0a6a961932e511a8eb0c58cb010aa3a1fc65cec650d1101a06e1b4a5866009dd585e1047f419431d0e417db42f808ed0802620e1ac21b97c49a981a22d60e624de11191b87)
(br 166
(br 117
(k 6 8 0xa8308c21e1a3e02438151f70ff80a980f010d21f0e07eabd82e4343c04c9089330f6f8719)
(k 8 13 0x74857510aba31004867b0883e21f31447fa10ddf1ca475c4144b00e3208f28e9054baf0741f2983abf11050c23a03e5b4445c0bdc464c6412aa6056d170869389088cc88325fa183e05c44664ecc34b28ca0a24d3c43f25d2e594643c04348b0352c0d0108b971d03e021a08d98b8854b1462c598680829ca01155976364c581e02f1211910d01192f0960a0d2960e888280ed78085cc980888b8680a660785f2a39193425b010c23a075f4be5c751221f12ab330bf437be82e02c223d72df20086d917d17110d1987))
(br 174
(br 157
(k 8 13 0x2e028f05f17011d04e2f160082a0ecaf0f9170288c8a3c12bd882231645916016704b26611702a7aad84daa9360e3a458059c072450e578087c8d22b434059c5c005f474245d61d7d3b11052381549d694c1f4ec14456c13b383480843b1890f9274c2008ab38b8a68f432a7291e3e8b8af170d15a2e8f4701a9011518b2bc4a12b381a979c582bb95e289288b250f90959c74be828b830adf94e4b47b4763)
(k 6 8 0x8e0785f1b1d284376fd14cbeafdb209dc38047044707019108f42046748ec61e122228b7d1021a31c8938113f500f0dcb9501872f))
(k 7 11 0xf04703c65d4ce1c43998688d0fd22c02e5fe1a02be4703447011ff076101b0701ba15f0f55117620707fc0ae20a67b0171470688e23d0843492ac5c1c9b1892e3a004b40a177106434dca75f873339))))
(br 109
(br 105
(br 99
(k 7 9 0x23fa6e09b540c00c7f40983eab1a391a17c055c17dbc5fb90146a3ba8bf431ed1a00ed5b602262381cb7a3bda34198181c07553411fae5c260288c971d099586611df44e0ee3cc041f540479e923f430f2f)
(br 171
(k 8 12 0x10c05d41fc8187b471c52e5e11d86fc1c0197f28572f01c668efa0d4cc2fb891c1ce42f9c8074308ecaba01d345e3a0603aa0e55c271c872f68e0e486f68d11c05d43c014073c47092de25791fb405a401c3e63971ed1f08eea1a83e029a0380a074901cecbf2c23b489a4790c1be7ad8f80841db07d24d4be40065f602ea17c058e2b0704371390e534cc032b80e5e4d65015c083a698e2b2f1d7b1fd)
(br 91
(k 7 11 0x25249aa25b90fcc18d56e5b6fe8203cbd7c23178395d2a85e0e578f6560fa76aa8215d5402be9fa17cec5d23094743e5fc5c3f8397f41579d85b38ab8bc2e42e76160e4eec5ffac2bb88bc6b85bf8e8281d177565c0ebf801d55f3b4d)
(br 83
(k 8 12 0x4b8e24b979fc142f095fc5c40e298a7662cba6839c50783b03975fc5c38ab84e7731c4e01b92f12e16397f051741da48fe8032704e5e28146aa8b6738a2487a3f5839c508149030f0bc0f97f1715c5e17e285e1e25c2dfc145f19e5f1fb5f8fe8f2e5c54d430e24e2f8080203bf872ae2e1fd74861a8be72660057ced345a97ce40f0e4ba0f3302edea760200cbede1d8cc3f5d172747d5)
(k 7 9 0x105f120e4173c826a1f8fe2e3f8bc14bf2fc5f1fb7f4d1f0d424978285c0fa5d029236e04413b3b481c543354d01f4ba05352410dfc7c5cbe4005035571570d40a177f0d41ab8e2835437f4d3fd1d)))))
(br 110
(br 83
(k 7 10 0x36ddc3c4d1c9f879ad03fe03b623e4b081cf39e8a84d3f32458a181ff43293761cf1dc1c934fc01a6b08b938c21c813a1614f50441923b0e482250b0ab84327c87392058e6858535bc470bcd340b9799e8791ff57a7)
(k 7 11 0xfe43d09341291e447e0781bb0f1cb83ff2204c1cfdbecbc128e83f1f430442fd192f10721e3f6fb5510602d84744d0fcbc4c7c2e8b82f1f1315c94440f8037d1be49787e61871853465bc1872c1342e76c23a1f83fe37e5b0898f86fcb0bc3240f2dd4bf47e718df9619e9e22be589817cb435f30bccb752fd61191ddae26bc85e3232d7405bfd78b85e4d131101))
(k 8 15 0x162e3f9284c444696d1c6423898257f1111a0622606b68e336a3f88d7500e272a8e110d455830f6c30537011aa98c684daa86a0a6f869a0ce21a7ecd8c554088082818b3aa8389a888aa311d05c30e4ba045c4ba0b8206960432d8582bfa1c5389a3813070260e178cc4847242383874fe6a90c2712116306e0a0741c338eaa82a17c28bbd22d948281a5be88ec21d8f20e99828912f1917401711305e3213470f6907f950b2b8871e858781302a69f826948387f268f84327870b613f1)))
(br 127
(br 145
(br 166
(k 6 9 0x35d694c1d0963a0f003c65fb34319238550285c748902e87564b193301608dfa782b0b0ac331a23b5be8110b045ace40c878a61901f2fa03d08eb08179311010d)
(k 8 12 0x554181a0e9980853013d089192303a020783464ce35cc1880cc198c7a38b1010747c2794bc96a41968c84196808a1312d90c65cc8d8402864190a414aff9066f62f23600484861a4602e027610a380b685cc6c1e2f8fec91413b193f0349e53c6c1e3a0da1999c867045c536760322e50bc8d8e822036562e03cbcc7fa11791d7f0820880834363e6a8762208808e6698919032fa16cb41119611cc3a3d1b79230b))
(br 110
(k 8 14 0x10a1ad23e0743c7e07bb9aa223238ca61a1f8bccc7d324d93da78e20d111b01cc94361690aa7e378aaa622322e0fc278c7d83083c7e40fcb3f32f10fcc3c2321f8b9d8063f01da12684d172f610a63f67e0e0ba182d530f4038f190f0d06d192fd03f2327e660201e078fcb2c054c1c4ce4e3d7703c2717005bd3c8337d3833391c669070b02c061faaf60f69c7e0192e5e0bd4cfc1c0b8d29e363f550d23d7b0f210c9030597e8fc8f611947)
(br 120
(k 6 9 0xac7c613b8e66989192ac0e99819bd8f6a69e1a56066fa553f05efa5589558c8b8aa086a69e11d5a68e60c93c6c21cbd581a1e160425e0e1583c19430b6179)
(k 8 13 0xf223a088e0795686f27a5b8662e3f2b1927920e18ab7f11719047f587a382307cbe819110f2e41e7e76078648666022091c472b0a68e0223cfc9600888c8b919021b908c7f71e193b01414c863cfc34040048cc208cdce6c40e5498c2de40b2b5cc02d7a92d64ebd938a9318cc7a38787e02e5633eabd84d3f4492c651c2b12c65e408dcc07390f01332d006a605c0512002a61a22fa2180dc34d1d21a069617922160fafc17e100e1af29a362381b17bd5511c2e891aa17911b11d2ccc218681a8e488ca1a821983e5a47010f69))))
(br 117
(br 145
(k 8 13 0x203fb3931330025ea00da80f314f032b091293911ae6393303c1e80817015b0c6b6811fc9f634340d4c0085306a60d02939532f4ec3c1a72c1f34d68297f5383062d31a0f4174fe45d7605da5dd56cefe021642078cc1887818060b5b0cc514d92eba061a320da41989c8144c4e4047d63c2eb082eb4908580b4909c03c08332602ba259881b383975331842716f640b7d69e56d68d29c0d5108f5b5d6101036513)
(br 103
(k 8 13 0x5c5d07a14643f0be5c846a8845c3f270472f0a01c1b0a1e2141503f54f7154f06c7f529a0e64807154d8d332d04209801d3be9082af8811a9f601710f130c4650f210d01e1fd6a8980421175d690fe7e490b8172dc331549c5078722a866738a0080c3f55ec2747a5c921983427750f1923c2eb0c0d946632807019884e3d0b710671aea1e2604ef6125ec7d4f43097206de1ea4809a852e067ee46972067a06838bb28075b0589a07ec6aab984f0b8a8aa01278f2151)
(br 97
(br 110
(k 7 13 0x288198f0f11ebe66cb48c2078381707a90b7c81e1319c84be54c3301cf5ec8519026193d87a789fc8517b017e8186878c8910bec3c0fd57b21466fcc07db9bcf60140f2f2ae490adea6fee3f223c37f78b908268b978260b5d61cb23c139bd4cf609c5c1092a263e134bf54e3fb41c1bce2bf23f317ca984d6f7bb71222e0b0a1218f48838a18f0f6115)
(k 8 14 0x7f220f0c8c107a47022a039f98239eb816761e4207e0e308ec1a1e4201c161e26408fc0723644cc8d0318f0705bf8814390382c4c2701e141ff2e50a0f1e421ea6184570f2fd1252c64b40ef821ed57b01c037d00d2c4b5512435c1aa7820fd6dd879080601cbd4a47db90e20633850e20d49184bd2942c78789b4801998138189c783e530b4640e36b6e7ac77b490f0a71e0b47ca61ebda488d08fac760d690eeac3f01cec608386bd81ad70d76f9c1389fc8e2eb01d821a7ea62e0b80fe58387a3f71e268922e81c5c078f0365132151))
(k 7 11 0xf402df57abe51270f63d81998b52c1ea8c685f28a98468b97e4407e97c9e8a25d00b8d175507eabd853550164ebe55a3d447b05eec51246ec3120ea8ce3ea7fa5dd68961ead242fe0318addc6908bb0cc69682a9c8aa069603f64413330ca1a01b5a42e61f1ad25f85))))
(br 111
(br 157
(k 8 11 0x2082f9858369a3a560c26716858751cb0a68081602fac6f91d2b03a5e1685810e84758534041d7c0ff87e02860ac6c740043e7b40b80a988822218fa86180a683e163aa2058168603d4ed4f4b0fa02163ad20a46828a6b241cacfc409686624d90c28e1a5a04158280f36363a9a5980111b105f511530e222a27a50af8560e72088471a289583e9d8892286218a1957d1d010b55)
(br 151
(k 7 11 0x60697be808374d04fdc31d034b29c3e808a83d390340d2c570bc4100c9d380e2a4b2d3309a821029a82178bc880e268288c4d2b42322d20431d2442a67269a028863a5ea602aa0ff8826794c1129838cc34ac268285e4d0704672031784fb0ee4c1d3454057c0a62f929a573f1)
(br 103
(k 7 11 0x6702823f0963a1fbaf803a7a2534ae7e21a00c24d3ec5c3423069261d334d3d014661d4b0377fd27d8b8f41360474cd5d447683d9511f1af8fc6cc8f0b6ae02702669a821341c498e89aa6aa072267ebe021c4cc33050cdec019790201cbc3e369a3a0cce41985e4fd1d4d0713511fd)
(k 7 11 0x17caa2f86a8da6aa81ff5f135545e4432898ae69550747a30b8c61692f0e226348290c357c0d1193400b275a00a0f26a6192d331269a57135a408818bc8d7683317934d5355064778b8a676d686934540ea685e09c5d350d844d6b82e050d115f9101))))
(k 7 11 0x10a2e908b8fe0c5174d3d1062eae567e20587c0b2501933034b095fc11158040440c665619808babd791aaf0e5720bc695801c7d4e45f900f965b650313010ab5e0dcc47110aa958e60982692173d1980ab83b09e7832899095a69cabb1caf63ea8f7f51)))))))
(br 145
(br 127
(br 178
(br 81
(br 97
(k 7 12 0xd73f3b124341d3307f2a60743f21219fe864a7c20c4145ae7060621a420c47129218d8edb9523257222be24cec1f8daff7721b94f597c869ab30867d20ceac199b9ff5f08da5f16b8214706c98ae0d3b73cb0d23aa30cd8413af889463bab0ec1b15cec843b1425fa571b1d3f1f)
(k 7 12 0x247c8f3a0110b09d9274b5a4059a2ab5207622d2abd93d05e65bad05feb8fefac344a12613663097dc2c73553b1124c0b3b198074f4e8a403eee5adfe292f905a552fb3657c446c740d1540b5f1ba32b0aa1d89e64fc838907b721965e2773203a1677b203a172a0eb4486ab52225b8acad3bab19))
(br 91
(br 117
(k 7 11 0x1329f6302c590f70fa5a4a1f8485f0b29c1ee090113c325f99024b53cee4cb419065c9ed88420f12b9932015904a323d9181007a8c9c2f6532138094803011067e03310c4120781cc87191398a371090b9d)
(br 99
(k 7 12 0xb748b44fc04cc92a55d11d1227e2dcbfe5f21f398e831230f1b0c4b78f025041e1a3e8b21d0b03c3f862d96f8603a167fedf5bbfab7c85b0686001a1893f1067edfa18426b404e5a0834ec1d0c43a5e20c43a1655a9154bed66887e8f892d25)
(k 7 14 0x1087867a006d4beb2128e846148781e2b8f9d8710104ed7324c90624dc4bddce214f7005dd4c31790d0932b0a4f6a414acb5928280f6b0aead1f3b16e02026647c6f8096e576b790d17c596b09cbe564a5a2c4b12fb10e185b6d090b41e4a0fd8622f79100e523a158049f33d737901cbe0165fb71d07b83a4a0397c26e42d27812be4e17c0449d13d1f1b)))
(br 71
(k 7 12 0x2c868940f0843a66159280f0d0ac953f4790f21e65619809fd9681c5643c34004c484cc69b587e7a2b250504329998421d51bc85a3d28cac95cc0861890cff47425a3791f51c4420a5e68cbdc3c1d2a46ed6048234f691f5064e106372f5df689a67c04d104243052aa9802e74f3d1f1b37c6fb580fe587a83ede202420d9321f0f06c1e5ee0783d031b6da347)
(br 96
(k 8 14 0x662501c1ef20f44fb9072f8f80e34242125ab9cf8518f808fa8b90fc1c5980af8f8ebb886265dc94038ea8dbef20b3b9a11483886b35f1fe10f41e21e824a455848add1299ed487a0f10f4125230c24213d19d49ff8264a5bccdf372b47b523e01b461ef3c25887ae61484bb8280f6d37ca6663474c564a5c81f32a91f8f9681f808b7013fd2103f6d1fdf0990f51f536d1a391e416c8ab1f72dc3d56612cb98874b92841352830091b015f099752fd2083a2131373f19)
(br 116
(k 6 10 0x3c8564a3c856ab3ff0940f79771b0a629c1b2c04b42dc2dcb012103d57468e0559537d1138b9168dc0417aef2a6fa227cb07eaa13808025b6e0fc04015f0cfa9012d8319)
(k 7 13 0x7c04310cc7b86aa0707a3ebe0a6a4048788a41cc3551bfb2358faff080527fa02420dd1b7c7c1e9cc6c1ef23a803120f6a533566f9ff08287e1f50fc1ab2128e946012ac7e7a0a0267c091e8fa8565c8f47cf23a36ee37dac3c8e958df7907f723e025a076646ca09563ea1ea5595299899700999abb31dd923a49c3b014497e81d750cc84c41dc746c293b413f19))))))
(br 122
(br 97
(k 8 11 0x16889183fe1e0a421308e9183a12148c4611d0308a3a17c445f37b9074122e049cc1fa97d97c0cf47c6c591b81d23048882d59196421d3703a460d84888f811710e8b9d8114f924749f00637720446cf47c6f0f4443d2ca4a9861090223a062e1a0c43a065903a065af08d8b40e81814ab3081d031b20c060bc22d3701e1d030063a290c23bc2361087e3a0a2d490740618474c41d431733)
(k 7 10 0x7dbdbe02242e601ec9544f0b80f79d108a29e89f1f01ea3fa20147c2541df014a784a28108452c156431075f45303b72fa3613f44220a06f2d6599149317c7445957d00a02e2db13b094503adeb31c2f2d6069e398a61101a224aa3136be3317c44374b1d03552b))
(br 115
(br 99
(k 6 9 0x89d434d5089182c8886912198823ea1ea3c8343622460ee8a127e42042b212244a42c943ccb8569bedadc3d4963f01a5e61076cde03ec3d4ded937b50dc814127111d)
(k 7 11 0x470b034470b1f902c66472900f56779020a28db68f9185a08858991f20ce88ed2be09d0466048a6824a0684e3625814368202c464e0288636918dcfc48f94e2743429091b42c7d1dac089183a1d48c124e1248da40eda8464ef2363481159044924ea6075326ef21a10a8c6918a64351c0d9183f5908d84845e8485214ac8281b29184c48db41f0c23e46791d3301))
(br 157
(k 7 10 0x2593838e8566201d2b31250f014075f5e4ec01445e4348c1b1d83c034ad4e4c1b078ec3b4f052764e2206cec1b0372fbb113a5868e84821b39065a46056a726148da3bb1110e84b0876063aa4a3e82431b13b1106322860367faf21f494d309c5f2f237660d86b3b219a636f209c149444044acbefa1a4567619c1c861ac217da41f598beb32f90415feb112b1b171d0b)
(br 94
(br 192
(k 7 11 0x1b829330716862188621e188e998258413d885ae609c6427253f0b42d7307a520a463041c1b1b4eec57ea6c8072f516afdce80e8dd89189f1fa380a7652128a0648c1f8c91b2a42228b49c19d58fc056431378190f05c328600a62b31ba30103)
(br 206
(k 7 13 0xe818470702878470303c942ccb0168b62114f4454b270e61e3fe0c3923d030318fc9066927a1e02ce0c401031d0614f312301163e5404768d0713cc43c030ba10144518866219151ab20e0ed64868d0f515cc3c032027e2e6460d8643d25032ab3f1590b210cc0b864fc43687af9560f050b08412f5e7c44909fa38c3053b4509)
(k 7 14 0x58161224438a742c8a12220242c7f4027042c3d2742516c53c172990c04a281e17464e08d590f071ff11a961042d7c03c680a8a7a4211846c234866921e238662f961dc5c826903c7e1880d863d4c04228f91c2e5f059738d229e8030f5153c3d272bc5)))
(br 87
(br 206
(k 8 13 0x7609e623a662316d321200641e843d0c040f11c32120778c220448792708fdcdc7e44308e882b583a1f44ed62380922321f32b213c9c7a014ed6475014f4943e82864053b0f49e3646014ec25144ecc83ad60eac53c230c4279dca187832b39890c75f410c6c8c4310c3cc437d0f0cc01f55ff7d31671e8d8e808181b6b017d1a99d042cec10757fd3c4bb385c17b9b48c6c55cb8c9f89520447553423d184470f095f0fb2a1a4dc4e96078d2427a5b01de3e1a5877560f09050b)
(k 7 11 0x433307042960f07ad2468a01d3bb38b43c1c0e8782ac83ed6bc82355a30c21a1e42ece05331d0303a433304813c26c4dc27d89e80d8e8483a2867330ab1f7b32c425b05153cee41da2acf4424432082d4b1d23590431158a7932fa0783d1ba302e49d143010375))
(k 7 10 0x3fe92100878fea460c4310f11a623a664c84b083d29589ae7e084444379044648c08c336236470421d07023012106c76c43425140e9981d12c3514241912c346646b24c8328d4cbe8224311ea611c6c4431190f0103)))))))
(br 119
(br 187
(br 117
(k 8 12 0x9c2e425142c8f912a7016e5a42eeb5a53c2d2c0399807090ce621dd2ca33e05f5d6e05f5ddc57b429afc93ea42c390e62a710b5534c0b949d8537302ee9524b1e858293b87a8a72a23e273cde02b7742694f0945830ec5685c3b1f45064e4cc29ef5643c451e822d68ac19677415b6e4f7a1a4a356a78b8b2833480e9e3e8a120ab064f9b5187f1f524aecb95d85da4cb062053bad4f670b01)
(br 99
(k 7 11 0xbdf1641ca0d66cc15548584ed134b95be8a3e0231724949071e7637d14cc8f1f8d80839a90a63f1a9830c7762ac1c681247f0f8d6a027a0cc1c0f04ea9418384a2805c5462ba2967174242c22849b62f50f1247e0a08dd5bebbb5594b)
(br 81
(k 7 12 0x2c185872d4859ac8a3e19811e1a4eb4b549d19d80808c5f33b1f01a3015bb8d0933b4f2880d68b7251530676227a3b4150ee7777520eeeca2df06118cb1b51067309af275bba14848e65acf854089498919d86b97cc7f276234f106e77966602ae1185bae8d3ae164a2c8444634aec052977858d645093b0e208ba2dee9e27623334b)
(br 189
(k 7 13 0x22d312f44949f022e53da927c533d49115ca358073b454bd10fe3de5d30a4e21c439339fd88e639290240939070a4e2167ee0a43d408f7e7d243b6f9ff082ab327c51918faa48727eee023e02ecc6fb19b602009e83d010a4e40159574902403ac9a34229393f51)
(k 7 11 0x166515c8d3d51128d1531ccb30916612233b0fc461ae028a12663e25c2c463444faebdd8592bbb392e25dd87e604cbe887e618eb808d6551ae021495f2dbe8a2a8833d20d5d154ccc25858aa048f42ea43d1827e295907a7e61f052bf76b9f9c7985b58179c19ea29280f90f7dac1b9f8123d49015105)))))
(br 155
(k 8 11 0x7c0b2500c0091acba8561f023ce013902e11390f839a2ee8aa06045a444d49e9cc2e0dc44c831830f8081baa3849031ba0a092a20202e9e0362720491b5105d1c040cf43d54801236e9487a290059c54dd7173014a937525d5655c17d9d845005dc931725c0f985b88f9d8e2059dacc9414568b8959c252cc2b5d97005de1f014cf26598781cba829970cec6405c055c229d8713b011f003b78a858e65d004894f3b45834709)
(br 159
(k 6 10 0x60b1f49844037500c1e115d46405b88550305ad88a3837c22d60ab3030e43d5c1e85bf8360eab35232014366d03166cab2d600637bf32045c4056d0b09)
(br 183
(k 8 13 0xcefdd4055c0b8b20aae0154433388ce230018fd6f733571140529e028ace122e28820d3f7514ac835384fdd07f462662e028f275a0174f76c95ab9fc22c1862539bb068a568e4305c05d5aa30613b64114a58f065e2568faaa6079a7cbee048ae59224253dc140bee57ba2d91ab893056d8c2ae122e1642c0b6fd0244f0b02416dfa0554d6a2a959fdd69ba0b31154094f57471102c5909245ad18a3ba8838f00eba2a32b7e9865b1742c83453fb02a0a65db0919)
(k 7 10 0x2182ba9998287389c7ec446c002dbd667a70ac0fcdba0c049c05c18019882f54ad4c0b02b0b53d502c011fe82b0b53d514e4f5c0182c27ac451c119985a8198a381602c9c1f0167114cc158fe4b7d55d1b0919)))))
(br 115
(br 159
(br 112
(k 6 11 0x9909592641d03a7d1f90d55032440e8cdb81d7f0d2f234c89080ef6a64147e6545d025b415076fc841088aced2990d23e3a9e60aa25b63f2ee05e2829e3c84e83b604966260421430b)
(br 122
(k 6 10 0x2ac585520c5273022a27e0cb203a6e7218819670c1109c0a883707dbc82b1241045640e998267c152885a576a362c812e60b2ee5a6b393f)
(k 8 11 0x5b06d032c8dcc89b06f3e271581023378216265f43bc586e9c4151032aa2d2dd3a01b78fb816031d152056e45bb888596b4c861cde08584b183a609881d131ad32127204c74973f309181022bf6fa3a5f20886216cd87454a2c648813cc4df59d226260aec485bf82a69054320a82b1a5a0893a364f6e0193a7218cc532150ba717c060b02b5a69bb01aaa2d1102a168b1222c6d1ce6434120639812e95f2740c5b04949c85f549498262138c62aadc59366d09150b6f47)))
(br 171
(br 172
(k 8 12 0x1d3a07f8476d038a9485fe009482ff00a0252da721b4040ef41b9ac7252070153bb7f8bd5d2901035b3046e1e4498a8747eeedfe1f86e74074541fe3067efc7cda0de2bd657020e0545e65b05418ca09f2c36d15054f02abea32f58394a286707cc6c7407516ee37fcfdf80f17908e14a7aa84575c07c55dc1b9fbf69204c21b11302294b2b5d0ac5aa78defdae2056c6c1496c045f52d8a47d8400b022aee294b6d0b)
(k 8 12 0x16454b3107c0d011ae168e2ace3f87947950fe16fa24807951561016455f300d317707c8d2400d3cddc372900c16462a960c6a78d47656929cea00cc44575570c4da1a36bf8ea22ab8359431448da11a4b0879473f95c559e2c0dc3e0e8a1c832a18c40d9d5c21838fa21b281c0c3417cbc8bbbf0be5e5dc01138da0ffad2b0366dca85fbb816466e97b2d208c79bf96ff00e1606da53d42f9c81c9cbe47dfc7403a2818808180f8e83a2ba88a3903606620f9256e0c5a5e4851c0acbcc42721883a3167035733))
(br 179
(br 122
(k 7 9 0x198becb20a1bc85d86a89162f86f96bb796d7724493299980a2d51490cc0036aee6e2d511bc532d5dcdde4ac5382849512d568926714e0241a282c58a21e59ccc230bd44666091b9f1f)
(br 112
(k 7 11 0x1bf08f980a2d0d00b2a158370f55db4b382a8653801159a46c030596434dddde42b510bb0d17b8accf6edb1903662039d4cc1b090625a076101d364c8481836ddc6c24125dd9c365504e079b2d0d0b077670c822491b0701a21265dc6db5f09b81f96b0ef7e02920a26483b608b96dc911193e7d0108d5a9f51492d591f)
(k 8 13 0x6e06ca9b1277e0ab38f880a195f70678d73058bfea40b5f89fa1b6d1859ce11b4691b0923eceee199506167ad1b6d6a6846eacba816d380ec515790ab76184eaf2daee14c323e20b547152477690088caa8b4ba16055f4360616b08fb180a9dde5b46169056510c8d80f90d8c2ce161a020ce161a22892165fcc8a29910514db02a7ee3ff950db8137fdfbb83e6a19d0b9f0dd3a27b788bf0b0f500525a46c7c24069dc56f25108606bbbc9a58c015e50c6719d84340b0fc9c6d691b1f7f)))
(k 7 11 0x6ea88b2990457559231a42cae361a4696712c1ea11776d12544125652c643487e502aa19c2c241133918f8688d731c81ddb455bcd74909242b2162d912310aae818de378a80382c559c1fd7491126f155d02c0df86ba9b0b150da3f321a12165242c95c08495993dd47))))
(br 155
(br 117
(br 87
(k 7 11 0x34421fe00dccb28b6d006e604cac24044ac2604546b909ae2b0d01204cb816e2764a812ee1b86068124302a20990603a78485c80972428ab209818176ff1747e45209842ba29c1093af021696038d2285c42921590b0983298ba8d2b612fb4221385cadc40c6c2c8080d8081966641a46ce206621757d436849486dd7710b0f)
(br 91
(k 8 12 0x60aa42c450373e16e20b7da7303d8212162a310388285954aced37c58121dbfd8064984b6e59c872002b606ca2d80c291ea28148aae881156d0b0913274b23980cc4395504c0ddd0533e8f13c5425141ccd829732c908be44b644f6f150906c1e0ee24ac6977112961df5c562e92c08d725c1072da2b1d8dcfb885c18771657a1e0b37a1276021c80d54dd27c3d49094557)
(k 8 13 0x720e494d32340b95790f02c7276263b8156f449292e133b8305202468182c1702bdb4e46c4a28020f22a51c10d89e581507a816271a0c42c0aa2aea5f3852538a80a8fc8014b299f0ed4b0637f82768ec6e7c4b1577170541f1f06d209cbc434e38b82fb6d34c35939022717db68bdd242fce720161202049c9ba188182c0939e701cb6ad828c780ba8fa94e29d6c0d9401c5514150b09951305d31894782ea9150650331750548a1234a242b5529f6f4ec497881b690163712048127ee2a2ee30602a06de16a482d5101206731517572b)))
(k 6 10 0x320e4343b08876020080a5296123e03fd1b1fa728807130943c8081e3e26221e8b31d1f510900fa90041e04366de55511d1f1bc04c04a6a48107837b91b1d1157d3))
(br 159
(br 117
(br 91
(k 7 11 0x1940c2f9c964b43909171eb1c8fa1c7ad74340d54134517c2aafd93e348a939dec71be0ef404948547d715feb182e227948094fef0c191317fd50983f204e5982b6024541e1122e596d0a72ca769c183031052ab48b1b92d4b210b)
(k 8 12 0xb8aa58597e90641f6868310f164310b4b3fd0ef0b4b01697820689616fa2c91a4b0b0fad00d4e568a88d03228216d0b792374c4c2d3f8f48a278ca27b5a340c6d0b024e44cac1fd2a8e4132a809c1a288d835921059c9b56f1670b27e31a88b62a2ca595a3197e2dbc4690be3f16feefa04d148d14ac84cb2a6c340c1e958ab06738e0184b030e43eec7e19c0c4d745d096921688bbf1f715684566c4b13869212d310b19))
(k 7 12 0x1c8285a080c447a018e4b6304e6cce507826a2163e120c43c03a3e3d132b0c4c62fe4889c81d099dc447a07884262b03a5fa0e98888f85bf8b2638a33f060781427161687caa56ae1fc790177f0b3b4b1d1dd1a091999))
(br 117
(k 8 12 0xc48a0e18818da310b04f45070c40c169e6308e4453d23c478097a862721987f48f01450711eb66b05432b797202ea5b3103012da310b8105fa78041d140ab68580e0b0198ce8720309e2e27e48f56c390e41c04ad81b580dba85ea4f5b03310155482b060e0202ee8ba629741c6d02624092f71d4cc14629e8a0253c09050b290669e0fe8331701070157f7070c6d40c670b8d)
(k 7 9 0x22845652cc163a2d9140b43fd842db47c29b68fc411b41e06ee023a8c4016101bd6b080818665b049cab8573f03e431d76701c620b1d00718ebb38456d091847fe07f42c6c747c058b474ae3d517f)))))))
(br 134
(br 127
(br 115
(br 161
(k 7 10 0xd41422f39dd1c014dc6c8e047071f9f33034c60284ac8c60dd3ee9f24f09276b0270d199080775e7d166a18e2c67b6c7e7ccc140d035b407e93a7c844887e87a3808411f900825895f101ab2104848e4f2606f6c752d97e8120f899119)
(br 175
(k 7 11 0x6a473b8bed22ca844711d236e688b2ee1a2c89d058c4720825110d449474f91035d1770d096b06e41751052312009412f99103a4a1bb711035dc640932c0d4148f2bae5e8f8b188ed21b83577638b0096fe10644647592701)
(k 8 11 0xbc2f0b164012745918046835b52636b01b0a69138084e1f104d45913a3823851380c9d385e1d1a4b21600a4b0a0650c9c8c428091c2191874664c2304125238534e0888475f2dc226c6dc37ab048d0444646901139e8c89f98e18ff548e6c163b701fa23850e69f36f57084a0b5879090f26e6b4f006ef4e1e53c0281c44794f0906bc21911dc29e673e2394e3ed2088b63ec798c608a3e38f363362485e22425f912f2e12327011b)))
(br 136
(k 8 11 0x7d1a65e1ad3c246c1083812e60c82108c8b4d1da43c0eb4832218900e80ba8241d3c305fcc7f4421e004b4fccc0d0082e6a0410523356088816c0414bc5b065795b732300a6fd1a56c057501031b06a821f4604802c106a0175048d8ce1e0613c143d04252121e1605eea090bc17ceba8253c6c0e8ecbc471d8dea3612220588208e99085efa1e03e87897ceba81ee7a0681b7a2f093f075f)
(br 157
(k 7 11 0x2787e0fc345c0fe46c2c7c0b13af6112f470711c1b23af81f12d887d6f30b11c3e8f86911470ff072d0f05a116670b7d1f8b8228f3a0f8948ed73204a1f620fd2d8760fd074363f0d070741fa24cac8e6c17c071f9118f0341b176704ba60d1d0b55)
(br 87
(br 192
(k 7 11 0x5ac61a4069c0f0b73267bfb82932be6787e762cbe96e488a011126a011466a67a20069da43a414d57c114fc054e07e0b16c60180e037f93267e43773d880ee73b332a14602990728cb12d93a0f32bf23e96899075f2717c17fb9e8cac4787ba840781b88a7e929d3f421454f50fcbfc08d143c292296cfcec037d014f)
(k 8 11 0x7e88c1e11846fa1094682518b8dcb831edc3c9ca717c4616445f00eaa0f4164c9919d546e9c6d2184e5f930f0d16c1fa27665cc0f498aa19a390899671685c741cfc07d18133203b327e3e8780fa302664bd41c110b609993f0d2b629cf47dc3d952f5035325accf440fbad82403c059cb79332ff20a0372e560470f916905c031b07e768f320d88e0da7b8fd8bfe8c053c09142661f87f32120e2640537ea850f24120601d03a1951e8910f090b5f29))
(k 6 10 0x6400c680d2f070324a8a5a1e01ef403f9bd3e8dce8397af89e188f983ae2189aa5e1e06634530c979f9985e1ec3c94660eb841ebe8b11c1d330199)))))
(br 117
(br 115
(br 175
(br 172
(k 7 10 0x272c4b46b3189cbd2fd95bc0c8d0add9088adeb982f32fcb785127fafc938b41776b1a5a1ee07c81fb7e0f109c6913b58f8a7846dab1c4414d3fb6b1a01b855a639ec0327bfbd4917a2facfda7997ca114908bd951481b78a8385f52d17d46d295f0289305049cf3f5027ad9395a1070b)
(k 8 14 0x591ac812d10229070076f158b022bb8d590f718e6f150160700ede9fe9f21493c45f777d0554f300f5524075684dbc549e56842ce3a24b5b709c1de575c3e21a1ae132f595a147c8662fc4e8bd70982f38b138f88687d80a0b0387d590987d071f12100759d7098e6071f10d1f74901cb7271540bc7795a12f5078b6f0bc226356484458ce7234674e45b18624e088bc31a9da5171a0e29d7408b1a9cb5157f53a664234ca076a2d317375))
(br 167
(k 7 11 0x3187ede0e6631c5806b182a120e4e01d8c6631c58123e859382a034378a848381f2df15ae920ac63541c06c541c243e8385938fcca8b507092118902b234ed20f20ede1231232c7160399c6831beaa89b0509112c60ae080afb161d7046f0a2c615499b3323)
(br 159
(k 7 12 0x3a8a98c029987a81ae251a1ea2fd2d1acf64e5fd3f78157b0545a63891a69eec2710454169ec9d3c2700b0509158905a423d93826dc447d054155b02aaac64e06998be26cccca363f096f)
(br 171
(k 8 13 0xfc0f7318aa7887e028a4bb0661e22b1b3eaf21fdf80494817f848ac0a78c98de1fa0865768b11a4980faf02122a4586222ba998a22de3829452da983c427142753849eea788ab3a493e0496415ad0d60e27889e12b64e31c58de28856b40fbb1c58161bc256c9cbc42ca2c2c1545958102b2a3584e2a12520d6b6ca332ca2c8c7c0716d942d5dac8d612a0e160f8de5a275b150077b138a948152d8d092b045952901a9f6418d69)
(k 7 12 0xde2f62a17526121ea0d85207b56c0b684bb82d092b156f0012300e42810d1b0cc1a07dc358c4f98c9d1660b9ad846ea006fdc2ad0dbb210a2801210683c0848a8a72b08c16e384e2a8a480915288152884cb816231b11)))))
(br 155
(k 7 12 0x3cb4c58176902a129e0b84544acdd0a2d26e88c580180b0fbf2705c095d1fd01ecbbbce288121e5a938175d1fd005930924c1ecbbb2a56260ec0b1b5f14088a036762f1f50708ba8daba24c47020454476ea1dae87807ee3d3c6c0915144da00c1c121ea11211c6ba510f1744fb0f64effaa38a560aa3f20ff0f8b1f)
(k 8 13 0x1605a35644abe91218a3435ba468b58d11d30f6905a16224d2ca138b425742cd38125a0a07e83c0487e94f2a3fa7d1ec5a024b6348477bd92a6223e042c9c1d4451144be64968080f4e808a31b6e0a23fb162608814660887f78125bba91623c843fa9e68d1304c27111724f1efe3a8122669051d4117f348690483968784211fd622217f552b2f00b5442d3db4908280487f8587888550981e42fe0fad23e93cb43caa231a012e65dac8784255078aa0987e9975a4b13e881131fd0b4841308ae8a78d0f42c3c7f55512b25)))
(br 115
(br 157
(k 7 10 0x7848238516dd84296a184e0266e146de48b08a880983b38f20892b4a2c2501c3c262403c284c4daa86f15109041de41187a898204968288448e6c2d0b55256307451250544286bbb380784868124a5a26c0479e302504099f1b42585691ca122f88938d80b0f0be5165106f092f94107131f)
(br 97
(br 167
(k 7 11 0x390846b62f81c2453ca90ab6090526c06430c716850d02a6307330d4028380c3c248693666048a6c66a2ace4d8660566a0e133e1ab488507271be101b6f093189b09d719e6f0916edec63e216ea4330d46c27bcb101f9e1227752d22c4e0f03eec62573cdd445f2144e362233ccc0799d68e1638b8919)
(br 177
(br 151
(k 7 10 0xc4a8188d9c6d17b828b40140e9ea1211a069f6c7a71b05a055b00a6602848380e0380eceee11968c74aafd82be94207b80b2abf6046ceee01d3dc153d7042705b05091180d3d46c54038f980e65051b4195d00e36050775f7956765030f)
(k 7 14 0x6c89c014cc1f042781150ad440d555a46c13bb8b41a886b44efa19eb4953a98df40500e31b3bb8670705024c65b5a1693c08a84597b9aa88d23617e42b27e3a04827a11bc46819cc0ec61ce846507097f93f500b7e3b8ca120e18cd41945b7d09761b09d1637195d1cc019abb86c5f8482ebca8279503ee8d730181d8c0701d94247c446818e96507750f))
(k 7 10 0x730f2303197bafe97c74631cc2907c70f0507526114c6ea2f4141c01a7888e443d9c352b64ca201d740396c9c283211968bfa22e7845639501f1c143ccc051b76cbf032fc8a0718d8e0a6a019386ad21a8b22c9180c9c3c0281c274681df86f352080c4402819360e2ead8a8bd9b04eca5d5b4f851b)))
(br 92
(br 167
(k 8 11 0x754414350dd44ffc06c4846a23225c6d4e111f83e607c142466a20cdc6a21e64a39c922a02517360366c940d62d9c122ac881c4f088b0522c3dc6ba70420e2c62c3f30e04241a83914cc14378496c48b106435b1810500a3e03c5360b023a1181acd8281ee0f0212037a305073351cf0892789f9c9adc2d709c23e20262423ca128ae8804f2c482d6f157906f535330cc4cb7195153)
(br 177
(br 190
(k 7 11 0x19e0d4bcd1b6a5ab3c4e03f26acf5fb2f316b6e449a88b3387b99efa923ee13d53f74214cbd45abf6deff2015051f0cc88513ff05466dc130d4224d4173c8903bf0a20653d7779500a131504df4108e9f81f33e8ea6c0f710a1ee82cabf606e1465135b384e116a7f88db73787b8028789fa8a848f881e20ebe94c51370b6ec053575)
(br 179
(k 5 7 0xfa4a1f4fd49b1f14f31cc06ca3e80f11f30b552c4e60666aa336288a2be2670305)
(br 58
(k 7 10 0x16e045435511d43c11712061ee5dd380f770d5443cd9403d26dc4963d682573c504135230629e64b1a5a05d857d3151aca06aa05614638f9b145b8bbf0fae5ed09b857d21576dc358b1f105)
(k 7 12 0x4d81e16e1ea29242304aa650f0307c2a939282b0a08b5b134909b8115858f5970fc1992a88bb2519c0c733f1d272a3706d4035516c4826018789546840f1dc3ac6a2ed704235f40d54752d19f164494e51ad18a6ba25e622d44e789e526c775bc705bf1cc2aae819160f73b9f809019644c67348fc697d250317d730187c485e74e0d4bcc2d53dc14262de5511f10fb))))
(k 8 12 0x9946818031b5b26c065b0f72a4e101a6cb69fe0440c0d88ade1936032d87b87983f770880f1b1120617fa84844c3dce105eadec707c4eb6aa6116d504541c4fb795a5db7a7f8128dada6f0c511467c0387da87b89f2feb7b1c54b419288b6450b7b61e6116ddfde540cd4b9e7dc9935a6c5d0966c2c8b8628a6428c5a284508a897985bc51468f1c3f289ce29946d447943dc01f381fa8788381eab76a0491ac0b84c3114fd43d626d445db950355b9fdc71505)))
(k 8 13 0x214190c44c4c8a8fc8b5105952ff214378fc87b8de02b36aa0a8393cad080a82ba21b0a33cde2c3ff0c8ab2a4eb601cdc5a0699f93ff95a700a4f3716d88428389b84322d2775394ad0510537950b451374fcf005071620b864f3701c9e0381eaed17dad80f7077f927828a8a21a29f19f51ef2dc7116410f1f8223f602d7f9c32cb8bc261100e2609908ca4a7f3ede2f85b1446ccebf22d0be229fe9f2738a85fd510a236134f54f2709))))
(k 6 10 0x8866030a2fb71461242858ce83ca8bf25f2728f14bc3b025d41b8503c01878ca14bc047c28f283e25857f))))
(br 115
(br 122
(k 7 11 0x65b53706f6a4f2900533210486674a780494bd852d90880828120f81431e9332d37044820fd6a026e67ad4b40486762291b2f43c6b3f6f5f39005235b014312db1730cc04a0d689e0119f1d1b5f6f0412f30a43adfd8e4bcccc129e2a0bb1d2f0a23a039e098df69e0dafb78b62f18afc7b9706267b23081aa23b6a6e2ec023a055d4e6288ed682f0f8ba703)
(br 112
(k 8 12 0x11999b817958e8421b8a5a2564733070d6420902a5a2d69c7499824b6a414998242199a08d68e9e0e06819f49d3c2198f969da2505b10140f512de96c24dce407968420a16aec836a1bb6c1f079683a6d8fcf85b6a121dd7f441084769c6f32d082262537690b0c20e0500b4f6a0a8dc6fb06a536bb61209f4170a78a81e60a41c0a7ee0553e032a03a52036bb62d45e6534e0043613071ac95310537330a4ee5fd07ee414f15104e71da70260e0a4bf4019505376903)
(br 117
(k 7 10 0x8e9c3325062748fea4a1feea090f0273a8785b814e8983b0812049367504a783133a907004d6be7203de9c0f0364b3e524aa08759d01e8f70dba96c9cc40c3e9385e0ea90520a075b136c314a48290f0521eba9b41090b)
(br 127
(k 7 11 0x198688c232939836009987e0c998697a1e0e048323a9983fbd09070bfc45828fd6c0c4cc05d416de80ab6126e0053d4208b5aca19da91d6d614c327f7a12be720c84a0a03c76a42f5b03fc3a0e82882c314878485866690ab199da12d8014903301b54e98905d4c12f43d56008023a411b0903)
(k 8 12 0x8b3f22c341c0ec89161a064884e62a92d8580d289a8cf055b01ace0dd45ac135b037225e060e83b360a20e3a144766c520a1443fd86290f0b092a4230d4cce4033285f3901c589803b08c22726c3dc0e8461751d0542f8a9cc28a97d1161a08684741c1fbb845495468bfcc43a060dd52621d0b2f0841b01c54148741c155f350156c038a8fc537a720d866260544c4d8d8e8fe837221b63c40de3c636fc098ade8691b2f21030a49b0882bbf511d0b0901)))))
(br 127
(br 110
(k 8 13 0x1f0480266048e2667d8903e86005ac71bd09110747d23074cc3c17f8da0a10de8080cde99821011ec2105bf27e94867d2d6b33f39014bfa0050d040d0121a8382003460090cf8d6531acdc690e904a39f011106f075c67d7fc356728c1e6690e81e6820e83ade51b8cf80a78d83a21a08e43c0c0480f13d04a78d81b60848933d26c07f97c8521f326c1090505f11b3d431101d7711d3cf40f11c4711fd109484878580fd8eb280ebea846a0ef56f41b4333392a42c27e9386752139bc34c023a6753420863a663f0330f11d2f750761)
(br 155
(k 7 11 0xe914833018329cf4291224a258684814828b4dc06a78373114829e9185a1755871bd014c46ccce40b99872011b036461d0dc140666e622905390815e8dd38490b99d580e884637882d6420d80829c1033373114829ca9805e30dd041ab3aac5c119981e615cd43f92fbbccf83f979bd1b014f03)
(k 8 11 0x8c310bd1c7609e627a48a58246c2c01ded3137148d81876698a6f2360764482322483d31d302d051c0703a9609c3c4242cb43c3585fa31012912cf40105cc4dc47062721d17612f45e98bd922d6086ac210e8d808181881862720a1f89662258ffac64031780183a5805014f311d046c205d5602061aa5c034b558c83953074646d0f440027e15a59c84b3a9bb0d883ebd885c43a3112c6ea961072d33)))
(br 119
(br 105
(k 7 10 0xd1013b3052760ddf90e786f831b958080143c44c25fc29d3c04049c81216052433e064e00c1a384903002060540c0183ad730a441a48540c240060a1fa21b959ba5081703bf21013357)
(br 95
(k 7 13 0x1210e61241a5828834ba300b05a70149c055b1fc01477503c40f1c100f0c24475c8039981d380703834b003011306e97bb04242c2fd7e7a45210e086c0c142fc0c068e7dc4033f8012741a389d0149e4eea9ea3f84e8f2a2e8210182808bd6ea7c16c40420a6e72364140e0666966213da20fdc069e2e2b4b009a303012060a2b0115)
(k 7 11 0x2145c0b267b00c652c39033ba06ae0172142888ad5c2b8b833014261272198ae09b302e664206029e07203331d8080907938ca09012f00e71330d60a1206a0bba005bfdd017513c0212069620dcc6b4f86bdd2cc052405150357d1a3)))
(k 7 11 0x911a6b0733046a487e989f715d6902c7b9f0f73e621ea4803312301e2171aa200b49b70f348c2be00a044c4921fa6d2565e0e4090b0f22c89235ecac7b0de827b5d0fcf61ea49043c45441741e1622be0787a5f391ec5623574440c3f891211112df414710f0b692502087b4b98389053dac1135af8125f2d3985))))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (129, false), (130, false), (131, false), (147, false), (148, true), (149, true), (150, false), (142, false), (144, false), (132, false), (141, false), (153, false), (135, false), (126, false), (156, true), (123, false), (114, true), (137, false), (139, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x1030000100040000000000000000000000000000, 0x2496a9e48000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.result

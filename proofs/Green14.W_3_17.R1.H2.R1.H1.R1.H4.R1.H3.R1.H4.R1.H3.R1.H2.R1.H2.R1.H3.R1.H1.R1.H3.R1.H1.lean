import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 107079 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => forceBlue17 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => forceBlue17_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def choices : Nat := 0x412290204c4c141e07850441781c242615808602d0602082150584435fc110dc0032f87b8ade0210e099f61f0ebe5dcfd78bfc4af317be834f51409df8e7160a852e8123bde4331a8e1d43f480c062df7a0b5ece01a0b878eb728f8ec326ea346ced1e939cce311b1890371d3a5d88f431e4a0457232c92bf708ec8c572011d12dc22129a4432c13dbc4d67b21b6cd6d3650ee21cb54d0556b28178d16c184a6d35ab4082622b16c846567150d85a33a74ba5962278c0823bb1daecc3f131a8514da51687f5f2e9506b5ba8cbe64603057aaf6520cbc5c5930d6c6d372b496bb382ad4c933d1f13e7864a69428152aa8a471582e4ccb8612cce4a258b14ea63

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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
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
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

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
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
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

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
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

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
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
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 6) 279 (0xc0002100008000000000000000000000000000, 0x101206001020000000000000000000000000000000) :=
  (br 179
(br 113
(br 175
(br 147
(k 7 11 0x36eb85eeb907d6ac0543b682a052bc9d1c0513da80a2731af41f5006640b5dc8b6976439b6bc79b547c11b05b0a1684b383623a1c7f3ba03f3720f391bb1235602646e4b415de80c0f3bf11c3e4056443858b40f90196a63bd013f3)
(k 7 13 0x2b09c560aad16459491568a3629d17642103f898da6b1b1f5ab270509eb42415df9b2426a8d75a35ec8b2489ac4cb32b902d637577b1ae30b6361be36439f9ad90aec5a2ab2455306c42a88cbc514a708d5c2f737c8fe416f754a727ad40dab93c8c2b9ad54272c040c118080191ab8d71b7a3046c7e6a7166ecd52d2761))
(br 186
(br 185
(k 7 11 0x3fc8b5076b02562b35a9380e5d11c24090fc5a0f6a7ee0d60eba0df6d95c8d83dad4812b5012f7061ffb5c0392c392695b53f01b97b56b2d46a1f89322125a9e078b50704b58919702584b604128db658aad19c092504c936a0e0b4248724da98c784f15eb127cd58d4d30e63da83810894ffdae2db300e022db50933)
(br 205
(k 7 11 0x110706b1302543b9493483918358197d0c3485a876633aa5ac1d7431218c2032ed0c26478b5241707ef72bf61ad3cda3f2360f6a0e7520d9266449cd0771998599f165741b422b23fe079a6481cd03ce453d43f1f9010076a4988906030dd99283fc7fd1144e3ea0dcc83fc6f819023649912d09)
(br 195
(k 7 12 0x3d7047f26ae289e2e142be996569a7544ee587d53d418be926d3727ee2cc4ffe1473e8e1471a43d4463c4249c1b4ad0c3a7085aae03d565c22d110ac5ada134e03a225607d40c1117b51b47093a399c6d35a782b13d383f2701806562dc1110903c2773348d606660a314c5d909eb42462ae754bd0b71734431f50323)
(br 215
(k 7 10 0xbd23063627a09f3b9661012fa1bf406131e23ea4e2f48c313d0742b09a716a334f04467622443ea228136be838fc801e5848b513c225f2408469c249c3107ee639612b09e8561b5f436be97c8487d3f7334da5f2279f6f6d427efaa44f99669983ad87ff62863627a1fb89f8a23d71427d7a8fa866b53f7a90da121b526d5f41c350ac1f53505faffeb1cb09a7a3)
(br 95
(k 8 11 0x4c1384ecab417c9589c7a622f69c024b72c33bd15828b55f92d5749c0c04a78025492812249597c97b859132c59a158cea526ac87431520a2710e36496f712406bef6a0e04f2b05364d96fb36b49c241693b082b05311744a0acbe4bdc35898662b244b526ac25430ba562d19ef48f1271ac5afa3b9aea6d41dff403066063104f139a7a04be54e124e09d7421018b54f270909c06660a2049c56408be4bdd56128da5a8619a9e2f63f6a47dd026db5073f9)
(k 7 11 0x2f4420a364875a04b084f5d17efc212d24e0ce0a1990ebb521fbbea7c83582a7c8bb5235bea78670919d88365f709c566b8709c566b49b5070d37a11c24331f426cc348e65f21200cbe5753c9c338da9e125d1a4cc14cd5e842bb16d585a86244b5a4168484eba43b34cca92b2f9073f9b9))))))
(br 120
(br 117
(k 6 8 0x2d973aa355bab276b75aa924a2042b2baccf93a36fe47ae6ec32c3e554311ae484f86c3e4052aea8ffa29ae1b5b01)
(br 137
(k 0 0 0x0)
(br 147
(k 6 10 0xb51b23c3f33f166aa6d13d8c4f4783c3ff6a36025a9067e620c25b487025b46c2c04c183f5953bc79b2932561cfc931561c6c941f9a48124f24d1c1d871b2b)
(k 8 13 0x7f058361506d14041f987874772535c2c198e96a19b1a78661e24ceea91ff2d50e7fa4393d6b7e4a369201cad068f23d3a07e51404151589c1547e40514bc4351c5144e054d40f938a284a4e5e202d144e5f3b249964da0a1282c63598ceb31f53fd24cb2b336df96a6ddf1b7341c6c18a1f28a0a9ac7a83f00416668a5f2154fdd1e00a55ec1c6ba293d5725b27ad0902c059e8cc5fce95a48ed418db1e16498d6ec9d2b1b8d))))
(br 197
(br 195
(br 159
(k 6 9 0x1a73714030ccda0fab58d81e6d50c4073b8a19b4a78091701f5591313a3ea078224c7d5a444409037e0309a7)
(k 7 11 0x476d024448d0483a09d32d044da36c18da360d9687881b50259c1d0488b58b58d3499860b5a791c591105a9e116303ba78db58027e0496da87e6358da340e1c42da4ccfdc111b4d4408b53c22c6368dae1471acda9e17e53a16879e083eb4e221270b5c07049fda80b168485ad2664e1644935808225a123851c3f316a78d222c6364845abb3541e6d901b5176d62d3303))
(br 185
(k 7 11 0xbd691ad78be211be41c07bdb50c45fa5a8cef43335aecaf5a8b5b913e675bf4b4044673f29f235a78d633b501072f708707daaf8ab092ec360dd59a4ccbb168ccd76a0e7ee1744552a71ad0e35a1f3ec2ec3c7ea7827b5eb862093fb527)
(br 205
(k 7 11 0x11bbf9d17e7ef563489f6062fdd513b7e6aaf89d63fd97136438af9fb831713d027c8808798b566e5ce81a7a85f71044096d17e346617dc6fde7c413d46e64bf9d6a82d19af85a4c8d83b89fb8b5073d1f9012632f901207960d33e25f226765c442be27c7642d0b5bccbb10cf88fc83cc349fbafb83dc8121683cd76a33356fdc38af9b25ca3e6ad3a0e7ee0b41cf403dc8bb35d503a3)
(br 95
(br 235
(k 6 10 0x42360d9f81204a4984b45a83998871b2d4b54f1f75ca04664e2fc8840217b9681836039fb8124930968094f0b6d5ac2d3306b4f095a8cc9c791681d7e816c0842da12330023603b52fb)
(k 7 12 0x36404092d03cb0be4e2be09ec61e33bd0f4b5030fcca9590101b48d782524cd54b08d92f147c81968399a31825fc1fe4e4ffa3487310bdc3f2922fc81e73fe26032b05d130b4c5c409959082b8dbd174862784938920dca892421f984d5a049ac6dfc13dac12923582584b41c0d965fc07fc6cbdc04b90fcf6484a303fe365eed92d037fd))
(k 7 10 0xb518c13858accda4bd0d6124389ed76a0efa10f6a0e2d61c9d7403998665ee198240c310cd6a0e7ace2f41c330300e6618c335d8727b10d612359985ac61acbdc16839fb8365d27afd4f3f9b9)))))
(br 65
(br 219
(k 7 12 0xbd2c4f4095501c438381206aa06c0c2b01aa8aa15da83dfead80e2d80dd6d7a1fb40303ec85fabd03ceaa835432b8422fd0845a06134ef605fa134e1ed8c57a8ac7ef1ea2fd0184aa8569a4fdd8c7f168487ef6a0e8a044d4075d0c418646e4919d07b50d25cb083b8c251698b1803d501ee416ac85fb073a8f09c9)
(br 241
(k 6 11 0x22b658aad30a182a2f97e7145d91142a2285767155a610911456114fdcf62b550d455a5c602d097b15aa825351ec162d09150570fecfab45faf6c93d31)
(br 185
(k 6 8 0x31038226a1690e6b0a1dc696b075d02535310fc176b07b52f5c61680b1b6b02c4a920e666f9025a8dca85f0392a491e6b0fcd63f2b2108d611072d09)
(br 205
(k 6 9 0x353486a86e304a2d6331087435d1155e8fd3643f7b91f9631840b12a4998c2030d82e2549b507006315517e92a2123c2c1b2d0709)
(br 195
(k 6 10 0x15b4b8c2d031f5027169c030c45903bb0cc6b199fb866f68f0b1a4065a01932d256aa2ab141b5ec7d47b5509e337b47e2d7a8068f8f10fcc5a1b42c5a123ebb6d41b333f707)
(k 7 9 0xcad7aaa5e90f621293c9f2aa0e1897b4e018092d1598aa8b5bd10ec4435ad48563d55070074e0244a2b3155152861696624b7b92aa83bfead835189e857bd00cac6b4e05a12128b58cc44eb48c4ed032b0c6d2e318deaa83f7111be57a9e0447f4af522d53c614ec09565aceb680f98face8ef5a22fa1663e5b26c8b3573fe56f697aed9d55077b))))))
(br 219
(br 54
(k 8 11 0x41e6d90c231016a97a07ad1f90368f0f90043f21e600d1ae31ffd5c90568d1d0021f2d914e03010f315a031ffd509450551d2e818062ed6a18c45d06ed41c670885d1127022074e17bb6554256c5d349842709da41faafcb640c2361431880c64564363a3d8d10ed62f72a8255d0eb481133cb84a6708d78465d874310c3612a4da8380e2cc6945470d28a224e006ad5f96cbfe856ac9a57e5b28aaa27cc5b261c909b9)
(br 85
(k 6 11 0x3d1f911592be26482d12e4af885ab73fe169642f507c928ff846ac89ab46eac87f24a066e81d59419fab4afc87a2d0940d84318d863836916a4e5abfe86383c925d91a42b938187f2c9075d)
(k 7 11 0x7c82a808dbaf64010f30055a006443cdaa3f206e64d70da3c3e400e44043f21e6021826457dc1f2063ffab9211802c618eb51e1f207e36029956ec8e301808798d28d012063ffaa8a0dab409611b2362eab8aa12063653c22089e812aa6201e65a43928447dcda0dc096a5a9f99749925d9075b)))
(br 162
(k 6 9 0x1f213ea8e2d5c903e4e234ab755140ff97e43e43d8097e43cc3fd94f517c5fa2fe48560098bd85f9ad365c6ad01451f901f35a6101f2217f93d89f656c13d68d3b215a4ebf2c93102d592761b9)
(k 7 14 0xaa111535092223a6230966599af4cfd407bc87f58a17f97c88e03b22b23f32f936715bec352cc7f5bc4b535afda483a07da80f3323d98c962b7d8d9d70cc7f74c5ae48cc0b675fb6b1b8d0c246ad862617b3d15f36771d2eab88d350e8621ac6e4856271a83a8a079b6435abc94f50ac5aafe49147e418984f56c468e8c2313db943))))))))
(br 95
(br 97
(br 160
(k 6 10 0x360e3f2038b827430364e121d82e360e47b8760a068201f1091b0f0da26024fccec36d6013be1b13330bec17e7031ba5ea0df39f90804938d85f073d0b293093f04f1eeb90325)
(k 8 13 0x13e3dd1a0d7ba954914c28a92963084572f4055c939cae8822163468422343c72271b084fc27208840ebc5e407cdc807055cbf8c6332e46d35f380b5e21242aa228bec1bb582e391b4cc277c07048d86637030a30a63037423f31ac0626660793f754703626a13307742da249f984908375d198060285dae76128201c06c18f75c81e97c83af92a07527773b0186d243f9309253f10065c8dbf8c62c91c2235b6849082f503284ec36d09646d04110ff43))
(br 129
(br 117
(k 7 11 0xccdf172f5234bfa0b91af31ee3196a77529227c1be75f94edc83317ded41c04b128e9c08a1ad41c08bc96a2fba3dcfc4ec1f98b4fc486b5c73f9383f32cafbaa8485616848cc1db64fcc092d2f90accd13c7d48ec651ae42d3f1097904f17c9f9a7d8873f30fcd7df64e221cb2bf372aa0b58c591684a189f6715191f21246d3ecec1b1f9a8cbefb24e9645f91bb9b505)
(br 102
(k 7 11 0x48a2518be49951e284ec8561d3184e2fc959fec54a64af64990fabfb84828d61ad5e0ac61ce7e651acef8b26d1b0b2fe632f3854b42411c16acaa667200bb27e6079ae7740f310d6b478a016e41b77c268d641c058d)
(k 7 12 0x518be4a3c5d909c99552cc4e2a723a96a3f37939c37b9fdab59b43b0a968eab936ac828b2b313c66d628ea49e55b536838da2f53880b731a0b85a2f928f1764518a89ccb553907e67232ce44e3628c72df2cb139d81e45f856a7e656329d43fd1b4896828da0b9587e6278db18115909f56553f306d225a1216922d76a0e144fcd72718d49)))
(br 81
(br 112
(k 7 12 0xc40f462fbff807a92fb283fe3f9daac179cbb0b68c3b518beeaffe0389107a91760ebeca02ec7cf3c886cb43b7f06eec152572154c40363f23ea6206f9c1f73b7fb051d42fb9b0980f2fb3f303f2ed753283f20a36a10701)
(br 117
(k 5 9 0x11f29d19a34ed750a57f4169d85dc7cac8b14fb1beda913afebb0bd48f94ea4968283fe9db9)
(br 102
(k 7 12 0x1c8c554077ff06e841b4f7143927002df1f548a64368d86f30159a907650623ea5d1f9ae4872e51a5a6d1b11a5a1f9958056463158092ba361aa88d590e73b12a3f2023ee6d1b1b48e115b47d6771407f8d85a3f35a85a9e3ee01fe3eeb2220b424cd724e0da74ab2a9be91b5dd0045484abcb4bdc01590705)
(br 92
(k 7 10 0x9c27390e45d2b0ad5427ad57c8b8a0da6c3e24e0a3681b05b1139723f882b097fd05553100b1616e2ac6343b097b5729d37c259b03ee022d12cfac81f79d00afe03cbec042f717d928ae632d753f3132c676d181e7551bff866b92ecb52d6d39cbb8fda9650fefe61e8ff9485a47e8be4bdc54abcb50c873e812ceaa578029e09b5051b07)
(k 6 11 0x273906d3b7fb4ff8666dc50fe27fd2b550f2b55d270512a4a2e969ce359b63f43f2027f07036f3dd8da5a0a279b4028fcbb554049fb93100a5abb8d)))))
(br 73
(k 8 11 0x2ec070100209912d059169c8475913cb4149c413f8d66d2c8085ea4cc1a44b41c049683d03c08125eda8a8098829078d1b031050153d4be41f21c863390546de97a2a0c4a1289c8482db90b2fe2d0907f82938097f5d812cb0259404bf982968af7f32ac144ca45fcd9542020e26004541982a340107901575d198ade97237c24b41fe4e03fd6b6d0ff5be125a015423d90e3f6a4335ab745ee7fadf010761)
(br 65
(br 177
(br 160
(k 6 9 0x7eaf9103656611bbb84f1b3084c0bb69b89954b29372292d6105ac130fcc6c028fc89524b40289e6b551b04aaa05492b0917e5b22fc88276fa4dde8831f22fea3dc2da9ed03)
(k 8 12 0x37ce02655b4dd4a8ed24bb4adc8591310409246a4b52441169b8591305a7fadf48a48662d379f9ab13c1704ef8dc1bb68a4251dd229e9218c2efa04d982d094f3f10ef1ef56bfa148564107f495241b2083641ed3083fa4fd93f104995ed124ecbdc13024dc12d7a8c67ee935752f60e86e8163198c63301424b4fe1ad667e6561661236031527fa992a6452495542d13cac3a54b182d2c97a977725d8b44a92ba2095e7f10fad611052d0943))
(k 6 11 0x726e0cef5845aaf8482d855a81f20de2cb424c41cb662c15c583e52439131fcbd2d370125a5e958098b07cdc98804e5809ed2ba900dbfafc8ed3ec2d8f91fc2f52dd905364255f9b90355))
(br 177
(br 41
(k 7 12 0x24fb0ec3b5f7b501fc4046d0c27d8ddaf683757160ecddb20becec00b2817646e641ff166a49dcd0becdc3e46c8d93e1b1ff037360f9592541b015dbb81ba900c363fe0d9feeedc972131f98be6d048d81e5f63743776125732e87199683b4d8d80829ba2a52494dd2d124ddb9bb0edba0fca3f46c059401a12f7)
(br 61
(k 7 12 0x4fa365d132027e62517dc0d8085f373620bec6c07fc046dd6672c3681bbb12a4d4892be3e99cba5492dc8ba4a9d4fcc990541ff998fd1b01655085abe99cb95dbb19c7e65d2d1747e636664995fb21cd71fa36020a06cdc0d808181ff1b4941)
(k 7 11 0x12207c9f9a48826e559049bb91b17dd621d828186e0542d058b2ae646c558ddc8ab0ff8da08da31d49542516906d41b20d5d7aa7e92abb02a360f906c0c1bb90100d05dcab5a8417b55d8882ab0c37241b51515716176d557724105dd)))
(k 6 11 0x2ac5af89c242d46c8b162722db26e0a0def41e55636b92084939c85a84c58bb7a07f8bb724ec28d02f6a06c044a3a01b7b8b010ae791ec5feff2458b2d0931)))))))
(br 137
(k 0 0 0x0)
(br 107
(br 185
(br 177
(br 90
(k 5 9 0x4ab21063e6b293115a83ab5871fd7601b3014af27ad42d7602552ca05016b)
(k 8 14 0xb402ab348fa2702da8b33f82c243f7705ea7e03f937ce6bab98ed758733010b527b2a8405ad3cc1fd0f63fa220feb5833691ac38660ca67522702b584e0511016670f5e015ad3c00b497427bd848d6cc34f1c33a9cd07eea54b2a78022d35be86b850b4d78e0a5d93da8fa81235bff808b7d80825d46b05014097b0041356350125a1ec7e405a6bc1cc1444771ac380a2784b5a7c87b09b30f))
(br 201
(k 7 11 0x311c8baae17aa0434dcba88e3aa0c4467425aa9d945953a8848bab50b69c14408ecc1b9090b509b9750d2721a56b3f617a9d84d08ae5a87e9e60d884b28538895cf2b509510b4111fd087915d39024875d4f0269c5deb8fed416bfc0916b72ea07f9a4b51984d089e312b96a2d096503fcb50951067825d0bb0e6b4f539762db5058fd)
(br 213
(k 5 10 0x15c6a13c146a51851ac1e43c5a027735abae8ae461949e3582b48056b3933)
(k 8 11 0x1ac7405b720fc80c5bfc9660f1f9be3701eb4f7e5b1ea12014cd225a8143c51a782d426a43e3d6fc2d424cc795a8787c805330cc121997be086b091accda419b4d9851b48486b69334f1a51a254fc666b1684dac5af837dd189eca121788286227a9c24310fc6653968482db55382c7adf864aa43c243e4a709e366b00bd612d1968a9056299b485abd80988a927a0c3c7e5999822b328c3c11a72d098b35))))
(br 177
(br 85
(k 8 14 0xb4770b16e0a34adcdb7d5ebf88d3921dc12ea3eb268c2f73b82a785d053e8fe6bc004153e4053f91940b0082d58ba094302da5bcc398c687b705024fa35debf89ba77c9598eadd0020a5ee9e7e21e03c066f8bddbedd41f92b28199fc808d6330b05170d6b50b024d65a05a9f7a34938ce35808ce5a0a35803be371fc9b01917d7f11f47daf1b53c7d19ebc2c632d3f98537402033b8677f1ae0454b2815763f437f7404061e65a8056f32f793bb)
(br 75
(k 7 12 0xa9254916a7b1f531808d81601df0b44f90100a1201ab2bd0c13e405f40a6a27c90c04a7c9ae485a5e814040f3ab0250cfe46d3b4bee992fe8c25ec3c28d242c0903746926d2d2b4053e8ca753f93d97b87d02a7cad564061427c9aad40b0d76a4c97b809fc80f3012fbac40097acc81625a37b17)
(k 7 12 0x238b07c9761a87879899bf02c035a2657f57e04a4da4b103d76850b8fa881c599010f37b0c61616f683585f098c5c34e5acc3534a7c87aec630482485d6f68d25989eaf0b169fc243caf5a9025a04bfc2809358597efe2ebb7ba3)))
(br 161
(k 7 10 0x12c6e5e4855883d42407cae4fe57c35bc90a358fe592e6d2067b9516b8d0173f104fb9288f9bc818a2d6af7a17cda2b46cb20f3093b2ec43048592fb7934e585893de6ed96e40e566e4596d03d41185095127)
(k 7 11 0x2402620c776170546de8697b07941964b4241fe7607f9ae07fac84a8857ad5645a899f88793a026bd6ab3be05c285d05bbb92714e6a28851af18d0a9e0a8dbd0214be4d4f5ef14bd39833bd17b11944907f9d87f22ff174fe21e0142e16e40fc240ffed7308612b50f07e6a70b855127ad))))
(br 83
(br 127
(br 185
(k 7 10 0x2c8b6fc24a30745916848333f728deebe6fc4fb1ee8e2d1435ae8b31fd359986b5d1663fa73b599dfcde8160496866820cc7f4416baff27032b5824b45f93ecfdc2f52f701b90a401a109f636833f60d65ee160da085ee592da307)
(k 7 10 0x2be5554ebd21c9c8c15b880f1f52705c8cbf1ffc904f5712703ff327155104411ff07451d415809483cc27caef465272310a9f2d20c2c4fb15967ba5fac8993f92f70107b917a0670ef6048ccfdd14871accc76a7d65421256aa05ea3d0812b2f60245f24ac8c57aa7e8c72142e7eef65ee01e36822bd3e3eeb92d5907a3))
(br 147
(k 8 11 0x28a20228c15c414a7a812a20fadc992e24e13d4140ae2d7aa25e8122b8bb9a32e4bee0a46751b92ff028090b0d4125a3b424ae8efd544c8021582b897e8a3fe0af244f8b38ebfa12dfbdd1836f3a1c74290025796be82b180f3648087e2b770facad76b720e0b8d51a1aeec6b1ca3c041ec061cd4170061d46143b9ac1c12a48a4d46b172f4d66491f7a079bd9a81c06d4458084e1e60b62e8c5909ecc490b072bf98f50101b2bc7a89ee5468b2dbf0915)
(br 112
(br 197
(k 6 9 0x3b99174b372138762edc83a7d8c31b538ba0e008b456fc0ac583915bd0b4762097b83d180e15e4a8c03809db888a15e4b0c165fdd04ed461f47f23659b921)
(k 7 12 0x53dfae4a31f9974a32edc8aa2708c8f15ac8da17a72eab86d16d38232b5909bf2f10122a2b07e6aa198ade8413b28ae49ce41084843720842a3fe02484ee84a31a104b36e0faf7461a9dcd62a0f70a76b90bb5fe2a0352104b22220b184f0f194822ad6122ed425dd1be807beb2ac876a3416d1043f30ed46825ee2087e61b652dcb73fba1591707))
(br 102
(k 8 12 0x14451091477210a8aaa27bf28d722ca84270ab2946fc24bc42116b8261d39382d1517c82d15bf0acc355710ac8461b8876b90f32709050792b848a83b712e484ac288b23f3a3551ac56f403cc14827617e121e6a228dc939c8e2210842a159dd0846a31a2d45a124fb68015081482765d8042104a4402cb720245573465ee17a836020b416e774005c41e6b92545b460a002e2008799d8226da3015a92164406e5941ff415907)
(br 92
(br 177
(k 8 12 0x13ec6c0ba304a361f30607c80aec7127d87ba9a34108216910a5162153f06bbb9208d93a284521f23651a0d7aa7e90a1702ee5863f8b0c1fbd4bdd197e04ad484208b4141f986c252353462a5ee0a84fb1b015d8216712c7bb83a0901e3650946377e9ee28c6c090def8369fbf1f51d42577022133e5fd083fb17dd185a25bf1bd30e2760ddc972bf108a809215d8b47b0a92d1d48ca5d97e63921a39159)
(k 7 11 0x2ab902ff45230d42d19a2aa88a2a055945929056849efcbc4a70a8b90968d5407ae4919587642dc8549ce42b0c371519aaa85461b89384e2b21050142a0d7737a4602ac446e203e405b9c9218d))
(k 7 9 0x1185513df97880f35c9449ce40f3108293f6c313ec1e6bf3b02ca958b28a45905b90717eaa1c918d45f97881514425ab7cea0560cb4da0f7f22640aaa048a8120bde91809752ee841c02a84ec05b9218d))))))
(br 101
(br 147
(k 6 9 0x5e85811416ec02e38a1457a1e600b8d881a85aee8cbb094d23fe5e8ce0a5ee59b9070b5bd35048090fd52d46a14716f212161a87e6bb5bb0b1873c9ae141fc5848d63fb50115)
(br 127
(br 99
(k 6 10 0x8c5511de81c08de403a18bff147e43ff9203f38ae2215c5543f70ff83a28e26582b7923b8aa873bd230367ee2b02e853f92f707b907b8b450339f10f305eeba9f623bd1b20f3c51bf4b92f52f70715)
(k 7 12 0x957108f572407b90feed5bd1041c54054d45f251deea8ff82a1c55451bd91958561fe28d54460700f46f6038bfc1a83cfc5be1acfd1e484fd1aa81e85074503c071460e09629fb9465ef222a5bb214e4628dc55431aa8562d23bd083460ef617b461a94656e2aa159182da307c90d4279a88c677a20891a32d0715ed))
(br 112
(br 99
(k 6 10 0x1c41b3bc508c425c8fcd4e5e21c4ef1764364edc44203d8aa755108762b7e0a1182b7a02a3676427210f72109d9047e65ee0fc8170ff63ee9f11f91b3bc507)
(br 75
(k 7 11 0x2fab420d6de89f591542a362d124ad5d0d85906fc052340a397f3518052b43017bfc50263424b9f141515c42c82f8afe13f46cb41476ead493f32e8da5b83612ad49c50b2fce2ad2147e32a1b68c09bf9f41070175701edf2cb09c52c42a06c2554e461b68b22e0d96a1b49218483815cfac8099f410dee15f3a49f9986091b0521)
(k 7 10 0x1241256815793903dc8c9716a95a0503dc8550cc5b8a2fc0a3f20ee26a3fe0bd62daa1462fac0ad15c56438aff155a393141e8fb40917a81bbf17a81097d9f987f69b17d8da4f582a755080921510fb05ea1b6b1a81b16c58480df385a7d421694e73e285a4b8d1804bf88c2b7e02a8dc409211ad5a095db9d9)))
(br 102
(br 177
(k 7 11 0x717687e7b20aa8c1680a3f9b29cf4202364aa09d8008296a856567002bb6502aedc97b81b3b0ecc9cba3039c5c6cedfc1607fbe7079d81fb236034206dfd766c969ae6c8e773079d8d80b29da01036666d3b41c5)
(k 8 13 0x53b2842a22a871230a23643b25e229cfc7a1b4fcd63d2f9ad0025a8108c6ada65a845f36b2ece297e5697c9625a8d48b8ae221050c96528918bf51552e42a856fc557128c8764bc42a908aa5f35a388d681199b6b428d15c443b20b75c2116a85463641bfc52b41556df86bad2f90662bb130d540eed57c3335364668b8ae20af648414245d319b212324a25ddcece5b0c2adf8aae26c90958021085ee31bcd8828332eb58a8013f355bd390467616df876a1718d))
(br 97
(br 177
(k 7 10 0xfcc837f2081b49095d42c7f21c7e60d9b59cba161da08fe1f99742c06c5ced06bd53f41f90950d85d1f688aa3d91fca3411c46d43ba858ff80f5f109423a9b46d0436c88e76d1b06ab5e702eda093f195036666d095d5242cef1420f69da21ad4841b413b59)
(k 7 11 0xe21617c47fdda14f068bb208b46cbd902fb6fc2a9d842829da7a9b2058abda413bbf2f930ced18a0a2a833c505d50fa9da2b89b20e57407b7cb2c14cb553b210903b0f050d40f45bf03d2adfb9a14be45f03d15c4cb0ec14d9a72143))
(br 92
(br 177
(k 8 12 0x9104b72410b05ebb271364ecfcc195bcc25bfd90bd5c41f7a31b07fb3b0ed746c8228f64d91d5b36e767e6364bf3799d8d8a3d91b36e767e73fa9fa5183fe8f9208a31b1f9710bf152fd147fcbf115c47e4212fcb68f647fb0717502e7e2b5d9b73f3478bf1f919417a17fb2fd4605805bcf646cef1438f685a21ad484ed64108423ffb26cdc80dbaa84ca423f990c5eade6760362a09646e764053ba32f7)
(br 157
(k 5 8 0x3b550a8d9683b1b0bbf17216a2ecbb415a18052d453b71)
(k 8 13 0x8a65908608cf2d15937eaa3db245fa7e9e5148c28fb5542a32463e485d0a8a460cc852d4510aa88a22df8a3350b5162c422bb25e217dc445d1801457102a5a43b217c8f19a29183b23f651554352d57c06f668cd98b4515bfc5064bc9184aaa565795e31e6078553e366521391b23bbf28c22ecdf88a28f64d62c5403cd45792c30e4792bb116abe3504f2dd90eccd1715c415ec8364fccacbe4d90ea7e6590dbfdb7c83f3d9cb3b2105)))
(br 157
(k 6 8 0x5f879a2ce3da11822e296df992455cb88ce2fc7e7141f6405f6aa177e1422efe0b16838b945713b)
(br 177
(k 7 10 0xda93168ea6d214b4379afceebd53f402876aa1e850e4aa2e27ac4f627b340b522a5ee0810f3388fc8080f3388fca8fb464802bf451f902c5b47b239e4c7359ba8ea812d03db4ef141f90ff87f4adc9d841bfed59)
(k 7 11 0xf645117248c39e4873bf4528aa81ff010aa158b38f684564918be498b5155422df88a519ac58845764bc40bf471671ed084ec17e8e2c00a2b89921521d908119a29183b07ee5e273d9455515f26a5aaf8d98b4515bfc51542acb618c93243d48c17fe494554ace4366fd541adf88a28f64d62c541707335c961aa8b55f0b4666a278cd1715c4d916adf2cb3b2105)))))))))
(br 119
(br 117
(br 85
(k 7 10 0x10bba0fd67477beb20de60bc99da489b1ac65855901df006ec6c1d8a242b2b79a8c00878ffef8a3d9bb910f2be22c9db643fbafd66745a8281c79570f2fe69e0be2fe2b30a0200e5e28d18d6b7a364183cc2d7eacab80256bb1ff9f)
(k 7 12 0x7115a6baa3fe1477e51828072ad1c583ffaa8a51847162f48c4faaa2bf206e849128e0f544528d6ec8239f03ff7e27a82e480e27d0a1723bf18a2e4f505459d27c0177e74179f130bfdf9d01e6520bdfcfac8299f00e365fce97ee22f422fe7405c6e85c524ec2307ff242f8b648c9ea08c3e47fd141187cb641e6a21088c0f3073b01))
(br 112
(k 7 9 0x39b9048adb900ae26fd69a8ff8048aa8e2d5abf207e546e207e613bf5a2b576e76424d067c5fcfae5646d0bd085f8cade63659b938a49d807c9c4ed24150fb1b207b9bb0fcc1c97e0a07b91bdf01)
(br 102
(k 7 11 0xe8d007a3ad10407a38f18f7071a3d902f5a3fe1ca340e7752105c40a89c251baa27e0c5f91b144171cd1efd693e05c8c2bbe4101b151db79d086da101c550a84efd1cedf92a9f08d3b0f351ea83b0f302a13473a1462e9f1b02e3fe1c8a9b2a21cd1efd680785c7fd1405e75168cdf06e7c07173b7105037b205568a2569195a2a109c414240ade9c82fc6e871465590701)
(br 97
(k 7 11 0x8505c071242454248a85cbeccc22d0845a124b79849124fc424355a838a8bf0ffc7fc1c5c5924c287f63a858da5217c47fcbf201599f1b08a92015143ec35812927e22a6e8ba140fe8d41c492c84e356d09124b208b6a1cfc186a578aab56b1142a6a0e0d839008dac8db06865a9b44e2c9b60c6d3301402a280a0e3f21700b584e073909df)
(k 8 13 0x4e23019a2aa89c279551420a7938adf978946271ec2adfa291845dfa28d4571417f954acb9288f22a4e7206dc545711388445a289c541450a7e8b3450ae2942831164f7442dcac839160133eb2d94edcc68422711817faa88a4615bf2f10e3b21148c4515bfc50213b0a939c97e21033c5457105172431a07fc6cb20377e1f33a8b1221ffc907e41b1ff457117e36594e8369d713b1b29d1b04a360dc9aec7fcb52d6ef741d8d86f33b9159b90749)))))
(br 143
(k 0 0 0x0)
(br 59
(br 92
(br 65
(k 7 11 0x7a1597d0c47992577e125e2358be45430577b2b2f8555f05c4b7e8a138a159c86a9597e4fbd15b7f96f60251e31ee16896fd140c2fee487f100e3c5140bb5e4da9be371f4171fd1f6bd6a33a7afe8c9596285ace025cc2e4b7ef60e00f546b01d680e2b0820e2b7b7169)
(br 75
(k 6 10 0x2342500838d5bf10ce51a1f8ad4860ee223c94116fc0f1e0da7d80818720732cbfc65af81cffc23fc7e25f2128d2d41d140103036e68543ad)
(k 7 14 0x1a406ca5634a36f4911a504524e00e751600dceb72c34b88d28dbd01b010fdd8ed2e206c06b41c7e4bd138e2bd22c6971071f91c4823ff9222c7102ee28bbf2f11c4fee325c5177f8a358cd1f5a128d0e6852703e43ff1e316fc0be280bd838e2478c7b85a0b92df80f91ff03e67ec040d1423c1c3e4276a8226b348376a0f5a22a345f1f911a379ef162a04e728d8b0177e01ad51)))
(br 98
(k 7 12 0x3b2883fa4736bd9b23904e5e21cd1716fd5424c95cd0d1a2d77447d196a6d3bc50046d09471339c93358b8d6da2082c24c5013701fe9f0bbd80e2a0249c0f1ee05d14a223d168c228b9ddf80fcb98662e8a5a8aafd697e0105c125fa2d1882013b03056f61597a1cf54adee8c1b1569)
(br 86
(k 7 10 0x5212c984e3959468931711e3fa47bbb691e126e2f983b2b092882b1c84d18390941130947203944f4010499825a328c7d68013b024021487904e580a7a91ee658aefe8dec090b212298f70242f7e1ed6452028a06158712bc910454030ad6403ada369)
(k 7 12 0x7621d195aa20e42406690f500286219fc946cb208a5ec071e4d6128a1ca346b09518508a5f1381c244584804dc265e841092703d6882d22a01e636029d23406378b03fd9675148761b4128d6b980e68e7402260557c026e03bb))))
(br 127
(k 5 7 0x5a2659b95f96c8039f858b46fa7dec17c92b9d)
(k 8 13 0xbf087b26e0368b3a2fd14562aafec8488a5f1ac5f433708abe3d8490dce815af93b45bf1925606f8e15bf4502aaabfb2138a17c24875a1db2c9f0ed2471132b3901b888fe8226b0bb38dfb5e1ac24da9ebfa0fc4ec629f8cedf81fdc90ee099f730fada678517eed0c251ac4c173702f5e115922ed6936a0e038768a6c821493b1b316d504292771e31ee65af4109dbdafe8562f4edecd9094ed16fc6add87fc108b67c9f2eddafc842bbd9b903)))))))))))
(br 161
(br 107
(br 154
(k 8 11 0x1a383e0cc5f3c5405d47dec30f81d380be7a19e8172f90c3332f93cab84f3f1683e008a99b48eb931f83e5a779ea1af84f015e8022387ce78528fde1d0c689fb93d036afa5887ee5994f0e8600dae784769a19a69123dabe978867bb1f4643e808aae97664ae4672c1c092b8d3664085e6cbb913ecffd6408cfb4fe405de4e6ea2d0b2fd4605ec6e4cf3308a48f2cf2ed7c04d587d1569074f39)
(br 184
(br 99
(k 6 11 0x1a4092c55c86fa5894a0e01de80a56d8af81fbdc9f8b47a037d2f10ef077d2fae8c9079d2801da8383f20f33d7d0156a435953876d3962c9debe1f6ac0f35cb48381e6491f39)
(k 7 13 0x7a3b6477d062e81807a998ba7ee1f20d77a270f5d529cba04a45a6c46d4ea9c3b69cb10c03bb4ec0babc277ce47e1bf41f3727afa1627824650e851ea8ed25720693265260fa8a8489996c3054242c053686421acdc86519eb964438309812d00c0307dfe5f4ba1b4150927392e40a01b68398509cb7f))
(br 124
(br 204
(k 7 11 0x4313c244da792e871d07ca21233c5127d7dea87a3ea99651322c9309ce8124db5ebc08d60f848ea02162050e7f2043a652fb0ba7ee40a1f2d3d5ac3adcc9832b90bd53692061449c51cf2cc7c24538aea37a2e4f4049972d473c150e443cb515f03afa5f2887a5e2391f011b)
(k 7 10 0x13ae04c1924570121cc7822881eac330eb485c809cf7c1a4eb091b8300e88011bbb430e685070ae3a63c118c07990b72023ad233acc0083b2da89321d5c746ac19d58c02dd5cc09850a83f2b91907437d))
(k 7 12 0x1d6d4da10e860e5f0a9383bad1b43cc36c88f26d09a314636df05e64e074fb1d4da03727205d24da43124db6a17c3e44e1f793d08e173905cf4518ece6ad6a0580e27bb430630b91f3f7c5919e2765a884e73bed633f7cf467a8854ef15c3e43e7a03cfbc3e721b3732228854249c6c10ce6170e616e5641bbb03797f))))
(br 187
(br 83
(br 127
(k 7 10 0x38a8cdc1f38ae546da3e80f33b1f6e4711f010f62c9387ced04447d1f4824e0a83968011711c9c104029e2a0e208e249011f2500e16907be8c58b881ea071cc262f927613bbc48bfe992df2ef07b90bfc71731f2b)
(br 112
(k 8 13 0x502a0f56b0908e1d596d0ec5c368d9731e1b42e0bdbf3a54410b3b002092f327e96d88d66333dfc6302a73cf470b90bc8eb28d2484a30b002bb2105ef83e070e2b2a11c40484010b3b074c65afa008c6ef2e49c1dac904ef5d45050b28a011739c1da3c856451c78b43bc7d99427d80bea7d4ed042444388b882a21cc5c398be48b241514f508eda3e0d801715900a9f50900a09d9ce0b73f46c2159b92b)
(br 102
(br 85
(k 6 9 0x7f84ff2703a7d80b16b7e81fe9f6fa01579bfcf0f8220e025fa3da203afe44ac1b2c8d65e647822d74a114d62a0a2e8474f9f6521)
(k 8 14 0xf2d6924087f83b2b3e83fc244ff0824e5190b5811c9c0f3f621d10ec3cc1f03d184c788412f92c5c4562288b464207f81e6413b270513ec4f59909eada0ff0f30da494f51b47dc42f5164df4896a4821df02cfe0d90a385b22da2c82eda1ff47de0ed9da31e43cdfc32a7a8790b44674590dc7d19082e5103ccec590d8efed9da32bbf051d1590d9a31e2c89ea4fb3b4114428e797e8a9ea1f03f3febf3b0f301))
(br 157
(k 5 7 0x3e8580da7dd880efa5a0f24e07b900f7292fe27a859d13b1ac3649b921)
(br 162
(br 77
(k 7 12 0x3b270fa085a0ff7d324ac490456484211f5620e0a8b29ea769bcc42764f1e2011c907e9da8c4e420bfd1427512b0502f117fa28592716a895876437e3e80e47939586b5921b908eb2673180d9fa44bcc83592d01)
(k 7 10 0xfce65428339c4a418f01ffda4a958d651c790905641284a7ff662047fedf2b6b03fcfe2c7751c21670821f7172559079850b6d0a21ea598a8c70a5a3608402b22289f62a1f26c1beb4f54105415451582a3f161fd7e0da7dc1966e46781ec40ff16be8ef7f107da74852d2b0470f50a85d6484470b57ec19e683fc1b47ef41a349))
(k 6 9 0x12df8af73470e623de128412cb9854071c11dcd0b627d67016b2d8c28e27700b9b68df5917))))))
(br 119
(br 182
(k 7 11 0x851b67c591709123be2ccfa845c9fadd8181b7106cec079b646c0471209026da39d1320c09b6ef93a01079bf450ff68dd6817ac581f9ef71ed245421c67e655a06e66e7645ccca84ec910acfa07dbc8d809b81b49f637db169d06d5bb2712740de5ecdc815df886641b710a23eacbb93b49)
(br 193
(k 7 10 0x33888a8d0ace8bfad38804a2dfcc899450fc87c042ec71991bc10de944b73b22e6341585f28b7e1bb8cc9d84e1f03e01978c5cfa84e075b4f2076142a2ff091e45d16fc289586ead0185a5f68a1f01ed)
(br 204
(k 7 12 0x11c542e3605d153a920ec6e346ea146d224293c6f376a4cf8192205e5c6cd91dcf9b871ed008ca51d910674854f9d8983609ef88e2a179b752f7609c28362edfa08e2a171b06e340ddd9b33e6e42aec9d76cf81d788e609c28c1cf158b8855121dac811b8ba28138508e3ea2131b9a78c61946dac37172f33f1)
(br 215
(k 8 11 0x2b57c44f50fca8e740106e64dfad045c7641742b7c00ab9b67cec1ac3fbdecb210bcd5e3e2c58e02290498e1bd28b8380e0385e943e8be383a3ea3eac58d17b46fce9bebb42ec842294444a0e0dcbccaddd450ff6b7e8090d79e0483ee8fa11474f2140717b10a4cf1700db43b6c99e079d091ad5a13018dc04bcc8b2feb4add906dad092fc3336d18984a073a02afcec6b67f81beddd05cd78a1f01453f1)
(k 7 11 0x488630bc386ed77e65e66ca753f415399265e6b1470f83d0505cc6c524d1ec4116c82a020286b85090ba7e8d617c50547d1435828a4131b8b85a08b5849798d609436a788979cf837cdbb1b2009dd8c29b29d6494408ac7b5b208cea28921b979822b1453b172f93f1)))))
(br 59
(br 215
(br 195
(k 8 11 0xfb5a1658b2cb437411a292423c8f24217fe581fefa13fc4c1f458481d3fd6f81c78c7b812458fa4171490fb160bb89b85a073ea2142a3a128da220e00c8471b100df45fbc79056dc73428c65ff977e09524120302dc71a25e6da3a16b18156fd079111fa2388c79fbd145a4ac837d118cbfc118518c0ee6198fa04888e81c543ec250741f51707cc2e0e7e20b8fa250883c7f837018fb996088fa848410fbad433b01)
(k 8 11 0x593b011287a5a07f43b0aabdb82e2c848888e630bbc89d6d27c359798bff44244f50fc8ec072c0f313d6741f9711b2e29da3ef212140a8ec041700d8908519ba49b4632d7d1cc2e4a01924a56d21424a5170242e6d6fd05c9e568242e6d2f33f115a162d2087602d2220e1036e20bc88b6d7da704a117108efa21bc9fca3c7d0d27d2ff0a9cc4526bc16bc816fa251a437e7eb42c418f112f31f))
(br 239
(br 165
(k 6 9 0x481ea049798875987a97c9f88471311c25e40497985766aa21c94c97915e1222860cc941d218da8e5612366920b1169)
(k 8 13 0x32c1b17d245a39b585fe43d883d4be4fc42b1e85de44107980ee2d207f4f25638a2d7d0c17c9f89e4860e958d20e77b2c1705c24d25610d8c3a4e9eb921ac5509349581c03049241bca8b4736b249f882ef21ac4c060b84a182f12b69efa30e25638af89c5990b62d20e5882ef20bfd7c13cbfc749d0c270941c712b693f91a40e9381efec1a45cac0e0392761e7bc348e820849a4451c9c13ecc94c9110715))
(br 203
(k 7 12 0x1728f78090bf7958a24e1f05f35122fbd7c910464c9fe2605fbc0c08823c2920ec464c112d0917c8b15f78048e85caf244905abfa20885c2b16af9b815f4f78b758e8af89a8812131f2f93f1021a3ef0a856270ac4e6e2c57dde26a20db4e123ef22fcad5451f789c146e3dec92f12b69)
(br 227
(br 127
(k 5 6 0x716482befa310454e91cdc419928b4592bd11f)
(br 182
(k 7 11 0x991b23c6d1b16a4848da058b424dc0ba287c0c3c908a3962895df863054c63ca887d9160db889fb1bd15945094c979024447c043c9dc51656d0674551870a3792b02279851e71d145fbc870b82f460369f9610d8a887c4398cbcc873197f9621f31b99022517455f)
(br 193
(k 5 7 0xe91462f2c075172efc1cd172c7128d8af83889916d1090440d14327451692711f01)
(k 8 11 0x1b836e608806e6920d9261c370dc98124fd0546345c50f968cb58af824169936612335628abfa20f9442f8e8bea21fd12ff19c715fbb012562d85057922944437b145172f92950a0a8483e7a1cd7c22c6093ba248067dcd0a15470e6565f102123745170b44207d1c2e06146142a115645c249711cc6179f37af10b4220a90b62a21ccad1c1f3d06e132b094098145173f179))))
(br 195
(k 8 14 0x5c56528899a2ffb70230a17b132408a898e3a17ef18e3a08b19462e5fe3185ec4319ac822f90db8e60b5ccbfc441be682ee60be28871d1cc5cbfcac16a1c7437177d0be22630bd89f8e0842d8a88c57358b182b1284424c73717790bfc0b97f83a0edb82ef38a023897c1d0b80d8aa82e012025fe0fef7889de23c6e838af2639cc12af9873514f72ff629585fe630bfc3ea2efa3bd442d630b2410d9b816bbdf17b143)
(k 7 12 0xc902f92f23587f41fd3f1162ca6b0fea182ef3de02def1f91dd8838a17bd46169dd881b0e802da76fad20e17f8fe43cd8a8851e6d8f7af81e605ec5c546004fc4866901ce2fe2762c6fed44ac33454432ff154014334b9d783ce28a9cc12a1822d25ff66334bfc34a1c9421c395e28f23488e4811697d2f31f))))))
(br 77
(br 203
(k 7 13 0x271468236ae42d0901908ae7405f2a21f10442ff25d793dc7f85f4110ac43ea7d9040907c4cac091b90dff84eba7e2208ada4ec510f9d685278210b42656a21f2f93f100c1204f5a14216b792aafc82f911c7c1b0bc43c8297cbe69544ac0d637326e37e8ca513f11321d9)
(br 215
(k 7 11 0x2280e8207e72ca3070e76d6b24a29088a658fa8a9f64ca085feb127afec6d07f4c6928a115fdcfc4cf0fafec8a8642765883689a0c14056b23dccb054908a0afee43b227d93d43b044429eae20b28a230a33c2f9cb4f532cedacbf8f01)
(k 7 12 0x1b57286433a2097256348cb2715886e42b109073dd3c0250cd2562120f58692b855f903ee20a8228b0a22c780842168ac820fc88b46b9219d04f640707f2be69411f43e0faa2958a13f107c8a86427603ebf201fe8abf3a823653a7e22287d0c841f1727e243d92b2f1084158fa83ff240720812422a108422a2087f3d63ebf201fe1237c910ec81f01c55044ce49587e243213b5fd7f7)))
(k 8 12 0x8200cd25621b956afc8433a08b3a561f89e43743210079d411e4131ba1908acbc410e7476821f89e437432109fe71133495afebfb84110dff84241450369f88990ce843b2f617c3e820b4927e26cbd849032ed1e6e6c93a7e226f2423c8be7d2493640c439f88a2f25513275a4ac3d402ee4738fcb880851a490837213b0762637017b045113b0929fd90122a3cafe9ecec8456fee0ac0d9f88a33f137213b0512d2b0b4791f996e791b370e26b3f11321d90f599)))))
(br 163
(br 127
(k 5 5 0x3701ec451f78412715110152f15f03215ab0725)
(br 182
(k 6 10 0x44fdcd61284f05113d0162d7d1ac5af202def050722888984f3fa28f27a1563ee025a6e0f4443d25ad0670725196220a1adfd14450f89de457f7d03)
(k 7 11 0x113d790ab3311022794900968287e2b529c6b0ea2bc8253f10f5e55c5388efef21fd86ef22bc8c76a220a06598575996d8813a4d9929863fa28881b3bbe8051100c943d7d094037d7f75fd0824a2087e2d1ff7d0b406425e2324f45a5c90a1945037fb51f40082888dc11444cc6527e964325a0cb1cb13e82a22ce052749ab07)))
(br 195
(br 177
(br 154
(k 6 8 0xb32f30a419a49a606ce5984b98525f0cc33292fa487b11091524c11490cd4a3da9446fca53d8f6ab339917)
(br 184
(k 8 12 0xcc19f6c78a08d74e09c665e27f67009ed410ec04377fa51f433ed08fed0b408e7b65e21980dfed436cbc69c6d0db0612fa01ee5e2dab3671b46d7d2159c9d0c213f8fecea70fa674fb5b95c20e8b69d82120e88640324bfce8816d09f2e6ce3e8b4fe121063c062fda279629ba510ace0257dd374affe3383ea39bf8a7be86ff2487ebef5b4e02f65b99db61b44c5b99cb46692370b19c3dcfa1db53c410413b6d8fb1f4548b7f09ab)
(k 7 9 0x35e380a6d33bd98e050f6d6da67ab092164f63da8667b04ece8605e1c8319a3d9eac5590dcd0a5b621382f6a25c73872d1ccaeb517e1cda4e8600881830ec0206fe1b60c2c430a80209852d7b7d)))
(br 162
(br 83
(br 159
(k 7 11 0xbf0ce382f029f24f89eb03de03cfbc4f5bf13d4323245c2ff07aa8dfe897c8111d0a5ef113bda2fa59b1d0392a7173bc3854a2e11efe96898e1f997f87e6a5ef05d8f4f7ea25e20fe81111714a225294a22d666182a5bf4597893e40f36c89eba207981eb337e5f2267054aa7ef5105)
(k 7 11 0x4ff51a502a3a177b07427fe3a89382a53a3d4bc4762a85fe05bff7b1449fe0b92847440406e7d5defee0669ea3b7f7051df1fd200f98f590be4ec042705d14106c4f51d828199788f211057b1360a4f7e06e0f65fc105ce7f1d1105ac61d4305ada0be51f4a529388a8825a5198bd882dd12973c2d8d7d))
(br 182
(k 7 11 0x1581f2d529cac419d34c512b012f10459633d88ac2b34432fb3a129822511339f4ec5508b64672b444646d1b5f42d12aa99c4947a14474405ec3e26098a16e0895542d05c0df473670ac5a418a33e1703117f1056212818b40880ac408bf8940c088e98cb5ec2080c44da1f526152f13f96938111714e5e2a2566bed)
(br 193
(br 99
(k 6 11 0x1ec0adefb43e20bbfe28f65e21c4926b7f05af68f158565f247978f6ec8fe1adfc6bed7bad06b8fbed2143b4935bf818d62b214ff20317e3ff1e5e2044742e3e845974e6b7bd1)
(k 7 11 0x3d81eb97aa3dbe8931d2b0172f10adfbf8d12d128acfe761391e331387a822f61394e6b7b0744ff513587ae593207cdc97ec456428542e195cbfec83724c6f651a19a3c57d216818f2198b44428bc80622fe5384ea26bcb0656b1d2895df822cb0b5f419d680dfc1659474a256320bfc169d8af2e3ec8f2f15fed))
(br 204
(k 7 14 0xf50972d6b0fe066b214b4458c17fa78544f36d390a1501400cbfd0b5a1f8ad788260b5b93e3febc1febfa93ddc27c97f8541fc7d9fe14930f5c1111d0ac08e88082b2f1ed006226b7f2642b20e885a5295ec8566897cf687aa880ff3f8ae04c952928412f11f8259f408035e20604c92ff6d9102c19f372b1117)
(br 215
(k 7 10 0x169b402808b58c44088e98e9c2d008c64f952bf822294145f3c5332b6b29c5680f85f407aa95cca507af0888b8ad1914f967d15e894e0501e6335a53b3c0a5397ce88082e6b37c32015ffc052c4be63c744442ba7d90d61153b44be48fad0b637b5bf4368e62d631118e9c3e847841173171265a568095afe0145f3c5332b6b3f1)
(k 8 14 0x4135453e895ec8d11ff012f10feebf35457b3326588f5fb108f35c78d2b14ac4115ce84f52b209de887a87c42ba885a33110cca5116b0cc222efe0b8b1174925411497305c689588c98331588d983e60899994b47307a8c58fb16e7f28f10f52b6bed017d102e57b21ea1f1032dfd97f02bef5884e1eaad9f711e92ad24cd62dd12f946f695a3706626e619822e69213fe044a528fc1d2b1193057512b6d0223a632d07c4057f18bda7f2b6b3f1c1))))))
(br 157
(k 6 8 0x278d6330aa4c74673e8583a113b72c21a8d883afa5a1adec3dce8c891871adec21945b4bf1f7da0fa3a863690e22796bab21)
(br 182
(br 117
(k 7 11 0x971c117904a112f1285fd9c7d05a9ef23ca04458c2b0d602fea231c04876d0b421c05e40a0b61db744bfd760b422f67f191d176567906f8281110b2490fa8939a29d5755ec3fd32517)
(k 8 12 0x32e88e9a2a2168223f170b4774c790882e5e227fc183e054743e3ee5a21c22b200969b4fdec931b436e0888e87c4893fead449c3161ccef2d6438442f9e61c223e2acbe40a2b9e5264ff34459bf012f151182a73eb69030e11172b0fef20370e4f7905c463cd63c87c24744bcc014897f8f22a3a53a8968114381143e897faec745597c8da792f10d7820aa2288170e11172b371fdc7558c78250104a11170fc181fe0444ba2027ef605887088a86474a21f2701b7f796bad))
(br 117
(k 7 10 0x2045c3a225383a22f219c664228a9cacfc44088da8c72a95822c64396e0dcbcc2d2ff796b0f607b97fbc888e8220f5005fd453c088e85c510b891111d1442e1fd0e223b5e2f21e4020e8071cac00b545c94011e61c0c8ee39685fe175c864510b82f90f9af1017f5516e0ebc908f23cc3866fe5635819871d2d0d5750679ad34917253f157)
(k 7 12 0xac5a10444563e84457820b4bc5557c6b6d016562e0458c2e16802363af206c4f3b13dfc1d1fd82a5209d88b581da08899962110441153b18023af25a6c86b3f13b2954e02f93b0f53f1c1075e43b7bd105dfc066c16bbf510043b7117ab2b05))))))
(br 203
(br 162
(br 83
(k 7 11 0x2d03f70511ef150422a3dd389fea39e11c1d111500ff0541046c5449c6b02b243bd953e413d4bdeca572f10c13469594af7e5f209c442f9573582a89584a21094425f217ce889f6ef23c64332f1e9144b1a7cf1f)
(br 67
(k 7 9 0x14451b117c440544415b34702baa5f172527f816e09f8851d17b29ca2f20c8c528a9de68e3c609f88a2f228a9dee6484045624fa3691ac34979a382f9651a5af25541b00a2f814be744098b4be66694993f3512b)
(k 7 12 0x33c6b006692f357a395b258617c9a57c7ba70d6425f01ffa21ee3d7548221cf0228e4e2a3b4b44a28958cf688a93215e8a88111528d3217984241afd151790b4b30b928a256ab1fe2fdd203ed17e4ff3461085fcf5f84241052f999033a897caf8111d105448e6b2f30ac2a5f06cce41514f056ab67a27e215b24be15693b)))
(k 7 11 0xac2ab69e63fc168d8cf6d413f10bb3c8d8fccac5bb2145b42b17ab132424c9587d2d2082d20e8958d64ca8909d86b2d1ac845fa895d5828d6190567a556d0a30e0b46c4b3e9d094512d3b570422bd9084ec140c0ccab1db5888585f1d2d09d92678a88e0ef55a699335f251ac2bd5ebe51c6bc91469def5f2b69))
(br 219
(br 99
(br 59
(k 7 10 0x7b21c7ee2a81dec6c55039d8695f1ec733b0733037a22883a511343365a212691927ee7b164ec1cb456a18c91f91d839e812845540fba704a1155538737d071f97b0737d070bcc7a47553b03)
(br 119
(k 6 9 0x300c76f6c93655a371ec76b9033d01b1bab73d0c1b5542ff57cf091e4aa0d966c40d44c91f47d05b514592862b8142bd5c223f23b7d7b07)
(k 7 14 0x1af274434b46e4649aaa2320322cb9a48230aa3a23fe5e24faec5500f5a157540c7e456822061f21440f547fc6443239ac7a0ae4f02b5979a169c08aa8ca2cab80a220e763c8e6923c825ac11855104211850234e556b0220e553bcf101c00d6444092d850af4e550397e0ad61aca2a7108487a08a881842250240a220e923ffa2f61f1)))
(k 8 14 0x6310eae090ac2b8719b584f1b66f041987432144304979b28e8fec30214323f206fe2234824940c819a4aded1cef17887c4c3ed5f00c5e2ed0572b430258c0c818ebdd39da2fcfe8c7bd109ea1d93bdd68117f8d0ff72ef0146ded2149ea3b7f0fe9ea32f6067a086d42b10a1864a1ad47fcbc4049a727b402da809ef64a1bf8320420ba2761f42409ed0420ba2197447fad191f90d2d6911f47d0509a37b07))
(br 227
(br 99
(br 127
(k 5 9 0x5711538543444554d1151f3b5f453968973c16f6af82e01bd1ed1f5f1922e1fa72b)
(br 117
(k 6 10 0x67887c67eaa881f227d97df540f91543fab9e2f60842221ec40a56a23a92415d3c29aa0af540e3fea227d8fbde880e0db6572a2fe116fa3e15c3eaa1587e4571fa71a2fa1f9077bed)
(br 162
(k 7 12 0x2b0e2f638958d8569264808b883e4113f1af17b056920b5f456251b4323c2c9ffa491e2d371661f2159f53ec6eac1c2cc78b4c902958dc01decb4c38f15792569203825555f0324a1ed4aa2f39e64958ddf8fe05a0ef62bedd901f713f09422660f80f9e5f215daa25a13fc4b9f1e0554e13fe3d473c53b883ac896f68f84a07f63c441decc95c857c914e928505512bd1)
(br 112
(k 6 8 0xdf112dc226617c463c016c4d17d04f0fb43791b2ad760de8c89694ed921f440bd5839a2ab05051d103d89f43e93ee4bf5105432b)
(k 8 12 0x5c9c40a236f39e0f5e57c577e3fbb7645913fc6d2b1b10e3a2887d94b7440fdec7c12bd84a0b3f0963c0fe89ee783f73f478a27abf5a10c650151c16f6221f50c5ab395dec94ed4791e1450d567b2db10a58f51015ec442d7d10e64d9af98ab87ef2b132c4a202b24ac3e9e83e512b4323c0447df4c91ff3db50fdc2528c780ac9324fa3e5756047117daf0ae567d08d390a2c8bd888f16888222d7db57b4907)))))
(br 199
(k 7 11 0xd1c03171ee7869234745461ae50cf49c3f0d23a5a3d5f10214864922251b68efa7044a36d2f33f11246d1bab7b177021136992a5204daf74e1fc45762505979a187e36924b4b903b507)
(k 7 13 0xc6578f5d53f888554f7a329fc7a21c223a47152705457250324201bf8474901a0888385985ead6a0e4ff0aed53f8b864954245c554e3d00943b35a83928551fb993aa413d79cf00903928a81fe0124a4ff15619fb87c85fd13fcfdc57540cd1fda2aa34111e12795a91e2d43215f)))
(br 215
(k 8 12 0x5d5c4319c2957baa7eeaf9e0d7ab9ebd05510577e23f3c3e2bd107eb42b3455aae05370ac3e0a2337ead09ebaac9d1cf090423fe0ad3d7441fed03a7057ad348f857250d61252abdb84fc7146941f54779cf1a6f45467b382aae0503cda24296d880ccc877db9a1db1d5cac33c5d9c4f572505bda5a91f4416f6b4784168fb82ded68baa78ad570fd0b4dc1247ff443bab0c70fa9a59486562ded6d7d07)
(k 7 12 0x11e6bd1024f225ab06f7ead7f151a31e030f8aae9c2cc0a7ee8f1dd58ab2db108f49ab25070095680f3c0afe1ac5a3709ffa23cdf84e781ead44ad4c87ee21e2af40ba20380ee3f455a878bda1f15f1a434d59f81f6916a69ed0f889fb5c9fb82a593bab072d1581fed037d)))))))))
(br 173
(br 107
(br 119
(k 7 11 0xe44e350760f9494eae41c6d0760e021381e5407f8ace80380dd8076b42acdc87981e6d15080297baff546d07fe8c19a20ff910ec1b0f3010d68559085593b086b3be1b91b90fd0b1512c6e4be4150f97781f24f50723f3de778a9a821d4a885421acdc9382e0285fbca9155c838863e9755cb9391fad)
(br 99
(br 97
(k 6 10 0x1be750ed2407c83cdd5f4218fa7f881346460c5897c8bf4b11f0bd41cec1f707d9f8155d1df9e2fd03c289258988f97d888ca0fbbdd477e7854c4bf418389e493925)
(k 8 12 0x174b2225c9286a9d5243e4d5d101c852c8973ee454350f95c350f9c84a045ee3d4c4cf2e806c605a168633c44c47ec46d1b5f42f71750ccd54be86a1e5a2cea42e4a2575c09da87e8772220e1e6e301e6b60ae070f31b10cae07983a79f685d1112a7811b52eb582fd2dc1c46143f405ee3fe40cfa87e46c3e47fb17b86f44d71be5a251bd90bdc1f20fcdfea8bfd70bf81d72044a36b20587d81b2d5b0f319))
(br 199
(k 7 12 0x1c1e6e335448b7edc87e86be89d772ed6ac8a0464390326a86548444919faed42e0e4a152926d072e441c0b68799026aba4b65eab90fd0bea9b2a60c6c1af05660464b41255c7c3fc054bdd5a03d1dc80541e768c1d6452b463bad079f681e607d25722fdad28c67544917e95b72190f90b)
(br 209
(k 7 11 0x192f7910183e1fd066442c0f312464b40fa1928860705ada0ff0f30864a21a7fd68ae2bbc80e312b9f88bdc75a0c7cba86321f2124da110b1b492498c9682e0eeb5241f88bdc1c86324bda778863e0703fc5d7593ee43f4b9073724a0ffad00fc8ebe8b545db91b422164ff0a91f43188a9b30725196fd)
(br 79
(k 7 12 0xb5b41fe1ec5af7e7d1825352d73c5d57094c6fc5403d49cbe21814d60526097ad0b9e1fae304e5e2315fe4c52f15f09c272f1054d5ec5a9750c5d570f518c1185094cc575dcf1903f4322e8053bf3eb5c60bde44643c2c0fd24c64b41f4ff3f705ada0ff007f93a884bde1f5a168941fe1fae30b546f78fc8ffec90176bdf462d51ab225b901e162d5119cb)
(k 7 10 0xcce8ad0735a7e60cce87858325a0725fad491520e324a4e83ccb70fcc199d3f703cd3a22160383f481192d03bad493bcc907192507fe58ae2f8c6fc2eafc444a0e0783fc03e792d681b1f07d5c2d1298877250719719c61903fa1e1603864b4218c81e670725cb0f9))))))
(br 147
(br 159
(br 113
(k 7 11 0xc14993dac5d11094558fb4997468808363d90e44b47fecc09cbc41ea8608aa8ab66088bb72510527455088aa118fbe7002b29d9f49bd9fa855b3094da8627b58aa2bbd8ab668e47da4c259f0141eaba221f60880f5b909c1ea22ba931d)
(k 7 10 0x325c43dd1ae41c0f515d66f63db881ea36bd83ee24e3d87ba902d182936805eefd542197881388952aab2029b42f4a0b92bd83e884e05014052f92f72a50caa2a50cf62fbaad18f6028bdc1159bd90ea417205b6c43cdc8a49c3cc0873fe0a5e2778143d40382bd81650caabfe9ee03ce7fddadf299a9715b))
(br 154
(k 7 12 0x2f73ccb8b742004542fe80454017bd1002f60fb19351423e6775d96c7b07d8c8f819350862c74d24649c34c9d2416f23a0ce02f62e5da9c05ce422677b3f51e43e6a7072f2361f6088e4758c658b90ae8997465ba907dae3ba4f25325b79490b83e15157241f7b056640f338ad8088f0ffbd8648ee5f68f6a91ef2c3e465b187ca91d0119b3)
(k 8 12 0x6723a481f61d792143ada2c83d401e586e01acd8f692eb305475421f276ea856f695bab3207c3ada32160c81f204b23ffa207fd6464bc42c8c8b159d11658c01e722b2323ef6289ecc60c8ff681d590f98c710caead8088842b687dacc0a0ce3eda0a80888155f715401150fb7900fba34907db47107980d88714907db4b30f910a632eb881f65f70f3015b0c6020d8032200463b11b1ffb30032205a46c4fd48d35a1491110fb192d)))
(br 137
(k 0 0 0x0)
(br 157
(k 7 12 0x3bd835aca55ef44711c6556cac3c8ad54270f309c3f47b2d454560efe0c82c158c9720640a56aa8fcf781155079ab432f60798063392ff973a0b60fda0b0bfda5a2743caa83f4ef3c0bbd9541dfce40c8583ee48c968aa0224e1f445660ef7a2192b01f5a1f6b43ed68fcbd80cce8ffe49520f305c1c830fd3b7f35)
(br 117
(br 119
(k 7 11 0x2751f2ed1969e6a548b9a9b5036766a0e0b4511b5c8082eacdc939720e1e60381f3b0f50857b070f9c8b50713ae9921f0db42493b357116c19e5809b22d87fb4e413dc8fab61e5f47d74129fa87cd6b400a552b42ad72e745b2172c042903ee5c571d09c43c9b3324b64db45c3720aba1c49eb921f3519)
(br 159
(k 6 10 0x2b86b3505c9589461adfaa8ba1fa17887c0456a6a5e392324d402f60e3eaa4a9b5519c42a6e4043f56c27abd9aa1ea345aa5e20213ea7eb466a16df4570f5176d5b9055d19)
(br 154
(k 7 11 0x55409ecd2427673c85d0c3f51e47413a4806cd3cb52fe942b3670b8bfa7f707fb4209d805eea41c56a48cb2eaa49d3c1f43174722d6843a3dd9d483ad863492c8c6f612686223a03ff9ea9658081f435db319)
(k 7 12 0x769a85b7d6aae876e49ed540f3073b42047ff24a21f2f103feb2215673c1ffad04c8559817b192d4321dae43f56c041c49cb50f83ba900bd83e88a1ad5b00ffe487dc49c0e1f10a1435ad6ad87a08769c849c95cce807495d0a2b9cb07981c0744b5518021fa715b0b5cb9d0fb921f3501ebaa40beae848a047fcbc5da1a32302f65b01192d))))
(br 112
(br 99
(k 7 11 0x5636760ddccc857a215c3c222a3b725de7b324761fd10e439b103ec353bc57f0be860baff6560a395b710ac389c815fc3f404d3d41f2711ec7c440fb6fbfd68c93db8815a91a8c91ff2f1057b42b29445ef443e20ed7dc2d2f70bdc0297897fb52561946cb5bcc10ea4b52f12b04d4222e2b61f4079d9a9741435959f45911a97f07)
(k 8 11 0x3a5a7f03f4ac1e5fc712b1b0acfcd5c2b0502c6d02bf81382b883f4ac430bd4441638899710516c1cac271c4142485cac1dfea4ec0ba08c61f03bf86d4298c0e1f7fd90da1e2f888db0a2fb1f69c9aa07a083b072b0150f4100a0fd0ec1decaf443e20e276791c415242e6d7f35044073583e0711430acfe13cad11430232e1f130c755d25e4b5088664703ed421ad41c45240b3f8b5072bb9055d))
(br 102
(br 187
(k 7 8 0x3e207e3ddf4388f60fa21dcca0827a87def4438b7b8e25907988ad808daef1a8ae598788222660f75e0e3563001111683ff447fb407db18ad4f53bc5d15bf07e46d3b7135166ce17070f26d711f7f)
(br 177
(k 7 11 0x10418d0caa1e07f44b6991100a7d5f37795808be293488115fd208b6da03963f8179302ef636adb5959660294aaa561b694415d83edace22509bdcda417d01a900a22014aecc5b2f70b4676b59906972eebc450c2ccac221f6a1b55d3244f21836bb36b3bd8ce5d59805c9630b8782e59803a620a48f9943de1faa86eca16d111b5de02822197d7b1b40f17c92b35)
(k 7 12 0xfe5f1fc9c3e2a89cb313d29f46bc52b0176a3c8f807e97cf48e2270513fcd78a561e45a3e4983cc27a516f14af643d42fda98c139587a8da51aaab72e7431bf97c7d0be4158a562d8f96a5fb1e58678adc664b6568b6c30fb8e882bbf368c978808da03222f616e4b187177d184e76562cd9ca533888f9a8357d064b3052b1ac3c972b8562db37902a6a1f115d)))
(br 97
(k 8 12 0x5d2f8ef41351ec6a0e8f942114116636a70e928721ffa21a83e4160ff07ccbed144b307f8f9788253514a22251f7b011903e82b60d565be0d4851a87c05641636054d4351f837f03fda0f8547fc3e8f87fdec0f87d9a20fb1ff190d4833b86d3ba111411041e1dafa7ea3216017017b392e8d41bb50d43c2eab9be833fb117f03ec2924d080fb73770e4be07b3b18730fb50da86a971326b422e00b2c553913cb1675db32507)
(br 113
(k 6 9 0x56ee93cb054ed1f3656c7b196cc2fb1487d8b60a5e23240f97b1f92de58085a7f03ec3a4a3e8ae8c08928a9a83fe5b0a5fc7f1fc3ee5c110504a9e2a497645a958ee4b7211b35d)
(br 65
(k 6 8 0x76928f65b2b0250f920978ce82555044b30b92bd9c8561699cb3a94309e5625b55d02e4f5a9287b178e4958ed4104b9257321f135)
(br 81
(k 7 9 0x824c96c040bdc6d6c0116cac6c8dae5fceea47d30ec45b2f70940205c95fd5411152c6b30b92bd9c9661116cbdc7d04414b3a9431fcb76aba17885641d13f84a2b3f85e2178cc9ff24993fbd8fc8fe76c335)
(k 7 12 0x2a6e4b95b0d97f3b0baff7200adcc82d0d4c92f1011ff285fdc2b1b23602b617decca91d7fd110402035150f4116810eccbc7245aacd7f4b32f1151043bed0ec05ec94178e483f23b7b2bd10f893a0d724357b1f90226a68d48a9a21fec3f2ead9993b0e4435db97fbf))))))))))))
(br 143
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 170
(br 185
(br 119
(br 124
(k 6 11 0x10e04b595d24fcc4b9942465469668707491bc888d04812bea3c89e132e04b2b5879c13a9955d663c86402008865f69149871b1ad220ff254851b4880811c109ed72e650913)
(k 7 11 0x2646824fcc093718404ac898b3439f988dbf594921cdc0923564138228a126ed604c21493f317e922147dd1a0fd135924c0488b583f0e6e72761655c4712d980f0e2b88e4fb30645246bc8161c9c1705ecc0a4d43ca9258739234173f32351c0b855b7097d0243c8d79376b1b06f6e03928374a86a930e008d6cc3c452b826728d1133))
(br 107
(br 199
(k 5 9 0x13fc00c38790eb30381fe4e7227f80e4a7e03809392793b588d09ed6b30884938723e072d)
(br 209
(k 5 11 0x156128251af203b4825b3438d8780ff273913fc07253f1264a664993fc57088497a1f012d)
(br 99
(k 7 12 0x1e1cae4a279ac4f5396bc827bc8bd4f92f53cb55c4727b58ea27928b61c3c25088d111391989e08d396827bc86619a7c94a9e5aae2f564bd2d110e46207871e4bd2f6a4d404f687e6254918bdd987c7a83b0449ef61e3317cc110fb39022794f539685a198b5d4252f444becbcc0ce1c943b11a10ba330f08828f607f2aef77a5f0444a6a02d5c62391fa55fd)
(k 7 11 0x94fc660269cb41688822a55793d5c2d8709ef235025eecc3c07c3fa1e164ff3444ff1a8243cb42513fc4a1396e884ff129fc882d11a72f4bd11d7ab327a92f952048faf5ec091ed52bd4f350fd55fd))))
(br 83
(br 124
(k 6 10 0xfa790c879089a80e8d6b2364524164e40e261c97e0a073701244d60e6fc042b809ac1cef0fe882d64ed20414503db99413bee0b5845c1570139bc11109)
(k 7 12 0x4866d228e1c076b3708ed61de66038c4fcd24df248d9466f0e0774f3f313ed466ed628cde1df42c4523cc426370d70f95fd1e6c413b5be8586e47848d6d28200a39591301487359c9b8661f9c8ec3ed21663cc404440e4bab235998980587015acf26e00f539376b278d61788d672b22212420e4a933872a6cc246c47b018f310bf752480833871fd6925))
(br 95
(k 7 13 0x31bd1c9041cc3842d621c6c09132d0b42d7d0246202412f7c105992a4838dd1a310845f600442d7be098dcec128cecc258710442d6361ba3465092d3f10c4077d20852968941c62025eef616814110452e6508ad611c12d09468c5e48d1288d07c26c4fa5a044240407a85a721242aa4390e72439f8c157088261d526461cb427bc88d2d7d6b43)
(br 113
(k 7 12 0x6a044240e16c6a286b7d31234168451424631f7da1a862ff20d3aa6a4e54c78089398aa427939af6812be98842ba357f75fd02d599ac2e12d48380842048fa0e16c6f68433a0b42212028a04424d413cfc17980ac63c94c5ec088ca5a1205efabde5893b488f25310f5)
(k 7 13 0xf6094c67c51636469a31eeb5144304424d53d41298de8071cc7d813245725a9f61c8bdefcbc42fd140e5a332fcd231257b010025e21ca2869469da728a1298f78721298de82d7b07b103bad451a8768ec7d5465d450b4d6fc56a28046bde0e4def40090e6a1e2507410662635804dc359b93c22305ad66112d0921))))))
(br 119
(br 197
(br 159
(k 6 9 0x6bc12d1b032b21a84272371a064b4220cc681d24064b64406644b46c0c0d999a2bb2d9680935ad8642e7e603cd6c11d12ac65644ca505cab7e68909761fec056c07177137)
(k 7 11 0xb408de9c8b20602e728a2b982224e1209c3ccc13c6c0c177d0dc8e1ba78784f790642efa27878488eb333350d67e62d0438d8b4fcc3c1b89e36d627818195fd13c3cb5f58c0d61c3ccc1c273bc1fd045aef4bb2d939c82e19032176b7905cd6af1ad3c3bb30f358d11c873913966113301fa72611b86527294228a125a5689c1b19035d))
(br 209
(k 8 11 0x8d07e6a509650575ba907a887d101a2a1974194243d4008186d6500c44251afa0640c01888490d147c2280311270904f5213b0c6a897a03fc4c65092b07e607eac84855ad84ae8114387a8130aa24e15af48503b1f507e84ad93c69c8ae439323717390e44c8dce45c5916ab82e0642e36dfb66f62daec45194305af62b00487809da28852d15c17b32ba92443f32c808b22d0939ab07)
(br 203
(k 6 9 0xc85f3a212a20125e603cd6ebc516f31f5087b708a8e89c84b9942f4a120b406126a183a21204e28650939344320656aa0640c0b555942479430711f56f36887d6da3391f)
(k 8 11 0x32c9065440247d5a242723091a06444241943352708401e599672a20640d1a218251b5202714d10c81a295aa80fd613455421939a8110945147da2f68d6c6dbb0e20207d484aabfba2723e6883bd17d12859bb4287e7a2264a5d12b12d480859e88d9483e93d4ad66e14ad6ca7e65996848061666cca3607fa372e652d198c81e06ce6dc0f0e6dcfcc0f331a62ab2664b3a949251707))))
(br 113
(br 197
(br 159
(k 6 11 0x87114b6ba08b223289ae82603ea46c55dc8311fed5a88a2f7230eb20a31f7ce5989ed78e5d0075b1f70c5461cfcc6b09ed611970b6b95508b28025d144d61cb424a4c0c136933)
(k 7 11 0x1b46c2c1fe07f8076d0b01ca3352d7d01e161a974b4229697d4e7782d5b275db10a3356b1f80df53ec5d033ef1b50e361e0d5adf42c1fe1a81ff357b0243d4bd13d58a39d2496584b754ab324a2c24f88365ee035b059168cc7fc16a78cd3d4d4199683bd808a22d8b73b960f50068dc74521))
(br 209
(k 8 12 0x9110ba45091150d7c088490d4415989568b1a0497c46c38d28dab0095aa81586f1490988a2c68be2e88849c223d4a3422046b4ba5e857570e8a34af8874507aaaab9560f50b57c439651c222d45431f002061381ea3e860b58416b0e583d4115d09a705bda17b8b6862a4ac492d7b0111e4a2ccfcc4a7696e1cacc401928161b2d6104a2da90ac4adea2cea48a1298f395222c7825a922938a209886a349a92b87ab07)
(br 203
(k 6 9 0x12352f812a21a81215e1c4f9303157de7b2ad3a8ad256aa04e4a86045742d9309a700fd7d6121c4a2b4306d652d0900fd7d2b311f)
(k 8 12 0x235520b71c08cec98010334a361d14598fab1411ef0fa23920b5f4933161cad144304a620921a7a939a8425510c3157275110c43011395408b086a121ac6966650898be821cad1c231a088487d00d685611875721c22868a3e21c2d630d4940c2d0447c352543032bc96e385b2607f8da035a134e1b6b4fa1279c36b2be968fa4ee591484550b98ead570365e6a51df2ecc942d24966155ad671f7ce358b71cb3932b07))))
(br 107
(k 8 11 0x1cbe851cb27087070b01cb40d43fbc5103feb49c3f32f8d43f75407ff78ba177bd7c0ff350fd28c0f2b5ad3ec852d077d3bc08de865bd5d2f57c1dbe83b8f577879a87e8852d0a53b4396878380828271c84ea25e8a24ebe1fa1385b273901fe4ea2008269c09166110900c5aaefa3e1e61c83e2709ce4bfc0ff5b11a36091997a722e37e83b0b07dbf5ec29dec4e363b7907da43eb436ab50e1e5d97cd2172510e86bb00676870f2d07b1)
(br 101
(br 197
(br 129
(k 5 8 0x6f8ead07e6561ea47d9ec1ea0484d6ce4049443d415849c9d80d89ad812f602024e54e07ab)
(k 8 11 0x5d0f0ba1e021aa083b41ad077879ab2f54091b86ae2021a7647616eac6a2d9c83f33bda7641f9849a6ac3d5c443969643904c3d6942d009f9df95aa855876872f72d012ac17b9789ecd504350dc04170ed0e1e7e616b4835979a142ebe6144f66a310fa52b070e202158ff8168af44bccbd0e5c401070f08a7601188bbd85615a7d8761e60ad3d476e35607f807ab2e9680e821881ba2aeb884297b96838081689879816d4d28391a1f9898392f32d712b5bb1))
(k 6 9 0x2fb8d881ce3974248465d38cb0935076a709210125f230424e439efeac16df85ad510f9dc764a3ed692b55))
(br 159
(k 7 12 0x2d090191a16873debd13087a918a88110913fc4ce49c3cc62a2800f7e0887b1ab18a5a86722aea4be1b88811ab390e4878a0b50ec574ab006a42f3598017fd7fb3955711f437871f72c0fb2f44c2f72d1babe62d3b05abeee717cc5a761697ce1eaea42ae1cfccc41c1cafb82233e70e522cd870243f3493b21)
(k 7 12 0x2f81c039681fe1c8a5393b0092739ab12e12ba5b6207fbea7d862039b14518ae85d1303b1b2d375f710715f131741b2d370187e81b5910ecb1fc8797b8380801ae88a2710d7c435d3bad0f6ab0f07411961204af83b4500c0544ab1f403012f11ec7b01cb2dd141c0b77c8e263301eb73f304db431ef8226b912d090d7de35de886b708938220f458d3921)))))))
(br 176
(br 107
(br 185
(k 7 12 0xb1f111287d239664a3eb454ecf1109073817d1f4447dec850593fc18808026a2c97eea124a7e094d477e784a0e12721fc2433c2df6d5ac0082c1c4905e789307127d60b01cb35749cf2533)
(k 8 11 0x6a1f43f47c1dcc877a2164d65eabfa30714412844041d4e02c1c0dc18fbe8cbd87f09fe7ee01be8c8f87a86a1a8fa96a16a1efe6bde0d63d4519abe86a51011909fe18ef4040f35ebfa8802be0793fcd43f427d8580f37d0cc4404198d43c3db1bebf83828077f12825a72f81b7f02292160ffa64941c241ec2c6911057a91ff4c92839980ff5f0241b435101f8207b48c68d7b7d004878583fd447b19e26091ed5c3df43cc6d19837060319004cf0481e02167f071fb1))
(br 119
(br 134
(k 3 5 0x2b1646d1c598109)
(br 98
(k 7 13 0x307162a20473c54390f6220f2aec51425a90733021052aa881145022666bcf150373a06eac128d9dd48591acb34a077325e6aab37b3900716128da2838483b8d00c442cd542455164765e603d9c687807495680c94d40ddf422065183d4212ff06e03621e3e0e634210501e6a1b27733521cd885ba905072b)
(k 7 12 0x72aa124fcc160e0f954bfc0101d148d39b11646e1b8120387a49f9892160f2360b1e6058d6a3306a3583be8440fce646e72f2120c87242296a41cadbdc1401d24fcc02524fcc091e4254f7bf2375446c7ecc8d952d54c89b7b8350507c198d8a84815a91ac681bd34c9a73a04ad51411350947b2ba9071ffb3)))
(br 113
(br 134
(k 2 2 0xac8109)
(br 188
(k 6 10 0x1ba810c41202062122a01202f6b1072516a260387c0d1a17883fab0f5092129c0e0f500e02129894e5483d5d887e6738be70e3665092131f76e83352a1c070faf38ff8d8789f1109052b)
(br 197
(k 7 11 0x330cca709010cc0137b87809831f86ad6fa164681ea122881908be1acda3613e7498311a8d82c1b09aa43e1c164246c06138112b0edd328246d0b27403027ea00c0428978806f66a315f72b)
(k 7 11 0x1b60c013e8b36e4208e811f19824046d0b1105909150241c6a4a062fa451f0ae0208a2d383fa5487fc010fcefbe839581992887b4b6008c6c40112b5a490b01c6a4a2129c0e56f6358dab7164db62420b2f63f018f8cc441554eb212039982a6a4a0088bda21c1d4e5122d58451f022fa0e0bc4048b4ef60f52b3f597))))
(br 101
(k 8 12 0x842113090240490a8809ea849aaa8b30e6dccc50db8480b094b84109b30070133084822cbd883661342220fdc317b23c73229ccb9a8f60e504432e10d981987bd081c8d9b61eabe7663ee0fd495a13f12a8a66e6124a0ff152ac03d58c53ec1995a38afb878583ff540f30ddc40e4ff0240733110103c5b0101eac3558ab42a0d43c1ced041fda83947630fee6e6601ea43b0f51be267212421c81dd59cb88761c84956264209802dee94eea462548160f8735072b05)
(br 95
(k 7 10 0x92501084d48ff8128f660c4043584908199fc8c42496841fe07f81fefa00ed4123307f8083bad02454090783a0847630fc4503b500c47133304c5e2a917c3d453b7c867de7212421c8c41d9c88aa737c6e738ae20993a061c8735212420dc4ca7310fa3ee5996abfe3ebdb9808ac8fcdbdc3f3a113a9072b05)
(k 7 11 0x392d5ac243e678d43f5126842c04c78d2072cc24cd041fda8d2311f016d26602acc2404440fcccc4c33370795a8443d42c9faa86de7fc198e5047e69f61cd38490822b3da4cc50ad4c4d418ac81cac9ccfd65c254fc66e7421159e66390c43349bf9b30925))))))
(br 158
(br 107
(br 119
(k 6 7 0x7e9c8d107a81e5fea24e2c9245f768808a36b07844241cb91447935490d41107010a22208efa112f36b0915)
(br 124
(k 7 11 0x511469c0087902fa0e0f50009d9a81b01510fd0d443eaa88c94e1109ec62fb924519b11010d4a91b84809b951b7e8b2190ecbdc05f41c1400812fa6208baf091107532be80da838a7091fb8f233a9c440544d52d4059e2d41f2bfa5a9fb8310368baf5382c38f6a9b5010f3515)
(k 7 11 0xfdc9d440e358a883070322c87ea882c818ff84831fb986e568ed6502d60e0a2885a8f9ac812d60e2a0200aa24e02838a22eb58a81ba707a8a70704ea2288d6d427a7d506457b583808290e3516a6a0f95fd10e6baf0d6d4fdc8704435056b01150f1460e0f50d4351901ee66d28c97b91db58382825d5e12b56b07157d0b)))
(br 197
(br 95
(k 8 12 0x20c062d01031195101109956e822020e560eeb50413ed42d3684838a93b0b4054484018491bac838080601cf85d270387a08a232a041136848396808d48e117baac2d43115d07064359884111a907512b18c1da28054403d585a021242bee03b2daf0adac0aea4ec44004492be11688ae86511b5070c72d10d386b01208b56b210121d8dd78272e5a0ec6158213b0d656620d9229213011f50365a1644404820868a1e11210b2222bc1dacaea42b37516f7)
(br 101
(k 7 12 0x158560c41c1683ae8ef0f159a8ffafe872210db06109f8780e3bc3cd4b4072b2f1174e9348dc1eacab06d3b0bec6c3d04370ab1b0103cc33aa410f0b032a2358d6b50f35104020e5a005560e51210876b35002220f50646b07ab512b0fb18c4218ce43185a0413092d1560e6328b588843f79a803a7883d5ac0711512b3f5)
(k 7 11 0xe4396ad6439ad043c20a89e50e6b110091151038fb9ea701d5220804dc3cb46b049085d4fb6a856acc18fc289788a2f60602419aa35924043c439b60c6d3f01c6ad6fa162e8d49f60d26ab3aa06c242d41c54a2620ff80e517b03012d05a00da8241ca2421ed46b9071567ba3229a90e11005ec0487e66322a9ab512b19)))
(br 80
(k 8 13 0x841a9588554368b41c4681fb45496988557697896c042b0ac5b2f56a2042c74e1482c422b16838fa5396809a703959a80e159a8b12d154acc409658566204d3811672c54e1e0e02a2f632038f2a20d40e03ad80f561e821fdc5e21e1a412d60751b010f31268dec8717412d72f564380d83beb58c8581251012d60e422182212008241c0897d8113103808a7af09510240900a6401190f352d15)
(br 206
(k 7 10 0x62a229cd43151042d62c958b41dec350e5441ca8aa8a31a2b46e497b077f0d2ae090454404879a85abe8d2b5116b092096b2d07150b416a888835944445664157b403844b6ad440b58c1c2b350d6561888a8bd8116b012d65a2a320a98c35848731aa2468acd4045645b620b58c1a825f5ac51117b077f3f5)
(k 7 11 0x1082d0700e022d511106a361aac4b4512100116a283902a76302a0701164c54444018c54408a883958c98a390a8657d164441c088191ff0fca8ca93b7d07630676343d880e5619c1c0f5270b454454456a346b077d357f)))))
(k 6 10 0x1a88ed20f2b339471f0b3838108b66270db8357d99ca384819050271b2cbfa88591e5666b0202ab2f21d60ecd1c24418d844075591baf7959a38ad7f15e368361811f43)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0xc0002100400000000000000000000000000000, 0x101206001020008000000000000000000000000000) :=
  (br 180
(br 179
(br 202
(br 194
(br 126
(k 6 8 0x3ff4f7184830e4d9b87c41d01d742f509e1007761bc0c1282024149233ae093ba1bcd90e5d1b5b1846e760190ec2379101)
(k 8 10 0x6eb5c1f74880237f975c2cdc6ba48152d1b816916eebaffcb828828315155039584e03196d20eba17e892dee3f0365b48a48b61b18ca80b1c381ee168ba0f7d74f30bbc23480a6a1ee5ea34825d6632ec0b5d9fdb7cdebc3746819512b04e06ba63c101405006aaa25620ae8263f0b72a02c70f36718e13d8d1927a0146544ac49338276f0c819a5744fe841271cf2ebee3fc2bf84b7ac4fef0ca84862188fc8990cc3b7b8fc3ff0ecb41b87016383))
(br 206
(k 8 11 0x1c231c38498700149876baf98d73ff0077c038086682929efba109ca1b010076314c0ebb0e37b70824d3889832420c904a20388c669a029ef2a6f8429200a3f4015f93ff077dd4d9fff0895dd0da04959bd7204362ffcd9bdd8df9f537c3e4d719b386e086bc0f91ecfcebaff83ee0ef87744a9bb5d7fc17b9b877ae7fa11a5ee35dd3846e7eaee921612a0d87dd261dfcc09ee82c0fd8084e457fc2dee998870aaff8bd433c79b2d)
(br 170
(k 7 13 0xb27d92f5c0a8589ee0bbb3707fedf24a58df2a08292dee95b702a9200efa55e409ca968c737a58dfbab709f9055b0a935e41526859fe8aa03e582a0f92da08c7790582806014d5ff8704c1b95182dea099f889236961bdd863d7bcfa92a135b2d09a151f303e4361eee10b33374493746f591194b1046ef2758bd4d770eedd90e56eb9be24c8f082abb370b77)
(br 218
(k 7 10 0x2aa028c84505468bb056f350640b22cb5340b00f74031951232ec019189c5b07cb1dc190b4da085d8982c1c192481a6ae8830927eaee165789a09ad8660cb424194fcaec6f52bdce7365a13f25a37aa7b9f885b4f79bdd33)
(k 7 10 0x32129ef2a386bdeec5a10454321f8dde68090b133065ae607ccccca438deca0f999e6865354cf85cc7099976ee3cb28025f37e6813ccffeef845ae75f7ba013c204af999815255367f594e112c9b953704a8084cd8ccb5cc2d00495190b6fcd3cc83254ccbd47e209cd3f)))))
(br 160
(br 162
(k 8 11 0xd3b302dccee5b8b8d3b30b42fe085b98d3b3255cc4ae9adddcb717af33f5009d37853c59403d4cd3c40599b9b381ea055966c9577398fa5517b7a10e716a55cc0aa78b280865ab13636ad5b213f0f22dc907a9928a1b8b46521059381616b29821888725e4141ce3cc9eef29b198162e7755c700b5213a880527997cefc49ee37cbfaaa80fa90828422a10938df20980c7d5566c5bb849c086f4df1417afea9e2e163d482b28be234fe4ad1f521170f)
(br 177
(k 6 8 0x2f6e39b3866a15f31cd2e050bc084f14938417bf11316e2e6eca329530e48e9816e602eca914b156cb760b37c7)
(br 197
(k 8 12 0x5dcd9c5d8014f117a02f200ddbfacbc08ce0083b352885c2e140de5401bb8148cbe0837852f4cc1bb25e45d9432dd992557922d36161ddcc3113884dd444581884cf1c608d2034f39b1a407a603eaf2a95ee0806e61a5cf3617d31b05131010163fdd70085c0d24010845c65439c2c12574c5dc431992a4aa60b7d9ce2f57f52355255005453ce6c4c2125cca870bb8855cb1449c1721e504ee2219b370f)
(k 6 11 0x4d8792b42198582a6369800cd87a05ccc418e2ef26fb492844c0bdb8432e6e0782e03c5dbed240f03dbed960bd08985397079be28d2198c8210f17d3136062126c95170b738d))))
(br 237
(br 166
(k 7 10 0x1ba17160301495070102c3913064dccd0b71c2463cd98e3fae61f621c74ca05c0e5d8641404dc956380e056573004be62d1ce5424fd8604814e30ca9e20285efb980ae30f50132a07f4752c956f8dd051cee74292162e1563426524040513074d3b)
(br 196
(k 7 10 0x50a38e16c147554028e8b78e0e1384d0ce383ae92e1341c0be4837972f9ad828eb1817511238eae0b82e8a0e460cb4c2aa989ce41d57042023f90c4699a8c5543721c904e4bb1dff4756cc7510585)
(br 190
(k 6 10 0x2873cb05e84833d8d1c2ca0060c516502c5dccaf0a2f91400cbb24c740a283918ae399039240cb83ae89e21c29e3067ea0769a5b8313c5de84510629501838509)
(br 214
(br 112
(k 6 9 0x1420481282a132be8ee6693c58e63e597d82f42aa194742ff1943d50a1201c46ca2e721cd94593c8b821179908e6c04c281257c77751)
(br 100
(k 6 9 0x9024ae56be8022139285547dc50a483a269600cfd492268990a1302099ccae01eb5ee108be384e55850951)
(k 8 11 0xe90617810925f604c5dbdc243ba0cfec7732ef8509dbac5c04e3c198e6384bba4877419fd827be3c85c1d0995134e605a540b4abf98b816ee0bef1e0d263ff847312ae63f63b82fa635655bee6363284f739136345cc701dbde6c4c398e7c2ca038e51a2e0c805dd24ad1944d508b898765b11427535141194a1179909e725cc1638266c4285800b993c614258f061520eba09652d)))
(br 220
(br 126
(k 6 10 0x4997049970b50e081614645bec0b731b95f1c731bb28ca6aa45bec85571943b1e56c14dc740e865496be3bc9a610a7692d7c70b09)
(k 8 13 0x192680e429c8983263c29b9cc429ce549e2289684dc742bc84871211c44c40cba7b88d1d04bc873c70df6fb2e161f65c028e88595097912a1cf1d2e927616fe62e0013984d340b032e02c097917c703fa9e202e15cc10b5ee1709790175eee62e9455f1c0be99cc6f2f822e8a2560b9b9cc8511e69f9c7791f53c425966c0b5ccca120cb2a127e04d0839e49588cc95d0e61609caab6192d09c783))
(k 7 9 0xb0ae962bdda7b8465d4292a0b09d721409c74b8f201a5aec7fc2b318256d644a82f95320ccd9b8009fea680601e502f16019925d0b37ce15d7472d90732702be83a729626c68c78321473c79b552d))))))
(br 195
(br 166
(k 6 9 0xa155314cd7369873c56932463b9e29b828690ce99024d87f42dce340b8582f021d177421dc70731ce666870ead79b9ca813c72d026e6a10b09)
(br 196
(k 4 6 0x5e2f1cc60e1588f3c72357)
(k 8 12 0x74730955085097d05c12aa133ce0ffac8ddcc1e71c250a0aa3021a80f8309234c64684be82ec10fe82f8e3982d059ffdcf04733ca871c2554c931c9c1712b3629c1a6425cc0249f1d5c71bb80f09832143c878f38213360aa3c20484d9b84be83a6690a776090afff466398f0a73cb334e74212aa70804ae17e8a612e6a36e4c91a2a9bd1ae66a31d020e46205cc0b07bb8626f72bc814f1d70e6aa81010e75e607a9ce845f0fe1830967)))
(br 223
(br 177
(k 7 12 0x152b67b5505c173f91a56c090bbdbe8bb5d01f2e479b2cd976198318ebfa3f77701e650f717c90278d79943717097db715cc9230af02a95d1dc259c32b1dcc02995cf2473064847f4672f5962105973300a173b074c717174d3630fc9152ba07b1ad810e399857c75d1587)
(br 197
(k 7 10 0x555b324ac1cccf144ce4aaaf828aa95873330cc548719aaafc581d60aa8e6662bbd0cd00998aa9996438cf142db7cb2c048cd6ef5540c438e81b87c3b18aa67053ab77e10916c06009b99a73093321)
(k 8 11 0x73e0d08c61e29b29422fd1858c618d55cc31aae2988cd3edb821cd330c4be709a85c63e68b72e67a614d44c71443f84c7331f5363f0be0b9c68c92303ea42a6108a85f18d180fc9a13272d54144854c2ac90cd010bdbaacfb8565f188152adb9fe8b232d57877c210a82ec155537302fc6be942ab6e670439a678a120258aa610842a31a4296ec10921c75545d10ebabe211557)))
(br 216
(br 192
(k 6 10 0x12639695203d245c0f0925c5d0f59024b6dc85024148197670275dc712c761c04c28778f31d0ba09cdc25f409510fe1)
(br 162
(k 7 12 0xf382c8d1cd54b41d598f2ca01c07693dbe8ab2704f560aa204eb6311f50172c7d07550fe1043ae59814056531d7cf9c160671cb4cc05d080a83850c48d07d555dc3d9c4f133437692ad088d03d4dce474671965feab0a0386e8d69196df2054b742511f5550fb7)
(br 212
(k 6 9 0x9c621743cca5a738ca5f325902a1bb25c2cdc652d3301e0b01204a28d062033fbce50a0564332d67)
(br 222
(k 6 7 0x2b014d43387b1c1c2dc3c1c05618d5ff44c330ccdc19d09ca340b858ce1e19e3839083241614d4056331)
(k 8 11 0x3c07bc9880fe110a6a638718f16660a0cf1ce4cb1c2f267311c22e62b3838198085d9c0e808fea8f36f9870cb0a330ef08281e03de4c4dd0cf1ce432d481e2ec7070c61e1978451878531ccc16fc44c2ae58f26203c04162fd09e36e66b2d4b1cb7198e1ab2117070cc33971bc7417f83d42b0e1952c21bb33c7016650f7002e2422e724287905cb8de0baa936a21fc23061485351fd58c1587a8165f3c71d8715b962d93819ab21330537)))))
(k 7 10 0x639fd98e2e87a48e6171cd979c468c7061e03b2968813f50ee1e6540a48070f32a044d641dc3dcc5d3b85f4c77096700bb9d0e38c7830bc08552b15d743c7365195ce5798cb423f9531cca5a0f9b642f9c185e34770baa8784f08cae304213c740c6873c7409c84ec918f8a07aaf9f39a65f334ebccd3a11fca84e0f52d0933)))))))
(br 159
(br 161
(br 127
(k 5 8 0x57c099b8cce400c3d596aa00a7abd81301c909d9913a3)
(k 8 12 0x2742b85a68040ca688e26c8808ed4eaf8fe924ca755610bf8b843c2c8809c89826544e4ed45e90422e228cd58951911c39028eac8fc04dc76a2832170668a51054d014050653d5ec17459d22c37536444c040c1c8280b4629c140f5557b29c0b83d6ace40155c90cf572ab9839ab0f51561ea392a53415449926aac0202e16ae00af98ae98b0b40126f389e380097c898170b00abe7819138106617137f4509))
(br 173
(k 7 11 0x1d804140100596574915416d9406a427cb9064f65050b8983832770d53a0b865344e344e96c6401005345d5b132042eae064c89a5b2a89e1d96ea41c049d147a4051ec7e4a20213c7460cdf384fba95d5b1931)
(br 176
(k 8 11 0xfaa680f11a5371624032843989130fd03c40902465369c0f101fa1f553315925b0f14d8d026fa28ea43eaa4046a32065242ba48580c5707acc4d35ec1f535eca1084263ab61e20e0080c1301ad826fe1fc4c811c4dc041303052e09c8f20f0913ef890b75200e740b7321d4a269a0e4a80c5f1ca6e592dca80851a92fce28a264e28a02351023f29a263207a86e8a04dfc095b392105)
(br 170
(k 8 12 0x16c643c404c3d4ef4d691a55c0f53901ea12ca03d4e40f5570d29a3487aa79991a0977550242dd482651a65a4129a025f418add48cbd80982752020090e6232b61e20e0dd66390dcb313550b66eefc21ba5cef4a05f70b16affcb845190656ddd3cbb0073b134d28c640305a9e451312c4f95375b330c42626946321c8c56dff45b2a81c5b19a90c44f39c3f63ee2732215bf323d8c831195b378705)
(k 6 9 0x32890129a0f54f1224094d0097d071907a83c5ec28d382b8cbd83c41e5c26b2a94070c9a852b04256c4930426643066d06262121c09c131195105)))))
(br 189
(br 158
(br 197
(k 7 13 0xcace05a398c07ea059c8e7a15bde071680230d683f4a5072f98b11406e900ab40e0fd1318812af17c8c3d2311849a17cb7819380199114090105f24f901315b16c8760abcc12f9016f215103fd32eba48ca2e084213718a88af650701b5)
(k 8 14 0x38be62c151942e0e0fd1301f2c01169885fa1cb782d833b8482ee31bca2178d0b446d78bc8de5ee32a0c2e3f6005bd54262409c2c07e8489f482e39038161316312341fa062fd02a121472c1c6202c23ea054573d013794a0f07a88e2a129e22048d0f6301c070f10ba88610cbca33b080838c4f461004c216379084489c588403afba242a02fe12f60f4be56a17e8c2021fa3058e34910042e166e1c8ce0e2d43cc10b735102e16188f6b507018197))
(br 173
(k 6 9 0x2dcce7080607014f09fae12e0eb60202a0262f21392eae3103d2e0ece13b7ae865878084d87e581b8c4707b5)
(br 176
(k 7 11 0x974080a028990ebe029087813afb4b8b7a105e080a1eedc1d940289884055f0fb504c214b5d8be5738c1b0517cae9276160992c13bbc70570131c4eec60cb85c099861135985e6790782863addbde2c4a8be62cae056cc5b8a81f12f607828980bf8331505e6f6b36f05e6f20f05212956e2fb084d2f9108fa83b2f93855c42f66083c390cc95a53b2f3050b09)
(k 8 14 0x2caa10c68ee6e3982dc74f14af21f8c19dcbcc4f2f9543d44b34b817982a382f305598483b97982acd2e9eb610446c589c4ab5341cc151c3b82a7dd90e5689dc6df2109f8870853c14043d8c108492c213b843366e07d6b42707d9fe242a03ec0c853d74e90189aad2a8562c02dd9080a0f52b5341bfe6c3f2df230eb802a784808a9d8410f535c54134d0fb004427e0274b89030080ddd84e34ab09215b336f))))
(br 194
(br 129
(k 7 13 0x1411544be6e8db50a70f5e114e1eb6a122e07997055ec0ba2d74901c1de62b6a20a020450110eb6620aa203ae8c805e109850e1a705057a78283b19751a1742e77e127848e8c60305402a8aa84805518d6f)
(br 109
(k 7 11 0x718ce1201d74e30f41d8c070aaacf2124180983e1024b45d871f74f04f2bd38ae7a270305c4f3d2e9c26785074b04e06e304705850705cf2b509510cf32f505f287ae207dbb8c637ae8240571dacd8020b492d4b5651be6cee7f6005c41b05f2836097706c5ee3f9b9537)
(br 119
(k 7 10 0x4287457170722c764d939a80ea680a42a6975c40bb1a1417093b071bc4f05c15a40fd0afc16f9b0145e343d0b839a898048e8a89e6f5a9a4d40143dd8c5d3d05c0ec172e1c4f091d1948a2881e27bcbaf850701)
(br 114
(br 219
(k 6 10 0x79909c02d783b089b03008c82b82784614f7700a0f0e3a0641c190300e76027a0c8326a56c5804c5568644e06de1f1)
(k 7 12 0x124f1d3182abb85c2544ba27974c2032f69a5d5fd06e2e092ebe84d0f89d80838e64f18d6a0a092b4a703033ae398fe87cafe8c21913ce7da378df2e1d0f93f704d03133089e34898dc13d69109b130326d84ee241be785fa67072d5cc4d4f03e3062abb84be9386f01075a5c64e9a4288bb0c68b517095f05c7a8517c92c75d05c774f1dca717e10957))
(k 7 10 0x18607c56c074e8126f9b610d4be079913124122eab8926fbb01f1715b07c53a831a4df3712261be6d84654190a2e9ecd8c81828828f58b120483185050c4f464310c6a49e2a0d30585311bc25540eb1824e1850701)))))
(br 199
(br 114
(br 176
(k 6 10 0x7412aa6fc68dfac5ba5d8c5fb5072c646dae09c2b71d11a37c11531a37b709a3024e595074b709df2b4675bb7f885c10ea59531a319c4dd24ec853387f56e9781)
(k 8 14 0xdccd4bb184f1c8aae80573668332e6ade318138311b069b57d9fa8efba46d0a788c64dc68ef6ae61d8b546e0cd88db711a929eee832f306ec6379242ff48cc6cb9e8421ec0b060c985dc1bbfaa065c1c748ec3b131bdc6058b2f90c20e34c48672c1bcb939a809829a83d816bd2e760e030a1b976154f13c1ba353d7fe5c072b885e5378701d1a385255c12208e149610ec04dc5ff3c824010ec2ac2ad494f771d))
(br 129
(k 7 10 0x3f73c54014e53c12c60484f26cdce45575bc1c21ba788283b291c151520e0a130a16a5e6c10bcde41f150db848b88d6f13c245b9b93c0c9bd3d7fe5c053783f405379bc383705378e5370543f425940712a1fa12294e6341bf9654dc5c5f8a5a3419571bb769e4a848f21da24012f7951bc3296bb37771d)
(k 7 11 0x31424544d0f43ae20b865090b8e9d838051d1e8ca1d17235bcd4048a80eb19bc14d4830245c024cbcaf69726d86144d01fa26373b1d070119419074ca0232874070a84d48c6094f1f7026de4f0270aca04caf0e3a964d83a06838d2d)))
(br 204
(k 8 11 0x2142c120744c490744cff65c27b780ac7850ec38315d00c270a0e84b2802030d58e09b2806130a3293cf66c02e122a261381502b48e459cfa966a205e2c16344cd40e828261bc172cd405fc0e68e0a05c682aba2a877510507e8e2a12de3051c02a898805518d0c105510a84c291a652d54e02a883fa55b9c848b91a1c21eb4e150929c2a9e0630e3872c269ca58d051d21)
(k 8 14 0x1f1a907c4e453d087a848b98e0b858197b4703d42a130a2e91a07192f8722e0a8550f51702a4e0f565091d02a6301faaa3a72074e427278a8a1150e92a5917550901705e74e474a31ade03f70496ab4e82efe0a8d14b5901004452485cde0bd59fc1331809c9b8ba00a9c6f454f09d4db7f4845d101390306e48a4808ab491223fe03520ca148332b9b38c93d9c8b838de11466ad3a05ce5fe34515397ca7278a81ea3b8a9d65917390923)))))))
(br 188
(br 124
(br 102
(k 7 11 0x5e0206b4cb8070d65034695fb338019bdb0beb0e17c1a79ce0e524d22faa6c0434418db787b1869dd328571f71be6c2ffd798d2bba1e16c040d690ff5ba0f0ac1a7e2925e660a90134d292b6e0e5700ee21a82807a901c0f3505013781ee36ccb3e63f663698716c6900a66c461ca87998e80daf09e1a1d6500e4616d33c22db153c360c054ed46c50d3309)
(br 99
(k 8 14 0x707ec7526644a8ab09d81d0d86613ae08664e20c4120e83a7d9c442ea920fb86e0c728ccaad8099b34c06a91f70bd36a20ea5ac80c6ac25d413d8cc45e3a84cd83144ba9369604812ca04cd812ea363f6039a41d4f494c46c836eaca3309195363979ccd3f54d9997ca9f9a20fd8c40fdb281dd1750939c3f65e7e074549a06ceac61e08d5d7e02aea3b16d208d8c1fb438e9781fb65418631d12435d426644d81802a7daa823e54da8978c63d3120c6555091991)
(k 7 9 0x90d196181d7141848ba849f85b09410925e0e93a1a1332034bce98d188b2990919210dfd29d0356c8313a3f683494126c960647ed25840cb890e65910266c09835903f62ec1a48649b6fbb03)))
(br 154
(br 117
(br 92
(k 7 11 0xb3222a97d81f70fd8bed7fe1c1f703cfec5083cfedfcc190783b0d1ea6affb285c711fd8763f6662d846c22b9aabf635909af26191146825888c0ec23f6ea0c517761e5d43b4b610636f548ba92d65dc75dd8757b4183)
(k 7 11 0x3f1fb4b26c6f1fbbb062bf5af13e69ebfe17d81a179b570fc7ef5c37dd9ae7e2dbac660c0fd4042780c8a0c640264594666ac19f8df767f6418de013dd092ca11e4de3c84c88de96c2278023f62f0027f6830364424fc6fbb7507f6154fecfd4af737f8fdbd5cc190845cbc555f81a230112c655c06bd82ef2b505c750d550959))
(br 99
(br 92
(k 7 11 0x9911d40697d8fee64ec05e64ece42f85cbc1f17d8ec1c191d932192fb313d03b9907118b632560aac63a848685e31989e83b2fb4a8ba68955b0242543dc3f150ab8ab09d9983b0d0fb87ea3f1752087e3761983)
(br 100
(k 5 7 0xfc07d355d84730154d1d57310fc249b4183eeaa0b8f604530fd2f)
(br 84
(k 7 9 0x332d9783fb2d97dd89ea910bd6c645b0ed7589112ea9b2207aa6074f0a61f15ed15a7a6276c2056e64f690327a0d3101a1741ec81f3693328522ea1207eb07b23979c7f61cc7abf67eadd332f3f)
(k 7 10 0x960fddd90226d5d6c06b09deb817cddd80f3ab688623f67f06012ca1799d08ae1b2ca7e13226ca042f33d71a4279e988ff671064c424d56b97c19fd80aa687991893b4ed5c2b81d894f9102aae5b9903e3f67ed202aae0ec142a9e3a398a9070aa79e9880d99245841f315985a2313f0975))))
(k 7 10 0xacc81f232120c9eb0c0660d24193112432165c59ec30cd4c5cbcab0f888ede4aaf41f87a8e5c45495a48b8490841a481f0fd6560c248331190ecde190480e8a9d8e49a189e83ec333496177)))
(br 159
(br 176
(br 92
(k 7 10 0x1c404060773312264ed465b711306523e78244c6928d2c0c8c9903e9c09079c8cf39b713392098a6a6d4548e852e10f87070b6020268cb62611e341252324eaacb206674468cd5d18ec468fe9c212035b21)
(k 8 13 0x3f0322467b8d196c4d2c9b113ce2fd79c3dcae2638bae0c3c7589839dc5368dd673ad81dd85db8a0cbc0929009d66a8ae8f76389f81ba8d203f404bc10aff95c5b9b73e6792dd0e1eebfe579b12e0c37ab995c12520600fd89eb0f1e5bddce01fabfef3ba03e6dba9626b2048b767978248419749a4595280fd53e10fcccbc0475af88bf890cb897e69531a85881dc4ec04e716dfc0fd3b091395))
(br 170
(k 8 13 0x18e0e6229135a4122c8d246a4a3a94ff40914862022688c0c2b9767f695011769e529e604812690308c4d5d838081bb706c928e535eea189a4121255c07a481f227f604cabf98248287ba85d00d5414c92a5541edc0303824634aca0e4950534808d24913c0a1caf98091a053513027e3aaa698e4609924640ccc193482683cc80283808c9886914a680e05278c81872038157cc193503dc3f629031387064120c98809595d892bb190377)
(k 8 13 0x9348012f51330258c83867aaa6b48f826a48380d451c4bc68c965052aa2ef24b7532e0a56e1c1c16ca29e2eab818aa620cc688ad28e06452062293da472348a44d148cc69981ffc1f0992661d784af471988e9e3ce2a8aa8e4f790feb6134b6027e411ec8a5b199514e3be48cb9fd1febceeabc213992aa6626495197b0f2bb929e1e121a0531b2e771bdcf2189e40449468c40652038c51a038c51b1fe3218862f2098f2a903192341931299f1473d)))
(br 129
(br 170
(br 194
(k 6 10 0x668d02ade2520505f2a4917235bc8d132ebc24f090c51a28a3694049ddd53de48d18ce4050713c255413235c4953aa793219310ec6f03494b)
(k 8 13 0x11a0490e91238d938e43893c251a313f09e8d2349ef655dd5d8ea0ceaa442708d5d1d2c0c873a81213c42696240b8990e364c9d9c8193106495012f0eb2a127e2a83e511c82ef60156c32abba1d51eec4927805d5870deea8e9606154754b032ecd5952f0e634cec4002f6624a979f8b20ba48522c97d9a25b0ba5aedd40c0317863491d4a4756faf092132937c38c62e736e024fc8d2786f754703024178da579))
(br 176
(k 7 11 0x1bd4e342a878485e0fd4e34791d43f950f093f91ae1e41ac806ea30ca65e198fc26540fe54bc2616dd40dfcc4a998fc07db7a19cbc17c18fc063e0a68e2997a7b998788034b35c3c73addd85e8d04ba81f118181fa752f39c331a095908f1a1181e665e03ccc7e132ae25b98c3b0f024e43b728973a8316d7e0bed67542347750349)
(k 8 11 0x23879998c0fa38180f51176a61f478d019f3a788663f9531c653a9fbca384b780e51fb5cc470f50669e22f9006d4bc27b18cc748040d1eec0de96068efa00e8e7207d1c24a3a58936a076e4601814c053c0d748d0027e0307b500c3609cc477390ebba069e0c55407188a6069e1e0072c82512f630e15f3e70ca750313cea7ef2194fe543a994ee55e11dd3d6a1e12154754b031bc3fa273913c40d9fd9d43c09ec82672ad950916c261917c2953bb8d330d)))
(br 179
(br 99
(br 162
(k 7 10 0x1ed528103b49c9331d4c93309aca6482b16669e3ce2689e7e59135244f757903ee7540a680c8bd437a2a30a99988ff1ffa782e1fbb2ec89eea22c54a6667f2a01f844ac19dc4a8abaa78c54caa44f62a98a998cb2fb1c6845900c64a4e175550f)
(k 8 13 0xd2a6ba2281c8e4604c0c665d46c3917f08e63a8d8be1f6c070c4c90755062aa6483c38782e3902eaa0f10701cc604951ff82f194f32567f42f9b86547ff2e770070f490322f3f14d34530f95870b6d23101976549a56c1dd53d8c2882a76289f832064d3131cca389fbb4c7b698182f973d0e24c9daa9b664b2a592b029a0f6a458dd14e567dd7602aa6368b690d4a6069e3933))
(br 104
(k 6 11 0x652a0ce8d244c31290bf46319c5d782fd130c4a4338b530368320fac4c0cce80f56526a18916c2eec30be256f2a6946c229afd414b88ff8332eb8a3ad83331a78c6ae31d503)
(k 7 11 0x1219b4a98695322c241c0481d944d85c3e84d41a4a40d8389b88692c89c5b0c3bda8290f20c658cc416c4da46a96c4c623230ba83b9db084703d95c44d2415d74468e14da81ec6b2069638c3a8e2672a12ee2b425c6520243ee9e5101d2c4a848e5c666262892c513756a35333fb3548b14a3ba9da5b2744c1143ed469a5b8b490341)))
(br 119
(br 99
(k 7 12 0x721e9a815119c8f83e390542c898fa68391f3d79144048e8a8de3d1bd541d153507a1548b4c8eae1c44ce41d091f0cec6248247b698f8b8094d10ec627849d8e83878099247e40734ad84913309d89ab22e07963cf0ec14bc63073d53)
(k 7 11 0x1c524d23c83c24632341259248ba981d8e84804a68ba983839af05f3c12388175f11a492e35e38e782aea8b8487839af6782e12f208f1ade7583c4e24917531f05cde3d1bc3d17530f5e404866923a2a80a3a07170cd1a696f0f35))
(br 109
(br 194
(k 8 13 0x438e90ec670a1cd4038de6ac6419372a1212a836f10d61d8c7dd3c350f80a075b8353ff4f0a69235876338ed544e31845ee37b38ed41f102455c66a1385ef6b5054157b5a82ae3350245efe77a3d80915719aa78122f719504c5238e2c02f671da8e32935493306cc207d8987776b080bb89c8197107131bc0cffc07d8980652929600e02c22f02a07013c82a6a12309344d170a46a27bc9e962de06e375)
(k 6 11 0x318cc47047493d0cc5c143d06b8ab16f4f03066020cc043313172f2d42e0e054ccf207f2a9e06a2b2a66de12e3))
(k 7 11 0x52062b6533e21f0299f1973bda85214cf882d8097af99805334082f31fc99878015b005453d8cf40d4cc0fb16255a8e06de03d8c1303b8c02b8cd40ed4130287b0f5771998309ff9244c523081e474d038d17))))))))
(br 196
(br 124
(br 170
(br 127
(k 6 9 0x6ac30b02a07b839d875490fdc58ea2d9341c7c1fb2655faeaae0206d3c1a8284e1a1516c9a0fb2355be919d2149a5b71246652ce703dcafbe1fb3313)
(k 8 11 0x192112b4e3c8a808378649c341937d381838ca8ec04652f9803de420686f271ad38790fda4b281828266100a1a06018c83e0d26454a2610340c055c77908d4610300cea20b8a66a422898263f64ca455c1511d484c90b1806ca2a854d4140409e744c25ce8276175036f3900cbd350bea4134b6c63ea2de693a28d2cc82d89aff87ecaf8e388543b27915340987892413715ba901184420ccbc9202031907))
(br 166
(k 6 9 0xc17ab8384d072b1a497639cc1c948c17a88552f5f6f1162b22c1c4c016103c3225ad818020b28c4da40ca533f950112a834f02ef8986030f52f0d)
(br 168
(k 8 12 0x27878192e108297a88052f5f00f3914d3c29d19ca060aa2078ac458ed93c169e14b12f82f97072304ba626a78834f2f0038fb80892069e0986207014d004063213c5117d53c6c492cab8a34e02032f970316f100f4f6c0c989b60a5e1080c2a9d8451b5b014f85014c9071162639c3ee0239490f2aa1eca2aa72288281c6ebc20cbc933ee0980300ada4db8931600dbdc3f2039c8fc21298de7b6494554c907011b4f0f0d)
(k 6 9 0x349f83c3401b28960c45e7e0c454ed94d429b98260db6e0cbc005e4b1cf2f04602722482a021931655185))))
(br 84
(br 179
(br 99
(k 8 12 0x11c7ee10815b5530f0a6213b2d998e21562432ff656571955a29b095c3f72683a14d3d8c3c3533052f174c631e58ac332e8a30a01e429e3353ec58d4ce41f92d93d4198aab431ba8dc6712a68b00ab61156cdc0506a2b5f744aa88a2bb1119fb8b487985032150f35014742d89ea32aa0b6e2195f305633104a2e31874fdc5d162b6c672156d43fca2b1a68ba0fe56c1fcadb253d8c3c2685f24b65619a7e9ea0a8fc8beeb10ab744d2f73b37c71375b3307)
(k 7 13 0x18604dc52c2f0990ad842371a42eb408456a60b9a89bf8cd01cbf4792450fd6ce30ac9a0e0e98cc43f5f3911a4210709ac6623fa0c60d5aee37805ab4ea7a9a8c861bfbab4142d90978a62f085866e723f85e19ab0ed34775b0771a08073b09a166200e66ef162fd61))
(br 159
(k 7 11 0x2880e065a65c0cb4bd8508e76c1e260cb4802388782cdc145c0289a1a934641c4c0b815fc288280501071937005652885b0f13bc141c64c474190041900838982c84c66ac1d488fc04dc016923)
(br 154
(k 6 10 0x23410c83292004fc326205eb4322d8234fb013f6903a17216180a999d8640bec99add333f012f05c1881c75dc17ccc6a03a9d8c5c150622a6a2b8e47c0c8a8141c744602c361)
(br 129
(k 7 11 0x630cc5c911d01e920ce7506260e29624660c81e2e0e0ec1eb56078cc11cd847ca7e0203ccc47630eb7828de630b8631708a27b15b8ca1ede3a726e3782982a888d8d0a0158c891f2dc8c0f3317054ae0700ebe622407bc145f30b9bce474bc0ca883f191d31)
(k 8 12 0x5e198a85b0997833bd38ed9c68e2e05405c70a3b89b3f1d80b0c5680b0c1f713054dce40b87404bc331a82d80a58d4741dc61e42874150de96241742c182e30c29c8620e83a6826a0946199db08b81761855303e35a1b81dc68203ee0d5a07d898c885215de8c07525dced861261645843c2c0bb483b170703ae205c3abe20bb88f82e078e9a8983503d293413074c66e720f93417397903a2a0e8287c1f0ec741c3c1cc28613b0261e2f591753017f)))))
(br 92
(br 154
(br 117
(k 7 11 0x476f06573070529615f1ce6ea8e46078733511a3ad469d798bc69ee8bdcc1f73acb8a6270f630b7163b1499868574b15dd416d5c9e4e1382868270504e3e60f4fa72a41d96e7461774b16ccc5930ba9c81a8b096faef08e96555b0507c4d41c74068380f70d1d58e2c3188dd48411ba8963796dd50435038c9492e1d064b65628d86ea4b2308c6397335717)
(k 8 14 0x742e4207732724d418cc041c4960a88c04a66445d084d7144852460cc3cd122a020ff4ceb42da41d01d0d9903b33be72118460f178303d6a2306474a31d8992d80af8ef99046523b01c7172b0148ee5c5e62e39b9c540403efbe520232054462d8694a083b01104e5194b63ee025332660e13506c607eea999390640783cc958e988073b3b8020fa2e243ba5a0403dbba9d9c808d7c045d340707d163f63bb182e1d573361))
(br 114
(br 176
(k 8 12 0xfd43315af87cdf0fd898973d95a155c070cc4c4d1f0cc56ae9ea418560799af87c4cef87ec4c33573f18126411664040fd8cce88b562748a0cc160405341c2308a029ad2e3290ac194cb88630f878d2579e198ac7f58602b0dab26a0a642b9987d854c01a23574109a69840e8c350a20f390355407a98d4060a268052f30f0763184074d1f1147f50e8382f3475305e79e01f3c3dc3ccc210341cac149e4142907b53b)
(br 158
(k 7 11 0x1ec2620ecd43ab0a8828029aa38621a511f900d1f975e11321f62b8c68cdee288fcd882b868e9475c06d0662a20755c0d065442a6322035542a7602288069de083d8c2703d8c91571d39)
(br 170
(k 7 12 0x4e8ea709ce4270d00c259d4e4bec363304e5739034ccfc499df0f506c7d3900e1ee1a81c4f5e662a1440c4b28958290d331917a2a0293852272bc00aa87b8df0129073309c990c8395829071f00a8e0d03b010500a767e219070bd3b3f139630f)
(k 7 12 0xc544575d0d0ae1a258dd02fa01f6a2a32847e5cc571341f1cac8c02a6a0a310fb509afa1344d1f341b980c68c76dee1f91d52201dd4ec05365c0281cec071f900e6229014c9073b0114c0eaf390f0d630a17309a0f2e460ec7ecc63f10e68f4207b8a45f3e713432c72e028e60eb50be7062f9b18a4072f87ba7805350e33bcb14a982a0e27af0f0d33))))
(br 159
(k 8 11 0x634af8134d0717ccdd25b9869dd4f14700f8e14414621e31f9c1caa89c3f96483879980f2b8188ad21398a38680287b28d4a25880469188688d1e1414db9ba09a5c081181a59622369470ef5f050141a0e1e2e00554290d0340c0cb281aa9030cb5e10bc9b8280310a5ab80682ad843321441464c4098853dc991f88214b5b5f32a40a2dd785edc1967cd543ce44c878814b102afe96e2e73b741dd6f844296322591c05550f071d)
(br 129
(k 7 11 0x5b8371b419383a6305c3a5e146a30a008ec74c41d070f06f01ca60dc6ebc343d8c06f9d7ccaf3e93362588353dc1b5f34b0dd3a7512c632fb99b707caf630f1d390029e0358cdd27554747dc2143e0c6fe55118cdd154bec741f1119bd05d41dc3dbddce5b83cbecdc0c8e8b63b7107482ea11a24dd37564641d5b9d4b03)
(br 119
(k 6 8 0x66a6348e4d4391f132713b4181a234d070631183a68039d869983a6ea7b83abe6038c6a61fb706b0a318bbc9c831838980a0e8387b8aa06a981f2c071f0f01)
(br 109
(k 7 11 0x17b18054baf98be474f1336f28c830fb850bc0140de51c5c15c0d3f4114a29a0617c4c207465b8b0661f6199aa0746260960e368300eb606521a074cc4d0e834de0617c4e22603a307c1f035b05ee3ee0e87dc0c36005560ee32fb01a6f03dd290f)
(k 8 12 0x31a68e4188196a634d01c62736e0e8cc31a68e5e45a98d3431ab8c40e06038c4e6dcbec752d4c69a00e76be6662981c6273ce5a89ec6331c8263108ca40f7431988c95522c622a6a2d7146f552d4557c510cc14b8ab58f143918aa8523115530af3b149987f227ce4b183878c20ee64a4190ec4d7199130a4319881cec31a981ce4039d9996a1499a6808b65913f55c63311c432521c5c6895903cee319444eea01edc4e5eec27617b81e61dc4ce9ba1f77113034b)))))))
(br 100
(br 154
(k 6 9 0x5e040ba7ebb52c0c06b186ea5818b803173f5d31842318c345e948b818c662e6074c40e8081d014d61056231704b0d0b87bb5c740d5c0305dbe0201cd83517832f)
(br 159
(k 7 10 0x730734831470d1e48e570ae06321a846374769850f20640d2d5c548fb80101cae32e2960c87e898690cd795c0c82bc9b8e80fd52f4c14a5b98a14b57031e48e6e92c744b810143c4c028781d4b570747105793717)
(br 129
(k 6 8 0x3e01918ae0bedc8c5c038685e2f6a3751c792f0343d8c0313a062617da44bc0c872df5e07b195c0579371d)
(k 7 14 0xae17bc83c5718c7c8261bee20a4d2f0182bc4a9a454471a91f7112c203750b78507b1c087e0301c3cdc1c8e83a9e204606ae39ed38cd20c8c6b606e203206af0a318021985310fc6109a688b731b85b71079898075b57030f11843889b4837afc97c46a3b0503a268b690bf55c0e252c2f88f85f15348c591283351065e1c93712c21c87591893701e2858918c071d4d13017f))))
(br 76
(br 114
(k 7 11 0x2e86806460d25646508cda1731a4532e1b86f5e578a53c3c34cc008dd730065d343757807014f0f0d6305737054c404d30a148ae0d4ed860361f68f98b9161690a4070a8030d318280ec2761fccdfa3637215ae3fd5791011d05b9d80b4807c7ecee840c06e047e5460fd807011b3b61076023193d5464298cee6457a13717)
(br 109
(k 6 11 0xdeee1189e0e020756c4d16c3446020840e1a23292f472258a71218d4c84469ede0fdc42103de8b81b8c50819782e6313f43cbd0753de47b0046a1e792fb22c23388e20a0701e737)
(br 107
(k 7 10 0x378bf5dc630b8bf407a7b78186218d4d63121890a3353151185b630788c41c0401d2cec319c8361f22fe1bc6f917705c25a7b78183f6330b98c4b1fb984b8ec8ab83b4b01e3b223f4f0125)
(br 101
(k 7 13 0x5fad23101472078390a2914c0eb613ed2d9631af8a4fda403b198808639116c853b377f08505069d81d296900783808e989580f634280105148e81d01fb051db73cf39b82e5e421c52c170e8ae2d8fd3c3404172f00ec60fc1557011d3125)
(k 7 11 0x16c6300ea1626457fc3c0ec8bc8c60ac5de4e5448343cbec449d96c42c4c8f380869418ed1db4a581d9bc352e740c0d81817032b04f3ff03179283a1ff8526f1b030cc3a5e42b6037b40d05f4c0d730f108c4d2da24353c0753c94711c431a9c4cd8e2521ad21c434c40fdc48bec0d0c76e7921e737013f)))))
(br 114
(k 7 9 0x144159743415802078e462b5a40a814ec06151c004ac8c970529e38c4ebc3c34ccad1035a011b0361fba307eced2c3b0478e851fb8304d611f1f48c4ba98074f90f330ec03a32b131701db24b12229ad0a4053c48809af5a1d8852296ae009b8448180534010cb886a0199131d)
(br 154
(k 6 10 0x2440c0755e4404171fa93cae2f8300496910cc4617839900415cbd5dc5b0ae7fe1fb3b0103f6e64f0755c0d2c0eabc8b08031707ec52e61a8d266008a4753c832f3f)
(br 129
(k 7 14 0xe81c885f060e83a624897cc83e20e9881b0116a1d1b27ad8181d1980979f8b69107d87f2da980c29010d0f893a011d0de66378e85c170ebcb7b81ee19d78a41c8edb872f3ce076440e2bfe3b3e60ed79e56c1d29dd06203a30661a1f10053a991d5b07d82347428023b22962601f7d3320bd79eb43f0103ec68809d89b013f4b37)
(br 159
(k 7 10 0x1327e0213219011d310a41d914184b5b03a3223013f0309b26d2c36b63b013718e4f14713c41e13c3c9e26607da8686a510468ed30a12c79dddb23a04225c4143c5c388d323de35032b6061d8f2579101cef055b011d13)
(k 7 11 0xc4660c2fd0bf6bc2fd530760a6ac31317427378e8336a04da6140c1d118a6030eae80e154a21e636a0f29e57451a82657531545115318509edd4f7029055313d7c29074f100a6a5f0529ea60a53c1c3ccc040b8f8f207d879a80d448986e2b899d88e1798435138591017f))))))))))
(br 176
(br 100
(br 204
(br 129
(k 6 9 0x471596a130ea0a9257030b50f1f74d80a3a6e26c3c37c48351c2b2740c7634eb06f122b1fca84c158683201899b2f03905e70e456069f9fc80f1f8687c40f5ba9476f42f54909)
(k 8 12 0x16a57205249b370dd954d80936065e22d36060dc9b6eb3d44cdd49034b003635701ec61bda82858a9b19c87e589c82fb495e81848086804c48f88b893503f5123d26885531a9c80bf84083f4bc0fd00d0f12497dc480a326e021340506ac56dc41fa388973a320fa2ccf4fd013cecf05fb604b7ac0cdc4818408c8687f8d1d1444d9f31d80219cf2748d25cdbf8716dcdc0826c68e79c39010fd89132b014c147dc04bc1f80848532f048ae9e604de82fb571ba4b0529490325))
(br 220
(br 154
(k 7 10 0x431e99cc259d4a5241d034ac22a59548d5c0c5503c4a7b614d4e5ee15d5954141d00c8c032b572f03c56019565e15d2c2b01baa4e4857df0ac7aa6fa0e8d5541c29b2405470fd1f42bab00afa32e49a8210f08d4eaef6ea0fd40e041ed5c0c5f01c92bd0f70f5509)
(br 194
(k 6 10 0xfe218d01d57211f29d8a190381eeaa20ef41d137f14e5ee388af3b3f92480f53953debd8a70edeaa908484fd0dc272bce098891324809d8131b8081eedb2b81c084a9b8080189137f2b)
(br 214
(k 7 10 0x1b838c6a602fe00c8c408194d8c2f40c042434179f8577b025546311a581803230758c0698cbec24e484254be5c0f1034e42f904eac0e898dd2cd20bb6048f48eca048bc008c834bec814b572b)
(k 7 11 0x1030013f0190be8024d18c524dab818682f0115c0cac375c50bb617b5eb11d571f497530bd36ae1594dd88d3f1c9f4470d1b60a004bc11ed84a281bd59a4255cac2357ec4553cb857b65e6ea383fdb095395af308f762b8e83701024571d217d04c092111a3e63bb530d395970d59c4d03a0776428752d5c3411c3b2b4a0a65f2b2e0ea541d4b572b4f7))))
(br 212
(k 8 12 0x420a6ce5e09215ba8e0482b0fd469d51d3de540468e42fa10a98038100c032f95aa3803810c75e468fe8c6ae8e9ee1a085c103811a450ab87f6351cad2c2316a42fa2696a061a07e8ec614daa985226cdc5e02238195dd8526308501537f03fa5f233182453b50d07203235a8248407b93f79c6515d1d2c178244c2f37952bb70619b07ec22f95010e456420ad2412521a8ae530fd4087211aba584227ec58ea028d524a42357550325)
(br 228
(br 154
(k 7 9 0x601e9855970786503390572e25a04aa1e0e920e4840501076aa061c9d63ab882ed9021aaa87978aa00e86dc00cbc7e0bb629c997f5266dce545a7baa878482b49004bc1180b08561217b83a964b8243a23550357)
(k 7 11 0x370dc3c040beee9417ddbe8395395424ce1e0183a26509b801df8dc7d6a5e1543c133939c0c26dc842305f776a4da845e178e8aa2fc4802c30dc84e473908184db8687d1c878370fc1177b665b50bc094f70dc5f76234bc408fa8992a6e1f4a01fa5e372101ea517aa04dc0477b3c04570286e1e122612d7dc5ff27ef38494b8103b72b))
(br 154
(k 6 8 0x92249c8b55f03c4a63901fb2a0bb65e5b80fd4082ed81fa1e1209606462040cac63ba83f4c7810957)
(k 8 11 0x3eae01fa5e032a2908953078f81e6a1a87c1f0f0aec20553017f029b70243c04a896e6f2a021495eec0793f44d069500ca423574b0d00606adce48c571f0060b6a2b85e1d7d07f434a65a87c6895b712b4a06da87849080e9b65e04a7bd2ca8370a71b5efb6006bf2a710a3aba582fdb2bdd84aa840b4b9e22405620fd109d86e2114b1226fe15c0c27021e53906952f1020640944bc00ca9b828370d224467f13393ac8314b7b95e831497d8767f9509b72b))))))
(br 92
(br 204
(br 160
(k 6 11 0x5206b320a61234551082869d82610d193276eb8906a0ae3469e8762910312264681a0a42560b63b0d7101a43ca4092e740c1f0ed020229234521f034d)
(br 220
(br 76
(k 7 11 0x2f511c12dea4fd11c3a0591c12feadfe1291c13a6148096f72f527e8781f106b88013b892fb05e25d30940190bfa8eb210f2f5224e25f60fc4deb46309d85e7a84a0b012fe62f0ebfa817a6024bd46eeb0f056037100277125f61ee052077605cc816c20ae16762901df)
(k 7 10 0x3287425d33ac3c5f60584f7e6404e99d61f70f07df7c20c480203ad2fbe507dc25d33743ee1e1b87df7cd70fb92d1a1d9b97db8827a825bfdce9a07de5446ee8bd40489efb7fce85f695374bb2f56ff12a820be70bec5ea9537e512a17defc7f8123f10fbb74bb09efb7f807bb197d93f4a395e7717f3))
(br 178
(k 7 10 0xdd04c1fbd8b09d82645a3074a413eb13f52a38898957102f95fcc1da8d2c4551408eb890e8136f54a86a7b9fef38eb951c4bfe5f66e05f6ae1f0300d3b2fb010063f64227a8c346024040ed8b09d85841032975)
(k 7 12 0xb098090d012856f50bd70121f0b3702472552679c4b0ac130202432029955d7024095395204c799ca0821099901312048ab0ba928098f3027ac552509404a981672c61355415af8128d530de7a4d552f91369e7f41782e553df9c05cc8723d15f28162f50ecbedc4dc024bd43b2fb0104b32412918ce3469e81263390b1df12e32ed540c4c9597601032175b7))))
(br 220
(br 96
(k 7 11 0x3f11aad9df28654bec0f37c952a28edd02163ee1043c4a40ddf583f10b0bcd9252f503ba116e76c6160276494fd4250a546163ee0243c4bd6dfe1785f5e60fb8fe260fba0878352f994050f0fd55c6494810947eaeb3f1bb3ff0bec2fb208780680838241a8481d0494078fb98e3b3f501257253f107e2774216408bc23adc1e0a2dd4c6a1a233f1bb75)
(br 76
(br 120
(k 6 8 0x462688c2431a683881010dea8e37a9281dd89640dd8560f1e8deae6160ac408099838664d09259900f0f733159ba250341)
(k 8 12 0x2fb094214b97d91607d0f72fb973b0b6300f219930d04970798d5e4b83c3dc2d3f4b76981c97d8cf1c25d36fb0942fb0b973296e0e839c72fb19b7d84a17d85cba7b84a05af80642e63f62043f6020c206184ec04bd4184ec0408cfc5840c7ec946f51f88dea00c74fc4bd6ec15ad85f75b1d8184201c34ec05865f60fd43f54f5184fc60455a0a641fb61a31540e0127eae73271863b70761012fa3d07b8b70973a13b0b57))
(br 166
(k 7 11 0x206ec16ae30c132a17b9a0e5f22a7b845cd1165cce161a206ec479533c29cd2065cae9ee0a57ec632f3608bf6ae00a0ebf6ce318c61f201d7ed827b2e16a6052c6a629e682317ec1f4d82ae4a01ca409af802dade80d7145296fb5788a58af932cd070f70bed12a116c7460f7828e25b7b570f)
(br 26
(k 8 13 0xa6090b024dfe266a8ec0c4b4080a685d82c3dd3f43b6300f2fb375d82d5ca32d8ee544129e50a44b0fbca89fa29364961f7958ff01f1a128261fb21d9ba52967fe1be262f527e87b98c1307dc2d5cdd296ff9d00f133ff051b7f859fa8bd40be70f7042134f703cdfee70f74fd09ab6099db1896255d8ad8ff28dbfc2c13058fb8260bdf17aab8564d1068c131b9dca80b7d2ec16a601868064a07dc2409b50f2971)
(k 8 14 0x1765185c680e034b006010f814d0010fd10a3e91f76f8bef55d6134a5463f612c7edd650f39dcc84a0fb858dd2927e9ba14a58fd89637951f30244ba602c7df7c3d0840c31a9834e45f234c6a614eb40e1eaa9a83b5f2e6708586030ac422505d7c8175eae30c076eca5f627e8032a1580e6a0fb849487f2896e70fb84b1fb12f744d1f71f30244ba61b87df7cd70fba340b0e947429602cecdcbec0f70bed5c9fa51ca96a09290f71)))))
(br 212
(br 154
(k 6 10 0x2d2a0fd9ce31ba858754fd0fd81c585600998462b02a5597336ff0613b0ecbd4041599e463f630a7e81823cf3185baab823032a4ac8404aa872553ff00ed40095932d2268484641037529)
(br 114
(br 159
(k 6 11 0xb52d411d5cde2dfe2bbaad73c1fb4af3d1822a7685fc020673a0f32760c88953012dea370513437e5070181)
(k 7 14 0x736e1d56a5215cbf1a26aa8c657372359c212fa389b6b463a831dbbad48c66e2680e7aaa01c69d8e73a89b6adea37817d28c333b03dc47636ff13495254c6de267ce0245f63b7084be2f90d4435e8e1162c635f337512a666e2f8be9a03b50d013822842420cbce8c1b419db1db8e7856707b6ff091485e6609bc5e6a21518d0a1097c902032f37b3b05e61200a7ea5e6c7468eb553))
(k 7 11 0x16a82a6098a4344206e1a660905636dd470cc0d298ccbc330914c330d234ad1d3de5414a3857022154c6681af7037a899d82b1310d18560d29470061a2b814f74b0660ce0457474f70d18c2901daa98018119eae8e577604cb57386f2a14a5a08751bb1ad6ed4c16a020e31a9a68b5072ec634b53030d01fbe718f740c6339210a4214b0de543fab4c7eca395e72bb7)))
(br 154
(k 8 12 0x48aa155a6063495828aa2b01aaa660e05202030a4d6741ac339970231a81828661217c6b3a0d6198ce734350e41c018283bc9074fdc1d2d0258b15926601812320b60e02091accaa878c307018065ea1f703a5ea07f780754999543e53dc034085663a919881c900e326607465553dcffc00d548c550912d02560799eb92e0f11e6723a01b0c8c0681958997b2a8480361e999f2e0f337557)
(br 214
(k 7 10 0xff4559901676812f95381217d8422b3f5a1012a210aaf5a7b932eb0260b0f6316c3e238d1caf381a04908ac0bc12825f6bbeb03f167c9d85d085e61d02c24048fab4c5102556643d8dd461868c642142425f60b03084060d8a3019d85b18e23e1e20404060b2b37)
(k 7 11 0xfcbb042c1e194370f7d25c1e72560e4841f3185807019186841d08f9cec61ece02d5c0925c54848fea7b83a96143ce3fa01c3e4372e161a0261d85f388233e8c993b0b7563184262df3ca85f61b0fa81255d500e179a07dc5f7de1b99a100d01a0eb65f6021868c1b3b0b370f33))))))
(br 84
(br 204
(k 8 13 0x82bb4f52906e2fbb11b3a7126d69badf11b3a2f8ba43f47f718913eb1c41c624c226a6c3134577a10856270a1846c6189185342e8c2254c4c89216180af54a65e159b828ea159bab87f63391c4377f0a8480ad81fcef43f835fcdc404dc00848bc7f3374103f6ad0b07c9e607edea1405841120ae20244a08a61f1abf8dee46ac41fb12560b133b08b370a6095b2f21036d218ce40f10acc6e20a6e6ca94d9e705f6e25bcd9b978e23b434cfe530de94a758509013f)
(br 220
(br 114
(k 6 10 0xad1bf5a9ea5226ceb120243c7eb07d61b84d7d158fd8e237df4563f79e3f9854d861426683cd05e6263f550d285e6c1573ac3ee1e134638d04ab44d68eae5613b)
(br 154
(k 5 9 0x20cc36102b013f690dd336c9ceb6389d80b0cbcad17a713341308678eef47571013f09)
(br 194
(k 8 13 0xff461b8011f7133b013b5531a826612084f581f571a82b39468b63b5753618fe55ad484243504b0d3f4290bcfc37738a6fead5b05e82370b57f31f7133b7105e3709a9b0c2247ddba266a3f90427acfe42d47e5b8d01a615b5753037072bad80b0c3c415b4a34008fba6cdc0e87c4c215ad4147dd422616c2b0f9d80b0cbc008f8a6662b572b42d9d958331bd58fa6ab5412b484391ec1a0e1d7f09bd)
(br 214
(k 6 10 0x4c1ca351c5f765a825054c1b8380e2fd0909a12a6c30d01180979f81d63049c908520ecdc045b05ea6093b132b)
(br 244
(k 7 10 0x2b97874570901d3b010bc3a15ce42485f457038ae076fb618d460e6872ae121a01e28e0788ed2a5c1d08c255cac2b99a340f8cc07ae995d7ed9c09c7a9fe5cbc69d280f5bd078b9826ae8e05e6f6aecd0953)
(k 7 11 0x7ec30e73cfefa67804ac23e783a064fcbc04331c8481b9d8082fa50126e7242fa1fce40097825141d678ab051184ab9582b2f01cae3a4715c0eff2159ab0c6087ea37a9fe9e688eae2b87e8a086c4e76c24345aa374cb573099821989f2bf6ce6089e68aa79705b012bdb2f1a673dd470342d8fc34c37a28c7e5b0528cb63f0d710953af3))))))
(k 8 13 0x451c8288c8d04a0c7e39b70073b0100989a5024fc72423aaa44d52aaa346e16fa16e5e6506f1261470c276a30b8517ec1799c8052f37b476308220a7b8ea174a1228a34e33d11c127f6aa63a817e97ca38d34704da9f8a60399c09b5014d14ce40706e420b1fd11c1fd4f70584b0ccc34690dc843881c51890dc64fc3f9bad889373b01144cf739fe8cb65081fb1276261fe8c7616563a55a120fc843b0ccfc04bc0ac04fc16d21a87602c36125)))
(br 76
(br 204
(k 7 12 0x6980330a58c203bb5701597a90dd9785f60b084fc246f726eec225c404bec166e00eec7e086ecbc120183f69048083b5f52176cc6163617a9bdd76081892b048097d82cdedc4ea346c5e17d8fc16120597fc1f2c302e34de9461236ec30b7aaed5c01dd8fc7ec121c57a065d94876a30b1b26c388097d82cdd1c2f0483f696018bc21093f25)
(br 154
(k 5 7 0x6c207ec040615da4a3024ec0c2e842f22c5207761080109293f)
(k 8 13 0xfc1fba16e8660181fb0161470c629419fa9423f60a4068e376e9608c23b1194c76e4200c8c01a3b18420101998684680d1d8d4c009b8bc3315d1c0caeec00c73c22fac4552f9b717a35af076065f28e22c425fa3284eccc346101811abe3a5c01ea8df6f8409a503fa572303fa0e5f67b1942136e00c8cdd6304a3be91a15c6d070a2bec2a8dafddb81d9fa979a3b194250c184a9803ccc68026e518183ba1692b0b)))
(br 102
(k 8 14 0x448122bd71b8dd0e97d46e8756dd26ec4f5f387a2b37b71bd45110b12abd6234743e21c774516f540c4f381e1d374717a108ae14890ba30ac570b3b149d20fbb741713d60f889fa1f737ac48388fbb76257d79c0b02d7d405b0cdeb8723d0e312566fc21541472510f8c27f108c217fe8c76eb890b8d03b5f57585848051d0dd8d0e606dc055104c495d280607bf987c47f610061e2c317782c35b0acec025141a4f37108ddb5385a303ee1eddeb89b5)
(k 6 9 0x5d86f512ebab846dadd803b54b264c212e995f5c7ec0082f5c240fdd8a44d9f81e26929011ce8e0ca36942c6c033b43f0f10edc4042f52103f764b0b37))))))
(br 168
(br 124
(br 179
(br 119
(k 5 7 0x4f078283b880769214390f098b00a8a309554c7116c7732190701)
(k 8 11 0x311900c1d215b1fd1d4679a198269d56c05543c21308420601806e201d88095b1790828c2032713c09af198384203005121880ec401ad89e332f2105072310101aa82f014c8029a154014f198281d4f0784ad83c7d9d804cc8589e1d87898091c4bf645511b480fa82ad8e232620c8323f20ce48328a3ab656c760e02004d312191448222804623b055b033f7084533341e0e020284f90f75035d))
(br 170
(k 6 9 0x1522672790be269e13e9c029d9757c012dcff4b70ed3d7fc1e5c4c85976061a412bea73343b4f070129c695f01692134ec041e5c04afa9c1fd66809b70f391f375)
(k 8 13 0x531798289f2e0080c3b210f5125c210530af8b72bd2e9e1797d40f102c1b3a885e33d459c58e7a7d399a03dd5846d99c5f714ced3c4c87b87d78280124a799e5c1e1455278cd19e5df4ab3099a03620e335f41780d8af9189928d842c30e7b9cfe260ff4057549378b7ce74a74c39e060c4bcd9a0aea65e030cc5797071885303978c4fdd7dc5f0195e33390380a58a3ec7ef2e63ce1c81dfc19978510f5912423d10c7942f8991cf013d)))
(br 100
(br 204
(k 7 11 0x1dd9c3d44be1243d1d0a5380a8e23bf8ae4a3a19c3c2b8e405fc3ba48025e4a7a03d240bcbec1ea24b2141f378207e8ee604827b7051d0098bb5072268e1f5e1348e3a0f770371db703d051de1970d)
(k 8 12 0xab2e4b8e9299c41838255f6f0724a3a2a94492146bc2455228fa029cd79b82f55250d0f05e005a73d252f301a25753b8e8fe906856707506068bcc3b82094250f71d42bbab82f2509774cf2fc2108773d252dc77250d2dc00a68ee970325570940a230bb3f5770bb5fb3f56e8127f5e1a8e01c045f2bd1dbc5af7802fe03929e829bddb80e03250064a47af1451445d78370597b50d0f73))
(br 92
(br 220
(br 96
(k 6 9 0x4a179a9a784a8e0a0157c0492a3e681607ea5e69e17e6929e82f212301925059f884702dcd5c3f102dcd3c0584775bb3f1cd5fb13ce6cd2f0d)
(k 7 10 0x16184e6242505a68230e908a71d250ad4f4fb2892c6e1a060423ab6850731f33b9cc48039280857855d859e9a20e8021ab6128746f17ec3a1a8f760600905761ba77cd0c65c3494034460261910347101309d85a6ba84ba7a889ebe4702cf412e9ea67a4a17ec14971fd17c2f531ff45fb474cb9845d502e64bb2da9cba780b3b065764d29cd0d33))
(br 204
(k 7 12 0x9a12b7f8dc00868f6d47311f9c07a79b80087868f6d41b8e8943d055010f0db5973fd184616ff0079c2101e8e07a7869bbb8155357ec345fb3d428850d0905fe850d1d0627a4a1e8010d1eee87a5e62f8f4010d0f00f030f71d0421e2146c1d8587b9d7837010750a01a1eedee1ec2ee9e0f98395fbcd15ea2e50f1bae609ebc3c342d8183e6af0f1d4775)
(br 212
(br 179
(k 7 12 0x4a9e0020792a7cb9fe82f239ff80fb87a785c180b6e845d53ff265bfd3c64914ff4c9a9116643c2f987f414f68e66de207616660d82ddcdc0f0027fb2e01e163f201e0a7602676a22c4e2fa7c9143c5fb0febf6ae1fd0483f21d809143edc00ee800879d85a781f8ddafd95fba0c44f5e1e8e188ff162901332613b2575)
(k 7 10 0x2d43d4425c3edc4b25c3d3c1c09eea3a9dcdc3d440e54d3c773a8cc751ba787af8aa1282103530f1042ea2ed7eddc660a3b8615fb0cc16c55e1e8ede2797c8e2f9468e42460be374f0b001b70b0166e0a47616ea9ea61540475b109c9f20397ec4cc7f1b853291397dd53c33b50f09e1e2a93d4c4f39253d))
(k 8 10 0x1c90a1db712ebe09a0f2e4613c1e15f44bb357c391d2525c4a25dd4091799e68259704b2e0cc067f4ffc19cb9b805a6807772e85754f0d1061cba99c974f0700a9e675106ea2739d46ebede738992641c736e0ed7c7f01932760e579ca7ba8e8050101ccc55250cd14750e4dc2733af0cd2e3ff004bb64e9800a7983e68011b0020eb732ea0fc8667739077053b01374f0d0f))))
(br 84
(br 220
(k 8 12 0x1a214e6241d07f49e1a9a0c45e027a02f3b01489e8fe5c85035340bcd5c04f40d0bf748926810dbc7f9fa7cbcd83080a689b4f3f1ba3f1798123a3fa2fd8bcc4d1d036155c4717a816521c83427347cc0c404f4308082d34188dc04fe5dd447118940bc5e69e0acd0be5c27dd87b012f3d531cc3ff4ba99aa3fa0b60ae68e34b8c5e1784e68699847cd0ce5d8bd3d4cbb4705094e317a99e88c2f0bf5419470d83)
(br 204
(k 6 9 0xd0e87b6a0b51b1b8786818ad809ecd81a3d0bc13b733f383a6e1e8621b6b2e1854c1e9b9a40d31010124a0dcf4090d17c76dc0f0fc1e1a078ea38f981db79775)
(k 7 14 0xa4121ea203e5c1c298534f0f510661e0dc8497534f5f14c3e60799a3b78be0057c8e424617c2c17d3cd4073f808784b80839286f13148bf4815a98228cba780a99e8660f033aa534f07f2668e238f61e1027fad54f23c189e60097a824cc330782f70cea94d3c199fc9ed1dbc4ffc2393dccf9c027348e6697b51372e1a80e9b015c404ccdc1bad904c2348666e6101750d)))
(br 212
(k 7 12 0x13d44572789e1e0e0274f530a69e1ea202edc30a98853c1b829843d7c532ecc2bf61f5155ec5fb0169e1e12912212f9086c47cc660a8ede1ba8e1623909185f14a78762787a09fc290c2893b010b0c45303253d00f1b0116e238d809fb7401250039d808da0c2c1faccb8c3f690fc0c770bf40c02c2960fc04c2e305fb0662008fdcba2fd03bb0d)
(k 7 11 0x5787a881bdbe6a5c1ebe268c2370f470176e25094774f2f30965c0c29ee36374f0f3d08ebfa23dd8574704a6a5c0aa9ee363747081012643dc6c5d77021138da7bd7a7878681b1b8127eb60dedc57470fd3eec1f929fc1fb048be4f238d85a68578697d3c13debc6c6e8e1e3a037843906db81a774f85))))))
(br 160
(br 124
(k 7 12 0x1786e680397aa897555f50f4a61782434cd9c18a887c427098272f82978071a7a19873970e6e10933952348d9b0a20a3146cbbc833004425e2289c0c14218d188310109caa062340a765d0a9084d786878310aa020a18a881fb809bdc14c20f0a00c020e4661832060c854d403331895e1f53c400d4e6b7d8261ee1784f841c3f12adf6af3c92295e10f1245191c7090d65)
(br 100
(br 186
(k 6 9 0x1b5e0fd11c0486d79b812a204a0e46851449625d8e0e018ac14126e1a1ee00f3705021370f090d79)
(br 194
(k 8 10 0x1226e1e978a28d1781a6f36124267a2a9451a28c0a5121090daf23451036344c249e9787a04c1434de5c5f1e9444f31e82f79519b0567a1484a013fb00406561fe8d337161b5e234aa5d0d11a9bdb138a4f4718fbb745e008a66d465dcc0d0f6349137053ca995101aa705f82a2f206e0a8d0dca2121b5e7fa28802c8bc9b8431a14e51137914cb813149e91a139446e8d090daf5f51f3)
(k 7 12 0x1e835cc1e97825e43d068f9afa812ee1bb1d0a1ba34953c8f31a4a87e8de6c09ee93c46e86bc894dd00dd36f54b3fd0529e205435e44b375e0ae951a5d8943f49637777312c0d8d06ef218824218daf5f50fd46e09771f347)))
(br 92
(k 8 12 0xdea96dd07f43b010b18e1a3d00d530385790f41880868518507c267a02f5c21188086bc8781ebc9780d950267a0632a021af201f795011286826293d013d701462021a07c0c95133d795ff0f970bb0c8bcac290304e122f424035d050f00499294d0d0a30a00c0f350509e25e17de38a2a970878486bcb28cd53025452b60a9e2ca02e2cc30240657343409d4cbe0a255bed5e8d0bf8a27090d0f116950051c04ca9175ece1a09cbe7a099965f010d0f7333)
(br 84
(k 8 11 0xd2090dcd0bcd0a1fd2166c857703c40f1db0fe8bcd9a668e1a6269b9723409ab43424cc3c268381f0a098dc620c9350a0e1353c400885757a1e121aca2388d130f0370a468dc3e6c477701a9b1447a0d130027a4d869b87cb8371885154b843c243595e40c4347a1a8f4a3361e549441fa05c69123d159a61e1087a15013f9b4702a9a86862e35138cf43e5c04868f44289e2456039ea3bb8db02c24db284259c69154251c34719e80161b49aacd090d0f3373)
(k 7 13 0x6826098288689affcb81f15104cf404908a470d7997ecfea261a0bcf42f1c35e65fb3fa8986cb85e0f885105468689e0afa813179e85228954041b0a202dd25898debc8dc10d9b0f0099121406ee87899220789e0afa86904868030a234350b833631c350aee8e146141781e6e0a0fd3c410c8e38a97f50f090d65)))))
(br 124
(br 170
(k 8 12 0x5f69200ca933221ee006475c692443ee0226468032b46d280155253fd02da7ba3cc95242da449404551a4020e2aaf803614caec3f126644078401c9524d2090347a07014f4f3006926180d840490cc80ac882da4064488cc31561011f3750610101a587d6fb07fa5e6f2aa1637aaa3ca8d2801952c9bf2200227be95027bf229f23fd881e48979baf0b28031904da42e81b0d241fd84cd56fcaad861d74a81e260392b6215493b0133)
(k 8 13 0xd2c301ae8682683d401732b5108d3f1830fea2bf6289784cc19f8855e13f9757ec011944c4f370c197b98329089cecfe04f5fc2ba278a8784caaaa7041f4e627833639abc12a4a447cdd4a92789e9e62ae08a2c17313c7cc0c96d7422ccb985b5d398f98afd1f708aabb383c30654b0453cfb84eba73e165c70d09025c95741cbe461869219008580619009785ea617f04054b0f3d33))
(br 100
(br 170
(k 8 10 0x3e64f72b5d8049a53de3410bf81334bf958f987815a8e09dc0789593e562caf20048b8277122cf30f1de540086884752b4b1f34715417f05e42f87e8f9afa807ba583f584259c81c550d0377001610340c7cc2f85724035517d52721eeea4a0ad2cb14f112b0af205ea6e021cd88304fecbd4debc3c09024bcc0f5d80296ca12dbc45109af5f500376258947cc0053e43d94695d92c4b5eea01c042d81908060f72577e1)
(k 8 13 0x1ae868790d25389c0d2c03812c41f3a704e1f5e6eba1a00434fe8d0f83e62903de4acf4006961a0192e38bcc4b128f98a1bb056a29631c0c95cc8d1c4a8734725230812a81929c201bc875408c1e1550325c70a737288a2e76e29914c72ed384e5eb48372893bdd7f08786848232b12e70828fe46560e0f99fc1f3148036505195e4acf40185540ad9c2f6027a077e10701204654b035d0eef209f843c0780865e12b95090d85))
(br 92
(br 220
(br 166
(k 6 8 0x2c0b2f302c5e6a14f104b5b004ec74ac2eab49954838e9280fba78853429601ab4035d17e8195d569fd6c250be1f23d0b3b1d0f)
(br 96
(k 6 9 0x1e00d740f4687c567a4a8eb5fbbb0599a58bbf1c948d1c288e60c92a3918017b0829e20f2fb4a818bacc8b6324a1d77cc1005ed34a3190b0d09)
(br 126
(k 6 10 0x2d81a384d078084480ab4ec2c24340040c121a0ea8e064a46038ba0ec2c2436143b05f1284e1ac2761e06884e40f064844a1d805255b0d031d)
(k 7 13 0x174344609a9e21340654a70f0d090035d03c243494bb1785d4f90f1d18e1371c13e3b9858481a07602167b0a00cbd44a2477c2c740f0277b0f0902c0af4c2c050f0703d1cbb0bba6160f0d8503f517d9bd77c2c2fb25878ed784f31c2c1e1a0243614bb1281a810090d6f5850b4712c5f250041e1cc2858e8f981e50a5808c04adbd6ec0f256575))))
(br 204
(k 7 10 0x3a1e8741f214f43adfe408975c03c34243a6eca4281647128e803095bfc75bc4bbd70740786849bbb80d0909e7b0a00c162503ddc0a858947cd3c741582413bdae8687b3d18576147707a511397f87b0a09d1427b10f1f31d4775)
(k 8 12 0x7ae8680f5104a03edcdd94079bbb80f25750d090ceba02cdfede2370036eea15eeb6e460f0a07998ea1c868ac773a8780bee86645f03fa2a0052d7f142751002413ff79ca7b879984f2aaff872ee038547787a7b81e6883d3dcffc9907eb99815c900d542b17c3d3c6123ce5c77a78f99c85f0a8799ba928e80f0461611ddc1812afd91a15dd1c253301e66dfe07aaf58bba383d0f33370554f3002eea212579dc0857ec8eec851185a38cc471740f090d257573)))
(br 84
(br 220
(br 166
(k 5 7 0x2b12918014b0bf4520980a99e82b4f32c4a9bf6a8560f476f104aee012f51d)
(k 8 11 0x48e87f6099b0013d850e84283c3424308090a128e02c245fa0358407bf99b808e8f9ba8290c9e8d246104df238c8684c1812afd9185fb508ad79175ec3c34242b42436142f8342fd03424e4ec913a817ae2f884de242b58494615686a68ebb8735089e25e5387848567a0bce44472923046560288c1c0ac0574174ad3c4a70f090d0a42b013d851dc0d01004ec010cc881a2b1dc05090f4f91dcbcc89159540939b11d65))
(k 7 11 0x12012bf68577470943d0f3303c1283ccc1c51b0c8d1c23512345585199ed283d850476e104c36e1a12118f4cc4284a3ba88e0bd43cccdc0acf4279e87a382f07868489e750483084baa38774f1de9401753d8503c2a0c2020c42a023e6ea6b8dddd3c0047cdd51c0123f5840489e08049fe85895dc3f87a83c49f2b165a51d79))
(br 76
(k 7 11 0x1e8293d0061429234703ccc2e88c04468688ca40f33bb052460a4f6142320c0ad09dedc340d42a3848560f330b0092347003a1090d25001ae8680f8093ccee1e7a8e02c342417e804f614bb04e0f0d7703cbb2f365016ee13e6ed969400dd8010b7707e282068122a163e69e5d82c00dda798023e68e1857c4f15251d79)
(k 7 11 0x12f8477329bae8683ba5afd8ee1e7a8e06e02f1f5d37827735c6eca1a12048ba8e148bf427eba9427ebbfc809ec28135dd280d01d71ba5c63a7cac45e627cac5fcc27cac4ae959405b086e02bb771d))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 6) 279 (0x100c0002100000000000000000000000000000000, 0x101206001020408000000000000000000000000000) :=
  (br 179
(br 177
(br 95
(br 129
(k 8 12 0xcc9d025640bf5ddd9e3c15898095933c7bf813df168b248cec783f2489dec495d7008d8c8cda943819653a85a6b052cca53c17c385f523f95903ccb22f85e520b764246f14135685a5efa7e2442d3fd7d27d9c66d48769e871dc32fa6717dd4619c51b066742a6f5944bdb8739f1109076a91ff1a6a90f7439fe94cbd640c16a493609030daca0917eaa65d92cff5329e360180416889b4661d444666dd33fd00c039a1b51fa67b19a985ea01992f41)
(br 99
(br 113
(k 5 7 0x379a44dc2fb1ac560a314ac5aca62029944c7387d46c0f90329)
(br 41
(k 7 12 0x1c54c6c2ac6c4dfc2d6109a522f0bcb64c6d26cbdc1b2c9d80a7a3312aba56389d4b4dc3711f2df62798f0e055fd1780b7b961643dc59cb3b0dc8a13ecbd2f73f9050ff5220d9bbf8c58b29f13022a9592903)
(k 7 12 0xca6b43cd9c255f3a4664209d8821b9b137721484c3e4413b7f91ff06e1bb945836821481bb83adc9f80c6e410d2ea41aff0ea4a8d9f8ea8207cac40d7ecbdc691286f2a19eff4c432cc8986e2ac8a559fc828fac5878809dc92ceb261784c18ba845051f91b3f06502cfd8fa83f69e10fc090d8bc158cddc41884cb43b1884cbc4d89bf87e810eba63326a29721bbb290f3)))
(br 117
(br 120
(k 7 11 0x9312c4ab207c85cbfeafce5896762b01b4b5dde80f97f5d979074c7fc639949e962cdd8ce499644402a0c3e980447cd956432e385e4c278899dcc51a0c38fa9fe96e41128b3db329669e960ac8bdb76a62f5fc1bbbdf)
(k 7 11 0x9656a0886b350814824a5d80a822ccb23fe2c9b977bfb612882121290414d2104141269a300a960d6920b76de797360822e2c8297a8a31d53ed045a122581b4b12e5a4827ea7d84b5a83ca760777fd13d5153ec142edfc53e41b48a85168c5cd08b576de7160de737ce2d2580571bb13))
(br 120
(k 6 9 0x11eee931dcdf4cc991ea69ea07fd52df23d4cac3e516094fe0da08482ca58e64b1e56a0a995b2676254fc1b17c791e994b126664d47bf8752f3b8334553bb71)
(k 7 11 0x4a8c806d95c4652d76014ca7e612d22c1ac266c2e760643feca0497ad60aa1717f1767e3706b4b3106e572a320126f1682ee2fa54260987c82f2d128960bd94b57c69248de542f2ec2d2f655089b88322f1682d6f35680a32bf24c8657c434a685a2b057131041051fc5b62121b85a328ccacbdbdc7e25d0e5e4a179ce497f173b0ea0a1f89455320f3388692d6f38b93)))))
(br 185
(br 99
(br 131
(k 7 10 0xfe0b03f78e0245e4fd3b30149f7a52278df262e9d9867649f6bc2f0fce9e386d47b398a07ceccfe53ef4c40919a5eda30ab40f345b48765f5fe0fd3c4f065b4c46d3b1f90f70821f23b3481931249a4412f5f15f)
(br 180
(k 6 10 0x142fe0c898fe1939d233239d233202cfe266118e3ea91379b1f90f7264c2193101282264dcfe196521)
(k 8 11 0x33e49669e1d5fc2913ed06ac33a613c44ca14d33922a5953ecc3a8bd5844fb22efd5b560bdd3ee64188a6ac64fdc1643dc44638bc384f411489930a7bad9e99f86393c7cc0f7977520810a0a7a5c4403dc7ce7d9c5eaf95e1f3211f4a99727cea098bc6f235fe368dc914f1f90f7652d0cb0e4f09e30e4f13f343dc4f0ce4f73ab25d9a1b8bc86642919bd03dc87290bc871c278b393c1918e73e799875f33)))
(br 129
(k 7 10 0x17321686c64370de8c4e9fc99c83324e8cc782e965d4fc37058fe6414ce80929590a59e3c04948145f16519066be21f8bc6eee0cc154c6d0bb585ebfc9be57e43f19af895a7612835619f4c666b7f)
(br 93
(k 6 10 0x3bd1c7809e2859a40b14c7cc8d20feb41fa79d1a0d583f93148d205e4cee095f6385a682d9306d413f7715e3ea0f719e14915f19cd78e16c21ac3dc179301336478b8988f17297f)
(k 7 11 0x4dc78989c1deac1f9482c27a6c9ce8c82ec169f3a7e05a6cc85a2fcc984aee3385b084f0f90a4193f99d0cb92875904f0e4a136c4c97b678f310c25a1b6ad04358bbf84116cc98427c242e1eeff261324b1e55a081b8f7f2913c1f5478f98662d358ce17359fd8d6872745e3f6dc43e98d76e35a789a33671b2ac6713f166475616d0b3b))))
(br 195
(br 131
(br 99
(k 7 12 0x521f2fa4da5420864fdd7c3f8e987d4a7b49b06654c51f47d40ce3c72c7f20b16314fa3ea521e603cdb7360c8e2bf935f2b654cd03ec7d4cd054c88e2d3d407d9646c638798b3b73632d7f3a0f90fdc57cbf037a61f25691e5ee24c967a60d9b47d43cca47fc498d9b7360655b3a0f933532e2be1fca80f905fdae20f3d30fae20f31f54c948fc85b85a4ab4b70d882da5e1bcc1e78a59033b)
(k 7 12 0x23c9317e32990b9d1044127e85b7e169889e2f84cac98937f2926493209fe742f21c6e3c2dc40b6655a06cbd064c06f16642cec0b8fe4cbb2908292690b8b136299d17c4119bcd7c5da9ea2f8d1c583f2ca582c09413b03))
(br 113
(k 7 11 0x95148091e10d5829ab07cb64067c8f108820332058ce05b4828160106c4d04013f8fe0dc3c794b88912105b2621018060210d1e58c96b1987f24e0305004428206ccc013f1c4031e03299d)
(br 119
(k 7 10 0x614a4e38631b012c626066c636004ccc5038b9f0520376e6338cfa60499c0a060084cb45baef1cccbc6b1af1c2d35b3c28ce06d3dc4a67d325d8ed662916bbc7331b61f33fb36c6c51d088e2c01bb0317)
(br 83
(k 7 12 0x2e875902fa6336710ee617258f11eb27d349b817428edac0bb499885012d01217250db4229678f0b00b10805d54208a1ca4c7057310c2234a7c2825d30965c2114e38b9f80a599b436998425b3f25e34c440902b186619d684f0eda1fa3c778ee60fecc2114852b214eee38b8111b53cfc1133968c70b6b8541)
(k 7 12 0x17030ec29b98f0cc082e78a666b3b0b45f2f6149063c173151e27f1c703010d68226c4ae633c281603178fa30520b859987614c59f8b42d690826e02c5c1b2f3306eea0520968851a47fdfe45bb48788c7730be29f808419317c438b9282ece163887f68b3b298f99)))))
(br 205
(br 113
(br 99
(k 7 12 0x4d3291e0326a7b93b324a8c7348f6f8421fdfb7f4c4d32c89cad999024ca81cddf30b51edf01f367291f88227fa606f9e644a9fa0734599957fc329884dac26cb92ecd6595915fb0dfa32dfaf85e01e6f66b65912102d911fb281fb912451e369a624f9c44c7fc328d8291b3d198b49d0a4ca36373f06d91314d1f9)
(k 7 10 0x4c524a88226be21567e2651949a85a8f1dc533a24d24d29abee22684c52063963c139fe57c6ac8f0bfae36039d21036d64e9680532d58ca299d3f16434ddf5d9e3c38c99dc870b4d31))
(br 131
(k 8 13 0x10e165d818c201ce83fa38b0ee592ec7fbe4d8ec7ff4d521883b1ff7f92f714ef9a033f6498de6061bcc0e2c1da2f35042c8ec0917ef862249d8ffe9aa4714aa2c3f313743dc53bcd01087c50b0de677260ff8761f9c50199e707602a905e51a4ce803410067fe3b8fd82676fd4410ec047ff348b3087e03be0047fc0b4fd22c3b01c599e11c59a99062e23fe45d1c781dcc8959947b8a2e4c673585f4363c3858a3379c58181d87c81716036f30d27e43858768b030f30191)
(br 176
(k 8 12 0x17326904cd3037f07e16314cc56309f8094661039fb02f013f0041d93f433c59d990b0be41ee32898cc930995bf826db0ec3dc0f9c2dc2cec0bced04cc309da2c17ceeb1404fc412cdfc1ff1a53f664ac509053f4a3c5315840f8417cc804010ec052b41ab1ac06fe426d96eca4c803a114a7bce8766694d3f4230ec7fd47ba8202cec9fa28f94e229b4e777414e38d6caff2ce5b8cfa62ecbf1c53091665643e9ed8b75365598f)
(br 158
(k 6 8 0x15ac272798daee02d7a196e5797a049e220057d42f970165a039f6703f01ac8062c809687b8060080cb784670288f305e1014cf2e0971e60a67c76b65)
(br 122
(k 7 11 0x339e8ce6602042771e19ccc0794b10a43114afb8bb29b10ac1404008eec41de982a0d58b905339a42b1ececa42cd496223c703dc47cedbaed9cdd2c8280bf81f20306372e54d80803e53b61084021097c42bbf0af9459ab23d5601714f50840259b904cab210b47e023fe008be67105b5fe429108739d2185a7e842b21e81b9d33c53b99)
(br 104
(k 7 12 0x611dc37590119c610ac02ffba0080c7eb255985dee414bf8778b01b0d1801ab0020a677f1ff13c7719b38ce1bb2e3801a9148ca6b05026d60a46c261eecf2e00f84972d00a67976b430625fb16b8da5fe112b22b901cd9f9063320c6663c10958c6ac16c580d8402d5984b3230538b3202bfa1fc4c1619d4ca40619e3cc2ee265ffcc72fb7d97342668296667290173)
(k 7 12 0x9183b4101406ac5597f3a561f9880b090947ea676364778a0332058fc0326404009f80c1121a1c2dbedd437018ea333b8670e17424787f32520f5326a5f1855676588f437234c80a0806008091310d1bff86e3f01828263f29df08c8f28c6a099d80506ac41108a404ce858161fe280cc814d19a80c03017f9f73)))))))
(br 215
(br 65
(k 8 12 0x12d488f46a7b8533259d894c0f71cdbe6a59c03dcd25d65a91a4ba220185a0bb685b3e68ba026f4696d6510406730a6ec294d0d41314cb89aca2e895dc66cc3b129be4d71ffdbe44b7a136cec59d3c3f84b6c04b6ca674ad0edfc0bbf81731199dc51561f96f902f5c2ece1cc2e52032555184ab22c030f727485fe57c416ed8fece098a406ca6a1b4530a018b8174b058a534ec02db58455a74fc5a4d19317d)
(br 75
(br 101
(k 6 8 0x96cea42917b3822a905f260b85b38ce13596a4a78b9a19dcc65339786d6518a0229b333a6a78520bac8524a3f85ee162967284970b948e2ad4dc555)
(k 7 13 0x850eb0a17610eadf4fb98fa2f561f4042995406ac7d1f61471557f006010f361004820fc805fc00879b0882194bc7d174f80d58faafb82c80d582097b96404fe615f70fa67013fc28cecd3e8b8410180802ad8f74db100601ab405cc3380c281780d485ecefe33b09e8da17f5521736be8880dc05f71c66a0b68009f80df45d944102c079a22ef65c49a68fe4d037d6723))
(br 55
(br 199
(k 6 11 0x7f5f10f4d40b59438dd82d3464c41707d57dc325888c325a0ca3eabee4285ec4c22319452327e2b65408e995a3ea5203cc7d40f3b10e51f75508865916d19314d04c67293d01)
(k 7 12 0xb30cd9c268194d03766533a09a03678a0fc320229255509b7a8d12629e7109987a4d55679702ea6b71a4ba220c932a100537155402e2c42661996b3e681f3670bc6280a6d9809b307ee02daca3484bb98029b323b87cd2e3366065bc412134fe5b5946b168029acf7a2bdb41fce5e387ffcb57b38788014d0a4944d67554f))
(br 202
(k 8 13 0x9403268087d84d0f34ebb40d80f2948d626866ccda7e7589a653f022e653be1075c4a24c9475268087d8122690464d27e1de7419ab1661e202537e066ccce08accfc670649b6653a61a4326f7e158883ae065049a1f6398ca3218a69fe689a059049bd632934fc6d19dcc3504d994cc8fe610c8c2199f53a8da368c8db3f285651165f24da2f2c192719cd2274fc670119314d91)
(k 7 11 0x4d23ca57e0a4cd1f3253236459c533282f53b70ba69bd111049a178da17d61b5949b22cf9a0bab70904b5a12bff832bade2224e001adab5f71e8561480cc93a6d80d808953de5ca49a32aa4eaacc255af88611f51e8ca326a308ca4d193102407bb98cb8e0243dc11db03ddc2cbbe3ea3384a0911d313409329fe68ca06d6519314d91017d)))))
(br 85
(br 245
(k 8 12 0x774980c1fd581e332020fa0246ab1740593610d60a677f154b2138060aba2a8062d4f250df20a199aef42d01d8b3cfc82533c791603611f5563ab0a64057f6ec993f813b79c7988c214bf8189947d59fc841fbd89f4292de6dfc5bcdb08661966cb6ac32968ce6404bc27a18611ac05f59427b686bab12e02c20a22169ad9e1400d89f410c787d3f1b80d58e2210acff202954bdce10f101990cc5f127c040c872b7f17)
(k 7 11 0x72827a9a7c8762b050ac02859ddecc8311080c1421650067e5232017da069921c030504d9465a407e4e435a0ce76160d616ce4332188276502908cd585a284ea16760b8270b16b7988c855d82c597605aee842533e586fd0b25aec140d844395996d64586b173b930932b1ff29076d62b210b3968b164841ff2909b1ff593b037f))
(br 75
(br 131
(k 6 10 0x1044f1b4bcfc6eb9c04028096c98020150e0326520b36e020045e808a48c59058b0046d2c0c2f4cd9cc7870b)
(br 107
(k 5 7 0x14200a088701756f8ea16b2c2820c39f40a162e1b42ce5012f)
(k 8 11 0x2a44e32b343580ea5630e10cf406fa020190ebd5897a4f1e32b340be7b6a5630e7d010063e81405cc4333c29ef2833675883301c506e035219d678a33b98cb0a0178a058b6f674025e9e0dd1f5231ccc568fb1872dc4f6f905e677a06f0a2f2f70105990ea7e084fc8710c142e646b059056b370ca9e58c3886657d0bddba5bac829f80932bd138a6874f98f004379f00a6f0a0cc14fa2e1b405d33f168cc05272f41ab)))
(k 0 0 0x0))))))))
(br 147
(br 175
(br 181
(k 6 10 0x845502aca3e65a114bfc55bd588123e62abfca680b01018a7122110d54ac0156c842a05fecb6f179550f03c0f6d0a6b6524309f7c76531cde21e03df1d0c24610527)
(br 100
(k 7 11 0xa4d93827890144e327ee2294cc7054f90c76515108279f328ce484b1e46f6c4bc78709c5302a7c879531949c1f30b82db805db63c39fc806e5d6e5ebe606de76c6b10c9f1c5305d54242abc8733f27474f706403cc9c0eec298a80805892663c13a3a6403535b21c1)
(k 7 12 0x15d889c1526c9ee40b0180a33ae01d688a2781789b1052b642a616c8443edaf47d41421cb34f7b5eb280f6f10293d4c54378816dcb721c38125e8dc8e1f5194f270154d138034727b87856429383e55e4793182980c2cac388e4301579bd179300b0ad60170a438705c196b971ac8ef232484648154c5421270f6dc11b)))
(br 176
(br 185
(k 7 11 0x114f22dde4bc45b99c3d437976f114c8ae6058174629c2dd49d0be64a74c3987a9e4aa22be8a70e368be537316ea70e7ee14c148a6292b82f2a7025261a9e40554459a84aa70fa67e085326e196b0642f930041252499142f7364c494ab988ebd79090b4d)
(br 193
(k 7 10 0xd635bf8dc84d0043d7c0fa87a99ad6c3eb580fa8083ea4f502e8e3eac17ce7dc291f5e500ada9bd8060193a399299e3dec49a8c25750e35619298f1d45207a650b585f3710580bd39312c16bb034d45)
(br 181
(k 6 9 0x840c02e2bc80379078142400714ac508a47f38a1e14e9a9ad8d38f2680c26d6816930bc40e2714032145)
(k 7 11 0x329191f48400d6c84a30ceb63ece9493466f43c9adec5f338bf0eb78ab10e17b792280f507e09080f03cfe4297b790b38903225e517146d03e7cc2973670178a0dba6f6b162801e2ed8257b109b78ba6df6ea097b60fb329875308b321f8dc06b60d4a67f22980d6c4980d1d162444926e29a2b01d887101dc82b930080d6c3f70464d14640c80e74020ac647e035b2105))))
(br 162
(br 114
(k 7 10 0x9d4c8b4994907ee66d168ce0f16d7afa99a0f3c91ee64c8052405509364cc1004953f473381fda788d8529e6148f987b6cf8e1cd11fa63f732853e3f0899db40dc4827029c29b3a3326ee094447b1fc87e2a8e09444138aa3e68277343027e14f0d800beb15cd3cc212b49caa29ef4aa2b5e0ab24d24cb27146da71f30f75)
(br 129
(k 7 14 0x5e154c877d74dad8d71cf3e260880aaab2b606054048f9901eea0082836a731d6596acdc05eaea2b1253a263c0d8eb5afa0a91f934e0299566ac095cf316ec803e7cd3ec14fe5829e3aaa8d9643aaa8a35fd72c7d3ad9f8055b0deab38e1544ef64e8046551c7e483f905314ceaab73e06d6d1e32809ae019d1519)
(br 99
(k 7 12 0xec9a0dd4c0ab6ad00ab7138a1340feacbc9ae3921b85e2530169e241e6b762088dc3f72680f24643703cfd1229cdccd17c4ad9962f4a5969ea4fad92f9232aa164b52647948d63a879b97a06d3d92a7994595699bf1848b4dad18a3ca3a9a2e24fc27b241953dec9d0564c7adf83e40f137240f31f5bd1915)
(k 7 11 0x4c84e550b26f131e1c56c22a3ac453adaac4818139f4982693dd24e54643283f695b33f06407ca48150c87cac8e72b1e521f8753fb3185245b0c8ad5bd50b6ea2adcc4ac8196633accff4a19f23ddc25cbc0766eb264a055840526870cba18c366eb2603c5f121d62417882b8ad8659119032d))))
(br 168
(k 8 13 0x2689a02f269134a44fa79a5c2183cff52e0046e7c644701f3e879d117147f122bea9de41359b2626a79cf81f0ebeaa064eaffe34849dccea7c672c114664c25034d15ab619192326a25aec192503292710c1e2383c7cc07bc81e9e6078f9cf802259743803d3078d32d34e4cd30302c7e9334c1e06ea9e62383c4707ba8f98014d3243c0f03876fb00319c9350007274c3e1c0d98b769f2ed61781e16b9348371f80d6c35c28bf240462ad91403c919af05)
(k 7 12 0x35300c1627144e766286d8719f154c2ad1e5232449d93bd819dc4055413d58040523d5429274f527c48f01eb93aab3f00c968c672405b68a4539b8fc0404f8b3f7051af148727bd80c480085879ac324694f9ff34e9e8c5ea7d69fcc8c70503d7c0785a49b435e284f653abd80fcc5b7c8280b0956d72ac5524556ad4f9d3f13a5247bb9297a0f9011915)))))
(br 157
(br 129
(br 95
(k 7 11 0x55090cd4e3c4dc78125300a8f448bce8d62f8a98bd015e424d6573626fe5d96459750b2125258965440c9d1c564874f898c835828d6be3629a882f53358b80a1657e4590d9da982a8179d3e5659a7d8ead5f91cb4616829dde8b227b3429731b5f093f)
(k 7 10 0xc6b00d6464228588a7e228cd58765110f623f4de08a30b0c8a6744544aac32b2658a59e3c0bbc8b203f2c592b7909d2b132c9371f7a12028a37a2ec1f3796d60a5ecbb33324762e3046c3b5951537f))
(br 117
(k 8 12 0x246a4505da6d186a34a2c4e28177f2689a1ee1a9162554512291c58768714c6a459b14c8a0bbccf9361ee2cc92935322514176ba10b362a2263f817a30c5173ba128a98c9a3314ab426a0c832162d45142598904ec4aa192bdb19245c51fcc2ad0d336339dc4d893ac533aa8d245230fe2633960c8672ade8aa56352c54dfc551a8ad5b5308e3223454b0d456a7d56d4c5b45bb29)
(br 159
(k 7 10 0x5e4c508166c0517137f026b6026293b539904f3131da98fe1f3120a36913990fe4b31ee36212612298f3f85214bfce88b7b2de2aa85224e5422ce9484ef44c8593a52558d532277e02db72a02af962c53ff8c55b05137119)
(k 7 12 0x29c534cc845238f0174624e74141ecea3ca464613f8cb013177f3b89c500bbdd182f12fe1dccaa8b705017137f03d0a3ca385a798b3331f948a861890b732aa3496c2905cc85a1ae8d42048285b08a815610563c8d7c3f1364c5215e733f07ee6662a230b458b0fef6059d81db082651c583f2e10b9dbfc4e28294e99e3c4e82ecf92feaa0987e8f291935))))
(br 162
(br 201
(br 129
(k 6 9 0x54bc69e3f64056ad04164bc4f29c546cfd6c14599660f795b0753f5b3b1651e208fc23baacade39740c2e4370142cef5c3a8a8753f93b3fab1ae064137cb217d94e22ea7eb61f1ad)
(br 159
(k 5 9 0xa25b04a8a5b2f189d98f014e23fbafcd312822d87fb455f1146fc136919)
(k 8 12 0x828909ea8a34dc8c858b4c986993255b1041622b8841613b35136c2930523b2df0b5c053089b5a7e82185bdc3ab0eb8ad613f0b07e52930d29a164b16c3029ad5b0c8050147629ad5b0cea87e0cb1f222b91cc1eeeab21d8753b5b93891341da6b887528802ba9f9da680f94fd23dc4f5053b5bad114a2c3075a14d3b26cad3b5d4ed6e25040f07c5cc733ca493f260c935ac2c3089fab6dee2d92859899b2d03)))
(br 185
(br 129
(k 7 12 0x3dbc8ab6f927406f48f5f2c42ff7916d1e01bd16d1ebfb20c8320237cbf87e1fecade298a7fd03d49f33e62a43d74c011045b3f3bbd03789010398da79fadaf81f32d0b73e27f70366d993b0f16ccdbe4140f0ab753f7918bae011e51c20e2d98d6baa609ed33f19d9a0f27dfb83f3b05ab0fd6cff7a316243f5b5fad)
(br 171
(k 7 13 0xeec2148c5992a5857d4c19cc814d1cc8280b99adbd04cbe2934c65130fd1e5254b257c79649142fb28a53c5f4947d7cdf829b318b12bea62b6ac691a433c5bf990a466f4040f34c661ee07af87c95a0b414d3320cc14d2ad7f05f010534c48af69a798dfe3ccd87fa61ee23f2425a95f618b)
(br 99
(k 7 11 0x7f1f92616016f4058b01f3e03dfe6c8b0fef6653cc4c349aa1f5adbd1a55b161b53c59cfbcb8f60f73bf291fc7e0b0823c93d95a491610ccd60a1adfd2a4a9ac3c169e626166663f690ea9fabad2953064953f0e69a165b8fa05730e67e35e3a78666b18b16bd4d4f35f902f7bf9900b7e1fd6a6a279c066cd341fb2969ae451e13d53666b0199533730f5f)
(k 6 8 0x7f058b4569d9481dbba082efe3685a798bd051fc15655cc2d3cc268b8fc4a528a0596c411a42d34698903f774116873170b615f))))
(br 193
(br 117
(k 7 12 0x1e39cbef833b715979161b17036b2c5128ac0551c5cfbf8295f70ac147fad16459253f8b68c3a8b2bee3ea1d4fc75592ff0fd1e3883e566c4793584c39d7e5c46b3b5905215b013f66face2b3b60028ab7164e942059b36cf33e260b2b65653211375e50ce9878a3bb38b74f9712008538882e7c4c51211fc02252919)
(k 8 13 0x618c39917d871e42148513d8c8a312b2658a59c292488a5f1b255380829c4c528a5f01618296753908fe15948d61cd14cd9c2d95d387e2d14312564a5f3b2042a36fb50cc942fe142cb89011c443320051467640a4054c45bf8cb890c80a2b0eff1403c5c660201e6701c93561811252b0b67e2f8fee3b6f90f198c37d33b58ac8414115fe2c33356180b1f87b531cd14a6ac457f08ac32f91454e2414a28c808a737017b73e878cc176b0b2ac5f5b3f21ad))
(br 197
(br 129
(k 8 14 0x20ad9f82dd5e40b492c98e2d9d968165e8041b5b3f1d405b9816f2922d2a4bd115903d300b95730fe263705b68265a660f98dae1653876c0faa7bc98e1bb182d9d9fc8fae580f51e58cfe54c7f0fca90fa81adb0c03618e639e28e679107847d4ecfe6f41fcadb0d7c3c07eb6c60f553006b65f100b0c5b28b0c376282e32878fa9fc9dde8320c8fc774e81ade595ac75f6b2acfe0198aa73f04504a77fd1ac11bd515b2b)
(br 113
(k 7 11 0x228939d2daf84897c83f2e217badaf97a711c4fdc2fb8c48520ccbd81bf1b2fcd5bdad4d4501026e211e2c5bd010ffe1f53f89b8a29442f9026037a04d6c499fc4d15c67fc13182c5bd0107d51eaa37e562c8025202efe019f1303)
(br 209
(k 7 11 0x5f22689b5b7a02e257c03cf84cd4d8617a77325e80a24ac12405340bd75415b10534eeb44509a8f971206017e139999351586104cc0149932161da0a6af8167f04c5f973b857c04ac2916c4c4534c661f3bd3b0371)
(k 7 13 0x3fa691249a6808fe3597a1e02a60cd14d5862fc934020fd6c020b3b030be1f90122801455305f01c90163701135fd162cc911d468a0630c2c2f1d4fc1d87e4ccea1611624755b370107c42fa2a6a087f224f6c528afe115fc3b1057a8a9ac30cc6e755b0371000dea69fc85ee581ad9162d9fc0c89204bee9a028ac3adc5))))
(br 189
(br 129
(k 7 9 0xc93da24047b7f1fc3f5b7f7166662893c5b976b19c371fcb8a2f2f61f83f5b3f92cd7a1f57b18d443eb40ef257251010b276b916545fc35acc516397278593f2a49f660fe47d6f43c7503d948251795b03)
(k 7 11 0x2cc36b3e68657b7903c0fcb17fa78064f87ee14bdd5a240514a300c035f71da0746b60ec04fee3d87b0145699900300a2bf825035bad0972f96dbd83b0300da40b0dcec0b1b8fc9a43b0301c91cc34b6c5802279cc4c171a56e2cbe4568080f2cb3db4589c51324dad87e0b8901014ad998080256e21682e2f89610598b9980d699659af4106ce272cec05cf8b6e2262903b1))
(k 7 12 0x629124d09a0f32de5b7138a2f6b43ea136ff1464041e6cec4b104c52337a052323ea1b833038a8a060f21ef64508b138a0523fe8a07914f746326a0db8a1e36e246de28ca2959920197a1e022882f9d901e4c7992adab07fb21fd681e7d035b21))))))
(br 182
(br 168
(k 7 11 0x192315ee9d1410a989c21cb0adcb5301a90cbd901908c82d451978aa6276936c452980693c209c0c53138421314c4e069e73e9714c8a27af2d09e6909c07a7a2e2d789f2ed60a07a27730b0bc6e014041682f942d058d978175a9e73e16893d90bc6f8aad9f0dc173782104420280979621f92ec167e1351406b40161775f)
(br 173
(k 7 11 0x4f7761813050176cac0315a023b819d8cfb612ed6ce6d0c5e1c14b9875e0a26a60cb0c1dcde3963224c3dca96b0503271260b014c3c51356807bc993baa799862783c04058dcecc3bf0c3c5e13985a1ee273e0dc046b0b9bc10bb2f56b8861c901775f)
(k 7 12 0xbb94d00601bf8dc8da764e00a07966b0d3b6052b056ee235f0136902992bf8a15d88854d7400e9f2ccb6b182af6d8295853cf8185511ea1f5db64d380e385e258d6b6807b81d88fe0f03eb82d6420a8a2c8063256985b43590b0c60e38c1a90f703052751)))
(br 197
(br 117
(br 201
(k 7 13 0x49893084b0f34d1969a129a42b4450e9a610ed5b12baffb720bd0a92b93493a3237b8fc73254d450226b7fd1cd1c3b6151618960ecb407a7e85387a7eea8ba9f696174933629bb7113f41f13b17c45227a9da08d92f8948ed2c1f894a6eeb42eaf885ebf2025d52f55cafc8ba771f20fc45254fd4d978c48d620e391c2ca3a88b209e36ea593f63215b)
(br 129
(k 6 9 0x8e298787f25ea3d705ac5eb28565e3a924d61617a8bc27334de51c5c2d31daccc58bf80dafcd8976dee2c80f1b753f5b0f88755b082b6a622d6ef47f450163)
(br 193
(k 4 7 0x2507fd8bbd65b58a25605f24b92c335)
(br 209
(k 7 10 0x338911cbd17db02e8a112028a4fba9ed8452999e59d84508e1e6a712166b4228af54023211d140f353899f1fc5da28ac932cafc8ed6dc44c00bf8029a17ab68ae2298429788111f3bd5b17abf29a8b5a2d9aa9a6c83cc0f3d5011929)
(br 217
(k 7 10 0x6de49a835c92de586a36d1cbc469a34522407a5ad8b6c32dc7e8b160b82f163b0f70ec379deadb0c3326da42f11745db16ca635096b67f4529710028a2d84b5b711316c25ce83ffaa8a52321d876530ef2d6d8607cd1cd62380f7af3ba7b18db4717125266b3345ad)
(k 7 10 0xc307f7454d8b16c599f4e8982f47ff54fe8a6594c3c978af5156ca41f85d6c06d6dd49a774b0581a9fc9162404ec4516d3a37b8fd42b1a8ce47451ffd50b7aa02522d8b2022db889992166751415ad8fe1652d77aa07980a2948019f131f519))))))
(br 112
(br 129
(k 6 9 0xaca60db5bf8faa70fe4826615b0ca63852c0f55e8782dac5eac9906f942c8c636265147e43c664881e36d6761ad64331b8901)
(k 8 13 0x138ab087613858320cbf9a44c1924ceeb6bee208276bf89026fe5b7104c64ac36bf82a89690d28a1981e2ed6209a54c6124877ca51b49a858151f90ac5e4c13b0bbc5b0c4caf96203f38a155f0ec2a6b162c82a36176c58aff669538902f70997dfeef464449d8ab449dba88b5e80f3f9533be5ad1143f3bb9445c5ad2a88a321143dc4c87af8adf8170f71ff55e77db1b6c55b530ecd4631dae4bb5b5f0363219d88c6170ccbd0fdb265125b5fc5457101))
(br 122
(br 129
(k 6 8 0x4f5e530f0538901eaa6761e2b1712eaf2d14cee4e0eebce67906e1c3d8c058fc275e0fe16daa67733)
(k 8 13 0x1e90e173329882ee628643313a286d8955849c486d0bad9d99013bf1538a25fc17a8ab09d9a81e6016ff67605dfc4899c9026fe99452db88e224ccd14a232560b99417db0c77e15de80f6319b880f630b85a66df619bba28bf4f2fd241e8cc64be4ad0cde843998db9317d305f340dc98b665c4198678e737fd0670fa613d8f35dd7c0c80f33aab8e48328a0c8660fbf0cef454d40f1e95a5b22e287a13ccbc28733b101e9e60794866be2aa602c3))
(k 7 11 0x93098c8455c898320b298325b935f0339202f8afe1945357102afe2909a8a27568564c135128b8a271148935150b8b09a8a448890663f29a8a06ccceab6e38a0ac668a398662ea7622f889358b136f4198669e6262916e7eebea62a02c3))))
(br 202
(br 117
(br 201
(k 7 13 0xbb1681f82c51b195f4ba250a2362ed35f45da6ae8823a8ca07bab7cac5bdcc72ec3c236f958cd8961343c2d77ae1f1497916c25549e5944b5fa68c22ec6f054464268589ae530e24b682d2025adbb4d12696bb47a74640ddd9763192d686425aec6c7541215b29)
(k 7 12 0xb3db315e4ac0a59f14d45b228fe12ca56c04bda52b75a2d9865b4f336de4cb6789c50f26734898fe0edc56ca6c4b303d7f416cfe58a365da90a482306c54432c4aebc99c854c29ad873457908af22296ca67426bc88a35297d18d8e4a519343529675508b4d145ac67215e596f41a6a6ccaa1ede5972c628671c3a9acf6c6f2674523))
(br 127
(k 6 11 0x5ea45990ea02b6e2008028a00adb0e271433b101e14a98d614d7a361e1357e45f30f335f264758935011516c6a2b017c2258b619380bb92f4bd150123)
(br 107
(k 4 7 0xec134557c33b16255a155301)
(br 97
(k 6 10 0x53760b208e2129d9ab0c3d04d450f70f4a79676130541f50aa288fab3fa99481e20998f4450aa6af80866004cc543f8781f67f335303a949fd587eb61f12721)
(k 7 11 0x8675045790cc816288a4fe4219d3382a82258f08a465517c29351501021511e59452361666652ce1492842ba194b43293ce8450657d8cca3659852c64a13ae81e80af8d442ce5f3b20539d2199085041908664c92282115651480ec826190ea6d9d410539d21990f41e1146e7d41fa2a68f22d650fe0a8c8d94833154101bfc5)))))
(k 7 11 0x181f80ccab4238982c5b370c76edb07bac4e2986324ac5ec42f4057c8c3519316bd01ee668a1493cd4c26afc87ee33e709f2a626de87af808a8822922c3f350b6182388cd8b43f0b0fc75a1250327))))))))
(br 176
(br 129
(br 147
(k 7 10 0x2ce9c3714b124e958582573099f87e2881ad8282dafc82dce95d194414aa0ac1412c79adec1c641902c29ab1633e9d1904c3f52f9705e524f8cd9c78be62dc95cc322c89432028b2f62ad9d59fa9f86e0a6db4a164a83ee12b9ba8028b593f8915)
(br 195
(k 8 13 0x53819cb8118fb3ab07ec03122a5987f62b897f0f88fa00d898e64e9b05e48c0f8d3809d2b051d445292918ab9b058220f1e51d640fa7370533cd294e5f0f89164fc530448d4e066780cacbc140118f2f046064a1eeb2158268e0f0460614e24471e5eda02b0780f8425736fb3fb0bc0b128180a563f6058173215ce8273673af490fa960f0fec4b490b6b43001d880aa776248471e225e14c1403089f48c2c231f8a523032507)
(br 203
(k 7 11 0xb2a7ab03c160c87c4358fb8d6ca4705c489a180fb894e243e21f8ac148f11e8915ab14e150554e3e749914c2b1e779e5e02e240b6b1582f9d90bcab13cf03366890f8f4c78b66782a0b567e121f88cab11ebf3a3207c3b53897f8d)
(br 211
(k 6 9 0x17b8986e662cc78071911818467e0538d3f5b16c5417cbacc0afe0fe8543e0084b1e0e4676298531f9ad0c1fac848a8e50cbd812c78fecc540c958122509864fc14252307ab)
(k 7 11 0x473f08c8f150fc660a5e23cbc8f13064fc2411f579e2a1f4fc1472aaf3cfa460663c130c9fbd8385f0b03fe7888380a21c0a176e0f5f330540e0381259978ae797e3c16c141c4606018da7d07cbe1e254307eca1f928383fb5ba9c4c193f0908fd73fb0ce7d232db6806925f8dc7e0317fbad58f592f012f1)))))
(br 159
(br 113
(br 197
(k 7 12 0x85f2049a42c16c6cdc0654229364c2d9789022f1ba280af8021ac686a24dfec1e20b248097806dfec06f4164e934bd0149090973a248081948457117aa25b54914045135130935b5f902e8c990dc37ef1f9045143ef7dc9ae995b0f100413dd328bc014992972160e07d7041f5a55131)
(k 8 11 0x16019500e023e07d010f11f24c1cc431468657d07290959314a6805cf9c44eac039d07c120cab21e2626683e3fa1487e43efa0e027ea1147c1484d3800bebdac41c0f8c40431931941e53ca1147c7a21ea408bdbe83803978809348b4e7eb2e0084509a71c41887881c6801d17488a068d0931f5452943c4fa623f120a23ea01e9893453ea3988178789f40c3ca38245f2617c1e26235138d2a50e4c8a55ba90f107b3))
(br 177
(br 131
(k 6 8 0x410bcfc95006eca4094080fdcd0ee668450e68119d050456f665f2616e2c59a5aeca48d1f0303fa7ea2647e43e0fe81173cd439dd086920b98a57b648a57b3b9d050b)
(k 7 11 0x2a5926a096e4a57b3104a098098ad8a559816e414988031bcfd86e3ee5987c9422602b61e2128e61487c84e94130e768bdad80966050143fab37b3ba93240fed483fb9259932a74af66afe25d671e1484dfd3a028261e207f5b66efa728377da1599fc9022527c8fa251f705f2eb30f9037422752021f44400e747f7280bda98a9dbb3353d))
(br 121
(k 7 11 0x268018904dfc034d4308a0f14d310266210c043144dd20189310f13fa9802448980613433d112260989b2742298b61e201eb122644c9f3e2873d0c98fe0f13ac7e41ac4f389d28930f51a8c40f14d598d)
(br 89
(br 209
(k 6 9 0x6999370a76634a2bf91e1dbfc983b7f016642c591f8e6348c47dc261609bf81e20f84c62f61f50c414dc041fc4d148d0fa68a74d0f63f23e8f8268d5b0f13103)
(k 7 11 0xbc624c99e03d704aba5057f1307a1f430489d9904dfc1402cc98858be1301f0f11e814dd0ce9678b20a5e29c3c40a62020788148a0fa6805d501674a74d310309a82408fc3b0c6042c16cc431a70287880a7a6e0200a8a11b3af645014a58d5b310f10b71a4ed387d340c2687887c0f13d03b7b451ecd54c22c588a9fa6d86e53131f9057fc5))
(k 7 11 0x266e0a0302d829b8b65e027a0be4c0ec14042c3d0f81a683da136c3713057f07a0be4c7e3985a6808623b1cc2603320ee4c2f348084dfc07ee47307c80a68186e7f0bb2f993fc9805990b0ec1f731098fca10ec260a161cc260a6e049a413057f010055b310371b1)))))
(br 154
(br 117
(k 7 11 0xaaa6a1174c05155662cb39e88a47520e1169c49829a8462987a23a9073b0134e3d11861536f83cded9520281c43234503e20a6b16268d42a5eca9057f07049350500401a919cd41cf41ec05520e004feaa0503a29194845a731)
(br 120
(k 7 10 0x1fcd4509e85412535148c04269c43f2680af8553d35050118d809fb48a6134157c0ac78fcd4242a61c8a4611d284571114ec191180bd802bab985e0041447a70e064064cfc14e3d253a1265e49971cd9cd4730fe74c1b2c978739749013d070990fd65d422b1e3a80ab6055ec39ba82cc92e05193f0320a56d38099707ea020aa1154d31)
(br 114
(k 7 12 0x3f2f03f0f75f4310d3f421988fd81f8d988615f0291e625e054c425e4548389b1603ed861184fc9a0fd8a603122a62e6ea079153103f70e1873de57d35240245ebeea2f90c6107048c2631e0320a2330af8056fdd62432627e01ee0e7636c1c86be7b262687e0ed84f41c0c8563c735b83261d33f26988be0c27e2055ccfd74c53a58f064c27e17a622a5f4d0995)
(k 8 11 0x598f4116431bb0fd00fb603c5bf83fb05564b6be2696cc4642ff9e43f6be0c8bd43f662054c4d32a7e020e2be5e0a62a5e6201dfccf0386a07b839d8460ec8f4d7c14e2454c4be3c0700ed21a86a1ee132a8b17cc6930a7c86417ce86694039185b07ab882e9af89907e8a8c29f23d80ba63ee0ace80e2f81c1464c4fc44984db0474c157c07bafa18037525e761ee152765fb634d847da95f073d93))))
(br 184
(br 114
(br 108
(k 7 10 0xa1e703ee923ea9cd2eb9ea0cf341fd39a6de54d31b8bcd309790fecb70f8c57fc7cc199b9b65e1a6e4693b1fe9902870e13f41fcef3d092c3fb9f06207d33ac243337951344dbf102486fa09ba7d63fa70c27e3369750f7)
(br 84
(k 7 10 0x11504530573c6199b9b48a630a24d63411e98737f506acfa67a24a68fc5f128445237133070f71e4d311823f1986933b703f7a0f88157c3f844d1f8451f0380abe66e61074c9a3f7909)
(k 7 12 0x21aff87b8992f291341ea450d42f0f5bf10129a6d91c0c473f7d0450f73369730dcb72f1d7a69f1f84bcba83aa7e84503e980e7a035ff0f704c5ffd73ad78d3133fb6d00f93df84408ff40c9a0f99b9b7d9fd89e60d473454f33fb0067f6260640c9a635e468611f184c40c375847c00c494ec2629af20e60e7a1a61ccc0500e0246a14d2949)))
(br 99
(br 147
(k 6 9 0xdc02b09d88919dec55c71e338924b509486414dd9bb265e9a2883e99e243c49a191f1443e5ba703)
(br 131
(k 5 7 0x5292049a407421483e8632a041d2cd311dcc86093f12407dd643de6cdd931641f749292f)
(br 171
(k 4 6 0x478c838098f15718810cee28fdb073d)
(br 195
(k 6 10 0x517c191f8938c230f8e982f156a1824a70bd9c1dee3c7b142119fee09c60547130bc64e338f04e36903e9c7dcfc078d989f197b29c1436979181882048be0b8203b388b156933)
(k 7 11 0xe3d3db3c330dcf4069238f3c861e211b3d860182a078912925f9e066c42a1224a4d0c7c1f13bcf4d21981e5b979e828bd05095f0660a151e83e4f753af8ca2f1653dc3f47d382629677b02949031026e7afa0e5e2024060481e20f0297ace081f709864fc432041cf40c83c47c0df432839262c9497b3817c99426e66030276e6d3f69a9)))))
(br 109
(k 7 11 0x1483b0c1483818230381b081f2f01ccf1f034d30c0504af87a81f3b38c1197e982f077b8f0a44aa3899f85e0a8481ccc2f4d1c60711cd89a6a919783e268388e840d140a84b8c05ecf1e037b0bcc9db3d0735)
(k 8 11 0x592f03059a1033fb09b2f0337c4de41b8fc4e548107e942060987c625f2623c06409fa9427fee60fa8e9618c0a487e03130e3324e9663c59032f2905f760bd663c4711c133e268d2674216e0e761f2f931143d198388f02625147c2ac4a3ca13d35130b24ec980f714accd978599b4b2a4074485e468a72a24d67c03dd653f40388e2c531b8f9fd9161fdb9cee4c24f594d0811b88473e8a35308072f11a80523459d13037f))))
(br 189
(br 114
(br 107
(k 7 11 0x13125ca39a35d47c52819883e0ed257e0edd405ec351ad26860903c1ea2954414c7bc24cd88d1f18bad8c481da4a4f94319d22c29546c4c43d03e6c47c07ca36c4edd6b41cdd47c3f311acea1d4fc666b0522c3e311f55f90793980af8ea3e31cf13b7f1e2a0670ea721e3c7f46b06237260dca8958739bad2893db3d07)
(br 143
(k 0 0 0x0)
(br 89
(k 7 10 0xd6861d8285f0f9d87a805510698b4f3150fe123e8a054251a2948a7bc50dfbc2a0a6a0ceb162878374a0a34802f6008798b4a2347d402694e81878800236691f53f73f1d4da1d46d3b1ef61cdd4759303eabe6c16da51531)
(k 7 11 0xea6b478073b458040ac798cc81ea1a81dfc6d839ef286da51d4fc666b1b60e7a07a80e7a01c043f311f500e76038091e62f73228d555a070bfc7abf61488a35a3154bf1511f520e76f6ff420086b01ab0079d3b27477d209808c43b06f058a18b38331503ce8fb8363a9f8924eba9b4ecbe649d09fa45073b054153f90ed140403357f05))))
(br 119
(br 102
(k 6 10 0x243b0d2071b01a90546d8d83a287a6a02401b723d7cf743fb24878da93bb0ee5684558281f3b0f501434814954f3011516215011f4501ea7b09468a57907829ac491267a3c540e0fd61)
(k 8 11 0x3676351146bb61852c891b00e8d33a18b1146a611f014029aa7988a3d81cd76c351f03024029422a9e716028d4b1028393207e81cecf76ca1348e68658848f808128d0d41c0f6ecbc39d285feaa3d1b02409038d8357b07a97f2cb8e1330786a060a2480696199ca073e47e8079e0f08a0f1e36066828f4900f1e5b81ac96f261a806ecbecc2f0ce4c8d1653a0f1e164ec8a3503a129))
(k 8 13 0x1cc25b0510c184ecb7b60e7a3d8264794d596c3f61157180829157187a83e2e30259faa86ad122647948aa2889264c38a15050618f150f7b67a0ee3350c32601036c0d2c496c0261130ab41130fc81a72c8137904dacc3951b01370055f0f91e3f31011bf4611f1331e3f31931846d499987f64936a4e247e265e188f48d0041c62b6468c4277a5d4b25f32e32938c1f0996c7ae30138cd4b33ca2c3e17e89b081346ea912055b2241fac2e33103bb)))
(br 194
(br 114
(k 7 13 0x5e8f9fd86b5e029481b829a80f88167dd7c2654468c45e09891126e095ff01f134c5bd46f120247ca7316114e621851c6ebe0a920be6e0a1ac68051853d47f405353104cabc8520d5840af213f452791f1de0abe921860abe468aa0a6b2b0e29cc48a0c2628d3fb4a8f80a38caafb6899308aa8d895fb0f88bde1609826e13e7830e55d3056b)
(k 7 12 0x33c3594b669e68a0a618e1025e4568db6ed8a5169c7a0dc291971829a9660090cf48930eb42896c0464157c269790e8626848f86d915447a06055c98d1554ac115724144c0fd77ed801aa82949a80cd9848aa670c86b1a060dcb30f933978b10f90c8490c040f511af2bf62a8e21eaf6a1308d509b3131f7f))
(br 199
(br 114
(br 180
(k 6 7 0x6b12610fecd5490d43707950d4268283c597c88ac31840530d49566137070f71843e20507c6a461375f)
(k 8 11 0x228d40faba8358d18b6ea815450e6ea6d5fcd2051c19308311930c9802890048c039d8e602c2ea00a2446394c464c2da7e014f6320141c3e029abf87c4a7224323e297341d840fd481d43dd0ded148c0c126861f21268602e2be1f154d49d1fc1f1df28083b1f5153b61521e7b85841cf400545b0bc81f58b1fd1531224311508606468a4080b921d40412e649a38c352be399030e076027fa1d4047fea440a49024b934a89d7f11857cc1f3732dcff4311ff75cd074d))
(k 7 10 0x7bb6c1cec078b0f80e4d290d4353d358983e1366e26c3dea41dac668364b5d866a41d34257346ea9073d0103fc9ed0d148c7a135536e0ddd865233086f42960e0288dc52ec1decd403a483c4c20ed25147b351f03))
(k 7 9 0x5282809b3028a85e46013122a238b0aa8d132363cd6469e9a9a63d269a4130d63c934d8d0a57b8f26848f8118aa3e5f9e2a84854a88d6cc1e2548d5563411d45146488e8b8a55350503))))))))
(br 173
(br 182
(br 126
(k 6 10 0x2fc98bed613c6d474b0023e599ae6eec2fb585a9801590bc1604ece3e1ef2609edb9b14cec3e036603805b444498f8141f1923c01372ccbd7c013349e3ce07b88803db4b6d2b)
(br 206
(k 7 12 0x109a9bf81b6f104db41780d4958071020636898bed4dfc6d818db0307d730113e72b4f103e204fd44cac6d8087c3f9fa9844d4eec019384e070bb0107b1158ba61204992f0153132d1cc099796800d3827765ec609dbc5c233a84672f40a7bc988867548f8a94de58054d272a459671f0319c338387b8199d2701ef52671f9325)
(br 216
(k 7 11 0x41cb30818419d30c986b0303dc041782c99d8c218464cf263b493ca17b8808f8222d1304c250f70adac0bc047c58808996afa85a0b0362b3b0444a2d1f010ac4e1272c1ee760a2fd750c2137f058531b07c1553ef0e63e56021281603d54c4f840b15855cb0f6b059b)
(br 226
(k 8 12 0x31822250f706e1f8f8082c29808050130af899684e03dc057db42f8585481938e70b5f0f0bb011304f3756984057d4c2f8144cadac12c982c16818921607c444b262980f29d499c7c0b0941f10f2f5f01bf0ac6d0f0060233c98889467005242cec0783e292e614c45b42fce974230a76202afc4809689cf80785af84e05afb98110f7590be16029580ba527a9807e82e585fa4e03f40416be1ed60444c04f96233a13a68185f7d38c9ea60f016d9b)
(br 86
(k 8 12 0x4a4e0605d48db030a6df60f7135d124548f825b327034d0fa0e1f1f57c2b4d84e9c2503eba0dac8be4adf61b45a36251fb1658c2c958b22200cedf44a1ef52023f82c01ee732503272f87f131242c410cc98a6168324a4e07973a00c1c49d4a9ae82349499260f9664e92069a32d8c00b96227d0709e4abe460b5263e0065a931fbf1b66c059780cec930aefc5e089187f61fb6d13a9014f3)
(k 6 10 0x17d4e0186d03cb0b416c202a693839a48580edb138e63e129d8185fa30afc98636dcd8088943dc1cdb533b04ac2be095541e07a94115dcd1f01a9))))))
(br 177
(br 184
(br 163
(k 8 12 0x4c971f7d13f267727097b1cdef16c9a4f9dfa40f818a626920a8db3b0a9b6971f7d36d3e97cd16c753b4f01a90e7b66d8e6b3473a4b7524e2a4a91f3279d9a7948e6279fe9662787b8e6b34f334c4ecd03dd3c7ce7c2f0bd3ddc2d04e54d637893c492f9397671bec4f0f7006b6ef3aa799a613a785295737703dcfc99d89e261d4ee9e523e6004eed3731023e7272e2dc4da4bfa96ebf65e0a74c94734faf05)
(br 154
(k 7 11 0x16499783e6e5031049b14818932f24d2449a499c321ff92e5e4ba49481e5ce9a6730a40c5e0f98532e920a5cc733bd3eb449bb9783e677cba4e5859b79afe88c9f4ba4926595997d480873671499239bd8180a47ce5e4c59732f12627994cba49a897ef1272f760e797ca338f97c7cc27d98b295737761)
(br 190
(k 6 10 0x2cc7773066e743b64b83e73e5dbb82d973bc8a790a39999dc0987b9a64f1f3005ce7c2c13cda1eed31f319817cc7ce4d3ecdbbb971cd6e0b53ec7ccdb5e368011f393772f)
(br 199
(k 7 13 0xc6d0bcd13dcc3364c0503cb008be0536a6aa40d5cf6c11b9a7a79cf805a4cec52029ee7d3c7cc278ed84f115245ed3c07ea45fa3e6006a45fa297310403010542db51ebc1fd5cf6c6d698dc1ef944661d3734712ae66b36a7bb8bb0297815d497bfa814c98f98c6af73105ad3c931769293298197)
(k 7 11 0xb02ce67fe0080cfe36859fa82712ca51c0307f52e53024d85a49de6d2f026a1db0c905b7015772e5e02a383ff592f6c39abd551d3dd6426db87b354f0be4e057ff17c2fe5e687b65b697d3c4d053f70a44f051357f24668be3fa16369791d3dc13508e5011a82ac224a685897eb17c0a66178b2edcbc02e584d6dcf478f141)))))
(br 154
(k 7 13 0x4b8a9557313c4e107bcb82953734f384934f101f0124d483e64abb828a5cd1c126923e73e770bc4f05214cfcac47cc1ee5f2601969265c14ac81fecf9a4cb83b039f0c32aeee6ce1267c679719c0ea49cfe5a49dd4818b69d3a585dc6d83f977cb670ed2a0bdde6c146dcda542fe818bceea427c8a642fa95f01b3)
(br 159
(k 7 12 0xda9e254b9857b6e6800bb89b5eda9e22a5dc3db6aa6bdcd540cb693413148087884f65bb80b2ed6284292f052069e6ea0a50554808954f329db07f3528e1aa940f98297752ba1b4523e6254b53ccfe53e7c17a94015da99708e52126036ebb2f77b3)
(br 189
(k 8 12 0x58239a83c4a9b9ef11dec3f954ad80802bd809fc2f610da02b61a82d5dcbb0bfe8736726dac97b31762d97199666b9b614f313017d22fd0c230f78fcae4b6020bd84015b13059dd9fcbbd3c6d16c051e6c01339b47b7f18485309fc8cef6167796668e61cc14045fa39b6a381326cbd6c026b67f2020a2fd1ddb6cc498f99b4cb7367db25ce613d8c7f4279647cc27a78b69b6e6ce17981b09b6a788afe550b9a388e2da792e6d93c7cdfc2ece82a5b01bbb329)
(k 7 11 0x183e69701b3184950980b38050107897cd627b381a82a7b344f0f101f0114b9a3897056b0bc135f52343b4f972ec351f39f677f05f75db0fe85fcd17dcd3c02b98150130b6a380cb6d79ddace74890a7fa002e69e61f39f0da9e27377670b7d)))))
(br 157
(k 7 11 0x27461168190f532e74c217d2023b956bfa68921e4443b677f168760aa92f22a83db66daf2c3c8236149076c2da162d27030553b7f061670b076cefefa07692190b0f055a3ef03d44e13bebd807cea59f401bfb3e4889a8220f27d5513888ff5276015ac1486564fa22b33506dd9948185332148ca684e018140981b68b3bf2955166525f199d2b)
(br 137
(k 0 0 0x0)
(br 197
(br 117
(br 120
(k 6 9 0xc93f9a8209394d6cfeba06494962da0853cb14cd5fe742ec9759d52533dfc192b4d0bb9f3ad9856530f14281e623396b49f194901)
(br 102
(k 7 11 0x176892d808975d1fcd5c41783cbeb5e0b5ac1e6588823a6539714cce74399e54c6d3ca3877e59754c61271114ecc65878e68532c4e1f82409769e6589c3e5dae6c0449ca6ba3514c3b35019f)
(k 8 13 0x19635250d43c565683f54c1c27f2a9530f0a6e68eb30ef530f1ccf28e03f54c24bc8933ac310a025a3fa222799dc5333b332401ef2bd541fa236bcb9b02ad488e78d403d9cd45486a7f38ab153db2cc0f12b38ce60a758667111fd0161e2a88c45acc50c21e762a796762d926408bd84b4c3136e42c5b41355120f298c25a2520df83ca98785b5d1103dacda6196d246116896e66c110da7f21e339ac4d2e8883e261530b134495b253b27)))
(br 122
(k 7 12 0x4baa801ef7916c324e220a4039e0cbbd9958157bde43c1de586d717d1cc3d9c1ed3de4c30fb3350254f6313d82cd02f171011c43301ef61802cd13f4ddcbcc4449ba82d12ed82501618d53e7c660c8444aef6630c9cc3710041f3d31c40333de1ebe026295be91a84ead9d2645b413f9d893e96181fac3b961136b66116dc41dd8c48131d9fd8b76e775d87e8fe61ad0153)
(k 6 10 0x3080b615f174ac3b308ee0c8994617d26ac30305c5adf4ef0f3500f356b2b02f34f6b0efb72f33bf2c44ef16dc43d7c5d16f145f8d9640f5d8907e8fe1dced843be5ad5301)))
(br 202
(br 117
(br 120
(k 6 7 0x110446d499253c7941b43d4c256709449733688cb8ce5d14eec2729a083b531abf81fa192bb3)
(k 8 14 0x36bb9d45c80cf8b36d05b0fd11808c25985e60f6b0108507b0c488caa92f24e80f6b2980b6e5cd85888e78226a19c226a2cde4ce6d53db09412d98220f6b012cc3b8092445e405bbb38fe1fa081e16db96761ac2c5a250c21624ecc9407ba97e3b9f18482bb9b497909451bf19017d24d2089a41bf104ed9c3085aec3b416d270bb360106b3e322fa8220f05e623833623844104fec0493673ef228f2c2da520b392e332cc41119b6d13))
(k 8 12 0x19e1b65c9c4477002eef2065dc9c1d808a73eccac1d85a7325078c2f2ce07e833c4e4f78522a0f88ce6d972711082261e44db413190791315010ff520acc94d99a86101e65d13b301025a961b0924308980bc8272d39952f2ce2cc4c0fe6cc4d9602da3f8fd4012d95aff6652a64e8166a02db526020daee93e926c0f3324ddc05843e21f444009dc45cc8c104a5d493126132d12a798529336c4a023e73e274cb415324cb4cc29a0aec1ff888b661530177b35f))
(br 194
(k 7 10 0xb34d031841f73168c7660215b2c130589a920a87d4975559808fbc84d308180f13f9847c05b45d9044c790b01f19bc107c67c3fb319980af873368884d00b6d08354100803324d03cd5a717fb329)
(k 8 11 0x2f8cc36ed8825d1e706dcdb19e68b760818a6030a498062089805b412aa8e7de04b1eb217ccd54292de2209fc7107880b6949964984d8f078924047c26aa94bccb88815cf9dc2a95844a411002ee4abe3bb6ed8931fd765201a4c529e6ea104a48f07c3c405dedc1872c01a9530899811350ad3415949723b01a914c4d1f1271e0f101104564fbf9486a268fe6a52004829a3e06c56bf625cb49790ac15af9aec132d9f30fea26f2208ac357f296d97b3))))))))
(br 161
(br 184
(br 177
(br 131
(k 7 10 0x821deeca4490c9d2522d3f85e832607fa422ceab5fc24d08bc6d47410300c292f07742d2498eac217e8d05242c3f5218167fe3ea78521f0ffc9e76061f51c4f13d7db7ba27c8d6922a10da9e7e498b43fb53addd42da44711e7c030cc8853420ef2c631f2f8e6521692729b4369de597e3bdb19c7c6349af9ae19c7d467a959292f01)
(br 195
(k 7 13 0x66833a358cfb41b4cfda060940a47ffa50443db1e0dbda067d00ffe997b880d0403219d1db1e2d018cc04bc43b107b43994873af6d084667413db477670ba5f3522782e8852178ff8c9de53b6852ce0fa8ba5f353da02f600829730ced8fa9e25086323585aba6d153991e2496c285d5867d31cdac132d198a902a483fb9f3a8090a27f4dcca49f19037f)
(br 163
(k 6 9 0xbcd3c546713cb8823b109de0d757522a27b340f7057b013f0ec42014fbde3e815ec2a025a184057f0c24e009fc15fc6e4050144c698294f7802e587e4773a029da3f23b017b03)
(br 211
(k 7 10 0x12b7e86e135f902c593489af891fd20962c25e91641f2503611fc9ee01be8fe4f85b38ad0b003a1b97f690bc7e0bc7cd16064a761791c9ee0a82a7ee7b08e3e062796be85a6b0e6162f336705415056dcb9ef4fb00c667f6018fdb5a4032501)
(k 7 11 0x8b407dcdb43206fa03efa0610806fa5f9d0140316a895e05e98491f03194b5f40b5f7bc01beb680f73f018ca5a0a1685206cef6025e248a4c056b0e5271fc14e53fbf8dcbbc36be97a47057b0305b2677015ac1cdf5b43edcbbc140d8442b0885c9d3065ec43d88733db6be8477b05030144b7d1f4d29e5a66814cc27b4c4f47056b01cb)))))
(br 182
(k 7 10 0x24c9c2122c4d7f945042b236a093a8986271dc6d96bfc810d7a482f050108465ec1f8193a2b18f62a89f2c81450025e24d03c44f97de078b481cc0e7c037745670b44712d3dc01c15900c941680206aace69a91f)
(k 8 13 0x30c3e30c2c6b1980af82fb4a384e0277d2e81b9a2873c11ce1cee39b4afb1882a29e1fc426b8807bd7d861084231809f834a7b19689e53a88822fb4a3b58be6933370a52613d7c4ea213cbe020cc048586c65e114cc6909d7426ea8dc692ed4858275d13d145d07cd9ea45dd32f176058c138ca6bcb0f1079cb653551241275d4703fa8e09c3fb5226a3e088a82a7510305016c6511853a2d0a21ea115adcc2d7c51016c68a0605ec65145218d)))
(br 154
(br 177
(k 8 12 0x2093a3202b9e33bd984fe46114a2a025e213e772f67450a4499d8ceb3012f19d4ac3531e00326ca01ee0326861261621294050e1c210bd3a190bc2f0fb0c9fb80d99f8294053ce7c93970025f5e13ce7d9c5d97cc049793b300232008ab2968056500f79f2a4bc142a414bf1c03f4bc9fbe9110e0f72fa99711c0f714ef8422907cd4a3f52e6ce1689732a4a4f8407f6a5643b930f701ef52272798590f79719ebdcc07ed2527a649d2c3a183267a387f3b308027f245a9b303)
(k 7 11 0xb407ed35261c2c52b0c984d33a2818f607f73c542d1a6943c453e3a2869e7d3a2cce69a7dd7603a95504d87cf0b44d87a90645b4abe0286093664e13525940dd487e9330c060a73b96903fa2709d3ce7c93c132c3e27af4347))
(br 129
(br 204
(k 5 8 0xf529d8c1d87aa385880a888e0a0629d8ca52943d8b4073d9544bc518d)
(br 214
(k 7 13 0xcc334714422a8828180243cea9c22d981680e7b2a89780cceaf88aa31a164cf1e02f870a9efb63c4c9dbfa2803e95d0053385b1d14b33599ea6ac19b847e4cf489ac7f039b0641303d11147f6746b1686b4f0cd1cbb0c87f22f115651306b1b4f0ccd68e00a5e6c73f92ecbc594dc471947b3fa38d8ce850cc8818c702b285ace1f922062db32f0107)
(k 7 12 0xa70051c11544140c13c04cd4e116cc00e7b2a897a34a903ebe0fe8be0febd83fa65a52f10074b96a2025d2a4ce3d89d8ca28a8600fa4670cfda8b1e19d148fa9ab07e2d1311c8565373b5ca2efb44133c2e881833f3af98b34397d90e67e74f15d9da5a5e020e11abe1140c17cb806019f2d43630ba068e10e027e12432ab012d0b33a0b53ce5490103077d)))
(br 124
(br 204
(k 5 8 0x736b13d2e00a34d548aa40ecccaa207889e97051860b4e2367c3e6c15f63)
(k 8 11 0x60a79781cf3d9cbc30d3c05a4cd4e0180409cfb057c931140caf3a81622954be7c5f65011f4303e028d0199430818a55f0034f39f579947c050d4443338913b1fc82e226931840c014da760289a1826a78da449f2fb302c5ece1ba645f59d7d8cb3b852453594041c2cd9abe002266280e2e7c6589e44132f97436303c40f12fe688b1044c3b45802269e73e0044d172e860173edace134c32603076c7df00c33220de682f71370165077d))
(k 7 13 0x932bdb40c4b278e71a9a4981ee102be9a279387430709abe3990e7e01fc78749032442fbae6a68392686c61cc0ab98390c6c34c98d2da7e03a68057503f3e75794980e1f5d865b40d1c0827624c595a4f2b5d496020e9a04d05650fa388607d941dbd914671f734910cca3391dcc651f3590ec3f262e9fc4268fcf7914451f87070300faaa381d8d9053c45055103797f)))))
(br 158
(br 177
(br 184
(br 197
(k 7 11 0x197844f23b980baf6d0cb3e732c8ca20d7b68189201a080a674326349e115efea40e9b980a68d334d7eebc5b97ecb769bfad7978af4b80c092e1a66ebd3c4d17602bee1ec058594b44bc091c249b83b6113656b)
(k 7 13 0x16b8c35d78a80b00d8a682d26d885a6b1511e0313865594db1e54f10771f571e68ea770477d6b004b6bc55840f71addc0c96d78678f7185a04295019f8f190cf1e1667c0c5afe07b9dd5e208622901b14d3f50cf1e03718b2009f80cd63207b9dd5e4ae6892590ce02db629bca0b6bc00b29df3400d79dc5585ec32a052bc226b98632f409682fd816b97))
(br 189
(k 6 9 0x3396251b8dec4f218c205473f0169206e638dec0ada055844332809b4328ab38ca03c4066443338677b655b25ccac20a5a0c36e36d2a5c3c423d79952e2a23867af65056b)
(k 7 14 0x35a5cfd41f62a1dd1cce0a00206920a9ab7b1ec663db44fabd0cce036ca023f59706fb3189e1ee0042d3ce7c1baf43338a9708761ee020a95b7b015f7650503f73e0082ebcce1f65b621f8d61fad8a8da3f358c8813288426d6fe055846d3f0052a03e602e6929a016bc61776b0b0eac23089832423f8647f0c86ebef2e0fd34320a268643ec650ca1e6ea328d6650f39b61012d7d)))
(br 171
(k 8 12 0x6b009afde48fdcf60aca278bc33c4f7b893080988a86b8d0abf86b050d60a320c969fdf4e300c358d9b8288926d845437064c414060285407e82801311561132d0190ea02c267c4988a8ad0a2924ec235abd3e35c38c8c17935801318715050b0271afe1e0ff1a310f512e9919e245480b0988a80205a026356004fdd4a1b878265b32006920a80bc8c60f05c38a20bfa621e2a5ac20ae353)
(br 175
(br 147
(k 7 13 0xa0ab28361ef201fb820ad601806b202d386b0501564b10ad3808894a53888da29c384d26e252408e0a92f201624c2da37821b7055e39c3d281382b6d38785832808a802322bcca7e0b2241fa274a1780ab0bcb2ac8156d004169cb4270cb4b6203cd6a752cc8d60fc6f041ad0e367f4aa75b0516c3f1e467045b0c887ce0c8dd280589a71521)
(k 7 11 0xac69564509d841405184ab2280ac31aa7160d6220f0502b9e0d67f26e0aa6020146c8da55381ea2956c1514105b50d1a0bc82b60a760d8154f029782a2282a180908763d9fc1e20204fcb270f16104e1e5389c45342da28d6451ca423229835a1cfe54c856c04530870f3535493b08305654e0241114d0503))
(k 7 10 0x849f8419c0ab6ef5373000c4988a8308a98a9813859893e770f622ca060af214d0c29878853430b41921d315316b0065a02c3dac269140c5fa1e6ec030b311108a220788870f056b530026232c148421184c5f4e35308610e92fea0a161680b0e5e0c6c486058111a763))))
(br 143
(k 0 0 0x0)
(br 137
(k 0 0 0x0)
(br 114
(k 8 11 0x6b499b0965a01ee66b499baf1ccb13d8143fb3db9f28e10fc87fac0df5e0c98be512c47c3107f95ec630047e2400831ef4f36313cc1c14b67c004ee4ddc7b029f409111a4fa2b0c69e607d7a4f080a0f802f60f89c0ec2133dec630a643f50107054f329ca23083d796952af03e2a0707c0fbeac203e2a07097b737505f0f1ec5f138295a888b08b089166c9a788513ee382838c27b0d3251fb491a4812b931f87)
(br 117
(k 7 11 0x58b0732c591f04727511447d043c00d397403dc151441275111caf07bcd80a6d3b344453d80352cb058b0716467bb0250459aff8b249af2ccfec17a45658c047c44138f6320cf138a3dacc9d628a5499c00bd8caa8f92859166fd1658a9c190500a9eaaa62a21b40ab62ced80b160e5d83f57307df1c0407691244b9307bd53f529cabca8959191f2b)
(br 108
(k 7 10 0x5f29ca207311d53e59a24c2ca3e0cb160e0c4bec6308013145cb8396be80c93a2c19315117c5b8b0ef760ca5819972d3112c5a0b65c4b16b2bd85a0a760e05f5202334bd7c8d188c9ce2d691f2b062c629cc544af1029ee1bc5eece5c818707122326728522d2091f11)
(k 8 13 0x22d046d04864ac1531819310c43c451115419052b510ec3f30988614f98e616503f1b5d98a2e5cb5f40509de74f1259163898969f80b47e5ec595131190511931bb2b0ce1fd23d789b1de5b6c62c6166a4754f3166bc2ffc8c387b888387f67f0d27e164c464ac551843f4970ff9ee61847ee1c54af1fd8c928b2308bd7fc4903dd66bc598c9fd892488bd658c4419066c419891547ea0cc4bd8588fdb2d98810f1608961fbad786f3b165612d1f01)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 6) 279 (0xc0002100000100000000000000000000000000, 0x111206001020408000000000000000000000000000) :=
  (br 188
(br 166
(br 137
(k 0 0 0x0)
(br 117
(br 171
(k 4 6 0x7f0f051e8138293d4dbc29052276f4f0d)
(br 193
(k 6 8 0x344d008f81a8a2988a1a360091400914bf9c0e9583ca6374a15ea42e052503e9a3587c048a0d67)
(k 8 13 0xda361789461268746ee40427fe751b013f0de198f30f583a138681a050441a4e536f0221e2239c8f84202d8842a6a25ee064840d91864ac3d251948a270d002de116136f22946b41fa9a61533f11fca61486823b7a98379cce28dfc6f8f1bfa4c214c7ed6d041249c520e91c4c1414dbc0a8e2a43c755c050b61a4e26dbd4d3d742da38a23d0eaae4513a3b543c232b1948a270d08ede37ab80f130507ede9ea63614e2c20dfee46f24a6d6c9c3e57254b)))
(br 157
(k 7 11 0x111f0357c190673c196b2b0ce220d350fe2e6f530a117d299c4450af868199d2b09a614e8b9bd4e4c5f1a93a1b2b0d43407ace95a1c63c6dbc0aceb14354ca42f0d81945470e4474506d782e3fb7e782db728435ac149fdbc7f0d5321)
(br 122
(k 7 12 0x9c7b558f8d430a999e56350f9022722b264cf29a4c7ed7c3d069ab88232b0f4d4551a83a8d9484c5d4fa49d072ea6d2f9569d051d00a8a1543f68b5e056ad3b9e53172b4ee531c8690856a6984950f73e64fc42f4551415210fbd84a2b068461506908fd8096f5143e2b56068ac0887454112306a287d543d069a82a0f1308c27a16cf53c0d974f55c13056745b3d055301)
(k 6 10 0x99290533aab74a082297c56e26b5b0fd1321fa0d94808426781e8a2b711a8711b017f17c6ae907c048b0942d53015761)))))
(br 154
(br 117
(br 165
(k 6 12 0x7a4b2a81cae106d566e5e489c1eac7431912c4e032974e258fa328eaede0471e4b390021fda6cf81eeaf834367)
(k 8 13 0x8e7cee10ee464236708c1edcae874140e9c89f9129a7b783d0711814230108dbc64838c81a0c8382faa02a394f6c23028642453cf43ade4f36019652989c14f40506b180a191d0f4aa53173102747039180e271d29ca606aa92d8e2c2709c320a0709c321a09fb961d4827b9618293e1ca5b7a3918010c869bd8c13866bc3793865dc742308d54a706cf6abaa11a386f63531757))
(br 122
(k 7 10 0x2e492ee0b924630fdcc188349264833a8fd83d0fcba0d0d7c0e47ed7c1fb3d954c45e4c1fb1fd8c61d1542a2e6208e0c07e8ba0c7ec83435f007319ffc183f5d5298bca85b2cd4b5532539b0cf9a531f01)
(k 7 12 0x4583e8b017f23d264da543e02320c86c8b009f8024cb1896ba1f8307e02875a2194c2d076180e032362d079b4a83a390390d7c04168382d071d31c586797d0e4dd20390e2c2d0645aae391fc5a1943011f610032601c1f550a809f8011d099532b170fd07c9f2586dc4249ec8855259e8f60ad592c75dc0707e4f41d1ee485408c88f808f6553a52ceb43931931)))
(br 178
(br 157
(br 117
(k 7 11 0x1fd2c7507c5f9d4a25b387fe6d14ade06b395a7f6d830ce0995dbcffc933e0d54cce0d4acf249a9d28b8836d083531f2bb78ae2e26d6d72f237a94ba8d8291fdba831cf0fd4921b533c95c5c8f0a463aae99f59)
(k 8 11 0xa62103fceb4a498846c21672c80d87c898e72489c5896752c86f83488d90bf83e036560d3106c7e0c20c9a3ebe20db5556e20df48989d4b14b5e3606dc56484644d0a6356d529646c038d4f4b2a501f25f174b7aa546dd453034d60c570de4d1f1653a579e528579e4786de4d4a52c8d37506ae6d3590d6946d4c5c1322d2c7e139a84e3d1fe2a9406eeb396429835b4e92fa9d2deaea591baf29))
(br 117
(br 82
(k 7 11 0x2b8a66a0b9bc5cbf9386f830bb386f3ff20db44c1ffab90c42323e14dbc5924cd87929b7cf87ff061bdcc14ae4deae1f2eaba0f8ea9f164eaaef2032dfd28f0a23213012123002461705c173f51e42eae1f215c5c4c4d88d953e3789b60c2e32560ab522abc94e32172b19479270eafead02f726f9f572314eae10a98725b275d0d)
(br 100
(k 7 13 0x2e08cde0d9b654b3b81f0137cf8172b05c7c653ba7c0f8b9be6dccffc352e554359f0561fd326dcebc9b6b3f50eb3638b74dd328366d2c009493f4621f0c775373e1fabac2306b281b369f914913e174460d491cc1ade194b9b1cc4e0da13ac4f8c9fa8320d49915700d77afd136579f3fb43)
(k 7 12 0x65dd0fd883360ba0fac1732f38ee834f86f269847c3cc9b1493e923ba0c7f9b4fb7a08230fb88230fb88b85b2b1bc7cc3239b1363f6499fe724c4dd189e576f27d06e7b93ff0075b9b495d4b09e6a2a81c072790cae1f2104f5cc1a560f47d1737b98da79271f0c26f41084ae1f2276186f410d230b652011e4a143b905f15b4b495d75)))
(br 147
(k 6 8 0xa64a40ba687e8aa27d2636593d1901317054043f40114c540dc7826027a520d964fa323e2640385664f4a43d195d)
(k 8 12 0x7f20c647c95108013d2907f0c809e8f89e0530c9c8c036027a12cac22465200442ba338f89646fe106ba222c92696498046cac65241c118023e35af0ac5c15cea041741a584271008dbf8388f8ad6c0ba6c6c043f4136bcca834b01b013d268f82da59e958961b552965620d2c448c1c498d8375e3f8363306862630c8ce90ae1307015d0ee0cc1e7a2dd2011c8023ba0c650c773a4641901571f61))))
(br 184
(br 202
(k 7 12 0xcf24d7c030c6449c0c826033f07e80e027a5614e41515f30c9cc305b235665a1891934b072301c4e51064ce791391e52518d12206de6a1d1f54e6714e4feb3c1c08039f052fa415399e0c6101bba5b193e970a4010fd83244770f7004ef2a3b8fc9b0379d709229071893691034b5d)
(br 130
(k 7 11 0x30c7110e4d860e461e912610f6a69a529e9889a61498046100c8838fa723c906ce863e136020cd39f4cf5e9f05e437d0a69c6e9790d9e0d8c0c486273e07ce40e310050ebc0c89889953c808863124c9cb81f0397c1edb339780e670d40e1e9201c3e920143835d)
(br 170
(k 6 13 0x1f8012f09802acb5cea5e438f305eb36e2440c27d6468030a5f634a731d324c06922463429391321a5d78009feaddd65e1315e351329ca7d50349a58b9d60ba0692434b77)
(br 194
(k 7 10 0x168995e8331978067300cee01c8a492295264a4bc2d13eb0b23e6301cf6bb6e00cee0d40e45242603a343e1dd658cbd9c03418de6763234624db540dcc2926c0d241705c5214e78d4073691134b)
(k 8 13 0x4b3988d67d33adae2634d06ce8605c720b98a58b2676a8965d537320c5a4185d2c4c23034e46224c52966773254eb836b898836743a1db002f20f8d4a526244310159632181f6d148a62e63136b22d6b9d5e475436dc7985fa954998c38ac948a28d3188c3ef224dd4ee0f8bed92687d61140e461e644a61ca0a9c7c03d4814bebb6e169fd4cd4c85b2207de55e633fd973b83e2e83672f)))))
(br 190
(k 8 12 0x7187b1a09e0e030d2302123139c84f2109b2e8313075d17c8b01b06266a0341c8a270357c450699ea242461a81cbe1ec1c8574cb2845e1fe0e06c44fc0bc8fa1822c0203070d0bc848c14868261e6f35135a602632033fe78781fe0f07178f8b92202e267fe1e39c4c430380c080606cbc8464a646c374a52a2e772f0f59106c22786d22060790d2e8324403b99f130042109cb8013d832f2d63)
(br 130
(k 8 12 0xd4f32e07c19e827391881fe008c83ae88c25c5289879ac68610ff0c24d134a4c4269843f4ff1a24e3cfe610f4a74d012f531f0348c5c036272e52d781fa7f833522c8c1fd257219131e4a6038680ae81fe298bc792d013f83632c995602323e866390cfa0c8bc52098bf1c861a0b55c16c18982e5e4353029754181eca54dd5262e360fe2fce419689db837969f88755d3ee38a47f004b4013f8667c7f759fd4f63)
(br 124
(br 170
(k 5 9 0xd8fda4c5b81849d28d92d6e0e17cda961ad274a36865765)
(k 8 12 0x184c6a1d6af6eba1e06c8c6a0f4ac3f6ea44364635974f08c310688d3d940d6d8bc8304c831bdb00391492450636069bc4c3edc1b0bc7f498d93649af8c6460c5cbe904414680c009e989726f139fd0c426098c774c39b4f39f314fa410321b8e24c7ec6abf2e9ec60992c3fd27bacbc3c926beca32a0db4011733e2600ae64c2982864da5f834f1b0c7a5973ae7c0fe3c185d1fb0274a7fa4b1e4be6d1b65032933f5328318d464c4425f830627eaeb9f4f9143))
(br 148
(br 170
(k 6 11 0x2341f40c141ec4f620fa7070a53ac32c48f37d2712c365b9fe899c806064fe961b12c3722431b5e0c43e07f8397edc5f229adf40c40d24362f0f1701c7d4365)
(k 8 11 0x1353078261f40d2d940114c4cfe15aa41f0981f1aa60742018a62b026a606ca1580246818f87846099aa0657b6360848c0d40c260d80a98f81b03098951b012b2f013c700c0e1e2941d94ac4600c26560341c8c2b354f6b17c4e1fe845e4f3500cb2988be026d93e0ca35c96c4cf46dc1803108dcb8fe4884c659544ac144af3c656b1085e59042322f911f8086551032343))
(k 0 0 0x0)))))))))
(br 180
(br 202
(br 166
(k 7 12 0xde6d2f918466f2a8e4be3a1b8a81b030732e26370a563aa8c97c1be086f8a1bd2828e958cb095a5ad2f313b36ddc7050152e2aa61f86e0313f2e10540b3e6267e23a70803391fa59b4208980cb495d7dd02d368326deb7f1335c825d0301f38e732d974de6c6d19cbbae370b002fe0337f872011fb683f0b01eb8016d07e2032a49371b0d)
(br 163
(k 8 14 0x194190e4862674b08c604771dd367fe0980c03464de27be2fc98ee0349194eedfe378860f6707f9fff086707188b60edc8cade37926dd5a063f114b00232032c70701868410d1e80c3c214367000918344c194907308c4036e4de4e3f0311d70075b3d1187e2a06e387a008845413e3868c84e3f08c1bbe9579074135f5329dc0109c0e6dbc4b98454460086af8216525664012448794e905a45dc108046c27039b4937)
(br 161
(k 8 13 0x2add210bf85a02108a256e90080d5fad4303f40ad58c9fc368db5c0415844670d193f905241f8aac96224580436b41ce91267f1106c593a0dbf90c68cb748938b5f00b0c445f0086b09ae49ab69c1106b3896035bf5cda82004ac654dbc8ce1a3606026959101114450537873c14baf888772f30e50de42283d4be6f00888ae9c771fa089b490046521792ac0210d782601652b08406010d1b37)
(br 168
(k 7 11 0xff3a9607f830f06436043787c43c1a967fe608cec10f07a5e60687c43c02be9054e07e80f0403771d4b1100d130f21826098de08310f0341f83363340ade17983e21e7a189021e20e386831910021a3687060da443d06cdcb968de050020a3a491bc07bea9c141d21836410dc19b1360a41538214da48dcb9d2050147b4e417737)
(br 159
(k 7 13 0xa208141caa0d9054434190fe6e77550029d19268341c4d8272e5a1146419af3b9b828e805550c81c0752f225a0cc0826034b1bf081603204675c6d2f91e9d193f17c3f4069b95c055f06ee21bc4864c43f06d6d725113013d)
(k 8 13 0x821a0d9043dc602a2c3d028981e61b270309b010fee23fcd89884dc068294e0f30d938194e139c827ae3f8d81310828364e6f5e29c826eee3a1859a3f82b78c15517f140ccebff8816bb3806360ccee58e216c582868fe068d40d5f71061d70be90647e6207844617d06819e9d63e8ff3a7fa3e80b01bea94475c9604c42da36108264b11043361b2dc10fa162100c42d711244365b2e0289d114b771d8d))))))
(br 181
(br 112
(k 7 11 0x46508b8978100474ca0297401194e48c85e440884610b850f41e2970b8158df437aea9802cb80b8216174472f0202b2821008035a15051d110271d05002e30788395c8112c44009e84e21510c44e211dc12382c28f22fab81d743c050645c5b16c0401890c9e80239232b)
(br 192
(k 5 7 0x2e878465d0b11059194b471742b1981102ba232d)
(k 8 13 0x75d685a041943ada67034b244c2312d00b00b083b8c1d0b66c0082908185a623603db4ce568891dc6168474b0adb40ce40891c3a066238c610f119c224705850b88e3a3391c40cb8885a1140db9183a48a611c2232056da2d0882c5802119c9081821078822474082c285a3a0e91ccb8123077185a63a61599c61009695a22470441875414613d2d3106105850b8744ba294a1e223a94220a460e15a06266741d4b8dab42db4612d81d652d4b02e230b813913)))
(br 195
(br 166
(k 7 11 0xad085f36859948c154681c742a54a331a06704cdc5528284b03064dc5c730e672053733cfe064656508ba670b01e0402b282c37a16f14ade669c896d32a7040f50ad2ab95e57e084203054de9414744404d2b420e0de2c422f994b82260a05634370275a060adea64588402628024206d6c9c0c050333abe01b3c68da67314c5414080637a1c7070d)
(br 112
(br 163
(k 5 9 0x7c44615c54460ae3808ee2b8e88c6423792f80f2718e2a53396f)
(k 8 13 0x21009dc01464344ac48145cac8d015bc85469bc4c2b11e243e20886ca8de4e6a01c0a1a1c81a0e0882cc8071904415dc0bfc9ce4115282b7872528295842378642b36108225e6cb748140f10285696bc7d5ba965c0c9be95de347401474440db701b6f2e1703d6e0f88151ddc1e51c05111bedc743e203814366d8c3fa88e6cf18dfc2a7205a05e4396794afe812b11aa21a408ae050e40b5e771d329022b55caf390041474cab21dce54265411123))
(br 178
(k 6 8 0xd4141d310741c0db7c690a152340e3a07704a58332828980a0169410c681ebcee3ba606f770ee922296066bc0377591d57)
(br 130
(k 6 9 0x632ea185c461fa38c041339d4a37323188eb42c254041c11b8ba5371a119751a07131900a5d158720723137f)
(br 124
(k 6 10 0x34350290c1a4680c8f0644832340d4900e1a26436304c05273507c5743c0885fe15b739468262b8166c0c5b9c8060a89c6cb8e80ae13680a233901446063165)
(br 190
(k 5 10 0x1b831fc7f068181b426501bae16460780a1a6f03634d41b6301e0e435d)
(k 8 11 0x1d4882c0c475e431651443c3900c171b2e362370435c700a233965234975b9c8e8980b609a87d5b9c81b0fd0192e171a3ba60fa3b2e669fd411a5f0b281d7d03d47050c304774c651820a391d1306ac10f039c113033560c925dc03c1571d32eb8c1124d43c031dd2477571d046e6cab211a8424b19743c79054c472098295c392b81301e090416bc1740d25dc740144ce45d31654b11)))))))
(br 223
(br 147
(k 7 11 0xf43a1e80a02958ed2806b2841e0a887c28fa3a154f4028ca895b6806809bc082887881614c10a31200b0878c205653d07902e0aa9f4a21a5a1443c41ea288286e0303c4b6519032379150a0404f45f19464813eb041434c91381fa93051d11)
(br 177
(k 8 11 0x1e0423296ca14c1eba0b8560afb020fbc2ca64902fa06a7b87b684655001371d06be8320c96aedb98e1d02e3a1b5f5946c232edb8866390e0cc739b285602becb85e06945b85805978104e7a0d02b280a1e2202805015854c5c02958e80a1a662b884612489817810f40a1f122c26c21ec62187c439b28c91313879e8420300772021aba1cd8e39b1f2499970d330e65489888735d2117b72c90d2367)
(br 182
(k 7 12 0xca14f24015517df7043e9a826561f5c453e915af853158bc585656a9808ba14c5d2e657de18102722328d817eb014177d1754f0414f057d536650b8d9b85d5f298197d350a22657034a108a74a3370554139a875f41181806261ac597c012100dae3f27516d042a2171a86a30afb180fd56a9ae8615f2367)
(br 192
(k 6 10 0xf0303e149703cf42e560a62229b381813888bf821e13e38232e6eba608ac014b9685f6123cc96771765c0156854275dc137111d00b531717c052b1d33)
(k 7 13 0x130c2a6a200834ac112304b2a87b38458c53042ce1b0d330de1586e082bc15118c2b1d7d0ae9442e08c2013d00d7d0f630842f857040474442f94c574a004ac2f8080c421a36666e0c3162e0d0276f113e830e59e8794c19e5868187a1d5580f192a869584e37aa813b3dbc443cd407b78361ae92d81711f48fb16c2be16d56de29814cb32c14741b330d218d)))))
(br 147
(k 8 12 0x2a86879470443cf404db434649f46452878855e4372582888e82202838371115044344700a1e5a3044d224b113d032fa065f434d40ca5a0421878816943cb043c41a051b518500a3a03f5b405370de945c5108954341c512aa0603602e200c49b9e81ba500a3a221ecf51c52aa9821b0551192b01e5a0dc36048e13a741d59035f4458c3d07a06921566e2a021e8731115195d)
(br 192
(k 7 11 0xde0d030c201478508411a10442c596681ea228e4603d4460a8a04158e172b02c150f01e048e11834b71501aa615c7010342a01887bc15c719122a1058881e47376f10c03f53c4f6fa7a0d675d04ede038283256038ac5909cddf51c2b04eba063795afa4109d74dc2eab40c37c890ac85681884152c44740b8bcd2e16810222bb90a822de17a1054052b1d33)
(br 102
(br 182
(k 5 6 0x2d1746b020d4343d2ea990a029858c535d0f67)
(br 187
(k 7 11 0x816301ea0553331704f126102837155d14ccdbc551384e0e3f908c20dad81862de8295404c76319c27c75d0d0fe06011fdd23fd58361bc88fc04848c07ab6827029b868053736be82582908d46f27111d)
(k 8 11 0x3e8a25a3188c20a58e88806eac281ec623670a1672086c3463b7982c50d533308cc63ea94d40d3318c37be9a81a67a61181a67360d5f474dc079f534c219f2c34171840ade0d53047569d015961a4229414050ebe87a064defa3a2219c143c050d358d03c42a19cf42a32c8d0a0a220788545d3d0cf0a33055317447857d04733b0c29743c31976dc051125caa27029990202e391a1ece1a078da477d1d07)))
(br 129
(k 8 12 0x49516f19c661a00544c6378361a661f43474dc1989c0ade2e972010d998680d051d3a41fb0d809180d8699836c609dbd747147856cfab18fa402461561a0a2add2de4e3a6e72069cc3f6009741a365082c67368d876b45d0e41a5dab0bb22368d809b8338db181133b299a8e46238e8ceba920e118473a014749d559fc8ce44e8583b22119d2a2330e8db78aae763ab40a0da891e0ccee586c68232e8745b4a17645420b6743)
(br 93
(br 182
(k 5 8 0xaa0d434a62bc18111a574a08c0d359150823d70b67)
(br 112
(k 7 11 0x15010ace46a0a96c3419a5d0a028e88866a60e88c230e8295d28e30291a2e0d015bcd40703c158c0788342b1a158281a050a838ebe8de378358c560e40e222b194348c139c8020a06838eac8071d02a230503cd85633a141)
(k 7 12 0x2d05204036d169c9026d16838de5511846088ccce060a158d635c6014e37d7b07724b602dc838ce3371856358d05c2a231f4747f2080c341d3cf4c4719a0408c0d645b2206773ced70b4911c6701e04962200d631a87846ca220348d9c3c91a3ac866232d73)))
(k 7 13 0x67a4020a6e14fa6343e878461e2532a81a39919c90c0cb68440d3305030320be908c1e20d36823e919028185940a495205368d8466e020e2383c119bc3a72070bf4df1a1c8441133055fb11dcc0da840c0517ec882fd91773701ece8638ba5860e8f41a232186a3921bc872da2890c64330502233493986ce9376f039b27))))))))))
(br 148
(br 166
(br 202
(k 8 11 0xa8cb973d19c1782d4e5d8e1a0a810804541c009783ea0e8a1a3a0380f160dc343a427580e36520380c1bb914916033f270f084560397c3c272f9141302e2c3921af04c7e6a0397c075b1f8086b98af0b17a83a1b868fd875d78587ee2c2b0388a070101f3c00869a8013d0425e0d8586a9ca87519d3bd65e1e86a1a1c4021a0e1e818d94e680e2b0af1d0733c02be1e19a0a0980c1301973d53a5)
(br 216
(br 177
(k 6 10 0xca67014742e22b35622a423285cac2844c15029ef6c5d4c028428b7b170529600aa9e93a01739564bad0a8e878292f0eb1c14e6b28ad211489c3c63898c72f29670d)
(k 7 11 0x2888c2a079e8aa01098a6552117718212776d4c1ea98389790a2c37340d05c7a14884354c3c35069240dbd65009b7a98180d2107a17530d4344c3d1c434a4bd9c1410b989c261089c3417588ac17531cc3c07b3592a6270dc5084299089cc21601b9a7587979482e0d1b62ea6273a0262e4b9ea982e3d0f0c713530d6739))
(br 195
(k 6 11 0x1fb006545c2ad4c840b8988452e229f499a2981f2b4a6e2385c0c149d3382e0f73016214a8a714299dcd390022db11b60aa636c14a51d0f1cc01cd0d07)
(k 8 12 0x6361e17c3cdb53170bc53068fd85e52298a60a3614885c73b9a00e4e828ba98151857f3c07406acc20e1f4a184020e038680d0705c154d9c08434393f982ab05135333d061e28417a61b1b80a134154c4f6c0140c952f5334d8edb076719c0080d1c036500c0721671fb00e8e0f40d94610f0e402cf1940d9e0dcc27e81804530b027390041c847ec06a985e423380ca8e201718391b030741c7154c34bca7341bd4c14078808ac010f1ed564d5307a5b1))))
(br 170
(br 186
(k 7 11 0x10183f7227fa01a582a3c868d87c2106cc47d538182826bed7816935f69f340a43c6e941c16834bc03008370fde6abe44ff4a506f4a8a034bc0d3709d7db87d539640ccd2904dfc57be95f4e59374b07f7d069bc7343fd8d295a7f06d78d9c82101be9634a7943)
(br 176
(k 6 9 0x374bed787d1107988726a1caf803050ff3a5294a2226728a3e83f26be8340101d8e68fb4a00e35cead0f07)
(br 216
(br 177
(k 7 12 0xdc5e031ebea9c7206ce4059bd5f56fa61097bae681e204e369d0f10a442051ccf9afbb1c2106d68c5208689e21fbdbe8aa78270293cfdc4f150727d37883e29a51b2451cad4f7b11c52db8fa46d28d86f11b248dd1c9e7ee3e80b1ba51366f6e47278a8011b1c5d28b00bad6d5806294b0f)
(br 187
(k 6 10 0x4c462c4158b0188846431a350153faca9444fa1fc8406461f53c22de4e1087f218d044fe4e131f)
(k 7 13 0xaa294e07868442a4e032fa7ee09d68547c0fc9a1a8a02d1c1a1e0f8a8d3528789f413018064705645bc41fc881fa19019fb94b5ba68a1c5225e3ea744ce918859ad45d327064fa3f939a88c680d07a887f0311054df4e2884d31110869ca7034504ecd0d350503400dd6b69c1f989171a2a08854d40f2286a0fe74835a7f1105291310d00d6fada7122628d15274f)))
(k 8 12 0x864f29ca7070528b1a4306b1a9f9a0d8031b8d14e068d4f21bc91a5f054be9e2f89d0c17aa449e1ee4693e544453818071a0d9885ea9106202031b4f79027152fa784e8618803451ac692a294f1107f45030046a3701a781a278a98845038d799bc106a5f21be8be1e0e4bf620467f39450e4d4befa0dcd03e359507c02031a93ca444110447c350182806358d14e7d1b437997))))
(br 176
(br 165
(k 7 11 0x6eb5728f08fa413ab145420207b094ae9285bc6a055639e1fec54c8309d7d5806c31a2856c62a954c2c80aa87d02e954c542ab540c5895694fa021e3120788441e44805d2fa3229c837d11613116c620a8ce4523ab2ac155b20464a167010443d01be806010f6107)
(br 159
(br 102
(k 7 11 0x7a837254c1926be92e65050a60f1028e43cc390299239db4b8d95601ee404b6fa3294e96c463d28a72e0c8069a5b0fcb61e25333d020bb74e07e87312068669c1fa9cdb5108a18fe724616c0c65408c982a57f0545)
(k 7 13 0x231b011b8070f90e49f2b122b988a32061449b0fdeac496c0fdc4956e90fd8c858194301eac3f602274051b1907ec1988894c8583f61fa180af838cc9fc07190b0326207019516cfe0140e24314687e88c4b4083c591e67d5805035b096720788341c5b0dc5f5617ce8720d4ebf82d793a0da70bc0d0cd386e03054521))
(k 8 16 0xcfa1844c160f2f8225314c2275b3898ce8123c5801f4be94d3e4d63420dca951f9abe9020b0259ed7a944d948a220fcd43418a2c43ca0f54ad33121a34133903d57ec39294a262f712018e4133d9700c3901f496d569d050fc4b809c86a9c28721081842e900821b1cf006439a08ac4420a0435ece17a189a036502d9aa9db7d0704c42308580b7d2c8fc057c137481b161c85f1e420385e0b3912a5eb2179f808fe3f888d57f7d034523)))
(br 182
(br 161
(k 7 11 0xa35c8f28e07ca2dd2a25630af94a52a7a0cca0e2603595060e63cfea23ca0d1c8409958ca4f0708f7251079418ddca7af8fe3f03a2808db3ca38f2a20c362a24e13e0c1c0701e2f2a2ca269aafe074503)
(k 8 11 0x1fc9c0c13c363f971e67c4c0606c221fa47053e0cd452c180d6513aa60d9b011233e83328990632d282765795120c1fb06d02918366a98342453d95e4d6144d1e4cacf3103263063d8fc9da35c81ab6262d8893f0c9897c3f2dae44c04228089c0d8b0fd4609c0a328a266a33c4f06db4b80700ec43c19452a832b127732c432210849de4038289c188289c334e27f8046503b1a5512b))
(br 178
(br 161
(k 7 12 0x388049ee61944de41421b7321139b84e1c5fc7c4ebce47f0fd7e34710093c1c8048734006c4e40f12b19e15ab25802f6fb5e20d3c3dbed78883872010af733929c829e561d42965cd13c3d9cd7b9be873209f6bc9e221bae67202d8a9c654f7903)
(k 8 13 0x137909c4513c6b3c7b3083d79620328b1a390d2b011273c83faf533115e4f5303011017b0295ec20e0c27bcb27ac41e342701e2320c805544e005ed439e33f34f34e62284017baf072241a1880c070c49ea5b65017b4f2b3d0c21ea0507903056f056311c8271109d9e36bc1cbe8af4f1532550629209f4453cf42ab34064523f9d47e2a79163434d4af6695e1e1435e1e57e69c861390e43fc546520d84112983c2a808fac20e285cc736719c617d1339af3d1f))
(br 184
(br 171
(k 6 11 0x700d3c04c52917b64a7c68a53125ce47ccd468e601a7883d59a9ede0e47c54244523f4f8d0d)
(br 165
(k 5 8 0x308ce02008a8c20173668e48c61164fa6720d5ec20e3984ce401cb88313a5313d)
(k 8 13 0xb12c0bab7115e2722030297b670fd3c040c988526aa444c0c308182ab9312701472307bc2a7b3100631c1015e53d4c13dca02f61ec04340120e45841c030f6020e463081e4f0700fd7148a7af86f27038d0bc19312754e26269fc0c2a9881c040307e8067e0c40ef6029e567a4897c0603a440202891593903914ca06466099448d7a546760c1a48424d8188a18bc99c04bcc112d944e140f505f820a00464f4392301f22010d2b51)))
(br 186
(k 7 12 0x27e686701b118402fa0d0364b13e44c433a989896520b67b4f2b06c3c27cb802317b53a504f539114e68672f00c6c3933898260996c52020d8182603914f793d01b061e66c0c0d5289f206a7bc8980553069483679590037b02a986e1b226a2c69c5502a1ede2367902ab11ba506ccea50c4c2f39e0180101d8d29c846610751)
(k 6 8 0x1c829010040d3d4c4514c1403cf1ca88a6cd03ca706028017d233087a1b5e0e278294fcd01c974f02d78149ed7be99e3927bc829070d35))))))))
(br 176
(br 204
(br 178
(br 181
(k 6 9 0x22b18630312c4ce469868143e2b3138403590369f0375570a51f0b03d48a32860374c057b014e43e0e4841a461d08c410d2b37)
(br 195
(k 6 10 0xfa8c8f854151d14c341f107c5542a722680c04c0c747d5c268f8541fe8605feb27ee17f9fc87fc20980c0d37c50e40d038505)
(k 8 11 0x42130f07c42aa2243d40fd10bd8521310868554c551854c07c4984f462a98a2aa1a0f87454c4119480b1fba8fd81194a582d248d034c46c3f0541a62213706ec623133903e1ea119c854099e8421ea07e885ec2aa6860f8840e4a4ac4d4982c7c59218d0829673a9526951b1302c0d85f481f1b01610053f15c1a36020d85836951337124e71b805210fbae2a9431835d504e71b8274a9307d241f2355c1aea362a90c720505272050d03a0d1b575903b1)))
(br 184
(k 7 11 0xa4069692130fc029fcd9bb28031b84e340300696260080cdc1474430744af5be8438f018f69cdc2c2f51fd49bc175a482bc175ca84153a494a410ae9e54dc0a5d4c3952fb257748f1c4843fd6a818373fd019b00c7129eb592f1641582cc4293949124eb932f073be260c47c566e15893a51f4381)
(br 130
(k 8 13 0x862f1bbe837db21d388726178dd640698ce42b26bea9dfd43aca4169205a18539c859b87a2b29d5a7227be07f143959064191fa70f034463187831490c4052673b5c6e267a6f81fa7fe76b8464584f7cdc4d80a2c1b29593904c2f1bac9cf2657820a6c605f1261531f4d0e30118aa8be531b95df54e7a04d8c3711d39cdb8431f07dfc30c2a3443308fa981bc48140526132ba5)
(k 6 8 0x2b952f234740ec69d63e160584cb27502e546c0f5f42c030d07d4c2f014741cb185d78390e58c3e161da7b7))))
(br 108
(br 184
(k 7 14 0x4c2f50b987ea4913b42262f87cbfac20978e643477500e313ff24871eb3a9d72a1174d2edb5f0d4c4bc1ac5a19281f30b8c1f31731abba38f5978a712eebad2419f59abbe2604caca51f438119c31251f8a19d2859c82189291a611fae48d039491abe5398e99ff818b9f59a6523f3f50ac62408fa19c68d1941c195f10c7c250e98a4866810adbeca20a3839e11d134b)
(br 166
(k 7 11 0xa4498b07055a52f5f003d8d28788be13392b00a27cb39541cbe0b69606339eccd4b065541d1434db33860dc8fc6c5b1fa5b7885e03edba8be17c265e0a4e98634db114be4137b07a504c40899c813a533c683e4f90e429054503f4970297c8be13c13dd897972450c372c92297c826f60e128e4a1074be153)
(br 154
(k 7 11 0x1a3524c5846158d4142b9525d4a6da94157cbc3a978550e819262c35298ea06525f3909269a5f083f62f0dba83ace9786e946f15b856d3e1156957c3ff0fdd61ba50bdd6546124c58394a1af08050a9ac5a1812f84143a35db03286551a88a1fbe9a63555e1970e40d550f6a60522958d5cc99448643a35a531)
(k 7 12 0x34a6650a46c1fa10721fe116c635391c2b75f0f9ebe8634d1c86814b3b189a33a9d847d4c1f04389308fa9d280e195394e39970e5943eb789d47d73032faa7e1432251e11863121fa19a52b81335b623462961b6f104c374a468560d317502903394681a6252872962666914815343e103c4310d03d54c2907cc5f4532f826561fb17347))))
(br 100
(br 212
(br 195
(k 6 10 0x149c852064a0882f014d52842178dc04e46fb5494220d0323053036705f1201d0888f8721c92b1801d08525e2208c0c9429812b)
(br 209
(k 6 9 0x3906b188c4d188f88e561f8389c91c78ac841549405476308f4205069585529109de6f572308c11611f0314c436107f80d02a3b18438123958034712a8e4ab38d811552f2301)
(k 8 12 0x560281c4615ca607922995df43555250624bde8061ea5617a84532a929a8fa40995547c44152b842295307e422907256110694c0c3d41f0c4942903d40c7ea60d550a4509187d5c150fc7cc5f51c0340c8b07109188d2935284fa268f54c7d9c1bc580f88835c49fe1ea98d4312b2907a4a188dc5e3e14e04552563086fa570dc5e0a5602196dc536705342149783e296511014355519c0a1aaa95f7c355325034f9)))
(br 236
(k 8 14 0xc3051864aae461b80c5e560186757011f06e0317958be1b8bcac1795ab97be080c54c950701850db01029162100b383839650bd9db68a460dc5eca1bed958ca472dc447c0f80a2c8b12a36020347034a6ce00cac955dec4a8a54c0728436ae4627d246e009795837179085e521881c5e023f5617a8254fd17aab85ea42095241192ab86ca44680d5c6f169608fa63724c58a4035c6fa1887ab286e03c597c521e0a41c292f674f90dc921b8be54521f4535)
(br 220
(k 8 14 0x19c8e0605343d6018a52cce188a60f6f900c351c07189280229074ce4712819fae983181a38941298c0c4701c94a52c0fd77c1e5302920068666c0d2c2901d0a389a0f1589b17aa59373e064a26c040f298157284238c9fc9b811f8084a11a36840d0c2ba6c0c9b0108c5652618529b0326c075471990525614a04ce3e33b1a99785ea4d8bc0f81d0803027f640b19424097d806019b17aab8473f07ea9b012f9537)
(br 190
(k 5 7 0x298150807808fa541f1aa34a46c759083652952f)
(k 8 13 0x17995f410c0e8439652b05782eb0d878a121006461a2546c011f0fb705615cac1e1f271290dcff1607f817d8da7c7c3c2f1b864ac0604351c41c0506c7ae2353145b0c26d2a1fa948d9241c1503f414ae55310be46864d937aa5e0253aa4231aaa8053faa8d4863f26d2f7ca70347a231aaaea819296e50e9801a5bac4a1e924080f8d4fec0e84dc3566c0c3a97d986359be90bff36020fd45f6eaeb290058635952f0bd4250909022f014311)))))
(br 92
(br 212
(k 8 11 0x592a360592c441b6708b4522c1c0d08af918227d1f043c539065f422570207c3d456110ac6a14cac6a1ea1a1587c57237d06100af91839210340d050363006c23e1f48c1a57628e05e268a1f2f80e452f8686e4b0d8173a412b33056ae8b0d4009e8ac1ca42b3100e3529154c43357030ac161540a0d571881d88754aa2c6216268e4565211829232f10ea5231ad034525)
(br 228
(k 8 13 0x3df54e160583e1e360f43f2e4307c6afe02c7c3c19388d40f3014651202570203e2185c0be83401a5cc23e1ece04d365e33858952f059b806290a5943a961a8462b9d039230f8ad94860f87be80f1f15d381f436781110326201ca43f8385b8b0c3d1591e1d1e8ac1c1901c36534e0360e528a0212e07a283949a82bcf328aa2a92e9d5c0130838aa231543a4591d6a28aa45350325)
(k 8 12 0x9529edcdc0b25b38520b02cdc0f95c579b031fc4c018688c0a52968e00fadba13606962589a38063a26dd5ae0983f69b03eb2f35c2ccc4d8082b193f8981fb6fb37c1f3e61584c635e224325633570b1fe0cad0341e11135f43cc2b1e8140083f286a1a239d07c4b076708c574e530211a54be30c02be03052180b5f0453371018ea023529070ea02c31d42927ea6d2c0d5c1a948ad750b0c8654b033125)))
(br 84
(k 7 11 0x188bc0e82c4c22b8b3c9d532f0c45e4bd602c3f6621842d5ccf29b0cbc570fd81a4f922979986205aba3ba81597e0827d6059125ece058025e388044ccf5ceb5b9d647a50bc8e8260adc160f0e91e9cdc31178162f184353125eb02c5e02cc4c32f2523ba98663158d409b881a0266158051c6c65238662b0b11df4474116e4753002661a2b1b3773)
(br 154
(k 6 9 0x4774a6c0d5c6114caa071a89eaad45038b0e446350d4bc970d4142b1a868364b230329225620707e8033902c06aac61480c7e153531)
(k 7 11 0x2cca1b2842b98df42c571bb70ca7f67d20942654b110042f91886b7630f8580ddbb183130d28fa9834224dc04ae04c50886a1a08c1fc50f508c0dc5cd2b00d16291085082c0c8c3eae0f98be8611f148841f86cdcc20218c8405290defa415715caa7d1f03b1472bd060188b165f0d036024595c0cac470de849d0b0ab5e452f2133)))))))
(br 168
(br 124
(br 202
(k 8 13 0x681b22321fcc238ba504bd420cda7d257226026e22e477a57c30dcc58320c9e8321a6326c32e52e331fe0c14dbc1b06754fab923163560d3e260b61a0a62063aa6c1b20a74fdc41978ea83dd30ca7378e618dea60183e2a7ba1b9f2107ea03c1c88bd42f5488ea831b5f458369f2101d4e53a181b5f541902ea0ccf8685ea3aa0c6d2248cf9e988810f34e902363303f6373e2600ade0d1e8630b0218862493c8d8366f221b9d4791b3f9b01)
(br 190
(k 7 10 0x17dbd0a230c30a25cbc267a25cbc8c1c8b0a7c72f21214a7089186a1a94c04f44c140d83c0c8361046be1f109783d029843c4ce41632e5e464fa5cf55c17a84ebc2f5974193e2583f5720f7831b04e04054ba7c03839143)
(br 182
(k 6 10 0x24400baa7c01838102f59741979072281110c4422294c356797886221e513d48810cd3881015313e389a2a8081a8a00462e930be88a49adaa86261c9b15fc1)
(br 192
(k 7 12 0x205d41112cf81f3db0ba41110f16e1b8f06096de5c231e9980782801055f08545bc66ed806010f88f20a1e4885e60c880cb9e8c30440e032e3a154a90283808a2a602ac45525144040c353e4052f87c42f2300382971d0b7070127c0c35144184b3fb6c10be0f73de7044b2e00602190dc7a7)
(br 194
(k 7 11 0x182961881a39035540c014681a6220ce41a076e084be73823626c049b17ac185ea22109062f55fc1004ccbc2aaf8e42f5488de0d1bc1a1ef376e07babc055d208887a0d33371068b022de3e04a0a1a62060e462036dc220f220206873821121490e43961044150a1999e39066020b120094d84f4c11d01c0a2a4f2722882d781105450d13)
(k 7 11 0x5b8380e8bc84146081554c434010dc931601434c420cbc343a42724080d31790c83740db82d383125204369741db8cf0360cbf057f3401a632f2209c08c179014cdb633de4cf5f0799b010cdd69b4917a82cb978fa390020397051d11))))))
(br 100
(br 204
(k 8 14 0x7b2ec79101a0a3a18e1b820f21c080090cfc26cdc14d35726d0ddc7401a48dc87221dcdf6ea6d226ea6d231e72e7fa3bf591a57398624da465cff49575a6e1704bc42cda7c8702221ea141e9785e850bcf55e5c0e4f4bc3c01cf9dd0d9c0f2bdcc014738e1a3ba4474c15780a0d450f3708c771d00c03391886a480a23014ae3a1880c346c00cf8420d80d78499b774347)
(br 212
(k 7 12 0x3604618044b115540c3494224c2053d00e549540d3e48a1a4a1541d024086f4f9228366cdedc3c06cda1877491b985ba0532e7fa14f5895eb0027fb37825e0a40118829e845050d00dbc940045382439b4fc0888064b0d8464300c34e90080c15dc1908c1a02078aa1f396faf47)
(br 220
(k 7 11 0x4287739042ee0a3a0de444d80803ce491497cb8028eb1cdd1cd325cee5ece00da73e06877040f1118019291f1c350a00ec475dd5c18828bc05912459c00e447e7f68e0a713369f8143)
(k 7 11 0x8100a4b8397caf390148a02d7869b87db806beb24aa0e579c855038e474c33b8754fa580aaa061aae4a5bb6c579c818884bebc1469bbab8e82f40806aedba90963f17a06bc150c219246f3e33c61b15f007221753e48a6e0aee1ec9d9e4508b1a430a4615f39b1c109b6f370bd22924310c9b3705af0f11004062100343911dcbc444a244bc8621a292243af0f67))))
(br 76
(br 204
(k 8 13 0x5386c004060b4e3a4d9be0f0b03a43004f53cd5e369e1dc7e01eea787e01a58e92e4327a9c035d0b1107aae430f41b1b86db80b891e8c2434d0173a5d0f12a9b01034a46d3e04b111a030f891621ec20361e3f3730841b103050f880a009c802c21543c733f31014ae1c95c272682e685d4f2287820908a6c5cc0c341c9b95c27018e49e374e6bdcc8c8b14829030506e34053111e4d01bbab8e81b06c2ee40d8182d24050f87f4e23014347)
(br 212
(br 154
(k 6 8 0x14448e1cb0b783f0502c8f2949308c402c58c4350155407cada5948186800524a41c0352e9e520625ca40305313d)
(k 8 12 0x3d7d0b01a361e058de954d92ebe369e14830cda587852771f80606948ff753c3fd2785888220581b370580d3c3405c480635610820a7a2f925c600b09366e030d0f3317cae2fa790c184f53c86a60595a7f1b8081b4f290d0021606db816290c4be29014f0f8131c0d11af806de00c34cc0f05a6c9b4914bb80110852060a01b087c41b01b9c030e406429201949190c0fc36026e6100a4229030db103446c703524210f83e068d6faf47))
(k 8 12 0xcc8e03f4ff0247d301fa7f812e453290b57204dc3130a0430859983a8e1f9ba783a02ccd3ccd2dc8c865884474430851629031886a381a1d0747a0e310449e00f8e1a1d5703250361e0da7886258787416224581a0b3112e0f0d0029e7a0e29c0e03a9c1474de0e53c2202879e916259486819287ba481606c091c1d1108c5f1d0e30d292fe68037186e380698828bf41e928357c01b8c34a7853c814393)))
(br 108
(br 184
(k 7 10 0x9739978053997f58eb2f1d72e92068753c148620a7a1488a0a1ae64a41879279e8724f0f11e414bcc3341b98eb83438104c0d1ea78264f2f307e9e118621a8e41c081a188292b987481434b)
(k 7 12 0xd07ace014521a1d1ea79282f21c181a67021cd1cce14c4a7a1d20c661a9e40a1a588321c08834f2183645836539a660140c270298a386817e693ccc434702933cd1061a3d4f3390e054c17c4b4fe3807c21a1d0a4be1485e6975fe13d4f0f59c94ffc431e59caf3ba38940d33e7))
(br 92
(br 112
(k 7 12 0x9102c4bbcc880365de646dc0590a2c910580601388d816e72e9e7fa00d5a5b8029e7fa23f3be89e1cf08723d79a72ebb8a720adcdf4f3d4781e2183cf205805cd3c8e373623d3c06c7a388e373e18512209e87806010d33)
(k 7 11 0x20c253300c259f0064a66962387a0f38434cc1d00c17a7d3e0c036699868034f27d9cf494ffc06de4e68e4b8030f0f7399282f05e699ce667ce01a3db90b0bc16e600cbfac03178dfad1067eb721601cf8620307b816e7ce148ee834f81f592821098c9fc33291c4660e83fbaee9f034b11))
(k 8 13 0x9602643af3ba3f380c80c4d2c440e88adc0e44e1b8e06878368602804753c0ddbcb896008dcd8a74705fb4e5d4f77370261627a5c0dcd2f0c2162f730c4c22f002832f3ff250bc1ac1a789e1317f589a33c78a61786c181a671fe01467279ea989ecd0d034ba11e0df40d25733ff10aae1320c665e7938c62298044c831997b988c088e07834cc6c27cb88e1fa7cf811834cd749b410028086998db983a1fe8051db79701e9e479f793795))))))
(br 184
(br 204
(br 170
(br 202
(k 7 9 0x539747e00f5c01019b82a5a0192c013704cb57d7040089936920ba07be96054157d53826bbbe6e17427a50b0a52c033f75af3ad363f2e4029500d275c29499252c3f53904014ad28ac3f5d3777)
(br 182
(k 5 8 0x4e5c17aa6d642ecda4bb95fd637d7400e6d25dd2c2484f62ee0f882a527af47)
(br 192
(k 6 9 0xcca2ebae5c9d208298d5912c3d4780faeb42a01aebb922011740c0101afa849ad0a975dc778144eba7f4f9c1)
(k 8 10 0x55643bb075dd623ca52638a6c0d2d24936fb5c4c3d5284e565d3712c759786149775908a15370ddde94af3b95fd634ebd2df41497803494b1688a0bd40d6477a537c18d0ac2b31136962ebbbac0c4d81a4c03df00f5c0081968980101e089bc12d006012fb1dc061fe80cd80621915900facbc2b0fcdf1305b88422b9103256ee114fc5d2d1f4ba388c704ac047f0c4e9275d033705))))
(br 165
(k 6 11 0x478911d84310c45f1232abd8491004827d339782c311cc0cb9e8610102cca47030653d23d79c91823c488e473e03240a4a7ba3d7816819743)
(br 171
(k 5 9 0x7b4f1592e4f8d01f14f07ab9b35bc27ae8a84527c68684e130688e52a7c69de155d43)
(br 163
(k 7 13 0x57016136cc365005869e6e0de7b2dcdb28975791059223f26f5c3f374f03224653bcf69e0a4082e5c0b0180584c43bd3cf4109c80c8c3115668065700d3c270a8e008c3009c9860a80829b984050147b274f030d003025c8548a162288a15af4743)
(br 173
(k 7 11 0x492789eae10414864f270324c1bab5bdc4392780afb0c612b42609b0808bf413258b44d9790caeb206004b44f60ce80a3ab0d28612f5931850896f309388e4f312fc692edb3285f820986203020bca4471798d78ae4b98902874e1b80c1fa07e9031223014f2b)
(k 7 12 0x1c9097c06ac81b0c09f74e4875e2f8e45f01a0a947321bea78610731fd2be06eee918f211147302c9e0abe02c300a7327de89e43a5238180a3b9cd3c2711a1806191080a31270d2b02cc105304827220564c413f480c95010148400ac98978ce4b1689867af3ba1902014c3ae8114cb6942d01b38a603414f8551))))))
(br 124
(br 190
(k 6 12 0x9141802c21845d0d0048d0a0e4313014264f0019f230f886575d910305eaca10c023e174bd484232e80e27330f8d45d0fa189d789117aae87c758999ab8661f93374b92f5832f)
(br 183
(k 7 11 0x3082eb2c89b85ea2613d941dc107f3c11b2c086f130741a02ba118367c3dc0d13c8c6603447233e19e78670211835740100574755c231a86afa9d539040d5d83234623788c1a1d130d47e22f52f93)
(br 155
(k 6 10 0x3108ba26931d03a42075654e02ae819389e27b6c42a2335304e138d09c0f5134f350e47c1752c0c9e20d74665e0cc3e03026093c1f0f9104d227f1d57)
(br 197
(k 7 13 0x24ce827566113c0414e0c2f40d7c28ae4607ac89e822b8ac0320406169d44019395c30818983262204192b3108c4c32a04ad5c04f409b8ba5864d93691490c8180e312dc4c8148b940db757015d004063d4e87a8216c0c13015d3308a570304c13452455c0427931d)
(k 7 11 0xe87c3d0fe941f7d0f31369f033087a62118755d640fa18c415228381a1d575d04e7a1d11823af08c3aaeb211874611f7d27ceb134103dc0721d780e438302a1a1d575d491c4dd83137020201e65da3195aab2174346ed59f9b20d3fba0610c7c6326119744d809ba3410c7c041f0e9a8a21a2bae8182ef28bb127a0d319119)))))
(br 108
(br 94
(k 8 15 0x408de06949280681b8ca5946f471f8526f1757c8112b3829af471842903650c24a5cd09988e1d0a4c272284cc292f918383b1a0e98e99ff87e38d94a48d910520e3797c52313d1bc2a6a330a4774c6f0c91abe31194a5ccfd4150625f3d8d0627a562f8c57446af918525f1d4f374ee3317cdd290fb288e259f19475244891d7d4391045d393d0688d9466328e8985fa158743dce624464c42fd8b09881488c8af3d671f43)
(br 130
(k 7 11 0x1038c4190d0be722e4bdc9d7b07230041a186e41fa7231002199d0bdd07720eba0f42a0e391f04f654b9e91e831523c34d417c04149d3084ce4490bdc8c1a0e66138561faf174192b09ace191f970c5161f8343)
(k 7 12 0x490981f2f72f0fd4921304d425e9ee04cbd42e60a684a1731ca29a13f52483a2607c8ce29712feb3ac0ab73429f03074c4ffc1f8dcb753ee727fad24dd1d3ba4b97af38af07e5cff467d65e24832620e8d62c2be959c7d0c94293791c198d4942347234623a00c624ae67fe5091cfd45d1187429354f0460d0e9481d551aaf82fb7594999780a2fd4375)))
(br 100
(br 212
(br 171
(k 6 11 0x379280d37be994ce1ba643c3dc009e8022a0d37ca8de00869482fd339bc0d16011bc1a535e3782fd8b0180403290d45)
(k 7 10 0x9c34770186e31178088e23bb8de67038d3d00729710f48f0723bbb0c9b4f8079b2f011b6655112c1c3294896a1af47032304615af006460e309860315c05ec0300ca52cf456985dd86309be3f070101c27af030d0ce064d936ae0286ba23cc48f30bb852193381897550bd5ef60244985bc56985dc2a978089655032305e47030bcc22301004647767431f))
(br 228
(br 182
(k 7 10 0x3aee48a06bc550a8f415118f43e4570d0124407e7e44254f86a4528e0cd8185f5912467c60819866c04648b04e3a42038baae4888b363211938a2450d031020e304f43a3064502329d114355c04143505e020bcff40ebc0f81cf803917767)
(br 170
(k 7 10 0xa94865143be993857939140c3213a94a63445698be4cb7ca4bceb0279b034b48852ee927205ee291210bda6497712a9b2dd94be5e020692c8a1369692d327030505ee291032c24d994050ae0978094291174bdcad55054d793aea58184d0aea845116b42ba60a5f0ba0d03a97757)
(k 8 13 0x1f2fb72841abb97b3806bb97ed80d070f41400e7c5e462e8693ea13d5765054a20beddb617a8bc00a44145e92488bd4992957653d1a67a15352f304e7a0740a44670960736038960722cb0a122930a0dddc469860a4e5f2be08008295aa803491429103571ba59e8151c97a27050d005be61cc8932237075d00c4b589e8f91a030bf4de06808a4bc5f33dbcdc8926d848d0d49350f)))
(br 236
(br 192
(k 7 12 0x6090ace5e0045291978107c949f508bd41f0ce027b22ca0c8774fc8a4a3bd8309bc15013733d3e07221b81a07420c83e6e298102a67232887c2919c04f4bcbdc1783c460e1f204ce11b283d443fc8a84019f47ab0030d5d1948e4600e8502913d4b)
(k 7 12 0x14281b70843e1e2845e060de6a072217abb88d039186fd346924d62c17919748417e864027a620679117809e9bc7ebc815b93cce365234ce1f11a1e6735d300537b2c893f026e378975ff32808026f351959cbe546500e4a25f753f0292205427ba608c1c009c5ecf415352f29))
(br 120
(k 6 10 0x3500a0e17a8c282f5126499052ae5c1c8e460784f107a493e27883d2d42ae0797b29a61c402aa5f2e7a00856ee2a9aa9606350d)
(br 192
(k 7 12 0x1743a010cc899d8210c3a4b190748143010645fa01c19b12c5ea0ea79ba8238c9fc04476081cf80d0e9083b2211e7c0cb08de44672f010190dd266d2c4288c3a33222597a90ace06ca0bcc864623c280a5f1d77)
(k 7 11 0xc1dd303aee408bd594dc9f03c3aee9206704ee8611c0e46189e83383918055d1a8685fa673d9701c6adb01d1a4e210f8784e1904ede728d0846235c1a064e0a3a3b87a0203868078b00cc41d21050bf31fb5c0c3f4080cd8c99d0ebc8d13cccfa6008027732b7899cbc77102cade21a87e3a9e62f53795))))))
(br 92
(br 228
(br 154
(k 6 10 0x17c4e13818030d006e64323071541881b28064e5f052e20300a441cf43bb34ca67079e801864c35306863e1ed1201b09e80e1a41a19a813a5819d41930805ad03771d)
(k 7 11 0x1f1821e21a79e89e6a4110b82652dc3c231a8ad3e9c05a1994c175878069eba0774f7587cd85ea609465b4f75cd9781ec10f43a5d4f3385eb82b3d1a974770bac2eb1756c0c521e0f574561f0852ead818a66d94770d4ee522e85b5d9b031d4b0bdcc37b2190a2b510045f6191802567a329864e08dc522c300a0c1d7448804f467431f1062a078c29e7a433581))
(br 212
(k 8 12 0x3efa1602ebc0b7513607d6660f43c354f239042f5d37013dd0ccba0f43c14191740e8dd7375e1740c9b6500c9b1347570acba0f07d9432eea38d3473285601ae87cd94a580520ee2c3230265f7117c04ce74619187a3efa2bd060e01c04cc3d218fb38297161832d51b80aec08431f02cc42f0ffc2e54770cc3e061987d3e41983a2ab84b9fa84b07e53d17403350d01c4b03232925)
(br 216
(k 6 10 0x2c9b26cbc17ae3acbc162ec88825d9b371d42f05eb83a2feb330a406d486601ae828a66c0f651360613034a51c20976a4211740c14752c0f214873621c187eaeb3381)
(k 8 14 0x259f0a72e879b895dc816500c16661783302199dfac65208caba32d39bca936178ee4bd63880e02358102c8e1881a0e4aea23822818d4ee1a1e136060a11834e43a9c4fd471dd4d9ffb2a5948409e847609ebd847609e828061a0940c8e7c47086161d4f3750dc4887c083acf06e292143ab7360696ca2e8864623c2875dc20804148e0080c8c2f3079e802031d33570ee7ea9b4f8310390c97ac0f2097417e98bccca0f219291dd43fee8269f4d9ff86a7feb8183))))
(br 84
(br 212
(k 7 10 0x184620c4f429071bcd40b0bf4bccc8d0d47a2337a7a3ba82f0d58494610d44c5e67d61184dc62e988e2536183e6a998097c08013d11801336f08c3e379abe866230d5bd0438899dd860140e7e02355d37)
(k 8 13 0x536781cbc1d311845e308fd4615719c55d6949783f10eb88d44ccfac234854547d30744a215dc168eae17a81a5217b8fc46fab332f751943a178012f05a6c2f77bf3c11dfac7767016ae058985fa012f33d70460d1a948640d017183d0694988c321404f43e1c4a40d01332f11202198d5bc350d13810f4c323028bf4de0e8f46afa178746f47410de1c81c0a02f60c9beac913b81a027e2355d07aca1d03c3bd61e874cb6e118645fa2e87417040181a737))
(k 7 12 0xbf425082ccc03189281e65278be6f4107c6afa5d014de4a1ee23894ba3f0f4665d0517e8250b6faf0bf41bd08086619a798667e2161743c41651786f03252f5570cc058bcce744f1bd1df42fd37a08de5f5d831bce54b8314b053d04a6a01ae868168d178474b032329)))))))
(br 192
(br 124
(k 8 12 0x38061a01c041a0504ca728808071a7a1944b4a32a88027a46018063207e9d4042129c0fd05248640cbc5caba0990672b2a78872c089405ec00b28025383611944a463e862f82100afb781e5300a5e060a602ae99ec60404f4cc2f0fda44495ca444d860cb238e198ea9e4d9d515fc195d0305528accd86e278965ccb220f34aca7505d031bc881fab3363606c9f2e0f34a36ca3313011d)
(br 100
(br 170
(k 6 9 0x5ea0369f2caf20061a27771241ff5e0344eee237040d26bba2bca384e030572401c5802fe720fe4f997013b88a06aa00e0daf0317c0e0377e125)
(br 178
(k 8 13 0x23c9a14958468508d0c1a060187dd5823783fc2907f878ce875e0680606d89eb1c232f342b2805078061a435d11a15dc1190b0c2f703f46f2219c3f46e751b0f4633e02118f482229bbb9421d4bec6c0340432bee7f4fc88922eb78652c0c7cc030080212c8c0d94248a48c3d378f89abaee0475292c706dbc1b50b381b0d1184742535ee601b0a062b6180d0300b0ce6461e9cc7c3b9b985745d450034b4083200869bae86e4323a779)
(k 7 10 0x1ca3c06460e09606ba1a018ce0e19644068f32e030229b39ec28035d03322398d8080ca8a14730c8f81aba03020bc841b17d4365e025083e5d2f030bddd9c184327f178f974040c99c7c0d5d032543)))
(br 204
(k 8 12 0x75290580d7501813d08c1f005740f97405d6040b2586d02ce8637fac4f9c10369f2ca0342b822ebba78e801cfa6ce1df4b1bfd4a360d904ba1e88c3a9e2e8751400203490d5d186270f159e81acd21a7c8e9cdc0187984e8d00c346c0681b0d046189cdcc2ba07cc4eba004f6142e868f43c1b3ac5f13cdbb8ea78ba0d88d17f89f1d5a5d771d450863080c35743e23a77547)
(br 212
(k 8 13 0x14a0e07c1fe18107c946e046060125754311b021b1dcdc810f98034b770bb023ba5f08ee6e923781b6180806de02c4372ef49194ee9f292306e0229185dd74033080349008a48c7dd437c086f1190e0d363617437366e03f8e0231c34a49b40852360b6f75af473ac011c42f011b042dfd74a1143c4a7fe158014f922879b823b78f43c4a0bede01804f43cdd24238a507238297c8c2517c47893d88e0a1ede3d7533)
(br 92
(br 220
(k 7 10 0xee3a6e1e801419e9063e870210c7cba4fa0e3fc0300e7c039b07c035d774b26c039f09c650da7209b89b0314c1aee17d9bd67c0694c080da700d2fbb95d4e85baa3801e780d03b14701a8e0080d0d7419c330665431f00d0377006eeea3a4a014b1534700a1ebe23204162f079e8ee01018ba56251d33)
(k 6 9 0x21a02cf6dc8300922013d144ba2e8fa1c082f05ebb380d11838035d0320355338fa1803d71c5d63ff02f5e5c3ff00f5ddc010e4550d030550d0377751d25))
(k 6 10 0xd810347a1dd3c74dc8d1887cba3b8333e6e0e8357230b7804230694baa381a30a38013bba8e928a229a384a46184017b533d04aee011d33))))))
(k 6 8 0x1ee0fb98ea0fd2bc86a9e126f26a399e48c733c8fb3a18ea21d287cdc20987b1a2c81f0b75437947))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 6) 279 (0xc0002100000002000000000000000000000000, 0x111206001020408100000000000000000000000000) :=
  (br 188
(br 119
(br 99
(k 8 11 0x1b0751b294925437221ff9b4ea0f894c3021fd81f2d10fb308da12ab8a4251f4a8c8dc180d8f8383e862446c0f8390d9c4b1e614b10c3d351ca57831142a511b070f4072b90e0c7c0dca876ba8da0c7d84dd05f7ca72b760ced23ba8d80fb8ff29daeb2207c83fca1095c3e2b87de4d2435f19f035939c7fe48ca80da69ff8669f6d0fb008cfb18243f0206e7db40fb0db74dd53333fb01e26b891bb3e364d5913)
(br 117
(br 100
(k 7 12 0xba4f8baebda729743a9a46b740d0b88ce89a5d06b7e93a0a21f6591e506c2f917519c4ae50d84aaf3ef220d3f720fb69d49f0243a1f9111690a29a769c83e0b9ac8c3a8a04ac60945024b6515f90d5520d3e45f393ef24f9d4eb831103fca9f3aa0c950c05f223fca833a83fa390fcf916131735)
(k 7 9 0x6d060960c75299f03e4a38b0ccbf253fb0b64a3f7421d68c71ed2f896d2c911d64a4b275ca5f11b83191b416dc52f9c3905c34a30f9a8f23517c52dbc6c37c1924228b872deea4b1e08b9c714185d2c08c08d20d67f9cccfec0fb03ece75b7137674dd836d13))
(k 8 11 0x27c150fd1b7441b1705d1b0f9478de611a8de3520a3d7c60c1b1986f890ccbea36be2478cc350fec7febe2373e378d45d1a89fa0f1ab03c224b6f5f183131f05e0ccda3e360dc7949021b204367fe1bc6a391f6d1371036668330807d8d94c783f60fb0673fce07d80fb33e73ff0dd8314e7db4351354cccfec6ec1ac89c58096d1660c4b330da331d054b61a114be272de362180745ab03625ab6c9c8ce1b0d8f21)))
(br 109
(br 166
(br 94
(k 6 11 0xbe270f82601458a878e613248884e1a27a98ee0112884a6ae14a552649390536fed0a6769a0ff83e27470ec9e57535b03)
(br 171
(k 6 8 0x61938a90909c2f954f150f4e32f0de069be553c554c068f49c0e9783f7bd678ee8ba909151105e2a0493829150f49dd41b5084c5f2a12a365203490f)
(k 8 14 0x37817eaa657c9417af89272220ecbe62a2919864e1a268342681b7a99c6099c449012f03d012f7185e0a87894421f396fd7b0142a718bd152289c2434e301a981703251fb0543aeaa657c0f9c830d88175552995f005162a1e49924a12864ca19524f385ea175112f4be4500d868b270d0540faac40c890a89b7806014586a9b482a8b17e9164e024340b804bc5484cf288128a0a9c8f8520a89b8c2909b788b4f0d53ab)))
(br 94
(k 7 12 0x358156f3517c4e3a2fa9ca627631187e3e07d1d5c0e91ca43b4ec05dce41f064740b8f877251d150765b5d05c325b630d0e43b0d0fc448c0124d6cf4112ea68380119005465b344b64d3b7743029ba9d33edfda1d43a5d3b4d076ba1f5b03)
(br 148
(k 6 9 0x14c03c0c1474270d6ce4f0702a0e34af89c4345112303c056a48a8e0a9a8881e270889a618fc9d1c13358f21ece3b84c79116ee83dd3f4f0d0908a461f8c3062a2995dbc073d1f)
(br 184
(br 154
(k 6 9 0xfc008380c170f404bdec210fc0517561240c3f090027a1713c74bde401d08ea01419fb48490300a2ca1930fc1f9f8343)
(k 8 13 0x21a0ddd3e0ecb60742025c4fc6e9dc245e418fed2a04de827da0e83c124a97b89247dc0bcd486ee20c26f42f04f69422f7124b383aa104d067709254bfac038d4771d254bdbaba01ddc06460d60c5b77094fd700c7e1304377098fba38863f098e9069f20c4f743496c0e8406a78924970e30e7fa72cf93eeb776302686460f6fca63e5e1f8063f172847eea06ade5b039f08c2a2d86bb86a43830959))
(br 175
(k 5 10 0x3e0f83e0d29d58038540a361e6a430390d4140ec61eceb2118463d1f47)
(br 76
(k 7 11 0xf98c3a3186f056a46cd43c860380ee62f07d0c211bc7b7e318923a3dcd4c83fce457028f43d070f40f4a01dcc932f17c3e870e3d90e9f842f00c6f710f60c5f013f4f250ba230f8087e2503654243d8d77426b783e2f6e009bc0a7b0150c9424cf8de04d493cfde41f07de46a1e0675a7cd12daacaba9278d836093f2947)
(k 7 11 0xc61d02a6a1e118f20f090bc120147a39630487acb392a27f83cffc650ba7f9c430e8d4470e1a80a0701ca6ae435d11825651c07a55274a419ff8a6070e8d4470e20cffc030e8d4470e3ee1ad74464f9dc275c952484f809fd9f837260398c7b064a924009fd9f837262f94c4e090398c433d831f7254f)))))))
(br 113
(br 154
(k 7 14 0x61930125721b0aae0c00e7a335d37c9f48550e8aa4b3d9501c09e55bd1386848a8f4b1248fc194a2c7a4f64cc42a9e8657b5e9542e5d1e874540e92c557c632e8745d0eaac962a0e188bea7092955c3f478aa7a32bd838f62a9ea18f808de2e534ba2d8694ede4e01a072ec19fd906925957034272a9e988ded5096fa55011f03)
(k 8 14 0x983eedd4fa0cfc6773c88c629e7c7e04149784c1f8148eb902911dc031d7d01c874e1f80d752c9f10c631205f5911fe53541fa772cf8183a9a4f9f9ba07ef45f0f878978632306b271824cc070369163311b25f124cf91f060619c220e16e22b281632e8cc57418d45fa5f6f011072a84881556309ace2688918cd141aaf4be1257044c408849741c54595e91462a2021a1741c02448fceb831f0ff))
(br 117
(br 154
(br 100
(k 6 12 0xb6e56a87a020f883a9adfa04d754fb788d1c53828e839231703e92313d79034c61f11c2e460b81418b187d24f40515c5c75542e87c3b721d4bed240d2d8487a4d0143)
(k 8 13 0x6f72c182e6fa10a10d092845c2ba5b7ba8769c918027a0067c2d848ae2eea8308677ca1a04729aba5baa0dbd2472c181d69135bc2e3f607df7469890a667ce3793404e70346f54fec04ad8bc9a29dbc463d2f48a270dbf0f49a024e626a7dfa0dbd4c6f0b8b64d094706c860356c9a1322028860d6908c1a12188beaba9f84629b781a536a978768b188b86abaae874666a9243ae53b034c46f1f5b93))
(k 8 13 0xea9f1d4921e0a58c1b3314c392703aead8692316d723b5d114cd346322c366622918b83b09831b11f0b23fca7a07f941cb2c7c4325a2f69181f9f0273ef23525b785e23918743a94a2c767e0cc3ec4d342ccf9d4764507eea1eac4473e5f76f10e2281c456412288228a46334d08c11ac9d859536fe51d43115486353b591449a27121a020629d6d3c8622e19874156c048cc0459044b212335b0d0f8808cf85dec3f601eea8e1308eb61711e7d65e45b4b6f21))
(br 110
(br 154
(k 8 14 0x219145886d783045ce0cd346c040ff0231987e7cfec3f602134262c14c0e765f010cc8516348047c068498c19ff83790b88421b21826441f0242e620b90c185f3ca78be362ac34241508c2a760a9882abe1f6901751c40921c1a2c115c83fb097501590f4de3493c45378490c1f2ff0f5cf44039d87c62b61a46c348f8cdcc012f8661d694f0b2ca00ba848a8be8b188b8e7394bec3ec1f38ee86c1f752f93)
(k 8 16 0x1c4632611c7ec38ba9b46ca45d0a25e0f32ac82f2309a364f096d05273a68480f535d471d40f1c86a5f8a29ae8155f08a9aab29693301d2f04b764c7f63bb752214cfa0db43ff4b11c473ff0a53c862f87c332781a8e5212ea078ee834fb9c0f107ddc48cba1f2f05e133907d0c741d5c4ff4241304a3ac88808da9fe048de360d8123897f3998364b39c96a502574ccffc048891a089e4251c1b2e99ba82f0db18023a430025ea10e8244409475921))
(br 108
(k 7 12 0x1f7021343ec4dba4b02a17070541be946d422e1268a1929020cd346c1b4904f441c534b6174669b421a961e87f9490e8304872b206da453551a99883630f8e5e7330f41fe9dc3ec469a6ec1ac8881f2287c5ca07da55841f21c4df813b490d7f540f7a4e2bf32004f4010d53252f)
(k 7 12 0x9a38cd4a1d525caab06a8e334b0661a420ff1b0245e2108a3533048683fd9c232058c111083fc269c0c4960c13d4ec1f2361e93422b20ee54ea960230e0c4886d65ae2683f6540457c048cc54a2a61f7fb17d2a1f0f183012f61)))))))
(br 181
(br 180
(br 114
(k 7 13 0x10a64231ec18771d1148c836f190ba078827ab005ec1514de221443c54c372581205817d8513c13a79a827052bc283d37a7ae9c61bb78487835132b89c358b024845414e8d2c72be83cdc048995c095f8117)
(k 7 12 0x24be2580f22ae1337d1e0e84d021ab964624dc19114143a099eca27a288268a460992dbc0c090262c267e4ff0541e0781fe0f871f76b8090f15c12b2a2298272bc282a121eda1f8074232a0c4c01d08121d5089eb8570f508740f0a84ac888ee2696c0d2c428143a0a84a84443504e0a5709c280eba090f3741017035b10a17370f10f8899371521))
(br 148
(br 165
(k 6 11 0x5e06070480984448c14a1e970b0040c45bc0f1620f0107188e45b710fc1863d121f20a938581e06ea3a1080c611841c62225318457190f17)
(br 162
(k 7 10 0x32c8a8615004523a0a8754f0d8e85878c2230a8ea3a2ad146a09a2d350407d534740f1341f62a215c2686328ebd89a2a02220a9088b7b1c819450454431458a938551d5e4c43c1f9362d040ad596c4c8a96e3c8408ab81e579705222654f135e42987a897a211a8a83f14bd8ae290f17a323f4d45010d)
(k 7 13 0xfc04bc062201809888be1e820797d41387ba85a78e4741449c8a072b84e070523a8a82228b69951210f19ea2a6134c39e050141c1fd6789d0c1ecca039e273d0a5d30ea029e8a0fd235e03271d110a4530fe8a24e1605c58518f2114c8a020284f0e6a1b0a026411b8fd0c720213c457c064053fc26a28826693c05ec441c0700ef651cb09e4301450323)))
(br 196
(br 165
(k 6 11 0x105f2bda18c800d8b08b8c232c3c7952a18e4743c4430dce461008b8a806019290472de018e418e0286f60300fb018f392507e1f80e98cb01031123)
(br 168
(k 8 13 0x3a518b9470a96370722e02c2c089e0b0bc162ea616297102aef602058500313a5a784e0a3a220a427018280e323a05e029a2c63c2f813907c45924a6818b928391d264395b050f8908a234ad92e3ce2ac55c3505006b6c3d3042064528a350317ea785fa63a3d4c0ca281abbd80600c17f81aba294c04629a268328a1029e57c700c15443498ad9382fd2dd8265e3a9bd802938c40c42b6c3390d)
(br 161
(k 6 10 0x16094225e2689a268b431c80b0c26802722ebe004fd1e39268388a1ed1c8a1a658068ba2b0e2c07229488e618b8655c9428e583dbca795d1445071103)
(br 163
(k 8 13 0x68740b24a4d0dae218864a1890c0d3c83c0d1dd43f05816064102c929549a7d83f0b02c6f0f03750061a0fc522a190de728a4aa4c620c81938e90c953c13c0c3401b782989d3c0cae1a8e1a94c421386c286201a480b39130268640c94c30d1093a78e81a21434b0d45b2702a852701c3e0c21b88260221909f9341f109c34038824eb60a0e834640115d2dbc0c440b08403121083f63abc809f8de190337)
(k 7 12 0x300d04310b1948a30b3c9ea60210c340a4210c0313828682787a38274f116f014a609a544e0a84e0a161e27b14f62715edb0f138286c29a83d9a9144e1a138880d350e5144e16029086e008c872172a6188f750300c72110100a6a45416f06a214f218c4190fe9140c150de9e8a0a63c294f1fd390298f018789e720e134a40a13c0dbc031927251d)))))
(br 204
(br 176
(k 8 15 0x1083e16178758f018f463390bb724c0652c7806b2018fc0fe995c610684872860490c92049ff084508c374d542dd409a4d2a49e107e1603e700c1a01b1baa584baf0427e7585ba9ba389a751d58c234b07f8431cb187ca51c84a4c1f490c6723d01ba85c08431f0ea166b964ea7e069ee3c3db78f61a064d091130c2ba2818749502806ae268f4c430ba964e58c4a8088432229ec7216135ec2345030925)
(br 184
(br 131
(k 5 8 0x1062c620e826821148c3a96062280d594090286c609086b24b1d01)
(k 8 12 0x151183e860589e31371d38c0a0fa19bc1a2e8a9380b10eb8dc9602824864b930140d0a8484a86b20d43e5e0bc753c1f00884241f43753f012de229186a2a18824343a9dd3c22bd8542415311d07c4b630eac6f60358c9c9302dd6950e3c4b815bccb2e8868a461be7c5e22944645d5b0d0de0de54e9ae593a9786f24928437524a5ad93a77191d03002b7af80815cf0bfdde9e09a19a802ef00544576f10cae2909ad818b615313d))
(k 7 12 0x11c241f430190361a3805a3ba88e9e12bc20580dd51d2c0c8ea770f47375d10c7c008c8920625c4bae751d6042c204340d640b1180200c48031e0096c0c34dc255c23cb226ba832968e00464012ff179b87501810d07a5fe2f0c85817fa38dc348409a060a135d53c74011c87206313d2563)))
(br 108
(br 184
(br 236
(k 7 12 0x7c2a0553cfc43d0699e2a6a3381c0a0906a4e294f7b01a15093187c3d1347a020b3f101c05630f82a0d0b84bd82a0d358103ba60be0a3a651306a4a3d9a46a025e0183fa7e12b20542e1647809b9420a85c2c63810c4924a09a0e463d6509a03051d1861e8356d745f234f4b)
(br 228
(k 6 11 0x10c7412388ff5aadf2f1b83f0217a8486374110c2e21c08583f0147486ba218fa58122f0144f3d2f30be0293a78e8122e3d81219274325)
(k 8 13 0xcf074141d0907f50c3d0280a3a0987d0ebc2d8640c7f2e00ef6461d0685b053d12d35943f26bb83fd102486b61297935d4490484a5e18a2c3e87061a6be228391881a53d8494a3e2e13c342a3d03e5e861789e6e01c8c3f02019281f81124861497929fecb80a8f53cbcd9a6da949a862781fe875e1785e4a2fa7cbba85b8916e3c7e4d770fd49209204bc0f10c4f409152f36690204938c5161f43834f7)))
(k 7 11 0x47218325305ec72780b9a438102180a6a296d1c340147f40289cf7c29e3a17852b6190d09e3f218ad9e92b185283fe046efa02e046e631847d4c0dcc329f0dbb1902121a1d52cce2a87455090f710c8a22c79ec0d189140c5f3de12517))
(br 100
(br 184
(br 236
(k 7 11 0x67c287c030910b9e2e8290a0e2e8f40185571843f010903701891860c0d0300535bf5ec0103e020243e0233064d0140e4588424feac832086438898261f013f2843a37834240206d21f44e3a150c4f4090d35)
(br 228
(k 8 14 0x3f1bc325b246244d189bf431431a80a1775d5031340184c7dc5ea1695587a1d01c3cd42e8d4270d2681a0c0913434103ef6410630f878a14bd22320f8832f09a44359f1906a1f0f3789054f6552199e43353d05f0397a080e329a1181f69a6a83ec0f92f8cf8c85113189be1f6488798ed914fbac480c64502a21f431af28183e0987cbcca1d0de1506aa87f40a0f090141243253f010435b0301356013f21)
(k 7 11 0x41813014d09503c60cbc05840d4f4074d010bf49105ef41e20306321d4047a6e0356dba2bc48b675d50d41a6f2d9350406ad9089a08c1aa21f37f286f6ff24794830f307f740fc8bac48bea1487e7d0632020608a037e00af8e2011310c428684c58ba09213f)))
(k 7 10 0x32018864a0f404119281aa9440f404640702157132a55802861e6eae204340d2115c3d550f604958c0302501190b6c315d14940d54109781e06a209a023214c940e0455908421e953717))
(br 92
(br 228
(k 7 11 0x7848018684db9b90b0211e55030900c8f231f250754f33401baa7868be67279e92b181607b38723d07c08521e8586437b0d5c0ecf075140c945c0f91080496612085fa25a04046401102031e0eb2281013d3707c4e2189d0306054c4027a160082c0b009ba041f0349af61e8121a170eaa8326a0660c2e864a4f816ea714b0311)
(br 176
(k 6 8 0x5816960a42c2901a5a380bb707c3cdc01a0c2e042f9187483018f86e81091101619830a63c9a3d0de4529188053d848ea4b23570325)
(k 8 12 0x5994ee4b0073e77006964285baa384180c34243f021e94c4200c2477850d214121e6e0de8e064493402ba81ae88601e8a023123d0237a8dd4b6061a120180646431f255700b9f4b09a0c40e7c0c9ffc1852ea1a419d4f4958c4cc78f49a38a740c4d0f4056f0044a1a0f9181cf89f8f16c0c9aee1b82c2181a3d0f5731818061292e3ca5d419059223ee058a45eea0cf58060b818311)))
(k 7 10 0x265a25b509488e2525a08378267c30f5b0c5e3c08cf8bc0f888243c23618245e0c088485c5fa69890b2249f8f00e029a2581706a5d188e25eb831908c0f06c28460d0914c2fd04869d58c011d53e1180a3aef123d110027a891737))))))))
(br 202
(br 180
(br 166
(k 6 9 0x1d104540b02e5c4b05828162aa60c884137f1b5ae823f80232379504d5d20ee86c5d385a4823a963846ee63498a0a1397c428b411509c055f190b0d)
(br 112
(k 7 10 0x2297c048c050a8e8882c004f4aa7fa3f82cd40f03c140b97015dd8c97254163a3b8784be82a17c3c7a3a0fb82c0fb776300e0086514be22461f82a0d7709410841a0987a0d0ac8888460d0ea442306bbca8771507ea67a4304474413b8f2ca1a960fd041ea0bb8781e150b5d)
(br 94
(k 8 12 0x1fc1a0680b1fb491606de6a3e8108d9a4830ede3a074441243c3a235e334692087b7805110140e1e3a0c8d2410f0d8708b0d87b7822184043cf41f87836321b06004f41aeec6008829fe0649a060a8ce694d072f869866700ccd398541cbe821798fc3ad22246078270a8e8881619749049b5e004647e01d180e230aa0ba40681a6c387e7f0c80619a334432008aa0833d215c0d360ce908c7a008aa08069aee04ee646299e83f730d03fc7e2a43655d)
(br 130
(k 5 8 0x7a161fcc7054332e161a1220dfc191e90c1f10f0b63026fe045cc32150b23)
(br 88
(k 7 12 0x1910883dd1dc3cdd11411162174f28463d06c184b9e874444100e8ca21a32014821a530358308ddcbcd2e2ac6aee3a222a0a2bea9737c33061448356ee1a3502a82e95d0dabea17db65cee871d0c31a5d3d0f0b)
(k 7 10 0xf03ddc0b07f86f0f8c1879ff82a3c9e88c3b4a6687410415bc0b1d0f887c38160f42a2222c4e8d0b0d350230e3f058e83a208724181e360a41a0858821b3f0d090220c86c18fe68a08980345a0841116e8823ee068d809f85f01a018307150b236d))))))
(br 148
(br 166
(br 194
(k 7 11 0x3f1b8191b4f9486e42068f5fc2f513f47f63655eb8533e17d47f637061fda0f74558067cee1b954105471018043e20e0f890ea55507c5a57c30c0236aa410a75629aab38a65fc1001294a8d87e0175690d17c27553d0b)
(k 7 12 0x193f9168309a080689bf8be2296c347a3ba0c262a82a600c4c82421e8976f0d4f5041d210d29e20d4bcef9a1b2a0e81db11512e7a15530d724b3979ba3f154b80a8db48e9520ec6a5f8a03f6df1d1b698702a6a03dc541c15530bd826945cd1a435038ecbe8ba30bede108a914143f079a745f697502f4f9fd8d82a457541730d0b))
(br 170
(k 7 12 0x10841131125411d70b026fe0d908270d0883d04170e044dd4127f9f8dc03c2ad3ae178f2991502a12071a49c3c6c0a95e1e372e870b5f5011013f01a3669044350d2f03f629a436bc41348887a3f79528a84e2946e345f0d35e790d15669af15090f0b75)
(br 171
(k 6 8 0x3d2187a1511dbd4c13a087e7f10b0683ba3351e54378d3be1f8c99a8d1a5be7d1c2c341f904551a33cf41fcba984bce9a42c9c69156f11)
(br 173
(k 6 8 0x6ea607852740729b38be46220982672017f0473a08e751c2c0397c44004341c0d538541)
(k 8 13 0x194ff430160167006940300c7e02d20fea443450eda2f68222016415f0d05f01690017b072fa088a3810bc8826911150692303f7b231a45404230aa088884410f8878380e651d4fc6e01c64a4420a413530110bf80e31478fc72338283f10cc19063f3346e7ca41b629a5d43b1d46c553ce2852ce0fdd5a43c2c1330c764e3c8cd75113f0fd0614c4e7f563a8a62777790f410d09)))))
(br 196
(br 166
(br 154
(k 8 11 0x178a9a8324b814d4c2bede055a48bc7028191f8080a61cb8592e15935f23014c7029388a270bcd299351503c42a1a4e48a3ea0582ab102c98077c490d654419399071d0450a80b0c0b8b6906f29550554d864a8a6270a949a862cb8d9069549db9dd7cbc4aa2da432314543249ccaf8b627c8a8289945096e2b64580454a41c6905ea6de0ed6c148b1bcb64529490644b5b93030d)
(br 194
(k 7 12 0x5ba8072f8062997c0e031b0d5501a0e0341c6d2f140701c1a4e7b0036f532f81d2c6aba17e821536f00e3a038d434a40d5f17c52925581a1d1dc021f6960682ade6b2a8200817be05ca8060b00817be06ca8d87e03054040d0b7569)
(k 8 14 0x10655bc4b05b7c6f951d082349052c09bf8dc4f166a5d0655bd4c20a483f83751a483261480c29018d8472fb9b1c3a930a52504298395b27030efba2788d83ae81d290077c9206cfc5b1d93694b052371546a5f8a108a607015d0be021fd0fdaac014f83fa3a96179aa081fd008db4ca92a93248be050bca7145c8ec1407292fae8956f8d8153f6192a5f45d185e9fb975690b0d)))
(br 170
(br 154
(k 7 11 0x35270d4029a93a186a7b268527b03078142feb4852de268671c0a4e1a31c526f550d4141fa4c7d40537c880d9305ef939c8520b10b0c77af4e47f434802527e34bd8ef293945052348a4fdcfcc75e9c83cd4410c835293f0fdbe16348c64c9c540cef87569054144c8a94864fc0f1018f981a6902bbf8e052702bde498fc0bdfc739092d20fc07229905065be99290f07)
(br 194
(k 6 12 0x77abcc3cb5e8d8052a8ef01619dce72d7a963706e0d32d1c14695508229bd15350de6a1c20a1f135471245269150213b80c6aea7e1f11863ea0f72aeb869380a25a08054b6907)
(k 7 14 0x1a847750302c49eea54150b1b12a826e14852d241104071f3031542af617e8d262073900305148deea36028a485756930d748541271144e074d4b0d02c95058d8dc034720a6f1b2e9052c843f0fd743f410a4060e4df275d0b02c52494aa0eb872029387e826e018fdbe134540a00dbc5205275d1347e820286a2a1f925be9327694b11)))
(br 168
(br 154
(k 7 12 0x975309c065305110157dbc6f0a65e520513cc936f1270177c13a7980b260fe415d4fc1d4fd7c3914c0c173400a063613cdd4fcfdcf6038063f49aae9cb87e3f7698e4031c8353ba2cfe74c143907127be3a9f83f03499dd14197b27c70645f551960fa949fca9835cb01c3dc147b270f0d)
(br 194
(k 6 10 0x1a96201537f0dc840197c6a0a25a9a084151144461437196aa10a981ce44b01601a452c6c6eea7e348352f9fc828e30fa9fc9454c0e021a1f1)
(k 7 10 0x10a11dbd0a421b83f054b082a30aa601904d2609a43e21e21a4148c104d20ade3dadd1646e697104d30a22058178e05e68934f74a82c0bcd1b04c6ec98081b01953358e17020587e826e0a672209a49cbfc8f018fc64018fc673469209ecb11047f49c20ee836419f3902c291b4980b690def9fb9875028d80ad241854b0d)))
(br 171
(k 6 9 0x56f0f884e1502c150c3cc54690c0f07ed2414b1940a4195850d02a276f110347b1a4529f2bd1505594054325)
(br 163
(k 7 13 0x216180abe5307b03618893813b98696e4f1150c300d59a41526a591827ab3492c34446797ccb050f430717c4e310384e071bd4c0c3f07c40fbc0b24a4f940186ab9dc3b818fc950f370c40aa160c9c37059dc3c9a03c044221859f846053c94c53138683c0dd4b1068f20b3f2680d53015e40c02c288c3f0d272f40a1bc0d4c150687c49c1f1070f1b47)
(k 6 10 0x2040300dfc42360e41ea62493a087e17c0ff27431b17c110341002033f7138e407f88a4a4e862a4be82228e4942beb92da4441c01cbe822faa5a4445707f47e361f9384d015f0d4723))))))
(br 108
(br 184
(br 154
(k 7 12 0x30549cf6cb2282a73392300c13b9ed8e68a0c6b619071dce6048f993bd8275d0a4d45434d52497c5f0f99ddb667b912c86b60180a29071a8c5ec270a4d4547b3c93c52e7318512ba18454d7bcf407b9e57d4eb25bb8019a49cbeb61a8a80f75f2f751d)
(k 7 11 0x24091f339bd84d0a8ebc81a6a07fa18830d08706c601c7ccc3e502e2c8e040ece47a0b7d02f91834ec7a89015d1a25b3b413703a1e61cc827a0fdcc344143104758c5f3bb9516329359c070f3209ca1d69230f45f901c7ba23e61e836dc18ad82d838c4f48677ca21bb8ea771d5d4b))
(k 7 10 0x8e1d03e2e62f0c8673b2f9e85c8ec2cf54c373a9047520ee8ea1799ca8d279178df751bb990232160fdcc5119075be331fada586813af8e47401784bc7718fc2eab6190a4330531c1fad84815d5cc3439a586c9719a0f84df19a0c1d4f7015ccffc2fad8030573753d2563))
(br 204
(br 76
(br 184
(k 7 12 0xfe962f6108c1d3d030065e374861d034b4110c2eeb87a022539ef805449e834473e2188635df1746a1d89478351d3d15122251d2f0b0d47a018027a3a0062406ba01a09b812df8ec0c521e812e643054742c230a90a4d0a9d97c5202428541a0681409151d213f)
(k 7 13 0x512141e8e3d0417701a582c618c2ee2a4a02d74826e3a0251d3fc268680b2ff268e81686058fc0b777300cc23f0bade160a5123b01a582c7e821e06c1b0f0b8103a0f5f0e4f494433987e0587ae82f53f413763))
(br 84
(k 6 11 0x4868f4054943fd37771d06f3ec623d12656f0e43477230d44b1b809dcf403ed133e653b9e80277232f31dd021445d209eb2a5c28370de249a8f771d11)
(br 92
(k 6 11 0x166e018164e8b1083a522206e1a23470946ec600cf4289747a060a4780c021a23119f00696d7052034b111bb281d1100c1696094643fb0bd735c6c631e80b3b5d3777)
(k 7 12 0x370520e85eb8861d1302c26962210d2dae3701d0b03fc0b1d13d71b86912c584d2c44d70260bd704d2c440e889be0afa8374712c2507ed2f846ec602c027a004f43ec43428350b01804f6246300c027a0a18cba0601048d4340940c031646233e258949fe0027a85d708d0a0309a58884b5d3765))))
(br 92
(br 184
(k 8 15 0x58166e1ac08761df29c52c01a585ea5e9104b3490f7ce4063d174d21e16ea18c2c7a4d478431e828961a231a81cf88507288d40100d2c6a7aca0a8be2703c2a43075d0358c433d1a87a35818302c3d1a806ba6e4b0063a00d2cf4308a9a92bb83900858038580c8c05c184c08524f8580c0b774b18c6a4100d74dc228f64e1200d741c1503dc9cd40f630526a0a54c0429033d2573)
(br 168
(k 7 10 0x2c96034ba410f1f400868f43c2cdc1d06434773d03abe071347701878680e5f3d75251dc664b034533d2512cb91bcec1de29a4cc2c4592e77290d0a4f495d420878ee7520859bb980b331b93e7719a582f6f0e8ee0c9982f3ff831343373750d20c03753d25e1)
(k 7 15 0x11c3a00fd703dd4240e0a4160300dddd47494410d23a3d0b08b155f03c2a0e4a6612c340786848ccdc03fc77c7079290702079b8481ca20357403234712c167a258943a92bb8e87a0e928be2881cbe3a3d0f33e157)))
(br 84
(k 8 13 0x7a3a14470391807a3ae89a0de7d3c4811b8f983c2409329de14340f19614667a02dd44b1bbb8770f12998eab8258df7e7cea29894253d1182fcd0d830c2a605894f4460c8bc34cd8c118170203d0b069f4b1287f1284a167fe66148de3d1185ba81e20999bb180c80812170208c353d0b251de7a23214613d53104ba633bdc67a23010f41a6a774b08cfa44a0802775d371173)
(k 8 13 0x20c1802210051cfc4137104213fdd07e1a14805fc0d2f8de5f14a3a0a589f9d0536f118342452360681b3e14dbc3d04148d83b015c8a4de8e377d1161ad216052960c5173e16024de1382818361602bb8360dcb9dca4fc34298183f03058287e527a4a104dc290a4045d21004212f514929f8094102694631abe9a409024fc942c3183cc2c00c03bac62f91a0852ba18c2da429254b11))))))))
(br 209
(br 148
(br 166
(br 179
(k 7 12 0x842466848d88a2d8054cbe0163f61b82c0b0f30da5c38654bcd07c500e5210bf864730847f41c908ec02a6452f815cd0b9cc1c2d9c0873405e68fd85fa21ab0908a5b210500fb4b011c40b3bab2d83a09864a88a15290169)
(k 8 14 0xf8083a2b9e81807c0f3f636960f97d54512fb8c5f05c11143e5f2b81bab07a50147207049cc511e81ebd9c390a83e261070eac2bed2160e80aa2024ae022a3d014574b18457474cb4af801171c4061b808e83a08260e4f413170304c04228ce722e0ece4027a52826361c8159cd2de1604c0545548b89a013d0bc0604c0c140b09abb7a0a98390dc828e1bafb78ab073355e723a0283cd4a2840a16ce411721))
(br 165
(br 176
(k 7 13 0x11e178dc07349f808310f9008c23d3b07a893100cf834b78c4c21f20fd9ca895327f9d80e69017501d0f52b780e7ae216478fc3f154f5c44c3b18804232d88afee27503112167f1948e0f191a43fc032313fca58d004640f676183)
(k 7 11 0x610048361470ae1e1ed4c0dbc00483525593e731780802c20e221a403731147231840b208048300b0ab8c20e0c984a533859880b6103c0441805855d1cf4550c4440787045942387e03115f501e1c208dc3d95c41f948223103a342c4716482691103751d))
(br 170
(br 76
(k 6 11 0x1fc523f12c8ea50e54a1e60c6241c9383e4eda44711de406b0ce734072f8b839450389e1c0f961a36946c2c0a51c6d123f00e16210fc04ed04058d9a42d909fd64474103)
(k 8 12 0x8841661886641c978721ee2215c40d1fd10c1a3907e872e24e0709c27390780e06bff0e73822b21b084179d808a4210881f28392161852413b99034031100d54213f9cb8b284c9d838c4be1151e39711311b1239479085f390380839652281c0c5c01084dc149da0841349da24238e6bc2e13c38d858311d858a445038e2be3114809f8071c908275103816721e1d8c4412711035f5))
(br 162
(k 7 14 0x8a392197c5f230a6022115006a52159c441e41bf83b034103952a2854442f8a878fea6020087c4854467558c2d24308367055a4441e160788a232188a08841c15c046427c8402d36710600cfb4d9c6e3c29841534720cae1314a54f2ce038880a68292fa38590120889f8866187f1b2090a380b69055863b411127069310b0b26e33859084d3295d9aa60701390d)
(br 161
(k 7 12 0x4113058b91c55a289fe1a444671c8b859d8380b3901613392b8b82f058b88639475f05e0b02e1c5c8628b282f4105b391c20a3922672f19c2c441c043aa3871131a42c57228d267070101c1745411103)
(k 7 12 0x14a728e712ce16621ca768222bf8180b1b02c06ce0586e948242678421ca2aa81fc4988fe33869ca982099c4534320e021d8764ecf1c8670d07032ca33859881a65678113104d0c0598a5452133925c5788bd8355d4c19c45ec1a0e02039577f0301e57472c8860fa503fc610b67078d3d))))))
(br 196
(br 165
(k 8 13 0x679cc97570cf7f8d2ba38de1081b2bd58580be51915dbc2bb7915fe5c078ab8af522ba280f12ae78fe6391d055dbc0c8598bd83be54983f02c6dd4040b146163706c22e00c447f8d08a4a1282e9420d4914cc41099dc150b2704b6f7d1042f7f0ca283c40d5c61064944223c068afe1a72c3c1c0ca2aa40f10a865ec25a51fc9d0c7447184576f15c867d017f0c20e30a1928690163fa47a9072181ec0df5bc034502c0341a9571123)
(br 166
(br 129
(k 6 7 0x7f20972160b9bcdc131565e7e0b8580ba52e9bef8290e414741794814342f2081e26ede0bf9d4a399282a0d411775)
(br 179
(k 7 10 0x1145fa134692f0511e131d8198e5d013953006d217eb1ce434818293845016183b308582629011fb0921671618262901ab0170b3b03236770eca83a0ea49483a26961482fb730c6e541b136907)
(k 7 12 0x513282a4e1742c820a4ce5d0b20a581f10b690700e0204c04394ed242616255cc0b491943a260eaba581d0109cc32f3995c2dd5a45e806c349390a81d044402602fe498525749416f01605ca8df6ca102c825e521bc7312a113104390b571753072064a83b0b14ef85255ca8170b0a52cee6461530725)))
(br 170
(br 154
(k 6 10 0x2b8de4e724218e430293868ae2d8de5e4e72061a499292646454c410886627ee028641fa3f27186494b34878d24cb7d2ce4170b696720d0301e9619006934b178f07)
(br 129
(k 6 10 0x72b91a071bc1a0a36058fc059cf38df0b1f8798521c83414de3621ae9052c392591af2034ec5c0d0515c27396f3701cdf1ba64e47f06c6879155d01e65138295c27396f59)
(k 8 12 0x784523030379514a2806ae4290aca57130fc06189b8ba96c6721881c2fd7b0185fa07390627e17e81ce4850c9381775034b0d00c0e249c50a4e0bf4e40d1c818884e070f4100c0e492195c1395cff75c05cec3fddf390180e1e6e10cfc890c8180d850c8549c1f58c5c4513c28d22bb95f77ce4270387a580e15215be720a807630fe8ba143439138df24b1838780e018ae4e1a0387a38d85837805642975037f)))
(br 168
(br 179
(k 7 11 0x41571041c23b6c6c826d92828060718a685fa310e6174b0731b4b3f26839fb8155140c975b8b225c75317eab8c5ec039022553b70c40e2fddb00e1484d4c2c3ab7c2cdcdd04c6322b20f202b3022992e39c8a24082c4a3fa17e8176c25b70bf704052386f6f9a6db0614b70e4aef22e9052c770b0ae063125c727)
(k 7 12 0x1edde019fc8287a98035bb6dcc2597021ef390f1103901531040c39178723642a2de3054cc1390431a3902cc4030088415461405838820389f9405b70032f34757112306e5e038781ed5d4c0e0209896ae06fe1894c6d984e41e0e164486fca4215d4c61072517))
(k 8 13 0x133953010141a02f94270d3b06c4c0c06ea6021a0da94e5670b312256e771d79467014270d471b2110a0b396184111030098d818250357451707b07889a1aae0615c35864e8e11df4474133894751352da40bc9d4a39269df28691103427f9d804fe45edc498a5cc65d280b3b2709a18a54517238d88ac31c8960b858940c114d528064d475707231b6460f1350c07138684e052181e4d0710a4e4d57475d)))))
(br 204
(br 184
(br 76
(k 7 13 0x601f58e81a31428067faeb0900c7e8e11c8cc61e8fc063a1f80c263c4650bc86eb1d10a43510e8422e1205c24059d8163e868f4a00c8c0b63006ae3e30e24433f0140c748902cfc064d0941062018c434243e0192c75a4db0627a3f1d2249a3f0907e6e07cc550a120fa1a3ae8150900c8c2e218f8036f630720602d24c4f40300cc48f01ab98603431d25)
(br 100
(k 7 12 0x2188f0a005c4627a0f8b88648afa85e6856509a26129f8b80300c488c21244044fd488186cf9fd81f18c98621e8f808a46f068a4253b1887f6f1241e202311f03e5719123d005343d118340c1e97895032e0630a7acaae4990a31a50c4f4211c404fc6f07c041a310043f45b71031d0f4ca470f49443106143f0d093ac313d1f80d5b031d0893b039177)
(br 92
(k 6 10 0x42478167603e500dc40b1b857678106226819e874965c6707da426a5a0895940752da44d41074945c009e9351e1447a008ff283446073e0259c4d5d074313d2577)
(k 8 15 0x5e1942e12910e8987599d82bea17824ff42fca34974cf3e16084067e0e85ce2910f4473e164a031099f0b07c1e621b389c084a1d4f85c655705cca1d134b004420b02c741d05ae9b86e4fa5c2e16174dc170b035dcec1f00816627a058771d2e904de240e9b8240967024963c014d9507a170f874bc170903f2e1743294656710c2e4b021f8ee860bb8cca1d134b0741602e25743b413793))))
(br 178
(br 76
(k 7 13 0x10c230684e865fe1bc1a062701a4e10d784600c427f2410d1f3397308c1481868fe869a3d9840182c7cc140371a3474861e218253fc2fd4a8a40d118757c0d858251a3e0fc251a39212240a230e8421a062e3080d4b3f8464a109fc4ab20610974dc1f71b8230f81cf852360f43aee2908c3a0696820f4462ff0821ae73e1e84e8d1d0f074460d2ec281a1e8e41ae61d170b57)
(k 8 11 0x109fd641b0fe260744c0f1bc1595f52240a1f102c925943118721b8f9b8c591b0d9f0431b0d2484a0d10acbb9263b8ee36b29fe0343e3d9f70dd74a50640d1e87c0d642e868f4dc7cc1b1b9240348acbb873230fa15955c0f8a48f3131b01636922b9041d69408be4bc20584d2a00c76169212c9f38291b4aa4c0f8d88c3a274a52904dc13f41a073e3f01fa02930941a06364280a17e9c8250a1a0ff118e2031d135917))
(k 7 11 0x328e8210911a423a0f8742c5c6300f1ee0ac8b80f41eb22f82a231b0403ff045c00bfb1ac9c87a09926750b17a581001ab8b803571d550c13d014c22ec6724a35c39592e869441f09240accb9dc0b8532ab9e88624878170225214770f03d7c313b95cf44143596367)))
(br 108
(br 184
(br 94
(k 8 14 0x3bb94f4648d2ff08d3477151dc66650ccee3b8fea7b86612904f43dcbcc038f9743b83fca923733cd007d117c0e9a46339044ac6208921372b4894cc0a8589407475d1f30c6670b408dd753bed81f7d209a4ba8e3a8621fe53b928d21a47277ca33bb87d9420a388269650588269a1394dea4925337302fb4a38d241db129980e129a57dca460c20e31e51f171743e4185c620b89c4133974f47f95c61dbba18065f18832150b9fa83be538a48826e3889805af431d)
(br 182
(k 7 14 0x1a48c3ba38483a4a048744a1ee1eb981661867af4b85c1ca60498c250f73993f28452980bb88a271d3b03a4a62008c65d0ed7a5c23171316ccf0fe8310f72704a673d1a4ce19a5af065c32e17e505cd2010d2760161750ba01e5395860c0bd64ea0241771f)
(br 127
(k 6 9 0x3889a020b07e2e06ae87c46018eac81d91835c43ff1fdc181a2905cec621fe50e928ba0b96e1a121f00c74388ec825e186e4e53b0b3375)
(br 193
(k 6 12 0x1788c3e090e8083d0f82795c604bb8753dc0b07cf46600564769404868f5c61d7d07a17e10f466e6ce04806723125)
(br 50
(k 6 9 0x23c766e0b83f07024782e76810b0766e8217872e107b97983e311f30b8743b194eb1e3f7325)
(k 8 16 0x1918342887c632887ddc510ff29183901128e8f402928b2021a5e3083e463dd10fc66030c4f41a322f86139ef0c5440d450c4c23e2e04a347206874c4540a61f65e594080a681317825640b3705c1a619198c3f020187c624a0741ab619268621f17e103e1d97095dc2f83024252f754f70c613011881d1e9d974c20d08c1a3d0f809783d011926809010f83a622a2980c621f176fd7b))))))
(br 176
(k 7 13 0x1b86e4b0bc97c2661d41fa58114abe1f470ecdc318cd7c62508dfca00c48666752b08fa985817dccea368e810a607c5339a4cc3719a08be01cec755f33408dc2c1ca38be07230e83770a997c0ef6c6c3a0e66961a2387f87216d1445069d818452916d324506853db613b070f466a51c4c672be2a8aac61d3125)
(k 6 11 0x19c21d2a384381338e68e238661fd339e90d4c60954317d1d7344b438109a2f0be54539a66004642180a685fa0373470d1544b9eb383a0d472563)))
(br 100
(br 176
(br 117
(k 7 12 0x7f108077b349543450a39436fce04dfc310d10ee86e11d5c3e1d7f1fcde421e0f8461fb70121f89024147fa10aa121a00919fd862008ff28f669115547444311d81adfa4303462455525)
(k 7 13 0x134044bc36768217e8c23e31830dc0eb8824a6227f1c53fc4c1b9da250615486b639c5ea7f60e5c476acfc841c87cc6c2190721a308f902c63091b390210c3cca81394bc7c2f23033122086233063f090e47e3a22308be1f1901306633f4715417db91f9c2f509878e50f70e27e7f622953701))
(br 168
(br 154
(k 5 7 0x1a3d1c8970e83dc45ec1c8e8ee830dab0fc0d0355)
(k 8 12 0x910f0268e4de1e060f43c8602ff020579f0341bf8859c13404340690e7dba3f211ba43837f1dd2add10c3dcd1c0921874018ecb9020c4064427822ab052e108ae02873e00e45d481488bc096097992281179223287060250d0a1d7716e5e65bb061457488ae77090ae03028600c7f5e7500c7eee3a006048d0bf4be4cf79c90f043c3dc3ba6a0c47049f8216f0f88780183025c75e07bbaa902190fd067709431dd3e08429019fdf2045f06187bc1f1450fc17311))
(br 192
(k 8 14 0x4287304a83e14704d06224e384e613a18888655250302a3e600c29c86800888940c32843012f1112838031100622827f0aa064a8e4609a832f10c3c444a128c3009c93444344181f5241f0801ab21baa08643d90c3cdd1d741cd1c8c3f8dc078808940c8d0c7c0dc214e47ddd6827604c044177891d74a00aa81888060f03dd40f1062406ee8e3b8325503251d0de3e03188ce1d239022f12e65856fd1101049410cf5e97011107fa183e31553d)
(br 184
(br 170
(k 7 11 0x401df02f099c8d212434100a6f210e404dcec1300d91099b81fe519010045f6120bbc482fd3b09802826acbd4843a9fd93fc04fc65005ec476907c692701a130c9fdb2f081e20d1c8142722a18ead22a4328a65550f703)
(br 173
(k 5 9 0xc51a1f00c0a6141c3e020dc320262f60f8c5548320c1f013fb0c418c18047f941f7743)
(k 8 12 0x2142a0297b0185070ef0a0068a27851f320ce300442ee7e2a87cd6ee53b81b986885398183fabd619864e5f4709a761484c043f26d5826860736e02d20e460488509ab02b06d210a1826d5802d2460fd06030a268820110c1a1838135ddf40a0e5f0136e0eeaddc9c35743d8a827730d063ca7743004c31341eac27432303b1481a088a950985e1329194c406154400dcc8c07e02466177431f)))
(k 1 1 0x47)))))
(br 92
(br 212
(br 184
(k 7 11 0x896521dcea524a61208ee01190ba4240809b8c6009e8e2013317c401e53b9d6247d339d60c419dc07a591dd5f433670cda433395d4ee4a761618c121f7d02c662ba5b389682068ee11aba587a1715c3554864a0de76661f6903)
(k 7 11 0x10205b3837950041f033ba5846e11b8461f750b471987711d97842e8681c290581a6f03477500ccc949fe0c10bcd0f43ccc771d46c2308402008186a58109c80dbc27018685a38330d1e80b148aa47030d0a4f5d4958c4700a06017f096521b8cc04148c4ae96061a238dc84811bc1a8e6705f476301cbe467203efb0247339e8be6616058842291857450d032517))
(br 228
(br 184
(k 8 13 0x1920c761625818213b006240f809e81e17030462e03c5c7cc607c04f42c03008c8ee231e98c831f617d1860133449340ea581a0d04770ec2cc121802770f37004c30fc4ec2ccc3b8e8773b0b4b5d03e1d0b07c031d4b0745ea1077ce2f883e476ea1666d20069d83e41c831f8f2917c4e1e89c7c43570cc7f42c3119034161930bb817231bc7c0e268ec19313d15cee1d0d0325)
(k 7 12 0x1e9042087b181dd180c2c5c1eab825cc21c9190dd43b057d0b1781001aa974340e00d54755c07be81e7200c35558c710e484231e8e40d22aa818b928390d0f43c033145f03b48580e39411141fd072f868552281928b80603e5a42c710080d041d984e2bec330c1c0703255733))
(br 176
(k 6 11 0x41418452917e906711f2f9066207c9f46204aa6c27a7616208dc8412f950619ba858ea4b290cc3f020211494012112c1622834955c31b78047c0b128d22575389d816253103)
(br 184
(k 7 13 0xdc5703149c41d9930c30cec2c0601e50760f0b71330634b7d0c6963367135740b0c80c95dc009e802664d478ae211487c6201039f0bd52202d74d2414fd0079d85ae8330b6900c164a01a0ab93fc05ae9044ac60ed740b692087a01869294ba8417507e29f0b07a5e6911f70641e43eb1342f3219783dd494198f4611f670cc61070f806613d258183)
(k 7 12 0x1e87d1c0f5f604071eb381f33e954ba1a070e9280b1b84a073e1752c6eee40c180b5d12c16821343e406270692baa380b3d1a41d1ea08781d5f25335700cee370073e8317482ea8e059985f6f0e85f18e681901bbab86883673d2563)))))
(br 84
(br 212
(br 112
(k 6 9 0x4482d020f1127c2b9f8a3d12ee8e11b28618044694475d05e0b3b41330268e2f0c276890b17)
(br 166
(k 7 11 0x232034844b017f1c45708898d306759c52d04751846f1ed28d2eaae03543ce07f435d45ced308c276184fc70425551dd86963bb0c0387ea41f6f17a468a139143426ac1d4ec24e2c369110b)
(k 7 12 0x650f42c5ca118c461cefa3c773b1c4ee7a1611b2888378f805fc0088994640db181f118260c442e040b0c23d173b817be8f0829f67708c1a6157834b1840d42bba940cc1b186153068b8d8c225a0d041f0495cc6068e4c22e16ea8e0c91e5207c46226308a12a518ce45c173d0b25)))
(br 112
(k 6 9 0x3b87e4891ebe806bb9da2504894f83e22306bbae80923cf81a8f44bb88941655723d1275632942123c2f9c894117)
(br 192
(k 7 12 0x3e0cee20b28c21903c3aba0fb48a682960f5940b1702e160fb2a5b38773b1ea3c610688e0c44a0d05d51c18804f4ea06c181a1f65810273286e683c05b188c5c771d250de0a23308743d0487aa677008163abad044adfaf61282e163f60e99cba02f5dd6820392d580b07875746111a843a823092a58fe1908c1e170b6933)
(br 176
(k 6 11 0x410242c0e89a585e0b07fbca13bc2d2d9c4138d2d1c1908402fe048720dbd38a08a67101a0544b8cc2a63f61854c610f3bc140545090b3301252188a60e2997c1a45090b25)
(k 7 13 0x2392e83064ccee1d0ee5e64d0027a3285064740b064163e612cf7bc0d42bb874fff4c4d3a83aca7702e0d020387494290c80477009f881a1dab1d5a4ccbc2920d84831918742834127cea118360c03e4339a1a0f330b0911d0a38882a6013d02733090d0e898882525cf816ea0121a4a1108d9c19478319d2e258bc2f0bcd3363)))))
(br 184
(k 7 12 0xfc521f879809148cc3cc2c0791cdc0f954868e078521e6e74b0b7d0092111c12027eba1427602c527671009fd58028311c2d0c14b7a995ba17ad0837f68fc42e853b0b4b4120c0fb2a585f2b942766616d201a843bb88425ea7e0180a0d3f2903ede290b84607cfdbc310d090b25)
(k 8 13 0xb17b71fc0f30246f114b1872a5171b0b81071008682e427ea120f741e018a5ce3f81a52367d2e82900ae88c3e0f8b8520363414b0a423378342401ab884235f1847c5c0685c6c2705ce5046f10cfc4e219cbe83d8c2d1c05d2c346f0694a0f3015045c840f2095c050d2be1a2e16660de06962901a12330b03cde379f8476f0b034a58c310fca43f5080d0b50ab8a46206211725)))))))))
(br 195
(br 179
(br 166
(br 157
(k 4 6 0x58646dad3a02dac738767)
(br 197
(k 7 9 0x9a02f6c5c4b348882fcd2f59a226d869bd1f324e2c5f84668dedc5be6e285f10a2f145c00a2da4695f1a44d8b095def445cc3fc58fe41710dc84348785cc5cd05c3fae616da10873c11cda44405cb8220b73671cc734b1839a730bc56b)
(br 177
(br 212
(k 7 10 0x2f16580136b39a5ffc6d1362c01211b72c1702db43df147f268165f314048c0b3150e362f9a6de64325f20c86e0b0c8fd94241ab1dcda0f31b42e360b8050400a086416ce3b92a580f7cd6593e44d1f5698f1)
(k 7 13 0x24c39acfdf1c6d2f10da058b87b82e6d2910bd83492c5e4c0163f6ab259788b837750964f1e1f6c0d22a3b978671e1c1e4e04a0b5549b845c157162e5f0541b2f29250327ee826702c2f05a7cb2da61c676b9706431e1dc236dbc788043282058d46d4b02f327f26df8fe0aa6808290119c51268201a4d2c020f88641bab0b69cd))
(k 7 10 0x9300a2c8b032845f45ba859162a02c94873f270c5cd23138db1702a1901cd93017165e80854458b942221f8be8b0b755508b3b928bebd411127730ab2e3143c9c458067dc192f90a4690c8592a2901c5cd0fc27410aa3facd0b736d05406406544d8bcd0048b1528555cc41276b09))))
(br 161
(k 8 11 0x4a678f268414d2acfe1299e3c9a0ee2559060bb5bf83fc38d99c27258f1fd362c8b1d896523f23d3bae154440e06cce96ae2e39a1c555722c872caf4aaae2e4a063688b1f40cbfc3597c84a7dd3165cef444593147b736d1cdad9c0b19e3c6708a6822d623decbc6e318fa510897f8ce11bd06c11590b22e4aaa06ae659ec3b136fc3b031362cbfc6dc543134d6128887b29209359c2581934377b7d0701)
(br 168
(br 193
(k 7 11 0x1261fbaa386b01810874721e046f041d05c011926a381901811d4df141d2385275126029b023a9bbe85b3f22c17037f0327e0300c0e434d10dac0564448083f0b0ea5848a68092c44190b89c9a8ed2006ae5fe00d5cbc9721c03577b172687e0332c524e4d7325)
(k 7 11 0x6e2686604af5b81e4ddb09a3eae6224c8dc320d9785b690c8182ed640a6c380b9263e6065b9dc3e6794d06ef21e8e39adc4a1ccea3e6af69110503c878290d1c4badc1e1d4c2f48a1c96811b8328e06e434b11064620db1d6ee70e135d52687085651cfc079167773110bc6973872527))
(br 171
(k 7 11 0x1cc9554792ab8cdb3c82a380ae3670527e05216e603c7b39a6aada0bfdc7a61284aeaa17307e8f8b348a9b67336ce64a0e25c6888aa0b82fa60e0cc6c380a19c1c0b058546b58a114819bd4137852691ddcc9444438727)
(br 170
(k 7 14 0x2704ecd970baab680193705e57a00db97a579e6143e21a4142ce08490cfc9c00828db0113e62cc1bd091505cdb591b417fbcb6d6704797d0f382176955164bd7d8d110f2050eef2af0a1fc6a380357006b222932515c019ad5d542f01839820a865f6341358ed26f252787)
(br 162
(br 148
(k 6 8 0x31403c7b383f9f418891175693f8c32704f82b71134ca607670fc3f27474100b14b9b399a5e882297311151ccce0e0d6791b3f5501)
(br 180
(k 6 9 0xfa02f04aa32bec08fe0b00f42d7a5c2f5c413facb384283ebc2c3bdea08137f20c2e043ba09b8ca0cc187e41775911)
(br 204
(k 5 9 0x9c4d7d2ac08028b8182af63aa689d1cce134143dc58a85fecb550fcaa852711)
(k 8 12 0x5866048eae238b89a03bd816192093888dc03c14aa1293ab803052bc1c0355083ae079293888bd11238ba4916771dd0c275e8796ebd15e7e4e3e6029063f8b71801eda38447cc5c2709c2ff550357590772f0c8bfc9a0649b0666bba7b8d20547f5ecc134de8f98887e4d699ec6681ffb68e111f3179309c1755135f42770a04458b95d5494252cb384f79d1559cfa11655bb93de88b3bc780c7eaa4a1de241920c180e1f55e802aa06718beee8b3f591173))))
(k 4 5 0x43551380613444376b0105)))))))
(br 161
(br 199
(k 7 10 0x73161f93a188b18570967243930fc9a5285feaa06f2220fe0b290446e02721c89d0e1c7412b982225ab04aae19c0432a9117b0e6c6570324d1d8700b830040c9ae622962b9068b1344eee2202505aba2f1c9e1d0c1c08a2c1cae039f80f4a2195c4b074d2046e4b1ec0e431122c941f30b0955c0c01696020e3db143eae23f90217160585ff9a058fa8180b01373917)
(br 154
(k 7 12 0xae02d277e0bfce45527b92f87e2abd93ee11459c80a18873c85fe06ae05e232617c39c8f2002f6277987431d0e6ae2180b3301a3dcc441d218bc2194a5e2022a3f90433017387070e6aa15472a50f7155cc43104fe0e1481c38d872871d00c5901208b2ff1601874a55e8027f20b9c5888390feaa06ae1540d4a398b7917)
(br 184
(br 109
(k 7 10 0x1163985c0cbfc8b15006008e97f86b0115571525f17f349c1bc580cbfc1bc58a9c83b135c4042695356121d9bc583a1727c162f0ebc89a96060a4e804fe268db3a1b4bc05ec07f9cc248ba10ea763f0bab1b41fd58587742960e01802830040dec0345805341f02e2ce40c9258c3f6d2743)
(br 99
(k 8 12 0x3f3887e9a3a8ea6635ccf06746303839ab1d0741d7b1ca183a3a8481d7b430f2730910c74ff53dc2b81405430303a91434d0ee3f096b0dcd6458a4270a7382b21cc245e0ceb83a4285c174282806e6120b874bd640b8482eca0b97805e7014aeb23a6e014e6120e9b8bcce947b0a8660e8182801a48f2160a725b8bc7bdb0703a0639435d0b2120a5ec1c498482c5e030500af64d4367)
(k 7 11 0x3985d3a00c1486ba166194a3e4e81c494a1cc0a43e95d02c073b96098a40a1704c47b990d9c55c1ac8f88367013be20c2522b2164e5ac4c6e10d9e3e2c710fe8ae29390f85c392b8ba1d0b82bc83a17552586d672e916575943037f)))
(k 6 9 0x1cd9d0e8621c1dac43a19af2c0642a0ed76e9fe074d6170ff05c86390d6b23590db46e0205c2405c399d0c05a1816d617398b0ce87430870e57510beb16d6528571b8717037f79))))
(br 185
(br 166
(k 7 13 0x1bd2a740b416d0dcae078701c41376b0428b732b8212907404ae498fe890b6903ea49cc8e87c41e1c9413aa51d0b03a1649416d0f22c6b49d08140f8a4044207c04431249d081449d0c58b87c4db1264941a9469526957037a56b051d1121c216b0dc824d4c8a50767cba2402e74931307a11ac216d051753)
(br 170
(br 154
(k 6 10 0x24ce5b6a5172b9b6a5110f70445e31218aaaef20fcbc43f6f136c14c7d289c1c07b8b8164c94a48164c94b788990b47979c89324da5ec4e2689de50c4b09c2c298f5787)
(k 8 14 0x46bc82199b700b1b8162f1bd2879cb680f086bc0143cddddac4346bc85d1c3910cfef20083f4b072026e420e4ee96370b7d871ac014ea65640592c05376b3683f0159152724302c9800b58d6f26e41004fd2782bea0e57401590fe74219926c387909170fc7d75858d6820152679a522504dc5d20a584d41084027eb2ee0588220ad8433276009047d529a402160f8046327124d0de3c0b0248602213f7511))
(br 171
(k 5 7 0x870794c8b22c8bdb149c829458b90e1c942507e243f47d0812de1f111)
(k 8 11 0xda4e863e895ec6b42b4888fa1e55494db0f6166250c5888b83f82629011350445b40b2986920db80241af116b08b9f3a9df6c0b3107c41fe4ef28e08d834f11dc3fd1c114301fe7ea50031208c78fa5583fca520c488c1bd8b8f8873bc76439f83e306220e1a5262210dd4eef221c3a387fb907e80e432ba58071cdc8833b838e52c1fa8e03fc1c6204d1d420b391dc77590902d5c4477376b5d))))
(br 170
(br 154
(k 6 10 0x15d7272550de4e051100f17f9cab87727028880355174908605110145e4c0f10224d432705b032f8882955e40bfce5bc1e20de5e72435510c9c07d42199330f10787)
(br 184
(k 8 13 0xd5ec7517f4c7d2097c97f84820e8865ec1e251570326a861788216f71934bfce4270f64efe3d9dc6413ab84e861e23e0c9c619a53e89d6f218d21c2e6d99801d736e08de4d13406fe134bfcf69eeb20cc390f8b8d12ea162680806fed20bfde5f4393f887d49e22f1064c10b9cbdd2aa841609a47f008d6434a721e6140326de8756d0030af34aa21e704d219d2af8f216d04fe063ca24fe19015d05)
(br 166
(k 5 6 0x19a0a0bfce40f0e6b0c50b570820e1086f5ea5056d0f)
(k 8 13 0x58c1570f144d6028bbc8ea4681e20ed76e13fc099deacd21eae1713fe4c1b8788d0faf01fe0f59032050f37776b0dc430fa36bc372aa340aee028b89ae32a87d1a018065fe018dc3d0a4d0b82babca380e17f9c8af390527f8510fc9a8ebea2188d028d90d1dd5e411b5e363700f5e79750ba380e2682a889dab25816d2059fccb9a170fc3a8d858de94e43db40f90c390f81df5fc0387884b0dc5e2ffb7396f2187))))
(br 176
(br 165
(k 6 8 0xff1f404010fd0060ca12ac0312316241fe01d097fbf8a604888af2e0af8a1e11a11540b1b03d5e25bc2ac84ff42890f1)
(br 197
(k 7 12 0x2948b3ca382105a989a00886944614791e4e40fa51283f72f928db4e84f854c132bbca38724d2ac9a013f8e6930ba50528ba5071cd7c44243ca39c20b07b387339256306daf989417c21082dac2105b6a985f49085b43c7301693a509a8269735f1133)
(k 7 13 0x22498f2730b250943e2630e62266be511f422449fc3e24a6a04e2444a84d4bfc9ae30788522102c071ee76917565fea30bfc0ba371852215f7970211f5391a83ea13420e6f6058d9b43eae3db07b3fb0d84b8c4c4312dea60d83fc33a11f4011107f8c81104d0a680f13b32a7421e21f107)))
(br 182
(k 6 12 0x445795ece220a2f83f97f8fe3ea4e089e415440c935ec6b0507090167912441590f29b384d0287c41c458c1f13f9a80aba1f)
(br 158
(k 7 11 0x723be80e2221cd54c02dadf487318137f265c616d6a614c4e6a10a885767075f79701c1ac47396f71a9836878f6229a0e82210fb14c116300f1275d4714c277f3503c546242891e240706edaa22ba3a0823a0b68ce4705b5a98841cb184d41008382da08041d7455a088409a68093e00c1b38822105e134d01c1511105)
(br 155
(br 171
(k 5 10 0x35be8333585e73a555138885fe3db9a9e68a60a09c44276b0f)
(k 8 14 0x4684eae003737b1ce249c3c4d0d35e7902edcbcc2e9a4cd6ee60f050961e088282508c181f121f109c25559706f6e5b8882b1af8a12ff06e0b39554683c4629c9067b17faba34a61e1f80c6660974665bb195c05a4cb249111f33697983e6cd2b83e6632e8cc44f25fe18d4cf29a075c51f379198f2ba1e0a8e09aa60a2a80f0fb4ba246ea603d1c0f67056313b1a66869392f82888b61f84d354ccc0b108e60f535d6b))
(k 0 0 0x0)))))))))
(br 180
(br 129
(k 8 12 0x1422e2ff0f883a005458c275d0f10a35239050a217f9f40b113c9c93831889e4e40f51050721639a14a117079baa81303208fc330b01491e537536f0445b33022b6b20d82e96597f16cee82088ccfc053982206c25b43c3f6bc28da2e16398b7209f4247d632e878ca4102c28960b0ce845cdc345501a72da3ea394241110c4110d044e4740b2093255bb9bae837a921c227232904c5050d3315)
(br 114
(br 93
(k 7 11 0x448cde378a205418688c088cc3446e7be0226709318680d02838d47427298d5bc3c5f50367e7fe41ef8bea833fb1dd06930a01c6a1e1054205071a8686efa0cc14aea62e1570634aae741ca63515)
(br 102
(k 5 8 0xfe0bbe3685c6d851b4d3be19830cc85769fd82edb3a00a870d0739c326a5399)
(br 192
(k 7 11 0x7f64285524170a85103190d03a3203c285df41e8891ca25d0f019d73ff20cfecd725ef98601490320cde89c0d861a1e91ca208ae8790a33055754efc0d0a85c1e35e24ffc1b509fd8da910341e7dd73953297be428541511dbc7aa66286822470f014173d7d493b)
(k 7 11 0x3781ba5862a854850e8290e6282868de016f40ec50d2e8788d4387a1502a483be812433981b3f1f41baf0a0f4dfae369f87c43c1f11c8a82a1f10cf5d249c068490c670d29222e60d40e1a36924f43e26f0fcb3b))))
(br 119
(k 7 10 0x5c2a660ce744b73a68b6e20e3760d3a029bf3a838b1bdc4d45b289bc3782c581e4b570b322379743d161b7744c7e40bfc377c5939c4c969a17c44d6ce4cf1a86b160352d5c5c0c910d81f6b948a5897162c84b4d0fb1301)
(br 109
(k 7 11 0x3aca1c0543a885703c3b690e39c4c145b0a939981309509b80a9a81d940345d08619381e1c663a96318a1375d05c132b8a99a990e2ba382709b38ae8ea2218bace0f42a0e574724a58072bc2825b433c0ea36e5084e1c1e8395d1cdc3c15d2c261e0a8961e8e2b82602a59c8e8b2459ae2f541939f84c2404938124b8b09ee817aab89a7606131bc46158ba111)
(k 7 12 0x37069131190316550ad833067703a2657458c4769a06025b46608d940a5112c669a062584c153119054029c9441d07c3ac8810521595f4ba6e024fced127949a060143c090280a1e1dcb3701c3a0d06f222ea59e8122a620189668c89b8e6093f8b124090eac86702164aa323d954de440f0ea5ab823179a141f0e0a814742ac1c642587d8aa4bdd034d131101)))))
(br 148
(br 166
(br 179
(k 7 10 0x28268b15350290102f161672a61481d0781e36529605734d217a84290f670b05230aae2c55041c05a98823705050816ad9c2c6e41072107ee6058690b1fd0ee1cbc320281cd239153143b55a087ec3690f27)
(k 7 11 0x3a275545c17052953a54a08a84e0ab3c67391f04e13a59e9862a0a9960a7b074100e15411b9086f271c83a2a139e82a1f10e4aa7a0e161e0aea32e050789a1b8fc26154e47b570b6f17004260143c3f67b1352c6a8215c5c071c92c3c2cf46902952ae071553))
(br 162
(k 8 12 0xa8aa3907c1d211579016721cb2c3921208383e20543e20f8d28d83e2ce167f03e3b93d5a0a88784e0f084fe411c934410705106ce41e0904678d3524e3947002f669071a8a8351c938420a3a2207f4444d6700e3facda9007108febd8a8143351cfd540a85b0c05e683855029781b4e858dc5484e4152c56f92115028ce19c85e4d37a33838168b1487e338598885543c390aa3782c504472d27f1fc6e422382a511141270d)
(br 170
(k 7 12 0x1c3c27015e4270d09c0a208387a88f6270343c4150f98a8d2706e4e0e1e8e054845107c540e1e0281c4e1b0e07889d2cc6938060193828882c879089fe219d61842050a869942106838d44ff294d2220d270d24b0f468fe4e131f39)
(br 158
(k 7 12 0x23bc8ce7f2084e015041d443c105ed1c05bdb38ab0b00e317be5234632e036670b318902a894a4701c7b7302b386705413f9aa980e4e9fc3dce80e57670109c0e827a02b3c31275280b7320c4c012f6720a8888551e988421b8fcc40a3d530a2624e338387b13c38053d67350d)
(k 8 13 0xd0b0189c0ff12c441a0e0170c8fe351c347f02cf41a1382a27cf05513ce99c2e35bc44d4288a37a22082a2224e22c3fa1a082962a05904178fe80bd8883918392a8788c1c87f8e6a61fd54961e7a07f8e6077b09c00b087e784241bf9c8a8548e43fc54398392e7339230bc7f1e52e2f0780ac8274a3095c0ece03a09e88850e787f43d818027eaa2873c3c44444822f6de528a94a1e2189ea982a9ee780e20c6555ec210f10f171f)))))
(br 196
(br 170
(br 154
(k 6 9 0x52a187894ac72f985ec6723e6686f0cb1c355c864e10c9c43350500f47878834a4078681e1e2d22943c4645b03e440f990507)
(br 184
(k 6 9 0x3906b7afa5e918ae2b87885febd391f0e4006f4e4d4bd57150161fd76f40c01e6efac6bd21050141a9a4e421052f0e40a6e1b9fc2397d8cd04166f8169296ae07c8f33f474327)
(k 7 10 0xbd0f9c80a0e1c84e2a00a6a2a5e98ce4290283878580f0312c041612c0c0313bc84e070e47c3d2407809ba7901c721e06b2fe07c3c40ddbc7ce439270383112ce4a4f22a659bc03cdd8ce414840cc846a0a014848f5311a8a8720158c3c54b499838574b03fa5e6610ac816193c9bc5d0537270d)))
(br 182
(k 6 10 0x21069381e20ca8b3d86035449c2be9a94cb128349c1c8c109354a028783ae8152141485270f088344a6a0e46ccb0938f2a809c92872a9111f)
(br 158
(k 6 7 0x5078a6234714c4102938680d21678ce7500c670b49310820980a9884154402a99c615028788b13a4816ea050d35)
(br 179
(br 166
(k 7 11 0xfc3f1b83f1b134f1094291b8f0fc6ee23385f9a73007291b0f0b00c021cc5e821783c21733f1bb8829258f1a45e34b9852690f0b751c51e13a2c2c23a58d2670bcd04ae28fc79302fb2f011cc1e16009420f4b00e1e1652208071a8785c598e1f11075cc7392749)
(k 7 13 0xc7571381c8d1544e052535027574704a4f1079387f10f07115d2044a6f8580180a3907b60d859264bba05894bc02928a2531a49d1c550bf4de4e05db3f00523b9b4f74028df6c4a473f17e6845884e5c6a6268384a712482c140b02ce44b059f9164a4f8e108d4793102fd39cb1646e42a60c4fc9c3f8b48386e1bed82c0149050f63))
(k 7 10 0x4a0a7309c0a00815543c71a99541e28e14caa270f02a883faa89c73530f029ab786a0d54c22662a204168b730054f13988a88251b468faae8e07e8e160ff11e3919b9928faa91a53c419858154b4f10515d161497aae12c5a5872576973110723)))))
(br 204
(br 184
(br 92
(k 6 12 0xb4e9d4ee02c843e084966e08c5c1a975d4542cec259b86a632e85ef9c84e218f816627a17a64ef1e076b25e00c082c4b714e85e0becec2dd43d0048c288086bb818024b4d)
(br 76
(k 7 10 0x952c1612d223f47006963f251be158b14c2a62129385a183a0ac88ba166e37c2a1602c9c0e8681a1d15210547cfc240581d3525270740e929a9481a510342a3a420b90c7a1d1f2f)
(k 8 14 0x4884307f82c4e040b8742c144bfe17e53885a183d1a8523a165e3282e4309059d63a27ae4099416058e88e0fbbd164a12974750d2c2f0e82c47408bc162582c75f40b5d3708e028e898dc26a98ee4e860289a2a469343439268b84d0fa1a060a3b7a1944c10b187cbc01884151a3a408950c3c40e8998ac83125239943745d1cca3188e048d00c14df4b1d1307c828102e6a1f0e929788e0ea58a61a9384e390788f928461f814304c5ea4b058161d413793)))
(br 176
(k 7 15 0x245e018f441390b0bc130ba500d4d07c3d54350f846160d034a69afa118df59131481a627207d64260485d2c080b02ab928a342e946c0982f9d2c6e01a37cea51bc9810a582f9c6e9205217d9da4859ce39be9052c0b03484fc0547d0d0b3124c7c2346948dba8213f03fd02388fbbac71dd131fc1fe018c4346d651c29be846149aaa87a233925)
(k 7 13 0x67430241510cf4498aba8fa381e7381a21ef9ce77494b47408393d2501f61a496f9b8263103c0e43d9d446e824584dfc06a39087a4ab2058017f0e41e17020627a724a2a88c3a027c76e9c8a67ee618a68684e26a9a181f1082dbc270d0f477563)))
(br 108
(br 184
(br 182
(k 6 11 0x4141c6907f99c77458743dc3973270140b1fd03fcce4f1a0bd02020b0bc1682c62981ee258982ae82f0e80867139e9062a823e22c9cba2989cd41c918aa320f11f00ff0f7271d25)
(br 212
(k 7 14 0x541f7d028253d0a82a1a4e0294c18ae8cc9c7d138158c150b8f8ca0b02e6f7d4718e044b1fef60543c41ca0942ba25270476d83918291e8342a0eba1e8f98df4250f4665d65054b01c0a83ae8a6058949c0ac6118547c0a8349ccda4069bc9c0d11dbdf4d4330461f01592040ff37ed9c68efa1187c0b33690d43e0599b386244b75423f3ff1dc6fef2f2555)
(br 170
(k 5 9 0x3e08c2a728d7d04a628d02fd2ff268552c13248bda4e49c04ad24b032705)
(k 8 13 0x1a28825272484ca1373d11a3383be8ce3fa039386835cf12c1c54268380eba25b189a7a0a9e23044a4b3900e317b272a824bd838e40b8d7d0fa721a5f44b348fe8f98a83d3118c3e728d0f109646511544a01ca6ba967a12b180e1e93998297983d310f43e723383825631bc7c1f4f75507cc6034941666d20645e7a0c86854d65c12c1c8c2482c01550952c1c6f0a9ed4ccc8d350aa0e0a9bc1e261cf1f17))))
(k 8 11 0x10d1c670751c471e90c8b19cf42d4c1c8960b1fd21c08960b2dc963985e699843192687edd16c753f4b062aa531385b9a3868550d07a0d730143e5e720aae61a8e1eb392b181ac08628e1d9b83e1fefa318313d379847c4b0dd161666a602c96c6351b80723670c4a61542cd51c2082c670176d2c1cdb4580a02a6661a01f3c1e21ebe80d0730cd41407188de6aaa1ecd4736f532517))
(br 100
(br 184
(br 212
(k 7 11 0x98bd410de15410f3b082ee1389092027a3b81363014d0bd5d61f7408fe5e3f86483bb066e80a14a0f9409a183eaaae5e218c61a2a8948e045d034243e23a108c010d77031ba37b751c3ba2c14958c151e882656f1f1546f06b88510dbd093f)
(br 236
(br 171
(k 5 9 0x270f8878cf0f0fe8f6fa2e1fc9c743724a845e0e899e8fa0493868fe0fe9161e1d0115)
(k 8 11 0x1398627134020e46135945713a3ae8193d0a85c7c2101994311c8f89c74190b85424271782a120b8f82f3d0a84e1aba0f49a1557032fa3e1d8c49a4e3adfa01c142a0289c341fe0c013f26839182a07a380f0730c9c35740a9180f13f078b8f815211886215078826723e1dba43f2118938ed5817808382a03c1c4e1a13a3ae8270d0c45424050a8624e3a03c447271d01c5c83151f69))
(br 228
(br 182
(k 6 10 0x2fe190044a7e204044225ef1022f8307c82250300a761c9541e23e03ca09c3407232e87c2f3d570dc7f03094fc0731a6c59b60907cc60284e08010320b3bb8213b8431e625271d)
(k 8 13 0x122810d41a8189c074d0d2f5094265129f922a13d0f60e51078804b4838d454651284aaa353d2f3050b4839184a6a508bc7c1edf47b5502819de55029c83fa71a2d5471053f091705c0713868391f0e58f04512f4342704c1d7413b78358c6f1fab013a48fe37a1a1206b18726f1f5517a1a1381d741348b182e3ed209c2a0f795c79faa8d1fc02926a1e05fe108788d221188ad2ab80681f84de98ce6ac841406878543b268c5ec109dba463560fdd5a41335271d))
(br 182
(k 6 8 0x84130641e322020986a1fef1fc9a3f8b1700a4ac30fec7e02ea06233228117c187e1f9090441d777)
(k 8 12 0x11b1944630f1062f62b8c5546a7a0d5bc34839183b93ae85ec6350d06bcae33d970690844ef77a1a0d21a4e0f669bd0d075d1e87c13848e51abd249a8781f0f07c3c4bd05084621c83c47ccb1d8c49dec310e47c1f9084c411fbb93d580f11f13b4813390f5f44e6a3a01c8c0707810de9c8280613149164231550907f16311483a266a1f4a60f108d540c0f3d83c60c313d1f17)))))
(br 176
(k 7 13 0x4719ca14753068358b098848b0990442a63391c37741e8f94c2a80a5539091198c3418ce47f5600c255486dc630ae131a81826020381a05358b0d4023efe07d442f5099ba085ea2fb2399c843c3907d9c1e8fa387f8050143f4d41ee7a380f12be79860a08f3c0b72813901c7a530c2a66afa1e8ae46350d4623220cc4428b3f5525)
(k 7 11 0x33a191c07f83c3407fb3a18740e88c7afab70f43fc07e84fc2ba104fa3da9b78f47c3d1c155cc8c0e0730355090d09c55230f9750c391d255711c672190886a60270647eabbae68e1a22c26270f8de428e06a04099e88482ce1ee1e238de095ca04e4ce19cf4190d552563)))
(br 92
(br 184
(br 212
(k 6 9 0x5df42c4100aa13b1a5d42ccc2f02e0742318d482166e118cc3e19ce812330fb38268681c243efb0215c0c815094942ee19863118087c4e5173b0b4b)
(br 228
(k 8 13 0xe8f55c4b653181884692e838282a05204173a03814211a8a87d04852845d9c1f691fd0543d852dcce2e01c3e3de50f55cee861546a077b19d446f1e8f81fb707d5cee2a1f9e419dcc21903cdc331e9443e2074862a726f8d25f617d81e1d3fd3bd70b0520b7503c3a668341270bd4203c1c2e3d0b0162e3581204630b4b1dc2f32845c0c7202c7f4f4ab2a8d49602b8c7ae21febadd43d770f377d)
(k 7 11 0x2840f81104dc294b03ee1602ce2fa6e0587e041f4b1702c6e31874ba96ee3e8064d4105203eb03bab1a93a38060b4b5d0079d85a5b4ba8820101e028e818a52c0f01ca65207c583a3d570741e4e16660780f5d47759d6438183)))
(br 166
(k 6 8 0x2b99e2e062b808014b3180e2e8201c5c51038547aae162087f40592ca43485c58380f02858171627630d02c059eab88214a59de3d0b1753)
(k 7 11 0x1ec62583b7d0b171c2510fab896078230331ce41efa162f0202c5c630341e0101884710b174b04b0d07c3c53078f42c5f5d9c0082ea6210522e1a9625942371743e96ae1e429bc4637024de23750ea1ac6214371fd7b0dc3fa1a00c723d751d4ddf45c2c3d20c0b104275d0f75570358c2a83b7a350d2986a1f0f17e147)))
(br 184
(k 7 10 0x296e82e1fa9492a584d8b34c9a074212df4d2026f40d1e9bdc50a821ddc402068f4a4078ea97a929f87e048d46f14afb88635d54106f04bda38d4290b8552df42bae4cda4172182e09a10347a6f3f250b)
(k 7 11 0x6f0f072fa2e16034fc009fee82e1845df41480c5c352c13ab827574115c4f8a31a98120488c5cdd1bcfd8df42c1f82dbcae1e8e258c5170b00d01109f92c0d1e858d24b05ab879988650a380f05154051bc3ce46f473f0e46f470b6300c2d818a52c69b14233f9393e8761dd086d542c1e94c0a727d06a5221553f1725))))))))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState (140 - 6) 279 (0x20000000c0002100000000000000000000000000000000, 0x111206001020408102000000000000000000000000) :=
  (br 76
(br 112
(br 124
(k 8 12 0x11c587d0c01c06440fb49bc0e1382db8de9e22d26d26f2552621bc808d8e8c72313d8e0a878683e5d184141f6904887810143570040f6440744499f22c1b4080c28361e836440e9c5123691015b631a63a218776cca4c884060bf13223f010f01ebe493781e1f327984f580e0784e3a0acf0243b260e821008f9848adb80a11af82a126f1223f87498122a024c96cc205644153f011f917c126f136cf0a9f80a084e070d4540123694f11)
(br 184
(br 202
(k 6 9 0x21008018901858350f1be3c012d8181a564a92a027f0e23c2d122b00c98632310456013d0045686006243100c780c013f1d79)
(k 8 13 0x2b792f36984879d31d2142b1e979b281f600ad8ff6c574a95f0e1e1263ef1e3d1f9420609c144632b6cb61a56074141509074122e420e83a653f2245dd12d856454202264027a2b018de0a84843091f71fec785c79926025dc0693412640a84c79091e47c980604c7bc85f58ee93018620d05c1356421e88c930d2b0d20fb0c480c934383a0b84bcc78581e0541e1f616a10070f8723c7a2b22194140ecf3f01b7))
(br 114
(k 7 12 0x4f0343d40c2db812432651e6107c89c1b0bc203c348607a3bc8723d1267d0ac6206dc4703dede4c1f13e3e6c730f4d1c9944806936ef2035868e61db889014cc0f08b8150048c1e00c2a38465d1a4ac3e863c8f20f0103da4749f002730ac6224068fa3063890103d840f99811787)
(k 8 11 0xc70e0a82b0aae018fc5c5b0a87e2ef24485402c3c285e542e94c1535870555c3c238b8009fa3e1c34048ba146180c5c6309c761c36dc1700c0261806549f8b0d7901a1285002ba8e0f8b8470ebb80fb1b2543e7e020f81c387a081a11889810d010270f2d8684701238716f26508b74a8fb83e62446020470e810149868b95847172142a63001051d8715689009fa845edc0ec385c3c0d08d1c051d0473ec611e7c8f2ad1205013f177921))))
(br 117
(br 124
(k 7 10 0x6af6a4a0c2337ce96ce5022dfa28903ae237c4adc980e90c3d3f12d12d8080da311804236d244229783d48c2404b88ae46df1e3187c6f27024633d004a3491d097bed12db7c483a0e08b6c5161c58962f573445e0f51f2361)
(br 184
(br 94
(k 7 11 0x170b0e82ea105c2c172524c746d3781d5b6903c3a527ffa602fa64a0a73594138bf4ba0a3a03ecb6622e8281cd5290f490ba1eae0b83e1841f62379db0b1743c49005e42e4a17ea4c750c37bbd745d1d0ba86318e88c3509c75be1c2e8e84e3f43790a4d213b7d98d229934f)
(br 154
(k 6 9 0x20f0acc6f02ac8b23f791bc5b490248657590f4de8911bccf813bd8f3de7a17cf04e86119483a27b4d8c142f6990c5c1aa7b7c382e0c45c27052f2790c6ad990cdb170993)
(k 7 15 0x1f0e9220b2308d3c5facf0431e10e1d3e1623c4d97a4a08042bc39242cff41be3c2dce934ba9f50a4a0804db4b90e860f0b1f702c9f2ea0f593e002a36185a447e470e1f98402ba9fae154f41a2334c61bf05c86a65bbaf55040900d9f093fd062bf9f0741f223ee03b229209b70107c5125b2159)))
(br 154
(br 176
(k 7 11 0x3d8a6075b378468a134c212379148d3e45b154243a67a04570393d5ecde07d5f4f28a473a2a85b2bdb0aa12a6119bcb6ae025551435861e859894d2240ec21088a6225ab80d4b495b63)
(k 7 13 0x5cd078379a88c151c79148531e5511e720702a4806c794814bc488fdbc0a4eb0de44d2d948de378156c9d3c746122c8c230106b16311382a18094327cba1a21c6f9f0d235704f148045d495b0508a9a09c1452b61a16c14c92dbc9eb189a4147846c22080ec20a11846f22d8280836d556c34243c84996534f08d5c092b9a31e4f276fb3))
(br 178
(k 7 11 0x2303dbc8a5b0d4ba2db18de46961b44d79430f6c62e7093c17b71173ef218c462e961a2e87c3d043d96cf44d03e1f60202e9eaf73a460042ef6450242eb61a564e87c40189005871d096c63c8486ad908c28f03f0e1ea43cf80d5708c3e05871143e6f794d1e4da0fc38788930b18f64537ce8de1ac3170b)
(k 7 14 0x742f32874650e8dbc82f170edb81b1d07d0c3c2318eb61a2482718ad934345b210a4de20fa493c3c740f0024651a4534b6568607c4d22434b657b63187c63a30b0343e1e068e8ba5c382696c2e569607a8656217903a121f1084d171e958780f1d30d3a2e16da05d84b610c15e26745d64ac170b6aa1a021841f8743318e544808c61f61170b81)))))
(br 107
(br 124
(k 7 10 0x17e0d5243e4437583efa443054d4ebe91b40d045662a126306024dfd203812431f0f9936180915618248a9a8ae21c08ae1115090b166dd0586c264e2c1e988863e2144436048b6c61f812fc3e7f120129a862d8e8230a0e10e931b2587d8be1f3f2305ebc8476d166a2e9661109312044b111f1501)
(br 114
(k 8 12 0x47b845c034a61f618bf081f4d0a83c51b0e3c1f61f08bbca390a04bc98ce110e4c092946de45e04172e8bf425a8d86910f749162e3cf2e8ae8b1894a3e0f8249c55e48f25c98883e0f8014d47005862246038d23e271d0469ac6008bf614218080f91fba318c3f02c3178702a13c2a390e0f8a82a4e3a618b88b350d5164e1a01caf0a0b8f806bc8a848781f872173c272b84e121f15116d)
(k 6 9 0x493c44040102ee905c3e60c1ef483e64d865e4a13ed7e02368d45fa5fa0c97d20d4562c3f768115985017741)))
(br 109
(br 122
(k 7 9 0xa117fd271590f20f6d0e22e4a1e8fc67b8c7889484a05c961c1d2745db40f9389128f4cf4888585b439688f172506fe98f03ec533a5b11931473ad502d0d8fdcecc93a0d5b03a0a0dab21)
(br 137
(k 0 0 0x0)
(br 127
(k 7 11 0x2c0bb77586510c3c3a18c1a2e448e97e8616970e05446020fe14a4448e9860d170b6d0fc51b0d242c00cfa8421809f9064944858fb8ae0924db801219f8433f269471216962230c442280848460e069bc0f088a9a84945858a5263a134b65a4b634f)
(k 7 11 0x16ce802b60a4030a1282c5c8c9a1e56659a7928f2b32cd3d1c0aa4d3cb42dbba0c02292ac2db4109175645a68f2110fb0b11c22529217eee290f92adc4710381f62903e7e5a460f8b45407445586f59892dbb9568905c1ea4e9148c2115990be909))))
(br 108
(k 7 12 0x5dd21c4a41b2dd105a3d0ae885ab61442a161442a5b432d8931718e20bc4847128445ba216c484871448880356dc5122201ab6e28917252f71c781518c5c2c17088a4006cc6dd25a12166172516f485a0d712f990bc364596c9e962d86317c756c1d0711f08871d264b6c6aa04874992db1a79682dd10122b1615846153896cc807034271d712d5b1169)
(br 110
(k 8 13 0xe98c1d0b9782e1511c221a1242012177e716184a8302b0e6d0b31022172f01ab6ab09219930c42058a442e22fc1a5606b882a0d21090344a15834a40ad182a068122b7f121605c340915213171c78b3251680de74f8f22ada07ccf2e85654b74407109a2168343f6d15b7105c2d510f81fb2d5b893440d2457e5b122a620441c154f8918220683c50aaa230adf83e0f10a88f4411d582f32d10356dc406df8222d14c62450d1f90a61ab60441b7e2b12d2e301)
(br 114
(br 101
(k 7 11 0x5a020dce886174d1353a01e52a1ab968358b10bc93a2b86b68d8ae112185c111d0e48a9d2305a422bd212074840e0e85c0e89450970e6d226054406c7b553b46085133a1e4246a1a2a62438442fce31e1a02485d20b95ceb681d213883aebe92d2f)
(k 8 14 0x46142e460b88e11234d047ca74916375604436e9230441c2a9a1200a0e14414093187ec43cd347a0f8f212068b6ac54c407ca682371ab6903ec05e05e45a6d1b07fa40b8743c41705c3c47c218a62e63815107c12910d41204bc87d8a9883f21508b15110fb6989718088625368461b6441f713d25587a02434568c090b887510d1e8096d008ac49889f1702a125a0542404e7bc888c317871c4088243b23121c6741f346da5ee38f))
(k 6 9 0x2508918713d08713de47494540568ce2961a622d857a212845241fe3684a2a36120460d112103c87c8a888420a87c8b8461d87252f))))))))
(br 83
(br 112
(br 129
(k 8 11 0x48722a0d03d42a15868283e957483a1f6d1461a3584454263c6301a46da0e88c1a3c83cae11358a84cc846e90285d0d2f01aba1e06816141c91c8c57089ac24ba1f150111403b5ae84732e78d7d22e9141c45052302743e9038b70883d1414743242595b2050d192644b12d425eed603664320c83564ac74966662450ba7aca14fac9d211835c68e3c870bd564d601d04456787f4126b05953f17)
(br 99
(br 81
(k 6 11 0xbf04c1dec2e1d0741de95087887e7b649142d15ad862452d8e81263204b6562e0a027a472056f0229fc397444c92387c2e5646115a4723111414a15b0d)
(k 8 13 0x7c4de0286804cca28ba62089a87c1f0746a792d0b51e2201262029a97ba3c721b7e2a0116b16c281e2b17050f88380abc80efa5a214076b3f01cb4078f11069a2196551613851645cac8c0f0880a1a1f85f815ee6cb406cdc7a280a02f368a1183546fcac2e8780a230b958ba171748c441c0726dcb1e0f158f8c81f6246551603544c46f118647f940fb2b80d53954580d510342f50915310bc1e151f7789))
(k 8 12 0x340d192b0321f20bd56496e24af486b09035b40d6f8b417703243828724616ca2ae1143868894acc80a0d19172b03b16049be3c630e8ca1d6d0542664b40f8a88c32994f81a0ac8c1ad22c8b4bd4de358346b0f08c1a5632e282260a82d0f908c2b16896108c2a0562cb411c58d8ac7189411dd3e42854465f9c435b4bf72a7ce22e26d3fd2df1e17d53e1218b0c6b2b17990b)))
(br 109
(br 148
(k 7 13 0x71a289c0507ac41ca2299ac283d8885a4db104c5a4d7d072308417e89a2c4210a2c1513af3fd084a31314b2942039f815111689836533633c441e5306bb8010f08c1b1e00a2cfc9b3e120d4144d431345c64839160391c4d346aa7c25148c2709da434ac15054bc6157054461202e7e2b23071f)
(br 94
(k 6 8 0x4c6909b58c2e31c49a389351c4d641c405a5c60591e8e272a147364da38988e0fb2d808421f08c1a5617b8564d7f30fb0b00f879b478460d2b2949)
(br 175
(k 6 10 0xf9490b00ba4cf0aa7c5fa261ac4d2a218fb3eb92a0d9484dd20c81c0516b215c2a231353e192648c1c04078b2d)
(br 103
(k 6 9 0x2672072118423070f905a14ac9780719378de5a5188c1a6f591371026460f8a8e21fd1064460ee301164271508d149ea1f07c6a536fe9)
(k 8 11 0x9b5a1c9235eb83f9504201458da492831a2d2a7e022126c630ec3a7c2ccf0df470e1a8a8c73e265a1d65e619501a564d4905213b313512389fca82306958029a920583a6f0a89b5eb80977098460d2b22e242118405161fe87dd3e267e00e02269ab224ba516164bc1feca81f7367e9f013a4214580f360fb490b1140503d19bd9e014d20ffa337c381a6f11cf8023515132d11)))))
(br 107
(br 124
(k 6 11 0x159d4dc289b851306a0915833106f891bdf4d40e53e9618461a8ac583a37946245d0e9b631459a8a8644636844854b10e3659510701)
(k 8 15 0x3f01f0f3590310fc1acc480facc1896d63207d64967e220217f06015900f068995004fc07c3c0464948102fc296a56b89b8f1102e1f88a5804c18885f5e544b6b8dfed71b49204270f9a63f138e4fd4c3134b30c021fd73943228808d851c1a3c7e960fe8d13af2a25b5c0fc081ea236930e01d2d0202605f42753003ae0395d2c45ac079f4270d8500efa0f03c54274b8e86a2893868488c0c8e85c0bc188902150f1f6d0b))
(br 113
(br 177
(k 7 15 0x4d176c4710945a1f2128b497d2fa06d324b2c8b25190f226b4b134d1a82d828892d74ac231ec46ba0b8741e2051ac8f4923452112408cba451110c8ada3f2268f85eeb615845475c0b128b42516aa9440b87446fa0f8782e232b6d1b1149a09b8c924d11046220f15935b42b51590565907d83a2f75b4971a58115101e7f2451f8f01)
(br 137
(k 0 0 0x0)
(br 127
(k 5 7 0xbf38bbc4c0b8344e8c0d04c5d140450cacd70d92c2c3ea584b432b831f)
(br 122
(k 6 10 0x3e80a1a23c2c7c451176445056781d8fe921015d234411057b2fdd312318763d141537834d468ac81e3667c78f8085114414346d2fc7105591020a8a0d172b)
(br 162
(k 8 12 0xaeccdbae59084d72c808b2569211404420baccac6c21d904089df9c4ac45115c4040dcf85aef138a908286d8f02366268ade42b6d02e56d7ae10846172b59086230b9591e4210c2a177fb04a26888a88efc052412808ae6b118796d43599022e56211bcf01fe3e07c9c40511a2944ac8f0b46c1f0ffe7c3ff715901d102b134c85707ae599ac0b6d168d81f011461ea422b8fe9)
(k 7 10 0x319742683d14040ff03c04fa0d3504d52e7bc83c43acf5c4d4b20522b2223e16ca206c0c7816910d4a2da3c86b0e1781d70daf20b1b106176d5980fefc883ecb60d4168e1d2c1b21e448e81592b))))))
(br 110
(br 127
(k 5 8 0x11df9c4acb61540711a25b46c04c45c5642301c2a23bf08f443f5714b01)
(br 122
(k 7 9 0xa30aefd12210b46f59035b5c63c0342e577e1696484158975cb2e33208462656a89511368799696631954a25a188a43eda36034840503944da1e65fc486305294cb1e6781c0a226d715901)
(k 7 13 0x47cd9680916359645a06b6808d82e090422a1084215bf0a5c4363c4b21cda173218c1a4795494da361ffa581ab206854b404c41ac2cda364ceb9640383fc5d0a84cc8e20ff378263c05554da51089fe8a20d9c4149b0e08e1cba15650c4d10ac78da1e6368dcd887435984423639f012d13)))
(br 114
(br 101
(k 6 9 0x6d017485a6d8b1b4846c0496872074b012d62d368d898092d02e56da5e0a896179512d0240cac383a5103c0f09156d31)
(br 103
(k 7 10 0x6b68466b4a9b45bd20573dd20061c5a8644846e274846e221a339017cf4f8030e460e260882925871bc83092d0121f150e435b4bca32143a178905a6da30d02401871683a0d034243eda2a62e3)
(k 7 14 0x6c960f8a80757054c42603ccb7540c4137e2a071a48dc626826491136a044d35a887985a4f1ac5a226d40b881f2887dc4eb90e6b1690e6b168fb8a5791bfc9f649873583ee5aaa439ac892d510c6092d05c12926b71c08317181a13020343a621f45c883a23296d1b06d168a988468b38b489b492fab7c1f626e34b01)))
(k 6 10 0x427102a71011581cac8b8723a425e0871d251506321a318dc434c481034c6128b84524109c4342115918222ab20a856461080435b41185404560685486cc24108ac13012307)))))))
(br 90
(br 112
(br 99
(br 66
(k 7 11 0x46e30f9085c61e1862c2d0f91538d6c230d601ae9187e2a2207c542f71ac6c1565232dd10d66523014c67a3286a9e32838cb6b051d0051d6b210ba35872b85ac61a3588621886beec757358870e460155c34ac0f4b4068fe50b42d0fb0f907eab207d9680a2e81b5ea84b2d1f80c152f7d11119)
(br 126
(k 6 10 0x12417ba487c8089fa92464b7aa24822e7892f50511b493683d11a8b587d80d8ac645efaa07dc350d89d99507c2f711d1)
(br 71
(br 186
(k 6 11 0x42108fb83e58603e5e465a7188c2e87908682b06df87abe038ae0d03a8ca821dec1aa30a0283474368070ef6a5359197484431f19)
(k 7 11 0x18c2208ac8ba1443424c62183c44b41d6d08c6211c5885ac11034c6114904564068498c225a7188c42d616e02a796b188f79174b4448538c3c2317c446442d6bff2e03c1d7907b9eae23876bdb4897188c42108cb5afa81f02c4884211900b12210a242330ae31125ade12a32420189ed6220c9581f030280f90ddf97b44b48c6f2d86a0aa10ac6221510d87))
(k 0 0 0x0))))
(k 7 12 0x193096c22cbdc4917ec4b088977225c43fd08c1b0fca035b67e3c2ce945864890c8035d1e83ede1940c32849886b883e639f5b0f4460c4e2121a1c80dd2df1e5a4583d06c4c78ba47868c80a3d05703190d5b2b039124088487a8e7648c11b69ca121b1e1921))
(br 113
(br 129
(k 7 13 0xc0e1440c035b0d2e8ba1f1743e028e978da6b0f9742b90c7cd506f95448c1b25808e58f9948a86051d0307b0f374919ae1b25c28b24b1d0711e01eb86f94079b54b42d35eb91e6b368d8d611599b4f848084b5d21cba3a089746d1d2f004b28f099d)
(br 165
(k 8 13 0x3a4f9d20183268a888c24d47936836ab5cb2408d883e901c780d984815a68f62f68ba4874f8180822c2464182c478191ec24a058b14f13d83d2e0222deae308b21b03e63cb34b011841ee6db51e43a5808e8386a1284be92b09213d547927d2229a20d264ac2478960961c6f7c1ed628f65e54f8364b47c19691e4da0c6d242b00d3e46a0798bc2649309da49d111590143)
(br 102
(k 7 12 0x181c3cc289bc0f444303a68d50303cfac86f9343ec3e41e7ae0149e061aa18460e9604594ae63228bf48f35022ca28ab8af7a2fd08c6d0900d8d1443845940a6a021a00a7f8d54d1646d1b010e2d21a268368c0f10290c462055c9f4988a1c35145f90e570881ea81b1ee904411851e8ae26bca18112b818143405442580896ba0d5b2b)
(br 84
(k 6 10 0x308d207710bcd2562fd059bdd106ca22046dbefc047bc15a2045befcbcc2e303aa25b0701)
(br 183
(k 6 10 0x17846d2e2258d61e25888de5a0492f48bf43d2b0f4409e8749d408519b6feb80ab2225e35acc512319422591d09144b31d0701)
(br 192
(k 7 12 0x5117b3603fc22f60f0b4811b0dbf091d2165e8811b03514a37e020a37e025e692b0fa462b0b30a1f724f6452891808385dd718c466f1bd7564232ea58116b43846da16045745d6f23c113e8091968409745dbf017b1756c8a164364b1ecd84b016aa6a8958464a30a3c03cc051f96de1772d36b6164c7028a4796cbd01510d03)
(k 8 14 0x1680a379a88978de07caf5142404164930a168950e3a258f6225123010709e43513793e463796d7412408b30e02564444308acd2c3474a760c08947553ab2144363c4386ad9584624ae8ded623dbc1a123589f0e5d1d2d012b24908c59248ec389e43004b68f4904d992818bf41b42c5b16e0cb45b25031b437c19686f030392f485137afe8a212b7e588f3791ea2061b7e17e80263dbcb45b25039b034a25b2b27)))))))
(br 117
(br 124
(k 7 10 0x27fb40348cdf1f460dfd29d5908c04378023e471fca1e84e9d6f1be4c37ce8981f4593a9f132301d11dab2d504f88b7acf48e501f28a18fbcfac80d37cd87980c4812314587cdf73a753e26071a3090d1e81f716f8f5b)
(br 154
(k 7 10 0x3093f1e03467230104e9e576f87598365196c239f8f49224114387a812114395c3c491743a63894d09d9e37c380a87551bd2c3d37c0e88ae218240557550f4466f110ae463d37c7cfac86f08a1c3d5a237cf8e2895b93)
(br 129
(k 5 9 0xe74e86c6d08acf6803ca460510d59018935c1f4b5b)
(br 159
(k 7 9 0x16425c489813070364b1389434d0da62224053aae0b6cada267a3a5169a11c7c040db13aa9a12f451225f680898cb2bbd916748c21c4c098b21d5c8c4b022d22880acc490e115b0d)
(k 7 12 0x18c3e9a0fb783a3d550456328c280a5d1d174f4872e8d5be240e04f5c4f09a58ae1359026b2ba024d2273e4643a0411d72251e5508c442b91a8ac8221bd851e5b8716e4c6ac4aca5868ae1120423264907a23571bc4716d60c3be498512c74632e868498b0f91c387a230e8871185074121f0f6d0b)))))
(br 107
(k 6 10 0x225647e2247e021a2512d024a9255c25c9924443788d7d2a0db5e2dac10c3f7be954b0bf402491b6bc381d09c3424460e8f80f907138440f913a2df4270d856d0b)
(br 108
(k 6 9 0xa9d7125ad836590635508b49d2125b327180989748068f5c56d12265a07cbe1183424de5a2b2f8f)
(br 110
(k 7 13 0x906f89b896b4ad868ceb6815d126c4a889b4bc37e88987981136e8ce968d64a8961c1f72d0949b0fb96aa8438751225c623224473ea4d10d45b46ce34b0100388994044c09968230108cadb67415898c443ae07dcb42d1a61d540151012af5f539c2b3615c3b68d85f80b4a5cc8cf0a90c713903898121582a1ada62e30126f2d17e5615835c41b016d2f8f)
(k 7 13 0x7a1505ebe46118382d231f0f5c6620e5112d369784943a6989621d0a85e463e1e6039bc0fa68a88e2c31051496fc38b4776d1b890102d4382adb126213e22630be470e5a7283712da5ee38f06c169ac0d6d1b092749d6d1b46cbc1246c014b8702a1a1d6d3199)))))))
(br 69
(br 112
(br 99
(k 7 11 0x4605a841703ecff46c1fe87da5df912e33108e2f940fb05d0f0fb570f82887dc496cc4898b770f40fb13188463e0fb92c26a15b7102d1b0f41a930202246e349308222bd10038f917bb552c1fa95892df1fa868d8cac94a0307c4321e319e81a438448cac190f43c2ad61ac8c6b1d2d0fb00c0d2b5b9b)
(k 7 11 0x17a1e904c1589f48ca2c68a2da403065c66a06d649f4950aeea81f172ae847dbd2823b8422b07aec87a15351898618d186c7804e7d74b4171e95826c642e96060c9586ad88b4116942490d646158b397a477890b61))
(br 107
(br 124
(k 8 12 0x4a9fe9030e09cd9020087c193601b0c021e9626c96ae47887020e90d2e1f7c494a92c130748696bea0da542308c44861d4b3fd12481590044c2308c44c61d4b9b012de048a83e864090e1e0388c28c3070f91c1e986f2700c0232005263e46048da4b1f0121112c19a835310f808aea84a83ee1c2c8f4ec980721c39952c631a8322f8f06342a7be8ba1f0f4b1bcbf0201c62ba2310c5e3e23079a2c41c6f8953)
(br 154
(k 7 10 0xbc3306418312b8184d0b28cb6070e97be0bc3306089d71e1605c2c32972a20c6405e05347a16438ba81571881a487a0393204810f0c4f4778f11e6788a066c620358cba23570359)
(br 114
(k 7 11 0x7b59470e8f083d502a179d03e0c6e8c0a85e740f0bc1f5b68934a9b7ac07d0b06da4906c9b0547f577c3d26b7d072b46045ac1fd0f89be02078fc387da581b68e0fa41f603cfa41f69602a23e944a4ce90e6b6f90617cd02ed687531b81)
(k 7 11 0xdf29c48649b1884c0d645b07d8d55907d8bab606960c4379395c623fa1bd649336170306c9600f2c536528ac808689235a54958724c7807c3c6e0c0f878468426da01faa5351034a71e6a94c456407d96c04013583eda5907e55dc43c298cba23034b41))))
(br 109
(br 137
(k 0 0 0x0)
(br 127
(k 6 10 0x1ae20702bd574898c81a012324d3e00c387ddae0c9bc465a378740d090048db53c134fa0c070c88cb40704c640123d709c0e418c88d644437b881c37b8ba4b6323580c012b234b)
(br 177
(k 6 10 0x9f0de9b341d5fb348e920ff89809068f16976c407ff4403ed1ac5603e53348ef60204c7b29d123c9611d25ee8e748c4b12c44a31b42fa2197b11cfa6688918025bb14d)
(k 7 10 0x3440f8d63c02e91923cb6134548f19e2a02337e27dbc47192df4837c78b202321497c8f1f192029d2b230d4574424013fbb3c1300e882a2333cf7a40116c03a21685b433de90027b9e22346743d37f4836150f7a5a2025b4f17d9e07c549da3bf09a3e2b1a82a03a2118e2236fe98f2f0e36227108de295185d4fabe68da25a7a39caa3d52303))))
(br 113
(br 99
(br 100
(k 7 13 0x4c0b95844e5418bdd5ce50ac7fc3e03c233e268644a0d3e132488f25158346c26fc1f09422ae0f9e43d8f9442a6f55054d424bf098ca511f43d107fc11e066c0f1290a233e121143f2512dcd81a11134320ccf1461c1704a148f025d9b0bdcaa378885a11510a536973eae0607d0c0474c8f0a03fc22522e1d7b07ca21e207f91c5ee288450c96460ee3)
(k 8 14 0x499f0bd7cd72587a2247e6fc8e93360542e1207218f9660d07f8988309c786c944db077e2181c123e35a0c6d4091d266c36cf88e6d9b131b05f7e2b90dc62f145266c2f1f3a49a1be233636cfa889eb8510371a587d81f418f4b32bd70941a2b1b01a4089296222492ab8d7111280e8ffa4a5a781817b8881e0d6d0441ff67ae599b46c2408c3adab30444a93ae128742e364981d118ffa4a58394804a6c0c1d07f83b8f5ce30341f61d034b5b))
(k 7 11 0x181136ac8dea34b006b312d206c379368f5c03ecad352c4c1312c0d675404b7e36a38d823eb51a5c18e26b1a88425a68d4ac4fa44d068543506a45030d26d18388d44d0c0b87a85a9a12071f15c35748486b0b16857cb25036f8f07c5925b5c0ffd9450064ade006b22201c080e1281a5ae810cad64cb2518cba49a78a265434b030d5b))
(br 117
(br 103
(k 5 7 0xe508f442328423490da30354f34425c44f04a2d8757236f00d2515b88d70d215b)
(br 99
(k 6 11 0x3951210e6bd79b0fb022ed23718222dd103ee24b626038b60d0626fb11136944511443c41aab12e30b41a111484c6f28dfb546f472359)
(k 7 12 0x4b4e8360bb652c368d84df6d1a5b48234d718de1347fcdfd6408fcc48462dd19d0adaa2d074490b86a5ad8985b149586896ca67494132d3acd12903a52135b4b9313fda0f4d4235d15c4adfd205615a2e8b948dc60788340f1069a5923fe05e847e6244b6f9d1ab468904c625a10cae071103604432ba59289d3d06958090d215b59)))
(br 108
(k 6 12 0x1692d6c69164bc690b4128346e040d448f564befd1613fa25b2d1308c4b4d1e94808d144854b612058ac0ff47e253a37afe0cb4bf0f9ca5b29252f8f)
(k 7 12 0x3e211a2e2150948c040d2b0715b0d28cb67a4287c54c40c5b2b61a01eb2110b92b781fe21114045646344045424229348c1c02a12de358690fb2d2305a6d2f189e83e2302212258f879090f988a88125afbac4460e9ae31c7ae26d0d240a98b8cfec28a046c090c5475c3ee24040bc481c1b46dd312127281f6729b68c3e008ac498814eb86e1c4187d969ca896d2f8f0b)))))))
(br 112
(br 99
(k 8 13 0x714489672a25f46302e46850ab5db90830a258c5c6137c2a98ca0e474465d0e6161c4aaeab8462e3248b9641028328951630d00fb0994624f42191c3ec8c871455c2e1a228d61710c1aaea2218f8c95887431030e068f66d8c0aa790b02d61f5ac01c0b2a7e4d87dc38e96835a581a378c89e5e1d0de32cb2a7e1682c31114d60a3a499787d80cf2ca85ee892f507d80595d12143d6f0bb8c0835828e85ee72c4979a289815911)
(k 7 11 0xdeed417124c27321c5b25f113365ca9f03890c61a2b8b6904cb2098c8479f255654238a7d2504710631731219921431068b9bc11068ac5ea8621882f6e424286adea605d146a0b9883d5700c6a9ede221c5160b11b68622e2bb78687a1705c34ae3c0b1040fb0b8b61))
(br 107
(br 154
(k 7 9 0x1f81f63f4b0024b83b310e9e418fc44198f25ca84b0f4450216193ac4d0cd182e5781034910e8f408bf832ce6d2c0c29c4864832b8a97f0207d2a329602b20fc043531c184903748b2d701813a415838f2d)
(br 124
(br 96
(k 6 11 0x43accd6688c402220bc441f7a431d1a313ec96010f31ffd306a318912c04430ae9802310dbf4c91e31a153c42858bc47342f02251898553)
(k 7 11 0x4089ce924492c84fa43161806540489b0c6d08b940c07db69442281013fd25402bf1b4964a88e9803aa5312a0332bea09b0c0e88cdf3a06378a70a0c8ef48c61d0747c8511cc833ca030e28c1ab79021a8a8489f4b0c31a161c8751112b217aebb541e6222275c364298c0d0aacc243ce0403e8864810f34b01035666b014855984b3cd72492d74446f08dad0a1d87039b))
(br 179
(k 6 8 0x10e6d0b310d5115905946512142ede9606138562c368db5c950a83ed2c4b24c6e045fea8224b0f30bf46a53895901)
(k 7 12 0x360488c2b3ad56d0d6871b8111c0ba1545641742a591e3590b0e9605dad0f0216a65084c1f78310e09b59240f5c68b549b218d6240c7717f4ac93ad5276042cd54083207d97eb84dc4819dc7e0c83cc07ddfb7ca7125e018d1bf29c4c0ac808d1010d16aac83ec04646f0bb3cba2fd01466c67442f75feaac83ec040c7282fd7d251ea88b6b0fb03ec7ea3950b4b11))))
(br 103
(br 154
(k 7 11 0x860d1645a2a0652444c6248b859418c8fecc242d0242e7e068f42bac83b0e2a526210629df87005076601bbfd16a80a0d64bc618720f51f0368c8c7a0249e0b67d5c8c2d716f01b462cd3c1f576f1903)
(br 159
(k 6 13 0x7dc38190cbc5453a0993a1316d187ce48a460f8788352f28c0c13f2989e82e0c85d149f0b8668c0d84b643685e24c41903510d)
(br 179
(k 6 11 0x32389b20261ab9784210881654990236037e0328a020d90ec84842c3391b42e2900b1505a1693518909016121714b1988e2230925916cfd187145379442da31903)
(br 189
(k 5 6 0x1345ce326b18434d1f0529ae3062162999850d4410592eb32d096f)
(k 8 14 0x18fa486319c80212008382301024aede061e98886090321207018b40416b19c8c4155992a494b08c2e15590750a152db72106a0f808c8851924c0246498ca32920ee33a40283499861f0b4d15901572173c850048c1cbc76a28c6239d1a8630f8cb8c46020f55c410f46a02328f52d3dbc0c1edb401599f0425e22a0581521a28d5044f50a8323ecf90110c7d84d430b9d28b108af78210f50eb28015916c98485a29019c60acc9461f890b3111)))))
(br 109
(br 94
(k 6 10 0x1fb88ed71175dba20fa2c36c4b440d357c40f9872a388aca516d3ca1344c68b8b4b8cd1030105632232684dc6758da1f6073a1bc3fe5249924476beb08f3ed159e9)
(br 175
(k 6 10 0x600d169bca22c245ee30435908d25340f544c8aca66a29b7f489e354425a0a06c15d2d10a8482d09926fdd2d14308da20603fd3246158c822534d0701)
(br 148
(k 7 13 0xa81408c381474010181c71a9834d47b0a005d25e691da4d0b49b927b228087b7d9d0703a1723be88a220646345ca3d11464043d9148ca33d9d11c7a11c4c5d3438805a434ace90e3a26f0a864047c71854d41589f7d1f2291854044503d68c2b3a458042a9a134e301c905fa8b9d38c051427150d09)
(k 8 12 0x836b24a4c9524c3849419ffa1c7dcb335eb8009fa0eccb343a4929ca054d4dfd20640f0e154f80892872faa7ce903ec060c7dcb441d98eb2f9500d2409a0c257593cfeecc1317a15d72a1fa84650e82a1226d609a269f0314a4eb82f74cc83f950bc3ed3e0204c1841a6c3ec9da30b4fa489da37589969ca7180f5417c29ac9202055746a6fe9194122f5b9422f6712b7f8021befca699e91f75911))))
(br 113
(br 99
(br 100
(k 7 13 0xf643428540a09456377e146f4ed1fd10902b08f788414252cc2e562173c0a237e0aef43fa25e046142d2cc949f1109044111f904514a20a1689440cda7c442e8888f02dfa68aa8de08a897b8812166c4ba217d81f6fd9b0f34b5709422128447e44b08a29bed5510ac4a111f43031ec9ad307f81e68a10b026d2f70450caa3f268b947c219588622a20ee3)
(br 94
(k 5 7 0x1c60302f74903291b4d6e33f01e69d2fe0d3e06e30fb)
(br 82
(k 7 10 0x2544a2d10e1621a1c94834d87dcb43ec5203456359fa396601c3928094fb1f96aa857358fcb54416b760c1f02654fc52da0f812430248616fa21c2e924a07d0c2fc7e4bdc862e567182b968ac26fc29030d81)
(k 7 11 0xbe0c4dc0a48030fbd5254923785e3f112d12a7eda2564c0d128125a2b49819d166223d00a4f112b0ac1c1221c444a061282549098bc442d35a783a2f0b4d612da0bc445aa21f62cc0c12818f4952b0579b4a88accb4bc0266cb5243d10c2e566b1381d7))))
(k 8 15 0x132b01f2b047574b0444a86be2b213622262389564450269b2b5126e8c112b8fa5ea8181b2c92c3ebe214736962c856271206057ae26378274696e2d206f7d06c9b882f0fca8e0d26563782c1e874df36834992616221363f26f592512c4b4537868599b0815925cd95d14ac0c2ec1806b2433a16836ce96b5c251088e5637060d494421b4a23657320d5114a95eb898520ae4c0b084568e2583eb0845613a34be9))
(br 117
(br 99
(k 7 10 0x395a2e3448a408eba04da26a58b43ec0466f119d6d21cda3626b452cfcbf1bcc3cc23ed01c1e64f91f2b8c2308cb4070cb0e5d237188897446e89554e56e8889b7b2a89a87020450c08a187888c7c12ab9b457194122622356f204360def8de0d53518959)
(k 8 12 0x4c4b03545643568d2c17129aa96b29a04da34b130ed113552e6d65a4936b9641583535da1fb7d27b29621cfc875949eac584b16c98379252c17249be2494892d10acf48464d1340f10ad345e24128ac8dc624efd361b42e562712213440d15918853d5ec38c421ac4ac88816898138d2f2406c481e60718c3b129ae312659ed09457a2099643f312468a059c6a60592c34132c9023f6690aeb23f4b0344a1135896f9d))
(br 101
(k 7 11 0x89784c83092d028808d848c41c4052c074ca96022212a9b1b012d08c11172b691c4420a25baa9d094da36025e7e013d3aa07dd245a16a26042b05425b6744381c01391312415873698a589a439b4bc28a061cda62169ac0d6d091b0b)
(k 8 13 0x1121622444561b051891597e0f300a1e20f854c62444bd644d4b0bf5907da0744062225eb2024ff53e37125a06daa9ae5102364b711c603a6c09c625a687d8798819d1247f63781f875521e04a21f6371216254bc620ac46118342a133ada057441e60883a0a84b6ce9690e250c70e1f72d1ad0e2521c3ee5aaa510550e0ab591c2e4303425b46c16897443ee34b8c892f1106d4408e086c8edab21342a62e34b3f01))))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0002100008000000000000000000000000000, 0x101206001020000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0002100400000000000000000000000000000, 0x101206001020008000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x100c0002100000000000000000000000000000000, 0x101206001020408000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0002100000100000000000000000000000000, 0x111206001020408000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0002100000002000000000000000000000000, 0x111206001020408100000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, false), (125, false), (156, false), (164, false), (151, true), (111, false), (118, false), (160, false), (104, false), (97, false), (181, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x20000000c0002100000000000000000000000000000000, 0x111206001020408102000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1.result

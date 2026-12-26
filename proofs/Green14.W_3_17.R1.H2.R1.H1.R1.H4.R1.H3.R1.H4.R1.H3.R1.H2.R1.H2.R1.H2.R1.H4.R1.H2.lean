import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 6 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 28366 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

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
def choices : Nat := 0x419cf040e0a4561f0a06610947abcc31027d89600f8303dc62957b3a43cef768bcf0ee78344948375a61c6287d171a6fe380986e35728e45ae17e1e9bc2a1011476df42b6db8f4248fc8630113c8d82e1a09034416eba1d8cd1e9ad22d7731351eea3493c585363a657ed56cb0cc23c1932ca0482b9d8889d6939134a0438f870b16013074e023318e64757990ba5567939b04b3f2f4b0c56a0d880ca60a8d485b712a992b651320caa65a95972544f341b46721338e2be662ddacab2fa4d5ca73726d7051379e4b4bb3a1b54a68569d4c666622c8eea12f25cfab03fae8f6595a18902524faa566c2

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
theorem closed0 : ClosedState (140 - 7) 279 (0x1040001100000000000000000000000000000000, 0x40241c04a080000000000000000000000000000000) :=
  (br 160
(br 121
(br 159
(k 7 11 0x4e6306d55246f1bd5c6f552f0c67f32a8688d0da70debf6552f0d4cde46fb166562a8f8093d43367dfcc1ce280139873367cac352c478681ba1550c289872b33d6c9437254a4296fb0a4639b8447c94bd2e84481373b06b57ad4a8df218d2e37742bbfb1c4a720f8669fb3010d19)
(br 167
(k 6 9 0x1583b0ff78a48c23435e4d300a566e2ce343404bc014344c052b2d07c6397c7c542fb3b0018b3b4f50de3e195a43e1c84e3403520de4eaa9519baa6f9f2b0d61)
(k 7 11 0x30959485f737108b2190f91f0b41ad4b08684f95cac37068c979de0a095640a66463bc520f8a664e417d95b086a5e1849f25612805113086d682f0d9f0365c4d54199a8661b819b3668d434bce4334f84b5a3b09712612b556f905215b08c71f14cc9c84a1abc9780d2d094bcfc0b168abde13a3f12612b6f9a7)))
(br 109
(br 131
(br 175
(k 6 8 0x3584f54727c34ac2101afe82de1439e42b259113ed691056c4892b4963c06c7bcaa82a3357f4e701dbb8e3e4a31d5d0263a1c5725030d19)
(k 7 11 0x32d6094cc5fba17f47e76a1f30819de77a3d43d42bdb12fdf2208b6e7d541e554bc4baa81a3c8facdc8551500972c25092ea3038fa7f8cf384a0c3a6030d2f0ce44129981b72b2035846398f73c22f054947c6415cfab4899755390569e0c964fc2f48864e4b9e704f2d5fd04b2e326e8c37256060955c3ca5c88383f9f568f2212b2245725975587))
(br 123
(br 187
(k 6 10 0x12cb2550545f701050aafea03f480227abcd48880255125646f80828d63447e64643435ab964aa21c34643e42f0cae80a2c8640105e1064947b03c38181547dd414f22517dc25871921)
(k 8 12 0x6419e76b1e44b0e4f8ae5e6f8cb785e1e4bedfdcde6015fdcde6015fdc056f34f92b0142f6f3ad1e40723bfb912de72e0c879112f084167d5405439ce3dc3e78f6051ef9d0e5a1ec4f587cf16bc90e3f0385e87cf01abee1f2ddf08405e103e2025f3e0610f5a1a06435640f86bc8bee154147c2b55cc6de032a9f98de9fe3c954360305e121b0e020fcc04ca30bd80a6556f389f471ed85bc1b11c84090d871549))
(k 8 15 0x17dd0e1206b0861002aa1256922e79c060241ade560e01ba65606c08af4f5015a75fd0057dc2417b8131aae46a588709010d0300c0911b521ac20283f0510cf90f72569210e7e064395c359c8cc08d6872b072d39d4e168d60f0214f325e07dd041168f81047dcbc42a16664dc7c524bae1482a790dc047d7c172820666d7353323edf62445e555fd4f5082c25497f4b42cda8a9591f990d3923)))
(br 118
(br 131
(k 7 10 0xaa07372b2e5cc2b1ce84e42fda84fc473901ae610a3846afe8683203214b9fc3ed8b9250a8a3db38cad1c0562a7fa8f01ed9f88119a4c34190373a70fc030b36d542f198150ba79f0cc030b3901a3e4b055a43b1fcd079c7f3034ae1ce3a7b961)
(k 7 11 0x610be9c0bee82a16f5395952354540d852439c082703610701225868180306b0a48878104a06c20e5a0969c250701a069baa86e9f5cd381a92c213e960f10d019370dc727a8558f0c93247948fb8cc945d1cdde2999034b95d61153923))
(k 7 11 0x1682b2d00676090b611842b810d82c1c070242c0c206b2810d01456125a7e14b7c30d4a879c029c81ac2b20ecde048c0f83ebe02285bc1f2d4be8f024a129023ae8584b50501090c2b205fa2f5080828481ca08af9d5488f69842b0e4928342de0947c6f82808562d4b810d13))))
(br 118
(br 119
(k 8 11 0x15bbc290de24911b8a8b2148ddfc27328a86cc81a1505562339bc4894bc07cb18294b139060f10f58d64344b4f50830d03e54ed4551543e4724e27c8aac65f27a8d14b0d65152e41f5111e1f206b2d392c7b84a228e454550a81527a87a89ea72128724515b90f9a903ea2fb28a8a24a6e19855b615a484e1595282cb721ac21136f060e59512962aa9c329b872661ab2144dcdd2a9c6275167256f5)
(k 7 10 0x549ebba17aa855ef355458430f7849dd2b4513e616502b3e5e2c895bd4910be7d1447b87c80d9f0342322ca6f551096272c8685e2a927e0154fb9f1f527a90e65b901a6a549bd41a1281a8b08a92ff1e80641854b970d3b3c08590361452641af4a046acf8e67ea574e359642a8a448944b6b035654429c554c0d5915d166fb25033f2d))
(k 8 12 0x6f014b1de2627f80413104268b622287cb08ca0f91547dc8a562a0921b3ee09f652a8086938123b07e9231882028a009bd44c3754359bd4369c29ef5127619c9c67a7150553f3025975461144aa0935270108a560d4bf58446007544e261a3eb20cc06c985a127f4e1f83f91330bf41f6fb0131f1eecea24a448940d2281a26221284a3e07e6ba61a3b2d13e00a49584a0a3a6564f89c3404fc1674d42022513095f7)))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 7) 279 (0x40001100010000000000000000000000000000, 0x1004040000000000000000000000000000000000) :=
  (br 148
(br 126
(br 154
(k 8 12 0xab2f16ee2920253cab7686d0f72440414551406622722ac900d22e5491daa715649080537808036e1c4842ac4785c6613313e9101051545130ab428a819241847e924b92018060171006025707e3c2787cfd46b05ea1f5092f809aba928380610ad20e5720adac2014047c55146c1b1456c0700ab63d07c6c05242d86e6c1dadc78bd00adba9786f3316c14309981f980ad8281827c28d94e61185442b8529c0f961055b2f154d)
(br 159
(br 194
(br 162
(k 4 6 0xda0180a6ae636872129e360f3)
(br 178
(k 6 10 0x1e86c3d1686c1f3ff05b694f0f84634fd42d1e8be3b13c3e12379e0069ab74e04f6913e4d7c4ca7848d76903ad605991f1b35)
(k 8 11 0x19a8a773168d4351b1f05efe17c483f70307980a363ef22283cc1cc363f3606e20a6e61c8b60fb2736a7b49221fb8189e363e3203a5ea77f0ae5f121686c7c5f06c7aaa48b3d4e9a1e0f8660564b3d4ea632760363a5ea70741458a4939366501f607dcd81cc8073e0e83b36656b37d421d4980fb03c5277107c35019b43902ccc7f9da390d4167ceb3a8038b3a43ecdebc5271909)))
(br 178
(k 7 10 0x6cc78640dc7b38be9317e948b3b53124421373d4e5600cfd59e2209926366aae0c81a8db3939026b8487309409fa8796e8d9aba81f3191027ea1ac6cd5d54c2f8a64d67ea2f46cd44910b187a1b04973278d9abcabb48ea06cd4bd4cf0991fb6b8d9ab186a679665f351b791f)
(k 7 12 0xc60f06aae0069e36d2f20bd6bb29d6d76893b05a43e322383e242431c587c8b0f84fe569190932f7891845716155fc7c3a85e1d657f06e25a5e4ec338eb1a33a98e11fecc8367eae1e0d2ea0143ad2ca028755c028e672aebff66236c465697f7977)))
(br 169
(br 94
(k 7 12 0x1d6d77904c646be98780cd987ed8c8b0bf38a631ec3c4cb4f887bd9bc8bf03cc3dc3d43887eb581fa33ae265af563bc3c4db454079ba804c7484131aa48783a5a1383cdc58cf24a2fc9a1d493bc5a1b45075e44922934263234b4cbe5f84c25c40d46c749a0f32501)
(br 84
(k 8 14 0xd9653f107ec8ea6320268e5f7108e0db297c75e624eb34cbc57a09a5fa3f0e888bc1f76638eb81ee67091509c473dba87163338ea459da3a986a2497a91c4963075e55c940246aea4a152cc4af2ee5f97f3a6d2fcbdc1a9cc975c558d4268e07a9b6940ca6b98060f30db0af875a98c9e40def9bcdb5283f6445ba7253b02226b98fd85626b9e58c22b1ce7d32095d4aed6668749fac73d70901)
(k 8 11 0x67409ed801124744e8ce50ec0e9803261255c1d0109000a78e98f207980cebb8079bb8ae4ba604ba71b2766112f3760984a1553eb09467d32dc580f507edd95316448974c04ec5e84a8eae07c8e6060f3374ee1d1155c0f30ec3e98084958ee339e4048a8946477b18b06315b319c4d190d61e67134662ced4c03b12f276368261d3b048a81d2125026031d7757022e76259a031d7704c9a45a259a8a668ce798b1d3b02b09b380c749a054ac1b6145090111)))
(br 109
(k 7 11 0x851241290927244c04a8fa45604a782b2f10924b43891e34b388ed64a4203ddd244c40e789226363a1dc4b9212b946d84442aae51f8e8d83ec0c1dc0c25491307d8c903f45a07e8db8978092f2e5dd9c41013a60fd6b2e4b46b1b1d22b093d491d01)
(k 7 13 0x30a6ad815c1389fb8220fb35c3c07e79766f22ad7ee6078bfbc13096d3040fb38878809428d8bc1e0fb23dc57e75c54bf0bd471633c8d92873ae46d24648d8fdc4d253306c154669eec50ac7cc781f6320746c1f6339b71011f)))))
(br 86
(br 154
(br 166
(k 8 12 0x8f33590831e2a0ab012b63c6c0c1c8f0a88c8f23eb409d8dba4f2806019957413b100e3ca70585c130b882130b8f1514e26394563c1185ccca7135db721096662552c4c2a025741c99a9c136f06c0c04910660b9101159b0069fc5036629981cd833515904c3932964cd2c0280605334f97e9de13d10cd443d0bc6cdb0b41158f0661f20166e4462b78d80b9f05496831e0ce7c93955db745)
(br 186
(k 8 11 0x44db99c998735b0572817da4ddc5f413f1445123e52ac0a5383941ab02cd80dc6cd9f81bf6a42356b6a29a5e0140b0d9997e80102c06726605828161b2f4100266036919b4f808284f1fcd89f3e5e7a07a1ea0899b28b63d2f514502c511703e233510289805130b94e098284bd802ae5146c7500905570f7082130553c7859de7317390410b3f1de175633cbec0b41232f21)
(k 7 12 0xfe142dca5e0d9bc7ac9010ae9f8d3780e4f979e8593f8874d5d2f01c96534bccc062289c78134565514b0234fc6dbca23d070061351e50850b01c722e823bc5e4c06e3ece4a507132179)))
(br 104
(br 162
(k 8 12 0x3028979c6c40d643882802ce57424e2062a1f81e71259388084233084f2261d08454029e4023a4281c458a9e4742d9d940e81824f2178a206b22c81d0300a1ee42122aae42abc2100c7624d1054be4243d00c7a51c972acba8e210b941e62a0fc6c850848571030b4110a210b672fcab1920604909f85c98c93f00dc4c9518fcc955224122eb885908992a0b578260b0ea5f27e1232b881b1d42c0c7521891d0f)
(br 186
(br 82
(k 6 9 0x1b390be7b41b1d0379e198b69a82458be4a6545fb996c0ebd84c6c0c930750f2103d9c742c05f302365b99148265091a085fbb4591e752f93f05)
(k 7 12 0x41ab2ac3b9e178964fcbf08d14a532966ac6708c1f44a282846450e81d5f0b210f0ff295ce0501614857f35c054281e42be3e214bc01c280605210f8921566643f1da0513114a2459171243565da2c8b891d3b11036ce058b91e414fc6e1459336104205922368b36650040a2142c3a071e0168a019b0368a21082161d038f5f71))
(br 98
(k 6 10 0x840675411482c8d9fc988510ae8497f011d045593d4b08c7e01e7f210b1250a363af2002665f61fd74076307c12023a166ec591ff03f75591fd4103f591ff2919)
(k 8 12 0x923a1e19005bf878e83fe1fd191f11e9ee0c8160603ec0cffd2736e200c1c09a39088a9603cd44851d1741ff75210f0161b4510936058781b8c4801c291475210f0848f037107a0be6c51229cbe4fc4497f1d0f2ec0e89e88c9a268978a4dc40424288137f21013113d224fe363af2016260162756fe42093521110899e95e010f437121e892071b05bf8e878bbaf2c804137680713ab01b07011d7f193b))))
(br 94
(br 186
(k 8 13 0x1783ec1b4517e367781f7ae77afd588a0f30d8844c14042334173518b85f4151d58175fd183b9e2785c3a82360d8983fe03edccbf4ab2f03ec5e4d85f31ee3ae07d8e2ff21171ee38a07d80f39b318271ee3be3897aff78181d3999882730768c840f3883a052fe505e4220b8882a31d1b231cc42818ca2747a2b883933c3d34412300fedef1303d4b5642304a320909c86601e0808109f995e7ec85750f0848f03711d0b)
(k 7 12 0x3fed101e68bc8ed18631e41c96360b01c962e0447fc0e97a8f2eba246821a02d3417e818bafc06f244c05f2492074105c9a66e632015cc1311e485e330bc920639cbc320e0368c146cc1339022fd28c858e801a097cb441322aa4360f303fb360623d3dc419b3ff49877a340e7c0fdd3c2f91ff8fcb3c0d0413bfc55f7101))
(br 84
(br 162
(k 7 10 0x728843a32545641d150f43a02084012f657119c3a0799123a020047454079b2b8828075fd941d5779074e2021821d7f79750710a8205614cc558a9082bb785e2a7e21388184203b2b387365294840111202ae75031d0b)
(k 8 11 0x1c42f058142888fcb8a0ef201b152c0e83b04324b30624019a6039f5fe2b8819410193330475ccbc4db105cdd4105cc759ecc040280d84fe0292e240180b884f6d97836c200b881f619a158427710b2240180b882eb83a0b016e601992ac7e1f8581b69ed9cb4a465e0fb13ec5fa0bdca40a1395cca96a20bec524605e507ed0446cc545f875e432308bc56689150b61b13cf5e4010bc5fc641c0559c03791d026f215210440e61190b3b))
(br 174
(k 7 10 0xd82d342e3f81ede08939f8d30b19c44f413208c820a367d2a164a88a0fb5111151c43d0dc48e20f516242f0f4368a2a4624dfc2281f6073ee21c4a48a03dc40e240be1422c7b8cf8e32a2a16be1e851170529a2f229e82e1b3f113243f1b02099a2888fe0e7a4608a1f26699484559410b0d)
(br 64
(br 129
(k 7 12 0xa5c419c7467210f085e407193b042613894a341988d982445018ef11213b150062a6514a3a08404b7f8eae81842328eb387bb814b88481d790843cec10875e41d1640c210eb387bbd88210843de24f200f209fc29784487f8243c845415013390e8a908ba59075e421089398f91d15037757)
(k 8 11 0x1de2a28eac0f0c899d829150904ddc338a4f2193b07e1e79770f441730106701090632f72905ee52f2008c9d8031719c6c26ee220e03806213c879c414b8848297105223660cc0a3212048b3217957150062a6513a1f997cd19920e909f878f25904226670e87d88065d0031da3084211d3f0f075e42f36d46422aaeee19205770a9f89e67199e8090f00ddc74b313c24641780a339b770487a1b5f710123))
(br 54
(k 8 10 0x3b94a2a1f80d987e1213ddc1dcfc6c793d0d13cb63d010714f2bbb83d570d2cc3f093880888381e875e43461144e21d4f1c40359db77079410d07eb2ee034c2db4136cfc555c0db884f1b29593b67e10434cf115927e9e7a024606810d584fbc71db00c3a1640dc585dc2f119de8a178b209030354a0e49b6d4aef453f18445a5184247417d1695b61bc1f61d036171010b)
(k 8 13 0x92c61e77225e431879e43f3cbb8890f035e479770bff0aa5048a828886103009390317bb865c28a85efe061148485e217f18515074feeeba4280c08c290b18780e1dcfd5652899082f3f0e80d112185790b16c7a07d87e120b81e773f1e8048d978e812323bb88388813229e80600c3cee0e453f0cabe66f5283f3081848e80fb0322b88581fa783a648cc64e2cabe60768c5c4c9fd28cba309f76be1f874be4518e84fa373d1092301))))))))
(br 121
(br 98
(br 176
(k 8 13 0x20b448c608291117af0cc6a4fd107022461a82842330b0171d27e79041c9ac3c67433279d89fa20f1a059d9450b2edb20e46b6424c901514662783e88a6090cd6423024746a5ef3a02038a776298fe59298fe8a7773a01d043f23b0cc0e9fa21ce8a950281fa0e0391a080e9e37894d78be2134140f3e6b1ec8c24c403f654c07d847656429a087e4331aec8b2534fd104503a9a7851208380e45112904e0389a4511650f104e9e665c733af4b)
(br 66
(k 7 10 0x8e341d229883127882468a046829ecf0011d22a09fc69783ec228742c108b89e3a6a0af41453f1151e74e4a798968274b0624a4b11404bc2bb0c624a4214c3c31c6804946f14c021e3b79d0e963746c2376a692bf81e250052c9d240112c62c37f7907)
(br 56
(k 8 13 0xe97808123ff29a4df40e978022352402ae19986312f10c7839296ef24e821d5d6e0e922c55d6e8f2f8d4b0c53a24849a4d8db86b24c9ab8450fc74bc920224a9c68781e1898202c32f0a6aefa214bc29a7a2a5ae8c1012c847c68041c47839083a5e4a07f26178b2936224a9c681a8ea480822858fe4c4953310f09ea61bc4d6b570099becd8490f3c81aa4879f54c7d0d47d336b27846129e41d255c1a8660e92020082b08a7a281b07494b27)
(k 7 11 0x6b57004968a4eb444eabda34675a35048c8d0092cad240fd24faa631894f27d5702507491248afa02428af4f450360e92963fa4e75987b26c803662ccb25f1b2600b0c754795e34228596e98d9090ac4215802465fa6118843145d11fb03ec5718b0c840596a280b0fd1150a56232f1fd15))))
(br 82
(br 104
(br 176
(k 5 8 0x74131cd3469098e88e543abe88f1d268a8280f9c7070c91d4ff1143a4d9f236641d2301)
(k 8 11 0x1743c230795ccb07f3fe1fcf9c9cdbe8fa2515c0212406c43c0f3eae83a1159d645d124040e80b387842038059c943b32675f66eec124043cbd00928ea1aab8eaba758ea3309c881fca359b7d5f03f11cfe8286fd3ea287f8523a1080fa82abbeaf823394984542d48fc460a1d2f1151742eb7fac5f40f72e88a02098a445157d9b2bdda00828023aca1282f2f1010020545158f71))
(br 154
(k 6 9 0x9b7d04c8ae2228a813dd5f57c6f17b885e2bda0e51ab7cdbe80200dbb881321002568a2a0a1086afa00536eabe1525)
(br 194
(k 7 9 0x22858a31d230710ce78381d7719ca31dd123730371a6909c44396486669450ccee691d234f1c43201c937671cf04533dd888ce0bc75c74e34178e8fa32c3e4cb7d0545152b026921784ece19071720f0ac95245fb1597805198788fe4e9c9191d35)
(k 7 12 0x74f7703dcba0543c950bb2a05290a93be81d0e43b2a460704efa0a3202eecee0f09df422ac9dc45890d5f5c6c62c2f9284e08ad616ba12a5e89b713d8b884f5f39c0a2a08f9c1491ca8149df4d72e8e2fa0b8745d395f48e543abe828752563838cb48109dd743c10de928eb1709c4d15050d69a0aa28585222b94bc1e768b66b0515237d57))))
(br 90
(br 159
(k 8 12 0x6246b3c940da7808694f094f26203dd9e135248f218d2518c021e063267e68f30edde6edfc304bc0418821c30f7bb2522c2f10fd6ecc43c30c941e01bbcf0338883f4046314c043c013392ddc6cd803f6358c021e07e884941b0a485e407ec6a24a607e80b3938110ac656788f584c88a78a50ff0b87ec6a98739f8bc94c8d250a49ec6d2394cb5e55875fc8d253113227b189c44336786f630bc673e278d0fd0119)
(br 154
(k 6 9 0x178792d0faae5e3e8665f377613cbc312796af85a1daa99938c4414040296908550833fda4f452f15)
(br 129
(k 7 10 0x3e99d1403d145f5262098742f234621e8a1ea19d343a01fe621e2d21057322d45e90741ea0e9883a0f504c3a62074ac1d31679b0041ea00b39383a228083d4ce0424b7a2a6ac791d8b31150557390a68aa0e4579d1400998ca691d34aa631211d19110bc0f131985e0f738ce7de30c402131f40267773603d44c6600b3938ae07ab489a17a28097a622a268662f45190fd)
(k 7 12 0x1d21493621e0bde4210f09b22e57d5f7f01d0da48843c4a13645f66c5ea684242978e8a88b35a686b52a2c44746416f49321fa4cad91a00454ed548746665a4005f44a04c528a4d0bc4743e6c24f29149a528e8c85e10a682f1a9452950a3a2a6203c672739c64a9768aa28213e8a865340f0099c6b00894f200b3938d60122cc44598b38a8ca128beaa74acd191d1105))))
(br 102
(k 7 12 0x11610988785d454b06242f222f2c1fb043324c88deb49a611ab8c42f07d9c5a75c11ab92c93315f1502f07908a8d23271042ae4b084c57c945f2bc5e0fb5705759888282213c53995f0f163cae2460c89a450ff07d8e79613ac4aeb3110b8b00fb57151380b3907d8c84ee2d20a95e320a9c75c1fc9933024f5f310543207d9384e5f0f4b7d)
(k 7 10 0x235f1520fd088082308998d5f4004cdc45d0066ce2fb873a00125b38ad9896258a8231aa489e8a02be1049e46119149a16729abe8870848acab77108a5e2b87a665844e24f13b822978a83f6b771c300265845f45401c3f4a5110119b30d30ffa50047145186ba012f4f5f69)))))
(br 111
(br 82
(br 129
(k 8 13 0x1891862370a02a1ea38854c614bc8f182771dd509c27c91cc4638938e808773ecd8eeba150fa019b0563dc4c40c18c480a02028e44efa004148527c1431009cbe8a8c38f05e56020a8031d011f43cc5c514730ae5dbb2f9865395a72ae2a271862a718f3fb1cc5796116bc4a70ecc82b16588faae4e3e8ae1e6185a0f5715850f51fc575d0e5f45f250075a0187b89ae03c740bd206b5c2f87de9f55c54c4843100873691cc04625e21329d9b31bb67)
(br 109
(k 7 13 0x92231080a01084820549428c15d0c89c0c07939c44119071b00c921904e414909c0f24138384b86422e10842ae0c81ea3109d9c5b928c908387715c624a188a908711392a482ace0c4949f118a8c8283f2108148c0f209dc6c0c1b08c41028d8c81b4104fa61b055ca48565e37cf6051b1d20a4606023a17871b1188bf60301050f3)
(k 7 11 0x458e91986458bf4ee460329e46239261afc1d0063a42c90412f518e8291b98451087a9cc621105e13908e8380c82882112f02aae31211d23619683a6903227111dda41c1d105b21a0322392874f230fa2f11f6ee6c1cbeae89ee2228ae180a4984a7d5f0aab976710c80a2bae02f41e310426339200d047413050ff15c02388570c03b9e831606129c432150587311b)))
(br 98
(br 66
(k 8 11 0xe36074ee2163504930960e9941c31bed01fe99038d840808e96918028e9683a4f2645ff262155c1d790b61c228320792408e87fa08d98862010c4025a215040f99308620bd040474213b932e942a0838d80703007cca0e489941074930c845d7e6a1840dc9c6cf8620e80bb8968d3a49993310f3a46a408e863265a0183a07229fd83a850f508a749e41c043cba41c8a96322980e4c8192806450ba1e7985af31410b)
(br 176
(k 6 9 0x25bf896b21885fea51a80b331abf83c6354c07118821611f580ba082e0e22230820e16960881d0b4131af)
(br 56
(k 7 11 0x2f3c82118d25817fa0c6988160f30460b1a80eb83a0bfe3504211871e012f353fb11a6a234d49d240bfc6db64603ccbfdb66a9fa63fd8041b05a58ff7861a836353fb01e732021aa486a9f1a0584b5d234546c1ac681bc9235fec43c0b11a4a0bfe343c6e6cc64c00882355957c68b74da48070c3b46c0baf4103c740ff35319d)
(k 7 11 0xde181b030f332164b61c681d3505fedb4f2302f0f58d0bd303d4198ff8fbb20206c451a633a13c8c0e87a85d780b933c849353ea984cd9abc358d93570798d930106c032285a593802bd18603b202c3d40d82e64c49e1980c681ea618f98754795cbc4b2d8d13c4451fcbe34041aa3cfec179aa78358d011fbd315))))
(k 8 13 0x2dcc108587a93d7c0d62c270ca5be8c923058d4044dbe9c70e741ace8018d0022a5eeee13802e3ae001c29176c2c222b660a92c0799a88103228580af83b978848a1787a65f93c40b00f30165717702a178605e110b15016bf0119b300bd307ad2a8c9ebed21a8f218878580fd88b4817962b8c45169d70d4410c43c2d7c54572584267150c44f16bb48c86918ebb882305ab92c0b315f2506607e48181913e4a589abf050cb850e51504452b0bf16310f0b7d29)))
(br 101
(br 82
(br 166
(br 194
(k 7 10 0x72e42d0d8c82b232f1d00fb2b350f32543305cf92a7b0f12fc5e25f82f65dc2b47d5741fb95aff1464254f65e2150f12e53e2aae4ad7f8a4e5f83a074128c15550595c785fe2cc97e417b01d7e03afdee8c660eed6991d0b9b03)
(k 7 12 0x1d950323a0a124d61ee190701e275d0c82b1e060492b1d950fdc3a0f13838fa0a09df42702876240ec43948c172a0e9ca460a226c4320e2c49c3206d20641c0f701d0501c797a8a49401de83dc547c230641c01e78b4190a9182a2e81858e9883603858392117c3))
(br 176
(k 8 11 0x2e818140e408ac63afab5c8c279ef8741f8beae8187d0f10531c1da42304d2315050540c5e97f1c1c7c268bfb4bf2fe7c46721369b422f25066671519c678e3a1c8743a8e9281f51f8aebe819226f037421d39128381d268a829880e2682972051d0742a819343599c10bfc5032fcd5253fc199897e6a06d04b60e2682cf810457760f8a3acac6a18b723f7eb692f12701c490741cbc4d0509ba22dc9005414d332301)
(br 186
(k 8 13 0x397532ca8ea063e878b48429511e420a067aa6b5f947818050140d82c5b66bf23f63ace3e0e82e8e9094e1f99cbe81b058eb3ca8de47d397e723b99c740c0199c747d4d05311dc4d088fdd1e132230bf78ad71eb82ba060142c2d11f7a0f70e5742c742e1acb6312fb088634a464214e05e5230460a0299a6beab84606c029bd5c2c7d41e6ee00fa858ebb82085a6828cc0f041b014b401828074e160bc8c17b7a9c2d359c040182866050460a5e9a0e42c391721c3)
(br 66
(k 7 13 0x890f2f43147017cbad7e47c620e8855d877a00c7c628eea4a135241e602e6c5f93e09dc0c01cbc92fe07980e0736173367f490f104236b05e080602c0e6ddc74045f9a8ee5d316182c1716c6246422b81fbae819888c5dc3517d)
(br 56
(k 7 11 0x4a3a11a484a4211beab84d6b0921e05e08b10f671d0100206670c67c3105c0b4d016b006c359128235761bea887d57094c47dc3211121e1892866bf014b42f0191899030b011d9b01d67b10b1030f311dcfaae1353fcd60cc178200c7d5dc740426bee1ae833bed884a1182df55c7d0189ace6085a0b671d0127)
(k 7 12 0x49010043c17cb4403afcb481d490175250249a93da5d417cb494be805ca81da445bed880b4d0174e051d016730c01b584902b243c3305bb8660bc11d0105c465130c620b6f7d051773eb48391fbbe98805e08160581bb8e808397dc35d05d5082da5f4159a82c5ca480ba7c11d01272f1))))))
(br 98
(br 176
(k 6 9 0xe01c8d7c2300e1635eb4e83a0da0933d66c8bec6a5efa20201f6352f7d95d816235f2cca61f91046b3233cbdd67b3a29601fd8ba0af8fe8411fd132820e96aff58414fb0fc8411fd99d11f)
(k 8 12 0x12c26cee1ecaf4012584387a2125afa6124608e80ba94f441fec99afa6016990f1f0092f447f49c057265eeae359252c4d05d44253cadc870c2b2fc16060b998166a3467ccd12f71d01bb08c7d668460b2508d4c3501eb01c23514b05c249091e181d16846259e45d07ac99d1498faf81f2103ec5e7d07d8642d7d500a3e4b61896be1ea019a211af86a0b2f757258bd6897c847c4dc36b34db206d341e7a266b0c331f5f0115))
(br 94
(br 154
(k 5 7 0x3a9092842f2be08cbc07b804bd3417211502a422482acab7e571)
(br 186
(br 66
(k 6 9 0x118c83a0fb074041e618c3ec0fb0103c10640266018058e83ec0d8c104740c1e602e2169340e8280eac2e168bed4a712321)
(k 7 12 0x1fb0624271bd0969a168eb3832196c67903ec040c0fb0740467040cde804cc01fa1d3fb658fdb18a54c9fd83d40f7cb01416337a07a80ad61965bc9081b0188c169a08cbc1e05968160d96808eb3d98fe228d33965ea0f700b32028fdf2ca408f94bc1f600cbf405a4e922e646594e980fb5172b48fd802e5f780bcb2900a01d300c0b97323fa4a8141d0798093617eafd8cd38f0371d7))
(br 178
(k 8 12 0x3457a0b74f5cdf059024c9a8ed989279479a203afc89202ea136cc9622da23a02ce3f65e829cb34eb93211a680e2e01d046c1d0385d98c88b630458e82c792ef447a4f4516020768cd22fc16c653aee20163afedf11c5a2e3785cffc8105a3b4a6f12c20b8818b8fc85300a0b1d816f703cc42fe0583cf7c03108bd3842074b41d472709692217f08e014d07dd4ac71d1900f6323d6e023ae32201c8ed20068e2e8299355f)
(k 7 12 0x2c3d823a0798ce9a15414490f0174f823a4e1a89569158e89a66267ad04644d0798bfc10300a16ae5243c6b0580ba727c11d0742699841ab0163a334d5f1156824deb9109b92490389a660586a823a366889a5fa264ffd040c64038745e49910745e491b0798b12fe3d3dcbfc52fc33419b03715f))))
(br 102
(k 7 11 0xc43c317914c62e203a584b19e2f2cbd1e417671fb691c4ae1c72cc42f07d9c5a75c11ab92c213898af8a9a635f2c540594e2c6207993ec5ee02ecc45a4648b25af46918ebb882305ab92c0b315f2509a96311122f138ce8afa71602c9c3213b8b48718b32ce2620c80b277169d7197160cb4d980b8b08d2c5f88d745e0b315f7d)
(br 110
(k 7 11 0x14641678826203cf3cd4008672b1abea7884f6616f3c16fac979e6abfa62f856679a80838bb838fa772b1ac58be1389a32fa962ece2ee67af98ce86a1901d7ee206b7a3201f65606050fdd7e6a5e20bc49c2f11938a78be81d3500f30165717717e3a004640c96106ac414d0e8283f75fa7817ab72a082e3a0e5f97f5e60845c3bd28107ee277d09c94178951355f69)
(k 6 10 0x46004742c134570c61b8eb82b660b89e458047407f2e79048c0a83a0206210b5fd3038e1f28748c33108b89a1d0b9d))))))
(br 91
(br 166
(br 82
(k 7 13 0x1aca80c1384b1e194707058294709df4142704244b59a80644b5858e87d8905b100f3470893cd4130bad8b616d2092193512856f425471f0054a908fbca2612a3b9e0280a3a26360a8158f2e908ba060166df42cc46f1bd6f26439bcb7933f91f56e0dc79c81523eb6f41ee7d05c31a60f50f32d8249141474b443a28f618c39aca3051d1b0363a2080a872b450b01)
(k 7 12 0x6b3a1140441bd23cc602d14047ec7f0c00d621e4e809a435009a5f51c09da5f4a4490081fb0422ba6c601124337a4a3e9e201635d30102f0c0ab19745b0580b480b4b02cc4a402b488bd303cda4d4628e05a422a0863c05152f505a1b074654d1c2463c4e2f5148f64b07a99280b02a281ea4201e6216062ac603ccd4452d1142c4502cd6051d1b011f5f))
(br 176
(br 82
(k 7 10 0x8e3f608e6b2a1a8198e0e11c3c415a4088981a4632c4feb0705414b4128183a0a363e108c9250d66a1b1d9516c250e8d8185b250707d41f5751286a348d8a829885c839681dc103a6223074d5246c1a98a064e1184c3fdda038d447820da1c22b91dc90b71d2d0629ab60c44c6c267156e3abf350501)
(br 98
(k 7 10 0x3505abe46168d41c5f02f446c85817a205aff5808360a5140e16965d8161b1ae88a60592af9880055f1531d2d5f07f4059ca37321a90429cc8e8829e5abfd601c8e03d684414f2d5f03a5a1b9d1ff0052d17d80b0e8da083a6b324fd11f)
(br 90
(k 7 12 0xb6566caecc92281fa0fd6160216cac5ea981d61e90b8b05b6106d1c1464b0858160199c9e135b076902d3203d42c1ceb7493cb4bd0b40e828dc5a38f800c4f243a3ea28d69f210b0360a2f83a39bd0b99013051b0379216c22d842e564898ce1d0740c130e828da38135b03afe250b0731)
(k 7 11 0x33468af47c941046a02d2474e805e5c583e8fd88b4948e51081444648881b1fd4703929920b3246c047ecc1859602d214c9509ab61b410108226170d92b4a380b4b02cc4a40b1681d054706a420e0c46d965e97b32cb0f084b4540b1929e16a4c8816060e914028ea481e2dc91b011f5f))))
(br 161
(br 186
(k 8 12 0x340b288147ec59948344f159835411fb1f06aae338fb0c1311e571d0b014051d1b31097b19c02e44096f4ecbd1f1b99026286f5046c24c40594836121182c363f967205b0ff0b3b0057d570902e230742c233fb6b0850ea9ef42c3d45fcb10a1603671f0be3e058685f458581b052ed7a1732761189a3617aaede27d2f858498878230d0460b0d57458bd3b0482e0f505cfec370c33b2c8c1287ab2f0c3d9971e671d0510a04accbe3a1eacb0b1f2d)
(br 196
(k 6 9 0x1204948477d530a42d9582cec14be84c58761d8b6be8e11df425a40cef206c163fa1ec6761a2c61e790d07ec52078071fd87b1d491fb0f17500e0f1fb67251f)
(br 66
(k 7 11 0x618c41ce180547174e4c5d4619680a8eaefa61986472ac3a0efef230c47a99d47cb48e2b83b1e068d5d41c29c78390385ab87b2bef8074f9168581aeeea3e611a2c350a42d16ae06e180d23b2dd47c1f42ce475071d51cc66c942903a0b2508e920f56583fe1ac63e07f2e8eca814063626434993b148fa5d090b310f)
(k 7 12 0x357d5702477160161e7607849882d3b06e18770f22c058498b0df40498b0ca618b0e2413575b805839d98605988491604cecc51c94090ac1676037320b3b02c24c43eee6c573bb0c3ee1868fa0060b310fbb095d))))
(br 151
(br 186
(k 7 9 0x1b099500b39a8360606e1431334358fa8480bb8628a00461313b14e0200e154e621203e1403a71f670b00d879881602060be166202ee40514308b4ec0d82c043285988480b0d80836112d1f6705)
(br 66
(k 6 10 0x354905c9aa48360b039b7718c3443fe1ac63e319fc3b81ae988ee03ce6c14208146c052d49010f01b05cd8184635ae4d41b07cb415249412a242e4b524049c255246dca0b7f79)
(k 7 12 0x22c048ec3cc40b0d45a92021920b325240f33fe828786a05d3e0808350580bb83b0167609310f22c0902cecc494048282623c901a925a0240c2c06ee6cc10621e1200c25dd746482c9382338240163fac67618c7f4347c00f24450ba7114142d172f66a92021e05a92264992f135051f0360a0d859d8d10fe8f86bc807f6cc7c0b0ecbb090501670d6b93506c1f2d05492527)))
(k 6 10 0x7989ab607b0ff37818980707c891f28035b11803b4ad8ce1381888b8fa4916c0c4f247d1f40302527244c1e66a39664231170dec454b2d)))))
(br 151
(br 66
(br 109
(br 194
(k 6 9 0x2d4906cb9015725a921697cc8051b08d27a44907a8c434d241e7465483ce951c028d807aaa46d05241e63e263597e0ab90991fe90b03)
(k 7 12 0xd2241e798b13c8e45948328d0d530e96b11d268c0f50951e940b11948066b4f5709e1206694bf4f4769112254704a19472e848a6250d310640f31c647f790d0ff7a0d1fcc727470920990bf89c01a3b8c7802b883c5a920e283d242c60389de413014b45e0286c1c031556f1ee2324a07f6425a01814bc2b8fcde473cd8c87823fa41ea42036371151f))
(br 129
(k 6 10 0xd54298908328b9e5a084361e484068203f49888be74281eb4a3f561186c039dce2460614a021e188d3a50171450e50791948191f0d08c8b52cc9890d18e910a76091b0361)
(br 117
(k 7 12 0x360d07a8424f0cf0d1b0843d49e3e0e0d879412f33c844f2e44922bd8fc804a957c51685cf2105e4922e3956666784c49ab22bda0ca83e0dd180a8d9d8358414c401518ba6980a78728da78f88541004a51fa10d23)
(k 7 11 0xab084129dc841c1911c84144c2e0c894010f3b882055c4132a0f8c43cee422485e191277665d2ab03c1207ca474618404f2a78c2728253da41c0517441014f069199e410320508202068f46230cf076b7283ca7d839c5053c7c459d90a3e1062f3c1143fd2fb3b05610853b04f281a739c47c010184a0a788fd6f1ac42be61d8769d478ba3311b))))
(br 81
(br 98
(k 7 10 0x5a230642c2508c232d190b4b304b44d4190b01eb0b41b2dc6600cc8b9a81e7900c92268cc654cb7268cc048c358040cf23454c642e348d7587fc7529e8816058d42e4a791fd344d30fdc685e2d02c3c023fa2a2bd67d64e8ff85a298d82f44647c1284d00c4217361f765e97a3e091506a09233453aaf0b1931)
(br 82
(k 6 10 0x7a8063fb11351526a110d40e05211309e0e089a932625a03392034f064063e6784cd4088989b9e6480d3cc46c1583d46242030b045462b01917bfa80c6d3c055c6f4011fb1f23)
(br 90
(k 7 10 0x6c064ccb4850662c6c1b033114611131326202b4b56225a0a1885e0884a633776094841b672705c5a0b89f1636320e0c43c0f56d8018866c3cc6ec013c84ace4e089140899e5a6242089840c5451987a41b109899a3c98c034a198c679078b11190b)
(k 7 12 0x2300accf48462c49d322c2e13892e26b7a0c85e2d088ab383271011f13a691fb274d21a5c53c51ddc69eda94a54702c46524588e2499c7ecd40d838448e3206c4ca49a93846030d444038ccd46c64040d9780b0f0666a1b01991694a3c8dface013511151fb3))))
(br 129
(k 7 11 0x52304e184ec3e2a0a3605a2a0a04d380915711c433b5656141548b54020a1e8a0547c19c274d1e5607c3c563b290685d0f129c4090f8a454c4840343c3b0480dd8eeba3380f0560809383b3bbd85f1310f014cd77011523c620480b8818078f8a81a8386ae23e4a668c3d2319899a18c1e2c44ec010d4c4d11f0d19)
(br 169
(k 8 13 0xb901bb8023189a03761e04836764a01ac622924043c169d835e40f8a62c12048a41243c4030175339323fa3e6a4a4e00234eb9a8f89d34a3bb889009a8b425c4116a6169887ced8c16f383edea50b4240904c7cd4941f348766ebffd18120d8fdb9340f878b24cc04643b07c8c1491ed8dda35f871088f84212266a01fb3269518f83e4ca8cc4ec6c04257321219c0256313b2d15)
(k 7 10 0x5a62230932a0304d46026a17803170648f24648cc64232f2d21495351185e048ec641c6c4433178372a004bc8c07b616892030025e5a6b720d9465a1688e1384899a80c094d44c1d87ea8c6ca32d0707c518f929dc2b09099a3310d2321)))))
(br 166
(k 8 11 0x1703ff9d2de3514abbd1571e115658c00e3cca8a023f63f860b8d234bea382305ec4d2fa525e88a020d41c947d3c4294d4a327b48c51c23046fa478b08c169631291562331057a41fb81a7815ab02ac6477a4709205a2c887b0704d248a3623807dd588e6cc407da587ee669e06023ebe06d3c0b2b02d8400e145b6f02a280e3ee18220bca109142c4c210083e065e8d21f4706c06020ec31705a1b452142c1f53c5c6a05e52309)
(br 154
(k 6 8 0x170d18c170d5f2501a5a11978395d751bcf611978f633059ccdbe81a2ac1d7c175d790241a11f287203415140687cbe142c06bd8e40d2d1715)
(br 159
(k 7 10 0x870f0ae1a4a1dc189d836ec3c18b3cec310d259b112630f2ade4310681f17099a92af80a8903e760d0f01fa760f86bc8df5082c7c0fd8f87881a7957252702eab03f43ec6761d58c626885cfe7487227173ff58a1eb0ff8fa9868313b0fa340fd585f3c170d03e2e0b352519)
(k 8 11 0xeea250c28b87b1316d569a6204f9406d7cc73c1303c8e2e6a07c5c344d07d856334447c5c540c2da693e2626f682383d6d3524141887eac4503e14abe31341fabe7a903f44504d5623c63c8548a4de7ed11411b1662775617c3c0a7ac62aefa2b87c56173c2c064444a05446ccbe5233862be02c556618af928f8561f188481216a48172d5302a272fb5924490b4873919538d1243fa5f19a5f6b152bcaf1ff26744647caf07fa645a09310d23)))))))))))
(br 145
(br 126
(br 170
(k 7 10 0x1ccc2d22784f2769070ea0e09a0e4e2bc484ee2065613e1409da4ac13b4a7839a806b73a96ee26200dcc48ada78c20a1849e0e22184cc4f7481988c26a4281c16da41e1c3483ba8512ab88b70a2a4298e5507032b43)
(br 90
(k 6 9 0x11e24e0aa56061120656420183878560ab48036301c3af23f821083a5e330f30a01ea42563a2e9e40e242140c0f52d8b6aa42562a0185503330143)
(k 7 11 0x4203631f0f0ae3e31790746a03430640187806860f94c641c2181803690f8cb880952350070a21909583e34958286a184d46105690d46d05018feb8a8470d4552b010302a0105b70592b958181ee0a8900c043c8f103e359bbaa562a0782198572704f7a475307061c111d4c14541798a6c527070d4910371011909)))
(br 151
(br 176
(br 98
(k 7 10 0xaf74aa8603f4d41666004b5432b12215ef8095e866b8231b1c6237d8cca0d80c9c0426d68caad7f06c078e0f80a18be2748ac9c5e60e484551cc893a0732a60e1755a5497f1cbd471e39464dadc51e44d910af7c54c70678eadc50e51e2a863f8a9af2f507fcc7b5c565275a25db46a49900c2c9a33410548f0f5f5383)
(k 8 11 0x14e0c9d2189c1c0b0f806912bc100d9a5998ae2da1a948711b07e89e4326dc582063ebe10816af8f89117e3db463818bf1e3e87061a51c6929368be3497d663181d48fe08a82b7107c3129b881814a7856e7223894c69271b116a627030718ae2358d76ea70621c8b1799cc1801ef8072307822a0ce0c034c838df48cc9b7049937f55ba4c95855df03711823335244360307270109))
(br 164
(br 127
(k 6 11 0x54acc7c547327807983f50dfce23f9c6243f95fa3c4f03151f5f13c20b988803151ae2a6d8900dc47c0ab783c15032b0910cda23d0c03531528c4400dd854b3b52b0d)
(k 7 13 0xbe07848c25f87e9d9b674b989a34afa78761fa0c4a91ec1e73328526e780b73e91ac02310fd9d9106b010903d5a010d2dc624f03cc5e0276224011fd05e025e276449125e212ba1ae246b0100e45c43340431b6d0a6b0f528d3e24ec1a0bcd60348802af12136a0bc09034f0bc046b8f96a1a1791206131e049c404a3c491ea79736b152b))
(k 7 11 0x1c42b05782026a0d5540d05614e256865e0ac3c0f710ac3301caa1715bf8686a159dc485547958aa19090a3180704e22184e0f714e89e61a955086e2105cc1c5c0093815890049c3c2142a185a868553cd61cd54552f01c107c0bf7caa020f13c55012709712b03)))
(br 101
(br 186
(k 7 12 0x1560a02c0a14a1be8631f0a4da1582c249c5f07f5d0c0dc41c697721a45c1464348024f0c8fd496c2e068268cae754b100aa849581e08171105d7e3e352fcaa2aa580c17052b2100baf89faed28e05845b40b1a96a932b0d1346a288829ad20b06b4d17079958489e5105e034f4d5f9462b134a210d34a29f0341171f83)
(br 170
(k 7 11 0xf60651830b6174329c4b390a4b90d4e54cea0581938ea031d415d9a994a18c838552b1a8bf2aa18194307752fc561762f37f16c9d0c1e1c840321c2b3509cb919034714e039554cd40705e0e1c0f37c164e6f8c818497e171720221c07724e43123161e03a9c4387b72b2971)
(br 98
(k 6 10 0x1838290195e0a0c170f93a6a00207824cc195a882e0587c4cc895838c1d90560e6101c5d040c002120e5652608992b0735190d4412aa8c57219483f938ea0319074b2b21)
(k 8 11 0x61380686a214806860bcca54c6403288692919c124c6b061c53c36b493a171f0302e3e523500ca21a80c64030d406321aa8e08bf190d5460c01cd8073e01a8afdc4057c459a49c0d24e0e34818ce0853198305319072e4bfb70c94eb306244b306270ad7e3206e210b04108381e06e21582e034109f2b714f00ea701b8944d60e242849c6401a880303c893467041aa886a33060bc2ba75c98aa3061497e6a326e9ec2b5fa3d542b6682c9cb91903710109))))
(br 161
(k 7 11 0x3482e2210c14438922423c48fec0905152fb0340b265600e0a04c4959a82e0ad5b693e14e780f52903cfa12064a4218c80f50f121dfc9d2c341c0c5445752cf064560f5637c15431f00e1ea3fb2d024138652c34048c8fec4b0f5512b1741)
(k 7 10 0x610304454bec04457be4c6111e2c20a2a6ac27e88b08c82688818ba0845b085c4462520b8039495a78c24f0063e2ebe078854f8304f1b07191070a5e153560cb085c44174f03090063e0b106060c8bc1e61382e861903010034f1f155f04e061880464414985a114f83096d71)))))
(br 149
(br 154
(br 126
(br 117
(k 6 8 0x2187b28f6ad849b751959142c979820631adc3ba7f9261f6375250a2da36926bb0a86265b85d0906e74a527b6ac80109250ac0377433f)
(k 8 11 0x4f0940a02648144427c189e865e02894517687e2b05134940419a2825334d1109528b4954aca920f4c227e5e7a2787e42a78480551228a2834d111b304316ddbe0c2e9b50c0f710d74e401bb8661e96d450c042476808c5595b9c80c1cc183780f68e50d440fb18049412bd8ad83390136e8301051101403392c85f14ff2510a42aeace0872028080ab306127621ca4d76a435030f439a111432f13))
(br 116
(br 164
(k 8 11 0x1ae6b8f82207cd875db413468447b28969d8c2014bc5a613fd184512d81015ec34111684d2144c465e28969d85a1690a132697a7e851610fc26612fe105a5f616a28177711396d04c23098fe340997836a213f5ec13396f1111b26b50263f21bd161152a25a1ab20396d66b08232b0b7b69a028997f184d2f18555ec392d8141f102ea839110ec396d2d02d396d61a9511841f014c5396d136f01)
(br 160
(k 7 11 0xbb628f02d636d751afa65eb482d2b1f1d834940acbc5bae1188d5d11169d837baac4752ee2c689fa0b614aa4297ba936723e6da09a340bbd888f6c221492f65a1ab2001bbb6b35842a828880d132fe30770555128bc770fc143b17037b1340d136f01)
(k 7 11 0xe3288db2f0b75c4697ae811e30454404ec2d0a29e720c23f2098fed41ffcf1f313cc31a5e2a82e0601805132fe336c3902b0a880b68c61f0146f1fc814f6c23d964b417a9c6fe2ae592f0a222ca80a6155632cb2b6a597ad7057961105cb47c35c7cc025a113b25)))
(br 161
(k 7 10 0x96d4da04c2e86ba02555850ef796d05132143f030863f2262e05c05d04344ed41547e5de26daca220251f306686ba12460d73cb919a0882562e2ec7906da8f2436d110b5251f32e84899c892073b6663523006ee0d829f81b50c3e7b4851ce78a2029c9182537416dd244c16e06199ca08681a363c90c0db73b172d)
(br 171
(br 200
(k 7 11 0x790047cc257f5f04a136a274be963b0728612ba0fcbab26dce8613f90f8ad8c23f0507d41f1654b0b6221b0279fc87d53dcbc30ad9143e2ca395d430c2661fa0a4c76845846531132a52607fc7cc123ea54824fe4a9394f776d)
(br 184
(k 7 11 0x6c8f1e5941147c71404342b8221b657907b1e594cd66c413de4ec4930f8e280b68222a914341fc983c8e594035266314447237c989b6bf81a03e2065a22964bec411984cc3b869fbc89a368db0349869f839a927c9980cd8330444db409d90fa835030f4cc0936898f88036d0ccec22ec86ed8e43f0d8ef6d13935d)
(k 6 9 0x72da930c2f655002590d049f9a8c229c7c42a8f9828e40408c347cc1e84ae80a9313f5d2391f305bb61cb08f575b564cc3b0f47e1a628df263bde41408b78efc5a9396d13)))
(br 121
(k 7 12 0x56f1074eba02895ec6d2e813052e805136f010143aa58144b0a12d05140519a690a129980db5368289bd88866052287525850050d7901405b5254910a96199129f4eba5a17d88c492b0cc053f0d4ac3bc79a7c289619a1a28a93b0f80ada1150c55c10d0940a0f91a1b82de1283e0dc1e30e30dc15d132f)
(k 7 13 0x54b69dadb0d0343fc13ed434099ff85e057509e2022cc7f49e2ca5085e364db4442fad43408d5aacbbba82b040597e882be50c6c9b6b08770108fc10103dc59128683603011f3b50ef2606c06eeeada7689f833bc99722fc15d0903b80da8684189f682602da01fe110d132f0beb50d24c50c98144db5843042f31f301b50029fa756d20c2b27d640377c15d096f3f))))))
(br 160
(br 126
(br 123
(k 7 10 0x2e8ba863ac9c5e6320d4bc4705890927411a109c3ca7c2ad90aa3349581e42978f247058905a111f0b4230669633b0d46310d5433522146c6f420ed5c8627b4ad835a310a5e63844e40ed221aa959281911cba5eeae0464d4a2b2153e34792d47509474377)
(k 7 10 0xd4b434e586c00d0ddcb4570a0253c4f5f19877394ab42721a5de146c35c947634bba78aa1db4959e83807089285e1103bb83b81a143c85071b0b21910e2424049592892178635721c3818035721c2bb969f84f090634fa125022760384494f4089028e763993c852b095b4d))
(br 116
(br 194
(br 181
(k 7 12 0x3487c290ac7f5c6ecdafc40b6b6e546d0f87869cd148163e57661540bae0fb18521f368c946730fceaf86cad4653f4bfa92fc5f13a116a222e0bdd4cb21f9d24d6a6c87fe74ac3405958d626098261e1fe0584d2b3d0ad6c1c158be34226174704c2e22760d6a60e2a8b8590d1377)
(br 176
(k 7 10 0x12604271320534e1129364f3871dc3fdf630332d6a2484e071e6a6658342d089dec8521f1df66da4697d3ab56c8681fe759682e2277526b9b21a05fe5b6a11ec9d85e2269fc3f14df397fb34033504ef605175fa316c5e206acc3d059dc081a6a2396a762e14e7e22769cd07)
(br 196
(k 6 8 0xda158fa759a33554cd050b83f3abe0be5b41697cda80a668baf85d5097caec47508ffce868554908c2ea166829aa55a73b)
(k 8 12 0x2f05e9c2a8b86a0517e6a258b97dee85f829243c4a4b8100b022c4d6760d591ac962e2601554050f4d1dc776103f6d81668280a66bb9a84a12d7a97435dd12f345570b55dc5c0dec07bb83f1b31bfd3e20987f8b422760f99bf368f366c46fcda3d62be61ab2376cc5b2e85bbaa13b164bb17c87fe74340307bbc0815496560e4d3d5f8c253e591e68522b5188e11a112d4eba1051c0511dd184239a2a962060f7717e3))))
(br 178
(k 6 9 0x5a473b017113b35d1c113082e8e1e2d20b21b1e960d5020e0781eb201c8c66a4bf1199e0d13a10b40e03b8c420982dbcbec2d0f41f1c23b92b1f)
(br 162
(k 6 8 0x3b857f0ba7627985b47b0d5902ef58c8ba1e761647b0f8d0d5303b3697d887e25d6386d05d1dfc3f1cd751969)
(br 98
(k 8 11 0x2b182b2f2e4b90f631ec1e1e2b201c642d1641702fba0ac61e01fac07a6ec8cc6a982b014be58c0756b1cad63f58c84e89889465ab23e0fe738a378e3837c8bf8dd6305cbe46eb1dda9878390790903c618d5407b182bd83feb519ad04c26b19c8323db7b08b409ef8e58e5e085bb5d1bd8c7cc46d7b8be442bf98eeec43d660c0e562c6268fe7232ba072870f1192701e2308b58e35642705d4cb22ee7432366c565fc590177b71a9966c41678eec59d98f630f4b)
(k 7 11 0x147c3c4ec285d2c214bd6423bac654c596909da707902aa738cd68852b4acbc249350b621eb30605cf65c96ac8a3059682e8e1a4accd4f0f838c8bb852980e37ddc187c3d8c29c5f8a1ecbd647b0f83893b)))))
(br 121
(br 159
(k 8 12 0x34c3603d5429175f01011191f17c32524a02f7114f6d770522b0ad3c8115902854f0f9a905257a61290bc65ab789c4d2942e263222760b8965515f181e01005bc4ad00826af1ade218f71a268cc066c2b928536f011bc51a550864b7b177f05c8d779b5f1e4bfe1f31fca6036a63ab40f25ab8fe02da588044b2b23cf2c731849530155096263317271026a5d803b26f1290bd49a665096a9da513190d)
(br 117
(k 6 8 0x56408ad24364d4349e2b850ec40a978c5f490d131b4333b04c565383e613a9ee8e4d985350d17)
(br 89
(k 8 12 0x69bd4a810010db513e1a4e529bc65542a694eca540869c812c3cf61a2607b0d130504b009ec344dbf74174325226721bd6a270c958193b0976a190d135517037a7b6bb9522a8a4ac2a8cea53c29173b13e5627c3c4f7b3f09fa90a4f62f762b87ced44c3d89ea4cc3614290154170f9191f92901b303e418c66a67c42878de33c6428cf4aaa15832522e760782e4a365521e00b7bf8534b5d05cf601b500252336d06b1713204d91729190d4d)
(k 7 10 0x649b5f0107c9454b6bb8721b232bb0d2b0aa762a9b2320e4aa2f761a26129a633d49d826870d4d1dc521fcb0f34c1a034acfc174e5aa5f62b231dc0d034942cd8bbc6c283e2a5a71a761a8be198d0d132f))))
(br 161
(br 178
(k 7 10 0x215ec263d0c0d31ab8af360a61e47a1047a1570531e750b48f36862ebe0467247a102401858965513472bb50d62e1a85c241302eae9a8e2b94e03432d026868f2a82ef63a8a44113573919)
(br 202
(k 6 8 0x5c0b94e5878b4398ba382e00d0cb4130ba3846156044c2e1e76013472700db41ffc5ee5750c2ea187c5d830f09)
(br 98
(k 8 12 0x2f3a9612cf24e0a61eae05212864b00cd5530f175dbb012864bb523c4e4b05b5e29c73ca0bf08727b87095d012275a09cd6122b45d1c870987e17032d0064e870f531902e0cab424e4148d45c172b47232268e3c92c33192d05c4b2908c852a8b9a8551045eec396e8c8987bf84b7b01429b58b832722606496268e02ef6019f86b463242a59685ea9317b85f93831fd2c2f5498f84e1190226138bdd82e355f530f63)
(k 5 8 0xccb5e409a38c841c0898780bda898a3058c9682e1347375420b0f633b))))
(br 111
(br 82
(br 176
(k 8 12 0xaddf1115a86571555aa6d609f850e3db7c4eb21ec468bb5f08f70eba06b1b76eb10f66b43c42b979846a986b592843abe28d2ea3ac354c019a80d6b0889efbb8e73780fbe22154062e01b789a068980d041313a6a06348b88bd8ce691be0c4d0b80d0ee71c3789a0b8980f7c44173795a6a0344c064d410bcc4f7532ca5b222f6134440326a089a555388677034fd870f69f8704f4a6e80c7e78413ad0501)
(k 7 11 0x4288817116b0057c6912a0c0d4315d1e018f9882117f01b50bc034116a062253b583be4acdcae8898300b12c73ba1817410882b818f98280b68575d21ab4835907b5d43c705e0f5d7712822026ab6a5e60bdfca75d6b21c17673a8ee06da02de29d4c46ac87887543c710e241703caa9205d3807d093e870e00def545fa1f086acd35d0c13a155050127))
(br 98
(k 8 12 0x102172f8787f90a0e15b08851dc0a067fa2b2d10a168fe1e2f5e57b69b21f336406d444132f8bc15a7e88517410705f411715b08078bd788daf9d05db40b80da88b782e3db08a98d0f99683e68d0727424a9bf8538d630f0b28d0157e4c5f236754c049caf1786a1adc86a578ba0838beb53682e82c20ac0c00fa6bcdd1040ed45781ce9a968a91ff1763f2d99d09a167149d5300818fc93c4bd9b502e064daf1119)
(k 7 10 0x13e9882bf16af8be192503dc026f0c6016919770691905cbf07b78657c0401005bcbe35da46494a4611685a61270a4660bc480a37ce8dea5a90b48214888bd980803593481eae0780d0c01c48751f359010076605d5c875e320875e59036f776d)))
(br 176
(br 91
(br 82
(k 7 13 0xf6d914ae813a326d680e0f2680711dd948d6277b5311d7a148aa29530d7f1745d368f7d6ae2aa19a5dc532b839872308c0d0d80c22260450ce708b48bb59280350facbd69c53ac3e2faaf5a5d4bd1ec354cce0e4759a85dec7e5b25e601c7372e52319c52db8e0130b8fc9798aa4ef6377855a0a1a85e626035b17e5e609ee9e60f11f7270fd44fd55238701)
(k 8 13 0xb82c0c2614c0629c187e784ef0ac2d545387291c6490381407c22fd94dde0185aa94a23d0a761d7c471a4a409d9846be3e4a07ec2f10169274d28e6d7705c1f13046521316c0c1c5f6c97d4e927f5af4696d610f6be0980e8c165a5e801bb16da40d1cec231a25f534f0a32583968222e060ffaedb2525f8b4d40787f85f416107fd7612d4ed51c4fd0943ebe5a1feed53a29e88024bd911130d))
(k 6 11 0x307980766238a43e4a36bb97a0b9357419c52721499f74294d17110d43cc62ae8176b2505d7f8e1545d7e0206120ac5db20b9982e8201376d9172917e523745d04bf2b350d))
(k 6 9 0x4a9a16508e5092bbf14c03b317c94ee419dc4a09d4cea2ab759cdd4a8eef6060212158225215841d511031aa822b350d17)))))))
(br 163
(br 178
(br 116
(k 7 10 0xc2470c6064b82276cf6e1dd1c6123878bab485a078ba83c2732c8eea5ee0af2c2b0ba38f60280abf36e5a5f65484613a1e7017cdba08a45c447c630b21b1e03e0d63af904f963e3142c6f71f6e47938521f03ec6beea960bd4a4760d066f621b7048888fc9dbdc1551e447dc27cb789f2f61681c8e4e06c632ca431889d83beb2d405da9d97b8261769477557)
(br 126
(k 6 7 0x386c5a06c7ef2660576e3ca1968197a2f50acb68e0c4b43134a3b18b72d10d1de44c01d6d6ed23167)
(br 121
(k 7 9 0x1360a63d368626d0cccce1681a06cda181a2b9491e10cda18fb8cc278c4ec4b189480a171f755f19c15e34ec12ea048263ee3d99812ea876a0f8ffc069ff898c6799301ef2203bc9983186c1c223e35d0c25d42d089a63f64b6727)
(k 7 10 0xd24b276712c3e0491ed40dd49ceb6beea0863ee677f05c26be08826174705cb49c0333806238b5d57c0491dd4ce4f02098032dc4d1c4b2d2bb52101a090366d0c18ca47dcce1e048a210842ea1e521895c2d430d5f0b41a1d5a4ae3aa184da85a0b4864b46c9868ea6709273f))))
(br 162
(br 184
(k 7 10 0xdaea1e7f209f6cada16cd828036d3cb7807c99c67b056d0059edd5b43dfc0507b866f3367a126dbc615c59653379005498886db413c26936d111b46dfdd54449b68068e0287b8032d7997)
(k 7 12 0x7b2ab6d8817d8c68dad26e1b618c997d89e4f4030998fdb66ec6340d9fc8fc5a404c45b4c545641fdb4ba7e098fe5c7b02cf66e9735427c8f8f181aba7b3f590272e006da7e374bacc58754b8ddec1ff8db41b9744801b682f5dd3dc6d89e564fd5c6d2c8b2de025b5123697564f4675486c278aeac8035d8997310f))
(br 98
(br 184
(k 7 13 0x1947a5102d3d9e94565b4279bccd8f24e02417d914908b222d7984932d09d26127e5796457ec8b3265a0577726127aba76b6c4e2e89c5a093dc7012d045e1c47168aa171113210d4089fc8a7b42ddb1389e0445c6e4cfcdb1664c0e176273a1231fa268a14ed85272272a4525485d04b52b931115fb21f93c2e5a95c99685d29053775e0a4b159bb93093d7f)
(br 180
(br 190
(k 7 10 0x7911136d1271a3190eff760831a5ea290b17f570451bc726da273f11a3fa2358caf20d1b26ff762bc4c52105a2228d936d3d01e36263344932d0be4d13543d4daf412dec4460c3e2de0c57ddb6527620e5743c40f992b7b111638d37)
(k 7 10 0x579f83e5d0f40bc99fbfaf83f0a526aa452bbf82f5130b47f2629636d1ecba2c4bb26fe13417a22bf8caf68abc692caf0f75fa306168fb19b8f20fe85d379d4b01fd4b1755e4c5d377f0066e1ecdcaf3f07a579fc99be6e5eeae0f64c2f9371f6327))
(br 164
(k 7 13 0x1761d3e09f1130b7b19b88fb6d2e81fd2fc9bfbc8ba07e3fa5f937f01488d7b189d50bdbf9ba5b284f80ba0a7ca7dbca2225ab08b4fc1482b8709c98885d932d3d2745612a26f61c952c6a24a962c6de221fb3c563d944179526a0b09aab72d3759)
(k 7 13 0xf442ca01e4c030073d331f878ab85a071f2703e6e590ba7a211b965fc0dd84176a9686e04e44c3525965165ec20b545a7a373905c3791070f10baca10444c215968159681cf45b9681cfe364c58ab964479d377f274b))))
(br 90
(br 202
(k 8 10 0x12e11cdc7c9731b714457154160e4ef22e811596d108052d2ecbfe4f311049e83d51378b471979bc71979688a0547b7378305a471b026221b6d04c7209888265a09a39085a2e8ba275ff116da9e62208b4faf2ee4d7424f45d01812768151c4e5d0c7503652133ab683ee1185d040988b69084e10968af49ae848520e4a5744f22ca5b47527113d13c1b870b40c21aa9344e5c630f8c627c9bd5d1f6b783370f)
(k 8 11 0x4b81d88c2af0f8ae72077915d161ea5c6e3e1e4e289e4511bc5a6e97830bada1744e227a9720cdc3d6424c267a970f618b1abb6e5e6eb21b9d4374580b9f575d0c66d27d74f52e2dec43e37fac56f066eb21e0bdd41e179261e079c9ea5c0f103c4e41f0f2c41c9de4022a3da3aedb685a138888f2e2ca8813471690bc8db5b1d6048703c4c841996cb89e2789f5e930902c665a1c89f5edb113d5d437f))
(br 82
(k 7 12 0x12e27b712eed598307b5ded138278a576bcf401f6873b32e8625c3e31b700a7a1db8abaa229c0a7a2109f1f55d6fb78307c5f1d5b41eaa96574c47f085b49f5d830f03dc1390a5d1c0420a261ee0144c0693b10e43ea7ff13bab6803a50fca42aaddca7a9e4b82f96d4b8faf680f75270aa1e51019c8b1594e829bb1f5935d4389)
(k 8 12 0x188423e006ae0e4e0dd8c95114b574370b57410bff88e2d5d184dc7c4471682ba81d53cdb58400ec4754f36d2d0dd1c9d2ca7015bc1bca88fc62e86f5bb09b8f884537394b01c28e295ce5e60c13d293c1e9ce59841fc892e060b81484b49714a26428e862185a62470723a93a7863260455d3aa5a0d3c22d752c058361376d20c7a1c8ea0ade3a96c0aa20ff2c84a4231e814374505a6e21171f0f))))))
(br 157
(br 178
(br 176
(br 123
(k 7 14 0x68020680ea61380f5a3481312462cec39289540e3e0388b814708c24068391c7d6ec470482f038e6dc394d2aa7d80691ed42da786c491f909810de84bdc7dc12ebed28e290068e3d06c6b038109284ae430d11c5e1b8341c7f1c23c882f53d0d0c235a2d1e040c2d2dc4e8e434a184344f10cee36a1093f)
(k 8 11 0x1f81c185540e6a53b39fa92a5519e9c1fbd95524370dd7ec1e040f4340b370d8387a7301652678131cdc8ce42786c52c085838409fa968d60e2e0081b6b05838b50d3649e125a7e061ed3cc2338dc1f729230ae4300948341b27849fa88a663ab50c3f0138c170f90769f63f0360f909117502e860b03410fd3c1e9360bcfaa08a60121979bda54653aa88cb4597994432de8041a82ae522452ab73d92a7b0f1690254c04ba812ca6202e04e63d1f674d))
(br 196
(k 7 11 0x27e21e94083d4ba48aa4226034073b81002aa0724899b826908dc3dc071240eaec61f87f2637018708e7fe259b8071f01c3c42d03abb187e034127f2612f7c166e020600851013b284695b0ba38515f9218a2021231c4c039e82642374b4dc5c7dd4510dd2d078b8f8a2024b67)
(br 126
(k 6 9 0x53c081167cf5b4d126ea670c46c0182806ee5a7e27f98c0047c7dc9110d28127e1e430841f2f88bcc7dc34d187f1c313f7513)
(br 116
(k 7 10 0x42c61d8173b14cd80801298b0518f18d94352c6e8b84c7c119c87e17030d2521f0680e77020b896de2113b70ee51690eed28e05d041e25a89488e5709207df0111c22d276098464b171f75)
(br 76
(k 5 7 0x8e8484130067fc65110a1871849f87627849e87ed704c7eeea9510e612472175)
(k 8 13 0x1c63190a989a24a999c06802527fc62b81aa66704c9a02de0259d4415d8ca463133390878425102909849087b8a2028602e2200e59481308908ce7a7604277028f361094410a198c1bd343ca202520a4074f3d0a4fc09a1ec65242a61347e430e23c841690db898a20b88c858e149fba8533a9e8eaa2196521e2d05d1c866c011bc77e310a984218c05013d04c847dc2103b713fc46c7086e4093f751f35f))))))
(br 162
(br 184
(k 7 9 0x195b5d4b101510136d757f006da0f71bca2033600cfc5113971448a870eaa20d88ce53c3aa8846726a02c1cc72a8b85786d698e027e06008aa070d082610ff1f1144c70306cc2abda32b841b55391319)
(br 176
(k 7 10 0x1c07810d4db4f5121c36888353c6912a221b3167450aa7f24a80455311f1130ce4f4513c8c0d062feda1e884244ce411914a3139d06c9e15413391fb5d28ce611a7808aaa32bcfd9c243d13db66e098245a188bdc1fec207813b01c078113c467210f5e7e060fd3c3f411ba2902092347fc09ed23409eb0ff130d53)
(k 7 8 0xa207cd2ea2ca2a837e3b901a9897b912e8a5e1f82f3f970315436d89f846119f8b4a8ac80998ae81397010065e6707c4baab6222c62ba1e885b413976507eba098f48d373b0558d370d0067e1397530f)))
(br 194
(br 176
(br 196
(k 7 10 0xe11b0182e3f26c38be20a8c7e1a1f8360e07e4378aa2126a0b47c01d5604ec3f17f143f530d144253c6d0f816c0a5c7d7c48f080eaa7607c6441f11b018487e31e047ea60bddd76a20dd8127a13c36127f8a1a260f8da278faf828afa747fc9db517417a21a02f8417553b37)
(br 214
(k 7 9 0xc1b45ed07f0206a287e0b032547570ef8987f92a720ec659f37c0d4d63134bcfb426868130da103423094f27c4d6fb19025e6761fe1e82ce41c0184f7d4e0241a3f2ef0bf48676a14d05)
(k 8 12 0xbf1c3ea07ca66c07b95a9f0d4d01cad05df2b69cfc428978390728f08a20301536b4db27d8e72aa9ee134261a179a7c3e239070069aa7511440326d682e284d3f11be0b8a02c38a20347c44c374d2f5906e3e2883e263e20a4dafecd0466e1b1f39172511f0500e07e4a6a43e4409449a5213911be52362694ea20737b300781288fcd42cce99abe521185a9581288b21f4d371440e1781fb4c73902898681b75098512901ca2263e21184c4f769e9c8a24d050965)))
(br 184
(k 7 10 0x36f0974d590f52eaa13eba7a8a5e6a9344d9ff18aa3f2704e5c141309f14524d0ec7d436c989bb64b8f8ac84d6504d27aa8a2c58baa196a429d59b06baa4e09cb8283f9f09f33e9e27ec41b7f2e948d40649815aa3087a5b0927135551)
(k 8 11 0x1b5444ad385d3b02aadb7fae85fb8a12a24e0272e0b6e368a2ca0f49d371f0cedf05b691ecc131bacc3d1b8f926371441bea96e2ac8693a585e4f8bd44b11ba58a21c20db1515ffdb09a5e01bc362a23e20dd0d37b1288280267d5648ace175bd54552283fdd22f19bd240aa609affb4e5103f491300a7e8a51e101c0b0e114a3c20fec67c2ff82409b1515d0373f581229340513a100681370b55270f)))
(br 98
(br 176
(br 214
(br 218
(k 7 11 0x5a688c2e05ebcfc5f30b83f0226102363d4d045af3f095654b4d171104c0b4104117af3f6102c2e4089a381b919c8af3f030e49226278966e8a5a02703af3f0ed174d05c4cdc472780b8ffa18107)
(br 234
(k 7 12 0x2044d098fc3f4083a7e8262f99f84b1b819d29c8a2684c7e4134fa900e138797e8b2271ff01d0c5c2481e04148dc8ce4058d6059ca552cdd1405d06bc0fed7ad53a1182c2fa26e0ba7a680722ca9ac40ce9c89b284d2749eaf3f058184d81024fc4eb40ba088a1305d34dce613414922482e9a9702366749e03c0c9a45af3f87)
(k 7 10 0x1684c7e1b84c2c2ac08e4079b81e529a03d24aa4e9c899090e450610f907c3a68464e8990e9a724a92a270f554b00b371e9c82e4f0822e6e9a1a93e0435a08f44c1ceb0f895e10b52a9f6500c275a0e01a5472039848eaa48a5472186be3e413b3654bc7)))
(br 184
(k 6 9 0x5d2c8970e0e61c39136514436424fc0c134dad02e9a1fa1d3c1fa89a817ae8fa8515d3f913eba725201cfe40f92706b07cc0a59c89bf8268e67ca46a56818722f0f4d9410713c7)
(br 190
(k 6 9 0x13504263702702029f9889545185440607fa7c0ff23391361cc50e43c413229449a0fc67ce58d94c72f4b)
(br 196
(k 6 8 0x4c060ec62881c13c704e8c130b0f106a3f899ff83501c4dfcc709c502f76363e882d03b1b1facdd5c6507b88a034f903eaa0823f8acb8e09a1c3503e44f144e9c92a5545377f4b)
(k 7 10 0x15e1a84dfc3709873d78e148dc61137586a3709c68720ec6278d44a87fe72c6c7131461e203a7bbac1c83baf1cdc7c1304ca2ba4a94413ad7f0d4072909b198803e3822268783e20eff220f884c4d22cfca8cd9f07c3c4afb27d5d2afe62a7f1ce44d28ce44d1c8788264926823a3397f874b)))))
(br 184
(k 5 9 0x53639383d2f003099345c84a21e2ba07e5d6f114f455214b013453d2f026aa45517f)
(br 180
(k 7 12 0x5159164229444296ca6e1446e53655d14c4b5d08d3f9312cdec49c0dec51e962752d741752cdc9c5d259245104c7c4bd6413aaaba962a8aa1e8166e8b622ac7a4a9bf8214b2895e498f826297f6d2e91a1f11a1fd68b66bc3e966e258b10f9a8b69744b37590de21491bc42be5d0de1bd157417214b3753124a200ec41fa4a9c68249e82642a6371f2763)
(k 6 10 0x11a6e59045535d0e49f4d0baa69f45376505e9a23d967c3709ca822bd9b884b5fc5548a3cba00e2f0e1ba2e4595114e59465590f108a9e169ba7e6a0854c4c16ab964479d377f27))))
(k 8 13 0x1fadc0f57413972f430ce72578263e20f6443672ca0f9d4390184c350980c1f14ce4e0995a062684cbd0c22d3d7d57a4709ebeabd3b51c1c2d1fb3a98c8b201eeaa92a60f4bc2aa9d75450c04d550c4d09d3c11f149c4eb451144bd6447123022a9b838474d11c722642a63203e1ba5d4c16dc3a8f83151590261721530f0d230a6a89be4d0500e039848e7e20f1690613ff628980e6eae2784c6e3e4e1185c264d01316c081a489a13212044f37075319633b)))))
(br 127
(br 178
(br 116
(k 8 12 0x51a4c5f6903589dcc6b375424e57ae00dcd7da51c570080f010655e2c57a097d2c66a78857aed25211d5c330ac1c04065ac4e2247693b0ca320858c0395e2233d6ae09ccc5f68838082d5f578421e4793a58683b47089be51ee968561049d1c2fa8f74b524099699837adcad1c220bf9f1e61595e5fcfb72d210d5a12101e9663b7104de33f7c85d43753dc958f631048c8f6b19057ae0074d3c47616b7426035f27071f)
(br 176
(br 161
(k 7 11 0x2473470f677090f1690123b230a408b286b58760f64d416b0d8d0a62d4c29025fec1986bb86a3305e60e5342ae0889a071984f7c03a0e68f62a9c9d25507a11f2a40d23a98ca2a9c84d734087203417b09027c21b0a41a9a4a9c2131ecfe5ac4d33410743)
(k 7 11 0xcd7a038883cc2900e4e03b58f87733b58ce4e1206018829201839d23581934cc34dd2a9ba5a16afc2fc589c4dec239d824530d770a4260828ed6060e0f68b3b5303c5a4071f67810aaee098b52420ee85e69a09934040d2d330d6221979e11291b0a426269986839e85219c9c5e839dcced66583f7165e612009dc0976998beaf070d3f))
(br 196
(k 7 9 0x1d40692671ba5a03e61cea0e3a804dd2d039980e0ccec33090125b39e866670cc0f6709001934919869f83e4715c96099cd023fbe33844670f1051c871983eea25b383d08268660e823e1987892f341f1d8090f79301e7b09754321)
(k 7 13 0x338789219c3dbcfc3301d0c0354d24ce1e7a0c63e247bda9829635701a976e5b9e43b0a4263d0c841d80e1a7a2b8f20a4ec3dd0c866c771dc77e33f0262d490245a663a8360d7b073d0876347a98464b0970e6681f42a6c76e1dc7e60f655b9e41f0b434531e8610ca42d078fba8ea3aa98eaae0e40ef211c0ed61ee8736046ea3e07c3d4c0d571f3215f))))
(br 169
(br 162
(k 5 9 0x1ba390a61e6e329642c9bc193687c60a7ba55012c853370f0073686de0fcaa1e4321)
(br 194
(k 7 11 0x1e4303cdc330ffb35ba4306c83d33f19add8337e320c8619f7486da5b83d063e633cd8ce6f82bb323eec19bb78ce049f80d4bc50ce6e049fef8979a02470849f99a193809c50cf344df08e14f848ef15640683f22fd091de2b7c2919e6a988e0faf84d22dcb74a3330d2e466098cc53ba12ca27f748a2699403e1334319)
(br 202
(k 6 8 0x896e0f3703c4708a1908370f7286e3091dbe0c09a394a5a42be20c7cc1aa55210f7430aa03b1672709)
(k 8 11 0xe310c843546abdc7a9a196232c7a58662103cfde49c4b12d94094305b522b4ca23463653cccac509592b4bb5ab67141f578ff92253b7d655a199397e96a11a3f3d6bb6c84a1a98c81f270dd2c29b78a64207b41538d0dc7c9c3c0f029ee9b87b7c195e1f1bb061f6504d0ff0a77e0d64611691c20d7b644dd111531906f6e7908437270f2bd9a1f2c837df08f025facd53193b63))))
(br 194
(k 6 8 0x93098301e12ce27e96c5319c7c433393de319d061e83fc7c4218399c0f5f8ae0e4dbc1d9e90e651f121ce464950dee41e9a8dc1c4d2a89b0e66154f40f096727)
(k 8 11 0xa70611cceaf5300c0e1eb94ccce4e339c8c8073d03cdc0f21909d8039a93816c1ae8664e7a078a639430cc9c84590cc9c83108520e1199a98c8320647ccc0f8c83819650dc6b1e8ca9c1e38833706e076b0cc398387728c906418784e4b0d60c0ff499968f2192049c1cf42d0b47c17fa4b4d4e30dc523f0f2b217f0d05d3d17e2de301f26debf060383e5a0e4a43c43079d90601a188b5d0f092189))))
(br 121
(br 123
(k 7 11 0x1dc433ba85961e3bb4c6e064d4350ff0d2f153ce2cb9ce78152f18e940bd84b6e294352d24b4433bb4c43064860224929de447721086da1293942321a1210c4e19450a49bda0c88a12999388aa1ed03c32390644a9b53ce005bdc09068ed3cc4b199386941168ca665fa14f6f185f64d1ed3e199c936a4091d94aeefeaaa08a1f950c7ec88120d4d3f11)
(k 7 12 0x3945a2583204f6cf81492e7c078c04c48069c010bc12d24b0eb2e27024d46eaa0c94a4958cb0f019f3f4a06a5da220a46483890cc9429198084a682b013b882cb0f0acbc449df949a06a083256124605a116d0a57c04d308b34524a28bb86a2f0cc9f4526888a7289a968688719106cf127725ca7268c89c9421864a40d5272e27d32b34e94270d452d9190d01093f))
(k 6 10 0x813085628b0801944d4354a25add0619c949f4cfcb411cc26fde0acdc13849f9adf8372f0436a00894ce4e145ec0232120ef462b376123)))))))
(br 143
(br 160
(k 8 12 0x20c3e034fcd47b7783506a325fef6db6f0099d35871b0dee61dc3f26af61682b731f9ac385635ef2f05583072861cc186a0e330201306e2148390935197306a06065dc1ca11587233066fca0ec2b0d44871a1067b46f38958ac1841878b4648c84159b8690f9b912125c454868db61dda4561fef05246690dc7c6c0d00f571010c8483e0d370a400e980a95eb8043d4240c9622a27090d3f3505)
(k 8 12 0x3fd96290ac256937ef1ac32154ac7769370270d093f35046070560c8404c1f281dcdc868db6ef0536c8303d452349b82f78b43b8fcbc0390c551cc1c0f282b3f124d6191a5f45f0480c0829ae6b88523891c832f18452349b82f788305fa520a718100c7798c993e5c692047c466e0a21505310058129233f1b1b403119f83e6e5a149c404b58296e11c95a4dc6b2c4d65e3090e5109053f3585))
(br 154
(br 164
(br 173
(k 7 12 0xac2b0936d5806d697d80f9ab01f257ad2341050562a7e0d83f846adb56d440581a55b6cec0b6d59a9032f19d859595a01004ef6d15051a459aeeacbb07f9531a11db3b13c8d08ed80569616d5b370b12b8a8cdcc6dac8264fa11b10e07fb8c377ba7db10dc615758fa3715bfc8bb3b4e9b5feac588daae2a0ab72e01556e6008540f68639019d911b1d)
(br 103
(k 6 9 0x12e2d897372ac744bf08120d00c1f2db5a2ae60a2b4143585414742c08c148bb60bb9817405b544459d9560569975b33)
(br 187
(k 5 9 0x15d1f5a462ae611bbc054148c2ee666244742c9702a2e061f85ee41d2c81a1f17511b)
(br 194
(k 8 12 0x3a288d86e1d3d6b03d0ef08b70ea21e96d0f4e660767a2a0ed6c2e1e96cacdee41b43e6d63a2a9ec5b199cd44dc07e9e8aab72e23c7e70e628fceb44be283b1e5306e0fd1f068ed2e7e7c22a0a254871b03b0e66a205467ce6dc3dc8aa0f5ac7437512b4c54794c7e7c22a0a222880b551d0ab3d3329c757419874f44f5b2e46e5c21c6c3f30fa9ea89561f5b903e28b29e28827e61f5051509)
(k 6 8 0x6b1ad645d4ba1a890a0d88666a20e8190ee90ff86e4550197a0d368a828160e8d84f975b00541153b40a661d3d097b)))))
(br 173
(br 184
(k 7 11 0x192ea8a2356228d82eba8b1a90d84456ad6c2e8b606335102bab2da88ab98da2b174510126cba150d26cde1528b6ac9920da89de2a8a7e0005b5fcbb3b22363a07511c9ab1f5920c676445d00ac8d87d00802760925132113b368273bb60d29d7f28998114eb4ba8121fe845b456ac5e8443dc28d486c2202062bebd4f37d935b97)
(k 8 12 0x3783eaa2da13c3431cfc4fe2ae596d370e4ab6f01ade7e00501d71153cdb02ad9d9ae4f0d371b756228d80ab72efa0e8fc0d8e81215869fda87308d5857a11b0c37a7d0bf63ea02b72e4a0d7373b068161ff7b6ac8571b77d08ac1f1378e5145e8245e88baed32e0f8b6d5808b69bc2ad8a96d558fc249d834a96d0b027db4b0b68a9551b5865d6c2fb2d8db562081256463f730515))
(br 170
(k 7 10 0x663d8257b333d1eca71c984bc41b2dc9cb92e4bc98093d16e5c4c6f1bd745b97030027a1856e5ccd0c05848fc16d3c172da0e48e666a203424b501039e8c207d444ec0da792405015540434dc09e488a360c40222073d0912533097247b055b9775)
(br 167
(k 7 11 0x3684b61f30166c308680a1f309b506c0700adcb9283d0d015cc398e7320a02058b60fb8bec7ee60ac22a0c6e6de26c047f3a839e8560e736020a3a014b95b01972585b9702cb6c2378734bf082808adb8160592eb60d82c02dcc556c25ec0ac34f45b97071423606ed32b1d0b154f4098ddbc733fe857e8faab8fceb4541409288f46d375b01c1)
(k 8 12 0x4da5c756f0de02a209f3d4bf0808020485eb7a010c43595d4140a8c96d6103baa5812d94f4cc43e490e363299a8a18610bb54cc3996dec725687d40414c905ccc15045ec970105252580b9f8b72e664b8022a0b6e0b62d80e482e228c90917011b5105173172d894cd0c055cc041b44ae62e662c85c88868a2122e360042401405b544691a422da009d9b83361975bc103)))))
(br 157
(br 170
(br 184
(k 7 14 0x1bca210842008c676448a088b8024a4f48c5b315f13ed5fc264227a760588c2f1310907a460888b965d849894cd83f1e918121f9d33b225b315d00e0f09404a439ea87ab64f09270730165948e618a0848073b0fc6581d4e04a4311181c2784279804ec0105f2ca40b88852462b988e63f070925190b60e1980c4424dd406335b15f3261133197)
(br 196
(k 7 11 0x9238c2b6739ab5630ad80092948b80f91578013f004f4b766488bdd668e9622278e61b0f46e975b6903632064d6522e15e526eb6220e1a77c69b328c2fdcf5f0459160222527a00444dcec279f817ec8949e867df50b984919d22919c5242044a4f40d28bb311291148b1947370b)
(br 214
(k 7 11 0x7379f862010388a727a0c4968e338ba6272420096c4bd537009673d0ce463398908dc3c0937c291702e1a962215d5ad217e86e05204977d42220e0c3023d3b0f43468cd8d67e24aab84988373b0444f1b97f84a2e1a1f8f4e612460a4f4291d834dc2d8c4ec071283113ad0d810b19)
(k 7 10 0x1b85867008f88e48c4ba6c043125c06dc0165cc4175aa5c05d407eea12295f5a9261397570ead201dd4c46f08c16f64a9ac1d5c0d17a807330993607b20fb8fc0f98688ba97605cf502223f29011925))))
(br 178
(br 176
(br 89
(k 8 16 0xaf17a5ea459ff806ce3e1a41fadeab8f98439b17a5ea6357cb19c072182ef5940fd55f2c04a41054cce3e17a3f520f95c0ee58090c5c0bb98fd02418b29b302e8208e942703e6b42452adee0f9ab1182d962ce9519045c7430adaae5c3304365a51d33886b6004bd4329173d3b0f439afa8057a86030ea530123803016f3004bd41d20de83819755223b560fcaac416b170504f1497aafa89e65948099c8c24410588d420588ea4518e93c43290ad6b0506cd56b0741170d)
(k 7 10 0xfba956c8e39836063e0fa8127ea50265ba5951ccb61f87484141b2956c7e066239932638ff2ca4308e8f4ec1a28c7410f3ca4f40163aed4ae60d9f849181b1d06e0437a951c842c5b0bc3d732dd489e058fc7a46730d1cc162ed4b02b60620a5c7a5db98520d3f1b07))
(k 7 11 0x7e0255c11da823360a3a1d4165c16424443603a22472a0b08e4e96ce28ad40b96d443b361d82463070751c0b8e8fc049c5b970302c460588d5c21886be973119c8c5f19c9c47b50b550730894918b84bd4b3cc4e367a042c46b60fdd56a0fba947e1aa861ef76b59b1d65c14888245b47270521))
(br 194
(br 176
(br 82
(k 7 12 0x6c01b9817731f03f22e24476ac441455b9806b627bb4411e8f8d86d1798e6179f430bcd4c39cf8bcd945b0d80c0d948b64fc59127110703dc7f02aac0f945bdc517f1d4f713fd68b3f12645b0da7f806739fc516c368f30833ee6398f665940d8e8b60aa6620524f1b3f02e99293d1aa66288bcca41b4f730344332ae5cc363d21c86272b54c7365111d23)
(br 98
(k 7 12 0x6c97fd943105fe72db0e91837390e85851230593e390e83a187a05c1c441723c17f06c46430dd947c1b02e0e22310f4071b1f0581e83b28bfcb517235305e1630a648c096836a11ec9f880a60817545e3e63667441b5c51159)
(br 90
(k 7 12 0x9c866505d4d9f8b150c232708c62ca5e22640ec588a1952e927916224e088dd947c0b0667a088e82ff0b889b919222d9b87a3633ca46e0f62c2e3a220efe07a2246074c446662d8dd2240818ca2ff0b8882952e927867949e8658b0b8e8883a983e0b0dc8c1498a6e7ea0f98a38b220ccf42337651159)
(k 7 12 0x162902db5fc18a38a54c7308c1773911cdde0b03156e66e01d4c470393816ca363e08a740d88222ea349789de6eda1b48c039647fc598b046cf2081e2e74530c51d538bcb111aaa24169291cc2a4a43e44473911cc0c3994904272194c746c118fcaac411b371fb3))))
(k 8 12 0x28667a0d875d503f5753fb6c388a8a180a4f6cc9d2c0fecc9c02a9964df145549c3c1549c142c8888a36015cc27111733d6d450c1547dcec7ee305dbc3a0f80a5b2351c10309712eac231f102ac8787e2a8468a5b511fc1b55028e8622ac24465d0cbc0f514b64e1cdb4289394918521d1b858c1371441eaa87a8a964e3e1885e160bcdc0f56445448cec310bc08938b782a2460b0967))
(br 98
(br 176
(br 214
(k 7 13 0x1e8d85fe1fa052c05ff9e816b070a482967a4c856a0878b58370e9aa82d60e07e1f5ed101ff65af414b17111cc03a08d86e7a27898f83609682227a621b8f442258833302167683cc21e81fce1b2233a274447f41109d37114b03b1a65957cc4f08d9d11372ff28d3251a841cc20df3c0f290746e76222e1f8f4d9730923)
(br 184
(k 7 11 0xb611645798b5634ad4f32741fdaf28ed59444489d5940ed7d6838ca5d1d6825d89d6848333f9254a2ad1d08d840b1448c134b3904c130e9182cbc9f3049e1301f2d63b5a0efe1e82e220b13cc7305c75946c979849181ffc51fc7)
(k 7 12 0xe61b18c441c4601c1e4603ebc1bf386e72fe2296568461363046720d8f41f1c7c028261bed0700bd6461b85826319b8f92a09d692a36d06b5fc4095e3a0ec6623581f5119507ce43910e821bd52226f5e098dc7d8c2784c6e3e14816088ba080e6f5e1e221c7d4953f90a423059b84ce5fd2d940b018130f1050bc611b6fe5e46179842c328fab041bb1828063739114b59)))
(k 6 9 0x17288376545178633fb290a5896313691e21229b80a165440c08d4dac1f6d216301bb2a1d2c84070586e594b2f7f0f05e2882e4211a2878ae896118fc261d2f0f44251457f43))
(br 90
(k 8 13 0x5e1e288840990a5c3a5e862987a611c8bd0c2a4747a375d10db48c4a95455392b4aa1e738e795379554d1c845e1606c43111d0237a475307190076ec109c055313c3289c15acce3e310f007af65015641f91fa83f23091c0e7ea4e044fd5641b8281d95a47f25ebcc45903c0b1102d1c030727284211b85b28f8030522245a3908586507f87984810ba381d8b17f83a2e220a1b80c361b82e8b1d1107531963)
(k 6 9 0x6085d030752e5e8606c45a990c44ab098f4411b1f0707a868b0f85373d1029115f56b99c436d2f32319))))))
(br 160
(br 161
(br 180
(k 8 11 0x158da090b01115050e6123b024490ca98691852b19d80a2a294ed4c2e346a8a9aaba128ae05150f72245f4da5c963d0c1b432463690e32221a96122118fbd6922c6762b464ad7f08ca30ff14c458c3417214ec5d3684c48cd3b0642db9a8d5c24df66c399a17d518c0fbca86c1f7a157851583106050dc32161b86b1865afb190bae6d89129062488c1f783570465c85b1958462c6b4a56349050ad57df19151f)
(br 110
(k 7 10 0x19cd62ae62e1f09213152d2b617150501115d99661f22a2506a58baad448738cd586c1adccac222e5b15830327689142be00caed42bb78c928b62557c123ba12a5da0a3983c40a392ac1d0ff0f92b150b)
(k 7 12 0x1f1cc2c0c8942c2da1854e719830da5b1505112b4fe0ae321ac603a036d43890c60a0b87e6753180b090f7056d0c70603d5338577f120c3b117f03c41ee6acd94ae7631f046e6118d848c8a92a23c640c478c8f8192318c092b0c85ab89708b2e3cbd0243dc230d19432539)))
(br 164
(br 186
(br 169
(k 6 9 0xdc7fde11cdc2c171c892230f05c44f430bd8ff2e90f14d9a09015b27c3e22ba5c172ccf8fb85b81669646b1716c01231ac5c2784518681182c3e4becc50ff55cb25b4109ad73)
(k 7 11 0x734b845ec110f0e415b583b2b11dc8780f6b05ee444f408996d30f29254590f6d238b6249e87459193b0925615475cc242c07844a403d7e847c1a01f5fa12dc085d1c850fd95642d085c7dc39d58742e851f92e46b172140f6ba12dc0848d859003be6df3d48c83d954bd08cd738088c4bf388ad8a2e11733))
(br 194
(k 7 11 0x438d8b60285f850ed53351142172a8d94e550b1d0664c84645b40d0cd7c7cc199d8661afe19ae9e8360296c5b9da702c0aaa12af6aa0d9aa66a23ea1ce593bbb06c16051f302c0a7e61e6e1d8aa392c81a09871b074599543858d515f84a41f537050094f7432c81e8faacea83f153873319)
(k 7 11 0xf6843d170281b970b6663d8d8c82e8da88163b121204654079b891ad1d0c858b2660a2d61bdc866b4055916c1d0b0ce371f12e423227a1ec616c3a160b61f32113d893b0c6321642ee66603c7417371030e390247418dac445c646c1bd6a1c6d05c64440f0deb41719073d0d)))
(br 176
(br 129
(k 7 11 0x6f408f8376d04c3a379b8f8ded570a1ca6cc34948a9b36d1640dd5aa6cc4707af8f8a8d2a532cd769290227a73408f92849018ad010a82847078adc94a816ba300fd81612383a232a298945321bf85fe8101910c6031105501370fd6f3b)
(br 169
(k 7 10 0xb9e87b532c843532ceaab5cc1b9fa837730d6308c095b05cc56e90c3e4f60463e632bb99cf08470f93d8121f5a2a03e4925b1cc095b7fd0a69b9126c9e60687c20253dc3d2d90e44171e86ea83e04f791157309ad01)
(k 8 11 0x23150255b0703e40e37c950e0246660081101037d0f18c60f6b110d4b02e1a3b12a1a1e19809181f149285ba9294de220fd3b0e6d6398a123179505ccc730c6d622de1a0e7a0a40414e040f00b7ce85c34011bc346f03a033a063e05c341f090a3170d049c8148b889c2d53343809181fb30d252378f928861f07dc9424444740424048e8f400e77b5bc410f4d6b9230746e290433dd54111170d071b)))
(br 179
(k 7 11 0x2889c042a1c202a202ecd01e11523730020a08dcc5ccc110340e938dc047c02a6ab786a58883a055b41a5c84b9918b8d815f0828c2de4e88115379582a399bc7b0a87f80829b825124549537a9c04ac742c1711ecc170284815055101e4c83fc2202766e05414222b975b)
(k 8 10 0xf06c0ba8998081bdfc6f27010acb62b66962e45ba73704a3b0f3d1234e2aa46e4740aa384af6258796607ed380b78583a3d2d87a5b01039d0b78d96c155bc042b2d80da115b7929e8383d0b66e3d270f5bc041bad8f43d99a03c203e402135ae62a0a15a120a128b10f1513ace15016f00acb15039e8028f80a8e2a538aa7b0a828569d6f01370015f004242b878dee70191a1091e90f25409910dc09d36f012b1d0b49)))))
(br 151
(br 129
(br 176
(k 8 12 0xde0e32a480e49b30475f530be52ca2a0391c227f08e42070f101c04074320c611bd1d24529bc3c6f47213a4a5378883a981b47084811b310c2922390d4916a540f486f07116a57f2111653b081ad070840e1081dbc079081e942103c0a980206b0ff114311c2aaf98ded622a64208d7cc53a5408393a254e50e224e9a2230306ca1a18445c89bd1d244a9d8861a1d8a41a7212b661e24595ca4379581a3908730db583b70d186ca5732106c42036f0725)
(br 164
(k 6 9 0x48781e2240c73a79d9104884b9d3809ad0a8186b1f1046540488c88795865008210d8fb8123b117f0f5501ec62386d1f70f891223e6132d79a6e020044fb471f51505)
(br 158
(k 6 8 0x128421e1d8922a214ec3c0f9092b1813958782a27054238f8049cac9644b700227250f55)
(k 8 12 0x244ab72050c656225542195e84ae140f8358c2b024bf4712328cb4a2a0a1e0fed960a98d486b53218c4d765875078a98c88124757a106ba3398381a31295cc3c73470504e13b19d5ac0a87c795929080223ab81384808e68e06b0828018a8ae4e8e336d44e025600494328044abe1284ab82b8ab289115251222a25008151f1db1939580f938358c319394ce92bb28a84e02398de420a868478f95c5473279125050f49))))
(br 125
(br 176
(br 159
(k 7 11 0x20c5889487a3f6625594de14c447a0210c2927005962ca3170a5bdfcec0f44ea9acc45957cc43043da231aa556b1153170d0653921a9847530ca5d9bc6754c35fc3d04fa2220bd0cb314b2a0e39be09dbcdfadf11254f404244a88b1f6f22c2fbe2201a2f2a7a0482909a11962c068825222691047c5dac290c4ec1a27d8de5f6e71f2125)
(k 7 12 0x2a25210424a1d892210908147089d8c78b3584b2866239092ca8122f1c287011799a19885e43a481a0d68709432f2cc43848788253a5950e8252026617865151284909181e359c82a0a9c9ce3910876097f0f18b3ead0780c388103108bfc5c38817fe73b14d46310d31c02009c80d7f03c452030e12ca0ccd61a21c54e4638497837e849781a459d8a29f0987014383))
(k 7 11 0x860cad64a0e0c494842349024652f8300e5e11a482fb2878be0c214bd0c1785f7f0f650655f0f891fc0287073b2201ece2189484c40c47ddce42219783887738780c4edfc3c871780b282a0143835501ad36be2725072100e42060a90e02448540c3d23c8432d1a14aad60241afe15870f8317))
(br 121
(br 164
(k 7 11 0x640fd0502b91e907eb582a08dac43327239c541183f5ac3b219908407ef38f8e93b2b0348c3fc3c3981fad644908780fd3b068c838af50868ca8515401050feca3316762207801150503c7219808c8010e6321e27b7f502b160282322027fa00842ba152943032fe0ce38567f2ea5c231901650210f170d61f22058909)
(br 176
(k 7 11 0x25111cc24090080fe989d856724286029cac38790e72420483445a64b3090f1384a404cc8c129d97a120250c621a055940486a98782e1192424041413896540083594cc329fcec530d12b58d50ec1346222942f42094ccd7461a4604835cc06d287e85ea98a6c676298694a1728c657309252107)
(k 7 11 0x1121501c1447a18620bb5828054a43dc178f433906ba305296848f09dacacd51cdac5c1c944284a632a329430a1882e18c887ba3c950c1594b4217250701ef1214ccad636c78a91e0c75c3dc9429c686b3b8b3346da51f63050f0ac0a009272b23094cd328943fc010049424143d243b0481e17230021e062aa1721250767)))
(br 161
(br 101
(k 7 10 0x5471514a811f2500a2bb328c5702127081a2517d45595814331613460ca0a2a04c4862048c92979181e41848320cc18197f430d0140c849c9aa1e2260d1c54031186b0f1ac9519470510cae35af8ce6b270243e0d19072517)
(k 7 10 0x2bb311c942b01444ec178289807fca878662209464bc8c19218aa0fe76ca330607954319d8764a320e218542f24664d64a22c44620553ec8152cc8f87828051f01444038f8ae06ac4487a84430785404ddad494ac150d60e4797928cacd0569453090f0508b292506ecaa50d116a59922c44ec068788ff45203091923a3))
(k 7 12 0x2a0b061784c61094bc8c648302711090b865430346f889ac24948c642504813062f00f9090f8a812488f92a48178f8a8942500b2a94699282b079a4485e2a2481a324a1fc83366296980c04248c0040f90692838c8890a879a603e52212111f9010d602154783170573)))))
(br 163
(br 161
(br 173
(k 5 6 0x4691029570b2b017da3f36c8c142b27ea44b0560c870aa1e782941235b)
(br 180
(k 7 10 0x8d6c161182c3113b56565588ad82ab59e84911b5ad9feca80b88a5804959ebbc3f0b888280a24954e3249553ecac2dbc0519c2a160560c0a2308d3e163e202d1c18ad848da232a2d92c0bc4c18923f0519c8c232a858fbd0824ad93aaa6223076295b0b1b)
(k 7 11 0x7fa18d0ad8ab955096a2d5ac375aaf8ca875358a8ea4ade04a053b155ad0b288811856172abe221817b9028a84e8321be8ae4325a101618a1a0d542e367209c1484c9c50a0ba92828b72b89df40295d04942c95128b32fa7f83e44aea128559415129f49d2c259720515898347)))
(br 173
(k 6 10 0x3610c548311c4ad9de2c8d9f80b5902dbdacc19d8b6fa16c0aca0292c1b0ed6e0d64541b1c656162585611835b8937062360560c830550cac3ea18fb1225315b97)
(br 164
(k 6 10 0x38c442c0b03b28bd888090f03815ab11953d3fd039e30e574088999dec390b2b11f70f153da1087339c83d2eba07837897de30760d5916e25442c8782e5939151b)
(k 8 12 0x7a4a1bd2a7a0b02c96361e1986c09444120f03cc4f654023432a1e07c761e6e1604e761e1e928384e1e92a5b386e0c4e433073d4b81eca896df121bd5c57b52575005b7a5d5c946b1bd2c07b9ea5cc6243c0b03c141b0dd6c1c070785b0515b101ecaad8380f16b0556c15a4055ec5b0f050587a1aca46c1eb59983ab81139038de1e474b270367e0660eb72e3a9222a06c3c1b093102207336b0110f03ca82207335b3d437d))))
(br 169
(br 121
(br 159
(k 7 10 0x138de1e1bc050c378358c024b09c0d009d5bc95242341ac632c48787589431d452378992908a55314c376506b188606a98113b04b28086ea84441a5210898220fd33251929437cd0cc6f6a398131bf0add3819570654c19430d7d)
(br 180
(k 8 12 0x98ddec633294c640f935912599105966d191c38a90e0a835940449f5419871ac230bc38a80d870541aca3ef4651801273a4561ccb223181211d56f45054290a928250683e2ab2a506e4e22c3fd22b9a1fe057a48d18ba84a48972b088c43f0bc383107b9283ec67d9f01ac67d1f40f7271550edb122f8c64e4a52058173fd914a8934605c45bc4c7d08c2f126e0b892de1185e1c0f707d8c94090243e5ea1acdd8f248fb183e310d651521)
(br 89
(k 7 10 0x4a2f4941aca1187716090129443091284faafa1362701194550c06b18ca2a37859e13299808c8de0c8090127e17d450156f72545d0c318a8262925054dd03e42e86a1190d6521224ca0ca6602a240825ec530cd64c605212ca04a983eac53850d640464298494289e70045c708c96c9139591583)
(br 82
(k 7 9 0xca242448e0c914506484541513865f41cd42ea92096441a3203e5222b06119cc2318adbebd823195ce44e16abe8198e653223208d0c0f908e454c560c0c8682a43a1c885313f0bea282a098ca2aff20af48157d754901)
(k 7 12 0x20c0f948a28c66d2115086522990f35f48909123831461f291451cf46422a11447ce171af35f42503f41f03f4ec8c64148ddcc370cb234e1b82b23ce175b3343f41d998dc524706244fb42489f4488fb34568c2cea99a59e102a191f6533450199)))))
(k 8 11 0x1b87f83337db0840d1a64efa6e185ac0215a852455cc0fb9245420f69970242068920568d143c248ac184207a99aa4efa6e161594434c090a5c01fe761e56070277d6961375b011450227fa08b790f7881510a4dc348443fc7fa42b6129f4370040d6508ed2238f92998c8c6890dc043191c343290ca46e02321228602569c8121e1ad4c35f0c4a38ac181509238e16b558250af08fc8881fd52d8472b6bcd01e3f213865d425030ef6d111543217317))
(k 8 13 0x1b38fb996c0ac7c5260f1cc451f159cc18b645073d04e7a0d6e6362d88c32f3c7dc6c266f01a0fb94c6506cf8894b59e8c813a587e0e360641c967ace09c47190304e2d9ac65cc1c1900427670040e327a46660882ae61cc7c22060a91c5f1387a58092906434b633c22527a088194309732315d3625db91e1d8366d0c3d2d875a11d53686e6be044f46b33b9852b64e06f7c1d87d9c662995ca6841b4a9ce95334319072125)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (132, true), (146, false), (138, false), (156, true), (154, false), (148, false), (133, false), (166, false), (135, false), (147, false), (127, false), (157, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x1040001100000000000000000000000000000000, 0x40241c04a080000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (132, true), (146, false), (138, false), (156, false), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40001100010000000000000000000000000000, 0x1004040000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.result

import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 7 of the center.
When several splits qualify, prefer the interval from 85 through 193.
The branching certificates have 26975 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 159 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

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
def choices : Nat := 0x83e0c14421f6120ac4de2200d3a03cee0c84420fc81b8df0ef14c00301c1106deefa763e442ff78059e83317bcdb62b0eb99d4f5478c5cadc13bade48d128d058326e8905ade4421dd223680e476e4769b86a2e6d17888d21d0e1a82a73b2dc4d96fb39a679702388e896b0c098b9708f0fe3e281d8a636272996ed72290486c824a04f6404e159923f389ddaac5631ad84d85f12c84ca31928ae375c2fd367c32b458ea04f3317848539747a6060264d0c4523350459399e8b66760b0cbe465e990b0b23497134b12a9d556ba67988e89f291509aa14bac15cbb289b53ab527ad15aaf30968ccaa59a8d44b6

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
theorem closed0 : ClosedState (140 - 8) 279 (0x20050000900008000000000000000000000000000, 0x8408001241000000000000000000000000000000) :=
  (br 164
(br 90
(br 97
(k 8 13 0x9f4c9d47e379546e99190704200e58270a565f6158ea4f90bcac17858c97d95e13e646d41cb404cdc3b03cc80ede27d54055c13053a4a72a97e4d1c4becc04a72167c0cb31d41dbc443695866ea0f9e9321f13210739206607996f1cb798076fab00699335d8e40eaa158063e215f7866bba53719170661f53d0ccfc3332c830a00929327d211907d41f5e302d021f5511795b080f644bec3b03ccab8960b110960b992c9080233058cb558de7daa2f2fb2c81f533991997)
(k 7 11 0x13446fc2b9e8032b27c9d44d3d1114b5e750169a7a322e184acea1acc2ae7abe099069f25f865d22f75590161f56b02d4a5a042da1600534c74a1987cc62b3d17294b9179442d8459973f))
(br 123
(k 4 6 0x42b20ad5c421e1640c030f19076030b1d)
(br 79
(br 162
(k 7 11 0x390e83b3e760eb6c649d9546f3e0eca0e85f30ad9474ec7536c741c2fbd8bf3e2706013321f3d0fc058cd543c4c8417f84f959831647404551c416388ed9c780b7d9f354330f0bedca3a2a96a0b178b6cd65bc44994181cde601eac90f0ff9caa83faf02c3cd71d3719)
(br 82
(k 7 10 0xf8781e07d59583687c843c4c1669c453e40f75044db08ab80fdab884ab110b0f879e8de3683805ccaadb4553d390f43685879b8c962971e86b25934f52e3e200594aa112b9b60f4e1f1d)
(k 7 11 0x7b681e7a1f0b36c6dc78841d010f4da37190b0e3b6d50743bdb1087a32167336009d2155071e199910732510109a7a4216120880fb60e8f426079901f130f3a8167a420f5346d1e87a1d3b0b016301dcf6b25cb56a169d52e594b07219370b4040fd9c9336abfa145845a1ddaf2832131f8ec3f262cb6c3a197d0b5d)))
(br 68
(k 7 11 0x1d42fdd077481e0bd45e1e0e1742d2f0f571f056210f2687ed6c602d07032f55a92e9b144b574079697a58510f419c74bdb0612b63b28034719590df9a099a56a256304842190307aae0fb3e263d210ac7a0a4b8c9c84acd31c2603b52f0f0b)
(br 57
(k 7 11 0x32c0e318ba3897a581e160592dbcad4b9f98887e3d050970f750fc970f130c60785cc81e3e7a423580bc843cf6b41787b6e5c058498cba6d8613d0f2f6fb571d4030f165ac078fdb40f3d0fcb20f036105e1e599719)
(k 8 12 0xcb0380dc767cec12904023aaa749046e208dd64be1b9a45d17d3ed83b2807651f8de263d00276411d0500765db17cc1f23c0e06cab25f0dd4adb3f0bb6a07d2c2cef5387cbc760c031547441a0b2caac6175bc1d43d540c1c44bd954d2a5371903e5a0fcb8e275bf2f98e2b05a06ea1f591ad5a0fcb9f85e3d1c42f4b0307a032fa70f5b641a08f8e80747e961612168bd471b5030de7d4b5d07e16c605a3f0b0fdc76c48a5ac8e24b1d2f3f92f1))))))
(br 184
(br 109
(br 178
(k 8 15 0x3d71264d10ab7804d606c0620c1faca1164a0d09bc6583f7bd822a8a104021e0aced2e00d3ed83ee8a03d1c07e9db2cac0dc6d44d88ad75ae8a6942d620b2c7635d3b89781165818b3113d105972e275ba96d72285659711660259ed9663604cb342836a76105972265907bc5436d94ec834122f2c7c2c2b9d80f6632a0b2ccb912cd964159105ba6f38a284165c88a801b29d90682cb1f35)
(br 123
(k 5 9 0x268d80cbc5483c0737eb8079d8459715149d4b5d0ca010c74bd71b3b01f6a4b030b)
(br 200
(k 6 13 0x345b51780601a2ea8821d80c69159105a7615ef0720900a58ff5ca17b48aa0186cec69412d18cb51f74d8a89b4b7d1f0b03e4fa018a803209685415cea2c3e4e37d1f35)
(br 79
(k 7 11 0x4181ee0e027067ade60f412378a82836378a90aa907e81801b91583f4f403378069c441aed83d980203548ea570f39c0e091b215520107e894127aaa00cac0101879722b3d2cc0a0c732ca1fa1aabed90647e87cd9366274bc6b0a216e4b20e2e8d49d2f571b3b)
(k 7 11 0x1c69b25c4a3ee8a2740b369638b181f70f389c60345d5132634f50783ee25049333696162c8146b1f10f819752b8554103acd39784bcc98d042b4c98cec3b03b5174064bb4815455a882c60901c4a0407c242c5e26cfc0f8542e75752c99208f4064b8f40722379042a1752cf407de01b6c7a73a04d2823e00d8c412fa73f32f1)))))
(br 99
(k 7 12 0x3d0c8b84d213f00e9f20888432573d1fed8032b175d4554f959020bf87cb75407ec569bba25ba5c4bce31c63f8fa97ee9c4bd4269c97471030cbb64d49b50b4691ceb81fb9018bc03304e47dc0fdca4da8071db28262b570ac26221584c84110055457cb191fb0b0040059232aacb00482222a90bf92c570c84c5a2b0b0d0f)
(br 119
(k 6 11 0x389e8b8fc4505c480ed842c6f541b0162e7a9a016367603044f43e03844652b9d95644038d9aa234e044043b1b250ea766ad38e235059e916b91f210f)
(br 104
(k 7 10 0xbc46fc4f93a8145c018c94a0b0385484fc1917e1a360d884fe241e8b85e7502492aee90346a49071b4d0fc3600b360d4b039050d1f3d5f017838dd784110a4d8c0749daba811bfe959)
(k 8 12 0x70b02c710680305c7e1b0634ad4bc2c6d844500e5e4906b8d781f5d00cbd40ad944119591f8580052f6c83bf2b1f86a38e22284b2fc320e1aba0d97b485e450c3070d5db5750e21c80c3e5baa18c96e25e18c92e221158e2976a31d2c0bf778c7c49018397a82f6117a8d9712b0e47ec2b1698e7615b687c3f76a161741272093bb236ae300fc68e7181c89c8da968558885ff9608955970a5f66cb084218c73562255172b0d0f)))))
(br 179
(br 104
(k 8 14 0x204bd858612d025f7e27c893246d4010daf13eaac23600c1f30080c3445d45c1b9dc64550be9c6cb30a909f8327507c030a8ed84bf751b0ee37192943e421b3f8909f275171d43e36179fa68190961f2f1baf1f96a932ebaac8051b06d267ebe007b22e1c82e4b033956e71494507f9e4db3d14172d2752d749d124fc49172582e4b248f85817258ee1b49a72758a3f1f2f1d)
(br 124
(br 93
(k 7 12 0xbd4718197e19010d0511ff278818399b24da80c819047fd6a178ae432021a8a07d8658b0d363a8a5f8752cbf2f505d867182ec32f19f03d87aa2f91c7f7e1a03d5465740c8443c7f4a078362ec306c3a0b8843cfed8a4b80c441f3f2f)
(br 109
(k 7 12 0x19fae967103d2f6a2f0764161083229b1da5ed42c1628fd63f0bae80241390b53616ea82c47cf030fcbc928a1ae96bab517817035a962728fc4fcc2eba1f9792514451fa758a490b1f)
(k 7 12 0x4727c9f650021a0a571bc6f372aacc4447209b4843c1beac0bafcfec8e6e0dcfa06da1fdaa878c8e215cec21372fd544e9b832aa5fa124ec01248b4342b564ea08d50d018065e491f0f0540d01aa8068220c04f617b4924ed846c179154b5e658fec0fa8a8932f5625886cc5d24996060d178f8785ea085842c610d0dc651c2106e8303196d3f)))
(br 109
(br 84
(k 7 13 0x5d0761f0b61354030b03d775c07808e5320b8182e0187c638a80c3e1e17914b858c69b6a02daa720b8196e25349861e6196372be30dafca2eba2f450448e912282e07b6cc11b20c88a80fb711d3aee171f35)
(br 204
(k 6 10 0x15402cf01f6a66126d40fdab5cbd341b3b8040601c885eb2150bc7cd46b962970fdc8b80187e452f721e0eed4c2350540648adec75cb91f4b0b)
(k 8 14 0x278a29ca12e7dc6d401805c49ac62f01e5f0ba2ae82383c8ae36a3897a4815350581f117450ba2f451aa7986a4a1ba8a3e32e092690bb51a9aa0b396d417354591034e8b9515740f24858bc7c05b188a0b03037b766a7cd201450059a96ba2f2d45e1a4fe4b5a10b02cdc0bcb49efb902789c59e068baa15cdea1fb5c3e7444f59b08fa39e4d9739e96ba258066b8adc9723e166085c922689a49d11f35e7)))
(k 7 14 0x1d47e3a8ff54751fa681708ba82232956444c55c89f8151f92835ab1dc889a2da71b07f66421e049bf4f9db0ba2f7559026ae2e80ca7558dd259417aadd444379b806aa322ef381a07d775a25efa17d5641110898429f200df4641175b904211133a8bf3fb3a8c968794a6d1ba4b0fe89561fb91741a2f2d0f3f97))))
(br 119
(br 199
(k 7 12 0x7a1e828c275184eb1201676c275d5268d8c6d50c67a9a7e102691b3bddcec098b85e920600493de7a1796e770b925169c1de042e49350f69f378044c4a7724a284a8904c5cb9490b1f1d)
(k 7 14 0x2a46eba03115dc7445309d46c0844c7c4f8881831b2808e4ec390198c540b17a48781e858b8fc0b8912406028099d956452e07c4c86e45e161e80c2a1f07c8400c2a17722d91350f02e910bc7c2a6a179242ac8878b10fc28ab222e6d66c5c2c74124f4109e83c058c3d35092213d1ec0221248d9783a0f0b4d7d))
(br 199
(br 81
(k 7 10 0xea018e80e81bd83a720c6caea058e809d85d01bd8ba035f40e7c5d08e6e06de2e80c470d01133543ea5ae834752f074b91799f8584856133a8c134809bc6c0d2392f145e50de013f95b817821f23a820bc0d4a0ed96411d0b49)
(br 107
(k 3 4 0x8e0db08fc3f75)
(k 8 14 0x9700636c215a383b1ecde068a20cb8e82b0316586bf0ea097e570e865dc01378dba85e0eae8563f0ded5679240c823a8a25c763a16208013db09d8dc88239b81855030344e7c11c0c4c0e819d83a0b097b0741d030776f2c1b848239bbd8186e0ff8dccc032ee6b78c8d200c767cde8200b1b61238963a753b0cc17b1b8818eb2e239d434040d6d914752f09b4b1fa385a4f781d80c6d849722d78bf0c8184c453f4701a063192d748a2f751fb)))
(br 204
(br 102
(k 7 12 0x765769814bc0cb08b4db0ca58514db09fa38d94b0145e615a96824da8e4552e2440a561a2fdd1845606da85f63f722a832066385d2e263f61e1845eb5b90bc248adaee8150f9583b39b52d31c3b01d99363e278a6c3e7e00657729b474b1d)
(k 7 11 0x6b0921f6a0494a92108664b19032f504c71879d5fc0eb0b582d6787832ea044762e33f5d6aee3a96ba3a8099247c3c1908ba97a836611f81f4b1d6b2f02b473a82f1b15464c30f92c4c132b0f2fb0fc2b17ba8c62d0fc06088dc4cbb552b0f170ac6c87edba561ec22fc561e4b970d))
(br 178
(k 7 13 0x9704f5151d8eb8ed83e6013786f154b8edc43c6f4d9c516d4258797a8130f11cfc35a58c51f74da28776a658f8e858362fd1c01df822261e56239f8b90ca2ba86806dd8423e1e2087c43e3a628fc6911752f)
(br 217
(k 7 11 0xa8260854f6573b6101c8c84d04ac41045541117de580a130c6bb60808e594ef1c3c111d81137045542fbcb1a4ef1ccb194ec7c030f8de65cf9fc9976e32e7cd2ee1ce0a08e8008abb82ecfafe58cd0080d04212f8aaa81dc52f9d92e0086801550315c63011500f65393b1175)
(br 230
(k 6 9 0x473703196f12d6a1db18de063483a75712f0ac7e17ba85760878986809ae0e82cb56a4b12ce20b0304c34540ed75b6ae03f55b6420061faa2ec0c740ddb1106e22cb1939)
(k 7 15 0x54650c95c0c9b8558c3f3a86434043b19432821763a22652b86404e49f668d257010ae0a2a0a86960b2808e4ec054f86eae261beac6e1bc6f3e1f91ce58cb7a809f150ddbcbc4ee8a3a0f91cc20f0b5d0162a01631322a0cbd8333e10865bc0c22ea80ec5c7515740b8e83c7e1672065ecde1d844e41d879d404bc15032f66f4f8183fe720ac3cea1701e663961010de5))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 8) 279 (0x50000900008000000000000000000000000000, 0x20008001041000000000000000000000000000000) :=
  (br 157
(br 154
(br 179
(br 153
(k 7 11 0x842e57e18784d4498e1c3b03e732461e05ca2458701787575587efc899244b08174d44c39561f3a17b549a6eb3cc96137cb43d4c176a8d62f2eb18a715c5dbcca7ab1b8794213048de061995c8e24fc8702d857529cdf0e61451d4c3260b4dc61ab0f5f)
(br 113
(k 7 14 0x3bb2b269c26d3ef8ae02f421a4281b78c9030030a234e6205dbea17713e0f9bd9bede1a463781a025a9b6f65b80bb85e134f5607c7f6ca64ce8b1ab0f87f6ab0fb28bfea70fef9f88a172c8a3378f88dfdea70f113703c2ac5dfccef02487bc7fab9a53e3e206d3ba87c896a934c30f3fb650bdc1f2ab27e9863fb0feeac4d1f659d3b)
(br 97
(br 225
(k 7 11 0x1369c570e70a028fb78134f56689dc5f9685e6852844c5c34b70fe41fe0f70903fc4c17771f0e26f0f50ce840d541323d79425931648a1f29c1fe549a7887d859851657fc3f32f3c908ce5b701998d2a71821ea06324427fede1648ba20d0fdbb99b85a2f923d5407cc3de3d5c6487a8dc2fbbb2cf8650f70bccfcc658708c0f70185693b)
(k 7 13 0x14f56044ff207df7a9eac0997e8fcbdcdc0ce08c92fda7348ab9f34b29d8a7ab142ee0088c261aa7067422cc681aa80f8807dea72fd7f5027a211ba2bfeff22a9bfbd4f560fc02c697e8197b80a3e6e2fa855ab3af588fa746992d2552fd3b85017551f1ba134e1d43dc552fd3b57))
(k 8 11 0x14cee1c27e93a1ee763a1d50e76164bddbe24d582fd6f9dc394e1b7428d550336c7f6533b7585bf36c5e61304c7411989be653b872e4db36d7e4bcc26098e88d03dd948da13b870f90d2b511aa8d2b911c7b87607faa898451a8b814ea3a29cde622b9a4a18d3b87851f0850d2140dbc752bd38a12353d5836e35d40c6d8187c95d5417f58b25fa2a97f6c1d6dab97e60eea7c532fd08bf5617cb25fa48ed9920f7eb550f93b61))))
(br 173
(br 116
(k 8 11 0x5f6534e224c56e23880e8fbdeea2ea81587e38710f172f513d493b9229b23ebda597f367101ec71b6f64c07e38747f74d4075c43dec80534b2562cdec0ddee7c774e2b745049197071c0cc70fc45c7c32d69b406e230404c70b8f9b7740dc7cc8af6230a19fc1032dcae3ee080e887da8620fc48d2b0f17e9a5f4f300c2a8f81f56022f83e07dd94ac3d1746f44f74c856656fd18c1f707d943c0c6ea69ba1e8a318571bd787b37bd4d1ca3ee00795343d510fd9170d)
(br 130
(k 7 11 0x4f83e87a90a7c8c2b9da9459ab93e766a4a3881d87d584a3e2881f56168fa7d8e3de6a38d28d626cf4769a07cb4d4e21ea022aacce62a8ab6602196cc1f55570029a369a8b336f1ad5fdc8d5589a169a8f87a8355db77d7b)
(br 109
(k 6 9 0x6e3e80554764e8fecc7d0f406f41a9e80c9f2a9d8781dc79ecdc1aa498202aa3e117bc6f879de5fa7612cbf57e0f3d0773adf458ff617551f57)
(br 95
(k 6 8 0x15abf0c4315717d130a3e2fb683690eaa24bf7a06f0b8e1bd68428d035543d97fcbddde1f37bd0f)
(k 8 11 0x1543db288754011f5ee24455f0246a63af986e63958aa1ff0a6a96671b75f4015535bd0f10f122897ae60cabf27e22287f8ba682a87fa145c4687e26eca8b05d56f43d5c59c39ac3b10b6af4bd591242ebebd85b8fafd8ec06241697d8578e35d742aa788aa027d35bd0f024175ebd96ee61743c9a10b8e1e3da3ef4d5f460a481f1e766e1885faaf04ab52f1f17156f48b1fc4845d98027b55bd0f574b)))))
(br 167
(br 81
(k 7 10 0x15d0642121547cc1f30ce1484df0dc7ff66577b230ac2bb2a7d8833f0769f6cb4a0d47cc8a664683aae120de350637ab85687b37b252841ac2e3833851555c5c55178dd55351d4901f4a05d341e7e22b93f4830bb2ce85f25987caf869830aedb1a3d82467667e5b9a469c1019c28b87875fd40b8670a1e0b8e9d8ae2b9798ac3385755501)
(k 8 14 0x21c7a0f99a23d024ecbc742b18cf50e0ed54223a0b376ea0d58cf4250ec046b978b26a923b0a06a1cab538ec74630e9eabdf8ab5dec966f6092d4170d333546399aa811556a8f4333b055332fb0b86bfc8f88465aa48667a17c8020be1525542f0058dc4efbc0b9dd2801851565701635d8c985046cc49571da70f0ec0b9d8c55c17372242f4dbb0a50d173303c0044b562e9a6b63af07b632302e6e575d8cc94253495d76331946938ce97c333f63016d))
(br 170
(br 122
(k 6 7 0xb7532eca65ea0eb58378d2b8552f4dc3d4c551d8e9a8fa0e83e847d186866c6d0f9694225dd4b)
(k 8 11 0x1aaa8e89a8917add825bb11e1f575d97a8ae2a8e9a9fc8532d3883e5dec85a3e25ea6082e96bb01f50f613312d77b21b320af66553d3684b16e09d808d98aeaa7a46b682f91ff99b04ecd42aabaec171341f10fbd2ccfabf03e21fbac2661a02136f40bd7a5807a26347c10dba5e095a2fe9e241e21cbed06268b9852c5e9ff8bdbf17a9a0fdd8d1f5701b122866c4a9b761546455598884d4ed997edd573b1d2f))
(br 176
(k 7 10 0x1a4b38b2ec350041f3450d332ad8c0ddcc334d851f211466f3d18c633d368c8db1a62326ccaf14b570b062eecc1fc968ca5f3831e0bdc3f662e88cdacb3e36accc1185b7240445c3cc27e627eaecc6371cc93830a421743f93552e094ac634b8cce342e914d445331161ea331f103c3a330741e1ea14cfe586440f9998a1850f51f573b)
(br 182
(br 171
(k 8 12 0x326cc349ac28aab33ff1bab58503d4c16b48853552b26dc0797a2455b7f8be4bd43d52cb31dc13242f52687a81f4b763880f57f5e482f4d359c43d471a52ac55b4c280f534c28f8ea0f7558782d696d35630c14b3897a8fa1f4fe582b7d13880f3f124adc5f07e0ee9a89f63e8bfd763ea48c2afb74fd15576490bc455af3b73ff0abe56ff345f706d40ca154be766143d5e2e2f86d2b0f610d33)
(k 7 10 0x2cc851a18c630d18cf4c4bb0cdf4de1ffaa846b0b18cecc0c441ffb7c840e9a8e2c67a18c645f2683ec642da5286f0fb3886d2169630aab317f8a2fa222145c6d6106d852f9134ffef484cc333d88931c9570d23))
(k 6 10 0x6e1bbdb786664e0812cfccdc0e8b83a7f2aebb0f51740fe6147cd7063cec37478693b1e8c8375321085ab03ccdc440fb183e4533217b23)))))))
(br 119
(br 97
(br 55
(br 171
(k 6 11 0x138d1084fa7dd481242465dc78bf4fd0700f925db2b689f65004632303d48137d21df1ec92232363c2347b488fdf45a342322e3dfefbd5c131ae2f760bd340e969adf8027f0585)
(k 7 11 0x38180b19908fe2235d6a2a0e024540703bbdf02a03071760b1501de8090990a34f5bcc09344440988c84138d2f50a227a0255c2504908ca015fc54e3409b183f30ff5d37c0f55bf781ea020fcd4c17df0ff35070161bc3ec1cd43f36301c138501cfcd7aba222b56002135211ea6122509c69563f891a9fb5207b91e05c3fe7eac0b8143fd5c170f3df0ae1205d5c8c0f303c9076d))
(br 95
(k 7 10 0x16ac54060884cdc053b00e4526b7ed383b1b55c1442d58df26e225e82a3bab36c69584288bfd8c30721445be4850ed5ca347b6c692813030fcc03bbdf17eff68d0de2e62b179afcfccdc0fd9f99d97e179afe3426979afcfcc1fb05ab21)
(br 85
(k 6 11 0x5e4a2b37d66421280e4209844030742803d52112cf997b82a030eec6038500cafbc199e84d631501c0c7ec6198f54634da7)
(k 8 12 0x1c5cec07a700ea24d2503a7f006a45c0b8d2ec84d56b86a9a0e29c1cb90b2ec660b510d534108984a01039d9aaeec6ca7f6128847f1304aef4e0981633213d03a26212b8a8ca5735dbc409be93e460942e3c5cee2c2f6a83a2f6aee85b96ea9fd82f2ff0be7c851582966371deaa883b4fb08c133d0161d5d1527c0e063d9dc280985cfafc5e0edc40333d5210e3ab4fae03cc844a0bcc7a34e1511e5e7a6a88c0b8f3b4d11))))
(br 109
(k 6 11 0x2826622a189e9169d299d80708d58260b889b85eed3b00b9d9ace8fc0bcd49a2e4911b309a17a9e88f55efc0ae8115538390a2356310fe0111b322c1ad595e7457533b61)
(br 100
(k 7 10 0x4cbd4c09979f9e817e896762ea125dac67b7e1220e170132f530bc1e061c810b9eb6849b5076fe589b4173bbb2f1242f170b03dd90b42c5e2eed63af0127e124bddb7e099da12ae179241216368f4cc2504dd85339c98b12f3f07bd)
(k 7 11 0x5a1b4044a6a711b55ed621efc4ec3b682c5f6d42ebc0a80c83230b00a91237161171ac08cf585c4fd8c05f3b0eda1b4d6712faf1c4910bc6d83170b615fc48c3145127ee2618cc6163351b4ab2fcec39e34940edac21748bce17c0bb4c3094127ebf21bd5302b8a80eda1b5944276c2a20064fa84540489594ed8545cc29de80351afc30bd5))))
(br 175
(br 129
(br 90
(br 77
(k 6 10 0x5f81e266a85813103ab7ea6048942cdc1180c24a33479c4c230162404cc0094e2419848d202250fbb03fa44f8bdaa4f8bfdab7e34accb38d050f7f)
(br 98
(k 5 9 0x26078bf0fe75303c0fe70b04b298bcc3efcdd7307002b3d208cbfd10f33)
(k 8 13 0xb82ee601d66fc03acb080107269ac167e6a82e179fa687f01eacbcc0aa341cfe2619936ec854892c143c7d42eb4a8c612f703d7e3597985e6af0b2fec29fe30b9e48a5649ab52fe05848616528c14018243fc1ff558d5283be8fe1247cc55348ff82a7d0fce868c1e041c43dfc0f9b894e7db727da41c04d14488c92091168ccd44bf07fc1230c5f62f34887cfabe8555b87a788a32f22c09524fb749fc0ffdb93ed22443c3ec1c040f269ac250b732d)))
(br 162
(k 7 10 0x11afa50c786614c2f9c0ac97dede5083ce8cdc4c336a82aa33263d144fbea3c2dfc4f97c8b54e0799021ea2a01ea339ede059760f3cf13e1ea3f75ab5be80b359f86ea61f502d46841c3f8de7d07b50850ff079838d7761ea3301)
(k 8 11 0x6b2f2e85e5d2d146092f2ea885d0f0bdc4ac0bc3ecb73797ba78896e6333526c1febcbdc41d3f9687f32402125e3faee8d384d05a4824ba379f4bc09a70b28a0b124122f4d05e9ee415307c4495bf78261e66a6f622288baa2c514169203a9e2736f7685fa490b85807b87981f6e0e026a0c2a2b227e457e0052c143c352c5143ea079d2c742dd55d150fe5e06e5ea60bb11ce163305e1ed57f51009879ba98cc131d353d)))
(br 124
(br 113
(k 6 9 0x8afe2299ea8562d2f516225818389b5aa2dd88a42a0c0ee2fe5e0020f17ee8385e0fbb05f61e661a05e1e1a6b63)
(br 97
(k 7 12 0x19eba18dc6d4052f56a876032f08206bfab085fe258cb557cc3f1729f4747296afa73df070ba2a319d8f60141c04340f503852d00ac202f32fb0d5c8bcbfc632ecbc6433d55f30ba2a59aec26063a2ef240d7d00ccca70a966410301852b)
(k 7 11 0x428a341a15fdd47b048f6092fd1d18eb206ba8c73abea0cec491fcec54be82a0f622841c36ac142060e7f7508c1aa7174022b560cc040324bf9dc28c619806c60202f742449538ba2a02544eca1037fb30c6f6a30ccc6021184942152348d51d081892833b7f4161)))
(br 109
(br 97
(k 7 11 0xaa9f445c8026f5269f74454d4a7018a9079c2922bf618c62fbe2a5a5486a1fe3195691358500a761a8a95918167785b4e5e16ae84a1d97d9141315358f0f42a08b67a2563469c06136d5aa5d152d1ba8a409660f3011535a3)
(k 7 12 0x1a8d2e71723c2a7f4b23c331a80c085e2c854d5244b0d5cad211ee26b2f0065f6590a9aa4c2875310f45b83baaa8a9009881eac3fba8ec0d4fc43fc7afe8b1077d170164693570a188ef8f090c7920b926147fe021fa741f153ebbfd9b09461263d46fe079b245f24c29567fe0217c934612822c9df4e174b44b2ff83ccd4540611a8ca907b1e9))
(br 159
(k 7 12 0x13630251a405d58c00493a2150b4345503750785208c60381615a6b18b97636c34060e00b196d786f03e50a2ac62f84195544f416b89ae9cef0305c558c0431d58aa2a8195255150f9154349ed46840603ed54d22a579aadb75a7850761)
(k 7 12 0x18dc4b30b016c635150436600816ff0a7a024ccfe762a8171654bf80f333fba4c6020edd2f60584828c88798c05fd405848c60259905fe0c5501ff5f560e058c602286ac1cd92282dfe1434af2982cafbb74816e91dc02c6461b9d43a87c82a0548e16ad8475196fc9bd20961a9a258bc0fa9443475b11763af076b)))))
(br 182
(br 84
(br 159
(k 7 11 0x2595c579852c7e1618644aa059f8383e038b82f07acca589907814d15e57cc9d81f875eae80f3070318257a91a5ec752fe1c1c3624530f805531521a5d1f5736c1f05075f0827603ecd4ba2a228185f99d1f97c7c746b06a3e3a0d47c5f6d75096175e0288c69416163)
(br 129
(k 7 12 0x5f1bd4e1f607993f821ea0e061d31f1a211da895760c182a7d4d83486aa9f43fc34be8690f74c8aaf88843497d3838485fb0350f9f1506aa8410f32c43dc0fb4f87f8380e552983b3b06261bc821a3eb681f60387a8182f80ecb5ea9620cffcfe571951a32c18bf21ee0ebe237c1c8403ef93a3f5f9851505)
(br 124
(k 7 10 0x4d54834115442050bcba0fbe18ddc2f509a70247702ae807da859c58c54b73893a2bda4bd6640fabcbd4241f3083d740b03dc58cec3181c3d47f0580ec6e206079840f3087d84fb7b308be22f548838ab1ea3095e0e1f76a0eea43b11bd8c2830937c095501f70a0f93b20c0a820ed20243b61c11555c0be8d7c441aa8ff8aaab0fb07b70d)
(k 7 13 0x510d590343c2c1f7319a8be74ac89a02e1442c646006c2af0fdd2ce9578b88d07ec3d5b4fd8caf4d2bd64be0ed6019540a305049d2fd985e5d304d614ec1315226aa20829922cc54d5de8cdf20c0a59bb8a8319ac29d9185d428b7ab610ffa3fbdf0f748b7079e8a08a81e64a0d04ece920818559d1f8755d5f1f071d))))
(br 77
(br 124
(k 7 11 0x4217828824189aa85502898d2b741df0c6ee09a7096b55d1c58c5405b8c0b3fd0f51985e18b1b8818ea024c3ba30b787d807dd4eeda87191d4825a45482704090c6a55edc30b1b88131a45f24641831041423188776f01506475641d98ee4189aab7a8aab3379f40c17ddf9d4850f04c1305bddf330d)
(k 8 11 0x8207b6828b3558a9b4841a802a88786999d8ae0e2c67eda1358ebc3306a71a33e88d8c2b8825705355f61311040a771dca9135500c0a5506bba1abe8e3352f9389dc78ab599545485599d91841150be8276208193a5f1f311d0a63a09a348f11ae47d9f210828d08c3fd9421df050f0340280ccc3a6abe0461a66024461606999ff80a9ad183e6d06c782a0de9e617330d23574dbd))
(br 63
(br 129
(k 6 11 0x32a086447c83fd920fefc889aa6269f97c84051f426341f64830edc35649aca0e936745fc49343aa61640c461ff9850a0a7e5f07)
(k 8 12 0x2a81cc63f035640243d47eefa713a45510b1918fa1513e2e2f710347eb217a686d875f1fb83b5826051d2aab37709db313a5e5c9ac29dc786a462ac4ed59547c3e41d82eaa3f0ae913276b7348be1e6820e3a1d6141d154760e1d886cc130280b1b60e1b0e1d3b851f066078500e0b0e1d41014aa53896fa073b1542f4e85ea6038cc34ee14211541a9d3bb30db3bab2c83b65054161033db0d0e34e912faf89))
(br 98
(br 129
(k 7 11 0x7c1f5c92c35648f0fa8fdd7ff00aa24600e273e298c8664b05d13bc1e6914e91a215302c23e903ec1c36e43c0281d7e4aa12c554c742f903413118f855131197c9983fd2f9104462f9dd379522aae0a87f24908c3cc7c330d074d0da4b298066726019721a1e0295ca61d3d5f)
(k 8 14 0xab720fb17c7dc039b6bea36db43fe443ea203d4e2da1506b18be2fc38054b0b8412bc8954632bceed82bc88285fe0187cdc851331458c8f2ba5edafb09880a9ea697c15184c446c6d60abbb3a05d3523be0820e31532f9533a2441c627f61f03ec3ee246d58c053b90a4b079fd115096818308d5441313d14cbe0615506822fad98348aa93a3de24b59f44638893bb1f0a0c22f92f47bc496b3e839ba718f0f93b1d))
(br 124
(k 7 11 0x825e3582f7c09a716aba2a20805410fc385b859781f2855d6118ebcec0587a8616371032bc8302de90eaf016f446d590aaa41610675e1546404d3c1816f6bdd7e4615a82a2097cb48ccebb73f10ee2102634bfc7718ed80183826f55e1a425860cbd308287f804e45061d5e3117f0eaf2fb026f44181c2441050cc48af88b27585073b610f90d)
(k 7 12 0xa1e1a18d7d4318687fb88b2630b0e2c60475e17b64d02c2371046e2124d2bf67d1185ed8e2bec2623884d0d31918575f2bc1538b0b1988b75d1c56e5e5f268150f538b18fdc1dac1c4d61abe069c4bb3f81a0eba0a80c2d641197d484031540e273e00d4e0e2fa9094eaa323f7046e208c34cc143c0485826092f1c44a2a88c4f37d330d4dbd))))))
(br 98
(br 217
(k 7 12 0x184018ed841c2fc536d14c7cb5d4249d97e062ff549ddb0b9dd2f33aaf92b09882a84a08578b1304a6e1547c55dc8b1642489827bc8b04e747cee3c1507c4c208a87c94c43b216fc09a04aa09c297e93a53bf412040617e9073a5f3b6109fa559d1f071d17d7e2fb681d2f9225f59070313a49af8382856479044117df4aa0e1fe469f50668aa41d7c47682e3441072509bd)
(br 196
(k 8 13 0x1642cc72202a0f0bde2c8f8db7512c2385613b8ca5f1858c94c417c5415070500b162527c0a0e03ac845335f2307c0aa987d75da0b2c97c26f40902b46be23b87f8821dab9288f118ff4be407b700e251f1d9685d9f318a8a311e782509504be56e6f0ae8afe8238b0482a237712c3b11c283b7a9f888523055dc121025abe20a88e14b7025552c1df45cceb5cb9228ee479da5e891e2371491d)
(k 8 12 0x4a167645f78b2d51f03e17131b45a6a98d8494c4490923e262520437574f8063204a08b3209e826413725a3015d8c3c923fb20f83c92161257c9a8a46182ae2ac29d8242b9e81f9d259d89882428bf66764b1e3a0f4da10919280b3d3691a210304b1a16adc3ff54dfb74847c240b16e1ea67308d0f53058be491d3987d80b3ff739c6b7c17d0a61d3d03ec230f50143ad5b71f571b2454d114da035f3313bd)))
(k 8 11 0x378681a637103cb216041616325310cc23f44bdc4230b1d07f0d231741a4a0ba1e1a710584de86300af61a4618c8dfc318a863a702c542f0d4977099712f03574830b0989004ac83c34c616318761f20f9b22a455d00915274ec1c46163a0fe2a2e83828fa710584de81a6308c63157703494c45182aba0e1563c47cc839fcec0d2308c07bffad57e2aee03471992f0a61a20a5ae80e830b09892d))))))
(br 153
(br 115
(br 154
(k 7 10 0x20c0eee04804252118c66eeca658ce427703c3b96ae838eecb1741e0e7fe004ec67213bb2ba81687c839dc0ee032d0f9070f32c63211cc0edbdcee5a1f20ebb0e2887cee03471b57b1865b8277452f43c048d46e96531ed8c831083ae8986a0dc727613dc8a2e269627c3ee42a6633d)
(k 7 11 0xe1eb5af424dc5841e86de8155d6b5136c8a096130e675d0fc1bdc1d761c3f42e9f80d3b81d9c0731750ce315d07c380968ba03988bac209f1f0d450c2930993e05871f83aeb580f6d8071f19a286800c1c263e8a0e4d20e01e1c7e131f07e0e13630d5d894707b2203f78ea870b84a4195c040ec26214cf5ac1284c21533dbd35))
(br 127
(br 154
(k 6 12 0x8e76022511ddc305842e760bb38173b2532c244b8791ddd942509402ee0482e0fcbbbb29f867210972c76771ff81204894631c90b82027619bbb2ba84209402ca76773d)
(br 124
(k 4 5 0x7704816772d0060486a58613f0b47)
(k 8 11 0x250186a120332b0d692381e0797e81f6977869d26317350d416810cc0c8b8fc2c14040d168179d35016ca1998e04e92bbb80cb9187103f63f9510b012382107cd3e56032e1c416022e0ac7e1fa109d205b18c8c60b3f31fb002423b3a4645cef1d5a44f90fd0f30c6d2ee5ace0ca549062cd412a5a38ae1934867024e8fc8e9602c202c54b1958083245ba9a8b8351948ba9392b8f966af4b19cee388d4058c473987212e083469773f0b2d31)))
(br 97
(br 163
(k 8 12 0x10808bb297046453874321c860ca3c483801ea171f20701672ec870c83a18b84b01c846a2359cada402c0e32a22b0845646020846412328cb1a6294cffc046facd56320e86c212d744232d7442560181d166a04a191a3d18464579d087572f7056bf22103891610ccae36ac076f97e464fc0fcb091a56ca037a438f43f88393ed0e14e35527b2243037e3f404eeae8dab11a0277651dc2301a92bad)
(br 187
(k 8 13 0x1179a0f9bd0018387cc4a38119281e0423cd08f12ee02ca2325f52381fd725852ebdab25c64ad9da41dc1c572e118190703bd10e2e6108d5f9192d08d19615f52389f27eb280b2ff4fd5864ad9c04538c90f56f13f48e4ce4d08c8fa0b704fa1ea4cd08fa07b83e704e43337c530ff7d8d131761f6f11c66279a438f432b08cb1a438af240447133b157be5586724ca0386f364a96651a32bf23297632bea04ef463172b23b380e04d8c0e2e0ae07ab3f977743)
(br 181
(k 8 12 0x77a01fbc459bccbec488180f303ef07894700f0244af433cb5741c2421c2d04515d238912363fd852e56ced20248c172bcc30b859682e56ce1847fe0e2f6690b5994a719fc9673b06fb2424c90391bd4b89617d644b48ece0e020257477e494623bd8981837b38257407bbe81ee12020dc4c6300f77d0d3367038d047a56f2cc6e0229c042403ddbd3392b305cdc0c1c026657460838cac9971945db043dc5792c206fbec90717013b43)
(k 7 11 0x674580228c864b9a5690dd24100849d2410123f60d2f4c30e02cf9620869a97490407ddf9348f2f2180848d569218ea4f905c0f72d21ab61c059c1cad19c86ba33a09d821c483801670043e07431710c572e0962c2b473540771c5ad77))))
(br 163
(k 8 12 0x17e2b42c6a0a232c2876b7321c05b9b0887072168ee6d696058ba0c4042d84032e8770b2ea390c5d03e421602d67e158d61521ea549c80859f8779d0390b013f8702c3080b89e8b95a16ab48b354381922ea5854dcc0242ef486077690b7340969f8c60705a1fa0ae56ced254d6858bea82d0ca0ace4fc06f55a1635af42a43265390117a510c219fb5ab5dc358737a025e85d0c0bd4dcc6317ad3d4d08a8e2191c64712f42c4b61afd1cac1dd0e74bf478789)
(br 85
(br 187
(k 7 10 0x39990d17b3808a5670cc0eee860ae330b6719c67b9118ce77692d066070300e065d6701ddd0f540f853b58090c1c0c01cbdc07a70fa1bb811c2c3d4b42ac32165ad2032720e07c2c3d4660201e3407acf81cbdc5d910fa1b3b199a0659c5720caddda4772fa98418c0c3e41d1c3308e333e81898baa56701d4ea5774389)
(k 6 9 0x8c038bb389662810100c2d691740687aa1a47a25dec0e15b0aeb380f725d959c0f7408381b18ce048deceba0c477c183a38638d18c4c3707430389))
(k 5 7 0x1fa19c2dd2d24321cd201a1c4886038f46719ebc09bd0b014d))))))
(br 141
(br 175
(br 164
(k 7 11 0x4d170dd662f4355c3c0f0561e15a68b9623a01a56a70f02c746306a6f2f79b6588e80605e3ea2bbd16868797d80d4d6d86127d46a700de868e2061ea22c4dc59962ca5f4e288bcc6239442c0c5e985440b2d0d59)
(k 7 11 0x14e3d116c41507118d137538ba2b7a165aca31286a023a28c098796514021a1461af65f7b021940abad988c09744dc7a0fcecc82651553d18ebb832acc5c1cb22a41223bbd184907bd484975b30927def1d5628a07e88e7e62aca0e3a01c7454dd8d54ff391afaa3130f0044b1359bd03))
(k 7 13 0x1080dea5c3c064cf2ebd55073830cdea3ac9b66d8081ab2ac83565db23358018091c3c14594048eb24bedb384bb4968ab10a0bcb935afde7f6ca26b5d5465b2aac0f3159d35049b30f31034623658c3cb3a83b29a6322d564037583471d77))
(br 173
(br 163
(br 105
(br 122
(k 6 8 0x1277ab25f0177a0ec2eb43c67a9a4c5a03b5d1422d49ec125f85e7860e1b1216e568a162568a3e20ad14c445116c416a2819120f150f31d)
(br 102
(k 6 10 0xd62d5acfc158bcd94ae0f97a56e7125eab534bd1145712b201e24739f40ef43b05766075a1e1a83e3f21abb82a3b1fa8394f54d8f8083e3103da2c4c18560fbd0f3031d)
(k 7 12 0x1641cc7cd4741fd2cbd4510d8907f1881ce31c8cc36240e4c5f043eb77018e8335f000f1b99984ffe3c3890d17c0866e567e228e85dc1f75816cfb995a08e9aa282a146231f7013907602865e9c40c00c1e24bd4ad10c740052ef4150f8ee883b0a8863e0210f040cb4d40a11c9bacc0c41018907066062580f3d13301bd0d0f0d6bd4d00af0f4436f43c0787f034b2f589a5)))
(br 129
(br 182
(k 8 13 0x2ebfc5144170667b39c30d650370b528b888fd40c50d3d17034173d0f333009170b0f502c190f70452c420d1a50d7302c5d94e534452e87ea0fcb0d942d643f5089392e8565e8a15dae2807b9a9ece8e82a15c3cd4407987f8ac34571bce87f63f10676e608ae7e21e6a20dccc0798dcac1c9f88fec3ff0c1ee1a0798e41ee1c8561e66e1b8e43fe75943d0190a57df00edf5623dbcaea337110f003ef44cc3c15879c8682e3901f60d0a8780f74b3db7355f)
(k 8 11 0x6f9ca948415412e8ca5f030e40de3dbc3ec037d0f43eae0e81d33650823b161580c7abe1fa6a0213d2340f5c21650862c3c059ea6d6819a686b54ba0cc01f3730d4ddfa5392102f9abd8e81ad51a9c81953fc3c345f353303432dc2bf3897462a2b9cea3733903c258a8164b0d5d05cbe0f01e6a967ade01c541d3f8b32f7142966e0e33a301e603c2be88d1ae1e1e6fbbe7385eeff673e0e81c0d336f2841f60dc3ec3707e97bb994266438b27f0d7d390311))
(br 109
(k 8 12 0x303e26eba1fa87ea061bbb8f82b03205747a0560677111dc06878a072bfae5450bfa8a352b10ddc1fa9a9e8fd983e087663eee5f8765faba0ad2c2ec55f83f5351f3d5700311023ae53ad2b5fce144782a1f6f5006acd52c0fcdbf8e1f370022a3b0fd595a0188d9959560ec7a8a00d15fe47c47b008f43727ecc0fbc002ca6b3a5f1f430f0e60e409343b0fb983e2fd0fd3505653df00b1f9d0af1594395f0141)
(k 8 12 0x3c0fafb5831110678a1f13eb34d570229f8869987a18b89a2a4ca1d87c9521197c41ff57be57912ac3ed5ef908dd35430fad0560dcad96246b0566f120c62e7a44819888873412240c1881888c632846248931012d0330d1701ac65a834761e0cc722e26b183cf4041be2ef637dec8cdc3320deecddc072247c894b00fa87868b9983b332ca1cd6c60686134bdaa631663b0f0badaf))))
(br 159
(br 109
(br 117
(k 5 7 0x1f205ab97ebd112b0c6ae865e81f8b2b18f9a8bf57ad)
(k 8 12 0x4df5a4a39722335023cdcc88e92199ed0ed41f07d1cd4574b837bce9a8f97bb8413fd11c82769711cae1aa480f341a3a08bd5711e0c047c2c2fd5e802820c66a5a455aa38ae41239d8ee1aa0cb8456cd488ef607c83848a2d691c87ae11e0c9d2585c9d23c0ab873378ce825770aea58d94d47d741ab284315e2906651fb3106a92bbd1066a821a97207c8fc4936a8a1a8e71f721a2ae8651913a9706490b4703))
(k 7 12 0x8921d79121518c0d1c01a195e3d2f624045c150635e8b86a5c63a5012e87ed505c8ec6066a85757dfb19e88835030d41a81c980e330ced46a8a10d14076b18cd5751c2b0890cbd353d5f))
(br 155
(k 8 12 0x15c74d40f02c751d042cded0ca33d8cc4443448210fad47049ef2f07c41e68a0d43cc541b88cb8431f108c87de7603e4466a1b85eb40ec3d943b57431f1d7717243ad35c131210c3721ab8fe57354866e221f7a2282207c8464447568a9a3479a8798a8351f148cb9521f110644ec472442f5a04a191e2191efa479db283bb7b8fc5bc441910bab9a8f8eae8ad3f07d1988de842861b866435a1e10b8e86bd5f0beca5e9043cc410fd07c8911f43cc3eb4993ba1837bd111d3d)
(k 5 7 0x19dc1f0f91d0830303e4aeee3a0220c3b9aa281f490b1d475f7))))
(br 177
(br 109
(br 159
(br 98
(k 7 10 0x4a971e8fdc2d21c931e01d7c0147030be5f52b309ea5d14089dc4a015fb03f44a013b8583483f55c0fd6503f4d21e6e6205843e41c540701d22ca00f1f563b81d96742b1a492129ccbe4bf0f94f50963c7703471246bb4a7a9b60f38f8b1f)
(k 8 12 0x15711e8874b5d05ee20b02cd34500dcace44942a3497f1103345b5112e25e2f92d74890b012b08a5d3f11789dc5d18cba7fa225774454632e8ba7fa17975ff4ec0b37cbe020cb8a8a318edbe161fa3e3ac8f7b0b6b922399a4021e6db0797005328387e871892f80819699e09ea0371db09266eb03a2da99e2fa24159858abe02c48fb8d33b0b40ee41582b9a2ae906016be4ec17c9ae61016a77c0515014ed3d40798b77c76158f1f0f6d30fd004142dcb030b47))
(br 163
(br 77
(k 7 10 0x11454c78f8f4854785defa3152a48e4f8721fa47d490f4622fe0d48c00cd47e43d0a9420622117546a2f69a3770dc76058f8f59c851c6a48903d02898f5e500a8fb9aafd8dd351f305afe854aea28cc6e8b47dcdd1f32de7cd4b70b7311f3e0b4d01)
(k 8 12 0x11496ba32858bc151e8bfe2e8bfbc891745e961e762221cc2c8a4d0cef6610041c9e6be231974652f9a53cc1100b7ec28e64d9b02aba965a04d459bb51949601e6c19b1f393189b25b9818582f15ba285fd39a2a79861451628bca739b5d470042fbb8053cc01bb88f1f70580a580ebd0063d348f3b8045f005941c8f2f51e0201bb8032d0f81fa0134c28be1fe0e9e63b81e6c68838ee2383819177a07e28e0e8b8f4b7335))
(k 7 13 0x67571d8193f102cbc402bdf46ee698ed17ea97416ae12479db49683b55d7ee8c15d0aa9695fb03f256a99f01f650943cda48ddc07ce0924ecd407c8f8358f3b4711e093bd38ee2a24adc231a43346ef2e35dd41fa33d59e8926703ff0fd498f3b11)))
(br 129
(k 7 14 0x84d734ce01ac8570f0f57e2c4d04d0d1a9586a7abe6230c1c161a91c03014b09a044343d9c088797c688797cdcc3151fa8082cc44343dfc1fa83487e186b386e330fc84486879370c0594ac11cdc7eace0891dfc112151c063f501190960b67022474b010e66a30d947ea024707057611123bfc388b11067166a0e5341e5f013d05)
(k 8 11 0xc804b49585a471959061672ddb31c8985076ca19cfcc3f60d196108f0b2b5f8322d1cc76561f2e2208911512251c398c8c61f06ba97f0e5bb66206711195123806b2b395817cb19351dac31d0e22a24731c2a1f0040c0f0d2b8919c1fc70061fc70448ee7520bcce6c201e38e662320f847db3100f9d652383c396829161a8041411670015122cd76c7107ccd57cc46301b5e1e3f8bf35db3197035054d04453355f6b3d)))
(br 181
(br 129
(br 163
(br 182
(k 7 11 0x17b781c8bd2a241c85ac90a10a148c21884bcc2161390fdf0721621486de2f99824273a205e95121867216b2179a1d0a1e1a6e1627ffbe1191f272ca30abd1a0fd113d06f235f77c3f239b8783e83ef83e90839bac98a4706c4818870f3f5)
(k 7 12 0x33824470121a2159c8f07b311c5a72048a9bae80886b381c10c343e94433d6f00fbe3f50fd43f43f535176336704a181fa0903a390bb407ea390a8f5188847a31121fafa121a86f370dc3f41bac83c3e51c37ef81f2a507d993e6f37110703))
(k 5 9 0x8601aa4441ea6808b9da08e1712d50310cf4fc6188f52063d1d31))
(br 113
(br 159
(k 7 11 0x268891c4708df94a003e2808df59808886d2a680311d517294ee219e8031121ea80b6102cb47701b5b180d7718c0e24fc0d0ec1a5a0cc5d1202c5d12a21d67dc4dc5034fcb40405a5815018352cb403891102c9a168030b614b47db)
(k 7 11 0x473780b969d9bd9c333fc4edbb463b4966223483ffde2bbd8cd9c1dabaec6607b1a1bb83db3004ec1d8081a1101a6e429d808b82e528693208ef70a02765ace0b404639b90a07df07d0307b311007634b26a3b5822471dc54db0d10a027618bbe0201f7c07b3112381c4818e1fa26e3b011ecde0d7718cf45d8de7b377706fdf239b86647b307034305))
(k 7 10 0x1d05044088087b856350b3100b3101002622207ba188610c1476cf140898a7c7ea35d3e3a311fac28d6028ed9df8029dc4602c79a8e91608b8a3a0a861e08cd4220ea191e2a44405ef8091846ef808459c3b22ecd0c14289fb6dae6d86a3a1ee0020a56350b3161)))
(br 197
(k 7 10 0x1e84788cfc2c7a12420aebb0f0fe1e7e0a8eae8120e83dfcf4462c832b9860f711c3cc1c094d4f406be2e876839a83aba2a17cac7e1a0e84bce573543afe7a07ee7e1d0703d48fa17f031131)
(k 8 17 0x15849f8d5079f99a0bf4172b37111d5d8b03abaed022ce0d57c04f4c4049581f0e328fc6543c487ea3a0be48ef918692346a1444342a02434c315650ac0d61185941186854ffcfc1f1fa8e81132868547eb0e1e020e861085ab112b0461c3c3443ea809ab34407328ffcb4fc8916c38786e011d155d7687f231fc4407ecc5fd3902c8c84230acc848519c83f51a22518a84d0d074d44d0b23013d05))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 8) 279 (0x50000b00000000000000000000000000000000, 0x8001041008000000000000000000000000000) :=
  (br 118
(br 157
(br 175
(br 90
(k 7 14 0x1e49c0bed6de48a66066de19a2afa6abcaf0a25e6b12c70cb109ada982ff2a96ccc3c2c03fea2fe2bd6c2f7510703cf1b0a896c3fd3fc12858124ee910bc69b12bf83dbe9beac9e6f507f814b72307b138c352086f7fd27f9f99620fdee94e5f6ca5fe30cba0f6e1fb1d5eb627e6c486718f883fe6183a8e29b84f9ecdc3df382b0a3fe525387fc2453a2bb4de1a8f981e375d075559)
(br 189
(k 7 10 0xe71d1980be702cdc8e2c4a1745410d1918fa1533dbccfa3030702c2e8e81ea38d09424a17ce0e8baa6508942cddd2375f40b2ed0838480feba85ee23c87f4b474711e4b5643323e6c27250b7f)
(br 156
(k 6 10 0x12bad603f2f66f13049b86f3104938cc10c95bc0257d026e049779c4ef63a054d42a49f74e5e120e87da71294ef6156b5d07)
(br 211
(k 6 10 0x163d5797c2fbc8f5620597889a0b3f17508a5d4d0ba4a179741dac129e8546f030b53007508fa9c44ad60185879d6531c67423018562418ac54c7f9d2704ade58a28dea3035f1d)
(k 7 12 0x3d9bde4dc09a71140b5d150de16060586fcf27f87d89da70c54e6f9216c0862f2138746bcf0dc0543d67d5f502792d0869fe4f109de5c40fb0c46f923f825f4f216df65fa0f5340301c25ac0196ac8b289054de4e2a878588d7d0248c468fca9c947f05c78062afe223da34e37bc8de06153f31fb)))))
(br 161
(br 103
(k 7 10 0x2b92628dd924a9e0dc4c47bfa082832250981bbfb2a0c181fd09129220977f14253f0b7488527e2939081537054b71ff412dc214f907b4fd9329b8b7794cbb4163fe12aa019635a3785414152dd0407f5cf62930d251bc0c7fc1f29c7e2aa3ac34078a03edccf2813f3707)
(k 7 11 0x2ebc8b629027e3a1da7a1605d79023b0621805c9329542c7a145c40942a8f91510baf094fe0704c05070f75f930166f4086e2fbd8185504210860c2406b78c9830163fe37e7410be6a5d4f252702785908484e02dd484943722dd45f9313016ba0a9a8c50b0307ad))
(br 154
(k 6 9 0x664203e7261d2854cdd3c0cc330f521230763c2ce08b2a615abc9a661b8c475ec4c06475e41d0cd36641d5d090b2a6468f24222d788a9a661d25)
(br 119
(br 173
(k 6 9 0xb20857e4c2337a98be08544bfbe01fa0ebe6ef2478a71a1f63c9f23076d00b0fb3504813de2a2f850b582d3c502335303)
(k 8 11 0x5bf81a8590807af38586a669e02d3dfc8c6d3793c285842c5d4d968999b931503d5420a93e6c9ba30ca9e26e4c3cd6e6a462c8539b1fbb588f9b1985818380b4f06b7976cd9824f95a316e0e1982d3c0b03989a9749407f90806a702c56340a8a7153f38d03fc0ff6fb212fd04a158d1420615538383f25387f90e083cac8ba796b21b709450bc8bdba0e07964bea62cbf8cc3bd22a3ce24544257365122e2250f0941fda1210b4f09))
(br 189
(br 170
(k 8 11 0x32b9f4c05f3ad8999f95f1ac5e05878d884a0e97cac1e2058175e1d83eb1db5e6b04a1e165797802c886f8a161e2066a2163d1447e5baf83930ac9ea03224421d2f1a2cf16b5ae8830f12364483252843dd1207a8118ffa8928d319a8d09084215884cc109b928785a9873217682510979985d26a059e40b02dcc128fbcc7d96efa01c34e21285e4a88215b01dac2f14e66dcaf16ef2c2e9552d59)
(k 7 10 0x3247b03f66dfdc0a9687d8fdc660e23454a1285de0f5157f17caf2bc3de4c5f8d08d9fb150b4b6feb20e0a1b81c12742a216fe06e1679250dcfe2883ccca8072c8a32792288acde8c0b3b5643f8942cac1981742fe285fc61199282a0e3fea3510d0eb4994cde2c19964a6422740b93e78320c5321372501679590f73f62f9647cc0b5393073523))
(br 98
(k 8 13 0x54b75f0703c9f88378c7ee3307030e78d1ff0dc799da3252340ac69f98fa195cf1a279117b80e3e1a03c574063f71982a4b821f41edc24136fee3f719818383f719819831e260862c2ff478be1f637d18980b9b14c841c8c519b8ca621fc8423fe2f87d919287a6d1f987d1297b87c343f712e082cbccfe976dc243f415cbf5821ec3cc372fd2338c660617deedc4c00e36445723e342a8f90b7d82de302ccf047b10db84879373682fbc9b97fadc10a34bf582b73d251f9)
(br 91
(k 8 11 0x863c298587f20f326f05ac0c2840c1cfe8226c1cfe4593621073f869da21a3231bc039f3041b1e256640da3231313ec331ff205744e98842ed23a325164058788d60b25517691abe1ae4c1442c8d4cc51f94d64842101c7c53a4e1228dfc05c59fc8c511648459812f83c4c9b0b5742282f9d460c8848e54944129e340b0fdcb5bec8f11f1a1904a1659217f100ba12147b7d8fd85a1985e091a21b7091f9)
(k 6 8 0x378161d2c818b7073fa093e8f1301d1f708b032b462c869749438896bc3a1b4dc0bb9076754c370f884b72055909))))))))
(br 162
(br 161
(br 102
(k 7 12 0x317557888b8e6171d21473215909c0f10821e393222cb28b2308d43c4b7c22bc5cb25b110d2847eea266832399082797078887863ec5918884225ee0c89c1e24b83c784596505c9e279110fb16c193aac8121e39225c5cb6678a44837210643edcc3f766bc81973d30222e89333f)
(k 7 11 0x34cb45f314835f411fcc7516a798383c8cf955e2e228a6c9c2111d0acb47e045c24e1fcac8a661b2e32dfcc272121843e3934b845731ae5fef2d32d0baa11743ee6c5d1e5854230c1c3ef8c7ee6293fc5d13fd8a8ae6d3390d591223f591e417731f8e82d270e88a0d4999af9a83ee90549ce903ed924e1dc51d2e6d3335e4fc09e4ee41fad5f6b))
(br 175
(k 7 11 0xe8e4660cdf4a118506fa72121bdcdc1d0de1f0c27c887838870d0e42dfc3307216fe10f86320743ccc387a9071bc530e8ce8c722662285440f7328590f7e1098b9c3022c81c2b130f4f90673e390b39233a31861f22113c3c43e1b3cba5385736a41c3ef1a840ccf8871f56f0fb19b3867a707186d0e48ce8c4bf094e97197d09270cc3d07858e1171d5f7)
(br 173
(k 7 12 0x5a85ee6c6be328f34663370405d09d39a5ee0866df4666a2c8624f9384be0ab6378f2732f710621a1174e5f4666a1fa20c53216d3ac8d1b8b8f60f7930b564153c831881f42f5c3c0e7260f0bd7e12f82d6833a30cc6a720cdec72620d4e43a330543)
(br 163
(k 7 11 0x334f417f0e51ecb16c27198e4d55bc21a8c9c63f71983fe0bdc579cbe20a9a65b8217cc9f7225f107885ee56fa729e120c9ae8f871643a43893879b10ad83a87350fd021e187ad0b242139650475a76144205ae64ebe9cb3467221e1f4667e35872b2e6399e4cf7d87934f07)
(k 8 14 0x163320c39198c8480fd2790870ad87e81e9e321aaf83b6841ada081c4319311c20e384420ba1c6424194e8108494e210787e10fd5b18270d18640d107060c2427885f32a086487e17319af666e099ac9a3791987c839a843f08482ac3e41fc30e03e7041e67503ecf534ec3d483d682ce49c80f2d67074cd4f72b4731ff210e62f3ab2c9d504354e8a25b1ff1321f265e19304cb04b5cc2d7d391fb8cc2dcd0f074f27)))))
(br 137
(k 6 10 0x5966a042121cb22e3c8549d4f0f0b21a2f12a1f7a31c8351467d1845a30d1f3811120c1711082256517e9f7550b41b220279d1e7e42245040591434960c81478f20de7115929)
(br 142
(k 0 0 0x0)
(br 122
(br 161
(br 109
(k 6 9 0x6b16ef209e5dccb41285a823fe04c4a6e75a0b284e178c485c130c495cdbd141bdcb5d4173538c5e28bae07c82ef2813f)
(br 102
(k 7 12 0xea5b07c1ab20dc5c3705664de9e21f64b9642b5b0722eea0f57cc0d288788b25b0846e2e329fe2c81ab69e39204e3721c50dcfc2790c5926975688207f908dd6594099c8620715012254f2845a720c81454dc1296a3dbc3ec0c86e438a10c58274f0cf0827970dd6594bdc1d4856c4e050849e410f1042ea193153d6725cc090bc4e79b1503e7f9a358590d28822213fe72579)
(k 7 13 0xb90b9a0420b984b024e0fb0c814d1f813cfc86b41c512693b584789cf24411bc0ca8df32a04847c61ba9bb260fc847c7b4f8e672108f84f7c913e396f71950443032a089970c341c754b8695cf780dfadcd94d21c87283032a40c79025b04a6e4151e70d7f00e73a0868670d191c2c5734f2759)))
(br 163
(k 8 11 0x1c89c073ac278783ca87a4ed60fd3c1fd3d44c301e556c73139a86ac8499aab4cf06e18380d0704938610d7f870d59e2086a0f229b968e8288a81fe8505484ff43d447eb815732d23cce5e2488ce1585054121e23389e12427fad20651e392448422aae084242115d304c0e07ec84244103c4dc8b211573390ce7207ee863c9535a24566c0b4fdaed211056b462d68732dd74fcd0b)
(br 159
(k 7 10 0x2215f856c4e078829d48f4949dac1e9395a1e22b44cea1bb84f56c2c1290c53575b2b486350f12b49c891538613aaefe6b15b270ff522e230e13a4a1284c3f56c5b2286e5a22095150c0dc5c4c9d25351d)
(br 155
(k 7 13 0x4938eb950d42b878ae4212a60493b58415488825107af259c65b482b5a1104e1a8fcc856c215485bae1e9f9a2780f108898229e6e138fa220f1a90e4d2820159f32f72b4d3221fbe73383f71e2642a5ee9e42121632f341229898e10d5ae9f9a057de9e1229899b8260885734cb2784d485753138690911411d)
(br 151
(k 7 10 0x13c2ea67c72079a3452695ad64b025182207d6d3dac1d02d3cb44121ea421345ae82a94f07cd21c5a2a5f42c8721f8443d194ea107a928c2216b4a0e695221ea41c286a41cfbc2088d506dc1a42e640b3595b0f52da120343bc219074b40656e1c160e96b488707ad0a20e968c85321074f13c43868b4dc0b168b2870d6f1167)
(k 6 9 0xd6ae2785886279a06724196115a1e0ece02c5c4332d5c3c6ba99ce161e2053570f32c3c42e64530d486570f21c286e4d62d4f0b0f13709))))))
(br 117
(br 177
(k 7 12 0x11628c249c5f7050bee0a2704f162fb82a8a7842050be3f20e82da4c404ca8312500a3f2fe02da4247f49d6c050e546092705f07bf8124e1397d1e2739209dc409695b8b77b391fd8b2fb8880493e680b098b0a61e21d0757c69273104f160a6a2fb0cfe12aa2b61640822be3a0d71f6f2049ce727392e4a0439a692f8a058680a755f1fd2729)
(br 202
(k 7 11 0x4c3f918540b858482802c255c140e89e2c872682e160a9e560c44ece032fe6254b84834f8b230695714c4e32da8b134b10b89c2c14240282e621fa279a547e44d6c459184d05090147b1c9889a181d05c2c4ece3584e0a2a0dde44c108b8426e05c2e0c21270929)
(br 192
(k 7 11 0xa367112710c261a56c86ceda55ac43845c44178fea547e425695b00ca28e92a18690757c192725353102cfe278640b1167022566bad8be6a260a09d9c2a0163fa1a3539c3f22f979b86541d43250dc4c0b17c7467271129)
(br 187
(k 7 10 0x134140987eaae0a291f0a487ab0a88a6b11a3e614a2a6ca80915c4c144d291f3908b166d530241c8276425454d0d415049488a338a47cc45ac9c555884c114f16c6b22c8cd7345b6702e120253cac13ac4256c70d89a8281f913f42a120a9c8b8121527290b)
(k 7 11 0xa3cd0480b610bc163f2fe224e06913ad90c642443136d08c1207ba0c4c5b8e8124e2789e16fe231607e44c4a8fc928262f89c94d4250ae460e9b89a183a23c2a6e261382c948705bf88988193700b0e8b8c9881d4f114e60c2a8d6be4a4e0fe22e161d1129)))))
(br 177
(br 102
(br 161
(k 7 9 0x1643a28d08b2a1793ad2634c749c951a98af264d8aca789b9904fce1224d3c7f63253ec4e454730e4124e0e63f32a608753f93a79c83a591384e2cb869b982f7397271cd6c19a88ea9749b98ea4e1e207fc12d21d47fc948912eeb657339590d)
(k 7 11 0x1e2c83f341c888350712827349c09ce44434cc89e72ce073ceae210ca6e27691a44408878753c262c0e9a8442539823122706a2a3f506b4ad988f633142ced208684cd47866fe9e19e55a6643dcd9c59a3f20f67f4f2b064b9ac869689e58e28fd41ab6723342339d70fc88b398f3505))
(br 92
(k 7 11 0x28d024e03a22ff16074fe2204b463ee0b476545eb61d57c3a6a6227a541f9519781fae7ad8ac3da7969c84f5103973592d158685995138cc3a6a0a2de7c1d25056641d1fe64bc7f02719afa6a5c1fd971c40ca84a4e0f8bfbaac8ff868661a6eabe3a6a2c89e3a4d0fe3a2f1d4b20ecbcae281527ca89e6abe2f862b292abee173590d3929)
(k 6 9 0x2640e07cc45fd023050f460706a0e9f9a4e02f111d7f011574f670fe08a7dbc83a5e34cc84c582f068882fbf938a37f114f0264fd13c8b2378a968de790d3505)))
(br 161
(k 7 10 0x3a81565098654982916b69ee6135cc054ad94322e17cdcc32b632c543e7f2e0272c270ba7e817498982f74f09991e45ee07ece44f09c9150f10c5192f319c2602b14c5c932a7b983353c75cfc58aea1b9e4e1d33f59)
(br 163
(k 7 9 0xa90e1204d650e064243f5135b1f9026b23847e6b0e1fa0aeace18719c233508cceb632d207ea1ea261675c1c0b75d1f322d9cb390e22c7f261e3cb4c3fab2129e098b10e6138bbe038e612ca4896c1e02b5f62f773938b4fad)
(k 7 10 0x156154781a15a92844c299f93215298572f7ad5b0262f750a7e8546950cc87a780ad484a9e4e0a996548ac2932391a91853ab304a109990e4353f328424553e2c12b482a1312a78d623356dcd03483d425329f1643809ad08a1f8407ed6da4642b0ca0f320cae60e729e4e0cd6c0ccc8e5a469129925b169c8ae33994f6d67))))))))))
(br 122
(br 109
(br 104
(br 105
(k 6 8 0x65841b75d88948eb29c49d61f1630c814107f58280aa65d48a9ea0a80acdcca2c099e67b8dd4e302bd72ab6458931)
(br 95
(k 5 9 0xd435752049eee509c2720427ab4f72288d88d73cc304f19513d66c552c0798a9cde14f272d)
(k 8 12 0x291f34d86b12d136961103e9612f85d4a4731382a1f4b2d09c9b0bc5e5d413a783137130c44fc23e13d45e4e364543e965a0bc49c958900ab9eb0fa585ade2805830a72cb24085a96221683e07ec53dea4b91b8d8f49cfc290280a29830b7121e56e04156782a5a966201f37e13353c94278d8064fa9071325a824e01f9b1cf4b3ab9425e793ddcbde01fea7be7a5d88d4e55b394b6ac4b15119d)))
(br 160
(k 8 11 0xeb615ac4440133d2e224e2c444cf62b5d6cd14da6400895e42a5e28e6235f3c057bc05ae4286e26f642a6c1d1c1415046dc1ff32e299e954705c2f5cdbe38f3c619714150bc4dd1f94a426ec404cf35c0e4e35d14c4175d8d889427d1881436006360198a9e78a6f2b61065c7911f367e27f26e9e4950291ee711151706c6f76529626ec43d1065c44b1054c51cbb2ccaa1517294d)
(br 97
(k 7 11 0x2a670182d5304d54c93e94c9a0552c15359d111b104090129e15d3c4cdc5c130d86eaea61339aaf961abac9d23d088c584d2d2749d4ff112742295a3f593a2e0a668242216a985a54b4c0a6b3a07cac6a19a9fca1f2d4d27)
(br 181
(k 7 11 0x3f5b02f8a139f9684e6a0a5d4b61685afe59c515c9e2793f4b07a97174d16c792d00c4da390c14bb0b94a2805690545c4e6a1f4e601031e875ade294de52f1c339388612809880be29691c174c271e4062fb2c9a8899b6899ede21f2886f28a0b40c7a794be3)
(br 83
(k 6 8 0x6b854ce32e2f344d0910427e688213161b094c554e12084d091b094c411d04044d09057b)
(k 8 12 0x16c674483f736a6683ef6a5a1784e4f72cdc8290f939a7a9a8062dd0439a3929480203cd1ca4362611c4c27aa3a082a28f20a41c29137d0e4d29b5a80a588f1294934649e49c1f3c8b9a85a3d04c7c6719c4a1f27d794b0732d2703e59730b4f21f1705a5eec927353444310f45bc73b989d9e1f94f46dc8f4482687ca73a24134379450b4e61ee487a1f570521b137d04426730a43e4117d794b7be3))))))
(br 103
(br 157
(k 7 11 0x4a1aa984a4e1a13c242a80898f83ca5ba91a2983826aa3e0b07f5d8880a53c6044aa0f6e0408f8ca948ff83c942f6b8a33e978bc8fe2a83f18223ca54952da436943156dac112041c9a6b7534cb90f0bad)
(br 161
(k 8 14 0x3e32a1a722703fc61d536043f6bad00a089b820f7e4d76089b868cb9834b14bbe119122399788f88f248f1a8b286e3820e54fa3e21a3140f88c8886b480c86b78f0bad287f5d8bb4505e38c868e18b707955da2c081b9a499212e40599e773409967087ecde2654499b8ca823a8fc3242328670c1c088992f1651046e99e77313fc7024984a4101a665545fc6b93421b9730732b1234895442c1cc64dc19dcc64737521bb0d47)
(k 7 11 0x13c0f0899ac74383e35cb9ff0d680cc98321606e2226348d4811cd2d6c6436940785d68c76501bcca15cc342f30f4f204c3498681a0b0f130352a068794506e183936508e41bc2b486bf88a2070c420f0dbb0f2ce890b194705)))
(br 121
(br 104
(br 151
(k 6 9 0x201584a50405b3e9f9a1e5455b024398865a8b08fca49406adcd43e8bc43d47d390a3076e0221f84375a0361ac23f2909)
(k 8 13 0x8b028cb0d29224c4d922fac314587e1ca8e0d8940ad949cca8260995a13161b14a26623e4586c150522c0b96028a596458a4dfaccf0faa11449e21f51788aad86836144056cb4c52c449d696b604bd6961a06694c4caada396204c5891cb293ad620a7e05205612dcd83629189284f05458c4e71b94e6a8858090f7418090f71920c4ccd339086a07e4210fd13098b0b70204c0624c40c91a4fe74489e1e0043fc8424370dc3fca50487e87dc101131b53))
(br 105
(k 7 9 0x830d1961b867f051cb0d0b00909cc86952568987c581a02a721b2a1049e1b8cf59724aa8c9bf8b175a4c34132787858283281132ca09bbc2a09ccc48a702208522612805de2919510d31)
(br 107
(k 7 11 0x854c198302e342407a9898963521b1c0656d2c6bc68100dad928e15b130fd1024a409c8086988fe04e7439e14b064690d0b050240912812d25a4310c620654c2407a9899a982258b4e405b4c50dd17934370c0a86a59c83289a04321afe0a326da3152ca22f10d0b29)
(k 7 10 0x29dc8915ca980112dcc9a8935b43384db4131b0246bcf9344e2c478a93c143c15938d4084054c4e3102a5831570532631390c4daa613c524a128093a68c7190d4173ad2d6c04d09a4310c862aa4aa21a0280a023522c0ab61e096e52a676d0b3d))))
(br 100
(br 105
(k 7 11 0x290d950a6ec8b1022235962930d21293f0221a12a221ee990c46544145ac510d2921255760320e1a6302b635976c30d01f5a1264e4379c6b11e15a10d5134cd602e4c34840ad08070d390e40715955dc08286711009ad571775a231648a4c4fad050f)
(br 117
(br 151
(k 7 11 0x8f4088904a4292ace53738dbc459c2043d4722202072afd7bdd0ab1e5f2649ce84110dc65f4241f91a8d640f38e79b688521a5f21049ee6573441b03427fa3381742008a4be7940dc08298173a8cbe4c9398ceae14c0d0ee852676f25)
(k 7 12 0xd9078d7360118f0a456847d5360c454a24a1a04d023636f3a981e0683cdc053680a1fce160462c113115a7e0345c641145c3444a4048a40908454bdd92e64c8082a0aa5c0829c8098d334843214c24ad1554c4c6c0a19b7b5b6705c815b13310352a4da581e5b0b0557))
(k 7 11 0x97499d7447549cd807952981e1bbb21c37b86cfc1e9e4e5a0286c2e6d414cd3fd05a0a2a35c57172e1e24dcc561b1cc9c27e6ad43db42ccd06e2e322d8170d11310e622398c9480d8105e72020580441c7d6844f87d4a46a17809c86b982808868384b760341c11bb3fd1ba5)))
(br 97
(br 105
(k 6 10 0x359c0622668242602e4c135321026049fea684eb85118b086262b035972201aae566521464214ddcc5e62b4feb1c23210cbcd3c10cdcbcc4e4c1301626061086f90b2b4fad05)
(br 107
(k 6 11 0xb94c4301aa66a3204c0fb9c3fd7642394fa020ea604d4e34154341c7186bf80fa9786dd888d875a5ce88d65b48044883856fe48dd839914b110d05)
(k 7 10 0x7c360505e5a27ee45f9e4e04fa23e17968270ddce7a9872938f812e312adf3c02db84e2782e68da4a5aa2168b69ea0d9b6e40508dddcdb9d70028f0b454142d1420a7fad24f89e4e6d03fb9910a782e68365cb692a88582d844349c6799ea75a172a79e6a1280b6e0ff284b9ea2d65c9af5a049a4b92522f34cd055103605b95b0b3d)))
(k 7 10 0xa43605e33685b1905db42c290880ab6d606426c2c34fc44118b0261e5ac130d5714c60b59321b2a00c2b361632b6621141b862551403ca86df83580e1a332a04dec1bcd826be221190b5b0547))))))
(br 102
(br 119
(br 97
(br 157
(k 7 12 0x90fe8282a0304dc8bc2300d2b422f0090990a36442f112ff02a26129180e7c0081824a16919812e20aa21180c6f92ff0125ff722f03fc09928acdc049081eed6d4c23128bc9236854288bf7495a14f094d)
(k 7 11 0x6680c3d00d3d52223390e7503e104890e2b5326ab848099625c1c9c0db401327cf8f84f9f992a43f34f15cd13c4f2f026a2b60bdd3d3424862c0ae37ca7a7d83fe6644690464f09711985e9a27a38081565438f5c20f43fc4cbb0240eca2672e2c8e9e4221784b92178422267084d9aa227d6a9e1681ff6a9313470305))
(k 8 12 0x1402a8851795b1b2300da489d4cbc149080cb13a942b636a2d60484c2502ea6263629893c910612aa49b2862670199e83095351016d0d34f09829a652048061be9bd848ef8dde400908445450e286fa63f81e453c8c6d641e9889e3d0505d2a09285246c09ee6b60f12103c4c41cc853c7a0a0ba544dd0849246f64270429e0a128831082ef6994f091bd30144e194142f0f4249c040091a545e2891a2e27091b6d4d))
(br 117
(br 91
(br 90
(k 6 12 0xf2338b4f33765572a227fbad2c15bd8b93fe5c9c89451330f1fb817a503f66f13395027098b04e6e52044dc112331009398f052b4d)
(k 8 12 0x624aec8c906116c8220a75c5824ec803221e2624600634cd04aa86716da01411b6816463405112e52a4e1e6c94a6115848563ee017232bd99b04417248920d8b91ec8911fb0bb6827089987caa68620280a249891ec849b1064171c2b09d35b48d04b822bb8524c74cfc338781f1658b1c1543fc4c3da636098010f15763b4cc49b4a8425ca8801e5170f1254098f1181fb8d670f6d53))
(br 98
(k 7 10 0x14cbc8b09ca42f00464c4c127829f86d1e5aec40ca7b8bd22b9eb0c4b90d06c62cd6b2e42fd05fb1b622b916d535106c0a5f708b36a8c88bc6f9b95304f9a08c58d233128df58781e6983f5cc7173d6d6d33f1d)
(br 161
(k 7 11 0x1847e4aa6c0566ec43e2722e0645c390493b682b61938661cce47c421445ccac5c35341460fac58b0916ea709f98805613a96212dc814fc9c1fb68c2830d170f10fc17638c8138440b627ed602fae3e2b1d31d)
(k 8 13 0x4b2981931029f88ad304f273f6b1d05c46039619b176d4d0741d039174dd9190950c437362e0b8fe45343a4602f493f1d6b1122c2503c9a12361221e2ed305009230122e1a9a1340905c3014131b170263609c597dfac3c4436834463605d84146d0b1c92ab0846a6360188cc458b08fc143c40311a112ff0467c6f32a8c8d8e233050f01510c44e050174c03917113102a686931028788681f87444c432809a4488bb4d3c148c1c8284a0904e6205010f16d2b))))
(br 116
(br 97
(k 8 13 0x942ff232485fe121a1c59d9a338fc87f2300a46671ff0d06d24509f5341b190284a7803c59c7dc24233386808088d8da08c3423091b2ff9106c1b13a78041b11b91b4360d80836229a0493c220fa230dc301052b09b1609f972201f581a5c81c982a38234aa880af20281b9102caa7a8cd3fd003bada033cdc9a8069500d9c0647dd9c1cb39080db4132784d75218b1fc320889822560a0d544a613c22132a1b83f649144d41aa611231b5b)
(br 100
(k 8 12 0x9225ca4254c8e43114a4adca81453c6e6c029086e5406cae6c07e4841b495b95d92306c0dbe848091fd338fb80946ebd2e524795d30ce02052424a99950525b213904e0212da06f49739502ff1b1712ae6271ba5fe2e5207dc7c57fecb745c06c41d7645c3f61381f14fb210a436932ab602231739547014ffe03c4a436921199d1ee0246dfdc47c3730d94295444a40a1ec7d1188d78d8b80214cb83c49cac06c7fc8c95490093211847ba5fe3942ff3fd1b7d09510d)
(br 121
(k 7 11 0xd9186491178868da148c8119ab6908588c9881a52052e5b404fc13c6c8c5ca98352100c9b68368ca7b8025e22788c0fdf29e4064423048c36101050d5101bc50c4fc01948f2248198e38c8413114cd9511b230528b1719c7dc24824ce0da2c8d3cc08c6f96554430c048262158282bcb1885ca6243410a7a84201510093f03896d5b)
(k 7 11 0x14e446c0a00a528ce2836c423037069f02869580086a9a95445c0d25c8f22119b6e429d89443147193f00a326d1247c401e39b53c400662055f12fb884640952b6ca8ce0925d046eb0c827b310852e5205010a5c205030d5b))))
(br 113
(br 103
(k 8 12 0x88820881ace288445a06324e08c03190131da60967220b49b869698ed30e6821a8e0a01c340bd841fd7b0d1104a24d3e448c12a7e9804a7d089e4a01c041fb09690d5100da6025a419250d2d1b001176b944418d9f8f203c71920c4f2448e833200d2f06320d8fd574c731ec0c4d418ca3f551a5ec8307b89e558f190131c63b2805659931d0632e6820c807f8ddcd22ca3f00445ec4b551b0d29)
(k 8 12 0x188286208d88510114846446c073621a621067237012902d159c808281684a780d57010250d37291b0240dd89181c9886e52021284a9f6e90c472cd8fe9b8d86888b81cf4d044883fe7d7b2a868d9482f04e9867390ce7212da20ed44194928057d339c868093a68d3d706da67e2574cd3d71f10323588938128c9f81b3f1131064d6536208b140518919b21f94e9958031713c45e09018671c956b8138ba66b2d1d))
(br 121
(br 104
(br 161
(k 6 11 0x7698ea2b6619f80cb09d544638756f144aada38b50f77689202213fb1032dfe050836a0583000a5e2ad91c7e6fd612404419ec64c3e10311d04c406d4584ea5498602213f27)
(k 7 11 0xa106a612360299c1202812369e5a028c48b3ac3431c502446a6360a953091b4f22c01a882806623f2b60f2eb61528911b1883716b6a222c0a42033f22c62178fa79511b53351d60a0198a3882670a212da28a344e26c3d4e225531b14465ade29d6b13f3ad1c1416f147e474b0954403493101))
(br 105
(k 7 10 0x19600f2c64132c84220cc842f619cb06fd64aae64e0c345894c3430cb796530d418b0cb2c8ce38e119099d69e1e58883d60c8e536b59306426b21a0a082f63c85406338e70823015721cea826188cf677906533226018528201190d31)
(k 8 15 0x26a7e20eb8520d96ad729d919002621b230063200c671c0987e804338cb48680f2035b1f907e8076400c4802a38e3207fa32d21a0a0078e320256c023523023250fd08c04250a25a12d21a360e8f203c51e5ae5880af2338e1a72c028ce2863ac84e0d9419e11642b3144cddc20c86da55434a40d884128d87da7885a35c9094ce1594bc80a3498812258f03272ce23016da5)))
(br 123
(k 7 10 0x52113ad0e11c65cc14178c49346c004641451168d98e04b8e5e232845cc34a564297680967064f215310549e0a32c4fa623b594809c21138454a38c988320a6986461a3b594818123fb02454250a52412f262832233f08d887e11031b1d)
(k 8 11 0x110649c626994879c70f2b6d6048e641a494e9a08522d34cac6c690bc4e4e20a664d31f7178374b94a4da80e2819b9708c46b1c29e49d3290064e0fb9245e03311c449b529010b456367e358146234ca4698a98a09a66b34c1424e99acc40d1c290d82f71238280e96849955bc500d4433828dfb0a054060b238e3206d24050d849183a064c44b1d484a40ee291c156dac148b96c1b516da5)))))))
(br 98
(br 117
(br 109
(k 8 14 0x6c9189b9d384fdaccf0f06c18bd89ea478e0fe5e409bd978463e603e333c7e2f6b02636050f026418b0281363bd9ac5f231b4f7ab17dc3da0852324e5f64581400a68fc279d6b0254f2718bd849cd06c24249b83c4d541b0fd414732498918f84f5d30788f4bd9388921b20837b23581827258fe80cd83114d4916311485213a78d8365fb413f906205a30fe92a49236f00bc8a84609232233fc712449191721fd5f7b17c9247c61cc20afa498e9806050f45)
(br 115
(k 8 11 0x2084cc411b7c58d65c86948311304ab80786f2626361bf362c1102af66d01162f6260a20f04a45b0d806015134dc68a24da61ee028d8576d5b15314b0842a89a558d09234c737131b1568203e6a4371a08d0423570103657b931cdc1b2b9189989a627b8471a156f0c4231b024278204c3fa315b37798b530062082808a91103cd6821ed04c494051cef682120de01550d002aada1b40ac23f6b2927)
(br 100
(k 8 12 0x788b14908310d6f7301f3a028c56d5c0507809c98d8930f0518ab8f89fe14b98620227f852e602809c800869880b3a668016f53682c9aba59a2dd0a29b1b010cd0fdd2f531241e129ba9209774fe41f96c1e7fa24ee8f9ec88f3a16ea28430d03cc430d47997c81e2f9dd1b41e0a32628ada7980a5f61afa0238f759e1897f269d0d6f3303e6368656c3dc684432364a072022a0a0de9f161047ccd16f25cd0da5fa35a78d69223dbc8f010d290bec47ee9fc9ba5e010927)
(k 7 10 0x8b14896027c6620654442daa74a87005188f92c61275112c05273f05f163112c0ffc8ae5445e36a6d600d7e3424e80a3e7fa008bedc950f8b90306cbd4f3c0d8147c02ce93827cd0bc6d4de4001b993054b0249d0527870f))))
(br 115
(br 157
(br 153
(k 5 10 0xc49412298cc4c030a646039f00311e7d498426b611495342fd6093c4b690507)
(br 174
(k 7 11 0x4c4927e83ec4f1441f76e0a07cedc4b3e67b8d340f527da49f259507015934f5244155b21bca9879389b85608a2a78e22a3a17d9140bc9a88d1933c9b88a792448a79cf388795122c9a788a22a684379510d33)
(br 188
(k 7 13 0x7f6dc0f43130c494173cef2a62708b46433304c0fbe0625f6597922afd8681e04cd3b1934f50ac132cc9ec81a8a0fc90c530e8fe84313074864a62f26e03fa4a0e93f5249c07051e43a33094f09f68a03cb4e20ff94c0e4b930124e1d27c9297b207c8a5e4fe4e70fe92405a36f03d49fb73043ee1fd16e0f3ebf6090115093c601e7c863ca4d26d44f8387a972433303)
(k 7 9 0x2a03678791a590149a2b2602875e429875e4010222a261e34cea4a0ac9ca44d21898014b198286c28020549c09c043444a41bd829219808680fb01151306e4f79364c10abc9fc86660a784e1d15010955))))
(br 162
(k 7 9 0x260a549392652098a40221a260a1f421244c03a78b14b19898283941048490f2083938312fb0a8271593529c68a52f6014242782a0c548ffc3c4f939f0709fa4203dc850ccb9f045339383136d)
(k 7 13 0x58846f3c604f277b29d304e3329134c42b050d09e0903e68199fc84c583a2149d3c4f0707e44c140e83a82054eb499bdb899b4272b4b28d0b49cbdc1f74f866a3de138cc7f53c14043c1120c0415068d60d01a916c23bf0ea081cca81e1586a5837011d1305034a403ba84226db4aed)))
(br 116
(k 7 13 0x33d4c8a3688c094855e246dfeb31b2fa1392774496f7b931b74a684e3c8d811f1863a68e030e27e368a14f48e93a2547c28c98023fa20170f7688082809aa8b8a326361a9a0ad790115645d10305470f)
(k 8 15 0x9d4c169c54c1284d4de46c0d8f99e27a68fc9c79168da1bcf530f7680f4b29a384e53158460a87d5401a9978461184d4de46dda3a09810a9898182404d547c3a001c6f38ed55c14f100849065f308379e72302ae7550f13531b0024111aa6364a2a86f11fe12381f3585e61b06a626622383bc20a25874a6940181f0f0514817a9bd9c46d640503c40b4fc9c3c0c270bc09878bc9261ea636ed6bad))))
(br 94
(br 117
(br 109
(br 154
(k 5 7 0xab294232b0cfbc290d9bd3f794d31f019312538c1e22130c4531b2345)
(k 8 12 0x2710282130c9888a6b698291e63f12787209b70fe722f10e4fc4048da792a3904db85306d16041b6b49b11134c08c5822620082bd8118b023466234862be0a46073362f0636e92030256026aaa611026f62308c585f40888295234c9b2b7b52af839cf295e536a676a075cc47b10604324eb61036e0ac8b026b491107e4b739106f619493118ef62d8c8930205e7f62179812491f1104494fb19d6b2729))
(br 100
(br 151
(k 6 9 0x3e20f895222ad3104604940dcfec34221c8960413dece4194105010945e279c84a390ff8660fb1c80869b20086802d60876403021949291f41f9569fc8fa3e948db5a5eed0551e7d0109)
(k 8 13 0x1b004120a128366d09950a41488ab67fc7ee0621a022a148d6048f6021a0a3e0c5b2466b1bdb40510cc4521b2a7236a2c08d187202620a11312d1bd8243d899da12ae36a612435020950c28929ca933fa01be54323046431c924ff42510c8c1b49e50d1f3d91374224f2a2809493b2b6290d6f05c0dcd83686466d396040b87c50c1f76cad81102f29581799fe823ca2e3ea364be44097cf283eafa71510d0133))
(k 6 10 0x990202b6808a52c133686d4c0291a05fc188143113816c404612e54c44931883e60f809c849b9029394b5af84e29801490042544049f812a75ad609d572fb8893886ad05870f)))
(br 107
(br 115
(k 8 11 0x17ccdc2f986c18084621844344303e43406a423268461107cad8b739248ea083a0fc9be42518e4110d6f0e4044c14004e493020eb5861b28c36f00a7b9582b4ea7bba9b279109bc0fd9980b986948659089b680115368791108c79251f995054f2923c86602121983c466d431fce50fa998253307fd460e7f6f04450888a4234333045ff6407790960e07b8074f728d5a34cc717f010d1b)
(br 123
(k 8 11 0x2343c2465b40046419a9005537e224e8e988548645c44c73a8c375045cc3564190233a023a5211c5232ed04719070741119296f075c26d08e6e6d0e43464041405eed69092d08c5e4914e0e0a90848d23312868082118928551901f4e42128615564a4692994407d43d3a04a8bcd096240968860084e88a204bfbcd392a49150e359c7159c60b82b223ea1e07ee7fa70ff2beac1fea869c2a6fdf730d111b)
(br 116
(k 7 9 0x86368fd421a6c9f28111b47de8c2da28dade013904e78433f93783ee022480287b2e2255463614b7817c53980a128d95ec82b5b1cc320a234ac8d171b010052b010159b8082888098082801551b430f0d)
(k 7 11 0x5c7f18888153c8344c259b8c8289a0d1b0a2e263a04b46394811258384a2ab4bfba46c35644b9c4812dc50644616c0eb8e81ba3248da12108dade1481404e4098a484de11c320a2902492291b07952543114a48e52c16c64c400e7819092d1b530320a064a4190a94639a1054105409a71b7f89))))
(br 142
(k 0 0 0x0)
(br 137
(k 5 6 0x523a6605955091b0479a3c8d9590d8111af)
(br 157
(br 109
(k 7 14 0xb13f16f15e46b71204b4230a5ac49811f0e29e18a56623e66219a20a96862271f2b2c45a2189c1303988fa2804c4b524dbd9360e5e2b7a308d0c1f0a84814938fa4bcaf81fe8c86223484eb883eb24444178398840d8a44449cfc09c24225e0a5ade427189020f112b9dbb)
(br 113
(k 7 11 0x44520b6f23e1384e52ad07d6e4d7c15f5823862441aa326218da0d6f1acda0d0116c1199a1ec8955b795f711e4812d1ac5e3e0a45a435f01cf78b263d8717f314112f3044fec9cbc15432121799493873179a08b1112dbacfecc2fef21ab21c46f0976411d49d40434cc09409b41798086938869b10f9514408382f76034447109272f4d)
(k 7 11 0x492989bbf39ddc98a61e1681ee220447aec52ed4de564531624f36d6aee4ccf14c7d14cc034bfee49506cf8120d050278286097ac790716e6c2dec4b6022dbc868299301a02459f1141f1bc4b13788f9cabcada48d900c980a56adbc84b58920d0f94c092702343d907c04cc0fab801812733c3e129bdb21fe808699959a219cdb3c43146b5e5491f454d5f)))
(k 7 10 0x19048320bc7446049c330cc25b407cfc4f47ad074da130876e0bfdece53d7c660a0d339518e869948ecb99829971b21ceb8e9680a5947af09ef8a470d69ee6053028e561ca8c00af673a65a35a38eaf8660e8091d8b04f95a30f69e720d055f0f41))))))
(br 90
(br 116
(br 100
(br 92
(k 7 9 0x5cfa2004c40a6ec0d183fbd09480f9ee9bca4948f128c3929dd81951320200a88050df4636025617cc4378082a3918265ec6c3f905f44041c8988c4a5f3ca00a2e7a1244a231f31bdd43)
(br 62
(k 7 10 0xa52405a21289e408886fa5749327a52932a028f4171b04a369e1e86c1b6f110991b0fb01230088fa9eb793e5101004e408d2ba4089e83c043ec05c9e726523880ccb382900a291701471292b01a5022524c83917010507d1701313d009d08f9a48231f34cbd83e605d3edf404a10dc21231f3251b43)
(br 42
(k 7 11 0x490a4869405149eba4250873e27d490448c6c07cc8dbfc0910c8cbe4297480543149e843931b7d991ec07d9190c7cc5fe19f95bfc02d197c84e930563ea1fb6781b612a53cd46942b0ac7d59e248fd89e6a27a0d8ffe61050f7d01001a317c8cac088d878493119c020a19f4602363e81f6996729a56f)
(k 7 10 0x14867a30fd9bb2ab67a07ee64314c8871a566887ec435b07dc1717d97889e79e567a0bc4ad9e0b83ee575615c6d29760168c862f9195861510dc46052b3d33c1b1f0141197c8d8b81b8f708ea423c32ba51843689f74ac431fb0f6fd01))))
(br 97
(k 7 10 0x328b0237e5603eace4e8b5b00d1686104141b5b0171f7052d8da6585c1544045b144172b05110840ca88480c008c817371305022460a2f201090f71a26aa36874a026b7160af0c0365c88560987f89f962080fb95e8809bf583213930547)
(br 115
(k 7 12 0x49a896c6c9f5f82b7f0513252098281a388e098882ba90ac4c0407cd4811c1808444d6c251060226861bc21ca8e62e1ee0053cdfc1100e8898281089a1b6802b989805cb16cc4ac30ce7065e2432dba9482908cf87d118084414053480e49008d3469e6022be63e2051e5a65411044bc4cf20a891ad8110144df469551e4015123431ba5)
(k 7 12 0xa4f405470c71910ad90c098087a135b026028600d1c860ff4e2a202326202e5e26ca8918095b690d34617706a24602026342f31548c4d0c6c1e5a78c3fb44052c1182665b2790fa4351a798dfba202a20a1455473a885cdd060c8b637348151caae1cb16c04d44050c638b892b63262534a002a2360012b2717e8a52072e0c44505034789))))
(br 124
(k 7 12 0xa46c0e4a40d1c164e4399513948142908a728e114e5ac0cb12882917fdc81486b2362387af97e59204592927011bb00a5e93070f6520fb279b2fc3ee2f109c1049d6e1cd65e23c98112709e1c8e5672061365f621e66d6aa20a49c29c24524ef2935904e022b711baf)
(br 104
(br 115
(k 7 12 0x732e44709c9b0e63e4272521fea5c98183112c14732913a57680327c9c6192ce41f271f129044188149c0452a27a2680fa5c985e2f2b6038253c22938065cbc9141c445314d5c6883dd876e0e13283025a818249c042c80fa87bdcc9838b64d2d44f25b927291b)
(k 7 12 0x1cc6c110e67225295926c588da28374ae900c25819485217819385e269442f1f0716e5e96154820211154a49c6c11e959af076ce9387d01f6023ea4e520fdc4ac327514d3d00336008b65272052b25b2f10524e005854d440114978d8b64706462050957636020bf0c1bbb2594d285300b6e25270112c75274fd2e4e527aed0f1))
(br 100
(br 117
(k 8 12 0x1489e12a18f6229fe07d59c6ca545ca5cd020562e5212988085f70482802626ca1c312b4b06222508950e555c4345852c9ad82693430f6093730e74441400959320143056f615b0d2bb230f652a01a55b310be620fc981173254645ca4e46c8ba1c2f7680fb0547c6745e02c208851c09280a8867116044457988147b279b59c04ac15bd8240240902c7a79a546f234059cac092e406bf656c2b056e6deed204e68a1f4e41f1f52880a5647a285517af012927)
(br 113
(k 7 12 0x29950e6524e0b82eae0b51e024e2ec4f36038a6d4075d801292725451460887d8fa808d1c7946925d89c240336712f1b0398b88964a4192d97cc401eee6261939051cc3e128b92a4aad87c08b9a46741c6e940f7b223021be9)
(k 7 11 0x622c948472f33b402e623986030e0a002292101e6df4fb1117078023e1499e5ff11731b00131028a40514852377610c130c808281940809885652734a1e212a52721d4a41c2b03feea4a95949384e0ac9c043c0de0129392b0c40f3983847050dee6521881404e44e95da0055c0880694255d43f626ea8a28384904ec8409295808298145271b5f)))
(k 7 10 0x145204cc4431b5318eb6278804ac8e720c8020a2d8d8a5fe940f0da0510c0cbf80988a43c694f42489c96b61a27f63631c041b4ff18e032682a35e06d44114f2a2375e54814da368a4f42198886010514898fe0154411e3ad838dd294aed475f)))))
(br 82
(br 104
(br 119
(k 6 10 0x4e0289c3cf41387880a1ff52e7e4e1e06ed0529206e5e6a62607b8dc10dabfea737531381f76120253c13684269c3f703071b)
(br 117
(k 6 9 0x6c0a270c40a208249c4b03f7c11b530249d44041394c3c3a3f71343b622b85f70f27511103c40f1c11c8971f8789ca7d4d2701f4b9d1d29)
(k 8 14 0x44715b01b0902808b252164a40fa878d88dd89606f3d62220f8fd3a525b06c030b60e111bc5022361c336b6073b763a1e49b715b168ed5b13cd360fa58ece9da488d9f80d948fa5c4d8d96a6806d653ce53cad81ea3f7011f0019b66ac9681b8900924838dba565c546bc272ec6c1b06d3cb43b4246c01828c5163f20da7ad8410319c0f096d16a06622453a3f0f018283680f044c0b75183678b54f05763e93848d809da0b7147e13ce818b2271b290f1)))
(br 100
(k 7 11 0x1b06d050106c447336b8c0d96c094d28291b406943c55a05cb5629700dd3e8ba9a2e297d30ea2da70047ce9978101236db5e5f981131074a7840a2b404a4a1ab856ad05292f61927e30a59a0b80296391307d0127096d1169ee19c9e35ca0880544669443eaa686298124f5a1e19c4423f748f3ea4938fa725217c87d41ea3901813d)
(k 7 14 0x1a5c0b74411b1102263f1f1b069c79e78b7147e71a98199e2d6b85aa6823a149ca72409788cf6f277978e943d8f6f23618eb61719368fe1e298526d393f878d280129029c6365289d028026219a50ac32378e092620514906942b168df1801050446c3e2474368788430f11443e1c15e384e49e335c3c74f40c695d23a3c8f42d1ea5f64642da08b613a66daf71)))
(br 86
(br 116
(k 7 11 0x93c6d3475f254929a0a664790a65d24740a57d1cb94a8f6860268a977b40958e8185b03e868a38958e83e3947d14002473211a4cd8260f983e626012343934d1b2043bd23880565a18f8098da1801437102601431f4d086110310cfc9521a6cb8678b24cd113d0c04a1335bc43790305470f)
(br 104
(k 8 12 0xef2a236e90523a07d7c2f8fa28bb510042915c1791b74cc9d27927c7e2eb4576814afa28152b48c1c608a948dba5db332a266bc0a4fee657c27af8043dd272188be52458043dda2b44507cde4441c0256898e201d7e4c5f078875e4a46d24471642d1daf0bb1b5904e7e1e45a0ea21f5a0a545da1e45aa2470f0f10045207a4c070d83eda039388a9329bf54f0279f288084ec1292a456cc8937b9f1b2b4f66d4f073f106c06c1c9b279329495f03)
(k 7 11 0xd941af02b490b42324bca18d85a6c892538a53411d01f5a15bb46cb1c6c1f123a34c6cb23646dd23aedaf086590e8dbb41f706e54861ebee20286dda0f1568524580a021eed12a43af10932601e4d7fd9e3e2d90879e1f451b5f01f11f228d903d2edaf4d)))
(k 0 0 0x0)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 8) 279 (0x250000908000000000000000000000000000000, 0x8001241008000000000000000000000000000) :=
  (br 121
(br 102
(k 7 12 0x424762d918013b06c0212238a202460480a090118ab6ee9ed616e5c10958527a4f00c4f14909920fcc6808c8b84f106d2298fc3dc640413c17abe5469c89e418ccc908254f772d670a4031063242ce149069e278d848463493c55de24290f5bc36112ce3206129062aee0b84b2887b89dac170e43dc4e14434c62f692d0131)
(k 7 10 0x4b83c8e2183117d29687b2e9a07a5ca51341e5298caa241e91cb869985a178f41796d2988ca0f436a62e860154f778752c497a8090944327848d84a4380bb979b20b45c2d11bbda8019d004ee5a5e1e16832391286d285e4e85101230d3d6b))
(br 97
(br 119
(k 7 11 0x1dc0b0091661a3bbd48770b2b1dc770b8702c0b2908e34b3118ce1676118472a55773d07aaa0961f8412aab85dc9c2d0fe90e1611c7f4664d15c23a91dd3c1fe19af885c88de0047f48d0c0047f51c66478ee014f0b2b0504d2daf314460ee9c62979296b5813c147612770cc1e44772b1744d09250b1b)
(br 116
(k 6 10 0x225bc00a19191212e9fece896f4e81de650e548c3404656de1ae51fd12a46238ac975b670b)
(br 107
(k 7 10 0xd96a1a68072196b58672d238a417430d032d6158272d870a6272d1967019533b96a1ae8349690ddc4e06c42a67719c9dbe401404345e275dcc75343e30196711a1a5343032ce339dd0f95bc470350c8c0b9f82fb7713c8805c7532d1f51fd)
(k 7 11 0x31cb465ac02a7bb80b6b08d13b08580b35939491d9c47231ac72b5c987654828854c72b5bba19e83716c0e4f8d0047a0a2183eb92362e0fe82cb50513c1f5071b9301c6912a798e0724c1fd914f057705205a3fa0b19016727af))))
(br 100
(br 157
(k 6 10 0x125a4f0089e578ee833d0123025af2d0f56c272bc5c094fe9425af2d01310ba5a57a7825af0bca27a02d652a1c1297d7817092ac94f50c27274170baf38476773dad)
(br 151
(k 6 9 0x2d67013f00c929880d196701a52955aba21eb5dc6711a0b9856d9c049708432ce31290145b77ad3d)
(k 8 12 0x3a40905d9c5211989dcf40959c00f0919e83710c8f344f03801239714a461192a1bb8165d08f574a2184a027ace7e421852e313d10612310240b16b3a5841d5a64438d672111c16b388c0604fc308867f4a00fad8868fc0695d35e4da54670fd0ce09b1010fcc09a9430c4a4f45c64af238fc871fbb87e21c7f868eba238fecbf8700e3139238011701c850cfe940bb38628e3083fa66338c4e4046729132424b28812011743136a2810099b8f17ad3d05)))
(br 124
(k 7 12 0x1c8cb39f99821b38c80e0a15a1c7e434a2b452278284823859f8ad87050705ea17acd8fc94a2f523b7801f96799335b3f062b619cc4fd1c2c640c43908a927a384f2f5386b54b0e0a09e2b0e4e058bd44e218cc17b490e9484fddc049690c6baf10c43315695a12026b47b4377871b)
(k 7 13 0x672c44eee3fa0da5ebc1dd6c6114829e9751c3380c0613f011967270236112cb42709ce47f40414118fe8dd78773105cb64611cfc2e0cadb39e8011b1384e5e1847a0a2e0ac040513c38467ab75a160362787ad0734b050b6320613bb87650bb88317071baf6b)))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 8) 279 (0x50020908000000000000000000000000000000, 0x208001241008000000000000000000000000000) :=
  (k 6 10 0x16c1b291dce528b38b6176b1100e19770018397b581233eb8347f44429a507f47708918321442c459ccc3c0fe822ce664189e36110b70629971dc22296b2f559)

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, true), (159, false), (154, false), (129, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x20050000900008000000000000000000000000000, 0x8408001241000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, true), (161, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x50000900008000000000000000000000000000, 0x20008001041000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50000b00000000000000000000000000000000, 0x8001041008000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x250000908000000000000000000000000000000, 0x8001241008000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (131, true), (147, false), (132, false), (148, true), (126, false), (120, false), (111, false), (129, false), (123, true), (153, false), (137, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50020908000000000000000000000000000000, 0x208001241008000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.result

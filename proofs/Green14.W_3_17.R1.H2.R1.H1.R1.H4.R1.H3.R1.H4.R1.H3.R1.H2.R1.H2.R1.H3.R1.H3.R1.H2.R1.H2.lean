import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 4 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 3 of the center.
The branching certificates have 153308 leaves before up to 9 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 180 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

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
def choices : Nat := 0x211010ac19ea0c0ec101cf77dc09f3000a3f5f01e7f095d41878bbc342f7a0a1ec210fbe9d2161988df8eb16b784ef00e37de62676881d8e771bb84829708d058d71b3c99a2215a7d20e863141ca2e18b90543c6db487e57220e08a35230e5b2d6641d1563d5f8edccd86e8e8829727b25c4301f33dc0646e0dc808325b0d9c863d9c9a8736a939a6da36120b09b63ac948d01928894cc3b9e9706e572617ab1502f90a605e268ac81612d1a24253171766128a79965e2a17c929d49aa88e6734168fe762cae532913aadc86b629a5546c154131527d622cd74c5382b4a46d3298d5ec033284d25b2e954d66f652d49aa7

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
    trail e [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 4) 279 (0x1040008110000000000000000000000000000000, 0x10840400000000000000000000000000000000) :=
  (br 169
(br 122
(br 179
(br 160
(k 7 11 0x7a5ee5c949b829b901b2529cb7d0e45f898dd0a1a08d0d060583a38c29f995bc0ecbe76d425febad93bf813050551c279804b91f30f1ea28399fce585f1397ea844f84edc3f15713ebdc93e5f0ff1067f2098b61e3e6098b6e218c86b61e7187cc34045f13a7f742729dbbf2b)
(br 181
(k 6 12 0x59db3f703c192f7034a6e4bf034a389418fe6e4bf01b0a0d41b0b1209aadcf1819b92fab1437e04e14fdd7407ee1e4fae0683f1faacaf83f55913e32b06e1fe04c1e730b27bbb0a373f777)
(br 167
(k 8 12 0x55bf5b0ed94633049fe1310a865d9f84e07fc288543135bbf713d0858963214c62f306dcabb3f06c17c9fbc2adb8a381fb9fc3e6fc71a1284bc2f50f1813bf228f981fe0c8fdc3e615d0f1823ad8b97a88fe19072bf0f9519fbc28682f4287f8643f75087ee5eba17f8c5e85290337217ebf2e5db216e4fdc6c396e4bce36b85ee32175ee4fdeac5313e5761f30544fae4607f96a352f5110d3e778b77e2615e32b0f)
(br 195
(k 6 11 0xa604921a02e1a122270416efcbcc25c4f4178ac3e8ac5e12367a01f3430909d4cf44a2d94e2b7e3214cb28ff6f0b2562a158af0d0ad0cf4257cd7290f)
(br 209
(k 8 13 0x2a6a2784886de26112ae0b490e30a02494a1bf730863f0902dbcbf5b29130d07ea60b2d8566b8c8a8e22183ec2a6a1a99463a30fc675e85a18487210d7d3cc390ad42e77e2aa140d51295b130f06311a18785c1fa143442adb1c48b6068982f0d175118cca31834e343b70345c1f96c344971a187e1cadb189aa8c13503f1aafa9f887ddc6328fc15af8df8c8d0a860dc8c2b0ae878d0a1aae278fee439f0e5940f142e77e288330a72b64f84c19853f7147)
(k 7 10 0x3caf624fdc671bf596b98919072370ff1fb85f391bd641afa378fc29392c889854f8693e0683e14d4678c214d43fc13eb7be798903f90ff7361b39fbbb8132c9e87e8916cf2731fbaaa380b6f3283a2e1a1e624650b61a521b6705b0d290dda81616d3dc3f70f965350f2f))))))
(br 158
(br 186
(br 202
(k 7 12 0x6986a2203c1aa23c88d18f2461ab4c477a0784c29cbc0c2a112311ea2f0feb883fd1113bdb706b4ebd1e40063aa2f20556c8b1d05919fc8133c88815090591d3812c109de97f83a235187f4e09dea79c481a3f044020269e222ae0889e1106bca89427f6a6d8b64f730589f5b059f829db144ff4538fe879a6ae2346054b6e2388ff40b0f11bd17)
(k 8 12 0xb5b0d004445c044b771099acc80104c7ccd55d127e203571155b8020e8aa2d5f5cb7048351f3cd009791813350b5111b1bc22b20d172e624099a85906da8b973125ea25e82f9935224170d027326aa20a93e15398db3929571126a3986a8b7a81ddd074a48b4fb9bd89f45857742b8aa2ca471116219e8882f3d7115c161e6a59068f9e681ab8851390f068a851449c9126a0d1301e3))
(br 174
(k 7 10 0x3fe97d4278446fdb5171bf59d44790133551990b65ded03a229339a88bd4817f6e5a626f2006e26a04d9c03351104ef6dc0bf6bc937aae2a5bc4fb37887f4e17ef83f0f4f11102971068447f40f2fbd01b4e090356c1d11671707)
(br 170
(k 8 12 0xbea04a5ee2904cd47cf8dcc3fc11809141c8a41c8880a6f1d081761e023f72ff4d39d48a1498083f0e88e22029a0d4a2bea06a7e63e7c60b2a22e1e63f7732f0fdc27a8bd0817a16d83aa125931833e4981611251303ee17a16d8aa29162857e59a7e508b72b81afb91671cd110fdcf236c0e9c2c891459c93eb14893db508daa4753429aa46d262bc58091adb85fa2e1be40f33f9df892f7307)
(k 7 10 0x1340173e336cae00889dea6edc48381ee03b98513d00a2889072246a1e7181c8d34bc268510b73e30093909a11a7cabb9f19fb8e6cd0476e6f88e242471b38e712a25e2285b13058d85eb8ad8452309b7038a889a2827efa8b9c482843dc2c2308a7c8a5cc51888bdc251b45570737))))
(br 186
(br 161
(br 202
(br 102
(k 6 10 0x164094308b7a8b07ccbee1e3a318342c0983d8c0f5906af8eb15d3c475b3542c2b8feb6d3d5e402cbdc515f727c92afc8a065ea2c5e8aad5b55f70f1d11)
(k 8 12 0x22ae2bc496e02416ff31246088060f2fdc40f0fd444b63a4e11ab812c127994e26f45fb22aa44a04494ff4018897c3dcd4d3343b165a8be5a60681da789669c81d8b024f5176d541b71ea0311b734c06d5047d35579591144a8b1d8303dc47078bd27112f453230b051253fd6e8578b12a28eafb803cc64977425164f5157cdb0ae598fd4f3cd6f071db13026aebee0488bdb59cd06a6daa899b6b2068455d7c3c88adc53890ba3))
(br 226
(k 7 11 0x11350cdc34f30d44632ae19a33822b932b2beaa0748c2dc449e6a0791cc84f089f883a46ae2b8740ed383b42018aeb69ee018066b5f69e20088a591f300cbcc572cc085f7b25116b39a7e2aa8603fede03591a6b54f10d17)
(br 82
(k 6 10 0xded8482ea44c8881a17ae2f822c1059a8ae0b0d01e162b8e93b7807eb8480eaa832afae0783aab52f601e6a55a90176a391eebe68a90f010292ff29eb83b03a77ae52ddcb8f43)
(k 8 11 0x112f2548b9d754ee8a90d0117ea9010f73449334bc2ddcd4bd8caa8033cacadc0784b056e3b0601801888d8d51138a196ab30636ea4345c2e4446cb21cabc2ca79e68ae0b074e24e54acee8389380f0b357b0e73465bc335bd3e49a0f7347cc5f8975d53ba2a43c0454ae4723dcd03ccb9d71126a0d44d6aab52f632867e25c8aa00d641a2e5e165554603a22365180d6417c17b65f2d317c3a0b1fd0d17a951))))
(br 149
(k 8 12 0x27c26e600f96367e01d64123b81c4c4416d5c1d7c2f44dc4b2cd398cd190b27ea57070bca44c97b98880d570226a4f96c344c039faacafb788f008225b1f8f186a044bfc327ea2de983898119fa846b613120243c011399044cb3f10441f33f1e313d5e11070248d5d0c0d80e293f01a1ebe1e5460e0394888fc83f8b01d7c0ff8c95c453c2fcc6873e0554709a1b18357c0381f9a5fb9cf82ec06e5e4bf7313115b17)
(br 167
(k 8 12 0x2c0b5f0741e4e0510d650342d7c639f02dc1dbb283f5d00f0dda86858391f90b50d7fb036fd7c452b62e228e2a8bd0b2d878bd0b1557ab60dbf0896317a3e622164a07e5b554f114c1ca41fa8b6292e9aaa82208a1807b1858a4d6f59416d8c1f914889f85ab4f6d6c161a2e14817526d9b67ea03fdaf260683f71fd35c1ab187f97d878f9b6c2ddc0b16c0d5f00ae20d318589a2911db07a313)
(br 173
(k 8 13 0x12e09d54124606574734f05a883989bdb344184822ae03cd3d553c4570ca4745ab8fe8164e47ae03439c5932be6aca9f035738b03a598b0307b73359f5d0b2aa09849fa8732fbdb353c0d1440a5fe0d4beccd5f5190be3005dcc4c7cc248b0508bdd225cc3fc03c5c2f0d45dc092bede11131496e2722422319a6861155133f5334be4584d7d53c1b08d12175f5011574485c465fe1a945dc7f4bd270b07)
(k 7 12 0xcd03a7ccf8014b66acbc61f99bb603f222ca3fbf072909a0f751669163b89bd8bddb5f83a78f62328b5c144a5bd40a09a2def8c388162499357708c14a9de8a61c4a6f6fc1c2c3ba68bf479f05e268b2a43dc2fc4cbfe37b07b66f1944d4ee9f33ee62a43dc45e6a685ea97b1909c5ee3295d)))))
(br 151
(k 6 9 0xc8069a038285a0407b85819038582a388a290474f1b2287b8149fc0a6aeac45f0ba190b4900b0702e224f058c8d87751304220b07934725)
(br 102
(br 193
(k 6 9 0xfdd61ee587ab60d8b20da192a782c4441df42f12cb94828bc87451b97d2a4a154e5cb8a85487bb990c378344ec46707a2c743189a2cfc8b0044a45f588e36862d8fc3c1d29115d)
(br 200
(k 7 13 0x94a901402128f980694dc879f18098f4477c9e2d82c52dee2f0a3160102226093d01412112567077d0520e02ea414d483808bea2782c05b782426ce6f99c441c965c0462d264a016c401028169b7e02e2c97addc33839168a1dc0307112503e60e050770388c992f5838d9c34071125291cc1ee1cc16268b53a95d)
(br 207
(k 7 12 0x558ab454ff2ad6caefe01e845e0057fd0f3016e456a65c55bfb83e4128da7c2407150f42f038aad808928562c831f8525b0d88a39fe829b903828fed703ee1bc60447f43ee0eaefa0978c079f1bf9ae146a46ee40a879ae425cb1243ee5a88811259fab0706c8a2522dbd53eee324f859152287f7ee204a1a169217e4fc27c220f562909a7e377e31834631125475d)
(k 8 13 0x4593c366104c3a099fdc13b127c267e1d071cc57be8030b4d22dcc1d0c338fc4ddc4d1342ca973616313e52df278399e805622639ac47703d5cfad8339f89ae9624b852fa450ca188a3a2ae2066c43ddf0585f699e81e4a9e2c44c3f8b5d1f4058740b5881a68380a0f2f0c8aac80505545640c91454244f0a95d015b054025f9156d7c2e809f8dea29b11304cce0c6ce26120c6260218c4d7445155b0b0d))))
(br 95
(br 200
(k 7 11 0x16e0d7b44c522384d6c97069fa8510888d1c351302223572892e6b16162386a261ddf76c133f500efa178af0b2e520346b520446b26856f505efb7e450b0101c11cb0d42c0bdc1df42fad485ee0f2e372ff197c665838c8cd0d5cd3c7ea08824a2028225193350b77250fd476a8b3845b3a895c8c2c8e6b6118b0464c5eaa459c6038e60baf262f1cc0f74585355d)
(k 8 12 0x1261d80d297d045351c0a55df43796c9cae288446a172f160340582b1c08e20d08a3808ee0641c19770f33ad52297f012fa0dc1d7cc39c7afc8a2ee38c1c672c9401228149f20afc6fa05290af169e0de3f203810b346234700896c1ed4890e87cabc585d58138884a16925fa1408dfc9c08b2a927c237e25475d32c289160efa524b9fc9f2db14808ee14bf86e50aa65f2c9427114239f875340f773850523ab11521eee6261549c2957051291d5b2c45487bb99ac584aeb1169a4587b9a8bf22729115d39))
(br 193
(k 7 11 0x8ecd8510c220f714a78590ec584f9115f250e211094584a1f41ca44ec42fa3822428455ce2121fa8aa570747ac9e81d5d0075da945053965cd4cb8a60ea8838a9ad90c511d35d62225216dc41219e6546a5f454251af967f054658892839b8221b032224a3884c1311011c47313b1770220e02212be7a38852276228811b907157da3)
(k 7 10 0x9717e3e62f1cc8b0a16399168b3e0e60eb20fa0e039b6ee0a27120dc1d5ec4014dd5c2bbe9145f27c8a4144c4523caee63e8e60a0c95f2f7c2be9a791e17a14be0a7eab27a2bc1ee1626d8832e615d1c35130e69ee399aafacf8265915c762c2895f8c6707264573383cbaf871acbace303e5ef93c5719d442c07293725))))))))
(br 112
(br 90
(br 186
(br 167
(k 8 11 0x40b04a61e16c344c41adb881fa888810f38add980887c8c7da261fb7a0295b7103e4b63b022d83469ad85b810316c36fc1109985815b290443b039b752b64a261c83c5a3882a2153dc1eab61f9a16c4cec29ea44630ce5530a53c6cfb83f19916a7e2798319a763c9c8969cfe444c50c01834656331034621e1fab4c633d97c894d316cbe4351c0f10cc4523f516c3407251310c031d00dc4ed03d6cc291281a03bf43138109)
(br 161
(br 212
(k 6 9 0x5ec2a3417cde83e58cda904af68b003430f309ad3363414e2c0d97b97d9a9ea860f4e5ab4c31879a61a3343d0dec11ea860f4e5ea34fc40c8b03bc823ab862b271438583)
(k 8 13 0x640e3a08af633823b05f97bb3477ae1d97948b92f04a7ba7ad19116bf228969c1c3cc37e584319b91dad3af34c247976ab4298510b4e3ce983a1ed8b232c6453422c83c0fc11f3ef0d343593887e23ca78b4c5c3ce0c036f75ca122c222e8779634879a1eb9480888543d3db8334c4308d38798bdd76de58384583e59aead03ed95a1e632ae17233520798381d11cfca42e6a73464079e683af885f59088cd37a94864830743814d))
(br 173
(k 7 11 0x47e83cc676c0c43ce9c3b8b04e180fd34ad83d4089ba0a099dadab807ea4e687f73050319a7f2318ec24028ed6e2d94768fc4d43f1b569c1eb8f6cd1327f5b00a1f2cabe0b6d2fee75213cf0c2db1844651b7bab60a1956d243cc3f900caf7b963987cda660829248f51fb9cc0679118307)
(k 7 10 0xbc0e0fd01d9a520768e0ecbcc4ccb8b296510a576f56680f365df83cf8b98d11a7ee0453e42676520731052ca4d0d2523dcf85263ae19a32736533536a57415cca069fa3bd814f7dc9fe3cdd36cfe26dc9497eb904b282861d68c886429b75a7e3b29312d))))
(br 179
(br 178
(k 7 11 0x7f0f15f01a43db065051e479431a98dcc7e9423354c0a66d7dc9e976d77f1907aa114c25669ed0cfdc508287f143cd7fdb3347a66bfdc9481203de50c310bfac6a1b06ebc99758d6c427a8d84878829c19887cc4a418b683290d7bc3)
(k 8 13 0x5f9fc9ae3f90045eab9972d07567ee07ef07ae2d8b64f5a70aedfbe08e1fb989f8a1c1e185b5e826fc8b971a0a4dc3f707ab607b9a7e21e0503ca4dcbc11c623d7fd3f10c5de1bf34f75c640107adf9a205be41e3ba3d87ccdd65abc3e440eeabccd06bdb798c810ca4fe481195f9004325e2d8023d091b3f78db900200dceba8465b6cfe45700eb9fb839b280a027ee5eba0f98bdae6ec78322863ca1057307a3109018ff03c55e22f01343ae1be70cdd2ec3e77fb61e6bc4797fd0f1024e74250ebc782f0f18d297f))
(br 151
(k 6 10 0x921e67f07250310c534310c536a6e46426c29fb8548294bf9821b1628e31050c5341eac2c41c3f589482914810879a11314d5d)
(br 116
(br 178
(k 6 9 0x2a2a734941d9299a7a521340dc3151e8764ade60c986db2901a52fe254854c3074cbb64bbb5e329340d15034f40eee928483d06eb186bde18c87a2050c220dc329b1)
(k 8 12 0x9a419029a2b532e3bc9b52323281bc3155885f453d17c5029b1a097bcca1fb808d20c8c407be092f78735f965102d25f50103bba12477bd36a57412948455d55eb8121f88be6f416c4cca3ee479b492827d898fb83a1289f69a6ac733bc123e6bb520bf2bd0be426a4045ad4d5c6bf8034f821f7da83faf2197c8784a01d7ac51c6f01834c6122e2696396cd10c2f911e9c449594110549a254900a0210c3c1f2034d16c110325811d0f4114d00c024d81162011f90065c342fac405736329c4ddf11251307))
(br 193
(k 7 14 0x1ea56988149888ab89f613ec35e44fb0c45d8b0f531849f808bc83a341298856b60c15b0657150c404ad3d1755a4a8603404ad3d1284829adb15b0f48d0165856894a552b6fe2689b9a0d35d524abb6615c9a2a2684a285fc7bc329adb115afe61fac7f8a4f5bc0c4045498aee682691aee599614aa5fc39d4ae8861130c29dbafad2565)
(br 207
(k 8 12 0xb6e21a54e4a1c69d3471011e9fa83d590e9f83b0696302e2066087e0fc6c7a06120560462220e8242e92e0adab9623d00ceb01c58e256f598c091f531cd016d1ca6b6c47a2283f8db92a5740f3007bea741e1d68a83f0522829b1ad310d0223201a11570228e060eba03a1f25b0c4441c310256ea5fc1d00cb6121740ceb3111ad25172c44718ae80faa1824c5179a0c80f35f903dd7d6a42ed4bf85788a386f1f917ce6b716310228e495d070ba2221988120e87c9bc3b5b8bad2565)
(k 7 11 0x28642924c065c588c8042c43e5ffca634194b826dca3454658cd5d480aac43e636fc4a0e0f4240f2c5bc523f25598818a2d58956dfc398946465df978ca659f8746573a900d3f589cefc02934fce75225075d)))))))
(br 82
(br 170
(br 104
(k 6 10 0x1420322f5a04710a7dd3b4c5c1f6c3f72cc4d508b839fc9ba6e966e13f70c8acfe4678fe8cf1fdb570d0942009583111328a11f90d17d3d7)
(br 95
(k 7 9 0x212f90902e113134c0fa70729a10ee97c99a27da3a2c5c241c310725fd47066acd717948ac27846f03e45fe4fb69879520243abf285a12f90bc54a9a7db4c011bc54e1ea0c8bd529f68e1362c76d4a100f4f5a154d3942bfa6f16735)
(k 7 11 0xc7a43c210fdc140e3a04a0e122e2a40a073f054ee928181e161208a06120f1ba1ea15b740c5985d38898bf803013d27e1fe982d15858e90b09a70f08e7e01e980305848166202e060bdd1c83d388845848588b10848191645949f8ea6801902b609211d03e6058fd68484442b0acfe403fa54d3f785909a85621090f01)))
(br 194
(br 125
(k 7 11 0x2c43467c19084fb3f1147606122e1a62e05f3e34e54896d4a9d34383048782e33ad80fb0f907d74c2b0bca78456aa69da65f26709651d616650a425eb1705e52720175207abe9025a7dd1497a228480908bd012b11)
(k 7 11 0x22c756c7a064942c32f0808562f56c84213d07ea0bad82c84940b085c2ca5b1e078ca17017294734c3cb60cb72cc9f62e1d5b1628e23b1cf444fcab458791d810fc2d651621a58b2ada396abd0b42504aad3ff59d8ad8b90ab8e10f45c0cb70b9f9942383cfc3390b2968652f93f50845e908e842158c61f521e1650a7b3329a61a8e0ec0c845d6c00c1f367028b0b09))
(br 186
(br 206
(k 5 7 0xca624796807312840eae4a0383ac303418de8b57151ecbd074d)
(k 8 11 0x17825343dd48214f11941fc25e03b6039318501152023f201f52395f809784a108088b1d0543cd416b282a2d0f097bc301512e695203862b82507c30ca1d5b0637a22023f2074650587e1807484076c0bb28770d6c2a4076c3f0e82d476534c3f0c25ed3d40c55c02bdd70c43157db0c40886ae15b211880e1cc9ae039fc84f115c4f1bf1a7b50ae171505cc44f117dd081eb50010f5278988bd38fe82e16abe9ed8092501f9a5a0488eae2a0b879112503cb4c432988ca8e3296a2e420fe8311fd0d0d56b4ed30f01c383))
(br 178
(k 7 9 0xca151299ac73d01232a12d0741684b297c8ae0495e9c319902d00e9cc47f41698e9c18b84f557084ae310a80f109194c497740bca503620f3062e2a0f222624a72065217b091061e65312dc3)
(k 7 13 0xab0e1ab2686e5a7f39607f25a6e0af7b9683ab3f70ca9a20c3c3f7652d016316502d4e83211061e22b296d58ca15065456f3d15c45652d0c5372e34e96d81e8889302f4b743e4dd0f7ab05c010b2b817032be9857008eefbc8e90743e60f7ddab7b4f505c188be98170105c5635b617e8cbba2b83ccbd20256c2a2f5706229342b9b87a032bbede89a0f73d8dd15458dcb07)))))
(br 86
(br 154
(br 179
(k 7 12 0x37af400af27e8e1bc34f43c8c98ac86f3d024843504a38292ff028ce3262ca23dbc21068cb1f92b5ed1ed43d0171ef4d7618659dc40789862fbcd22c68c3212fc5fa0f1297f0f6cd04d6acccb05f51fc9bcd0d5f6b727e23205201b94f70a5877a19b727e25f6793f730c5fdaaf4f27e008c54c0a4431f3dbbf8f2b0f)
(k 8 14 0x3cd4a5941c56c867c02515946587852de56b29c83265b98629a16dc412317f01e860788949082ba2e5865088294e39e80e7343cc40b7037ae20fb303ce38e17ab6e2088222f7ac1ea567ea639865609ea61b5cacbeef47140a19483c93de3d56a04af53f4af6d6c3c840d034fd4430beddc3b1c8428a12b60e65c0f0ec7e4acc5940404ac803e5c339766722c8cb61cbab43c61deab4a78d0cb8e3861a1a395c19e863f279475904d4363daaf4196f710038217e322943cd196cd3c8c8a4db01c70f2b15))
(br 178
(br 179
(k 7 13 0xf10b30f103c5ee2b055f0ca0a50ab9482e59817b3bba70d4f60de0f3d18e6a06ccbec577919b914c14bdc788210843c1771a79904259079895de76c0f03de4790f10840d328a61e62717bc3)
(k 8 12 0x430f2915e538e15e521acd3902e620cb0c3f4651f80d471080ae38e17809388798c902afba04604e4a6c4db063520f107980963108476d7cc0423b6508c78accbee8405cc4aef3a606209170d17c05c70f152c335048c594b3042ae0b98bc88d3928299c84a0ddd1700f5e090fd01c79572b0ad020db901e32079c71c1e564e3660653f411251a606b30c5e4345f743ced8f3ae0223f05079497879b9025dd31def6e9c64ac3cc07bd82e0618b4c69988b82bd35779c315))
(br 186
(br 66
(k 6 10 0x1e021fb034c1c551d6453a38b83cfc2d0220200487b42e5862202ee2c884cd0089adb25110717002ee14e2e220e1e620c4442d80909a418888a725210757)
(k 8 13 0xcacf378ca1232db88f2d0a8c10856e0406f4108488e7e0a96dc42904371bd0131171720236c06a40f305987a78dcb6c1e6025e23cae1e47dbb493e251680b97eb6ee4210f9e18a605d6c5b1687909780bb82bd9a2c9b720080c0aabbde1c6853108a94710b996a1703c36d8c70f19a2e061c41e8b662a1820a4910bd8be7301e19820481ed928079a6d99ccf60840f1f37b25ab07a7))
(k 8 12 0x24815c7110f4620043dab12d9ad90ab80fd251d20fd47b10340fd5f3699e802a383c3f58e2a04a4d3ff4731590842388ef869ad90ab80f23be89fa1f223a9c470d0f73f025db1903dd7207bbbf0e5c00ac6e40883c8f5bd2c74f0d723e60089411b10f37d311719463885677ae2196e23f22387e8c42998c244fd7129d9e42b62e05a7e2a4437207e998ac84a2d1085b073f0a6d33ac44255890838228f990bb988b831248758b98888b112ad8251731210757797f))))
(br 94
(br 170
(k 7 12 0xeb81e65e178522f0c8031f8bed838b66503f53c43280c7fdfdb52be615d6c5b38594ae9ea1c6a40fda0199c26f48af8e220fd4f10fce904d3f070fd25cac0cb30fdc0e134fea43f404aef27f23281307ad8095c171de2b033283e62f7f6f07ef6806b33398e220fd4f1a100f3ad19016840f32f01fa020799f9c6a4029129fc8e3de92b60fc07be222e0fd07a7)
(br 194
(k 7 11 0xb31fa8b30012f54de95ad83f69c2f5c4fd46511cfc3f4458e81dbd1fb1f82bdb0eca43d2d715bed0020611c14fc5a1f87e98e160fc7f413575b01e7e8fb16c1fb0b05c490fd3f1fd0ab495b05abde818c756c16e18f0161fa3f60591e0b83ad9f8110757a779)
(k 8 12 0x3f6ac07ee1be803f5f52f8624816ad3d77c0687e8370fd3f907f662b8fa7e2e01434010f0fda70f30134fcae09809fcbccc801128381fa652695ca93c8a9bd0863187e83bca7a80ed80257004ae9ea2bbc8fd70c0fd03f2bbc80a8b0140d141c5414c131107bf1d80815de4441c943ce9cac2bbc81707e9e95f7c170ac2bef8b8883f69c2bd3e181ee387a1fbbe0b80994ade38570aef2222a560fda70f3ad)))
(br 102
(br 170
(k 8 13 0x31656701083adabd995209adfa322f7715c03670128481879942af675a0680d5b0fc622b8e9cc06236a1c47e3a34cc61206ce18cfccf1490c0c749f80c442ba38a6113110add983d38657113ec458eda9f8458e9f8314584b282f312f7ba40d9c07a9f8424903b3ed0220606844c4d3018539ff94fa60e22062222d9083d9ab9da548fb9dc57ad09aefb914c927fe36d521eead1fd1fdde4daf073f79)
(br 178
(k 7 10 0x6f993f038e9884356c3f0e80c469c6ff68315b04a06134ece169342ed6e9cf45b00fb41504bba62056520612588956e9c3cc310127110f68255ff0b6ee9d6dfecc0d18821b3094455c1ee682d7f0d3f79)
(k 8 12 0x24ef83c220616d2442d3086cc6f1538b76622ae29df40f3035d3720a8f4114dcb0f91732e1ee7e0c4fc2d6f0ceca1fa1f81271b35b05b01878b61a018898810de863a610d9862220eae03822530c45a1f203879f58052f0b63c29be8141ca5523b81eacfde5fc4c9faf40c5fc0ecc00376db0d5b002b60fd0a9b60331110060240c3f43407c98c9fab61e04231015b0620206237a15c545c83cd34c4189f82a06123f83cd6ece9c06806226269acc0711570c46bc795cb40cafa81e60e2a00a1a2647013f792b)))
(br 154
(k 7 13 0x1713f502d7f0b41c484878602561f7a0b4021e65671c438d38b9190560342008c5fcbec3ecc10c640a9fc959f88031eb89fa99c3f3895ecc2b85ae2fe3882aae577ade16d4e1e0e9fa87a0167002fe0e113c3012bbd1109a52077bc040724203422ed4cb9875a5481d08d38237b865614e57865d658312d2cccbde2e8623d2dafb91935)
(k 7 13 0x17a1e1883f5012111770716fb3ed00ae2a013f9351107bc801b7b8997b40421e618880de811c335001131888808886f4043de5dcac673c8ce338011d793506a2a4059d3c4078095de57d4fc4651faacfb400b38ce5f6004441ef2eeba1947ea0d44ecfb418c3c211588dcbc8148e826226a15c3ecc0b772426a03f44c1e210501fab1113167a7ad)))))))
(br 102
(br 178
(br 147
(k 7 12 0x3375ee58620c1c09cd024176caca4026ae72536201205a103ed8538616d54ae3084bf851c33913e5ae5081f6c08ab9441386564a2a534052900a9b721487981486abe1807a680e53b60ee19c85782807d797e5341f6c07cb87e6074f01c721386562a016841b0f13f8279979fc3c59a1494362af0ac52af0d0ad64176c164fc1e0d790e88d03ce7ac091b0f1c32d)
(br 157
(k 6 7 0x669c98e4a149ba3631cf49b720a27ec7dd0f31501eecd390cace10f340c2a108c67ec79fdd5d)
(br 127
(k 8 14 0x6e988268b65031149c89852289cc5d885931108fe03dec6386261441386365a0594ff093100e520e4a4c4440b0253c09e1f6b10734ad948675b3113009c32d17e5cb5f959a9e5236146c4d70485811948498c5b68cd0f7149865a0432b0f7310fc2253167a458b26218ed8711fa396459a38387982911638afb92d3d13c22311441716284e4a4290c6bc3107d848a3090fd4417160eda4587e8e24c1ee0e458da7a8c72195846713909e46711b11da5ec2c90cc40b8b1d11caa05cb8b2623784434d39f859d34f5179c315)
(br 117
(br 197
(br 224
(k 7 10 0x2db1c1b110b68607dcf86c1b113d15e72dd01c83af2b00e7b391ec190f3dd1b1524c8b01c443edb416dec0a269f2d1aae221032f6118475c0e860288c22d215c4c36ad8885bdd030db1)
(k 8 13 0xfe079873723236d480b790ed620631c30bb5206ee41e632c3afb0ff5eb14fd8d21ba109743bb03816d45b53d46db90061e5b0f31ba90bf2508d848ae3484c223e693b1024b10590686af17ae0d241a1ab83fe463ea0451601a1878156f5700c8e9c0a85f23686b600c9e111b28cb62781eb7aa7903c220687a7865f60641c4874f122c6d4340dd383c30ad621e616bf8077f079ae83f01a2e9c5118bc862ba6a84412b13b47183cdee9c3179435b1c66fd5138dec4fb07236d2f))
(k 8 15 0x5884f5a73f9ba1e62d8441888c1842119f042119fdddb250a96e87b82b0d7b0f3087ba390246c218dad9463cc1868563c80c6e9f0c547b01b43088d33fba1e6ba30c541b079c37b43131ee7cb4253f83dc069579f1bcd7e06ba150141911250f3153720f306c1b5f9db4d0224f90d8bfee815268f46ce429c3dcf401c1a684182f74f5a711250118ba715c318e0c94fb6221ee0134e160488928512484486af2f7150f32b01ee2607bcf81ee4d1b0b6268112f70f76f31b4f00fb0f7268d8481fae856ec1f61534e1ee17160bf2bb9321b16d07))
(k 6 9 0xa84a157f1009a70f300957d38798a9591610cc57404bf8ff4218823174e4a17d8b20db910e9c07fd0cc70c45a18355c57744f85436ae0841af65103424068498e18699f7f2d)))))
(br 170
(br 202
(br 187
(k 7 13 0x9f570bc2c9f5b044ef1b0a2da5e77ad4d3160634c10a2d9c2c5b252fb0ceca3483f40fb407eaa95de403319df26012efa9031b458be9c0fd06505d388da9bc2f4fad9a655153ba2fded06409b3a73c81bfc879827af2b76a45e2a79432360cc587b86d3fd493e67a7dfcc36a895c44654f84c586d0455c03ae36934035209b1efde32361fc021282fbf5c6d2c4bf0bef3f993a3)
(br 167
(k 6 11 0xc67e260533f470f71b0b6d32998c4c428602cc449ad908630b13ef01649ad9462242086fc6ddc18c4c11217d02d888e4d334c606d1cfea4722eca40a5da686efc214509)
(k 8 12 0x1143fc06d5c844331dd00f3bf056a572fa10917529a0e84a28df8184aae37de0bee628a09a2d940994a2c8b1b0c515b54c748e50f7ef04a320f7571b15c4594f7ba4934fd791603cd5c5735f422cce1ba974874d3afb86cbf42d8e0aa2f35358402d492605bf087ba4a052232649aac3dc2f0bc15261e6ca0a40a1bbf087bae924ec58e4a39572c40a39549ba4afe178bf413c7ede742364581125b1936d000cdd10e9cfcbe46c457dc00c7e36db76c74d47)))
(br 196
(k 8 13 0x1906c1b2906cef4d191fc9a0d879b98e639aa8e61202c3cc1ff4a6e6a5c3b43cdf4e94d31610fc1eef19ae57787b1cde68609a7361630901a909a3261398423f30bb3989f58b642219dcad8c06fc9725dfc398a53c7e9a309cc0e9ed44111cd465ca59409845947e027206d3c6203ccc41b15a8a5ca409884216f31fd084393143588b3538fb8c7da23090112efe25cfe72dc61c5a4a7510f3736d)
(br 208
(k 8 12 0x90ac394d43010041865c7dcd213585442c0c606860bbb731f31cc21012bc23b188424730c76c00df8f9a1dd80200a3b489a00b9b0cf81ee4bddb343919135844faa93e6508a88ca0699c2c25ce2c269489a321bb5e2783c0f51f82d8c639a9ac20e872610fc3a15858687d291cf78fe8668e2521e6fa9715a199a390901150640a5452e9e22d442c4b83cdcc0fbc736d1cc079a88ca68560f733c3aa2098568e7e098850c1593d44c15ad90f78723f09011b)
(br 220
(k 7 9 0x36f605036daa6523eb08930ff15c2bb4879958098b22a4dfdcc45aa8fe22d3fda1e6122e7bcfe0f33105f6d20c4bec8c7f086e47dd5c641c91484693b95856158a6fc8a3e608822433e08473632608794b919042de609a11b01)
(k 8 13 0x39e59fc28b9926021fe09a7f3961768a3931009476c26c5a7dbf464004c2fefa19005960064c5d80edbf8c2498087f80f3bf1ba02721157fcef1488b0b4d6f505406ec643e4029695d9869e7ec01db7f03f3736d0572b73250ff04aa23105612ee8798180fbcf848c5fc16e5aec12cfeea683f369095855c647cc1c9486f559334fcc10a2dd8e4642689a2bbf0ac428b760a9c808394d61a1e3)))))
(br 186
(br 167
(br 111
(k 7 10 0x18cc49f089082308c44c4518890b7f8629fe01a03157100d3e437e034a42a044fc6c1131cf8b6058d8a30d155107e365f0aac73ef60e463bf5b20ca16d232f47031030c67e1882c0e9ecc06f18731a7713f40bb30716fb6f4318ffaa8c63f18d542915d0c44d30da313)
(br 166
(k 7 12 0x68fc4d6dfc1b4fc1820c7cc843f135b1b60144ef5fc13b90b20c27ef60c1f3b9113179003f6d6c846c03eda4c0b2f07b816311f3110221fa0684a8616a9e37e1e1671044c47e26108467e9c2d8781631114f9af26022a386364f871068fd6c4c18c789eaa21285ee394f50711dba3)
(br 221
(k 7 10 0x9f10c543c5b710bc05868aa7cc4434981f902c3c0605979ad8d831839f210b306da91a07bda700c7ef2468a60f4607fda07a1b18163f0d0fd07fda1c6f47e5543348d3a334c3d4d56ff1e471a34fd0d5b13)
(br 78
(k 7 10 0x13e0443f53e0d858a8789903e7c55c403eec765e03ce41d05868a8873e1449f072ff13fc1e860d113100f1fd5b086b6930d8181687cc1cf8031f9648c4b61c846373ee224227c3d4863f0583f0d0fd18c437134ad87e0169e3c68d03d391ad71be431db07a31113)
(k 8 13 0x633f0260f6303f07a37108e2a465fe099064202a4605830fedb231fadb8f68031f88f0603efd6dc407ad908d8d529878c93f2db884da414a385b475f0b68e2d908d83a354fd1c162a0fef4631bcad898681d98884bc0b07e8aab6188620f1583a907a222f0f6a5a40c456a4212f230274e026110db5599540356c31098840c7cde53c42123e30621883c54b6114fcc447ccb32a842461f20e22a7e61ba38d03c03ce4553e6216c6ce59f2114e063f1541a1fa0436a13c755e5a61a555b136f343)))))
(br 147
(br 149
(k 8 15 0x1f9c4a213c077e121c51c719f1ec24712f8a7d4407143bf8f0fce20e8e1cdc67c03d798a53ea21c6fc26bd56c1c47e0e0cb435bbf1cc7a38cb513d84918e303e98a74306f437b0923035443783f4313091157012229b75203fcfe6e44ebcc520a0235e9f0727dc421bdb3416cbecf37e9f07e83aa80a11571fd9639054018fc8896efd3e2c9543f63cb91e72c6181fa5b3f901fe1fb525f61ccfe4cba91fda3510f)
(k 8 11 0xa1c43cae054700e521c41c57699f05fa249fc83a6d5801baeff1e050151efcb4619fea4c30700ffa1ad8980301d6d0c9e8eaa7783cd966db2c088183d1a884310d8c5b51470340705130902c690b646860d4705bd30d1467e62226ae4a07a82c575f50afb60f307fd4e178795f0da4033bc9a0a13c7fd06030f5915c07bde19c8450f00f59a30710fa3c33757e450f3030240f3478311c47230295e28a7c87a693e02dbd55e1a04888af4743570715))
(br 187
(k 8 12 0x2c696683cc0f3e0262c5e4b80f3471b0a9514f8b0f722c5e15c13098b0f70b1c4712ba18f63603dd7e45728e7838a257699f6d17e269f2d0512b9fc9dc442a40c22a2091b012c604888aa5149022e350ea90cf8c34ff079886aa65807a3c30320e1e60fe56db5445b08ab8210f502346dfe02cb63e6c6122601c57cb1f9022a2378455d3c090b8b2500ba62db8808a887e8422fe3ca222715b9f01ee0e07b8798b603aa822ae03c3f45aa3864797f77963627d5c0472c7e4114f518b3d)
(br 127
(k 8 11 0x62ca26017161ee02c4c0b8b290161e232cc4ce50887e039184c598b686d478144cb42383c3dc5a0a48a1887b8883f3127e6c59e8049f82e2c51ac8e4c49707e8e3628cbed161961ac8092397b88f8e0f06638b4312885107b34c889e92e0d27f16a2311a5460d27e4f5179036a247862892e725222ca271044c41fe98a2c8e7ebee0593c115122c24113111d160fd3f2f7076d15)
(br 117
(br 202
(k 7 10 0x9f018bf222ab0db5da68d9e8bf07b8cba9af11106031130c41d78799f97b84d1b27e38a8ca3cc18a20622d54a2315f7134231e6cd5c2c20d0d5f1c940f70844609b79a2c1bcc6c1ee1e22bee13de42de7918a779b306c7fa223d852153fd22c3dcfcbdc2907b9ec5b1fea81b29c3fd1fd113f79c707e119f134fe41b4306c240b8bbb6d)
(k 7 10 0x2f6d02c5a468065e762b822a20540c9e767e6d20b4dbc62fbb22c08a796caf1d844fc54e4032d8d33e934597e3b1a67d268b1fd18e2ded118461169db01e6da5fae22d3e3b146a2224a169169a150507a77db0a8a9693bcfa2cc3136e4bdec252bc540d223b64bae2f0f319))
(k 6 9 0x3104eac5a03c07a706df987522a28c6c2bbc80483879d3afa834ab945e42683d189a47b601c4413092882343006f2a369572fb25))))))
(br 194
(br 164
(k 7 12 0x3ae077d0c8020898a280e044260f0fd044c40434aab9877310c7b445551f39f2a4015cfbf5c18bc84c734f04f5791084efec4129521e6e7de0e0075c0112878bbc985fa1c4127e61e83eeea415c95f48bae1e81f30f14d12809730bf5de9b520ebe1d3269a5f8280231452f)
(br 109
(k 8 14 0x839f02cb62d03b8f992ad825588f9a7822172e05826b603aa02825228f9ad80e7719310611f7d709ec3c622d0c1d5c0c41e0c04a793f065f222e0c2903050246406808012fec40e4c18a789841849c5ce7d6fb458c985718a1c5918622d0c49fa6278c5345b7100477b11dcb76c15cbf31aedd73088a0c984bf2fa73071cc0145779f1ce2c479dc9431b102c220e41ec40b770193a3)
(br 197
(k 8 13 0xb74ed224c3e43e61e20f9d0926a10729a1e20e1df261e05a91b4be5c00df8e40d34bb42b806fc612505f0f123390f90ae1180df8c24a3e7c61887cc5cf19a43cc695717e3e60285abf1f30f10943cfb4050095c931787887cc8c11e9ae68f5c58806fce9250bf5e720efa127ba4a1c97e3e60eda67cbe5b1e4584c5e09a2d266b978394745a4c5feb979187c8d20b4342b85b4918f980e5feb88bd71b41c72bf203c5520ed793a38d)
(br 208
(k 6 12 0x3d7e5c736d0095f8d0be8b1e7a24dcc0883cb6050488a0f02aaaf83e6e72e1925005475f4f84c3116c4d0c49988b605ebbd01913430e6c6199f0901)
(k 8 14 0x7eb49d85f3d02262028a1a433ae18954311856fb78c15c2ecc1f319072500a2d310c64c7330cf80a016c4020076c0f1f32dbf03ce42bb9b6898250b8b2bc0a9f0e47d02838af02beebafa2c4d16814bc39003c62f17e41d34534f8bcbe5a00976be0a5889403261f216894723994d5e3982bb8329f1ce2c0193d701412afbe8024902c983d180bb122c62760140400bba68b6fc076d0dd61e30675c0cee8381eee4a3e6fe6004ec0171962058083a3efc30f1802730ceb8190aefa19790b07250f3eb)))))
(br 202
(br 74
(br 180
(br 167
(k 7 11 0x5fa4a08893251de1f523fa9ea5480af64981433ba015a94d13e752523fa5fa0c81b21bf1cc3293a9ef0f32a408e987dca906c847f4bf424c3cbf353df860e2219f0c4428627c88ee8930144c5d8690c3ea7bee4710883c2627aaf9df26150ff)
(k 7 13 0x24cbe45952be0f9877ad845cc6c395f291520482af87f9e89a02af8a430d44ae422b94df8e6c426c986c26c986c3d26944e2bf5356639276219a1e636c26593d41b0f31906f094f30177d7c94512f8728e77818c3a909bbaefb91cafc81131388e2111cab86103671521e654f78721cafe18fea7a85f962dea1fe52619c886bb197b15))
(k 7 11 0x459b6429a5f804730892c980842c011125930972c1446c424bb626aa406cfe41e6dbdd27a92d58c8008fed4801a90ff0547a01b90b9dd5f30c19b95f922cbef69a0042b520090a28ef618a8f67a3d8527b476d1538637cb541772023bd7cc3066e57e4a17b4d1b0bf404dfac41b3dcb04d1b3f90011fd4f5a9ab07f816e7c22571de16127f202f0c3dcb6f91b6d738d))
(br 66
(br 180
(br 230
(k 7 12 0xef9f18822d0c22ae422f87e8d2119f3d00a4584286af7f6209a578bdd07f80bbf07f42fc87afd4f78a9ba0793e42136f304ec4499084c6f32fca4c3c05908163f13bfef010443a210864194d8a38be119f17cc06efde82269068ae4db3a70b25)
(k 8 12 0x5862571fd383f3d08406e45f87a250a97b85fa10afac187f8188722abeb078603f4174e0042c5f0042c94bed3d43f0195c4d2baf989fa2f92bdee5962010f4b14d00afa82ab102a1feef01c309a7e1e8043c29055fb90f905fb7a0ff00a8fe97ee180112aa5be45fa10afa87fc1801256684a2b97f863fa529ea2d80cb35720caebe60860c9a3d0955ef72c17fbc540784734f4573bcaf17620467c0f0b106b629f0c7fe1fd0b2101b91f3))
(k 8 11 0x149a39b68c3116e4042f0940b01930ff7701092c1edb2c4f5136fc77a6dc81e6db1de1e64fa7ad38ef0453fba1e67f24b56320fe4949ea11c42020867cbe4a0f98ac180897b9293d423884960f0c17d343e41eeb109abe1f307b92e589ac31529a144169a1f20f7150428a4d07b80dc8219f4586c01021b1019304c42474d0f905bb102362032607fa68f99164711cae2989e8b510f2907e0d2785fa6f30fc306f54f52faf284f476f30f11b0f76d97))
(br 82
(k 8 12 0xef1cc0f14d6d13465df9b63f925dd05412908246fbc640d854f645c322ca9150ff01545c30543ff24008008fed4d58da7a8058a8f46c2f87ca68530d8aa2e58934d22847049e804018bee7e8e2a26a78ae45025442c6db6340b16c174e10e48150ff6181ff9258854935f808942500859853d402fbc55622badd064a459e82f81e4a6e587c87b0ff11e65f50ff8327a86487aa689a9e07f5bc40c09830dd251fd57cb1f37d)
(k 7 10 0x3bc136fc154f844977451025130f373ef1904dbfef074e42887c83dc3e61fe03e5343d19d34be5be1e9347df2c0158914376a57d340101ebe9a377200c6c1f21f316da61f7a9ab8d0023992f78255885fa94d0f903ee5fa1ef966685f4d778aac4ef0e42406e40157c940103dc0f711252f70a3623901494a4268a8128301a90ff97))))
(k 7 11 0x25178ef0112d4873a10514d0f9a9c30a173252a4729b972e0e70c3926e585f0087c87cc2f969372cbdc39298d05a5e0522a01a117c03d7cc29a26e18a81203532e0a4b43a4a2be1f20a97e8ce430c545a3d5f10c6309010d0542dc30b42d47191062a419680a0f4d1eafac85a4d008193d4587a8a601b71b8db9))))))
(br 82
(br 107
(br 202
(br 158
(k 7 11 0x17e451139eb308958a15d2297e2904bbcac5413d4d4d37ab1932fc1e04c08846c5b1674f5a29cbd16564d1349e8b01f61ee4d091b471be444889fca842e9fc83dc26c6d08d8a2384251c425e3bc940fb13d684a4510f73722433ada88ce89351445e1316e608b1b8d67062e20fb702b358b6953)
(br 104
(k 7 11 0x251161f9b51967844ee8c82fd89cf2108aba1fc94dc36279c4571c58936fc8a064fe6e1d25e91f415174d4428a24d74fadf0c928a725370ff2f54e709c21a1c3b6f74f4612e59594e37a7d87f4bd79b3)
(k 8 12 0xb74650ae80265dd177a45d6f8cad50ddcc07461fe0453453aeb083c8ea9d34bfecca36389bd36e01e254923f481b0a87a81ec570cd69f1c671c56cc919d74d595a425009344d009261b5def04aba7f1922ed38ca68044d22d0ecc45848ba6acbba12aac06c0fbd742118bf842314de924c07da6df82a8a589bf7aa764be8fe6e11404933f997242522d3ae87f81fd010054c3dedd384a4dcb2b89)))
(br 157
(k 4 6 0xdc95fd5a0d837dec7116e61fee95d)
(br 175
(k 7 11 0xa3c332e24211bd47bbf47578d04d012bf6bb013f93f70068457008cae83d88e0f09c32d1b66f56694b6d685725269966d04a3253c3cd1cca92ba7ab0ded1e0fe5df523bcfe5b46b9a53d40eab9a4a3893f9db03c21bd11243de2247e4f236979fc88e0f09c3012b)
(br 94
(k 7 10 0xda15458e9bf0fe45fa7ee0fdc05b4bc8f22cfcdae1b636ac6d3a57c6e2f459491f52fe33b1c152f96852db5a2e8045e1117aca44d1af932c730c893f315c078fe80ebd18bd1afb62383cbec4fb2f3f9016d1501b43cd40389a767f28ca6d5b8b2b)
(br 85
(k 5 9 0x142ba679c55c1b4bfc3c5187b39c433d19b4d4b611b7)
(br 76
(br 220
(k 7 10 0x6d085941fd3385f20618e78adc300862da5e3a074be40fe95deb88ba0b4af0c079c4ac04156db705606158099617aeb2c482d3f7186455f96c6ab427bd19b43a36de958ca730fdd4202195d57)
(k 7 13 0x19cb05b567ee549bf40fddccbcfe433a256c3a39915534e32ba004fe43a0bc069c6d00e79865a1769c64ac0852da719c3ad065521de7f27ee1ce9efcda5e2fa2c0087f8669c008aa2d4c1fc87faa5860e28b0ff61d3ab97d87f2c31fd30c004fe43fd87321fcae8019fc80b6979580b4670e9eb4cb2342ba7c332c6fd0ff89152ba5495ab6640ff2b70ca71957853f3))
(k 7 10 0x8959ab9168f08f0a3ad4fc716aee603cc44584c482b26c58dc1d1ba2b4f5a087245d0b6b69e155c6405607137e3102ffafc661624842b0aa143c04089885615c28420f2f01056236e00cca120be044203122b4472b150848f0a1956c1d2dd6dcc1d198b57d7)))))))
(br 117
(br 104
(br 85
(k 6 10 0x57ca2a1ea16287120621a785fe342a8c2f3210be2d1558b7825e169a0ca727bdba1ad82d374297ce15ae985e6e2ca1ecb546653f)
(br 71
(k 7 15 0x294f04ae71627b88e203edbcca39b68e5d252ab22cac1c097745a3245b983773214b46f5ad2922cbe562eab4423e8d76dbf865875a524595dd8258b11a522a15b8d7c150a4b614e46509f6e53c1948db5639a151642539583a18179dab294f126a568735d04a618a9cd697b84a42c221884b33f29ca3cf710dd3f76581ecc420fde4e155434f1b)
(k 8 12 0xca35195a42eee83fc651ba4db41c449bd0c0b6150c845d3511a7e36328fc3f5f1128ca3f897f90fc2f37100dbc031f31345a1f9957c4652f30fccb121f27ff9233ed421a79a99e4345ac4ca386853dbc1aa78cadfe10cfc4a2f9c9e8b3519f8d848fa83f2b0fde4aa1fb89822ff0841f6c26a9a879d52aa1a782f96b250cc21481cc2de3565d301ecac543d5bc696380a958b6250d667e1fc0e6e3880ead435f4586a0c832dfa07898565a7)))
(br 108
(k 7 10 0x4287821d3c48390387a889fa80f0543f2221ea33c861e63062191e010060c44e2b604434d20ad5e238e03424e21ac48a72f369a300d53c18782f37b03c485383a688a19f80aaaa3c5f8a8941d0c58849620201c9402224258f480201e9c1a14c6c3c0d1746c4425b40c2b20ca3358d044342b00edb1ab6048fe6d11d34f)
(k 8 12 0x29c9f617f90c0c03d58d37f378949b8cb32d443e57ca73a43d5022d8b66ade30a2ec5b2aa8b6219661686db4bc7629d0c1b061661f22f8a1d3a69f853a1ee963d214ee65b0701c6db4430d96c1a10decb32197d3958182d1d8c29a0080fb5da683c7887c9061799682d2f4f702d0f92f4fb0d215165f8b672bb45978ecbfd96241c48b835b08b5b5110c5e66496cdc4d0e4b6145b8b096501aa21dac4241b01038921)))
(br 157
(k 7 16 0x1762594713793f0417605946f711d382c70f9931edc38ae8ae02b120e179cd76cc3fc57017614be153fb70f03e242f8556dc68c1361516668aaed99cba47d336b4022b57c948b09a5f9a152730a8b735d650906e26c286efead3d00e6e4a01194890300901731bc129b0a930b609011b5d21)
(br 167
(br 109
(br 175
(k 6 9 0x64c6846c191a9ea6d2907313920e0270c179b6afcb44484a3ab7b656448242f9110237e06044bcc721d5b5d)
(k 8 12 0x2eb28091ab885607218764535068e8baa72ec345d0aeecbf07438903027c9fcb683fc390f9e1959740aeec0e3e6a10d00c1d818fd6247095cca1888ef5d03a0a5b057ae221a089c81d0756cfe4c1ef0ceb7620cf460d3f90e6c4441e4c44dd85b1d176241c0395a3403b7b3257861fb8c32bbb1341eac112b79e018ef781e12ba6a0895c15dd8e624341aae86a5608db8228faf096e22ae0bf729fb968af5c7f2e87f2577636cac394d07894385))
(k 8 11 0x6c08e863b882e8d80d2b156d02a03bf12a1c0abe0821818861f23a0563912a18e9882d95aab88560a72b3143110f99056a3218783f92b51b1dc40562b06861626acf2dd1b8874c6dc1fb0a32bbf030ba7211575b421f781a43bf2b0f2242f6503f52b392288a2d0fd4c15b2bbf7102f5f0440d5f3f510c54ac7f2ec8abf2b2d0f3d0da196fcac0c3282c28065f868a97e251b81072ba1c872ba0725fe220d452b01e7ee3b0ace6141cc482b0ace4741e8644d985dcd408220f989652f3109))
(br 147
(k 7 10 0xb40756b295a3a0f5c4168285ae203cb435218fc85a255b6581990ef1e9f9687f2d710edb834b7ad8ae9e0aedeb70200d6f21ab958a8f7040d018219ca68782b15d6c21bd94594962c1362c4aca1fc0e0a7d0ff134faad39072e23fab434b407f9fcbca34ca88656f0bc2a3f50f7b2b3d09)
(k 7 11 0x62711060331056363887e1e727b12122787403650669a945bd94f415169b4c436ae8acd21b47ec620890a11093d390da2a3d1b7199001c0db5c454158111f90716c1346e2038243fa30f3d00acbccd68dc4090b4d483430f00c5a6d1d31b703d857122cc422ec6241c89430623a00dc6dc45b28ba07126a0b6e2093d1b21))))))
(br 192
(br 90
(br 117
(br 111
(k 8 12 0x7e0be49ef66e90be4865606134fd643f2d80dd216c7e860d2d03d47e5b39571176635218863d116513e7ea214e595c411018035b6300c34168e43403b35707262269f8f564319689e72e3be32d723ee1fc7df5c0f30b6e4c35c83ccacbc9f17d3e036f70b47dc2b03cc2b16dcb2eccbc6ea68b4df8c6182a250f3dd15986723fb0cb6b40af0c541b3d0ac0439324ad3443319ae7e1e85ee7eb2392d855fd)
(br 104
(k 6 9 0x7ede5bb305d8b19fc3beded23a6c56451c19bcb15b0d3a4563f10b5242b0b6b4ec0d9eac49a0d8ac541b1ec54b63414ae8567a158a8569a0fdc0d6f32f72d8543)
(k 8 11 0x7f0088d291344a6a1fe04a4281e8d0d34027207a81a7e07cb29776206a7946094d4c4ad26bda1968ca3d45825094f4bb4d07147661f89fa85b518fc9a8de3fef68618fb4437901af2a3b3086b63fe32a2c9e1470af6866abfa1e9951606a78129e9341c7f70a8e22f5b7b43b52b04411430b6c40f50d63927ea0b6c4113c89a0bdd0cb614c60c269c87a4d2b04d62432d3f0268508a1a2c2db16559)))
(br 127
(k 8 13 0x3bc0c541e310fd0b42d279eac839b28a3ef15008654f2d511304c2d7101ff7818a8b416ac994de089bdc4f6bc3d09872055643b132b04cb4c50c132c95a736200c3dc62b1022bd95818a8b435379ea7cc8de00802562d13079d2076262a3d2b03008959fa9e80dc41798ac40fa84cc40ff1c43b132b03150723fb0d64c4b4018983c0459389eafe84f1fc1747fc1ebde7f2d3108a1fe37969eac8a3609eb88012b004b4a21587f312da3132fb09)
(br 147
(br 111
(k 7 14 0x1161cb8916714ff03486030f5c6fc3d0f5c5bc611f83f47a0579a12968a85e4d6095e37a93fc7e79a1ea7a861467ea7ae21e07bd65ba318d9401adf6de606df87618cbec94bdcac0c0ff0044a720063d890689425018038912d3834015bbf6fb04a3d00b7d87a2d8065b6f3252fb054021bcefcf43b25e12f72b03c1a252d4303fc4d129c84a0d2ddf13)
(k 8 11 0x4f250080f2b1500643810fd0de1a0a8f43d4fc15710cca588b5c44f0095a1a40cac5407e879ee0cc87a2b4562a3d9928ac805e30941c290a42a6b1a12934027216ed49f3296dc47b432d09f3daf13c0c3f32a8ed427c949a0e449524af61482dc2d1836fc3b089280a1958b3ef01f7c02dc9da560f6e53e08a683da91a04a5df6f1a34ac041500811a33d18c224a17ed72ef8d2ed8c2b114d07430fd13))
(k 7 12 0x657133e86262cd6d621d8445f8e5743503d6c39312b85439900cca0ff03c7a5a078ec8a21a8c3d28c8571a181d387a135b06df9587a02347d65b0f3909304ae3983fc4c0fcc61fa571cd9774730ff74848b203f5cc4c4fc1b50ca120a84d39850e427344f87212bae6c17161))))
(br 94
(br 170
(k 8 11 0x571353e1cc3fdbae903510caa2a60a934a21d2c7074929d455d1c77819344d0569a6535cd28cca0fd512cd8e0450d8e790fe68ed4088986a5b0f2fb570b1246717d8174f66a314e26ca1de030b0e8ca276ab659a8e2401898062a9f6f7104c158985a2b7785df88e2208edfe7f20980fde3a71941fa5f959fcbba888e194d4b62f135302b04d4f115ef0b0f0638af785b891c0b7dee24d390e22fef2b13a901)
(br 186
(k 7 10 0x1a8e83513e104e254609826a609a3bc80584e8f8410c6a174f120e84c594c84d4c16854fc268e00d1d1600e78473f2fa8a3b69a16f29fa64a64419fcb25e45738816288a216574700ad73b002b6e227b7476a0984fab8786f36f1a82528a8ed56c4d7c168545b018089a98a32d9e4a7351305711a328d922bd3bc80067dc014f5c317e2a250f3a7350f0b2fb)
(k 8 12 0x7e81fb0603f40fd0f98303f43ccfe4598a83f44f5166c70f30ff0ba70c21fa1281fedb4d4700ff1ca38aab81fe266d89bd203cdb71203cdb69a8fba06f6c4d224264a1e7de1284a6e1fe17460997c8e3f04c0464bac3fc5ae2079b5c224942c1285f5817560ea9a30ae8e0fd0afc6075485857e302c1d534e03f75d5392f2fe058134702c9428d1c16ae2a1298605ab8aa7ae382945858295747051655f23833c091d174e164a15c2bd1c798ae0ba70f3618aee84a1ec570ce4af66814389ea9807bde180afe1602786f605472dad)))
(br 110
(br 97
(k 8 12 0x98dfb405bb8a277a3012be07e6a5bb513ed2b2cc3781acc10809af6a8c378c203093f50eeb66f14426ccbed741bc0c2362151722a7203cc54ac2f30980abe5b5a024fd416994160309b30ca3d0ac0c24d407b46120165f67e2168adfe5bcfd4650422d3f153a8c4c53afeb79af08831dd6c3c114189a6a3a0a87ea022d1822a4f1fa86a3f52d3d092f901e867729c3b06350f40ff158a87a5a184fccadfe09ac27e1f8a9c2d0c3d776fb585)
(br 107
(k 7 12 0xb21e024bec4429c3ddc085755a189bc130a7e216c3d3c50c5137ac800ae97d8a721dd10a86770ff116705bdf670ff5b4e05fdb9ad67a314fbe4f75ac28df188ee123ba8ae8de09852fbb303af23bd3972e32fa8bc510b534210132b3ae865b905b874f5a1c64f507f88bdebb420137ff07aefb393dc4fb5b938d86b9a78535)
(k 8 11 0x62ceb2650a2ce0082a4d009c89a1ff0a1e008fc4280e3898250090994669bc430965dd38c255d116143fc0c2cbb78c0e84cd43d59166d4ed013dabea0234e6aede3432b00408898394d15849e804a18996c28dd250a805592dad5f0158b4becb10becb5bc24f4835982d85a32b59cc4146b42d00c2b3b285a0090885831659c2b35311d00222056069e2ead594d431428512dad05b5b46ceb31353)))
(br 118
(br 88
(k 8 12 0xfd132b972a70b007f858797d853130042d9e8c024265f746560be5a7a0afba2a17c17ba4a1e75a01ddc4bed3d69d4601cfe77eac02cfe53dcf21edab7f2c14cf4b405829340d2d08fba2d13c163e6a31babb98506509a1206bfa9ee07e0371059fcef80bb507e388184a7b85b04b88ae8e19c24675b0bdf4f101213033894c4f700fd4f777027be1ff04c1e066a3ea5b0b2fb0e212b50b60483f4342d9e8c135a82609026ee09017100612135302606652ba3818c061242b7afea7b807fbbddc3c1a86c3c24bec4d06a0fd0fefb50ba75d)
(br 84
(k 7 10 0x5c80b2526807faca980ff095f3d012a7a85bb8e20f0901a300bc30fd02c94b93d30c53b92dad0711957ca67a2ecfe4b72c0596dcc28132c8e6ca0602405c46509bd20fd4f10066a0fd1956cbec352d802650da30b5d)
(k 7 10 0x23ae80d5b088f2174369dbed42d61407a2c2c4587a3aed3805d38793de4d4239c5bfc1a87844e21c416de1b5f4600c7ddbe2e47dc2d05a8e5fb9df8504f3d32c28653f95d03a855fd6fdcf6806ef80c8e2780d4ee5e40fd1d23891cb6e6141501a35b92dad084e25301a96c29fa381290ee81fa21ef38c35070ff035da789)))
(br 86
(br 104
(k 7 10 0x3d18a3b518f6adfe03ed43f189438515a4238ad615846f15a4a158a8f7041e9862a2dad00ff158b4be4f614257c3c838588b435674e79ad37c3d1fa8d4e0369f7cbe40ae3d50c3ee2e57f6cde437f9f88b21f2168fb94e6a3047e2d7b0d01fe7a158a8721fc95a68ad7b2d43b58547)
(k 8 11 0x153f05a7e0a0fb80cf2620562a2d71c100345a998853074280821d38180fa716fb67c219e8b47705a1f286030ae24203cdb69fa0545a86b3ad02a39158b6b7b4371594e53ad1c4155307a302d2127a985f2ed01d734ee2648562a32e3dcb51c1eaf842e2008b67a151ecb51c3d008420f2d534fd0868ee932d7367bf0a123b859150251c04f6a357cac0907513da185668c01078742998acbc8382d02fb31591553062b20893e03890947ad0fd))
(k 8 12 0x30ac82c02c03460e2601e8c1379b316a421102d1ca397c84211b5850b321089fc7dc1159f189e1159c2bcab8b3e303803530e4e32d4700c1798d985a7880b00bef4f10fd50c84042157006a616a382c261415d52fe3ee10847059895c1c8985e4202ba004ae8e0bd0c2caf8c07ea9e21fa80d0c8404af0af2002260090853b8a68042c712fe88e3ddf09850ac1fe10a7c250bef08f62ca02b1c8984af81fa0ff1591ee728e1c6d42d34ef0e4c671090e44c3900c1643ef210107a389))))))
(br 202
(br 117
(br 90
(br 62
(k 6 9 0x1eb7855b7b86adab8575f8af66521fe18f746e01f92ff11b10f49a86261fa1e90a1ea9844a44d0084a7a36720960c2557e9)
(k 8 13 0x3f51f82a0c42a8656e98307e4115d6500c26a187e84aca17534022d97594e416d7c0d3f08d18a71127a2d942532934253d432b13069a334c1e856fe150cac0197c9563d2ae16d5c1fa2c8b3025110c5d1125651672e17775262c4b34d1f397a95f9626e1b8b31f307bcb9287f8174d5954407bb981ea832d8baca224a128235a07d86e34bb4672588053725e9029bf3d023469a2500896c4e8cf44ade620cae2a2ac5fb0ffa33daf094be0a897053c250ac584a18d7e8c1ac19785ba351092b2fb))
(br 94
(br 42
(k 7 10 0x5181ffd1abb785d0584e8cd45d0bb9e161fa0595c5d098baae0b3ff0f458818a8066513531462b6f2b82f26d46f81822518193ccb06065c905d395974159fc8722bc30549e0b0ff2ed19adb80fd0313c4c144fe47d40327af98150f27dbe9d5c0d566a33f91f52cd8ebe603f40c63b3a70b79)
(k 8 13 0x28844cf0b09d194f120ba6a83a70ba6b476e00c4c1368cda7f21a8fc6d5183f46c3fc7a70b7903f5da07e857ab6fa331c2f98fad1db8da2ccb16da75d0e3aa07f8e4db9253a38907faa3780c4c0b0d09a6d0b1bd5d7cc2504b865704404976d7309414ab31cffc131f54d3f901fa26e3836da174ef3be1523f9976d0063284a0626dfda01807be13d5c6d6385af982b572cd8e4b8adb42cfe5e44d04404a232b88d53ff1aade3ea0d57a3b5))
(br 86
(k 8 11 0x6d890024d898515de40268d6400a7fa6b2f20570a122d94e12431201a24ca329cc1103a700fb398fa87d18ca00934bf41500958469c8ac3e8e16dd3f438c483179590e61e6508ab40da323d417a78a9cac0da385b700d6f71626e03d3a302bdb0fbe9bc897391b806e9ed81fe26e1df95c2abda818824be431795903ea0607ec842f33565214440fe8b69fa16d3f68c246207f982566a1f6e24856638ac7cc0ac6aac712c95d1ba6140d4861e45d9ad86a434f21572fb)
(k 8 12 0x5fb1b0a1b6dc3936ab84a393693f46ddf895d0427103fc7246b6efc48da43079949e1f93cca15879aa2426c69f47d15bd97426de8c016cfa70f355180b3527bc822dbe9c6d7934c1b461e34de53ed409a6d0ba751da80b2bef86f2c516b6ae07f9b42e9c0b2dd197d83f1303fc15d181ff4e0227b685837858164fcf172fa0ff5b2fb5779b30cbda5c82b5b6d790dd09108196659963be096d3fa78951))))
(br 127
(br 42
(k 8 11 0xcb7a2f46aca17cd43e8edc1e85564310890a8b18b286d519e99aa3010fb783004da09194356d1301fe2a03f41feb27a07e994042cbc81638994bfcb35adacea203c3f416206da2d97595444c0b20f35a3030e2b61aaeb2db8e200cad8e6d130baca2d99db62c54aadfc51958083be9de5aa1ee10d6d1652da1e16d21759417595444c3883e8c66aeb2db87117c0c5413b11462660878088a3fd699ac12b3d0955)
(br 62
(k 6 11 0x276207e836722a2acba162fc8a2a1fe02cc7a408a3a922a1fa062dc1fa2b060e82cc77131c4c0409859165e6b59d4431b70162614416260619c2e2da5b43783f436b3a8ac871a3b73d)
(br 72
(k 7 12 0x21895b80595c482265b7bd1c45d0ac04841fab7a308bb117e062dc280908315919c843f410c7a8420570c3d18ed95a788351d0899421809b43e9d476f063687451b68981eafe9bc45917f44db5e4710e2da261e9b5668d9c29c54ba0601895128d821c68edc6d004066d7907ece34616d20547b820fd55)
(k 7 10 0x5aec485d212acba16b7a304c0fbb285da73c81c48011e8b2daf22c82c0584b8d1b3a8831116562a12007268bb106d0a02423c87dc35565e59c3f432d18154303cd69c188e997b6de0c032c5942eb2ac82a1fa0a8f7042c9c68c8b65b705645c18dd0f7228be56062a0108a6e3fd68bec12b3d0955))))
(br 147
(br 90
(br 62
(k 5 10 0xab0907f8009347a9fe56ab84b04e5d204b023a4b8023d07222634d8d130fd)
(br 72
(k 6 10 0x9f0940f1516cf566e9c1124978113e046fc8a9b1a18c7e53e6e2c544ef25970047a6d9285f9114d2b130fd)
(k 8 11 0x2dc0fd1d114b3304d4ac630fd131160fb30a7516a879a9d21a3a4561e28cac4d8c24608ca13920196e09a31527b880f44ab656264196edc04d6c9e4a2d9e869a780c5e562b821e9c64a158f7240784c5e562a1205f21e3a0dfb463790fb8987ea1812b7e0adc1560ac8eb3284ab61e121343f40ff159288d39044ae0f27d6cae8c4c1ee0adc12c58cd0ff748ac3c242507f863a33048621d992958981802159e8127ea024f53c4fb79942ba3c92a47228f540656b315712fb)))
(br 118
(k 7 12 0x1da2b80c07eb39a56616f21941fb1205416deae01fa276a006e47787ab43cc2ece9c1eab83fdd2026ae0b79b32cc1d690fddf00b2d9589815aacbeef47109003cc3c0b5fb2b2fbbd09a236a27660024d392343fc4c07ed8ac8389640c54652503d1aad4d0085b38e22d8592b150ac2c3c2d9be2272044bec11b52b1357a3)
(k 7 11 0x15cad0b7a235662603fc397d1c4ac4e2402bea36de8c0090ae95982b1512495bd5f04df02b3d850897d94643388869fadf89091da24bc8e8093d590fd15aca00c243d0aacd1dbc18a3b70588b0bb31c84bd25195c27b24944180dbc12ea9250c5704b31b76a2fba30b2b03cdf1d02503490020379810bdcf2fb0f0b0fd69)))
(br 157
(br 107
(k 6 9 0xb344ba5de499368d740049a150fc71d2bb5e3a58fbe1371dd22a43c3f4bed8da4b303c3f434acde474a6d19286777011bcd2b31de5f6a3675d51)
(br 72
(k 7 9 0x8300f15d30fd2b98e05d7363550fd1320c85a3b7182de519c801269f9de39c10fd02a064d1eac8152e8fa5d0ff6f74aba88ba569824a28d6c04a316ecc01d3c480fa751abaea880f3895aae7a4f928855b018321)
(k 8 13 0x7e96e328484507e8981fa3d2e849fdd80787eac863890796426d786cb2e93f0f5a607b1a141343fe144d63554309cd164122c84a45130bb46121fe05d5563175444cb21fae603f5a4135569a14228a8d24ab374855130fd51c122432b38252e97dd9a25443c88f251e97dab84a0fd8983211540568edc1263ea81530412baaba75227cf42a1cd54d2bb5e01cb9ae84b0556142a99d66ba37c048ad3d983f156f02ade09a30ff03ec5d73609ca886700946baa2832171)))
(br 107
(br 167
(k 7 11 0x8b6acc4c89210ef8921852cc5995c2de871b708d6d1589c4d181ebd1e41214f7b6a28d6c77a7037477a5f61e07fac407ed1de81fe6d7913b30430a368ee42f20fe9f41b8d3bd1b3a88b363ae913461b46f55f959fc977de1e10f54146f25def930ab1c0859d396e08da8c6112fba32b28c0780cef63b32fb0236246a1efb68c605c71369)
(k 8 13 0x22da215e838c4acc4e8c51868266a135e4650dc968c07fd1ae837a36d6704c5def0f3565d0f30364228c44f255974d62d34a305f16f2db66a201e6a5f622cd5b40fd0236ada1b59c6ddfa72cc45ad8260f116d07e97dae857b300c37c0c95243f40d09e396601ef81de6fbe4a060d07a48a215d250d6716daf203ca5622513415a49291a174941e92da3603cc955600d572def8983db4dc1240ab611572dc6d0f358ba369))
(k 7 12 0x2276ed69c5f6560b76e572b85006ed10c499c2eef85bdf2fb1dcb55da7b35103289adf680a515d6902b82092d512ed4290c180736222a22601f06ae10c8f511b5892107e6a09addb82eb3a884d196e16d0f040ac0ecc3d650955))))))
(br 72
(br 212
(br 90
(k 7 11 0x15c551eb404a7226594708597569accb285f0271e285478d01ea63da3d696843130b687824c800add18b60956e650c4c2516cf40d078ae0af83d9953069578b0259707e2a7897b10a6f11f8bdad8991a16854b70aae868e560542b5f1d10c970d08656be08bdfc6ad61130fd)
(br 154
(k 7 11 0x11a3887135bd2b1842b314b82107c6a5c0f06a1e11472b018300227bc9591a2b2f80fb8d4bab4ad004e4ad1cc306ae56a8c16d6871088368cad5d4415d58e22b83ce2de7a0b21ebe0f5c462a65a10843317101e864b872772b715b0c4427125c132b65350199)
(k 8 11 0x855c77831de6405c7b482cc997e34ee548161e5b02c1e5b0104a171e02e355da68c44ed96e5700242ef061c4d409a9bbcc8578d3b8160796dec2d89808018d57690166f2db4a8d18ae830be9e779917312a215f2451a895c518591c0313013f969792b1846db7388f22bcb57cc2ae03cb74697146a15f30abb482b16afcc8a313cd25f6ae0aa8c563c8746f991a43c4b57c1643f4596d1668d9c46d1b4a9815396151ad)))
(br 232
(br 186
(br 167
(br 105
(k 7 13 0xd37fae1c8a372368152db798169f3725dbf2f01e65e0d2ffa5f55fb04f17fdc9db1a4aa428d3b7469ea1c664435514da43cf5c990225bbd0a46286ab73ca154bf695d2eee40ddcf28990f92e5b74673523b8ee599acc97e2fdca87ae03f6f48543bb5502c43eb329660607e2e2538fb5b51b487f838ad8d6642d83f6f45b29a1aa8ba11146e22f5b69a1)
(k 7 12 0x2a463bf690b150f2dc8528a642cc421514d234e09455c16b71540e98c18d2315b99712cc1b42c49440f9927c5b0e5d74371858320c448446a160c51abb481adb86a0d57830178ea317595a47f4837747))
(k 8 11 0x52895c943cc1443fc97bc17cbb68a125145b4cb479e857792160caa0fc4c1657510ca03131b42c4f82f54a2aed2528e1161fe45e59e8da2d132690f30160c4c82e5ca2da2a1563d9a45829eee85e478d75c975fb48e4a54c4c9a499348798d3061a486f2a3571503c20f5c15df7e5a0986e87f82f781697029443ccae4a2a65c570b37e1f9a19416d20aac82a68550b6aa26429a4a2af1e07e8944c87fd482d59b9053d5f))
(br 170
(k 7 11 0x137345367ba6d264e49324c1545531b43485abb98ef73611ccbf93144d28a021fe00624010dd6d5fd385d988e0113e77e6d0b69004135651d95546d1b54c4d61374da669cafcdd49afd6c0664bc3282caed21a594daa60d352394d6103a13b30e2b635990b4113904c3f554b33281e710bc4d6c47116901a1)
(k 7 11 0x9904b96ca399746801970bf565e0b41b2c9e8b29abe0e44c0636e4172ee0200145b3992ad58669b9172c01b92d2f05a023080b10a280cb87f836a302dcb1643fd1d5407fa68571b290f418db96a987a2d5f16e0d9dc86e4210ff01838d85)))
(br 222
(k 7 12 0x3481fea95d021359928c28fe2bc280690d5eb60c5751014ae1941450d1abd695aa95d691c4ae5d03fca30ae68e4c8e2d228552d2ba168dd16145b454535a0f544389c83d390f565bc653599855308da36908da3699f1a4bc0ff1a6a57425d0c10cb9accc280807f81fe03332e178dd0afe1fce43915ad2a454ab454a907fc2cc942a9695d61)
(br 147
(k 7 14 0x5487a1ff1a03d0ff558d852a41683f4593f155e3152ab1a072525b0a16a35c60b56cf3aea9697f00ff57510d785578338c10cd4047b0b32549b612806a68da4bb4597208a64b2132fb0c92ddf9e804132d85d7005132fb0a8431301a905a251e8050c1fa15d0c1fbc616826030a5ea88a332889ae00d4adb4edaa958aeb1026567a7f0ac94014a2af427f2dad)
(br 167
(k 8 13 0x39e31dc3fc7da95d0abae0d18eb6d2770fad3b634cf86baa6c5a43977937f0a154c1d383a5c89bc9540d5c46913a905571264161e2a2a8b6d226866b8517102c3c551a89d4de834846fc110260b11bf930ff772fb35c9928821a789e47108d189b4d48fe84355086abc6513b828c556dc48e28dc476111369db2b1420ff5109715a181feeee33201ee2c1435512e5495de9dc44a90395d99a10552b5e9de643fcd49703fd531a5087238dfeb857bf084e76cb7a92b8385)
(br 127
(k 7 11 0x155902b5a03c4b616de0c2cb3a88711fd1c41abc8e8199c21164c42b3d85991162a41454ac2d016b60515ad11d75a41a53c1a81b8cc8a2b2aa3f8d2ba05752ba28b687b8da1b1ba14b40ddc4aaff622a5165654c29eb99325523499850bb0b42a91575cd446a14c52e0b6da26a27242a342a8daa3535a360abae56284fa508fed4ae88dd71b6a46da1ad6929)
(k 7 10 0x14494da2fc4c69931bbf81fe28d4ae9530a02d0a1a94ea30d575115a03c4b616dc6bb6eb42b1e8b6155e0c58ad8445b146de2ca3d43086b6aeaa2e89e03045944c110b057ae0ade78d1a2876eb55da4289e8d2fe07f8a352ba41c281fe6b958f4131b8b64f857f557347)))))))
(br 212
(br 42
(br 147
(k 8 12 0x12e0e4592db98d0e42d2356c0588a343c8f576901fe0fd55a955bf9564ba68419551c1b0f0132cd1aac69fb96c28d2250240ab799544e4673783d5917b8aa83351c483091b0f12dad0590390f3f55eb8c294664ad20e141a87845455c049651c07eb7ab626596082d0f1e84b883d710783d85990547ab217eb60234f8d5a4a0243c4680add189811e304c7b0aae86aa2a4fd42889ad84335c1001168fecc8510fd0041fd51a30b0f06abde357692b)
(br 117
(k 7 12 0x2ba308b6515a6a1e4f5157164ad158c4608784406dc00cd6b42cc7a8432cc6ab4565f20b61f4e6b0aaf060af4ef2004aef2c90350b972bd39583f51a835578d1f51c40ab78166aaf4f5ad22ca8ca2250b25c9ac687f83f4ad392b47ee7315a3fe9fbd1c2968093b0885a2b9da182db7a928b5cc088d8856535012b55)
(k 7 12 0xd22f47eb32833050609adb495825c392b5b0e4312b11bd024395b3f59941c282ff6500f098d2d05ba3bd0315bb760a187a10b46861e1256aa1261e8b6914409818af160fd56c22519b4d43da4ac2d85214571fa99dc41def46a5621886b635850f132bd031bd99772b1106381098bdcf3b8795b480859c602c2b2f0a07e8a497a920c8442cc952d21642b8bf83915ad61)))
(br 62
(k 7 10 0x152d08e5a36a6036261fa0685f2b25abe11cbe5a0fde38d0b497992355c11cfdc60b887ee8f1a5aab0a072aab616ab885391c71d840aab83c415511440a446c42aaf4615d461a6f05f26a2d85f255091b0f12d5f18e1ee1cd883a59348d38e518a367513915165061e4cea2d2da0de0f1713d0137b5528a38713905e9fe2f959312d53ad)
(br 154
(k 7 11 0x12ead28c715195853150310f530c51cb42382d390f8d03c5187a39580c1db86e83fea65c07ae37a355f0227aa614e226a830c621650786205898884351df837521896ce5c6f404ac2dad99)
(k 8 12 0xbd9901fa0254cb85f0fd8f6905f8db74c8e1712f56e022f42e3da68c14ef6650605800c161e3fa6b6e04d4c1103d16a6177ad244a0c5909b04594c84d4c8e1476c512a65c7f42da5e414dde64045def544098a216f22981301389442ef401b769a32b19c165e60f4c0065b71890911c0a848c54edc2ddb8161b42d9cc736dbcbb48830c59d4c2b16afcc81303f42da4358951a7ad))))
(br 62
(br 222
(k 7 12 0x54043fc00eb9fbb480b75d75562f07f88e2cd1c6c4956005dc57ab2d1d3121deaeccbc2b9696601071b3448096bb87fa881eb3a5c089c405743fcb33397ccc282636c4872ae10d5e0c5d31c8d4357691b4691c94a983d26e38ba72c20a2db4d390675906a88b3060ceb20d511660ca369db2d5fad)
(k 8 11 0x2687aa60d8e4063401a68394d2b9494c8d0130f185a2691a3f72d15416036355ca51c2c9ea989ac21fb88e0b8d6387ee5a4b9dc3fc06141a5b4bc34ab9b43fc2a9a5343f750ab834b69783fc00c15a4fddcd1c4536a98a131dd27ee9ac23482699390e6e213bf0ce13b319c13b3990e554131a88e22d34219c13b3992155422f1b487f8b39903a71238396713b3512a88e29844c70513693f7015d))
(k 6 9 0x1fe89514c8210fbc48ce429acc84be3d48519a8087fb4ae81a6a7743ccdb5a10af312468598d14cbf5b6f06568cf0b3223dd26537f68def2a3697f))))))))))
(br 127
(br 161
(br 178
(br 158
(br 118
(k 7 12 0x133904ed41d098382c97db7e809712c814916e474315979c31c4b22c9c68c1d2cbc83b391a04cbed4e0e53e1b480d84b8916291d2302f393f08b1d3d97aa774452a43dc1c024fc9ef606c56a78b1d044d30fc7f434538be5a61f8fe86d7a2c0fee9a7bce188b1d279b67a0753c0fd3c9fbd952075141ddddbaf2917)
(k 8 11 0xba8c175b8695e1605ea365a61d78b73d2debc1c33e085d6e0063fade1f997b7101f9907ede0c179ec1ee290702601db83fe45b385d3e1b480f98e53d1c1d1c40b0daf03f53ca48307ef217162f2e03b6f06164bc20acd78710e9ae5482733200d6beb159ca2c0e87e8b3320baf17310f43a1640c3b6e388623a461487ab208c7c7a11846e252360c43e464139990d60f722ebc3e6b222c7a290f707a5629450711cbf51b8847161669e8e1f1f30b5661d0d79ef61a3603f32078d98f98231d598698699a3391709))
(br 149
(br 179
(k 6 9 0x893f472780d37d7862864f590f8b728c2acc6f9971034af1cf58190d03c4e4bdc5601a9fe5ff191b09)
(k 8 12 0x13c4f5113853dcd98489e0c8a4242971991324c85e8c095511157049502e139ed6498596b08b043dc52fe21fa02e1ef1e05c7017db6b94860b4bdca8360503e71697b1911217510232a848dbde180269d5404d38b8798b71542e1387460097b2f6b8798172f727f88a290143e6d65e63586edc1839586086a8c1f7b550deb203dcbdcd63e0a1322b17111ad64c4af5bb04088b9be65c44489f2239323f61ee223f2f72657c0bed8fb72d6120b8e3320b8bce386086aab207f5e32c317b95139))
(br 203
(br 86
(k 8 13 0x47170722e120251c2b1698ac81d0327a2c1d073d6014ac0d64c4618120e562d1f8fd055598b08e2e594f13c7c07e8e82daf593105c1d0b564c459470f848f98125bd18b21d6f5981fbc8256405188e87e96213b565c23d39f96e275503abe26f53103a2dd53784809d50624e1fa3bc96e3b86578d56fb0241d8ba7dd30c5e561e6027540fd0c47e8ef22d6dc123bb62e1a01fa1b860035e45d1e9c39b93f070470d2bd66e4c1017b97901a3ed8280698c06b21fa738340359473105baa0bc581fa17db0989)
(br 50
(k 8 12 0x3e2dcc42ff0684c4831118e86222048fcc813b303f625441d00ede2628c4ec5160f83e1fa11c6c4e00ebcf61d0d2b2544e238d96819db1ef0ca34f939095525cb701c14a2972f50de3a0b1bc4c6f07ea3d7ac516d20fc3437cb8610b3f1f0b4721c95988379fa381d073ace44e058698d78149fa3d8844a39f87c4b8f8b742e2c598de72273107ef6b34702d123e4583e3f6f7114326181cad7ecdea290d0917)
(br 77
(k 6 9 0x697913c13460e93c0709552649769c7264056922451b3cc8290955036052f527b487e8b21f014498297a93c2c1b08c3f60a1367ba06c4f320280ab23d8d986db07a32b)
(k 8 11 0x9913c2c0d0926451b3132225b84d19c8d24f5012ab72034268c1f992d03ace0247e64676907d543f4590291f14f610c4045568ca3d64b949c83e8b1441f10f72ca78d8b81faa303f6241d28c4ecc01574746f5b8fa248c03f46f7c6e82ae8470982d1b48121f05626048fb7813660e81a091f0fd04c59458b28e1346aa22c1cc20bd42bab9390c23e2dda9014b91bd574e7ac048fa2c6c0d8f21a1e62adc8628ba32b170f5))))
(br 212
(br 86
(k 7 12 0xd89c0c49de4f61d0d0470f81ee9ea3e72e71c7182f21d182f21d11d82f6aa712dcc40bbd8750a12720bb0445cb83a636e459384f314cb81ee458dbd849582aa78de123e07cc721f86bd91ef207cc1ab30a8e2c87223fc656424219fe88edc035e45c9cc4b48911c1ad53c8b8673111ead33179590b20d311d0fd)
(k 8 13 0x1d7951a241f0741b8d892329d4602c1fb4f2e03f69d45a40f70569e60f74f51a41a0f83f4e0da091a8dec3a51947a6088a2310d11cfe9c239f916a231b97917115ba03eb92f70f70d87e81887c7ccbdc365a027462c5fc4a36f9a75083fd7f1b92f707d16367213d3cc4351c595aa809a3062a26907cde18a1a8d54b469075543f4313ada47959172a21d0a252f67213d1c05a78247d16362e3fe25da4971db75540534f2ed38e29c8c01c8b5f8da1d3aa8d27b0e2b76907a32b03))
(br 86
(k 8 11 0x1c988e98e3e4cb8bd80f11f2d0ac2baf00e572603f63c0a07e8424a4028680a15848f859dd09c125919312ddb374560bdc1c32726e8ac45ee8281b822a77456321ee0f84e19312db90a4db379c83f58e24dc41f8f06f091f052d4103dc5204926af31190532e71c70c7052f18e0a320f62e5e0c43f4650457828d77b192901a5e0de67ec77b4982962028756238e3bd8c87bee80dca978458d97838d7451901c6bbd8c87b8320f9382f7db072651609d7292b0f3)
(k 7 10 0x3b19055b9190f707e0bbf02c3a8a3b290194b948523e2d38e02d46d229e242cb3cc80d1d55152ba288c95e0ad21fa13912160ce3347320f8f6af095502d46cf742a93a54690711464070139a5bce7f57f5e321ee1b6aa0e270af07a769292b))))))
(br 154
(br 179
(k 7 11 0xb24535b0c6b00b0e5c41db9064e07f8080f9183f076e0487d461b55c38d0f4276b05fb60ff0103e2a8696441c69388e1f1b6b20c710f809de1958098691c3ef620cecc41b20c0fa8c25563404643d0590f98dede70662933b071354f30d80daf0dbd8ab1e27980df81e2099c43e02973941)
(k 8 13 0xb04c680e3d01dac646c2656416d72e044879c187da084199105542283ded40f672e1fe16f46360046403ce83e028aba4101f73a6b0a20220d64991f6bb397390031a1923c1f01450712341dba65041f07c3dc820f83f6e278397c703fdd7390720483b8852261f450b3019900586aa1381c394103e4f87072e166550220ba363b8df818591c914d7de3582efc34012671c7c3d808dbbf2cc183e41acb5a39826b3d1b2b))
(br 175
(br 186
(br 202
(k 8 12 0x3dc8b7ba1394f7b608edcc7458b97e87b4f31e81716ff64585ee4ffef3bf944597be183dc77814fd8e0f89fe3a4e85c5bdd4823afcafb81e9fed83dc3f90e31fbb6821e83b17865ee721ec2c0a17b9ea287aaf0fe542d765983865ee11c13160bedff4d382279c43f8e08c0c179d0b7bbf07407eca30313692f709febf72e5f9b68e024fcb30b0ec5d7855591547d6e238bf7662e7a13fadd5f879be89ff522393c3eb3146170b6d8684ffdb695fb7b0031d8b13fc7c0f80d3cc4c18ea39fd4ff2dc0f917ef3f473fd6b)
(br 167
(k 7 12 0xf8e87b527203f8f52397b03f905133bd1c07cfce34368f91c7b529fed60b58e3e07e5bde8fca07c551302e550fd8f9f9d086b07a89817049547c9905b882aaccd20a1ea27425ee0243f6e21f7b1c46bf29ac3435dbcf94d63e5a05cfc221798f9822d713dbf)
(k 8 13 0x1acbc455f92ad63e23581f1b91907c70d4423d483e5f8bc470fd4aa82fbf11db5c57dc0f4516bdb1f11143d395feb83d3903cdb6d61af6efcbf745505ee7241df9b4bd0422aff9423390a31fd51a908c6d512f114726eb95ac7c46b0fbbc7a1ad3fe2d7f1b86f61ac34cab6d4834818a7691f3f3152d29e6419a41d550fd062f17872e2fcb441f69a4462f4105ee09df9fc81f9ed8f89b65ea936d7e7f3bad60a658550b88c7dac08f5ebcdbe5418f)))
(br 170
(k 7 12 0xdd05eedd5783f78c98e1ef5200d1701eccbf74006840e1fac70f703e4763bf880207ef01f7465ac5494864c74e8dda96b074501403d47f74323745ef523fd076b03674379d0b9404e4072840bd0949ca349722fd17a1070f76d)
(br 122
(k 7 9 0x594f0337e1a0c8f9683e04812b23e865453c278b7541f1990eb88d65f9683e3a2c83a8a161a2e05e1a2e5488b512f67033a894d49725e006a2ce3e2fa08dc41f01e246e36e0e37a670717416d)
(br 202
(k 8 13 0x1e87b8d6b1147d6b1047a07525af74830f71a19a90192f73f05df8fa058740f93f196bef170327e590019fd7a09863daac6866fc208183f863d4503dca91ee8e34327d6b0fd01ef2e358c89e710f89e278f85918d604ce2f71b478e07c740ea78121d0d0f87e99766619f41d63a0918b900972d72ef21aebc7a7ba339022d7ec3c5a445afd8b87b8161f82c122e3d8ff6dd0435d7826097b2dc164584a84a17b238d6d)
(k 6 10 0x193d0b0c7c439a90c80d430b83f5047b07c1fddb31161ea1f170747b1f0fd3757e5b1a014fe52a1c5ef0c2384c14990919d446436a08bf36bd96e0a36acc246d518d232f5)))))
(br 163
(br 186
(k 7 11 0x23e4c03cdb61f16bdd13e46ba0a798591bc753e77452179641f3270b206130f9f9b5d582839710710e9887d142707c26d20b420fb55b6006e3ded326020529e264e8f8825497d8d6de72599549302c1ac8a961aa83f064e2a5ac520ff2082387c7ce9f0da65c6d4e904419f98833f36f34e193a418f07e8e0e9c4c41f31f010bc5ceeeb85fde9d03fc040f9938621f3f36b052d)
(k 7 11 0x2659311906414931c8144c8e91c4c9a8d3864cc19b5c434cfca247cb48c1901f8ff2d8d0930fd24cb70e5c0fd03e1fa0f96979a081f8d1b8320a410825254c984e14e1c68e65c17ba388d01208648d0c8fcf0cc43e5b72aa1268207d9d064f7d1640514a4c7c44f0f9ccb8b81cb3cbb68e21c6325f2171f2d9d))
(br 160
(k 7 10 0xff074507d8b403a2a0802c82022e460a45e75f42a87f80ff0745155042315e0ff55412d3709307bb58b80a78c0fd0745c303f48d149260f707176b5520c208687d542922aa45e765c01d54cb538bb582e07c40e5faa9559d152bea8d02fd0ff6b078316e13a0bb6aa36c167e62e1a01f1db6b052704e8f9820b713f34507012b)
(br 157
(k 7 10 0xaa9d03f58e499c808048083a75f49d02c3e449575c5787f8183817c49a4bd42a87eb1c1c1407eaaa09b80139005f40f97bb04af0b07f1c1f983fe4c09b49549d17a16b055d106d21261f2d62e0e4040985ecc2f56949b5ae86b0513e4ce301f6bb30745012026b395507c4524c8a3e207d8094f5f39179d97)
(br 145
(k 8 12 0x2d352abd88a2d1745a1a13a261d2d35511b4aa5d0993506b6cecb81f62765d141c1a70e5c07a301f60e464b8b556344eae81f63f0700fb16a785ab62622d74754455007690fc5d75b41556c0d4f13045823f3b2e722bd042716dc81e8cd197a87a15eaa1fa05d1b58380783072de0882c5e765c01633465ea9d01d27348a427dd6b2b03f172f75db1c1f8bb1c6dc180b099fcb6e8c9d4798690bbc874fe43ccadac1eac2b6eb1c0b1ff782f3a3e8726fa10139440c3d47416058fee9ba6ebdabc1793076b5d05)
(k 6 9 0x690b2b03e5908b5ac4511d6f016d60161d6b07074160fe4bf60ed657560482c3a25dac1d76cc1bcadac0b9d06f296b5d17))))))))
(br 145
(br 179
(br 174
(k 7 9 0x24c0ae25b89c3c368ba38de930298e1a3687858399304c161e9e05e6b2604f1c6f4529028295b01a52de42a74d4e594138e595867f073320d8b8618dd6b4b68138f886f3585399d1f)
(br 160
(k 4 7 0x2b40ca1f7f2723065277f5537)
(br 181
(k 7 10 0xaa9d5689d356b410fb06bb7cea084e5756099fc276504e1f3aad126ca04cbd4a40bcd59504e4130bc7dc5507f776c0f898ca50943ae2f1fd07e749dbdad744c932ba462dcfd541d0781a2b45f4e1e161bc8c7dac710f9e9321bda57435c7f5a6b42706adf3246556537)
(k 8 12 0x216ac266755ada36195547f1feb5a4dc8506e74ad0fb2e8265d07c6db4470f80fe1d687d80f8fb84c2f749b29c89e1f6b0363f3abaaaf62b5b4ad0fb216ac552648cdc0982c348e05995d62ac373a6d4f0f1eaff8338584c341b32a38650f71943ec2f86c5c9d0b5b0f7b5113c16fde7ec71b0b04e139b86fbc0dab637de161445c169e1e3d0272fab04e9e62a9c9b85e602cd43c72aff82b6d0bd0433de293f1b1fcd))))
(br 149
(k 7 11 0x1fa2f49a2c9d27a902e1e0b83f47dac1463b04c707c3f7340f0fb582832c8caaca4e328ca221fb703f9a0599453700441ca45cfc01f7cf5b5104eb67e2e1e00e46116d1b6640b7de1fd3f08df829110e6a2b6da2ee20fc5c23bd8447e254fd6f9ada0fd1f1b)
(br 191
(k 8 12 0xf9cab65c3ec4c84c4f4b813079ad78599a1cce4532e334fdec7c6db423aff1c03f4fbf1f109e52db3a8531c13d3fca5b41c6c2f53f8fe05b58382d588b2787c1c0bce6ca1c8fbd92649a789d171f3bcef9365070fb02e160a53d260e36cb932131ad163bc0d3a1e160e43ec1605cbdcfc7dec6c4e8f9946506c17933f0704cca03f43c1b170b516100f56b7b01fb11e92f704c0f7b04cde1ea099bc1f5e930b03f65ee6165055d)
(br 197
(k 7 11 0xaca6e2bc08ceab65cad1fe9ec0169fe3b5a0bcecb8f8db6803a0e46da045b6740fe745c1fa16e0e460fc5e75b47c6c9d0e8fcd635b28d6099be742c16ac051fe80a3a1fe8d66d1b3f0035503f6aa4eb70722d440fd97b8fc4597b8e82985943fd18e0e6d1b2bc6f1d050b5d)
(k 8 12 0x18e1f624c3eca361a746c7f0fc1a0f9d05ab03e568787d93a3609834170e9f82709868a96903c703ed5e9d0f4582ae8410fb2acda0465403c9e1f37e0e7e5f80f0fd5d36a88d831da42e0e158060f46378061e46099bc1f3b5631c34110689926eb0d5ec3c779d6bff5ede37d86f612ff026d2890f50e81ae8280580e7f9a360d7e915a0857ba0d2b60be90b83f41c16ac453981fa3605c6c7303f7d28a1b55070aa9d1185cbf41185d3af7120b9bc2c3793a3f7ba17b80fb477b07e9055d1f6b)))))
(br 149
(br 175
(br 97
(br 179
(k 7 11 0x28ac8fef7e5ba6407b9fb87ede61e07c121e28f02ac8125b16c5b0f979e085b0f979bfb85e6c15ba64a27f7e9fe0a27ee992f93f8812be59051848fc87cbcc5f5b1121f25b0f9fdf82f0f102735b5fec0907c75bfb8496e554e8135a855b0f12e40985010fdd722f50539)
(k 7 11 0xb78f07e11bf0102202720132a56066140f57662d8be7b3989f32be22b42bbf0f75fb28cb61e2ecfc22522e024bf5bcf26704840f716d4420ceab43c46d9584ceda08a6b404cc83e36f3b9a2d8fc118badc44095baf8d23f72fc0d678216f7eb60883dcef5b39730702b60b3c243ebee00f059e1ee0f9f8b75f1a56f824583cefbf735b7b6d))
(k 8 12 0xd090173f4711024288b88411b75b0f00417a828040f1f4ff34b460895995b9f87e139ada3e01a122e0b4242d05590b23f622608fc5f1444239dbf78bebf2b63580fd51175b8899a5f73590a5a121e3d85a0a1680847c87e08da07e8788e68ff58210fc7f340f9e45e3c592d82e22a2208d645ab0da7e05d7d9a1ee0443f42e1fb6b583fcd1063cb6fc0f1f844a4241f0483e358b424bcc511086a3e090f01fb6b2f8b425647cc172653a550b8482e1f05c512fb03dcfdc241c1f8f82f3f09cd394f))
(br 166
(k 8 11 0x484d232c9c5c0447cc04ac09ce5bc04b58bce808826c4e4fe394271f10bdce5843deb403c3f40f176b00e1fe7f02e1a5b8781fa3ed622c3fcb17f132220f83c3f40f176beb392c41fde49cbd4b139c58dc6ea5457cad6de518b7650bc9962738b1461ee6ee20a0e70b7e099953742b8a7f91e0ba890a12264ddc47cc1cc668fccb5b38313f703e74c3ad2703e0f01112b2a30bca4e8c3cd00b380a6e0099b5a0d43e749c0de5f32b7cd0b6ca04b88211f31f01fe6a210f0185392d)
(br 167
(k 7 11 0xb807b7410feb97d208b49c2e49df42163a0b08ca210421e1f2d8501e1f2730885db05c4392826398e21410075ddb85d063c5be3912421fbae40fbb2d85e5630650ff59ae5d81c8c8504210f8090f0fe3e63e1082634b4274cadc8920c3c850614e41705d042d370293f3068420907044e514608683e09392d8571)
(k 8 12 0x210ca5fa4e5b885c4141c80bdc1c1e21ee72c35a10a64b7568430ae23f81c20eb99b335a1fc13b7e583c29ca289e607e1a9e6e203e7e62aac978b2e23e615471290f105e339a72289762cabd769fee20483e09d728d32e23e62092a2fcd06f7169105543c4e6b4590abae279c2b88b7711f38f2d0210ff16866b2a08e303e687f9ac5bed96f5842209380ff5910bc80f716a7f8839add3f705e5ea4ad6ccb79c8421957c3fc521b732721ee013ae519fb84ff6f99ad2d710537))))
(br 157
(br 167
(k 8 12 0x760b1f0c70fcd0bb521ee05974bd26fa07e80587d8787f1c174bf3485040622e6385c7c8321b97d03e5ee3bc1c850405d7b6b650ec0b0f210519442170d98e3f9093be81fc703c2e4283d7ca1083e10b38426e1fc9c6fd60a08403bba747e4e5c0787facd705d742ef5dfccd072307d130a428272174fe3b051ac93973e8e6cc028a4ec2743e26a1726ca0ca392f2ccca39970fb0c4ecb3068ff406cec9858b83e0bad23e5ee029fee382e892113)
(br 170
(br 125
(k 7 12 0x1427b7f1662f12797b9edace42332be95e7b1ca5e257aa9ca9e1cac6f6cad6821f608d94fe0b80c1cd78aa237b65410ca7f4f07ec05b5995bc654f7bad0f70aa176b1ace43f07c16d6de0390f56b0fb1305)
(br 191
(k 7 10 0x3e390350fd87b280fd3287d82c17a0ab4fc7decaf0aa4e0b04f820fb6680ad63ef6de0a22e1634d45944c1706c578ca74ad170f35105c2f7391feb4360e0f85ce9c122c1e161c87d8172f112aaa825085c6dadec0b80ccb720cac6e902dacbc1ba97b22c0b6b1f3cd4f)
(k 7 14 0x361e2095b26c603c6d3c4100f270fb056f09e3627c986381bbc4c141b24c1c2f5680fd4f1bcd0bc7293970cb4207a87e63acc7ec1789387a8fa9ed267207ab947493b75caf6de0bb1cc72f70e64c4c147dac37b580b8e3f18e3e2741cfa1e3e87f135f28d81e6b934f31c4c35a0ab4cd579ac15bc2c4b9ed04fa09c983fe51adbc31c7ec39af0fb13056529)))
(k 8 12 0x797174c86731d700f65efe2e621f6370c4ec8c13d94621f70a0d82e623b5a61ac3ec3d53c7c390e4be24ce6cb84ca7f28c64f7b0fb655515a410fb0d8360d9f8260a31cdef29d976b08397c701482027cd7b6fad3b046557f1be0d3a1f61555a1f609b340a6e04c0d662b5be665d94a4026b41305770c14f0bdcfc0a726e1ee0afb9039fd54dc02665a157aa9b82857b783f47f39550ca0fd550fb410134501f6fe6b3955971543d9dee8d6231f125c7f0fb39ad3195)))
(br 133
(br 155
(k 8 13 0xbb896eaa0ba88ba1c82eba1ec2f261c5ece675dc0c5fd3b2676fa07b9d650bc9831932ecde52772e1084b89b48de2eda04cb63e214b745c4326328e231b705d0630c3ecc48465052222ea2735a0522e00bf9577a5ed949c17216f0359db720c162edb87f8ba2e0b80ff0783217101766058b88495148737f02deddc9dab0b51f1690b95575944c02dc490839882621297f1fc7f3f7146651310bdbb837b2938849d1540e2894b28982265b75d3905)
(k 7 12 0x17b8a594621880b560169e52328038ba8a78ca0be50123e0a4f64eb76539450d21ec7cca4ede01eaaa3d8749d6e3e720abbd219bca0fc9d6e72ba274da265204e4c0a627fa04c14da1082608c9dbeac096d0a234cbb6813cecb8276f05ab65290421394d6813270509ca3560debb17ad6d313b))
(br 125
(br 193
(br 163
(k 7 11 0xb6352e328050404c4e032e41b90325a04e325a41232f5104146ab429313012b042823e8b4eb37a0b581724f0cb47c4146aab6263382e5547104bf7e2a89f592a416f0501d0910a659cbe1bc7c9c8dfc01d0fe69080a08821fc3c47f013707c0241a0cb85ff379b787c8309192d85)
(k 8 13 0x3f838ccb7826140a6e0243c27650fe28e196d687d82acc94219a3131b85185f6d2ad614b684caf82e274637e81e25fc08c188c13a31c426a289c30fb02610bc8b8619788987f2f1119913222005071779278377b100f852d0cb1978c277f552d37003c45d7df5b41788790aca7f01e865208dfd0b865a1f61384e11450116b1707e113743d5adbc145bb296e99372656f0a329396aef484995888088345de49c1465623322602783b91543fe5c0e90a087132f282de370d943ecb710c18211f31f00f53510b183a0feb092d8501))
(br 181
(k 7 13 0x5d589625696c1962fe58b586b1f0883c045d17cd65ab10d6baab168822d3fd2f8172f3b105a3e3b8e9d8f99620397876820f8b16b1701821b18317476ca4e1dafbdb78995b832dba0dd85ab2773b05c761d82e22ee02e202eef622c6ccaa0a4b5942d6b0ca2e9558852519bc7ccb5fcec158d6ec0e2a938085fc112bbd17770113)
(k 7 11 0x74b587d8776b2d588d607d8b614ee020d6ba35969fe95ae93b87d817adb10ee3e20b3d94edec0b80fb172cd6d881f6359dcb7a4213b964ed3c1687dac4070b47f20fccd7be141085c7cc176f57701010a0ad8d6ec0b6660c3eb24c85ddcedc4598583ec5a0bab6c4070237b0a1582e3e6ee021683ec171f04e2e215b3b13)))
(k 8 13 0x15676520ca1f703e756de52761ac7f46b7b013eebdb587b6b395de91f0de713b0dd7c0e7bc13394ad024ac7cdbdac2709bf9d8d6091746e73d23e0aa6e721465eab33914429a32a899d83d8e4bd43ed7d94b41f8b964590897c0307e2e592ac183f7b65276f388557f1a4a21747ea95770a4ee8caaca31da4aa0627620843f0f968d8761f8f8876329f958fe2b1fddcb49c7b0f86b01fa15d2d1b1fc2d0d27eb3902f31f1f8d846553707c45c400f1ccad21705c1798465476d346551301)))))))
(br 134
(br 157
(br 170
(br 181
(br 199
(k 6 8 0x379084c2a310de290fb63b2823f79ac541704e6489b7313f0c637b88c601b790bd8098198ccd6fef4d0b)
(br 210
(k 7 11 0xfb807b5b306507a3b700f465a8deb30b1f704de90bdf8916b0b320f98e17db041fa3e07ef1c4c0c268f9951c3f63995c40bded8c264d31dc42da432c48df821c71c26f4c485884708781fd1f679923)
(k 8 12 0x5fd216f607f1c6381a08cffd8c5c7cbdc3d40f062b539130d672e91fe701c023105cc76f1f02e896315dbc2c8409b4a243d858b8508bdc4c942aae04ca4737b652845e059c4267ee609c80842731bf1c169a598420b8907ce90b692855c359783fed5984d0b69a1134936b07171fd3f90c16f0fdc1f6260551c3e2a40e1fa2ce845c4cbdc3d4591f9946f0b18e16e207d8fcc5987e97b898690fd598d659898e92f76681a788f8fd82e05b8a241365031172f11246b585b321ef)))
(br 185
(k 7 12 0x2848219390bf4fea10021130a439a7233c60f9c402166641621cd00b6be91c98978e93d80dace62310ce90b1f30fdc6e8e6276ebd0a59a25462307c5c841c27c3dd5405884d4e39a07b8083eeb50d6b22f2e6e8260f0fd0ce2f2e1fb2dcd463b485dc44fd781f07eb9a781b7366a1aa83821cd02e67e90b31a9)
(br 187
(k 7 10 0x3293e3d8f89f43578986b0a5941c9f0fbda7aa8170d6aa0f532e2fdec1f2915e05bdb287bb88e24f06e9e13af03e5209929080f7190d65e20f70ff85572a5ca39098f6099764272860b60e0f8df8985b21393f9016c6711527fa262257c451838be42f1635b21ef01)
(k 7 11 0x1c7283847422e1ad3ce213dac1c129ac8510f783ab8420265ef528510f7808c8d80203cbc98f685021ef011d29ed65e0fe55c109fc80942109fb897bc4f1fc89e1fed60e6082f76b63066b3cc979185dad80908025bb58e2b710e6c29c87274815bf90ff5708e2a6383d4945fbd8942c07a82d5c1fb87db298f78394f03f44c2382dec39296f6baf41))))
(br 174
(k 8 11 0x41a644f8840a0e0c4849fef0824a9eb60853fde355ad3c7c2a57dec4217ccb78b804d3fda2f522b82f8fe87885f1fda9178bf1bc8170b3391f795a909f21abc9f522e1672b523eefe2099404d3eb68617f5ad3cd30fa788b82e03c5043e3ee1fbc60146faf0ff0860fe0d99c815f4d3c7cb318ed400868824ba68e2d43e5b639f1700135b193c359cd8fbc268958c25b3af130d6c64f1f0fd0755)
(br 168
(k 7 10 0x2549a416507e84102b28821fb7203d19051f109a26c48588238a69084135135c40f0599232f5016212303e212341002465e042468a3e234912577901fa8295550251bd351d5cc70b073251bd355c848f8dfc084a4335be64352ba24843fc1438e381f622464148472020c8896fd035992bcd6aedfade1fe0d664ae32e6464e415f6c8c32e0d5c731c9b7de0ff8919214d85)
(br 182
(br 154
(k 6 9 0x15c7f1c554c8aa996f0c56e8905e37a23572103f6e57c70fb11c570e2ae6b8e08c1c878deab80f9908c2f1bd575b00b2197e8c7de46bd892101)
(k 8 11 0x1327e4c98807c9fae2e628f2503f4040f8b81fa399280bbd8bdf8c3ed8c0fd0e38207e89de829d20fd1bc1fa4a1baf0ca0f8b83f78ced54c704b8eae0764a0543fc3efac6b1b1704f12b7abe084de91c71c6f5702f0fb12f4c485e01128020fe9784a9a0e2e160c4de1f3b17a8bc2780a3e3a47cc59c022783c670fe8f92f1cc8bd0f870f1b5c95bcbd07570250307171c45e00f182fd0107892123))
(k 4 6 0x268a050102c1cf4c5c4c179f25)))))
(br 161
(br 175
(br 117
(br 202
(k 7 12 0x2c8b2d79e159b4deabf0ae6d0d3902f7e6dbb02f968905c3915dbd18853d1fe8075eb20bdc7fb1fe1fedf8326d95d786b59f8da2379ce43ec01aaa0d6611b6e0857710465ea3e05c8d0b0605c8d0a9f8e3495415b68b889a314612abae17dc94170fcbdcbef7e5b85f1c15b6b1c590fd0255e2ed60663c28aa0fe9d5e4f17b311)
(k 7 12 0x2f410c8bf2cee8663402c68da1f0655c8cbd4044e41729a105cbc82195d1e42e1575c190045ea7b43582895057b07603ae1ac1406b047fde0b8fe80d4b480b84808f88088ff8b81f161809eda4011ad181ef0e8c5f2aab1a562fc031a61958c321aaa085a169c80989011985))
(k 7 10 0x1c0a8d08898aa088388c7c5f9582357c71740e2ee200a7e1f8687a2226304123ea048fd81da931cbdc4cc127998e53ca0444d3e168aa56c7c10fcc26fdc4042f0243f1a2f51541c0b848aa2a8245c5504818f80a0891a86bee0882e0a02264c96e176901da9b707667b4b74cd18692f075820e8d55712b95))
(k 8 11 0xe0205c8c03cb85b1a12a0aaa385a608072b31c1415d1883320ad0c24e5c40416d781f62d3918e022d18e02720ac04ab28cac1dac151e1459118ac020ac742b599502195cc8e856159a9121708c74e4257c1a42e1bc140cae547c4baa893174b814ac2a9b8ae5446aaa14c35482e5e348fe469c3d7075267256024cb1c01b785d546db4873c6d72b1661505c402c68861f07282ae46168944682a5c8372aa224aa830a0f95c01619075c414b822e701390832e2082ac82d00c7fde2f505692b473b))
(br 149
(br 175
(br 97
(k 7 12 0x1741084dc054680917108c104c69c8381fbdf96841bf2108612730a03f222044bcc8409ad87f23fa60de85b13431063f2130b7e60824093f5032128672560208e098d23024b61428e2e460e1832b9a05d2b1af65b85b04af87b5b7317072b6d)
(k 8 11 0x5c451c2b88908072aca91c7c2be082d13fc057c242aca8f815888b9087e224fc3e4215b3047c0079d7c5a449f84a3f580995108212cab8b28903916f5f3aa844251d34398382bc10841c1709953040fd08db42b17095f0ad0a20c78210892811254d18211251f3024421b48f043f113907474f2344146aa8048445df4048bc681faaa0e0fdc042ba390c28952fbd8d2048b84aaa0e03e632075f05006bdd49f84211bf0840a112503425116b012b13))
(k 7 10 0x154076e8ba0823aaa09b8122108412e23481c0555130100342594141a966bc092c9c81cb88496414b57c03c68aa8941304070f9815645abe1f615f045f9190805b71771242c6218344c16a7980ee60382b888e05686e2124484420c4918bc4117121390185))
(br 125
(br 163
(k 8 12 0x1bd7c7404818cac60753ebe416f174d0fe0a9320b88562ba08be011324638aba0a6a192a254149a5e002955db8828be954d8d094be0103e24a055dca958e207447658515a6899852648c6f329c5575d04d402b887f15a6caac81188a182e42db8af32e21042442084445c850466485217101057323f8aede543f83e2562e0444112a188dbc744d07405c41ed0cbfc3a214feb6e36e15caa8242ef85663170fa824612be448442091882aa052fe41230dc2541558f1d702b1711b307f158b88bc85a41854739)
(k 8 12 0x44e5fc5c04032720721a5a0a6e0fb5f007416de60e97e0f0bef7135016e21a0a048340ac828732118488816a1886b76e0468c2d43997103a11712139018500e1f601d3472ba5b9349403ae84d1125072aeb5828ae4a05fa175d0ce5fe460e9a821602c0a00ac60f0d70a7b0901459d1956465fe160e9a0465a12721f60177f2688adc171ec8c24e415c5ee6be70c69ef6120f69b463d87b2ff4d230b07255fe9))
(br 117
(br 181
(br 163
(k 7 12 0x523eb10b40209402567f21697a82363ca21439d5cfe3e63e652d5882e6506fac05c410b1282215941f73f292d0a404c4f5808411f2539009e72cf58411f7088f9942f53f8fe1fe36c1f3e3952083620ac9fc958186f1f0dfa6a5965854d)
(k 8 14 0x7f01059650cae7292d37134ff4711ca0fe25ec711fd0d3f9016328fdc4d4131947e721bde08624e24d08321892268ce424061417a9685a31cae0e4a2605a685c9f969341efac264d2b255f02e21eb16c7e261fb88449fbc2942119c2d27eeba1c774db149c838d239388d22605a69581fbbde382f72b2502f72b16f28713f77b26df87b3f396ff3f900fc5d6c344c1cad85a7ee3de05bd6727109011b))
(k 7 11 0x17642329c808e2392c81f59089fe8121c8258e9f7131c840b0488808d88557015aaca9057e44117a9fdcd0a12024ac5f2042061246739c55c04ec410e4048f07c220e2a4ac058ae9e4611075f1ce462108813048881211212b011b072821aeae825ea6b8d741397f25c39012b3b25))
(k 7 11 0x8f1b3b4570715c8d04134278d8c8de4d4157e90b4a8393f9d822448e4414d2305c72074220e9a56360202221070101c16950121ec0d5203cc647c414ac2b8883d81934ac141d7c0887e8421100a1e6fa19a3284f636d3c410da76d56a4950323a6bdb1f101417212f4aaa311072b011b13))))))
(br 155
(br 163
(br 122
(k 7 10 0x7216836b9cb9f41f11c8b464944c13c980399138e839250902db8969b64c6d251381224e2129350c6a0e25b6e088bbb86d16a692a099682aca383538b28fa3557138eb38bb8b86a39bb8775b25cd47c42e6d138b)
(br 178
(k 8 13 0x49e18642b825b6844c109bd3c5316095fc4026041d1525dd094421c55c02b8c1989685ae600a4a2621458267131292705915044c413ee8b424943f96828278b424949a057302a04d45066bae05a32510b899346f15bb0546d51186db2e056901115250b47cc9ca51c0621fa21193f86b31937f10f64a02496040e9882457743f908810992856640a894640898c9b345c2384c15a47c42510726e210bd81319052d95)
(br 194
(k 7 12 0x1dc244c778b094622d05b0225f2e2dcc16aa44c09ad80a085e4ab2edf1603e62ede2a898b65571312927043020144d02029c988085a07117b73128c84165403e7072f26099644ed7065dc94311483101898f992a29e5050a52a0840405955f9012052d734d47)
(k 7 10 0xb40aee02c68ae0b415a4643bccca80c49e3427192d08e9a6e460624708e9b2b966e65a5418ca805140a466ad2a0a1892615135cd1cb63424ce7868e398bc23b49670d962e0e7422f0f30522e238c43f45b86cb2797005952d0625a13828c8138c804149524c2a8e5b1a22c9c5a23a69b802d0aa51a4e0197b955))))
(br 151
(br 117
(k 7 12 0x2bafc0883b58f60df4ef7cb16bae62d0578172839dc372d07dc980595e05b1f2851171e55d3c1e4c289260e9e2e81a55dbcda1fe3bbf816570ae46832107377b732504e073d83205ef77e57dc83f2d59ca0d65ede520ca578b35dc80b1ad7e06657b2f075d05)
(k 7 11 0x14432268382e62029745d171744a4d231740948cba9eae3b8254f2ad341c27bdaea8b9c585883091755c9a1dc429a02d37ac2e8ae463adf16022324a05164e412919542e8b86e028f60ebaae52de621b810abb9aec0938056f094ba723ba680ab20280bca3ba6858095d04e3a092d819d))
(br 166
(br 122
(k 7 11 0x905c096328868930ff1c88b98956b05ade0443d47f07ff38b8f98280889b98e216aca681711022255acfc5c4c151c015c4e45787222fa05171c4b4f40a326cae628826277109c44e60444898051303a0a4ede4484406a1ff2b6e0b0528b280a8312e225101ff2a0b05eb1c4518982c1489512f1178b)
(br 170
(k 7 9 0x84fdc11bf73188429513802627203283c9888b9462c1cca95e320422e1224c1c498b87fa8b992834b2b88178b238178b7173007fd3a3b48936b6f9fc5e5435c98111701d129901a1c8883839110ff1793310105)
(br 178
(k 7 9 0xdd2503f42e2193043b69a0f8828719302e424a3920cfe0a321342c3e22387e8170901e25ae2fe117462e0f44ba7c58be987a474585ae2288162e434f86e6132730220ce24c889c98811178b0c409188b8812fda69861925832122c7f13027398322c8321170f105f6c7f190595)
(br 74
(k 7 11 0x940a1446b050ff47014641888433332a05dc43884c1586058498882988b8080b90928719305c4c146418c58374745a68263481e22f160b2afe0930fd47591088b0b11c4ccea2094950503f5351c95130940a02c585b48e60524c844fb99e83906d87dc98882809884990928db13498d61f60a8e268140517889a7121738b1707)
(k 7 10 0x2c4e05a0c8402ef90642289e8212502a397228e5c58423902c4ea75ca0c14c45c9522ce6388c5163e6388c6bc450c4e40918929085a31043172a0a2e0c49c2722c0a16d20324216408c4312127990164f8b22c039732a8e0a7e4588407d838641101053117797f)))))
(br 178
(br 158
(k 6 9 0x976928413692859d44a12e829a109fe53872e2e1a42f2e034d2a20b9a65ca408b48222b908b84d498b846ae89510747029179704d23250b13401ca44c3ec5b13457391125515f)
(k 7 12 0x4e25e4c4a059569007254713aa814ae8942c4e4612a2b93928b7575d23210079314ae8520c8be2e62913250a87314ae942cd27c649413948ab78b802eec429a6e4f8ae421345c445709d54a21709c857e4942846fc39707e786f6522bba00a4a3f87d8ca1862746ae17515f08c221c68cca0a08a0c2e432a164ae65551948c57170e6b2651c4253121832739))
(k 8 12 0x8472fe0e07252ff1a05c32297f1fc9a0e4a0b22e3f87c49d5409c7c5942f3a1080bacd1d54179d0ff079704e5209ca87f230d6742c13bf827ef20c9b7eb90721ab0437657b48733a05eca10ad83a5092b35bc7c49c16674352703ade2e3e21ecd4de1fe09c8c2e42e6076843f8b9081ab2db89c13690276fa1171f106fb78b9556457b7adc350b690ff00eced09fc7165270e2cb6e2139950ae8e071af57476f01d719d39071571544d1c2304ce2d21608cd41d6f1c4e49d9451210bc4522111c57216f17075d)))))
(br 99
(br 161
(br 122
(br 175
(k 7 11 0xe49e61e2511e55a91d9462c0d0f823a1214a3721e12a19681f51145876450b68a7d2c8fab880f8d4ea80e0a0f8888158fede83911b5510f170297d1580f1797d5024e35e00a5c29713b05c7e23e8f8809cbef8e3125703c5c1c440f03dc44103e84242b0bd54207415723117ba22ed41e60f7070a96797173522f7d29516d)
(k 7 11 0x8cac9c05839645c45014a4b920b74712997072825b0a15e5c0a62c291f11ccb8b9961cbe80aaf00b7272825a0e4a40e05c27dd148f881e8552028095c781f12907c865a2c8b80224c05041cdc91776fa389640f93ca9670f939976d3b))
(br 147
(br 163
(k 6 10 0x14970b881414687e80a138e65ee5544980828b7826d36a0c5bc5c252797004379c989422681052b24c523595e93148bee8b96b1272f8610c4e26525612882c330ebc9f26296dad)
(k 8 12 0x732e169188a411b805b92043f42f2eaa0528a6baf1728a13b5829727201e2e0a025641944b92b07e659af144e46b052d029c3390570641093a77107e194e1e75e2f5a029af45371b4128e48a1f22f2e0fc1e07ec1e9f27204e3e2520545971de1fc81dac1494ac16814050737129180141c3f4dc3f0785a1495a281a732e2555126453595801dacbd64db46b229424bba5ca4d42721c93c0d14532deb32f52196802b586d1fb1b40c9f0d453f30ac936d0700f90377c8626520539afad49))
(br 152
(br 178
(k 8 12 0xc6e5e40c389a9e5b4271bc291783c5b4d69c431c7b436818628671a7031a743b701a24b4de449ed030c50c3f60c0280a369bdc6bc6d8ba7690146204928121a0afb9a92e70e5c62f200bc38b9703424e20698d38b80b8b188a91b70dec6d9c8acda0e8a36814b7072924c120583636c584bd8de0a318d2308b2b4322c5c1fa0b5c46181fad6562d1f3148120fddd0d0ac5b022555)
(k 8 13 0xbb3070064e0b2b054b7a34732e560e44a860fd5510c1fa0019b87e82bcb485ba2814dc4a4600305371287eaa83a486d410b66416a0a3471a34145b72aa0c42313b78d6831f522c8b1f513ee8a4e237818286202567605fda2cc6aa822b6b4857dba35b48c10c34218788882921faaa0e3db340f36dae41413d5ed72aa5cf6827ad3d0b488f37b016848ea49707987917b91f11866d6911787060283dc54b0dedb48c8b06aac68860187e97aa71b5e5a40787c9c6db723025de13c585f7a12555072b1b))
(br 167
(k 7 11 0x38c108972fa1c98829581f455d93cc0395807c74505062222701343317139851c40fd158782e91a0dc71c811f51a2b05c2d1591848f92e2b31ddf526f33e87b582304743b61e5087b8230f36dbacda907390078bd481ea2ba284ac8db46c1f04e8d2b7d07193142463e56da132730a550b8392b23313b)
(br 182
(br 102
(k 7 13 0x73c602a3c3fed202d2425228d838129141d2405038d84b8f9f19da3fb437948af2bfb41d242484b4e0e36ba0246c038da28921247d40746878d9c8ec05f5dd1ba10725550032705a48a12b3b07faa11c9168a5092838d91812bf9ee800b1e7b66fd0ff43cc3774bc06ce5ed5e1ca355fba6ec9e181b8d01b6f38d2d49878802ee968128b7b30c5cee879d78c9a22911625071ba1ad)
(k 8 12 0x458fc3e4607eaa83b21958230fc7102aa1fa9a2f61422c3d50c8c22c1eb686aaae12846553b0053b236f0491db4f682507124761eaaa1fa5699a0585125a4478e061242b5271cdb4ed201f8e2bb78af076d4931c4583b68d918588a189d86218932dfe9308cd1550f2f92d15a334ec8a149cc2cc824a2959834ed20595a1a9d8e6648dbc56e8a0c0a5bfedc8f1c1b1a6b41491526a1ad2847d7b1b236d71))
(br 112
(br 197
(k 7 11 0x9524ab050dab48d125160ead7d174a11b569f40587c7e923b6f4d0bd856f0343e2d87e5bc8caa0ecacba25cba92228e46c1c0f86d68bab8c71b458490fd1be2349c701466d49ac6c2b250aeb45c1c0ba921fad2459245c458bb1c8df4458055d490acefb4028fcc051f11165c2baf4912e56ad3b790110599236f03)
(k 7 11 0x854d002b79a95818deb557071a7ad12575a400a1f6a01f69e4ac2bc1c6d74388240c7957ad1700b090395d074da701342048f8fc1b028587a8352b0313dc0fca1daab918052b168366b07bd385b43571163ea22cfd45a8d96d5d0c3d43346c4a1ea1700d1b0f50fd0355))
(k 6 9 0xbc585a253e8460a10cb55f5a00b8ed2639184aad1707490ce3c81e8ba7b3510a35a03f41d75a40d171160fb322c1e2ec7231b)))))))
(br 145
(br 147
(br 173
(k 8 12 0xfd4a82958ded10d8515b00f355c14f07ef480f303f40ccaf67f050701c17a829872e03b0c32065bd665eaa35a09d6c03329fc140f30b81d47b413ab8d7512b25c689bf0d46b425d456c74a8818833ff1f52f7bbe0ef2058324135dfcb70701eb55c0b0341f2ca07cab40d448c7481826b64092e7f038ca032d9589de9d29e8b552902f2e1a46b32171676a1751ad182de13a642eb607e85c691acc8282ea3da4c8079abd8589e5ead8de16ae0076f03df1d26a6f0b09901c7f4af742b3b5b5123a1)
(k 7 11 0x154a59414772a0535a7611807238b02325c0ef316169a046f7261194e88db68b90700ae7eee5ca4ec07e8ef0f93d100be98b4d03fe9428da46165237560236f3373f0732e0e65c398f2907214b59b8287c8d19307e1e274873a31e344e65ca43585828681fa55938e9933d8142c0db88aaf606d5e172e8f2d42e2351d10f2d))
(br 152
(br 173
(k 7 10 0x2b56841274183e4337b48395a16a3e0ddb50cc16f32b483cb87ee0b46911b5b7d0835b78fd8d4ad5a04e6aca0fd0705194651f0060a1fa15857421ea139945b044ef67431949b6a398a4739f5030fd0755)
(k 7 13 0x5505c939582b583587a84e6b6f055d1bcf60a6b734652e43d4236f05370143956b79423956b6cb8cd35818b7232ae8845bd8f8553f3d11660fd55ef0b4160a1ea10801bc9fa0c05d29d10db52181e77b581aa87e838d207e6468c995a527f9a16dec7b334a6b4ba0076fa20b23711a40a6a5a5740e14d6cbb68d8212d16caaf6029ad692acf86f291fcd3b))
(br 112
(br 173
(k 7 11 0x141b411fc7f6f7315c2b69017bf4ef8187c3feead9180645adaa8380156d54ae821748caa1ea23dfcba236f0ba0fded1745c058f8a7dd5b16d14ba4609a061fa66916e6b6aa0f421588c5eadaa80b7db1efe5d6923c8df415ef5fc0be2d31effda478baae46de6f95c329be07dad20187c0fd8fdb918ca5b550729)
(k 8 13 0x761b028056f3e807eaadc83a686b0503f9fbc88c15bc237d01e4bc41f3d3166b0531c0fd0b9f8d839484583b28458feaf02ebef42527e55074d1cc1adcc39b29c83948aaa11480bef07e53d20e9a7fa1ec3d42abbc1705cfd5ca4d62a850f49f8ba6838d8d67331c3905ee3e038b2284597b83aa5f43f6fe929055d1de055b0f82102ad8ae3e822a96c690ec8c7ca4ef1cc140fe918f87a8ba3f975a48f237d15c6a4f76faf42105c7fb42b94bc8656f82a3c1f57236f2d))
(br 107
(k 8 13 0xa3723480a02b3919b88b148fe572f206e348eac5695af65a1de9a0e36ba0df5a053f30d85105c1e9c1b039348e84943708b1b028d2520e851ad1647560a1071b2306e4c374b85083918d94b69268b0280a0345c6f231c5a71d1652ba1bed200f7c8c1c348380e03a691d092b9885350670da71701fa0e12817075d00b8e2d36d6d3b487fa0e26e3fa672d00f424d2531c6a1b534fc4d5708b296d711b2341)
(k 7 12 0x4236026da6f994f9689f2513f162f5d0289c8ae51d72922eed75f44592652455d0b74fae87982b4bc5a4ca48b3b4ab3f424a0e052363e4f4f81283cfef829d116a7dc49f57036068b04ab612b7cfa8b68231b3b457236d378075b479c48400e067e8fed2a87e8762522eec8b128384a711b15bda5501d745525699f4117)))))
(br 173
(br 204
(br 163
(k 7 14 0x1b604277b4104f2eaa0b70213270695f41082622e1a4abae16f18531e4fda06283ae391391bf8311704da41302dafc83f9990513b55f1a6544e2889e6f3117ed00980ed81e6dbe395007022d8993aa8270504f0202e706202a246560c50428c084d7c1195604551327ad)
(k 7 10 0x6920cffda0589c8c0b9d5f0de4e118122e09a46daa2bf5a01c051084231397f018f0552700eab2a9d1300510c084c1c09c2f923db812749d4ade80283caaa89958089e13a05de958289dd12d83f546040aeda233a26be36118822e269380ae3f246de4d270aede519d09d07dd278361445fe63a705d352ff23074d0b8be9))
(k 8 16 0x5887a407ea064e0b1749d3997dee2fa5bc08c2fa53c9d04a828f995a75dc2b0daf89808c0c9c845f4e84ff6a0a54be9dd717c1c019a62d55c7e5948ce99d278b02bd73b108034f8b8ad512dafa745b0193c58f985fd70367616a0e8f9d058079d51e98b4f095110ad7cec010049c840f8fa811849457dbe2ce401f2e7655f051546f9d8f0fa05070085abe3609da405ad1ae6a5100abed2272b2aa74ec4c1b0caa2050140fd111b5f8129))
(br 133
(br 163
(k 6 9 0x38b6cf8ad95310779531050573a312f84ede0c44c0bd6b7ca82e9d146b436da5217fa4312b00a095f02f6e21319500ba0dd9a6b4411b6d4d)
(k 8 15 0x2043dcbb4d204a594051134094b685809234a20241f20e4616da9a360735d050f72741446d3eac4f0ae46652713cdf3a0b5d2917d3a0a90723a10b0aa7ea0fc1ca44f9d13d7c1be0f66697918e742a41c6c8c2eaca139801838d48caa149f94250839a401f5b517cafb83d0918f93801c8c9c7e7451029723488e84348b506cbe6a48e853fc5091945141c2d7537a4270fa7cde00529659d1317452097735d291f393fd))
(br 129
(br 167
(br 181
(k 7 12 0x17cfdc07e9b85a7305a1f3767ee1e2ec3407e75941fbce1941fa213f70f01fa77046cb0a7ee08614dd8dbcc0589e149d06b28fe1b3b87e84e1b4290b7a82b1387ea1406ee8db581b6b06cb44298dd81fa850daf9c89d3fb389c272f8c6cc18cca0c31232117c4e50bf855272b0fd3b)
(k 8 12 0x2ec846890878d8024bfd0ce20c8e223019587cdd8da08e843e47c0bdd7606272b4281fa1062077646427603f49d6d0be0f7276a4ac231fca75b41f32d0f1b0c407ef787c84e8db680313b88ee1f221ef5b08cee9d03f43e423211f3b9300f9083de15cc28b681f689190808cffc7c35ac11a75b411e890878d948217f0850418a4c4226468849ddc20c1c2ecbc6644662430a36c846d1f1ce21b5015cc87cafa181f215adb888cc4ec0f03f4288fc83f4a4344201c23db21084a56c4e88c3411b6f380923211f1b39))
(k 8 12 0x1a272052fe720535a9d2d370504c9c40fd51d193268510f296d1a3262902968d81a9a446149faea6846014bc4527e5a00a5a6e147445a2915c2d514dab5f0a40e4a5741402d585501c8ce40a01ce4a575340d318519302ac837230a4244e148281f2a2725b3bd20396d5f01fa0b2a622747c622da544e07c87e764c274e829687e169385a6d9d0c57c3f1087cad310fe2b310dee25f3f05954d3b))
(k 8 14 0x4a8280df5e1ae7391b82af83b8981ab7f87915c4140b95882460498b95d382ef222ee0bc79c222114403dc229a8732e30a72022c8e44d06ff0987c9bcb4e5c4390469b56be0c3232b041232b42885413f82e00cfe40941232bed085832a8ce463ea1343bb21408958bbba680987cda8a2863f84311eb17045097f142130a465ba4c55131065641c282246dfee272021ddfc8207eb343e75a158aa237f209c817dd958dcee4c9779a2ec7ccaeb5341de642e560de0671990bd682b4d1a8e48c095505953b))))))
(br 183
(br 78
(br 122
(br 105
(k 7 11 0x7c5b46df42d04b1fa2fe2141f149d102c9e1847c50aca6b2e0544a3e206c942aa2560287b161596da2926102a0aa19584a15170920eda371f222c220b86c7802eb8da2b0725490220e0343d112b17125b46c4b8bb0b580f350544a0a8941cac2b6f270da36014ad167685ab)
(k 8 13 0xa25db4608f982cac6c3902a4109025d2361965cd53d846100b8e47d41a114f1b05d8424f437ab8155117022354f0a85c580395a5edc5117094970d5702a2d974482544b793d5f05240b6143e81c5c03d7b68d9e8d10af54071e2084faa0fdcc84e06761f40e99171040eda0f77e060f8cc8f60e563620c28a84e00e566d159707d81e90454acda3635cd41a272d49054de27c05941b0a87d739f176171))
(br 154
(k 7 12 0x18406cf57c158a8080ff01613f90261490826be6e02fd0f9570ff1504190edb88213bedae4217f610ac54041c0367a26be0b0369204f2d97e8b617c93f7476c846cf41b038b58e1cb78ab8807f8387da5c210161410297f6db88529231c3c0a45a011f92d879084c210dcb5c4f4a965a34562fdc41e36dae1e5a15b781e71c7411527)
(br 186
(br 167
(k 6 10 0x1c81ca0b8976267a2e4145412bb60a260298bb80a01b885b271dc1f327131dc65098441371bb4d0e24e2a38827e71339313b)
(k 8 13 0x2d3b076248ec0d072e2a02c14940fe4e924a0d9eb981ece23e603b5ebc546c0392f491e0060e4a4e1322a36e292458c4018a8c49c2d458062a31713b4101307012133883b68d8160285f77b334f77e658beef61eb5219743661c51e6bfc37b8d01613388180b38e7bd8260bb3071b150420e098077b71151a3532e3984239898392a48620a4c42a0a772a388ec7a12c59829204e0725e91d9884e0fe1f9b58292a482b1e3b0f402d09a2057b251b135f))
(br 194
(br 157
(k 7 10 0x17c09cf03c2671c705871d71b80b27dcea65c13015c41e6ee2cc4ce2373d03c1882c7cdbc0f32a48ee02da60f66264a1521e9a1f46276194248dc404ffc774b882373d04eee026b78e0b1f31b9049465418129a188983f50913203e55b710121)
(k 7 13 0x2c9fa4841c80813844e485dc21059562105ade524e02c4e5213d5aff489520a68108bcabb813118262e71290e32a3880909c82208898b6e24e76620b89ce22089c84f41e939d28255af8053b958b084526b9684a01ca497d115c85045c9f1481f625d15f0137304ca4732125270dca9979549))
(br 202
(br 82
(k 7 11 0xe21285402ae03fc542c18495f461124942a25484f4df2c1e8d8926eda3881f60482c94a43893edc30b2848ca4f38ab807fd7b0859a893a21ecf4610fb18405bdf492804842536d3436818a89215af12438b68abd84f213d1b41)
(k 8 12 0x546c15010610ff0fb0a8360d884658dd7b0928079c9b080be836e4c8405dc024260600b880242c25b84d7c250a858136995370975f13108e90f00484264e1b44c051504c0225d8455442c03fc3ec2a1872c02af80baf610f3251844202fa0d6c39601124c2d10d8a9b65c5de45992e1fa266583fc2487983fcdc8206196dc07e81fbbe6e07ea08b30ff1843f407eef97ecb89af825d8446a1acd6a361fa272a308e4ca1e82a3720b084addc407a92128f46c4c3f431e92755))
(k 7 11 0x19626992648c0a9de1af9844b87986e0a85a926197cb27031b74c8393b0b5244d7c150c4ec92e20576f492d1243f42b98f493807f92d7a5d85042352e260de1af984e905493ae09a64e43607eb08492d714104d6e1243b0d87a898936f1b2a0032f660547a261fa07a26925ae927b9))))))
(br 64
(br 102
(br 187
(k 7 12 0x568ee977f0e710bf8980b0801ca46db41ff5eb52f2a01e7c973a41f45752401d0516614f0feee5f104fec2262a5741f123f5dfc0faa944ac0792e061f3f903cd3c1fd504c9e285047d7fc211fc573ede0e924a03fc0f37d20838024a8d9589200b884b1efead3d)
(br 209
(k 7 12 0xad4119e3e20b792a415b713b06f270689e4283d2621082ff38344c41344a42b56cab88d9e8397104ee2760c703148987f9c1f041db09d10d27ccf5b00c1fa2e2362a10c540da095b2a760944d7e2c2b3f9741f07c26520fb441e740faa84e0f72b48d1b6d7195013a1adb444ce706b3cd167949a2063e08d5c842d887064227714109ed100b1a275b135f49)
(br 220
(k 7 12 0x20e504bfd21fe54020895a7f7127c98297f393b31052765d0a49e5f258b039018f0560a42504729e4a904ad291315a52e2367a568210f981fa3798898be214f25062e23b8844c05fc0a5578c099283ab43881f69e122d99e6218a79091a0b08ad290a45a76168413d070f45afe1f62082d8f7f01ca2564a06ca4a2148286b2bf45041f9d075d49)
(k 8 14 0x98625685efec20bddc04847700c150f51b0095a2a62c5efec21207983fcba389bc312d90c195a5d4f0041b00984247c13c3e5f3a006a41feba03ccbc30879d48315fc3ad04e52278b64f135f0762621012b01f499d055b66d5f00857be879b083bc802db07f8021e66d06d041052b2e9200f2e9200b1cbe0a3b00e82362a47882367a5630e54821446db6b41b23d042fab3b8c209a48512f549863e206f0c1c565e7401c6c5441e90149d07495d039fd))))
(br 122
(br 105
(k 7 12 0x651947c437a7995459c24b6825350fbb28b7476e0a29ef20616f1450de53c6f1132da8038db68c2ca3ee04a159e94854468d5c8b1e8071b2503e2925a23cb45b014112db7b82a01db1f10941cae8c0ac563c5d094ac5a92616f077162e8b41f10392a482573616555)
(k 7 11 0x38892668925ade255840387c5752e92ca2ef48f816ad995c46f06112b7a4e0ab837b2c58de7ab20c2dee9c11f5500d0a1f02ade305bc0aaaac994ae9e32b8b089e1bb0a616f590c2de3e0da15c4f424248681762cd564129e1e8540da14f4241740d241b3dd17100e922780ff5481d7527a41ccdb075d49651fb7))
(br 82
(k 7 10 0x37994020f5bc4f65611662a3d2cd85c4244209ec2aa034540ff3f84f651080fb1d98b7a0b084ab807e1454040549e121e09efe42c71f611258e1fa94e064233d6c2f335a371b700f56f090c4422201a0c3c024847b31e907490a6848fa91618504ab7f2e98b7925942ebbc5d8b6709a49e90f0bbd21e8412ef4a68fa8542418c587609507a47f61096f1f27)
(br 90
(k 7 12 0x1f1944c17412a4987050c4c1d9844c26543786b04b202a821edfb728c4fdf04a92610b6dc25c1017de1d1ada8a189af8208a8827a4a9058424185940e6152a7a616f091f0ada3c30baca0e1750aca836e1698437ea82d4185598ae0b884a068a809a1a49687ea16d82e306124b4152b576f0de63d23890c3d1c584242fb78bef601494fdc710f44a5d6f738b6527)
(k 7 11 0x672d428c1d5b6a1e02b723c87983d999d8437cf42a4289b38f20b6b45197d9e41c6d00eb7476a1eaebe054be3b80acbbc838cf5ac2b2389e482df18456b0908ad61c7b5570e21242a561f6a677683d31c412b150f02a1e2bb51c4e91f05a150f0545ae27e2cf0a3795210bb8ac7f15c287a15ad0f42b92a4856af15070f792783)))))
(br 85
(br 145
(br 122
(k 7 9 0x19c5c1777caaae17595062ec48da236f3e3a45a4e044945a8b9b65c03b58f63db5b9ae8b6dc7c2b1440ba083b68296d0beda17159722497173680a2884eaae6564a01ce6da358bae92e8f2d13)
(k 8 13 0x1750caed25501fe5de581fad62937021073fb990d8e4a03f47c6b13156105b6e0b67caa0a89f292d51135f02ea1b881e91af6861faaa262103e4608c7e0ede541511e1fb8e0fc7f49e06b5d8b73b71f0beb63f2543f44c14897445a16c794425168d1735d57211702aca822526e7a428523d8a6bcdcb4550aeab3e1590a233f9458f8a88318f060e7f7916c2232e38223e462da7d54940fc1cf206650cf1f71f5705606573c86394828c72b9ac6c1e9da400e3fa3eae461f80c579f555d27))
(br 161
(br 154
(k 6 10 0xd10de3ff82aa1bf060cc10e5c4042d6ce5d842d6cd442c1f00c0937abaa966304ac5adf064e689a2baa306439412d9d)
(br 157
(k 6 8 0xa7974e80b0fd25c5c1ca96198672618f8d68a2ad12e261f552b45f059486c5c0cad2bdbc026b5543f75c32d732e0e07c43cc0a51adb3)
(k 8 12 0xb82e16186bf5a00959160bce8cf0baf07055270fd2b4af2b17030468217ce6b4028095eb81602c71c123410478215828082e0380a02573af71e07e85c2a87e85c5783816cc2a87e85ca49c07eb4954113d8b87b05b68688482dec5c8d048d0aa1fa11b683807e9b41ebd2e235b5eeb41eabc0c02d080b6bafb308f3c38d0260b6b077b2b950a20f72d86253d838a205b6c1e8cac03888f61fca841c8c2f2241d45b41ac1dde2b030580e03d481407517b179d1b)))
(br 157
(k 7 10 0xaf050125246211fddc2a4c307732935cb810b1c4c1194443ae658a614e4dcf4289eabc42062217f834b8f980b171092e2302c87953c3587e8558f9358380bcbea885fd3a264a0487c1f2106e930524d44049ea4c8cdb31ca4170ae22aa740bbfa74140b07ea898f0a211301)
(k 7 11 0xb2ff4809ca416bbd316084217be9043d29e0841cfe085fc1f32b772f89928293d9c8329d0de5214852722d9d04c72be6e108244e829cc4c731cb880c286ed79cd042300e7f29270b674132dce57cdc090b47c276dc140fd73131cd1fe090fb880c783e1480184ca97d3fd3c1cc7e45c688442f516d9d0aa0e05950ac516d5f132ac68cea344602fa25b9d516d711b3d))))
(br 145
(br 122
(k 7 11 0x62e0b6ec37321bd5c148d8c29e01c3d018d8e6c25f2e22f3e38e08388d8b8e9550b627046102ef637323a59c9c7c0b95828978db68725a0b47a860a8b79c55718f90da36d63281f292d2713)
(br 133
(k 4 7 0x843a57456d22302565135527)
(br 89
(k 7 13 0x6f176838aa155da073e11bb4875c11bb485ec1b990a47a250bba22b690f4e45d0853e4a0e0adb44a3dae8db98b80a8b4a44a2612e0af8211b2344696eb856360f9caa82e15ab667341b664e4211b9700fd135507950259f1704ca4609c9a81fa3603ecf407252161)
(br 67
(k 7 11 0x37f8bcf9942b92b784e1e29caa1e85f2062f3ee21867c292d144f4129867c5a5d944f4095567c292d1a4aa7a7f31f2254f63425154f49c4c07d895852a1288c2d12c1938f60e282f7a22d0f6291b3d1840e1b251721)
(k 7 11 0x4b81cc810d080ef6e62e0bb422ebda5c0c9c09456f62d135f0533e21054daf606c5c4e7a1396b883887c2b9c504848c1c2d03646830a1e8945a09da4691a5e45e5cac6901ce62e04da46917952cc4603ad5a4651d20eae2e4eba04da4135f308690d958211b5d170548307c8c0bb1d5d74564a3d276ff3f9)))))
(br 161
(br 157
(k 6 8 0x25d322e1b9672f729d13b2e4e828b397510127a20d09183804d9eeb1c20b0c8cc35139ad01e75a00e1ff66c79785)
(br 133
(k 4 5 0x9d2cc9c2303d46d2b30b)
(br 163
(k 7 12 0x2e189c82b014e82898158d856722e2705e747c04807821f35c4e00cc803660b81f1aa87b59ee926296d0da3e5b5a0489c0913d985ee061bc7c01558b6fe64ac6d9c8de824193c28130bc98da3f60b8f8936d039d71)
(k 7 13 0x638f8f9a144eb884e9d17c4e9dd711274345bd04432fdb61202345be75c614e4568ad7c0b89cac042b9d0224e9d13a0e02dbc9dc614140b81443391325411caa75b40580d32222e3e07b9d04c28957840c1e877e564a83d09073ed98d12a51b7e4ebe8d59d077b1711b7e292353a413d046418d7b6d711b))))
(br 157
(k 8 12 0x291c9b813058841e4c37085ddfc6b0a47cc6b0510cb8a99710410c180ff1327aacb8380aa91063e64f0990bf9283e03ef06fe6d88e148413a179c5ee215dc179d9304184bfdb95fc05bfdc290b89aa0ece55e7ce14c987173afe843550fd6397b8338bbf8659985211301084732f83edc40b9f97c084830a1fe1f62b4fe9d052b5444203fc3ee144d3fc1f278a22610a821f643ca0845110eb828b7e87fb2c217f8537393d)
(br 149
(k 7 10 0x4c274144c722208c9c847317ce4230287f7b3937710249d130e444421389d27051964ee60a67409013971850244210938429e4e8276515af8981f6e22f9cc5817210f8429e3680a11170527317211312af600e469d6dcb11ada03e0c3f5679190a086dd1044e654a1746fc6d0fb29711b)
(k 7 12 0x13c085fc6d8295bb86c4c0211177013900562eee222624dddc4041408c9c05af89c7f4eede0e57d3fa43f94807fb8bdca87fbf1fc4c0409fbceee24f93056be158717b7f95044aa49b8809c9d988d729052564e9d0c4217b950216f2705f4871b71c49c650560a4a260b5f8b))))))))
(br 190
(br 78
(br 154
(k 7 10 0x1b31c5a210fb06cec07d8b52482161680fb0b46cf424160c7a4028e4c4b6dd7c090395723210981b0b8101e120b01dc45438db80248ce55c84c4041242a161e084625e2ae018621305424151eb7abaa8169e8043c2d31c4216b79e81e2a1098ab8213d16807c7de39bc54150223b210105e2723b2d31718327)
(br 82
(br 167
(k 6 7 0xfe64c1d041c9885b02fe08604270e44e561c89dfcc4ec1e8a87a9ea6d1ca0f7b041210b8102e12213d071b)
(k 8 12 0x2dad24b405a4ba4144d02a4a9ea7a82a109ea0829b82dce57fa45f1384e17160b42c4f058f5cc0e37eae422bc5a5fa13bf893d1070b41490fb06234b8a083e8fe826212be18824432a00c541131273b0f4e665afa54a131c0b2b9097ea0842090f42aae12b9a57490a85b6805b6af81e8480a54b0dec2c54096d952b0da1681036b8db92a43a20412fd210fe7a6aca168b685a48278b8481c4fe5055c84f43d80ba11c8b942da82048b37b0b9515071b))
(br 90
(k 8 14 0xed94189d969020ec3f47a311300e2a5b98b88091674988361e8541dbe458367a8212168ac2b06e8c1c03f4dc1f7c2d0b6bd42d1e85b5ea5ee07ef28dc2d0b41fa9ff2e02abf32e2d0d95da80fdbf01fb7e5fa3701b0fd2fde541135f06c370c48676268d87e83b8b00aca936e05a86761c4547a36132a0a8af66106362a012b0f403ee4546c38989d93e13492d04d24862776a1e80315135727a361ea4862033be1130fd27)
(br 74
(k 8 12 0x1b1bd583a487a07dbf8a100b1fd1bab490e21f609a420889a8829112db88d9e838b96e0e4365ea7f207d87a37860d81f68f7f1701e8482e2c0b0aa487d80b4945816da05c24f46c1d7c2e4fe41bc3b509eaa28f172a418b8884267f2054ec151bc306ca95c9e871089d988b97d81c99cc45dfc1ac15dc49948420fd3d0e5717b151b07010925a0ec49878bbbf82485b4838281242c111369071b95)
(k 7 9 0xb2fb5a8097c0ec565c361b5241b3d7301e360d9e8433b3101170765a150937107dc8e269810ecc4049c3b00b15499717ec1dd0aa53d497b905017092d6169eb420f4157b4f5a90f40bea87a7b0315c31b95)))))
(br 85
(br 161
(br 154
(k 6 10 0x1b072af7637b5857192096a389c03c472bf2d4106c1bbb06c07b337b58392ac1bc3bf192096a38de20dbc2416df97672864eaa0d8040b1bf41e23902ce37e82012d23)
(br 178
(k 8 13 0x7b188c8bf861683f4a91ef0dbc416e185a31b9df05baec383951a3ba345ece4078afcb5cd17b2d411ac5a2dc2f06f66f85dbd8b8b60f0caf3d8e4c3345ecb50414eb83c462182e2474102655edb48c61af804eb81386f60f1014091a42defac393195a30f78605dac7bc3271ec7bc31904e17b900f0d7c1783c4dfadd27a87b92e524b825ac69025540dcb8b80d8bcb81e1816b884d544357a2da413238241b0b177b950af345ef745c3485dedb4078b0d7e46f37b2d41a7)
(k 8 11 0x489f5413c1acda402e5d2409239a5160b1b1705ea0a5b824161ec325ea2beec6ebdb583a38b7699507aaf0d68ef60e2e37460b52405a48283dcab68af285baf62e3be84a17b6d071ec321e8b4f6778b4f6da025b8122f2a563646061ea80d7e5c6082414063c346540994b0d7e5c71b5ae4b52435aa596c3950e24e68ca85a8e09c7cc27dd23acdc80928e688e956b0e217efd1070cd032a445a7acabde18af4587b8cd2719a4e320b4f62e8216986f72b7f721e952f6091877e6b5dd78476b8b07a71b55)))
(br 167
(k 7 9 0x298105ae67a392e4fe0a05fa0a391704703fc4dac168ddc290e7bc6b1cbd8ac55b902195eb0adc407e954574e267a0092907a31b45a4655811b0725a0b1ea045b9c98902012727a5a2dc14b739318303909072127a5a315585)
(br 175
(k 8 14 0x16a38812916af80fd6b09c6883d181621168162d1097a8f6ef3582fa20e4602fa216e5ead2170ba30d6160be88b48c9f03f7445aabd611c1d2a05c7ca42f52da7ab0e2d21705d44953485cac28e185ab48583a54513d8160e2f4631c7e5ad10f8ae2da89a20e1646da92138a25f05e568c28825b48c0bd1821052be95096d230358387ed5aaf582fb696855270e2096d17290b31b5ec25c4551395a73d)
(k 6 10 0x4708c2eac024a57d2a13a16ac0dc1304b5d1cabb9e8051cc790277e9013a3953d0bf863908c4abd9fb80587ca7342728c2ce9477b0563fa2f5056bab492d))))
(br 90
(br 133
(k 5 7 0x141f61b04e1b3b9504ebe13d5856360fb3d05739166ae368e2715)
(br 111
(k 7 10 0x36723b81040ca989d81ec53ce728e0391f927c109cee04041416e0902c138828260987aa044f09e082d1f2cf05c46cf4850b49e639c105bcec10517ee24307ce481273b04e173045a8fce0791d0c1f08295a7bf711b15)
(k 7 10 0x4ce23a51c266a74816cabf81fa8292d20f84c1307a2d471f490d39f17711b029018103ed2a0dd5839472d4903b13030727662081a7131b0f05a92169c839570b7bc6d1c540b7061415ad0b42d0fb490ae8e0f388e2214e615bddfd3898d9ea1820a487d8c14915254314312a07ea0a4817411569104e4ec4a83fd6922de541f171ac728e2a6083f451173d1b4f)))
(br 82
(br 175
(k 8 12 0xb8b1d3562fb68765a1480c083db683e5a8e0ed5c7b6d0826d17d10f6765a4202e0e2f5ab0d62bdf8a6045a0bd4a64db42d2413d5d1c170900295b30b8f85f8fcab93c4ab6804e4840f6357841db55d1c179a2e248451ace242417d865bdb68fef58071fd04d38bb89e8164702c570e2f76e8f4644d98b7710b42c03d08b41f305c5ed1db47102c123e00f667a2d07fce717b471715)
(k 8 14 0x4a9e82e109bc2e4ee9ab0be273683e476b492d0176b0518e0a6e11d24b425576271f1116c1d713aedec3dc07da5240a5a1af12829539ad1516e5b9a9a42e82024557c18dbca862048563e2a1087cb49cec1502b76071c82a4e520a8f41ca388e925abe249b465f29c413f783fd24f5cc0a9d9d2218b1a40b10838422d27490ae86058844744ab82b6e6a328849e15043ec409c6ec1fb90838fe721ca7a81210242135055024e0a388823f7102637642730a0487c49904e4c41f01424bb21813b01))
(br 74
(k 8 12 0x42c009161b150b6702d490a8586abb05402722ac140aa4a2c3ec1c009788da3ab840c2909c40e4c6dd7d2a062862fe8425f66535b7002072ff002150397d9a81ec2a2c3ec4915430042a0a81cbec43b51b5747830e28bb700f1b15071b50f492542b1616d20a8040f5cc3ec1c0b5257cad154303ec93079681305151eb480a359ebb824c43a3560854293070848ef6da9211f5473a3bd8a8718f101fce210bedc5ec13d4524425689fa69bf71733d1b17)
(br 154
(k 7 12 0x2048460abb88713d5baf8020f42a9fa121bc1500b7e3ec0a8070cd7078a080215072fb2f90d42d430d4a7431f9b5570042b6e8e1bc6fb5711243d4f7124e36aca0843ce20843c4918b2ddd381c98a0404109941436329c4b4f471152fb27)
(br 50
(br 178
(k 7 10 0x2a5f895983d0aa18e2b3390ae8e04b88d85a07d9e9662a4f060b42a28966e27a3605a369207cc72291b3d0e4130785a8e362a860e2367a1c46c54245c3b254618b96a48b32d00c16717b1505d2a0bb89e80f490361e2a0feee22e7a862097a8ca6d8b69)
(k 7 12 0x42a860f42a226ab88d87aee0080215d527b51dc0a8f444019ec55c46c7fc010382a862709331011ebb87a2382c546ecc25c9f778a8f45c7fc06c542d2a6ad20497c770b47701bb0562d1c1a456de54248550c3d0a8d89f0d9ebb8b8492d0b47b1b150540f81012783))
(k 7 9 0x167be6d05abe151bcda0aa3ab87a598a93c183b0aa189c2d0a29eda4b871097b1519a4f710524f6d5120c6db3093d1b1702e831502fbf2a124b5fc32eb82d71059f883ddf174101685a492a173d1b0a2928b3b0350f1410161e2ae51156d69))))))))
(br 197
(br 78
(br 154
(br 182
(k 7 11 0x2488b6f9d3081f61b1db88761db89840b43c55e744c30b2b1c621331dc6dc25c0a261c98af8cac20d8c2760565ce5c6649707a360fb184edc484459843ec24e38846c2c04f1c3ec015c71c542b0af5c2b3f908410838d814bf6ac711e9d23b312d27)
(k 7 12 0x9d0c49cb42d05fa9a4e89c15fc2d016859f84d247a367ef56013313b27168d71fc88c8307107b64e0a02560f46c02fa41c0701702ca1fb8720e420213a26de08984135f650722711213d0504e423907fa6841bf9382771109e88303c5fc9d24b4dc09ce52405b7a74c7072dec7cb61938a8394f50e41c811064352189de18139c98839218101c074d61b90197))
(br 186
(br 163
(k 7 12 0x2739002720aed201aaad938db3936cfcc7c4008157c51048b8873a004aeb64fae264eb5c973900c0ad200e5c4a0979c149c17b8284f2ee22a0873413899693a27c42de2e16cbc9e5d24211393a27368565c0de13575b019387c4090144f5c962c95017e34d2542e2626505c6ec01d701676b5e7ce2113013904404d98444c2df68de5be3712731)
(k 7 14 0x162a09cff6ac098265ee7b02e057c9413a27038982dac140be262a732e03a5c5104f432e1f116c165513fa29d51d7144aa1be7cd1210f69fe2f7134f3077305a1ad957c4c274d6042703e41a265a160a4a92038625a205ac140878c1390ebbd815c84624e1f10b4bfaede490507b5f31390165f312480b27210725e902097e9c8a8150c5025c89af9060f30e502feb92705018f))
(br 194
(br 157
(k 7 10 0x2f3d05fbc61afb447ae821f61b60f117e83a09b82fd0703c78c6f91ccbf4313d80ee7532b2e077c60724ea65c6b0502f210f9dfbe808690b20492ca578ecfa04b98982e424f84c0e43ed0c84bfc279bc242d87d898e9d74119a0fbd703f8df53cc17e8384e0e55c8c1f3077db325)
(k 8 12 0xbf3ce724a0fb0f440b985a09e847ee720a0389c053921018f0218f8103927310fb02a43ee2c1d340b18a0416ac02339095f05805f5ab823064e620b60b6f272125e90c705d582813c79b96807130269f57170d1391689ce820b481d5c2c05e2b6ae42021977316ad8989f0304d6c4459ab859392a481b63eab6726f27104d20ba74e4108d72f74f316ad9389817a0cb93a4104c5b11272501e216cde27af1e5a921ae8376690421325278b09535d07b6ec710997d2a17a65ae82720882d55130055bed7127313b))
(br 202
(br 182
(k 8 11 0x13857b08487f87102b09259413c9427a4309a292261fa1845cd750b6ba41c45c6dd25b9d2ae049c45d874c2501607889b68dba44402d85162ee90509735aac5c1fa24ae36da26097a40d46d5db45ca5c345c2d267431dc6dc654787a810f45c6c128bb084bd212124ff49e810924fe9092811b6ddf03ec44c08de7858d1cf01f625174f0dc38df8d8940cca6881f605b446d7e40fb68a7981f61bcf572123)
(br 180
(k 8 13 0xfd1c87b1b01e60fdbf02442710127e62752c21f605f90f5f8e5ed84308980a169d9713b2e1cbd8d8a802de7a70c1e60dba57cd108c21d1cb02c421fc43ec7faafa311e18360d84ebc7fa1e6c29d2507a3604f55f921a3042f69302af60a3fd0f331ee4150bdd26261fec20213d4c7054909def8f305f1fd4898841fac74f5084084f4923fa2e1088c9cbf46c28e2c2c4d048ae922698af84d3127e9ab)
(br 174
(k 7 11 0x1384c00939082c098d8db16268722a68929b5241ac972c02ebc3e40372c22e04a4d1cb08489d662492ac2ca0b5d513610fd55073133900a51610952594028aa2c01456e41fec21caac0b027be224a922e4080d1a8581fe85cae1e21ee7313496d9d)
(k 7 11 0x25e902857a9fca3cefd724088492da0589c1387eaa8425f1242e8c1250216da46059b626e99d3f71b085d208655162bd840f3210171fe924ae6309c46d13016da0fd8104910879d08214f50da92210f37b092214f5ab7302226e909216da4a8044a43263609cc43d0a9bc118138848009cd1994b90fd1320cca008890821011293b56b90b0537))))
(br 122
(br 182
(k 7 9 0x9cbd48cdb17abfe92e0f30fb81e2460287dee41dbd8152effa5e013650500a3b571f705a5fa388ec92da465ea076f6726d207a474c080b0992a496bfeeb80a3a5843ec497489c7227dec0ffaf612522c6d16b88da2d133be3)
(k 8 13 0x775ebca925a3e21b64c5a05b917a8135487127aba43dc09a4968f88d9fb85ab96b8511b029fb80c21e2461274a881fe0a5ea169d20b725e6e2881316bfeeb836eb8d85b1f9605117a96147809f38dae2f62d00a27da0b8fb8151716a88ddc80292a484ac3c6fa0925b9613d486d0f32f132ca02e1e2277fd1306d2f1b6a5ff5c7b424969161ca49859416bfe93d41b0be2ac3722ea20d8de926102f164930b385a6d3fe978921d924c2ca6f05412899d8ae92da5ea271f197))
(br 210
(k 7 13 0x36052f02fd8da1e2925a051f105a3e21fe07fb2cda5e6e04e766ddb0ecda1e21cc1f63b7b0ecb405ab2fd094310488431993b0ff07199d1328363b5700b05490846c2132b0871c7329a242769ea0492d0f1d10c332ca094272d490846c713b572fd01609388e2ae3612462e276dbae2b821b70ff0b40d83fa5a16ae1e95c9c2db72fd8f4123)
(k 7 11 0xc2df0610fd1318666d40f3134492dcb279703fc25194ef5c973912465169db8815ccaf61e227c12f6af0ff254bb08308ec0c3f5d212462ae3d2d274105a5e4a8492d2737013b561af9852a268925a0b78c2d1f1a103f6a49e5c8f00987e8d8925bae2f7fd0610f197e341b9)))))))
(br 175
(br 122
(k 8 13 0x11e83864b97d028dc8ae131f15b0f97e041b8fdc246b133d03ea36b1c8161f0f892a49684f57048b74f0b03fab0b57525023fd21e82c2da18b63f2261be0e511301c7d510543ff8123098907a221e9181108c7cfc0f91b8a4db8111f703e5e220dbad48c971f112e1f9b55187dcb72307576d1725e0b4493f47344793f13095a605097fd0a97db935d047dc2eeb8fa5d4bd482e56db4d15d490a97a881eefd74bc320e57e5c7c4498670ba15d0491240da6db4282498f472fa0d69fde1260692da39970717)
(br 170
(br 102
(k 7 11 0x2f0540c02d275d5c1fe8a9274466e885e031f63358e9e3353fbc0ca875d5c4ba4e88043dc688c2ae01a10bf358181f04d3d9d08f88020a925acbc0168802d1510040b2f523ee093af424bd482a28a497b68f6cd2a430a7f97ecb8d1d7930038e13dfc59a160c23fa9eae9d1a107)
(k 8 12 0x68411e9e245ad1ab8a16d5986da3670b0701fa1607ec49aeae0583dc4729c125b07e858fbd98c83e00e8eb36b689c8d12ba49684f47e907e030fdac02d11300c7c3f55424e3823461387e805d75482ba4938f88fb80111166ae922cc1fa32a37e0bd42d12746875c1387ed480fd951434e4e3e21ee11e8c5ba4f480105345271c31c0c7ccf339e42c3f41c5082f0b3f9b50920588a38380749956d6902402a4968408f9382d574702f157490be909d6f8e20404448fcab90893494a83f35c573f92d7b1ed26a107470420981016d23))
(br 178
(k 7 12 0x68a48d17b4bb0ca81f17f4524b4e53d8722d5f026aa099a216a22dc2c2eae924a09c3f47202734b41717cb417f6d7e4e63cf41f7745c133582fa20785ca2161fa391525404ca87e6b47058a836c8ede548e16e67a73cb4986db6b8cf424616668a961cb93e6b927ab6e85bcd5e05c58ba484f1716d5c170fce55b511315e0ba7a4858cd3d095f6d)
(br 154
(k 6 9 0x5a7e923d1064e1e839b80549084f4026584e51b9001bf55288f8d58c85b2e07c9c89570547b6e13912420adbc187ae95541)
(br 202
(k 8 13 0x1b625662607e86d13b30b04e43060490b0fddf03f4fa4f5a741824cb85b6b48cb1eee401084f43cdf407b8a80424c0da692db2e2e17c161ee731c4b5572de0c3685adda4dc5bc198604d6e3fa1e6d22bcf7860f30a80421049e87b090f7beac5df68c4a893d20f8d1b90798987e9b8020a8b82a1fb2e07cff47a39127a457b5a0da21fa82aa1cdb47ee2dcc710c1ed87aab4f5659022382e4c49a4b9b69b8155587b3e6933d82a0183c365be83fd345efa58e1e82c17d12135caf3d97e8e57b579fc99a2dc171fe3f8f29fbed8174f5a16d4123)
(k 6 10 0x116a387c00c0854245f02444492deb1f700f71716cb8492d3340209afd58c8f889717510a2321b4fe55636979460f8d38c8212fd084da04b1c832b9082d7b6debd741232f5))))))
(br 157
(br 173
(k 7 10 0x424f93e17b97e56c4dcc05d6c4c0bf38469e129f5f0de1205d24de43a20f96ed21727c5b1713c719d3a3799c8c2e0ce1fad33e16b4ea3174e83e476e03f5a40999da435d487c55a2f4e09e1fac7691ac0507569fc5de41f19d970b)
(br 170
(br 187
(k 7 10 0x1084c044084b281fb3e1bc423e9fcf27cca394263e038e125a449abc7f5be2603f5442e6383f454add1892f2d2be603f544971703f54679693f931c1e01e5fef6de63b89266f05efcd638e3a498e1713a70b126162107c544289549317a7e31549717410e2169f690242e1fa428815f99739d1)
(k 7 11 0x1fa6e6b070236f5d717866b443fe4c5cd085efae2497e87b8381fe97b8393af69739410af3d9ceb92617b9c83801bf0cb76d1392f1020205d664fafc80cb99a1380bdabea5f403c98fb9a07c55c0b6507c7443deb440e6902d60b824171305c7cbdc2bc9d971c7487ecbdc4239405d2f60bdcde66e6baf0b05))
(k 8 11 0x190f3170f7358f88d6724f827740248c9221950a8162bd965465012ca7e3284f1cf41402ce87b579cba4d10fd551fcb72f50425ebae36ce6b46505adc5721072341370aa0e6b1c85d9f843a3263582810e8995bc07eb49553a0ee72a1c80b6f502c14d139af1a242c1a76a73405cfc4c028b85b58acb80f0bdcfc099cc1f1cdc0ff52fe23f83b9cb8130485efde0e11bf851179d7d01)))
(br 145
(br 173
(k 8 15 0x154572102b339075c9307d34183f6e22ce4930797730aa3e1304d0c10b988b1e544f89af873572dc7c7327c22d625d3ee639d11a21f7310ce40a5a273a1bdcd5e1967d7c2acf82d5b134301f1050bd53a0e3e21079694e955ce7c443282e39381b41e5f7c03ade8d5c19e9c1ff792b77e5c51f0c78b7a3576915c3fc785cae3f219cd6dc8c6725c5c35b701c1ced4444fb9b78f8abce84fb7ab9a4b31317c5b9307dc9d7997172b40e9d67510b)
(br 179
(k 7 12 0x976d568692aca91c4e5f3735cda11c260abb08e131f72fd79bccdc9f6bd69f9a208cdc3c59a04eca6e0a2b5a4ad1797c70179a0bd5ae820fc9c26565685bb2a382cbd4dc23b1d94470bc7dcfc178fb9bc2d74143485c7b586d7b02627d709e84143287c9c572d82657050471e5728b2a39b80bafa38840bf6a153aca138f83e2a8ae2e2aa3c6756c1f3f139739)
(k 7 11 0x16db2e0a2044e65d951c11b29380bab94595cc07145cc2d7405d586b1f85ae8194dc9f1cf4140ac473f05b58283f05829b810e744c8e721acfc160aba3680a6882ebd3adea0380b6d0f78b1a22fcaf8987e8e732e058393f2f916161ee07e269f5f68916175e15d161fd7a38af930b6bad15)))
(br 151
(k 7 10 0x13c29c9882723dfc8c579d812d03f8105ab204274af5727812d02c0596a387f020aba20a2c2f82f288f3db9abc23a182cbe0e9e16ebe6216d7c3296e0d6e462fe98b74f11473925)
(k 8 12 0x72130453c11ebc47bb088da161ee05b58a80e46281055f2d2bc424e812135f053d039412f51a2720e4a5687d01efbb5a2e2b8b0442e4acd19d970bf3b75b5e720ac6f9d6b0afad173f04c9d026b45d7c7b25d5a2baf0b05150567f730b95f02a1309e05af6cac272f8391711848261cafcebf8280c781c9b8c4b40e47ec72704d7cdc3893969e88b5d3fd15b160508f5a1ad1d3b2e722a0b4e46887e05cc409f82d8e409067ee396ff00e8e2105847070ac9e0c1fb93918fe82f85b6e7281659d050185))))))
(br 173
(br 178
(k 8 14 0x2f9ced978d1ef83742f0e8ed566026be0c8e7861746ce19c2c4e4709ca21c21fdb5a3579f4bb48b54703c5fb527831ba1619c2da42f978882de016925e21074c8bdd6fe102c8347b55703e652e83e6561d307c31652b8fc831c35ac193918260b70cd62a1cb08560fd1693aa8be0259c1fdc3731ccfcc2f9c9ec16b44245421144ae1693ba0d1dbcd3fb08572887213b604bfaf82d0251e9eb8607ebfb9849dd41d30e6da1ad84ed5f7f970be73c3208057b17cc3aa1ac36af1503db8317)
(br 160
(k 6 10 0x701ee16b9cecb872070720a0261013c7b9193a17e3cb08d3a358ba793a1247e48c2c1f32742327d705c2327e32d737f)
(br 157
(k 7 10 0x9ebdfb60e3217a877e6ca83828164e87f80fd1567f8dfc2af181e55cc01e57bc49dd144cda90f89de0e1ee058aa172f708d8fa61af1f7405b5ca82ae89d057bcd79a7f00fde31fc1d541a8242e6f1f19d73972740fd74aa81795230d268aa91fe2e5fae91a35ecdef0741)
(br 175
(k 7 12 0x779ee54832a89e0b41918ab2bb60e6e2b8da2d9d015d13d918490fd5507411059610632410504c076c49065443cccb0798f880204c044f57b9502603b7524e85c010fd0bdcf6dd1a67c2c4702cbdc0bd1151542e0babdf4c5ab484eab3e05caa3fba0091cbf07b60260cd2099cd56541cac05a48510f303cf5c64174f80b2a95d2775052a02f3ba60a9a20b49dd09d3b3e95075d)
(k 7 10 0x274219525d7c2757c4ca33752a461a8deae670bce858289d5702e56a24faa8275503e13b78f883e0b8583cecbb9a4839ab939553a17c1c5783a08921041dedcf4c02bd88e721082d2774af10415521cf9da26e91c21737b0783e9)))))
(br 167
(br 157
(k 6 11 0xfd0c821ef4981fa1eeba361ac3fc31390170a0e6f61e0e2adc9b8136b05cbdc09ca82e5e710b0870417c75d052140e548e5fe5cc71181fa11e382846428541)
(k 8 12 0x1cbf80f69ea466b93d45c519ddb03cd724e56118122e11938721384cb675fc14935d93cce639042b35101121329182b0f5aaf60c9caa0b0a05bd6e2e50d62deb3901c821f82c1fa5b04ae80e56f61688235958982fed959c9e82b1f30b4ba16cec981fa13ab61e5a0a2b833576a56dec7a04a747ce6040b9b5046d0f646050f61ef522e07cfccf672ba17faa2fc1cbf2f7b231ac090b8d62d0fbf1f30737272afc3dc11a7a9b60ef62a85cfe24ff6ba9047dd6b06f33f2f707c4b33f96b16df8280955852b151b))
(br 175
(br 161
(k 7 12 0x10a03dc1c87b838bce81604ff6d1ca387b8381eec2baad05c3e22b9181c97ba38da05cebd97e1cafd1f0c1c2747c65c0a02aa5ec02f45ec1e54ac548e7340d1af17bf1c4e7bc1ee0e05190857b1a2aa5707bf0155a5a2bc0ead550fd068ea868f7d78183df8067bad17005d3838bab53a0245c7b57236d41)
(k 8 13 0x421707eb0809b0925ae54d127c1716082aed62b80fd4e8be882e9d1f7b02e0e05c1cac23410f7496d0473902f48323902e4cc702e820bce85bd80bb1f5efc3231dc4c74702f16c70b070f725447570b8179d1f14495050b6b490aa03d48937e323352616f67281fa248ba0885cd03f5446457a487c15ac27f78af01d255417510fd7487bb0ae8051fe97e040dc8cbd4562bce841050726bd77b5d11c5fe5498550ba0bdd6a49681ee07ef3a6e2b012bf5a5a288f75a0b5457d2a01cae75b4210b809176d413d))
(br 170
(k 7 13 0xe5ec0987e4e3585ca838b48652715cd616469dd7410507b05e8e1ee0e1553a7ee1275dad0417a4239c82d1900e1ee2d41493fd2155a05d0414540c4a2d67202fde0e1ee19a68a8b5d6c98161ca0734f602e5efde07fbbc2ca9cd150098102b53762d44f660fd0b97b9fb042febd2471153a5ec2c3dc0b9fb04626506fc1231bc2f3a3e05cbc7b57cb8d217950b6b0561)
(k 7 11 0x6b0d65ea20d7c984185d860bdcb0b59c80a191ed04b41d3260f712af6e6c28200e1ee4eb5b08aa9d17c4e620fd01faab2a7a00961550fd150500a735f1cc725ca7417a4ad0835ad211d5c2f23dfc9c8c4715c9d5524b4dc2b43fa75cce524b442a0a54ff46b13ad6e6416101461c18722f5a20841cd615501ee398f3080717059d082aa9d851597)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 4) 279 (0x40008110100000000000000000000000000000, 0x1010840400000000000000000000000000000000) :=
  (br 90
(br 157
(br 178
(br 127
(k 7 14 0x7b8f8971f04afc89e090ecd60fb07b8bc7de427a5d943f322785c3d27848fe2008f4dc01411f2f309e2e48802874897982f7cd52b190f6663868fb384f650f4c10fd925c4149f28728789af7c820d03dd8cfec395277c83b23e1789e3612060b34765b107ab63f092713c3f27b640d2780e24243b0190f4a13cbdc871ac65ec7a932f30d65e63f0d1f15)
(br 155
(k 7 12 0x5d3e7c178ec8319f93a7c5d1c18dce2a0ce7fec65e2e122059d3e276506b931cb18e76b07c534540d218b7b26186ebf6e8bdc3fc93a92a52add19630f72e4bf232aa5b23bb34c978191780f3a75c87fcb9ce651ac9a1ea73a14989a2f3d0513)
(br 162
(k 6 10 0x2840507b8940f735812d9b9151903dc0f677ca0f72536454670c19876f6321fdd0a0807d945b27b3e345ed422a345ecd1a14187)
(k 8 13 0x1ac4bf283e61f6549aefe2f7052907b8a117b0c1fe1f6cd3d00309813644c040f701ee6e7a02604922545f52260224c0f36183fcbdcfd822a004bc930f734454175102f74313490033f68848281f036393fa209a7d0f64a412e5e6674fda89f6324818f8358acb873630acf8d6012f130027fe008553fc8368928b87f1413442a6881df9ecd0868264f1fd84a126385e27cd07db1814e5397d9a89e08c80a9f853819aacf044ed40ff0c8ba88415b0544a2e054255bc103d933))))
(br 182
(br 202
(br 127
(k 7 13 0x1ac3d5060107c9a0f809943f978650fb95d74fb03f47151353c3587a8049a3faa1f81e9e0a15f11f73f2783cca2e1892e4d3f2784801e5488d72e4a87d8fbd8654f0c6ce3f320be595b207848017b054bdc4d9307fb23fb971f03)
(br 100
(k 7 14 0x7503ee3e0fcea03edece6b7da2f99f13c7e9abe20683c3e04cbd6c40835ec1340ea9f8082a6487d8cc02086be65fded07ebe65fd1f70ccbe6a42d8b89e0f06a19d46c0fe497887a88e4f869829f060793e1a0693c1eeba21a2d69e090df3f0503d49f61f8fb853be4ff6b58987e3e2193ecbd10d6cbe43c64ef9925f22057cc3717a7dde85f28515fc419878a87bc370ccbd2a9f2fdedc103)
(k 8 12 0x25c689cc3684a143e48c9e70243e1adee024dd0e0dcbdc27a8788ea09de97ecb94b24094345c4d1f1340217b9289d0827ba8345c0f090073e4d035ac4ebc3307d80f97d9aad41f2f997006122796c06260bdc0c7d16a7544986b3e261f39526524c81a3e93056bd142fc9003aa12805ccbb0044b82063a87e1a3e178bd0a48bb0103dc4a0f80b47545d8f84c0c2501405cc8721c7c00b9926af031310e3e07d84ae62742ea04a266a1b8798128481804bdc018985c7f7526602f94f07cf8b9520080cbdc4c2f71fc963)))
(br 226
(br 110
(k 6 8 0x5cf2b1998bda9974a845013265c60a2999781f385da9ea619abe941f099a431c0c1ff13634f1c919)
(br 77
(k 8 13 0x12e33c30cc578a86653e597a909414b58e54f1229caa7532f2a115ca4a04ffef7f333d483c4229aca59aaf2fd978f0bf46b648086080df99b3403cbdc05145488a2927fb597ecb978afcd0c92f7578292893450bdd26a627f672404056e54c1297d93dc1ad5efe65797e94903767e2ea0af63134f16ce4cb804d4b1b64092f72f801d9c1331907bcdcb1d376cd27992ed61e2014bdc66af02f74f30ceed5fdf1ee326488a04ebc665ef5fa1fe01eef6e60519b2e3303fd9af7760144c120780a265eed1af2fd37)
(k 8 14 0x668a930fe4a648080901331901a630901e863fb14ac60d091ac6b531da78b83b4f1d4a67f6668ec247c669285ecd03c5522f6b971a25fa6fb2f61d40406a7c044a0788bf65e3c4b8692eeb2a0048a6664cb978050ff1267b05688789bb984f091a21210cfd1c3a96c3f07a96d3c6d43fe1e0657f406632bfac65f20329abfa3ee0fb8ffb453c5c2da38b64f8ff878975fd68a7ec8150f50942a3fe4d0c6ea2287a8fc2f5b01130dc2507dc6b4fbaa6af8813c49e3eea772a51ff0f66e358d79245970f507f6a645011fd5)))
(br 94
(k 7 13 0x30c970f17f12e3e0cd2e1e237d9b903213dd0e3b4aa7ad0ae829b3ca833ef014bf41ff9907fd3d465fc0787d9c35f2d08fe207f058fde32278030ffa98f97997b0227d84b818f8ff86dcd480654cfe592a15d1ec0f9fe85fb5e01d081a13fbc5faa6f6361caf65fa02fdbf557a83fefe6a6f632a15d01ae97b33b925c14cbf43ed2e0f993b342f60a61e3c267997f2f)
(br 238
(k 7 13 0x298261a03dc494a8eeec6425f2466a40f60119a933648891f7532f5d034531f703cca6c866c7de6b688871b8af19eb8cf7832d63ae88fba7a868b040f644bb1807b39213f641e6500cc64b8fb8fa982f705c2752c66617c93ec0cd48bc3733467bc976b034182a0dec92e3e3fed10d4f1b92bc578aa7c76328fa5)
(br 250
(k 7 13 0x261b8e71b2f24543aeea328554c20764fc830f03cd9c10333034260ca847c2f47b95219af15392537b911b85e1933ed28433190675c1a2765faf657a840d0bf47dec6c665e3ee25d4207b8cd486cde82fd0fb05fa1f743da284fe57223d49f60493ccbc2a61d83ec7cbf47ddecbc0fb5081d97e82ba4675dfc0140fb7b57c382a0519d7a5)
(k 8 13 0x1420fbd97e83cc75324c9508faecf98453f90ec3c5fc0c8bcc338136437bcd9e9142ba332fdb903f420c83cc0bef61e3224550864fe5fc06c66320987cbcc338107c37bc0c8ff4dcd4850abcf71e6329f311542016bc337b19b92bcd1028cd288a07dca9d20f7025220a32ffae3f8af911fd5e6f721ecbf4fe27f9767cc0c9fc85d817f374942331223ef65fb725e09fe1e2032f7de7f2fe06e3cc6cc0bf983fd37207d4c2fd9117794320023fe2619d7f43fe3ed9a14f5a928400d0876f6af190653d53e622a8402d0abc1f7b19b902f7f3455083b05197fd71f7))))))
(br 170
(br 196
(br 92
(k 7 11 0x1f7018033fc803633f1b53c88e6300c37b4048c80d0f501a7f84f0f501d78fb8b80231a68b10f5008c69abf200eb86a4300434012c43d58dcc25a5f540a09ed64bef491d84312ebeed8c0c4c03304179a9b243d4d439bf8043fd03d6449ed61a49a7c1ea9127b18f80313f398c0c938637313049a83e13dd7f40c4931b9809194fb1f765)
(k 8 12 0xc87ed1af07d24970509236346bc168439bbc024d195789a0cabcb51de1e63352e6c6660c69feaf170c63fe26319ec1d9c2b563b97359b2d88671f0920e7c6075fd63130f8c8030f8bf432d20188e13e700c3427d7f7ac034b63ed07c03ed670ff8be4803c484809951669e2e3245a426a7825223ee3206e018bcf04becd43547a93ec9327f08fb9224fb5071f2d427996d40f93d7c43fe65e11f71716a2e0f0b347078c6d4b50653ec03e11f7652753))
(br 188
(br 202
(k 7 11 0xf809a129a78d8122a0647c126e135fc6e93756840aee9ca9b5e2619d941f727d9c5c194fcd3e1f63e2881f6b10513eb27c2601479af1303ee7cffc133517899226a98da386b67579cadf2055ec9f29ac6bc64090b86a89da85d9cb12fba1a9)
(k 7 10 0x76323ab38689fe94eacea2708c919b50d6f62d44ebe94af49baafa853190b81f672bcca5f53f8cba8fb96233e481f15530c91f71f01ace512fa897b1397247dc4ed453bb592ce2f520991e61e8112e3e0289b7e8053703b35373384f094b8fb8f80a26ea07579b51f72ec9ea31897d50da767171f1))
(br 192
(br 208
(k 7 12 0x655880258b2afc9383d9357d79439998e7921ef3e01ef929e9104ec5ac57c8843c90139a669a2a3fabc04d6a431bc5da2ece27d5a1003430f13d6c0305f5434cc1f098261f49c90341e0fc1e1ee9e1f531b)
(k 7 13 0x13c12af0f33bdfc6c3b298fb807bb46bdcc01048dafa8260d8489f1709f583613ef510d1af97132729a58897578ccd1009357d7967d262bc3dc0497ba4eecdcaf2bec5adcf8c0187b8540dd1192334d0bdc66937309b9ad1196c47cc3fcfba4733587b855a35ec63445c09753bc090d5da9e134fb989f09a1a6d28e601e099a8848ddba81f0bdc4fbf2524268a89a6b1b5307))
(k 7 11 0xf8fbbabf867755894c3fce50120b2e09d880f71f13a9d48130726a4c0d84827620b421cdfc0bdc12eae61fe2bc01d29d425343341e06120b4214a91e97f1624e0280afe6ea1fe0140e847c42c6ec4c509425ee2fd130fb395e1e02cb83547015d4af53090737))))
(br 174
(br 202
(br 100
(k 7 11 0x3f81863750192ab69f613d341f012c4024d324543d44f8309464a689794c915032f93442f9cac184a0161e4813cbecbfb062b72688ea03689285fd8368d88329b960534fb2f997eca8032d898ea3e021b92bf8fb9725c8b841afd8bf57ccb9379504d0646fa39618c7ddfd3ec7fe109a4f8df472dbc5d5e4d104ec40a5ada372c3150345f6081b44940bdcc8b8602013755fb194ddf)
(k 7 11 0xc62059410cc65f6950317b836a1f320aaa51e12ac414dada21fe4f95e1f722a32012a6020e6c6d7625e2e097041a0549a0baa0e69e91c96304f2926ca89a319fd808912f315531f09419268a86b268ad7802251cec49ac60a89b62a2358c96b153bd5e4a64a684a4d0bcb30ff6bb10513))
(br 226
(k 8 12 0x951b84d2fd9be58b105c54fec229026c8694d620ad658934534ca28acad4866b589414034d398a64519a12b1051620ae72b425886493f62e6d60cdb20223876276327ca17c37a16492865271344ec414358798d772c309e6d69ea29d921e664e19a26b6199a514db9790afb97507d4c660af634f1136ce481813b129b26645464229ad327b0f307f68b8608b024f3117370cd91d460f7b0c0d328a3a8cdcc3cc040988a5202bd8e6d61e61adcc8a19c31bc3fe3aec9941ff13cbb12f)
(k 8 14 0x4390e0047cb113a119027532a32c7c5d414c1d89d88c90eea3e29ea01454364263227b113e2706b53e50c5620aced268826d6cb1f795066438a6332d43fe1a329e2bea0345c261f1f703fe2ea709e65a4298c94e2ea22b5209d9487170984da105c4e1ae9da20981ba87f8068f84f0e1c3f6889ad17500a3b13b1298c8a8f8dc81e2078b0c94065acbe27250a767690277a07c1434a63ef2b5202e755b07f047dc27692f7f)))
(br 168
(br 202
(br 100
(k 7 12 0xb10a87a89e4783073a18708b2639d09ec3ccbd3abf8085f052280784d6c1a860793d4c0993f05d46ce104d7c588c83f9af25e27a0681213ee8cf21eeba21ac1e3f808120f951b024bd0f01e7abe0a07b854368a3be1c21b043ddfcd1cb2503)
(k 7 10 0x1069f0d1d53c2503006a26365091532493d946306660def08331b14514be50d6a1f325280f504fcd35c175492543184a1c04c7609e828020720a453fb27ca891c13d531f0e6ea03eef514018061a439f511621eddc88256f5db9b18af17cf5bc0698e56ec14010ea7a5e03dc967c73003423d0503d05bd4595d513))
(br 194
(k 5 8 0x4390ef614a1e24ae61f1017b8cc3dc95cf8c18c7db273750049c48868ea0d73952f)
(br 196
(k 8 14 0x1d6572cc903fd14225d43cd341e8cd3d0345126ea03e2339a060f96212bf26481eeaf69b97c63580d327b324ea499b2092f7346bc0cc9991d5ec1401b4a28135f048f63209a2d8826d929924cd0ffad65fa09364c6be668cc898e03c265eed63a86734298784d7c14cd453d0a61ee1eec64468f7809a13d9a35e5fa0a35829e6b4cca2ca81f1192c49cea139bf4322f9147b0f88c8f98667b2fe839f38987f7cb1271bcce6ea5fabe207f7c093643dd47b03ebfa0fef9d4bf40f0f8247c4646527cd4db9)
(k 7 11 0xa50f72bc14f6e405014f43fd960120a45952c40509271965784a66068a19926337901a68a1131967a01d0ec99aa109578284db97319e30256a751349c26ba80a4d27b905450f1a940a9a1340126b9d087f8052526e58051501536e464298c81aa7a82ba84db50543d051902a3e1375b9871f1))))
(br 162
(k 7 13 0x2eb8051b0f1258f06c8af1a69b2358a3721ac3cc6bb9070f88a8d80a1de07b20ec306c07f15b3bd71be50bf41f31f10f70ec3b6881c091f11b2f82bf81ed357c144f97886f642f8284f1b4f84cec7c458812be734d6c8ec134f57c178f2c9464670261f62503cc542567d713e4abea3667cd6151a22a3046b2fb153f30729e879b458e7c3ec4d2bc6fec87c7ce7c05015ed7cd115250787)
(k 7 9 0x48dc87b49ec92248bd81f75e00c9f08382bf847dc1cbf41d46ee4c9125d49107da983b38450109c3e1304e4c6cc9ca87d8a949915fcc43c9b948adf2395ac3c46ce5026ea0da7c5f24660e17567d745257f)))))))
(br 145
(br 112
(br 99
(k 7 11 0x148959401810f90544a3f60a9940f51dfaa435b010f02b3e1e4b477968543d407cc8af404fc34331dba4229b8322bab2ecf83303ae80a330641ead340f5ea4440aef78bd40948335f106a07bcac6306828095e014648a0d6687a845437501e32269b8ecaf453315076565080b2a0e143da4f743083dabd0f97509a0e2b332503)
(br 95
(k 6 10 0x4a4743016c8876868ebe216f482603d7826864a6607c98c018fb83e4c72212806251343751d26e4885abe2e98f53)
(k 8 12 0x6ea61d9981e080545b2507430fc011281e099878a616d1c0be67ccc0c441fa9878021ee383f150fc3f9101470d17075430dc7e4168148a6eab0f53d0950d0a87a840af8de8ba0fbb7c5d792f37cf32a1a027e096f40d3f04a12c8ba84b7b821b85470de902ea0d010322a37d8cc3dc950c0c0100415ee92998251ba3cf422904412f0a4ae04790fbb7c3419959280a182b0ac0c70d5bf9280539d59e822839b94f1a17a0817ef0d5bf96a5f30070225e12b01bd5b13)))
(br 102
(br 164
(br 85
(k 7 11 0x36f9e45b01c0dbe0f6e4c9074fb190bc2fed13c6342f0bfb403418bd3c41c1f1f7b50220307022358183b7b8128186c1d1a01c44af6cb9469060e821f72f93440601b46e473208fc8db8d95004d1bf2bc9e916b2fe1)
(k 7 14 0xd29e1283612cf97c97e25b5430e15bd9006c62d80c4c14fc2264f63026b7b20fda088d83ee8d0a30047ab77e0c92f0ad4474f97c83a181f80e7c6501d3f0b49982b46a185e5d35cafb412a184417cc889e28611c3e1281f0f6b18a33b40c4f641c158061f00e7c1f85a72404a0e1903ed00c01a1dd9ce17ee4fe06367398c433fcb64636cf6818397c9da07b51d))
(br 160
(k 8 11 0x4a1a002251f9e104b8627f6cbf4be407de1b3838010d1dacee11ce0d832f9074102a4514a376c14d3a370c2946a0d680abb0ce4c4f018343e8a228259335d1785be40fb1285f3520e4b44a520fb83efc21050c7fc278a097cf587881a06d781a9e7283ed0d9dfc13f06035f3ed05f3ed0f17514e3a2fd0d21e21050cd25fabe63fe0f72cfe41e103a5fe298063bda00854820cc0e7d0c0e8187a01110d2f92b)
(br 170
(k 8 12 0x3ee348ff81a038eb381d0f8060f0683ee3e9fe7687dd9406843d8343b5203ef52e301a1950010d1f70ce1a078343a36a25381ee331ff690af1ff690968776009cf1866578a83deb41f8a880d67ed19da75c68c888e6b3bc6c043fb578a838c811c06ebce366880c342981d8c1a9e018c9ed007da3ac61983fe3a220180edd818086c88261d0ec960629c118f512c027e36a1e473441d010d432f)
(k 8 12 0x3436c36346c2d07f34ec051fdb6a139286a43a837b4bc06a443904c3a4a87b71a020655203a0d1bb92f12a1925e33440f2f071503669030f8178d818d23f9a7601aeaa1070cd43523648d0344a6687c6320d9b2b50fb8a105ed07218130e87fb43ee1a5e02822543a761a21fa38c821e8875ee54341f0681a1f0f53c654c54530e82f130d01a3fd2f1fc1ddb19910a61d1950ec8130d2a45e8a0fa98db20da80d7f20f0d09fd808820345407a18b61a025e30c54db037b6413fb6c8130e819021e0d43011933ad))))
(br 152
(br 99
(br 77
(k 8 15 0x3b40287ab4805370ed053715008380541d140d914bc2afe2ef037da69104360aa28397e8ed2fdd86da28083959480de8855fc44b1d98fbe4c779b9d43f8bbcdc2a01190c60ece3f8a2802375f055f10ec3b48652ef2f0181015220320c83e89b9746c6b03d5145462948d60a02856d7de021a468ef57a7c91ad60e2ea355a6d904bfae1b1de6ea155abc1c1446814fcc5f1b1ac02ab072b25)
(k 7 13 0x3c1b1f04cbe0a19ca45a8ea6a32a194898010e514362693028fd837796799c7d7c418c1145b53c82ace3e0084307150fcd34455e88be020a00878223f0256a3401003b66e0e18c4dd4be5681c541b2357c4f0706d3ea5f0541d0c07752b25004671527c079143d4550c011a268a29b95a2a5680df8021522e29a20cd59a213f4514dc22e8a0c541f0107b50d))
(br 101
(k 7 10 0x36204eed4064f1fd8008ddfc3b3fb03450b45d1ff0dcf40ae84fed220248881111143d7349173030d07dc3600f67b45c9693c4101cdcfecd43987a8bb9e1aea08a112b07e0f2b1b010a81b229e8b49e0bd9c1e453fb3753)
(br 105
(br 85
(k 7 11 0x1c6cac21a2d680e8dab0d62d2f0b5a20a0f38d5a073be34648d03d4ffd1070f5a20a8a6e20ab448b3c686b688fe5a5256a2df9c79c623c7ddfc02864bb45370738c36e9c3cc06e9f6e8c1cac430fc194329ad00f5bd488ef0f1ecefdb1943a78d010bc2f398178c1680916b467286d40ffd9de416dddabfc806d1350707fc735d8180ba210dec5aa1011f75d)
(k 7 11 0xbad6066ad90947a1ec7ca18361bc6d4066a1b8ec4a1488a7a2501438d1fc560ac6ebe016ac2b0181037b53545070036a1b00400c09bc53fc1687a0225e15b2cc3d0c29d6d0c65b5358dbd18c3607b767e21f700634012e85a73229b8023d2507430dcba2e8fb802d08bd7456128b5078c412e88a28f8684dc1c014780e4f5095cca77b378d3575))
(k 7 10 0x1957a0040ccaa617d028e064073e01a38684fa783c0c8be67c350c1bad86e1a00897040d1403c41c768f410f20e0367cc103ed2b2ec2283dfc2383c6ee4bc23b073cc17907839bba833cf21e2068cd68a8030f0111c3d0f06d3c5687a0e0a1b033753d9))))
(br 127
(br 101
(k 7 13 0xb46c2f5d03906daf84bc1e19410e50799a32829a2d5be22390446c1a3a865741b0685e66a0b784648a0f0359d04bc042e91456f295a33c200ab59e1c551e3a817809fda1c2fd916706aea1e438fe435b51821dcd750b50514870bc0464329682bba0b7a4bec0bddfc04910d914f4652d2f0737)
(k 7 13 0x43818886e9e650104dc358fe28a0f5a2a33cfc040f045b01a386e018f38e2a9e1e8b6036fff464103010fd9025ae81a68197a4dc3cb403fbc078881fde5e2283c140c041fb0fc452fc643d4342f9589a2f829b90ec72b5ae4c09bdb0eef3f63893ad6b190be17c838fd83257a1c1c145697545d20d934503151d))
(br 117
(br 100
(k 6 10 0x3877c46ac6e0e410442a0310401199f0d1040e3d0010a8c86cf8220f1d8183d008c8078680a0ad9983b68404bc2d80fb4640d8f034071b3775)
(k 8 12 0x9f1f869d418cf3120d0117476768d41a030e0ed7c41b1e0cd1b6a4119217d93ee77e1f9fbf083d5f280aef62404018747841d70d85a8d002c7925f9983d585a028091a41038a9baf81e9ed0ccced0447e360aa1e48008ed7c5466aea007b8183d5854033e1a325581bab204061c6789f3ff07df3c1eb0e6aea01eac0dd58c820b481eac413b064dccf1b870639fab0fc641f7cf91c91f))
(br 147
(br 99
(k 8 13 0x7258709464540dd0f905811ba0a1bbae66564a322f0107f0aa281456023f8ac1e5a0edbb0381ec805d1168043e5063c0a44a261f2054a4038a828947ec1ae887805010651a410d60a03cc14528a0e2a0d81f20e4a066e0947ec1065f60e4adf06c269283da87c81aa6894641b0ac3443e4becd41ed43c093ed3b3183eec29158fdd260e8218eec07cb583c881e36019ed17cb7f644d0f9072503ab)
(br 105
(k 8 11 0x947611af612998c803892fc0b025e020d802864138c258ddf11a41e30bd01bb7fb507ec06319c86c0143083c66aea0536b7a3307370a301018391bbe0def46682107b40307a19964135758f0576a4107e44a7690c0c1c1ada81e0301c950c0da1c2b012fcd6251b83dadec6801290020e5fda8780e4a03252760f00e564a066600fbb01430d85f809ac7ec1e2524436250307c9ab)
(k 6 9 0x1c675609420e49d81801c0c540392043070315009987e0833128181e129d53c1280412b484a0e668200e4b9200504250733ab03c1d9)))
(k 8 12 0x37ed07031a29e0d9f0831e019e40d6707c51a1683e79b8f82f5d1b86b96958cf0e01c0d063c4c031a98c1281a190201d741b8392818d163670f91d0ed3c86cf806576c681ed1a8822f114550c0c747f1fcdc1799a8343717f7ae8d9ed0d81f7cf0d08ae52f30782d3d979e79aa08f85621af5fc5db6c1e60e5daf5fcdc778c80eef871226621f797ae81770257dac6078950c250065e625e1079a83f21979c2679f0d411301)))))))
(br 169
(br 112
(br 105
(br 91
(k 7 10 0x7596c3f3849f65e8fcb7c12a1aac5f4eb60209f63f2b6378894398fc93697acf407cd881f5b50024d1955d3d28433503e4631f5b507d4fd4959402d885e4d3d054913998c083455a68ab0fd46a1ee3f24d3d0d5560fc407a7431901a50f5)
(k 8 11 0x4a062e87f8fa5430de201c084d4f753d2a181ea3f01868b6128186586536950cfc6345b018df5b1f83d43414008a40c32856735b3116cca4a39404728c8aa944a0686762c5949a1340a6e7a0e6621ea0ec1fd78c8a8183f25f856933b0305b2b16f950cc4060437cf27e21ad808f40fc94edf4301030d0063a652acab7f15ac56c5b17d940612158fc51a17d8b603e11369c0f77ff0703dc6f1539ad6a192801410adfc17ec6d581ee04b28f4fe4d370f4ca095943b011cc7606121d7b42d0b47cc1c3d00d689eea78d4319a563))
(br 95
(k 7 11 0xbe4c652a98c61e03c3b1f55781f322a6244918f10f929c7ec440f0ec7d41ca98191ccbc7d4ee3c50c16c1f627bf2c788b63ea2d87a182f01086e63b5b01ea6a4f776d294a3ea12c66207c80fbb787ec1f3222eab6c54c1747d6d4018be6a3f21bc75d74be4441f50ece12517f8189ee67d38d23f53788fad981f658894445a8fd47d4ec3b70a5c2e0f538f14347)
(br 99
(k 7 12 0x4128180f9ae978082203d444c6434d10c2f91103dd8c0c07a888ad5487ab1808a8781d92bf83f0f94d03e412ad85ba9468147e58c041d8441ee4a03c8a223b04f72f9b48cd7833862181e229a03f78a81f909eea7c31597b182f633b42a2f433b010381)
(k 8 12 0x29d7a5290217c86f4e620e3c8034f5a86c605f37b8253af4c44403ff07096b77cc44433a187b4801b181a0064562c607a8530f541bc80d0cfd1c4703e5bc43030c43f1d862a74303630cec61a120ad194fbdf08f13123ad932c65f20fd1c75a7d9d6e6636a064ffcab11c1c12802fe2335bc24fda81f94701d5a62278cf8fedf1fe9e3cbe40c4403ea0f52fb511034069ff0811eb07c83d6d4033197cd78a607a93c4833f1b50fc1ea032f9430f17))))
(br 102
(br 85
(k 7 14 0xfc24011d07a1200a38fb8d5090eb384a0a9f86343003767e12006040aa8988e818310f50b118a78da962150c504be60c7a09f67e5b4705f21fda7d8e12f735b310107a1212a388a4b3103111623850c543d40883ef2e0fbad4bc27d97bc9f8866cac4e615a18fc846b8dbd45fa53afaaa4665c3da18b52b292f5b0116c227a0c6022543079bb153f0313)
(br 94
(k 7 11 0x16c3fece1f22196c01192e818c6089c28606cb0207dc9f1ff33b280621b38e946033385b2f38c5e01d68c8e118c074e5eba3fe226228c790fba8cfc3f0890c0f84018fcbc006be686634f00cfc20979620fa80ca4d7435d11191ff4707e03e102208a1f0d181fd90c54bfc43033854f3e0036fb43004fee9ca7e1111ff0f)
(br 67
(br 73
(k 8 12 0x62023d2b0151997158032f941e32a4192a5078cfc4470740fb400978623d0c47bd636c04ac66b44f844009cc644cc415b8dcc064ae7de51c18a085b01132f8022a1e720c44a760cab41ff2b2fb0574a010ced88dab0020f7ad3b4ac667c2b5f2ac5698809784a0f0f73e2504ab6068e0c98a0eb8260242a0484496042ddf8944c0c1584a5d8b4e74a32267a05f31e33e17c8884f1b51331026033ff1583d2693e6d8192f0ad4111340cbe6ad1c268b60379e103d4114f1b51d603152f90f07)
(k 7 12 0x4f16c0cb7885b9f0fbbca7a387e07a8f56c4c0bec3d4de23fe09bc87812ada3946261d04c8e1ea03dd406cbe45476040c1e8980fcd1b7881ff2b5587aa38822b0fc3f22d8be63c4de29fe2d43fe5eba07dc6bbfcd68ff851899c9cc2e9044ab7ae03e1193107e8e2d92882730e988a71ff04ab7c207022d82a5180bff8b5eb05f306b6de21fe47fc0ea9c0cbe40a8f41d4d4f1b50f50f11))
(br 73
(k 8 12 0x9a7d3fcba27a7c2b0f50f0f404a985ee662003b2b64f0ac2b790adce7d1c1d004fec1ff1cc3d7643c0fb39847e15b0e87a0f5300c1ffcfa393e7b22238c4241883c04fec011283c5b00a381e9f0304c5b9f3dd9072ff14aad1588e31414ff0e65eba0987a479f1909f03090c594a5064e6dea0fb0f45d51006334b3e260087e4063b7600c24ca294fc4c00818e8310fc0c240318b280081c08eaf882a5f0644dbd4471344c3ec3f8bc2f9ab4ff00c7a55a3956e6b65d006261cc4cf42b47199f07ed)
(k 7 13 0x530de4fa784c07da01803d4553d1c1ea65ffb20fc8fc3d258acb50f0f504a2628c3ff3e010bd3ece68e0a52201398c9880f51ff1cc027f61e7581fdf081ef81ea07e44c62ce07a96f868c470787e1f9078197c831079fdda8397f80f51f87ab6261f96c068e0fec7fc29d196c1d032f93ac010987a806eb07ad78a6013fbb50f1b11)))))
(br 117
(br 100
(br 192
(k 7 12 0x18151e8a3112d809c8094f40223be0e5fe07a8c6060757f79f00376b6c62603d59ea6634fed0cf534f08b48deb14f94a8300edee5f3a33d00ff9e454bfc3eea607a9bc4bfa3ea9e5887983252b46e2b179ead82a036f2b64a06867181d8612a7dfc095fc40cc700c1ea7fe07a9767fe11639f01003111503fe31ef888119fc7010f309f0107b10d)
(k 7 12 0x4a0e6d972567a0102b1b860ae7c54808f44a36fe0181501e18562d838097e80601c6f0cfe039a4360d010f14107fd7a52a47f0ac075d040449e5b0945606fe65f26dc4801f08b6be26790f107ab1d4ab0727c03150441e078680a09780d0dba904ab07ad28257f0242d27d8be42fba30f3d0737))
(k 8 13 0x219f8bfc1fa186c0c441f80a0c061a2f81ea22044340392a181b184107c9a88217f9f88ed0c528ff85fe8610c1ea5fe6a22ca00c250febf545b14e728543d45b6f135198d25c0a988c9da181283d584a3ea1293fc3d008956c25055f4b81f53507fc1fa8fc9e9c2ca268547a709887aa18c8889f2c56cbfc1f96f9415ac56d7c1ed7ac467b40ea32fef3e088fc80ca50f500562b66a094625281cf4bfcba208063d0705a255fa55b0943112bf84a065d83dd629a5d82da5073d1943630025ee50040300bff8c7d50058e7c641512ac4a901970d13))
(br 127
(k 6 11 0xc5f0f50918fb2094f3d0ef1b178082f294790701c0cdf64f43c387acbec039bef811890900f2f209a882d217b38dc158960f2f01110a2a535224030fa8075e32d243151d31)
(br 147
(br 105
(br 67
(k 8 12 0x1782507167574b1a7a07e4a44a2940ec6253d2ff03b22808940c46a288f7304a0e56c67ab608a022940e8a2a0611f1a15b1df9e82b468032b07ab25c10b42a2d4acb58d0b54d2b07ab01cdc16c0604bc3c010042a3f62684dbf228a8761c702822b0ee96fc040c2d0bc040b6fc8a46b79d28a8780447e49a0f7e451b8079839580e8b4a7a06c82abe512e01e336e3401357bcdd00a6822d9db072b2519)
(k 7 11 0xb6023900a9a01809a84a2d80815ad9283cf4250fb801451d897b401e8c540241129a81e080f53287c8021e07fd6cca4a3d094251e8d8028fc89404253d07df1103c128225b3ddf2ff09a01050413f80df818322b3d1c8ca1eef84132c1e6564dbf064564a060fda1e97aca32c83da58f18024d128f635d415009344a41033563))
(k 7 12 0x7d7bc65a40c8605f27907034fec8a535349b20898ed41ca5431d03241528a352a7c8941d0c2409764112185e218c8ea57b21f820a54d0c9b25652c6a187849e810c3c8d25c6456410948a0fb2062a0132812b18fc86308da80215430f04d050390c545b250bc0a43010f909421843bf190f9086b60c87c97808196908a02865784543d90715031d81))
(br 92
(br 105
(br 167
(k 7 9 0x5d0de2b61de335007da1f80c7dc354ec0cd704410e44b821078cba761582b0f18f1da06a31917eca1879070bfb42f050822b1917c68685d208392ca52e819a541350e4209a8f2a751a18382fe50be0471df814412519ed2b63)
(k 7 12 0x1880d0c6501b185ab10d034c67a00c410cb19a8418f186821040c7a4d19e3430d71825a050f17f8f094ca7f10cc67a00f64764b04dbb630682f18cf684d6b86d0c4fd38684d41358d037d535174321fe9e343d050d007da0d0793d3743d905b1e3709b7604a3ded1aee89a865a73196307a5))
(k 6 10 0x7dc340041f820600f353f1034300315008780645fda43010381631d00d1da320f430907a86005047bdb820606e2b3d0d9fd9))
(br 105
(k 8 11 0x191fa8a4d420aac6e2bc74763376066eca1134648237730ac323f53b3563064002337e00a2dd93e0fda03dd44049294219014f707e47fe5229f543cd7040648a2a3187b8e8a3820321ee15002f20a3a3ce08fc83ac19f0d1143cec98c6403dc25d507af19e341b01ee2b2fb07d9c102477928c87a01e538d1a094dc1c3ddcc2082fd07ab1b89a73006b4658c371e42683ab77ca33f1768cecdd802029bb01192b3b43)
(k 7 11 0xab186e22861e0c63f790d0441d98b190d9418d350c3c24038a902360640e1075c8d1b2e41c3c547b829fd90d4074327d2c055443407a8d514086565f2ffe0f50f113103dc020daed048d0391a07ab034011b2b6ec01433bc9a25071915811d))))))))
(br 175
(br 117
(br 127
(k 5 9 0x4fe441e8ff583b4d0251e7a9e0240ccf007c20cbc9c21ff17434f0f82e1f3f15)
(k 8 13 0x1f7678f8816b0a8098101031f8062f8984a4da564a19b22ae356cd97507c018c8ad2f481d8322b923ac0676377513402928ec0e942443007c275e496ceb7509077c25b3b5aaea9e2e17ef4150544baa1f80c1724050ec0519790b83f4d5fa51316c4f75d9e7005020ab07df0905ff3e5b0550207b20f57c4ef400c8a041f01a683eab07fd4e3201eacd910c134e32062b4a0062e2a0f56c7e2792221284a7fa1f98e3f1340808d9cf1f80b8bbc2d2810311150d))
(br 129
(br 162
(k 7 12 0xe034ea12a19826b08818ac68253b041051d898091a2a0a8888d0891ad62a089281d080d3647cb47f2500a72816f5fc0541018f0befe364fdc7c4172f40db2050544a10c061e254d11070b5db6f90144a20a697ec6d581e5b03c0d13d103c250f906a781a3e0ed340347544541d1d9285fd105eb04a861d8191a021363415040be41ee3a0605f20787a8e818a82fa21f1119)
(br 92
(k 7 11 0xf8607c466e64454145fcbc0e43c6808d93449b1a2a00fa107051fe340400f9c1f70f90950d1a320743e4061f2f3b41082018703aa23200414018ea8802765eba005fd0e1584e017fe100afe1da0b38562f805fcd9410f18f)
(k 8 12 0x2ad7c25026bf5607e1c12031a0048f34439636d5fc729483d589af8014787a044a5fc11071d7c253dac6d58993de80f51f00286007aa2a0102a8227a21e854445c2d80c24264e1a01a0f92b07b819ce7382a010d670541ff1f1112c7607a8a81a02062e1221ea2a03e56c0403de7d476020be444078887a8a819380f208ac04018f0760616802520f8a34d1b909fd20e9a1e25ab5f1d)))
(br 105
(br 149
(k 7 12 0x8d77ba8375fbd004c6ca956029bafdef392a007ab1b8fc83d49c8d950457f03d587ee5abf8df1f907375fbd64888ad27304220202905370756ca8ad2715a22228434f503c8a1ebaa118d95a70d)
(br 161
(k 7 11 0x2350c01928e85c038e8949c1740d0c0753802bb82ea07a83e413cc3d43d0c01c651bde410305203e41d0d3495010148207ce086321ea171431a0e83ca88d281ff430b89c2b2a65c19a5012554a02a0818070334a6ba0d7aa754a2115d00c01e083d401a187fe367d40ca3694032b6a40f58d9501cef8d03a5697a901d52884e1d11a70d)
(k 8 11 0x5d02f1052da50032b5f511efe06ae8fb9b21107950a51f1112e3a0d1768411c92f011a1168cbbd2656024a8111907b8060b4a01a2e8295529fe92a4ac69ca52028bc486728140e94ec1341c08da89c3a29c456dfeac0f9076feb639d3cc1f2738281b46957c11068510d03a3e3f91b2ab6221ee218b7ce0d126b623ca089ce0747e50ce44aad97f926649d53fc935b17c743e4110d2b027111fb0ecc103e700cf203b38111f95f1d050125)))
(br 153
(k 8 12 0x6085c1d9514403d9a505d030f7056190653cc0c54373d5302e8c8060e4e006220f2a03d44404742d03a069f11086d975c1a5074ba0e8690441d74fd341fc1cdcf43f9754a1ee143deba5e07cbbc7e65b018f4ac054c3cc107e2780dac545a1b9e8037b168f404242500c4381ee321e65383d57f862fd807055f16b531501f10f717895bf2b03011d0d00ffae88834c106bac88ea022e80348888e8d9c175364221b2a064d5820d0566a7601ec817880c1c65b29111a51f)
(br 149
(k 6 9 0xd612c10fd8a8116084c8807dcbedd4a7b22984a78750913d4c3c23645d446c88692a911109a4897d680427ca9ba3c1115531f)
(k 8 14 0x860d00c01ec8450c7417c81a11b51d171d603006221ea3a4e01f3ce28a18e97241d9750071a03841038da105fb1b5602332d90715e1e35a3341dbfc31ec5a1e2a18d9501107991d407b207a8ea5207fc5c4e750139c22060181f1039c93cd7e1ea863a334a0891a010d03a2204404345c91359340d017501d290d0568799486ca9820d7501c418d107640f8a340e7f6234a061f90e060884b8fd8337f0f8e1fe83e49e5683d47b010e50c9f9d4845acbfdfc45a5e603a34d919a50fcd60bfcfc911d290d531f))))))
(br 163
(br 117
(br 112
(k 6 10 0x632f93c9f85f20618c1ea7ea6014c67f622e00e5ce707aaf9d463b106a1e28f1ba840519a51305fe015ca5fee7627383fd912696672874a2682ff2d915365)
(br 94
(k 5 9 0x154f5313ec44112e38504ba323ee03d5342a06a63e4f9461ff110038717f0e48be155317)
(br 193
(k 7 10 0x9746af898133501ea2603d44c3f3ec66c8091f74feb8091f74fb9f3ba8c66513ec6111f0e617bccf817bc9ce7d8ca31117c903fb99b82e650a47d047dcbe6c87c554c650f83d400c7865040f892af81f51109a2e2684f387525056f22e399e5da3ec73e1fc3c542209fe3c8d870040a322637a5)
(k 7 11 0x7dc7c2627c0f64168f8267e355367c1f09a7f5c48cf81b1875870989a13ce00e441315364260c94aba0609d9a6809de94e441304c131ff01826cb4ac925364575d0c4f0bb7ff912ff102224f8c606ea0aa4448cfb184724489347dc4d030aa98f8be4b9466519b10a39f07ab1ba80519a51335))))
(br 125
(br 112
(k 7 11 0x34300d8c75801d3d0d2803815b1711006016040562b60956d620c8e603a1a50900512ad848056b00d88be20a8e12b2f8287adef39d65b00b62a50f5110940956e36f40300d9c1497855bedd5620045a334a862614a862629b792207ce44a5599cd350c7d45305a7b09a56365)
(br 94
(k 6 10 0x550fac3ea03fe8632410bf7c3e47417a915f12449ef0206064d43fe3b4bd9d0c765403ea823ee15338f81f2f07d5d60a7583ff0503224bfc54754cb10cecaa601843ed0be61f22ff1ff671d17)
(br 193
(k 7 13 0x2944c75888e871a36c57a26204447401f6292ffbd21e944c1b8ac4895814a43e4757ed41944c2f898e9ab9c2d9944d8dd420a941f6295e4e73ec60e887a52d43fe3a5fe222e3ac74339a8cec6618deca3ee3ea61941063c56c445cb11029ee6375142574a260f8802411904c232a1fcdc019706504174aae978011f112cbfeb0044c64015d151d43)
(br 76
(k 7 10 0x3a8208fb8bccc6ea328ffc154887aa98f97a5b2957c58caa950c10684e705a50300cb615e829f66fb651958c650094abb4d43751305f192fb2085d4b2b43fe3fd912f00c3a8080d7fc2b50c647fc540a044be32045345f72a03e43ea034d0514d2a2a7e60881f2be04c3e5d40a97fa980f94d1044a97f8ce1f25f22488baad19154323c42f8f68ffde44b17534511503e645ffc018103bb1d)
(k 7 11 0x2b9553b30eb672f902063a13e702b41750ac0387a51954d8c328445c7501ff192ba5130264a4b03fe23221440111912f00256438ad1b22cd00cad1ff0b4046454742d8883ea91652c4ea284ad0e268cd28982d4b0ba322040c265f2b4d27c1f15f208ad4a97f85a010f92f9109a32144655b22cd151dbb43)))))
(br 101
(k 7 12 0x29ec82da50ea5722010ab183b67d8c223a089788a50ecf8445c25801151cd22014bed6375012c6e9533901eab62043d4741d206940c20902234a5e20bcac376b8bd7437a5102ba0200f501dc8a8f8c8801154175104ba0183d4bcd4cd419e4474c917104033cc4806158043d8ce1c88062799edca1eb0e4f2f35369)
(br 129
(k 8 12 0x16c058c4c00938e8950089801750057c743e409e88261d150ad0b7b71a4e3a1384e2dddb1898083a8bc7445dad80898752f8a835751fd7c04743e414a502aea2d93849a23a80252e8a1eb852bf8056c20bae89c85e2344bc4b6722714bae689f99a272863f22602f67d58c049c00c6afad82710f4abeb60a151d250412eba8824d0aa7994a272509004a5350942a4e0a8ba9a0aa7985641082325b8d34694950c4c18c862ed343e52656020c64f3432725c825d7501991279a1af8a80f9750031abe15251d03)
(br 105
(br 173
(k 8 12 0x2b56a34072a15975d4d101d285f17e94bc40087cba85d06505d40146506940c15394bfc1fd6da34a9e6528758ca53f994023a87fb4ba21f2055ffc3967d6c3ac60687ae1a26a5e2344bc4be728ac040fb736305fe1d2f1110032a5f105d45fa54305c52f29621d17e9414bc4650093ecf216cca0a3aea159fc9a17d4bcacad100a187c9c80a4d0392b02ad809ca056539c2da79a182ac6050327)
(k 6 10 0x344020bc7441405e26a16a1ca82dbb02d2e8856021f23194a6a008537686270309c1d138282e0eba83a68a7a187c83a28dd4d410464baea86270315))
(k 4 7 0x2e05d82090ea2a3a521f203))))))
(br 151
(br 117
(k 7 10 0xfb18d0214cdce4b4148cb4b56048631f71f06ea539652d588285365194b4049bd8c8837390389c1c9aca563ba3642252b12ac6f1b064a2940d41d918e0a25031562e0ca340341d9832945f3708dcfa52d128a5055d6b15)
(br 125
(k 7 10 0x2c4449c26938114b2f02f5e090f8aa9ae84d1103504be1941440a2ac4449eac07c54278547583d4bcb47ce54c652737104089cc270fcc45341c0f8a97c4e5a32014268889a2a0eba0a89abe5b0e2f80a4f5600e2a0a18c223e653937a5)
(br 129
(k 7 10 0x13d4dc9520e0170e83c68a80696f7b45063c06854be2704e1e1fcf17c4e9a5b4a01a0e2e0431d070f5f13868868b83a4e0b560a2525e01d0433922063ab12449feaf0d2f1700a0283c380509b0e0e3e22438140e845341c541c8175d06944d00ebc4d1149a062205275d)
(k 7 11 0x2f9038e84d5d174641720a3a06824e08213dc9a20e3a6ebe03904d12d09c0e0675c0e8183dc8291a142ba3a0e9b4a0149a00b0e910703a502d372eb5804d0aea6a98f8371d23c0e3e0beac03ac6111f2f5d17025031d007565d0d270270f1353d754c0147d745a2700e4d01d03070503c3e5a32019222d0b43f60a07434050faf0787150ff220f8281e1f2d37a54b))))
(br 160
(br 127
(k 6 9 0x92c13968040f88a4c05c1d3d7c4f2225a440a6e7a11c1c1a238b807b81e5c347407d8565b2a9708ad6950a4296b970d1f15)
(br 115
(k 8 13 0x1e044c1eec84c0379107d9099e81d281ed2ec87c11a86ce35a5044678d0d1312c633341ee0703151d950142ed0411607641c0c063079157c0818e8a94a913d5f033a18d43c54082c6062b027092c15812446e7a104410381edd90c61a0f4dcd47c3447b7a03002fe48804ac82c7da00496008a8782a061c3b26307344e494913d43014ed630d0023d373513750b9208192c2bc540e0474014fc5e829be4ab60215e822a063fab475050d57adf8d3d1327)
(br 181
(k 8 13 0xb89c7a02a0fc80af8ec082a1b2bf02028e00a5d2a0023de1bd2713001bb47076541e8190e41d7a5001130f97899200d2a385c4097883e2e3a722388e8219c7654816483fe3a2ed200446ca9ed28e113bd0062a011d271102513ef688957f12e911713a952ad6d14b07e4e09dae4411cffbda282345040ef6958d1678d951505cc72704e942b44f445d9cc4c4654f447408dfd107a8984113c08d16f5089cc15a1cfedf376263f223c180ffad05abbdb2b03c41687899f6e341317a2627817f95010d)
(k 7 12 0xbdc3dc4cd1810102e1f2d29495a2964f848bacf8df07fc6ca899e895250528e87b92a5843d2d6894a5913d07fa450069784008b97c8128994a3e5e22083592004ac834a8e3293a7d81fec8ca804271ca028e4a139e9fb896011292252d69eb98344a65d2c022507c270f151d3911))))
(br 161
(k 7 12 0x1d6121a367053c75b7e642e2658c1a06c4848720fd57c5a400c3fedf5fb6f708a3febe21a07ece50c74c400e943ffa306ec94620cfc345c0184c4a38c64d0189a6c9c83226c3f6d286b4a86b16b1b64bfc1c1907fdbf2e17d85cd948ef9783fe4f95692f33acb52b07fdbdc0f50fe55bd407fcbfcfc031d290d1f)
(k 7 10 0x9d3426888ca32c894a9a4f6209d3522024893463448222f621c80181e223a7f603cbfc2d63094d03ff111d91013103c3e0360d2a22271cac608c89783e2690e4a97f9c834444f4a0e73c39950e5340483d3414071389a39952f373d)))))))))
(br 114
(br 92
(br 105
(br 166
(br 91
(k 7 12 0x5b17c5774c6738400b7f9f83abe36a2e9a9f88ce52804d4351d0fade6705e612179f09fa80de1b53ac1ea1f931b84d5cc0c4bc17984be812327ea355ad9d38370cf0818c3f6634e0f56b2cc31734d1c20ba2fea067840f51e849aace7e21999c05198c8e1630fcb983f107ecbec66cc6721c2519e13f701a3)
(br 109
(br 167
(k 6 9 0x3385e6d521da8d4b302f0cdd979aea7b81fb190bc33197fed00601e9accc6ca318e8e60e9fa8d42f3067840d0e9ce122824ce6890c8e3319a3)
(k 8 12 0x1f5c270da8433110c19911f4334a127ea0e603d3096721c1fe3850c64d4870a58707f81233621e6066c40f53840c630fdb78a6e58093743865ffb43fa9a9140cc9f08b1054781d1d9fa80cc401e5974d47d46996cfd46a4893e3760ff6f0184a7b876b386612fea0946b3d730d67a5a094f744311cc26c4763eb460ec0910dfcf4ba25033840309a321c5e659b87a4d1283abe24f70f49a2543193516c018489a3dd543673f1))
(k 8 11 0x3d00be87e3b190ba5e22c387e4bb580276326a0482c093b14a3449a9ee32766a1f201ff4e1e9f89a804c2128c4ed0c151e8008cd3c680fd858bcc1eb4eed2543f3460a0045b03d415ffb4b51a23ea01e1a3004b168848124b07f8050e9f4c34688b6943f68dd802dd9eb986b3d2bc7b76c20d69c01a3244c24700dd8fa33c384a334a761f47f4b9b8ba5f762ec983d9119dcc3fc1add86ae632013363)))
(br 157
(k 8 14 0x248ec3e4174bcfc50c208c8ff4075d07a5e20f50589a013f05d50cb3f82be8fa873f100c053f1fcdbda5e0c403d7bc14653b090f91250c00be85e875d4b8163f05d51f101ea0b6a8283d987e930ff4c010965e169207ec010f50b0936b79009f828680232bfb8063b40d94ec0fdb2d8865070fb07a3100c05cc1e8c402e7ca0387da190946a7355bc405d18baf20d42e9c1e8046400858fc177c0083ed768617886600f7a585b788380119002163f05ed01ee0fb0047b76862585d2f350b0438f88bebd740f5053f3f163)
(br 175
(br 91
(k 7 12 0x2d407a80d18921f0bcc069c009b802fa0a8065f7cb50d52d83d7845e603462d42dd69302d241fb1a8f8a30fd97980d38156b26b44373d12e5e60fd9f80ef8386d008dbd6398fd377cd107dac3213d454145197980d3c688f0f4240346122da3d17404bccd46a8fd0d9c17fadbed51f8292c245b42a3e32e10daa2f31f101b53f1)
(k 7 12 0x823e0ffc745e62fb545d209ffada49a84681cd5250c250125e60507d9e8060bce44fc52649d103a12232052f3d11750c0c2f8a19a20fc43c51a6a5e617f6ad809082a930f80b1f8280821f085e5e602921fca5294047c5f50e41ed05e625a1d387bbe0abc867261f344d1210941404951a212a182f84bb2f301490702501df0162a086ffc22f301a78d0d))
(br 163
(k 7 12 0x2f12d908b60fe5dc225c7c51bbf6a006368c44050c47f5e3447c6458c3296c5b01dd9083a3f007a376c7da344944b048048401311a2423443fc9252208249463ae1a21207e56cca0242174825e6376861042f3f15f51960ff371786e820b4034a00cb8028233c60c821dada24d3f3053445d01bb37174bc7c4191789a013706437509a201194f7418d35)
(br 145
(k 8 13 0xc65b1bea38f24404440b60e0196cbc0484083231e01bb0052d8fb41b9752c48e88b422c89e81f64b1e0bc840bd7c42f468fc9087090a281dd87a6337c45d503f20345bb210701431a20a254dcba9606e8de1a31227ad1df1f4d10945ab60ef248907b63c110fa3e28d23c02ea88776fa0fa603e20a8fbb044e46ad3b7e340b0883f7a20fba1fc323e22e83ca82ea1afab0cd11fb2f010d065979b8910097ae9f8836804bcdc078c78025e83da091d11e8077cdc00efa0802ba0e2f904da1bc78da1ba84324f741018d35)
(k 8 12 0x4157b8d1a48804a38d02cd1d3ed0507a0e03d373f135050020e0077e34a33386e6a7e272220e404911fe8351111a728603ca0fb0043d009a83414845b3184405244029604804011ba948376528041c87b400ad819ed1d07e27e368596d8c8d038f4da4681c0444d4411785f20afa86e41e34685e0e1fe085940606694f6ece3042820e8d07b86310c082cbc050c3f05ac406694f6ec10e44f43fc235b4fc46b685c9820e9f18421f946df1f911028394f1a059da7e1752c5b21432f010d33))))))
(br 91
(br 166
(br 109
(k 7 10 0x3ea033f233b78e98ce174bccd4e137f995d625eada9f88588324a3ea8e3e84a4d1909a7b0f4a259ac19250645ebb221d87ad607f9281fe972a16a2f33f519c7883a2187eccd7c4b51fa896488cce48a5e0bccfd5ac7d4069c1e87a4d9548804243f16704a4d37438433f119096fe19950d70e1901e1a3)
(k 7 11 0x1280c250cc04125187fad503ea0a3fd73a70b0d03ea1fb8080ffbb35c893cde127a518021f507d69cd4330fc15d51b17470eba38904b9548c186a58f58ba974e1a706a71fb011d1d6323acfc6d402d396b063ea1c931997aee9831f5c98874b01a31731096ba1798d5a46799d7c425402be2976a2e9a9f882586c0bc20612c6b222d52c0474eb07d4d43d4b73a71f))
(br 94
(k 7 11 0x161f1c3d663736702f3d5a708e492f31d79e0075400978030e8f732f31fe13f514e3f63a47d46a80f847ec20802333f23f10ba026d2fb1b45f12480f09798f8c63a6a1887a471f4c53ec31d50e72e4903e43f7020fd98d1c2c1fb678916d07ec049107ed9e367a7fe630043d14805bfc7f633d3ee44bcc7c008a80262244cf011f631ddf)
(br 202
(br 62
(k 7 10 0x7b1e0104121013300266ff2528dc1e9ba482a011b004cc010f402421e8fc7a7d9622c44a43a20841a3ea630123c0152a3c843e7ae612c6c0a8f4dc1f1080a487a2388404cf540a892023e311d)
(k 8 12 0x1774c21817f0b982a33d50dd30c6d5bc40763d6d43e829aa5a86b78e981a19034dc0347a8d4bed3f60c3106c0118ae81b0918be87a0cc04c63c5c6aa4824ca87e434042c351899cb112b9c1fb179808486fc24346054dc4092dac2f4d5d00b4b0bc05741fb1a9ba485889402fa37050942a012186e6a320c8022a2597ae9982a6f102afa00895221a356b8f08e34f840c5c3a07ed1c1fb810b0f4d105928860f50fd8be25e602420082f375b99a607c20a92f543f6351f1ba7))
(br 190
(k 8 12 0x5483be068a7a9ff414777cdc61923b6fb1e1489401491e976013120dbea317989201e1214301fb9f9d327e81080a48678f6b25c02325a91ea500e982d38258f017898cc63c5c492101a3055d247805241075c5c162133df0d1abbe3f10ce9d0206a4806004ffcc4746d33c4fb3567e4bcd6bbe5a83f7c34e3e1f896b4e1f904a3d00ef86e7e25e63686f46a7e121352947a6f825b461bea1c5400dfd240405c0b352e8700b587a6fb6a5d0e015b0949715008c94a0111cdf1f40906df1fb15051b)
(br 46
(k 8 12 0xdf8417dacb81f17d074210e8f89b9865fbe1b9865f50f8bec790231084dc3d0ba6662004cc18ca804ec84bd0c3af8448f597990802d29cc02912f30ed1f9e3e07d4841f3ff19e3ec63a6a054ba323af7df448aec3867679fb8d6057f8f00c3e12c843e4fd500c7a179909223fd65e204970e1b4be5d964f5528157d17a1c337243806471086a3e012f5d5f505433c7c06029201848c78fe7c083d0aeaa79026f8d47c2f321eb1f11b)
(k 7 10 0x1b002ba1ba6b523c10ea8d8021a35004675d0c40109377f9a312e8f0c50ce41cc05251e1a01fb5379dbfc9a81f0f507cbac07ed4d481097f91ba70dc923e84286353b11c1e894bcc024209a0a013705f232e871f1bdf1f1))))))
(br 77
(br 109
(k 8 12 0x1986c610d87a9da1b4306b260069c6cec4b2e8860207e220f680a19987a76a58046ced07a85d3f143610034e027b594ecbc1b9e804ed1d05ec21b1fa994ec140102f4501490d4ec128ef843b12f6892813b54e1af5c89798d90e9710409252ec04647d2083e30e7fa0412f3bb910561d11ac7635a5862ba438ce09bf2580548e8b59e8519bd283a664a2f88874b1b03ea3b260253dc4f78307d4c608a3a96335f1a72f0177)
(k 8 14 0x636124c08c662ca00acad500bda7fce6302a0a6a8fc6c769f99924351c14e7703ce04b2f3a73cc48f2ed33c61d1d3170d0905d00a333ff76b4a98773b08aee050d5da762bce6234805691fb06e5d7910e4abe6a923a76891a725bb8141500b4eed0d1b0d61af571c14354171d8d8473c3836730f56786a3a923b85e6473f10253dc7704f698c31b9f84cd12496152f3d5691040930e7282b5ae8ba02410aa04ffc4125353b1f))
(br 84
(br 109
(br 58
(k 6 12 0x7380f89dbe8dc5f1772097986f37fc88c50c17982f5886011bc3d68804377c653113cdeeb0973062097d3acdde41addcc233090ccc4b105b4414a5014dc219ebba583f66301d5)
(k 7 13 0x75a18021bbe07ffbe1a6fa1b9805e6636f10da7002d10d21ef8386f07ed2c8702dad8e9ddf5402d8cb1689a2318085868376f10fca183bc80ddf035cc0d219df5423dbc41de74c43000803266b0b636121ea9f881f2185bc97aa014822dbac6124bfbb586ef8dfe70008386efad8e7dfeb01aebdf43e139cd169b9c6c00e8868de3793c3edca863acd56fa7772f37f9))
(k 8 14 0x3462ca29c7fe6ff08d5a76f9e5bdc3569c5f16f117d31cdce0280f6868486163066378b85cc0f50378eda015303f7aa7587a81f979007793ff0b7569ddafe1e4c67fe4aeae882a58769792b1ef2e103f23ff730ffde77c0540a6f1e318080a7697a5eaa48685829c7ed842f349d5012ff269308a71577124760ec5493aa127adcfb79c77309da67b788d848f486f7e34df6a92ced0b12f1ced102023ddf1ac7a01793ff0501673e10029173df12c03aa921a6abac06bc805ed348ba05611cc02a577d54b631f))
(br 63
(br 109
(k 8 12 0x12e9a20a029d2f2ed0d1a3220043491009aa48eeec0377c00b9f6802f292173da5bd20e748025e1790e2f1f108a7a329281e6020ede20f881d74d1344f41cc7c6040415844b168ca4a1aa8cf5dc03bbb3506efc6839c158744020e0bfa4195a20b2a1ec04bd843d97aedae77da8202c351fa97c47d2c79490023e0b17c4148086e8c083d07a893a21ae7eb03f1798f1b4b65d355ad2ce7094f1b)
(k 8 13 0xd01b02316500dbca99f98dce09403be12807b40f51f8a43feb1513c153f1b0d4739c37c1c01ed6114c0a6e0054cd105150046c34246a94c00815970082a0105bb816361020f09f46f1e4b631bc47cf35490b049cfd503b61d50378f104073d24d4054ec921db0b682a1b02a81473b0541492248ed85ac051d80b02438fed24079c408d815e937c6e343d00b1c350f505244737f71e435730f5082039e921a00a5eec27708e91e92480f50561eb0f26e961f89aacf0bdb47a5f67935631f))
(k 7 11 0x623a125bc25eaa78491dea8f83f61887c8310fea83e7b4248f9ff8e9a824e7858536f1d6906604a326a926a82836c09e4d45dc0e8b0858a6490dbd248804ec7c758c090008289466129772e1282b0b185c080543e4ec74c406d3f9c490026a61630b475f))))))
(br 127
(br 109
(k 8 13 0x1d83ecd47f507a84a6a78ce3399801999ad98584f831b86a87da7b3d880a27ab576363700c9ece7a0050183031d07ec1d8043b8fab3c820fb9799819fa8331fb01d984191104cc21c880a3ea022c4cc7ec1f93b4032ff3a47d4ecc59d94589620dc3d4f77c14b133c063ba79e8484dab3b876330337cdfad1dafa87a5670ec394887a83eeca030a319ad3d16aee9a6e137a4663b30a0988077900cc55603d4869e034d06cf56296018069601ea1a3ee1dd2c0d7c4e567a0c036703d59e17a58697f841a0f29be5e77630189)
(br 125
(br 99
(k 7 12 0x415a400ad29a76114956925c8a1aee961f8450569330305d00c05dd2c0f700c04cc44489d8157c3bc188301bbc4883771159819209fa83b9ffc1af8808a7feee33069faa53521c759c87fc64759fa88a06b30dc03191ff08a6b1fb1afac836f00ad60c97c5140cffc7cc6f8fd81987b81405453ff0389690fd41c8084b830f703fe837756b597f8358d28b4e837719ed2ebad030d15)
(k 8 12 0x1a863671fd07ed3f40a806b5d3be6503ee1a0ee9e15e70fd5061a9fa2b4377c0a868be3f6128c9ee0ec3f263191f777038906783091788be9e17e3c5942e8fb8fc07d53cde3ee6765690018320c0b754f306122a5e6498ca023ee0547b5a0132b3869260025e7266258bc3d00b5bb95693568963d7728c7e661dd2c93b124cce3c75cab05e720733054a33900466875a698be409bc29fa3346ef32096b65fe25f5869eb379ff8331ef587ade3f20092c933363731117))
(br 117
(br 102
(k 7 12 0x8854110a8150547dc3fe9fab2e05434a32d4b60fcd182ff31ad87e77dcc440465278795f31e74c5f12f9838f066055f066149d96ac41dae8a95d199dc36f69a31808fb962008141b4d1461f74d3499a7d8881a0680a0d44b4ea83ee0d07fd120d697b0c29e5906512d20d8155a1f70d79153f)
(k 7 12 0x332f8763300a7fa07b814cc0c1f5198880abe9a7e17c348197cccfc0899e06663f6ca19819935bda4dc051988805335fb11dc1117e0e3cf408835061ea015bd060147eecfac1b10e2f31dd5e3e6d2568d6363583974780fd87b9af1c765f050300d79833487903893f15))
(br 145
(k 7 11 0x321ee151fb4f0b8110d4780a3f6ca03454ca25897d2034d4553c088140445418d289114377c691fb31c056b13f43e60d453515031d0d4611863c969e02272b4b58080661c545de502b49a825415a5e425575a794ce960603f2cf1e0ce172f6305c7e40411339565d174b0d0b)
(br 149
(k 7 10 0x17011150d868770d88808a5bb86c08a799e2b5a1b121265394c60143d45f1cf08fdf3f723dcc464407a9684454ad022ee3320cce5188d68486e088ac780268dbf5a220d5becf8e0ade56822363b9a836b1244661b0fd5475a22134cc36be121ad9c830b80d52a7fb387b8672fb13f60f9446af85a45c7158f4f59)
(br 153
(k 7 11 0x8b8487721c6c6b05088360503151d0ce4b87dcce3f6d2178023ee0bdb402ce2e1dc3fc35828fa8048f0fdc9888581ba7e8220712068b81b0f90180d0fd8881b2f906cfd4790d030f718c350f908bd2770d8fd877630320dd241bb86c34547408bb845e93b926660a8d8fd85d330cd264f31b032acba24c3dc97158f03f726ee498d868935d610b4f)
(k 7 12 0xde7e25f94870fbb107f260323c6b379fb387b8be3f0fc6c8f0a56b1f58712f624baf8c9a8aac8ce24c543f72e02a3e231b5b3c780dc2af2dfe6f4d19db41a4565c7fcfc179f887fd266a1607d8765f4d02083ea9a32be6a2a21c4d1935b10c603ad73c49ce268fb85fe72907fc1a1f71b1709)))))))
(br 162
(br 102
(br 91
(k 8 13 0x330340703010c6b468898363e3d0363e0200e043e7e14eef0e1df4c76fa9600e02661f52ddcc6d4004cc0fc8a828980b02028362a0da58f80a009998832c090e961a3d23c874b1f0341f94331730c621dde9c0293c46f1077d43e980e008f6b77c4c258d896ee3e5681cad4331996711c6212ddcf4030944c8fce10e7d0d4b23e38471b0368e1986c4e341883f226660e21d2c6247186db074389bb8080cc6c051cd10cc044c1db598836df50fa6062a179854396b3dada3)
(br 85
(k 8 11 0xb0fc7f56d48da31a347a6208051f07c6c6118a0da97987f9164471b6f703f058ab7bf0d1825ea8d906d4258d81ddf41004cf15a3d30310e07ab45f4873eede987e4b02da23f0fd0416d44c3ae5414a7d314ec614e12df7d1d6d64187d37305404f44df0b6f7050174ec63469c1f92cefe9818363447cd5ec218804cc873ea58591f30cc371aaf1502d358f87aac4198992c2c13d105d567)
(k 7 10 0x8e1788fc69c78159c4c3b2389a278d8ce770201f091fc68d8a84f3389e4dd569d783e68c3824ed841503b671f07ececb02471be3f209dbd6ce260bce3b40c4f152ac61875f1a60c8ff978898308ff589e25e20763efa874b6763)))
(br 84
(br 101
(k 8 10 0x591be3e2071b065dc6987a832873b354fd84110341f9110ec36dfe0047a223fa0699e3ff210f446443d308771a008f6b61f7cbc45904bd5050d3a4c2c60284d4be92040d02a58d888c21377c73ed370a70177137a44d616b23c0276a58d90858630f7941eb58ddddcc25908d80ca1cd496c6216123c7d2fde681a10b181fb15590b184fc140ffc87bc36b0843b0b590e6829ed413b03)
(br 105
(k 8 13 0x947b1e34504177c10f68420c23eb0eb27e29e1da060a5929c6f1d37690b28ed27883e20cc0c24771da58160a1e62e8141df43f1788c21601a1e64f129cd414a4ed43190840337a83ec145384daf1eb7883843dd043b69aeead00cfc584770f6601d0ceed302a4d1ed683fa034659801070011936c010f337ec382bb86c2e9c330d91f2a0fecc3fd5b50360fc9a82859f8819e34687c401330046c3d0047a7ee008f7563c15269b4023daddf11)
(k 7 11 0x66021a036dfe1fb05811a24d054784dbb4b12c6602421be1a060b0374b06c042c43d3843e1004ffc009ffa78ef8fc40c8624068460462218ee3f62cc2c613b81d38036110cdcfc40b076d602a081f690b28760660612018285e21981c79e84fb513cbc44d1ba1c3312c79a26b07d534142c049281d92c7f2887911e99a4161d106616d105032159)))
(br 96
(k 7 13 0x1d97984216043be820c69c212c9f8a8dbe6e16634220515031345e6151460fcefa3888314f75181b11082150559df03190843bc38dc0c410d8221d81c3f280ddf0a89e152f301f9df471102259218377c0c67840cc0484068198e780a8b2634f73f5518c6110cc330ad686ef8184862005ce3287475f)
(br 88
(k 8 13 0x11c1a9091cec1ebe865dc810124247590e8d804818328eb22d433028fa88858a9020650eb28ebe0040083a346eac07d9acba5aa84141ca1ad1b71a72d69d80a092288a17890c108ec0b469efb65fa40dabbc380a2e827bb7d8182a283b308160a7f021998427bb18283b6b2e8334f70503097d02a250ef5ec23b87006588fa8fd8d4142102842111b1dc86660d414db773b010f4c23318431a7b998582192b083b4f73303091913)
(br 80
(br 91
(k 8 11 0x33190060180998421f1b0721c27e808cbb82d4044c1080858387a43b7eb9c210644c05dc2685d6d180dbe8647c4033010f3c37d0c47f04c2a1e6023257b6cfe5ab7ec3bb8160042c365f730e84b0abb8cc67d7d8d8183d38817d002760f6ec41013319002360246c008dedbe8f880fa6d5a3c156383202666d8031500be84a2e40c54024d191b073940f18f055ca61a280503097d4380f89d928cc7a1519addf)
(k 7 10 0x3b47d4845f27ac80cd684c8139cec42d31b2f100b051301868f84781f68765900d8c0190cc51e27b877da1242260296407635f6504c1b198df0d051d98c33229043642061991e0a315f1d))
(k 6 10 0x51d818373f14f0642e466b40e6e5e24381f53304c6d5a03633033f106e9d7d4823203c5435a073711))))))
(br 99
(br 147
(k 6 9 0x630044a1502b488a0b01494d40c089992411251da82039b82892248fd849072500e828f053f5033028fd92d989834f38289739044ab0f9910d41f56905006d22d634324135153b31)
(br 102
(k 7 11 0x19869883598ed41bd30d4b055894142f010ddf07693c6d4bc352d240c09e030d0fdaa582f9835a988886903278221f87e3fed23e310924fd69c181fd331926d4b51112449b507fbbe83d3030d15)
(k 8 12 0x26320e49622099d86e5c013d6191b507a58c199cd8d2c25f7c0cb7bbc98cfd4002f20e004d47e326766261da7ea06421a4d40d00a6a02a5818060d011a5665eaf2054d4c79e00da40d0101a2fb150044c31b4819a8ca48585a888680bc53f56aee226200c35245a88825d30360a9fa06420636a220c6d454b506419774f7124b5057913b302208a194fd033b3109606150791ff0305496995)))
(br 85
(br 102
(br 91
(br 187
(k 8 13 0xfb8cfa63e97c83e0f9fe82ed4248cca4332534cf429c7deac8f971de1c29c7deacda5e960f44c961fea483f22d80cbccc0784492c4030fc80998ab291dc056297aa3ac064f4b1d7630212559c200c68968b1e1ac029600c685eb62ee16ad32f01194022936c9999892e3fd0931a749241eac1fea48084a0115ad6053d0023d072900472b59ec6c79c60706e346d01c0504012f33df)
(br 77
(k 7 11 0x6b913d0a92c14204967fe3fb50967e5f208b227a8100429d3c6d43ee3e2a4be11b12c0029e36a7ffbe5592c0756a345e0222c7f0a482a250ba7e5202a9e36a0a97c9bea30fbf08c8b52e97c8818daa7887dc0d8a89463be820c69e36ad3176c65f261a84df5187dc644b2fe10133)
(k 7 11 0x6f1b51c23f23eea3063a618a7ec180dd5948408cbbd880756a35240420b28f401c143c4a31fd48b5652f013305ebaab2483dab1f82496361892ddc252d43eeca17b68f4cf5d3ec408292c6882a491e7734414470fca46c540c60d04cc05248c75b04cfc6207e59ca9414f53301d5)))
(br 77
(br 145
(k 5 8 0x166890c250b0131c05d398fbece2182d8e5f22288a258d0a6b40fbeea0f0c798e0b4b)
(k 8 12 0x546612c1ff3ab4591fc68a8d96a2f91a2151b3442b2e5daf6100b935687b8160205f35e7e2a67aa04a5d4baf98ba2507de5f85841784802153f1c25e86054be4410a8965fc253b38599b18148083dc4b46bbb9881010ee127a11f3c09d115258d84bc768b081edd826028667a6178af3f3542da22a02416961786454158d03e961781c551a0a82ccebcdbdc11c5447013f04f444b2bc546616be225825a1610d67e3bf842c61d1152f504be10cc967fe1f90b638c70ff08a321c5ef3c20d97cb7b83e13d53f2905))
(br 84
(k 8 12 0x7ad180b059f511fc29207cb34fa63b9d31e02dac1ea18b291e7a03d43f23ee0fc83d68dbdc14008ce9d8c47f083d8f00efa481f0c412b6de207cb7c23104d386600802469ec7ddefe9b99da096ba1612dccb44907c16c228dd6630b156ba7162c212c2c543d4612b6543582d84492586266e65e0cc3dc8d158f6d12c922ea5d87443187e56c632584b43490b20492309020b0e771f01d5)
(br 105
(k 7 11 0x37c1f8294ec6174051e93c23442f334784042f334785cd6f4c0f5a2e63541492023f20aac402b99eb4468a4a340436c0414d1491f91dd5b2bc21e81f901b112c73010f568e9d181b1045e92b60587d495b4b2c5a2005242f7c0cd2ca77698c331f9010b00293a3aa318c233d53fb5)
(br 70
(k 7 12 0x2444a150d98e663b862668f730965a258580ba707ab58f5a21f8735fd0cd3ed05941fbc87e1f9799463ea1f82c7e40db44543d5ec538fa865931f907ab9b7b8286b16f48cc3d32806ecf27363002b6590978ecf1f13ed945903d47c54590f8d8308f85e029f683a605865416f8092c05bf8ca73418f49)
(k 7 12 0x9cf014b3a2318b51fd53f12b460fc9fe6fa9f0f56d4f2165a8d120dbdc14c641e9925ec0047ed507aa2bd84d111cfc1492f234e0cb5699a6d583e901fd5b513f60c68c1e9b081f0149411a26f70569867ef8fa48d1eb3ad4e4092c047c834fd51b2f3))))))
(br 107
(br 84
(k 8 13 0xf50fc8283f2423f975247dc0dcffe5c24814dc7e5e421dbdc144bd50023e4219e6fc23ff0fca4d3821248fb9e4056a922332124d38c86f10bf847dc033fcf6a08ed07e9cd40fc89866423183e3f292023847dc1506d2f213307cc6d561a7971244f107e47dddad51f08a5da89724b481b150541f90105122da01210023f225491f0cc012f0047e41519ea82fe112e9649199ff8da24808fcb988ef80510928540525cfe0881405372ed08da58d66f713c5667363007c21fb2100537096369302aea5e848baac205e055d4b4995)
(k 7 12 0x48044426326606623bf725a8011f0cc477cbc0be53f419eada889e40429e23e0613015258d8cc0c337311df03092cbc40cf3c22789bc412c0c44c233e1b51f79714e061f707dcf20fb8a70524bc8c92f6a07dd6a790524ca89d983fe0ff8c63efc27087fdbe960fb8447ec3199854939e248191ff2498c547f3869cc6491f7096dee6319e95e149037969))
(br 117
(k 6 9 0x5886f97ad808089faf08b11f7088fdb28662d12866370cc46c402d883d47e1f818330d81888aac8df03d5cc443fb86605793fb313)
(br 152
(k 7 11 0xfc00a8a7a2a06b2006c2155901fd4b09250c1f70307ec7f6a27660074e4221a8c061250d3c70d1b7c444c151e8d19722ac58564002e7da79b5002d0d7df68186e63b08971f11046e0e364881517b6804a6b51fbe3ece3b4179a4efb389211e169)
(k 7 11 0x12c6c81051f711a3605df19e3e11211c22237c459d662607d594b21f2c44c2f31c23ee39b3b2897d1588423ee3293d9d6450b3800eab3e38fc7c4f21ac47e276a0fb83fb31331c7e355c29fa2b234f1c0f518f1d9c7c0fbb7f74a7092ff2569053c77cbc006ed5a1307120bcdaa6397690361)))))
(br 155
(br 157
(k 8 13 0x15d547278b8d569178a04de4f0b2048eca07e2f15f10fa80bd6370157c352cc7ec7e2a8e4b824c5f465c97a90faea86e153b4f590048fcec0a2fce25ccba61965c12762bc3d4ca0ab22e85f6059bddf42f12fead45a82975f74c1c03f6b05a9979525c3d2e47d4e7a70507e05a90fd1cec66cc4c4f1789944f328be24f0fa97884f59936709ece650648307893706a4b87d814bc42f10ca0f51fbb5b31321)
(br 109
(k 6 10 0x40da8644ddc3bb28cab2449b8190512f6a1a906a7b5197711032ee328d6cc4d1c651dc028faacb3877891dd9cdc12c05dc442cad1b80965eb6a225a89d980908626024a4b677795)
(br 117
(k 7 10 0x131dba42682ba4011a4fc6a6606aeee614e32ee0c9ad98980fc7dda4a43843f13fb50068ddeac5c44178a0c220dc1c320c9dc39a85f20c1cccfc08a69668315054ec328be1508c18c99cb8268887a907d6134440ca68997cfc2fd986f2d47d444be133f650559)
(k 7 10 0x763d4f022ca03f6226617020bc5123e90c3f6902f5eb7300bb8b889882e590e419050320a160f4b507e68cc5cc5c310960193390335633c982ca88802afac897008c8b5b307e59c27e8fc9a8583fb51cc32ce00d18b889984a56832ee21d9ca84a02ac8055921831737711173b13))))
(br 169
(br 102
(br 91
(k 8 11 0x2612ca3791c2c39dd8c72600e77996301310645e5a87f85f2b53f111e8e31930961692258ee70b7da4c4693ba3808189e0119c2c096520426806d51cfc5905f4e37fef805f08fb8feb4818fa81e84b28012e8c601072ff1cc02ee31946ba8662014770112a3886622ec084a3d5903d312c9e1c2064b021b4941f9011e8991e3f05e3630d7c5dc051c3697a4c559b64dcc56a18ced2820bd0c4b7701315b)
(k 6 11 0x29c96920616338864903650ba3ee5b4f0431f818c42429c0da4539240d9c2c0365062825f4f09b1820e3c0c153f470769e3f1359))
(br 107
(br 50
(k 7 12 0x213382f218903f2ce0772547109fa859095dc859dcc3be18b27719004ba0e25cba3ee09465dc228bc042a0092d741cfd40c190ee1283898859e64441e41c324a4b0223f607ed9dbec604b1f862e838630119038133c0645564c631844940d1da401174bc0092d7404c7f40412fa0e1dc04084c602ba6a18c6325130919b3)
(k 7 12 0x3b4859d94df1ddbe3980c7dcfd4408fd8263f23b964859c442e9b4bc2ac141a92cbed740cca088083812818ba774d3504a261210cee260233660225e0658c5412b182c08031f718c22051fb002339e8ed20420210c84df6303890038109b18ce42ca03eeba0fbb7c940c6fb9905b4632187f618f7cbc1c47098d85e0fc9084ddc04444b07ec011282f01630381695b))
(k 7 13 0x7e261fac8136303ec85942c8842632e9a18267e062c85b4f1948f3d0fc435b011104a32025071f519abb3135f0089faf096603088fdb2821f0b281e8044a3eae6221947e0e218fc65a719b31305f04b8c87bd387d444944b86444be2a060fd5663f6ca0a904151f53f5947)))
(br 71
(k 8 12 0x2190b287c1311076491f690494f07a316711135f0923e0be0a0f9dc080293ce0ced23e005dc4c006ac014b773111170028fa5a0444004452c842c0771f78932c084c840052436129d89af806d2406251c63006cc214b9283702025078f10c6a02ceb319dba01e7b4a48587a393b8130260222ee0a0051c1e80888d82510234c988d598f48ee00a186921a083e0302558722218d9cca1127b4989d8d204ace834334c7813430149178d)
(k 7 13 0x7e035910e0a37d7203c39fc140c7c06f11fb99a907ec859cb302fb99a910b39040d945989af83b90e6449308159a254081b2877051dd74771dd745905031f41809826b206ce409646baa574ee276b672a18424ee83328518fc80a7a263786f4b773139c7c1f2481be181031117)))))))))
(br 162
(br 102
(br 160
(br 84
(k 8 11 0x628621c7f9c16e991b2a1a20b2c0d0799ac810187146034053c46b02f6ebbfb984b951fd020c5fccc06bfa59684b1f35d863fe076051fa77f250662617efe0b0203aa03e76a9c35fd2c257481f06b592afe4397efe020b02488cc962c82988e84b95076660218c2c4b1fd84661ee439ba19cfbfbb81a1d051d92818861fd0ec23302818057f17e837b5e5be80b4bf6edac2f53fd0bf4112f50587733d)
(br 180
(k 8 13 0x3afb6f87a06808fe9ce3d07a2231cfd381eb5888debe7398c776f9f0668101030446f9f1dc4a0d8081ede98d36c838fc5e437af81a63130180618c057c31e989ed9ae01ee8ed07b5d40352c625a09e9c13650c2068446c7e4c7d31d819281b9106c4e148899866620ec7f40d32e989809ce39c1ba6261103c224e7b7a13e961e310234e1d83dc1d89828192822810ec2b331fc3e20474f6c144c047305908b5e98997c119f3da3)
(br 216
(k 8 14 0xf68c94020f68cb428cbc4f43dc6def813011ed181ed19684f9ed192e5c684b6b0ecca0352dacb41c85273835ac16041c879998082ddb4f8bb331caf8119116848acca82b59e9587a0fb011392f49c041406a583b81011b014270be0a332b0cc1a2729bf014733d6b05e31ee1d82627050fe63e22881476ffaf3ae730e9c81a9f18c1a26965a1da34e607fc061ee361386da61386cec1495fc0ed6c30f1b58020305ed00f53f27886ca7e20ed1d0234c4cccc29e23284a3b03edbd1846119afa80b1a0ccc2053f09466614fed1ff41)
(br 228
(k 7 11 0x10d61297ab99ed1820496d7965a1ae444fe5998b4f44f5039a71f10677a0e1e607a079983879867b74602560bd57cd3e0057c1fd01e73e3a6277a008bea088385a052f53d0053e13ee67a23c3470e0110f53280f84189da54be4651840f4d3c431008578147f4340c01456c63facbda0ce340e9f83330ad8be4616b4fed1ff41)
(k 7 12 0x22894057f0b4008f5ed14910280a7ad6560b5ac4f968972c25488176c2d0b414bd61c229e8045a2517f0c6b9680885a1a965ea3606f0c0dbbeba281bd7097b77e2597a82bf83d6b0b52c25902023d7fd72b17c3b30cfc3f082046c25969dcbf050c43ef5c0fb2292a0bb77a2046c014a888c6115dc467e8dfc1d90233011ebf90400604147a0da58cc01a3db2b2f9)))))
(br 188
(br 166
(k 8 14 0x269e837ac9e83e63014352d9c670b4615b078f633eb8e53db93f82e98fe02969d832d10fe76569a3082fdd3269e84d111da5b58c20114f167df0068ca3d307a22962f434b511d10e7a7278da8a7b5d309ea0346560bb626394f47212cc431253b39c3d6325b45867ca3044d1679912c13d4452c574e14cae8f0c050152c00c444f346abcdd050ddf4ce880da709a6346af06f9a307052bdb1a25a168568fe8a7d1dbb5af0f14d5e7fa578af4d2f72bcac73834069e603ed4dd67afd105b915)
(br 178
(k 6 10 0x2ce623d0e47aaf09a72008f434bdc278441b46562a04c946218dd86731593b07ace7900ad7461ca05a16b1720a513d2900fb02e99342a73cf9e879851b5d161)
(k 8 13 0x2d393105a7205812584d810e49a6209bb756d1158d204961a20a6bd303f02314d112057c169f5ac9103fbad30503034d30fd100c621f0b43d34541c31258624b072624b4f15f50ad020cf768662a2218633e5f12c29316734405471a287023141ed1041d390c56634ec68a081f6bea20876d904c1a0f84f9c14a49f4b09fce0dd1ed19c0289a7c7d45dbb5100b220fb1345d0f707d86b12ac74ce74d05e2f203399e828997c0f8d7ce5203414a3a22a12d8c4bd99f0761)))
(br 192
(br 84
(br 58
(k 7 11 0x7b61025130f9d8082603454d161d50f54c09b0a04ecc61219475f398c76040779c6c7c688c67e3b03034c7aa260a07d574033d034ca06bbc3beb198ec087607fd8754eb730cc0c4d444f098744e09584051d8f84ae91d8cc0c251d630372acf0d4b)
(br 34
(k 7 11 0x189e035907bbe0f8c69ceb0e8621fd5b50c55a01a3110ffcd55196c07c2056b6e46f81803463f209402051b62296ef2a1a09c1b014b12d3c0f52c4415518107a0306ab40d01df13096663b083ca15ad3143015ad03034040375da8c21286282dea188550c619f2f9074163ff02263d6308c20e07f6c257f774ba763)
(k 8 13 0x3143027a1bfcf0da8a23fe0866373062866399e103a3fea27e20771ff2189bac311d4c8883e1ea644f9c1bbe0023ddf0d05f2c66f86819c2590c444568077c4be10dd505f222ff34604c44b200c341d116f702622631b60a40f082a33d50d01022de055d7ce631f034b27587fc44c62607dd7ce0d3183a73118109030b7b8383eeec603e363e207c6c1c3d1fc7ddc440d8f881f967b7b8387f6f7770d4b1aa7f9015bdc3403a5bad8c270cd2c27291131a7)))
(br 74
(br 91
(k 7 10 0x940202a12098089a2500a58d8f88128ff848c426ed82810c976ccc063440a687a26e4825db013303f031509e03c700f252c36ccd1c2602360e0c4947a00c24622a36ccc06ec8a80d682a0a8942b3d0905425134576c3d09534bd414151e87fc19e1d69881e310bd4f4031eb847fc2500c2f5733dc74b1fc4fd3857d43301b7be189a15258564b33db0177)
(k 8 14 0x12d020cc9a8e810021a960613d1c0f184011b02a3f38c2c611c2462b207aa69e0c58db21e3bab48d56b585a7ad1014a6021a5fe02807b7b82ac95a37bc687e0b050d05690c341fc22f94f101461cd19b7bb1859cd1980d0947d903150961a06c684a733089fa25b7b99b1861198483602198be64fd774bd90ea2f11dabe64fd3f5931d623fe7354688fa9e77c0fcefbb479d95f307e53ed6a344023f29fa1a0a0da34ee1844a123100afa9d8987619896c3b2238c44f07998624b61639f))
(br 66
(k 8 13 0x86a589a26a38cc0d4b030050d67f487e0d5cb08d94f739a2010d1b0a29e4ab3c34bfc2ec521a6ca1886b26612ab58403f9c1a0a51077646c0c543f0579c288a92cd10082868feaf1e8fe3ddd0c63e29ac22198c0b0fca26c808fc86999ce430fceadee12c625a015f53b1304f43630964718a19d815e71b39c57be81ef5a17892b1b0cf86200d2c05310d09aa63b13414fc5787831b12f11ff27)
(br 68
(k 7 12 0x1479c28f384e6b8746cd70671a19f1878a09f9f883a39cc73e132f11bc1b07c62efaa188e88ef81dd2d8dce1e028cc00413ce40818d8f8866198546e34330a8e4b200c249c00c245402375a0bd5fc1598866024a803254d050df6061d4bdb06602510acc40300dbec3a9786ee234e07c261058466d90300c3e3a7e164c612514fed)
(br 72
(k 8 15 0x18b7c0f93f9c260d802314111139f88c602a1e1351e700c51130d1dc330d9dd2c62511446207f541f1d06c25afd83ddc0dfe76c312f5110330198888034b10cee621a4f4e00f97f8693dec3a2a069fe4635f3031867c7382866a2260941b0d4b00ce7130500d3e13512f50e713054113f6830ba5353ec600c26b20993e06c67e0c56430cfb1a784d13078963e1d8ccc44b18a7806c669a1e2a3d40827331d9883b270940e36134bd5dd2c0c440a92cbd44e00c54660da58884c3306d2cad0528dc80136d2c444b1b950d4f1)
(k 7 10 0x18d1c3e21899f8b2116f09f622130d0b2430be444330fc86a788180680b447bce0ee3307c6c473c1d630362a1111e7f9e9c154a840eba09d83be71858e7c0d318983625e68368e33066c65113edce0bb6095840a0579c6cbd4051840133e34103ed75))))))
(br 180
(br 181
(br 224
(k 8 14 0x15cd344773d0f73f9c6ad2907c431928f402dea5694ee802af09eadd1f10f7196bfe12a7ac683e2fe38d1aad0d09c3622523f2036eaa73c86881868468c7c44fbd383103a38d0771f16b07c44b9a0d69eb4e00d1c68911f17f0911f17fbf55f1163d63101a2a1ea7f04f44256539c6f593458e1a113d027ce09888a38d3f8680b7a91a2f92cf451253351a2a5e82ba377010f1720f30d28b8d5a8d29d31844e09caeb417c95847c4cb774d)
(br 112
(k 7 12 0x7e031107f5a61a2680e3fa0a87b721fb9c1ea9bc201e9878b9578f180e1e61623d14dcf083fa6f1768029e21e607987b961dbfd78eb8ad4f507c55a1e61e2074340074fa60f881d357c42e53c4b9a70729110cb1f6ed1d8cbe30f881d34fc0701ebc2078fb01e7c639da7c23e25c83cc1e9c699aa114d074f10f6f9b5001d70f302fde1b901c32b78f681f1a1a70f3bfb67)
(br 84
(k 6 10 0x32c29b91720f31f101e69ab903cd72520e5fa0ec3cc4d2b5bd45373420d7ed5f0de58d31debbfd7882a0a6e596002be6bed7fd771a34b9488fe1ecbf5341519dcaf88b90d29079fb)
(k 8 11 0x2f9bd01de41f103817c97e8387c5368c7f35c0d8468c7c41b0a83879e98152f83997c628c1c26152fdc81be9c1f4cf22e41e8dbe4076f81b0a83bc83fb7c83d1878b7b809d19f8f2de07818766b003c68d0041d7c01d35721e2ac658b44d6204046c05eed67b14838798058fc3a520f722a1a0070f1a71f881501dc8ec9a9e36a3b9720ea7bd2b465b7c8331ee38fe025fa054bdc4d331edc8330a8f4021a0a8047a4d2ff0f307a3111fd))))
(br 118
(k 7 13 0x3e3bed303ccff7a39c0ddf00fb5d4070f8bcb7b80042a0f4e1e60c42619985a22b7a011bd0f069560776e7a7b900d27a78da9e5b57d42591a2aee1dc04cc234579c12c2a861e07c52d02698986808d8fe36ddb08198444c0a868ee150fa7b53cd6ed80d2f901a3bbe03ce84010798360ad6b6e1877bb56dc9fd3c46174b8c18f4bf8335d0704a36611f1ed67)
(br 153
(k 7 13 0x9f0f4022266128b40236009da78afa802d8e1f6d00868d89fb4139d8cc2761e303e0fa680c9c09ebc958430cf9d81a0681ad608818a83fe9868a303112504408e781e7a61a02363e203c9c0b79576c6119f3082d2693992c3268af480d2d023862a3f808d83814c3dcf435958a8db1f14db901b6200c44a62a0453203c468f8406e6ef8a60e038614c73113dcb77)
(br 125
(k 7 13 0xe60af4872732e80f30f7398e65f4d1f1612b4cc399eba42f43c04cc443283fa407998686713f4986eead591cc33c3c549bd205e29b9ac233630e67a2049fa4568799888f99b60af484e1462202270f338d01f56868a97c6156b3866ad110ca1a110cc3c110f5d2330fbd3ad9c9d4c0889ce46b7713472592b40222272b3b)
(br 111
(k 7 12 0xd8022f928f4cc3fe98c73ec21ca39130f928fec276269144a1342a8e2509cd1250ab085f13b09eb7a8c2308671b25811343b2500c551c613d430ec129fc3b4de731b0cf8f8841ed0c20a99f686661e1e30f881561075d05606c3e43c4ec068d87c54110681a2681f48ee040abb83ce78a8d88d15e9244774d3b4719c53773d6b)
(k 7 12 0xc666023c6669a0ba1f15f94d3b4703e209d4db20f8b1f1a68ed842689a1e5d33308d90f0221e5d0368853cf6b0c3b20fa9a68a8382a7727d220451c111f08ebf1f136c1e6d61a2b44477d09ee343c54d935436046c07c5351c470fc09d806318444c6308a38131f300e560a94f1a34345f8880eee4f8479415f1a340f307150f3301))))))
(br 164
(k 7 13 0x14822684e0a0e0b2629a26814563401a975e1380444016d44c57b1cf89fb4ac4127c8227ed7f0b227db31c0227d78d0573e5f0565f2014aed4fe407bb4220d1fd0340111a32fd1353e5f002be28cf80125006fcbea26561e20233e0896a26da2c834224a57b62707330a2004947c5fc5102934004cc0a250f17f070661512944020a82b7c8a20104c0d08c08280a01a32fd8d1b)
(br 152
(k 8 14 0x2502c680afe02a62b386234248d0107e0a072fea1110147001028f895808834243c6b433848040d0155e061d01f3f2783f9c6d0d7b0f108e0fe71ac6b030e888368634541f10ee010f0f80f71f13b86bfa58d82b0104e522b0909e078c88224f03c40d34247384794a12b011fc5a208e7657fd739c2688ea89a2903a1054711c3e2089c2400b18bfce1103fe7e4e0b023b8ee06c7c43c4ad2cad044ac4104e148882bfeb82f4b22227057f0f10b24693828b2272ba1313b)
(k 7 11 0x7a1d92bb84a0ee77020236410942d6b0a922018c53407968a5a22bd2095acec660a8662387c541ac579c3e4a1203c55446e341b3b4141b070a3071b00e3fa0aba19866053689402ed8a8dc680946c469c04451136d0fb0a2dbca05b500bb7475a0146c050ccc2051ffad41a1)))))))
(br 110
(br 166
(br 168
(br 84
(k 8 13 0x19a5abf60052fd4d4f1cb0945c8296a3dc144bed345183e5f6dee0227a5f71ee0bb6014b41099a689a18cb23588944bec14f57ecfdc014052db93f903dc1ea78e582a73027a70f0f7b92fd0b4d145194060f03cf4611ed68223e1efb60e00af61e6029de1ee10f749417aeea6ed80a25079b2cbf4151980f9677534608443dc14f57ec643304bdddb17a8114b2fd250a25fa2d02296514d3d7f01c59094594d217b03dfecd1173be9a07d3f384d211681e2b760b4bec2da71f87)
(k 6 10 0x797cd18812e4bf41ccb47b8bf4bf632328bc78443d3da9a80909a7ee873fc08e83f89a28623d091104ce721c95056381144848735650f4630889f7b23ea1ff0bc79ce1270fbd))
(br 192
(br 84
(br 50
(k 7 10 0x164a610630bdb05130362a3338c112fc841d341b01c54157ec2c829ce6381004848109a6a42ca1f0041622be22c98c0fa58881f4bb307a1e61e9357ec4d18c224b866a5ea00c164a0100c1117e85a689601950f)
(k 8 12 0x221f0611eb586f0cfc40fd4944b198d8542ccb270fd40c1b0aa181e80444842c80601211d10ecc1ff008f4444c0897a8fefa7881990ac8be6089f8899c210e54fc43e8c15066b2635981627112cc1f1e88ef8287a0a86cfc4b31ff18c7c241ff094f40ffed83fe1e62aa20781ff0fb3186db7d0bd42a0a137bdba4ac60ff87ca63f87fc2c4d6d9388a5966078850c156312c6630cfd47c630ff898fe330f11012fb))
(k 7 12 0x6a0bc41e23461e87ea9617883c6c1d078a89cbe40f0741e2a51a9c4c4f6a0f4454600a5e20a8eac8270f636c8358a9ba2b4d5fb12f0d0e0965e21d0784c3cc198de180889fa81edb01e2bae87b32fb))
(br 188
(k 7 10 0xdb2fd185f46110914184bec7cdb61e308ec374bc4ecc3b7036a1fc945a6b0764a1dac5876d9c4c08838bf41307be8222bef43f841d0af2fb0705a9a0155e5f7a3720b25f60657a689e617dd7e8ed87da9a20f93402d11acd1050141f5e060e2bc2c0283ebc0c279abc3c0f05d1b96715)
(k 7 11 0x168af1988a682101128d8251b7f0f40497d83b81bd130268107808d9583d099fb97a1312c6c268b4f44d22a59023dad67c39501fa97da8c09003e1270fbd15b9066023d8a80f1f301e662a6b4d0d69a3d8a8156f92db90707a4d6704c4f7a268f68f2c5e9e9a607da898334083c046c2d009340f7db0d8533d6b67c37d))))
(br 178
(br 84
(k 7 11 0x6f941ee308fdc3d0f4b41c3d168330f7029fbafd87a008f4142b426e134543d03d7953cfd8adc8b16d828522b420046c016b06c3df0df4610045a079b0f74cc199683bc3250621d89a1808f7942086b4eca011e8280f33074b3ba08b581e11169e8a60883d0c045464029d8544d358216b7b6187)
(k 7 11 0x1e9788882c8187a789fa8222f135042220fa30327ea00581a13700a8e9bc469c64d42f107d197c84384f3f119133501e0ca1c4ece9c130843e8ed40544e3a0cc2a36270f7d026863f103c9c6406626151d1900f70f38f7078817ae697893d7ecdcd400be8642a054642f10f137d979))
(br 202
(br 157
(k 8 14 0x6b674d5d1b2be136d44c10eccb2650fee8ef8f717ea6b3928d1251ac5410bf8cd346c6400bce4abe03c3cc3db9157d09e26b443c5400a4b7afe135a62fbb55ed78984883edadec77aed78be6b7f0d72257aea6b3c38368f405ef2f1790131f5791e4bc4b565350812f1d9012c63573b28456d18c0a97dec8fab9c3ef47380a3ea1e18cbec7c228a81f533187b859079e82dc8356510e5ea6d1fdd6737)
(br 175
(k 8 12 0x364238e2797a060025eb38287c8e751031d8113c25af04bcea23caf566590500285848ab255fbd04e3f60514e4e4ace222600802663640a03020a2110b29cf2063200ee5f4008cca8a8018880867256f4449d2c3c11408060080c15b20499d4cdf03c0c0103c0cbdc4454d9016ce7f00cbdc452c7c26c88cc4f2cc67110b0b32fb3c97883cf7819b54ece3e9612c0a25f2805bd812f104a0a0ff2b386a83e6f42c955b0f0121)
(br 169
(k 7 12 0x19c450c2c0095aac2689417ed0f7417dafd95a2818c845037d151341305f6790f10f2b0b2de810024d111302526804becac3c64028981f5590050c3df57c0d30f014bef5d9d6604c440088611311f30fbd7d011044c61fdece02263ef21b381e113f52fb3c8c939b235042356c9685a25058f701eda5e8d594078a818f6ed8e329e41888d38630f0f446f465352737)
(k 7 11 0x6a6e0b42f5343eac9c1e4d47c1e6e96194ce329a9b81e055f0fc1e1f278119c16b38f86e02ff4d2de75f04dbdab270f31021cfaa26381031d06e6ab30da6e7d43b38f815e5f679035d16c38dc0b689560604f7b562d4d7d0f15))))
(br 226
(br 157
(k 7 12 0x1345f61e7e2014bc40a84e1f2633ff0f4f13f513caf19b29a89a578ec6b730cd35741a227a6c7be5b0c827e2058ca68815647d4178ac8ff8ca4e1d9b60a3e9e24ace3205f09a7897881213a789443cfd42fb284e510fbd15e32df18d8620a7ed865f7c23196576271ec7d3c4c351677d)
(k 8 13 0x1506ac150c4964efa04e0a2ba117c314300a26315912c624efa0f8c4274b062b2270acd4941b64a2d13591a89c1464ec1fbd5818dd8050c17d347a033f505404a6ddb3acbe80125f6227ea02a1e12310722a02ce59831bb054059d3c50c05f622134d1e89e2067ea09d980514d44f462216759074be1953dcf22604d3c5043d09a9e23ea2089e3d018a9f88151d3287643130167351933))
(br 118
(k 7 10 0x7d0897c2a09e42ce032f825e50b44a012b0fe012f10182899d8157d01e2a03ec0abbbd130d5662f12c82a69e88781fd69a78886d32fb65678761004bd7f204ff56006f47f677d0b40444c7fc94810113c1e0315191b)
(k 8 13 0x624b02a4b031b17a4e69acc016703333644baf611cb7a0187c4e01673b7d022153309601e50221603151b025168059f94ec644b0a803b33441f77a57b3b0812de8186a5e2004bc4011281b39dc388709e3609828c9a8870c97dd9809794298798a8d85a0f30b5fc00cec250414641943e6a0aac828314308564ec0ed75acd1151a27682c30ece033ab733f72086605a25092586603ca0080c546c6430ba4094242d4b008d8024b3b0947a0133e5677d12c2a5a9024b673b16b661283ec0fd16761875f53f1))))))
(br 118
(br 84
(br 66
(br 194
(k 7 11 0x6100f7132503dd2c6c642c9d84a011b30be8c2e9370e902cfdbe8645db0ba4dc1c408d8256187184013080112899df28161896f4815f46104a37cae9026760a33ae1683dc1f62fe80c86210342c3c3d590db250f70bd4032536c7f2d701051d8f)
(k 8 12 0x7be1c782fdef9fb8054777c3cc0cc3dc6119b997eb6839b82a16dc84d014041b06f7c543cc4d0adc83089f285407b8d81eec25fa0ec4b0a8d95ac39bb6da3e202c54de203dc068d8cc3914d68a8eef836e91878c1b308f88c20f70a456b5b70df402c56b43d4481a3a5903633568ee1ef80f06998f40ea981e162a0cc4c7a01a663a2bbe1e60f4ad332d06c0eefd68adc8c80a8f43cdbc41d205bd3a40bd7023a59164e516414ec3d6113df87))
(br 58
(br 99
(k 7 12 0xf73a76c19a28143cc00fa4bf574250041425004175c10f49dcddfc0b607a412c0d7416840a8799745d5c80f74b004142a1e612c2b9a0f7db1f1103d25c8132581ae82d0821e900415fdf401808024201e66603023a57477014b0d705021dd8f7777f2506c335d006661b3adbe03050f300c67722a320980381e90947598a04163c157787)
(k 7 11 0x168901f5210b65066610b44831590664de91f47f190f41f34d87772175d51aca6131842d120842d9418ac8728147c5ac3bb5c38eb6b1907c40e2fdbf8fe6da137217573066ba1de08c2151fc3266b21fc32661ddfcc12e876776b7d1de1c0fd4fc5fcba3242ea03dc308f8beb68b2198144c3b9fa8ee057ff217f1427d4399a32c2335d6503))
(br 42
(k 8 12 0x1643a0a2e9fb86100f29720a308c287c60b2ebaa030e943e33b8ee1be80861e2177010f318c87721c886593b164cc07bb9b080332f4ebae8c80313057a42bd95758407a1806b31e1d60adfa1e8798cb72ef0e0260881e86cb0f737a0ad6d0cc04d54d110b0650e18896847a008f4fddaa2180c019ff8c835b081c3d989862136a80d643b8143e40aa1818198a81801d687b90e10c0c65dc941900f0401112c8289803330a80359053105a4de93ada20301c6a020a344069a3e9b632870177211ddf)
(br 34
(k 8 11 0x43dc806058fa8212f1058067b760d837ae04d03af1e47bb8080de183a13d78f1ff7f0b20ffb187a1ff00a1c687787004643cc07a2130b2a1c3dc830dddc8c3c60d815db7d10cb26f1ada0c26f4230c38591b0cbdec2268b27633086e61981b0f18caea7b86d004cc841f46606431210c0c128d9dc6d008f5cc440303cc3db9190f41ebb87ac2070f66260bc4c4189788987a3303590861f2030860608806b20a260060a155931002064236815031f502a323fe0ca340425009021ee008290e1915ad0d1ddf)
(k 8 11 0x74be43a90c74fc5f43b9f8c381606c3d0c0861c6eee059a6271e7ee04e3c3f1870eebf62fd37730bc43fa12d025e25f23a82577433f11d7f059870cdc80f438d007d0c6b68189878c65741e8c8270f72e606c8777b93f710fa63add4eb2f1e702d8c0b351943fe36902cb760a80a18ea7b86205869420f5d61c842f1130069e805d4843d5909a2200978899fb82d129344c188f6e40b1344cfdc4410a183625fe402f587725019b94d39c04144c0b2111e0a6204c2a4b0b0d1ddf)))))
(br 96
(br 168
(k 7 10 0xd092f809aff681343c0d6473af89d3da809c68020f4e0f6ec3de700bfde83d770064376019f88131b010349e2108f41503dbaddf01e63200a1e6326dbe8c2258c7a5fc7c421086edce0980838008f42a1bbe00cf403150f3ad79)
(br 192
(k 7 12 0x2f500c7aad0845f1301dbdf0dfbe3783bcf909faba806844c474422cdcebe276a0f45dab47e41f14d15591dc5ea3bcf825333bc3e29a364210d8459eef58c3de03567baef331303a707390bacf97c37ef9ce33b513ed0612f19f0c2330f5f1843fdf5a89801a5f29e24fddbdf02615e715a336f70da70379)
(k 8 13 0x6f8770946c0d1b4e1846c1b2b79054038199873818982503211bab05d879d3bb41cdfd73b47c4042ea09a185d070f8819fad38ebda0433e5f2f11b4fe06f2dee019bf40da7d2c66612d4ea2a0ce9c0eec3b988362bcebea3b8330f12203593100c86ec1b1dcc47715e703f95909ca00c957c4c6c0869e35dc0404c2a1f6a1867c26018abc8128190819c7a8489efd6edbe87a0c4ec0d1f8ab5867c615f1e4ad1853c2475061a7092c81878a856bc97ed43d0bb76ad61014792b3b031387)))
(br 100
(k 8 12 0x27d2c32afc08bd4d0647fc4c7902c3d417d8c8ff8a8ea7b7227c031307b1e5ea09a047a04cc181ed0337bd0161ea79ba7c0ff92804333085898c20324ac233131ce4a011b1b81bcbf83e89a7b803c5e2c20e6e2b454c2faf2da08803791d00c3fe1980848f27a1788223c86f7a061217cfc251e4540c76040b2812f928a11f5612f14f70befa2f51f4bec079af99bde80d86e19330b0d1ca4a26804060a612f17913df)
(br 92
(br 99
(k 7 11 0x64090cee0d9df6c5f0ac388677190ee2a3b988c61101c09bd380107c837ce74a1c0a7c3ee98326a03e2fa1981ed034f701131408561ca776be82fa05ffb40181604350fa737bd036777d0d4641a87a58373500c22370200d64c4010657a2237212fb)
(k 8 13 0x1843e9353f4e1a97d8a878018dcd40650ef62a1e8cc871503b506606018aa7b87ac83f9bde800f0cfa041de7cbd371f52fb2f1002365a8c2774f7186f67c3c8421035ce3e84f90be842e7196f73f51ce0081bee9803a10e6220869a3f606326b4e738e72127834bccde0fe321ddfcdc840fb44f8322a1e0080ce70cceedf3e429ee0bec3c1e80444773ecf86087c4c177ed7f3721bd09))
(k 8 13 0x20069c652c6c0a4f6fb4e0669cbec1f55e8c2198c866fb4e9a2a1e160364a4382af807d39e45f6fa3c89e5f6322a3a17c03cbeca7dbb5770fe3d7929ef4018f77ceba7b5618717c0180a7b8027fbd0c616309dc0c03036610b0040f6ef40301e1603dbb5a71b43085b7b81fc7c4046c7f61db790cc635e8298430afef93cbd650ee9ee0157c1f7a065f6fa17d8060a83feaddb054bd7ae9c77308cc0010f3df7730f7806665f60d98400879bbd3a7b8150164ac3de0546c1561eb0c20d0b33791913)))))
(br 66
(br 178
(k 7 10 0x7878be802008798c809808cd980a3f70147eebf60570df41e84813330f70a61e6011503cc14642c9ec78136187670663d0a81a2101c30543c40a8f4240200d64030d053702a3d090288e130cc840464138789)
(br 214
(k 7 11 0x4d05370150900870c4acc852c6cb10a8f43ddd01f61054261a0983c3a4fde3f206dfcc2cd64bd4131ee9a0a3201e1f274b0540103ed62a0a075121a33d3f124296361651c9f043768184ba909dbe812815d40760bae4acefe09d2c0207bb2c677f2500a26273d7d8f)
(k 8 12 0x42b3190ee1c3a99df41d49c2a662585402363219d861cfc400afe0ed2c01330f4143cdd5f4198143cc079a58047f07982d981b004cc01050f3751908e9f09ba81f09b0b3c3f681ee5be8ed370c2261ef6b3c38028984e1b1f670d7272d0d815d406c0a3ece72815d7b5fe3c1d414dc130bfb7125604e5a960952d8409a5803dd8d0c4c0400d641b1227c85d424cc449d4f4671380d3313dd08961ef164cc7e4612ccceb2274d0519e3)))
(br 78
(br 160
(k 7 9 0x650f7330670785dcb08261981a214b0b04d94b401c864403c9c8422bf8fdc4ccc04098849e0b7f01ee53942c8410ee836162602088eced01ded7f1f1050325364609cdf4610270473110f71d4112705133d)
(k 8 12 0x903d2df4618701b1506c4e96057d1861cfc46c9583944c04cc10bab652c09ba99415f40519d861fb41b6edd72b1fb99807878828fdcdf8c09d2c1b909d8019101489094705f7280828980482898a8e504868e5250090a58dbe8f8813a384e4207b899984e5f04fb6f62f8db8909132b3641aed03c9c090267c4e5f2b01fb22a2f80f30f270504e9612c1d07a69390f487f25026d903151ca422fb944c046df41bbb62f52f828cf224f9aab3130fb618707))
(br 178
(k 6 10 0x980a89a9ec21789eac815d531814331788889b3b6400afd80d899ca420227c6f736e3d4451c1b158142a0612fa018f42109808c8c2138789)
(k 8 13 0xa998146413876700a848069609854046c643384804896ca5be80fb618707afa6c99e1e3d7d41127ee0a6e07a4d056102a1204d34141081189338289809b2449081167134b1b1912c1b909d8150f5112d915030846713011b7d04a3d7d8f1f103226108030cd1f3e43c2ea0c2061fb2438a7114b09ac2479eac86643b0866c6198890e0a26ce36ccc3610802028199811028991c4236fa02226045351c4b211b0161083d0c240210f745612c4a87de06660940c9ac23227c054d61878907)))))))
(br 74
(br 102
(br 178
(br 161
(br 85
(k 8 14 0x288133f058088e07ab5a0c0b010c21201d134401688990e0f13e87f92f9708c888020591dada235b444c23b5b443f0cefc04476c0580b447f401674f5d501231cf68986cf4a8581ead102da3721f90fa1ead1d32a6544c7d43817b809fb44a70ba91fd7914c164702c1b03dffcd34a8287ab58316b0a7865a3f831e8133f01f9e950b010b21319013532ba2f61673c131251cfc0be4acc43f47111674435b758cb2cf07ee18d950b03)
(k 7 11 0x47a78c21e0da644407b080b03364fc6334d0c3c0d9df4c4404096c80b632c906860088d38c99886e7088590884944590898f58c3a3620228e120444c8e0f0102413078440464078085ea0f107faa5863f243d019eb59089887e114720c093d4f53))
(br 105
(k 8 11 0x11e9e1e804441ef387a01110111b018d5b0733d8f01e3fe70880e48015f40519773b0bc5647387ac65e2c203949988fa19052f101745dc46c44d0fc220258934053d0c67e3b86c4405f4278ff641fa183d643f33b187a0a50c1f91b1d80888c9980623dccf5a23449562399e8fc8ee588f4cee45887a809029281b44128d814296102da292014bf88c95ed861b6c7e4646ccc07746109414385ac0ce13d8f0ff47a4687a9ae0db4d1b8646822322bdbe101950d)
(br 119
(k 6 8 0xd92883fd9327553c19888661e7a28a3c02e511e9e1ee9219876610b11119330901e3f6373849c93946ad38c998880a383b6901e2783cce3266c6588d719331131)
(k 8 11 0x1846159c90ff40b610d0fc050b33012c600082a48587a12d61a18acb39624880a0427a06c4c48f07f68e029212404e5158910d038f0e6fa1921c32a6ee7a0b2e71e02a3d2502135627e8e19853626326002b3b99ec783d533fd03ec408c465dec4bd4443307f2526f2992530f74f2ec1ee110cc9e088689f1eb22984400e46ec3424f4008780cc3dc198fcf2868085a48e70887a0fc808684c084d110187e4f0cc0c33110939c33248687a07e464db3fb331101471b))))
(br 170
(br 202
(br 167
(k 6 8 0x45052982a9f491929a7d02b4293876112c3e8ad499866a124d430e0cfbc089994c1a9fec9191b)
(k 8 13 0x14d2ddc238af485315588284fd78cb08222485434610a8780d27c451c2430b7844110f0547b0b0d4b184c69cd314c4be924985ac312f8c9825d3858946c61077a719339f7f09f1f5336484b1f8c4443f156bee9e2aa60227d0ca5a789639b0cf80a30bfa98ba8c73329b243d4078c2124b9f01ea2089f43296163783c22634e9a186c4610dd101ac9258d8157512c2a1ac9e912d2406ee684c766ba8163fc96102b522512f244b493303))
(br 166
(k 7 10 0x12587f85ea0111c24018895e1a96320bd466531cc6618a9bfd583e2fa0cc7cdaecb1d4c62c4c4962203d2c08a698a997a8cf08fa17eb5c0959cfe72c0aa997a8ca884b455886b3173308961b498554c531bf64cfe1f10187)
(br 214
(k 6 8 0x1420ec3605a1e10ec491bab092e658b0be8c94d12dacaf151cc02762392c5315008d9127d508a915192064d052f5192b264b1801dd0d676187)
(k 8 12 0x1c2361a0921a365ea06b380205259a23092a0a0187fcc496fe06c110519d080f088e31185fc3092e3d5c2060d80c38fb82846d1c0c8da48084fd1914c030d3af0a583a889d98b481300c026276006045306a58d8068d8584d3e92339f44fba8cb0a88a618424629e0987f409254c201d5670d11c1500868315302bd269b0804361c7dc308ce7c0a86d1c0d85a7d2f54064553e9fa3e89f61871fd3f0ccc5a41b0e626008d8fa0dd0b08680f1b13c1a2aa6088c33e13464022a1b3351a9))))
(br 186
(br 160
(br 149
(k 7 11 0x4c04a617d644f808363329af878e72caf89bd81b0f1148012fd450430f068097ccc592f86d4de4910163452034b2110521cfe368a01e22025f33030361e14c66beb29f114662cba807aaf9a880f53ee9af88bb6be10d13122d63798c1e0143c5d6ec5248c686b17a97ea2800be85f65f2e10f331173)
(k 8 12 0x124248cc0c2c6213e8a294b27d2408c883ec69089d98ca8198fff78bf737f0921e0d034a662d65a148cc0f01e0ef20c41a5f3ab0601af68a06948113133c3fa110d536b2443b2906cee8a33031506c4fed83fccc035ac2d3e92068c617021ce1129bd045d40f029bd1f90788998a93314805dbbb033029faf981e2dbe1dd3865403d30d1300f3363068398e634a72635d14a907fb5cec730f33113101))
(br 166
(k 7 12 0x8d01fe026624e443fa89ac3447aa37326e60cf6c040076ccc1eb58476b155307ab01a17a88a3418888031b87c32a0c311e127d44f4088c4a27a6d80c680088a5855141acf4441e8381fe0a010c48ef62aa60087a4d023b602260076c01c3151864a0880cf998c8130108105014507a361ad1c0fd1dac7af699155387)
(br 169
(k 6 11 0x7a34808a22880d482a018d00a2a098340a5d80a8fe868be15432a5b2ef11c307f87808387f22fd13403b60c402061e81a0227ae1e8494997cfe534021e8be9a012501901134b07ab)
(k 7 12 0x110186aec13d70501aa31a0989a0360c9ad67e09a583d580d134f81136eec7c5ae0a3901febea3e8fe81a5104f876e340ff04eac1c0423654541245fe228e234444c1e0f881c5fa492d03764097e93426dc6870edc6ca86808d852002073e920dc08ea0280a93018d13049691119275031d67c24530d23fb927e8e015438d63003760ff83e202722259164751169313b))))
(br 194
(br 160
(br 180
(k 5 6 0x9233168667a02c8a3325611240529228931a3301)
(br 84
(k 6 9 0x3d18ac81b950d08a31051686207d88a0a2602014ee260d1158497540d23494332c834140086a28181a06ad8620d03ec4a5e2094621f6c69fe6b066c61104d64950d0573)
(k 7 11 0xfb27c1f612c9998222c8443c0f707d9dd3c1ddcc44361a8a0144c3602819ec811e8b43306844e64a04c04e60b26068260d5b04c140884c1a0ae68a004be0a408d8963d234a65a3b9cc940cf5dcc020b262fa1c1bc30f47702ca8075c057345e16f907a3600828623d2d01a3b2d2046213052905a624b06cf54c2d126e64b1a17cb40f03f1c0236050c4022593330f1)))
(br 166
(k 7 10 0x944289e88a0386096236a25b384b45122058d184114b45d7e195091008d825e1936f90628a19929fc8962f500105451989833011b2fdab0968a0f54cc2018f30364b452fd24dbe61c06a587a0a1e814259e8da9849d5989840f91850ca60d00225736b88a5a280bf46c052cc700444c70713e161151253319)
(k 8 12 0x143e231c6c3128cfeb92b0824afc69d9763b114520a40a841282948d8760533184811b015147c41b12c366610236250bf292d65245198283812e8a480abb0976c0957e44d021e2371a022580a5ea258c48d25930c57c18af831bb133b006b588828385a444154c250bd414fb1a926381a0200af859065a6a43100eb80b008fe97cc7058190f7112507933309a8e238340a0749103ce120220d93739e81fd0d0983fa1e92a21f41a0a395be45fb1a24a981e2a933011bab)))
(br 202
(br 180
(br 167
(k 8 14 0x4d25835dc13176291311176409488125f291a2b4f862ed422b0e0a4543cc346cb10f880543cf64a415453641fe87bb0f61036150d054640de193e3643cc6c4f50799265f8de188f28630890ea4543ccc130683c130fb04c078d934521e6098343e20fc3e51ac8a2907f8d60d87e18aa48366b11452330ff126c21be44d02370e648a4318347f5843f1ac2c292289a483997ea58c1a4997e48abf11330f305)
(br 161
(k 7 12 0x590cc92be06c6612249fa38238f9947a4360374ca2c264915247c40a51fa436496b0ccb11992b2464124fd1c1fa48cd7c0f309bb27e26a8b087858aec1e292fd06c52df30e0cdbe43fc088fe8c6110697c0f1c97fd17dfcc5f6f9b90441a07ae497c3cc2f7669ac648cc7f43cd11fa483f0d0cc5ee22e7294f505)
(k 7 11 0x22829e82fd052c72c58af87f92b086b12c93863d2d1acc24b1e0bf064a27e0ec4054d1241f6053d3311c663d0640a30cf897261891daec5dc49134cce901a2692d60c48fd20a40c9a661f93c64eca44bfc3240c2c8ed21eb44d10b0d49930056b68a48927a363246c81e9198c96b495fab)))
(br 166
(k 8 12 0x6b3d0a8011e97ec7926db00673009297ed58150527c4d130fb0f43d2f16892e4414d9e3e4c3fc050368e611e87d805b10621f60f5393126014b4587036020d9e814e0dac556221c14367a06c1b22ed8fc8c60d1bdc4718a7e88c18673e025580b6236cbf74eea0a88e311e88a9a6a7f866688aac46b07fa1cf6bc4b6884b93110127a06f6c0634418a8c6265788a4c6308cfd880b936db1c0342c866b81f94f52f711db01332519)
(k 8 12 0x73913d1ccb43997e80806498e9c32f57325094913d1262615728084a0a8083653089ef0815450047b221887d80d818a902026994c91113de12fd07aa60054c349107db183d7311678714c8304534c914e4e27a429c487a64c897e8d85ea1986c3ee27d97a866491fda90cc056fd13436492f5db014278341fa6831b014d1268046f94490c44d47d506dcc3ecbf63406822a60992617920a324544d00e4c53648a82897a44d0049b262689454cc3d0f524490a8f44a1a009982a134fd254c738024d11044d2068e39c01114d13c91b19ab)))
(k 8 11 0x1ccb5060317605910d9e87a251ac7b22df2018a6053de1051910300a7ae6ce0e608829ec88931f9b992c681ec88286b268f4a4151ea98d8690f8828c91509a0a920914d923e2363202a5a25e92482a290c82832249f81106b7c81bc28905464246e36ac1ec7aac1e8483d5909444c51f2a48814479eb9ac4a61fe014547a014f4618346c5406848c4a24b1a258220512c6cf4050152c554c4b0f50639c22269a0b6205744028a8c6ac530683fe93114b451977))))))
(br 92
(br 170
(k 7 10 0x870389625858c230cfaf88122a1861c0e9a1ea43861871f10541c0c06d2c923089c3805871f1038080a87a80d1c7900cbc4c40440a3f6088f2c6028e16d204d0f03d406cec2b20240c0f0103ed46093dc5f63f1031dc059c8417d878921ea1085f6670f010b51)
(br 186
(k 7 12 0x3c88d8a8e1694681ccc46c88c3250f8af9d8761c216d2662883cc6c3b0bf49bb1b1f14693e1303c1e6098243fccca1026409083cbef0c1e6360e020a10715284046c772a005f41e8122aa61b77696150980c3a540f4960103088033e0bec24560c1500a88cbb81ec88061c2cb484a806057cef43c40101a16d21e9a43c78404c8834dc8a8f57c04ca4661e6db017d8f)
(br 202
(br 168
(k 7 12 0x27e878c2b22c7447a01b4562028ce2fb0ff1152376493d611841f6050121092cfd1084490f010b2f41e97891d644707a9020216d211c748cc641e088298ac80184a7e80d0979d9024051a87ecb10fa84c883ea6f00f6c67d510ed66aad90e33621a82467d53d611dacf2a40aec913081e921f605012183)
(k 8 13 0x5b13300fb9f31c6c958419812368e0486e445107a370e14416093ff06da20f02da20a3f772172a21f86c22a27c2c421301310e093e430fc302854cc07d90e2503f0f967c07e18ab085fa018121a0f0fd8a817ef292bf8468a5ac1e2a0421307cb8604c143cc6c04078af981ec88061c09c6878f08423870e341e8044c1aa1f6dee43070ece1862ac219f04c96b91364e5133948405f63c18acaf40a80d1f8410b382a017d03d5900487840090b38ca8831590475973c4848034fc48d56f767218377))
(br 194
(k 8 12 0x184098280ae50a3ca5225a06ec6c660200a61bb011f1012be3486c06343b30ba4010054634dc036663217e6632021e6e1184320ce42c60ca584c061c042120fbd709b82f89bfcbe6320046784198c9f890b3a8bb859690211b0987881b0980826befa02442135b27d82605884270e9fa09812135b01fb2694fb02c42134fd7f337bd0f44f9286e02420861e02162042da784355ddbdc315903b80863d561213f10c26a90c04843d59e151678f)
(k 7 11 0x876115134151a0c228c8b3906029e9bc382504e4784250f1034b2ce3450e2a3d378d8f0dd2a0f4dd1e958d0099e82b08133d730b4213d915882a0333a987f847e100b62358301e2a3d511977)))))
(br 152
(br 94
(k 7 11 0xbc411eb6c45d0010f238d9582b5a0310f1ad12c310fb364141c3cdd4de42b4190547001a6854151cad15a6e5e20f31535901b0286a3896492341b2b568a80506c0524050ac6d2d4c3c2f84471dc24b580f40b080a92026e478c249259bbf84b1b0a10fe1492b0bbd)
(k 8 12 0x2d41c44356709f8e1081a86068377f1580a1b0dc7d42f90dd7cc041ef40c241104414773f8ac373086c1c0030f12f915530dec6b4251f640797cad405424f206b50d0325a99ddc1c238c4dc3ca38a862cf5b620ee1b3f4d0d567ad6123cf433d6988ee115dc1c3ca39583d8f4be424cf5a2aa6b21b20e6e2b056ee03c04365d1b2c207a49b80ad90037a420088bb838c2310096ba75a8a1b20e5d610425ea044bd46433ac842220bc48422260eee042ceb21113402275b6219c423d056ad152b4bc4ad6731595399))
(br 72
(br 103
(k 6 10 0x2f998264f178d889e315300c1b9980737610554cc60c186c40ba154f1b90fcb08682a13ddc4fad3d536751)
(k 8 12 0x510a3820ebe738a20bedf74f058427d2c1b9eb453ea2c20ada241ad8d95a41839ba7c04b14f80c01a986ec20646f5a0701c98921051674306806b38017d16c6632365f066ffe4d1551b310c03b3890670780a483e23383a5810e9d343c2106b3a8888582208c480e00d68ad618705f3307abb304427885868ad038ac04be2280f93ff90c1ec584770469c002ffe16661a320681a26839997c5d3f87e434d610c22fa83cccc1c05f6cd44e70c3ce1e01d7c288eeb4b164c382fb077d61b39913))
(br 62
(br 178
(k 6 9 0xd64b3864b094d9d640fc86f3d5300d13010b6711042121323ec8108ce26030e008cf0f860551c3d6ea7d841310808cc485e20b02a0a8181a0ce4808583b29ac61c6e19594769)
(k 8 13 0x54dc91b19026e48d8cc680a3f92c44482e48c824c4b4c69b80b698f07ac35314e3433a254c3fcb1197702fb0ff20a3fb7afa07e59c8e3259c8f03f25592808ddeaf81def44e6407e44c059c2c441dc6f625e2b3034a6c967590471107d1ba7c042434be4004dc261af201a5f35608e225f6fa098444fa7d97cc34def7641509f1349108080884c2d340d9084c04009346c1b15748120a07571211c2c2f114c55a6b3d1d6403422021981a385f08532f100b62014ccb206ecd5a3bc88e3251d64810b896907))
(br 52
(br 94
(k 7 11 0x13c2fb0f5317a3f68e14cbc41f3206e62384f411310f5333c648381f70cc0d341998e78cf09623321c322a0154c1933037947591023f6014229a0051f3c0d2f127c1a19e3206a61fc2035240d2f1049028ce489f19334705d33cac067f20a35a322883d39986ea61ef20aa3c03c54fec4907ec07021240c23c31e70d58150312d0249013707bd0b)
(k 8 13 0x14c0920ebe0b134f0bc426059def444008d914661e1b8bf3215a568799b240c0f5f1dcfe0a9581915ad5311a2b4f70067e054655a37310c919d58666e0e324deb424be40ad6bca3acc1956870ddfc871bd691e14d44fef0c46d59dc3b9994dfc772b0033ca3af9b26b4643fb0241e660d6486f7a009332f9ab09f0fbd375f0125f200eac6f7a160665f35658803591ff9980305bd374707d9))
(br 42
(br 202
(br 127
(k 7 11 0x621b9dcf59c0a99ddc1e97c848b59eb3c7c1ac803d403060642470122a024f445bc1fb23a7ec80d8dd2d3c18ac97885d0561c6eb28ed224c36ee5d1b20b1b010ceee3380c381a97cc1c78330d8788be248d8cd583c9eec83dd969370f)
(br 107
(k 7 12 0x348262204ecc2e8540c0f016705f1f50f2cc1e0659d3822538780cc8249447d435037631fd0450f869c3da4cc69002b1a3b4813331101b10861e002ff24301e02ef3222d90028983d45f6cc0be3f631f082a39aae18107f4110450ca763e10f69bd024817851c028e90349e10f6906a1e258d513011167c9)
(k 7 14 0x3ee0ec80abe8dd0c3ef4092c8260907b98bdd9364a2b224c1ee1574a887e0998ce065743f245911e22b313184024780515920567a12024ac04cc3c218441207ec84ef409d5e4834c55442b010f0512b0fd90483e8ac3c54c93d592cc2c90cac3c4ccc0d7c110986990c3c04840ceee5d20cdd8566c423d64262161c92f1002d8837b109d983062c91747d05b1596947)))
(k 7 13 0x333faa4385a5fe3c088cf7a16239fccd62ee324132f1611a51c58b39a48f19c07242eb400bb8d2ba01ea3835a366b724be15ac2b20d2bac2adc92f1044d2b10feee598ceba0059eb544d2666c9a4091a406b7242c34ae80f18b4eb805ea127a3183596c8ded2189742b010365ea2b3d0f7703d670f42a33854c60d640fd90625e20f69ad5319))
(k 7 11 0x448661e0023767071304d15226ac130107002ab07c919cd217c8b2cea233868675d56e4b08181ab118724bc4006361312694700f1ff1ab486f0680c241fb202a0a9dd6acb38adc98953))))))))
(br 66
(br 178
(br 134
(br 112
(k 8 13 0x610134bd47c1ec25e6a12858aca384c1e6617b0803ca434bc1ac343cc64912680f1f30f30ff01e3e6339f453190dc315970b1610f6443c41ec885eac2ce2e644334f57ecbd4dc2948be82a1ed88c82842170e83e76019475983078673ee186b2f9101d5302be948030ffb383a7ea27ec18c868a8488e210661e2084cdf41099a1866121e0840a0cf0e5c64fa3380b1907e661e3665e26022440430b58109fbed808fa30878bf9280a0f9a6e4108781087fc8acc19e92214a443fc0f83c7cc0e85d4c0f1af0dc3158f)
(br 102
(k 8 12 0x26154301f53153920c7e47a78265e2c209804a99c8a849008983e864553c3f89471b13c06278a91e879f00a320bcfe244d879c129847a0603f5369c1a383c30c7a78a8091f8c8613f89135902a064f854fc03010c2499f1f4563da44f2483d00bea1c5e3fa18402c60523c029206028c32e8f0cc92052a65c199256c493f2f0113007980c4979623f4896207f53c050f56b0a43fa7ea60a40c49299f80be83a3f4b824090119150d)
(k 8 11 0x25c130d9121a02009b81a40f6701490b0f4479e8188f3d6700d67448f8aa98155906600a485b4876150d204869780802729dc3c4a38678f224cf0ec38619849029fe80a2a8e1eac41f2ca5c83164836d86c4848aa9819c7f52490f78703e2a5ad64565c7f0b2061cd6427be7a0ac20752424cf8c600d3e1a13128e0550c121e05e0672cfc49080d670348610cf8be24069f805df0bb3130119)))
(br 102
(br 169
(k 8 11 0x5251eac40f0287e13c19580829a903cc1c2b0ff0fc393fd0043f0c55f43f1f4c45a418344f9f09d8807078a68c20fc142b0f290f303c70c544b869b20e53152fe620c7e0d4ff07878b0b68430f03e0c7e01e363fa2702b7b14ad8fc4c1b1ff8ba86061a025e0a9fc7f41ed80d150f320cba1e85602578a8799fe3cc0c4741602f850da4de13c18010b7b65887982938162902d2486061b4e588f41d2bc2d06034b4f44331a5c6251106dee5fd0dc315b919)
(br 127
(k 8 12 0x34bc7f5b53d840bdb4fc178680a491e0687b9e82d0fc1b620680a383fd5d06f7d0cc1d8804c48f3d27017fb1ac91e0c1d2247c6944a39f83f0fb488e4fd164bce0dbc191f8b2120f43ccdaa20be60e3d3c0157cc5f3060584fcf6b1067eb10fdacbcc3f41939d61147416369f99e3f6ba91fd7d2e4eba703a3f0f30c47fb618d3ae418d3e1c18c81620c1ea5e63f4702c1fd3f20fac7583d4bcc7e8ef616b52eb2ff0bf6d7d1fd1d2f0d15)
(br 155
(k 6 8 0x11c239785e20a261483229eb13c7e8e2a378fc1a4f0fc5e20324a0a1a4e0c63fa254f9f13c1a2f11361)
(k 8 13 0x2f4947817a48983d13346047d0cb945e92360217b944987bb946b2f1fd081cd0f706553ca05c98ba012f03138163f13610139ed10149223d79f8f693066bc2c540012f03139dc08a2050033e0097814a52424c0cec0a1f1883c078d86952b50343c5222883466e40f1d8327d490327d1b0fd2434a454743b10c3d04c079d8409f393ed2920da01034910dce59248a8e85be70183d0a8d964c29e0c206123183d323c7a0bdb47ac20ac4c040b07e363a20c653f40b03a060ba72eae41d83a9150d45))))
(br 94
(br 127
(br 161
(k 7 12 0x2e406a3ef88e4e1e23acb2620dfb4eb99137cbd47d9c0fd1f7e240e83e0d0587f938b92907982f67eb07373ac0c59ee70c4d25dac1fdce085ff17bdc83cc14ba0e058748e4efa0c4dc8e07cbcc1a0b679504f0691c6306be60e82c47972241a44a39f87aa2225644fb0ff8e98dc83a0b4b804a219d6417d9069fa5ea431d31a719)
(k 7 11 0xee54189d8047a0043d12c20041c32665e0cc369fdb0978470f144802fb861e8046427878f48e3940526546c0052a16923d0f431924fed22023e5881f72a25415ca03d5643ec1deb6b076011f1227633008e8bfab25e62ce0f7ac7f4fd092022e4bcf41c3d198020a008f4bc642693c3c7a07415241f0e98ca9b88e3d076011f3127))
(k 8 13 0x6e03811d07c1a6099859b12f161033cb81f3e1a0be06c5840a80a2bd8c1e3f15b91d490042a2f0636718c0e041e0e0ce1a03490540aa1d3878c998589f0aa4b640074e16d90702c0069c2c0c31d3b667c64cc2c8b2322b628e1243c0b670c215d90d02c8f6201897819dc080a189d8a8032b0286e452e4645524765458b0abc3303ccbe60ed38660e8fc547ab1b90d0501666c602a061f1d3b27))
(br 86
(br 99
(k 6 9 0x4080281a48b20d03c6286698930703515240c5654164bcc424808183f03068860329fa06eb590327fa2ff0d311553)
(k 8 13 0x395d313833612987a0cc24049c840f46c2f0c8aa9803a7218903309178b08132a0240c09155302aa614cbec7ec068aa7c0aa98cc0c2401a98062c42b1ea5f39f0ddf47d901a2a271347a01fe3d49d4e98ab08154708e23bda4c544f10b3817cbb582a320f43fc4a0a4ec3623340c054640d1c10828fc3387afba6066c48424d303df46e6708464c49ccc2d07e8f6234d9c3fd03ed9c332d0646367b1273104e668f3d0127a186fb2e8f00c1a123f4705ab10d01a0a2ff15f2a5f27d0349fa321201c48635fd6731155359))
(br 110
(k 8 13 0xa607b0da83a0a8793819be87e980fc4c1b9d9240e54409f938e9a830dcef89e2f10923a072bb210c05271d0cc7d0c82b2aa6b20052f159b10bfa9e13c4bfc0f6542a9e2b2271f5314c4e18ca827330f72544e0a298b26f71a9b6540527151db904ea61384e661e138030f938c6166a3b4e0042a0f97a983e145641e1f61b50fc1e1f00302008781fb27e4fe447cbc9c298f9bec036a63e00524623a5f9a05562308554d64610f0d41ff9a9640c9127002152f30f4c39aa63e1d8041ee008292697151da995d367)
(k 7 13 0x33c08e9624213016d7f5fcdb6ace0da9e033313ec564df2c4b933b516233b5b313007fef9a23fdd8ccf8681a0681d3c4b658461000899722a0efa0cc4ed4008981987d38a8cd9962108e87f368385fbe1a199841d37c321a2b72ce1603336804c403069d6622a3a0a836d89789882c6a43dc2a5897a79eacb387a0a8180e8a81d387a2c8adcc48034903cf44f15d953))))))
(br 202
(br 169
(br 102
(br 192
(k 7 11 0x2a01049eb4d16804b10bc04ffc7faf036fe0da4c4f964afa0da7c134fa587e9a068081f8ad4816961fa481ae80163638fc0f75f50624e9f0f46cffc7f1e83f2763f7d78de4f06801493f14ca21fa4afa8fe3daf1349ea4fe584e010f32bbf0012f0310c2f0d130061e1e86a0c9c2d124ae7d2c0d1353c248e89286060aa7c43278325ab)
(br 180
(k 8 13 0x743e4fc9324a7801030d89cbb058a8696217c0c276cc19284e493d08606130bd8cbb058ac0f32f0d015b27c4e24d3c93139fa681a1f92d8c579fa48180bd25523fa1a02ba4183a12d242c0c2c8a87d40b4913b783ab10542f010b0d2c45c8798a8c60d013f050544d02c7e2b263184d3e151f504cbe154917bc21ea58cf34d0c7ccc44307c9f938e502aec561e60682bbb18c3f0587cf2816f41384f950dbcc153fb03a0b633945e15430163f130def026b603d9010f)
(br 164
(k 7 14 0x1734b99304b267f2fe62457c06a7faa44a72878d89e3f1280f74f02c347e9fe12ad84a7fb0943dc3c0b261e22467c4e288fce50f1b2fd04d1f731c923fa5faba0034900e6873b9932e47f36afe63f80202bf936fc4d49b6878978260043c9c0780cf89f03cd064e5fa03cd34fe42f9e9344f5010f1bf1340224c1801db05250fe459db004bc0d10c1ab60f130348f997eb18692fd499f6d2b)
(k 8 12 0x30c540347e01a9155d09a399897f8c623ec8e61ab62980d6f30b6036f9d9010f02fd7f05fafe1e02298e64f9630688e0d1cc7d473934ff14c01e9a885fbb21edb2e4b84929b6922969fe0b93f53690065ee01f58012fd4b6307cc0a0052d24347f574bc1170c540add81ef8e03c70e4db40b75f944b14c6c25968a63693d70f104f068d92624d2c361e21e1eefe6fe03cc5403dcbf43cc2fc187f9060dcb3d36cd704f065fa1e60205434134fad8354260dafd0f70f10022a13cd8e7cbf53fc27f5dbe4d324804a61e20047f4493640454269f2fd0f6d2b8f))))
(br 86
(br 112
(k 6 9 0x10c0d090b402b15b34810cc58c7dd39933c86219a61ea12421e1a66f06849e91e2ac0c247e8e0321362420dc1463108c8568e10b38a6d30f3159)
(k 8 12 0x248e9642d27c6f6242124740dd906c0f9f0a7034300c34bc840406e320187b18fba6b237812c103d9007808ceda5f2e0940f1f3673040c8907cfbe84ab13721610b10ff00bea5c3d03d12020603a420210d8c982d1ea78030121078d83ae909efb122aa63180ffc35d4068487cf909621b24c0c3f07a94c3f04e98aac84f1b005260097819567d2ac64540ffc377c1ff868fa1963099fd9470244303fafd502c083f69491d009150f1a67e8e1bc06127ab22382404d58dd3f459dfd95f))
(br 94
(br 107
(br 93
(k 7 11 0x27ab12cb41b96af8bf85cbe974540aafe8fe57b569a1d3d6ab7f4c8e9029fc81f55fd07ffd63fb72ba060bdfcba0bd74fe427d9aa3faff7a021b86e384bc3f9370306e0adceab3afe817def099c57dc9d6d5bd1ccfe4dcbedb43840d0c1bf086ab3cf893ec370ffc0f31b7de12fb27ede81780819fd816bfc780574928b42a0bf574fe77a7a9de1e602fa371fda7)
(k 7 10 0x3640a0065fe1ee051d01ef2e3697b393c0673c191d338683a07b8329acf3f03eace3a64c74945d19f759e5dcfa581a483f61f87c84a6d16c0a02c60952437c056c2f5d630381034066fb18062498c0464066a45406454fd24033ab1ae82a030547))
(k 7 10 0xf08e1a23a78534f2d98253030fd907abe06d1f56731062061ea6318fc2fb182aa633457640d1d64310636718c0e04041b22a3e8081c08152ac940d257c114540c030f00f7039303dcdc891531531d0063f2da9c3c00206c7020a89f250316c2b03010344d0f93f491d27))
(br 110
(k 7 10 0x4f10dd7f40cd407ca493805130540c2898a98064306ebfa6a16084652e0280b02217d1b93b38e81fda90c4c2af4d65b2be33837310a8eb654c6c8fa9b2019a8eaf42d3c3ee9b6401ea3e6fba76a2184327e81ecaf8436710c9fb7a1621803d47cfbd5efba601f3ef57bee99fa8163f27e90ce127eb18278818021ea3f7dd3bd270f)
(k 7 10 0x27c3c1b53d9d6426805f44c59176fa3789307640c590b63f3640e0474036c801df1640e2566261f96c3a593640c3d7c00e241e9b59d3c4f0187ac8228a8183c228aa781536b3988ea98fa3736875f6908fe0136868e8027d1b9b43c17f5fca70136878079beaac04da27660323a9e0026d13df0dd90b)))))
(br 157
(br 155
(k 7 13 0x7c40f57c260a1f600a7a4d1f1055ec1f135c5fa0a27cf49b96c3e70f42caf8560c3fc949f00b262602fa0ceb20b692bc299fc98bae93e08e2a5f1a69ecf06b21f4b91983d908fb236858eb2f81ea831547596904f9f1913ed618e4db4bc5c369f4322e09ba69f32272e0bc76436c9806242049e5e3b332093095ed6c6f1975210841fb2f104ecc181789881f69eb20b6937)
(br 127
(k 8 11 0x2278b8dc7820f070c1e62a12c1e67f2f0120bbf228a80be89a05b589a3597b680ca583fbc393e5016bd4b2f0109a22b680b176b4f0cf32368b8f86d1701ab2d98347159702e43dc6c57d48897f36b15190624f590368e3e0b4497b483e4f1f83f278c8d81a4f07f4fc545d748902a064fd913c3d0aac89e7581ee9e1e16078350f1b4fece5f62fe80a3fa367343e546d028565c7da41f07a5e3b20f4bc4011e83e0b9567699937)
(br 183
(k 8 11 0x3fc6d2f0543d6f357be8d2d916b061a0860dd4dc0d27f7860a87fcb80b69364752183374fd002157d0bc5fb07f9b3862b2e1fc950f35cb49b2008f4860c07ba55a5b3326f9a094931500b0f393017d0130250f0fe9b3ccca895990d733722b2f520f42a2fd33c38490fb0a85f7f2500be5930261e65e03c3cc5405f4084bdb407f9b3865e020bf43fd863edc8a86cb7cd49b3862fd959704c510b02c81098dec8d9df2137bd)
(br 197
(br 78
(k 7 12 0x24c6c37c87dc38d157892fe4a02c260a1084f044f502e2a4b0f312dfc3c05f40bf5b4021e03cf61c2fd07b8fe1e287250d12105c084c05e8a48d8216c87be812c0f64ea12009084c010b053704fd43990010a8793f54a2161727f7527d17851010ff1734c0a51130b60b0f3a908260980a7c0d0bfc3f4409b682602161b6ec0b60c98fe03d0c0fc1c30103d997)
(k 7 11 0xbe8dc0b6ccb9b3066387c054dcfb3e05ee69302a58565c2da45d0049317aebe82a8f07f8022e8abe80a5f2e2e01a13b201eb7a200e05d66fc10df8212ad83d0c8403f67fece3e13f5c25e3b2d22e85f2e09414af5d7d1775))
(k 7 9 0x13e1a2f1d9073376d13efa258f63f66e02423e8ba926fb31da3a63e8fb1fb20bc784433127c0115e7eba26df6c62e4f8d547124340dc16048ec61607ef542f34901fb670b63b18f8de068d8161f4b02c069f2f1d969)))))
(br 160
(br 86
(k 7 10 0x1641b9e91f6492035a64917015470d0deeb83b207a4e1e0ffc340780a180f43277521290922e1227a4a8ae9ac84f896061a13b233804025acb6ea1e879390a2896151d3024b1647501e08ae9803f207822b03b22102a0217056541fb1d28a060f5f491d01d0796a492c2d00988166457cbb1b2b17dcafa7a0d61ee1a01a3abe66c9641a5f2562c9820d1d13c8e0dd97d1553)
(k 8 12 0x4b0b5247d1503691e104b249689636fe1e212405f5d4e90540a8dec81edd8043e37a61a0db225606802b63a835adf524a4250a8010a86e983d590367a150dd9002fe928a258925a6d124049113c6cf407bb6805a781b4bb58bf65a1ada5603cc343e20343cdadf4554c0a9143b820e83fa1a3612c05878a8e80b0f0daf02a3ac6204749f12c2a361a069641f3782a0782ebb21aab63e0fe083e0b6088e1f858680ddb73c1b96dc85de9481e1709cea3e8a246ec0f83cb44bd207e520256114dcb97d151d4969))
(br 151
(br 168
(k 7 13 0x7c0a492c4840631d6751910a816b18845e015a6e4745296096e691006d3723a29490b012b38d40c741e00d25a4490956243064e2043c02ef43d1451418114540d440b021a803675104a06d21fc1a48eaf9121087e64014545a921b42c2a96316953)
(k 8 11 0x139091c30eecb1259305383c35c9681883e0d725a3e60f315368ce0e9394c1f03a921658a3858be8280ea58ca49382aa6d201d034b2710e197b10e335e2a2eba1242d063e84ba6af249060a2e0217d0f2704e6213f551c5c0503d34da108056949030bbd0960612692060d29b722a16129fc7d0ca69382887c87cdf47d8101e9a078d8b44a92be3a1349ec408e0f6b2d49258078587dac034b0506b934f0f8be20cfc9c3c03a7e1e4e01474930e8781a59121709c3cc53420c641435c989e1f4d7d1553ab))
(br 175
(br 127
(k 8 12 0x590d0fc893eac1f013d13c1ac3c15a495144bc1f376d0170d0b0347c9e05c16a21e0e83c3e358b49a0a2383c171f0f73fab0051fd018e91c0fe55a42e3e0587ec77828e9de5a33f643e7a1e02921a41e7a1ec7a562f1bb6817a7a687f0503f7df2616ba1ed7e3942e4c7a1a1125e0740cae0c8472c98567a3941f327de1e02960d60a3a058023a2c9e924349e2780983591a42e7e8e1f59c058fc345c25f7c0c3f6350f752473f691f15)
(br 183
(k 6 8 0x5e0e82a49b824dd83ecdc1eaf9789634474261f49956d02c7d27005db3d95972c3979515)
(br 197
(k 8 12 0x1020272a273713c1e2f898841b567a0168e0e90c882f4b86a64210e8161aa2261d4bd03d9288b60a1781f1d05e70945b7505eb6d1bd213040f7031a42eb61f0057d17d10d810112b2e8704ef6fa03c9c97365f51c4acb9f4779c870e65c5c97e1e6f6fa1a2a0d6fe026d0fc87690933f2f175d02c951d3a8419ff9067e3a750261d05adde978161d053702c0ba384cfc07c85a7869470599ec71f85e162e1a20cffc41ca806270f93f1dab49)
(k 8 14 0x868b82b5e02601c0808fa2a1bb21f4541340b04041407e6042f8a1a5809090e0f61e67f7d0101f19695d0bdb407909a4dd2407c172ff781617d109a060780f9033f0b05ab4900b2a02ae85eda96018af490b4880597951507e24434058680f1c5f058780f9913fab0fdb41a47cbf0d3f1577e26828780a480d9513421035d0930d956d1244b959080a5806079a21a164b82f7877d01087bf1ac020a1b222fc6405979515bb1d))))
(br 127
(k 7 10 0xf0a81d8308e5ada5e560149c2a0760c5ebd8799fcbdf4040ab489601175d0743e0087a4cbe0b83a068b83c3c40ec884707b5968c8011728c49781bc1a1603ccac75ac541f85c7c6983e41a7e3a1fa0c058ff85a43c9c16ac01802368ab38e81fb20d47c2d0a8060a3b320743e2a0187c3ddd0545a3db902cbd1f8e8023d0f95056937)
(br 183
(k 7 12 0x4ed2175d0263441e62a3abe03cef49c0a82d992f3f07c83688e82ca9b856373983feb9bf4272fd079be98217baec7454375f4757c1305eed23a6e0a0ea24170d0843f9a034063a169fc562621bd2f01)
(br 197
(k 7 10 0x1d690760e54ac015ec3cc210ec1817bb582bfbe8092a05816ea258fc75a40092cbc05e3fa1a02fa2eba348169e44978690b050d28e27059260a9ac14911acb4bc5c342507c045d81f2d7225e2540c3f27051dab12a3a750a8e61fc3e20322145063a7517c5f6b60de969783e1bc077a0d0b07c16d109cbe0601006d32a0bde54035f831d0537)
(k 7 12 0x17415b58bf9f0adadcc210ac5cbc0407ec04841f69370140537006961ded7220b97cb4bc018589c16ac2d17c1454028163441654b4dc4a89cb40340616963f9104d030b00c9a4e0b56168165f051517ecd0845b0fbd00c5d0d07f79787d15b580f7d5f055b4b18fe540d83370501bb1d)))))))))
(br 186
(br 169
(br 94
(br 112
(k 6 10 0x340464054bd06808798fe8030087f0be8b9973ed48473f11c040680a5800b194c3cc4bc830fe5fc1dbf969062a1d81e67f49018f)
(k 8 12 0xa80f017d1789e470580f0685cf8151d0a7150f0b05f4e0b6ca38181e6ca3af8c88e032250fd7c40d1d6418e7d1c2c5f0044a0618202070214c0cc475d43f0025e1a354fc3f18a981e0d034fc044f1bcbec64541f828017d558011ebfc787af89e224a21f27e0fd25bc4f2d9745123dcc021e0c5d43fe32c73e17ce12e976fe02258075d52fa14ed96324cf8c9521d83fc3cc017f004b63987b6c788e51258ba6d3101ec60d012f0317))
(br 118
(k 6 8 0x2780c74008d8780f0359530642c4f09e0f396313c6d035907e0bc042c4c55805fc2f6d030d17)
(k 8 12 0x320087e0c98ac9386d3f1653c01ac89e0c490f4dae61900f32f491b6a404345c04cbe33120a9b20aaca3847595f8305f4f1fb189e83430fc6cc181ac805809783f05808a83d36b986f15b1f8089868bf182fc18c80b03442120788997817dbdc3c4325e8f837501f302b30265eea0c5660c9c134f89c27548be0680f1be84e3200c6d47090b4da034b0fc042e9b402c66216854da09e2e15b1f898324b03010d2f13e318980dd46d4f4182a130d8f17ed)))
(br 160
(br 102
(k 8 12 0x5a962480a1b4b950c57c6d9107203d7c16040fdfa480895008f88b2488058c1bda06862be9f002be61d927840da5d44f4182a1a3f824ad97aaa43e2005fc157cdbe4691b47ae69101e1f490543404bf5143d01e3a2a06d693f3aa38d262761073e3a89a189c07c043cc2d878b5db40f13ebfb4a48974b1e826026b8b41f899064e023592627ab5ddc8a487e0b4027e4e058a82869484f3d0c4913d5f106024e1521ada068b20ded831553)
(k 7 11 0xd81f68e9640fe8bf475a424834051d9251402808956b4b03b1f415aee454244fb72d67f1f4052475a49c188e9f448a544fc24888170ca8db221257c278101bb04093e08283e7617e4524a43c420704925248892be27b97d6975))
(br 175
(br 214
(k 7 11 0x2542d1e92a3ac90b41f12c0d347aa67fa2f864470063a972a7602e3e27910160def5f816030595228057d0ce48270d02419351f8f84b17e1a54c3190353150429609df57e9224ba80b0d02e1a0f52c3c1fa48f9798248683c489f8fb49384b24b4a640d4c75438130a6961324868b89213757dc901)
(br 196
(k 7 11 0x101ada0153170da010d0b47a06884060c490652a96259debf49012443225cadc8e8da8a384010d170ce4f6896150f40b00a592a2b521d52a9601d901d2e5ae4454020a0023b020b80291751f003928e7626804013d03cd860fc063e0a0fd1c0454150544a85dec0434270087a5a9b480920600878e94c010d6d1751)
(k 7 12 0x1446900c38916d0a83fa5814ea03760a292da618a8bf490341e9602a63a8962480b4e4be9921d5245da48095e7f4b691906d00a98b86d008030e2e648c806a58ecaf692a032950d4b12c03020b89c020ccaa48e80102c1a963392054c3017d096ba15008c8013d0a80f014925caa9b488a0a83d0f015351a9)))
(br 163
(br 112
(k 6 9 0x148052ab33a8315983ed1d5060f85c18acc1a78f18018ec0801c9471883a18b79821f852298feb7ea83ac7de326a4632f911f69)
(br 94
(k 7 12 0x2fa1f16bba801c9148ba5400c08174a8e989781f750623b2a14402920e988b81f7564a3cf80640c76540f8c451031d007245c590047c3107c625f607c4040c748eea02f07f8f9a54323a624b8151c0097983f17891f5315051031d04a011d8102e7e8e2ac757d4a891eb191d315f)
(k 7 12 0xb22c8b818acc18da0120c068618ac8bf181d351d7244fb1b9c1ff380d0c1fa38ea62b22e3e217a9e1a8e8031d83951f5ae0c4063a210c564bc0f8848e5f92ea2f8520118978de4f04b4fc90fc758c11cbc24133fe7391bc063a8758dcf76006ea62b22fda0018a8944d0259988eaf84f1640c745c07e2a031d315351)))
(br 196
(k 7 13 0x4b75032964f920352c5d741b576a216a44345d2a0d61a7e616dd8c806b250632964f5607410ba803751ded830a43f393b5b3761f938e127228132d87f541fb69fe82ca41f9c207da0798ef13e11f1bb0d17064ed75017dae707e267081868b82e3e8e83c9f241903c6d0d175101)
(k 8 12 0x956d250348375c5ead4405c4c4f56965da542fca48bae00da4431aba92a750dbb9f029ab5f50ea07b4a19929e203cc5b297dbde3384e1bd1f1270103ec1a67c650eba01a2a7b1903ad230decffc603c49c7c65404e405eac029513176078b4caaf80f1952ac6495a91d4010ca54340a5f45ca9950cb49f9802192a654e4750ceb8a83a00eb92a5590603aed207fbd7d0fe4eb2a0207816d20c8d476af8c0a81e602fa17a021e32a398641fcb58080b69e1ab1f12705))))))
(br 170
(br 94
(br 196
(br 92
(k 7 12 0x1892fa43125998193f0587e4f18acb084b910c4960580998b1590cc9fe00e48ce3f6162686a3173e327c31590db2e175ec2c60c52c4b1b11ccc188fc2f31f13a383ee2ec2a60c6170233874c4019f82a035907dc2d1c01247a40f519c7ed847c1400c760403e5acc67e1f80d651c00d1cceb23380c74c40bcd7d47fe52c91f3b)
(br 112
(k 6 10 0xec6601ea69ac20c21e16298f8819111d025229b2584fc1430879cb9023b32562c27083cccc041d07d0b53004cc3c05b5866021a0ec74611de48fa583f03fe321df0a383d4c0f3331)
(k 8 10 0x19206c2325844b330b0010b3364a380db092e2ad607dcc534470787c043325d8419ac874c49606a614d2c00cc4744b074810531b93b01762014bf432a6c32a034610dea83b0358418b181a7ea61e6fa3fa19862a60694ee403a712c6100a9f6299847f43ccff26240581ac40199abc0101828683e4f04b3f93f1b07f27e0d066bc3f97b15530760182a38df2196105fa8e0200cbf403194bc9e117)))
(br 208
(k 8 12 0x16c20e82e54010622e7603dc5ccc0c8585d867c0ccfec034c430b7837540cd4cc21e67e3fafa2e14cec970741602663bc02f63302c53b9976119151130e25a5e540cd2f941f8b81a16004cd1c11c3f732e0153150930e32524660207f2466961ee32364b8c2492c4491d05670c40147b831330cd34078343d466361e60ffcb8a8c21f8c4cc3dc645f30021e6bfa03ebe61ea5fd0c69eccb9102c23099a662a30866613f18f281d05a07bc1f99ee8287984d77b08c2077740def05b9971fd7d27)
(br 220
(k 7 11 0x2c6456bc01ee3296a63607f84e0aa984e01a9a582a530119331d43ac889f3302dca5c87b8d8ca552c274f80d0fcfb98326601aea27c348f92323602923e80175870c40fa58c402ea3276076060061c6c5c0fb9c20612e4402cf0e0030e2afaea2e5f49c3f79505)
(k 8 10 0xce7c4e757d0e7d26efe47b83795350ff15e624b02d39014924d2e18a5c92e6258b1e50acbd7b082a9725827e9310743f4e0f84f31e925d5e2aea7602d2c53310084f0b3380b4b030f72bc0058c2f967c269885fbdd5dcb80bbb011533190053f97f1fcdc00ba86f2a00a6eea1bca9a8b11b82801753b970ff0013b25d84151b82ba8b1610534d58f0a5c149df4014fe593120142cdc3b01a3ee0a2e2483605d8402762a0c43ece309bf483ea38fb83a6e0587c1feb670575871f1))))
(br 102
(br 214
(k 7 11 0x3b0dbfd580347dc6cc32f520b10561970ff00258b08a7c23ee1fba4c24efa0280a5ea0a4ec0d1b1a362c23ef0e06d2c2958828029200a1a525358b084d0edbe78427834c4b93a9fda8a7129fe07e311d07ec218acba8061b6a29c48a6fb5e448291ae4412099ce8e0d016f9e1c92f)
(br 226
(k 8 11 0xff07f45913802661d72d52c32e24c4effc2fa0ccc22613d85ce5915138c2054ec6657b0848ea0d011d49e2706a5f68ea13d4c490d0624b4f33e101a672e3ee32054240a149884e9627dce1f7390ea62b2273b19202138352d2439804e4130187e03315900cd31cc03c23ee1a662242feb1ba93e23eafe869ce25b253c1ff3a9f9f88798523a834c4c90104f1f75364a682958a4dbe414fbc209ec6ea7089fa6751f797612f)
(br 70
(k 6 9 0xeb2a7d1d23b311d2d67f4b008c83ad7b0814753b870a69e02a661f8dcb86d48708292434d327dba912278da1bc29fe27800a4972a7c21a3fa13d4c238c565d497172066de10daf2f)
(k 7 12 0x1b1389e3fa93244373878b22cd7b253c5913806892e47fd3fc138ed7b24fc0313d84014c27e260ccc40d65d4bc753e83fc1d6bd84660109c1a9632028ec0d1b870271d3f192c21b4f06d482c89c74fcaf64a78060077657b0a5b1ba80a004bcc3fa36358044c12c3cccc0c34bc19438277d43d48018034b6375004061bc21340a5fa1d41a02fa034cc9feaf190f32f7fded))))
(br 134
(br 92
(br 196
(k 8 11 0x25814da014540c1f70341d35030d41a8e12d341dcb819394812e606d2c920a8369606043d205a4a5a68c874a6dc8923e3221cbc6728f88372f77f317a8291e62f50d4425fb0e1344cc71f1b4631ec5ebaa1f74d0b4b0d56b5f50161e130f30fb83585afe86bd5059f8f1cbb0805a48cc3c2485a38430e7c6c6c203cc0d1f11b052fc6303d4341b3f471c25fae30bdc7c4e517b8643cfbd244c079fa8611f72f10241f713af8868094b350869609032101)
(k 6 8 0xf30369624808c80ff940d841fc4d8492030e097d200a5d849f0a998cf18fa244c2238841b130105871f1))
(br 112
(k 7 13 0xc20483b97259788f8092bea9e2eda90f8be84be9248c8e8002bea9e3521f17d04be924866e9a94f103f6124a78f18c879fa8130fc6a923a005244b97b08784902c7e0a3b0cb7f83e32206497d23b091f6700b0f0fc4c3e5e07fd2c130bc2c04e39719b3)
(k 7 13 0x11c170f1207c5f401238891f71123ef5207d9c7c584617481f07dc2d9c5ee0a7f30f6a06d2c02b309216616702a6612c031236338971f056cc87891f7612246167e9a91784b10999248e44a980b49010265904bd4c3b5887a94d1f6704ecc26a5c4b0afa8224bc052489003128e2caccce166600b4d018961e319)))
(k 7 11 0x29acad434cfc7469a7887938d313178803b50330b0015fd2f3f90319092072a00a19c09240c3b029247cfc9c74d4198586119859f88591a984fc6d40d4747c6540f0f8019a9f88015f50fa7649e34f11d2767))))
(br 160
(br 102
(br 180
(k 6 9 0x1242480dd9560280985144f06802b60f029983e4f0c47abe358d81e1fd275309cd9288d9262714c390f11b5b06c0ded8721b0f17fd096a649d76b1a4a21e1f83f13408d89c015f0529)
(br 216
(k 7 11 0x278e4c200a481e661c69fe2919b9928611987d84ae61987bcb8963d0f5025225a980f74f0689e0d2f914c1ab62887998d8e61d64892a60d998e607d8360987cef975ca4b4016264ac2010f402a609616319507ce65a3d39406ec930085abe66738340fba8d81d969f938022d5f2905)
(k 7 12 0x5a250928a330f70bf9a0783514254fe4fc05b9a54021a17ef43e4c1430a79240fba79987d84a12a283dc87e507f24394f28be1b451cd2a4380c98283633097a52e12503d28a184764a198a4531987653ae5a0970c3b29eb8df280cf5c045f3f905a1f81a5baed63b29e50dea60d8fa28bd7321c042d3f99305e16f9)))
(br 94
(k 8 12 0x7418c3c9ec28119d242c1d0dc81199240d8cc943c70c2d3f440924041d9257c0f87524047c4248e80d18d9d242c61d95b13e5fe11c3b249371259f04010046c1d5f0623d5f07c059c15d40b07dc24f87ca41b17c14743c40b12e075bd018106d2c92fe60a3acf2a19abc7617633eb07dca525a4501f5efa921d6547612ace0f49066ce6a98ef6042c25c765a250ec060495491d0527)
(k 8 13 0xfc43c1d1243c1d0fc43c3c41d07be9fa830924667e21e024947a3ece4e042c2430b401050cec64a005f413108521e5affa4e7e20949c3d5304e92037940a260203c4ce4a1b1bb08f893e3707c0d050f4c382ce187046100828988e1f05292051327ed12442248f8849130e6612f10490ad8108484c3c4fa0f80226ce0a3eeea0bc584a6a21659d2a27012ea950c4274759062ea951ded05e2b61788292a10baec8324be53d840293a54f43a94d9cc44aaf984a0a2f947591f783)))
(br 168
(k 8 12 0x3b192450f7610c2ea308c9987330aad14199892cb4309992f481b30a88d90965a25691913862ebd23e205f1d00afe9fc8333f9894c8c21f78307402d4d2c0e989d985a6544be4af43107c18810114c6662d24e2c82d00afe90804908757f400908623adefda12c8476259980d4b08405244b02d724b25c7ded8724074c4ec661e83ec23089f7b23b29a58c56c0107c9feaf4bc169752f)
(br 164
(br 169
(k 6 8 0xd2bb0d80b932ff18c8be2c832d326049446c278347dc1fd01785a75c22f08519300515fcc912d8a21e1cc0c143c4bc5c0588e0f70808fc0f316927)
(k 8 13 0x1f609e44bc04c5c34d207e171f07ed21ea61d270508e02a9c98310fb12af829a69881fcb48c81fb4f0948293f484f84d0c4769171a49c188a5a45fbb1a49c74014bc5cbe0293a284e5f533b0a30209c7ec053f05f0f1751490a3021a47ec693f28a48248fb8b83f496900b4917510d005812483f4724b4813408fb8f885ea22e1a7849ef4a405cf53c511309e0514004053f4d4706b0d0fc893cf41a43c040787b8916b053f01fd0f175149531b))
(br 158
(k 7 10 0x20429002a6963603c45c13fc2dcca60d9a4070ccc02c0b4ff73e31142e7569612f0a2c20c5a4a27605c7dc75690c21e17511b12ec2298bf76c13be314401751f114430cb8926101750ec008fe862bec20d80292d6185a41b510f172f7d)
(br 174
(k 7 11 0xcc19002ee45fa0aced32ac2002fa014b44a32761924a3208a2e02b4b5cab0f18315311c62520b662470fb49024e0a2a92981258d817bd29817bd456483ee697561069068b8360d34e18d24eb63489c0d10bae0952390f33012f)
(k 8 13 0x53718bc0bc24cc0b80a4f7a6697f8c0d8f885f050a3ca37ae8a332561033910c54cb44a76040925af94a409ef5249776360b8d2eac90a5928e124262e228a45fa4f7a0a5f8ec3a9a49cbf45f13829997603e21e50cdd9d8135ea28bf760a0eb8243250433f865f17c14cf8c02e30baf2dd9d872a492eec6c0de4914c909ef6ec147c41887c42766102ea61de4a39764912c6cc206c058fe86a49845c1084cec07c43cdc2df20f14927bd00ac1ed01e37eb920eb482603068144b0f1700f21bf27332f01))))))))))
(br 170
(br 102
(br 58
(br 118
(k 8 12 0x338e8ce650ca07c9cfad9c7604670673e676519c74c43f338983b248e6665307cc986674c889213732509f498525e761799b9988d1b106d4c937d1d465853c131cc7dc1b06c74e6ce0de78cfa612c81011b026e604dcc671d013307e261d03fb6a670b492f0d1a4125cd3f4c258d81692610d0c30206cc30212594fba8e91dc0876e94b00e33d48c80def19fac7da92f491d0ce15053c62e7bc1e4df47509f0ef1ba97d89e3ee165d41ace32258bb6303a96bf0d010011d4b9117ec659732f3303)
(br 125
(k 7 12 0x1feab083f05e91bc756a9f93e9e10dd40c671d3b03ee7e13b7a9b481ff589d43a24c7dc4ea67e0cc759c1d17c4cc0d640333800ea85606774200984e7620827e20a7eaa644fa4d3dcc33a187f7a9731ccec753f033302ade3f27a9b180097b0817b6bd8745449bd8029317b98fb8860f53adcc21b0ea8759c610bccda61cccd8c1d05030d)
(br 83
(br 77
(k 6 10 0xc6691a7243b0ee0463139a46907491d09f5014a9492ff1fdb50d096c20092ccce90c68e4b3312d86bc19a382861813b12a0a1f10075c37f8092cbce71783a9a9f074975)
(br 99
(k 5 8 0x761f2318c6ce2687fc024e0b020d07fc3fa0ff93876630042f9149671f)
(br 110
(k 3 4 0x993c3e1ff)
(br 55
(k 8 12 0x408260a0a84c3424e481ff15531f06c760d8bc6d0083a4852368380719508bd5202660ffb9c1ff692d43d4151c05e1a0d8bca4052406809985e03ddde8e148987c043589a061d840d0c3923e96102028e3081a5206808981f72907a87fc023e0bae248260a27d3d8415098681a4986c9215531f06c6d0bc052407d937ac2f32456a45f1278db08d24fb1998d234af887fcb50f505477b)
(k 7 11 0x8eb2098a63e3aa3f39ce3087cec922387d4c7dc0bd247dc34470028e760981f75973a3828ea9209c038c8fba383ee3ea60640ee11f70d0e706979ba84e3fe14c1a5e614c1d7cc5f20c8bf847ddec034bcc26ea1ff0ece1531f7d74fb)))))
(br 111
(k 7 11 0xf9bc0cc0cc2164c6321e63fe2d83e61531f74f03d4051d8033b81006760a80fa51c0361e77506325028763303130733b2518c631d0503a7633038113c06c20e801050524a7661e7318fb380fe984c06ea1794cc63ee018860fb986f1f1d096bfebb03d30611f35d38c2da30e8902308cd2c0f5406616011d4b7583a0b0363670d)
(br 153
(k 7 10 0x740edd47c3ad2060c60631ea8f83e0080549033a47d8c759c02d2407aea9d8f8034907f5475bc01ea8763329817e485b0b1a781850f4c4c0dca85803b50025e95671d10cb60f5026b60b8f107dd3ec4a892052fc70581f080fda8fe83a2a33c7c16065a8983602cbd842f1906c1d059567d50d)
(k 7 11 0x8e130491d6718dd47c3081604610641f9a11b1504ccc0fb3835eb815291ec3dea5f40abe838fe8319adf40e3fa5e921a0f88114c768eca298155318dd61c7f9c69204631f09ba818137d04e1d2a0f8ca0b0f8298c5b239943e0b492f0de1))))))
(br 50
(br 77
(br 118
(k 7 10 0xd9a5a6438644b1b02d240b07de85843459054c27d1ccbf4c03be8bc6f7191f775049191ff0770f63102ee220bd2436d47407dcbf41cb501b5217e838fbbe83fe0ff8920e07a9bff8c7dc6459009bb05869647dc691ff0ee22591643a0b0db52f33)
(br 125
(k 7 12 0xc8a9cc01051144094b9f48bb0d611a4338c829871f13b8b2692f750e9d822b8c24f347cee45fa0efa0b20ffb4ee8d267bbe316a220e3207ceb44507a11a4692703c116ff07dccec633b48f980f1918c1e022b52088860ff88878079b9b683feb533d4ac83a03aec452c2710cb91fd693b2f33)
(br 111
(k 6 9 0x3330838faee7097e980bc6e04447fc0ee04c3ce5908119eab7b84bbbd30d0072bddd2c758d9c12eec343878c6542318381b1106d48b2632f331f7)
(br 153
(k 7 11 0x125a40b1ff86816748cc758c0755e0fd227c1ccc5a978b507191b10e0721c32071d45004cddc441d41ac3c6068f8805c3b387fc0d98467522f1fd6906dd202c3467c96102ccc1c1f15e328a0599bbea8330707c430ba49f339fb15fd2336f9077d00a11078703377e3066c60590d243311071901a261f18c2c33112fe1)
(k 7 12 0x228f886649070c21b148f88e7050883c38330bf5241c330ccecbb35a4f18c866088290276028763e20756a4d0876490921b42248eca449c90c611bf1d99978070c8a8ec0cf181ccc438a87785b19acbd84068282f0368552363b15408130d21ca913c9610bc4507a188a7f69203c670b633301d5)))))
(br 84
(k 8 12 0xb2e70c42f321d4207a97f0e9924341f1243461069ce6306c0861e70698c7c2475888221a63317301b005dc7c4448a49dd8c698fbacc61a03e4c60d8107615e70698c7c2459311d00ff87c84e3f23b02036021f9930040b18c047e414270cc1cee4a611304b09eb073d11840a333b8089ad8335b3192434ad81f50957cda58d2c2c342c9d8322f331641ac262124763212c4e773b00e7f692508d808298124b98c631e843487c9611fd5)
(br 85
(br 70
(k 7 11 0xc989440f8be80e320f8c23324b297f081607eec161249988b66527da88b665016656903efefa6ff207c5f4320f994bd3ef85ec811847c088ca1c066caffe1f31da979881ea2f204921eea2039f41b870020ee319063d60ccc49214c0b2811291f2fe173)
(k 7 12 0x3e86c5e130fa189f5c25ee623a6088b60b7b12bd61f1d34c6997b9808bfcb4cbd3ef841d0a65e05ea69f632e9bd83297e9b99380beec1ccc191786601730ebb889880f97989622132f503e5e61992d021f1107da6265e1fd03a3e3b989021f0127d50c2192f50fe826310587413d32f51b5))
(k 8 12 0x2a1f18e98621f1f701ff1d4b0b7aa8e0771f3748ea58f87607cc07b92f5499867aa2c7acc62ff05ea91f333730078f98a81ff394b771d9d61ff331d31111021e0a5944c14b2a382f77438f8c2238ee1e02a052b771f01d503f1207c7ddd4240ec084d479c110c50c311f52ddcc2354a22621cf80f511888da8a2152b42f1f112c62ee223fe0cc44692d87f541998595ec18b288e3111731f76f))))
(br 84
(k 8 14 0x63130f8660fb086313184032da498c7c07544307fc1ff1d1102c0b033a40519bb8eb180f82d8c870c88cc805ec205f483e481666c607c20747c16c7f47dc2d216dd6e10f90fc8191b3b8f889d20519992c2c7aa960226325131a7d60ff889623363810f8c6c2120c63a9208994430058c7604731302631a7eab084943699d474c08c6923a02c3ac6593303510b36206452fe03fd420a15ad28433c61a4b23a5e7613cb22c98cbc6c5845c81ffc6d716422630fe8c7a60efa3a75c692c90f8c64632c872044a4ecb3c24b2f3331)
(br 70
(k 7 11 0x1854595bc0ff9887c27df589f63fede40b4c4fb699981888611303d42f1ff3102f4fb184724b0f531532f10ec922ce99c21ff18c9f61ffd303fe3e6a1065422fe11f533025f2eb8325e763e865dc17cb9a30e5161b107c8e749dc0fff0979888e6124c3fe635e18dc21ff3165534f04b1f12e87d54717c4ca639e3183faa51053088cbb832c2625e2076624b6303262b2510375)
(k 7 10 0xc6c1ce1771d662099d62f131035907d7701988037d5163d307711190776f0370206221203a06b2178a632a16303319e3033190f3ad3b889883bb182d98d69dc446469b79642f127b18014c95a0742225fc201d434f00c311d1119511ff)))))
(br 94
(br 42
(br 84
(k 8 12 0x3c623a609640641ccd74c38fe48189d92476540c1d2f1204620fd81f20663590151852f54ffc030fdf6824ea8fd892116af5f083b19baac2e94b631f7503c4080877d5648c63a963e0c6ea3e19b29893833630e107c919a58614b1240c11354147ec610040103336381007ecffc6d2c4403a967ffd625ad87ec1403a3297d21aa9792c2c600a3ac6077b41d634b491f002ea9d66a923a18c012680a97aac21aa4e482180f28a712c7f41dca5e27b9d66aa719330f0b)
(br 99
(k 6 9 0x5980a6c6063296298a61e491fb3f50932a284145e6e2983649198583b2487cba93fe59204ffc53248784919d3b1818c806058a6621d43e40beb0ec0e04ffc4a814330381633fb35)
(k 8 14 0xc2e98718e111f00d64160a35566c22c80616672e0c66617020f82482f43a84d4edd47c3a8a8672e199d2ea62b2748cc92168f9e0339747590633b24ba8971f3187354c7c4ede0d5840d5d65d1c00d4c0375593140978807c640d4c0b00cc0c640303f61fd0307e14b0b533f5006a63a400a4979a98f8495302ddf8a7fc5fbdf8d3818c99832c9036961b83743838bc0d841b8394e03194953e10b350f)))
(br 50
(br 84
(k 8 12 0x4b248eca81fb0f0331fb2d87ea80abe8965e6607ecfefaac2c60683c1b9930faac6921d65b0fd502f4b330d43f616c3f55858c06ea40e9692320050d1b4b0961ac249950b007ec5f3634bd50d0b0bcc248ec040ce61dd2c0d8a92c920212ddc07eeed2ceb1acbcc3f6530ec3aa3e7681f2c618c7f54623aea0180fd8a8f9229218c2c3f020203fac3b2498c0f924a7881822630fd8661e6a82f02c88322f776b0d01492061667806ea00e47243bbe9225e1dba46377191d1f4b0ec3b653127)
(k 7 12 0x3a03735530f049a11fd0c481249a818eca80603b9718a3ac82f347248fe785e6de1027fe063aea2543c58ca9d40aa99d4188c9981a38248183eedea60181b1aa3e78492981b7ba8f8950cea80c24a3e7819978dc7f43703092330319096a72a1e16064032f0f27e101247dc640c2c07ecfd41fb030b4fd89))
(br 58
(k 7 11 0xd0229e7a388e5300dd5bc4a8763981525d449cf254491d8a25eeb02063a092ea530312c5324a1c273107c051f3c01ba83165276fe107c8e1fa8fc2e2440819819fa485812403054b0b0d086034b188eca825858963f92076058101524fc7587fc7c24e781a58e938eb3101ea0fd98c047f5409ff5f105eb8118c7c623a051189253de7fc315f31d0923b4b1f037567)
(br 84
(k 7 12 0x188e978819b184b19ea8259799b18781a923fa001336324c081ff1d2d87825dc8ff868c81a00f4f7190133410b20492b10508ffa585868c6490ffc7e24b18fe896311ff1d9503e41f068fb8188cc3ccbd525f30621fe1883ddae32198141d4b034c4bee41d0681a1d0f066161d810f9aa1131a11ff27)
(k 8 11 0x53204bc402c0c1ff00ba94d0ccbc0d054c3c332481ea62f10c5024903092330b29a7c0c54e7fc31198ff8fd40c648120492189247fc0e5474276b87ebaa1654c0c0ce491c0c85e191ff0d0b00c1ff0c232061609206823ea60c8a65e14cbcfc2597869387932c929862325842c4e3ee17881189793853a19504e11b112c273153648c8ff978f08408642c7dc030fba080742c5903193f94fd89)))))
(br 110
(br 42
(k 8 12 0x254c592f118c01270f00f330b07d4c1dc652c9c440151f09531904c1e4b83c7ec133128dad98108e8d9dc305f41cc119065070ca0e5fa76a32d885907c9611dc2a421076165b101c4b771d950cc109256ecc1dc647fc03ccc6c33775b11193d20992c1e665932584b1064cddd8c0420e663241d865c61108c249054151901cbccc3c04e903cccc2120a832926151430b00ccbc053c57d4258ef18194b03fc05dc3ad341ea0cc92b602652f92ced41887a85b0f0f808331fb65d3072767)
(k 8 12 0x2614cbc0d2a0bc42f1414f73f5254002324e22260069e119503f19271d2f90248923295033f1d064bc53dcd406a3a3219a0858214334c0d621d9506276d33b83111002b60c4025fa61e0988594cc65b10066a0510da60f90107fc0f9034b1d276712a0607d4c4e408197c8126449c7c051992502076a01806249397c827c224a048113b56500c26049951d032f904929a547f481031d09daa784e298613f28daa79fa818427331f513b5b3ed))
(br 118
(br 92
(br 50
(k 7 10 0x1a9665e61986ac33e161e07dc06624f83ee03871dc6401809790c481505437a181a7d843c898101fe0197c880602421203d0e370c9a8933e1d6636a221f4299b87fe1ffcff8c9aa7b8027706e19073b892812f91b5031d)
(k 8 13 0x6e328c9a8785824854646e2989382066a3a0d406c20cd22610331590328ccf8652f37351dc0204b08182fd367210611f5211659c0090848fb8002323ee9f21890be2eb1b403aa00995ccc1304bb7f761304ca0206420688449b083431af890ea80cd7c53cca6f3190b985b3807fa7b0a0419d94191fd59c0e4467018090848de18cf819910483302b5031d64201807d665910c45f1024bc65052101671ded))
(k 8 14 0x4900dd6423a198fb85b397d912099dace53c49981b1d2f10018eec65f74e260cc4c741d0347dc2e6449e772d998662184b03ed490665ee93b8332f3b807d3da423a5f6ce160ea254c6402a308561c330cc6c22151901977332fa70f0b0e8190b308bec04a066632249840799be81e5e07d4ef0f33190ba7130747689962b2c20e8018c998781a3ee124eb211d2fb0342117ccde21a3bda16ce0334ec2031a7031d5389b5))
(k 7 14 0x13c44c0f8c2270e07e9c4b8f86197134f119b5b30211909066d43097884c125f6ea09e92160949c1602c1c04a0ea90f70b1901a165e6605e96169204f0b2f02ceb0faac226096921625ba4764927096b52a4bef547505faa5f69e17c88ea2fb03db5d4dad3c3b08fb383084b0be987708c8210b27ead41c01c0f8412b54f189)))))
(br 178
(br 58
(br 102
(br 85
(br 84
(k 7 11 0x37d97c74e3c31809782a314799e63012ff0c4ff407a82c3bd607a8ffc0c140e988ca6d090090097b6eab789a6eb0023eeb731d614c547c24623a1b42a43808f86b050af5ea87a4902c5415310cc0b1509055a6630283a0b490103a70f402248542f6d19e3e03aa24854508a8bdb48124808e86b150ff45f32f8b5e981ee0587405243ff0503df)
(k 7 11 0x12a0580b4507aa0fed4cf6ac1bd81f80da99f063a1244901b5024b57b01f01b51d151fd1020fa48086ab0a7803021223e029236347552ad3418dfcf698eb09189d659d5837b152f309f65e00da898020eca88f9e05b443310eaf0f3153f204c6d308205874bcfed2406d4238243abe60e8be65e7a6054240a848927ed56ff2f98303))
(br 84
(k 7 10 0x9eb2758eb531fe71d64f610a71e7a11e7aa63e2998b989e130a7d6620ef1fce248638761c903ec6d26b0924e7319d60136bd8aa98fea9022ce685e0a97c8027fa2c82c14010c6034e32661e90ec247a48025e03fc1f2cd4c7876122a0ec7c264905c9030eca60531e011518c1524490025e43a3c022a761d62a01e73182c08a659311d)
(br 86
(k 7 10 0x2cb5532188e8de4f1021247e7318b14718ac979847e71856233639f02463810a6de63328b16359311a63194dec24e68e4e0fc126604e4874248e88109e707564be418ac8c2409d8cc24811dd303)
(k 7 13 0x631886129806b20745406c612314f013d90758c2c0f93a7c079a1983b271d813f00c9e7382732032783e3a7f6a14cfdcf1200f540e819883e470c4743324b240d9e018fa9f83e3ad1c3e14c7c2f347d520474fc0a8e82c94dec544e9f0322a3bd6d16f0050b330491df28540b054721c7f240322a77021f4322a05491d03df69))))
(br 94
(k 7 12 0x1bc311d0a6061384e2ff14c1ad6008ca3e78a69513b7f0962103bf72a70b0678aef83864418aa0a9c48066450f923e06249031d9500a0a988e90e07ef34bec008541ceb03942826e009d62a75b7e9061f7d2a3ea607455ca050540a1a01ac4631d81054c6308c3d60a0ea48028aee8ebdf4d4aa98f858018147604620ec3a53911f2767)
(k 8 13 0x4f0740c4e6a2492a06270652a0b4f053194f3f5e120413b7a040cf0a044d9461074c20e859aa78151f40802205848101a920401193313b3b505309d914d643a048740620d1559090ea98069cc27640340d7b153984aca383310d827a06c084a01104cc842405464534102ba6539509590c4090c8a892cf05424490637677032a3a065f20849c109394c66b0b24cd0949ccc31054bcd4c0d6431014533110892210850e0654759cb34080877c1c9f19b10919e1fb090b36a8a84979821df67538983)))
(br 50
(br 102
(br 84
(br 125
(k 6 11 0x5933c34590fb18271102a3a019798680d91198541d1ff0cc2a06b22c8358ea40747fda41a03e45fe3fe2f3112903ec60e962e6222c424221d0deb)
(br 111
(k 6 9 0x441a0532f315e70161d150d03aa661631f39c1ff11318c639ad80c344c00f343bebe70ccc2c63aec4631d0d02c3a731181)
(k 8 11 0x680b490307a1a1f0444cffc01b4b9c1a588547a1f11290440b1f90763e133ff179f58119101618dac37554c0d13443b58aeab0825110684a095840b150dd5139703b020255b1b1131898e708a28923a0ffdc22224f3815d563531f0445e6249ff8b64084dccc70581f08928107e4c627aa1a0206303590d07418c2da40c07e4c61ee17a828542c352446915cc0ff439ab52c230db72203ef0cbd52406818746197a8635387d5151f02c220041463151d818f)))
(br 86
(k 7 12 0x151d1bc0eedbee98222c8197c89f248194fd5a8a87a075418c040c07e51dcc1ffa3a040c4403054e60572466068eb21ddf1a60604e3f203e700cd32f30d088198c8ab4d8e04e73184e0958e7dcc179e981a3848018897c8d50e8c8340bcd641e32c69f01e1d8cc2b9e0042aa63358b18c9390e3fb0ccc60083a2b9e32229fa0cc44c66f0bcc112f903d331)
(br 72
(br 118
(k 6 10 0x6159030f20437b980cf44434d2e2f01398981d1508f582a130b02ab20a8e825490b030d)
(k 8 11 0xc3ce00e043e588cd1c4402c4d84b1330162d6881ed7d6185ac7cd105818a86805e6362a3e0cc0d1c1f378662c8a87aee060a22198222a3458408c38a97a8c207da20b7b0e8a97812b08110ef58ab598e69889e823a20a1bbe02627650b7a65306c7f629bbea87f38d547079aa1d1f1223619bb818883634c0c260e88ed8bc4e04c1f11db0661e65e02f5b13d37b04c4ee613c52411d303e1054264091e2e10cc7e44d6c134081902438a82f3fb491fd50d01))
(k 8 12 0x16724191b4025e6606226784a150333c67c7a93c40f6c0104dec01032f0d07c1fe703e4e67888683e1d38444e19f6f0333ff0340d492f3890160a058928e1e9242a221a178250088802163267c206d20758c36a491f92188a2923a7085e7f602c54023266d20fec7c09a8b28d1e10fe718cb20f6f0125f21fdb687758b9f088f4707463077ac010a8ccbfc7cca2639e238f4622c5cd320a8c474e447144f564128f46232eede07615814523c1392248313b0ac08e8023fb0ee4a15024ee4301193303111ff))))
(br 94
(br 84
(k 8 12 0x608d56f86805910661f247c15028cd641892476543d18c19d502a322fb1fb1f45e871642f2f3054ffc1c87c3df1f1641d07964c6bfa0547c330285477acc54ceb0665f67f1631d62fb190765454eb07ecc92fb6307ffbe1d18c31cbea987be01a642fb0cbd8fda98a8f80299e08e62200a0e008c99b1c08c64ac78032f3df03ea198ca54332fb630bed2a1e6a921605e7d63e07e64063f614c661e0554d223e18c2c3f0202187223e0fa2a3b031e0ed94220f3127)
(k 7 11 0x367835596f0c41618a989281031d09c277b0b2660ab354c0c2737d2a2702c4ed600d643e0b1947cf0033537c7d1d2ade14c16350714c1632092150d0b1aca85303069387f082f3218c80aa98187416834fd03ea600c03e1594733c15028928101030bdf89))
(br 86
(br 112
(k 6 9 0x19c1283ea07d664e6c6033167590d5320d412c606308c22d4d40857543d0a859610a806666a20484337701b50f)
(k 8 13 0xf0cd9d6427e866454099f7c8433098901e4219cd566d40873221450f00d154558ac80f188a80d490360402e98d407a808890da83b314080f98887a04546707a4818eca800f51e8a8197c84ac80c87ccc41a2a3a00cbe56a1e0742118ac8f98311d0c662b39ace1bdbece024f421010301a62590b2060186848ac4a980bcd3f79c1b1244812065a88908b517d8a8b1092f316a22e6b30f4253303c3b090346b6a8915035947))
(br 110
(br 84
(br 112
(k 7 10 0x2c4bc84251e8f811130448473e68443b12f58f833110474c7ec1d0bf63266810c63a0588816ca263b8f9a8280c8fa982f61c0a2819c30420f0f30ff330111314c7c2f219f3910ca427398c251113b101006b21f07866b11131)
(k 8 11 0x5edf0052566e48cc64128980f52d80878132c484b181356510f923f6a1026aca08596c40074c8401d51a8e8616539c3c3d0aac877e73184ab22498cd4740e54046449203864547c3132862b202259c3df0b3ab6a0082a3606455643d772f31f1f30623a6510e00a7ada802370f4025e0e008c8fe6a982dca826198781e036a0902a0103dfb303f72a06c4c151f004877c44332c821b119bb82f0cad5923e0f6163066226318e040c998752419b2866221d210c63ac91f350b))
(k 6 9 0x2540c5f21380be14089da84e0623b2a5f2221842f01139443cb100f1ffc6a32c6430b3313b3))
(k 5 8 0x3080cbb998a8587419a7e419928fa83c2c4cb30684306a28cc0c310780915035389)))))
(br 102
(br 84
(k 7 12 0x4f099d6628609eb3a60047c64c78b6a27a6998888513d18a198dcc02d8cb2660f42a05591d7c20963c903044c6144546905490a2860ff83ffd6220484a05eb638103fe220fc81ffeb0a9da18662f159311d07c860f93d6c06278ee3ec634862770c4531f6914d92c2c63fa3483f23ff112cef8316f10613ff1f270c43e2259d3d5)
(k 8 13 0xc63fae16f0b20b330c7d61d8cc93b23a1e8045e153ac17240c0eb18199858c24a20f6f16c32d9054c91981ac861298a8740a8e81b1a786118a187a31590263101e98758cbc437ef9443328a3c02588ccc4188ca7deb83d189473cb16f09e7a490989e62b6e60787c6f2d988e8b619b947ab2064cddcc91246d811d1b03111ff0b2c90e81823848a662c61118c2d9888b98223a3fe0740c0f42b921d0359086b60972431408e818897c8311d031194311c0eac83a22639e03a6222b602a62a6b13989faac6be6c94fd83))
(br 86
(k 7 10 0x846c824b68e273308fb22cc6a0965210123793d9d849704a3acd8803c0d6442c22ca389f242113cde0481ec8151eea87bbe5891cb1610a85f22f3032069fa7a1227e82a1e8540cbe4ce62b2a6086430220459030550cbe56a01822438103b1ca18898881b50b222370da7e90af9ca80500a48ce6215531d)
(k 8 14 0x27660cc22265904d02014842c00854c54c759c0c47400087897a080232a61e02f3a1415364a3f09fa8078183b0347c910e8e3e07ac4b60151c1b87a4e485816031d350a606cf3783d01ac82cbc429988632f101c08eef82981ac8eb6f80e046fbad4cc47421f25844e3ac1fb318feb7f354c7c1ab18033ff31c0821f5587241fb164018a9ffefa98f81519ea819adea8dbd66a02baafe221bac33632d1fd0f0b6769)))))
(br 186
(br 58
(br 102
(br 169
(br 192
(k 6 8 0x279061a3f1bcbec239f9389e18cfd1e7c433187fc4f034fed44c4f0689e3fe03a1a592f98300282ea6903)
(br 160
(k 7 12 0x3f1ff0260d5b0158c134fb7ba80d1fd18c1a2627bd0012ff1d0f48ebe9f0c49e0c0087f8ea228eda43cc0ff05f3b60ff1501c1fe22ed8085f35706cb0bfae2f9e834bf9dfaa405fc00835037e451da0841451d8b20d2f9075076334834698bf67c46906b657cdc25fe2f94ff6d03)
(k 8 11 0xd11cfc9e12deca206128f4258ec0c67818684c056c548a952027fa17c941f9381a265483ccfe7703012a40f30715050e7720281305289fc8d94ff0294402de898788134ff144949f2f56a2697b60e12c0c0680d2c4989ef4c43f0680c053fc23834260209a587662b61067e18b293865bd1305d7ab0340c662dae60768e121cd8c7662825fe12c3b31ab11cb406b991c068994844b858dccc5b43123906690316a06130d015b0962c834c5b41c92c3404ff40189c0ec600cc56429208b42a010d052f)))
(br 145
(k 8 12 0x2f0c8a46bd5828c914c836b05ab0702f1b6d03a168fca9d84e489cf5c6b04c141c0d01a520a0e83644bead2c150ff7b56244e6297d17b6a88e71f89873a7d8d3aa7e8e074fdce3e3bc74bd654181fd70deb48260c8e87dd40c038e454d31300f36de4a84810fddbea546c5e8fe8751f2f302c7e26075bfc29810f8197868081a1f244020613e036969878802417d7513c1a0aba83b06a60740eedb58080f8eb580f9d73b2d1bc1a1d8750f117eb5818a23b2209effe69bd0760df4a401db506412fd458f)
(br 163
(k 7 11 0x52060758c89355d79cd21d58d2c7c39ca6f45931ba89841819ceea121f03f91008a84a015f1382500a1818ec082a010ca4f73de875979a7c07ceea12298750f9d70ea0baa39cc6ea067e8e0d28663bd1062a4193a98d23a10cb6036900d64016a93ee603637531)
(k 8 10 0x150ea1209de80922098087a1503a132901050d005151ea2ac813e44f57c4e07f4346d750760c554c9f1644c9f0a8e800435ce0a2a8a03ad6de07f86ae5320c6643b06a6ee0fc4c8e02a9e124091f54008f84c3f470504d479c0a8da8f3d4f532045d94e3cf41ebb81f3d8f0a71e2f31c3f2ada962a41fbb29a585e60300eee04b517843bbd3130132417e494202f6006843597e48183e2f56b7e022d4047f41f031d150d1b))))
(br 94
(k 8 13 0x3f0194c0caf8b206ea9ee25841490b1381fa9a7ba3e78ea09ccc4113a983b478fbaa7b81f75e16f0c447938a22502af8752f51073c955f031d44b47938f8ea0834276be621397cc1380dd5f604051d494014fd040c271440e0403139d47c653dc7400d9604654700347a0a499e5f4700b1e1b18c47a08199819c7a0a5526042c310184aa481e78ea28818753b315f1d40923b5f30175126540e047400433038f810038f811d27bd14c5f4fd0c88e0a83e0231534189)
(br 86
(br 112
(k 4 6 0x1bc7dbd0c564024ec668f4765)
(br 92
(k 6 10 0x4212085026a3a108be216f3ac211fb085bc3b90818488f5f018be6221032be0c81c08ea7b8306057cf6401c08e818806041206437a0342416c84267c595f89)
(k 8 12 0x93389076063107ec17ceba3c320703491d224668e97d88915190228a8040c744217c84fd3b198ea24c5054c0e71553034c666131202a0a81a982f903334159019afbdacc063f61cc335d86602068213b28e00903bd0245e8481a28018fda387a068a84a9ec80f42a125f2a6b21d9243106a9862be1a821084bf57cc3240e98d53dc812074c24868853f6f439cecc41b2100ebe9224801bb3b812f9031d95)))
(br 110
(k 8 13 0x2fda89c0cc933fe06049415fd030049cbe41d9247ed4d400f901491dc093de81985c087c19926f40f640cc6404818924e5f209833032989dbf842fa48335f13b53504c492997c1c109980102afa4a08014995bd6514c3b4a82ca60740cbe4d45307622a48e82aa61244d7c17c752400c7464cc2cd6d41042a3aa60cc5f49070b4adea78331a938a69513de8531f076335f13b5b3)
(k 6 11 0x4d044e03c413e12f03e2be304cc01909d84beba8b52d54e248900447b68a8433e5f0540d8cf85b40206120c67c36c88040c051296a0618c7e48f1d8cc3e40702315f1d7551)))))
(br 94
(br 102
(br 78
(k 8 12 0x8e01a482b2e9501a3181858490f107f5f4745b16c740b1eb985f34f8a1a541f206220780d3c52c08869d67b3adcc3c3b03d8c05b183e405c7a1a490201033ab0cdf45f3e1985a58881f081609616069203e56c030021f20a17020081b06c662216534b06c540b16c05243c334f82c19878877422a1b4563c1246622630b0229f667cf8822be606028faa01ec6665301ff4317c3fe010f91d3b00177028ec008799818028087cba80177204ec178099ad8332f1ff1131)
(k 5 8 0x7f540c999891fce0672faa19988332fd0336d0cc04bf57ce3c086110f2f33e103))
(br 112
(k 6 10 0x19e634b478f8c60307c06028f811d04b1d29bb846be80a482a418081e61780a58c4cd1e1e23c3f8447924a1005f52c3c00dac11458f81124478a8017d4b0f02a018f811dbd)
(br 152
(k 6 9 0x93c23fe350b0f022361523a048f006044680942361e937a124d4006770207fcecc4018089eae33549194f706c9617cecc40c40cee04408788750180d081b013fb49bd1d)
(k 8 13 0x330b0c6241d0cc921606a16668e5f603fa161e058169fb1224833d511c8f81112485de881248e91c199fa83a0f350441b18ccc541b0287f6670219a391e937a160f97a1d0783e5e63e60023a7f79a002961e16a65f60e0c47406c7c3c0aa7b8e8061f89532386601422530bccc043f51a8abb858c8060f8594f747cf0a62ade3184407d754451ef400888009ff802c66a2a1a87ed3e18af8813ff034f701d87c8097cc44797c03010f981bd1d75))))
(br 102
(br 166
(br 91
(k 8 12 0x627618998310fc88d6e6534b00ee68703a9609ed43fe66324a1ac0c66029144b188ec88c397075140ff61998c86299531509635c7c88969953019e14b03fe3dccf4051e88b2e8f2ec1d1ff3106218dd8e818bfb9a64bb1d454b95244c64b18806633d0621f4b1d01f1d4b0993e0a8bd0ffad57c47cc74c51417e87f81512cbe189f727a828e76e340f0f91c0bfd3f4b6638318c9adbb5135b77a62a606a878f997e87f807178680e1f3d50c474bf5d81c17878f981ed8e119c33301)
(k 8 14 0x3e0c18c183fe136f35417c5d51c7a0fd303590709989de855b0c1fe2f7336d860ff178094ef43c188554c9f0c49cce0cb500f03e1d375630a67a14cf429878a6751f0980f080741406048d1d83a0a5315d507a478313e15477509e702627384630be45ea0a9e2077a03ac605a9a58c60083a2aa6620260266688952a014b2540b530cca6022bab6a14c740aea97981d6f7030656a4f06019f45f207c542603e10543307c3313e10107c031d4bb5d30d))
(br 202
(br 160
(k 6 10 0x1020d3790e07c21e80f06a494c15248cc44040753f4444fd0d6dbd047122330cc0444c57cd3f403d092fd6f9f1d3006222ac7a2200206dee1b760c4741b1983633d303db2f983)
(k 8 13 0x6af389617fa3887b51f0b77a2622204977600f513078af782a49a5a061f5434040d6e6220fb4436ac08b9c17b6c17c2077bf5436d40681e87ab0600f074456cca03dbabbd0149002c3d8c0cde03c0f0581a580262220f52c09846ec16d5010925eda1b6a00c4025e9e21e861797f888110197868316306806224f7a015430f0127c014f88a58b2630c606270d090c62a9f05e022227318333))
(br 190
(k 8 12 0x738783654153b01ff191533033b50d033b50d1fd0921a0a836662da487a18018d8689ef407c0c44bde70d31302ccc1f05a4daaf4378404089021a0200c4495e72541f00b876c161a2a00cbd251302acd448940d1c7541c09d81e81ac89c151380434cc2408311db010d138835904aadde88a0c9cecc4165ce1e004da5fa223fe068024f7a03c57d40ab4cbf4bd408a7e9f4068e80cbe76c2fd27838f)
(k 8 11 0x3199825804bccc441b4492f011b0da012f330db5007a60ccc4330db583001490f0740f43630cd1e4785e668606602b6004cc0c9c734a82f0f01002660636220046c2d4bc04cc2482aa6f71e1b7a06d0a85e02661b6a0330d4b164113331b58308f11430449c09606022f33054031380c786def180f80c36ac1cc21daaf4bc3784042f444251e86a59ce0740c445eea868a875e707dcebd3240c446adaaf434046c081091be721965d411c3f6abdd511c061231113b1f43febd8f1f1))))
(br 86
(br 166
(k 8 13 0xe84a4207607c88988e86a87cf812064202031808940dd48401855d4250a80ccd651c01f32fb5a8e9881e993d1106610986070c8bc752c048903e61e09593d0300c0240d1c62b230c5a83c3864c474554c07cc87511210c40da99e897b52294c556468a59224b177224b013104d3b3140881bb4b030622207cc4476050303fc035ae1b6e3461864c54c54765418ac8128cc6409464ced51d948f005f400366661e629986666a32479f6f41525832622982f1f33301b50f27)
(br 202
(k 8 12 0x4b12da9387a24030554cbe3b562643d12019025fbd02a11b50f1d0114c490752e54092860747cc0c3e54a647151037a89075bb29908785306a581e92176bd4b0321408e808d82fa7e8e8299e8a62ab20a902495f1249615531d2f98f1b43543c09030890811431d0101d031f305e079a895300c1881ac85f6128e05f62f0f09094254900f0143811d00c8e04ad4f5657c6183ccdbab0f001210fbd2733)
(k 7 11 0xb5006bd126d476542cc0600dead4cc3c9c00c76541101a2a950c57c743117ccd66d4b52c83c9f8c19062b20a862be3b6a019971d1536861dd97b6c051eea06c3b0b3dbbd0111210256ab20be766200cee048f0350f0d40d7c05241aa48010f1b151d950810280de96447a3ad5943306b7a028f0f278d)))
(k 7 13 0x74010160f301559987938396a24af833b51313895138e84fc22205fb5133502c124072a0b074fd0097856c0477311327111dcbe95092009983817a285e6602ee4e1f7a06616534a81e4f7a04c02affe161e13330702a1e1304ccddc620f80b331335b5b399)))))
(br 102
(br 160
(br 180
(k 7 11 0x2494c4925dd8e7052919802bb04a6b052919818df20f13587c4011482bd86b49258014925e48820280dd89e1f3956c3e20f994c4f0fa4b58020a8a3334d0669ad881e929925ac3f2f8294eb801051d)
(br 84
(k 8 11 0x1b00e0d2a3a494298f8dc982503e5184621f0fb0cca94503dc77931dd141f6fe612c9392729981a03279a63e8a27d8cd31f4ffd72f92043612497ae2492c74b429251f1096292d394524a40b946c3121daec21f64083e92408d8770d4b456b0a49322bf99bf406858c453148f80d0b1147dec14968524a0f80ebea837a283ef5cdf214badbf4252f5730f449c9148cc771247c968a0620a54812492e4c01451d05)
(br 216
(k 7 14 0xcc6c3dc2519866360d7293b2d03a524bd3261d976330cc1f3b292d0cc531d948d853358dbdf28199683e130612919eba7c9ea89e39309246625730fb11c3e0987d803260837aca0d419d45f291d507abae12ad67f241148023b9325402290fb7b0945f0fb0cb7ae706c9b986b1d9cf9a521292c76660601849258190231bd931d05)
(k 8 11 0x13c6ba28681a20b293ef44fe484b030c503263a17d3e9e0d12d02068b060a414f603dc0d012ff077024b5b0924b1d2d0a4e64a4a866020b260f83406068cc92748cc923a0924bd2e6b617ca402739ce6903068bedee62f89649031d05450a65ad313ccb7a7503b29057b002129ac76520a061f8cb7a0301a3eebd2ff0340da7de836eab64a804e60b2602a1ce602b4c06ad86606ea2d8066505bdd745e16f9))))
(br 166
(k 7 10 0x1bbb184968a0987a95eb6892c3fc48988454b950313b30a28cc04bc30a283d1b538724400c08b20d3124dd20c5cc352c008982a2822b29886d4cb9002df3ae28814fe4010047dcbf4ceac0352c6c12cf46d4c0ee4c370209b081d0f92194c1a968a0a24a360f41d254b9f3319)
(br 164
(k 8 14 0x3ed44962f01a161aef4fc0b3284e7ea62e41c4e3a0a0963a0e1887d896452509c0e948182f48620c40bae8e07d8144c0fa58b605314504e5f315307f024b188e9d83a0d07a29a4a780b490d51034a604c8e03bd13d4c37f8187c7524fc6c04acb7a6f0692206a2196f4e907da7989262a64d040f7913f0fc639f1040c0d278fb97c836498020698a28361e25e0d2e622a0988e5bd01d7104d70fe5fcc5f896be418f7a7f878c9826517d075b12ca217eba41c6440a4cfc1a0ca4c0e82c3c4bc0c0e862ca7e4e02c34bd3f130533)
(br 158
(k 6 8 0x372a248c233090ccc422b08cc22b0925ac04bc689d87603c4a2b6362857676488046daf5c3b0ed843b08e1f01496b2f7d)
(k 8 13 0xc40a5e1f634464624ac205a39ca75d1d020a4083294828c80f87d8297848c4ec309420b5202811dfc45fa66610f702d48330f702eb8c845611988a92115840d0187d25ac0f119a8414bc04168c81f112c660ca0adfe1f2950eb92b0882209784a3e20c241a11992eb9d80d0a576061f6b07c45ec207c6ec451241d0fa5dd979d9ae25979981499232204a5af975c0683e92d65e397244bbb1f11b0341f09f39ae1d6320449409a67513d76fb0d701d097b9ce3f018d8a51c4702c3a922ec5236277a3305017d)))))
(br 110
(k 7 13 0x9966d9698d92f933090fa3765102096541bd031831d5eaf816d04322f9330e9faaccab012c62127813665f6092616310b293d06f42c2f8dc188e99506f54c298757a9e00a3f642ca102c25e8cd7c4eced40eaf4040eaf405f46937033b3b5014811dbdab27)
(br 94
(br 84
(k 7 12 0x17f98964479dc0b2a11e972a3940a023700b931e259981a480a7507ec270c8199c08582581ca84f9207ecbec37270dcef2aa612cbcc77eb07dc3f602b184b77ebd50921d82c792c0dd47c198ec3b513a4274a82c78661b1d8c60a030206e065147f48274ac782a48030b1d606015aac63eea478c11f1140a1aef2a96254ec8f05311d)
(k 7 12 0x14c0a1dc640aea06138531f114dac328f9e23964531f00c9f3040c7dd447ba93b7833c040c17f80e3c3f6ca8e2711e927488f754aa48c2496b06606018fa892635f05471241ba3d256c0f90fd88f4103c112b1e0b021608f055f4917cc447af8821dca8189c126540c4e01ba9bc08ede8ab1ba984f0fa982c1fa9a38c831532042c53474102c312393d4c311d4fd89))
(br 86
(k 8 13 0xdd3e07ee0407aaf98481de83bb18ee256fd502477a76ab040d9c318ea27210342f93390b9acc25940209983584240c0193e030d09472f90ea04a3979a7c60c086e1b97d80f55f3750028e61411dc6e1b80ca8481deec80413361030911f9204820bd848199a397c8533a87525032114cea62ceb2020848c99a39562f8c93f42118a0a9873f587ec1a1216c240937f87ec7dc002c61fb6f7002c6be7aace42eb1218902014c4ec214b06e8fd101405240c188620121677509fa09bd002420298b3a983f60323c0b02315f1d)
(br 118
(k 8 12 0xbd4499c1c0f54e240ea9b38c8161dc19330b1b57c0f7029dc0474452981d1989afc4da8e7069798c2911e8043d308fd818be73924ddbc081913bd3818eda80321001e09bc0801372109031375f1dbd000484667ddc108fb97df45f004bef6034245d8090b9874de243d40862b23041a9631835242c00af886ff6148f58196bb0807546d3b982c21dc94ca02060633319770ee0097e09bb9908810f9108c48f3b9289224b580782da408dfe4263011d6775)
(k 7 12 0x13c2ca71e1909e160341e1d959805137502cb225a3c0a1d60aebaab31310e760d8c2f6733709e3c7d9c18765044e1c242028712c490d808023e21d8213319d24075c24814041df40253ec24858c626304248784bcdc6711c244931812671cf8704b905138f75bd))))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 4) 279 (0x40008910000000000000000000000000000000, 0x1010840400100000000000000000000000000000) :=
  (br 157
(br 162
(br 109
(br 96
(k 7 11 0x1ece225244e7573885d4d149fd467ca9410f4090b9ce358fab48d066c4f9284d9f0dae80947fbc8d046402dbece0a0900c9e5d56a881667b78da5d20b88bb2265bbc5d658f8a6919b8b52177c06670247dc7c853f10093d03dd214032143cc489e83ec7ccfc55aa23b43eead411787)
(k 8 13 0xce215d46fc3b3e28360e23e33efa87170244119478e23ea1d9e641941485876705e612eb8a0d882fa87173f1cb03f5670f4c81eae3681d967f4d8643f92c7ba93627cf8bbc9364cc38a14dae8da146506f292e84d2ff179e591ab86fc3b393f144090e3ecf322680a9b269489b960bcf161dd4dc179ba87582a1c871f679912287672785e6eb8a826a02a4465b9816c43f9b93e324a0d6ce3202d9cea6e9a0e27e26ebfa86a9f8ba8f9b38033aa143e626b5b3e28cf32178777))
(br 102
(br 188
(k 6 9 0x2897d3e56abcad5f4f83ee51568fe87880fb7b5793e76054141f2c068f85697dc5453fbae9890e33e335440aaf1577)
(k 8 13 0x32c4a09a3e35abe2b47ba9290a21e31ea5c734543b1c6a43b2a6bf8d0412c9e0f0f1e703dc0f7149fd447f3b07e37aa31493cd57395c3e3be65aed7b8cf88104f7f57c4b2d746c38c8f2d1282166041a57a78a21e11abdc454279181b56c49ddc67c6409f7ecda90f897c807d838a87f2e91cf97e82a323387dc50d689638e393e3eba460ba9f3e13c1abaad1579e304dad5f0469f3e6386d23ad1513c41710ec358ed048c7c0d38e38a2055b48eb47f43c4076af2f9719f13c240a29e710f16dad1044b5d028d64b23174ec7e2415779b))
(br 158
(k 7 11 0xa2071320e1ee41096a13df1b98b309009afe303dc7c624599d43b31c484e2867e39909f3dd482787b9f88f8ab62545f4750cf323abcf18092319ab2669ec7f14151b85d1f67990ce0f70aac82d44d406c26cc465103c0d8548dc41048dc41f3897c9a9e6640ecd4463f8a1e20582a910902a13ce1ca15092336d46b41d8483b099d0969109231f899b)
(br 123
(k 6 10 0x15750b09a3b8c8fe281049a6a23372161c2581a14647c2098dec9a669f536668c80fb7b87150f99)
(k 8 13 0x10e2a850069f1212215bc252161c2a828c50bed54161c56049eb22f8a24c8c83d094cc38ab890e43cc86c7c4489e5d675913c3f8a17dc40863287255f42c0cc8630f5c4634f370909e713184cf8919f1b98a03ddf40a9109b11f442e59ba680482c657ccb059b8551f9f25028f29f6267c289a81e4884c49bae8f8b281f9b97423419903faba150ab02af82104dcfa8731862955742b020a0e66e1b4f51590513f10f0b1340bd45ef36960a1b05ee0a6e33ded224d411fe9)))))
(br 155
(br 109
(br 154
(k 7 11 0x2248eb438cc9d65c3ac1b143895d12f63887312035a5d19c75c5103724f507f942b5cb83971913c418cad4931127ff9a13c3c45e72475a14975cc3a8bd3c1959d136a0491883318e465d72d34dc4bbda0413472df06e2028bd50244996779901e35b063262cbda832065dc140f8bb89b762f977587)
(br 168
(k 8 11 0x38b39beb5890cf46ea33cc84a8eaf3c65a9c48775777f2245a95df523466c86f5b752bbc83832df0de536a04ade56b60c5ab28cf070c96a3d038913cedeb2440c0d279aa06de2eb8a10612a440c379cad84ec8ce0196cc61d8e6723ea12ca1be0e48c799ff96c4883dec4912225fc8907e11cdb499018e6b6dee24d9220e17a6c6707df26ccb67c519625488185ecb67197523)
(br 119
(k 7 9 0x175c4eace2e94f5b120ae0efa1d5e65cb702433135b060d63f71ece43ee6c07d8e24f91090334f135a38a25748c41b3ce45d41f58090391006ce3ec19d65b237105d391f92447d4d3b4f17)
(k 8 14 0x20cca4f3a8895d2339cb66796c0fbd54f1701781974888144c180a9117ad0b581488bae81744ae9181705f1dc43b13e566440135871db21d2f76770326060029197a92a0e1f7361ec730e4a82bb90e055d0cbc54d1529bcb9197014020396b2f503cd87d8f262e5cb9765fb4487228a79c72d741bed653ce20ebce650fc8b6657b1f51d7ac9e7139779309e031702cd3bb40c5d7429d4206995d232f67))))
(br 97
(br 119
(k 7 11 0xbb465e27241e3873631d833a898c76e6da19d457a830be48c0f91558d94893d85b0fcec8eea27ee2d83ea1a4d8fcb995b0b467212395ccad5188d5f8e175cce4ad24dcb361766db4488f7275a0f896e74e55d7d3b17)
(br 110
(k 7 11 0xed0a152f9029321e14be07c6f5de6e24ced6c035d6517c439f536762a2e2ea6cad4b99a815d2f2f8ba6eda174479e0917b3a232ec080e9d0bd96765ea88290f11797b96465fe2e9270e2e8c85fe93408ee0f165d194643e6b2d02de6f0a1f47d17e71367d179319b363eab5ed5ede2a21c3ec152161c91cb375f39)
(br 111
(k 7 12 0x500a1f6be370a85d07dd990640aab2c28152fd982683edbd4e70a03650ddb58c1fb3782a37a3145b42eb21f5ed02370aa14850f917481031b82e2a268161684ec232e9ce4f146a213dcc8cbfcdc4f37cb64f375f0def62a09e9a6e7393d7444918326f83ad8539)
(k 7 12 0x4482ea14fc4eece895921c3e9d818599b3e8a815ad2b5f4ad875f1719e766d25f1c3b26ddc5c9d174aa23c725db46c88c1fd3b9b172f26cba4ea8ddc2312edb3a0bae97b3877328cedb3a233715b8e3bab45c3b014668288e4f1c0c54a32a92e05416b45c37235fb7))))
(br 89
(k 7 12 0xad0af5a3eb066faa9062e1ba5daa4b9da17142bbcb14375525c6e32cdd2e74bbb583977194d5759c3b8f336d65d1751590aa6d971aa0fb1dd697424754ee5c7d0ee4c7d176450c7d0230f13b35c983ed23aaa22f3e4287639522dab206599b5d459ab84887c9db29185d7d39eb4722eac85915510152f3ad23073ce508e454ad2e88c23912f3b1709)
(k 7 13 0x27c1272370253e4a15d6456a6c4de5a1c957d0a2688c23d937096f0b65d370ba1a2e0ba1aa38a1da2911846a26e01a14532e3f20dc956c1f81806c70e18e14ce348fc0d76640dc46c60d1f4236ed68232f6d038912211d681f276250306e4673b22b4dc5f9b8e5cc449b88c73036365244ba176fc913b0333406137c64bce0d15170981))))
(br 92
(br 197
(br 109
(br 154
(k 5 7 0x731f21c83e0c03c7d414f4dc050080fa9c80c1c380ff8341)
(k 8 12 0x32890788125e2e19dc40faad8487ee0c7d4da0c4bcd84afa03ee1c12adbe88137ad9bc183bc93604bae8f1b04a360efa039bd180f3f93e4b364d8bc320788bc3ec078c786495040fa848640f108305078a0eb8831e26814bcbd49b1bcdfe2f30faa083f6048fa8f8791f5df07372307ec861bcffc86f21bf1f543c8fa841431fb07f5091050c96042192b793c0c2526c19873726c0119438d86a824986c5e419711e360d9281e2019780906040250f826e0252e6a82de1ae5d1e234f2f3c5))
(br 111
(k 8 12 0x1c414a237a0441713f110271378926c17970e2ca6e0ddcc1b1bcdb69f9821878a92c194dc8dc411b68af0bcdccdd96041de282f8565c6f5eaa1049457e58bcdc8dbe3e47d13c1e03e43eb3ee26e076aa511048c3fdbc3cbed980bcc34de04e2ca1f544814d89e40c4a091b681b104950c3e21b9dbc03ec8277aa9e2046c0bcfb43eebe679970d170f10390d1f506de73644686063280c6d2f30d810b6433908db5c4055f40ff410fb0e37b57a09280aec83839410af1cb98a60f69b20e23376f83)
(k 8 12 0x956c3cca38e3ab92e0973bce3e2887e3ce1e07d8790f1974f179f02f33287c9d2c70ff5bf541ae701ad52f34f1fc51f4713705e157db309d3c87ec89e3eda40823414f2046c4bd2205360e24702826e439043ec1bb68760ff1ca09b22a859702bb20ff4bcc7c95bf041c6f4ce5e51034de4f171c60a83bea5c4093dfda5e49b0e2360a83be8de8c24b7879670d0bcd3f1413d02da259b31c1f625410bcc6ae79c6244d790e6da5e6e46850b)))
(br 204
(br 86
(k 7 10 0x18a850de71c11b42325076256f410908c4185215b2758a05f4c74a08dd558a0e3288101218587046120dc1c46420dbaa031b4bcc7c093390e2ca836c09bc1e07b8e081e6f6a8da0601df6cc87850915)
(br 76
(k 7 13 0x1b90f0a02c3c120bcc2c1798790851879b2cdcda4109e105f616378488417d83a1506f48c2b8788217d87dd0b0e133a06e416f1c594255421cbcc7c2fb102da5e616104bec4f030dc4a4db6823df4108285df872f321c5)
(k 7 14 0xaa1643e07c14247de741b8f8e2a1419e3c8c03f3e4b3638e7c1cf18acb8e9c104a4d6f093720aa89b368d8124d03e7c952e410516d0f0e37a126f3a2f84a97030952e0f887559c19d8c463e00b2a5e6672137c5429f8e580e0247de744f76f9be0e05415a714218503f9b9048c2c3188c2c4f1fc5000f0b7d048c863ec04ce812aa37c2afa13c7cdf2137016da1597c53f12f)))
(br 182
(k 7 11 0xc703c5c911c9b4156041fb3d38208cdc76429c86e3b07ab672ca1d8b84891cab68480e64654c7871fc506a0d2058f14010bcc718937230b12e5e19e560c19e5e1e1401e67630b014a844c2808c86fc4839b918218bcf7e24df8305e872f335c521)
(br 180
(k 5 9 0xd908256c078d85b14cb9d016da4f8b81797998f1484040b519833ac515)
(k 8 12 0x7287ee0c8614e901c5eb6a62b2d9e44370e07f817938702ec51501609b33289a430a3203fcfd410e2ca85645dc0c92afe8721cf48465846fedae236c08e23161c40e2cab2b1c1fb81e0e0262ca86ab1873d78b0e420a01c2c0f86f8f8c390e2ca85408716546290c39ec880bc70393d0905b7831eae2832737f21e148534dc2f0e417e29ca39858721196e6659b8f662b997b68e263858790f171506b771705de41b84aa80d3185805371f16a6e6ab390e6b0321c59597)))))
(br 85
(br 204
(br 86
(k 7 11 0x42aae08d5018b90897855693b7a4288cbe4aa4b90436a1c6c8269b54541c462f86c0511b5456b45c2404a3ea12ca0be6043eadf09e5e61f7b50243ea06b21bf4c5f22312e3ee13db4bcc9785b503eb8e21031f015d5b517c9be15d317c5)
(br 76
(k 6 11 0x19d746799c2cb2a225cba419d2f48d5c13decc0c3ee27b3803179ef863884de174e124fff7d9c709780c1ffefb3918fe28065913f0e4f99e749e091f55)
(br 56
(k 6 11 0xd92f40a9b9778d5e746f8ce161fcdd5a412b45eda13b2568126e5d5723304175c52f8e16d256815d524c0d7441275f52e0585421058561eb43c4058da475a5d2f17)
(k 7 12 0x13a014b2aa4b8b8fb89d373692e9f252ea888712a5e743719e5f141759ae8f8838829ba5c555d8517b6669067df04ce8b832d38412e8fefb380204aed996a02b2e5db5007aacf4e0d72e0a82976d4972eb3ef8be292a049642e2a74a083e175d5506d10f0918dac7692a8d307f848c42ae8045d36cb9fa8ca2ab7c7d9f14368041b4bcf165cbb6a67178fb2f))))
(br 170
(k 7 14 0x59d20ae0e6e0ff0c8a2239b0ae6e4386614e410e2955063ccd4550ce17c8ed0367179b097a90aa4c5df47f412e162a2ef3c62d55c23c50123eaa2a85de42177c7ca2b32b84f4f8f95d546726c7dc7203a08baf9e59261c98221054247e77420848823921cf024df104a25f22ee29f890c7690b0838a420f83fa1621170961621e92f)
(br 174
(k 7 11 0x1f0592812056750aae1fe8f9c90a2ba0e7483c5651e58b8e20c0b794eec86713f542ff491fc56d0338fc8bced48365c5211536a2f9c80e821adb434daf15042133c7d9785ead4e8fe85e61799bdcc1025e625410910ea9b2d31082f3d3c5038302c0fe858788e415e37917)
(br 168
(k 7 11 0x5b640bbd2744685573146d896c95cfc13f147c1644908253e83ab50aaf6a314d4550f10544eeea7c972cc50475e121190c1c781c46db4ad118159424ae213d0059d2b42f7323090bdd90140312464203f2ce1197f8fe295a4faaa149b569180e7f658df9b03a1626755ce42a8788c707faae58429f38c48aac51198a23d70da1221197141c0ffad8341)
(k 7 12 0xd60391972cf82fe7ce46616b4025b4544ef1c9817c505e74bdf4040f88c912fa154a8e2e902c5d8ed23d4780b10f4b1d04078ab40f172bfc7847b3e59cadd145c624e505f74890bb8878cd80910f2978d2510b82f5a0be28a33afada364782afa20a1ce37dd3043361b2f8577457848860c190327dd92b8788549b3e8555719499f25)))))
(br 180
(k 7 10 0x8494022e41d717813e7de45c128e705078c1082b040f388844f109c72c4f9c4422f122783c370098e3915710e236079b90c1d18574f3a43c4f078b80087a4c362e42f20e329bc5760a78a21e03b8cb70ba49c67e251719d)
(br 168
(k 8 12 0xb0948332cb020465ff32366070444b66042c55096f02c03a74461fee932aba783f232b9ce369068673b7e085e47320aad92883a18a33a0bdb4ca461210d4425f49b48c2c3c4289f2af17b8382899390e41c050f76510a9a03876af39416f07e33a1fc448fc838d80e8246dae2007f43d021e2e63882d19e41c44da9121c878f41e142097a81fd0f117bf84f176932ff653503c7f40fb1c9b44a4189072321)
(k 7 10 0xd89d038860c0f63942e5210dc2c38e207f489e0f0bdc5b405b8e382f23429080e0f12dc431e4a6384287f87885bc11a1411849d87f8853c6d2fc0e5fc287f89f17919550b8ee21f682275b46d10a0871b71b424432a2163cc8500ff41856f0f18702e2a01c3fc40b597ea0932358b81e719d6d2f97)))))))
(br 145
(br 99
(br 167
(br 109
(k 7 12 0x171a8520e4a1a878374288f7c284448cd4e41706494831a878d90a0468b0a0e39023a1250058fedfd0878d958119a8237b0465da1bf1b0f18a230688847ae099040fe8f984c232ffbd398c5352246a0d2311074506aea1a8bfe81290b6e61a88a2919c9783719e1fb2de280d11232f2fceb0a1ff81a28cf2d918428cf596dd4e4230d42c35750fbb)
(br 102
(k 7 10 0xd9fb881b2900b5f05810f907e369f2544b1c8977c447c73af84419418161e22882cbc2da882cac6c3c5d8feb9c2205416f3b27389617a2ddf68251139b499a77878524a3606019078a3ad6adf2f17de497159f4bf2f1fd0b0d)
(br 144
(k 7 11 0x6307d43400eba06d23383e0381a2837350f23b70941e0db48583606c1ee203c6c8efc390564636da2283c015c407da115048cbcbd1a41f6a550068a810443fa1e46561bbc83cc81730a5da09a86a5ec620c34e44a3208834110345c5)
(k 7 14 0x3188c7c058d8780feda8bfbea23388c2d8a1a56a34363908c3181e2dd8078a87282468e57da436565697475c50ac72078d9426a465e314161225fe6e5b88a7c3f1b231f26436176658a2335096454f3148362b25690306a160be6435b7230f6fb2dca2990360617fbc3714be5b406af85a8d878344631854ad5f0db48580b0dc5b3))))
(br 152
(br 114
(k 7 11 0x136699103c64ccb1b97013cb17a5ae810ddc885e5a638d8031705ab0109c878c88163ced1181fb1b0053ffb50ff86c187f60d553704b86d3ca40a1f2115bd8e3f6598fd4161c8b35f45830d06c0a63638366901444170d450315)
(k 7 12 0x2d4acf2319a43fb3506aa89612e4436061752c7c5c0feb892c6a1752c5c152e86d4b791c496560158c01f35e2ada1e6ad2161b4aced5d1746d2e9a81e0b9221b6d032b6906e15ad8312222150d82a368d81f8183d3f4de0c1be3853839b9fd8078a6c1c6d5a5d23407969141cddb4d48edc12fdb2215b2eda37060dc8a0fe878d82b918f2321))
(br 147
(br 161
(k 8 11 0x2e43cb4bf09b03a2f49bca401a5ea464c82c1d8bd20a6e0ac072d0f09b03078345cde8a1bc3e439c5d443c170d3997083ae2b1544186e2c6823a1392dcaa289592f8b36374830696e06bfbd2738220605a0c345c456eb783928930d39d5e1e20cd32e08edd8b1e6c9a446a2da08c2c0d51b315ea20735e5225996f079d907144e445078e4d30fead434bc0303cd1497a19b17ad)
(k 8 12 0x721c8694814229498a0a0283cb44c95c3951232a8df079be64160ec525e9014659c88a1a2dd0697390502c3cb63c2918a51290c5390d0f2a21f2e5a053372e136d6062888c01878e294c7c884532cfe4c01b8a5e8a01a88a2233f2902c3be4c2d443c6c62cd8728d039f40b31447963656c165736a24ada02e0e01ddc88ef24fa43c6c0583c8ba8dc879698a0b1572c512b25ab))
(br 177
(k 8 12 0xe4018b9781f2d04642c50a2c6629a84a4b230be93732c211ac2d041332c9462ba88c7cc5119096c78a223c848c4b47a5f144b264a422948fd9da232e81803452171097c5039a88c9713031918fddb385dc7b5867512bd2e6a4a399277696061606e5c5d7d01ff1fd00c7ef2230f10032f9972b9b176d144420062135c500da42c790d607da0d60a06d200cfc6c5c1fb01884211a4463e015ac0c2c015ac963f1f0165d4b0317bbab)
(br 107
(br 187
(k 7 12 0x1a0f37019855d4780a07c2d584ff050de6a2106b587923c708c6a1e6e5a02903936d0d9bb1b2d373263c8986c8c96c2d580f11f48230d2d04726296d374b01a7fe1a829970d1c40f1c2ac7f4f2a20fe97a695b712acbf6d350f1b06a06478de5c348349735c50dc8e342b478068fa9a8e3352337a125)
(k 8 13 0x3cd52e072d2fc079add8230f950e58d82f2d4b0351e59d458a3652c52a1232d129b86f9e41cb405fb4f20e0a0d3be169ae280a25238d09302c280a265b766c8471a34dc8dd581a9bc7123c73187c871314d71c0cbf0d0c5350306f350f9318377437d7cb92869710fc459dcbca894e23349a878a837050ce0a016ac6e8f6b05cce27985205af17a350f931436ee5f1c34b88d43cb402b18078e03fad2e2350f150ae339aee835af97251b57e19c3fa350d1c46a078e0d7749403fa1f246e2350f1b41))
(k 7 13 0x2a00f1d5441e3ab81141e0e2a7f62fc8a0f156f01e5a229361e2adb32418296d1b2105f8a5c46c03cbcb65c25007232e9784fbf2b09e032f511b01b2b0f20797361446cc50d13fc0329ed2f97736d04f9934b128d2229f1a46c77814cb2edf8da0d58710f01845719f0342503c51517))))))
(br 92
(br 167
(br 109
(k 8 12 0x1e5b063382d41892305a879f21c6cbb3779070465e3383e0c5d9b8130f110e1f7636f2fe21de46a1c8733c8788385e63b468865b39bb372340783033c20c9799aa08fa195d82f38d08729791f10f11b10daa132cc440fda19140c7b39a1c7b01a1807225e65f8a06c0c2f20c480697994622031906d6c5c288d878032f321853aa76b556c4cac22978ac43979803088fa82943438fd8465e68a0591235870f3f303c2fc50def6341c6b919df2d9c80d0fdef806b68a0bfebbb5b0f8385)
(br 107
(k 6 7 0x6e29a81e560341f6607a1c6863050bcc7c15d08871a4a2187c08428465e3e96118f21a3528c3723430f2d)
(k 8 12 0x1b06b0f0a7f6738b8f813bce5a15ca8f8bcf82aec818f21e19e54039b904d27f6b31fc10340d0950e741aa187e2209ab182ba30950e35ec3fb09452861fd852873a3f60a44a862d80da417598392912a1e288600ddb7b055b214870e0951a86533b0228f0463050f8861e0e414219cf785b175190e7434b41a8343506aa9fd8bd067b4f2560ac7ec060d550344a4b93ecf28d299d43224251a40343069495d180343179f13)))
(br 168
(br 114
(k 7 12 0x1bc9517af9891630947a227e23782dbb4379104da03968dabe6a05bdac613dbe7e2221686dda461fd92e3d6f169a8ed06b7996547c078c78de4481a8843f081852cb438888f03a5ca45a872f3353b41b9795210ed11e59fd725a950860ddf217b443087b45f0d2f5f344825430680a1f18f262d0d10ddbc827948264a1f2378f83fb1689868972f321350b)
(k 7 13 0xb42d5f38c0d1ac681a791a83ca88d03e5863219f88be1935e3412140d639bc8caaae1121a0f5f510de461540c3e133786f5587029e955368f53c09948076f251e86f551f2d9103e0f90d465a1a9fdaacae0838b3816916541e8c6f83bca160c353351e7f19c1e443595232110abe63519c09605bd9e03e4bec5e61e6a0945a0e1c41d062407c968848f2979230b))
(br 161
(k 8 14 0x6cfabb140303f1553ca18795c3b07b8e083fb6385d558a25c97e30381b8d0395aa91e59c38033f197c5950558d1566c9497c55f1371e17a6e5c06aaa5c2d8d835dae20a66c0f87104640f197353fb079970d1701b2e0192b78712351e3883e5be80a079b23cdd388395d185cbd81d0e438c8d801949d9140f399726d1a070a53cc2bcf88daf9719250e21e3db7494b50e744c4987c834230f00dc597250b)
(br 163
(k 8 13 0x137420ae6ca4941bd4484b42ef2df424c261e22f29970e206bae790f113290a49fef04d5c7cb407ec7c97194861e22b1329259d04ca20a66e5ccb14c782f58711f964b9fc8f2f50f11594928420f8859c1c50c2f321b790976179b57bcae3f3e23d36521592835c52101f26f571f132d910551fc10299b13047c888cd8fe287f15a6e3c86546f0b606572a8b847b49585a1710c8735c67b4ad5405a326aca128970f129430bce89800dc48c1f01aab7e08351312ede0fdb285c7f14768d7144499dc4678f232141)
(br 160
(k 8 13 0x1d76292753e854b1c6825f42a281ce74f226314f226be1e2725a1462b0ad144e543ec07c572f137cf8cb07894897cb3c88da14b9a9689ce9280f9da273a4f85a26ab96628860c0b6350fc21af5e3175cb5052f6a098848d08507143c4d4075c8067bb2f56f1f1096c385a03b68865c4f996273a4f838cb6f51884bd66de41140c3f820b108ed21aa8d7413c87a2da369132b91)
(k 7 11 0x509150446be8be9f27d2e6c05e65f8a0f0b1f80f19d8e0f232101e4616e2448ac2105cd842078597a88d8a17b1f5e47d73016f2950faf23e2360585c109a5e4ac171144e742f904d4e379c59b0e64502c3e2c129ed03e2114b9e28291b07c510f2d9d2f976d))))))
(br 85
(br 107
(br 197
(k 7 11 0xb43166cd4972f1b6d0672305ecf8a5a6e02f7e6b05f1c6c5a0bcb52d742a05c4c420886efc1b8bcb52c041303eaf2ce119263ea2baf813d97908f2e87b85ee0a6a478d40147bcf1b38022e3f207dc5c1fdb48ba2e0b82f3a1e23fa629a82f101f243e113692b36438db64c01132bc545c2db545d8e4369799725)
(k 8 13 0x276cc230ab9d1fdbd571bece104008947e43eb3a76735c50a3e103fb2b7a56d20ac3fb56128a820908b47f4045c852ce758a1703391969b8193f512ca2ce28d985d7417151678a168848cbf17012f08c4ad38062ce9c4d3dc2351f083868c4e3eed5a417ca9d46022e5604a3396919b92aba28cce5987b48af3a38d36ae2e2a0a32187b49580a4b0bc3659828796884250befc5c047f40984f717c968781f70f0041f75d67b39d05fe1e675103ff0045a2f9b98fcb38f8a3e105f3df671f911c535a1))
(br 109
(k 7 11 0x1949422f41b9cb94e41ab11e5a3165c6e54158bc2f4501e01c4edc68ce0fa1083ca2f0810f1392901e89398d19c1f427ee6c8861fb041e51f9cf179c483eec8c20e34392d2ea08561f43c4a54207afeec6ccf0bb7e5e68303f32945032f1701)
(br 114
(k 7 11 0x259940fd45a8613cd68d66be2ccbc3f559bcca8da0de226a7ea0fecd556745585eba962d4f2b60301171305ee6ab2ad2c0525ecf2e1e4963c1a96d58aa0b5bc2d1f9350a45e96bb3a0466e5a1b1742337459501b2f39d08c23ef05ecf3ada06de411453fb1ce169798d9046985b6baadf2f17011f)
(br 105
(k 8 13 0x218a8957c51959e65417dc25679430108ab6218080202943192b2504a865abe05e072d3728cde0b48ab67943150ac1fdd4bbc6404015d955506d2f28cad3dc1f5b77de4bd2f5bd46ae2d85d2f5f33c96a0ba3e28d5f31ff2b0db4a80aacae8c252acba5ade2347fc468ca5cd4027f6aa0454b23405b47e4256f0711b1537eac4b22ae8df8d27c5a16cae3f30252028712218145e4505b1b71258169783cbb685d553889f2e6aab8a9135605e3f2522dbd87e5d0f60ab61798bb237547e56c2f3f298107c4512e1e22f395b2d01179d)
(k 6 12 0x544791554b57c0b47fd7a4a5500557133a0b42d9f2ad957c224b5c42500557133f3a0032847e27978fe8db68bf5600cbc040f16c068a3f15711751)))))
(br 78
(br 197
(br 168
(k 7 10 0x2c2fc2da9052a6584c9ab886d812789e6f2d0b05a16414a9097a8388de58d9790f104272059c46cbdfc8c418d6653ec105abe95132252a4206d7e3f248804367e20d46992d4b12396108b4de5e8ae23b4f3962445a465e13c3e481278ae5a3f2213500c4121890b07)
(br 167
(k 8 11 0x8958b9b38206cd30216060fd80e7d9f0070f1973e8d80e7d08db4bc1b03c285f8aa153e0e4f89f17034307ed3ed256e22547d178bbfa143f3687e4973688a5a86a31f45c1c2f0d41fb21c4c68116d0fc85a7d00e6b2e86170f19d01751b88225fe0e07c96c7e113905d3a1687ec07763905a1f21fb0183a189f0f90fd80f90b5b2053e06d256260e4118788d8465efe0fa1e2364188cbc1c10e2f45710711c282e09dd8260b889c88501c48e30608d0c172ff11072b21)
(k 7 11 0x1e31b2a7d0810f19d1197b88d8212744ce40e01e2e33a360ba74be5c0b0233a2602c268204c45719d7d1b182de0ba789e160ad7d2a17046744c428d8fd8e0d90a15a0c0c1d15c65c5417a5e744ecb8139d87410692b130ad0e432a76082e3824a84311194d409594d55c15a181f96535559d1310896359045b223641c0369250b8f)))
(br 190
(br 122
(k 8 11 0x2afaab1b71051252ff279c4129123756073e1bf041ad582ee33eae0da6b26128182a0fc146c06e36e0b41f615a24043c4125112064f388ae368b5c43c6c01f62d4fab9307c81f26f250047f66d07dc1f50fcb396879a8582d1fd158011189076151280444e43f2d80112ef8daa30f45e9c446c5b9581b3d15457cb255f3154ae7e20182dab0a8043c438d9e9563280e1c96250c19d6c3c576f0ed565592b2897153fb0942f896d3513)
(k 8 12 0x23697c2b908080f010dd563636a14d41280db5a42c8c11b68262248c84041c68edd7c0d35712095966e1b8bf6ac07897d99c6eda6a46160e04abeaa571083506721079ac484a0f01b49185a0835551083592c0c1e561602671930280d54030147d42106c0f3c388d2074f2e576f2a1c5b556058b642024b804721f9c46c0da3fa076ed32a01df41aad2218907ab054db01002d26d83d59c32a5746008028205e36e2016d0078588425208183c496e2584a0286692bab2317))
(br 152
(k 5 7 0x5610d542b6901e744c130bd40e03e5b881b03b880107032bb705efe2b038028f2321)
(k 8 13 0x1e2d9088f6d06eda0e428d25623264036d0fc85746056fc8517a79a1889418ae14832d85bed032f210701001368b53cc2d93c101e97f6dd86c6d0f4541e640d91807d8386e160c8505c416b8a7c36b8db81508db4053771992145612a08259f054da659bcc8389af80048421234112eda1503c4202565e0081df45c0042a8657c10f43f60a9b40c016b8fcd0c852161c826a478229f011331f28315070561eee904542f6d1b710b6368db8802391b46c444f31e8151281e1cfcd0c0fcdae072d8735139d))))
(br 183
(br 71
(br 97
(k 7 12 0x34d98a89e2e8042adf6061d9ece61d81cf88511c482f3e0b626755c01aae08731740c5c2b368168f53df642e13cd7e56ab1f20dbbe1b45bc34712698d55636744c3685e02148a83fb15009b5ec7ec14b680a030205c549b17b6c980e1487c886bb0f2d9908c89830e641bd85e52364d86cec13011721)
(k 7 12 0xdc5d8197c49081bcad540c0d40c291ea1aa8daa31581e86368ac0da44c432a0226999044d38a26be00f04159bc8f906c0db7644b805b44444b69a87b16878f50c4e7404adb2e4b0293b034f9f0fcaa004bfc873a4c97ce64300888be730080da44c1b20e5c513b05601c1a0807032f012117))
(br 196
(k 7 9 0x2093a20a545108dc4a46db4414a9d82d5f055118fe2ca9b803d90b83c174e8996e41e09446d37886be419971150053f0189803c102b8841b17040c01a64448c8459ce85c110519cab820b82d91ed0827f66a463e1185c23391542123352649983430f01)
(k 8 13 0x1e2085a6e209fd8f8855510665c46d2098a42ccc3af85db705b1a2ba0c783fb03ae8831e4c95e161e7435cfc546272a02d011f0b4dae3820dc0fd88808fe28953b008379501c06ec845f085870034142e2c78fce806018f84603c510ca8434cda99caae203feb4fa2f1e7060f83621c5541a180838c155417103607995f07c118f9c6dc55139d0861f01e8626ab2a1c67c0121172b)))
(br 102
(br 94
(k 5 8 0x1918fb8a59a9c9f2304f143c47f4c551c480fe91b68018ffcfd38511fda32b)
(k 8 13 0x93209ac16ac2a0fb00c42761661e160f69c4c0313d463fa9f03c761e83db4152cdb5577f3ae23682bef012104c1e07b885f91d59b4519ca47de0242ffe3607625039f2ccde0d60b5615128040c2c128e60b563b008981b12d58ae7601212ff0711083fa1ea2360e7debf0fb0e57b0f1960e7bbf1b1687b5f32c56e64b561283c0fb27c7a362d0f101ebf1b07d8945a0e148965c2501636059687bd8a84b94818949728909d8263d85a4f35128c2c3c148d8e44a0f210143))
(k 8 12 0x1549f38c483e755ca307e22b0b47f66b2a12afaa83504a86aa695fc506ace1fd8021b6d0441f96ab890e8e2407d8ee6c3603ec022d0f03ecf50c25c54fec1487c83b4112c0139ef1f907d4861e5a6aab3a2604a398106c83cb120771246e2952119c1a8781f660da0fb96879ab38558047e4ab0e25a021f47133a0e5012111598011f93782500d3b7c0c128090c4e298a1ab3800896044b38c98fc84a2ff0964c01810303ec4a128090c491812c087c8cfc544802ce12c098eab095b64c0ca30f690b)))))))
(br 149
(br 175
(br 92
(br 109
(k 6 11 0x10603c8dc5b47fa8f4111e7715d182f15879181799b84a3cef8b2a1b53c0bc0c9e526b1c82b8f451f508c8f451f079eb5921c09952f3bb91)
(br 102
(k 6 9 0x4c132b024a2da01e23e22f59b3140f19d8d0fb060e28806e70f2aa1798fa8684958a84a899f9224a9b6331a125177)
(br 158
(k 7 12 0x1f8ce87a890223ca29e154a8781e41b3b8e0b140788ae3c1147e28d5b9d71130ce032313c284ac8dc57c131f5422f159f893650958bc8c4495a882975a79361f8be8bc5636744f20d645111b8c8867716282f2ecbfa12b71239509)
(k 8 14 0x150f09215c41c6feec374791e370f1551323c0f09dbf1509e7026ee2442443ce89c7dd88721d2b4243a2c7819bf041073ddf8091f342c3d0ae4376be1c4ff2fb839ed145554ac1c654dc957701a12204349e2f87ac81a26254dceee25a11e265a0670cb9911504c508aa3c2654ae8c099fe838942130f3a4ec6807826761d2a0e38824fb720992a12562a0c92a12ef664681c2093b0e2a95899fe823426766c2ae084c235565424ac2ae088d551311a4603c63554258a822a0199513c5773fb))))
(br 85
(br 122
(k 8 11 0x91543c091b52a36a56848a3e3ea03e63ea3e3c9542eb202e060b8faa7f84a78121737f839159148d228b848fa8091f50123ea3e60494878a8599b4d48f552242ea2b21c90c450305983a11f302e3ee22a180f7417290981204ce559dc5c368520fcb383fe5ff025987fc6d3f71f5391b4ab0a5b604ab0aa14da3ea8a125988db21b53dc5b2f9166736d1fd5128c5b0a1ee2154ac373b8aa57463fb11fb2da3b8aaab24db4efb61128b5677bb1713)
(k 7 12 0x2a9fd8a846da2ec24cb22d58ff41140c24541150f775677731702ee20bd3f14173689817131b2170fdc8db4e4257c00be5b5147d4548c24d207f62b13c106e5a0de28371099b9fd81304c0c54ac25540adb4ee154ad5a2a122e07cb2214f1645417598170f122bc9665e7713c595))
(br 183
(br 97
(k 8 11 0x2646d082ad03848a82e6d2768d031e706558a2da5e25482419561e3c0bcab68af21d52f7224100ea97b95152b0288861cae3c9d047962e20a5486ac8d039f4824a8f7224a87fc414aaadf8bee7fb072b1500e6591c7b8232f2747c40f5e255ec262127451bdca84c6b6de810ca9b86da095c78119572c5cbf21ab0ac820bace74fa5d9ec1c0b8adaaf60b81acd0b7e2a2dc8c07c19084ad3bd8f64213274263417516d5b)
(k 6 9 0x2a2e4a8f86d17130ad0e4f0545c158fc4c06154bc8f2b4f9d0ac171584b16556448d5803052449e1b6440c242b8f9521))
(br 190
(k 8 13 0x7ce85c242a82e233a262ac4ad1bb8b908da0fb46ee05e8c46db222ac236d095f05eda85410562e2115426540123f37e159f43c546e1bb122f5600c03b3090b30f11fd448bb6ceb8842132f81e339546d11139d0296e80e0424263b908b9021b4a424731705cfc132745c4ec484c830905a12aa078b2c5665d58549d77171f9bf09d090ac5db40b826fc54ee720860d4625425541ce8db4ee2e0be5556651898aba3572cd565fbb8b851176d9d0f715b)
(k 6 9 0x1760a783684ce85c3c55088988400e7f6827d1507ee731e1462107953732c5e1087888f078bf81e8c7f17918fa2f9d6d71)))))
(br 166
(br 162
(br 102
(k 7 11 0x131a51088130900d4416a1c4c879f03c322ae35e10e269f7121d45cc6b0ca1c250949a916b0938908cb190842ff8fa92d2222d612a7eb22547cc950fc19dfdb43ee868cb2476cd62f5df111645ea5687ff6dc44c0780d640311013ba1a10f5e0699711505)
(k 8 11 0x1223c3346261c4242c8489968136619dc4b20058716b8b3835de9b887850fd67c3c4f0dcb4399f889a1f218cfc44d07d8fa8f9c3b3ba90a886739b04c7111f12c0a1110e0641656cf044c19009eec3c08061366028b59d6404c940a1ad9e440c4d00f9c39f8a8b3848b39220f98fa8992206d612ea438a05ace3e168543c0a87e08842440c24a201fd6062f105590427ea48934488fc934172c2a224284daf029b87f7be1f43226853f500a5e878980507de9b96819af157199))
(k 8 12 0x1f6603c270e2e0a2c8240d3190c4c1fbb3b896ce809849c4b40903e211ac4c7d4088b8840f141654132c86318e8c4f0404d18cf3ae203fcfd4072d0d78b2a43221468c111f422978a1260ff1b83d185c3053c5a2bf04568c0ae0e2bac8812690141e22e0dc84028a80a6e12690145e8e54d93141366015710909d1b14a36775026b236c14937371014e6398260ad6028a8967128c9868bcec6896335275ae20981317590057d17126fa0539719db1))
(br 160
(br 162
(k 7 13 0x65c8964e66282b1c36d1487055516426086f22259570051371026878220acaac895855628983e154eb46260a2143455338f8351cd0a4a81e22bd31f3435513c10859d570431ac28483a8fd596867e2429a89aa90aa2e2628398144cbe852b1cc6e02af891d539a0a14d4852f95e2768c144de55564b47906e6a2b750ad440f90e417535c521)
(br 92
(k 7 12 0xb554050b2f22c9c60cb6742d3148a2d3918aca0abe00a73132d252ec21874d8aae101442316ed06d410e285eab95fb373503909713ac06b20dccedb82234bd40e430662812e228d1aaab23c90c390261fe9bbb0dc5eb1b478202f38d35c5210f104c130034b22d78e425c40980c24090b4966313a300c26878228c24262f80a26aab2212b91)
(k 8 14 0xb49504d7c1425730122f51586d232a83c881cb884afa542445ae2af3a1c4b49d053040061fe0f5e025820e20c0cbd417a8995dd85ea72e2219129bd0b46298a09ad3918aca0a2d5f4a8209c9b82fe59b82873a12507109949b96ce868b7112c8841120c5609e6a15b6b03078a1ab2be15814720f84c342a9aa0c27a0caa1cb7c8958132ad18e6836f0d599d08c6928d3a0b78d0554d401a142443062ecbb7b20cb723105575ce61c8be41bbbd912b7145)))
(br 162
(br 168
(k 6 11 0x1346583aec1769686260f99356443c4932550f11553396e35e5a1481a59dd04f1c4d389082bcd6be2f10f5907d2c0d1d45e2b226264d44c9a83826659467ee874ff59712d05)
(k 8 14 0x547c4052b12c71ad28c860e098ea9621bb0134b43068b90715c3c5649944896564c97eaa1e2e35e172ae710f11341c03b8a5b980d2c898049a879ba4ff59712e45971ad012130d009a307714b052d026024261a0a0bc4341e1544cae87820ac7cc8437912eaa209abe2f1af135cc0483fac7cc0f1d44c1554b307e246f579d590d40557c485989510141ad784b0555c4b61c399089e64c9541c3db9abd64ac1338855875918b0eca0d6671ccb1130e06712110e2aed8693207b5a1c1c87592b05ab))
(k 7 11 0x595f08ae2228382d7559410fb17d6239a2816ac438071f971450520a2c81903823df2db7e5b8a29c8864500986d79cecf4c9cb8949680672dc465ac899cb7145169c822b8e58b422b8964c50d65055f37)))))
(br 153
(br 151
(br 107
(k 8 12 0x911486e77931dc6e0ba470a119a59c028b6144891a74d2cec63a0374d91f690a6a0a3a88d0a16b749acec6314d446947c29cd474ea088b88c03d454792ff1d6908549de876ac4692bb81d23377309e63f3450450a9a137dec62ff2d166f21fd4d8a26a0b4a1e34805151701715050d967a125dd0ba15e951e5b0a128525a6e558e32908e851a4b263f210aba8a03a348f852dcf18a6eab02e69295d2f0d)
(k 8 12 0xda3bbfb3807349dd9f147c7704f917818ed58148a87c85d111f91170ba37296c82dcf0d03e41b9483bc887cc9a780c151b868e82f3507cddc67c109460f69b9ddd44280a39b180f996dd919bf6873e719d8ddc742d11a6e4a6e8a574347e740149e21554355f040f01b14228184611cd9dc3e6474910352d679d00a9b5d1226e852d231dc0bc66cb59d0a1cc5a4600e9b3f31fcecb59cdf14428e69b08c0e0a6e6a77991fa5))
(br 163
(br 101
(k 7 12 0xba2f15aab16553a0ba22ee2e04b1c871713f223759b1c2b179518c634ecf87dd0a18c3eeaac59b01f2e71fe6ca46373ddf6846c54e9a8179f692d750879f1702f3e56318fe87ef75968170a4ad740bcf84cb66c5d6390e9b1cb0e198504732c537012ea2f1132d3509f951777a5)
(br 97
(k 8 14 0x9500a28152b04ece4442a792e03fc9b2b15912ed782bd742cf86ba66f4ea4cad89815deb575e7d0a5a26ecd8e2b9d413bb26426d20acd958fd94897159485d17b10274651eaa6413b3db05b7b7e2e80ad89c817b1779d7d04dd64c0b5bb1a734a8a56c91148770995bd02bce1fb254e727621ba149b2da5026092d6382766ea0a1dd36120eb5e126f0ff1bc05286aa4ab4cf89adc77002eb7e0515f763acd948495936695be39269b1374b7e2ea042e94cfb785d451372762a57d1703)
(k 8 15 0x2940bf380c2448a7992a2467c5e4c4f31c8de575b8244da5c4de58ac5ebb3e2e1f2529e2942b7591008694e98e2b75430b6d259a18aaa5009788873a08897168ff97897aa54f25c5ab65296e6c5c9b2452e9b0ff24402720095832cfce45bc172f12d80f1178d23f32bd742a196ba87c948222f11141f33a12201a30f9750225e978802b61f22f261221f21fb59b1dd42a9d58c5e33a2f4b65e21cc7e452222e0a26c5c2be95dc14d2cdd998e6a24c041715cab4922054a5b3914f302b18a558c88a591005153ccc725c5d0f9cd8b97a692b29430313)))
(br 166
(br 181
(k 8 12 0xf1d42434868582285888992a228a92a72e208a2ae2389cc5d958c8583a338f8ce73054643c1533b8ce8fa04f761e94067690d930b04b14c116a8a01b3e289cad9b1c1f162439752b6e2da8819262616e4d5e4cf3976af1d15711cc160eca875ca85c984ce7578123e6dd19b2add0b150d1141d44c54bb2262893ab0b43b983a958587f45c5951362a0e3320b15871fc6b0b95a51117)
(br 115
(k 6 9 0x3cac049539a449d250e425499580c684a1f0684f30b4aa741512ba9583ded8bc041f95394509409856cc25752ba5)
(k 8 12 0x1745c3c05e3aba2e3e021143c3eb704c1a1fc5950b1171302e528589928171d0581899172942c3c52e38c51d528b8f80880c2e3a2571c17c888b8fe293a750b84808cae28d96f9d0945b8724e54b14f17130568a1ecbc1f45ee64c0409844fcc2b0bbd91b272a24d2f1a4a161ae61262a8ab14896f2a27dfd2e22c28ba1922c9808498ea68018bc9d89de067764d1401a288a120edbca83a0aa7982e5745c764e44990545e96bc428037e061d534854f30f0450a3e4683fc2bab1140417b1937371)))
(br 154
(br 167
(k 7 12 0xbb01c3a94dd95841a8ce522a187838528d17868058c6759f9baa18783e5710c4c36ecb42b03ce5149262907712d00b0f117b8c2f51dd83e57032970f1158bc2ed4292feec4cb435cc1f2642d2908a75b351812861e1f7110f8a090d39)
(br 162
(k 7 10 0x70120b09c38689951838d61a56069c71eac14190d43c130d03e1a2643c3e0e07836bc75016861e1f0177e1f0af1e521b778200b35713f30126a3e0c81e30e0c9970f6a2fe1c32263fa1e3c35cc1d4650e3aa675c65aad0f66264dc9915424668c1dc41f058fe370aead0fa60f84c0997885e376ae2b858fc8670b0ab461213710d052d)
(k 7 12 0x8a0681b765a036ac1401e2e252bb12eb908cbeec34dc4518e0a469686d5b980afba1a0a069cae83e112751310686750f0f838ea1f05286750fbbc10e66a21852e6af02838cb8f2e85e0f12f72cdce5c414898132902f37291f32243e44abdde086e1b8c8a4e4558cb7402c27466e520a6591b5603feec2f2937730d2d9d)))
(br 162
(k 6 10 0x2601e26e2a8986b980787eecdd3e234079f8ddbab1403ebd1b965a95aa89e085538855a30d13052d)
(br 152
(k 6 10 0x1a0500dbb22e083c898d92915c103aaac51139027982652dec70d6b7303a2a0b2e0144c3e0694fb78fbae099646ce89b232f502409750147402ed89b232f5452b7191)
(k 8 14 0xc50d6b6d114d75608928176fe461a5a6e15edaea02b5e1b5475e0503c5964a262349f338f99698a676d1f75c103717a91b695e130f96846519544c759f017e80d54a4691daf152b719103e1d5b40fba969b85415aa96c1aaade8976d06f1f02f68d4865a05b1a6a4aea27825581e5a074b67c0051dcb292d370ac722d15710e6052d374946d2bc0a5b2e028b45439b68bb57814a4090fe0ffbb20e878c0ff0f1732d370d9d)))))))
(br 161
(br 97
(br 181
(br 99
(k 8 11 0x338ce3f22bfe3e41b6fb06499a57ff0f0ad7c0fd43e6506418fd67564068b61e1fb0916aa74e88cd21e17662a99c5f91676dc756f8ea4601aa81e39165060c240c8ef4a1e07e63ecbd1fd3b839f483274439f8d29faaccc9fd87e0fe856fa1e1f80d648303f31f64626cbedca52e4bcfa3fa05f6b61e3f07fc5a9b006847e4690ff8195df89901df8af0fea8adcfcb50ff8beca51fd2d5a61fd0700e3fafa1e1f8529f8d781acbb8b82e11a0806228fd83f60f230bc7)
(br 88
(k 7 11 0x174adf6115bee44755289d78bf0d04c0d2ddfd2968ce172f80ddd00cb63b858ca5403bb8097d164c591dcbe7dbd02407cd187f42c2cce93a171f21a07c85f63ea41a7bba81f9758060b3a81f2b2df75e2fc2c4cf5ac96d2850a947f4be5ab61e015d288806cbecae956c3e6452b7d8a5994ed08bda513091fb)
(br 154
(k 6 11 0x320952804efe9415696fc578784c09058fda2958129d3919a3032ea00f417555c11054a122290f4b327f6c7)
(k 8 13 0x127746c7e705cfc17f9f81f5a317cf382f917e8c1bbf2d5b0f0b61e3fb19c738fe87856131c84d185c34092d964093fb638fd819228982fdfd084c240919c162d8344c06df81b42a509a32d0293b751d70420c195424fed8e17eaf1f90917d504cbe1d5647612528781e2ff0135905d7b7d812591fb451624a81d3a8b6e2fc8a3b9d1195424fed8e0dfe5fe52b7d83b6ff07f3a889b3b2bd64241fd2c5dedc5c0c1dc0772fbbf1fb192b450bf07065dcae968c0cd893a8a17e46072b3bd29fd94a931685b455297f80fa5e71799))))
(br 163
(br 197
(k 7 10 0x26175b9b05caa1b34acc13850266faf26e4e643e42d8355b15cea873a262ddb95a1462375d7d526ecc246d3786d624b8ac837a26e7482b7323f628a8d06350bc6c6fb105c2a9fd85f84da6f5b104414bdd92e4119f6ec12b6921c8220b68dde8410d8b39d9b097503)
(k 8 12 0x410f13d95e1555b5fef7231a07f820848c8be3f407fc7a788215c7d78778fd57c809d518f7afee4311b6e095b4f1041f12777634cf0ff0c8fdbda283dc8dd8bb91032d8af910439d13048fdba87b25c7ee46c53cc00e76ecc1274d5a31310a36a5e74d4209192b46d277bd0a39d135b84ecd818badc685a390ee5903dd2de543905b7639cb00e25042eb48e40cee8bddc051439072fbba56ca8591791b193))
(br 175
(br 197
(k 8 15 0x32753e89f0e81a1dafbf17fba076fc0cfc17aa82fddad45264063e8e878b842c38783ed48fc89fe50f6f519c031739d3e0b824323a8d429775e3f20c90a99e7295aed3bb1f432020ca95543efc0f8aa50a0717aaa29fd88d4dd28971dad37a81d0f92bc5d118e8183a56d78fcdf95e7390deca556851a52b5f6fc743c8f4d8bc2fad456d2fc970755e321e17d680edf8c809c883570bf0f91d170463b6e019351fb230bc7)
(br 93
(br 213
(k 8 11 0x32274fc44615c2846b30ae143684e701f33a0d2d8c8865b034b7663d81ca8555b1ec0c41954fee1506340fc95f28621b7dd78119540d3285411fb4fa2851431456caf145ec0caf10dd60f910c163fa5b2db30558d159fd95e0d434555b2d198507ed5e26c7f4b48557af5a6088fc40cc7ef39ec852d5b2b99a503e42b08f91f32ba101056472a5c9143f17d18e01004fc684ad04351f882e9fa4f707ec51b50ff8fc8161f26590a9d28bb89d8d5c87891aa12b2f9191dc0cbbc79932171a83fb9908da62e3fa1e21fd9f41103ccfc4172a88c3e46419a12ba51d)
(k 8 14 0x15e230ae141cc286d083215e8541cdb90395f90105a2b36b79a0d08e8f636d799a5b4a2cf34321f888d0a11acc39850da10464ad1f58fc5ff43274aab60b404a32aca82daff96ced995e063950416d473e72330b1a08cee2b07d635ec11a35ec509fdb1e1504af19451ed5e0b55f66996d1ec553a9b6bd1694af159f4af1901c952b3e866346ff02e3e47ff423e8bca5a10c85119509caff82ec723e4ffe5b12b1a42d0f59c802a5006472adb9a2a88c8d428db9e821f736945511944fa5919451def))
(br 85
(k 7 12 0x15e85dd1302e7e591cf2817099f8511f52744d64e53903a048fd80ca153dccf3a263fe4f87ec9f135500b674f4f8516d1d1f545ef04c130ea2b3c05a287e4b2ce20c7e42aa0c68460fcaad0841ad07e4feed5026572a4155450901fd511d17bf)
(k 7 12 0x146943ab20ee38288eacb1c0931eec0499d658e63de96e342cb395e3fb0a312552b638c8a70be4fef33ce2f4a23f5de3beedbeebc875283fe553fb0825daf6d1ec091ff56954ad8e3f60485d5a0baab1d3d1411cc914b767274465520c465541090123f20ac5e3fe289f8ab515b4289f8230ffcd96aa23f20fc4be5645c17c71dbf03))))
(br 154
(k 8 13 0x7e681e0d0341e568a1143cb40fb0410d21e943cb53cc0d0eede7506a2828515752e7f60641e8a5b3a02dbf454300ff6fbf24d141c832a83b7e935907f66f0f2c85b7e1fd8adbf77b7a286a082b0fb5688704c66fc099d72b03d58a30ffeb81c645587bf0f2da5af0341591544229fa88b468339c86ea1222cc8781160c3c240645e1e8a1bd14a6650497008130e8fcc9833898ff85a57a2b78692e4bd081f603c63d0e192d8d1485e19450f9d39)
(br 166
(k 7 11 0x5287969628d0870f2da54f328c0edf97e5fa28788b260239cd95b1443e474670b8cf666c8e868a30b6ce34b34ca28b23a1f3a721ded28a2282f5a589260187a2d1ca82e8edf8f68b220787216df8320f75bb072321687c6ac48f03ffef6f04cce3fe1a0ff83ffde1e1cc9a2ce89906181a28c8bdf9de05d328a02d4487992dbf0fa5af)
(k 7 11 0x450785b7607d8b41a1053a5a911d4f308a1a1155ada1150cb4292b0f0bf2d0ad14375414c88836d012b7cf0a4c13f3b92b4503106229181f3a2755c45230a43cadbc4e97c93a1e148bf45ad08a532246da3b5e0b73a2605b3f19dcb08c3fa1e22d91a7e2561e13a236f0d20c8315d38deb7232a856839d0f1d39))))))
(br 93
(br 151
(k 7 10 0x2acc8018e806b2a2154440a1341d364606d547d43a8817fbc83964140e6694ab1e5f4a55700c3a750ea5b4ab20d476dc2b03a941a5561c39512941407cbc81f2aa23071d995f0af1914ae8d40d03f13ff1d692dc072eb49a828d31e0681ad2ae0dc1c563a94e2ee9d8c53d988c6a1f23a32439f40a43864051f54da5510b)
(br 175
(br 162
(k 8 13 0xfa82d9859a80d1a9fd90c0190f9e248d2343ecbda1b3092148d2b5711212462c80409436382623482790f1093fb0276fc04345f8693cd0c4cb256aa0c8b919b5016323f07d959129b6d5126c3fb168c9360467f611968c84736f21e2cb3b827987cc65341102946e4ae647b17e57423f0649f2b0640ca6c46653ef2aa166560ca6de4455c449e456fa9b1e47901af2771db5195117)
(br 167
(k 7 11 0x1b675f43925cfa52052dc6842afc4f302dc968fa8d6d014ac599ee34e705d428864fa9e639668175f1bf1f49fe50df8174f32fce73444741062b43552345746ea23072a109087029f234b44e742e0468d2b7b03d47466a7981495bf2d0b0d)
(br 152
(k 7 10 0x6083dc6d198f9abfe164d4121c8563fd0d553044689aa89e61286bee02b75556ce0adc06f79425a032350c247cc4ec683f622158281a4616025b58e05c3ee4b8bcfc51b721e4fed8e0eaa25ce4096dad29)
(br 122
(k 8 12 0x1ce190fecda821151a7f60bdb4052799fda0864855d914bb169ec2d3d9cc6a1aff89e62eef44f3154e5d41a863d8bb0def05ff198d508a1a95528494e47d57dc1d1443fe1f50d0b0b4861463e48d43e702ba35981a2f1f20af854e86aa1c8b42da12283eaff83ee348329cd687bc3eaff8e48aa1051f52348f6d1ce12553fb01aaa2e2b824450fee8456aa8682037bc7f62b0b2437527c344186b9c1f23a5a2c90c4d4f8fa85ff028fa8e9c8c8f98da11a05093fb0fa12dbce04cfec23df545b6ec1d0681d11068f892e4b8c9c8230bcfc79c130d3fb5529)
(k 5 8 0xd3ad571d43a0d55056c70acfc5a42e069183a0acf2d2170d190b)))))
(br 181
(k 7 10 0x5856a10b23b1b3a2f8045a0e404ae8d8e0185b3a1c82ba31185f3a1a020c8ac0683966cd8e170a0747cc056b2c145039526463cc85c0e945a8b86415b349d2d8d22ca98e28d985e942c1fc6546416c3a798b97d2fc64bb31c11172f78705ee228a0e46893b9750ff0177)
(k 8 12 0x13a4ebba141dc7d674be1de744617011d02c219681bde28dd43a723a89d2d1d4f35f0031d0341f539459d087512d024a35f4aee25c5a03ec8a2d498fa9cce85b4b0ab2072aa0d0b5d65403a288b763d958b416919d4e404578ac29009c83e65aeb3a072eb3a9507539450105a05d7ccd2bb81593cc45bb08a860e77bd087158f993cd0dd459858680801450a4591f327995800dd87cc6405dd87cc0b4f3872da585c1))))
(br 105
(br 181
(k 8 14 0x18c011106ce97c3a82f041ba6c32eac64e872025f0586968632caa9a41497c02779d0e16ff0fdad8691fbbd0b11049ce81ac8790f90fd8883f655637515cd24eaa86958c5156940c0340782aa1220177374766a3209c5750aa03c106aeac61ba3f6076dd3f11903755906c6a3591a772229464044401224aa1d22617743674fec0bc717c06e297c5960d2818630683f6238aea318342ecc1baaf0f50359122ea35abe941fe8d9486f8b7aadfe07a82c3e4771f9a31fbcacd322205852dd1f52a85a020247fba0c80f0e0ff01770d17)
(br 163
(k 8 13 0x1f252aa433142b1a86c529b21aa818062b8043e45c350880355430010f9935b0391193450b2435508d889e2787c89e8626c5c974db68e444a6744998e7408948439d10e44fcc2ce44029d11052bb9d434f307b10eed3ce4402c63f62764c86dd0568f950bcc934da5d6c8f4b88856194ba1ce9481a85b1e37cb97991e238a3c853ab3b22148087c8012b0b954024fed3f43541c50298f6d06fb095917012b20a61cd4fec279ee84a3229439d0375)
(br 175
(k 8 12 0xa53f3279aa8011d54aab7e7f6294eb5e34c6b65b40c07ed5e8a0f9019759d236554a7e652a7981ac8ea005b58e02eccdac70ff45c3e4a407fa723eb3a03f7ba1f2164a22147df1a0fed5694796282b4301ed0fbcae369d56540ad47c279ad00809b3c50b003b21ca7216df808d311479bfd52347fcad550c8900c2b0cb4ea42200c3ea6b1aaa7f66c95c571ff00856ab473a3c95c7e278ff44a291f5003d30a75424b53c85d6815ea90e9b0cbcceaa85a8101170d)
(k 7 11 0x7701d97298f9d2f822bbc980852bba3c0c05d0a8fdd9d2f8689d2f869c8dd9d4881943d7d283a758f4f3590911cba928095d6bc3e49d3929055af16ce82d39010d18a450b4ea949d5288d4f312e0625af910e405d5dc598592e2d9d85c1))))
(br 107
(k 5 6 0x3481e08bf030ac07c88ee928d817110eb46b36305)
(br 115
(k 5 9 0xa7e03069b32aa50de37ab87490e4555643e4010d04795806f40da18367f6e955d90375)
(k 8 15 0x68d81f203e906d031b02282af87c84887c8525fe7e6303e999254be02f1582aa8fdce8be9d1d06c4a027c9ac1943ee87c87efa556743f1705a5085e9518fd848f48ea143e5d41f9445c0d8f988502c7c84776742b00a5b8a02f4af86ac80d4f301dbf0dd17a525030533a1bb7e4394ce82e1f901a103fb218aa3f33a07e40c0fc81ea8bdfa0868d843751ceea4a3a83613ce348a862e06760053a750045f9c1fb0b8a31fb7559004b3750b4520faee88a033a170d0509))))))
(br 129
(br 163
(br 162
(br 181
(k 7 13 0xbc41203602ea0d5d4448405b359d3fb555982511170843610ace6c2d21c84d5d45987c8354f90d775763f25e22600fa9fd89aace87e2e15a1c172f50ad0e7ea04cfcae3ea5e243a542cc3e4bc4b5d56410e2859e9022aa7f633826ce742f1628eab3090ffdce11212306ce71baba22419b171f2141b4ad980fc89aa81b5d993fb06c822e0b82732752119c5b132d71)
(k 8 11 0x1043dac8f6272a2caee1c8702582e2608439543a798981816cdf28024116c68e205c258a1e2017f16667593a47f66b0e3e4782f0e338352303710e20086b0e0627664a83e0b81c38884147e58263747a6cb43515ca851d74da361dd4845938838aa8de467387dc5c242d74e29661726c8c5e242b8cc8f87701214276610e2eae220455c13997139cce132550e2243c2ba90a68a20bc384788acb582a95aca096600ba9546a1789d41fa8788ad5564ee26019dc21064fd45a1e21ba12328fcb00601ba84826aa012b1b25))
(br 92
(br 109
(k 7 10 0xb4856288d0419c3e419a32f50fd5fc110980cac2ee9c417f50da87353f50310596289fa8510fda18d61c47164417c8b94853503f585e704d0c18f144d6ce47b7282f7f4282e0196ef4ae846c428e40bce20a145615c89798268501a18268504ce56eec041b91eff46006122e560aef4ce460dc82869bc595)
(k 7 13 0x120ad1576272200704278fa93a5e22ecf32e8791388044e4c3892a010f9c11643f6488043e4e2120b7ac170fdbd83f64a8043e5344c141079c24156453b1ab23183e5420d7153b1a264a254e3826090c21a0a7998271930561f21ab190e864a2628ddae24d93cddebb0f9218861072c561f24a12060896617007de41710141741e703ef3ab2120bb9c1711c51f))
(br 155
(k 7 11 0xda062e05cda0733261284886011979d072772f1010f916c28c7e4bc4518fc9f86d1f95b9d719301f22e10c23973a4a2673844060883f23f50477606e3220725f1200cbc5c391dc3f5cf2dc9b88082e719521)
(br 183
(k 8 11 0x2b169b43f0ce4286022a8de55834171126ba16a1e44030110642089bc463e0341171c40a389647ec0600612e2278fd64223f3a02b04118f80c712c82848de018b908b220f183e02ac9790eef8b2a02e06124e898868f0086d9101fe2b6d034f30da7ec19305c0295057110e0601b6d039101f9438301a0b887703010ee072a437a00626219504c420226504130110a020a06d1703991323f2260837bb6bb2193715b)
(k 7 9 0x368244282098244202018061251908b80a4190ca8018ba240371090d42b92a189ce84249b88931704171050900371930289ce8051310ca842b893a171305026e32620dc4031721015b)))))
(br 151
(br 162
(k 8 11 0x1360726c0eba8a288343e47909683e47908d818c76640c075480e4647e28f8149ba8a1d1e4121910429a838f823428790a3f320362e9906d0a16afac87a8875514390a6806aaab817c7e4d665940d85f0f935991d037ce173a9081b9ad745caf96f585e2410bc4be5af62a8bc4bf5f1f91373a4297e1d3564088bcc5c2308e6c231b2c90a37359907533af9e58230f11fd05e25a5d35c51f05)
(k 8 11 0x1498a831e28859793f8179968391908220b4bcc8714dc13c5b260501506ac0f82f232902cc80d57210032f1d515d1700f0467229028eccb14dc075443c21c6c0f94500e5a1b511d93ab5f0ba06c51746eae0551aae9481cc80a3b9740c0dd44373f0be6e0a1f206cbaa218e44fc0e647406e3a1f3262eaac142d2e85b26559741435641b9ddbc1c81574fc5587e6e463a2e82d8f1bba85a5d0b64c5d292ac295d050dc51f9d))
(br 155
(k 6 10 0xbb3206b98e238ae82614b8809c8bb05d2f233a9c809086ea2c981445c34e3260b92b98260905c444cc9b89c90e1cb8872c5950e64a39172177)
(br 167
(br 175
(br 109
(br 197
(k 7 11 0x508a15b1c8977420d6cea327d05b0f0fcc1d083abfc1c7f283272b741943df8bcc3a96e25061f6a0789dd81e429d60c7d0385f57da5170340f8979bae28754187f63ca54695faa16d83942397f37230f12f416b520c0617983c72b62e1425e78aea56ad4ad2ed095a5d39232f)
(k 8 13 0xea05e4c7216a5e2f7e3f24182cea170f02e2091df83c7390e869a2f375bb03c2e828ba722e05a8feb887cca0c5d1700b1fd07a8792620f6ce41fdbf1f9231d21c1e21048cbc2d87c19462300c5e77a56eb4203e4c7272a0c942b446f61e392d1062e095d7161c0748c5e6dea3db94942841f37a461e171a728bcc3f71a83c4ee0b8bccaefc0aefd3426bc8d7943c078ba8751fa959df6c26dfb941ddd0b25a5))
(br 85
(k 7 10 0x563f20fcb7a83f21f4207efc1e0fec2edea05e843fb15eda1c508fdf6d725b7e3f20a01e200cb62e5e265e61437e120b7120e9785a6d0f19d131f916ca2c10f291423f52dbd8090ad5e847e408cfd4247c2365cc501d1b3a6e850f1014a2a92f2939)
(k 8 11 0xc0307cc83fb291b4723ac51f0537e0acfcc1f214853ba0a4a02ff29230a5d47ce4240b00b2b25030461605d285a2185ba87e085b0e82a4c5107f66dbd0ed08b626520b41c858702ca34a0156c51031dbf07c52720583a720585a0ba503e4745b03e43f25b1d39bf05a0b00cb6a20b4bc1717c95d08e80b5b8d93075ce0b5ed6c140b0fdb9c3502d323fb9e10a1e22fbd02dd50c2145e3fb326980f13fb85135b290f71)))
(br 181
(k 8 13 0xdc34373917e0fe521a723489ddb0d2b13a30ea0d1c9b904840d024e4228570e0e0acfd45208375bb284260fdf0e1a1c61ce6cc3a841c3ba86872457109074e332389d41b827f603a5b830703d8abd0b09f28a5f84f90745ed16c3a6a37c0f53f51d0756ce4890f853061a46158830d3bce56c451ca7c85e350b0b68a0ad6ce42f2f3290ac35c5072feb070eea430a078841f0d1a406e2d983f0f868bed87d67468323f703b75164c314fd506115c53e422d9858c8831063f507bd710656a04f7694eb9db3878577)
(k 8 11 0x3a1fa899340e83c2c0f751d52e0741e475a530a1148452bb3b8451d40f10836b6eca61704069b81a2f43d0cac420058f8bbc85164ddc10c3c05879164c1fd8830f430729711821fd90c9d1f913290d0741a3ba283abf074ea1e9a0bcc1c3a9799a8e20f1141eea863a869490c2b98c18330414a18469686d1898788518689958750f115908424530417219311a1a21137704c120485d4517a430f29997120c3f5bd20d6c0f869be3f51d2256c8c1361c53ce43856528620d04132b5b75218539)))
(br 159
(k 7 12 0x414280b10a08dba80bd456ea43222d0853a4a1d7042321414280bcd7682422e9d0da22210b1b29094168963c8421cb4ee2603594428285050b4ae0946d2911130447c0f005dd2526888580c83e583c4232b05c2b75510b429250501e75258f211ba5)
(k 7 10 0x130a21a7238966442c8582c8359716540e84d8a1a62a34ea1d3148755a5592d058f0292d8f01305929584a264aab20a5b4a1164c4a2798cb5525097745c252dab0231ec514a232d8b5c66417a3c0794cb88801b48061f92393710b029034c8e80d2d14a750f3f559516d1b))))))
(br 109
(br 177
(br 155
(k 7 12 0x641cdc0451f507b537a503213e4166cab00a9f336465ea1780bc0c245d643a88c2e1e22f39046e25107fcdbf8cb0266e542c827360604a78b88632818cb431a8986a00c166c45d71404dee1cfe03c97e94dd89cdd286d81ac9064d9183581ac89f3362e1e24d978cf3291a7c7105e862e2221d7fc1744a7c8186f1713bbad3b)
(br 162
(k 8 13 0x2ad440a363a8eecf1e1a92adb4fbb84abaa240d7e36020516744ae8771128a6707b51d63cb4dc9b05d648747a2a0f4801f083e5d44d9fddd9c9b2b61e240086b0ecf3233801005fddc9b43904d441890304c469fd966e41451dd9c1b904bcc3b8d4bcc86265384c820612eb8a4a8fe2bf5d04dc2b2bdae831e478520f144a0cd91820e58ee57afa9ac00eba096be814878a0cd81bced030f17533848cf1f1043e06e32a5d996bea4497a936d6043897bbb003bb899b4187173b)
(br 92
(br 163
(k 8 13 0x23d2b1a16cd86e3da08f3366726c8312465ea1459c4ab39184f018495d063793c06a35106d36468a0bc6dae288790fd918fcd94bf801232880869f6790f14791cf88206124f8440903170de51bb487790309132b194860ddbc9e08e246a825e60d4a4ca1de569c433c8da6a773f50d5040c0fc4f287be3c8fd8ed1fb378772f3768183f52edfd40d0c2470a1841032f3351305e61f521ef8df8d119dc7ec1f517989e87e1350060f91f55111c5)
(k 6 10 0x41438a4bccee3c8721f889843089c8fa94c784507314567236e8c018b84cac17a2bf83f5112544f15dc290a4bcc6c047705af27f08a0e461286d51671051714dc01cdc2b41458fe9))
(k 8 13 0x14437a31048728978b82fc5953b082562f0bddc0495010dc654ec770117a305a4f06a5e604a3c6b972a76460080e01e272fe0236e905da09197a871394980f8b5c6c3c45e02fe2544ab8dd804e4105c52b761780a1959d948a307e49e03230bc23411711e561591ca9d8560e203db2b3b0bddc0516f411c783616288b8725d845dc17118527236020cf2ff233711e46061b4baa2ce17e91d))))
(k 8 13 0xde52762c534509755a16e7d4456a1ab84109ba96c24edbdcc00747b3b1838ded14326e47a0b7ee8829bd21605837ca10e2ba11b4d056b103a3eae50b9ca0f319063eaeab7b64685600f1a11f511c5758706ca4e48703c4ec468788d83faded8db0f9bfc3bb81b07cc8a8d7787148b898098a3c8d5d443b790e9a2be1c05c7ce1c044ddc47ee81f519284728fa8580a6856ab8b817db02e1e25202263607ceace22505bc478df281dcbf43e2ce00888ca1d342a426cd12082326a77750de125717133ba5))
(br 163
(br 162
(k 7 12 0x21c551a86c5559e523c35f2cb4353fb3bc3b38aa65224bdb306a7f62b550303f6861f50f5e2183e3e65a1f2ea120d4ef662f110ecb196ea7f6208bc4b4d7143ab18eab219cfec4421dd4fec430ae3ea5e25a6b3a0820a1043e2521e2cb0bc4b4d40b43c47cccb07cc3c46cdb168f7962b3f3430bc4af169ed0d655464cb3b8068600a1c440919cde03875917)
(k 8 15 0x2b290e4ef6204f3728e4f686b71a0183e686110ee021f3622e1a90c1ab2c385e2432d0ca86112906408cd94819051363e27797cb12f367d0e4c632bb633a1e40b43e4245dfc1480807c96848b9582366e472dc610ca51a56aa0fe10c431a87c948f8a343c44b8f882207c94cd86b1b9677910861e2770120e28321fd8062e03e4bc473632196c680ae6c0c019fd994d43e40f90fd8881f20343299d75))
(k 7 11 0x10dd4659c8894cea94293981472020167407fce80a11068bb993e3776c1417bc382e39db49889278202ee0142b190b4e8050b0da233a520af4c15e98681715aba3c440b868520b1105a505a16aa85a0a0b4140296e9868aa234abe10dd4755b01585c6c98be3a22029119d936e8ea0fee742e1e27702f0e57a6395b2d59d9f0d011b)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 4) 279 (0xc0008110000000000000000000000000000000, 0x1010840c00100000000000000000000000000000) :=
  (br 161
(br 122
(br 101
(br 99
(br 107
(k 6 11 0x1be6f8905a12cec66a876b7c3fa2297d08494296ce1a18c3aed4bf552c6f3184d98c61fb16e8b1e06c4faa355bec352c06a58940d0bcbfd149b630923)
(br 127
(k 6 10 0xde0fa88bac22938fd8281193add142f1e26d8c03068bf1dcdb1e0aa83783f66fd53faa2afb81198cbdce41f9afba287a837394f90e463412d09)
(br 77
(k 7 11 0x96ea9f213ad84608c4a4557259387b80f50d05c440492dbec17f8497c91db9ce0d0823fa9487e3421247da3798217b95ee8af6dd6687a8cd0287a9d41e55c8dbd3e40d154443cab8f24a06a58ed070a66c8f2745230f73ff02fbe4daa8550f50963)
(br 177
(k 7 11 0x6812f06d6ccb51119f165d97f91976c6fea2d6cc1147ecde5fe461102d2ff073bb18f98960f503b9b05136531e0ca58297f112eec1d3e48f234bb0717a59687c82205458bfc8b2587c8d5b505c2b458f0d0bb4b07630f7)
(k 8 13 0x7c8125fe017b56c02f6bfaf385b07c87efb4e70fd97f9180ff87cb3c3dc345ff152113f34509a451c9f9a58234b8b039230e446845bd0c6928228e48f144e138fd91ab713c79546309dd04b1c91ae82ff230692825a1014274b0f94f90df660fd888390297baec02a58953e44b0d8dc0747a6c957dc8dfd402e0855c10ef543b2ff230e5163b1100b16029d92c3e56ca4051d86e722508c073b88a280a03928b636bf6318ea13b791a7b822235997a84e00e4a5ee0e57436119bc957ddfd43b1280a969f20e4760a6a80e228a1b5b291f31f5)))))
(br 127
(k 8 11 0x16b0d9c110223ea8a48b3db86711035913bb3858fd86f0b758ce2237b04088fadb86f9b6735067b73b19c2c7ec1411045142f1e0b43d42213617b85c1cbfc46643703b9b910bcdd9c16df85ad6169c936763213f542d2f307e7362d23d36f61ea8b82aa1b815220a4d69e0776b6f3f30d4d69e1ea8a3581ea0ffd9c7ec3559a7a28586b06b9b3f37f51fb08a917f54f1ba457f5e73b0bfed603df86f34f3412d09)
(br 162
(br 75
(k 7 11 0xc8ac5223cd81aca46c646e1e7651b36228e41b6b16bdab85a1d46c0d8c8ad1a18d7fe6e9dac0da6dac5a721210a361a97a8a4652c77214358d2f523472521a8efb2a907dc91358d9b87)
(k 8 13 0x1dcda2cc24bd4164151c0509b91647b09dd02404e98c6d31f51f3236441e55c13ce46814726a8e335bc3ea91055596f73a39ff968961583935cd852322b6f050051955166de352cd8c26e4450288e7227948fc8354146a1c2a87e6de1257a78210a6367350340d451358c240fcea46c0d8d4b0b587224e379114a46537664390fba16a6b3828585519f741aa08af4c9b4dcd0e536778705c791ab38529b204ffc3fd4095aa855591398a55351fb0511))
(br 92
(br 115
(k 7 11 0x5a05e56ba2a9b9486e2d10f76299108f4221cac6e525ef9e038bd0e5085e8238c0ec26e3ccdaab38520e47624c38151cd43c8ec1f7cf475700b422eafd9240fc9188f428d9b05e67fa0fca794aa8c8791e47d4d512670273ba5ea95c0f98147d4066ade0f88bc0fa87a9aa9fae03d6444f1f57b1bc0d55141bd1412b7d087a8352fb3b59c6a8fc43f2823ee9e1bc7cc47a12d09)
(k 8 12 0x1ce8e0121f5411f34891c1b1250604dc98a0b47cc24bd14050bd7ec2f5d0246e87343d42082920eaf3e2817e747014bfa8fd93f5429e7093b11a46a29b87215a1d365203a2ae8966fb027acae354bfe328e36489141ec645691351049ca4ec4d9063c4e570466e0a4dd040f9910da3dd8325715e442b87cb9cb20ca85364935472dcf0d53cc790a0bca5e4d7141e4ac7ecb540b3c0f779354711))
(br 85
(k 7 13 0xbf910b417261f2058161f3d616805b5c984f3912d0f902f5912d4087bd3891c10882c11478562f410f36c830e687a9222248e782d03d59ef7238247adc2c3dd142043deec5be6902bee22129261f2179b3c3df0425b385d9e1becd6dc2ca4c108802f5d159f9b58de7847740d7156e171110a5fe4fc1291279e2e88c9305c16106a4b670b81235cf1bec31b388c24cf29c7d4856fb35b70ba1)
(br 183
(k 8 11 0x6e8a754b26e8a79c2d3ff0612ce684833e6819879c3d4b72b8ee08cbcd59c352caae780f555082ce0619c3d467d519f3d3c611853c4887abd9225adf82428dd21ca4ec052f70571e0fc9aafb879551a87a81b0394b58fa8356fb0b818881c8647cc273b8e774552493ca4ec16e9e6a264d446ab1627aa42d412beae78d5354d59d66162cc471200c3ea6ace278523ea028bfc0c119bb0aae085ff498147d4b7030581a80abf65eeba1b29115b)
(k 6 11 0x673b2924d56294126c2dd122b35074dd58ec14159dc1c9b192d02e81cd0bfebf1ce697e0a4b191b)))))))
(br 117
(br 107
(k 7 14 0xb21ff8bc09b7230310cb22f6f112170481803eadf60ab26a510490e1281467baaedecfb327825190faac41bbd13652a861ecc5b5e8b97d8b3bd15e0b62332f01705478240edc4457128ae791aac8d959cf15c6a09b70d)
(br 103
(k 8 13 0x2d4981abd80a9b7919ac554d92a8fd4450633cbcc223c95ba808aaed8214d7347d411558b04f785350151ef23fe1a1ea0becf7b3caa836cd02d987b910aa3f60a93b1050c1b7b828b1838503d74c341a826145fe739d120fb9a80af23f624ced0b9eebd649809831ad08932b0d8055d04494e71ba103f7221bbb7526d9a5db3644e71b304be0b4a1ee44a50c8280b27622f81b1915a88b126c569f3ca120ca6c579a064ecbe2f86734cda5053303)
(br 104
(k 7 11 0x9b0c9f8a246aebd62f6cc07737aa43bd550cc35d573ba8186a10c0ecc07a97f85a86aa1585a3f220a1c57a60d5d73f05bc4d8d4aa93012cf8d14f3de83b67ea8391f90d4ef040da6c5612891af3ba91610f756e72b69e5886e0f11a9ce2daa95e99a62daf8b10309b70930bfce56cffc4f05a3fe935b2f3cf0d)
(br 102
(k 7 10 0x33b317f87686063a8ebd60edd40f9c678ef542daaa181b14de84a3b750e6979d3c2ec0ccfd58f2a803d31af54243447a796c1c866a28f4f066561c8dadbc96a09014391b5bb304a6f8bfcee6c00fca938d25ab0348f772b03feaa251b0311)
(k 7 12 0xa70306b7e89e06c83aa06aa3aceb297552f38e7068489e2aa3c56c4f0156e1455037be0fb9a80f5199af28fa91f9e128157cb119848188db8663a87a866b628c724323ddc3d402a3cab36771ac6c0c9b3b8f23fd198dad8882fad88206aa17d6e3c343ca881ea4d8faaa84344a0cb6aa821c8aa797505f306790d8f4fd9)))))
(br 89
(br 111
(k 6 8 0x91299040c258194829a10d01d0586d081b1a036363c9433228918708d04239b5f0e48a0aa83a6b3820b61)
(k 8 12 0x7ccc80d45c501f33302288a2a61454c99433f11447fc62a98a286aa05a50a2a5e285b11c792edc438ae65447d62c5118554660bf32aa02f91f54535b7d33a841adf343d4be110d0551f58b1d5901280e6d5764932f4955c0a5549427cc8c9a5806e1d364155d90decf55570beaab2c38223c7fc530d5164c43bc8d41d077452f07465441d8f1ff089ab294d4b429a3de5120fa9aa2b7ec59268b06a2bbd0692a486a0a6322997bc8d47fc08af3163a48a9835bf4530a6cf790d934b0b))
(br 129
(k 8 13 0x61163d61a2f6ccea5886855451d8886321e688b6223d1444762e0ccec9126a7c8768312060ab4a330f90aa2a95ba8fd82d143079b8a1a17c14c2028beaa11a50ec42c4a887612ea2f86f5ac81a0a25a630fac58146fd0cb41ee9317c143e56c0449cec1f20deb1261d82ee8dd8b43034992b87cc8803e56c9c157c0d291f90460e5708d5423044792357046f2115509f25622b7a59381bbca25da0e432d51267770da888627c9428a4f3114a4bfc1a6309031d)
(br 133
(br 107
(k 6 10 0x345ecc67027190c6965e46b323c35e474450148a5ee3acd41b5e338fd8899e1a853356fb08ccf7b2ff0e81816a99a92d8c7906e0e46229f888791bb1fb89)
(k 8 15 0xcd3085b221a3582f9bd61d50d9e11030b4251866c5aaa0cab8190305b137452106323920f34419ca28fd8a2de089bcc63e607cc05faa3e68ade4e8605ee6f0525e2adc02b793a9807c97a5adcb311834179723296de4f221ea04ede86174e4362d09c5217bee82855ee87cf14de8a3eab6164bd3643a595c18c1de554cf3388f8317b706c8a338299e676f00a6e2b88b1e562e8ac2b22a59560a5e0154e6c15828fc4555309f66f73f90aebaea4632f24e10e014bc450737790ee5ecf321751031d))
(k 6 10 0xa1ea09077040f3463ea0b56e4c5c15c3df3c0a6dc292fa10904f9ef23a339bcf3b216001a1aaec84503576f0940db581933250304b1e570d0b49))))))
(br 86
(br 117
(br 154
(k 7 11 0x2ac1e3f4070f3072120e4655f0c03c7e64f9070cc59b119ab0506a8f438ac1995b96ac1c2c94c668d2fcd60f56325a05b9fed083c38722d3586bb5508e7340a03f42eb0e32360072fd61c6c78bc53191d41f5387910b4438ae5fa19cf01bb21f2cc081d8f9a984c88b22c81eeb0e391b0241957064e4193b3341)
(br 66
(k 7 11 0x7053b978365c8b227e30502dbf0221e64a6653073b8c8b1078705377314791f72248ae930441b5652168225993b10d756a62b8089641e1e6bfe2c59a1e6de12660efa0ee445583928aa0fa0e9f2121a75c0e03be8655ccc1f2a83e620ec5e3c91032723b3323cbf072d09532b)
(br 77
(k 8 12 0xee0d819ab058d00cc68d853588c82d582fab89f2120a6e28424175a9255df41c028dc64910dc690404c48cf4685f3421a1283ccca76e47962337d15c13562e0e461386d2201ee37520d9780f1f7d703219979f8afa9761b8d4106ca1ebaec372741e339cc71b86e821b492982522c4a821a9b867576e220eaa1540283ba8d807cc44941c1dc7e9ac14a4071ad4293032d6f64a0ee3e447b1b0771fa03b582c6804d582a982f090b2125f7b17c04f69d8284a5f715c13825f071646db501d3e46d69cd332b)
(k 8 11 0x596cc08b2be364ccd916a984809c30c8058d0ca1cbd4570483d18b21f47822638a16a22d3070b67e221b074c5b07a88a08c1164447683020ac9c530714c66a14109234088694d0465541f2c8b26090c3604570953cb2be1579cb216dd6b17f70624655430d1714c530706e5e0dc688937072300e6e03d7045a82aa0b4343787a998d6459b4d65aa65612f615c1c15eac0fa9bc24aefa0e4618e283e350222e1f2c9884a2d5094c19332798216a98f84807033571b4e23572bb3))))
(br 112
(br 186
(k 7 12 0x287714c06662e620aabd5781c1029b7989a61a08c7f5a6062e1d41a3214be8b34301d0ab84879246143516198863262b20479f6e1e4459e5a9e592533f1714c42e48f21fb537f5085193cbab242d531f307d4cf170ec532d4f7a1091f1563e6429820666a10a957a15159242b344331335f705aa1756499a2198814cc7cc642501ccd7c18ec12f7052510d820933290f)
(br 154
(k 5 8 0x2297e8452fdab410330f590f81e0283c62b214c25223e82188cb451f7719)
(br 202
(k 8 11 0x1643e2c87dec33ca46b2447e5d4913da28fea8317db300881db8a62f5597ea8504092c9a60334e65aa1e6eaa00fb319ab006d3175a822d381dba8504c10b47cc90c4cc3cb3097d03f6a6e46018998883ea632ee0090f3307d4c66ac15e521687ce5aac1e65fa2282d1f3eb2588a1e60787ca43fcdc0f06622d35905b223e0496429968f85218824cc3c7cc29ac64c092c862090f330f37d79)
(k 6 9 0x28328a6e38c321e532b25e6f720caa51e0181f325e558034537e341550b36f068481ab220811014fca4d5a10d1f427b91a09dc7779751fc5))))
(br 127
(k 8 14 0x60280f56878b1d0c45a8fa9e4ce0bfcac5cfcaa3e0234b08cfc34cf428fa46063a488072b05214df600e7e65603c28039226a7e656463ea8a21c830ace08cfc1eae70232ff3f990e8b8fdb81f52d3c1a3b8831eab0cc58ee280299818c29e0d1541a8e87ede449bcaadf68a2aa3de455671fc1244614f244558d96f2b3f067acb62c007ceef121f4322b77173101c35a1c330aee11be8772206523d63b75c0e39412d1f09)
(br 147
(k 7 12 0x5732220280a05f25fe7e460e3a38c0e1d0ac4f0733990349f8ab21180a234570e8392a796e6f00a072524c937b451d0349007352ba283a577d03a060d910ac4507330742915b783a1a0b020acd441076d4ea0e81aa87e0841330571a01df724c41d4dc07195516433070cd0cea561b8ac06e67323eac907230f09)
(br 157
(k 7 11 0x5e0243fcdc3266820c1a9a14887b2297864cd043ae083357a09d424dee460c38dcee1328a826088ab10937232f508c07b183e460607e661e19ac87e641b8fa37a10dc1187fbe99e68233703e646a17db10907c060782807aada8f2eba6013423337013420499be91e083805590f83201c15f45c07e8434228fe99180d0908cc63e882071178c0a6e77d51f75c5)
(k 8 13 0x322144435088e8f80d15c0e0417a352c0e870c82d6f45338fe080769e686060d81076066687a8fc07af0825e870cc29d65b1627c89f30a0dfaa591f32d1f0907c0441d5446067680d3f2b918e80d1f50c41a860343e361683ea91603fe3ea463e3a0380bda0be41d54768e83f1d1b07d4348c0c2443f69c6aa232a44a2903e64a8a078c4cc6984877b417cbb474078ee9aa809330032ff3f1d23079901a07c6f553207e37163a3ea0f83a1a538a10eb7038b0aa3f8b5904795918e83e918ecc91e3fc51f034197b3ac3e0d2d099117))))))
(br 104
(br 186
(br 117
(br 162
(k 6 9 0x3901ffbcbe91812aa06614a231c7c8c7e4fcc03c415ac078700e63ea81ec703598b827a903bcbee98c735ea88d03bee98b3270fb1c8c87508431ff1ac9f239791955cf)
(k 8 11 0x2cc03eaaa94ed216612cfbd00c6a9ee46699a4075533c5d030659ef6461a0e46b055d0e40a4a13e4bb366b3b093077d09e772209c1472074d92de9820b2fc726bcf0d29186fa1a6ad364a49a6c3ae59b63e44232aef4aba708f2cda0b4d625aba3071467606d56141a6ead8cc6827c879838d72903cc1c946f279d81fed732d87526b9af7e392908d0479144e4120efa17dcec0e4dea479e3b29014b723079b0b6aa05b1f74c71c8f611879dfe78de4f3b1933))
(br 107
(k 6 10 0x14a9e608f3c23b70d0bd0ff1383514228c99a94c405c647fc5ba281a121fe0f23a464f1606926a20896c4128b559f7a0d690f)
(br 147
(k 6 9 0x340306606a206938e8230d076bf3303c108a4e01422528cde6641981a8ac84a0507c45507d30cd34243c433480a4e5103f345649288808b9c1a4a2dc90931)
(br 112
(k 8 13 0x2c8de0d0914a2e3e4586662075542043d4748c0f074b7168a02e220f31331e724641357dc4dbf0f019a6afb8898d2a18a119aa879692848d741a43de7240bf51542aa065148d04551a6117d07c40f56f27097482474a0608c243c9f8230fb32f2063b1608a06de068d62211818467e120444523031d810fc2a9e40c7442a180b7b8e1e128231d8b07ecf0191848f9483c8767e08c3d514762c23c0c0f914814fd16042d48c7411034fcb30bfc450f9231d171f91)
(k 7 12 0x1023a00e070421835548b0f90c1a46122186c1a0698e865507348bd090f8343a46018340440c1f3028b068e826c8c74bfcd208edc347e445c26444c43e07c3f0d170123e465208c7e440d0a43c0f0898a180e9f9cda143c879223e0e510bef422ca0859a925a7c942d60689b1ff0cdbc9a9e626828fccfc24bf21c0e7e62a8369b791fc103a5)))))
(br 162
(br 96
(k 6 9 0x164c41f7118f8039b2a83f824288d1c5f5d88fcea23f200cc417118f83f820bcf02e428aa220607e5fe3e46120b4d)
(br 76
(k 6 9 0x28c3847360777c1d07d388c640dc1d0b3208d2fd2fdee9b81d7907d3dc648f2c4dcc832a24c81f1d23b500f31f103cd44650e017240f33691cdbc88d374381d239bbd0f1)
(br 66
(br 226
(k 7 12 0x1346d029963f3453715eba079980f334d0031193d58283e6487807cf358e51cb464369183e032383e1ca3918fc80591d743dc0f23d7801cbf432ba5222d91c23e2ea391e78bf3306b2fd2fc644446ba2ac3c4320a9b367389d3227aec47e751039477f511f9c1d1f01d6f10f307c4b3a95d0a5ba4dcb27237d)
(k 7 11 0x2acb42955828072d07c41e636320cc3cc4d06c3dc723e20a665860efa8708cd908814c08e83a3e1ca3918fc81387c8fea40187c9229f239116c86d470f91e788707c40fb60f3054d9b03f3f367be87dcf1f701d0f714be918d911c8c6c0f050459209c3ddba4d237d1f10e426998725a2383c6c6614110143287550441943aa8327d233f321cfa0a5f4fcf3c18a1ee8057d4d07cb))
(br 56
(k 8 12 0x170fba14a35e82688be8b8383f1a1b89a8d33c2f47e57fca6a5f48c05c3dc8c4c969960a20c69b82f0e2cc222e1f705c8c26e583902090bc6be85f20bec0e657a07dea51a11268b80f86e79677a2387c9a2e47361e21048c078388211d3c3ef6228c2820607c34748cdc2f94c966cf1703eeb3d5bd03abd0bb9e2f423717a9a184063f9fc2473608acc0787ece64090b80dcf27baf42e062f53e6409d1ef6cc1f1d237de3)
(k 7 11 0x26f40d028b34f1d5088b885872d4034f70441286322161c85168062717c06120a327e610a3632870f68511cb4071b192461dbe73c1f0889c2f8477c111ff0c50c277417c860309194d55)))))
(br 170
(br 206
(k 7 10 0x472a902220cadc3c128e51d3c204443e0f2703c2d1467a39be4e170a11fddd5b918680d230813f1065e48c4097cb7c0f0641ea067e20cbcaa9387e23ea4432f23c9423fa462e3a0b8e30f89f89433604ef30a32aa26c6421b793612354f726c47baa8cf08074d9b8c20fd7f5c24efa0d8e5c6238bfa860e9b19792375)
(k 8 13 0x4654914b10e9c93d0be806918462f908c5c9e866c02f5fb43361183a2efa08e6c237d4707023a90121701a2e064742fa16f42d233e848e6d849b0dc3488ccdf41c171f48ea50458be823153364efa5204666fac21360725578b81d233f907e24e23b483325578bd3847335781193a5cdba807d79345f36bcd93e48cbcf183e22887c1c06848b811d88486782c20c2624658b48583b0eca5d47d0ec64cc3bb14789))
(br 154
(k 6 9 0x375611c7509cb910eb230e238226348c2c1b32c16d3df8eccd1eac6403ef4079f8aa9382c448c8761d83c4fc43b89554741)
(br 202
(br 66
(k 8 11 0x3e8335f136668e3f218704490bcf0235f09f82c219a38fc861c11242f3e3cc0176c49c39b05ee520d8a70df40a2c21ff6207f97ccc910287d4f515e4f321fe48b6949b827a998fb628f561e211ccc03cd1494612399cd899ab0bdc8ab155846608257c07d3858a7b334a399879be8ab4f508ac2da1a446c226c69053322af8799bf183713c2267ba058e7170dc8d3c1f7a1362c1608c0c920f5f049bd7d1b938e82fe9b8fb8222e0a43ee7093be80bdd372375cb)
(br 82
(k 7 11 0x55b7b3c1f33d1c5f1db511d9e2cd961d5f6f2cc26f41343c66c698cc3cc410f111a45dd26e5be8b84f0ecd84f0ecdd083f32fd024811d0f13709f8e20a38320b2f8eda8061db73502c471f907c120bcf02c3f205a68179e0161f33620be83f2cf374fb5f902c471f907c1b6e0f82f3dec115168212036dd1c6f9164541bd0b0322c165f1d89)
(k 7 11 0x59932220591c2e01e53b66e7d0d28f5607af41b963fa350490b23b4c496adf013ce0d5988f1b3ea0351c4e921384e13ee934be40d0243a4fbe0fdaea8b7410757c4d5ab7c9c44c1305aac224ad449074477c06be2091a3f2b7478955)))
(k 8 11 0x138cd588a22af8037511c4522c749d7cc3a93bc8c9b80f792872c50e5819968e0ef2c2527290eac9790ea6e19cb5f06e4dcb619b2d42fd8d08e114bf49ef4139b934049b88609193b750a41972af45b4f6c824cc3c4fc504034642c194d86a898d470329b455f01abe06eac6e918d07c164707592bf361131a1606e351c448f8a34dc0eb25e40b23c4cd8c82fd8f0de6cab1bf18179b0f10be1dbd0343b6e468789a8ab8d05fb1ac99b8941232f5))))))
(br 158
(br 196
(k 7 12 0x14ccc5105aa7326e08aa672a0849411b264532d009290c29e1f359945370723062935f208b436188113153016d21708c2404965ed451cccac1d4dd4c1d4b48a6ebe047c6667d023097537610d417449d7b41b8d34867c6838a02b755129047170c5791d0345d2c7d08c2f361252395341d4c01f940f91abf366c070cf3534cd7d615d)
(br 184
(br 162
(k 8 11 0x90f11ae283e3114c2223099901f4bc16283e4b18cc8a614e0848fc80f8b8581f35991138a08cc9882b03b76c70fcc523e46160589ea60783fa3e460894c0f232ff02cd6652c2903e52165783e5382728e45d00c3e46525ee2be4416472d0bfe1f9948fb584e780f4b1885c1f598771408c5a313cf1838530881f1fd3c91a58d43c66444839123e20b78e842997f83cd607e048903230f1094d)
(br 202
(k 7 12 0x1320582e79e302e091a9182fabae1bc8788fe6a12b2fb0123c85918750e8077a17120f91c119a8925e8748e24370cc6e1e2f216d20be4ac00cfcbe5e45d964067f124708a1e664d1a84245c19b0916315399cf0910f17903b23122248c91508b8486650a9cca681aa9ae89253a308efee048183a198168a13ecbf6340e240ebfb8dc610757c3353033523b7)
(k 8 13 0x449186aea3e20a5861e31a0e83a460e8ec3fa2e0d425d72c299a809750fe8166a025d627553217e24104dd4cbe6a3b3e614abc920747c5964653184a61ac780b3331cf19c57a342ca66a448a1373523b717c3a9a8a644ed3d4173a8530e9183a3084ba9f882e1d05c3aa63fa0cd84332979e30ec0d2308a3ab70b817cb095315e16199caa61254adf3585743302e9608c0c248e52498957c0788b83e4614c24b7174b08dcb1732cb70ff238f912b)))
(br 180
(k 7 12 0x2863c531f1037222920c68788309f8ba84630ba8f88173ac8c6e58a6069d5878f14309cae802e51a90f8dce68d8513fd1447c43141251891f10f118a3a11cc82e18cc8fe9e78ce41446cc10487c16965b1b4a2983748c2684e4146946c53529ceb8508b878946a4a18f294919324451a52d8d2b)
(k 8 12 0xb82eb7070b735072303e3a8789ae2c883d8245d6e5ba4c1c3c5c60d20d918e8789ca7b2364cd7150400f175c16903e9e0d1ed265fe0f91abf65f22e11dfec2dcfcc74f61fe9300e5a60bd8f91c895808dbf5143fc489185fb1fc88c0f89abac8e28590f825ec8b4b1a3488a05ba853c105b4bc893911a429b4812eaf234add326a5a1e21e5d56f965b94add5109109cf074475bb72389071c603b32b7352de241c8c2fb48d3c6890d22324c5f7b8d0f135c54137))))
(br 185
(br 107
(br 125
(k 6 9 0x3fd5d7500657a2bb8036b5789601b59feae8bf22d596a983f6145dc0a7fa0330aea892340e5911fb7e0a1e5b4a08807124c976321e1667e3ea1fb0781f31fb07cc3c1f507afb9120fbb034533)
(br 153
(k 7 10 0x16c5c8816c5c880a0ff576cc0f176ba470a32ea0c6038b91176c601a88bad20f9571605177221b03284a1bb5d23191d1742ea7c5a9829a79818770da7803bb1d176c64f2d8b2ec8b7fb06c9e6bb030b4143c0e8d65b164daed8c6b02f59b6b2d051fa5)
(br 188
(k 7 10 0x529759d853c3a8e848c2a9b3c594a52d9946a7750f0ba3f15d83a2d1f58b0f34e3cda8fc3c3f2a754eb532a58c223e2e0be576a6fd0a6562e5887408c593cb533a9c7d4c1c19c3a7e23b83a0e3eb160ac1cee1e2cc2d35a71fa59926c1240e2477790701ef29914e8d4e560ade43a4583a171f535d69)
(br 181
(k 6 8 0x1ac073f37f8af3f35818231d05ea168cd2df84d9687ee95ac7c4dd285a3316064baea06ea57e3a03afccc0d8b6fc7d6ba50f)
(k 8 14 0x168762c1e0a6c29e1d5e4ce07d53c5c7529c4823a95f8ec583c1d1f5fd0bf2d0ec583c16d28747e9c0ec583a3e0ff6f41197f8e8bbbf330f030a68a10514228e97f85aa6631f18c2d2fccc8c630677a17f8e9181878030fd9f9abc07244fcc416f31d14c29bfd8396c5848fa03a7e6b03490ee221dc459c3ebc8b8060b694fc2d53092940303c88068a06f745dbc818c8ec58567d30877a714e063a75190eefa190327d6b1f5a50f51)))))
(br 111
(br 77
(k 8 16 0x669acbd742ce6ac4d60e4e5f11a1987cc1d143f32fd83c43f3776ba509b6ba52c455118e8088757dc116b5d292f866c20663203bea2936d74b4fc65294a25c88e8af1d3246752bfcd09b5d26df695ac0ad7e1e66be9f21541f88e91876110e94ae984be2583f31b6ba5a12bcea0674e565d03aba2b5537c7dcb07466ba464e5f15f9a4b0fcd143f357c3877af06c0a7e6d61f990cc77ef4a578cd84fc02abf34458e866bf52459163a57e6a28ef9b3355e57afb939da08d6038edf403ccbb88b1d1d95ed6ba3353)
(br 101
(k 6 11 0xe59a1c9682d8f905fe1ea3ead74a05b4ac901ea3ea3a464e678633f07ccb6946373e480523fe5fe46631f5488e8b841489d9223a4896ba80b88cfcc9e1d3b01dbfeb2d53)
(k 7 13 0x3f0fc8ea3f6075d4488e82d53633f003846645e94169fa98a614f9c7ebf28575eb8b05b320f510cfc3f0e88b19e69165ff3ac7ccb50dd4c21843d4215543a1eaea3f2709e63ace694b45fa7c8ea1ea132465fe433f335f0f17ca60b57c8953a303c99ac83c9cbe5303eaf218d4ecc5cfc21d297ca6045bc2d6317990cc21d2968debf2b342ba9880bfc8cfc08ea4cd7c33b1614f)))
(br 101
(br 112
(k 7 12 0x5253e73b14c5a03c1f302b7f94b1677e7cd0f510442f5aa52f3c5f702f9253528fe89ba529bba44442319d8a00f19b1fd05170818b0f23a50a599670f20e0517533f14c8211d488b1f508c0c8b910171197f819fe68193b0079a6f31fd0466a0a734fe2c148b0180501c5948a90f9914b1d)
(k 7 12 0xc48caaa60ab920608cfc745c0527e911d1701a92c8a3ea3a474a33d7e4088ca46140631935a51f512e4475d714678aa239208cfc741f8449b631d913084d9dd8c0acbfc1d3677111700f567d0c3c7364609b03b59fe888fc551f9366a3a074a0d67fb8e2fb82e556b1105a0a3a01c476e790060e8a03a959c2ab19e4465585fe574e1ff173f5399))
(br 103
(k 7 11 0xc44665222e22c620d4741e31039911229eac3c0d46945124c0f3399610510f90fd932199f82c08ab990cc06a21ebe1227e1f21fb0fc3a0a05b4ab10e82c586f1fa9d5543c3aaa8c91906695e4528aa993343113127)
(br 99
(k 8 11 0x1e6f0fb161f27e45a78ee1de943c4692b3785cbec880e77a5790306a1f48d2c0cbe17b70ea299f84b534f8bc507d8b4f0fc5c0f0293c1a8461f20e7ebe00ef225a7c5a982f512c45afb83a2a9807ab03dccd03dfcd8ee0fe87e4b79077d1dc77158d41e1e947d438140f0d4fc1d7c0e64458aa1e032f3160f3f50f503b0581086aa1fd6458be1e7e07a2c1ff83dde411c097f161f27e0466b179a032f31608b343c1414d54461f433569b798b4b0327)
(k 7 11 0x2dc0c036281987c8330f9b3531143b3303270dea6198bcc988881f85a43bca184694bf322f8fdce431a81f80f32fa19a52fbc83303112704e018889ba57903329273083311a53f99c70f))))))
(br 77
(br 203
(br 162
(k 8 13 0xfcc5501e77e0799f997e159f9aee7cd8279a5cd89651771dc2f73bdc87fbbb9afa21c7d0fcd97520e2a8532b0bdd5e7b0c4fcf8f3e6d74719c67e7361a8a4893f30737016964390f3ee44b643cd72a2579f42b3dabe1d3732ee8a1651ce3158f8d703bedc825f387ec1ea120fd8584e9907e67e1f987a848fee837e321c3c405c7c47e607ab2bd3050eefa47e9521f32f71f98c805a5916139f360f88e0a4b0f90ad86ab01696517d154a2336a0262c1e5f832bfe4dbd80a7e63e7e4d83e29b0f123433960fcc2405dfa580f2f7052ba11b)
(br 170
(k 8 14 0x697b0962e1a158aaea2bd9654959df3d1459b10bf240fe681dc58fa59821f050327d2de6c5e465533c22579f8b817d38b8b79b17919568424a49c06c5742ea017345926c5c66c4090cf5504db868511713e54212ea528e4383119728b1235be6cd8158404cd81602c8e33c24c82c8ef223e787b83e0b0d36e892f52bc5ee1549f747d0709052dc120cf3169890b0522a9f98386f3f315e7ae2661cfcf747b07051f4553)
(br 186
(k 7 11 0x3d835143ba2b246f32c551be5a6e784077d1360a092529270551f69d960dd183c68077d29470078d164edf402a3824957c34938b72f504838092703826da70e4cedf416f46d299457753)
(br 154
(k 2 3 0xb191b)
(br 202
(k 8 12 0x5f3617be829e5cc9b89917c8a76f562df2cdcd4092f4a61611d6ca76f1208d0d516de6c941166d848e362e4452f0123eb7cb3502624dd541b26c0487c160a6e1a45117470177a09277d290590a5262efa8f62016048f9b82889937d530dc02da4dcef723e812348597a4e6e14da5dc3cd960a79617b8be533f32f371442f537799457914c116de6c94191b0ea558bbc96f96897d0fa9b0f10a732b7cb2de24dc2351df428b096e99534577a3)
(k 7 10 0x610ccd929368d0c227450666f2cdc2f9844e4c824be4cb085e4e8a6f72017898d0cd5986199b0c2112a6d20adfa225a464dc298cbb802c4866ac46985140a6e02c12b75f03e35b7619b232f5))))))
(br 230
(br 162
(br 183
(k 8 14 0x57b20e8faa859219b21891e78b8589b1f9040a4bff3e248c0c9f78c11e79f9045c038ca6c9b00ea9dd19230fc835e35c0e329b2b550901ef219f1666848f8038a73e6c07370d4cf791900f96fa3a4604656791938e6c5c158ca6c5782fbd49f88cc58cc75549cd90e8b22a8e9b25f7722c82c3bba03d6487158ee9a889b5fb1f78c0700efbbb964d9593601d9d36af877799)
(br 181
(k 7 11 0x3a592bc4b2f7090de60edf87babc9f22641c55272f70f1f50e2b06fc64395d7be982fbe87b86450a6c0e1ee6e17bc3832af05cbe190f7bf3f30ac073700f9a5481ca5f403d7c38791707c427e32241d5466e40e8ce1d599907c3e8a923198b1d2717ccd4f91539a7e124580d170337ea9231f0bdd)
(k 7 12 0x3bbe8777db90a2097ddd1ca872595f7e6c9b2aa02d2c8cdce54381d55bf08eaa99373f39b208266fd2ca93f39b7d0f7055e5012275519a90a4a96e8eee3b9cd7d14447552b0aabfe3f314b3472e7d4afe6ccc3ea88194daa80ca6dfc41d9a7e2247efa1951bf03dd3613cc241651194b051291443ddf4379878abdce5049f9cd8449e4245cc104aa84f3af71f9813ba465119a91b)))
(br 182
(br 90
(k 6 14 0x138a66c99f183099f1dc83a7280d8cdbcd8e32e5a915e4ecd3b012668abe65e3670412038b94c5319a38452f272b0a732298f8a76e0497c8b271d350a6124789)
(k 7 13 0x9c445b8741cd4d927f68662729c2822de8380dbded0ce4483d38cfdaba2e1285e7645014458f1141c029d97d3936075ca24565b99a76872f5d6902754ae9782e850fa2e3e8dc0745cf00e8a0689ea77477c61d914bc7f4024749c4a0bc9c3607452b02c0799c7c671d2719e64a9428bc452bb73500ecf1785845cf1784825292985e0f8f6932ff0745b78923))
(br 127
(k 8 12 0x1f98387b8096f0a44b1901155b7e50f75d2fc7667360d24e072b0b7e5695d0bf0793096ba1ee46fa064dc718bc66e42246407bcd9b9197a89b3b076124e09c3b69ab192b0161f4749de4270765217bb74bc8c257416e226902e245cbc8e97bd59740f21fc7258aa798b1d2f73707051b3824484805491e44601e644e1ee00e4655270f58b1d01fbb83cc809070120ebaaa4785da92dc44145d09231f19c2707c220f323b912065dde41c0cbb8ccac8901edd75a43326c5e658a41cdc44e793607b75d230b45)
(br 147
(k 6 11 0xb704cdae432447364a0b70ee082d148cdcbd41166cfa66149f4a1374cc141547704890b08edc0fccbcd66514dc23ee8558926cd6dc941c03a6c94196b8bc0e0ed1c16099b332b)
(br 157
(k 7 12 0x4d9b9dc34adcd5121a6517d17145a5e41c07f1290745198966c17265e4090cc2e25f417a28b76902e241cdc8c094256e0e0320b720f80a11a284839baa9820b858aa016123fa2f42112d2278b8589bcd0284d88b79bc90a209192a66c44a882917097d335d)
(br 117
(k 7 11 0xb95426c76af5d6926c1dcdae9181daecdaad880ddf8a24aba349ba4a38d56fcaccc550ac5c2e57f560a24f7496c402927521e590cdab053ea6c272a95df8172fbac434a885ee92998382b2500a0e6e09477360503dc4a2adf86ae812918380e560b85ed20d5d7d26c6e4d9820b2bbf1745f705b04ac9415ec8099b173b3329)
(br 112
(k 8 12 0x125e42f23451e4141c114bca7350bc2f352306e5ef20f360885cd2179e48df42f0b7235fb7183a791143ba1232dcb7a155cb0dcbe6c4d8bda412ea4bc8df57411845a711b71d869d7508bd740f332fc08cbdc2495f4ac0134e044134e3fe56088e3115d791702f4e0bae849df1269c12cbcfc574313247fc0f0fc769cade5a47901d3b9b152ce25f09785f26a0fd42f4fb3f964bcae85f9fca857405c4514674e56460333111034245c112e41c348e315d3c5a28352fd167e2bb4200eba8a1b02b4fb1ad582dc87a87fa69331d5519)
(k 7 10 0x67330e8332b00fba38e6cac0daf5d17011455cef8114519d388907a314e8a5f99958291d5895e8a2499aeb485883c4936199141c560d80dcf6ea2ae9fc857421580e06d140733cf0cc07452f89a723))))))))
(br 212
(br 82
(k 7 13 0x7c46e946491025a2c2776946e341d9149722048fce9402e452ccd488fe22f5b8ddf9521f9c8852bf1b451283cd9425301609077360727330d8895b9acfbd387e6ab12e6f2c4dc88099b0256e0e6623a946e8caccd258cb792de241c9b668b79b13a5827a7658d3175bd18395be80ba24ccc51e4486b6e0e0bf34628f0fa660bd7fcc2360e8a15b751e4a3351c12273b41)
(br 74
(k 7 10 0x29a9624243094e26dc15ba8532bd95111c07656668eb222a1c0e22a1cac1f4bed1c1e18c4dc8581e2494cd6dda448cd9dc794490e9177070d9cf0b0fa3e21909a5033310b1277a75064cd44bf094669f2a1092b17)
(k 7 12 0x4e058630f0682733113117a1607fc449cfc13de87fc245c1ac384e0b316908708a3e6fb72d24d9a60599a3e772fa2e14e4e7e7184944199887e1998d3b48170914c3e2e33493e495bc88909022660ccc44dc893636961626c9b3ed38f88893bd38ee1b7919091706c87225f77c170fa3f3134e43879171e76512fb72a34a0da441d4646c0cec8b91975915185)))
(br 170
(br 96
(k 6 11 0x76594711edc192aff11319a90d7fc218355593b6408768253d50921c31bb37cf2a35388c3fc05490b)
(br 76
(k 7 10 0x2a87d40f52a84a38888e1f6e335840cd8a3ac899a50120a4553079679905ece50a9edc0f52f9230827620a4441a122c64bd549c743397803cd8be9c07cd91686dca20ecc93601cbee1c0797d8c845870cbb8438fa839043f1192f690b)
(br 66
(k 7 11 0x12c642fdf038e919d429e08192f0647cc0be2c143e49d54096fa192f270650e4d89633c60bdc150e4b2f0b6901107874a49c21c0a5ed2c2029154c01df537c74b3201c52fa1481e6d0e1178c64050a5f41fd492e44af192f17)
(k 8 13 0x55a080ecd7d0bf29a10bf29a1e10a9a1b7079b02f9769384f6eaa26ebc03cddb8b822d549c74230b01f325501d272317111d4a5990b81d8b5511849f88528781267118ecc82e4a41df4079b171fdcb0c241cd0744b0b1b03c3a0a5b8d22892e9c462e07805a78b4da9541b149561b7f708d93ca2e7e22dda40677c9d546912c1c1892c2c8e1da711d92b755175f31103632336e4e5334108cea550cc522fc20a69ca6198a5047cc09cfc48ccd17baa4521b170c2070520aad0849790e0b8c83b9a4512202cbec65a419171177))))
(br 162
(k 7 13 0x17bb343041237571a199dc1f9d580bddcb00ed7556482e4f720a078ae4c12382417963632668c917469b2ddcdcb02f7286a6e43c44cd5ae78c078292cc909cb297d0917ba9032f68a11c161148c25ec4b29cf9b0d431cf0744e0b11445190284ee855191ae0b5e71e6dca0816d915e12aa02a44ee2e4d80f96791a8af45779987)
(br 154
(k 6 9 0x65dc1645527ab190507547058c8d80b8f1786447879109c07dba2409451d91806ede1c768e2755122450b9941)
(br 202
(k 8 13 0x6ecb0bd042c5109c247417cd9f4822e03cce161059c272f91d0cb053732e6c03c3c6a44a836e6a27ab2417858256e8312088241387c8eadc318e932b711244365b8741424bc2f8372097938e86fb0243d4445f0fb7350c99b208cd411f30989550b919334dc1417e599a29b97d0a61c07545641d2c51c5c590259b552587d3fd0c814467e3a4e00a6e250ff4393d5960a5a42f72160cc44534f0149b93488963f7d1d990f97914c221fd3b821ddda42c198594e645cbea1c5de42f91d642fb0b0a6d20fb73519253b789a3)
(k 8 12 0x8987029469b8290e9b916fd26c5c35448a6ee3216f1a06c2466ac450fcc3a0a6e0584ac22ec779723360df8c9b0a6a51a1e211a1e36e6a55aa43b9b89412302719ab0274509c172cdc0172c666c271d84e9bb708a665e0886133093f14101b19ab0610903c9d144718424690e93829b8271101432120cc9c3606c1424609986d6cbc1b03d49c2717e656c270d849f880fb701e4e3a07a849a81b098941b955))))))))
(br 203
(br 59
(br 162
(k 8 11 0x9e8e591bc9e160ac8c47551f0122e229856402b08aaa63e3e80d078d8c8ac2c193e83954aa9597ddc81a05988397d03e63f3d70fcded142b07cc7e6328d1b05ea438b858aa0fcd7e4f646121fde2828fee88de30391f10e75c0efa1e24383ce18bbebb88e2a91d64471705c2a8f991c3c7caf4c439c82f73f32fc1f239f9ae8ba7336089539b1fe9cbe803eb9ecdc11912a7365483ae84b17774507cbe2590a8d310b024353c936072b55472d03e4ec10480d4b0b1bcf)
(br 127
(k 8 13 0x1713fa6e9f9bd8f9c8c813fc1cfcc0f87983e624b17fc24e4644701c7c6112c64e4de6c8b2387c8b188f28e11cc4123e72fa0ee2eeb85c5889090d211770343f3115d0b3113fa3b81c7ccbdcf63b8a91a83ae9f98fa28139581f0483e2e560f5617e42f2f726dae7b450701a1605e1c7c4709dd5d01662470123c97a918f9b8284f04c586f0b311d4de5b868129e8e21cac092a8c88e17bbac2f7471f3071f2d)
(k 7 12 0x3e1e60bd7457423247c7cc310fee9361b0bc361a01a96371a0785ecf8b01f32f73d9899f16b67786a28582e9a8add416e684af71a12d880bada8eac12d19581f37d1282f77d05b1074702aa7c6a389e756484812d58ae346b8143d142d7c051dc1bcf06c055d2f9b0071b9b0bd413aa81e78bae6e02c3e0f3c5774561)))
(br 50
(br 107
(br 162
(k 6 10 0x1d5bc628f888560d8c8eefb7207c7ef747b03f36fb54cdae8eefa3dabd1403c3e47528d428d89be342abd1a872dcf)
(k 8 12 0x7793064b403e5fe6a238904a32d2f603e45fe3dafb984c46e8c9847c42c98b43d1415b497c01d843d142b0d80f073729bd0796707b48ba2e1dcf2d2124bfcee14ae8be790b6e1a3ea34ee0da348a0da34529ea0e1dcbed3ee0db3ca12fb4f52b007191b8508a428c8fd88a29cf0a774292f5d1f4038c80a5eba0126a3ebce29b9dee5d46780f32f7fb07f7514e50ae3cdba038f736dd451f41574348687975448cf5fd51b498809231f3753))
(br 101
(br 127
(k 6 11 0x2aa64048c80cbda1ce45256ba07e1199774507e2e475b83b839fcc825f4238279c1fb2f7295ec2dc1cbd64c143795705326fb17e09c1eb0c41255472d)
(k 8 11 0x247d41d849df749b01e0a561fc583f170371417ae84a5d2b23092910e22b909c0f6385b83a60b6142b43cc85a5ff228fae78f9887115c87d0f1718af4c1bcf290c62e0be78365f93de283654be8149c1b9f41cef33bb4a10e8a3e62ed489b1b1b936ba4601cdd368724cfd820ac20d48caa2e8ac2b31174d46a8567d0d9ff91848560bca5761c62c6bbba8aa0575687050ad0e5a3bbee982e55cfa547))
(k 8 11 0x11c5c5115455791a4d51d6433e9411538b1ce2e3ca15651c1e1202316b20eefa3b8af4d9f4a1f3204e1f32b65b8b716e657c3c8905f7f767868b8ebe70685dd4240ba382e99531103f6cf61294029f6c443aad2d190e1e5f63fc43aa9a4add51d64c44cadd4c5330e08170ff8682d5f00af61bd7856eb2d5331294af16a254e2c240694a0abe0d9020ac2b20124e524c85a12be610f3f)))
(br 162
(k 6 9 0x2eee5c6932471dc3616234b40276cfcc16acac03cddd140b1aee3b93902c8f1a5a2885a6bd08fc246c640893c2c2ae3846162a888f81f4702d2c27058a732620f82c8e5309cf9b)
(br 192
(k 7 13 0x11a04785cb156e4bc2382d6e34b43145ef6772851b0c9792f59b00bd1cb6e5543107c2714dc0c5154d0a13796eb8aee058aa1a11d0a367775649580c5d51d640249c0947751548aa63e0bc6c560b10f33f27162628e1c6aaa613362e3d8d21a1dd154c26d3d2c9b7b750b5d)
(k 7 12 0x3f3a12f5d03f96115cb962f0230f3cb03e960b84f1d0aecd9721a533c3b60120b364a17ae958179b828ba561599abb368e3b82f5d052acb432d15ca278140d2787c2685758736a605ea258dab32c5eb3646817aa82dc8bd4dc01277364a56be1725c97829b8509782ae8a132dd71411db97a8eae50be842fcd5d9b61)))))
(br 212
(br 59
(br 154
(k 7 13 0x4e6cadc4e46510093923410b21f0721e06a72331612ea270663221cfcd734a1600c9ae29462c745b918fa981ed90642f43864bdc56ea8e5a0787c0f8c9380c918f83c2c6c02d2c34c501a4617163aa3825bae28322f231f91)
(br 66
(k 8 11 0x4519771a4536491cd97a80bd515dc64395899655f1a29c772fa32c171197a8610f3e3450118b0925a9cde289114d15dd0e489144532e44fcc5f91474be6c668e6c4139c998e30f365a285f714cb45ee722f91c2e27cdb97d070077d4d918329b00efa9b23896c9ba310725a8e4d9161f19091701e36870fc1e6fd05cb3cefaa34a29896ea3a8621f170914c034c78c3153170a662d2160e46653188b9a51c0c54cfc3754f2c8c2998b481e488f86663924e1dcb23934a3a94074b62c6213ccc4f2d4753512b)
(br 99
(k 7 11 0x139f8b805c58671f50f51a504b9b9102d041a9390c165306c9b4b9107097220fa2d4c06e2c4a12825608a391f45848367d51a5230534b0d072cda50326a1608a19352d532e43617a6d2e462c11938451c91d284b1b129142c228d83e68d4b911fc5)
(br 55
(k 8 11 0x27b502ef45c1705c242388b3c1a17461d42423ec8ce0f0b5107c1a312384707bb86d441f1d62c245e948d2c66c48d7b341c04ec88d4d8fe8b80bdd89a52340e1da79b3427dd2b077364885aa6569ea0951c75278486306e78565e0d897742c1141e6c9129958369ba50368a25411f7b230362e02c3e5a0487e440d2947c6efc9b2980d0b0fc8a584f0685a240b12dd47c0685a24411f7b45c5)
(k 7 10 0xbd4488e03c5331690ba30a6d202d6c4718a9c4e283e14f145bec804a08fe8b91a78bd0b37816b6298fb4847a30168ab10c48ea78a238a63e0f859188e118fd2c489e31564d40685b780fdc59bdd429e288d3c24082171b8a244a736a5244a656178b7a92b41231f7f97b)))))
(br 186
(k 7 10 0x3c84ba97a4e0485e1601a1613b223db81e228f8914b03416208f848e93918b7272388e62d20fadc0f9382d2c1dc2c4faa3bbc9883f7b07c740bf847c431a789e3111044fc65e44da783e3a46122e09e8fb223ac8d2163a8698b0b1d0ea1d191751)
(k 7 12 0x179b032161705d4ddc05e325a1bab01b178f1aa0879d91925e2eb79b2300b96dc978d22f8ec686a823482e3a8fea9e429a58ecd828a2858758d9126d841142dd49e1162c754ddf142d3b851771b06eac826585179e3145dc8202309289cbc81dc5352d18a0f8b8489e47511b19314c503a46127e7374a08ea23217a94c5288c9685e199109cc55b9a827238f4185)))
(br 66
(k 8 11 0x996289cdc718284e8aba1c3c6cb5d05ea5dcf610465eb220482c05a58273e966c31294120b8a616969e2384e473aac8747e4cb14416ee0969e314503a0ba505e3dd01b16c591c2405c58161e9671816ee429698e781f1cb0788af5d2bcb42a9b84f560bc772320fc5cea1bf183f278b92237559197aa14052f88e27193b8ea9903aeb8a6f72668a4dd0520644e32fa8721e6258d8477b91195d2f)
(br 76
(k 6 10 0x851107db8c52708f0aeab26298a917508d8a4e01922c581f25f78a9ea652af8e8b70c81db7232f5104330a4d866941d0781194cd906dd74348fd822ba98e782f4d90405198b1dc50b)
(br 111
(k 8 12 0x52c694b366b846c51d4ca08a58d05d8a234bd54a468226f141b468278bd4a084f0f367cdd29f8878819235049b0746483c6aa208319f93cee6f1419a504e0d050f8833529b5d017a56288d042352c698a1893c8e6c7f44de280c8589c2e231d06536eaba234dcc50fcc64f1719a53f1cb2649b265040c9b87e1d4ca0dcaa8233a9b9960f3033974336278350714a114c079d0949c65f50798ccd875509482a447297e864a9a1415d2f)
(k 7 12 0x55475b83947174f10a4e470f09c28d2a180abe3a1063406f28a56f364d9043c40d0798b9e4681437ba6288edf2c9b0cbb80c5a4dcee41c54280aba5e162966c8f41099854109913a0c293641a53f10f12140b0bd18764601f32175d09e9447a08b22719853f128c995bc29321891c5d557cf2c992aa146688e36329120ae9780589631175d190169722a57711))))))))))))
(br 173
(br 122
(br 101
(br 99
(k 6 9 0x1f53785b89c8d147398edc5e3c6362aa8060681a3c9197fc893c355e49dbd5c0d33833c6868ceee6e06542ce02c340c6c03956372905057563723274b)
(br 92
(k 7 11 0x321eaf6931ec372f7870241ea11608ed3c048fba2c77672d30419730cf830e0386a2233e0ae812308354ff730f5088cf829e3986ba625c196d09821104b3787ae0c39ce2587aae80f519f57053c208de3e7225a8a25a3c2d11c4e0f984bfa87d916273b1249e222587fbd6082372f32d6f06167d54fc129)
(k 7 12 0x61e70f6de07cdbcb4ffc5d06f1f30fb870ee2b912d0f500c674f185bf044f248890612c92d9450de4b1f94393e848b339236e45096e7425a1ea278889e1484f0933d0a5e0825b3d081204926a14b671f90ce5a99f552c670fb8483ea20a844b6fb6735b70b0d)))
(br 117
(br 155
(k 4 6 0xb57939b00d31bd80d29330937)
(br 169
(k 6 10 0x10427040ba88144f909110a404cda7caf8104566983afe0ab81dcdaf9823b16a084a78760b6ac6ebeca1bd122898daa1f54f068360da881447742f8289e2f904341b1109b70b)
(k 8 12 0x1bd060d5bc0cd90885612354f09fa60d53edc279b8e71f061a048446f0a22e5fe0b824e5946f0b01aabf3af8891aea8582fabeae096e170488a78c16f0dfce11650097f5e7608098f51a88a7ba81141add9423e0d0c1723e0c8fb7114f00fa88a7db85869485ee026447e417448377c37bfa9160fa97ce47e594571221b6e162f8118f170453623c44d436121b86a77d30133604bb8d4edd4090d4136e024dc738f830d4f8d)))
(br 133
(k 7 13 0x88689f1a3783ea6f0311fa69e8a4d8baae05b11bc1baa9447e428b7b2822963ba4f91f54d0eea227086a21fa99c9dedbc47a28a2479394c88184501f58345b78f2d4de893cab8f23386ef3320c8ba8a78e807cb54a29e8d22d59126e278463c2b8fc91e47a8411a7a29adb868c611f269e23d3d15e4744db10b)
(k 7 11 0xd424608be13061a608d5bd0b291448f03e6ab0f820826b7a162bd0425141b8585106c24df04cc1d1d41a5087a8365a0686c753c0526e3acf8218ef4478d8e8270255db23f206f423a35b70d0b4b03c97d5dd53c5f13d3419cd53edc08c99becde06adf61464c3e6ac118f4f291568f23e348fa11f90be6b6e1a28889194b330b49))))
(br 147
(br 125
(k 8 17 0x4714e4dc4f6104f092b7518437047740508c18ece4049c84d8ad544665274c8279c1be99686e3282ef5edbc719c60fa64d9b45b83d591932c5110ac2bcdba9da7948558ba6411b28449c7b0b6f2dd3d1416eae4c5520c341c9ee6c6eea120b00e3ea2ac1c4632e29558c738388c01cdd6f14039baad553ede3426cd80e5fdf424ec08c4f179b0905b682eb701c2c139578c564c889a327848637b0b074dabc9)
(br 117
(k 8 11 0x834f610397d1bf1b145113cecadd420cdc76ca036ac760ed94e7ac07cc1c0a5a26eac41839bbdb793620c7cc1c690d00e3e66e05ff7a0d2303425b48726dd4ed3ca41553c41838160923628b65ba7aabd9b8870aa062ac183f28d232aa865555b7bab13cee344d9043cc4fc50465557055ab1adbb2832bd8fdc4f9033724d1b57060e053361e6148121e66f502b280f3574f1c6070f3048d2a26b83e60eaf565616d7a4f5502d44650596c3b0861b7b234f570ec0bdd097f33)
(br 133
(k 7 13 0xde031556ec54f451ca7b8d1482d8d1bca594242b12434248693ca44f451456e4d8d0b02d95d0be8aac59b039230928a6db4508f8a34aa13dba2b8fcadc8c655508d6e09830713f1413aa85e9e41c8d5c29090e41c8fc83a8bf9b8554f027570480ea2de08d5d3ca401c8d4409558dab1d)
(k 8 13 0xc94d104097f02c13e40cfd416120e6664add8a00733373666d5704160fa9b23290fee39b09b528266129e2cd5cd901d5ccc3b144afba3a10e3e205468297f1599b48aa2a8eadc55579b3241e2adb85e2ae0a4dc3253cc3d4837f52f7324877f52ad6f7415d581fb5b374f91d070301cfe0831d07371361fb7b0076e1d07ab551360e83918397f4d852ab0755574f00c03a3303329b9b41cd44d91869648cde5fc7907572ac690fb7a0e3733510b49))))
(br 157
(br 155
(k 7 11 0x136624d908312e9c6091c6f23c9bd063e662fefa0ccde6248934866c9c10ef6de4d8ab0e9e8e591ca9e2787ed342e2c36554673ca882d3c21e0c651c1e60cc61d49ecea2b20b31032fe629888aa2032f61f37f8706a79751e55d121d4c4af060e421443af1918ba4386487071f3354f0de4f01c0d3e439bd8ce847b0fb210937)
(br 169
(k 6 10 0x210d024648387819ba7d4d84f901ea462a8197b84a080c82497bafe145541cdd3c1155c841f8e0a23f326ae8fefa286a5b2219b1b01c038788097d0cf1a6a080eb7370b)
(br 134
(k 6 11 0x2c1a419231fb0b4b1f0bb423fc790847a59083247f2e08e525cd85ea5d874785a78d80bd60c3ec8ade07807abbcbfcd80f0b8d6844b195d2711255b731c057214ff239b0b4d41)
(br 183
(k 7 11 0xdc1893ebd0409f8c0f8bae5be8641ad2c9e27eebacd907149b26f0c2e1904e0b2106283a78a23d04db65cd9197a8413504fc1d30286e412321c6e41218300c0a016d6966082d52e34f2306c866c216382ebc1c0f988352183063e6521fa80c62015ac3e6b60b216f02c16f047c108f858da581f61d52c82373946f045e8fc836bd4d0b4f7f)
(br 197
(k 7 11 0x72a08bd4018484f091087d801aaa7e084b030b638380f01643cbd6639820b276f0ab820b4f25bf83e079823e21c8797ac05879b23e960c10383410845fa05b04647307d849b80baf174fec1058493a2dbc092188b1f90b024550f0e37f79673940f053dd40856f1c3963c9646b70b04e3e25828033fd00d3c8c4f21c10d)
(k 7 11 0x16877f0e7161b036734b3f30feaac5084216f314c1551f049f8ee8d671b9a6e588243817163720838c105864fcdba4d5d350c1019ce3dfc7d0c4df8c10ad8c4c110c383c180dcd7c6aac5dd0271f92e84efa04ee918fe819736371fc500646bbba02f14c713c2c8edcd42d93f044b43e38820380931e33773830d))))))
(br 117
(br 169
(k 8 12 0x6ba6c4dae9fc6c2b0ca570ae0f5df40308adc77364e3701b13abaa81b030f236163b8fe3622a206dfc2bad938317f11077513dbf9740f747f0f2fe194c5740481994ac9cec1b9ddfc570632066ad362b057563c808886c5e60df47cc16f04652d88806165ee15df4832f70061119ddb193044c163a781ee5f7069ab55c10315c2c6c3515f74030847d60cc7119543c6ed89065a126e0e0ec0cca0f62e46ae194ec0f0b88988111ec07063280cec65542d08c65056ea5d03ed3b0941)
(br 155
(k 7 10 0x7719012e63b22f766c20c84399b968495e169d86f06320c832ee1e60c1c1e60c1c3ec3e8b8773b418cb4a78f989b9304f065d19106d22a86a89dd364430632419549e01e0caac6126ef64688b3b9b05534bfcd9dc3b5d190ab164d938fa3ec1b764c1f944d9389b438b8664c03c18554183883070fb093791)
(br 190
(k 8 11 0x1b41f94193908c890dd5c1ef40672c6a6eea01cdc1b83f187f3705db43c45610f462eee0b837076f0eee64115c7717074f0ee2f235efa60b803631553c244885846a34f0d0aaca1550403076306a46c50dd553d6edc43bb817d70d8f6e61ed6c6437cb607ca1556c1a9e0f5601805d3d6e4dce3c3d838f6e6189420e498e6f63ea32278787507118eaaa126f0617aa4ce617ac88aa8272922e50cc98919b025de2cc541753b)
(br 197
(br 85
(k 6 11 0x8f040500c8c2c4110e412f504f8f797f1e41c3c423d3de78cab3695e9811f285c121188a7db831652d8f638c8db25a862de38794fc108f794f1183)
(k 8 11 0x2d0523c847600f062208b281e1db2f59c8044bfc5c12ca6091e7607222acbd4570485e2c0b9fe8e57f8f05ced04d9079065509370f255034182e04aa8ab2b23dfde55c9dbc4121c41232f50da8f1b304223b697f136da209b46276561b82e57d305c210884db98263908460c1d3c37013160e1fe3c9c47a78d98204889c88f7f23de4373515e9842050794f8b0b00c5793b793f0401b78396d4f11dd0917d07368dc01e08463e0c20ae8823293e2da4721575cba395fe3c9c22d3c2103e50651f511399b3b75))
(k 7 10 0x159040e47b7c8395d158f635371bc2b111702b6d0d4ddbc1188a784ee8e51ce58d44f088aa276f0aa323ea088b84113b793c24acec1ba3dcc07cdfd4b6060f060af4c0580716dcdec0d8c09478dd3edc0f6e7c605a12f60e6e1687b7f738f830d)))))
(br 112
(br 125
(br 197
(k 7 12 0x3b2b0ac1d8c83b0ec44e49736ba0ba22974ed603c3e71888ff8330b0cc4775a61bc443e76fe0bc4b46f0b2189633110de160bc7acb16f11dd0f2abe3d30221584b79dab83b6f0b45d159d99b28b17d01f61157884211cb07370838a21896220e0241ee5eb2f4af1d9ca5a7fe436f7f8f83)
(k 7 12 0x2e466b3f937248a418ec220b330163f2832bc2b3fd1b85d15b79dba8771192c9a168a559772443086ca76057060ac3d774764193ec073bd982b57795f743110124632e28599802c3cbff5889995e216fdd042de7601cdcef0762321c6073fc19b8764d25e48feaf0acab47bf9f98093287a84216f61af9c0d0b0d6ee22968a0575d190448321376fb173))
(br 153
(k 7 11 0x11324649182eba2242c706e9b2f50ee9a0e284fd452c92b0a57474113c83a336f0bc450a6b798a22422f46926bc95819888d20a52ba1747fc1ea0ac7e7863f2b7074e69a461e0479a9e48f0cae3f231446236e1a160268e91ae8c8c57701b23195d451069101425d4118584782110d0ac060f23f246ae3a524d883ab07029051ac1ce75656136d652195dc91f)
(br 145
(k 8 12 0x3379031d074caab07016c9190d61717a95864a4718c9cc1140c0b653541838195172d745ea3281fc18307293705104229b97a82e1141de5a0c656d54ab0a4dde5fc01e2cb29793707032f20f192f3c60370c8ebc85c8c1d55cb5d570bd59617abf882018ce6a830705eae6ff921078c2f5022420e7f83451078a1947e56e0bdc443e0fe0c1838cb0b60cdc83412f501d24c2de4bdc0bc19960f878bc97a8650ff18111f83457f298f)
(br 109
(k 8 14 0x2e1dbc8221d02c221ddd1d9181863ac41f7e0dbcb14d0ac2b3f94846821e40c5908c18790b1fb104d41ccc1705d746f1788de030ccde1ea2ef580f56f5b1723193361bad4910fb192b16fe37f0eb960fa52196fe35d005deb794b24665602ef48a330fa2e2f117506df620ef2ae64ac4b10a797ac57418a1730f507cc5207a81ea3ae63e325e4110e9181b782fcbf9488329650ec0ccc3b01cfe07cc1d76c6442402dfc05de8248d8a5217a83297f106820ffe0c1c228fe85729792d60dfc8c83c56f26c64a0c8c1c83c5918f)
(k 7 11 0x16202d0f56f451f0142ceb0b51e3f8acba76de0d0b43ea0b47723d616b79480fb16b7a28483e02c64e6028faa691e478eca644793f99420919fe3c6509015cfca28245d170b61f9d57923576f1d8b)))))
(br 107
(br 182
(k 6 10 0x629b4c522c78ae2b9b81a3562c790806a2b25bcc4314a63d2405d123ee36b3844c4cc04a3e2cc91b4ccc6dc078cd833313fd4d)
(br 192
(br 185
(k 5 9 0xee3b8bb92057563fdc92f51126cab5883962ef263b8ba50818e896cb15e48cc6cb18b)
(br 207
(k 8 12 0x92285752c2b8894b7f4f3304f07571ddfe4c3ab5912ae449ddfcdc3b8ff849142699b4b5d3bb581e46d2d7471bc9b83499a5bbbfb38922e9dd2c49198ee334b7f05d4b4509b6b4bc91987a833310ac0b9a66d740d19bba58ff866378cc842eba9ae660d01b795dc94b3246692ae22225fd567758c5858b25bc8464daa8516f6e524cccc924ccd241dc841a8a1de923693330891b5dc94b03)
(k 7 10 0x12c6c598f2ce3a01ceece6615baa88ae1b83892330d512963646458dc3377c509792326acee0ee5ee0e67262494296368b04b0f3096d6ba1892dfddc45bb8e857921dc1cfe0117f0f4b1b332fb3f3)))
(br 177
(k 6 9 0x26c841ab101a490723c8f212352c5c25cd879c98f2f59308c213a8ce35992b83936b122ee82f58d24db9b8570701db42b9b41e3c2bdb936348f458b)
(k 8 13 0x47c981f515de484dc938b7b0dc938f5088f0343c8e3524559de4c36038ff1a6e9623cf623f54f65f6174ee7b27fa8c5a78299b3f86c3fc7b3942775588a59f988f4924d568f4b06e4215d3e2ec44b01cff1e12c24de841bd5c26cfef3c6778f15e2d3c3fc79ac8f1b00de39b3bc9a5a2ee86e04c593c17a86e0e6a067931b839ac7a486e770dc8c45c508ad66d0715a5db95655e4ac41f6a14d))))
(br 102
(br 182
(k 7 10 0x8f1beb70323d3c7463218343b03098b03a7fa3b00d83c58f1f0b27618c7311930ece63f8a08f2d062bb7136465902bc93b1988cc98862188314d9b6d09e620cfda231fd08ddb13367641834038a4598d83c58f21)
(k 8 13 0x4b478f80fb16ac4864c16b2876084ec5b1a451f1bc1d948183b090355cc52dc5a0f1e3e3b164791e9613f144f4ce49889623c353677d5378ee58cda690825cda284b771904f1f4b2bcc464a59bc3266c65348445ac8f11a9e96479dc7c16e3c1cee4d88f777f2ac5b3cc783ea90858b6978994194ef2cda7f5b05b3b9b672c5d64f258898c989a4923d2c6c048c452b13b2e812da162623287778b73))
(k 7 10 0x7faf46a7848ce0e81a48ce33e28247c1dc74e62d4689b3b169484c580e4781d363bc69162c652e8ee3bda83edfc01f61ff62124537c672d162f30f060e6e46a6c729a81f62d83074121))))))))
(br 155
(br 133
(br 170
(k 8 13 0x14cc66f7b4087b8370bc4ca59cd2a465edcc1d15c842b8ae4e3a2b90bd90e14e6442de0386b9a8e1cc8adef60bdcc3295cee6d3fd3c1782179084d41cb407e4749d14573787d57790ca2fa721c5f6a69357381291374a05e94734505da6139d89d1397a8b232938b978f9b78284f172dc2e0e6616f274d66605943293c5c4f1e78d5d1c6100a5a1cc15ec9edeb2014778fa8396873512b8da57354f0be509e2e5b85c27446df3302ca2785ede4e89de4271bdd73a6ab2014a43794ce851e365d289e6f731d39)
(br 168
(k 7 11 0xa6ab360c9164c4507457212908421530581f68e2394e4c32c57873545614f1f318c10d2a74ec0b2785ea196f7301d3b2611c64472748ede525a03a4ede8af60e63b3a16d5d1c214e811ab8e9383296aba3948ae0d6659586045ba0594454c8294500e525b3a06a292d23271d0aed9610c49c2d9d5939)
(br 171
(k 7 9 0x2b96c84a410e8e5215e1d847cd3c4ca98d96159390075285b188ede1b4ae1621d542335a88b63ca150d5d1d3f9443d280bc3d294c8402a1ca487a50cfbf212787ec2ba1cbd5ca4593070b4d)
(br 166
(k 6 11 0x7293053073f28a69ca1cab6a27298b98cd4d08f064d4e8813528b2c98ca558f8f28384d7d43d29680b8713a3a2105a88614f3145)
(br 164
(k 8 12 0x3a064c15d3c2c03a8a3f280642c1de453146943c45129819070b894d019470648adef603a744e2ba3c08a613a16322b8cf694729a7bd8654781930844e9d298894395cbd48a1ab151232169a0c7121613cb203b2aa94401d7c49b03bdb79365c83a7aba3f29680b19029274520c210e93859328749dec65bc890ca1d2703b7e16329a00ec61601cd2160652fe17b6f47e505)
(k 7 9 0xe4c41c81de43926c4a8836bde799a054d9b0e59e227142e13d1ccaab722a843120140f966a9a3215442ca11f9472217f26c38270861e944d72cd83127e28797f273951c4d5309b214da57d3b))))))
(br 129
(br 117
(k 7 10 0x3495d126e0befc2f6b291266e330cb19333b9b02bdf9b8bfed6521480c1195ca4dc57273313c221a4459407030ab1117310dc76af26fa0420e15dcc0f261b21b7e526e1d9396809dfc24fd42f12d15d74170766eaf6a318849e0d53c109d8188a7c82f5d15cdc4f3b6991)
(br 109
(k 7 13 0x1dc6b5d214853b08503c18c95c0fca7c919b80e2f5d1745e442eb58b48a3ba68512bbc8d646940bae8990bae9ad9d263a8ea9f26c906eb4200c87838916dd45765b537611743a0ba2e06830fb4a0b48cdcbaea120ec774503418665d62a0dd4c4ab1b87dab0b4295b372302d9b053c6faf34a5d5727)
(br 111
(k 8 12 0x3f350307c80fca48cdc347705e52ba91170c4dd0dca437910d031354881a526eea034445c0a4de440e940d6440c5d168cc178dc3e644340e65eba061cd36ba22072232222a6c0c1f91a3434dca67408906461a1147e52312e8183f0d0ec8a55037292ea28ba7646063a0447e622e9ac2e94a28ba76062e4e1f4cc11c49d42eba2e8ba2e4e02903238908c233508ca59423d93761)
(k 7 11 0x5d7324f145c5d04529037d07194bcbe9755c9c44818330bd745d7703176282ea94d40c3b83f2f5d03144b5119a9bb0ccb28351225d2f24ddc5c0c04537073b831bc9fcdce81f949bd281cc80d0ba7606aa2443e4548d64434910ec47965d0bfca40cfc1f8685d3b0357271d))))
(br 125
(br 169
(k 7 11 0x37028723b9b0fdf4241c92677361cbe8889b6f50939b4f089d82bbebfd9bd4751e5a4aa1700afb06b20e8e00712172109b031bc485c241a4dd26c6428d26e933f0b063670b01424174bcfa722e22a6012a621370fe6efac200389530b908018de242ea6122b86e8559470ba06934283196b49b8582ea6c44e42100c8e22762160c8355592719)
(k 8 12 0x84dd141acbd745f8389eac760a0426e8a3b94c8f269e11c9e6f1ace3016c6d26ee6ba2bcdc109b8ded7361f61b4b49b0b28e0e1f623a7c98ab473085985a50170a2e8231905e2efe228655eac9dbc15ec15e5e3db5b9ae8fe5d3589c3ec1651c5261044d74a1f61387e6b76b0d652072f5d11c0b9fcbc442ca3c28ae2bb793d582805592288aee1487dc9f28374cd2984550b9388530ba85c851ba98b203b8f92d576f270917404ab85ce72f1a53ac07df5a4f14121dc6e2f6f13c5e654c0a574145d7349857af6f271139))
(br 117
(br 177
(k 8 12 0x287f9dcd83b9b17efe0b8d2b21542f6a69bf035d2f26d0e10e77365ea21cec664c3f9d804bf9dcda9406a0e321a5ecbefd749c048eaa204ce8b2aa5e1ed6415d541efc6406554ee1e14348d54432acaa906ae0465d352160d5cbd432f8429e5ec82f4183a1cf6b2aa21e240742c1ab8c8593f326e8c591f307ca3fc2ba7c94c9b164b4f61f66a194064f2310a1f7064213c7b1f96f50b4677e3b290937)
(k 8 12 0x1adedcd74871387d80bc6412e60d73c1336f66e0172f5d006b22ba0c9eac84591396817a98c7ee5eba05e4e1f6138c80b070c819930363ab7b174062d0292f5d16459851649eadec850b30af6164590583d580eba06c62143ec6b2c8b30a069649eac274d6e62909c1cbd74498b44eca593bebe50501541cfdeac2a852af7e330a4281c121781c9d7b193704429031cabe24f018272f329090a44e37577d0ae65550a4ec669d978c707930feaa0b4527b65aa8c85a4ebd8a424de6c2aefc0c5f8ec0c64c704485653b290533))
(br 109
(br 177
(k 7 10 0xee6c7f023097f9b051676501ae9783221e6c3ec9b3b9315c7f0fb1fcec3f9dcd87f9ba506a322f5d270125e007de125719089c97f03e26a0f88bff96b2194d54cec57a587850ba01f788ada873502cea338bb1206224cebfe07e59c3ed95443ab68bb149183ed944f90309c230fb830904e7621c9f06b2455737)
(k 7 11 0xbc93874d450fa871f304e21d9dae6dec3ec3d9cc0a05ef70e7302b5b380a57275d21c75018a5141950601e0dbe1c3edec35c3a4c2895ed51417fed5cc590bc67076b15e6c3eded3cdc8510b8eae2b824629a9066501848f283571927194270513c139d8184a987f048feae6e0bf366c9a18e0e7f57936133))
(k 6 8 0xd59d6ec50dc339b9aa8ac89b07d90eef2628846ae6e162a88cba2281f15126c8a465219544a6228f6539b23353709))))))
(br 179
(br 125
(br 162
(br 185
(br 112
(k 7 13 0x7c40e5607c1c5edc8ea175e88f2dcc4583fa0e771f990776b1023e725e21dc0e3e61ef2fa154171941fb3fbc7c8c65553f1cb01ff09232a95837b2aa9a8570f03e486ea1fc7c1e46170eab204abaabc8c8052f10789dc5fb359b)
(k 8 13 0xb24380e3f79b21cc505a666cd57ec065cc7d9907cb112999be319e1f5c502e3e0f9903e65670b9cecf8921224430f0fa8c6158fa8b886218fc074d9487cce63eaea0f83d4c2407dd81e3e1f86a1edf607844cda586a1ec6078faf783eb7a171606319148d424e40fbcef33218d95124c832aa1e120b0706a1618e240535099b5f315320992fd552bab0bc46f90e4bf456ea33a88572f10ac3e645d8ae0e56ab0e2a8e42a84a1809752895564c505309cb55351985))
(br 163
(k 7 13 0x4be7570851aa464edeaeea12f9e2424533a9088b17042a3f39caba787f3309c5547395920452215fc299b0248b23350e6d64e960dea6ce73e28e7750528285231bd4c242ac2a389ce47c05f8c8f993b7828197b429981190c248e82239b8296f270553519853965)
(br 75
(k 8 12 0x3e455fb79ec4c89c3c0d10df8ca0d07c85ae04210846510b78122105b1c5f28420b00b0751370290f98b84884171e46aea890b8b1323e035d42c0bc61c32178c7ddabc2807c7cc1c10dc8fb96e69b6b10a0bd43485cd36ae4e9608cfdc8a10938329fbd58b22ba58cc28fe4d8aa0eae3d87cc52ca6e66064fa3eb7c918774fb3c89e0f993183ff193ea3c8c7cc0a48c24bf1a04379992b8796444afdca890e2aac8879930f1455471f3144eca0d4643587578539)
(br 64
(k 7 12 0x2ae34554c96aaf0e01a27bd571f45c139199c7d171f027577d79e3214824307c17093905d647f195f49c1f09d5c46c59044e2e3fa0cc72ae3f7057395f4589df50e19843049484e5e2720b8dd0a96fef2206e47ee8d2093205e2730aaf0e6a1e23ea1c3f9b999321bc1fd62e273977)
(br 218
(k 8 13 0x890b6304e5f810cabfca0a2b85e23aa242c1c42abb9a58553703e14650a6f21e4e6629a2c575f138078bc55e1c32ba95c6614e4359bc142f85e24e0b02144421954c42de05c24420785d1216c71622c4eca2f89d16fe3a89dac179405e20d578573112108bc589d0a0e965db5c1e484349c32aa9b8121a87c2999c61326aa7162643cca3184af809754c832af0a72ffe01fd3cde87cc842bc8d43c1390a72f2352f15700e214284b14a2ea012276535552fb)
(k 7 12 0xbf023f8ae8b8d039cd2c2a9b998a604c58aebe62a64190d61d5e140655ccb9602bf939c84f591445e8fe464e161184d87a9190dbc2379990f008f9dbcffc0bc43c48c3d4e4338bc48407a83a6c8d2c7c06a1fcea2079bc42178919397c2b0392f1791a8c8730f0aae1fc5337458af0a0bc55dbce442ac8571ac2879982f12103e3a85bf81e2f157854b1f93f3))))))
(br 127
(br 185
(k 7 12 0x5ea073b87f17a9db381f607c1963bf499d8c5049a8ace73293c84730f77033120902d6e1f5716026ad7c0f2e8ca1f26dbcec1bc84561c9789798a1f9bc5e20f797d7705e23e37b28175d0fdc8c3f75cbc87d593862adddf0c0705eae5075d1d41eee5e15574642b0c81eef0e06594270fab85)
(k 8 13 0x23cee8a3bb5842760ca1f3ff2180f398bed66e139d82b78f980b87db5bc3b358283b830ed9407084ec0b83bbb58ee3b4f937b0bd3603906ff1e17b6a140ca5f0a17b6c5ae8651941c3c8582475419096e0b0fc3024ca3a90b78429f16efca17a1407cbc5c120fe3e652f855d04eca1bd9d6e2710a328e3e1ac6424ec07807e1f584c583e0f851fc1f07f593bb88909012aa34812aa07ab3cc8f96eca6e721b4138ba2424fc0b84a78193b05ce447887c87d515940dd0a6a42c1db824851b858058fde5fcca83270f33))
(br 147
(k 7 11 0x234071c91de817925e117943fde9d4e63c0e5fd1b1f0a1c85e938f993c27811fc4c878380e7faf0294406ab99614e4a4dc22c98096f2789913de84e1b025217a6cbf07024171a13a280913b282c0709f4c09550fc94dab)
(br 117
(k 7 10 0x6a8305370ec831ccd4dc3bb183b2706614e6edd41dce6163439558a209c3e14dc393b0758c9c9d82f1379c87cba837815f9ac20e14dce434a43b19472079481ab2964ec72330a15cd4038af0a6a32678ec21aaa143ca4dc369783e60e629542f715c1eb872f62a88cfdc652b815ac9782f7591983854133)
(br 112
(br 197
(k 7 14 0x85397f8f0850a178af2f6b26c5e8557a6936ae96ba6983c9f8787fbc12f3c0b6f1788cf2b3c87de8aad310a979e1aae6500b6f1f8bc4158f987dea6d58550d03e6b3f99715d43cbf8f2af7a01714fe02902420e3f821ba9f9e597ee160cdc0ea86aede2103eadeca1782b09c9023cf09751f3b0347e0fab299e2f333d7a092ff0834b1f3154f28385430f33)
(k 7 10 0x157ca1d9c80f0b00f232ab29a81e1f32150e0ccc0bd07426e1552c6e025bc3ea37a19dba8574b016af240b02cbd5e07846161207cc3c463b0aab241b2857794187c2a1998c90613472ee3f8ca1f097d6268fa848ca096f3ba17500f26a5d581f4b3bc973))
(k 7 13 0xee013924d949db39365d144428d778b08b561c82184885bc934f293b01f31f521c18591f3093341324259361517561362d1aee3701e62dd5920e6497a58c58b64d584b753718a6e12c24ce0f8533190def61747dd17ca225640d07d73d14234484685350f33410b))))))
(br 101
(br 153
(br 162
(br 112
(k 7 12 0x321dcd9364d8b937326591822f8c0bd6e608c242b0cc5b3419ef1f30f5065c626c32121e20495d3b582b07073c6077d00a2e2e877c582e5918c9c61185eaf20f10d57ec166d347d0c87dc8599035661f7698b8ba06b3c19051be591ab856658ec2b05199d)
(br 175
(k 6 8 0xc1d30873c60ec99a4269b3c7cc7d411ccabe465e2827ac21577308d0a0be28ae67f79097889a1ac17ac0508c8967ecc58171f52d8bc467cf21ef0b)
(br 133
(k 7 11 0x350cf074df68b81a33acc1fb3fbfb41a2e32cfe72268380f55523dd4d41a46120dacb7d08d1efe9bed0687ee1dcd9ae2a641f75982e33ca14d0723ed09a0e038840bc218bd60b426a0b87e417cf0d0b)
(k 7 12 0x4629c5ca72389011b6cdf18d73bcbed0689d191325e20b9b2761cd40dbc63fa0269e248c659fd9cc15500eda2fd87f5fc8c44b64e677b402ce8571fd230d0096b36e2a64cb36919a9b832c8caa32876b0aa329a01c328f232abfa74c5183a6cf6b0328f232abf846ae15c7f4d97944ce868324ce198a09025d45e20b6b1330e2a8ca6932ae0ce5eb0e199d3585))))
(br 177
(k 7 11 0x72eb0e1a5d44efa0feeb16279b032615353a320e13972ea1481d49bb4d3f817ec2924a674bd7417ab3846868da571d17056465775236762c65ba88b3a2b0ceea9d8d850ac9e3c0ce0e2f9d851a4466288c17a91ab939761198c7cc11f6823cb2701c392915eec361674740c8387f2f03867e5c29c948ba03c19b404c2ce9728557bb7537)
(br 122
(k 7 11 0xec138fa8f98ea5e20686fde1642837750741dcd1f51f305d27a1468271def06f428dcd2f10c63a286dcdf61a160e47aac3188c741781ffc7421a6e034171a1d23d5618c74a10d376fbaf904613f38e86e1aaee60ae3c2178ce4a12f5d017918e9383f71786614578b05e3e24e1b5601f22f1e71967f3907cc1c8c05e6de7e782ebda0bc8ce7214479eea4e00ee6339f98299a57850d3729)
(k 8 12 0x136ab0b97d6d478d81a5b23fac6291a471685ab172ea01c5e46da3485e46fe6e77aac2f26836fe07dc5c354d8bca11b2334f7ae82f2337190b174370ce46ba1deba4612ea2e9a41b977bcae463a2ee481b84ba98a2326846ae3a0aced5792e61bc75eb22d5cac038ac054d0160f24c511bbc0287ca682b23571d15c1791b7c87c436ac831078a4191849b8329b178329b1781950f18be9dac7d4d80ca845ebd63a5e9a03f23a462b1f48b9be3575d2927))))
(br 145
(br 160
(k 7 11 0x4386b0722ca5f414e0d07346d102520ba9b595803d4dac8a39070fb14222949385645413b07fa17309d6e55530f25ea8122949b813a799f8522ec526e0eff60753cc17ea08bd4a4ec19e14c9272f103f67afc8749ccf85293919e36859499eea0ba98ea270bb0f929468ac8c08db4a4562e3b1604e3a855fb09c4f3412b4591)
(br 104
(k 6 7 0x1160fc3b162e4583245859d2ac079b81f0aea8e26cff4ba26c3c4ed560e817a9187883a4507913727)
(k 8 11 0x5d0330e14f35aeac178e2852468314dacdc1bc2876ab9d041148d9fe8195314d3b0e6bab18a07a1117de6b2900f358391a99b8284ea38270f53ab074a601d4dac2641d4db4df34d406ce855a2d3ade5203a6e0f224e20a741ad3a5e820a0da2e1a368e8db920e160bd4193517881fde410704ef21710405270fab0cf32335e417f8387919ba99f8339b83b04ab5b8b8328390e073fe0adcdd4c06714459486d5ce853850ff476371f74755)))
(br 129
(br 162
(br 181
(k 7 10 0x1c8cdc57270ac264dd9437570bbc6438788adadbe74c6b8fb87f8f1b05d3b1603674dc2b4793dc83f8b00e560fc8c65364e9a4e85e2721bac8d6479b11e3ee1acaf8c142bf2ff1e9b23273b)
(k 8 11 0x27764572384e8bcf2330d0fa61a917b37201e23ee821a88cdc4e76458873f721ce40fa60385e3b243a3c86e4591c8591f3109b81cab919393a03a3c8e2f3c1971e872f1393f9dc88238b0d80eab91939c671a343c46d070ad86078a0c7e991ed910dc8ea271181a231e47dc0fc9193ab93a232a81bbf1cabbd84209de48b35230706b8a6cce827bf1c9ac7f8b238fcf29043d6048d90e0b9d6461316047d612108cf1d0fa1e2072f12357274d))
(k 8 13 0x362c8c8d1de280e1ae283a46420763a460ee3c7f8a01d97f86e2c748c1a120ed6c1db3a2c74845c3f2d9d4559171f1a1b99c143417f9f852b64580a5fe3b32488a4ea07e5fe463a0a6340a1a133a1ccdc08d5c12053747922a13b75274420ddcc141789cd226e460d23e62f1b90572373a13b1d245141155d9a1083816ac0915c840a6e0748d72830ea479f1e524e0d91e371d8553b0dc793bcf597547))
(br 133
(br 177
(k 8 13 0x13a1798a61ea1d550272f89bd9c2ecb1e09c743ba50742f599533f2748d3f438236d0918ada1599e533b1edf60bd373a0b932aa0e870562e2280e3903bdb779e4613b779e158b9fec787b196ececba13e41c2f3914b866dbb2309411b442a28871f3a506e3a1b4766445b704a99a8a50754d8c41bf94a536d6f2101d3f36f14c533f33f29cd14cc5084162f1e5505d170077f3723a510aba07cfb48dd40b07aa984f588f6f05c3404f580f5096f750172ff3f16a4797f918693a698b82937236f1d57)
(br 185
(k 7 11 0x3ea4e0fc7d674050b1d076521dafdcdd40b758eb730fc2efc01f9497f8391cc90e050b0f0170e758487eef75afc9149b0747ebee048f9e68fad2845a1014bd40504b7d83ebde0781e122a81ea137fd60320e9ba503a091f377cd53)
(br 193
(k 7 11 0x24cf35a503a469fce8350f50d4747e0b88c26949d164122f710fa6cf35a51f31f50121dbb50811e2aa8ebcf1184d2b980fc151e3eb3a046120ec78f98149c050aa351d1f91f9f8a0293867aaba88d71e98b88c2694a4419a8fc1bcffc1ffb787d474d45b0de1f5350f55502ede1f53f9901ea6b6e1f81eadeeb0953)
(k 7 12 0x5c783c67876741605a9c982775274e63a2c87f3b27a52740e6907fbf0f5275319e0e104338a0eb3c8d3a53353499a050839f1e4e52de02c77539309d0b105567753936300ee6c5c4e09c7427cf9d9f5290da7605536f7b))))
(br 117
(k 7 10 0x760ffca4ddd437530244e9b81e22b6bd309cee94590dc1ffe9d2b586ba5637b0320fffac3ff1f529750dd4c10e5f7d607a8ffdbcfcc870cdc84e1575cdc1917ac29dd29c837572161c2e1d8c8cf7587c848238f2b8353721e15545ea170ec4e43c2829553709a503b55190b85e620c85550f563095391)
(k 7 11 0x33d2cca0c5901b8bed4821ea3e68b9a6285c23650828dc50ce0e46da3385607270829e68d0a6ce450785838f06e8a4d9d80f5232160d4c790fb9d6ce1bf14bcdd41da08b8835908337075dc838febbf33d14764e1207fe6e460bcc24deea118bc49c1da082f13b271757))))))
(br 89
(br 133
(br 127
(k 7 10 0x4c84d3684d1f5c51dcd04d359903ea0e167e07a85c0fa9ae286a136f676a50d4dd9665543c8b8419a88c7714b91a858136f22e1ebca431e0294307aa383c5c3b83de42194b78aa3ccc9a8e877931343c0de4c744d0f350b51)
(br 162
(k 7 12 0x359910c1f52883ea9608de5546b3209a6a3ea2185d2f14743562ac8cf2912c7d48447f283b790f3cecf510accf79551713af2510720d8fbadaaeca38289a87e513f323ca373ca0fa936351ff4b09b1ff4b1b2354b1f54d0b)
(br 117
(k 6 13 0x15d6c0b3523c340d41836775b1cc686790cb76ed955069448855f3cdef396dfd416435733ccfbd33d6d44354185fb377b01f63e63972c2815b6be8ff6397f798f29)
(k 8 12 0x3d9da3c12c74eceee601ae98f9a2a35644b0f9846adca20e96860b6a326558dd1aa14b733541e48e641b519f5072968f1f5046b74b2b9540ff2aa8a1948ece855a2a356423c1a9ec0f32ae526e1ec0e9a4681e4c8f08c07995729ab1d5f12c074792d143707da3cd22bc481040e1eff756039b9a9488f2909223b7629a8691212c2b355fe3ca5e5d417feac6e8f29007ab01cdcee8f7917207ab3b90a32839b9ac9806b66e452f2354b1d0b))))
(br 117
(k 7 9 0xd0371a1a8ae091ba53905e61a5214cbfc420486837a50254d8c2997885212721482ea614f64aebe21494c24ee44429c8397b5501e6e1cb94391907c2a88853b06e8533c37437b290d9cab811d08686d7fb631823ea2f30bfc3d43c7617d0a6a17e4dcbe521b390933)
(br 109
(k 7 12 0x58cd37e8a40b848fad28a21603daa7f507a84a999815dccdc03c7c288f09abee0bef1e46abfe3eae71ba54b05c8fc5046125e6025944d918460eda5281d5c3a84cf88a675c5370533504b2a0c0d57096191b91b1e3ea49c585023752997865eba6c0e6eda14c466a096541b38ea539391)
(k 8 13 0x62a643707886e0e33c78a72620c743f0403a3d260d3f0a6f20a6f2a22335053795114c375197453855106ea2466abfe0e85f073324d4cfc3c2c5f244be1a06d221a9e628b040b87e46121a526083a2e2cce97e4e0407466730b0551bc106c2c42859f9d287816274ccba5e0bc0e0d9d0cc478ba5ef21a170a0463fd787c84857b695f040d43e41b5e1d9184d285f717b97e4e40e9c848121b3a02f798505ef2921a166e521220694cee0956149b86e46c781fcdcbca437b9790d0b934b))))
(br 107
(br 133
(br 185
(k 7 11 0x79b07d83507028321d4b5d0070f39414a404b180a1ea600ec60f7fb17e320a3b5604a441d0719c1e07a880787c839f81e12a6ee03fedf65d86a3fe1f542464e961f50f0149626d0e1ff0fa9a8bb9b4bef097777ac607e1f22e00a2ef209753281f48c24327e3122ec3eb0e08c6aff6961bcfbc9f2bf050feba5)
(br 153
(k 8 12 0x172fa2f50b9875176c63a0f2da9d2bdd86c8c7807b98656c8a368640706ce8e813de878da573667434a6ac04612353cba8ae11f78e8c81e0bd2434a57434b183c7b0d0fe5e1e58f3c77b18637308c676477b18f98edd8195b1ad08ea2888c3c2f6c93b0a0bcdaf2921a526e0ea243ac8ceb791a879b21a7e61f9b21a5187dc84da869c8d14852ff1f7a1e46aea89ebcfa5)
(br 145
(k 7 9 0x3f72f01c6574076d1ec7bb9032f62bc4c68931907a981d510741aae0529ab0d2896d4383a0f03d94141a8e9d40f0d474ed174da6aea5ea21e6e55cdc670a73ce5b903ccf07ba98a3a6a19eda37291223a0fb9798f)
(k 7 11 0x3752835654e93a6e779323d421eddeeea601bb2123a9a805478ff88fbb3b81dfec1ff7b01c43df734bca023ca43e5d57c73c420ae3c23c8cac0bc8cdc238f290908cd43452a8a3c529fc8f6d2b090cf75bb23cca9d36a99734a6ac62883494b6c795c756299cd5120461a2188f3dd411ba8a223a56509eb91))))
(br 117
(k 7 11 0x52859b906ed65ede294a59d295aded8c47c98126e2c8bd43209859106eea0f04617d9d582f81c7f6ac537a1445d1b9a97dba8ae1ad6921ec892ff850d83f879654412be6d0241abdac80517fc1dfec42aff94879b80f049b8120f33c3f2276cd125fe330a17f8347b635fbf33)
(br 109
(k 7 14 0x2bb781b1e22689baa1e03d5ca2661b80cc2a69b4caa219db63c4557911bc07938de02ebe37a1af795cbc413bc8d43cbeee41b6f5cc6d7fb3dbbcbc52d38cc3335966aef611392ba33226446707d46c4f4bdf9e13866731de374a19e9d1ef2897f14aceda1cc3c8513978ab8fc82272465740cc286c6f27a54d4b)
(br 145
(k 8 12 0x4781cfc31a6d342686e52d61f21b8322972a58fc82837052dcfc0dc14bc29cf5bb58377306f761bbd8ae9d350bc2fbb0dee5e64c47866143517b393a2ba74d49d79270ae6a17bc9b94a5868354f30dc1ea47bf9941493258233512dfcae0a3f20cc648f4386e1b4fe5cd2e4c43ae4d4b95712dfc1ba9b582f58478dee47f45e2bc480e368dd44871baba3de41b97a8da119b8390e378501574d4330466a892e5e4dc8908cd4330bf25e5752fbc2ffa885ed5bfd839570e4b17cab19054d0f)
(k 8 12 0x2682849c2d5817a9fc7cc0a526ee61930b56268a417b389cc985ef5d08c0d7bc8dd4dc2909d0a13a147cc3f91a146fbccc6435015346e1acd4038ae6a7e65ff0a394cc513f3028d8329907dc1402a69193d28d91b8fe8690b8298c7dc9d27364af0a15cd99d1fd046855735364bd0293dc93a15c9c8db236674090cabc29f98fc846b646c5727364af0b7e0fe8466a6c93b0af3261b84fc68d6c86e2bc7c294e789d1fd08c0723ca614d6dc4e9b64c39ce9ac144e8286e46d91fcd99d85292f0d)))))
(br 95
(br 117
(br 169
(k 7 12 0xed7e034421201f0a5e373501a122f9a81fe1b8380503eb97a7d86e5f3f70410f04978de157c5fec590ac8523056aa5f9183ab807866ec730aa23f20ef5c7ee13aae09d703c45e049575c091543c1d3ecdc11ab8b3435510c76124e35d36299441efc72be1440f1669b8780a763985291b410849b81a2ff418559d15b78be6ab2024dc1b947565febf7e0bfcbdc6f0fa8ae092ff29397b)
(br 145
(k 7 10 0xb9498a175b02e5b2160e2c76be222c5c8b0dd0a1f205eb66ea64eaa3a8848b17513ac2062c81373ff1d949561cb3c8b09cfc6e72c394d75637291fd5b0232ff03f252877a7506c4ab82f345ba81e1bafdb8370dc1c8c5f9d2e91b0aae1d4a6464580f3753552735)
(br 177
(k 7 11 0x1394f08cf291597a0d89570fd4ebbd05dbd442062cac17fb783e4a55414cdc7632165d45513d2e78213714a4317026a084bcd1645c68423915f1e393b0073ea3c8fac8f2b10c5d281f2bf03e45fe7207ca3cec070ed04728f8b2909)
(br 129
(k 6 10 0x84720d41a41c789bd0822d6e4eae340ae1abe06c5d580bfc8d5db221bd0ffc34dca4090291e721a8143539370b2de355f0d42f6e439cf512f5a62e120d3294309558ba5)
(k 7 13 0xab1645527a50124e853b07febf2cd5f81ffcddd54b9ef605287acfebfdafcd7c42bee695ed565291e7653ca11e2e5f2b01256049ad7f85e21387af58a4a5297ac6b214eca794592ad4b1655807ab0d457a74ad6f60ade0247e43ff0ae6e28d2aff824a45514aaa4e288b95c0d08c1aa8dcd284f580b9ff948097b0270fb5504948fa8be8d2987fe5221c33721390e19853ba5eb0539)))))
(br 133
(br 127
(k 7 12 0x3aeb20c37550f05dc23502fda9d3f0e522e5295ec2d9b8eca41d8c97fad55bc07c180f63550375f07b19adb875b38c62ede0bfd617cdca5bd5403d5d61b94c7d87e5bcd6647598cd484047d6cede0741a5efac3b298fb6f1751)
(br 162
(k 7 11 0xa47421c08438155164a2556f16a238135990231f8d475bc9c245324e6a42155346f758eb35557501a1363ed8cac0d29122866306f58b803e555341ce50a4297d47c88c6eb1a9225fe75a1a6dd9d64d39231bc69f5aa8deeb232709)
(k 7 11 0x3a6a421dc0d2b1a8ffe1187c94b78ee1553eca4cf154468777d6121447709730a2478495807c8ec794c88b8092aba821914506f7506849480f49488d2ed11b78e93811e57222b944a5bc740a5be66067415a2a3407c8e846d70e849481cd097b811ab945bc11b78483908c6a0f3302526e01d348a04c68276f0231a83ccc084d230929ab5f)))
(k 8 11 0x6b47939f84e4c8ab3f276b0fc8281bdb9f883275bc78682aa1407e4bee0caa0e6b6e419540a11955071e4e1e07674370b26ebe1b8591a9bd285937166957c7e414218eab2be5280e5456d0cb2bf321e05c0514ce8486c081f703e59d4481350ec07af587d4bcc2428948246a012330a0490a6a46661368237350bcc4da28ec8c2646942299c0f33999aa9846834895c11c781c67079980ec7e799e44d44503ea76521d81d8fa9fae2a0c3b2391092721)))
(br 133
(br 111
(k 7 12 0x4bef12c0f4d077ca0ba68faafbd28761bd44435512d024637b9496729d9345e9403e5d5e40d1703e4749ca41761f24b1d1fc9a2695d29d60f906948b8236c868ae2cf0f58ba136ec524608ceb79bb14ab87cbac886eab1ca368f1bd091eab8d01d918f136ac579c80f9af9137290de379d61fa672e503ea1e9b4abe052deeb390ac53ca1b4ac2ff3794bae440eb180f917eb4d53)
(k 7 11 0x4d7927085c500adf334ab22f8c633ca5bc5c26d293a52052df3a148bc881ac8935e4176f5301b03e41ca6ac01d3a52de6e0d604396fa55f9912c134d6458c166742f220ba9b7e285314c3dde4790f24452afa4604294b12d343e423ca5fc03e664a55c5319faa6ab3c3e42fd3299d6f271d))
(k 8 11 0x4e89c13c88059d15c0a0e95c8c9ca424418f20dd5426aaae8288c24a49909c4d7797fd0c272909a50f0be270d023ab61823354183db8eb1ff2ad35064e1e15e744e1ad4c141060f6ea61f829214ab2be0b24f4a139483352acaf8271d931f912213cc0f56be3a07504590749e9426d284da51d5f050f905202afbc8055f13ac84f82364a414ce9b8911491938486834ccaf85ec1948ab03e44605a55f1d270f81)))))))
(br 170
(br 125
(br 185
(br 127
(br 112
(k 8 12 0x3b9fb96e0e1ff8417a95da9fcaa408c5dfcc35b708cd2358b8d7963597ecd6866c079181ed254933422e03c8cd21f8bbc807ada9e45c9b0241e171fd1d5e48f2caf0f8aa5ca2a48c24ac1e40da5ddf417e5f5424655194293f15877422e3f98651f8b84619bc87be86f752a83cfdc232a85c1f42bfe1943fd0f2307d4790f2d5c2ded20446f0f51f3281ea3d97f9f8b97a8613f078d6de14842bee97ca5e07cca0f231bcf2d21ed94a90cf74fc5c655519)
(k 8 10 0x113520ff4bf4321ad8794bc995b8aa1210846161184c488921079690f0b1124625aa84978180fab4382104ba9ca8262812aa0788cab6e0e5e025d58a55198504f172107e2e0f0b0840f0b352dc4f0bc4845c1e3e0c2c62e0f085ceea73aa84c585eb301ea9ee632ceedfb8a13f7c463b8180f56f318cc9b3ba78b8486b6f0d62287ab7d78cc2c07a97881a87ab78cc24aa178f21fd070963fb3677179911))
(br 162
(k 7 11 0x9df4155334316270ab2f5118907907e3ff3abc9193bee583855448385d8bc5807f686d4f22e1cc7c403e647f6848c9df40713916277901c0ce633c62862c19e644e4609c7dc2f52317e3043926b021232f541899b)
(br 92
(k 7 11 0x2900c22425e16485040fc821206085ac212f670262d840329bcb6b084965ece1112e2c01d766a7719850b2841fb853cadf2052df3ca3f7670ecb3290d7ca0961a12f1dace0ac24ce462ccbcef8a14bcbe86f7906a6637909f88f2552b1927)
(k 8 12 0x1f5019d81f80f34bd8442dd87d42c0b078ca02c8c3cd41d8181f5019db282c2ce6aec293b3f090cd2937485a919a71127330422798d9c69032f132224481497e97fcecbc0d040b859679902e8903212f612142a6ad37128212cbd5ca728d64ba16719c67072246367231ca06671773046ce0974e071208b48c8465b9a86b23890f6d6a967412f0b05eaa19b07fae6320c958398643c8cd207865e56e3283f9e07a8d30f51f32b786ff111a7b4088fe918d2f2062e358b3522cb0852760a47c110b4b672f27c9))))
(br 169
(br 182
(k 7 12 0x171205b49541197914293b1701f76449ca1e161381e049fdd82cfdcbb05a285e77de37a914118791445115f70e41ee21f78a43488cfdc8a165ee0482f6e37a9142c2ff91463e57b05cd21fb918231a75df45e1e65217fcfdc7245efcfbb2bc2f7b0bfe325222f79db282372b283dc3283c7f56c2905d7dc442322858aa2713c062e473b57)
(k 8 12 0x1d94a38beeb36283fe8e0901ee960ff878586d1799531101eeef4b076320aceca51c2f71d8420b03b239b09dd15466a5be8141c08e242c654c1ca5ee169614beb081a142f0ee65869cf771f319450d214daeb87f292f0aeaa230ec0f987bc9ae22d232560e50c0b1f85e235e771539605d2cca7f2f2905c4677032860f15376525fdefa064acee16e135204844ed7e4149d99a3b392f9b27))
(br 193
(br 127
(k 7 12 0x39f598c1cc445d3c1cc5e222e03d5bc0ff8b88cc8763f22c2f115f70905c0f03d45c7c1f05c7fc0bc5d7dc3d5bc9dfc6907c2f164c85e2e22da0b84eb70f0ea4fcf1f89e890f50916c05fe4613ce76279f83205e2b034fcdbc9c5c121ea3e0ac1be67ad9e7e62f0fb0288b58278891c5d8a42db8e16933c2b17f09180f58b5503fe1fd2ff0760fb7b0f5172765)
(k 8 13 0x11815b2711c39a2938e6a1610d184508678c561ccecbc9f2416544674584b081d949b8293b07dc283b2911470197957052737f025ac3ebcabf582bc65e55c11bb79ced1fb656f114e6398edfcd63cabc093ba873091845e3322a5ed36822b83fe2e4dcc9049b142239afbb365f60a73133364d949025ff7305c550b8fa39db58882e516284733161d8764709077138a1cd5d45326e0edc6aa1d8c8549195be811abb778c2b3b9b27a5))
(br 153
(k 8 11 0x1ee6e94a60249c05c46648b0922d4c1f0ab16124f36520fca43f1f52852a50b07fa6488d523da9cd85b087b936108fcc2c991363fe2ea60fcc22718466e940586f0f5993f3025335ea6d60b9a40182e6e940b5b899110596e090581f78420933c2dfc04e781299110221ea16d6a7160fc7c05c587cc3c1f311012f64d948161104487bc0c17debc05bdcd8c87652ae0075e320dd21ef14e78523bb8c2c0f5533f39b6b2745)
(br 181
(k 7 12 0x4e8a7614d15af9c0484e8ad64218724730ec166541194dc670ac7d48ed74a5f8a6456f32fc3745730e6292f0248aae08a7e62f2ff650fb045292726e941149d954cec53056124497ad281f9c3a6e9515adbdec376942c17839043ece61f80b216f2906497c3b08d77d438e315eecdd2b5f28c21ac9d1445358fca4229486e41731d83bcb26f8c272b6ba581)
(br 157
(k 7 12 0x19a64b584d9aa245ed682f605b942f33c5ed633dae6dedbc728ff3417ff3dcb36d69e8102f370dcc929b5cd8ae4da25c60de2ea65ed682f609eaf8b8722c38f3e94a6d73635adc09ea6f6d65e83ca1f61adec72c59486b439166b9be5104d7021af8d0e458c9c66ef74a00fb0c97b1bd8d600b03ef63084214f6b2fe5c973)
(k 7 11 0x1969432d294dbdcc39a99374a1f6298427b085adcc1ec7e6e60873e6e953d1415c3e6359973dcc8a3982f75210fb012a6271fe83e1cc8a4ecaf676de0b8d79e2987d84d8ba7f9da786b7309ba515ce6032711458129)))))))
(br 185
(br 101
(br 127
(k 7 10 0x3d4241541c3c2e22cc80f050b0ff40a4e923d8120f030379fee69f93b084c8e81d0722db83cd44c8e83c0e9ec9c5a95cc8b9f85e2b22add541f8b8f603fa0e5fe0be4bfc3ea4e319a8e918071d55098b)
(br 162
(k 7 10 0x1b04e575631457161ac14564efa1ec655662a66851207cdfc33960e0bf050719a0a3ba18b44cd88b0710225f782e124e336862df4391e41c642652c42116b2083b05eaf2d7020b817070c82e5eaf2964e0bd40e2e5501f707171fd8b9be3)
(br 134
(k 6 9 0xbc2b8b82c0e8293a48361a40cbc1082cbe440c9587fa17a8e81f3221de922103192f274b38c0505ea4e0b90e684bbb065af3c3a90e387ee051eca701b191217214b0b2f61)
(br 99
(k 8 12 0x198bc50071917919085e4d9f433161de2c871b176965f223b72c5601d54125e822e1767e92084bc34818ca58230343846120c62317348ca58162c2c01849423380c5f71f97f849184401e87b463030640f93183852720cbbc283236960bc1d36244bf4912b85e965ea19bb0ef568745007ed4ba18b9d001eece756148537e765fe08c240acd1f58b08c2e0bab81524a1142466a03d48c24ae21734767f021c776a12845e3023dae423a1086ec0c6403d5a84cd2857e66c286a417495f72f294b27)
(k 7 11 0x4e1dead0f3a1250a3230f38cd4897e8611fb197b02419c505e23ee03172102b1f142c3839853f8c83e204a049107d97ebf978cb024bdf410f1e699a35a58ccd9487b2ec4e1ef3e74170a328a19c6a694b3149c45824bd040186b0b9e119d0d73608c2cd4c705821cd092f61a175)))))
(br 107
(br 133
(br 99
(k 7 13 0x16605eed8c3183f14317f81dd8964e4601c5fbbc1cf632fee0bc8c0c87c9fbf80723348183203d2b7986309730fa0e2b81ee963215d0e379a58cbf8c68708c24ae318fa4603865a52c0eede4124fdc2f911774b425fa179a41f599628142f5094450d3b48f21f599032f501cde60381a280754a88d2c57f71440769031935)
(k 7 12 0x9b158ce17e309be3672ec5cffc510447ec514f18a6a423ea1dd9c03d47d6cce62e6283cd40655c2f01cde607ee3deec652c5d8bc3bf815e4118147ec25d418de5d49e27888236e13d2c7e27888b8348852de405350f0220faf0953))
(k 8 12 0x1ca5f0f920c8a26389cffe94bb1459c4eea1a4a20627530bf243c29b08326314808e4aec648508bf9f982fc929b083f36b050f4b0debba4f10a0e9b03a5ea4e0a12c74661caa6d62ec752ca40c5da5866a25f92dfc144d4745da5e48a24b53031cc143d2410af22283c7de24b533cc9a81fba857fc17b59926bcac20a114ffc3ff1710b0e3c8678c5792ae116441d0fa90adf7649510f685bb5085e1437646323a178174497b082f792143712339226c9c9b6b0dd28448380f4483866ee140f27534b21))
(br 89
(k 7 12 0xa614d0a0243abee5e0254dad2c1d812903ec220790f51f716445d44b12c0c23922e26dac820ca6c6e94090770a96a642052799d1d035990326b8a3a5909b177901eea4d8fa9a90d28cd0d53fc794bc504b790cd1f52f5229a8ecc99e629a90a9c59924145821a564b99920bf248421536b61)
(br 95
(k 7 9 0xc4e13a9866120e814270309c3d240240c5c198350729039d006234b022b94aa203c7dc67991d544cf07e59c1e466a26cc2461de44c2ea03b332f923270921294b7530434a10ba8aa991090e0787b99e0f07b753145320648caa4e3a6a0464e3a2a89c1909df48c3ee58ac5e9410922730f5eb0e686358175098b)
(k 7 12 0x2987402d284283db873bc8b8f2690b8f2aa3a4ea60236e0d4f20e4ea6920cc240d6dc0c792753610f00a124283f32ff07c8181e2fcbfc1f2064e3b02056319ff87d45c14f587d51fa247aded5e488a605d41367d79af3d966c62ea61214f14c5272449101e9664244bcbd429811244daa85f75dbd81a58c93bc94a2be940c0f92915ebb0f99103ea634f904b63bb0f953091d8b)))))
(br 107
(br 209
(br 133
(k 7 10 0x2ea73602e1251a57314a960dca4399bba8823a923607524a5630510a5fe33cd4ae7f7501279372ed2c743f9ba1e940e85e7454bc825fd4e440d5d4d23f62b868691d298bb85298697f83f6030756e1a01c74d27501b523f9e9614d2cb70e9a8cf4b1f4f45)
(br 153
(k 6 10 0x17a91f1aa4a6c2274a42127014879bbc0cbe6ccc892743307eee14647f37069c919818a73a2fbbf97c884200c849c449087e151442924c21a1f93b421791a14923e1790f6aa1211b)
(k 8 12 0x6f4a0de942c916d48203f2ce6aca28bf845375721912145e17a882eae0d512b2c706c827ee0ddfa3998822dd04a11b5f850abe7b5cd81f664c49dc672756f12821b872dc795c86a79cf750aef2b9084572328e7d29b82a58c43920ba9c380f86b258c599d5e4ce1f8bb7828ea4893d4c66125ec20de66b0d412fcd6e62387d882663583a23ada897e89570f21f3940ca4fc6c0d7923c86f2d58671d370549)))
(br 197
(br 153
(k 7 12 0x8b532f79b1fe81f9ce9fcbe44a13f8bdc7e603e7e6d7368a068450bd48ad67e60447cbdc7ec3bc7dfc413baa0deb1f2f71d050561e5d816145dbf9b40d9d0bf9b3e97b97f760b8ef2fd5f918230b87993ddefa27a74ac7f915f7032f33)
(k 8 11 0x10e7fa0be1c84438143c8705f0e43cade3243c6b37af2a7b08e5038453503ea6bcb0e08a6a1fea29f1606aca6d2b8cf0f9bf0dc36038ae361f28a423f8438beee142f7f1d03edd838680ff5d83f5d7c5c88411446c3c0506efd8e8e1f6fc1707b7a836a20521330826626cff46c033fc8912448b86a89cf1f46ef20de44191b6f55703abfebf1764e97c2c88d65702f5f735819f9fec381b3303f2f9119b78374583a5f227319eea458e8d9aa88031adbc1b5e1bf1d163a330549))
(br 203
(k 7 11 0x514f02887028f987717c382feb05e5610e70e64df80f530549294c929b082f610bc6417d08b342d08cba85e018acef2f19c91523208aa443374a3607719211f31f983b8c9f983b8c9f98fa2c50a6cee3243de8a0347297e4b080fef1bc1fd61121ea5ee2103532ac2247c7ec03c390ee86a8fd936870f51f3f3a5054b)
(k 8 13 0x19214d929fcac210f929e21e951c0ba985c81bc80a3e3b17222880a8e6648866a222e4405cfc1b0fef33070ff61c0a9203a85bf0450a1db705cf28524474bc34050f0ae1a0f0762c7e472b0a792229b083b7e051ca364882998194a3093c051d7f245b4a152942a5a99d1f0ea1d1fb07492063248b53614f079270dd28360de7837722f190f1920223f60b4a5ee29444ff4678f9a2c91631d1fef4b))))
(br 101
(br 197
(br 153
(k 8 12 0x7f1d8b1785e85751141b91844e476003d72f71f9b58c51f13705014760c5ef350248cecdc629dc5cdd282f7056105e0e40f70d1d85910e51401ad7027ec10bc720d1d059d0223b3acd98a814507f8a0f71d0bc02978762f9b1703a0a3b6902f71d050bd367646088fc02a7c8fc17cb3cf21f21ee3bde0615b3c220ff66cec0897ba0414249fc40a3f39b456b065364d9364dbebcf187d069d433de47e4748f2c3b014773656ae0be448a204fccd07b85ea14f91d059d27)
(br 129
(k 7 12 0x4386c43d2b982386b234e939ae6a1c23b288e3147f49dac698bf16741434c5c9d5c440e3d3a5056b3f0458fe948c33f38342f23170909b039189b2335a5991160297f9180a0d0e47e46133a028090f30300a7efe1fce82e07e6d437792357271d)
(br 145
(k 6 9 0x6d2211dfc3b9d06c9d45577b07d572747d173f3fd1fe4417b9ba28387fc12991c22c28ec7fb3b0e11704f62384e9d1fb0a63f7825ee0fc9cce0ae6e4e8a171d05)
(k 8 15 0x96f6b3b1f99ec3b0447d4bdce40fb1fe809028e8fa829cc8244e3f33b1099e43b981193ab9d8d23f93828e83f3fd1cc74e4028e80bab82475cc1ad2812a60bc8c23653f85ea1938d155c9cededbc6d19caa351541f919ae2ade74ae9f1605ef823f61ec8c6097b828fa86b0fb10e7fa7203ece4053f00a5eb8e8b7b6f1ac727b0873c2988c3f0407dbd9fa7b080abf0a70e05390299fdd83ecff4352155c17c2ce9b42b17bf8ec58da0459e1f22f1570242335652191))))
(br 203
(br 153
(k 7 12 0x8a17e4810aea3236204341684b70c83e64902eea2ce80a05f4236057505e360bdcbc172584391c73617fc1387d4fcf745e336727621c7cc38fbf766d1435c85523215cd8d81f17d439c742374060e1593d582fc8bd4bc4ec2b3bc171384eae1ff01b798991fd3f3e3dd9b05a5)
(k 8 11 0x10e561f371d28b73fd5302209cffcf6873ba581039a2df8388a4729c3820a28188ae667a381f645537b4914ca5471f98270f52108ade52a3bd817b95ae6940acfcc171f98111f52f73ba5473911ce60b85ee1e4c845073f303cbdcdd4d240bdd50409c45cd146ecd8e6992acdd9b79e30e6779609c7c47da90992f7239d823bb36574b020a0c9191b03ee1c0be84fcc147cc192a12f052f70a736873fd3900b0e6780a533f39b14d6e2947eca56fcf891cc6ed287e74337c67701402d0ba8216327817876fc901f62e19532f7b61))
(k 8 14 0x73810459d871141cc139bda4829aecbdec1795dcc3fbb0bc6ccba905fde1f103b16f6214646e4e979f99a83819073baa4ef2fcd2a50a14d1fbc4552cec3c882f73911ca623b185494e6f34e6def62a69417d4e487b3f60a9c8b08477b02e457b6f1ec3b2217ba4891450823773a5810505bc586c5e2e3a06e6a1b99a514abb3f611159e529f8231b0281a0608c8b630645f0b77223b3a0030f9069fee79920d01a7fb767e017a52f548ab83fda5ef1100b3a22846320f9816940c3b8bfbc2f9d911d274b)))
(br 95
(br 197
(br 129
(k 6 10 0x2ad285c740895809110e9a97d809731544621a88e8fc8993707fa849d4cc3b8c2742f1641d72bd31ac1ad2b9e780375c062e5ee6b012eae601a133a171d2f)
(k 8 13 0x9c3c33278499e1700cb71fb04e511d6f45490e6de0cf352ff33dbd549c115bf3c2f32b709e6a19f326a34c5d5c6707fda62ea2de3a011b7d2835ecbfc0b84e46de3a13161139eae30a88893091922ea05e66464e1204e126711244743348a64a224936413323cf35211224299a18051f50bca22e4885e66122208b0706b16f777220e41c4142dd99e78288b825bc9202fcede0a2082fe505333b47))
(k 7 11 0x6619cd53c1387a980a923a87203fea22f223a03fed37b6f05e6402ef67e028eb79380f35b7538b294c2185d5640ec586661031718714a501474615b294c26b330229813d2b987a8668629882679e01ca7220500acd59331147))
(k 6 10 0x182521158e529210a2f1d6394a5816e8a4b299d1d29c5851593241e11db8a2b201d366e1b57c16105e178ff88b792daa8b820b0d298e41335747))))))
(br 164
(br 125
(br 169
(br 112
(br 91
(k 7 12 0x1fb9040e6a2a97d479070aabd418507919708fc8ec8f2c11597143722bf81cbc450398a32ee0bca70f5a9183bd38ff807a7b5003e101e6df34e5e462e53869a702fe1030ff91e1876fe2283d36f42b97d8ca7ee03a697ad2aa27c80e3b8ce18852fd0a5be47f2197f014c30f0c81d340757792b)
(k 7 11 0xbb031f812076b642064fc245cb36615c241fa695d6554d20fd5446298570ab60fc030b233500b537f0fe160a03be8072f4d214691f302f7030b532b790f114232a9d8193b22978acee07dc5c2287caa8452b179184870879181203d343b4143553565))
(br 107
(k 7 11 0xec51148c4d190192b790644b2b2291818ee191145eebb0302e0f530c88c981762b29a41e5e88e240ba269417012c7121a8781707a26ed148c0c26e480e46c5114103d1210432fe4983b49b80965024444ca08323f74d0f85)
(k 7 12 0x892a9324610825123ee03c8a3fbb0acec0cc50aa873201c8caa06220ae1e2899b07e6509bb01f84dd8fb8445c04d233f09bb03012aa6e02554572385a509e038900712121162445b70bb2842d187e476e1e34b14030b848433b8bcc88a986e00f461e07966143ec0b8253cb2012dfa9329653b0aab2159045b93171147)))
(br 185
(br 127
(k 8 12 0x17c120e462641c0b691a41e4ef218bc6d252cd817230d2998b79070f10c5e3692966c18c5ff77165f07892ec3e20f24e412fd2f83958890b024de2f11f0885f1f987a8841fdecec172fdf914bfd942f9d98b16454f24c12b71387f18e8e4c2c3c3eccd2089935348bfc44690787d62c1f85e790fa90441e66b7df817653b27051721f349a2c1c7f0fdc0f7fc30ca1107df8387d87f274580f79629781f37f194577)
(k 7 13 0x275f16e0b5f00b6913afa282f4122c821624c1c03c1f8df57c00797e83bebcf180717a87d9780a564e537a26406824284523410b0853507db80e31912460f0fb0901c0f2ec0ec61f616be3c8bc0ecbc0e1f6052b27c904fc608f8e6c265137644b9c597c1c8d2342a847127efc7364c89d0a154bfcc61f98781e63bf5f07c1e0faa89f13160e1f604ee60bbf05a5))
(br 181
(k 7 11 0x453f31149dcc0f228584e761cc5c7f0b009650bc90b2657307d9127f3285d28320fe1ea4e8a114a48e530fb065292703efe13b2a99d8198515cdc3f270ca4e8a16def61166365730b2066f14a06c61616c3ea16c9017734a9f20fcc4e1f60889c2dd653ca0bc52820b2ca223b14a3873452711c2cc28ef0f52709c57d31173a581)
(k 7 11 0x1cc9cbe4f4505f4507db785bafa28a61f69e04ebe8b025217c2fb2a987d8210fb05fc90fb63e50a465530beb62fe488b5f291954c3ec3fb993232e2a997d153c0fc7311272fa2c0c98c55314e9413b98c5c31a51224c445dfd4d140a46e93730b0297f451b5cc6e02d6e0726a62b8224a5b5ce2e9445052560bd281823a557277d4b))))
(br 185
(br 107
(br 133
(k 8 12 0x1e6643c0d83e0e47121e5321e1ae28fa80e770481b2317e762402908a24b24c1d3ca4271443c6c89c3d43f61289a512d16f43188a194f7911425a7bc8888b6e02803454b890143c9f92da43cb4a8878110f5095306409012bf74a3147d4923217a288a6281c66ec1973046bf601f21e2f20bc0f9bb07897f91d4834dcbca4af8d8890ce288907231fd724dd284cdedd846bda51a6e41de5f42f52be40d2230309c7ecbfc07634f96f319051d)
(k 8 12 0x3257288210e8c82b073b80f260c91129bc88c3c7721277d03a0e00f4a5ea0420e9ba56b1106417ea2694c9190785022bda50561f92530bd49d191d27054b014510f17c0e498d81407a085f8387af99811138293c429e55c8405638663fd3f258194de87d7305c1e820d5442327017b9ed03369b97911818c80d9f81834dcbc87af8e83e0312c85510f06b4d8d4441d0c93b780c4108c9c3c154c0387d80b83b180e1e0a2241c1d054bc949))
(br 101
(k 7 11 0x2594938533a13d04018492c1b8b9d00b723493e42362a09ccfd41d8294938e80782819054b27c901bbf730110f11b04e7e438a44415ac0c85fb3507850560a4e961f8409a88814c0829fb58551ac084f923097321c121f7174a02e0f052703ea1907829666cc183f52723098b53)
(k 8 12 0x4685b713a982927087031d09c3d4d24270280c03139485f3352ac8299d2740cbe08c0c0a079fa8a49c76040aa861fa8a48c07122aa24053f543acd294c6e97de94091faa1d4c3cbe83cbb0f92926c13a7c83824878948329d871b5f1d8b192a61a8249c1443d4d242fa961c032ee941f99d01f9bf335f298114d4a528a2a69f226c3c409070ec14a401ce60b4a28a9c3c5b2807a8a992c5f5e93a5f1d01c078788dd2c099241044064ba5299083a01ee3f1b1d5f0aac55903ec869421538b4f)))
(br 107
(br 169
(k 7 11 0x38194f6f59301f260a03cdca205470326e2b228069d0cc98069d054b05fb941435243fa283eca60294c6482420dc14691b046ae0941477b1bd7ec71ca2bdf8680cfc6383d5c844297d5c06c8c1b2fdeabdf87934ab8a31f51a86cd2a21ec74705ee02232bee3f69e1a4bfc4e851e64c5f7110d01f342dde08852b5f70f05776366eefc2f3e89d2f2b5f7034b29)
(br 153
(k 8 11 0x49a95acf61fd4ca414c99161194aae047c62b8b6d2911a563cb16e410e79967e74ad6e6fa4983fc9f1948275be5b58320cb0c8b7f01b2644c5cebd81a1091621bd1476e1ae613cd26b632108898b7b49a9b5bba294a52ab9fc079d2f43a138688b1797bbf83e0f8383a4e09c743674a400ee51a1f9a2b981707f5809078381a981f1fb2901c21dd02b270f068110f51f3f3a56b05)
(k 8 15 0x9d03e56b01ade066140d03637b18ede523dd2807048e9374ae50f68a07ccd60f23baa7f767bda2c9807a991e7283de87d8a2e52f4f2f60fabfd89d05e2f2af7a4783e4764c3e36529f161446b8f1ad260e520396d9209f9f161f07a99ec3ec498837215d3a6a1055c9d3f898d64bd801f25e2424fbd0d434231d570934fbd2dc3400f3c8cf23a7e523624d4d9200e5ee348cbc844ad8343ebca1727466359209c3406a6f61eef42f0d01e83923d9e40d1709303070f536b0bdc7ec70bdc3b166b290549)))
(br 101
(br 197
(k 8 12 0x1387d8841149c147408a4e760af606c070fb9d4f8b00e95c9c8f9e238c8d6572fd9a7e2e361f88e3f0ebc85c152408b5ffa5bb374a55ff6b1b0360d1729714358286d1ccd4788a11a0d3ad60a4e2209c2dce89dac14fc06c8c6b3203dc6c5c07b8dce8451702297aa2d5c3dc8c07bad4f2473a4e3b0206b0da51cc9df42b82f7074d8227e6d74a1b88b3f3507436740bd5ac440ff7bd3b9a22b9d02d67e03dc0cae03e2465e2b9d1d27054b)
(k 7 13 0x22b7887a5477b13ab64500f0e09d3e50e0568e9f287d31101f58b13ee9fd2c082802adce80b83828f6368e05e0f3202b98e64f9221c3ec1f8b879070f05534906911451383987cddd16740f9be91435158fe2bb90561a4c9a89f4c018389cc99bdd05a54b14ade29c583590ee74a0b0200a4f9209dbf271953491924e9d0cb2705a54b0f7))
(k 8 16 0x2f80f1fed046ca424c935f1d2914d162c9222a580f5309399534b1443720aba39982fa7815cb1629416040654c152403f351ccccf33eec065333ccd0f31446124e0edbc09f343f2222895c571f95f04e1f604e9f20ecd0aa514fb6f55f0f093cd0fc889b2272745f36bf7e3366ce5025bf44e0a76668e0273b0e82b793629a2a7c58474111df41f97dbd4472fdf8eccc1d05491368a1457c2f9f9585e5fd385e7f3607e5bd504cc8b1acfc06ce80d6b471105812965)))))
(br 158
(br 168
(br 125
(k 7 11 0x11283072e6264a4612145b522505fc44a091a53731440f9b5908a221032657c995305a283805b4a25cc2f98516d446873c68a0599a0e28b2570fe8a7d890e63e46a6e27144103811359b99a5)
(br 107
(k 8 11 0x15e8a0bd153c922346c38f3c5e4293734b15f2201cd4510f239986a8927407354493a5ece0bc6d2652cd8c20d33790337914c6646c217bb9a943d2c3dcc55bae42be2e44236fd19e0e20a6f15243fc89f44b01d2449dd9b790f11d5464dce8097533e289b2326d24d42283a6c924dbf936faf396469248d24878866120864466017fe791c89fa48380e7d00ed33697120eaa292330ff3600f323079b734b2f29)
(br 197
(k 8 12 0x1163ac705f9d11aba3852abc087e452940e1e1781e4d870428a4a2c44c8b1451294d6660417a881f65b08f2c2389574720c6791ab833c1e27b4896151294d48427b093a2f812ec11878a0998751f10212962eef3c8e442594990a60ef2a511c5b03c63c914b1824212eb8a308919b7fd05f425ea0ea1e2124b2355c0d878a0e3dfc24c1848bcbaadf2c1b07e65fb221e2299783936078c6d29188a9b115367e6739d1f)
(k 7 10 0x2754a22b093a46d288ac2294d9612324e772d6c4b08c23751ce94a645614f2046630a4462b0a447f2c5f22a4d163041d1a47911982357305440fd283ea65e207f8266a51b0a78aa516493c10f839ab081f9d3083f4a534b4f0f7))))
(br 180
(br 162
(k 6 11 0x3932d923e62a6e40fc58f21a5090e785a58278db081f1de3e779429e69e1636961ee4081e20f8d851bb3347c17172252458518b1f11161e3369a1ae6c07d1c44820471212995f3931)
(k 8 12 0x560bf5e078c995948278fe3f16524d052208bd85fc3f97a681bf586d6a62205c3ea71664823090a69f32febe72621f6299220262d4c04c5afa689a08d15048e0ace57c69012be72a6627612dcc8e2e4a12b4b0b184c99122c9224e452c2c4b4884b7330d0896918d64a787b8048f88b912485e282e179195c206348c23090f109281d746e69031e28807dbd63644921e28f0b7f291b))
(br 184
(br 175
(k 8 11 0x4c58568f25b1d9203aa64c922746390d2ab8c2a54b08425353c52b0a049252a583fa5274477b49192c20bb6d934a96d601d4b929a2943f614d03abee3f9114a9d1d3153a23022755c7e92523e01ccc4983a49420ae85cc3f50d2a5892087248aa132584030f884396a73cfc2ba1a54b6b01fe4a7a2f946c8862e441e43c55c12660895b8bc0cfc1d24a48b2943c48b0922d1a449e484893c81d033f49071fc8d227241ca1a54b4d0b)
(k 8 13 0x7c53d43c43aadc3c6741d56e061e20e2f958236ed9a3f174a108ae098b00bd2878a082e0b84c58f9d9488b9d0298b097f0bb210f117ec4f90242c3c62e9534148c4211bf4c59c4b7f06211819495a984b18f19fd84cd9d031059820b032323a778c05cea481e471880b4c826f4997908edc0c0248d3c07bbc858c59d4c1c3053c070b6118534204ff3440ceab92ca41d9498c98b7290e52f490b00ba04a4161e289234eab80597b817763b29090896f53f918892305d13774a1a8171211c5314133))
(br 196
(k 8 12 0x1e7e60e4c85c454cc4310c51d3a1761e3b31096d217b83a980e4b9d03292b02ce52902c240b958bb1705847143b1948e018763f1f517bb1767ee16466282011bfda784a2c665205607a101612ff169a09ae78a0a69b427b1bcccc33042f619cc91bf84d532eccf15040a4cc990b9c89b16a619a080b14e653429b245ce57cacc43ec2917cc2410a4821ee9e184fc30a68492c7c394528292268cc243324a884d734b0b1b)
(k 7 10 0x24d162f82183454685f392b310c22382922a7b08f83c87b9cd2c2dfc0b2b1b1161ee24c7b83c50bd6743da4e772c0f8c5892be930f12918a832901e253260fbda085f1ae1197e85c58ed06ed8be170f193290214594b2916291f7b2b91)))))
(br 185
(k 8 12 0x96170e3e0852b0170b96963e32d2c85360410f19b2191a5013cda58f820bf8078a248c0cbd66c8404f22a51f4b08206594d9220932939085f7f01f1095f2b5298be9d8273b428271fea147c16921362e1593a084da784af81597a09fe80e4caf8b2830a0157c2f10825f139a8843c4108897e266e94c43eccd058169e490761233e2485138783b27096510aae16425283f7a54149807277d076a66110a1f63f701e5fa5645412f0224e0922486090b193133)
(k 8 12 0x15cd63c19f529b65a5136ae11a246a0bc8c2594eca43b059980fb05cec7c1781f6b1b3fd19a3c2d2415ccf04ca21d1e1adcd285802f77f2f6b43bd87d8fe1ee3c3de447d843f8ace405f05085858d95ec1fd850a5fca1f6024fc220bc8c8907d49142c2f499d80b0ba66950a4291246078611885530bdb82fef088d49c52a170c85ef0b0334a019ec527612ca2c83c8a0fb1374a222143c8a16295f4ed5c5e85c3b233a848ac210584403c48cec24bc1d91876120b897f3331)))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true), (156, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1040008110000000000000000000000000000000, 0x10840400000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true), (156, false), (116, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40008110100000000000000000000000000000, 0x1010840400000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true), (156, false), (116, false), (131, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x40008910000000000000000000000000000000, 0x1010840400100000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, false), (124, true), (156, false), (116, false), (131, false), (151, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0008110000000000000000000000000000000, 0x1010840c00100000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2.result

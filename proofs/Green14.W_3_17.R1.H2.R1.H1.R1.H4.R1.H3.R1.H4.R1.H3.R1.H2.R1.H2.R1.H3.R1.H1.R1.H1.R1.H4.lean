import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
The branching certificates have 121571 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 165 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4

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
def choices : Nat := 0x90382841f61982408281d8402825007ebc4181e7c8842cfe12c1836f30fbdc5eff0c37dec2b11be1f8ef13a345aed0d071f4f07a8cc4c22790a5ce2444ba050ee1a88054f4728ddc6451c3a964e675b18584918a1dd8e970281b2cd18291c2431a3687edd4e36c903a1cb551e326f0ed04ce3c0d8f42e643487c503b3447886530f520793f118b0416c1893eae27390aec75aa54ac4727a5134bf711f4e6d0349b880ad29af0ba612d19db87c5430d32d72511182bd67b58d85b262e8d0d34c3516c65382a89ab728af8aaa258b1180b84f32c846438a5cc0c958151029d2f1655eab5caa5266d2e1c94aca50b0968cc62a6d46bb2912cee7f41998ea6f3597d6663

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
theorem closed0 : ClosedState (140 - 6) 279 (0x44002100000000000000000000000000000000, 0x410002001414010000000000000000000000000000) :=
  (br 118
(br 184
(br 92
(br 158
(br 163
(k 8 13 0x15203f05670d00e711509734b57c388a996f63899c3432c86a4b47b4b3309432136951f0192849030f54e28c26203e0315250d4641e16d9c8721a92d0903d952f9285b3b46e42be6049a97c6403f36b6278dc84cc02cdafd480801df03459b34fc3d1a909fbbac3f5b8132c315b198541ba46fc0a1a0286a5f1501e52cc332fedfb2c4686888159c2f16ea580aa703c5ac0a879a3cb32f101090b)
(br 147
(br 173
(k 8 13 0x120e23e86ce19c2dc1a119d7f0e166b88afa379ad81f0fd97019b0b42d4b3384b790fef82c3b1ca67910f80f1fe815ff5080e258fc380ba8608592dec1f16d83e212ce2760fc3dbf681f6703f704e3368650a1c062d80e3ce0bac88653cc8adc7c42799ecc2a3e0246172d6ce3899c345a00e7159c3e082a0fd0565ef88133828a18133df8f616d0e0858030fd16848a11b8fb0f1e07c942de7d63e9d43e460ce32dee379e0c686ea10fd0121)
(k 7 9 0xe0902c04050140401098d06e037e0086e12168061dc40047c011f13703e16008788f1c1f03c7c44a1e47c48d7c0785824150103c1f0b0fec3e477e1185a320a80b881cb8712d0480400b88248c21927042d0088c1f1971150138a039c4710541d3cb4a1284bf1fe021e0075c2f11f10f3221f07e141f25cd05a010f3754b3b))
(br 155
(k 7 11 0x73943403a2861810d93044c20d25d1837021c9031dc98219111c4b080912658ec8c01b050246c2860084392414226a439243f34399692f248c4cbf28eb43087d61b02178997ba961689243a101fa3f3489aae87b490dd21a94387c10b)
(k 8 13 0x1068c159309d46150b1050c05cd819053707c151bb091831855c4b40543410326a2fc2c552361270dd9b6104abe96a9c50908682125262a0e08246008cc68308e3be232d21a081f5fc515184598550d058a96127608d7d2601e4cb424f14ec6a1909c8c240425b8d931909c8c04049a802008c81a090081938588801e457c0604d480e44d1824ecb41081861031d4ba3200c142a032f2614606e20557d261a4980a3b5f010ec0f15f1250e410879b9324b08719b5f0309c50f))))
(br 179
(br 101
(k 8 12 0x17e1e1a1a43c5a348ab050f0fc44359c064fe4c029f868b45420878468c8608877691de8ecc0cc981a360a0c2d23b93005770cc997c6c54044fd0049401050f7463db3a084bbf03c325a02a18353f8fc454679b8d4140584cc1f8bb8644e33836be33d2c1ec207815dcc41f88ee05ab671defc1f882e78540419df83f11f90fc43c3c40fca5849a09f88ce34670f630ce822a5a2097e150677e9220984952c4112667871e57c6cdf9fdb08786741a9c509)
(br 178
(k 7 10 0x491e024303a16248c89fa6610d3f5075c4b2faa7cc1b20ebd2822330672e1b13859dd741fd8086447028dc2c0109322370b1b0143302c883c3210c26a50484058e474491b024330142dec8682058740911279b)
(br 211
(k 8 13 0x930132632138884e0dc240236be598021e069b2a12d2189ea62093cb4ec17b10e6a0a3a3d8dc9c0918c2a059b0fd85f05011b0b12736028244984c68c9ae1887a84909024b449311142a03369607ecb402048689ea0fd9b9883f60106cc4142c1b8064c0117c05a124cbfb2138a1e0aa2a9b948870fdf2e6887659b0b6bf205b79f50dcaa048043f6bf2054f303cffc4d8064c948d840143405310b015261202acc1286598545f050177)
(br 79
(br 233
(k 6 9 0x4403b09c9660a8b41a0f261380f6139498084b2843d840f770903c51d9828f64e0f43c05011b0b0a9011d314078a86a3705016133)
(k 8 12 0x3e4c8728c9692230788807cb9b47c2d9b83f69236270b198020928c1a18a7e2a19b4b49124873b43f37261e24c3c5b9be4859a4f337028581e43aa8ed43db9b91b08270b04e126202c126e053503c17aa443733c39a8280bb887110259302492221387ec021636b65492ccc1d0372193248d89c049961c11c3929abb80bed2491c1e518243a873707f6248de1c3f1407a9b81eb163f901eb26333fb0138a314925616f1))
(br 68
(br 244
(k 7 11 0x410550a18353ac750c6616f60cdec09d6e3fc2a43b3010be410c82833a087a4c015143d8714270820a6a11415850c2f8dc5f0fd1d8d8da5b61138e50593010902302078860b0fe4e0493e53382825c529c0a861201794760f02cbe1993010d)
(br 233
(k 7 10 0x34b34306a0a07b040d110d4146407a08751c2c4083bca670d30454270a90ecc60a7b81a99a7bafcb94334f924c36ce0a0202893630e4c34267c5284b4270ee23db0c9a94ec28633b3dd627b98b422a7293dc1467b30109)
(k 7 10 0x6719c150c2c10415428653b04199a86c142dec6319ecc0fdb3d09683382c46040f02c5f927cc9c0b94110db38286823c384e9330cde29425a11d045f20864410c829a8461922c14aac28612498192711043526675accc1151cb260a16334426a2706eb6211b772849f27701794a20142c0c9ab38161943216101)))
(k 7 11 0xb198161e0a73f1e858688803cccb45439088667746238f782160e1466a0e51a4cce1a1dc750c108d823108c93f4d41d470b050cc1a0787f2fb72b042c1412bfa81f823b19dca0a2a020a81a9dbff8fe40ad38fc92843008c69cdc410d893016110c0b72809a828c2a9c506c304cf8a6201610f09))))))
(br 186
(br 163
(br 99
(k 7 10 0x1997c275c874270ea7987a2727c884f6d050b01134ba9386b720857cc7c2f8aea6db4648707c53d60c97c5b8713c7e6c46f596c0aa798055f8d4525ba889190342a0284858aa91508be243c89a9226782a79990d4922b50bec21f0eb2a66c89aa7885ac7cbabc99e17c3f9a1fa2f17125)
(k 7 13 0x1bf47b38af887e909983c2bbe028c4a9c5090cf520259c2a3899cf4098d190e439674997c3c341f17c94114fdf3c310f3178ba84f33095521f090680f9987ebd8be633696068150d3f0281fb3ae3c7fc1a8280a1fb67330de663bf0fc1435ec0fdafc3fe0d04ec81fb1ff1d6d6136605310b))
(br 162
(k 7 11 0x4f5068150284a281f330fd8a20d1d4311cea0b03e479b11c84641d0f074724a085b44f078f894930e89d548c041fb11c76231d1d4aa253931074399b0cd24692d4e49423908733632034120e22aa1cd69470fc5)
(k 7 12 0x941c6419254054bbf2e62444da0042eaa858f88b9b1557464097129e8b33391021a17e961a220647510a1ea40408f28692ccc7b18ae4223941c21c3e082859a8e83ff045d48c0081c12325f0582305df8550171115ff0027a00c68c50f307e8025e29627a8742e84045548c5f30b5d27)))
(br 193
(br 162
(k 6 8 0x4f501fb0509450cc138a014cc3f6068ea18a11fb02a1f20487e8090fdd5db0164b409982434b41fb08727af2919dc4f54b1d31)
(k 8 11 0x881f0f01e5a232e1021a091100a4f33773501444f29b72c0db0326390d1108c02e0a040f887ec152cd427a84b4e4cc01624468620434d5dc7410e24740910e0a3a0148709c5102676082a199d4802f041462c38326e1266129dcb90b0cc3a46226a5c96a4a07acdecb3049c4718750859da842db1a07c49c454b4e50404a081227a9e8122d23258889ea0dc34442c117727))
(br 207
(br 109
(k 7 9 0x3b2e0742c00b82863aee6a0e89ea7a0fd81a3a0e9ca59dc599b2be121d0f61012be27a834f407d84d95f090f04a1cd2b08b539006457d2c2497e940f1f1241ea5b0fcc86a4b30292858b36b0280400a783c342f87821a90509771b)
(br 102
(br 163
(k 7 11 0x1544a1c634115fa7816447e60123fe675500b1f32ea4553c3b01e69e3d150f07e41e2b503d7ac94b43382833bf02b883b0f5492a4a138a1e85f85b2f941dec255485a81794e3226a549dce20fcd223fca9e389e96a056701)
(k 7 11 0x3c22128430a01cee4cd42fc021c97c27143c1b9d83e6a1c4ec6bd61b82111d7b9aaa81f8e66c20587a023d87b05dd0e40a7e2bf4b0f72e0586e02721ec7e623070297e026bca00416433510c6bd67b811d01443812d902090220f81049680f0538827148104a1f581e057b41))
(br 88
(k 7 12 0x1284a72350520f51b0b486835237c54350cc121fa048125b1a32004660d8487e878725d05a734a4a04a66362198a128353ae03e4150fd2d0048617c6c09028ccd4048043f45ac22a4a0246c758083f26a87e96b08785f1b166860910a1fa13f44a1fbd6026aef9a1dc4b9a128daa56c166092d0cc3a875282008054304a081299808760fd0977352dc3ff256123)
(k 7 13 0xccc11d430023b2e03c241d8a9dd0c448e8ecbe02c225893070fd858934b2a42714a90eefece05aa416e3d43f5dd3c046c0eece66450e5073f15df03f71a153ba1952230e21c4cf7ee50fd3f99bb80952233b84837330dc360ab0474bd410a18f60730404cdfc1d930b1d7ba3d8fc838d7bee819b892bf87e802452f14b35))))
(br 214
(br 109
(k 6 9 0x326e773500477092701ec200625dc97206544f5890b1d0ee024f517c0ddac1e053f377090dc1fb07ec0a7ee920287ed6c1a1bb94a91b9084e37a7090b1b)
(br 95
(k 8 13 0x124087d63f729890b087123277004374485cb83bc4924741b99877891b8e808320fc56102d8a2a4cc0cb6aa4744b049da1a08dfcb27a81e4b670be9ee0fdad8583d8e21fa96665284e28a9332252aee0c9dd52ce54912ee478542d3cc706eeea979244f695715f011b01fa06916346422492ea024021fa4267520d8151b9f93f80772b047401048d87e85801252085e2ea9604fd4a87e80e687f06e55330fd01217735)
(k 8 11 0x1dc9d84021208d196700837190b27111a4821e108156705a25040dc24d40047c6ee20f3b613302c0205816920d446240169e512a89348082e0474125c4cc250781f49c5091025fb8998e39603c4a5ac509611020ab8998e397123891271111520f2d25714259c0f5f80f635f8f45fd67110485869e50459c8d0177e1e604794cf1ea22a8dc719119ce21b848f86fb8f079ea84f713b15011b)))
(br 221
(br 102
(br 163
(k 7 11 0x31b146292154da12c21f9a540f517ccfcda59c0c9840567cb8913c1b87b0844048ff99c64e40453c4f27125076623f779318c057b18822053f0b03e3d6154805e540858151ff054f48d22a5d9c640f51ca1ebd6217701)
(k 7 12 0x3942a720d48cc262c982a021557fc6e3150454e424054e5043c89094d4236d0d26a15454e5041182c02be61c864031a4e220c42d4601089193b8090c0f3bc9822610b810052624cbec7201b902d260a498e41572586272c49927125ac51113d26431dc05a794cb1ec6243371465a2a774b1d))
(k 7 10 0xde58049ea2852e391d13966050ff84e491b8643e12361609c273909d2676bfe0c89ea3a3b13d40f0939a107ec0b13d51486a31d13d4710939370944f54912d140f091b61089cb1d0d8ec0152405211b0977))
(k 7 10 0x6c1b0243d7c27aa483a460d812721ec20fd86a309b8e84e13d081fb7903f6c37e6e720483f63fe27a8bfb20fd9b86a5f1b82bc855c707ed246b2d93839292d9b8b6491fbf1b0b009933b077263a32c0a162d97c0435184ec255f091b77))))))))
(br 100
(br 102
(br 119
(br 162
(k 8 13 0x4e190140c2a815b5463a409466de10a6f21c3d7ba458f70789283e6d0186de11d0146d1ff07cdb1282462a298da53b2dfc774498063bcddd09225cd35eb11bb80747fd13cae1dd2fc931ca7b8beeab1ad7e9f746a67a1469f79e02a6b7f91ff3ad47121e603c62435f5807475ee32cd636031ace53df740f32fb83c4078a7bcff89eebf4fb534b0030512e9c013d4f732c3667e43fe9f601810034e6780605971ee1dc9f702cb53eb8d)
(br 152
(k 5 8 0x8c74cd11c98464e2145fcd011b12c468090a2593cd00624cbe50e764a1f12335)
(br 157
(k 7 11 0x6d9307e74a3d0644b160f57e40f3f32f9390943e26d2324c078f8894e40c8a874358ae7919260c8748c03e2c7c4da1a929c8ffa7883b2307c072600faccb55398d042254380c2fcaa84f4b3f32f93928cda46be62388c42294e4db168789)
(k 7 11 0x6c4ea309c045093c293d1d139c86a392051a0ff29183a0123d1b021253dc1d1cd186a9785533d0521e207997ea68d3d4b0e4da1f260e64c00cd4722a272304b2612a446c4f274b00943c4465e4c111b0f5f1123914d1a02361a8a32f939118049c1fc50c8c811ea8c8172e5c483fe692350c3d0788635e589011d19))))
(br 99
(br 68
(k 7 13 0x7a273b9b413858daef9e07abeea6c2309fec35a9c7a3608939853dc3317464c2da00c7a360653cc9cc20c985b67ff5c40b581f4ecf00aa6c3d607a050b5486474051e87a320cd48d9086d933954201864ee763a08812764e6123)
(br 74
(k 7 12 0x51143cc0606afa57332304f4fb3324cbe4a0ec3b5733230766619d7cc67708ff8d9c23a93191503abe60ec498a13af9a2444f45f09ea13b33025119719a52db262243ccda0f65c896d191d0f014df602836421163074361117dc1409d4dfc40db583c9e9f77e7e16538851b1a885956dcd03e26a6d2377)
(br 62
(k 6 11 0x8c161f914541e2ff6c15454f0cb6fb0612f9439ca7da980e91f283d140b3b9261e7ed603a0eb0f2919dc508e87d387f118c2a9f6a6453d)
(k 8 12 0x9ee0f90ff80b122a01ff798f71525450ff65f7151bccbef4e3583c35a7d9fece113de9c0b1ee2a8bd629fac09e9f95d6dea35a7de78da7fb2fb9dc671b4ee4f7e53fd93ecbeed63dab0114fb6302a0f635f72fc2a1a97e36eb8f70eecebee0a1deac151dc7fc775f35f71261387412df70272e583a07e286a42c62f82b26a50740b1b1f139dcfd3edac0867fc1908d5bfd821892f9afb81b184e476d60e4ec4f711154fb3d53))))
(br 149
(k 7 10 0x5f600d84360a016a44f4b33006c2a90e4821c99853bc9157e9eec2961213eca30f128c64543aca77e29afc8285f95f775a345f90f3a74b0ce61a30743619933d1101282ab1058c331d0123628d3ec3d5397110f)
(br 129
(k 6 8 0x53818353082877054f3306d3d02dae043d186354396019b445b09e8829607899e0f1211f85849429a984856d77051d)
(br 169
(k 7 11 0xa110dc0612460440f1093adc20e4a00f261d550cdb48c5435848129e07882a58770642c0c858e8cc1417dca60a167703cc9f619e1f277c253150700a071500367050b29d2c44fc0330a7e160853f0b051d08781931bae1042faa616931b1c8ec1c0f34680f10fad7a8f940a879a3d1b023642abee8f0543eb568d670cedf603a7bb1d4609f6ff20f9bf092251b4f78553113d)
(k 6 8 0x5f858931d0524c160a77e1693630da1f229dfe78383d07eb946461e9c8d93d07b385f90fa84e248d97dafcf41b050b11))))))
(br 152
(k 7 12 0xea1813e4ec91c14f0881cd44f1b0102f14b13cbfd6361284b9e0082c8c0a56e5e2358463c07ac29b5a59a86a0750c089846aa61ac780f582f1354b850503a0b1112ccc2601b85829a998750e2c0100444029a9842c430142c054680e789fa1853cca4028584c0533634073c8c05a185f1aa4c220aa72fc1c07ac3f09c0414c04142c00978d080f58d0f34b03)
(br 162
(br 117
(k 6 8 0xc44248d8280e80c071e8da9ab83a030063a33372359e24c0d4c6c140403074790300e84190ce441d0c9080c338b370543)
(br 96
(k 6 9 0x1ad142b84a849100cea8abf3300666238a15c0a5e235a9814b0e669fb6570f3011960a1af74a60f35713)
(k 8 13 0x1888d68629845570f30115c4c00c27d686011d686299bcc048e346f82514266d80c0a863580a22ab83808015ad97ba7ee3e80e0f1182ff31b9adbcf004028083b2c218041401576b53002a50fdb581ca98083f580163dc1f74070ff97880f160d7981e3426b0be2750727d91cd35070f945251ac04818384c0fd8762c1d7d0e205a1034308a0e15c1cd69f68d00ebaa2ab87980918a80040d4c440081d4c07991a2ed88600f128d53010500311af1120f3450229f631e547fd1a895301573d)))
(br 202
(br 62
(k 7 10 0x2a4046c3d759141ba091845110dccd2cd4eb258a907a798274f3234506a120cea41e19918082327172d608d4dd69e6a171efa2597e8a058dc018d62f5846376283c0f0b8f03045750668a9e6fa259167cd2e06696936fa49be2f808789701012361d095533d11350bcd57)
(k 7 11 0xcf22804cd9619fd6020e6ea3c03cf233ac03cf8d003be0ae031e8a1e0bc6843f114b0227b008d8009e8881cd41e858179e06c2c040111050160382cd4741e889be13cea4041c02bd822013d0b1b0440e404231e164efa0031b9e07a0a0f01070f402bde78cf3f82808588a009e82c1e0582327018d11036f3))
(k 7 11 0x20e3303a6a160d42d042ac241d67d0867bdb3e5a0802bde78d42e2c05838163a1986a010b1b0721d0b277d0241101004414f34507d669aa985841451052f6c9725ab823090583ac64041c1380888a9010d99823273ac1d23350b7d0118984a0844df332cd7e11044f42c1b0788a0e0d4323a258d85846498d44fd611a28882589e1f0e765f0cb1fe87a9330157750f3)))))
(br 84
(br 102
(br 180
(br 162
(br 68
(k 6 9 0x3e4441e6e9fec1f2262dc3cc1f212006427509e2a130f75f501d4f1503c126693cc44dc7527989948113709802130f95f1cf513e502e503c63d411049d62605014043e40913cc4ab713dd8f7)
(k 7 11 0x307869112703c2326154d4cc72898221e0981ee1e822580bca0f3317c476241b8320127111cadd690c83f14b3b13023261e12c0f1e5eb639540f2bea1ee8b136d1d1ff074eb6ea58037f90cc2a948e879f280f33300e4c3efc0f106a03330e90802b6898443a7a0063ea051100137a735814cc0f135814744113e50ce66098076e11930f0f9))
(k 8 12 0x3d8849e110ec04368e454d21f02606193506e1f971543e6a23260ab198d0919e01191312c4f00f283e229033b2eb1a224e0d6bc409ac984a1f1149d4e40f00a6a1a90c07942fc9e05357f14b0d784cc0f89aa5c07bafa97c5b4647409877941e3972c220a43e2320f8894e44c5f0e44c3c7fc5b928da08952429e6521a87469438d206576f11f18d1b6243d9c8526a04cd49e1d07b687b89b9fb0849117a87bafa81ee21b75f341))
(br 96
(k 7 11 0x1b2fb89e110f36710a3647891badfa4739027879ee9481e6dd0f56106c1e2799815029a8886a1c8e8bee0f34688afe9acdd4687bdd6fd1ec0a0f40a7ee0f37f9cf190751c3587983d7f107980adea0291e3df745f704887ba7d7bb2c3cdfe4bf04c1ebfa078153dc1107b1bfdb0ba8199c8e86eb7e8443a47394137427bfce78d80893f6dfec0f337aa3df746b32c129e04817141513fac0f3dd137f9619b)
(br 68
(k 8 12 0x1bac2265799c44498046c413a9c984941029f6426601a906c4f9c29a802da0026a3a1e9266700da8d82202503279eab0093ba8221d07d1f1b1b4773c41005263a8e01426ff6029ca72e589eeb0cd867009a81167008d86c8481b087ab539211900f5414706d1c90a0a7839018d8886d19c4a4ca1391d15c04368f66c39009083cc3d1b406050789087c8eb1307a6d4f2ddd610f)
(br 194
(k 7 11 0x1d392d40a023fd95635a7d807792f9afb83c5fe4eb0034e30804179430f597dc1ffdd0e4020153c5843e53e3dc728083dc098464ce5011c8ff872be71e2a06d9c5f4b8080108cbc980e8f074414fdd0789c81e20383c5fe4026ff23fe06736ff37fd607887c80f1c5dd8f7610f03a93971a8ec0f16e9c835111d83508c98046c0f118774e40120a4c1d8e5d5843e53c4351c8ff6c21ee5f33d)
(br 236
(k 8 12 0x24726e49314410df68121308a4b398a0280f087642cb8e64c19876241d279c867708c8cc041d09e7289330740a31814cc0796a40e4750409f28fe24fbdd01e2dd130f96101e263e511548391318c04028464c498a822c6030218a2a0501e10459c64f41b06d9c208fe237963699c4807b855053c4f508e9c86d6325c464c07c9995c1e68f010635fbfea07ac1ac0eff66ca7d83c7adfe4358393ec1e21f217e9e0fa242937e5156c98c3cc0713c7a9f60ce14521e60f1dd610f)
(k 7 10 0xd8280a2d987744c220bec14636e8ff926390f703a1b1c90c48c24b86c3aea30cd885610d62472422a320ce244f390141dbaa6c33211501a906c21890748e7223c981d150103f131bfcafb8e515318798c60f10f90a50a1087c84f2903de6c13214fbdd610f))))))
(br 162
(br 180
(k 8 11 0x3dccd2c028e83b15029980996d507ec3a1ea340e84b435ed81e6133f11ac043e80efc178af887bea84f0f36a83c46d01c6d08d63587c942178b55ac3dc1fb3680e3414241fb03f622066d9b796468168474573040c0a018dc05c70113c0a6a675e0af120bc5ff4af810f713d55e31814043e4f40d43df6c0a0043c0a0624c055c541c1fb13c0a3a1392642a70707ec4f5218eb5803930fd81e4b1da131)
(br 131
(k 6 10 0x1402a0a4c7342310373f103088bed602b540190878d0e2849260ed3cccc603828082f82327020e65b74310f34b00e0631d52d)
(br 96
(k 8 11 0x3587a9c97e1c9881ea0fdb14fff6e1c0fdaf8e62c2bc667e2a1bf030bea320c43d4bea9207a97d4e4c5030f70114f6707612135732cd60a0e72c3fdf5b59898a1d18b5e4f6707466ae6582c88ff202997da1fbdd2343ded00b1ee7fb2d63404bc41d92236ae3153257518a8d033776ccb050940ac5af00119c88fa4b1a07467231219722721ee9e09e5e2224681865a7eeed9680aa103f41e6536b319b)
(k 7 11 0x4f53113d41c1b0881ebc03b2ebccb3581c14394bc5ac2f1070101c05cb2780607881ce77e843b0ec74491b15e627257c68011b004442bcec721f20e9e201c0c6f8ab755e720386272ea1ee7a4a00ca41ea2fa89fa9e61ee1ae846a8143dc2400b5814c43150814020f363540a12005ac0905310628e5702839084f5310ae49924721ee899b014ae420e7a07ec8400c84142405018d19))))
(br 62
(k 8 12 0x3d5c13d8a39098d0049e964e0d60248a7a583c6c03d2d3d5e143522b9192d7cc6793e8634250409ece965a09c8c010f36d2c243503a1b3d49074577523af1113c3632ab81e4b01ee9e46520d8d5259ac584b1b7d2a412af284969e13c1e760553ea4055dd4cc5b0fa8e570c40157a913c0480ab918a8116b1051c1557a7926df008475eae7a24c621fab968be93010f07)
(br 42
(k 8 12 0x50814240203835498380812070140267525781c227a03824021e9e604abc0af52426611018d01d07089680881a08cbdb028f61a829984476bc07838447d01814cc048c8d2bc02c684a083ed48021e9e6579426082bd8ae031a1a95cf6466627a82a0213d4930119004f4010f4f30c41380be85301572307750246607e838123d9981f3c6b15e340f64352ae660d89c652a4855c1c04af00636272b8c8361e23115b)
(k 7 11 0x13319e2246026843306a661123af19e6611018d0040e7b284a6039fec8020a06c1d43ba1e67802e5ee94d9e8201774a6cf3300b9e2296002a74b024031a4e2599f1a360369e120258c9e1e820489e0a6d0cb52ae0894f00cdd484f33c05d52c6ccc0da1b636c9f878380091806964e1f44a754b1b115b)))))
(br 76
(br 152
(k 7 11 0x10c20221805d757ac030049c058040d0a36308fdd56c0130aa421f5805b4058fa862d60390a0f70b053500614c06146c0300b00a98281102859fbc29a801406143f40440c0b5e7eeda7e420c40f5348093862095a41ea02360cc0c62c2022130f7350d4141ad8402361d31754b)
(br 162
(k 7 9 0x789734c405d781ee2422bc94070b43faf6c0b41c84339685ad67a01103212d0f01407ecb7ac3dc311ff0bd500187adf998660507b866060207b8e2065a07ec0a6e1b3580f539cb310d77e389e83f60507e72cd6624395c6b312d754b)
(br 192
(k 6 10 0xcc1600236fa312b8008d85ae8f8825d6925c43d4a082bc7b6701a933038021636420da2707ed80813d9814055e2582dbd4fc02c6c0c01572d11)
(k 8 12 0x10700a6a1632c02a319208351f6a4841e6607436faeb00a6a658146c852e16f60043c1a8dc02bd8046c01a5330147e0e2051b011f906cfa0575114b334cd4b80341005a9010799860c38e80a361642f6de65205749af00888cb19968043c2e9fb542dd6078116fd5d033570554dd4fe5c1b19c446741071110306e3a6252098fc02166227a089f8225a016700266ae03fed63a1b31754b0f3))))
(br 68
(br 180
(br 102
(br 162
(k 6 9 0x2126bea5a89d7c4443b01849694281130661d1f0184eaadf215606278140666408ea189324ca56e1e5a07c06bea49a1c1ee27981948cbebb713dd)
(k 8 11 0x22db260e4769e098f403393688a0802008983d539692639130088938bf0299832870189832554380c443769c24a71129c4c031982b7a80a0900c32264988a48277512801273f300226f6553b35004af00d38af39cb05577350fdb4145f814d4019486e358739004e1056d8fb015960f4457e05351b6527232c0bca104320bc2da9201597520f88f6963dc09c80500f0810b79bdc0b6d08021eafdb617c574fd4c3f5f8523fd8f8b7c97e3d3deea5813a11e8ee0a01e13b1d))
(k 8 14 0x2701505bcc01445b414f6ebc00cfc056dbdd78fa0301330142c7404858010481889384a0431d245a53cf6ea4cf0f70fca12d087420b7b0341290650881a08be208819381127575b06b5e0d66a0a0200c9c2504c22ce35829aa58049aa1802a3ec76226a03b6ee0e207ec3a2f89987ed7a184f3887e94c0fd87401955c4cebdbcc0404d096ed8138142bee9f88489803331423f1033e83a33578f501009dddb0240c09572d4b61))
(br 204
(br 102
(k 8 14 0x3ce4508f4ce1e061dd546d390034e00828199b08220fc0aee666a13c0a1a8c80acba9330434701b08e44c95248e43d0b110110b44b68153d509c8da338f40d843d040107d050b009a8778900822208a4ee0a16da0580f1a1374f43ce40336b08e8af490d61c5fb8a8502051debca9cb891539e3ba78322206604d59c0f19d423d1939072262d0da727ac20140508eb9e97e0f54c440a7e160247c0a5a8c9dc05a9011b)
(k 6 11 0x9236001a97d1b330c10b054110c67d0b2c5701330661da11eb2c368e86c142ca41b5b7b004826d0015702858d80142c02c980818d80b053500b5e016d773f))
(k 7 11 0x16836888c9dc056f6c0cf011b1ae6bb8116d0ee024e0588577011b5b3f01faf88577011b09416248ec3f00c2bb9a816074043549776dcd0324e2f88922f87c95550a362142c320ceac94d40d402361d196dd7022da0083f008c8893824c3c320b3f116788577011b5b0d)))
(br 60
(br 180
(br 102
(br 162
(k 7 10 0x3727c4a4f2c744f123cae205197ca3a8617f023a354070f1e513d2c4451a0a4c3cb47153881728e8fa679e0557d7fbabd50102a32388183c34f28950ce5a59388125913cb961392482e1a31d0be316b73841d01c08a83c0f13583f37e963481e20503e59313)
(br 175
(k 6 8 0x248e5c23a07c055c0c87c740f92a08781e2189ed7e5f89bf880f13f16d8f6c6bf1f94b0f2b72577)
(k 8 12 0x6e84e1de5cb03a059a8053e41ddda70ee0a4bbf0cc015f8e8458c271a8e401938e44c1e13d0c02353309c0213898880abf022fb12649f41ffcfdade1d7cc00b4869b71483fbb7776d04d0e113506b0e721ee3b1f60464c6908a082631a9c26224e014cc770a84844a3028544cd4318880af602a19461f8b972c4c77bf1d49002ae018060047c3db473260784d0411270e4da0084f841f96eb3c05908e59e1f900c7c085a7b4b1da1)))
(br 162
(k 7 13 0x710e28607ee84b45387e8e2de61c22ac1073880e0aff60ce9ce23b8285319f2982e5708a838fc83cc076c07ec2cc41fb1aecc6599b8a1803653341eebe207d7c4038aed81e38b5d5be808062a80cdadf222c1eed64987afa83f6cd022d7166d87baf896ea81504efaa63e95c06660203f61d6b09ead63f31f2b707ec3b16620221349348ff86b13a303f7421c47e4577fb6b152d4b)
(k 7 10 0x2d94008383a270b8f05f30b27d51f4312bb2a5801a09420eee85bd85a013d80200838aed8c135ee89e13008b4621e6965208886045b62c06821eccd5c0185844de637098ae149940e849d6c024d50c07b9381e66a02062be665270440f701208023ada024c404b5a180587019561ee026baa0043b0e989396609098060231354b77)))
(br 102
(k 7 10 0x2497c1b0f2584bc50446e1c548e81e771b8909620eda781e07898883109a59421e3a7209e3631938880a1b444b4623a1602c1e05cb81e0b391d05f1917c945431c78585f85224be1ea21771b1dc9c04010be8226c517c0998b2ce49411028583616827ba720f500d9a4a1e0cc0ddc6580c8132f757c296e9c89839292d4b61)
(k 7 11 0x1987b8b08188049c086141ea19c3d5a4046ddc39018032d0f00206ee168c42d8754150313901c0c9400ccc04d50cc1cb43d840cd850c27938695f5224be9f30f503cc3f39a3602efb605a31290f30020e989380501808be91311b7702481df9984c0cdc40c044f17d43dd1617d43dce4bf3881968060ec5b1413e844fcb07fdad24130f53931614b)))
(br 102
(br 162
(k 6 10 0x544c1f889e785f8e988291513530ffc011ee780943dddb0541e0084dac358936d07b87afa97c7542b898e22200475261e7b560e26609430e5cb1d3101ee6e39475ac930f130f1)
(br 175
(k 6 12 0x7e49fba1ee78048557707350e9283a1e1e21041f1772f90961c277dab0a41e60947e43c4311544f3d2ccf6eaadec38474221e20cc3eac1d4b57)
(k 7 12 0x5f928a4089f82a261e609e79ba38e7ed97ecb0e37e662a84844368a89996630fab0241e11006390e9b9541d0f130f1196bf1d17fba1e5faad9edd137b17e07d3ee863532ff3d2c0483f759fb604c12d6bf04e1de5cb0ae6639404741e1163ab6f50d4120f104b50a9a8984f433d8d4cc5583c4fc0f1131110cdd7b03c4a3dd1318c3dd79980f6d77bf1d49)))
(k 8 13 0x1ec07b8799f46296678110040e2b9ede7b65783a62074c6ac1d8740eb59a98a58016d01ee02018493800c383dd3c3304b581204e78395e0901ce202226bb6ee0d60f70f13103dc150121e653137d0333ff253243eb15f107984d5c6783c42d960543cc7d45a9b598a595e5184b6b0931197ba5b879809d532ebce21fa860cc1b99a587985b9f43cefc03848255bc39ae6e669f206e67aabf203c4472aa838a87e80e4fcf01db61))))))))
(br 169
(br 196
(br 152
(br 180
(k 8 11 0x1463cdb250304e2c430480a29012f1069db0f704e2c09aa8dc2f051281b18182030fb602e02af87050141f1317eaa17870d1d034cf840d0142980887010fddb13c0a550d3ff052578f897c8871f10257d4873ff558f0025e21c076c469986929d81daf01d5e178bcc138d01030cc06ce01c17ea988d782259e086612c39d80ed80bc061c74260bc04ecc47094c2cdbaf14c2f0fd010510e0ca48281f49330da558fb24d244c5f1154bf45f16691a5fa01d3ed1bc271253b0d3f)
(br 168
(k 8 11 0x2141dc2d581da7816148f069799f80215d78263b3102c0ed0a0e575e214856f5530371f9850fd01057f0124780928016b8503e31e002078200c771f464b9e03b1da325012c6e11d80f9133f850d5107605f2060a378f004fd7d403024dc840ed7c43b4f1f27d40c0b0cc3417983f4fc057f1d80876126f0a59803310b03b2b07df07662124799a4fb334bc73c1c40ecc429f8cdc1389d8287e8091e198ed3dc3ba30d252f)
(br 178
(k 6 9 0x7e8f03b2f5f50d2f30258f510621fa1da2e3cbc1dafa80921c04eeace11d928683319c440a16179808053300666761a7fae189161897c78627e0ed7d404804ed17561d876875f53f0d2f7)
(br 170
(k 8 13 0x17f35ae05f232371e48dd7036305f23237e100cec1582f06eb81b180ceb8bdc37847756bea00bf49fa1fa0a07ae018ec8b1d87ee6978765ee7fe027e8097bed8310b04876025e1fa579b6025e602e8d1799d8084c8d0fc9165f1e077133e60678477af561b0a1580c8904cae7cc234347ef2a0880a06921dafe6862098ec34490300d72bf04f12f03050995eb8aa07605850d3303fb8e008c85f51fd891d2f73f0ac05e11482b1b07e1a666e02811049b89fa3c8082978020d8d0321)
(k 4 5 0x215c23b057ae210019f53b853f)))))
(br 117
(br 127
(k 6 9 0x153d02868025e47a8948af28c7815fc2bcbce047d530bcc51535704ea2af6715e81339fb8018fb97f85d4c14150ce153d5107887a0f1050d3f)
(k 8 13 0x5f85382304565e2905015162900a5ec6120dc0602128382b070ac06e418c2af2020bdc630d0129bf05e5131808480bdc5c33958bdc2a5e36869f8c8179fc063c7080645727e520a363863c620021bc2097851f0d3fc90a23f5715801631f86dc80d63005fc234843784070bcac0336a18bdc07ba364c34fc0bd5c310f18f01a53570541a1e27e520a3a0d60ec187144e10d29c9e05434252b070552b07bf3fc903424179fc0407f1d1f50a41b1afe6da033f0533))
(br 147
(k 8 12 0x7fae0294871029f86b681d97809c49738401029c4fdb4340561f28f0103387ebf8ec065cbc1a4a2a38800d8c15142401cb845056d00a0760a1fa5e0ec15165c940407c84940789fb681f3f2f700ec67299c14257f513c7d14345c5508a1a053707e9e0053c0f1e0255ebebb613d141db881c9e7e1a3e05e67f5e3861c7602004bc04516bc3f128094ed87e1f80e8a52114045c1d8097828a33f408053fe505587bfe10d1d23)
(br 127
(br 94
(k 7 9 0xd22f7118540becd9c3f87e9144546a9828b8081183f76cae1247dcea5fe0bdd9c87db2b9799ed78c738a048c57a8d241fb6704c0b022a33b1c496d032da4785519e8e24097f8a3d90297b9145ac093d405018d170d)
(k 7 11 0x34f5d6fc04834540d3d5108a1a2e0681aa2114345c05c6c34014501aa2005145e5c942d074068a4652179441a06ed98209150029f200a882329db28ce21a7a0488d0122868b9d82291e250744a8abfe7b5e3e9a47610a5c5ee4503f42e47ba9d91e02a2948c817cd349280857151ac679722d1c01573d2d7f))
(br 177
(k 7 13 0x913d4344f5071827e0d978178dcb86803090fc05450701300c140e7e8a1a2e4a27a8041fb08ac606123846d979c29144a023591cb46d519f82f7010154617b809f8053f45170711cda238bdc5c6d8d0d190261fb0d23)
(br 102
(k 7 11 0x11a171560ea2828240e81c54a21145c1404155587aa300f291b020ce0a8100c682a8a2e27c20123841ce276025a9ac0e8a2a13d5b4f4038144f504bfa8024f5048f80209574517631462619c14264f50a227467a04e5c8e5501ed597b89d189ea2b6d1504c9ea018d0bfc070297b8020717dc15148113d5260a018d173f)
(k 7 9 0x8a0b9fd1817995a28252b029f8a83ba305e562a5a4f51b65a318c62e8a121142f363029e88a0fd44e11fa28798573f3876cbcc38b94fc5702bf978a8db2f702a7e5e0165c052f77f1c22a708d67e0a0fa94c052f763451701)))))))
(br 180
(br 208
(br 162
(k 7 11 0x75ea94419ba866aa1b16067ca1a1ee6d9aa0286d5835a1ea92c4380e2bb6020080baa04c02d6050dabeb0aa19a7ed96e4aaf8954353ecffc02f580aa20fd85f2552546756da17c9547c34846ac58c40fdb5827af2857ac1f6c6d2f883f7d64f2a8a7dd8d0d2d)
(k 8 12 0x1edf5c205ffbe927e6fa1c7b7d3b0124e04f187e1146f63f29051d0b05b163b0bdc2ff056d9f8891e6d814fc3d949d4a357c58f67d1eca76c1fba8763f1700ef63f29051d331ec1107f047dc37290dc527510c122e0a1d7ab1e029f825a8c147426691d60a66f61ee17c84eea0123e723d90f5266578e84f062d0431816ac1f369f81f888fc98008e40b00aa9f888220091b1e3f10c02f626324e0480a029f80e1b82bd998072d1f8883684946a740a18c8a31f3913410d))
(br 202
(br 88
(br 194
(k 6 10 0x1d95e0d1141c033b0f9983b070070d15119300c439d83e3b334f124433244ee1e3c5042f1e9be020377417df4fb07e40d03ee9681f330541d15842bc023a33df77)
(k 8 13 0x3b01002de677cf0020e3302504198eebc17c9d80805df09776f10142202b7b833088e9ac304cd3c7c0f71fef04120e2a0884f1f3337006821d0e546008b8122a0e2781c0a2781f64766600c6e8222de28a034546e7722800634bcc77cf0a70d8d536f96f8a68b9ee7e054440e0680093875544634310541dac1d024728ed7854453c04b0904048f889b9684f50d14c2e27af28385f8f8681a45173301d66050afb3873b417b))
(br 100
(k 8 11 0x229788fe7e43b99ec84a7619a4c3d8c8ea723d998f83a7b02cfc8a0a0261282333b82e3e2c03a281601dbccce3df4110ef1eaa179140b8f37077930b228fc1447838bc94073042dec0c1b97e99e1ac7d4d1abe2374a67a4a47897c4ea2acfa86e1baf887c4dade220928e1492090c7825973f384134b0220e82b798223683c4891f33371044f940303ebc20e00e4d5401b788073eacd6d15450d)
(br 52
(k 7 13 0x483404978761a4a0344c33370bc1a331c22a0e4a8a409140b4b04a625e1283f62a2047e44c34b4014cebc228283816620994ebf6f522869f8a37b1ed9c03a2813411dbd818018495e0e8a1988a82f60a0743f63d0811f95f14989c797e812d0bf6f52f504f65ec40a081913e14509c0601c545f13025c30e4a761a0f7021ec34169627a824bdbec4b06e5a452f2f1316f1)
(k 6 10 0xda1a07bba1e805022e1a4a178128dcbc41e25e623186e7e646b68c6a74683c41d2f550d2d081eb206343404a04340d1dc24c4be3c40b798622e0e862725e27ab740fd8bf774e481130d7b))))
(br 190
(br 152
(k 6 10 0x412760af00824ec941400412763e23f0ec5b9db7888217e9dc7892edc382221c3e86af1d014db36cfd3cce2caf0cc04121ff88414211ffaa8b7db2503)
(k 7 11 0x26acbc2e058cd7fc6d8aabfe066dc39fb84128663fb6578240a0384dec4a27ea1d1c0d04129bc4a2db110ffc4a660cc23b61287e1c01a289a0c580497c78b4314590514d53e8c416e0c39f8660241506ac3b35504330882c41198459c0b19c7c583305a3c75f545d418ba917521ff8f821052a818aa330a3160a0fb8a39a375475c0c624390fae3ff10e8f10fd1f7db2561))
(k 8 13 0x5e1fa7b0be3e2c1d92868312f01a092f8f0625e4a0827fe253a97a2831069281d770f709645c1753f00ec3504961c332087b806929981213034448781413bc5b7897f82205c5e0a66458fddc090259c03ddaa663b0905410747d0043f6f2660540a9fec93c844fc1d07ecce2c04ba9d81d3d048d5330e8281f3913410dab05e821fbb80b08ba91e5e05866ce3ac7bbc59f42092842751f0843b0ecfccaa4b0e0f8841f2dcbe25f53b758b0ea3e277d0d51))))
(br 156
(br 190
(br 152
(k 6 8 0x55024df6c1b97eb9d437cec1efb70a1881bf5d880a049bd5ea9086e8f154114f6704c766203f6345fe00d5828df0f7db3f)
(k 7 11 0x330cca30a83ef867b30acec0ef6ecce40a76ebc02227a0b4b10a76cfc446dc887edb1f33015b60396b2ff07996d8a0a5809389aa0a66169b67601404fc440104c123b36ce5016f9f9b7c22a0e015c413ae76c0b661303807238df6cd50509411900f32d4b0b462188b4bfc31ab2f1165a0ee082406e2e43560baa38405291b384523af60eae433bf2bc44d5053f0b))
(br 178
(br 208
(k 6 8 0x265682558c5dc41106152c130282c660592c440087e8c5dcfc00826827604d04e42e52b0a054fc7b0e82220f95208754dc21438f80837a30223b8513c0e15871f3f330d)
(k 8 15 0x27e97fa28fd3c0a7b2b9ff948dfa7f0fe66f608834fdd4016cd04104153f6fd014053d0ad586888cd24049221da1cffc438ec0496eafa0486800c4ba8fe420b8012f0fd4fd0533a901fa5e5cbd8960043f4018f1f9783e8eb0725ec089f87e963741b63c905c15ee3d5bf4104be3c15029f97f80fbe9981f338b2e50411029fd58330e83733052103a6205757f0b024021ff9f87fe9fa1ffc288b06643809da2c36ac19b387f530518801ab0d3f7577))
(br 186
(k 8 11 0x447d2401a907c8e325490e3a238f85b7e8133f0222e0cc227e971ea00352660d0fc0501474342eac1101f0125d499802d4999721f1b00af63a16feea004cc6d9b64baf1119a48014b108010052dbf4ffea41163c4040480514f6dfa17d5bf43dc008f807017f211911e01474fc1b7b6fd06e053f00a3a028dbdbf859480a9f808343f00a7e52160ec3401059f88837d500a3a14886a46e0225843ab8a13db46d373f33b1)
(br 176
(k 6 8 0x1fc761d026928903f560082dfc84640281643808383464159121a7639410022ddb258891ca08680d6f915c1a875f73f11b1)
(br 170
(k 7 12 0x2c325e173b83d9798228ab7e803562e236ac3464ab179833ab0d03f41bb6ee1ee034cc0519b1ddc841936cbcc058c904662e19868d24fd1a485dec444864be40cb7e83bc482bf82a8a8cedc28191d8b1a46baa8d2137b190f729)
(k 7 10 0x7705a90f8c81a0b3b82e77068c80d8baf8073d97980e00888b8c9ddfc3dc0b86831868145d142d5ac340a574b0238e6907eae320198feb0d25b78b7d8196f100e093ff2f00a0f7334512cb415c65d40b2f9ff8ee1ee7e5fe044c53d87bb38008c8383a1677310022254839721603dcfddc1411577f29))))))
(br 204
(br 152
(k 6 10 0x2b06d8b68049b8a5b400ca5bec08824dcd2dadfa00412da65ab2f00a030de165c6906e0652198661101fa160105c70050b57805540c3337856d7f)
(br 168
(k 8 11 0x5481bc7074666e11c11029bbf818581706d58bca23d98475044dc0b472f02c029e9520e1f1e40c045dfc640fe2e4a6600dfc7f1f0b5f302e320e8363e030b00231814345d14570683e030b0340d1f0188b7d86600cae3200d841a4a2a088321288869e8ae01c98363e16a20ae3200c1c2d03e404bc94540295c1c01113d054838295c3ac96440c045c0e989720a030b7f29)
(k 7 11 0xbd620051f80afe5f0a3a160d191145e06a89627e0bac5fc44016ac340d450241104d597857a2b547dc071700e165efe158340d058180d25395f30137b6abf85c3903d13398d0db141)))
(br 212
(br 168
(br 178
(k 6 8 0xfc446619a481f0d0881a4b332522c03b0a1a3ea20e8cdfc2c188a60a02809f83f478281f8f0267e3bab0d5177)
(k 8 10 0x4786928110b80836ac2f9a4941992b7d8048f8ec96acbc1d8ee53079a3e2d3f4691d83b0577077d65e4483a111f4980e709e956ee761a4aa20666e04cc40a329fa044666e238c8c2d21ee03822050b0ae5a4b2f0ccd23b61016533f25bb92bf8d21f8c83cc28c807b92af864bfd14772241907626143408b7b83e251504a190d130171eef162f82632aea209ceed21dc442657c7c5816195482a1b099280b009fbb8282446c957c0b3b8c988be19577f29))
(k 7 11 0x948f02c5e64b3f00b00f592c1401426fe31eab1f86a8af98010483844028e85834258ae5a22124fcf62d21a0803828e85bf82da304816865f303a5e64b852f02bc1a3b0a92220987212672bc121ca241d5c0905414547))
(k 7 11 0x15f06e00818fb8660ec3f405c5fc69018be4a0ec94bfc2d00c2c0306d7c95fca65c0b104940ee1c44031fa2d7c82ca8e35db4be61dac4296dcd17c23c7e2abe5e1d87606c21f8011d0ac6cdc3f030041a76ee0352c030b00ddc1c86d7c0593c4e32a064a532e1f8828a0874565411f707e7ee5e01b6206a581a4a220fb81b62820fb8074108876c41d850bcd4751))))))
(br 149
(br 157
(br 176
(k 7 10 0x1620f7508743b3078228bcce33d2c38784d4828c36247408824940c09a18c802c48e864d3622c41e1a57bf81e018497c2b08b1af078a33d57d98b513c54344c51194bc654503459b2979680b86d89081a03250939)
(br 188
(k 7 12 0x68bc84036ae1405874f3321412d35209f62120487b834e40f0128a1685a4507b84ed817090542e451482b62261a7203c2ac6b2ddbb1873562c2415667630e0b52228b42d7f00a1a17d14243caf0cdc412014135219d508a1fded8487b28128285e137fa16917540d17c243e6c0d840d84844a93f305e120459d2c110459c3b2fb0dd744807afa8ec12130d395f3)
(k 7 11 0x8af802998032f0921a903c22829986d969791424168152d092bc8d09459b1fc4510c125f364206c20483443214243f4b31d815ec13c14cc260d80c240d114501404a2abba8af048d90af98b304812db0f73902139025530a1a0d53309a98b5f32f7)))
(br 162
(br 163
(k 7 14 0x3f9080a2d116bc870104cd812010fe5242092125e124255e8b360608b36060f70450f0329144126024206524b2e018490fbc38097d0b42d09ec101048020a8b7eb0f5224818af7f15e127e273362883d510d02fbe007ac9705f34bfca266bad2e9f61a4a1421e3ea1ea4255e13ecff60f94f303c0c9f8b84bfc151ea8c7b85fe2e1a8a1b66257bf8a8af00bf9e8090d0f2d29a5)
(k 8 12 0x1e9723e688a01a7e80200878e225169986611455b006c8814947401015143c2d49514451e6cb328486af0cc1f0f820e8cc31009c21a1f7e0043c3fd4803a9973305006022386889088703708671643b85176217bac334b16dd6758685f1c8ccbf41119d0a592819c3e0867759fd2c44b407df8660a1980445166c08869d607844349400844f40881434022e004343d14089e8620d0f2d29a5))
(br 147
(br 168
(k 7 10 0x1b80d25144fe96d2258d201a90043f1c178a4009782f01175d2526c5e64fd16ca52dc28f22844f872f7172901a903e120bea12f72894868228bd755c043cec0685c9445ba83dc7f254b0022f70d0f5f3)
(br 163
(k 6 12 0x19b5b15efe00f39b3f80a287b80f979166c42fa002fe420bf7c5487d14fe0336ae5d05c0125978494b0f70709d92c4884e1491243dc6744c28687e428fc045f54907fef221a97da55f3)
(k 8 13 0x3b0d194af0ec557cc00948d2028061e1413c2faed80c39482f050b74204942024f87db1a49e508086c29d8af69024c14f3481aaf1d1d53627d8982520ffec4af85691d45206cd87ff62f20276fa2bc1215e7e37206e7e2f27602fa004243417806fd4258045c5e489e5f5178200ea82af9d497b827abc123ebe600957815791480e0c8af9800c882484cab7520967ff624884b7509e014bb11f5f30963e2258fb282e19024e1010f5d3b57)))
(k 8 11 0x9b58be809d8e4bdc1b0e8e4348d8734a348e4bdc057cc0280962931627602ae39470bdc9706857150097894ec2b8c85ee4b8bdcec344c16cbc8eae0297cc010043452bc802311f2f3b970f5f24c095d0241943d7c04bdc02baf8c97b809d8120c80af99380524cf434514da58021e2545e66703e24021abe60543408a2eae02498043494224368c1217d5c043cee5c1242294b38480d4a9a4455b250c80af984dc98686e871240d2607b38480a178347f172501971b11))))
(br 129
(br 157
(br 119
(k 7 9 0xc20522ec2be17b9d80d2940c9c12d3e94ad7cc17b8c80351776d05161191444da28896d510d3d00d179d281a2f3032b4b47096ea0d1383a4d01b6805d50948a0326a88514500c453d00c1d1ff1707c450b81c6cd8469688e05ab19b10d6123)
(br 155
(br 180
(k 7 11 0x50a6801d4bd86d2fbc901adb72068cbb6d20a8db429b022bea5721976da4438195eae77660f78281a901294c3d4ed840b0c5840c3d49b4a4275f30d08ea27b5093d34329630ec9a90af9b58a996296c13b57cb034ea094ecc10361192ae8b1e40cb120425e18d1ec7fe2101895e4e15f387a932477b901fd17c8ae4c080f7c9e16d05)
(k 7 11 0x289c06cd912a2216d19605a901a0f74482b682781534ad12be74a21cf49615032c226c49a6044b4680bd525bf9446933c2b9ea5c397d98579e8c257c4cda286d7b06b54bc4d51a8851611b4a2d52f0f434844d2e4ac4b0da5cb0974a453a8a2456107aa236c6868dac12f0547))
(br 147
(k 7 11 0x17296c14f09a2dc8c140d8401b72469eda32ecc8101affa8133e5a7811bdd98874b4f50846032bd7e085e0bc2cc24221d7cc10bcb0d28bdc4917ca2cdb79438ca60bcf68b95745a1c8465032305a9)
(br 151
(k 6 9 0x584e508140d842107bb680902978252f22a7af9802c140d844aaf9a7d28cb1787a1a0b052053c1567a1a17858281a38954f138054be9c2403f48aab0961050323)
(k 7 11 0x2bc553c43d4a54320a608c2231295c0b0fa3d384654a94ee232f0c20b11d5ea84513c48d8419479304a8e3c919d8281856a90125288f06a4560f62e049791ab865c488ee43c8261ea414ec7b1ec0afe5100ac247a511cc230948f6050f6dbc102bca25948c3b067237bc104a47a70908e516714a230fd09052f03b3)))))
(br 151
(br 162
(br 180
(k 8 13 0xb420604bb60716e1094ec2d10d88ab05fbba5a258d0d66e814bfca7ebabd500c530fc80138a7d87e9ff88da12d1432206a862c976c369562c01a9806068fc69084fb5300c77ba4aa203f45bca0171c0187c8464fc41f0fd87402b38127115038b0711503129d97942179ac54448a81aa18da70fc40e869462f95166c018dc3400ddd4fb9b009780d4fbdb2501eeecdc683c40551ea0ab7d8798bc66cbc1e8691b43b65a708158f59b0f49e05db4529)
(k 8 12 0x7b2e4a1b4a1034b81f65d381bca8e33368a06407360666ca44a04a06de205a06160140c643b224157103259b5b0450b56c6403f56c8bba15259b472f0064a08b364a8ea20252f9b3f81805828fe4a072e2c48b5117858131eaae6d620f66d140b468f5447f146061fb2342a3f365e328e423ac65622c6acffc06fca52328a114a5624236c0a87e979166c17a8182e455f2907f03292105e127105c342f518b25a5))
(br 117
(k 7 11 0x9e0108c757cc1556d3c3a2953c3a8e560140c064140400ada79589e4e02f33f5d118c8eb68020c9e43f8ca38a23f3f80828024e02a8e013d0fe021f8212f9796dfd1c140c2faff8675628aea787b5f303e23890140ca46b02f7f51010a23ea6b3de582f3f908297f0dee5f6d92f3f05191d97)
(k 7 12 0x4607694ac35e140117a51c42e21476357446da488523a0e8231d134b2ac0f15d170a4239197f99e02d5805145e027568e708e8bc02a27b2e02fa5250c9580497d392c321e4bc8c9c470547c0111c8c3413ce20a014bedbe1255974045c055380542962151c12b88f8a97cbaf84f171c41f4f230ab04bb2ba4b04a7619151f7108c4b11af8ba4b3b4f9733)))
(br 175
(br 147
(k 8 12 0x920a0948e2c072e13e2c15f8202278055e3b52fa14a00be8a52f85790da9244a2f0476a414bdc03148941684ae25e57a2ad87ded1ff87c0601fbafb61af17b6520362e6c948d843885e61f6c4052c0047d7cc017da92f70e238804945d74075c11ded04b7530e0d49ff8448eba8f8844bb475523aa7e0c88e2065787bc1011729605c0497829e1284b6e3d979abcc13f711f2357)
(k 7 12 0x24e1199626dae0a010342cb8e8132b064024ebe1285185064a428c2928e803f75e8b45074bc966c07ee6d14455107ecbe151c013533601353370a0fd96894bc2349e120fdc5abe6d156c1155c4c508481802032732c25532bc315096e08250de11d22c79031fb2361))
(br 178
(br 147
(k 7 11 0x3f808019b2f0fc3e912300280bcab89f162bcae1dc15e4041170f82f63a0ff041f8c8e583f77054f850050e4f513e2c0bccfc3e91c1571aa2e2f05212f705c5e4a8ef12448680c75b4370f9726910aee6e1dc3e47163a016f63a050397)
(br 155
(k 8 12 0x384ae940284e24032e0be5b413272304e797b0ac4ec600a5e6242885444297b9960182cbbdbf856119387f05973f0560bc20c4bdcb96d02f7119fbe939732e3e0343f05891723f2e0c1877b1b2153114c14fcbdea4288461b1e11851530681e68d4b7d3f21dec9ca42c0fe1cc48522c7f0e0a4288b2f28a7e9a49b01576241ffc591b68510321428c2c48a3160a014fccb22c14bcc4429784a85510d971968731174d2230d2777)
(k 5 8 0x27a864344f50b01206ee4e19cfe0a092f8042fe0a5f6613192b)))
(k 6 12 0x184140c01f8b8fc405dc670b05032b1387ec4282f7d212f705efa056d1c469042ee020b2e0437e12b4b8822e94950a1dde4778721a90e28d0e27e27f779b03056133)))))
(br 179
(br 196
(br 163
(br 152
(k 7 11 0x125e620382f4bc98a99c4999cbc340d05e050d9b16d4c054ce5e0a5616038d253110ac16bcfc02824215b93093050ec688405792b1c406c68bcb63f90828de245b5f30541f923dc3f485530501a0aa20770a2a17883b150fd0fc928be93052f9701)
(br 117
(k 7 11 0x7f2f0494b855fc11632f2d052a2168a4b6fe128bc4028abf97808560ae5c7dc17c92322a0297cacbc0f12e3a21192f92e3e1a1097cd2e0c87ec022a530dbae09e78e175f33690a5c34a4010059b1106e0a031a00af25602808675724cbe49059b2f5b3f)
(k 7 11 0x2b9261e0bc3d7c27a9e84f522404343488b125f0117250243c4450808931d284ce021a024bc1a08a022e27a804bc1a7edf20242dbf914041c09224044433854b41244809783a468098c4f500a4c21125123ece7e1b360364c9ea08849265f012919)))
(br 165
(k 6 9 0x160a1defc8d050cceefe025983a0e038080f333bdf8eeaf0743433978742c192bc2cee020a7e0fc2c0f0920fbf0035ea0a7e66be610a8e0f5b0c82501773b)
(br 161
(k 5 6 0x441d08868ee1217c6437770105e2da1c04493f5f30b)
(br 168
(k 8 12 0x15e0b1680fc715e3e7602008ee1120e328e772606e02ee0b0890d192bc890177004ccec74068286623af9181a2fa4c0400c4a4d5c0761b0b12036140d0f593471902f8a968245f1e8be2a025e00493190fd7c5401499e86824f640a8a1a0fe0abe022e4a044621a0682f8a838c433712f2d17c4997cbc144506a8808787e3d07f073f2f0fc3102a0e7e5fb201e5e62039f8789443f808620d3f050b4d)
(k 6 11 0x498c846af16846026623804762380a9f8087af80fd7cb68e03c543f05014d0b0712f93c9dbb95e57a4c04124fc2c493322492320775e8b8949925dc1449471d6d)))))
(br 180
(br 190
(k 7 12 0x14bdaf938712a8f85f1307fe3e2107c9685e42d05a6da2d09294812d096c5b083b84939362a96caf1f3ff22d264a2867dca112ef96b09d87587898d9e45a11145c19c1e337103ef8a3510b0148f5e7e0bc244a0f03c8e3ee11a9651966125e51a2cd809b351edb088a5f89785ec954edad968af45518af451f72bc5fe05abc0b2bf04bfe6cafdb5b7b41)
(br 202
(k 8 12 0x6e1a0b1365e228140424829ec75b4009b9ec9c1085e1e7b9b971b64a36c5e262178b6c0a028a11a96178979166db65ac20887e7b24c924a3a1dc04224e143b62fd2d2255e19c59b613c6bdc9b36920981201a103c992b09d803c0a5fe51cf31a291e1b73d143417ef83a5fe05b7c1aa203ca3110d014235fb67e284bc0e80d04c6b0a5914b3048e24a0f2f9b0441204412076125044126e17812a3110fdb2d02c4db68e48439198f86604e8c66da2bc7ce4763a697b41)
(br 175
(k 6 10 0x24c271119904138c801573328ca109412f071335724d0434b6770ffc2d2fd3e91244d7a2c7993143be0e21a4b9327a8983f2af31492561)
(k 8 11 0x491584b74217c343ee5b3f00104d0a281f797138492d613f11b4fc64110456c1f678443a1a0542c6d0d024150b0c97cb65a3042decbc10894342f2d80d2f2d97e9420d252d618b2acc25f17d16729301a8e0159326c21223822b61b47422470d11a9628c448d09db0255e890121aa18d4561016a31429a2af289055c450bc85f1571092f2d16c070998c8e1d0d03438a68168c71332f7b41))))
(br 188
(br 178
(k 7 11 0x16d0e0021aee07e45119b5b8904dd79f88a48d86e4e07e5e453f8fe1602014743713808c87657834140521e6c760266561c872121fca22dea8588e2baf04c22449d8222f0f0d3f41)
(br 176
(k 5 8 0x17e15365c9b1d9588a2b01a4b33514953584450a24a450d114b4079cb280f898541)
(br 162
(br 202
(k 6 9 0x620f0a21a3f808960d86989283f80801578d988282fabc6c394d312505f02a68087a281b4b01607987e52dfcdc0788bcbfc31db1040b008175e36fe4a07f49671b0be1a71410f2d)
(k 8 12 0x4b2d12eebab2a4328a0a17836414b3aeac00a686c828a022ce36338f4e2825a1e178a22fd70010fd2f5b01a622f8085e5bd61798e45bccfb80a1389056333b85f438e224d92b3fb0145e3f9ea48ddf882025246dc52c0fed09255e0446c831222415d0abd246c056c80342afc7bf452512caa007ac198ae6c82961e289080b80f5838f58091662964a0bc2cd94b36cdc3acbc4bc0fb87eed928c638a0879684a57828121e07dc64410f0f70377945928662b0fbf4565))
(k 7 12 0x2f808ec448b1d05a221e0f236be8b0169a330c836ee5f20be2c5f1b22cec943b8f2be0b1b0ccecdc0ecbe029a348be22361f0a144fe0217c05140b0354c29bf809f82f8c80534492f8d9280b0457c6c014d0f2997))))
(br 204
(br 152
(k 7 9 0x10680200868dcd9fb6802cd848028dcd808dfa07cdcb800aa8166c0582405019b1b20b6978020cc041b808dcb833159f802cd9595e66020567e16af0b92b9b0dca4046caf416d7f)
(br 168
(k 8 12 0x2c0bdec2c021f26331263224c65e4198242a320689809ab17946862c2847a0f45611128a1a0586407e381e0b8b11cae33425f365080b0b5bec6fb9ba12f3f94a68370b0c9be4308786e16f216c2c0f7190b616f6308347f72f0f9b126320b09216f60bc2449924bc2c3c49002c20b24c88027f24a52360046c012b05602005343a0bf64ac346401004f41e2206e022e0f330fc7b23dd60fd0f9b0feac1f97835441be48670e0c4025e0a4d7f0b5f3)
(br 176
(k 7 11 0xc226cac93458160bc2d343f829580b4d02c9cdb0e39260ff129a11534132736321fc7f0b2b5f30345e06914192fab1261eaf1ec2dfc0901f5607a88685b068280af616be616c2c0f0d2348a128098dc92f2d02e120e514398d0d139b41)
(k 8 13 0x3f025291b016f6015f32f0acda063e5339badf616f62d1b002366d094410f61456fd02b0a60a36167e1703f1b110083d2d610d0017b128d822286a52602ae6d01707253543d1ac28a21d5c04af995882da11a5adf6c211400e087ed0809008128a1fa2f101faf71ace9302c4955078942485abb7d8d97cd804c057ccac010020e0085af98d80b410921624802165236008cc820b5f36d0498dcd8080dcd8251b29014505e5fa13ccdc4a52078921937852d617f))))
(br 220
(br 84
(br 176
(k 7 11 0x76248b8f41e561c8881ebe01eb272e320b60f59303dd7d123212c589a0787a8569325c7092562487a926497d1265795a78927124a76c22d926091901463a112681d90e684933d0d3d8a3d946a24b43c2fb082b12017dd0ac7c8fe87dd9a0f5392541)
(k 8 12 0x4a5fa79012b0049caf0bc02f61780422aa088bc946c18c3c7db46f824bc220acbe365489d7cc055c028c82ba149abc949302927b21e09236412524c2b1b208787b81109928020a0379407910887c48a9052b8af3b63802a124a4c07af1b250cc2f0395a4c3efcaf07e21aaf018d610043a008884fac49484b4d1da7e83dd84ae00b3c012f7b126b62f808938b1c8f8014d0d8881b49dfa249fa26b1c0d892901c091b0f7610f97))
(br 92
(br 168
(k 7 10 0x5609044933f87eaac0400949f85a1f94ab84d0b04852c72f98ec041d8a8178b38dad8151b292d0f07f0b29146010fe3616b6f23057e160089a161a285368c5f3331f7b0645f34985a854d5b47)
(br 192
(br 94
(k 6 11 0xe0145f60e5633036e2ce0fe0e562a199686d0dc9868b3270ce0a5f32b19c0d0459f6467b30a9ca7f33828d8582b93d999e2f124c3f4142b142670fd1b1501)
(k 8 11 0x1864cfc4763f202b0dc2bf85856270d86105079ff8561b25090561bed2f80b57270ec0a0f3ff126c25097cc76562fa4c6c94043f419d420a009d81e8e56004c10ba1082165fada0082e60ee85ab8ce0d27a86772b19fc2c0287ebac3f20236f61d8198268504551b6d1162a0584d67151f917f928e508bc475d08fc9287a870a82b671b0f1c4270150c6b08562f85534a1049e4e28202c12c6248f2715f151b572d))
(k 6 9 0x3ac040924c09028d8ec04943f27eb68124b09c057cc209f4ca3092e68ae2b0958483ae2085ac2094ecbe412b4b47)))
(k 6 10 0xcf1260ea60d0344c94da09c057cc7b184940d30eb87e968e08f1e1a3ac3cc1a079836ac2901e521a4983dde3c047e7b97)))
(k 8 12 0x46d5c076021fa03f43c4a5bb6c200236ae6d0b584a416b0b2ad80b5fd8534248ad84ec158130e1e251fc2d042b009870f1282d05951c0b0084b0662b0f2d11c2c3b0d80ad8011b257f01b2d0f1280fed2ff01b4987894b4160d84a2a02fe532e369943f5f305e004bcfc6c613b0ee021289301773b004f60f03e024a36532e15984821fa581a12c7a76c28a178343b610ac2f4165cd4751))))))
(br 119
(br 194
(br 162
(k 7 13 0x4d39104352c4da591822e6d7c0b9ae6d62729622c7336b10d01262d2cee6c8fac004ee9dcd9186c685f04d2313694241cd2882461a5fe52650dd0d4113512be183229a464581a828e224be404d092c0a0d492241fb4949bc91c2b248442b915b3b9b4503612571dcac228380e129a1e87bc21b1627244a35628e234126d2e08b1ee8d9b230e1dd9b773b0d51)
(br 157
(k 6 10 0x527246046472ff450465fe77510902792c4f51229cd2af98a211626942c6d6340f77417b59b4501c2fbd19ea89ca384f993e6038f4ec8d1fdd1168d47459b39230d)
(k 8 11 0x6af91845af9868beae7200a54cf5443444288a40149ae8681de8d44357cc744705296171f0041c29144044407c5272221c8c9d6170a22a0e03c443c57c35365c1c28a022e5f02f9bf8083ad87617ce9400a68ed757c294fc7617cd143d51e101190d3b958964512cbfc4da2ad83f45170451701070451701111125f04411d737544088ba2d288ab6be62acba8a24c030aa32e1a056fe510110aa21a00185510d5f3771b)))
(br 204
(br 157
(k 7 11 0x2b0f6d18536b147022a695cbcce4c2463af541b86446c23181405ab1745288481155797128e118511d047e51d14417bc2d587e5c4b6811373621e8e0c94a8713e243d7ccac07b1b560fa88b58d03d466c1ed583db58d0da7aa3628e0f6c40a89e57621f4a03e945222ee66cb92441f72f9a5b10be68b9b13d4249b11f23390d)
(k 7 12 0x8b0f393845ee321a3a057e1010673f2d4a3c20222c3c6b97d80784743464ac0523e5739158c8721c808884587c8c32722b0d00fa842e071945091686e391c28e32230d614d0c25a17cf740a510d0054561072c21a2e048721cb0868780d0030a6f2e15646cd944fdc21abe632771b))
(br 189
(br 102
(br 157
(k 7 10 0x9eda368dab60f555a39442b13db4b1472f703a7a30aa9626e12f2c3b1c8aa790a0e52ec51c5f30727a22114553c8522a381ca294ac5844528c2ebe617bc284f1e9cd8d587d28da528472db10dc6d45296123)
(k 8 14 0xc29b4a2300ca3cb88e23614d0a5610f1841772808c9dc6f840648c1997294e4745608e321491cba6805111b4a55f0f03e5ee36ae8c8da144057cddc6cfc03ca4308f9b56c4b479b00f29972c425b0c2a3a883dbaaf981e52064a4bfd5602add1f5f33e9b419479b08e57625ee0784f2b77a50da4711c3aae321588d51010f0ac3aeeba023363e203c74a4ae0023e9a1d61233b))
(k 6 11 0x4d230ac1ebf9455c641c1b1108ca245610addc042b05ee22611595c6c4725dd40acbcd1d7461234d11c5ee0960fb12ba51469a5723412d))
(br 102
(k 8 12 0x7261a56d0babf2e159e42b8d470526d30af81b454fe6c1f0e949c918be03da45d52b685d2f348aff0833b48a202322d9757cfc6c1103a47160d8742ec6914a203c20bdc4617bb3b48ce9e158e81e8a9c8882b056acbdc8a11856bb1a3b88d4404fd7cc5d1845ee0a96cc2927a048e45117ba4ac52c1e0521f391d2b926c24609751015d056034a23773b0c22f75b144392f7470c25625bac8a0793ca4612384f1154fb139a516e296117c07b87c9b68151d87e6df36229474931f29392341)
(k 7 11 0x1842f72284d0f457e12b190709c9a22288468ac20bdc7656ee020772f711e59d62f5617cbdc460ef425ef0a963b8c277ab19e46a1039de3d4401458e4170705b3b75076b6479b0e49b4a0dd348d8436ad80f279cd2861190143d1c1c86ec29a5702e6d61052341450918430ab8acec470be22ba08a722261234d2945ee508153904a6896455723412d)))))
(br 114
(br 194
(br 162
(br 180
(k 7 12 0x678a589a5e5fe0749a5f56076798f33ff0fc83ff8f3dddb0bc07ececc49a0fd8697f83581fac1d8d0f90fc81fb0781d3401c3f69e39a5f517e9deeed9481d41114c1049155c258243f5bbb65583f71a1f901c3f7ba1a7629c7b1a4b07a070fd0fcb776cb514e07a304ad48b2f8a87e8bc4bc06a840fba0387a8da12f1454d9b)
(k 7 11 0xd0ec42fe1d8840de380e3d0f4bc41a7609f74e3d13ec1f74070ac9b425e28f368a1b79a7622a381db3535fe5cca02fe6a6bfcb9496aa904d1fa70ae44ec5a8e99209410343f83959d85e29a8f365e198ac3241257362a5fcdb07a7e25fe1a0e4bfdb62a61dfcc4a46c0e424af1ec3ed80fdb17c7336b10d07396092b41a5))
(br 168
(k 7 12 0x16abfe8b3cbf8cba82fbfaff9e46c007154d757f3b2f05fe0fd34768a1a1985f3b1b1a40fb48c80f8b5f0661e0cc7c54ed34bd740d0be2f979888f2f0d1b04f2ff450020e117f1745f151a47f8902a3ebebfa01d7fb402054feea5d192f4d29)
(k 7 12 0x26d7c10cdd4ad85d136828a1a07f9b3b2f95803cae9614269c8964d5983c15070495cda097a3817a80f7c70ddb059481165e0d1f9b0bf37529a3b5704d1c97f89e1d21c0903a6d4ed9488b090b5cb0a97aa6855868125eae7607dcbfcb50e22aae1c45534bc55b8812118d0d399b4123)))
(br 189
(br 180
(k 6 11 0x526d3087c9874015b1871883475840a3db25d8b08eab9d85482a7b1f299703b16290021269f2c7ced85348b00f03d89dab82dac6443e37614d41)
(br 196
(k 6 10 0xda02c2387c3e207dfd3ccbc3d365c1d8383b070f19864ac1b88897370b01ada571903ee0e4b97cbc3b0ecda2a630d0f1b)
(br 188
(k 7 10 0x2b2a4ec077b69f522f81a221e360cb2b470f4104fa9035b61e360361fb63ee078670f0372d3c3098bf872a907e5876d2ca430a5856162cc6143df95878ec05a383b2b1b4343d040342d529e02cc4612b3acc231cb86878dcd8611872cac034ccbdc56760072b7f4741b1)
(br 156
(k 6 8 0x3dd2c6ca40c8cc8252da215051c3303cda82548a53636b601ee527203dca4db5b1b00e0f5b2b65)
(k 8 12 0x7aa41b6d00d0f611340f8d9356c069352ca4be5c4101e82b60780e9a0387bb085f75b1043d434079582b410f503e9130a68154d4100eb54d2b5b2f4704d3b6115c9b26d1401e970ab1617f4d01e075703c2f7110afe7a055fc1d35051c08eb50acd9785a9ba0f30f4b8514bfa6cbba89b2c55ea4da17808878d8a98514a6bfcb8c21d1581a4512e7e8b1866cbc615880e2f30c2bfa684d079782f0fab07a3a1587935fc269780f8d0d9b03d0d8db1414721)))))
(br 156
(k 7 9 0x2c4402db4a4746d3317ca15789c44570345f0717c043cccec17c3ca45485f272534a0c84e523b00ba73707afb284dabafaa56c6c068480b1186b180e5483c2307b18497836c3db485470d1141)
(br 180
(k 8 11 0x44c20d0f931843106948e8095083f0e0e87cc40f9486b095cec01a236a0f81fa11242ca474e40782aa11d296d26c4db687c1ee532e13c1da18b00d00a853ddb4a117c547c6e52c29a0789a0e178484da913c0d1d391f700f0903c0f0987db044120f0d04413c5e2a720e13c50cd978a98c255c04d389f9603a9c04978ad0a6bc8afdb2b86d290d0729ea74d01ddbaf06dcb4f0e4f54e1a220342c3c1b76c1f07252b16d0d4f06ddd0d0f098d41)
(br 188
(k 6 10 0xcc1a0794b689c33610677e56159d80f0cc281e520acb7360cc285f20f7296d007bf9ccd872a929611b0c2390d0fb80fdb03ca70b0d7941)
(br 196
(k 5 8 0x4717c068acfc642b5b6d03c1f83805fc4d1d8c71d8784dc70bbf05f4d0f792f97)
(br 176
(k 7 10 0x1975665cd8220fb1410d082b66105f07058b64b614d2bc0e82eafe2a40f8b4d1d904ca0729a41750ac82b64689f561a03f77e0f74b2bc5b0cd0c6b0cda282b7903ca905bca68c2753b01e0b790441e098d4110594208781eb5216d34577e185345b2b0441e09418d9b2f)
(k 7 11 0x1e3e763f8458acbcecdb06c6cd9d6a405e02619ba957030c68c8ee6db40cbd96c52610c47b4d750647603f1c324229061190f701f8f7f368a0dc8452638ec5215c1f8f377e0dc8403da534a41983c0fb3c79b792f97))))))))
(br 109
(br 194
(br 162
(k 7 11 0x114e4574a23c91d08c720be0b9b9cd288c054a737a539178a29480de94a4e5fd3412c1b4a15ebe1b9cd2a2948359ca5873d62f9d6725e178839a507b9f8a28720152c8a02bbafbfcd8d813c774b7368a4b9dcea0f96c09779b2f1143ffdb0bc1fb2ff1bacf8f13b9176ca40fa680f261fb9b233b)
(k 8 13 0x179088d34721948ced5c01b12ee00d799310a5da306c4bb9d8e81fca6a42ca5179fcba32174a10a974a47d7d365c0012fa53f4d05f4a762945c1a3f89b11442dfad75f3a52e978c801d14fcfe2f997a681141d3e94072f3b5b3b958086a40fcdaf97ad8560fcbc2c01514041d86a78eb0906914bd7c2f02e8a0597afae801453f8023f8597adaf9805f05174501070742c2780514345f17c3f370b2f9705e5d370bc2f5d3b1fc1d868873b092f5f3771b))
(br 175
(k 7 11 0x1b1f1e88c13d1cac3c009fd484724c777c930107c2eab87ed268e6583c7434642307cae1b0f5f0470f01e5207ad95227a843d1e6d140a514747fe08b4e9a3e46c2055960d5783705011b1839617c808a1010f1d77)
(br 163
(k 8 11 0xbca5ab0bdd944b0be165e07a2cd8775f5d1965e32cbc842f8f0165eef615edbcb00416a41e8a0bdc0597bc7979966582abc028a5e25203c4f0d00a2e150783a281e070371d170b07ec4f51f0d32c0aee5ee06087e82bb8080788c9e83cee1a0df9405813385979f80e196534a0090b0805cb578b5c10fa8dc370bdd7c1405dc0f11fe3a0a0e80a035e3d9845e92079520abe0287ec0501370b7f)
(k 7 12 0x7ec11b6850cd975b464084012f706e4b6bb8232c69725847417b9144f50d3f8f614897232ff1562e5ee2f3f05e5ee1907e7b2f7297f0b1fc053f4b81adaee3abe607f2111d480d3f475703f83a3ad958115743fa28a808380f1f0743e03ad44515473f0d00be16451c3c1914d481507078f802854fc640a86948e85cb82942cbc8b3608c5e28a52228470b217f614d))))
(br 180
(k 5 8 0x2ad7cc331497cdb41d47c2f06cd8a5365c70a686676ae00f621a6d41)
(br 156
(br 117
(k 7 11 0x651ba5e0755c5c1fb0d5f311c473ab28d7014845c1f609781fb0787c8434029f90516eabe7560763c525b1721e8f036a3a086c3d9c17d3dc3f40da5c7a828b83f61d209ba8d07edbec1fbab5f30746753afc5f3631f1b0d9b07ec3a23a08522a66df46c1fb0ea36fa0eb5242470a474145b2b5f37f)
(k 7 11 0x48ae43c85a93b2b15e01a91b0057da95f02114a6c4dbc9dd4be806d481a1e76da00a421a4da452c06b687805df26d2c9b0d01aea5b06efe520352be6662cc159e83a4833e0b2f7c9b0843ebe6234bf4be685470d0f4116c0799b2c0a07df27a8e106d8c1c0faf980ada66023691c4703e42755f3ab11c6bb694ed8011f152fa5f3285b4741fb479b0d19))
(k 8 13 0x26c0845c5eff0a0f8680f97cda68d8ac07dfc6c00a684283bf8dd4ab82b152563736da0347405e510b4d2157026bfaf987f4d03d522f3b9b072b0069ed782bcb1b4142c740bb301d379d7834f4159c9342c1c2b0b93d3f9445e56160e51426db6348a421a1e828e00f2f9b0d0011b28c029a2681e191b217f2885b1b076b6564d06cd8382b1d01f9b0d158d83f9b28dfc2f514d0b97)))))))))))
(br 178
(br 94
(br 117
(br 156
(br 169
(k 7 12 0x158384f3a158986e1f1f50f72158fa2b911f6e40759c3df94e011b98c56262a5729ee548a828d805892245cc4ab922c92c6e5f4a47d6487f37d131f2cc26039dc161c740de1efc27c586efb3a44953167d103167d7f31546e63d4c3829983a0e814277d074c63c1f53ebc0f8688767311d3fb09f160d71ea8d9b58c29661d7d4b11)
(br 174
(br 102
(k 7 12 0xfd83f63e07c6c3733010ccb91b4f084752ff14a75c90bed4e151d43cc7dbf421cffc9463d483f66e3fb8c87c847b75032b90f9fd8873ffa985ab31d7474079e83cc27d83cd9c0fc7a84ebaa71e0c69f67a0f54c02bf893ed1eace818fab04e298fc7c68a71f94b11)
(k 7 11 0xd994870c441be95d5431a3751d0c44b751113c4f1069e3ef1e0e83a0eae49c83258dbabe8ab75570f307ec9e2781f1e2227874220a21c87a96fd2c41d08939563fbb28dbabe8360f8e84e22ae5e60fd81fa9330010eaff0b9287311d4a9b17d1d77))
(br 129
(k 7 12 0x1587ec2798efa4eab9aa2f0093c16a4cc2d8338c8bb25030f523b46592a97d03bbf8be1624da270f20a4f56482f2f103f6be4cb029fbc3d49895c05098799115c0b0e1303e57ee13c95b2b1d)
(br 119
(k 7 10 0x10a6d891d15ce41561aea31ab8c8f6670ce530a8e9887b1d0086e49382492a247b210d07feb6292c4f7121ecbcc8f0d217d01d078906e4e0721570631fd1f03ec69207c957c4f502874056389851b0ca72190e62564b2855731556c846c3ac48fe62703cce1a4206d5eb12c95b1d2b)
(k 7 11 0xf25e1e1e41405010be1e22361fb0e4872d9585bc90fd83ff2987a91d03f407958b8470e838680f8d8682b07ec3e36c607e4340a3a2f36014740f03d6752070297bf81f1b11f967f66583f60b535601422361fb04f54f9ed1bb96114b1d4ee5b07eca6a42bcbcb79633b0c1e23d113fb1d3189)))))
(br 108
(br 165
(k 7 13 0x720e0f0bd92677e078772c0f0d4e6729787e80f3ff06cd4489a98e06667e20a0bc0c19d74d433908190410cb8c8ece9344f09d33814a31531d5b7e9798279ffd286b3e61aaf8671d191719c341b2746a3a19750392546d9d3c0fec84e51c39357313)
(br 147
(k 6 9 0x77449d0f4d69f0ac3a2c12afe6ee47850813d3b9f8c3829a86a1d25e6c321090e6480a7f6423a974703)
(br 174
(k 6 9 0x26188261a3ee10c8d8371a8f8824a946bd7b495190c4e1671025f61a1905ead6e177c9174ea192947f7087b9d5dee41dacf9605b3871d)
(k 7 13 0x3c9a13139d236708e93a053504c0ce5e35b30318c4c9c01cba6804c0a6b36ee18f56941ab8dadc2ba1341c07d34cec6263fe659341ab5828a8da481e1c80c4c4e2cc0d961dc0e743b8640cce31131d09c1d8909c3a20a381a6d18811304c3c4e09e6be507df8320a1b32ace029a898d8359d0d4143d2560406c7e559c4c74050e8054f19c744c02b18744147034d0d))))
(br 100
(br 102
(br 168
(k 6 8 0x4686e11c4d3487428ec783a0304c071f60e80c05477944e1764428e8677e1e93c44bf3589e01e540898063582f1a269a3e03f7e5074d01c3b3a03eace7a223581d6be51331)
(br 180
(k 6 9 0x1c83d3cd111412a4da8f11b694740cbfa84d0e864850c131342292b21cae4115543e8938661d35)
(br 204
(br 66
(k 8 11 0xa49d75bec0ed280a136d09ef3a4e0beebcc1983cbed3dcf40f6bec4c22deefe20141b9f701b2fb113d075bdc9d05534670a88bfabf886c87d4440ace4e815acfdcbc6b1e8271eaeb7d85e7ef1a0fa9e61f1d0cc4f0fbf13c07279c82a8f06a52196b1d9d0542743055640e98cf40d340f2786e250360349572382fb0aa4a1564f4448113f2fead9044f45415c1e7a224fbf032560d47c75ac2491d4afea3f717134fb)
(k 7 12 0x1ca2fcb643e46b078d5a34e511aba1f22e27d85f69f7f111b9e67ee078bfcee8ce72abec1ff03b3a13e517d9cb9e6fea9f601e1f7fd9f17e42a36bfe8bedfd45dcf36fb0becdf6ff26e8d63d2fb07fc012fbe107fc3ea3680b8efea0e85f61e05afb672fc2731c76740a13e57f18f))
(br 96
(k 6 9 0x9a78746a01d6b0f301d6b4fb530443b1edfab223c442b03c4dc1e2993a130f31fc775ac749d09a7d280eb7bc79cc1d2757e132bdd47)
(k 8 11 0x8f0d5a21e6298561b8f4f706b2fb0f307882b1f706ca63f1d742b06c569ee15e3d282b7509c030743f12d11b10e3a574a21cd43301874030f2b03cc0f8e8454f4574fdc7f14081b1cd29654c099b8ac551b8ba5fa4e020e7441b078721b53130a6299f98daca78065d529a203006cf4a00cdaa6b23634574064fccdaa6b24e2212806aa753b80a018dccc009388815c7d80692a626ba6a47d7)))))
(br 96
(k 8 13 0x1969d0024f1713a50d62e0ac3c1d6b238269e1e609f4a23238bb7b8079b770cd74a15a381e6b2dea9a3583c43b978e1b382387981e74a299865e20f37d1bb866e83cdadbd4742fce183c4dd07984ea6d622078826cfb879b58098829e183cdd46e83cdd51c46ae0bec5f8ffa7d84f00d2a5cbc45c6f50f4d6fe227d85f6110084d15d2a7b7d8b33d075adfc4ffc07c8edf67f175970f300c033e8039d1ff1d04e37a9acd5bf46b651101d277d0d437270301778f)
(br 48
(br 92
(k 7 11 0x270440bec846c3c0c190d4974380d0c74030c8d8282ca98880acb218e996050ce2cb588815246cc4210627a275300ccc5925c0d240fcb9022a8a93a1a682f1134350188a99088d5ca502a1e2576baea5c13405e51533c7b805672f117e056713a0526bf83c543e405015fd4725753212b)
(k 8 11 0x1868d13456d6421f22eb5c0a8980f98d632344485bd411c561f2baa50ae6a1d2906a592388cc3970f92bba97f80787caea948e03d2e5189888748e9a57029b5b0dd423291d0236b5317e42b8622621e62ea5c1ab59189d671ac329a0517e42a35b0d4cc48435ce8158e91c3e4268a98898ff81089ab8d51f56700c07e19ac542fb0bed6c315134d11eea60ac60ae2b8604e31934f4855c35050d44e62a60becf40a6b671117))
(br 66
(br 180
(k 5 8 0x1a86a050d63e2c1105e30e3a622a5044e9a0e45ca1d0c749a4efa09c5c592f57)
(br 204
(k 7 14 0x227a8d0ac9ad61f24681f2676fb022ce08989340e626df2295d574fb1700b1ea15e74573fa8884a9a9f6268141127402154d1b415fd413be8220d8281a798220da68f8e40312ab80d935263c277d0af960e89e74220d82a79acbf88061f07d3a050d44e220189cae138fa6ae8221246c4e6d4d044271e855363435856740a114f3590f92f)
(k 8 11 0x350f3750ae148563ef1e1e600c6c4e0fb9595cbd7400da23a0995c78290ac7dc0c2b252fa509c248d89d741a899583593888d45e1782213355d3109e112ff23d4bc044bfdbf41246c4eb25eba0064e2235778f0a54f0897f82711214d5dc3faae83fac7bcd2824888d90a6ab25f3fe0fa4e250621e600622051b2f4f3590d61e62f00c4e5903cc4e3cfaba11e02274271e9e1e6028364d7f52798e41b592fa57f1d7)))
(k 7 11 0x9c0535232749a0542cb93a070282fcce8bec0a2e3a09ad605170117e4ab672f9ff00a5fe3f82fb05dd2f7f10421f215c5642dea13cf4d627d88d2f1eee00309a690c691ea6f70d6ce9f633b7a978815ec9087c8b81d63cd763c47d281f78f5d7f1134d157230751f8f970f39f)))))
(br 92
(br 66
(br 127
(k 7 11 0xbfc23ab0d41240d6c6c0c6aeb6064f360af2f5248d8a76c98cbd4924e060a92a3329c2a3b8297ac7d8062749355d0552e8bf364da48d8155997a83598d9a493eb9b28f327986a0f8dc6c4e5ea1a9b4cc0a9380aaf09c0766369242074d41d6d055664e4603e6224818d85398d998c4f715275b59)
(br 151
(k 7 9 0x159e85b1583ec8140503a7ad90298c48010a93a18409389236b609c24cd8dad908491b1cd284eba060424f920e80fb205310630abceb83f37504e497918c2a3f36b61382a0549211b59)
(br 95
(k 7 10 0x67042061e5615902c7353305d1081958875d0629e22f52121c2a0e11bb9a8465b10862b2018c575b474079af24cd81ad95e4f364c49e618bfa837248187ed2807350c40d740dcbe497913692875c9aeb8a501c3a449242124ef0e3cc8ae449035b591b)
(k 7 10 0x18e2cc08e86a27b314a594903a1f035b1b027b329c042d92838d8277d1585b119747c5b590d1dc9056721584e359bdd0c5baf16f74c47413abc13adee98b8c6f2c0a93803573304e470301c466a59390ae2b3506f4a5d2044eb63671c271be4908185917a94952275b311d9d))))
(br 102
(k 8 11 0x174ac17d908d81e03c41f242b078cc07008ddf81dab03c4b2360a00c72638ed58c67401cc43c5b26309e360a27c8aa6f280846cbed357e23c1b2fbaf07d58c2acfdc7d54e4797dec81e2a221798371e4fc83eac159c8d056ac6303c543cc3583fe6f71f07b7d8270dad97fee837b8a85f921dd6fb0bed3ec5fe054031ea4bb7d85f69f61e6029fbc78ba2ae94ba420750c6a462147e5c0a81a3431dd5b1f981)
(br 48
(br 165
(k 6 10 0xe6970149a575b0726a1c9362592972dba8678f519e6d564e80b5e390543c5fc840b82e0b8af282a1b7f070217f039d015966731a503a6a0281f20f19d03014cecb315d)
(k 7 11 0x26a7d9ac04e63962041c620a3a02855350c078881881d98449c310c6cc18cd996320e06bb3673111028d8076325c360a07c1c5535243100a072e0189b52820547b67028184d65c49895c740a831d9318556534d518819383f9086467578166c0c5d00ad6b25795e0b366236b617e3ece25c149a57430e53387e95e077f053513aba210c87f2e90a38ce579b0333))
(br 72
(k 7 12 0xf6a12fb0f91788088159c0c3f4844d09c56074a056074a1350c576183c0c844d0adaa0f135aa15879081b78b7d802bfab56cc439d1969d029088deeac4d0289a05037184d437501fa5607c86f7030fd050073a6ebd8f71ee9a42fe0fa0a660e9581b138088e920d89d6c17eadd1c3501330146c8143e674ac0c0515ccccb19d020a3a4d435d)
(br 54
(k 8 11 0x1fc430741f71b2695ae8b210c9c591b2acae944d2490c353303c9a4e8140cad775c1350c4d19c0ccc56bb2e2689a0880c9a2a92728e5353941e060a00c1422ce284ae03cb81a69998e7b32efd40352849035d2fb0cc072e56420149afe029366c2b9346d645732c67051d05d350c1b2ba1f33a277944eaee1ab80209c1c5534150082a7faf0500af602846bd9c0c1ff2c2fce193afe679b2a44eb23a0166c154fcd221ff210166d646c0117db75b2054d315b)
(k 6 8 0x2689a2b2fb0029a17f82afc81e2ab6738c03e4becace32d8d828138a80a6dfc8010aa685646b74fe360a02fbc97f150f97f1))))))
(br 76
(br 188
(k 7 12 0x1355803098ff95ba4268aacc098fab4409c7d4c56c662f8dc146c132681326adcfd8cca705c4e74ac0414c5c841d41d5f12d1109fb84703269f4172b4b0ac86031aac33f13559c21d582e8979801ceb393a132b0953a9a0d53f72b172a47e6019fd95e2b00c48d82ad80507e77dba7909a051f9535b04e295b7f128d3a51eea582117149dc275b3f7311d)
(br 204
(br 72
(k 7 12 0x613027aa03ab2b2740e0a8987b03053501cc3375b2f6066a9b2f6ce01f2c07131865f6079d2b01cdd7b4d06f56f723dcbec3e40301daab67ee01ced035b0fd1ab1ea00d6c6c6f70f97f1087ab560a3a01c6fa4156ab0cd60501)
(br 82
(k 6 10 0x9d01c544d09a033a1e21a8041435ce818c7b9bd69c541307677648f73a5bd4154c9d027030eced994e268994f3a0e84f540e2a00cac033574862071d053f70131d9d0ac9a05019f)
(k 7 11 0x1300a363681e05032b138089d2b04cc46d01828537b4d07a7b2743c40a1fb4231c0c537b07c3c0331c4dc927346a4be4136a80d1e1474e306cac09959fc84915814d42715814040c1380ad9c60995934019aa4dfdb9801ce84c0a6ae927c0403a684e03ea2a4ea6358167c044d0284d0283a74627ee35462cee12749a4e9893a9805079f1d5b6f5)))
(br 196
(k 7 10 0x3316c0cac2b2489226098922b051b005039d03999aba43e8ac1f019d43efa25e60a4c4663ae8992572e018275331134563b4148e061f200c5f1c92715bead8e8d11b3449c56e30ee1fa9f97074555c80c31268f8d8620aa6938ad6c61818ac9a052f301)
(k 7 10 0xce2592562bc0a1b97e80e131f1b01cac0983ea9a2ab327010fad115a5803a3c4b44bcc4303dd0fa22b2149a2b899704d890c4dd4d1f1b5489fe67325341f9312734407896495ad8e87ee04cc9072b029798361d0622bdd134b04905158d90e2b1d9735))))
(br 68
(br 196
(br 102
(k 8 12 0x6560e8d8362b0f906c1e4e82e0a3bc203efc4f0038e3b3a00a683a0f11314e1f2078d589e019b4d5d2011b1345c179407fc4dbec098e844022aaf0d5d20b020d654151f0bf5f40e8a8ae0b3f200a024f33002051643f4f923a13a694e131c23a4f1aba4146c4d1388c7d81335748369e0d89cbf0aa9c7c0553cfc88a4809a7c8085911a702e119d13c234fb20d86d1a89e9c4454278d9b22217056f553)
(k 7 10 0xac3689c569a268ee360a0860a3a2e5ac9ecc0400e5d343a4100c033300cfa3a6a0ea3cae2ca680c9c05c4d34752d8e8010f9559b22e06573a014d403410226a1f4d4ccb600d6f44745907b86afa0f47d5c02ad83f692063603c7305032baf))
(br 180
(k 7 11 0x1649c6a278d4277d8f0d40f08a08357710db47415c60e84e13a18b6b29e0baaded343903eea5b1d0449d5ca704454350503a0a130d44e2213a6c7d87227a11041d351649dbe409f44440884e3ece1a11d0cc3a6bba22474272247764088e8b2134d1f970d)
(br 102
(k 7 11 0x5303a1b0264e9ab65ea268781140ee80f2b1524d032544c6d6c268fcbcd87a0fcbd58270dad83f647997d83f6334307dc0ce1c36a6fef52e61596f76c4156c83c4f55a0774350884f9408eeecf802d59ba37ca6e8026e8fea2a9f63f785818f04f91329c467c13088a8da0a06e7ec270a702b7acd97ec6dfddcc8109c44731b6f95359)
(k 7 12 0x224d0ac360a06130ac4e1b0acae3b622090a3a27214c602d78046d642b808233adeab638ec5421be565362b036b29a0bea6f911595771dfd80287e80aa69f011621f209d64449fab9d6f57300b3a3f70ac3fea68132b04c6e6d62b73e04d35c602cd9c762a62e056338faf0269b3a0acaeb6e3b12f3))))
(br 52
(br 188
(br 96
(k 6 9 0xc43d0d3fb03c5875e4f1ba0f1810b8450418862aa069b8e93c9c0440ebc07886b5bdd113107e4340689a78d83347748131b2745ccb4e988e89a9d02fb2dd134f2b)
(k 7 12 0x310d230c41e0f70d16fd0acffc3c356c7409cc4fdc1283d9c34444f03a6227876754c8f0cf1fba33ec8141b138acc4fdc02b383c40fa8159c0159ebec7eeaa4ea040b8e138768e3cd90788560a2e1b56057a20acdc0c741b0acb6031daf003471d01468c0c7b1ba41c0743cb1473d0443c409a0474220e8fa83f71d0523c786856137640a86e34f2f3))
(k 7 10 0xb94f1ec434f1f4d3449aae0e53c22820b60788688ac8391ad5447449c3335063961a88862265485587350509c869a0c54c050d29d2c53868fdccb538154dedbd407edec310f1677088976b3b84bcc0789885d2e842be880f14b312f11d))
(k 8 11 0x2188e8622e7739457b16c83ae5310b23a1e1a2d8340e86a98a62ef603a7feb62917e84e3e9acdac40d3baca580786909a2350d5f41113c6a27889386826d157b109c4f0ea180d270755f441d355d2f309e7b269395c9f2983a0c83a864e089abfb8b81ab3ce81a87b8e98bb9524d4b8228227a93c0a89808b2224e03dc9c010ab7a92e278f10bf53607954ffe9474110987b871d350dab))))))))
(br 113
(br 147
(br 158
(k 8 12 0x232f3d105e2f33d2a677142f701f3b3f32301fb12f70b9750f9f991e88462e0a6dd233d7b0d00fd8e888e2e4e4173bb1c52f731451d1234b05cb60281f2fb54d592cbdc08d4c1fab25e5484640d4aca280f25ac82e46a20202e455d02e922583e2f625ee3a87c8cec5b16c07212f002c3db8b97216e26444525a7e1e048702e5bcb0290f82bef625ee07cec588fdc80f3609d6ae442dc08b67f7b18723a943)
(br 165
(k 6 9 0x96832d8ba21ea41e1c2c13d07c1d8d2e884a1e956519d20ca21705ca33a289d52e451c014fc4f41787c85c173f19d5d35)
(br 151
(k 4 7 0x461a4b005a91b01001324d23b231f9743)
(br 102
(k 8 13 0x2755407d45d6140fae8b9a86e05c227e22884564d4896d294da27cbd84621528b9c8e80f2fb0f42e470503c9f23394c5f2c6d19cdaa21c8bce8baa51b48c5d1b48d4c8e22821b72d3a0280a9d5504a9ffe8d493a6b0a6db107e20a152b9345123f0b62769f21d83f8a1634e769d029a8b83e1e80f1e8fa9e88da538f9a8897b8013b0ce7a52a9d2c440b93cc7e21ea35654c17010500472e105d9c674bcb1b)
(k 8 11 0xd41ae087397065aa44ee088fcb93e0d51c60c094422a75e1831ea5ee079a8a5868d585f2e0e3c2a694478a0fe404754b5907cd167344fc4bdc25c8aa4462be446e0874b913f1a90f97b9a8a93bd7952024d9440f9aa24bdc5883e3f19bc5a54b1b7d115060d823350bd66bc1df64fb0227b89ef3ea71728a1a98a94310f5edf419aa38351702e5ee6896cfa60c38dd49122aa1ea455448710fd8735770105)))))
(br 152
(br 163
(k 7 13 0x130261a04dac0f7ed1ad1eb6306d214dba67178693606814631258b4c1e584d82c3d78e30cea21a2acbee38c68696c5ee45059532c26189d85e0fc97dd1a1a38a28bdc595b055f03b515a868555f1672c0e2cc382c4811565f59c07e5156434871143dc1451e36901)
(k 7 10 0x683dc67356901a0597db3670680b493805ca61b13961f6250e044140d8735af15221c14d65403df440f75927690ab9f0ed7ea21a3380fca0b120209c69008015113e50d0a279224fe687815305040c4e5c884297e5e48b33532c5f7530e1b5147d516967431d))
(br 157
(br 129
(k 6 9 0x2e5d17896a223b30576608d5c560e760ae7405952569d029a05eb628d89e8a24aa24a765a061e952c951634b0f52438422894ac5fdcb93484f0e13a6b59723bed231d)
(k 8 12 0x28a5c882f0bc1807170d2507409c19cd88510d04e0c3c2741e560d675a77c0502e3d69b307c181b050f4441d364e674d10f0d6709ae3df072679d17dc3c9f2374f4961c9bb121e360e4ce7a9d079ba9622118a64b1303a3923c5170d0362638c6e2489037442f519f45ac44eca39c90240a581d19eceac051b3d2c5c24717690726719d2ec4132504c3cae0f2c68b39a20dadab8229d0d068c0c38e9a2722e88c250723e47a2221755c6d4c69034e51c01ec4e4969d2baf))
(br 127
(k 7 12 0xa2362fc3b3d5307211b185fe8ddd4b04e5fe09f67b3e4b2f71783a2727c6cd9398d53cb01e4b1b05a928b8d83d7c0f03c3d07bf987a0fed1b6903b4a0e918366c898d66c3d1445d4c8e72ce1a4487a1e9ca1cd410fdb7ea165253ed9c393061c51d1530352c46868572f72f30f1baf)
(br 177
(k 7 12 0x5600851431184a560e760345ef3a2c939c80ed10f0a2b22d8b21a43230514b118a202b24e07d642880928460143970a203d2a584ad281c9674a5a90795a6804d9c35065a94404944d9672c0c4e7049a11706bc4502e0be0c8a8809bb960e96004a517bc3838029a01c041417f83f42f4a5b01a8a2f59cba90528986b382b836e8a50d41ece5859cbaf0f1b)
(k 8 13 0x10e1ea40d32cc443d4abc48e8189da19395e116a496023610cbdc532f26c2e21ce936968a561c83656010e34b2b05e60f32b2f712d44298a7520f012f134e312dc61e657060e14562560049c7092c4cacec1382e28a595899c817288987801271a65c24cb9c84a52974438e19cbfcc4831703ce30f3512b4d0141e0a22f5307079c84b1302656690f67016bc01f57125ee2f0ba597f18d03ce0f2c8d0a22e8da9011b0d73))))))
(br 115
(br 152
(br 108
(k 6 12 0xd4774401cd46d252a0ced682719c603671b0195ac02eafa3387be880c9ced00813d8b3b59ab4809552556b053533)
(k 7 11 0x6234b3a7a86a1c6a20682019380ad519c969f51196461af2d9cc4750c1180601c5cbaa474e301a085e28807ee081e5f70e5e06360763888a4806d23ea1798bf0ce38d35af04601cbb1c740376abdc21aca23497b38f8d82f76700ebc062b70e3a8752188fe1febcc1135c6a9817bb5c69fc7f2f0fd11aba2ebf979829a80cb25f4623a618180bcdfdd45eefa03692701))
(br 157
(br 108
(k 7 11 0x1ee58a365d5b29ca7f2e8b84eb587986b238ff8ba8834979e89826b07572693d356707a07affa676b3533051740b9c9a51c0c0e69d396b4907a7233c611ec41e1aba809d8b7e86c33ce8067a0fab2f3006353b00da4239a4f5c23513730cb3d33d59781d35047c10ef08d44c3503172b)
(k 8 12 0x2e8d175443d1463c3291ab8ad2c3484769036700eba07819585e1785d478f7c19d74bc2f71182fcbd50472f70268efe5e62f9dab03cc67029798ce5f020ed5c5ee3a676343b3397817adba9c69d6ad281509838073ad5211c6570d24a560e1a84ed33abafe2e19c0627c4cac7fd5605f6a66587cfdd9cbdc6a28617634fe1fc1c22e602b719eaec69fc11ab8971ee3510f3000cf63d7634fe5e6046aea62b1727a251180387a97f52faf))
(br 147
(k 8 11 0x6b5221891c14e844d47425a388c47971cc783a8851cd46898e86353f12f7096ea5d5284b1f0b23e689085e2f735a9671b7d0b2ce3d05e62f6707a6087eb5c1952026a1a85e01a90f4a91b4645c750c141c34a3aa9d10ba10a0cbb62251d352b2d428c5846513d4b037523f9521f0f3d102f72dd488c3cc0f9197e2d782e8bdc478a2e82e463e7602e5ee2d918e84487997ba388d3fe08084663ad8fdcc7532fa94357)
(k 8 12 0x2b2f32f704f8ba18eba5fc258564b0f31ff511c7961d138632f33045cae0c15c185615432f01798ea197b810da4af04188262e863afe0c44e2b0aa18a90795d797ad8df0d52cc5c65710ce9174d5fc9f25a88078ec3e77c549dd797806350066a1eee30bcc2e74bf847b107fdfc1e1e606a4aba060bab11f93b07e5fc1e2a1f30656e60963617a34464b351a4312b919868d4b27010231866ad14b0f30466a07e897980f532f1d02f3c30bc94ae7a46a582f03053672f310f1baf11))))
(br 119
(br 102
(br 127
(br 99
(k 5 7 0xf10ce27152f70bee27c8fc8ba29444a9a86c4f927b8a2b517278d)
(br 93
(k 7 12 0xf42a0eecae97981e1e20e87a0f0aa0d583651ce5041eee87a2ad903c3c48cbfc1ecf81fb20798a82a6c854f6ac1ea983cdba960787897b9ba0f309f65f613f2814fb9d07cf8a57f501e9f7b2731e0f10821e299c9ea88269036b123a41074d9813509a7f73d0429a3e03db24206b5398d)
(k 7 11 0x13ef66040649cbdc412689c8d4c236041e9f61a8f51c46ec8f54ce46cafb8b513c6c0837b80ec48797d9ea880bafec93e40dc4842727b1aa6236d48d3d4bcb08e720e8324e138753ec8c15015b33a1e85f8f9dab02a0f190f13740f11f94b2f71b205174567)))
(br 99
(br 100
(k 5 8 0xf6b5314c5c530b8d73a0f15c8d7c4d10c74361c3ae2f9a52b29c9c641b1383e3b3577)
(br 68
(k 7 11 0x5082b4f76b17c7e2e527b8646c22da8436b0ff83f27e217c6ad6df73e0befea3f26f71bec7fc56040fd89c8c0f30788864e321393e1d8fc9abba7c817b8c9de14158c9dc5ac0836e2beaa4f83c48115a3ab07f63fe0d6d4140f90f11bec5dbf39f04e1589c6484971a89c8c271ff4ac0f12af84e35775d1f917)
(k 7 10 0x1ac2faeac4541e2138d4271900f76bc95fab01f3e0ced6814fb150140f315054338a8c835138abbc7d58ce55bba7450d58787897b8178f156ce0a13ecbcc5ab5d583cc72a7daae3c560c01e702ab19152ae7427c85d6dab1f97717dc2fb1ca2a3ba7cae8676bab1f91745)))
(br 155
(br 152
(k 6 8 0x4588dab19c9f23f3da4589c1b1647e556ced228835b795174193140946268c9ea2adac1ab58ab170545081355d0d41927238d3746a06ad68d2fd235143)
(k 8 13 0x1f9452509c8c1cce84789294418bae95842a5392528451a3284e4e10892ffa52e9e958784f9ed3b68cd23591746721e624d204b6f0e768646821b6dc513b4bdca10f7950213e45fe1ed597bb3e5c49022708c27813844ea34617b8812f741b7d85ee649197f96556ced24f50816593c68050fc8ba28da7693919122114a948e971fc436b5a34bf48d450c19dfcc5f2b513ba8679b5b1446707bf99f484516582ff6cb39883e94559286242659c22a67c92f72b19))
(br 169
(k 7 11 0x2f62420b8560c3906c06392b51102d20308ce504314082e9d409fd86d7cb1018ec36ee108151783083175d0e48d041062e920d92ae80dcda597b88d7c2068e3433aea294706ee3f26b9624251015672b83015556901823a30ab625915394100d92ae8ba7446be00d2b464377ab)
(k 7 12 0x1590801f299c1e56ba13a1c565ee0d8ac0bba8a37562d798a36591da938c84eee06c56ba02b924e1b1597baf82b5d085625ee23410729a14556e6561582e5aa945ee83b13904b0bd38067b121292424eb884f4e54403f2e248609a7a1e560ab6492a120c5f7210b8157f5a33d39ab4147)))))
(br 108
(br 152
(k 6 9 0x1b06d8c8160876b1b38d89da434b3a8cd43506267ed03c6267a38922c27a30db16ced23a0cf1202af8d80a6a2701)
(k 8 11 0x1380c2f8a8be27a34d015c10b928273faad5d43a908434a2e322383845404c617d8196f715c1170f70022e608631f50fc8b8a87cb99589a135957c0a8b8d20b96288691cec98c63558a8b8d20644a6d180f5d5287ab50541cb5cb0746a1e6ea036d65f61565b98c19d0d8053d0a83eacbcc07894c6ca1b83c723a095a43a0e80cd5741d1c9b21c97d9fc80c0780cdc4ee0f08723b351547172b41))
(br 99
(k 7 13 0x270210f18d003213fb0bbf9585617b8af24cabe0173f18d277708aa11fd59c9c44570ae5e62ba597b82f34f93b83f296055345b570e1255b1c22721192b177f0447f4f903f21e6963055ca11f50a6dea230cb5819536309f21fa2f113e43e47095b7b8a86095b7b9744f97f1f9173ba28ee358b8e10f33b8d64f9174501f215d3edbdc5ceea615c0f32b6b4b5107)
(k 7 11 0x4b2251475dc0e27c5e61725813b18c86d6b2acbcc2e4089f2c748d040c959dc0300da46c864065e68e35419d0471d031141f2228544e84a8b833e2e0647fd44ac119d91c9f05ee762a6a17624465b1d570743))))
(br 121
(br 107
(br 99
(k 7 12 0x2b0551e0a879ab81a1e20681e1dac4baae2b91979a7d8560562a2e6b060156c0d82bb89a09c56590f9c90ac9aca034942f1051b150ac9a0361ee196f705174500f32fb1503f1c57054ac9a054f90144d2b814542983f415dc6c5703c4ac9a14c1fa9f20a2efe15c3cc570bc5bd4530d0ae321e62a0f1c6360f138c9a3e57170bee1a057751)
(k 7 11 0xdf18ac03cd47a41b3a5472c0becd43c4ac15c57a2c60231f92fb1f35330d06a1a4d0d4ae0c0d034d41a8e91864a1f4512351ba938c1d057706c561f5e15d04562b99845288683b235710f521a48d04151910e6aa977051d43))
(k 8 13 0x2180f2f3a328e849d6f89a6328d182f7179f330f43d31878c617b87a463a1998c3e041d17ba3414343b833d0e08781a77051b0218d61c8c14699d0141a8280a1b0eee3a14a1e560b21e1e608f14865e6ae0477e3671e74747132c3d8c34cebc0d06c822b0f274023483456820516b9d00ca80a2d73b472ba2ee3a1aa3cc50083e07e41e6d63d47e88e87a6a1a274741e56664d83))
(br 109
(br 126
(k 7 10 0x1e215010782b2ff748053429bf9142b138151d431146ae95f2ff28c1bcb28404a12189c540da28d5d22280afe51015f171d23f809580a815fc046c0145e247a270edba051828a7f15431d5b0861515a882b15748268ec3f43c40a15017f7307)
(k 7 11 0xd144a28ebba7a81fb770bc304d44b391d12c6d1446bc772d8eefe0d93a560da7422a65e3041c258d82e5f271107ec0ab0624745d2c8dbba28083a05444021e207ec04368c8e8ce1511ab096271116c741d03c4448cbfc038ff8440a879808d62e01c67a71d2ac040aa5888fca289a06d9c446597e4e4066ad0e73ca008a72ff1aeace54e74bc343b8db2c0d455dc153a4d83))
(k 7 12 0x601a083256478345606b82ca1a8ba0ce80d69304aca10c1152b07069dc04670080e0d01fa4a192f150d62aee0a360ad961c8ae750433e8bb8e8030700fc603730192be301a0a680a00434c130724af441591efc2b050333)))))))
(br 100
(br 152
(br 169
(br 102
(k 7 12 0x4e814cc054e8e802ac8d88b7f52252a87591d0ec115567476fea1f049758559334f0160a27a74cc64a5d2b0a10c161c7457838072e87ccc44f2c281e23d30f942f0e0277c21655485370e1454f1f1363e1c6ba1e2278ff093685591b0595536ae83f36060053ca95c955ac5d174cc14299cb1eb20f10738c8701a73b0922c061b1c32243a2795163a2ae8c12013b13)
(k 7 12 0x7d3ccc4a85888330b0663e1a6e68c87660589c787f0b20ceb0bd50051e4517067b3434182e2c04487d616831145e14143480802339781c0a8621899aaeb05c1427e89fbae9e60049fbae455d2549fb371e1207c942c97a87a3f8629924eb4fdd50b03124011ac52590901692fe360590c74766211b5ea3b31742c87e6cba929509e3))
(br 161
(k 7 12 0x1dd12180934ba823a213034bad982c263a868b8f1a4460ebe8438480877440b43074c9468083a3b4f130d0231d2f82292b200877448662004d2861310eca2c9cda42ca49860222124d83a0e808470c0108aa80211370b03)
(k 8 11 0x1664f23438b01b12622248b4fd05031a207c2c0ccc8b1c28610e2c4c343703624c48b4d8432502e3c1aba063b2e00c13d670e3b528608822138b1ae058e846940c1da786bc3d28e86e881663e47b7556c53cf478d04eb0a90fbae1be8a7090bd3c1999d3d14341b8481812348229206048289e7097d72021a2644896920be3c243b14a285e1a0692c4f00a2ac9885c898689e45068babe13d75a404691629e65d014d627889721fa79b4909e31b)))
(br 102
(br 121
(br 134
(k 5 8 0xd92113190192b134117d0a294d91a1723d1a33625d2342e19211b)
(br 99
(k 8 13 0x3cd1a2a46a3a2c8d8272304fae23598f59106f715c30230b838aafb87ac327da9a3461a352eb2450f301eda271e8192fb68263e059382e0e2a1fc4f48a1e71fca2b8235733c500a36325f4371f1d268672b8d8ac09d8938c80f0f13142b3e8e8bfa1d1f15c5f22b0565f70e4d373d14c175f703c3c43d0781b5fd1f8f0733210ac8e9711a36975905c7f907c8788269e83d7dc1285dfe43c41715d8a15879e8261e29f6a60da364d5902b17134fb8d2173)
(k 7 11 0x7170cc54339d03e660761e9d334f09d3305908e83a07c1d3a666a7a0e836120121e23d6307b3a9e678a0cd8c1e828160e3a8651a048101cec5436a0a38212b0ac174f8452fd2343191d027155f4f13)))
(br 117
(br 184
(br 99
(k 7 10 0x4dbeb798222c46e252a399f30e4370458c5f1aa7b8d8720aa9e675917d27d701fe5508e8aa290f93918311b43c4d1f1d1546a1f9a46a44f317c8f8dc6c0c9f991a0f147b0e446e4e4226cea211f0be9a1e21dd48d218597)
(k 8 13 0x2e4cd3c871d00f1f1b2090a3a1c8749c44438e4677e051f40524455250a226a0149e6627a5c61b193a687d81028ea181080a9ee366a1b4e42fe9e84253bf01f4f7956b1b4f03d27530034113c687a4f720a9df83d01a086c4f862fc7a365f8f5024e0792c42831e30f641b0f0f11101e204442df69d3f30842197857fb07c06856d09c0341a31d1301e3584839279d2f0f450878494f73d1b0671f52f1eb0c9c443385444728643c4cec39d1d31))
(br 157
(k 7 11 0x11c149d4f330149e9a1d43344392503d0b87a7807c4c88e9121197a925a222ba03ce41b1c873625f85c3d3c68d89a21e234a618394f13446c461d2872220d8e53f640b9e80a2205cf53c3c84a5113631e00cac91529c928a5489c89139b10dd6d8f0f214713)
(k 8 12 0x446a43021971388856274f1a898113121819259383256260231e08804849c0f494038f110984a21011b0724e1f5746cd4a53dc174463590be93872d14f05e4f2743039728093cac0a888c308c175190c7be809384e138e4a4323a260195c6a09958392f0e4040fa878b0c449c3719c640b86e1e2c32125c724a6185fece17a8e7963ca474c674b911607909987c1b1388e8827a52ea5c079b8224d3d139084bdcf29cc13e480612426a06d92421388e88087300c849c1f1d4363)))
(br 111
(br 157
(k 6 12 0x279ac5d1ac8c7c5d0948cec0f0e7ac9503e2c0639a50720f8951f52f93b07a99ac8c019ca3e284e039d8a71f034300c12c42731e8eab015394b0e48c6d0f4f13)
(br 103
(k 6 8 0x5918a461e22e98a4206ae529b40f0f10cc0cac5904659015f02353c50e4c43eac81e24655a3c3959b1011102262431927)
(br 85
(k 6 12 0xbe36019588c38c023e3627124eb5590895cc01c3f64a230162af80713808c8a88ae34b1251e1b0087807890808eb6b3fd8d6075f745748c57197f90601eb0431ea7f95f78f17)
(br 49
(k 7 11 0xcc320f2b0462219270464e4a924463e718564ae60957425a511af98a663a4ac4e3276314ba972288401aea949419e31b064212327290dd8a3501ce624a547cbe74a58721e1f99d26e323603b5515112585e01192759)
(k 7 11 0x1c6238d04e02629d29a0046c278095839284e462a0f023454f74a58371b138371b13aa83e62ab80236004549fac276d593146a333a464c51125c1f139182719430732e138d48c322614f4bd60b9760c3a92cb8d1272301719d84b0c8d89d0a1190c0c9380f5897196d596fb)))))
(br 119
(br 157
(br 93
(k 7 11 0x46f49d27480f8f4681e7a8f1201b48552487d342507818473f914a4a231d8b3903a9a364b13d47390428e1e563fe09239e508b39d9819d074b152884e4f40c87425398b03e3a9a4603b167220c3d21472b0fab)
(k 8 13 0xe9278793b0788849e907fc9f2d903cdd29eaa23a0db41ff11d3c5c52aac75d23647b362212ac41e9da4a3afc9c801928841c8e93e9426ceaeec81245473364aa513d74ec0f4e51c151ed5ba49f6204a213d1ff0e81c97dd2a7879586d891644272117b23d891cb4a5d10958ba2111917122b03e8b232c9c8ff8e81e079fd83f3390e9a566ac0cf292c2fd21380f5fd90e4f4472c1e85cbec9d0bcf8aa17e313c6d1d2343))
(br 103
(k 6 10 0x49ca52957d4472506b53012550e018e43d0f3fbab212b04e72220e8860850c049c14dcb4a02563203cac0e4322a2201275f)
(br 49
(k 6 8 0x107c0f91939c869164e46c10a4938e317494ecadcc749d24a2e233a52c010f5f002591b08c109c8420aace5888049ce92b19)
(k 7 12 0x4b88e34a3398566d518c9e83d0897e3c2f95d1878567188d5546960d89c06f125fcb008daa8493983f98ea18c9e83db417c0787888cba689e8d64e34b9d24f5f0811d430ff8544b88c423b963207a722a13e58882b02e0306344e52e941741aeb8c5d0644a850bbacb802550b919d8970100236aa138541388846111dcb04e35214b84e4602ff603dcc23196d596fb))))
(br 157
(k 7 11 0x7a7607d0d369c1d0d85c97d9e998281c9d9e9c643e510c0f3e34b072945399e3c17d99ccc727b6219c2aa39c8a9280547ccf148c449510d343a6284dd933a199859d7344435d087aeb33e233b0f46a2ae29cce83beb0f)
(br 147
(k 7 13 0xc636ce83e0146e97141b48e5d0c05ca50ff29194e1e7629c0e1fe536aa4570f5930c3511567954a2cb6ce808351127b85d588085411d89d4bb1e4bc28460fd8e880fd8e8a7b9d86a64b95721587e8b1839c50df446b3a1246c1b13b52299dab8370aff6078becb19f118ae5883c7f324a7ecee1c9adf7d66d0930a07f512493b574f7593d)
(k 7 10 0x2743ce9c843ac808d89d391594e864e80a683c028d80e188569543a700a683c2182b5d4a80a682fd674d94cd613809cceaf8e31b1381e1b06da59c164f46ebc0b83c549d672fc1d152759e6c150b2767aa6473911)))))))
(br 82
(br 144
(k 6 8 0xbe07c841b928641490a48884825212f812e656054860e1332c62ca86a0e2a430ba7eeeba3b341)
(br 204
(br 157
(k 7 12 0xcf6600ece0c1603e66390184a280787c95cfdca6097b0d24a8e55c470309c50644d479c88a8f2fb09a1f33e00f82630f90561f29a0a80a87c93ecaf041bd43e49f62ac6007463f95826fe400e8ce4121a81f3a561f23ff1f0603e4ac319fb83183a7da9ab81fdd4c3e53ed34630ffc7858981d09c58ac19cbecc2631848181d0b09c24264f4d43)
(br 117
(k 8 13 0x2b9c29a2b2fc0a110ae03530071bd6021c20a3a159864f274d4300a3a110270108a983ac13f79d1d6020ae0bf98bfc8220573e53758180822077049a112f13f89a1d9d310563a0e93d350c7f39457c13f715d4dba0634921a68ae7c0d8ae4e9a2b530f9134fb1826207fdbcc1b0242a4e2b0f913025c21fc5e26243c3eb8f03384a747fc17d87c979861589e080ac30d81f50f913633f715c2b47537b)
(k 7 10 0xae0c1598c4c24862184e430909c56262695c57c202056023670a684c1202415014d03f8087c8995802ae0ee609c24939888f9d35067631bc5091100faa4d4046743b302b26f082b2ba9ce80a784e9589f1e6ac5830042b8de28032b350933)))
(br 176
(k 7 12 0x158584184b91012b35629984d188ad3ec94198098a121d4d42c010746a2b0b088cc13414b18a660ac3512c58e44d8a83071e082122b8ac859b0add42cfddec1d1c8122215f1420e153cd365d35331060d4063ed5091f70390935754145)
(br 168
(k 7 11 0x71e52250491f9b8504a064491f319b85032ea278cc09032ea0092988887c84a0187e6c0988bac2a28024f0040e3331406221201e7fe3e07c1c3511086df616ea960ac2c1f356280c158592c1c7b7e862002124e8587c80b5d4fb250859b10dd42c13886c51f75098f00fba87c8480f81e1f750f93f70b7b2f)
(br 180
(k 6 12 0x9c6a5f15c7d35333144a354109433350d49c3d814330590766090e44e3e2c9a820667fe8a039c509457557650868257166ce1ab14263c0733aa616097b2f)
(br 188
(k 7 11 0xbe0209cc42d463304cac10e5e86820181149311b0135f21c03d709a0b295928c5090442f0ea185843270d81debb295808160586c132b4f0ac04218598a434f18a3627110663621938ac05bf4629c93a020e4562615a185b2a5813ce42c8226c5838f0434f41056ea314925f1b104e4209c958fbb284362af98a660046c2539116fd45)
(k 6 15 0xc46c5620c6c03810c022a0e76329e40dcc13018bd075c6fd832b0f906a2b0b57244074d42c35336fd8f0048d8d44494104d4564a159ff8fb835116fd45)))))))
(br 92
(br 117
(br 104
(k 7 10 0x2b9180a09b461f37e7f6f309ee6b09eb196820d8574f321590cb414d2b91a984d15908ae4d2300c9a9715c9a460e8066e078761c360da690accf9820309c0ee081dc103012df64e42b201806752597c3)
(br 129
(k 6 9 0xa03759212709014cc2b61a3c2bcb028e84208504745607fac030747f7e5c0aa8ce7568f155bec3210043a5d1545421c359274d)
(k 8 11 0x7f9fbf0b27215c1b317e59674799867596aa3c443fa98ebabc31d65d108ff2e073e25dfe3c479082f15300a363e93848ae4d0199f5836048449c270cc13d60610ab83a19d4836971f2f80f91832425ea4e9b3e0cc532111ab8a11f2f82a4e9bbeb20208824075ad4e740da986b2709590427ee5313aa71e0484f73f74795928a51d1384f8209cfdca69200c6c21270959c331)))
(br 111
(k 7 13 0x25d723885c65662b8c1997f5c42b2362c90e4d0190a084362a091820eb86642b2e31ec4113a1b8c641054dec0115ded1f3ee9238d38c9f253157ce309c8c4417c6e364793ac84e86e319006b2ab35c471e08f3b25034341150822081bd8c447ab92a032ba0e28784fc793813a1a68c49711886c59f8f5f021037b3163ccc4fbd8590338bc52300daa0f219f8f419d)
(k 7 12 0x8f9d01eb3d6be330100ea6c511e0ef61589a2b5f046769d03e374d5933010cc20cea6a1cfa78e3150ac2a15cfa19c75e09c04448f6f9ec042593ddf57c502357c52a4d411abac8088b2354a1998f607b3e42238f19cae08c42af8bbe072dfcfc7996cf1602aa40c339295a184a12cd8a31914615dd2521e341b3)))
(br 182
(br 144
(k 3 4 0x4ee908dd2141)
(br 158
(k 5 9 0x255d2c8021edd631530b1fe41f72f11ec621649a16070153df0ac49599f21)
(br 60
(k 7 10 0xc37502e6eacd511256757b12a3a942b0053e9e3190424619789fcc421a68c3518e6449a5630e5c0c2c84010241716084240f8d66cd509f0c842c0c2367c27c3010053c2109d0c0fe181f331b2e49c042d340082d4daa048440886a12360425ea4911270bc33159)
(k 7 11 0x20e944b5930c2b9f210abd56180b2b26cf909ae2125acb7a80f198442459165743da684e62189ed82132b210b418188fb909645d2c8798123d884cc210711c4216a7be2ca5c0b03026255d4b964070884e3dcb9642c85340b098030b0392a952e03841130b212b9f0f9))))
(br 62
(br 117
(k 8 15 0x294083a51183f2e9b3e2625d350c1d65c47bec331ab0eaba0ed295c022baa57945e198e8812e1e221d25d3e7d86011864e9743005d5341d08b4411ef8093e26ae1ab543ac96223612c449c045d744770cc56403ea26c6fe22311c04844d5d7ac09b04f60c09aa8566e21b453c15cd48bd17f15d15c8c1f97056061b95cd42b81e882b130ad0c37d1a513cc345becffd2d640f0fcbb7e84e13ab82213846ae4e9580e885cacbe982113d35218561395c442b3909c192b8b13759f8f)
(br 127
(k 6 10 0x8759ec7cfb8c976623dc75e9e15e74463580f57162b24f864e83e3c041d67e3c2357c504e13ab24e738662e309)
(br 147
(k 7 11 0x8a6a2e8e16180d2e8958869a08e124fc51a2461c25fdf7559015720cc511c0ebaab9ed98350104716032be28488b2315d742ba502cd89e83f04a59d10c5608ced3a035668a94572365754f8f)
(k 7 12 0x1d2314249e2a004242604876029e96188043c2b13456ea1367d3c1e5702b432b8e9a259056d6571370b7c048ee91907013450131d03d3e9744ac04756124f434d0b33e0d5677d5c4f2388cb3af18a5d35ceab33e628d48c244f1a84d8b071e0cb1f3db312c4c32d727b661329e341))))
(br 52
(br 212
(k 8 14 0x2b998481d028581d0c075141cc40703ace1611c1c16a6f623c8a0e330099d451560f09eb04612838f41019c9e75142444305efaca6086c60d8d567aeac1111a0c5900a661135eb8f0bd5062965790c9e21848479c84a0c4d047b1e824219ea7998671884888264300af04544c19e09ac1827198750fae3c2b529d68f97252bc221c846952fa21f4cc2b88e88974d2b8989a1d430eb298d82a4e2209623a23a62b20ccd43a15857d68e0e43e25eb977b0bc3)
(k 7 12 0x11402c748ded4c22816412311697af540394f30beb7b001a7e8064a9e6828a97114aeba00c6236059580bab04d14ebd141a5c302409b160d05420708a9709111741da51182b18d2f588b13074c60c2e3c1ac24622b83a2822838f6166a058eee88a310311d237b5313c8f13e944f00c25650457048593d4f3312f1e7b0ae9e0fa069e66a218eac85e181341e929))
(br 42
(br 202
(k 7 12 0x311d02c04b2e90c40b02c02859890816f63ae9dd0c405bd8e8310700c2c054f7c21a0c788f2c80ccc09098278f4f0c4060193808eb10ac87b033312fca4b89c850c742c4500c09059a89e3c450028b1f4a00f31018d89c243e80c6c7d270b5911c3)
(k 8 14 0x30d1e024f0249e21826091ff0863146bd641c784ead587b091350d3dac3d2184c4d1ff09bab5796822787ec028ad1f66688573e9e7a158126a15826af54cc188ff83d53016a8ebd127514f73e279c25904cac063c1c09a0521433d8e813a68ad4c047b0267a3d8395cf82b014d6af54279a189431294af442b09bd72ef609c044d09df475670c2b09c3603999a84d1c84d053c4e958424e9c938093a1337b87221271e93a2b9f1d8f0b))
(k 6 7 0x275ac5971838e9cb8d114f63174ee84b418f09c0915dad96820374a422b80d64cc4504e12420c42427015911c3)))))))))
(br 76
(br 108
(br 82
(k 8 11 0xcc0ac1c66c60b0ac2b03b37b004cb4e9dc74c4692f806820199e2882008ee3a5ea26882424749036277720b48f618c0242325f04a85528ce423a26a3858392e8e8275fce94749d632107f56a0ff8f6751d04ac4c0b19804348ec7bc12b0711e7a0f5a57f40102c66f65f600867560ac2c66f61e8063f06cc7700c2e8e8e4ad04161ed9c7b1e958ba8b06ec50f30f701c799ce8ee3b82a169223ddda40e5cc2c07cdb8061547412b1335)
(br 152
(k 6 10 0xd10d6268a0024e4103dcd418d883dc7747540d43a7a0280e88d11d31c30031b01112620c6bf4474330fc80a3191014635e8b358f2cc0b1be9)
(br 117
(k 6 11 0xd5cc4c558280ba2079341d053111dec0a9a87426d5b4604c627aa098621589a385e64e898ea60979bd8c4741ec1d31b3c10cefd3a0e86c1d310501415310c4ac4cd70c1be9)
(k 7 15 0x17487bdf733a4e9cb09e8ce101026ea56008d5d2be74b9838671a68c5e63391e7b976609a7c89ae1099123900292c7b726b66d23dba41798eba43935132b5fd047d18798bceceaec4348e8673d3db8ecc71b48e44e047b6281d2b13748da083d8f6d13dd506a57866280e9d358fe107a2a4f4af0c1565e67a0baa00f87fdd41ee7a6ade60f38fb300b8a35df33))))
(br 98
(br 117
(br 156
(k 7 11 0x35eb3126cea07dceb92260ac668e1d43026ea1b00aea6619b789ac780515a18fa8f13075c1eb27d86a39218e753563ac798908198ad0ede29fa9b07ec47c902e8f12199aba85e60ef581debc944ad81303adea0aa603a86a90504c0ea97d2f316d1e6198d47dfac85ec588e80477310862cb13b83635757dd1)
(br 204
(k 8 12 0x3d83aa4862f0cc5c3adec0d6c1d079c610e043f71798b81ce8661ad583d21979c08e90750cbcdd61a9fb8b82847816042e063913410b2015b05e3cce1ee747b13030753a13312700a2ad1014cc33bd826c62f00ad870808398c735905e63fe3996d4c4c7f4e31cc5e5b313f71b0351d07802667e23900667921a83c3aded6c74e91b1d6f601330510c633a37987fb172f30668c1ceac67179d12ae65b313f7132b)
(k 7 12 0xb606c62960dadacb8c2f37582b470568ebeb1e138b6621596c4c23a582b2f3ab43851633e6b206c560201e5582979c284b0f2fd1547dc77441be9a50bcd1e5916f45c6ba2682636036b2625e2685b59017446c56020314d896495a38560de747f340aac14cc158986e3f7051b3575)))
(k 7 11 0xaf008e90be3505078083ef80719bd89d3327c1d0c9d1ec3ebc0dbb836028b83c1a82bb8380f09464100462ee0553e86a306a8e9612c6345170107131edc63d82f2b10f523a86b627a84f460ea18c8016897b8d51e0d85897985cbdcd414352b331a27a029ab7d5e0e8155602c09be029798ba180284c5e8f8d04478bcc55828d71f3e864f50c51e1ac5e66a0a02e377b3))
(br 104
(br 117
(br 156
(k 6 10 0xea5b051d1d40fd052f0142d8e98a986f37d09cac0e87efacc70c31b38b665a7484354eba958b60a6c8154c6c814deeff6962151c7d9b2156c1e863835207318da0705210fd17)
(br 204
(k 7 13 0x531b0269e8154652de62f3134bc1d0146d6c1d0da9ef843198fc826b1accbc3f43756dbd7ac33158061d138af1c2b198d8862b5198b798dd4eacc1fbeb0313a4e067921f3825627765ba0af2436c69ae32f3c301b06c14c61ff5b274736319c14ac63029987e93a33e584da1d9057921301c064323fc4d358c1b16d4e192b1343a861a89a37b9f8819982979996d90deae66f3055317)
(k 6 11 0x5cde64287ecb8170fd29ad84306d6c74a62d85610d34c92b28cc65c315beb04e560ae24869a5e78606a564325cb8d91f90568e5e6535b1775)))
(k 7 12 0xe91463bba0e208015b007012f300514218fc8014b8fc91dfed2dd4422e262bcaf00d087a67864ea8400a98381d9d0845ee7a67be01d410382a28ea2b97b8662f70fd22814045f8415e429d002de62f33d33c300ade61e998425bcb18207e9bccf4840fd2f7011d4070d86a476f72f74b17b3))
(br 96
(k 8 13 0x41a5172046ca39c63f27491e940047e5151eea2e0e01404e900149475bdd0c4713748b839d200a3dd2bfa74c0826e9179d0b02c0e731799a206c6a1f9758f770011b0fd294ee005d46e3cbc250bd677c1307e402a19787e815d3ec2f0fd07430985e024a005d63c5ecc7497c0d80ba41c008d91245128e8ea6aee06c6a608152e3a4a17b805238bdd65e3dd2162e3a80e228d8add21da5df31)
(k 6 11 0x860ae30713418e424e9a86e39d02b92e5b0fd170cead0dc73a0ac0a0ad6d5d0c058df183854aba1964257185635050b01b3)))))
(br 108
(br 169
(br 147
(k 7 12 0x34a56c6453d8a6492b3a3a13e3370e04c88f83a550264409d50247c1ee081db3bf4e98a131f1601cc60ed8c0e03c20ec053c0f118db20e121a18209914f274126e2444b82bf0916fd5d176c67474ac5f9e8ee5d0903)
(k 8 12 0x8e00c843f4031d929ecac0ec1c031d899580242656ba4a361a04cac09a48121303928daf801382f7662b390f40e091b30474318d8741cb99589858261c848b3390eb383b0701c47390907425239c83487b838a898696611cec1c55154488aa39d812cdac454e44c589767412ac7044c74ac1280fecf99295cd8d235cb787252b5d034106913672cc953489d18d2310259b1b0e8ec340602114343f11d988259b030977))
(br 149
(k 7 10 0x742713062726900c3b31090c6f61c8424e1bab0d7303c723483dc9d7c0f704f390d2f71221f47c581fe10d01cb842690c61ee1a36660bead2360253ce48f8b08e120611ed612108e82646a3c253c0810f73923130d2d613560b5ab2139470d41)
(br 119
(br 157
(k 7 10 0x6927084e4390488ed20618e8c1c9084a68691c8e85f6d90aa784d928b5ab2139470d116391d3281f26ae0983560dc9e1fa6093d3ed57624201204d592b484a3a6504b3e601b990ae84907f7561e306756b62426ca454ab52501e7f63703472b)
(k 8 11 0x920e0b0630ae48faf822d9c365c390b2241d5a62e5ddc742f8482163006248dc858c242c0900da5dc058e8ce9f4f0be7e2e10be7612887843c404346c18c242a1613c24d2ee02c749e2ac5404340b3b81802008c81c1d01f0ca697a83292c616424e1d48b251d22ccb4a09dc20e13acee11d0086908f600ed2ba472500aaffa6b18c6c103e7841c1b356cf3a05407843485cc655f2b))
(k 7 12 0x1059c4100596661a199580741107642683b1858660781cac9bc20ce3a0f279527a27b841caecc4d0740b4d2f11dcec4eb98ec17858781232d3c04bbbc9788c15a849f884f5f02402ee76362742cee3a4a6239812ee0271597884a74bc8e4e8e8581987d8c244d8f858660266d051dec09158691b084ba56277316a5666770103))))
(br 92
(br 117
(br 104
(k 7 10 0xc603f4840f9f4d4bdc1bdf752c3ff0253a4d210fd6f16fb16c07473ba961ca99197f8339fb94c0fd97211180533cf8279d5309c18ce98f043f4bdeac0dad8ac19e081e07dfa0c380f410fdc2fb0fd63b918c1831eab61fa0f410500c274f70270fdc36300d0409c0d6dc6361209c24033312c31531d04e6a03399d9b)
(k 7 11 0xae0e17881d2b0ba6a27039d0108382050425d279d1e42127208480a02a0842ae6601c14740100c55019384885018849e75350c09029d6013b2059b4b2f103a2ff4b9d31011028521f099b1be3))
(br 111
(br 196
(k 6 9 0x20c7d99e3cd90418fc50f345021271abe86b35107163c3f412833014ae0e3fa8a6a00d050c7d01e2032557c5df)
(br 64
(k 6 10 0xc48a20f5c7d804269ad0d8a0ae944635d7cbdcee621fa52f183308c428201351050c199059f15c7be04eeb2e19c7e33e35c7ff821fa5ee237b)
(br 220
(k 7 13 0xb7838a0e71411889a849110665c21229ed6c0c9c21cfc40c508190cec1e443420643191edcc1a9daf80335332b0570fd0a15b034547e280a10e1f3c87ead81a18060ceb6070e0196f0ded04138181fa8f3571bb84912988d43924a5c2b92b0a1fa2ba2ade2807d9c0d6dec77e31b)
(k 7 11 0x10e1421a5c798a8b4a178835330d9f888a0fd3db19080262846861fa086ea0e69427628d48dbc52e3c09dd4660727cde60fd6f12f711bdb7d83ff4304a7ff8a094413ffc571918395f509c25438d8acffdaf4a0721bc5453d85ee23257502b5b12a3cc545a50c51e1d4773ff350fa678a8a5eedfa006861fa0d43f63c138035b2b43104af8a0cd1c4677354516c46f6e36f12ff))))
(br 115
(k 7 11 0x38c54ce0feae53b0709e74042ae9f60e0830eabc17b9f054e0c5905ed9d0c38e6c20a1ae8e39dabdfa3136668f1883533cdbd80fd529d45715b78b7d8872b1991e0fd10e1fa6e83f5ed6c468247bbcda1a5866290a9431a45487e6e1cd4cc27113f10465d35046ae86138884eee7618a7a4f339d01)
(k 7 12 0x2740411cd9ec1ff97f88c85a50166f140393a0533450ae0533c5df077121597cee02999a82a4ed3afa4e8465d3b5733c50102a962bf2840a294856f2729d83b15838150407e82bb8e94e4e8140411a5a0a682e9dab92e9a0770fd9b4b0533434f))))
(br 102
(br 84
(br 121
(k 8 14 0x987d400d94808cb7bbfd82809633f70a57fb158f012056300e336f70faa7ee9ca1f517d82a0a97d8f94a217d002ea763f20041f353310c098c808e98a0990b8c5f746808670640414e90927c3f20fc8089c7a8dcd84f0382fb1f97482c7a8350e91b8dfd427849c60a9799962fb0a8fc838f8ce0df183f2ea27837d34a0747e5d246265fe00a3f23a0d817d8f83999a837d22385fed94f8553dd211e2a9f63fcafb80803db86d041b771f9135d)
(br 111
(br 64
(k 7 11 0x72be330ac4e749c8c8be389ac7c27193b9d8d67f502fb1f905402ff6d63ec601f90107ec55fd5ae740284de7ce7a8ef3ffb23389ea8fb33ecdfcc68a93fcec8358fb3fcbfaea84fd91b21531bfa99dac0aff67e238814d6d541)
(br 196
(k 7 12 0x3511e1ac3e4ff6bee6ac6094d44402104951c3516a1f8839a8898c9d01217484f53571876271a918661a839286a01770031f00f6e766a8201cd5c67489c0fd8f9a9186a5707ecd9071f2500a1db5dbbbb181f56b9d1f9)
(k 7 12 0xa78763ea0c80a765f63f20042a1b3b8fc821b146a3f2d65f6c60dd1f56f31fbc79f884f1af587eedfa1d6027e24106d8c85d20a86c1ab8c6d8c030898a9e119aa08fc89e6b0864697dd3e404d9113acbee9e7e217dd3d045f71fec27c9c7b2ff6bee36c7beb362780bd23742b1f3a01c7e5040509eae31bd918a46e38f632ff)))
(k 7 11 0x27a844fc53a0152ff1f92309d35153907e4331c81cbfcbec3300f282a6599805c41106c660d88b1835113f106639350d5f4633ace9e0fb88c1c87b889850fbd285f64321ab102862b0bece66c71e590c56ba10c15ba17c870221f285f21c09bacf1eb360088601e505fd6c88bfdb3ae8d98d1b2ff6cf567e2047395f90090e04138adfed562ff679d13)))
(br 156
(br 109
(k 7 10 0xcd58049e1383e251b09c73163b114f702495110ec589753ec44d40f126d3ec9beb2504402390029e1c8762c5a8e4443f7364a0ec24006d66c76226b567e217f83c40c8e8015f1ce281d1135ab9d)
(k 8 12 0x2df6ab2ad8dc21c8ec1b1dcd8023187d5a782acccbecce9e198660a0e888588db10b121eb7f901ff090f146858849db87ae3c34a74769e02a0f7e0dccc3b3a110b4fb274b73b07c3fe270907d3a0eb185d5808660040e67c25f8360a160d80e6fd8f501dbed5612f66a0cc0461d587444aaf2ce53389c5444029e9976a32dbdc9d162215bb3e5d583b088f8aa7d99a780200bfc80f1011cc79ec199192a17cec7fc4e0239ab09c5))
(br 68
(br 196
(k 8 12 0x3305824d41a91a5c8e1386a463bcb8fc8986a0ee272f311898fc80b35074120748d3d0c491580349350ee3a248ecd75c3b87cd48c4ead7d44b8083a0927a18b50ec77979ff1f90d4560d524019a874af5c462f87cef2f56264a01422160666a120880c2c04028e8246d138cc3a9e863846c1be64406e6560f802ab732700c1d0193816365a80cad044c840142c3b9257c44925131be9)
(br 204
(br 64
(k 6 9 0x5f601339f898a434109cb5139f881e33a21a084805008187a1e829a83a86160e44e2240b2c13c0b38163933a7b8c82fb0096ace320d8ac4e167e219c6427739d16a5f60649c1f39234113)
(k 7 11 0x158e44c391984872098e858394f0e44e27961044e1208c024e2b1cc3272260e50456270e9342cbd47b07a56261e07402110b00206b5090223a1b0da3a1b3f1314e43911f2e363e9e0d8721b0e9e80b1d159040c8fb5139b13a02e9088f6e90909c27159f884f3a08ba5044c139f8a7443099ed053c190ac3ce90a95b2b1380a686a6600ab5015b1be1b1))
(k 7 11 0x4f8a131a81d9b25074413b9ab788fcc7813b7da6d623f2f6e90d43ae5408337132c4d08a08fc4c59d670ec053c13b1604394f71026a7e240ce825713b06a390f70e495044c0ecd49c254109ab)))
(br 60
(k 7 12 0x136160046c013904e28268142c7413a68cc13b788ea7a181ca7804229ee3f131086122246c41390029a1d19a1a787602c7412113f131ab09e9f61f90023d3303a4d430b0678a123113c119b13423629f64203f62709009c23a0e8cd3d0c384cd3c4109c51dc04a0d880704a0b789ac781d3f103a8604474d42c330083911198079441044029f6a69e09d0c1ca0e2805413509ab23)
(br 52
(k 8 12 0x3a33434f02a9e4e904444cbcc058e862134b2500ece9880e95ce8220e4748ebea27c4e495044f5c198738a9e0a8d927074ae740e4563ee7fe44afaa089979d589b1326c6c070487fe9b132be906a09a7c789e50b1bd8310f127d8378898e8416f1358f0074113a78074107282266a5084c0f70e44113292db788ebd8fc813111a81d130663b8a359d04e22299986a163149c258c0e814d4c50903a86198e7153c1902c863a03df144a72268356e923)
(k 7 10 0x7b04a7fe09948fc84f2f33d882138c899098a3527895d20761c1d137b9b18a7b09a081cbfb90abd881321748260742c334f1a83a0ea08990979ae84f5089f88be539d0227a270fd86a20a18e8581cb3ce895c5110862bccf54e7462b3e59993a2f9d80a7827710854b020d57c27194f718b2e2717cd4fc440842c5671906b02bf3a2c4645d5f3b0742139479341d434113ab))))))
(br 104
(br 156
(br 64
(k 6 9 0x27ccc020d404672ba1906cc7d014d40507d9c050fd0167d04240e87ecfc53a0143f6c7121980299e094dfcc0902a7b9a86a1fb07c1f631d430b)
(k 8 12 0x13d4c3ff1087e84f4b8f0ca0e1d008240f0b2b01d0b215706a160191db327a183507090563a459f4d42f3ec384192d9da1838e10104952860262ca97d353307ec70d48dc740ea1f0433bf06c243e8dccc14d42e3d5bf4c11987415cec0a1fa020354b00829f4ae67660870fd070e8871dab99a1a789e03e666b0ec30d848023f72992cde600875120e9ac386a360fd8563a15c483e7d356fb0fdc1ab7b9521047e3828635870146a373e07ec3a8621f043f60d82c481205354b8f50b9b))
(br 180
(k 7 12 0x4f0ae03c20933157661327c25041483a332690b79a6c0d44e86336f3b11bcc1f3f7ab0b04c1ee1488534ae15dbdce32bc38ae27361396c574115ccc1d0750466292d85d882ba78268286138d4431d0bab4fb06641870ae82268a0ce660cc3a8bc20159682268600a8226962ac6a1344d8c1d9a82a08489a26a784eca1429ee8609ad8e80a6ae90b2ff)
(k 7 13 0x2cc26823300807d9eaca69f410927ccb0271318c6d6e7ca73615dc6e66f3b11967ef56160390927a83904bfc158081266420fc4ce661981b071980f082b1c9f88cc8200656271a9f88cc830e3156c6c24004c6b60e318192fb03203650fd4341139b45)))
(br 96
(br 156
(br 109
(k 7 14 0x118b1d8770a1fa4286a520762c7611758f1dc228a03f9f64fb8547914770fc9280d51c45141a845d489278163a35a903b1f9755f886a7fe3e225d51e3c110d6a435628f8328f0a0891c963d66c0946a7e29d0b03b358f0d49446c41d0884f7703845141d088751ffc58a5365e29d252ff)
(k 7 10 0x9408c7ac78ef661f4cd3c25478584d82998ae1dc15bf4088a86e6c25140fd0081627ff52fa428767fe07ceec55ccd3c1c8b10fd2299ab8b13308c784e2805350fd874351dc4a3b663284e2b011a848478a838760b3b8e80f9abe88a37b8a99b770fd050b13ff3b57334f43))
(br 84
(k 8 11 0x224b838271306cc40fc809abb831814042419e290d3c1c839dc22634a00a466771ce80d6747e41cee113138c39045bf43547014029a838fcba8ae0980b8a351f97491848070e80e1d1f95b1051cee0ad0c1b20e2d28573ff0742720a7e81d8aa1b58350701541431d1cb788fc91a797f8e341072d61aa387e41c008132f14e8fc83844c4628881c9f8838ccac011a98a22e31b0446a0d4e51d04241b06c720e1108e0f73533039473500a3a3b43414f9b)
(k 7 11 0xac09c51950dd21380219a7827144f0563b4f1d4303a1127074ac3662e99b0669e0903a56861d98d88113132826159892824848d8afa4bfc0cd42773ff03b434f188fc87e862048c4d43b010cc0aa1a0a7c7ba40ffd3d0c262784f8f133e8773ff1298b8e6c209ffba6c53ec310982ba7a18ae261dc743f2624ae92ff23)))
(br 84
(k 6 10 0x828600a03c20e00501057041f7cc4208a98a17504ee6a0a26c6466770106cefd2092d6360d6ba6ac5271106a66110c5c605770d7d610c6b350fd0541ab09)
(k 7 11 0x62e32cc165e61885e63f70bab031859fbd588f218597991e0d426ac8cbfc6fd0165e642179c78862185886123b87e29d0b31ab2f700262209c615a1e59c6b11c6c641aba306a66138d5dc06cc09c44c41d437481570e3a0a6ae92303a1fb312f70b041358f08936317863c19f09080ba4749590462939048c3b188838a432f7ab09eb))))))))))
(br 184
(br 100
(br 117
(br 90
(br 102
(br 94
(k 7 12 0x79a7ca781dc7064231f6d6b010134fdc1c1ea6c60377f10f36b011341e9f7e2fc0ec7b3a7ce82a46aae043654efd3c2354d3e4376b0350f38109d4c54048114c549f96b27c8e898a340c78ce079dfa785355b383447d4fdd4efc53153d11)
(br 70
(k 5 8 0x613313d343a86206ad3f2236ac4d1ccfcb081e5bc7f8d68107908e474358d9b2a60f4f13)
(k 8 12 0xf53e4810487235136b0ce7a2fab03a6b0113dc9f2271a1462a221fed4efc04b3812d6184cefd0c09a1e69f7e0f49e1e6ab150614fb4d6b0101ca79843cd5627a9df8235f75581e6a62a30874eb27b9ab58987c803a275ce8a999c7d44413a68750c07cb8d64f91d0bf9a07cbc881e070362a9e06c249ad7ca0d77e0ddac246c03c9e5e3e9a4211010c326008444fbf044549c111b274747fd0549c4f9358491a6b81351385)))
(br 151
(br 162
(k 7 11 0xf8a810c99e819da3a2452aae63e1938360919a789e27b684a75e181a1849393640c1f2457c070a0f89406390e4c61c8ea49221387fc7d45f11a98ae08ae35ee88cbf27e43eac613e474c63fe5f846c6a69200644c30081a1f58062700efc55410461f2a7460f819496cbb4236b5509149394f6d13)
(k 7 12 0x4f04f13415539368be2b8fcb84bc98212f5271909eda13c265c7c6b09e8c12428aaf87a4f331cb1a0ff5843566ea9a8cbf1ac04d9031047d4240fcb86ccdec27875b50cbc3f3255244fd1ec039b226693f4424920849cd10abd48264f3927cc890f65eabfae63a547b5fcd0bc2a3d84908d92a4910b683d849d6673603c9503d243f1f8dd707c97348f3219773))
(br 158
(br 162
(k 6 9 0x31125c0f365024665e209c4427018487c80858a14424e32248e86c091044a886149cbd442994864c217d0313)
(k 8 11 0x4cd436d14b0765c6088b44047461423650117c6a8b0926a97688889952350966a978508d945c97ec92bea7f703e0fca8d89c971d85d13f75000836279f9b1e60886a13842367e62625dd425cd108097881335dd0135f24e680642ca0cda2969700c08e89981fd11bcd109fb98c1b314c44548493acb1d042123609fb9a23a94b99bd81106c11270906c11d4a5ccebdc2709f06743e4332f1012f))
(br 179
(k 8 12 0x91f52f618fc1875cca4ac3079e865cd10811d5dfb04bdec04a181219df84bcfbb761f05ecbf07704040276e6a9fa1283523659b770129ac8a541380b2e68277906c7c133189fa87b335002253de684baecb3649836df2036279fd6f904f239a1a9865e3371e642e6044048630463818d14f0c4d87ac25c746a6e0f027651823ea1f2023af740908212331f52987cbd9781fe68d4949fa04e4736caee09b1325dd01aaa84a8c4c7d4980b2812884114f3371385618f)
(k 8 12 0x2a93c115493c17b05ec3d0468d98fc397b2710d842783c0e4666acaea1e603c3f65993bd97865d10ccd5dc0d44f2a1a82f51f52719194e44d863c1d0cb7b218e81211272f3b984138466aea0d8211b0e9a979dc0d8421127013b985be413822091b2f095351361850ea6a3b81f5484973a2ea360d4263ec2309dc68888d637b812df60272ea4eca09636098449dd41b773f8f7d)))))
(br 189
(br 102
(br 119
(k 7 9 0x78fcb9848103cf4211fec97e8110a5f27b2a088290a6e3661a14da1195c394b9b4a410c0c2b7d8570643f2f4608615b4fc7427dfb0c190d8e6c41558537643d15c74369e88887bf4f0f41)
(k 7 11 0x221e0b72101a9023a282610fa0a6a660381eafe80dc84f0707806fc0a9893c3edc8dc3f31b879e8882e4d53dcda7e63ae437e57080828d8d15b8a41b85010853d8112f021b010fa03925f60fa4286728098e42b69f8290a429f87a618850f3d1531111d0040f97c3c4021e0507e9f20fd3e4041c1b1cc1f85970ea851d613d4d))
(br 158
(k 6 12 0x688b90a4c24b87989f2831cbafcf0a61e8261e7a2ea24aa52e527e3a25896014d48525a23630a8ca9494d1228e084bc1bc3891a14d01a901e67e73d133)
(br 151
(k 5 7 0x3917c1fd4ba8be199f9b98d832428f843cf42ba886e72e10c7423ee83e3fa231361)
(br 109
(k 7 11 0x55f1a8e66118614dc0f150be42fa91b87a80f1f39e88613697c9555202a221e3e37491b0e446029a996c14390aea548d4465261531859e0dca4ee7f4632c0af230e5cbe50c8708823531867ee1e67e3061c5f39e77d11d)
(k 7 12 0xd1410f1863c03c3510846e4f4149a2b954baeb9526d2117213754b8f1b196863070d9ef60369e6235330d2cfc118d44d3e606c4c223fe08d2465a204c1a889fbaa5c78ebe817eaa3787773503c33044efa30e821aaaab1354b87e77d106a3d111fbea14740f51cd946d05484b936888da213f7d00d75c6d21532f3f851b05)))))
(br 211
(br 102
(br 94
(br 214
(k 6 9 0x254922104c232608474d45f8544cbf31854449c11198da9a12465c20fc08ecb80abf12e5f9fb17d7e8d6012684c00d4abe9ee0b5ea0084f01bf0987ee0a5213d8c53bf111b)
(k 8 12 0xf80abe9ee13eff1c6c6335afc2a4e1cc135f8fe688c42da1a8e409c989c08b18222a2f828da7b8879b00f51bbfcdc703c0e83a4f1e0f11309c131d6ba30e4370d5ac4e93d74b86642dabf6014d401df8d813930449c11098060a369ee4e84f1bbf006360b8e09c4d018e89d193a050759e260ca6b842fb0f0524614908291b0a477354db5241489e370f52700c6b0e52a5f2034f719a525f8143d71c6c3ac7980d97c9f9949261ea2597334fee0c87a81dcd296da5))
(br 119
(k 7 14 0x2856e06c6a7e6520143c4271ac6e06141c8e8dee05cf6184e1b1cdf86b0af1e0187c4f1a07c75aca4270031e6b1b85810065f854024e5386df7d6126d68f816d0bec21a8e8024e0c2bfb205072d600878c989ebde8c0302f90129392fc2ac327254049a99e6b5f051b4f7)
(k 7 11 0xa6a660165c4e9a006420a3a2fc2a226b0d6c39d1d06c3a1e35861d9bf2fcbc1cc4318146cc32709c4f078165d7ec4fa1134d6070dc15840a98c9c9709c857ec4fa109a4e0702b0db80565c3e4c31889386b278a8d6c6051b290cc31938424adbcba680f978a98ce117c6fca1a97d3dc146c05118501)))
(br 94
(br 158
(k 7 13 0x27092339729124339700c15519390b984d1519a04bc1984e0f8ea4ba835952f8eba219875523503e52360349cd0c3491997813a4c6b9908a904c9dd48cfdc1780152474d407028bc6ca4e79a0184927732109c5e46a60384f306c06658ee6a494806757301247674279a522683b9613750f34b)
(br 151
(k 6 8 0x25cda17c6d2e2704f461e6ea368da15e5186f66d3f700b2e1b0549f7c17c6e142ee686466daa65e248be362489242056a4e149cd9773)
(br 109
(k 7 10 0x722a272602a6b3f7110140405358deae67700a0f8ddad24a73c00b2c492f82a9978d82f9d02b9e26658b3536b0d6a62a224e21408dac3cf45d42305734a40544d97cb9e6586b75d151a58fa428798bc21118956d1a94a3739cd29531d)
(k 7 9 0x1dc0604c74d10bcef9a211b7d0d6358ff8799a2ee960bcee4e04e1ea5e770844604e4c1e9252061dc72351d1d49617e68846df54c25cbc97290fa6a97cf1242f34446ee6aa63a1c22b9e0d406e60fd979fb80367949ccee2499a035f2f531b05))))
(br 109
(br 78
(br 58
(k 6 10 0xc1025af2c35a983ff8235849780fa8549c440fa8ee58245993877041d13bac150ee089e186a8b049034d13dc2a36e60e8be371b1105)
(k 8 11 0x125e2b84f9ae60789ac35056109e60291b08c1a33950c125e0152ec266885cc60d190c011841582a60fd8056b1b092f8f30f903ea0507ec9b5ff7e0287c812609ac7ec7303c5844c1b054f7dd05f1b0e4224eea0dbb839272846dcc39a68e402a798188d8594a91a81ea138df34e40d8e43a261fb06c16840ecbaa46a2cc0c3a4e334744e73820187ec018982a224e01c0aa61fb0e422d636920d89c27393e842ae07c6e361b8e84e3739cd186059f5186bf2054f3036129))
(k 7 10 0x10f16e81b73531ac3cc0702b082602f15305610f11add60fa9fcd6a65faa00c4c494b806c29a014240297880a52a60a8ddac1b82808d808cfbe5804598043911295304d820119a72222a4e184bc49d02b2ca91ce0948223915235c12f515218ea77d11dc3))
(br 74
(k 7 13 0x25464b2142709e6c20652a604b92b44bfdd46d1abb984bc41b1c9dc23616500c1f99a9f4d93ea4c0f9413af80c447d3929cf07730b2827150480a6653d60d89c03615304d2730b28061a86df4a47284f39c1151344f02be9983635498440339092f1cf0100081b798df79e5230424a602836126fbcf2f7b)
(br 95
(k 7 10 0x614d02fa7ba9808d887aa0115f531b1a86a178ea189a35037610f13addc6c070c0d8d4bc1240c6c3e819a9486a0dd0c0d84331ac584327baa4cc248aebe069a350bea67094dec2f1011b73061371d0bea6360111cf)
(br 151
(k 7 12 0x6b27e783b8601b0986bf07d72cc3152701e60e0549c7d45f0f17c4ed63582a0e4fcf13c1ff2a457041527c301061eb63027398062729b0f59b58c13b98150fab1b0d1e781507ce092e5f9c836277318d87af0c4c29e198632e7b799d6531970cdd0057ea10f9cf2f12e27c318c063f9cf737b)
(k 7 10 0xbc0544d8f540fd824bc0e011aafea3ec68985304b04bdef3c09218bf18d4ca4630ab089865149380e185499879836275312c0919f5e18213440709731b2a4cc689388e782f531d6532f0cdcf0c60825ca5e19b9e7bd8421840c5327eb0360c9383cdd4972909c06c22f8193f32773cf1357)))))))
(br 79
(br 102
(br 255
(k 7 13 0x18882270db1836270110a6d031980318c3e5d34952704c5e63008d8f8661bb68930f1b80e5c82078dce4c70067a92078f8dc6c248d80c724e223441301eb4a493d39414700d0e0cede540a198672a4a9546e72bf60d8550709818360a920dc77051b19c29a837332683e026fe70a6e36138dce43d0dc4c93050361)
(br 244
(k 7 10 0x1043c491392e8730e3a6861c7184dc6a662471c6e26a483f348e3c38d92237308aa3f99b9493423a09862c4f1b835911bf592237c7873925c37390bd42731104361e422498d5e911b814d4214703749310146e5ea35c130f537936103)
(k 8 13 0x4e369043c4a8dc9c308983e4c0c6104d0e2383c0d04e41380321004465dcc3f3368254281cb8f95239410e424a544c0a06c29a1ac7c1e018a101a9571a2c61103d1d04036101c0a6a661843f1490ab8113d8d0793c0f8793e6cb903c7c48c29a92a4d0289afe8130281e8d09ee927ee7a2215c6e051361172438fe8a788d3d2153c7d053553037136127885b9439ab58376b0dd3c9305011b)))
(br 94
(k 8 11 0x1f2057f12f0ce5e17f8285ff1e0fa8f6dee0bff963cd9468bfc163ec8d37b99c8d17f82a3d2406c4e9a3bc7f289e364cc159dbd73c186deae69a671a21240cd5de3d2c03c0cbc33f34036f57306cbc149706c4e0f37525c1b6503f2f0a2082a3eda5e1085e4113c232e1bcd0379a1b44f1a42deae69a17a8cc75d103c0f317a7d81e330a46dac334749573f706c1f267046908de68299a215708e254d3e9a2ae2b8369e2b87a050335292ff08c234d1b41a94e688e3c3cc350d52c35237753)
(br 78
(br 109
(k 6 10 0x2b081b1f25436031cb087c89361138e41fb1b65005931ed864e06024dc4e491b04f867b392930c573d82786ca0d85ef60e44f0ca5bec6100a6a2f0f907d4f63982ee80a7b297f)
(k 8 12 0x271a8c272271e04c6c149c93be80e14d02a38d618c229b0ca63c4c673994660b6424665ef60601c13f4525ea4e39c989818132f5689246c870399ab80e4f09d0c2709ed9091997837bc98393c494a93b9bd81b1cba8952707c6c72e604991035700c8d844d3431c6e3501999785303290d46e03611046a0319c5827be3aa46a661b06d529a1a86a5ea5194e4c0dcc031246c0214ee46603351105))
(br 86
(br 66
(k 6 9 0x344de6733b8ae4d0c40d8774210211b5709df41e89c6cc4d41a9844ee693989c8420dc84d407ae68759beb92a7f6914f3610329)
(k 8 12 0x2bfcb081200a68c415057f104e3530e6b7984e0306d1603051845230bfcab83923ba9ccc29a148363901b081b139784e221c80d85bccc4fdc0d86627e819abb89a030ff8061233614b03ccc113978024704e5e47cd10b986aee218cd841ca789fa018cdccd41c80d051c0544c0c434d19b0ee866410666a2089ce5d41b13b986aee1986e3e939c86606c2ca2a4cc3113c0a02360d64f9a2449df4e497198669fa010329eb))
(k 6 8 0x2837b84bdf5978ae4d0280d8410801e69a94b98ae4d0f40c1b0561531341b138d55c3506c3d0361310f3)))))
(br 68
(br 102
(br 244
(k 7 10 0x5330e89a0f2acc20a113d02242ab08c6b9e0f7accfa3611303a469706c4e4212b08082730a686105330e861053d005350e406c29ee27ba13dc441d430746a1c8d44e032109c06c22609e3ed420e4be406c2025206c72260789b43c4e008140c098173c276b6f512d2e0189c0f6d215fb0369e470f42a2268a5c296d1d493f)
(br 233
(br 94
(k 7 11 0x504f3a056b0a81b08934053a1368c4cafb3682c7d85f62fcc083c405cf274261a82b59ae9707b020f21155fb01da3131ae74298a9ac6b3f72fc82a486a178d84e014d42237ae1aa5881008322a4e1fb8d9081b0e8981581119785)
(k 7 11 0x1d2fb4083a3505214853511027814d0611a8182998750c01425039e619ac278fb0852ebf6a13087c8272100a371f608d08051b0e80d84a40f4475c8feb2440f119703c0f10f929827811ec790c2808390da7872254147a3640938880c90e884929971c8e80a51c7d80a3d0568c3d35c0afd87a054860614d41ef5806028d87a729ee1cb943953a36113))
(br 94
(k 7 10 0x2e78279d02b581e1ac05353a054f444a313042da0abf602a7a2251898d73a00f1c034f71343a5f933cfddb4152401cb8224e13f27a22360882a2600e4c14d436b47346d00a813f71b211b4811f971d85)
(k 7 11 0x28670f94285fd29429a888409380c0a9a1ea743530829989310828ea181e26b67984c33592e215fb50803d710b087c8421e876840d874be406c25207a2711d700ac3d60f46c4e420dc3c111f97850119e82238d4420d8746a3e200b3f443e402a04d41f11ddd0441d1a909461cd0e79481f1d49c217337c83a3901db87c8363901ee80652c20e83a1127074d43d1b8513))))
(br 78
(br 244
(k 7 9 0x223b9f81fb1846a660a1dc4e3e2c099ca5c1b065b4bc6d17c6d2ee60fd80426c29a0fc141f11d0d4be1f11357074c2608c22621828c3b2008a361130d42161056f52f50c24230cbbf9820a4746e26184524232885cc533f059303)
(br 233
(k 8 11 0xc449a3b8666a29818284f01b04240ea7b827b908fcbc2990b98182bd80610206660186d493f1d0503e1d9700321736d30a6a181d2fb048a1c10305c8893b583b82ae27819b9bfc866150f9c14d04435bfe97f43f6f79324cfa304d404b9c981a7b828086a390d62c61003ca523958d03d60606ddc298d8d4c2060a0649c1e62913614adc840d840c9380dcd5c088fe5c721c82197b925c42aee60e46302818fe83ecd81ab8a30323614d13)
(k 7 11 0x986e6a2209dec0d5dc3961138f0da823b9a984162c613d86097bd8e60c6a73f25227d61f829cfc9489c78c2309083a61d906c43612f50619b739305030caf63f152ca0743f2e3e20883d45f652775006f613a19524a93808364b9389b984e1d0183e0fe938083e518189b0a6982730a41994cb8060fea54424ee60201524fc27149841b06d2a4e03731357)))
(br 94
(k 7 12 0x17815f6371e150f94ff97eb84d02826b6aea48ae5e25e462695c0540c4d3d1349c056d0f92f2103d961a8744c1f03c0c4e14f3424b990a78888668852423e694642deae627502a6cb0a6da2a5e9a194a4152984208e6a48dadeae60fea6150302b1ee42a9b697829fb93a31898249bdf34a36f5734d09b65778f4b)
(k 7 11 0xcc140199854a6226084423b982e88090300361330e82873973ad85350c0507a0a8f4b1851ea611dcc430a82053cc0ca54d87ac4c1fe40d8d526060a8f29210dee8f02f280a9ee399dc7d2bb0978a58279b7db949ee523b8ae33612f1012df672948c22f2f18feb01))))
(br 57
(br 244
(br 102
(k 8 14 0x1e97faaf0c09b58f41e97f92f578618c04209868c4e3dbe41c92813410cb683287d14b92e1c89a9242e60e4071649244064ac235956ebc301c626189e78620f0f1b7042721ca5dcc13e183c744c2df21f209d343a311e8da9d01e7a9ee27ba03c51e53112183a620e436a60f1022c71e020d90e6a2b83cebc3031546e0dc44421bb08aa3a5f224c040c20f5c39c8994847130729e474d13c0f14794cf44487064846e90a1e94709acbd41393491d3f)
(br 151
(k 6 11 0x6409d52dd1f908c904bc074665c27c88923a72ea0e493221ca5cfe4a94b9f984236a5d24fdcc1fc92474248c87316260e84e8b24c887ac33f90361)
(k 7 11 0x3910cb93d330ea61390d4cc3089c646139138f0d519889f93a0784bd8213f082350a64c4f3c7730a5c781d2ccd61c33cbdec24220539f9c3293089f58181b899c826061b83c309b89849030f4d66e22361b8e53a31c61372f50ea6e722260c38e988d1b902464210300c363fa24c0c1b1a848e7a30e0e83a6a21118e7a213f4c32103612f505ef6010073a113f3357)))
(br 102
(k 7 11 0x479ae7422205343a86078c39d1d3103c814d049671d07a041b924741e2a227a03f0f375978ab0c268458c7f1e14d5d864987878809e546e63091b0727f207caa6b58084fcf01f1e7a50a8ca1518e926021e240854a60553ddd6038603e35950be50a6d371b6b13)
(br 151
(k 7 12 0xc4e1871c0f1b07ce62bb0d840c49a9311ac2f30a981eab83c7c3cc1cba9d6c12f13d52270fe705cc1d3040d870c0497104e40e9cba8b92be787386e60da031c8fe8064657cf0aa722a81e1b0898153f70e52e574b01c2604e8c3cdd41b50e040c818a86b53012f0939a2795c8406e57344f970e436a913cd6359788d615490f900426dea431e61ca5c94278d95c136f54b733f)
(br 109
(k 5 7 0x1844c0c1a8644cc39d01e6e30e38d444741d078372f90787a6b4913152376b091b)
(k 8 12 0x226a13ac272271e044f40d97e5ec113d172365c8449c045c838957527183867b1d3503a6a309c86a36271efa30cf4c33f0253af630dec3073cc1c37b090881e3de780161c313eb07a064526137137f51820214d844f0c1e01d82094e97bdc7818d1112740bf3d860612f60a75266258178b98481e2711ebc30100ee0c39a8e629b0818321a8e873d11b24cfa079e2606a360e06d4c046bb30ce3a61a3c6b0f34b9d09e6b19cf4fdc0310a98888f4b02173d1163a27d3553133f57)))))
(br 102
(br 94
(k 7 11 0x280797d9781b53056702fb3d10a07415b5fd4bd4c0f0f3150cd10c28084e1b2f03f71f10a7a42364e93d593a1311d343cdac6b0287ee1e1e20393c1a89b58330da7b8531bc705f15d536d05cf)
(k 8 13 0x365f61e084bec741b0e8286753110211b0519c39151135014051ae05343583803611a829980f100c8414750c110e81c054446c3a1e620becdef8605f69f67fb3d09e3d04f5eefeb5606c4e9eea65ec31509a1b1349eac391853463178146d4dac06c240713a6b581b49b9844173c03c54216bab1260a10b5a997e43c404308d5ac37aa3dc173c28c44021e3964c4b888743c143c427b8a82a13afc80836356bc313))
(br 78
(br 119
(k 6 9 0x619471ec11864ede614cfc728198662018da220ade65235836049a82bb8019386cc41b050324e688dab801485b52f724baba6b986ba300206c1c304d0f15306c7303090561)
(k 8 11 0x40e8087e0e5f60532f1d142066603820c41c0713cd6c36125ca3571ad8266e6279ac0abfaa8704bc05340e636ae0304e076b4d01003af729b99b257bb5b04bdec03310913cd63e8082ac10e9acc444330da1a86c0ca4314783a438186decbc1b004049ba181b0908033d804cc2fa4c0403314d14c1aa998812368a80f1cd10a9808db983a1aa4c04441b54ca436b7ab9833d919cdf6f73641cd71083a46daa65e14cd43a23773f05))
(br 126
(k 6 9 0xa33015350c2f0056b06d9cbd4dec4d0d9886b07887984e135ac0a361e89ad6056153010029a051562a135fcbec05532f3f)
(k 8 13 0x14111ccc20a15f4704f4608a898032fb60bd982048457e4c1153104c3109804541e8e661c10133182f635b0404243b874141213002c29a87d6358bec3582afc8079797da742ff0ccbc159c2ff15c1d3291d343cc05214da8e6b2f151ec1d2904d6b3d90b99dc15f344652850f3001888360a9e7ae1c84929428e9344d1ac0215110923a35051bcd00a6a358146c010a83615056d04e1b3fb9be5f40a8e82a061b2909c370a9e64206a0ace19935ac6d15232f533f))))))))))
(br 111
(br 152
(br 144
(k 6 11 0x1542927e8181f58f06b7532c3203cd3cc625f16b553ba73993835690648f070d5ad24359386b491f1240c5c87caa922147c6b559535a70dc37032cd2a3735111b)
(br 109
(k 6 9 0xaa179b9d86ec30281c9b081569d84227630c440c9c02e78c2335873ca435e7823d635845159c4da7cc428a5e737acbc6c499d835e6a480b0e3667844850d0335)
(k 8 12 0x2f8d808304ed3c044f0ddad14d41b075b9e7b58bcd50a0a1b64c112703b07e9c239e9f011b7d09c11c9b084e61130539e0bc4726c246a7ca7c31b0ab3ec32701076d5046cb3e14a7e35544a119aa9fa6e14e039a45c3029a81811df8f801dfaab08611a99e35eb118989e610aa4a1f135450f909cc26d002760efae1c066b6e1382fd3808d8661b6100f955aea286e43a35545f43a788011b79cd35850d)))
(br 162
(br 103
(br 185
(k 6 9 0xa738888aed6539ac340c94f969a29d34350c06cfc85f273b01354726a81e28d601e292a35845246b10a7e6e2324e1fb31)
(br 149
(k 6 12 0x2ab494a13aa86b55e3065c893aabe9225289523827487f74a91558739364306bdb2157ff1fc8d987b302baa1997f6644bc30f664444910d03)
(k 8 11 0xccaa19c8a7892352fb6420a3867869e219b8818312f358fd839bf53a3cd929d1e3feaa0ce1ff9f06aac6849751c76223556b0646d0d1272c18aa8887f2ed23e554e918a4b587f201a4bb52217c359618b586222ab5fa2a1c80c1cb5ef87199dd5aecc03044ec188fa9c6d672aabfe6b884064a887b54a10aa8e6951d4e4064a8ed55669238f641a1138f2e44255d4aa7639b1c327)))
(br 96
(br 180
(k 6 9 0x1429370cc078a0bc67fd7e8d0123c268fb581c4c01d08138aaab59880f3010d6a1658f9f0dcbf13314264d96e294f3034f70d)
(br 169
(k 6 10 0x27e8fa4fd91215240c0d0344d863e22d0fb60d7301c1a4a3778c0a3104e2274b581e3c24aa80ee94f70d751868f8f515d868f450e34f76bdd4f3)
(k 7 12 0x270c487131f3b062be1b00e26e93b0071ff60cd81a4801e2d2876030c4075e01e2a7992817c55491307139d90a060d807138085f23d241c4e2676eaae1c8fa49030dc04cc271c8189d8f89cae92004ed2f222f81f57749d8e4943ca444c1b3103e371380926271307c4e627638c94e45f0de1c052b8dd243343c886205749281a7983106c3831c303a529)))
(br 75
(br 180
(k 7 12 0x7d2b97e793e8f20a0632826c504ed6639e26cf84e148186805076287ec3b27c449c29314bc0e069eeaa07ec9462c595c623e0fd8ec873555014aa078262831cf15e7c9cc503b3064d2508c993410305ea791f00cbe413551ba6b680f818dd348253806863598938d66a0e26cdfc38bf87a103c5df)
(br 194
(k 8 12 0x35c45377a53ccdd9b00c3f617c4c8635073745e3d39a1d8d40e3353c40c030d87ed8a0fd8220e6b3ee98500c5701c0dc73614803038da78ba7340140dc6de64f80e1fb0140c3e514577185ee9124f20a07ba9e63146c3507334f20601cf8dd1be9854f70e93f722e18970100cc43587ca2e78e32f10ae02450f9115c7bb3f8206a738a62ba40c3f766668721ce280ca435179945702f55f902e68194e78032f01c5f0a628c4a54c390186a3b01a18c40745dddf)
(k 7 13 0x9d26421f2017740153cf5c1b819087ca186e2a93f18854513e8b3604c9c934724c0c855c0050f94571dba7e8fbae029c65e0f9541f2ad3b586e230a15c1f5f17d13f7743687e2c062f92b956dc11859b0550f95f13e86e037b55edc02aa8de1484d4370186e0325c37392f9a50aa3701eb837350190870814fa9e21f2178b0d9ee28ae94f329)))
(k 8 11 0x7ec944980b147c24e28183ec5314374bf5c940eac0387ec9435628f81fbd76695c35052cf140e1c09a3e6d6b1346a0e03cf0aada1a2609adf3ae2689a8bd710af886feb819284d2b8340d0321b721c9303293714e0181404069489eb86a27e325c2707e5c04273609c0426393a43f68e02826ae0d3514237a30bd540c842dc8452d7032843fcd19b65c041f50b2c4c478181bb6a680d0c572680c048f139f09c29030263e4a8649c1314f8a134f3034f70dc06016d0d238d))))
(br 102
(br 170
(k 7 13 0x12736c40f217308c231f108ec4468d91a4fae3213c4c8d27a1a0801a0c68321d2d6118a9d2539ac0634649d2603c4c1793e350d043e6dc468028d4fba46ce93a6751a4e330a078cc271a8c801c6a181e2683ba00ba4e38d0e4035238c1b809c93ce8021e03e0f03412329)
(br 60
(br 90
(k 5 7 0x75481793a184c031a0891e0ffa4efd8c1ad7e829e26010f)
(br 211
(k 5 8 0x3e852fb0098a2301eff229015702f27cd483cbec0236078850f5f035a7030390115071993)
(k 8 12 0x35918544729c452c2fb0081b1f930f022352304426432fb0263f261cc52190303652851f0d6324e031a11d2c1e2089c8c47a5847131507c98018dc4e322a0f01041231500e6b3523a5926410fbf05e111aa4c0206278d6f101e4bbf06c061321c6803c7f45043612efd1a6b0e2784c25353909c27210191de8a08f84e6a460332e1b1f2382303039ac9827c8ff82f1b1385ea61f22a06a76930315ca91b1f042324f1a0f014f1)))
(br 49
(br 214
(k 6 9 0x64018c9a800ce8881d4d4567dd217802e9a78d192713c0e1aaf8229374a583c498053c53ee9191b)
(k 8 12 0x19288c03190761f01c9ab895290e44a494b0146e32044e5261e360a48c235f17cd2211d25246324e0469300f1f23c53b1aab8323907e341dd381c72961c84c3d0413f74137494a58825f03a942fa788f878d8222f8a4e400b599d4e32244e9195fe94a585f390d63eaa7199d273f31267603e5f3a28200276031c888469488af8131ff4fba40174c68c9384a235d232df21cee8be749d31a3274a58be390f291b4f3))
(k 6 9 0x64499d8d55c391292431088787e637191b0524618872533a358934e324e0323e939714e1f5358d210cb89234ae884d634649c1f14e2292478551a4a0f0fcc2137191b85))))
(br 92
(br 131
(k 6 9 0x7b030a1a92fa4c04335489fa13b27c9f8f5fc55709287a90be0672186ce06f68221dcc03209ceac0320c7827bafe081c3199e7c0dec5f311b)
(br 103
(k 6 10 0x16f83317c0f167d5c9f0019f8f2b8951f51950c029a4f93efad50318af9393e430438629c3ea9a6e823653b039f7b41)
(br 75
(k 7 11 0x721b2506c6a1a81fcf4fba46f140f8de4c6ac527c9c8c4401806ae4a1c8ca06464300f99f2503e42b87ccf9180af84e234a401c990a10be9392e1b1ac9ebdc7d00e4c498bd55ccf4fbe93a7b87c8084fd23219b0e760d8e407a885947607521c83e06460144a4f9180ac5a9034341)
(k 8 12 0x1ec1ed357c66ae1247d871f404cc4f80af8d836eb6facc03433740338e78073ef6820325f1ec7d365c0dd358abe1b86e0266ae2680c390ec0f141c81c06a61da1c6f9e29c0e9a1d81cfbda0919d63d80f8d89fac057c758852e026ebd9981f87338e40fabdcfa084e24d3df3ceb9f23dc49a0eba5c4213dfad0a14f1efd7bb3ef629cd73e1bec9ee520f9cf01748c801c780420b14ddef3ce905e2d602005957c00ab9985381a18a7dd7b419f238d))))
(br 182
(br 96
(k 6 9 0x17e462012f136dfe70c00ed8a101571ace2a131cf03cc41eb0ae262695c04bc46093dc4d7ee9dd36cae6db8f5cdb06beb28636fcce30f301cd659f)
(k 8 12 0x12e508237f6420d8cc1ce68850471839be0073fae8456a42b998e39f119d001032bcf878331ca08f2356bb8ce32b908ae0dd0906a45468a0821c34fab87821419db10073e12f9fbe2a61800abe2e79d33e220d83c60cf80127df5e799fbe2a0e1a808cd81eb8390380cdf1c8ae780e27e81cfe6a0928089fb9421100f5e19d600ab801330ae034352073422665bd857a10119cf0847b6b004cce90aed60222099b602e3003bf301eba19f8d))
(br 202
(k 7 11 0x394b6f98a1880ce73c06df4053d818011b57cf1140206df493030266a0157cf748c83801f6c010f37da90dfa9c51539e548f2be970f301573333c7b4f1523702b59a8653b09fa0a839d9aab87b61e0822879efb18321dd487b075091e781a080c4ec064e12c046c7211674966b8638b142b8a92d1a0209c54274b31cf11)
(br 212
(k 8 11 0xf13435190719839238d62c54e7a6a0839270d98aae2695c478ffba4641c57330d53504ce62c2a446caf69a07623cfc508c4d5d0447e284e13e181faa62e9112ff036621ca68361927c021eae0d9340780ab89f35719344f80ab8c83865248373519078d8968b2693a624e008c51391e782f8788f14931a89c067d5c446f81b1f2a5967c08c7cec4fa907ccabe02ae661533e390678a13236526832cfb7c1db291e2823651357410f3)
(k 6 8 0x6ce3352b8570f374ae962583c2580ab83af86a0713a741b0f09c2fca3c625e26a96221375cdb26a288f9f4b41))))))))
(br 113
(br 102
(br 147
(br 189
(k 6 9 0x1b14f5836aa3bb683d111dc162c03a58f4ee0527636614f30360a0a88aac381d878080a16eea29eb3b3d571dc1e1e476ee6a2446e6a3b6114e76110ce7a77051b85)
(k 7 12 0xfc1ea290f8829eb3d3b87eda0ce4da719e750c0799e140417d99f740447c6c613b1ac29e8ee3d004729ee0d65f601536d3f00ec554d86c4009147ac222802395333b6ce8c2ee0e4f4021e1f29e2274e4431b4fcbec269b80f728fdacbf27672828528515017918a19e750c079ce83c040bedacbf3d66d3d0f901fd66ddd06b3a08a753dc7726b69f876b154849351b5852f3a0f859f))
(br 99
(k 7 11 0x3259b62724e09e54729a548d850e3a680a951b0dbae1387d13d6761c98e639489a1b1dc29e9280f98d1143cc07ccffa9ce89a639b4748d84217846c4d23136a42471d36741ebe0fd0a7654a54d242c48e8a74aa26145f7719560f3453f1b77)
(br 129
(k 5 6 0x984130d3a6876369195254ec8ed0422614d4676d771d)
(k 8 12 0xf41139c63601422370a06e241109b08220f2fbeb06c1e09d2a22056446d051b0e83da59c5f04f7a74b1e89827ba58d838248e9e889b63581e7b6960fdad7ea73a1e83cd903c61df9e8e8886d8fb1b5d3b230c44823b3ace09d84820c57e0e11392822607c8a65223d600f3ac25f0a43a2711091a72443cc4dd282aa208112f97194b68a9c90e3a554da82208e8360e0f03a4945554e4439126a7a439f8e807d5259c89353d1b11af))))
(br 105
(k 7 11 0x13e8b0039e102864380afe8c33b3fb6008029e27101e3dc12a4c13b9d9f57011a993b3e66fa34b389d7f10ee039fb60e83c2767cf4cd5cbc2292c6cc21ef94014b5f8f6015fc38775fd5fcfed88912c7e0792e7e1c6c15203833e66aee3071dc579f14c0fab3cf91e1833a770f39f45350e43a0dbe87a1d0a66aee7d6713e7aae7ee311)
(br 99
(br 152
(k 6 10 0x289f911b9cac13b029a998fa225f73c0743cf8627e3a05ea70be45f5c78671833910be2a33a77dcf38e7c532580a8ae33f1b)
(br 162
(k 7 12 0x3fe1f28fb459f178691b2689a1c9495e840701c8ee6f6e1c9a1e666962844d339f4e83915298e56b6901e7122b9367ccd2ec44ba9bac1f74b5826c89cd084d258567c17c6c722b9e0e4a349126603866fa570dc331f4d9f23)
(k 7 11 0xd8ae235483c3cc07e8855cc0d835ce83d4d357cbc03d343cc67f281e15532f02a364d73070af9e25d34a91e99e530757730233f53234e523cf1ca0f571cb520f4d9f2f03ba91b0b13b890775236fa2f83f3b9a91159e07f512ea739f3b079c1a9384a927d1323824f983121e770eae4f9d64b119d83e0f9dcb837a91b4d0f333)))
(k 7 10 0x1a427525840e0a889c80f3893891e10b3f1e1e78a07987fcdb3381624672b9367cf4572691ec135b39f998671da084c4fb08ceee3a0aa46c29a27c8202bb8e93e9a5e06d7730e7a7c741c30e789d619f1a53ace0979e0e0a0ce92239709d9f37614d3343))))
(br 115
(br 152
(k 7 10 0x5790c179f8085e8f0d686db47bf8cf8053e9f85e35a186a018f01cd601db9f2303501cfa186a0440c9c6184e22073e03d65183b34aae88d635b4a8c6b43270df1800b2c681e8d3f02701cb00276d11c402333511c34b)
(br 162
(br 96
(k 5 8 0x6e87a011887980f9e2bcf822078f0f41e998880231cbc3)
(br 103
(k 5 8 0xdd30cfdc00e1a980613a186b2701df31462f1819e29ec79781cc5cb9f)
(k 8 13 0x218ae09c3e76620081aff8431d6295e4303870984e4f56f835c50d2d64e0209cec26860fd839c5cb1d271030af873919b0ec903c52f06a39c50fdb5843cf6fa7c1c940fd928459ab58f82208ba862d64e13e28933b13ab98a218381918a813b172f7471d1865e2a9d7ea811af00e18672f35b2c312b83fe060d23fe5e201922afba01912aea75fa2a1af6c62314bc0c199dabaff80617e065e3365e2c399787be1299cc535c78588fb5b144bc6579f3d)))
(br 147
(k 7 11 0x258460f4bc3d0f301258ea2c10e5f527a1d049b93d0bea425e085e7a3aface1e92c68e282fdf3d15e5e5494c3a083e1ad483f8a1e81e879e2a5c38ded85ecf6f82fa91e8080e960a039ec232a496afc112c461e78a0e13b0f31d05f820f303cebdc38a21f042f6703cebea4040798be7dbe11fe1e62f9f013d57)
(br 127
(k 7 12 0xe49ea139262709c8e34930bc691927151c6178abcf9e8087e4f88257cf0a8e31a4601e67ec33f711a310bd9cae7e0bfdd457730e46f33529c35305f1e234bd9caf3e7a478671b3f22436621f5e138ffcc33502730cd4c43cdd4469fb0cc30f32919c05cf3470c313f734b)
(k 7 11 0x18c9ef93d4189399e9f1d430cfdf33d2cc443037195dcc4338ebc690d3c7461a62c3be3436b0e71668ab80b9b16f727433b07a4a73c7960942a72518ae673d1f8393d0d4253915e3df06c233b05e2533d676d8f60ae288d3f4f9ec782539e3af36c0ae33a40aa903432f41)))))
(br 119
(br 102
(br 93
(br 157
(k 7 11 0xe8d21d01e251d398b04a720f4e51c39614d1852623b488e0f3903163d6308c2398b01eb806019c89a39b1210da618b07c469b70323ab00323e50e446bf08e24551a4998a6b394680b7e894bcf08d0ab66062c5f4d0188e72448e43c44553446406239568d2539e9)
(br 162
(k 7 10 0x8822961d819373906e9a222fd2c3727030013be503fe0697275ee3964c72004ec721b8186e5719274f73741e61d2321e3ca0bfe3e043f707c81ff8f1e57e1e2ff2a73a0c8138a9dc983d010c8be24a54645534494a9a48b931de1)
(k 7 12 0x17c0403c43d7c465d34e90e40200a99e86ae94b078e17488c54811ca583d7c1d452727a3c8a72a4a9a8e52c03c4794f795970a5b43c441acecd5de4c4487f249459c9e86a3e0ee4c72521192a8907d24d5dc2300892699f0da973f89191d073624908d7c1d0013b2f98d7708d234fd5b3cc52ba340437e91927)))
(br 170
(k 7 12 0xd63aaa49b2c026e1064c1414b0872820d44e021b9c8c8a836410c36223931268b231d046c24110c641cb0805acdc41224651c208323a864480820dcd884108a9a4c9829e84e371ac8ebf21b9ac0429d84644e23a0a1ce8010fc999a8b1d005962064f640122e4dad540ec4804b91ad564c15dc1167b123a390083a1f9cc040ab64fd0a2911930f)
(br 60
(br 99
(k 7 12 0x3b8f40fc98781e7706cc2573d8929cd68d0d44e2a09c6a3273309e83c309183dbe43e48d04e32613d3b8ae1f6e00d844e24c4f024f70678454238d04e4237d94c9e6c27a521e9121a8a86b1a3217d123646a24d5dc5f0f85)
(br 153
(k 8 11 0x1dc3d7f1006078e4f5051c3a1cc061f0f1e802a04950a6aef560388c6e8d8d5df3ca73f891c351c92a39473d17f7e64714c8e7a925b8a48c4b8e48e7a1e2209cec139d9e84f95f8554c1b8d877948529406520edd537ba969200f7f3f22054e06071ff0a606071520401a78f29e9285bbab34ec02818e6a73b1fd2144a9b2ddd4d5dc2507c06556f909a039b00e3cc035f5dd0dc3e03b70765f203292361)
(k 8 13 0x112fb0154e21452df6418161029614b04441473d074c2538f43e413b094811274f70221ff3d41153904e466ecf8c51dee849139d9488d849f0e11ff1507eea76e8ffa59bb1ac2be046c28b2ba080dc7fd2c7a77610f4446cd9235ca9f223d09ca7a3b123091c1ea089edc1d12ce53d61dd0d6528cb087427112939cb09c971d12c85773529c65a9c2701c08cc69dc0320803234d0a403231d3d6143)))
(br 49
(br 153
(k 7 12 0x1a49e4ef947481cef84722e4ed2a5c8d8e40d80794724a0dc07539d8ff85524f41381da44ad384e2a761aae46c398a444e41f98d277ca6780e3d11749c92811e9c7fdd28229c0e760ff81b080ea70d45445252c271c904138a8f4791391a72960f8a794445501b0918008feae46c2487f4ec4deea580646c25c80aaa853577004078d0836393d110f)
(k 7 9 0xaa82249727e63661938363a49d2c1e03d04e9064446108c2938aaf817c8c80d04071d2334e4e861c27b2a5f15c9f1ea9e3419c327012947d124110c9b97c8d823010925f217c9f98c938911d2960f3f3cb4139))
(br 38
(br 214
(k 5 7 0x1e0092c9888115f1de4cc525c431a024e2f84411931dc046c3bc9842450135)
(br 225
(k 7 13 0x81193504473ab67c999e11a75ac0433c65044e1d1dc0fe891c99ca3d06dac041e888678ca089c3a8603657893d0232e1e7709e7404079dc7a3fe39df897d326ff2df207a4e35658274f94680a4f853a0470f8c877446a119da181f263941b70326a06fa41cdf873ca239607a6a3fe72a3d1abf11102e54bcf12fa64c1ae5c3c4794dbecf443b7d92e23e18d08d3d279d0129)
(k 6 9 0x272498d6021c847262a6a0750d26570046c075adb28272df201d4349e8a08934139004779335b706c233500401933929)))
(k 7 11 0x105ac7fc209aec882376cafc9c3961a8083a353941e60361433a4e5395848cd972a346ca7d9b20f7e03ce04d935838ff853d2963587fc3c11b096e3f35779300f931124ca7478331a024e046252646808d9260a9ac198d01351244e0ec486a27274e125c9c6b1b2a1ec4808191a8ec3cc06862580ffdfa5a4876032504a553b77936185))))))
(k 7 13 0x1370c067584eecb1cc1e31a105727011113e33d078d0c30e78577300f9ebcf08a1f33ec203e42687ccfb09188615d7d344e322a0c2af3e7a09c071ee3770138ce3399851c729a8c45f4d23f8dac228799bdc3f53574b07))
(br 121
(br 107
(br 102
(k 7 11 0xa9d2145421cd4ccf40cd26dac60ae79263a274cc9d2253e762a0ec564cd4fc871984ff2b5814750c079e78448d8892f93b1f502bb84d0146e24f43985f67e7607ca14da9a0bee9f2e5890515076ae4d0564c3c0432c0f30fa8a81555046d4d1ca3fcf1523ea058f1be9)
(k 7 14 0x38e4c54360e7d22a9a331edb621c4615079fabb8ebccb4f8ee0ec3e789f67a0f18150c611cc268fa95c3cea4e307433c90ebcf29b083cced5c548d874146fb985f2501f0f9cf23614d1515ca68f15e7cf40661e73eae1e0531b05cf7701))
(k 5 8 0x19e03423b8ee0d1d0343c0f45997b66700f01cb0043cd5c0f0d33af))
(k 7 11 0x21e0e92f1154d0043dcc2ba583c931386c6a239c8c84e1b09c22a58dafba8cb0086a0f53a524546ca4498ff802a6430273949e087e02e91343f1f506c14af9e2ae60e0146c050727a53afc9c0b960042a9527124466ed69a14c9d454d1246c499246c018664d342739150761)))))))
(br 94
(br 92
(br 117
(br 66
(br 163
(br 192
(k 6 9 0x21669e2fa063e84a0792374c72c31018899608b2ccb07d90040e2a04af20ec69a04d3f389a93b89ada10b1e64226c74935790c68be37790305)
(br 204
(k 7 10 0x2497cb68492f91b8181a33d998c2b8383ebee444abb8cdd31cb06e621b4345401a7b8078e27b6d7806c646d9888cb03ec80e2a634d2e45cc2bb857b649ef120e77a90d40f59300f54f129490314e6b63dff85273011dce7361991a1ea44b980fd7f1dd7f76d05)
(k 8 13 0x17dd614750f5e3057268153c57c46d2f8c68db1e61e40c94570ae0d8d7338c3d43cd480a6afa0f92ba8428fc481ebd217e144af34a1f47caf19ecee47903c923f9602a9e2891f00ec615794d0c45386b18540faf09c076622172db1239806bef2e9059bd702a9a318022a2212474128a654d41407df4014d4f11ff049af030455c9a018d414088a8a703125b41436340d03cc4a765ec8da2a18a7ff7426844358c354a8a91b80ca524a93ba940f5035f05790375cca80a930a0f5e9cd)))
(br 170
(k 7 11 0x3b4a0153423260285b9b0748c2721c907446aa93888a8e3429391618e6c99b81141023167d270154a3eaa8061118b1f34740a8195f10863cc460a9e209c4462f208b1e35357446818341183a438e1547604550931a79cd110577)
(k 7 10 0x10e7f6c70149f28163998629a5983c6f18103f2504b30fa3aee151e49ea5398c2a22be4e26806221e411599087a822fa4e02242cd0f507f7a9529088c1246e061b98bce6948e9c838c2103dd59e38c6743fa99c0c4281c08c41d19e382813aa8a821668552185777482912e9b31135)))
(br 102
(k 8 12 0x1acbec6c0549e741e27cb1cccc725f244b87c82801c718ce8e84f918ae80205ab0aa681e010053401bf17e47ee0a37ca5f81b06c7d6bc1f5632ff640f15110d98f1b1b2221b2ff07c9d3560ace1381e55b58153c5d20ff83cc2ff5f9014fdc1bafb05fe3f705c71272e273746d6c17f8fde3c150f316d9a0bed3ec8774358ac6b6afd8ddc71bec7ee23879b75b6940facb93ec2fb3f70440f150fdc16ac0fdc458c0f150f301e606ebec3e456344b836b6df64fbdd8581)
(br 48
(k 7 14 0x2044eafc82fb7f6183d035e03c3e4ca078d93b022a065788107bf06f2c22ae0380e9d65ec986658db188e9d06c1c55341be31fd024b8226a2a1df1c1f2810d839caf60e82281330fd86ebc140296605890371f7ef674d7b38362cc9cb3974314fca0f3383f75e1a89ee360a07fdfc748db3d9a4802a691287618dc765c1104765664e364bf23f97d88b2c6b051b5b31)
(br 78
(k 7 10 0x2df2862fe0e1acfe671bb31360459b380e9f200e5f60a1f22cc0a5f659b389a1fbe53103e44d2ff1363ecb302978c0a180ae0e5e29f3ca08b382683ec8035e3646cfe17db659c143e40143e63ecaf02978c09989a029343e4057f00700b7a8d87f52b8387cf2805af8115)
(br 54
(br 192
(k 7 10 0x3ac70051d0042a9a421f20e98d489a33888671d316d0029a1430a9b8e1e53413615fd86671d310060a0aafd12ce232e02adef86e532cc46b0ff72c7057940414cb0a82a029a054bec0a1ff10b3712bf671b)
(k 8 13 0x6c9a19c446b008d8a82a6726a187282934ce36660c47fd1a0a87c8676500a862b998543e4390a888c400414ce66008a8dbf8818d3afc028d8af296606ccc142b862cc7fd7ecf3ff9a17e4d66259b3836310f51b4411c8d594339a9b444732699c0a362a394d4c7728d8da1e93c6d34ae3db3999093a4d07a8250f90146c6711150ce0ac907ec9b8e3c98a18ae0170c1502bfa687b4f1673397))
(k 7 11 0x55956014ccbfd7e40d9997d966bf4e9b29a3fe1980236cb0671f3a0bec192ff1b05196f69d0a80536fe42743fe0297d87cbf81b05dd0664d0046c7fc3594227011b158f7f1000c7f8d978a042d879e18d92fb01e2711150f92fc5f6cb17e58c010f10d56f55fcd58856f70f301fb7fa117c232d938087c8aa685997db2d0c1fb1ff3109ea32e2475668607c8a89a1fb1ff672d))))))
(br 114
(br 180
(k 7 12 0x16cbe4e01e7ffb6820772c7602aa71a2213b34c42a8ec38372a91a088aba9381575974d0aabea4be68118db7155fdc1a9b83d3cc0ca41d134d6ed2cc1e3250e72de3b6824a1929a321345406a9c68883a1109f92114d416d03a3b1901e07599da08a6971103e9a655f57)
(br 131
(k 6 9 0x68c4662f9b60d39412240aa6af9126cabe1ccc011c50e8900999dab8ce49b18cf661c97c541102fb6098a988d8ffdb5f00c0d037b415db0848dcd538773af1b)
(br 173
(k 7 11 0x49ea360e84f5710367039c38dad827aaf8795f1cd6e1c6f376c6397e448572e047400df8027657e58d86840854cc9eae206f2c9ea129b6ca37c7e53e4362a0e09f2a1211425fc99706e36275b15014d17c508ffadccc5f6703b5e2dc1d663987e99c38660641c32ec9cc198133218902d8aa6af92e03f75cb621733301570043903f6246400a693d42113d7343f5cc4d5f31)
(br 187
(k 7 10 0x102b341166e23ea0c47fdac10c98cd5c1fb87980e2bb88fc8974d0aeea761f2008974d2bb8c083a10a689a5789c90e427010e427017912e3b122203804331ff15e2426908032b908d67e44d33711b150134cc44bec2109a23822b4213d46dc4609c411134849c540db5018d)
(k 7 10 0x570d8074f913d56662e6076ae0eb315c6d045705f6c6af0aeca2a1f22695c6cccaf23454cb2fc8db0fd157f054318946a99660dd78559c440027666ae1c8e811351ca081f331c57c5f870cf7c720f97c046c87498d243999a819e696e1c39e6c98d841d7390cc336b01f2661ca4c44337153973d25)))))
(br 113
(br 99
(k 6 11 0x19857332339421e246c9a069cb98051b5f0cf57652d604b5028d99d483c33a062489014ccd44e19ecd5e0bc45f94687e94ea6b645051b77)
(k 7 13 0x37960289d8b26a089a053b8d9989d6ea982683d7c8c721dc74360f89cb0972fb468112fb791dc1f12a6016279405044bedc4cc051e9dc1ece1a2745fa740a682999c8d044099db5dc74338280545658eea967ab0cf96054f900a8a678133430a957330442061c8ccc72820da9e219bc9195235870230e72205dc33a488c48e846a254ccf96051baf))
(br 115
(k 8 13 0x7292e230fd31d4ead021dc74c4ce408c73d0c1b10282270de581a5dc9ce36da0b28938f38c09c607388d8a833ab1dc6d9f7c14f6c6c2bc08673d1830f5236660ae1fa388ae1f5673f72354cf41e221ca713b152a60411c03535d0a9e888a9db1b4108d210a71a466a2d8627ee36ef5e298ce27150671b870d4351b7d2a4232bea47d5ccc1f9558671b1a8671b138d4847d2302f142b38d8fa4eb61fa08cd41ff578425b671b537701)
(k 5 6 0x6c1b77af06c3fe7286a608dbba2808cb4d07e2ce221c81ff39e59d0d)))))
(br 84
(br 152
(k 8 12 0x340a3a028d8862983f44f90d8fc8081b350081b010e8366a3f21a10c023a578046c141c07002360045d1a48725023a1b16e1ee5d936d0d132bc81430d38e02076bc8682218049c1104411894390c87011d06508ed8ca1105870462cccd40d1820f732c3d787dc10fca7c7daf2340ecb03dcfc414046d3c498550f72e80243123a0464c3b01270ec9306403123a6a49997beaf27a80a4f21cbe608ab756589b5011b31)
(br 102
(br 113
(k 6 9 0x28086646198046d0cd3e58e11238d0cc33e50140ecf8c43cd9e740718b1c13658d8bf28d3187e35e22960db5619f644504366272d5e671b0f)
(k 8 12 0x24c546534019d01e696220283a0f01f2368fc8d8a83f08e220a382fcc72fb1f94b0701e74d406dc43c498783b18409051c3119a70670f19d6b038e867150788af0f0a838896893111a90493008d82a234f9b2153903c47265597dc150f30d4371a020547fc0fd9055b20f36706c643903e4d06bed542308e4c18cb86c7446e599c4bcdc9888259708c9c3602b603d040ecd8031e6224740f30fc80a798d23503f2be29b1d23196d13))
(br 62
(k 8 13 0x472d1893c0651d07baab934b5041948e9a11ccaeaae5a06f6cfa003032e1b4d0814b07a74226a594369ee0048c1e9d002369782ea0d84d27e46a5956d5d3ccc08ebcc44e88c1f5e9e03a4f679d0781ee962583c4f5448e44e624ba689f9d078be46aeea0461eece4d0541e62525a2224c3c06ebd3df40f03c1b4b4fdb023273a91c930f2d0e4029e9a428a99b651485f0053c3c44c0a5baab84f59d0a86a0a8b61aaa84eea3f2d65723a583cd94f3107)
(br 52
(k 8 11 0x2d11cc49e10d5e9e36f2c134eb596a0850a695cb42052d3a3fe02934aef2894f3313c8909c8c351383f6391387b8c139139892e9a11abba96889be13ce5bf3a0b49e361e0fc8723a06cc53d2c0d87ae9021341f207ceda79b284f271a874c48cdf4e8da1b0f06dbe2583e4c4d899b09a4e68ab91ad81b05027810e444b5343663dc29918fc96ab9ba6f8e49ea3f26c84e0e7649eaa63f2960f30486df15317507)
(br 192
(k 7 10 0x1355c4f099389e27808d80d8e96821d48e83c0f1b4f411be5a1955cda16a0b52369e660375e624f0a6138fcb38279d9f09c8cb44426a08894998815014d971b2153102a029a4e12c4b2e2583f4407e474ca5a32744c7874fa957002420084bbe2a0f01f901754b1b07)
(k 7 10 0x36a360093803d3e437969e0d96a084d2d0aeca2a55c9a9f20092c6d3ccc4f274533047e52d1a13634035309c35c11f9232d11104af1b37674182463f25a0fc8081ffdd33c3e77c546c9fb97dca637bee8d90448c9fb608a69bad9311f94b07))))))
(br 76
(br 152
(br 204
(k 7 12 0x2c31008311d0b270e1050b5989d0b1a6cc9ea4718584480ad924c4b3136b629a6d242c0c6c1d0982224c1406cc155f4061fbb3c1474124660605af4e88807e94c6c14042c0de798b68006acfc42366070af118b0199e4287e80600636154c214771c42a48d95e227ee0a16014131f9cf00185110fd0851d0b3f73135)
(k 6 9 0x3ea14047d0be2030a3603b6e0606c75f5b4045f4cf31270030a19ebe02fa36eab60885285270d2872fa94a146c1b036fb1e07e6cd9c17c7e46c6b0047e4d4c5d52c1be3))
(br 212
(br 117
(k 7 11 0x13888d41fb022624d27026ae4741c6c26808623a11275b6f506c8e00a6a361a98e78b6678da0429b7b81ead12d9fbb3c2989a743f63fe623a03f63a72350d535b31b2cc9c269e89c3f72e225fe0cd2261474c41d4d972ccb6a608a3459bf880f51d471ff4b0f3)
(k 8 12 0x15c3a5a0043a966206ecc0f1ac741d572696a08079abd780500352af022583e35670280798f80ab8dd98448e8af0f35a80ab96998014d05b1501570fdc37c55bd73c00ab9692d3e416a7e741e2ba5c081aa253fc35edf2bc0a028a92c046c0def93d48e27a9a8740503f2dea0f31501310701b1cd79fb81e696130313395cf41f5e0111e388fc8e21e6ce11e0f36707e4d46c4e6297661c9044e4482a9d1fba8ce439273100a8c80634038aad4965d34af0f59c270109c076f59f572d11))
(br 182
(br 204
(br 32
(k 6 9 0x5a57e58572d330c4468096d08312bd9a3433a4d5e5a1e04eae5b3a2215e018d03718f69a08a5c114100cd4011b05013d5538363505cf04c0a098440a362753310b)
(k 8 12 0x27a9a3961699a8ce32bd882d3313e41c67839895e13d53f9a572d11493d04f5d124838572d33a909f57968880a57010f11afee1363ccfee0453449036f92f887c8351b06c0c1b08a68367906c7fcc73409c6a1b7f72f887e8c708a49fb87bb8c2c2695ccc078081c8a8c87233a907e098e6f8b4c5241c71816ccaf00988495712649573f1186df61257d43f4c4b444050060b3e0c49c3ddd203f4c409c3f4c40a02e9a538c35051d24e3531490bbfb))
(k 6 9 0xc47e46d2ccd970721ea20e6f4892410d81e0d859fbb8c6687aa6e5c19a3f236aa59e28361e962206cbed1016c71885a0b113549cd015d7c4b43ccd0b115b5d))
(br 192
(br 204
(k 8 12 0x15e509680dd4d98ae5a6615c3fbb68796888f6189340a0207c24828dc0c6c37972bc4d01e69f41b056d113444d0be2b73fbb68287c806d100a06316dcd27df4971340b530a3a162bc6c00969981b9f6793e3a1380a678ad483c041c0d8781e0209c9f6d9d0677f76d0f2d1103e03970fa3e07a818d83126808620da68e80618e888938364d00a364d010fee54c798289a9f2268d8a6623a5393ed61fb836935305116d0b6f5)
(k 6 9 0x1b6903c043455c1c749d07abc5f10aebe20d87df996888269386c040f80c6c1bec85403b32704efa6f56d110be2859716e5f10f900f34557d6d1d0b))
(k 7 14 0x11974b8505a22411b42dc60ae5a320b975d07407894b416360581e227eee30220dc3d474e4249b9381e0082487a87988cfd86703fe0fb608989680e11b31f9748da589a1982c040b1d12c465c1a8441601507352505bf8e68360be312411468c82c0b0d8c43108b7a92cbae83510ea4c415008d80e4f92bc6d0435598b4ccb30722701ce8316d0f2d112129)))))
(br 68
(br 204
(br 102
(br 117
(k 7 12 0x4f9d02881a9570111f974d09e664d0b1913913078032c5b54cd10ddb43c4504012044c9a112700182a76149f27f62a9b724772740b538e07fc541f1fdb1e1604368786d5553111d0041d13088508e8787894e9504cdc508f43c7774089e863a988d3a8764815f8029a1115046bc6ca847a321ab5804e9009439fc200c39c79b687c8ae359f90224f1ac289ecf494f753051b)
(k 7 10 0x1020509f2811d0dd78ab9d0795e9d1d2bc579ea9888e2b503c3c404b44d324cb00bb8e99632d3a83621c9b724cccb2d4da66af1117f5e44abcbeee12bd3ea796015dc046d3c4108c024e27ca04b1408468c026a008d85213b9864a3413913))
(br 152
(k 7 11 0x1b0993e7138c7e35e0d41413e586ad63f19f036d61a89c454c06cc0100415c69e04c041b7d01d08a9ce8375f1ee30c71d14c4402da044043fb97c41b9571ca7b9851153350a75e1987d6f503faff2a78553011b050b)
(br 182
(k 7 10 0xb40dab935c7960365a9a15f53660dc04b55ccc09c040fafb32780780ab968889e02a01a94d2da1134353680c155ea11ec024e9ed342cc6c0427008493daf11577180f4981ba41a9b436a65e224e5c116d00cd52416fecc37193a9a0374e13030233ab327570d43608853011b6d056f50b)
(k 7 10 0x2cebc5a0053c5a66578b44459a1abc1b2d0364baa55c04ccaf27c4d13809688819874367a19874011b05af1340a0da9a031b6367bd8aee910b2e24c6e0236061341157010232f3a4e0221b4f4d07449a9888b9011b056d6f50b5b))))
(br 180
(br 102
(k 8 12 0x353313a1e20501502f63a09f2021d1f9274035616a3f34e0f1112d00a023574805cf00b9f8e4f94080f92cd9d41502af889a9d02dbd58e835a70289c3689e9dbd457854f436a982a486d0fa1110b04e0220b4851805c36e9f21ca5f241f811d28ca3559fd8336281350a3354b928a3354b89ca40ea4ed43e27d1111304eaa65bd866da008e49a2096c744d334f91342dbb8ee385b414b89c536d114f)
(k 8 10 0x650b5042bd993ccc16d584e1fb650b0a6164f578b4447d0b4650b570f309a4e134b50426a799801b32bd3c00a6968889a05196bfce96787ca047d7189e9a1e616522dc74d116e3a0188b680581d4b2a0805844a40b654d7193819d4b28b5058e82ada85a3e275f111d1575b04c0473db4053503a4e359d0b19400d5b68ca7138cfa024e16ed38e00888879b38dd594d6cc00474141980802a610c74673e0cc226a97b6e34f77))
(br 102
(k 8 12 0xe86c4707aaf0f1103c404b40d5dc746d4b9983c4fe596a02369e09311350046f340c938023612836326bae146a6011110a020be494d11a3199702701811272e498049c449f1de4c42bb808dad8986a0f25c6a6607e5c8e9a2d95681971d02a0f64c16140549305d707734d4538164db44ea60f110dbae9717c50ab61b75c6bc79a156dfc402a140555d72165eac70a045411af04c22a1d90daa6e100c536d9b05cf006b905e91b0b)
(k 7 11 0x1bdb11d5ccc2631c011b3301f5e09c640446cc06c44079cf99d78053c5712e3f25215c3666115b06ccd4d6d86a4735cb622aee65a7199f2e4bb8c3cc350da5ca400c9a1f21aabeb83647cd71b98520f54290b7e609c6f51b2b80e7ba56c2c2784f35af00b113502c6f3f340464cb7668eb680317c5f4046d6c1be377))))
(br 52
(br 180
(br 152
(k 6 11 0x1a43df4418e789e314d83deadb40e85acc03070ecd29e0e8ecc49c7189b250312ede0433c702aa1ecc0c673675652bce31240c0a16221d816431d3135)
(br 102
(k 7 10 0xe91b4078f08fcb3c7419877849e748742f1cc5810ae9a26a78d5d203c5ba36bf8886931f904f3c6474c41f929d4c1e61f4da9fb636c940f6d0f11100fe1168222a9d41ee3a17a20d53c40d42c7c66f20f72500a1613a7be89e330b41d1319039b17f7416dab)
(br 202
(k 6 10 0x4b071d21e2161983a1600c0e0b2720b2d7f85a16838653f7679ec2c3e407bb589e66278145e21612f041e040d64ccf27938863a0e1aba403c50c2a537f10d6050f1cf1d0b31)
(k 7 13 0x19432c79fb80b315315c2b8ae3509b47041c6b17885c080f7677189e9a22079a213af839d2cf0b25c4e22629608253cb4351883be15c44825a548d4630a938661d09d340884c9c3ddd31f61a8741d134224ed61fb0afa21abea9a49bf42175603f17a238c11db652700602c54218e8ce86a595a2ae074e381074c42d6d88af8831cfb76d5b))))
(br 96
(k 7 12 0xd702619acc406c0998ea2259b8c07bd9ed85993e1c267206e8c0824b5b99621ea06e888a09a202d94220627a68a6620893c3407a8893c0887a994e41d02c47443dc9c29135c60d81186524f7498827b983d43cc465cdb578926926b8c60d9ed8389a14f1a786b07af8ee3a4f3447515110a7a4c474a7b9d38e19c3cca6dd4f0d1b)
(k 7 10 0xcc160a475b48108a08312d0685f39968224f0ddb1bcd1940d84aa6162d7505aca0da7807ed87e9b65a22e62784ad1110449c4f1b13c4d116d0dd706f8c1682ca4110d00b257513c5ae67483da3250dab97)))
(br 102
(k 8 11 0x7880f9e0b33c4c3301d7e9d1d13a3a1600133bb8ed7fa7e38cf3d898cf3d89e2c089e3f113d4c1e619c3cd9fb603c67c503db44c3c44405a68044d4f0da266a0a84e252b9b43c444a907c8db12c509313293b1d3109a11312742213e153d11490b0c65f6010679f333b83f2c33ecb7419c78dacf3f3a0721dc736b388a78679d946679f15455f4208656e1ee074647f741496d13ab)
(k 7 10 0x1c31cb5367807cfdb0374f3302b1e18e7838973f117889a3153114b01ee961e602c746d019340ffea59423b6820182217c47f411552932a693865a90ffcbe3a2aeb60d21efa20589f5627ed827a82f3c74c5b403023a21ee1d80eaa1da7be9383a34954441ffb28164f118b04a16062ac43cd8ffd96cc4319e328467e1ccd3f6c3b11346431d313577)))))))
(br 180
(br 114
(br 162
(br 226
(k 6 9 0xb1491d13ab807a6af881e2710c755c7c1ee0fd9b8b66f96c1ee6e4987851a487c43248e80708a49380e2f93d75703)
(br 202
(k 7 9 0x17cb7c85f255022066f9a018892f96f900caa2a8625f77937cd9f5055038f300e64a7881afa8066f100c64d3a6a78e69285507ede4dc1b8543e43b0e8697c8550f89c5425a118f4e11045e5226e9abe217c91adf09d157c41ac22f2bf2c9cd0f7)
(k 8 14 0x163ba045b5a347caa37c9d7286c408b275c790f72f15f10118d450457dc1fb1bf9207ae078f224c38e822067fe26d7dc17d385f5e07a077fb45113ff26c5505f92067ff5fa5e26391b9200cffebf77494648f84e151baa8374d0440db4142070f9eb468f81d8b26b6d8b7c8154df207373ea01e89871f22cafda1257fc49150d5130eaa2341e124af2f93b5f71fb17f70071e6019bc403cfd9b00c4f18704d4f11f13c61e3cf34942bf495344d01d1fa13b5701e5ea1033ff65)))
(br 92
(k 7 11 0xb72705476a435648c8490dc2f901a4949c81d296d07c0361d7e474d406c682f1295f927110654d570572f11f106e9a032915d949d7c28dbe44404b6e48811a8e6bf43e25e200e83ea61dbc604690e477240df23f25187c9bce343444a40e80cd4b900f094f10339142095f9270244301c543901849383a0f1ffa96541)
(br 102
(k 7 11 0xf883e2224e410943e23a0e8aa1f07b8882203c446acab0f91f16f903e24e1a872894f410943e23bba0d47cb62b8cdb83a4f09e9a1d08f58350e41e9e821d0da2fb93c688bf8800c240e6a3688a08cd6d548e8112f907b81ef9a0226e7e61c874d3529e6268740e025adca15eb023ca9d0aa2801118d5f1271f929)
(k 7 11 0xca0e8de617c41ee3f25fe4e0e00d24936d11ade66a0fca3415228031ade64e220e83b523253c0e687241cd0d88e839a16508a68ca1103410223a3285254db96e3f3156a5941c5b8fc857790195594449c1d0884f30457c4a47e4d100c691da965415b))))
(br 102
(br 111
(k 8 13 0x2084e3e110eeaa1f13e9a9841f0bd6258b4845043e89d551f11127049b155494ffc18a2a7feabaeb16103e1c87b8eeaa7d0eeaa3e26a2c55585be43e41f022ff2ae032031134ad82a3e4e1b5dcd424cc9c5035b115b586dc1ec623eae0c47c9c21d89a26dc903b01f294e2f8d7b1f07c5a5040180f8c6bdd8a09a86281ad8034300f14624a6d61dd0aa2a8a9a811c52186ef6821c86a9f234c08c40abfe91b3a224e1b96c9f531408af8938a8270f737550cd1f9456d6129)
(k 8 12 0x15c5f0a4e49c44395bcc1ff448fc9493a1f23a187141e1d075df8ea18040ab79b740f0aabc3e4dd054a47e5141c33078ab4f8081c0fc97d83fb3343dfc08ebdf081d07a086a58e899984759e8891a658057fd6cf17e01eb044031a3f217e01e5eb046367c0ed5cccee617f9b703c218c41c30e38c6743ba18ee63963a21a683d929b724308d7acf66db71b6c4cf742bcce6a221341ef6199353e422820e886014d0e4449c0cc9a3e375f11341fcd2507b8cd456d61294f))
(br 98
(k 8 12 0x29d7806cc2f93826f143f595042407c7756e4e062222fb76d013522a81206d1026849d956c32d7821d94d50c036603e3fb030449c041103dedcca6a12022124e026dc048ffd5594d4c5dc1543e7fe629b024d76f98af88249ff8187c5f11b42463aedf2dd08704aabfbb5c0310e06048130eab3ea3147cb30327c964f83f34397c9243f42555fde6c628f8c56f802c9bbaa8481ec5b3033ff6561)
(br 126
(k 7 10 0xcf091353ded0427995056c3280b666aee6289a16e71870d36e1ee6a669e2698b085343316bc19e2b882762b0808413b1c83c014d09fab7dd23d94cd3c30ee86a29b741f2c30210d7e8207ec3e42f87c8083ff5f81e2b0e4861433db3c3f890f8a822f89c03c5618f65092f)
(k 7 13 0x1c0412b60830f6607c883ca125e01388b881c04610226a770a56ec21eebf03cc9f21847e445c5142404461b310e0f7352ff333d0ee0f33313e41c040100ae26604a7c8617d8101ee07bbb81ee526a228a9e089dc012152f1114fb0bc51584c52c0901c12195053d0c6500eca4e021a80b66194cccb1d4f0112f1329a80bb8121a4669e01d3ec2405841529f612ca36998d165077b9f)))))
(br 188
(br 96
(br 162
(k 7 11 0x654583d39873300c04121982939e90724d0f519da41b9c99809d25fe454f26c4a37c87a87201892727fe61b38c32ff9d6515e051b268220623f7c1ac339293a4fe45dd3108bba2790e1e01a7eb7c81148c383dc0dd7d61c5f50f73906edf206520d81b870f1629b6bc3817fa4bfb87b9c98635e3cc499ffb5e7ec94070f03652d)
(k 8 11 0x169480dc3dc49872d29331942243086ca11b3102d210c8aefa232fa4e53c749c8224f7310a3f27493c223a4e4a4bfc0fcdfa27ac34b50441088be189c844a408e18138a1d8e53dcc1688831394f0d03a11311a4769eee4e13d9dba13e14341f107a8e317e1c3d5944f4481274a7afc2bb89edd0330901024c40797f96b2b983bef8659ca78698ba4dd0fc8be41f90d00e0397894dbd43f2fe279865f8fc86f58534f3581560838be749cb58fc81233c32ff2d291b))
(br 114
(br 162
(k 6 9 0xbc47f0f99d29023cc0f343d943f4459cb8c0febb10459b66ee8ebd703f61b5f10e91e503cd0f909f35f5037183f61b07f4e93f903cd2907fe8a21ce49fb03d707ec9303cd6525)
(br 92
(k 7 9 0x13829e91b07274af8d928296d0a4d70fd390a46c1b1c8726e4719072364a7a10bae0fcd7f346c3c279390a42cf98e61eae3214e7ae0f252855fcd1b00e5f609204123fe43b5dd77ee341a9)
(k 7 11 0xd99845c601c0701088a80e01089ef5807894e44413c23422a01ebc3d3adea8a09c391b0701ee721b3338d04bfc06f340feb651ae3762e62781b25c31a282276f9075c6520a44ea7ee8a9852741b13ce43ca47e53cc498d8e49514070480404a3f3ca5f613808a89e330a44a3a0e86c044761889e84f08a0893851b0feb0d)))
(br 102
(k 7 11 0x1c8e822360e83c8a06f8c0547e41b9101eb02a0a8fc80a283f083102a020798cff9781542b74bf5c770d9bac285184771b4f736a2801151ba361e77eb09085536ecff9bbae368e4c2d706f8cbfc5f700f0acfafb87c9b29f0f30c7742250f530a0a831399d079486694a146cc24a42bb8fca293e078bf088a9e9c8ee0f610771b8501b3b152901eb4f)
(k 7 15 0x236ee00b089a270ee02369e3090c3b83f46c0424451dc0445af0ee61df310025e17803ebc02150fd2f01e1fac200bbe6bf88c3c6308c27743184057701ebb31841859430b2e687e978cd6506c5493984361fa1521faca11184ee639a5efe2062c5a90797802efd60df0f6561214138184e1b0f707a80fd7f18565774509d5))))
(br 196
(br 92
(k 7 11 0x37be053011bdfb306c246213822821b198945f3987968314984a021a2983f4150f91283cb67fc0d437be19844320f2d0fd1b41206c5e2e66d2d8d02d8f34905abe360ec221b0eccd24fa6a4bae0621a2d2704f77010ee1a621cc2f107eafc8fcc3cb46c770ee1a622d6d5b)
(br 102
(k 8 13 0x7486a0d85a8c8d89cdbae0649c36b6021209d0c270d808771be34f01eff61f90224e33444d4e903c7e46ca40927a0f11410045b11270641e361f25a13c3e4e29f0126b038fc8470893cbfc1e67a1ac7e6741b0f4f300203c0424ed464d47e4240f903c7e4b40f4f8d002348196a1fd011555f52903e3f30abe36008da81df47e614cf01cbeacd1f92935251b41fe43f30a02360da136e5583b4f11a3693091f985357745)
(k 6 10 0x455b00d8086b55c29a84a2bb91a11a6a228a01c9c07350e915a103ebc6cbfc0475e35cc022df7fb2ff03c7e53cc0d879a41b012741b0f117f0cc22e98d5b2d)))
(br 92
(br 228
(br 114
(br 173
(k 6 9 0x2a73214522680d94e6be4e27a90e32998cae6b61e4a4291e4ffc1ea3cb9b2af8d8078cd3e40701c1e15090f9650cc9fa2bc7fe1cbe74b4c08af491d396095f1b41)
(k 7 10 0xee6110116f329044661f2da01f20fd111511a223387350bc41fa5784681e48a87cb081b88c993d47f07c83f4cc8daf1b0cc0eca724ca1caca1fa2f10069a1d19502c7330f93d612d4060197f245a81c3e4cc0f9e924cbf2e9199e8d928c96a9b8154d5f031af87208029a01d5e1f2667628d7c822bd94af379315e9e2660603f0f5e49804e4b0d781803af5f1b0f))
(br 111
(k 7 13 0x195846a5f8046cdf13f4721cb9862089dad822655f1beca1118a49390231619d00934387e81efb2e28c5841cf7c0caf3101cdf037b1b0f072be018e5cc03dec3e41ec3e77d947b81410b65f010ca293901f2dd0fd20a487946949957c072bd6e851c7747ccf655b7b1ba906b020887d07eef8d808857f1758eb1b0d3177)
(k 7 11 0x32c7a77074733a1a0367b9e548410543f4eea75e3b80ea86e8fe31e0fd650da093a5787802bf3892b08c26d31cd44794c1fa0236efbf66007af00d4e789d07b095e434102a1f2710021f2716100352366600bbef831dd0c40f7b2910c62c2198441ece010d4f)))
(br 192
(k 7 10 0x1be193b8dfb3194621217896b082dc703c4a773105a1e77650123fa2aa48645577273b0ee020a61e12f6049ba1a622149407e1c075e216bd7c3cb46c7717881b7b274ee63bada10c03660073c890d4f06e8dbd836623e0361fbaacf6509087410e8e6ae438e6ae365e20031ade6468fc88d1b2f113cc67003861509eb7e891be57f70fd652da9)
(k 8 12 0xca1b0fddf06803d945398ee8487e81e3305fd0fd3d4ed980fd61073031b0f09df03109dd0d14c8d6f3067b285066a94f321cc2736f1650fd2d9ff1aa86549dc04079df7c610086a78dd0d3103887eea886390086d4811329ed047318986dd7b1b0f0d427e9a86c0462ee1219c3f433b943f6141cf5c3f40f9cdaf52de6ca0d8121fa2194cf4048d87a34bc4b7ac0a86aef6617880e110fd2de3)))
(br 102
(k 7 9 0x8d55827b0c3aac25a78d8798259a88800f0c692c6c7e4078d9840fca59683606d2cd417dc541ce2c2121c87ac70db0a7bfc80a83f091a12c1c7e4b4716788d41470711f92506d571a6a2ac3f2e2c21204a82724eb381e9d9f03f20d879a583c4fb25614fdd)
(k 7 12 0x1f50a20b28351386c441b0927a58115082d1105a22bfe044ca4f91a15f270cc4e1d13cca83521260e3327aff96f42da13f3c0c53cd9754dd13f52caf61529e6ca5a36b60ab3a0487b28d605078031980a6b35cf0903c360799982506c221ee6b9e9e9617881b07a07254692c461401c22970a01d3c3d03c292978bfd88d4f658254fa113c4703c3dc7e41f92507dd2d61))))))))
(br 190
(br 100
(br 152
(br 169
(br 180
(k 7 12 0x4e8e802093b04b66128483e13cd3e5b8ba29da782a9f8e9883a1d8fd54161c09da6cc09a18e8aa051147e9e67161bc47feaa0be41f75507f4aa7ff1e451f8280113005674334d983b9f03fb362e124a060aa753b09e3)
(k 7 12 0x1c607e1f256e35d0fc89173ae564b360963c0dc06858fd74f30d23b25056363322da44b09dc21589c185612771e3846c6645b48622b3b4575017cc18feb5c05870312d060160f56148b0496b9d899583fa158275c0c966d843b64a1d1645d882bc9439d61fc1d8a7982aa0802093b70846b5c19fc38073b310aa6620c173a58a08551ffe11d2e4ecac11e375d1))
(br 163
(k 6 10 0x1d8fc03d5ae563741eaea04cdb09d928092f989f426c95ccac4c159d91e16398ecfa1215852309d84988830952cac8f12848991483229f8187fe09837138084e37093b75e3)
(br 157
(k 7 11 0x1c752218833f174944dc65607e568b25019c60ec26aa258fb105fa06b14f311e0f54b2283397e87dcfe0c07874acb30581ebd29060b060c19f8796628cfe0c649f85860c19f898e9582aa5864d2265988f1ba80f8b1261e05d181e05b30323d1)
(br 165
(k 7 11 0x13a0e92cfc2c0fe1086e39b38f84439d137067f6638d06748083819c183ae78380e8a79060f40a020630c3fc18327c0745c76649a84a1129889f01d1172ebd21214e75b98b88d4b3f67873c101f4e3f7ff9f010c22e50a4cc39ee909e0feecd39c6e73e12197660f8b0cb1f5cf0945f94255884fafbebd299607cb0454c10f375255f4fce37383133b)
(k 7 11 0x673606047261204b260a0fd87522e6c964e3c4c6b81a1404a25d5141e4dd2f9750259f360259f3647264a627601887074ffc8f4412aeb478c554240c09c78c41261847b60269c7e118f1880e880d72aeb4e7309e33b27)))))
(br 180
(br 162
(br 194
(br 82
(k 7 10 0x760e87ed8a07ec3f666a1d8d73b8f138b2b8009d89a680233a18021613d486933b10d049a260fe6529b26826832605f25326761206007160fd80e74d49a1fb8021fbeb00c3f6dea0f14783ccd90f9a1f18f10575d3ec0743f73f6ea0762e6c71cd453b31)
(k 7 12 0x760fdc5876060182d350cb3c50ecc40700803b300c271401a082097a81a684d38b84544f5e5258078f71ae351e12762603f604819a94807163581c24d3ccbd40fdeb80f36924383f6939bca03e9e6ea49eb8061f9b668a9d98e78760ec581f13b570073b134d01c2f03848412f03d985ea010b039f))
(k 7 11 0x1d0989e8635074678a05c4cb311617460b8982946090f8abb140c01b153cc03cd18a073ea44b14172b82f5a32a90e2e12073607913c903a271276ea14a4457ed528170905c4d8a57030d43509826060a074c53c03c50175f13571f16f14508649b1a741fdcbd44e2c5762a081832730cea48b5500e098245c4fec788714302c2e129e33ea0a21c27142ff4fe77e27f79b55033521))
(br 157
(br 158
(k 6 8 0x28c2c097b02e9e19e8f2fb3af0bc7b730f65f3e03e2a7223c5445a13b1709c502173390941e64fb9822b3ebec7b9f3b170913)
(br 179
(k 7 13 0x11c5c174302f063d855a35e17d189f0a80ace5e876608a6288a8f47d13dea8fb811f47547dc3cc4fb6c94f6e60289fab27e3f1454cfbd9780a4311c0a264783fa778a67bd8b848c1305bd5ec3d838f64713025a20b2611e171f7025cdef5467bd93f48ea904f18fedd10f0b)
(k 7 12 0x1a2af21a784a1a4761f253568d9886598cc1e0b8bce7142433128d543058e816d5113aaa575d1050cd5e4309e05330785868e29983c72121c891333490e3a139c809391f352943fa3660742507fe3e23d28fb815c13582413d185ba9cc789c586088e164509e3e123990817092539134d)))
(br 169
(k 7 11 0x1ec0c4589829130520a120616348e6760e6bfe2e099f855733b026092502414a40c1c06276138a048384c4409a18f61218b98d10911004babe84784bac59c8297b030b27124029fb850c1d5f464e1870fc3187094f6063dbe9485831af049673f0b113843f051223ff0fd9c583f09e2a2efee290fd3eeafa03331d)
(k 7 12 0x8a3ae785c94c426d11119804af879734480c2d346607e26ea0490b133f733917c661ec24bc2f8982cc3ccffccf15d40ccff1405f33f9a04e7e8c040700c0f263a8fff140100e4ced43e28b83ffc59f0925733b570031f14d92a033ff5f18a035f2f0e35f089dba8e3019d94806012ae0498e28f606e33b7327))))
(br 176
(br 157
(br 82
(k 6 11 0x124b20c1c84e286685f592c8f831325006160591e2696224ac66959a80e0cfc1c8720300c728771350911f06268a04381e69fb8063945097b0922a4d09856a3b3e3)
(br 92
(k 6 8 0x5f581c84e2809cf47a192819ebc6743b300c2cfdcfc33d0ecc03c9b2c1e1601b0d1e00f5c1f07ba8760fcdcf097b)
(k 8 14 0x24d5144b05a0cfc1ced872560581e8967d238c4574b79e1871d982cfdc96451c65e3067e02fac8a1a873d20484f460e3c68f580504e3f460c8baa228564d019f8870e81609392b02c0f44b3e30f31f70268a628d4158382e24fc0721609d5eb35515ec0cd29060bd50163a1c8795e8833c613cd141cc59340583f54cf072b7b02c1c8583caf44218cf1b798049aa28164522489b305a5a0cfcb11c9623a0fd171879ba80b3f725a0ccd7b0cf072b2513476155d4ddcd39e373)))
(k 7 13 0x259fb850c313e858162222a0c3f2f03f17bf6fd0760a7d7522d0eb102f547dccc09276e6708708aa19d8713b0919070244475458c41d05026053f030b933502c003cd09177b0bc167e7ee3df581a858ccfd2c198243cc0917455704ae94d0451f8380cd46a8fb8b10775d13307b4d8903b3f073509a26c0f5cd4f13b072503b1707e9732b))
(br 188
(br 174
(k 7 12 0x643b1b36cbf0dc9e0e89627620f9f2b410c4c60cecc8f0b3f02b0b3f0c5e41982caf843cc0482f0c090580b07aa04e0e3c3312f6c3ac25060bd50243c0c3f4981225a79c82c0b0481e9e4e89cf95879a08fb8be4182c968202c7612c44167e36624f81e3b5f058766620c16609c89b540b20c4f09a58799f81c84c7dc4bb10f39f412b75)
(br 162
(br 194
(k 7 11 0xb4d5f54b142b13b3e4e8ba686ca0958820bcea69c89808b9a528b4ee187926b799145ce4112689a06fbbbe733b8e62104562627d860a4f63c2c090581c5fb205b7a97a80e104245c4d098042e4c1781ff2f10bc313bbe45a75bcc9d45173103)
(k 7 10 0x91590c45a5e289d0593a0b1f70266e2f0601ea1786c54b032a49d54e48638a11e9e6668b8493a25a742e1205cdc4dbc40d140ad040de0e3e749dc5395485204a086218828138b524782e5ea04ea82e633a1e4c413cc9d1f79f8f3723c1421c7b5409028042726149d63f77931c30b0321))
(k 6 8 0x83d502c362b9f00cc502d8a064e018d8960280bbf01e7c3c0cacfc0172606362082a85a6a182eeb00bab419f132b21)))
(br 196
(br 182
(k 8 14 0x124e33b2700c033f006d24a34908d8ae2b8939a7e0aa92698f16b90e0fda49a7349470c980c6257210478cd40fbc78b5c668b1b93ff35003c3e6b5c3cd721f342c0cfc3d0980feebb36e4ffc418b8134fc769e21f20ed721f3ae2e4769e39b9e9f0710f1e20ee1f35ae064a0621683c306a4e8140c2d067e0c43503c0cfc2c00c269f79a0271e67e1f3062e00e064a218c426320987813a6a184d3f310dea5e21f87c8985e781f858190c6f501c61b06ac2c4fb170f9139f212b)
(k 7 11 0xbc253f766862848ba29d8170905e17094113a109145c24442f10e113f3f76693e17210b3516207a0d3cc7c188f89d05a08185602c0d042e4ccac4181a08799ff80b20dc6838603f706167e4a3ee0ccac0fc649f9d0704a769d11172bfee10b3503c3270815c197f9f858d823c1c94ac25e34175d1))
(k 7 11 0x445984c2362098c89505d415879803b49a8dd3845d34073b2bcd0327639007b1691c864d40ba68ec01c8b13174d02e26764a0981e6098b838c95ba80986504e4054bc409a0c6cf81341dd04ce109172b2173))))))
(br 88
(br 156
(br 114
(br 92
(k 7 11 0x17d83857f2b04e40760b7ceccc57f299c44411bcc1fa2201d07241c8f99839111988e6b9ca09e928312fb3383f400f2b04ec0900c688233151919272394138ac93b02316038de6230e6a46648130e2b21cbe390567e620afc8ce244582a0f8afcc39ce49d8be10ebebf3120ce62af5fc91b0f)
(br 182
(k 6 9 0x8f19b25209c866070336bc38c843938891e280e13a483c47927601c3c01c9c641f923347ca125da8d75f707251b)
(k 8 12 0x1b1c8386a1b0789dab0953ce5041b09dae2300fd4b4e84c39a80f755648aa4e87b9a894e4440961c1ee6a346c49e62509e834a52c586a8b4e87b9c9980881c8d927601e1ee8900f4f30f7255f1b1420f73303de2403d8b4b0e294462c5f0f7c90440387b998b543a7a0929c81206f0e6287bc887ccc4480aceb799c87b8252a8c8ec670e0e16a07a31504e07dd9d2cc07dd4b04f0c494f6bc2a8ab74310f19d6f3113529007e4af8d84388e285712c93b5b)))
(br 169
(br 152
(k 7 9 0x121288a154bf74431252308a9e091887ba58372a8491455026c459824cc3df47540503b550107188088e81ebc028d8090a259be0a60cfc399a7855b11a43dc2a9dcf825234b0558703dda4049b1d9a77c55230fdb33f)
(k 7 10 0x462509017251b0153b0bcc2e03c23d8f67612320e2e4139fabda42b3bb302587355146a87c5dece411978245ee1dfdc5cec2504d12281fa311145c7dc522580e0fa5a79f888688b12f3259fa3896cc1152c7c45d50902e2a9f838c11e88a9f11cbce74fc05c3f47dc25294b910227e1485c17454b1f4f33))
(k 8 13 0x37d7ca46fb997cfc6c4119e014f708385b3b9d8e6771bef652179be4b733b9f8375b3b9d8d98c48411980727a5a281cd5c1f8427b3025e0f699a79f8073d01e7415839045dec170662e6f97b7e96e14ed0c0be29398aabfe46120880f897829eb33f33573b012be3304a87b302789c5dec4b0e1282738a1183dc4107e3d21c722f34b41b129465bf40249e8296114961e606d3c41b32f33f0cc0bcd2eccc10941d51f70d20243824ec094177d1)))
(br 180
(br 114
(br 162
(k 8 15 0x6f83e21a0ad8185984818d4110aad2a303069af01e8c0d04076bc5701ce946025183f29db79aff86b090bcc4024ecbc0412b172c1d2bb5ced588b0235e4f0397cc49243f627023160081fa120703350743b570125e07034100d929a2a19a4a9a0aa624a2aace2c2cc27140184aa9f884a559d3515eb60e83f7c6283c0ecd04071623f122a9a81f11dc90438f14db5d5c0c696b80e6f1278e6929dc380fd92a68895707473070fd929d879251d96d46df03a1)
(br 157
(br 92
(k 7 9 0x2bc7fc860383e8c1107afc80e5b2180fdf15c90a14d6903c7fcb34301d6650a68ad4956468fc9d60f46978872931d83eaa78d0a83c3e4c51a98a0f1e57e06bf200cd41ffd7e9fdce724b30a82a1f2aba90fd09)
(k 7 14 0x3f5acc5c9c83c688c94f13f1424e41f0e12a6804b1838d5b33168c440cbfc7dc0f0e84a72286a51227943524a9a128d43527870f7425183ceb0c61f28af60e5188819481e1c87207f143cdf8929deb8861788c97f70fd099b0e4793b3ff5701c1ed1888184fdf2adec07a311ac64fa14d7302fd1d074121103d101da14d0be096303a95b))
(k 7 11 0xca407088be5e5b125922868c0c1e52686a4070180f262181fa9f09c53b735703485f90aaa849d88e282d9d838440c5bd12700191c647dc03439483b8749b98390e45a1cbc3161caa4e3ee1a49dcc0e9573516030543b2787291135)))
(br 169
(br 109
(k 6 8 0x8a28947702496231635444c26f825dcec054ee8a9622eab7e74259141c45258883a11773f)
(br 111
(k 7 11 0x16e2e764a0180441c51dc943f43b1f4ffc139dcedbc63c4784b0ec223c0ddc24d3ec8a8f151145b87e4940a06ee2e9621d84ee028c202e068261abc53ff0825fe77d103e23ff613ba2ea809c3e2f0e27c0fdab1703417b)
(k 7 13 0xee3a3307602af03f1e02b143f4ffc439a504871f1c4ec9439866c27718a9f62e4ad13151b1e961983e2c27703b87ea1828678a7fe3be8ea866468738d4b110af0fd676f978d2330882502b490c0c57c6814aa03f63c4961ddcfc417bb319c2a08822c3bb8ed781d8ec380813c39dc750c0104b223ff10ec23e0bf514458b774b0c11f870a474551823e5587773f334f)))
(br 157
(br 111
(k 7 9 0x23c250187e9a20140c9e2e960030fdab05d502e4a0e2067fe1fa8f1c4d19f09f64a8f228ba580f881b08c28a2ac2f3930819ff81cc390e065fe01ade8eae28731781c2e761d80f89c5e1ce714cf03f40fd8f679799e07ed58b8181fa5bd17b)
(k 7 11 0xaf007ea7d6c2e3a86f60871daf01f9ffab8730e96678a2d8663dc3d7e88960290254a5e58ec7472b04fcd14b3326a1a787b0328c4584b0e96665c8ec060cce61ebf141ea798b160761c3f94381d7e88b934d4b4433ce8140977fbb33a0aea9ef040c0ae0a1c4b573b43b3))
(k 7 12 0xcc04a68cc72229ec7e13ea2e3ff0622fae4a27d0c12f603eedb33304b33b3433f733b5702557c24ec238a10ecc399dcecf612061c2aa76009553b5b1110e093b77d12703a3e209c3a9ed5430cf146fb14240c00dbc4c4006c5df9b31d5450229c21fa0baa8637c76620670e29ff89ab30069ac509027deb91e3363ff3b314b2561))))
(br 188
(br 162
(k 7 15 0x945d508a620602181d98241784a74c43f4ffc1ca79ba1204eaa2e2812027146197f9be8a62964a012c7dcbfe7e204a0a761c3f30f73954e28413954e482b0c9552b11e2ab0e8272a90ac338bc7251a43ee791a58c553f103f10f8701e662219916771c0a83a74430f40e1fa9331587aa0fb30f49dd9498c3110fa341032d)
(k 8 12 0x114fc43073d2434f04a58391f71796a085ae338c0fb8a8551f70781969c80fb96818b33f07dcb7149c3f1a4333fc521c87c501968d89a0784b17d99f89d1f72a821c7dfac1c5e1e5a060aa760fc656e60646c2d1043cc083ab6696209697fb7e85a70a2825d988831a596bc97f809d5044b409274b51412f54249d24d8c390193a3d87112d2ff411f70e9072797c81eb722709766094177d1))
(br 196
(br 92
(k 7 11 0x12181b09c043b95a1b146a121fa16601fae64a7709432b13a66209dce76666b5c24d77c008ce0116ebc3f43ba197983335df4f06a15af0086ace07e787735df03ee56473b979d99f82d8795800d6c3c4a360783ee43e69295b983b198664a198c8732b0f8f10ef5c0f5b572d)
(k 7 11 0xf733b82f3d115caf41344cd6caf088cdcc2f377b301b110bccccef5e3b80a785e64700c8e0cc0d5d6c335ae760195ce86a1a8f86a066606ebc13e696c6696cedbcc042d93ce8880c9d80c9c5b1b0b6065742e65a0b8ac410c897443300c0341199583607a072517996a0e88fb80f070833ba23441e9e7e13806824711d5cb56c0195818c283b4f3ff3f1b7745))
(br 92
(br 220
(br 192
(k 8 11 0x67952af51b0cce1fb66008763b8761fa7e869e3143f40187e8362e2a40f3dec244fb33cbfcde63984d1da1a7876c51dcc5853d818487eef88e2b91c6419c6133031f918433b98d9788c23980cac15ef392e6361fa1e055d6002e6771ade60a8bedd60059c131a3f250833a247dc098d731b2f1054611b1421b1506efebdc1cefc6c398d8af297e152b91c0973c31043fbb099289731b670fda92d)
(k 6 10 0x121fa126de71a1cc66561fa5a11a121fa0243f459832250935df11ade60ccd4af04a087e96cffeb9be2530dec1a9043f4352088352de604a9e2032bcd2deb47))
(k 7 11 0x3f4b5c638c927601d49383ca1c3c0cac048199264d4968d862820efd995212067fe1fa02095ef21fabf233030f01f2df62bdbce34410fef92761fb525ac2021d3c4edcc940656048129c84e290c25326a4b504082f60487eb78a4aa4736f928826a998e64aa92d3547))
(k 6 10 0xbea9018064fd4968168f9d85b520159e0145c1fbaa122d03615b022414b1047dc04872be11199a83509411700f41199520f072b5b47))))))
(br 156
(br 169
(br 152
(k 7 12 0x66058880588a1cbe3644963a23a59b487bb386e218076b0b00aa84305b5b862c58dc876ab0a0c80263858d89287448e87b828278281c6c02dfcc1405aace8b10b371d05d3aac6e5a458dc9dd9876265621cdf21e0ec400bbe5f22a218178e2bc864b82fe63fa3a03e16220142736be371b31)
(br 117
(k 7 11 0x566e188f8d83e24a1ec41f0a4eafa377206e277d08757011f1b19df837271982b6a8c4b9489d5f4641b989f4a47674375c86e660bfcf415070bcf5474146aaa85631a30640cf3e32eafa3eab86e2c5d6e4aa561e6075f41957154ac5716232574619c74726ad5bd97989812df6bd3c310f11735e12c74c4f41d13ebc7c572cdf44b312711)
(k 7 11 0x2e4a3605414011be5fe2a620bcba02ae2a8b10f315d625b7256320e2bd3c0e1385d02efef63725605b301e62f32b134106927b301c4b038ae393d0fa7d78962f03eea0f72ff0ba5eae07b894ea2f312d1103e114f0111f4f8f091b1b32443e9efa6a81c074f0533)))
(br 163
(br 174
(k 6 9 0xf71045d1ac9e5e62ff0b18e160597f828220b311f70961658be9064b1f464050b2f304f662f8be321fb0b2ff75)
(k 8 11 0x2fb3f3b90b02c0b733906205cb136bece4f5056ee0219c02be1601ebe1b83dccc456065cd5cb7242b2f8772b7309b2fb9ab80e2f01e0ee6565a03e221bb99c8df2ff0077f32ff2905fe0e42bbcdaf989280f81e3b89af87bb38140ecb47cb12f8ec1d5c2d8381e12c2c4c250783b989b73772b06e1f3901e22773b0efda370ee0a87cd8faf812eb97f9420b4ad5808879ddfdc0b3b8bfc0e4b0f79b733189))
(k 8 11 0x4f51109ea3ee1602c75df44c503f64b1613a5ab3c55707ecc4e43b8e958330581e278976622ce59866098c979832ee0ba25980fe8a3a3e2ce4274b43c690161f2722656821df44045d4ee268b8f1dc1408ba85cc52f398d13910e3277588090c9cc45ca08aa320aa2a2a80bbe4a24ac1ce2826be448383a9c89cb58a2201fb14b4f0589798f8388976c8d9817608f89d00f284bedc1914f4301c1912e45621e60bb0a1e5e00323923f1732d33573b)))
(br 180
(br 169
(br 152
(k 6 9 0x5501900c48ab0e3a62198ead60e8ceac0468c4f18a18e89e05339b8b04f1389665f2020a0bd66d5419cd9281869b3e3)
(k 7 12 0x310540c4c2c691d88e1dae8263b9b030738c24b998888871d9881901898580b2789766ce311127021c497c9888e757d05f286061244c039d05fa4f1872a80c7d0194828580b0502c5a22a7b388ac12584b2ff0bfd147dcc4445513c8755a0c97671614966eafa0281998e8b14705a8359b591c9d014d36613ab03e736b768728f631611c7dc0b099da21b3ab3b4e61f75d0341))
(br 157
(k 8 12 0x27881643194720d674a07f4419d48e4528fb96ca50fbfbe8b5866d1ed0cda2689ca3c5926af3d9661e05814f66887f6817ca18ed0593d1190456f117443858222bf561ecc265ffa23ee8e062188e5a132240706238066b0c91dbc4bfc00e74f61611c0e0ca707b7c47a32dab2ea68e1af08e061615767520380ec125a785e4bb31660773e13b431d41301c1e8a433f301e65e17a1d986b2ff0bfd56e7465b2d57)
(k 7 12 0x929a0925a9a223318a66001a116c54b57c660f75712030b4d03a8be73152dc905f0fcdb992851cdb981a69c832330649b5f05e4b1622e869e66fee0888960a789643b3337505a2a62d180e860963e0fe2d999b99dab886067b57c1118e8811c50ee63a20ee5b079315d0c0dc676136575f034d27)))
(br 108
(br 176
(br 157
(k 8 14 0xd40fb83d4e40c03079e89a24b751120321f441280ce401c3e8e68fb86683d4e4579207dce4d40f890325987c3e8ba82b0ec660a6ae301ef9207dece1f4401b8ce407b82e8c08031f700626c92ce1f443e5bf4bfc688fb815b7ceb9c61ead10b912d11f775ab013a729e39a566a0fe656eb120725657ea7ee1dd746c40163c524030383c9237e928061ea074d4079a5601962ea0135a8c82c388793031f7d15d)
(k 6 8 0x263b0700b2621f4492163a3541406666a00f920f4d162fee6fd0d5d4cc890b1073901cccd4cd25732b))
(br 182
(br 165
(k 7 11 0x16201eb8030f79b0074d8d9a98eb30302edf62f330634479d887c8990803e554bcc20e099cd90a87c8bb7d8490c83d06ac07bcd83277051dd54ed4f9561ee1e074a00c036309f62e0e4a2e4073b0192eb82600c270b0389b7c90869250182503d70f72fc455278c798926a17e30e5ff0f03013b503b48879f507f73f51e77221caa0e762aa1c0c97357412ed5347701c073bb1b3e3)
(k 6 8 0x718126cdaf8ce426e481ea69032cf8c9cb128c67361a40c31cd03f692690f75d07269b3e33500c3481d289a030c46903cd5d0149acd0eece03690f71b))
(br 174
(br 152
(k 7 11 0x3c2656608261f21d4741e13672a4c43487b8019a5043ddbc431cbc4070ff8fc83e5148407b9a8d205410ecadd63d5bf4350d43dc01a080fe8e9583a0f1a5ac1d2b410f76f11020f941a50626a03b460c8ef04aa261ad995ba97f8054101eeea6a198de263a7898e5ea10f3f6beeea3a528aa3b7059e27d7dd3c3cb327753b2bb1)
(k 7 11 0x589995ba80b6717faac19d88fb81982cacbfc33b1751b09ece026ea576207a7475b3ab0eb6208f9d676b2cd3c1f705ab2f300e83c3dcfe40515a78b7e85982b58fb98209afc1f256ea5fe820ccac0307b8061e6820ccd407af8cc1970858d83629464149303411f7032e10b138660cb842c6c0d9296252ad494cc378928c95887348e83c306950a320a19d820f252b41755d))
(k 4 9 0x149fdc9e752226a454d22bb11b))))
(br 92
(br 176
(k 7 11 0x8603d59a0672820cf14020cea50c431fbd982cab668c907a9fb96c8b3624ae96ab87d3303e07491f4cdae0623ee5a8b360cc852ba4c78ae81ca785d3f7b3af11405be24968721d1985e69a819b383c3305b0f9073b07efa79be3310d06cc0719807452373494331125b9b4da9294078901879684d59b383c4dd505d0f9df1725fa4d97557941c2692d280f41030b2b)
(br 158
(k 7 10 0xb5f018030ba937e80796af8012d05d48a92d04e3616073601cec35af0083b0064a575e01b3003250c8061e56089a849cd03d121a9dae6931e212eb9d9684dad8672bc3c153a56061593a3a028d8491511350b5d)
(k 7 12 0x57d982c0c6d7437caf5c5982c0cb30589fd0b0f92b2109a4d81938060b4160736360a94d9b89077360656b61682c7218802c503270d206362693ab302c14770fbaa83ee1e06574a0d25780416b60636006cc930b1a40c49313500cb3010cd6b87ed9a180fb9a9ae1f76681d9ef89a431a93a1883c140c2c108fb84d0b0783b26a7887dc9734b4ad74138ee57660be373)))
(br 84
(k 8 12 0xac3cb45e68227506ac0ac82dfa1f72d2ff0565feb607b8641e07b864bcc188ac95d433138323603d7c4f332b09d079596a08fb8030f5b5d2a40c83d7c2da99b0fa03c49d96d755c0e926223a999a81c888892d330d41dd55c00c3d74224eea41f3601d357c4f0bccb4ccac168394f2ff1f70725a0e47dcbcc5fedfa03c3cc2dab06cb78a583d3cbfdd44f0334f9daf1b21e13454159d2f32d5d41470014f17faaf4427e8863564221cea852b20d28310995862154060e02af1b5d77)
(br 68
(k 8 13 0x2c0ba904f63a2b62686c06c2c4c065615f1b981a4660a6a157660203c37635e56e62796217a2ee208cc35770d4562605719350115ebc159a99800d1c567b5e8215e065610b8cd5decc0d8aebc1599856ee029e1cd049a239d407a3ad8031f707bb35ccac6b9d88eb62d8d73b49198a1032b73572d01dc04542b80ad818d802d78fa0f014e81958663b9582219a78223a1dc6c660b5e17a857627d9d350820603c0cac2b7509c1b035bd10b5d)
(k 7 9 0x3d7719c6720189a032f331406964e0c714063603acc02979831c301ef821e960659f195812c0dc672820031f72f31d4031f70ba5a095a387ee0772bafb307e6565a03ee8e118f0d859799660b16682ce01d663656314bd1)))))))))
(br 100
(br 196
(br 157
(br 174
(br 102
(br 94
(k 7 10 0x1c054e8e83c9d03c3a0a03c8e0a221603e322a8e83a1181a38ff8d90f3647bda47a387a05df8554c4403894462a408142c11c7878ab1b9e26198f4330b05f6661e2942d54298588c2b0f6d4f)
(k 7 11 0x44f4125887c1e9e4e85f2fb0f0ac19079f9a7b81e01ebd19aeda0ac322a30c1e24202a073c2c1e07ceaa8989d1302423134f7006d713a303c160adcc7fe9d13550842204c3b3a0b23c3cfcc74b3c4e8c0f01e22616aaff2df203cde61e2cf01e9e1304c689e2783a0325d704c0f4f7c303c162042d3a0f13550f901f10f3f304e8c134e83cbf0b557f9b7))
(k 8 12 0x114240195c1b8c07874ac06570b1061f247ba4bc4b357807065283a8e20d1c0c2cfc0ae967c2bcfa3dc65e2b708e038311cacfc3cc7dc0b0167f062396e07de94fc74acae128c5b3098cf1ba9b60132b0f92b8581f3078600646128302d0c20c161f25600c2d5c4f3cdb02db6060d44cac09c798265e2af3e348440c858280c0b106769e00caa162656118031302f5ed03110b573f13a260ed0d2a69b3e373))
(br 170
(k 7 11 0x912a231602c126e1146474ac0b0263c1a0160a87af926461a0690a681e1906a7e210b1ce0c35074730f210d2b1313c231d014131d8b0d7191d2b0231d0d084243990858210b11a7a6a184fd014842c0d3b80a2e8a0b814471340a42160284a18059303cac05430dc2310a3814110f0b3f02c1a0b82c3b49868280f51088c351c0845c2413ec5c842c110d0f1303)
(br 176
(k 7 10 0x3f07dccd1083d43ee0befc3c2c07042163a0581a183ee10b98251085a0c5c0724c1e061a26560fb866e6398048c838cc7dcbc4e303ee8ae3c308c179e04e8caa1b6e15f662b859783a330883cc7dc159d8cdcc0581f7030389aa8118189d1869f871d9ef81597d80726261a5984e0c8f0cc3a07019f8591e45091735)
(br 180
(k 7 11 0x300c04e281d0d13573b126260484c5c00a864fd1d1f10f80fa18e92c3806898c8091f3308766131d8b0141705c1402d1868988f5b84a0529a36f805450dc0a42324f2919325170910c6925628860905b30335)
(k 8 12 0x7186cc501894032b9f967c67604d240b89b48913320da62c4fd13f5a40c024ed24032157014aa111a6cf8cd434d980e6900c843b4f430155bc60c95a402f3d3e0d0f927d062a85834fc4f82c1eb043e60cfc41a7d8d3ec5c844c0be4240c0bd6e6ccf406883253b553b522550b8181a2c75c9442322600c03cec88eccc34818d3736620c833b551540c83084c1d79f19133f352b73)))))
(br 163
(br 152
(k 8 13 0x19f63c293e9284f17868060acd406e604c04030b7dcf3f03f2b1b9a85604e14133f0d890160949026c6059f958186a1883402c1a133f352b257302b01048344c1d8a4047e06fbae0132a0c959a80c00a7c484f89f120226fa8a22966d209e3172564284a853f0d04a8505f5498082c94fcac3f06e4f099f827c30a1a6a0024a2e3f07e6a47c48973c2f04cfc34c414c7914668b92a140d27ecc0d0b3f0397)
(br 117
(br 94
(br 174
(k 8 12 0x172a5050440eac1fb81879847c194eac1fb1391a09c78fe7847c18fdeac3cdd4050ae2b9f9888b1571f07c320fd983eaa37ae390b7c81592ac554daf2e623d1a3217de3d1a3e0954c27a7c8557e57ab587986dd78f7f10040a2ff17d81e0503ef4a1f8503c40aaac619c463eac270181e28d478f91e207d7c4790f92ebaa81ea0fd87d7c71c07f5d4db73c5c9984a551913cc195f117c44f36f94f10fb8f8ff23580abee8d5373210d)
(k 7 10 0x4b8379736c480d97398e6296d13024a9949081bc49ae2149296d04a5e249480a1b2e1583fb2b2173031d452cd0a60d2921122fa85178493e8f8643406c280ca5b4159b81bc2868f849159281cb83ce480f0e03c8be80a132b7335))
(k 7 12 0xa39b1926f224c7b1e4982948421f429d78f07c5242da007912b250340a42e6158488fc286cb8ae39f08aec3478ae1a527a6a4285c398b8bc5e41704406358f06e6a06819092e4a526210a25179703432da0634fb1721730422ecf14e3c25108694898cf03e67dcc110f8221f8500d721f13808681a1fb073cf2f13115e1e6178b980a1a02f215c1a0501e1d1))
(br 187
(k 8 13 0x3a4736f9002312f8501c0147b8ecc1580898b90674884e6178361413748b9d2df212c6398d40560e2e020d5ac353d02e4f99f44e593d4021a2619c0415c18386a67667e055960e418c5138f54c6603660693d40d011324c088198842260340e108b8431a02312363c1118ce22e8a6ae9092918a6671a0ce909052053a47d4ae2a748b808383d33c020e7e07a012fb0702824d5d21e824e9cb05c738d01130de1)
(k 8 13 0x34fc75069d87086e8999a24186a210d3f730299327868cc214b812336d174901a7e290123487612032e2e17a143fd104c0f9d988fc5d7c03978801e78340462520560f667e1f834f41a87c24068986a1f315f0e10022f1d77907352b01b06d203406d200c0479310995908bb99284498d79a23b188480f949284c3f09e7e1ba2be0acc41086898be6915893130d3f0fc674f849c2078301e6cf3f0dd1730f))))
(br 169
(br 152
(br 180
(k 7 11 0x4f831cf250315780612539e174505c0cc2c128184e794c796611478140154ecc02e780aa616060073cc4fc450e11d04876e113abb70b8e1279988b5f11293a3b2fd1d0942a929b6ac12d19b4aa5fa267e1a0a4731709e3)
(br 168
(k 7 10 0x66f1298f00c0d2fd03b518487c8122ebea8a0183b2b0680cbf4fc31024160103074873c818070111e48e68b849d958076bee7e27460484c1d04c1276dfa2e1a4a0027ea60166e66058e8051303002264482757c20dd22a701093b0d85)
(k 7 11 0xbe1a00cbf3a3b6780309aa8761493f40c1409377f18f06e039504d7cfc14c783f8c7aac361404e14ac2bcf4f84f3309869feb805070cd3c27e9b8ec49e697d49fa06120ac6406268a0ec3bcf9ff0031319e79f804cac36dc4f80c9f01c2e1a76564a2499e09cf9581d9589869feb84fd09e373)))
(br 117
(br 155
(br 94
(k 7 13 0xae23b46142b097851f0dc903c42bd98467d813c9485f6150daf214f946f7395fd4547f52fb4f10f913c6244981c68c82862408680d8129014810d688aca34919130aa372b018eafa198fa0349054ce36b5958c99a97119f4a674973e8670dd11ac2a1f4cd9ad1676f50ce7ee66b454c15032478d47c099c36142b9fb83eea60d02a6b2f55184f7057fd5ff15c067d294911)
(k 7 11 0x23c1a3d01bc2025f608f17e10118e08e1b711e0d23c5c648414478845c1963085e44c0d042922b0346b6095808358ff95988cce91e5ff4e8881a10f9a464a0199a627d2b92e570d2100cfa972448721238f29))
(k 7 11 0x3120402150d2b835db5ad546e3547d4037256069a20a126544c22c7e5ea1891e2a92324e220298f3dc10a47e0a090ae4715028981fb68211f97e90e792597192e4122b9544dccac570912157732703154029e8180a3d3733))
(br 127
(k 8 12 0x12b261a4f05715cfb30e38d1911806e30655c5c2411e7b5f66064548f032ae8ae31709024151e86823090547a1a520ce9e1a47b8c245dbee2ce3024340d1edf981b0a06871c6848c80d97251c79e748691948e5930093c01b308d26479155c245cec008e31287c8a4540103e67cf447808bd9bf83d09c543d810d01d176757a784795cf6bc138a827015fd40535b3a98b80d99f866af098038708c490306771451927099d)
(br 147
(k 6 8 0x1b607b1b3a1a08cfb1e6885247b60b9467a0b663e8f47d9d07dc520d234f0da734f0246403038029f3a08e3b664f3d2b)
(br 107
(br 187
(k 7 11 0x17d8b91402398862e2a761d2499f868a82b028aa18560d2b8140415cfc7a5615808172fb02a18ef087e430f60c439f07a159fc19c63fdf04e76862b66359c21a05ce65603ffc2561a2a27cac0b97d86a193d40f42fc25602260345223ca53dc4f772f08024547b19c65715c7dc577515ca402b6c05c6e65e22a15c4c10cff80a3c63488851447e91709)
(k 7 15 0xec2e4a2313e273a0b30620d3f553b930b30300cdb553b0f2063b2b2be78773e1d869be2bd99f928a83b9f3843404e4cec9ea7e7a07f0615cfe7cae740140c0d718090d124c494ee4c21d22692a92818cd06a0d25624f9e4026fd3f9a20d3e2a0900ebaa929d9581201571773))
(k 8 14 0x4a120533a0fd80c42e917091c29db71483d0af940d020115454fc01e7a7fc4201804fc5c4c154031725102064601ce89af82b9d0853685e9c0c538b84a8a8fa9ac49a73b270fd848408f61409176fb09dca53848433b014f706ba339456ac2b1ff04ea68106b0f94695f280ce91a151488d27d1fe2b56e58505427b97d83fe2ae50117e10d60fad18046d151ebfa8024e013bfad5d18a88d2fb0feb1e13ca8a80f085397d9590c359fd8571e539ad0c0794010551b4643813f13190d))))))
(br 175
(br 152
(k 7 11 0x358ddcc278c1300c25cd112268a02732b2240289c9b688f010ac053cc984805f34950a0233c04141580c782512a5fb0a709f8090a25930048512c98e868983a0100c0925cf13d261d0d3197)
(br 182
(k 7 10 0x3100c3421988061a7e0340086ced899e3113c348f4409024378c9c032c4038cec53f444f0980c47001d755793483929580d230340262919f89324f352493232507f3e07e60e5be6d88081a0047ebe2b7cf23d157)
(br 147
(k 5 8 0xc2193c149a0d97344ac37009919711e285880ba8234f0dd157)
(k 8 11 0x24c560055c431d1382f0b8095f285609c4c2493138ac13848ac5c069c434b95d262702e02567e1d20ea184e2b01e50742715a1ba4fc1c012b80189218e88634809384b97e80958981f852b8035793344065674938486871b148c9c07e1e1a9e5634426320f1182e189780f039587e9a1a4b2ebe02e6201e8392b944e4c365c08a12c791e4517871184e28c50903d070d139357024da0480c8c46847baced88aa1f230dd12711))))
(br 151
(br 168
(k 8 11 0xccbc2e0d0cd267e161390a0f8baf82e07d7ccd3c67a3c369fb83fbe7e5e0193c3a09464843e2e07407b201c98013f1f0d0b4302c2f04a210b088bbf812806422e160d00d7e740e8be4a0341c3b1244924be06167e6201f8c80838448528cfc2c3cc03006162200844108ff842853f70fe7c3fcf0b190167e115f170033f110033a10c742101e110c248ed1804fc642745c950a0bf4be2da850061f17253f5f0d13)
(k 7 10 0x146718ba480646128cc1f858b9639542c0b068fc63006747e2e2642154c42a908992b99585f1700b3f0b90b98014999ed70b119f8843407c2e4c0c1085810c78321f3f0b2f046be22a140087fd3e267e321a001e11700a550b3f2173436d))
(k 7 12 0x1f85acc7c23260fc347400f080e8443407733f0b331dc010f088014fc2c0c7086e88eb6802859dc1e119321407dc7c2f440f9f8199b165c230c9dc01a181f88869cf442c9c193b8004fc2c0c13fc202e7a21e1c21ba222bb8e823dfa743d6c829f81d3d00d010fe103ee0fb8e9f8e10d010bd1332b))))))
(br 168
(br 169
(br 102
(br 214
(k 6 7 0x33a90260a078e281826098edad8a0d8ed3c7c039d8366908d011303cd0ec11098f8d27a3492a3b89077525)
(br 194
(k 7 10 0x44c0c130d98dc23b071ffccd01ca8394f00272260184c8806231d1ae4675669d8b80129c021d9e8720ff9d83c9899f9801858e87601876721d80c74f439064765f2030e52a1dcd0f113a3)
(k 7 11 0x124444cc7018583bb908c32028c42c5713036f131c70e78b819b904c0dbc5140f918eb1631c7f3489570cc9e1980c3a165c9cc0fbce92c030ba305f6920b17133ff3f01c9e0904c0e8584cf457075f10064619d483a9380c4c676411018227e39864c5039d31004120b22572bf04832031302c9e222e09d197e11c71f21)))
(br 109
(br 94
(k 5 8 0x577c86010710c02ee02aa602223c827464303e3603490b)
(br 82
(k 8 13 0x1ec8f15b88609750456f9a4a0448439048de2f2108010f9cd4fb250263dbec02714ae04c12be2c502426ae422186b4f108c06f211b35c424953ec43044ee1204c183fe971e1ac0a128a5e26380b8b4a819cc018eb0a57790841384ba87c8c81d669197c1ff035b806852bbc8772307ec64be1fb9141153030f9259d0a33f72594c0f826063ff1e4502dee6c09d24641f074955312ea017169503398064b9a00ecc010706c3a093224a061607c4e030b11217f)
(k 6 9 0x3d030e8142c4b014541c37c1c5192888a8669283a5809027ac7e6a3257700a02bdbf8c12523c14bc42f3c108c8940977024bc2504d248609c642f103090bc3)))
(br 158
(k 6 11 0x4d619a06022f6613025170304c6425840103b0c8b8984838190911026321d0f8261d026920903930b)
(br 179
(k 7 13 0x1461ff831fd4063c94f60517094c5039912107c8c4300e692b08cd25001cd25772f0141c009288d982553dcc62f1e1ecbc453d8b98a253df584517050ee5e070898a4b2298a1ff3158e0c5e3f64628320a0085f2310c8928bc9833038280e3308c79d8483ae7d6459a75cdbd894251f004f5809286780928031e3f05930b)
(k 7 12 0x7405826a43e66228167e2203f66049ac4d84ee3305827b3099dc661c85b788120b118f01c16016fe022e038122e8a5cc79ec07108d2d91d91826d9498070105bf802779a4a01c050619859f8ee0b0241666118b0fc0a9dea434bfa4c013b01b6169cd25178505)))))
(br 163
(k 8 12 0x17c04162e26199cf142503e4a9e07d4a4a1201642e6129d8126443e4abe0958402d30a261a124249c90d28658a03e32772f503c34ed0fa4c4813c4fe62f975893b095212f907f35cc0c888c3da27c887d7c94c4070d20224b0866929dc04bc0e09c0446cc0d27a8f62506808998a7b30ddc10829ec645f0f849310f9fc892764a01aa11fcf12526c63d978ce221e1267a3c1a014110f8f0198fc321024924a62014241a022480a1a7e074091f497b0b03)
(k 8 14 0x1fb014cd0c15d841fbb97805930708d980d1850c33018f0140fda186603860f21015867e7b0b03384114f0a3008b818cc23678a13d0d8a308444c0762d0c0ee4ac2119313628289ec504600e0f4be4054c44964c26e252446190e402930072f97552c4928e8986801c964c4caf04a45520029e07f34257c97155c2f038022200e19019362848011d00a022b895864c4c0c0072f9124072f925610393094238a0642f90be5e4964c860be4ea4a12888863277891d313b)))
(br 180
(br 169
(br 144
(k 4 9 0x154549c6424340e11045170977)
(br 94
(k 7 13 0x742c661982e2c770993a130b0302277b307466114f0442d9c2780e8a86df0ef660701418fa160a1be2a0e0092c441313815051d0b05fa96cf22bb988aa330e89d0883a0a9216039b411270ea78aa09101c98ffafb9281e83c57de8c44c59125f39ee5fa0ca041f213ec7d4dea37a93edac1f2f20fde3dcdea4fbbf154db120b807471b9e1c80c4e1d21130d)
(br 74
(br 102
(k 7 12 0x742618a2a3709083cae1131ff10400e7d77586fc1d27b8427d5540c2427018079e271a02427260e8ec06820fd8d7bf3c81b092809bf039b15ff01e0c6e134f721c1fb8322cdce14089bf98072fc7c4e2e0dec68cda2a0627f73ea064209d54458eb685509030743f60325013b2b1189b83a384947fc412106e1ff00bc8371ff1906e3fe06c239502de645cf136f1)
(k 7 10 0x166a338404018284c2c411b84cee1204e8c1259b95c2de706006370527b788778701a2c9425614b116ee025046642048320313614506628d022b665189b8419df814a3130b6f302409330122a4b0745cf))
(br 104
(k 6 8 0x7058bc0717862030b53009412f36c1c310285e7805b79b3812028c431030b53004128a04805030bcf17)
(br 84
(k 7 11 0x5070cc091100a311507013b608828c5df3c04e2c06823300d16ee0d67109db0ee120a0898e78661100c77db188ee0a12008c40503136113c0609841030905044c4845c07796fc1de1014a7359b8da05358d663070788a89da7039aefc24498b9b4e59d07a184059e2a6b0f91ac07151ffe1130d)
(br 194
(k 8 12 0x382c620382c62a602c4c02db4580b010981805a481677092f131cf013b204804ec00824ef6c0fd87cef663910c762c20e8cf4690119d0c16009460b008e538b0bfcf5898775f804263e3b0ee02139309030eedf614c3e401b09ddbd67435dca793b613ba7d988b802551562c07048183fb2a806552fdbfcd024015f8f80726049d8c75c0745cab0e14e2e12071e2002260629c310087884803078e789a7887a3fe0e87ee241cc58393d0743c61c24c141e2260903bf7f90d)
(k 7 10 0xc7740398a998a6702c1404454165e2639e048373302c743e8dc2c12060a310dc075f53c0184e2b381b849788221d9d314fb1721c26098271a5f20f9b53c01c7888713c40cbf584dc0904c7fc0909c68661d01dfe281fb6b5381470ee811028593d4cf4028dd8a1f2bf0f17f90d)))))))
(br 157
(k 8 12 0x1523a0e53c3909c504225391303a09ced3d0ccf05c347e0e5a43a618fc501a43a92103e352277b01f520138a43db069d84fdb39258703a86042661da9c501a190eb68a50f90842250d39138b00a113f00a3af6930443caf3d946693f146153397a1d980a05f61db25078ec3f8a14fd6532f0b8761b8fe7bd848050dc724202895845c17aa4c1e160283c4a0bbd84e786e12b080f0b03e8c44078968c0f6dcf0d1303)
(k 7 11 0x370b628220f0eb6822598f602c574f68849cc53163c4225610310704c340044c121a11c52cc7709e3013420708819383e430263b12024140c8912626458281b7888b9f50751d13c907624498281a29c20fdc583a0522c27897cc987ec344c49898180e03126f20be4bf517123a1fb3125613b)))
(br 188
(br 163
(k 8 12 0x8a4182414617d024347d072c244b68689825c480ecd5490b987205c4b6809824e71512224e57d43bc4a2849124dce48721e26a48487248377f343af849cd1253fc49669b9c92b09888a229f8d20783205806445c85cc8304849bf44868098621ea5f386639bb15bc46f98a2e128a316a47a124245c44924dc2c8449849260217cbd4048045c1b262617aa1c37892f80482cddfcc7f304c12117ff9b4931256103)
(k 7 13 0x436d0088227b86198285819d619c1e2839c501a28274c4e7141478a2f661e8020a00e185819080c39dcd1d313901c24e29232639b3058192b088949b683277273b059c38ed49b476020e3d7d4872133a91cb0e28196d042256139112216d05112216d0d131a4420166e25133f8251393610341))
(br 152
(k 7 12 0x1213491b9b1a4016091b499b03351c6891d6c36798b8d266c3122493c6ea7638c9c031b38c38ced2459f1b4e6a6cd5cc38dd4e966809e375273b225523a4240c03a031e3f03cd0370104f195e018954ba8dbe90600ca482312de207ae01e6c7914016a61ac181eb8b94a9a4d48303cd3f6d)
(k 7 11 0x36eacf076394105f01152583b09dd08a0201848b99e8d0b868d92892193a803b4e6819090736682ea6a01304a49d8133b1c8cba80d59824eec49dcc11a1709098c9381234d881709191b6d))))))
(br 163
(br 117
(br 174
(br 102
(k 7 11 0x1d00eae0f3593c3987c871c63008788221727e74a0a1fbab2f71ac05350f40715465ac0a3a07edac0ac6026ce569f0603c435a71f907eca702a9e783f6029a87a221d01404bec1304c27115300cac110f4146405018f8d)
(br 192
(k 5 6 0x6b0c888aa0307dee4742b18806b905010b91d2795806270f8031f779018d)
(k 8 11 0x2ce941eefe2fe8d0323a4f8329456318ac1fb307f1c3dc1d0151a02065e607d726a2bc0c62221581eec7006322bb3c30c55474bfc2bc68264f064563b062bb5c7eecf0fa2b1d8333c12464760d5403a0c74b9139a8ae310c60c7eccbfc279be95c135c9584e350ac07051d0fd9979ba8320faaacd8e1881c6a028c4443100d720a02fe172561fbaf07c06271b5e4063467172561f63026b92b4f01c2605358373)))
(br 170
(k 8 12 0xacfa0ae0cdc5b09f061a2d9581a5b3996e4807c68682b37130525b1d1783c6e63120221a085dcb912644a4146e124146614490f70556b828c847990dcb995848a78dc7c1bc8b9be9a81e0dcbd44dad80a529222448ac923a249a8351b8280805350ec189e20fa486c9fd4bd49315925553c49315924f224c497c8283f61e79414493ccb83f605c7372f01e1582d787a49d389b2f5498283c3405018d03)
(br 182
(k 7 10 0xdc93b9172d89eaa0639b670ce4d1f72d1fc90312f71f09a31099095928b60057c13c4bc14ade405e1a7f65ea66af80fb97cdad8f8272f50045b9b9300a7f60384c339782a7895908180f86af82f519e480f0e00b9a5f607917d244261f99e49101cfcc840787b92b35)
(br 168
(k 7 10 0x5b8901a9a4a3e017a4428910e3eb935c70ac2bdf2d83d4188b928772b0040181708685633014261b060160d5e248acb66204cac0a02fe06902625f0a6e0680115158015b15cf8e1849190fd83fb17cc98082f8513e25e5fa560a07a92413029580a0bf405e56cdc0107a80e9200868249a8bc1405792b2503)
(k 7 13 0x61400afc8020a5fa0569e2370514879910f853170c4153c6149b0322b00a788297e9781a940f89512e95f034290dd6c0413a1c922b2109a4312792f05fa039099c5b297f004531a1b99a2fd07ec7c0d248ac5206b7c90a7899a1b8156de4bddc0c02868225e438941781c96444e3704caf111f2f7357d)))))
(br 152
(br 109
(k 6 11 0x47979fbb3ebc17b87e8082f928d4bdc2f70be5ee19e0a6a573e20c1352b156583f20fd01077fdf0689ea2fb13d40201b69be017dcd24c02c993c6bbe0a80fdc105010745)
(br 119
(k 7 11 0x6727c1cacb60649e560d49e56e615bec68fa19ecc9e565ee7093c7d279f899c0a8a02428ce338087887d5517e16ac7d03f24a2af643f2fa2e13d526671d1a93c050fc80b6a28becb0d64c5ac2808015aaf80df4014a802352fb738d0d)
(k 7 11 0x1c61a82835450d1c6aa250356f7450a60fde57f05010730705af0038e2672f93030d2e200cd22a0e6bbe0adcc2a846344937c9f4bc0ebc5799c938d06915bfab397818560560a072e15b99a80d980395d78692b0dc14041a158dc11896d10e56e6e34f)))
(br 131
(k 7 11 0x188cb630cfa29e27f2c692943ebece0e8d1671193130d1a415b6857a28213f457c0a8f83ebe32d3cac06f08ada5ce0c24d8c9e0e19d26c61a17c5982a0e4a56e65e0557c0706c9889681fd1018031f01c9e05f63e065f0e2b34b980de13493c095ccb4bd7c439a44944cdbb40c5b15d0e2d9ccb49f33b0d1a2f3b3edd111af)
(br 187
(br 114
(k 7 13 0xe6a32c9ea677f1110666c60d63fecb3395ecc27a8ff8bec31670f10bed8cbc7306a8a1a00583420084d2ba7b8ff43820e318043724c1009c4013886998e7060dc0d2692cb856e635b695cbc5419b88ae4d13444b52f0102a5f60be65cda34b9a6802710559782c74213d5c4b5010d8d)
(br 108
(k 7 9 0xcb0344c0cdff40d6705b532c0e33b30350500da8cb0086898d1cb06a0a67671a00e6bc200da86203b30e656409b2ce1a262e06b82348d4be44e4db51a4661583d981a41c37440d35e115)
(k 7 11 0x3393d4bdc670e23f2d9004ce0a8a2e1e8e19fcb0d53d4032549c0a0f15a80c69960eba46a2a6586a2bbe158c68a0ac0afe07d58c1ab7b82a28050bcf04d41f53b46a0a8a15e3fc1f50fced9ca0afe2bc2020e014450a888080bddfc8a024980a6a2a0fbe03f2154517da869880d4541f7c029a84e1bdc3eb9ece151c526278d1101b3)))
(br 194
(br 82
(k 6 8 0x17df419ecc046600cd4364344c623ebf2e01c63be0ac845ee021264f5138d0d06601b4b38c48f704e345a899ca0e3f21a5a80c030700e4269132b8373)
(k 8 12 0xdf0746915072e0ccb511af0ce0c2d06bcae119f1f8306df072ff05f972d2f0be5ae108d2d70cbc28413847f440fe8afaa8682b70c18831f9108bcb43041e0c0f8d41f8415d78d41f5f2d5500369004acb4621a86ad2349583ef8353308856032f20c5e0f66e657869d119c1803b35a8b5065e0448d1fd125e144199e3868348acbcb42faf0ccd20995c19278e0ce5e5a10e2b2fd7af01c2b2f83b3733d))
(k 7 12 0x68ba8e2670d1b4279a6940c6279d83f0868fe8998438f80d1f8903dcea0d69d1413441a3696ad827e88d6bc1a0adfc406c690968350fe89a4352b8373046b694968ea1f4d406535e4680a262bd9d3c3452869837506e886eda822944486b696998260f8dc561b99968766d07f44075eb63a4029aa789333828ce8d9f27a89868018ce165cfa6d831749))))))
(br 169
(br 152
(br 180
(k 7 12 0x28cc0d3b0700c0a21c14740524888580090c3dc1a871d05c08aac382316669e04400d587bb383321806ac550088ed8e2551248669009281b8c05eaa606160e27fd3f10443f6345e020b6613d9c45050aa32060b08a1ee24e340c046d2a8c90045e35bd493491b514173b0d1300a063b02f22c9e695e0b00bca2ae08097a80b1fd2f70024505431d31)
(br 182
(k 6 9 0xbcc69e300315d99fd81c84058887938a7998ce15a98a62e43f4af5c0fd211b6d22b2f3b32f00d1599a793a0b0ac04cd07757ae1590868985e615eb85642e3b38d)
(br 170
(k 8 13 0x2faa87f41240c190f72fd00e5f55026323b1fd2f70760e4f18806011121dca97e87f495550d13455f50270a5b80c1ee05836165427c2c4966132b026560fe8683dc09af8272a1d84e261514064763fabea026aabe0ec7f62614bde7cc0447455034900b1d08e38aa06379504d7f340acccdc2a898c8130d189d800d98286095d9c681eb814c28ac7402cacccdc278a2c5fa0a3700b6613550321)
(k 7 12 0x188082cfa818e31f0aee4690f701600d9828197e8760029e3101a2bc908858e84e958340a16666e008dc0ac06cc01131fc2c140e140040c2c3481a769e0b3300c173b0701c162042f1a15bf80e028ba28082fb9263f22e8a649262f1a1a26064c92b0d2fe1c54c1fa5e0207660088832087248fb8921ef5ea792b0300fbe013b3125))))
(br 117
(br 127
(br 201
(k 6 8 0x9e07aa73598d99380c0515c7f50533ce80fe3a991c7514f6d783e11cdb1a04e1f1fd7d2f7530d1d)
(k 8 11 0x19b44d131cdad1810d1f402e39b4347d332f173a22be39f4bdc578e8140286b46e44f1987d33688eb382a4edea0e86e0a4ab445ef720a9a22f70127074370538c2f705b911e024efe00a3ee0d2ff27dc68f2bc15fc0d0347dd7e5e0295c07c7f475f4bde063ec028683c40f115cbec052bc7c1d7d8f2f315c1a0500a5ea2f768dc89c2be3c0a5e60a81436063405ef1e1e65e617b814ae7ee0f8680f8a83c4346601464bdd9c892395c5eea65e09c544709cc40366af0cda22f7057f85))
(br 155
(br 95
(k 6 9 0x234f108c2f3188353c4f42f30bea98e0bc3b24d1b9070925fa124bf48cae15a550e21c92332631970331cc77f300702174107f41fd24aa8c80623296d)
(k 8 12 0x640457ab836042b07d5ecc0fb6706ce0082a0f1072b1b57ee0f11b43712c28f86e48a3310c4343384f98d35c08681c033e05d020fb3c1b186700e922e3219c0e3362810aa1f67038ce173695437241ba1f345217b8c988a899a22306dc72b325f406663599c670f929cd667ab0567d0f3018b80f3e19f5457b119cc43c4018acae2e3ee48fa2bb119cc45464c73f9f40f131299d))
(k 7 12 0x388130e0cf4491583df84f3a062a67f5491bdd0c03c97da7897bfa99c641fdfd4cf0ee6560a24c5481050550e958f902380604564f340143634477f4300b265723a482ae4af8aae6562480b925c926c48710c56041f50e5403b19862a924e1559c924bb2563725632260ac1c061580c0195a1c1efc0f10193c639583ce8aa205b4dc7d030533)))
(br 127
(br 114
(k 7 11 0xa70d0625fe60838312fb4a8ae0e320bc42ce31154348c54670065f60197fd782f329ed8b993570707e22fb33b042a5fe2bd4cbcc409e1e6ce0aa99782b1a1a7a0bcf6c53c6a0434ce27a9392aae07b9d4570f30cfb20f10d2f79d)
(k 7 11 0x56bc08d9aa60d0fc5145c040923a5fe2f7206368c2559d02462d606364c9d01130e20bb3999822fb067491d304ccf43699d824fc799ced7a7817985f1e0aea65e2bbf838c3c12349e17be1a497f9ed782f71705f6a62b8bcc27977f09cbdc8f1515c6b8f8d1907f533a9854bc058d2301b3))
(br 147
(k 8 12 0x1e9035e4087a2f3a03b1f078868b8389ddb06e5ee38c68680e565a1580a01388e22a0160cf4459f4743f73b560fd883c33d01f71d2b9dc701604053e8ac5ecc050f855874f90160401028349f202c0c681ab30367d5e20cfc414f406804018ff3b17d8252aa44af047f338828b81787e958cec10340d9f1f59db49f0287e9b27d304cf627e3560bc5e60a7d810041a19d828a8d9f179d4f)
(br 157
(k 8 11 0x57159682b2b8aa7c806c980a86718acae2bc22e2bf849d08ebc869e3a1a4f40adcda67443106e6d20e6d20e8e7725627a1ce979d88323988da604006e36973df00ce60191a1800dcda59c2c5a5ccae0c5ecc2b0239181c9873ab032da00cbec030c8ab98b95c1815f24541c00a3203ab40979ce80323174300540c6a191a1ea76ad03460188d9f0acd3b34600dcc032343025239181c98b80e2064f2403c98ac70958c8e65569b1150d13)
(br 107
(br 187
(k 7 11 0x863a4f537c02d9c993d407898d19e89ea27a9678e1f227ac089ea078d198ce856218af94570e762576f9491386d88a1a3f2572d1ca1a269f2304bfc17fe0a285a011cf7dfcc454155a8864185f61a15db8fe83b11515c0a020364c029580807b8a82a18ef082a958a93d4358aa1838c9ea7e23f2ff465185f6c12b83b302b017f02a864f50ac051400825e1152b831317)
(k 6 12 0x772e2e4a08e06573a231a4560ecae740d241c38b9dc9806768018ba78c3883175535de4ecac94551db24621889ea9f27a18ce89ea2f0341ac54ecae0c5d24690555f13b932373))
(k 8 14 0x3fb03930f42b153643f22f0600d034600e4d5415818490393178d130061fb2507f6061fb2300c3f73abe13d4c415cef08b443004016703c4d66cb3d58ce62819d0ab2b6727a94f467a0dace560575762312fb0da572a728dace1b4bdec455b398a063c540112f564f940c2886aa03c47d402150053e49f0a815abd981a38d033ec9ca0fcb38ac7c1853a07642fb9fa327a82fb974304f3e0f15a80c682a71451713190d)))))))
(br 157
(br 174
(br 127
(k 7 10 0x740611a78a38d01f13c6a98a801ecaf8793a18ccc3d3c344a81f5b87db0cf3a0f0315e06ae1e84f1a1e83d03f6ec956c61e1a5a1380c0519e74270159c02818786f680d1d1ff5023fb38630d0f03470b)
(br 91
(k 7 11 0x2397d2a330168e5984e2cae32098263e0871f70b2ff2743cc17d2643131f72f34703021cbcd1c14af122195c648305818e906019980a263383d8305b36916a3e318782a24ed73c4c34f0886260b1d0d)
(k 8 14 0x7839681580e742db680c14742c058e93a663387a782b83057074e979a18062b0b16a158d0556a218e93f941e1a26274340af86760c9d0b0719d2d006cfe58760b62069180dd91b67e753c050b330cb0d4f274b4161682f243c6905823cb028d33a863483d69670648e0a07874ae0c4e81802c19e8860fb81ceb49fdd9d582b8c8219798351c0c4c676080fc22d0590e65e48ed3ccc0ad8cb42b4f0f0175e03c5b97d6c5d4ac2b02979c191a0b0d1d4f9)))
(br 170
(k 8 13 0x8844a393ccc8d110780b330784ea7112f90bc9e5602c0ec62f02c445f27c2c469e9b920281103c3dd7c1903c743b0c8761517121a08f722388ebe19c90b4d01d21170640b0c8ee49589813268f8b36b2a807598c828e8c95b2ccbc0e8584605130d4711646331d902468588d353d0c3b48c0b1587805b32740a165e420266e4649878f80b051d084098685e242448d550bb75b0ed93b702c0d810fe61a5b199fd97e91a380f2d57855ed01a5fa07a93b9abe33470b1103)
(k 8 12 0x58880371b9806460225a924f9c482d2f13e42208d184712898b86808d19689e64a3a1b991ab9d83b26aac05e0da43fb033062e42260993d0c07decc19cfeecc5da40dcc0f01f0607868980312c1d981d1321966598fb81ce85a89c1d885c83999341e0ea1816069f2076c40d2510626039d00e660384c7406179201d141d0b122b5258324d662dc960cb716e147f1f70b0317472b)))
(br 175
(br 127
(k 6 10 0x1de4c0080325afb3278b65c0042a00f067417da7f04f49513d5e01d10f2d3305c8c91a9f733d2d9357126264f518c46b1d9808576880d2457018c8736880f6c1a57232d27)
(br 109
(k 7 11 0x789ea67a0c022e1507b9d080f2f03c40427238744c9e1a0b4bfc730697b8021e25183bbe2d0ac5a02fe03ab62395ef93d140105f6cb3d07969783817bc48e8021fb0af799301c03123b2e00938014f2b77)
(br 181
(k 6 11 0x21b440605ee2b9d010789e1a346c42b490ac941dcc0bf49c8c1ebe01fa20e07d783a2361886036611d244a2bd1c01570f2d331d2499c64e03664f77)
(br 82
(k 7 12 0x56cf15c0a020295c75d20e056ee0283134731291cacae0e0e656d249a384e830e22a0513e5ca3f28a1593e4f1a020031243191d0d1337d0617a19c6499c64e02ee03eae86676609c772b010cf14304ac4e0e1365c070465e645c15733434f)
(k 8 13 0x13c230021d13190d001572d00a7a0f4f3305eeb674b98e64a7498c5e09d262b2bf08a8c8d12b0f0198fb9ab918389eee2b8ac098c8690607744bcc1a138adcc2b5b0718a448393c732d5713caccc13771c64e21ab8ac27158712d0ac4c64343453cac235985eed72d573304ddeaec42709f3a5600f3a4ee613c9c56be06a5c4f01958230708d829e00e5e6010f428ea2f39e09689f3d11d9ab99801b32781145eefa5602278746b1b63c274f9010d1377c9)))))
(br 151
(br 168
(br 117
(k 7 12 0xc81f1909e4e23b687d7c6397c83eea31c7d3c3d03a396e4802b691c643103f61f2f850023f92be0fd93c4f05c74303e1fb0bc1d7c9407d7c4c3f62f8568e0e218b68e3b1217fa3407069793a010070c01250cc1403ec8660a8efe0540a022da3c983a0fa8085fb217d1c542397f8bc14c40560c0218c2b060d00c697c8313d03ab80f5190fd8049463471f03)
(k 8 13 0x393cd25f01c62060cc0e74130a4b46601af918490316a1fb0f96b481f690040ccc098f87ec310b83801130bcb40d7c9405f17150562e020e1597c170897a823b21f0d130020e1103c44511e0c5493b50d3116a0fb89988e00ab8384e1264f500e247d493577f3d1108915450d1b2019c47d419ecab9e88e8107d139244888a9788e5a9c40266009785e010d0156c87cd096ad90d118d2d19))
(k 7 11 0x6160191802e020e4abe0025e4a660394abe0ff0b22b61602c311321021c72d1892b995832278584973930b616192b0ac1603a0c158c8085608c9868be2d9585e4898230d1888e5a19a7827029780a02472788d0bcc464742d0c432480a41524bf42c11c8c1e0e178311082808b75b470b93036d))
(br 165
(k 7 10 0x33828048e1605867050177348d2891cc9e0b61f707b947d100a162100a168e061e2740a16039680b032d40b033241c84040583ad403efd3a0e5a274b44eec8142c0d1ccc0fb8580b1f7d10035c85e8ad84a03034255c9542f446429726240b03771d)
(k 8 13 0x438386480d7acc7c3c57acc7c0e232605816e10103cb53d59806162200e7e6af5a968476600e342d1ccc0f8589d08858163e07f41ea16321a3b57c50ab63a1f4cc02859dc57814043c1e8c90d0f2d119305eeee13d47f464248c9dc93238142c0c0b0aa161f38464374475b40020a167706e322326344140142d0da21a038440b038476a8e1182c7d5c6191c227f0f858199cb81113d57e7421f44448c17cb44566320060366ee00c4407f56f4474d14f50b27))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x2c0002100000000000000000000000000000000, 0x6001000000000000000000000000000000000) :=
  (br 158
(br 164
(br 179
(br 162
(br 184
(k 6 11 0x10aa2c90ea9236f5c7edc2d5695a04a480a848f9241c298285a88fa288177dbe6c0703fac6288285b29be30d3f40549b71e4ad1fd15b4e9342288f21fda70737)
(k 8 13 0x322e231f108b2d808245d1c1e8cef88b37ad85137c5918451911801248fe9f22908c8df92fb37de2de2c2de6c642b4e22f6f169fa379dec764cdbecc8510b042a2122496809c90de3e232461442d9219144df0ab63e60dc01204020f5b3225801dfc053cd6c13fc54a1911b80bef79421305805e502e0e618322ee222829fb8485e60f80a9fe02c88fa6fca02de5203e62edb2d03e616a21423e65a3e20028a9fef016c6a2fa01ea2145a885e184cba9b67fef2265d62c99294b65))
(br 117
(k 8 12 0x716c1fe2883c126083b2ec803b076d941fe289bc5b3f47032a7f948647f413eb6a27bda064b628c89ec58534fa88de9fe071f01150108c81721297ff0fdb824885ffc643ea21e80e520f5da42038faea7f813eb6a21fda1fd65630deef28f691627c5cdbef2921062ef290ff1bcb68e07f617af687f56efc0febb4067d943287a87cc4929055821f880cf82324bf98925ea5ff13dc7f6fc292c87cc7dc016f1f05)
(br 122
(k 7 11 0x471c4175477c1d8c1f32887f8ba65194bab603e84151b86f220e5202e2aba378a6b5a63e18d746f00eba5ea2a1f4f2523eb283e6ef2113f44227e884bd575141f30ff1f427f97e97ec6f915d5b1901)
(k 7 11 0x48f85aca0a43e615910109f148522e139e194b49927d4419170963029ef5b1231231a84ef151fd0a429213719051094cbbc647c041c1c4546e320232de78f98b42d9ecf8c97e804968ca38e205017cfdf070b451046e22f9e0529fe11db932455d1763090195d1705dca1ea88a8466e27c1f3171905011f6f))))
(br 171
(k 8 15 0x110700755110163d039fc8059fb2c8b98987087cc2a021f600b78113d07fc1106fd9cf91090fa0fcdf6e2e65cf088adf80a42f55d193f3384df22bfa1fc994a307dd9a2e97a8b8c8a80838f9bfc1f02e12476f01939969fa8c46d413f44a7fa23d88070fb65870dee258994115ff071e81945de41c990fb08d625d6f011f07a1f62eb782232974041c6424975bc0123e2e023e6e608a3f418edf4e3e9112c99532b43d49f0b848380896ad0ff2937)
(br 181
(br 107
(k 7 10 0xdc8021e833b25ea3e7e643ae41130aa85ea3e8fd07d72027f2004490047dc016f2f51f08903ed6d7406e4092ea3f55414184bd4123e80bf8220b47e804fc6147e84bbf0901404a48fd13e3fea3114b602fe0cfd9172f50084b7c88c21147e8aa120b6096f16ca6445b190137)
(k 7 13 0x40de7e65ea0222bfa7a07f8446f05ea149f99e858082dc81bd3fc6f2f55fd01007cee5bc04fcdc41bd24bd54e5682417021274c09059bcbd4640f9f7844ad0fb0a42f59f5f87dc2c090f4239fd0665c1e28ade020a3e0710f11c47c313d6102445543d1903e4c8157ee445b19013737f81845322035a08968308a43c6b448df8aa91238872da9889ea880a05b511f33d91010b0f))
(br 185
(k 6 9 0x16d943785cb4012587dd8801408f8125907ad0cab6320b77d6f1f0d7553fd07cec5ccb60b71f2dc220ef25559610c2964705c5a4905c216109b71923)
(k 8 13 0x16878898477b8844166f1f8b0df728e328ca9211322ed65b701f99688dc83f11b50df92111f5900f9b1968f882d4c8b661ef0f980ad6447d03e65a3e2aa194f40731844b47d07c47cc06e4613bc1f36f136ca5900422de05dc47ccb47c437ab5dec23782c013d848f98c6b50df36e20b92ca60e5b6e1326f26fbf34044ce980a0212fa3e461d475590243f0b657d002de0023f023b43f0b2fdec2065915b0107f87d805d8c7dc4010f18c6510a268c120e2241c096fb52d4719)))))
(br 124
(br 168
(br 162
(k 8 11 0xc72c805e452cec5f0f5a9286502e549c02a9e6ca9676004a5a79b293af80693ad6dc32a5a798cf680f9aca5800b2b257c59c7d71f002298b9781e0731ad4b40279252655f63868f8807c515c41712ae2077fa32d15a0f98bd194422d4c0aa9948b978485e3fd696e2b75ca4178a87cc845c03a9a88083e20136e00eb8a817d72042f6e26522c80e3102fae0c81edc540beb87e36e2652a61a6481d898b9280e2769e62f0a458163e76e9fa0f9ac8c70a84c34488980901d717294b03)
(br 127
(k 6 9 0x6dc84a068f884aba3e1904c09053a763012715a02130392af8012707e3816ad05d1f5300ea64a174a5b434b907cba4eb52d59)
(br 197
(k 7 11 0x960e058de031bed42402e515d530d09463ae94a583e785a0b064e2030910e5d5fd12ca64480c32bbb214c5c541cbc1929c0ebe2e80903aea7f86f09c90363006d69381c06d687ce567dc07d9beb438b78f9afe83203af8ba14e07175d4ff6481b1803ae8c81e075f175dec907c4521bcf54e075d4ff031501)
(br 190
(k 6 9 0x4b04b3b131381c2ca40681ee401ed190120f9808980d0f1f10b4b94b070092f06e481a09ed275f)
(k 8 11 0x181c642c0905c1d04510fb0318542c0ca403dc88d044fd2c8530d0494af8250701c2a0a45c240c6438824b9074101c1603848c909783185c1c0d8e638176317dc17c315030b0ed109edc821b9070bf4424e1744aa22156e9fa18edca4378a992c607da8ae97e81f6420632029179f7ad288c92701b1922149b7b4062a04f921ee25091c963896c3cff30dbc4bd4272540c0db9cd292fd5f01)))))
(br 180
(br 162
(br 96
(k 6 8 0x3703c7780b88b20e3e2549c0723e5c554ecd7116c9d725401c945badb80f9aa9ff83e601750075d94098581c32405d51e2d7178503)
(br 186
(k 6 8 0x58a89bc00a28bc2f151ef0556b16e060e17093bc2e035a2a87c3b250df25120f9545513593256e2ab28b71359030d)
(k 7 12 0x6e126f568342d568ea1a060f8dd5a0d00f42d455a5584c362dd4ad01c2fde4206a60120e5e059db0f907378175f72dc3e6b68c14f6c5e12328bc2e5ae21b81e20a978ca2e06037090f12d05eb57dc0bd6a9808b225094b73281afb86eb83e61c40f12fb808bb7803e5142ebfa0b81f217451971009699209826a7ba07d9203c4ee82609afb8bd881c6ac640edc13650d1f1)))
(br 177
(k 7 9 0x650241f011f31bc5e3281b56c72d2fd1280e088bc24178f980829878808a65e5a18cb44a6d0d1f107c2d0f9b2a58131e41e8c588b8713f3532b4634505c563e43f1945f34046480c5c2401bc806ca1e69c1e44838b265031f0d7d)
(k 8 13 0x3e60347c4ba5fa0849c2fd3281be8e464019d9b4175b45c048187103dc8e209033b0a76e0382575b4bc840484a12a986e3e25d0d6d11411563e2179bdc6e38d5db8021c40fb36eba1c5bc7cc0b0062ede0186be82e978480e220171579070b2d432bc89e2ba0e710d251641fb78de0d597d01c0181c5c2c089f9622ede162a65f71f7002076ea9802beef2710175f7016f0db7004304042cdb2982a020e5e14e220b03df85fa64af8bc9c4340d1f96e5f1176f5d6d1f)))
(br 184
(br 170
(k 6 9 0x14c37340d9510888169790a08a22f05a0dcd114a8de2e86be82d2f211f00e123f80821372d06699aa66e536e7d0d61)
(k 8 12 0x3edb81f3811f5458d6a08f97d150d6502cb70986ca851eb8480900ebb78420e03fa536e32a2ccffb7d70d3703e202ed01cdc16b2818d72d0f98115ff7d1f0a4090394e0763324bc7d011f1e40e0b514bc7d0d651ae530d00f73f3197d07c41f1c31b9688938c94a9383f94a93f688100b889571a70781c7c950335cdd857c2b45e5262149081a070f984e075f6500c261f496aa0e2a98e6503e50c4a2421fca75a1447cc2463a5968315302607654b0da7613b))
(k 8 13 0x208440683e021f6ca0344403290794d80818947df47d3b04e121bc9c051201a152701ed0910179030b418c343ec7c42dc31e512ed01a5206facabe018044204a1b6a221c56a070d00f9e039784853608394ec10841c54047c018f81f3129b8cb28521380b2103190aaed7103806114043ec389e8a73f3270186806890719653b005d1431530fb210101a6e22024dc01c122e2f2103410426e005aff8ab4c043d40b03a48840c01cbc2c778087d80117004fdbc3f71b27911ef0d7d1f6d5d))))
(br 180
(br 184
(br 162
(k 7 12 0x480f018580f808a8dc24621a6b8076f5a2840f0d004a1a714f4206070f9d70bc4cab74b2d06d0dd71633e2a86beb7801a982600dd54c36dc1f04d549b3a81be80384ab404623aa7c4d2d441f07553b70300c0101a5849bc2291ea7094b2d1f3)
(k 7 10 0x7c3e20de3e06fa07c4441f1651947cc1f7d270ca032f928750f9784a0c87cbcfc1f6f2d0a2ea0fb78f9cb803652f8b7270936e0616ea6091697908c9d812a2f52db9114101beb889fad85a1eedc345b86a885a1743caea997859f863d38447c4089feb83f6f9192f2168fd557c5740135cfc95018d72f1010db76f1f6d))
(br 160
(k 8 13 0xde3e239ae81cf800d7c044c2980825ec7cc0f6de063e731e407e3e4043c8386c489b329e7240d7df42e8e47c06bd80309068990d04e64a01f39111043e5c83e7222a76e36ca6c63257ceb2fb8240b53068f808208b9bc1b92251136c0207edcb70e282425fa1fdd043e4a44b9a997eb89101978032fd06fb7030345e4a723e735d07a070ffa0f1f20fa1c488b2ea0879b71f03472d)
(br 130
(k 7 13 0x13017b1a61145c0c05bc0659139c1108c21fd307e1790a98ca96098b61f015d03510b1841f07d874c17289bcc60289651136114542144142c7b22b780818480153284558b8ba5e6f13606c2e28a22818516c47c42f37db85eba05cbfdd62e978087c82f015323f45d2f30a5d186ff011c4034b61092d)
(br 118
(br 162
(k 7 11 0x19201909564b3e34e443e458ec943b03450b42d0306403432147192fa325f5141f0a21607032112a9864be9ff8b7890aafab7d34511cb4288be28a8e43621b67fe1fd908186d9ff818ea4a96ca006a2a6116a6a21bc0f12018c8120180c5a2a3803514b85)
(k 7 13 0xbcde3e217a58063b5d2fd020446d7246503392156e6597003ae9780464ec37a28061a4480c5d194ba079a018490f651cb45d174e4764a006723e1bcea2386e988e06320fb244a0317227d3b132afbe8474107c4fa475f0428e69d888a218fc3f2d2f094340300d14c90196b7ae8f81100d14033f5d5b6d))
(br 112
(k 7 10 0xda11ee7f9450d610610f97d9f0fa477b1705c0f90b8f8adc8e5a0da2e8a07df401ad8063eda7e08a3f471048196310c13b21f25e16e2e068e5aba08ebeda0880ba071a122e0380c091945472d00301452fb8192ae980d1d3e0048eeb71078a7c0c87c8177147452d6185)
(br 190
(k 7 10 0x1893ef630801ebb09286801a088276fee09682724700cedcc4f8f88a303d7612d00f3e508b91e1718c733b9f0b3d876621863c47184edc241170e6763998784833e26a2064c45b1f45f250d1301f7d0307cd7278a7dcc942c470868efee065745544a38680f1d72584a46d189276ba47732d3f)
(k 7 12 0x2501c210f8586d0bd31044e7c01a1441216d1cc3e4a2e0476d2d88ee61a263101e012d89c3e6dd30a25fa7d05fab65b8fb68183e4a16178068e0bf4bc0197e868c8215f15b8076301f64bc2040d125fa250d1f0bf47647732d3f)))))))
(br 196
(br 176
(br 114
(k 7 14 0x34c9603946de699de3f0b8c86c69a60fc341d74c3d5bc2e328a1de1bb61125fa34cfcca75f7b707a869f80d2f34bb7821a3049121a2e1f821508ffa8c122e21a5bf803954488403cd113de3f0d34c240b432f113622087b4c1f9bc2f6e0be6803818b87a8ca2ec80f3fd00e8a116f016d32f3f0641989034456fd31763)
(k 7 12 0x44b4fbd143405818160dd300c0d00dbf4d1402d6d440fe985b01049140dbe140641d140b3f0120b0fd03f7030b5b5121170f507e210b6a21087c5102ad9f819642c06859bc0c605030b3f5bd36d22407c3c5b108c80821510b031bc960b430fb))
(br 175
(k 7 11 0x62524104a12a8988c8172d2880b98b98072d0c424640e6a2262a0306382091447e0c4945d4c1c2cbc841293e2514c5c847797e9de431a160067fa60fdf494170941380c2e7d4485cc3705121592706f2f50bd7b65c3ea8bc9127785ea2e0bd67c2fb4840c640428898069f8160692a889803a49b64a128b9796a08421b9da3f32102d074f14925731da892d0012d89031965)
(br 171
(k 6 14 0x4973000c8b989e48010fc608bcf85fb20e3e6ff5a83d1103d404dcb51cc526e6206e493f00322a2e6264a036d4b51fd30822485909942d1f00b151f0103)
(br 170
(k 7 11 0x218b1bc7f4c0f051254fd6c3e164e0558b115b0fe9ac8b60f82d211749052f24a6e09449591fc700b02c056de40fc2e5e1607e5e0b85fa7ea216b602e3f0b51412103ec070280e053d1c56a05d36f07e2893fc045451631bc3f51050b1f03)
(k 7 12 0x8968221f27025510b049bc62768943e5a3200f2d1fc92e40c80c8c480f1f59c701fa7f97a85ea1bcfc3d7b402b781f66f5191190122a216b61db5e289911901150658de40fc01172f0b00fba88085ad814a7f853225e27fa440464846f02cfc0321ea2e0ce4b19680b4ff02e0ec91bc0e0f05a7fb181f607ab780f5510b05011f03)))))
(br 100
(br 184
(br 170
(k 7 11 0x98590a083f2f068df4934c24b781becd816423e026763701a490ab795009aa9da15242a80e9c224b9a2b48b0b1fd3b43e34c7c0df40900cc4018689a4cd9a60b016075a42c20fd3cc4d8220185b7ccf82600e6cf2167efadf5b)
(br 162
(br 179
(k 7 9 0x14761234c2407ad03fa6ad6f010a7df6f29c3456d3d0837084922bbe0e621361a4a29e54bfa6263b53cc3d17dcb753130f58c533b5fe4df04d4cfdc166c0febb53f41d5376e26927692484ec08404f47305053b775186eae62df0cb7532113950b)
(k 7 12 0x810b17c553b09270dfe2a03476aa7a6087d411183da329525476aa2a2574d5a3c8df15ed19a7270aa37df0731079109b83879cd4fd92cfa638665c2f12c4351c7c2dde45bed428c8dfa60c832c63b4a8583bb110d693808013b0dc1c3700e9276698ea730b952713))
(k 6 12 0xfd2c03c33f83208ca8fe54d3e4780601db978bacb8060703fc340ff2f399d9281f271d4de0bc5d4351c1d51c423276fa398de01fe5b01c30b60296172e3784e030b3b1f3)))
(k 8 11 0x943e7366501f3454b6fc281fb281b4d7c69be8028b0358b680384d84df0a1cc4c04d083ecde2585818f984a016e643861cc952d965c0194f30fb658907eb61841f6324202d841f60482dbe140c86a3c0fc3d42c5c191ec2c3ed940c193e96c018c908018cb083ec04f5914b6df0a0648a216107d83406f581a8adf63a68e0ec07f87da39092e07dab51e242542c3d42f8842d94e600b3f1fcd10be8184100c1f208b909d4e4733b253fd))
(br 204
(br 160
(k 6 10 0xa40b8bca42f0fb030009499414929f4ca5e1606720b8bc0068652fa1f60091716813de5e4a82760b4bcc5e058161ea1156e0f5412d1702e5a2f0fb47)
(k 8 14 0x1939cb8fa00edf29036d019b93b1fc3f949781cb8614522c00c3d45c1f616b08cbf8613b05e3ef160c23f02001db0051586340adb8bf4388abe97818ccd843610b82e0fb0b585fc0c9045c1f60c87641896145b147ef0a12d3d9147b032c25aff2e3e60dcb4a1ad1851c7302c0e520f40e5a0181eb584ec16b095a52da1ee5c0b3b1f306476045fdb40c416fadab60b635cc0ff03bb7192d0ec536d0b2f3f59))
(br 212
(k 8 12 0x6f0ff63c00eb4ff5de4a094e63e647094ad08b9889ad473fd2d0972930d685f110f5bcb564239fe87cc3fd8f0ff49432a3817730ec948e7fa5a02c5bcb97c3cb41788176e5ade0026540af8ecb47cd64bc6526cdebe0c24afe9b00c3e252184b47cc196f970ca19030c2fe6501c3b61b18901a8d9b112c2193bd334c0c808b6146996d8b7a3806650110bd696a3894ff4ad168764a07603614b0dfee20cd0968f988eb10887cc23db88e7ad32d6f5945)
(br 220
(br 84
(k 8 12 0x1bede3eb7fbcd35f06134e2df7bdb40ce4852072e01806fa3e8ec94ff41fa9b7c36db8befa1a36ad86ddf1b5f5bc5694edcfa56ef87cc0d0185aad7f2856a050aa620e69ab40f7dbd856420a16b40b41f1e57c07bc3c3f0540f53ec6f781ea7d6f19030ad0c86832defa56b0ac80f8fdf4340d612e4fa5b00cb50d19ef0db6203e3fa874ab0ac96c190fae419030f51721f597d6fd347)
(k 7 11 0x1281b7cfbdeda0b4297fef9701f037d082067d1ccec94ff46505a7d2df785aca060c96cfba68e034fc3781fe7e5a8e6e82a6e8583fc5bb61f316e5a18cb6346d253f5312e0ff2d03fc0ff2d3f7f0616fdddf59))
(k 6 10 0x311fbf92cb9482ade47e8e06256500b2701b0b7c0b9f0229fa2f15b968078e7025a4e059bcec7cc03e320325970d3d72d3e81fe0b29129d9a608ede702530b6d3f59)))))))))
(br 161
(br 127
(br 164
(br 99
(br 185
(k 7 12 0x5b796381e6b43d4b6da37ab71ca40ff2d8e6192b34dc817ed22795b6d990f2d2291229fe5cafd9caf2b7ce0f0acb6323ea064240c9087f81e1093f4bb22192b05de7753cb49686f2d826440bf5af3e27f33f939c526f9116c527e63245b481715348deef5b7923)
(br 165
(k 6 11 0x1bdd40b5b4700f16f1bb37b9c885b91c71325bc7c907d43c8399c45b19687b48160596259ad730458b85b9badc8569bcfec079fdbfe9229e21bf1ce67f2ce03c5ccb4164fcdcc0fbc7b919)
(k 8 12 0x56a9861a9a8ad8240787d5a4ad1ccb446768fa8c85a378fa87a1f6c3b90238b03c2d379ee397a85baf9b915a6f3d00ff1f54f10ff83eadece327f208ee403c8cbd62c458fe4674f14739cde46322b4f414968787d41f56fc7915fd0237908cbd62c730bd48ee47307c2d3f9470099f13f98bd4fe47e6463217ec7c0383cb40f01ef23eafffda0383c2d378fa9f9b4b192215a46f206f531f5079197ac58476702127f9fca38fa85ea1bc5c8e7f246320077ff3fb0f2fffda2f91f56915)))
(br 111
(k 7 11 0x6182e5a3ea320bd6fc1c53e99323ea03ea2ede6202f4eaa08d546c0b91a641efd44a714e5a02a5ead7329ee11a334fa6310373f1550c6ab4e469ac1efd2c31cbd42d39ce7174f11445a2f51ff05d1f1a323ea29c643f955d300e6b15aa3b2ab7f0207f233a601e34e07d46454c5bc1b054e707c857523d955bfd5)
(br 117
(k 6 11 0x1f4202e1ff03d4d44f40fa15fd0c329e5a881f43b21ea2c08e04bd6e45b07f8cb187a2ac583d17a918c8a831145aaa11f5192b)
(br 108
(k 7 12 0x1a4cb190d2f2550fc3ee07d92daa3f7903ebaade322a62054fec6318bf157fd518c695f92655ac11ff0da177f608a9f8309cefc695f92b04d7e5f9154b07015b38b8fa8191f51b1a46e0c95838bf370f0197f072b43cc90c467045684099141fe5fb49b8bf2c61581)
(k 7 11 0xfa8ab48e715377939c7e326206e361f8c988158c8dd3e4c6118578e4092da57e4b90bd4641ec39b8ba1cf0e374fd204c6babfed23fe0e01d035a0ea6ed3ce3c80ed246364bd4470ff01f575636901d4e649d497171f52b19a12d)))))
(br 154
(br 176
(k 8 12 0xb652dbc8650110bcf0e189ce5ff095502a621083d4b602f26e169030616de40412d037eaa131601c797ff6300ebfe1f083e707154ff17fc5de70041f1600bc9bb480e07f854c41204a941f707ac190609009087d0f75282d00bf81fe092f21059211f7005e60d7d4bc4831f9da5be73cb287f23d6982d0fa9fc80c081fe1ff54592f0905401c36a817bc8a824008fb87f83d45e0c16734840f70f52d7519)
(br 177
(k 7 12 0x592d8f23ce98160919a500b8a98e0d740fe74c243c8a98e0e957c4091e417ab19e5760c064f3ceba0165ef20788bc6564b41505804aef38ffea80074d64b41583c305a0e02b86b3071aea39ca519a112c1c0a5311f503bc8a85d832641d8c043ec096484c1647dc64cb0abc98972912446c592456c64669d564e74cae99b4a5b790137)
(k 8 12 0xd256dc8080e0b5a4043c6b8080c46300968788baffae875490b4bd4310ea3ea027e6b23241812b6318f26e07f989861143ec2ebe217e41c468bd08c6023e25a0d92f1f75faa848072a8a80fb2e45d7c46e5563835d03729ad06e55bf18c6ef306156fc26979c41916492f907d83d7403d25cc0ff248f87eb6b2419065200fb29e783a50256da42b48349292104983125ce12534a264841e60ca525744c8089f99095b376d)))
(br 159
(br 177
(k 7 12 0xfa80a98d3bc828a0c1ac60a848fa811ebc7b47f2134e3208e7f20b5d48ef34e6482a13ffb58c37cf89fc8c80a217cd67830d57507db3b78a88e355bc5d2c96bab1bc8fa8083f98705873c8afe808e64a469e72cc18c967ad15010f)
(k 7 11 0x32205c59d508b1f5ab2d7502c1a6c84aa8c80d63eabf6ea207642fd7fc56d554241f518c3c05a414e6b231f4fe4255448808780209fe2a12815518c3da5b4154fcf2855b0f809170126f5f5d52d4b5741f59638620fb181f5154ff1541f8369c7f6636a2f4b21a813f91947))
(br 184
(br 114
(br 131
(k 6 9 0xff8af54159788c358c2c0f4c67e65f958dc7fc31b4afc8384f9191fc8790ff3707e632069b8da3f369631a473192b01)
(k 8 13 0x1e8f8d9f9b656a32404e6560ac2c0058d7e6440b49728b2f5069016315bc8ba85174fcc679c508c87a6350838323f9158e70f125b180c6ba81748ca5b4024647d404902d2336bceaa0c9322f43dc3e214ba8caf81f12f9f99540c9f9955d79f0c0096a2be705bc95434ba9db6a07a9fc8ca38020c5ff45f6cb0922b7fd072645fe71180bc85fc08bff4e12aa0f4529214a7f4cb26405e57c07c45f2a652463639e0542c932c7f39d3988f4230f23eabe2b011937))
(br 99
(k 8 11 0x699f2e4323eac315a321e03cbd407b3b0c645683de427c868ccfb9fc801de47d5a4070bd47d46433d7c8da0fa89f21ebef22f511c64fe454c302cdec31bf55d419470231908da6b43d8c0ea163eb160583de40f0eb320f1f5691d7244c82dd6e44f11fc80b0f3a97ae464ac14ae46c0a485b42bb95fb01fd6101c1e4c8fa87a853f2ccab4a57c212656db4ad27d6c1499a3f36d530d237903f32faea9848c1f98fe44f1795f291937)
(br 109
(k 7 10 0x3eabe0981a3ea6e1baa80a9b86873849baad38370dd4c541c3ada8118a827545224b69b8d897290ea476f1547e61eefa1470c30c7d454d7a71863eaa70abc986a70be23eac3156f0d6102c2a049062a1ee025ad4e0fab384683156fd519)
(k 7 12 0x1b4fc37155a436ae97a8d2bf2369b6bee0fca58462925d6caa1bb6a98a8683881831b42a8acfb0d440a9e86858a2155f70c81207640ea701cab7e0c9547d43402bb26b6d55538c32f50dc642911925547d67c24055442c1540c181b8d97d80e812f50565ea79150d13))))
(br 124
(br 204
(k 7 10 0x26f3a9181e839220200803222b6b0de021f60fc79705dc71b9a41c0aa88581a4a41cfcad8183081174fb598e8b550a4dc2414cfc1484cf8be5ac15e39a43cb90af1c29690fb32409348f916795b13efe1fa7d5a5d532937016d)
(k 7 13 0x23fd184158087dd28120ab0c1f602b62a8070fb2ab4b68630269c630a839ce1685c7d58602ea0541c0a98c1c670f26f8b7b3945ca2a72b18fa8087d827cafe80e670b6f29f22a021ebe0ff57c010781f8f2e1a5542d84d383c0a5ae0c2dc58b6522e8def43604693ea94078dd7d752e03da40f7d5b016dc9))
(k 6 10 0x323fd5f175cc691b81ebada638016f07d8c83e5c02a920f376d22d1c008b86f3e14d24b48c00d01370f6d03f0ac0a840a45ca23f15010f5fc913))))))
(br 162
(br 83
(br 114
(br 176
(k 6 9 0x518c918108c9883ef8e1fa95a436e6f59064102bfe4633a627ea6c552de55d5679c8b4a88b1f107b8955f99b2f22cb27ea25564878b75059811921bb)
(br 184
(k 7 12 0x6f6581c95a132d420347cc79057ce4995a18d751cf9640996620c72ead7fc65b88f9aa863158087846730bc6f03c47b6995f7d7092da733a976c74f37f03d5bbe265943997b2d4392bb1423fa8503f5f1d2c2dc3dc8cebce6e739cc5f7387b8493ff07bde86f4fd3f503c845de983c95e775c3)
(k 7 11 0x19bdce01f1c1f3204921376d17c25685d532190365bd0324337a6e9fa0cb28180ccb948193721d541ecb8e032498b22d921924bfdd87cdccfd401864dc1e0bc64bd32c686d6f5e9b81a06cc82f7a0871dbc75655f7d706e5216e066e0f191541eca3e20de657a654b03e19d3e723)))
(br 111
(br 203
(k 7 10 0xe3b60faa89bc11aff806937e2fd1c1903bb00c2888a1b6277a60ef4cb51b85e519f90327ea7e62e37819519f915310b35a18c0c0681aa2de8e32194b3561bc4ff511915164dc8d0c58be8d32ff8c91b1c09ff1f22a3fe09e29fe32c6060c57ec511f51a63fee2760fddf403a503d4c7d75900d6cc7233799)
(k 7 13 0x547e45920defc263b074ff06c8b89a58875a11eecb3ce3271c761d97c9d41dad964de642d9de9afd82462c1baca2d247fd7ecc95f038183f5119448ba63108d0c0d010ec912399045bdd35d8a50f576ac829973f5c300c03a500c8c3257ec9e3ae18c28627e6b22489929c709fb2206126146f1bc962e52467ea6e0622f0a0fe74f9c1f0a21a69c09fc95a42b23b5c4031ffbb4719))
(br 112
(k 7 11 0x7b46a13f5054210556cad0aaca881fad6e18193f537a33105b31bd04647d34506246b21881ff952a8ddc66434046626ec7550184be198e0355163ba6717fc8d1cc7119bb88519fae1846aa0aa38293f51199615593731194302e2a6729813173597c87ea5956b9c6b88564368badcc83f517254ad796385d4c8cdc11d68423f5174701)
(br 110
(k 7 10 0x8f4f9c37204011706e998e1b819fade84303fc1a62016b054020e1e4c40342b24081d42399fa81b81efd28068f761b9ac230382285c3e4630ba991b580803970fa52e7a50a4064629853d737590d99)
(k 7 10 0xc31740a86f4233297a8a855109617f6543e84958112d4564593a8026e2c8dcbe1f32144590d130b66e438762aac80c5463ac9b86cc838e705cd3bf0ca2ef2a3be0b3cf8673af45117cfb8b87f85288f4f9c4389de97a294ebbbceb205554388ab58597116c46595337990d31)))))
(br 131
(br 107
(k 7 11 0xef36d640472137db592d0b42d590035b7a4f914031bedf79fa80543564008bb6c1b86ac946071ff6e2957c14e39fa86ec7034818f29032f30322328d64b40186e329f2c700c033717012199294168cb98438dca4fd71c178086e1bb496a382cef8a85e2ca285b292f33703bb)
(k 8 12 0x2c88c2c2f5766d85cb4bb1ce475615bfa30b0033f50525903bfbba1ad0a511d58c6b2162c8c68100cb37e465a0acc8032903e650de81b28032fccaf7244a87efd421ba5605644c34385021bd09fa8565a3e640a8e660cef01803bd132f426b217c4e6403c45e660c1fa84a94c0ac80ef42c8a40eec3f5ef0a56710637a51fe5ca45c151fd9c953191b5ccd68460bb29325211eedfc23e71fd321b89fa212bdb592641a170347c3717fc64bb2c8f8ff859c308eac2c69cb632d01))
(br 99
(br 59
(br 75
(k 8 11 0x9ca80c2645cc43b254fedbdac00c24de46e7a10917903dd929ffa6418096b255c43464f29b94a1f732be1a47f25ea05dbdce2983b5b3287d8ca37179979070b21197ac58bf92324a2bfe085e516ffe1bca4ca9fe378b66528e2d46440c085bca2175311dfc51c3950b0fe62166dd4445886942173170c4ab6f2897ae737847322e6d9443f55d8be1af880e0ff042a6de16e4424dc1f15297ae6294425b995d9bd7a061f605e15ce06ac90603bb4719)
(br 85
(k 7 11 0x34eecbb1705e641702fcabecb50811869b9768e5e87d823109ccdc8e2e325a0062e8e73a643ec1fa80c5d926ede4c8f41fca383ec6e320e5d916a20c873df3950bfee792238ea065fb8bab5085951c30b)
(br 90
(k 6 11 0x2c3f5ef37a6428bbcd61f15f702e261f1533f97c83f5ef3780b7dbd0166f7d990fb016a3867787ea596f1642b212d0de52592316c422d885f4be16edc211f1199937)
(br 100
(k 8 11 0x1aef4067845c950b210437a597301619bd2c8ef9407da9a3ce13f8b9a62c85e192a0bb98e117214f11ff05c990d2542c0b6172393ca2c432b2e62f5c22e05e1942071472a160270c1f6329e24265a849b4293259b7190ca7eabb158852caf8ade542c0b05d4cfe0ba38320bc36f18b8d1de460b0321f6708b82c84196988e2b0b8b0b6193b064df95e41fa97e9b4851cd6434731700f1d3530fb6f)
(k 7 12 0xbd7783f55e9b88bbb471709547ef255674c2f6188ebb5e8b858d23712a8ea5d306e9547bb2546eb3ce11986b205b1a294426e2e32d3bb0f5a607f8b856177a14c3ec7f2d9916c4659284bb168b85b75529325e662f24a964be370f7e714c2e14d7f4213b2f939c214ca987d932e708c7ea2117376f0f1)))))
(br 77
(br 180
(k 6 8 0x643e17a9d8ef79370bd453193f90992f53bc114c37170fe429373f50fe46eb20e1b806cab7e98376f3f50ea7622d440ca2d7c45c5421379991)
(k 8 12 0x5d8deb2638326e7ea4f8be3b2fd0360c810b8a86d5fb16e44de645fb05f5f10351d7ec6f77cf88c864afa7f8a876a2da592bf61ce7c4735fb192b34c41cc80d6fd39f79515b76174c8fea24c8fd7bc9931cfd40a9faa3b7c8b3877a3dd83b1badcc8238cb9eec0b590b2763f9d30a21f637990423211c645be7bb02d64049fce987f215164b604909bcccf88bd37e9845baa3dd8375b99919f70620cb242cac5ee9a6499593bc12f))
(br 122
(k 7 11 0x2fcc63f105b3bd30581e332261460cbb17b220743821fa80c9921071dee2779bca52d996645fe71302ba5bb5e977ceefc12f3bc036f0df221f88640dc40f24f1bb4c8c958a1790c4645704ef39cc9156f13670ca7ea5da380ff65bd2d)
(br 176
(k 7 8 0x1c42d3d6ac28062d116a30a0fe464ad8b3f5ef032ce3f836140fb49823209cae9f3851070a21a56b7b39ce5e2df9cb564910981cc10184d9c3cad8843f94a87f8030c8482c54bc7f01ee952f0ff0217f07632dbb)
(br 86
(k 6 10 0x1fd64a165de9682d172ec064ed66f43f5179f715b7a1703712b45f018ac7616164ec0cac9596e09ce73d080652f38213b01de8b8162f5113)
(k 8 12 0x7311c886f3f15082c0c10964bc0323418652b2d102170b324c95901d0d6e0846458162a50916292c85ca8188b4a91964ef042991f1175b3b131a40610806b6760e177423988c4d449973c197a04d456459990d08fbc1fc1d8cb5d4778bdbc1647fd7eca1032d0bef25d9ceb2bf6108fd644e51f897c10bc8b623911903712f471148523f10f97cbe65ce22c0c5995285e48c4c2654de40639c4699591f90f27ea032f3165cc1dcc88c7919210737))))))
(br 107
(br 204
(k 7 11 0x5c4c63d6866ec05c55c546318ff5b03321d93227c6544bf451ccc1876260c532324c9d8a8595a0645dbc378bab6fc19bb01ba49d8b89832ba9d83e20663b68760337076196b0ecb2aa0a40cdeb6642451032a27eabbdf0096503092ca760acf4178e2c88c09991943140aca49b846590ac3ec40a48ac8101849b8095947192d)
(br 182
(k 5 8 0xcde97aca7ea1682d62062765ea03490b4656434d888e5919bb)
(br 72
(k 6 10 0x3bb1150d2f4235e96814995548d4a5b9903162de25de89681096ca5b327ea0b632c73f52c5ce73ac77e94065fc69b18347bb)
(k 8 11 0x1068f760a4dc0b4ce3845ef1825bb60dc5db7321191dbc64fd4204b542152ec1f2accc1b49da550b51c64e74c8ad31790c9bac86f192f594b22fed42a23b197a1ea8cc7326e7ee228c6175d97ef819de18de97aca20e04e713054c564db054bc6b0c4552ca52d994195d63ca40c1fe8d03060aaca2598868aaccc8df03146155f0322a074a20c2a96e7592d44b05e0c551eec0c88dbc23bd1ce1176eb4b564e739d1507762d88c0dd14b431c18635f1150be27553370d5999b71f9))))
(br 91
(br 101
(k 7 9 0x33b208ca5ce6fde12ab22ca38982cd6aa8955937990d087ce164374d5a1fe12bce261d5f41a34c55ae660ce722cd31679e5411e58d232aa3ea0fe17d7191679cdc59066f5cf8622eecad5934c5559e7472d)
(br 119
(k 6 11 0x39e1cdc5ea0162ab52f934f0c8e1247fcdc0c73ac846034295e9670c7fc0cbe45f2fc733f30ff859a65d85b9f0c7396459530d8d7522c835083565ce6e0a2160d594795)
(br 109
(k 7 10 0xbb14bf895475288f9c6b61de85e35d694615c3592b42c9b9ce59472f0bc4ade8bab5acbd20d670e7dcbb3f84761ed842feb20dd7c3703bd055194ae9833764a87f23f32a8cacf387b83fb1f98163eb2a11dfcc7bd2c8155ab48df9d540b03bf)
(k 7 12 0x696da992192a8431e818a81f5238c95407ccd3c3510bd60c7d40d8c22d574c8311c39ac91e0eec1f30680d0ffb5c1cc883a306968fa8032f52fd8be4bb17ed65ccf6542c4310c21b597acf883239cddad7ec197177fb20dd0cb51bdfb5aa8193702e336a060aa239546764fcc22e657ec39cf89a68e47caa8c9fcad4e703fe6b5fb9901f7bb218ba34219919371f509))))
(br 119
(br 179
(k 7 12 0x1442c0b0ad1a847785dc41a0b829c59e85a8a85d4a31e8a2a3145762a16a107117509447cc1f88ba86f483699060aa885ddbae192a02d9454a12f40b514cad9d87d87a5f12e84dc4fd7784a85ddc589fa1fd4a895510b5947)
(k 7 11 0x4770869bd7cc323858510ba38ec87370cb22bee22f9881d88c8fa6590d1621b4208f5658ac81f7321ae2132e70fb03ec8ec36f1768e2f063991c23239fd8b2be2c8f86862189470c2c5426774a2458ec5e8c23239fd899712468d7ce7a10590d28d18238bd185947a1c30b1f595))
(br 111
(br 179
(br 59
(k 7 11 0x4c9d8c71ff91024a2c7fc5e8d7ec9f127f81a6545da94669a64fc46537de2c7fe44fec64c8af8de364bc37a64a3223fece4c932de0f991c6f0f9af70c5fb0fd644dc5e8c6c855bc152f03e75fe1f88e62b9f227c8fc47fc5dc46445dd88e46177228e0fd644dc66842ecbca37e0befd43b26a8a3862f150b)
(k 7 12 0x69a64fc4519f893237988a8c8064dc5c174605ea325b420bdd47697fc647f6aa7785f768e2f74c4bbbc32649119373f1284576448af86e27f89e35f28f9551917b860c5323f2aa473fb34cef0dc5d0c1fd8bfe8f91fd8fcaa85b9137993f171))
(br 187
(br 59
(k 8 11 0x1fa8f89174a1665c379882e5a7eae61474c3f541944c411ea834a28628923463b5f67e6416de82f5591ceee942c9da5c84108a71c29973f5c35f10e73e21fa9cc427f28b1cf24119fac89b871d31160b90b8dd85105dbc857d4511facb8b21a8e379c40d1463f4c47bb02ee2a32d0de1a1ac85443b0a82fb2e286178e7bb1bcfd4b21fa8bedc7e4593790988d6510465fa670a9786f0f1358be8c3b719955)
(k 7 10 0x10c63bad6188fc418b58fc57ec37ad72c189bad5ac431ccc4567c6bccbb4c8d6714310cfc64424a3c7199d3076e28609e2e23f26251b2cd507899533b26983bd364cc876514318b5bfe932359771e0edac3b7199d31ac1dd7f81a99d971433f155))
(k 7 10 0x3b0652f389d90887372645e698c532e2389a6d639cb2d6631f2d232b4c86313b1f90e37e5fdd871bf11f23fe3eb321de9c58ef63996fc1f531efeec1f50d23723e4eefdac2fe2db4ed3b7199071b11c7bcef4c08dadbc77918ef3b9971433f1)))
(br 187
(k 7 12 0x71831e817763860c0fa87885e98471d87ea6ee21cc7d42c1447d7843bf6554551505fdc323954fcc6e3eae2de865082ba10ef5da38ca7ea59690c6618beca1b88fa9685e5103ed862f28909cc1da18342ae23580d7114dac21c31ace2c3af31ace2aa2a1460f1432103c4c3a33f501a3f26fb98f27320edc4721c3591f56f31)
(k 7 10 0x230b3c3a670dd886de0b30c71211c6bcc06a0f9c460b1f56098807d97b867feb5312fd816059682cc1f38e6470bbb00de131dc57eca30bd31f5951066f34e99760ed8e86de0ed0fbc5ae20b577062187d5442ce72c83dbf0f4d6108fd4b386de2ecb3060d71153155)))))))))
(br 177
(br 131
(br 159
(k 5 8 0xfe5465e11e04344c0d6b7221a244357f428d69220b945e5921a2a0203405b2910b)
(br 179
(k 7 12 0x12a0d054470da306591d907f6c93c9f8aa042cad0986e957ba10157937072f42e8a4fec6502c9f2795d1e4175e8fe948e7929fe0ff57b920fe0c16cb222a174ca7ebd09e392b20ba3c1f97eaf4feca654148fe81797e8ba1f6293fd793245265913701)
(k 7 11 0x5413e43ec1b2a038357f4ad13e41c54040ff43ec5d4b868080a4bcfe07fae9fe809681a05891970d650532e3fd2f0ff43fc9903ea1aba730a3232e02acaf2293fd0113c900f9cad081c16f64089f217ac0839682f52d51807fcac085847810d01b2b42261f80ff2281a3fa67d50f53242a3f97d064c0868a8950b9f0c981bd4cd6948179fe9cc2f06afeed85f023f2d0159)))
(br 185
(br 179
(k 6 10 0x14d289fa0f50fb97a52b35a2ea947902fd01c97d1e4090094b29fe83e21f319b92652907aaccc80a9882a0e5d9945a290179488c85e948fe80129910bff17fc04bf5740700d5ffe501297923)
(br 199
(k 6 9 0x99bd07fd380d65f327fa361909164090be8e644c56b98790a4cd17eb7becc9fe8992d2b532522f5901)
(k 8 11 0x4f8c049323cafc83aff80c849785de70ff7480ef262296c42f990792f4717ecf207a9e4fd779c4c5cd894b5a0ba5a3c97a38c8ba1499af34a1e4bc0eb7323a83aa443ee656c3f32ff8850ff5fb0bea7ef2bbce03763c85dbc8f2bf20ebfe29e540bcb41ff4ef2620a46cb15fb0c8bf72a1ca5a14b785b323ea0b4539a3f071bc0ff0696d3bc808990f8d80f53af3ac654144048c6f11c021a0f9aecbf9c0199791359)))
(br 122
(br 99
(br 159
(k 5 8 0x288f332da488579cbd735b1e47f23ba50322a739bc79379798515b913f947)
(k 8 15 0x1502e994b69fe951f5150ec7163b92f30763ebca09f378fa9c57f41f52884ff3c8faf28aadc88fa0ecc74aa630d7f43cb2b1868bd0bd292a9165153fd0cb2e132532f227306f7d993fdc90a4996497aba37af532529fe194ff58c02cff47de543e994ff48e23dec88189170b9e542ef3afe819472d97419a51e43caea94bc4a40bc1f092a27fb946d85c1e3e5743a979b9522b7ce2a2d86d83ae8b9b11e46694bcc648bd57362e652828ae8fa85853a5993fd63bb))
(k 6 8 0x2579c18b88c879150bbb08e33a606dc4488d80e840fca8a2655dbc8794707f988a898069feb183296a658c0c0ab287fb9e1fc8551c07c2dcc0b3fd63bb07))
(br 176
(br 179
(k 6 10 0xba1fd02417da1bc64650f703d40f5ed3caea7f8a827f8c8481c650b1947f4f2c62ecbd0f719026092f04c02090ad082d96442ecff40f53f0b1763eeb20b48c810b6595)
(k 8 11 0x32f18320ba1af2950c87a9f40c65e0b6579102130b9512a62325ab224464139519400bc80207f89caf38813107c40ff3f901048c9780c65af2ca5be70b4641c174fcd22320058c2fc83a4455e4010152f1f73c89ca85dd80fe56e440f98eba91034fe57f41f1fcb1afd808260beade2e868a8069f8fab1808622d8b5bc5d0da77905a0d02c5a1ee7e60918c050202407a8bf4b574fce9c8103ea025e6409f8de310deffe5fb09a73f919d3))
(br 104
(br 85
(k 6 10 0x365a0b40806122eee437b8b8992fb7286b881ee7399577724c80dc30b3fd02dcc7d404133861a020bc64269c1960ce707c2c6d641b13306ca064c8795b0bbb07)
(k 7 12 0x4097a0e2941ea020df3e02b60981c021a0059cd6133ee7f20163eb965c8de5107f8fa9cec34180bdd87f8e739c5c3fc7d6867dc04a10c4026480686447483fcc402334e0cb220b2f1bc651728808161fe272a1d3637239d32dab607d40426164669e544aac9ce19ed653b0812dcb07d42c53869940b0ff1314e131b01ee7e632c88c80c240b264479e0cafab202d6eecbc03bd07d9))
(br 212
(br 68
(k 7 12 0x34cb216436643d46f1bd65320ff4bc0e833742cc0ccbbc363c09a2a65d22e522174c0159034b332e97d38d020ff664246f0493207facba4344c7cc1fe9cc2c6f97838735d1cd660eec2844c123ea38a869c2caecbd7a00d9576c60e0e6e7170f129cbb7363012d)
(br 77
(k 7 11 0x13ce0b7480d0b3242431f683cc8160c84e98748c8a740868267dcfe41657ee040ffa79529c0e765d96459690f2b37a5d87fba454c4378b8b2e93c9bd44378ba64bb0b950e9170f11d2faa2760482ede05e64b2bb0b6329c171f54181cbb0ff01799326ed3fcbb91091657616245f42ed56f1501)
(br 59
(br 117
(k 7 10 0x169fe9654ca32ddd8262d28d0263990952fa30b6092f1f728de6ed94204366440ac96de8b21785eb3761fe5c837e4878c8986379421aa30f12ec3fe542f6a8a3864caec5c542caec5ae60b43c4168be18b2bbd53fd6301)
(k 7 11 0x1be9d6576170ca5a254f2cab216f49182f3135404652d0122559564b65f77ce019817100968bd5d8b8490217288bd1764a788b2e739d76ac34130b47317016fd30041fe808025a0e08ae2072d0fa2e2996809763e8b946d92d092f0242f130381f9a71785159c3010ca3e661949f5fec7133a8c0a98d3895bd8131817153958c053c417e83e6ca467dab0d99))
(k 7 10 0x2d0b188630269922061273a645e048b45c0bc1010659103142960b1b34c17023a434093882e6f28a9907765e2a4c9325ea1284a2160a5cf2a14b9d7f4653b1765e2a2e022639cb407f98976125e289d22d1704c622885c066434d305cb40d996fa7))))
(k 8 11 0x4ade8fa14dbca4041ce0d640105c3fc0ff0b5d00696edd24094e0a97e40bf387eba1e202de0a48c1f10fac90218d7ec0400b7d3ae86e9899650b90102402ed6599971cd6c1fc9e47c3e25eb9ac80f5591e43f901bb09929032c8fb8b21fdd8c81fc94acaef4e943fd1cd643fd1bc6fcd59830ed5919738017337e983f0ff0ff47e1cc7d544042d7400868f2160c82eeda74a2b564de05a3129590dbd5f1c3)))))))
(br 182
(br 176
(br 187
(k 7 14 0xfd5db6e7694421e0c47a6debebaa0fb34c2e76884fcb5743a83ecfa7ea12aea2e9fd8bf7541ea1d562defa0fbd3bd05a860f50fe50e7eaca1db6f2a1db2b6e5ab20868c4085a1813c45d7fcb2421203dc42bfe8b69bb)
(k 7 11 0xba21a1370f9a4765dabe41cb105e161d87f4d441f459765b5a05ac41c0b815fb00b62c2cfd5a6bb910167eabb195765b0e1685b76d21e0782c2d2103c1fcbdc2ba8b0bbb284bb0fe0140afd84cb42c0b5d8ed0b2d0f5904c1603eef71c3788ed1fdb7afaeaaec6f2d5d176ea0f559d395))
(br 122
(br 99
(k 7 12 0xc421096cfd403003173b210a68b0f93845c5b109789fa8f61d908e1c3259fab2a883b7b18f24293ea54ca69031a4fd4ff43fd108972da99f4fd401821173f5195d6f00f11721908320316f4c19016877242762d89fa5b536180b9096e7d744881be9fade803c48575b445ad9a4fd4528f894a653f901e322195d31cba19212bbb)
(k 7 12 0x5d858c525a61b0debd4316aec15858c4e27ea3201af742168cabd7b02b77420f6513f56500d765ebd3d0f664a2c17a9eafd2544fd42bbb630b0f003c165006bb65055a60b02c0c1e425e06de898160ca5ac6bd031b6ca1a4ff4df9e052fe7a32ef8b943925942c652d635e9fa856cf07d062d630c60f98369bb07))
(br 131
(k 7 12 0xad9402bd13002f6ad09d08bbe136c34ddbf85d2b6c9f802b2164dc14b48d87fdb5d632d070b40aae9f87eaa217654952bbb0a4bb590f982bbb0ac530a67c5b2ab2020567e632c907cc2d595da4b19082edd92ab2da0c75e29559971f03e62d03e72ab32e0303d445cfad924fd4191dab32a56ca07b569f99460191c73f5bd0b)
(br 185
(k 7 11 0x4602196489219590323eaa70d30236c2e2ecadfcf404b40fa8c8239102117191f501090ac4a918089d082494846361180864840035abf61921591a4432f72c12321186404fd5bc23066ec3b258b921ad248922b19590263e58b497e1a4b4f58d7a0c87c193f9013f507)
(br 104
(k 8 12 0x118fc2e592b4467fa1182ea511b18265ee91f304c4b08c5c26777a00784262c897761f32d07d7a812ec06b68421a8c218ce581719096301236032b32f4e3e0d80612d25394e1a00c5c26f44f87c82d6308e7d5b6e08ec413bd17016f0ca1692d65241a594fd4064605acabd3f50b56469bb19070c906ee52ada2d5906c4a8b5665c7c26c493f511dbcf801e0ed968952bbb65095b7085f4ec956dbd0b)
(br 86
(k 7 11 0x64bcd20b23256a3012d02e83ea425a322e2f40c029616806b42432d29757a5eac80f9c6ae96868031fab482d34c258c290c853a65e421f884064240cfd6f5bc102153f2907cd65765e0423f5290652ab32e3e0099f13f51904e5495036507f2d0acfd4ff4159fa8ba31854a484fc4a8ea3257760ca7fe3f52c8867c21bb51010b)
(br 77
(k 8 11 0x1fc80ca88581d24431f046ded3049076f3f55db482e2c8682e469f8961f511a8858ba1fa9189f2f102eba1e216574461abee08c352ea6de022c817a602e54b2da03864fd6f43102c7d43609024634e0c43ea1207d6542e041467c2f2208d442e1a158bb9113ea23eb2a3b0b0bc2574cec7d43f5236f010397c84b097d20c808b8b20f98a22fd21a1217a2e7eabb070841f35903e6a2d53f5354012fbb0b084b23488317013f56f75)
(br 68
(k 8 11 0x103b21207c8ce905c05757a2603f4626518495a56b687ea10948b8b405bc569684b2d12c344c030fa8762b1309a1036a30ae844c0bc7d6572c09cac088b91042062a2b16417a997b484ec0316817511fcbc590b5743c47d49f1682153171395010b0ca76248182901124b5642b34dd8380fa8045c0e2ec5c531f30b510163e6194fd5762f062c8258ac4c7cfa4345917a01173f56f14e05a840c50848c8f98012bbb2d75)
(k 7 12 0x74802de37813a31f303e6d58303834016f191503e67f2d07ebaa2d6f3d0091f35101f3513b6fd300274ea8bb192f090027eabb83064b4e90d0cabd3f55d8387ea0bca485bc5c2d5d817b7948a20f997ac908914a8183256cabd0b)))))))))
(br 122
(br 99
(br 202
(k 7 13 0xc6430574c45ae8372f3a5bb06f5b569b8db654cafee385d3e884b6ad16d5a6e0580b5b1f710cb632c61b66f914fd245f40b244fed6cdb05dbc8454fd40c2fecc8991707fa2ec6054c7325fa18e32de61b1c2f3242072e10848ae90ca8991faad81e29cc909b8bba5108375b10ccb4b685d991334a5be7264b1213fd3b)
(br 192
(br 92
(k 5 8 0x39cef39dbd144273bd85b97e8185164db8fabadae7990518b470f61f169e7bb)
(k 8 13 0x2c03a1099033f17102f0427c85c7fc1630c2ebf24f960d09de6f0773f327e226042f26ec71d842060e2ea5cef2c5bd7a7ea01dd86363cb8b17d2eb6cc87eabb265761e26d85c3ff9ee411d15bc42a380716058caf7ca00c2cca6f21515e87137a282f0a05dde8ba7ce3bd140bc4c6f28ea3761da3f919470c7ced237e38de0cb18df22067ea458791b458c7ced237e3807058a816c60602f8d8ae8b90b9cee647d44caf495e73118dec0fd533ced2c703f9193f569a389119036f67))
(k 7 12 0x1634a0b6157465c7136fa1b891997d5d1ae0f1bb045857d9905d7642cca3e517cf4ada37cb8458fb9c4df2218d7ec42f3a7fb4865ed1bc865495794703c8991f72f369a5e73b43e0b948de90b2e389fa18d942d3dde9bc840cfd40bf5740e5c3f94a8156f2103e8b10b1a4421951f52a213f96712ba6035d884bc0b98da4db0ff2d4719)))
(br 107
(br 204
(k 6 11 0xf6299828a15512f41e80ef5967cfd43d0522e515da67040a45cfd4de0cdda673c289fa81947bb146658e0c3b18edb7a1b45d760cb2b18328e5a6d98cbd31a885ee39fa85163039f0b)
(k 7 13 0xdd8347bb11c0c451142edb0a8ca578237b7f3cc71685bc7dfbd27cbb11cca2f060bad382532d05b69e72ec64cbbec67ea3480c47bb1f90b66d690194a2e96d1eecdb1fc6cb28bb6f04159a6ed326fcf13e16388f469d94f96de906238bad2019a594b58cfd4bcc076f3b2968c15f95f8f4c6318fc1b49fa82d69033fd))
(br 119
(k 7 10 0x363e03e84079e836e23e6eda076f38ac3ca9d81bc387dc41f50878860ff1c74c871bc5d8ab88ff680c5fcbeecde07f82d4486551c4b97af4177a6993f1715087f1798a64c11e8777e15510b5b03)
(k 8 13 0x161b982d2626983b7b0b34c86e234e0ce20b1c4c4555402db42db4f380adf85a3dd85ec2f3876470b4305b69e73683ea8fa72a638a5176ec31389faf3b48d806dc462ed2974c38aea96eda79c1f51f984318b2e39fa86f219710c2f0bc7e4426221b7815bb3bc342f021ed3b1f9a547d50c3185f64b5c51c640af1c0bbd94495bf471763f5c70181706855ba3ee28836fd1cf4015ed95bb47034f62fd6d440d8c2c11efd5a07fbd847371168e2b067ea00c95470bbba10f))))
(br 117
(br 197
(k 8 12 0x3f3011b036c6952d1ac3f304e570c1e3e61781b07b18012a85e637b078d9f981307dff9762a8d9fcaacb680701f64bb69879f98032203d64599795c7174522e8a5b401dec1eaf16303cfcc13004810aafc4c3e556401256041e20406db87f67e1f2bcfa60ea29012f518c2fd3bca4d507cc5c7dc016f75192a9fa9182fd9e4fe6325dd78b187d1180f5551bf34b464fcc698783215019107f760784fb40bc7deec844085b7ea10f1867fa03ef1eca813f13599547)
(br 187
(br 176
(k 7 10 0xbeba659d519442d3018ed07bdbacbe8167343ddf4650fcd22eab61f9a04848195bb12255254aba63f50fec0f542ae980c5548a1be91803234a8de422c868631f512a3eb02865e996637900495811ff0eafebd0f718c75cb0381763018d0f52d)
(k 8 12 0x3c8fcee45f1ed0b5d40de1f30f70fcee522432e07a1e1480c880e0f8808b401b92b3f5c707a09d90fd40de023ea9feea55150fd42132bd8972fd3c994070847d53fdd407551245ea3cbb4935e2124bed3fc3d8c0c304074c008bd4403bc98ac9d83f52fd10af463036c60e0de429265cb03e2761f9b180bd8a216b785b321322eef2880bc994378b8123e642ea05e42122ff87d3f51744fa1be909f9e5aa8753f3004fd463030f23))
(br 192
(br 176
(k 6 8 0x10810aeca80277a61562cfd42dd94ba2e0fd42f289fb28631445615bf540c0240323163c9161fd630240216ea3162b22060fd16a2245447f43c81f7f7ee01d19ce8b132f95bb)
(br 175
(k 6 9 0x1720205d01179921017c89ca9e4074c2fd1ed940c03faca06550847c67c37946dc7faa25484f2556d59)
(k 8 12 0x8b210518b5c92a4a86decaa5e2ec79518b1e4fc3fc7b2e5445e4a954510ddc9f80e7b25572022a97cf90b6ac8aa790bf6e436acca91800cfcb801913f50bb870724459b9011643caf1cbf0bb7b3057ea21e09d9186c1db0fca2c1bb0a7320bb54fd765e5d87f8378bb55d4791e4529fe5d8a6470c4fa887808a82fd01950ba2e174bf54400bc842922c8fe8d80f89181f714a7f9fa8feb28f209fe1f73f51fd65bb6303)))
(k 7 11 0x797c90b6caac8aa0ab7ba65901e5f27521952300e1b6cb0cbd00879f98d31fa87836068780c880d2ea86f41f53585d6d0f0195c708c236303e5405e5c04c6f21922a0217ba89101c32b45e010f2108c41b04022a027b40f618feb19fab28180e01c5c072f211861faaacb28b15902eef75230bba62e8842117a91cc965ac59c3013b))))
(br 112
(br 197
(br 176
(k 6 10 0x8a2870a27e96c75233f52c819852cafa8b20096401d302a0bcbc69d45de8632fa0850cb15969b680963d380419072d)
(br 170
(k 8 12 0x12ab34e07023a75fd00e462a021182301430245907f72a4603a60c6e20d4f8493e118b80cc812070462a025f2d60874ee221b4c0ab5a9c630ab8cc8486f9e9fa813320eaa264240d8484cfc44cbe92a2f28c12c6b216654aa474e18cfd4b299071ad2a2ac36b22363017b0d2124fd442693d0700e7eac90904215091321295a743054599513084738789fa8b25b0b4866429589e44259230137)
(k 7 10 0x264243d070dc042cca86c69aa86c243db89ac040b4dcfd41f9c53b885f155091ec176b012c80c849bf5509cf1541204d382e0ec6354630a8bba8b114c88299f9db8c9e4dc04fd48c03cc852020f8974523f52306c318d96826631f35997)))
(br 187
(br 176
(k 7 11 0xab5f523850b61fc9548e174c0082e130a5b0308c00dbad9fa9675418ac81c590c69c34018b83f2c3d30062ef63541f5cf1531090fe45ea72547f23ea3a9fa964ed1fd818094e1502a1248a547f202ce0fd4462ef2f024214297e8aabfe4686fa188953bc2fb2e2311f5063474e02e434669070082e65a9f74c63be342fb221092d)
(k 8 12 0x1c17e9b84806b21d40e5c430f73e2d0b849184632cc5641690c1709230bf65c84bc10b4c8c3d8f88313b5502d313b73baac82d47d67c47c41c47d4fcc0fee7c47d48dd42315aa9fa822f9dd6bcc59738ea7ea3ea2c83ea27fdb9fa87ea42aa1206c62b20c5acf617e9f47d45ff76b19fa83b488634c06aa120485f9c5181c63648faa21206025f71cfd6f4e74b87f61fac89183f53e8b8b3aa02e3ea1e25aea0363e246d5164b47527ef417217d7b0295b3f505a42b2108533f52fd233701))
(k 8 12 0xe702ba62174d1c4700c4731a70068e277a1a08ef4c74703ea1a0faea8171f505e9cc41daa88e219571cb0077a471343076031701b8bccb69787ea030fd79c3b01e98711f88fc86c0607996908c50943227ea077a07b5ff069de983fbd3034709075e701cd6462a4c8067ea970dc8e7c11e148c239f2fd0762e638955f1231db5846e7372913f323b4ead3ce477d035ce07c4729bbcac9181ade52a4611dad74374c35cf8d63717996d01)))
(br 107
(br 187
(br 179
(k 6 10 0x194655e97988317264b484bd329322d218d17a63091957a2aaa004ecbdb500412c6f60058c3c211657a920a805e4dc768feed41fd9183d4425a176c6bfe8f90a2bb0bb1f68bdb53fb0947)
(k 7 13 0x2db4a5c0b808b42d972111a9f090345276becc85e470f604691b2d265621f98d8477d51010048e62b20ba6476be8c6527e1db6ad3be0fa84873b491f046905d1ccac623de968c62f31f885720ea171f630a8fa3a97e9fc85fa6e4607c7f2461e48cdca423afe8dc56328d25d4b8bb196809fa84ff3f5155754a0041b80949fae3802008482e0bafaa0463692d47bb))
(k 7 10 0x7b11cfc0fcbd7a26b23e8d2db322f4c40605daacabd1aa329fb4f39fa801b48786569e7bbdf27c4b0077a2f7ebb05cbbe77b0ec06261b4345ed3876149798d7a3f236908bcc848692e4f26e1fac8d377ce07c7937e7328519f6a8fd641bcf8bf45206460fd407de1e01f9596d0d03b2f91bb69f92e231a4b13b0527921376d179901))
(br 176
(k 7 11 0x85ef023b7d3e71d2137a59d517ba65905d5eb8e997bd29fe07fdfa6596739c0314ebba62f6a1ea5e97b0a146157ba613c6f40c5b97ad565f403d74f9cb2538b3020b32a031a0627e17a70b2620381b50fc2ec6778fc2e090782f4e34cbe0765740931e9c022a83f385694aa1c710f581bd2d)
(k 7 12 0x4851b7011447931a73b004a56903eab90105a0976bab4a197a5d2f5d54a2e8534ad3a60c5160b6aeddd5679c708faa9c358d67e2aa3a5d48f9348fcd547d469de8ebd34e121f43e2f61f665deea020dc040659027a46c17e80af42aedc7c42788f88bf55400a9e642fd5bd5bae98f2b703f6eeab3ce4603e6992fd0303d45107f87d7c41f3755997))))))))))
(br 164
(br 137
(k 0 0 0x0)
(br 162
(br 179
(br 185
(br 107
(k 7 12 0x456d948ef450c732bd172f67cfddbe1958c04d6aca8812148089fac73283fd69fb8017f04c794c7fc889fa5b0b77b8e16ef5944cc794979892328154959df07c52025db1cca3b4f2495f707c92eab2479484d385bdee39946f007bc6fad2921)
(br 97
(k 6 10 0x4a7e80209291645214a7e82d0494966ed24590244b0129231177624b251627e87ca749b759086090510c7f01a729ad0d74fd006fde44f24902d17a7028fe8c80adf842035a830f)
(k 7 11 0x22c090f404a41304a4801993f1004e2052260183004b4853293252125e8d75bba97a7f4f329ad17015a31302817edb9184805edca48c05bc7c0ab882fb0aa8de40529310844610968914f32b6dcadd729014e23fa02428ca2d8f9db9ae9fa6b8d7a74f130edca4240ab883fa0a0849fa5b1fd010fb087460513f4425bad8085bc29182fdb75b2dd3f4c321096f19)))
(br 95
(br 117
(k 7 11 0xdbc3568962e56f78e510bfcf8179f6f117762b5fdde52590ff065fa88f993e173f83129c36f3f707f292c93f1776085fc528bef0190fbd59fe0c7cc04386cac91f31243fa24b9ac87f6194e7ecaf1b75fc5a8800c8e486516591defe9f0b8638652de3ea1b6525fc5f7964478e6a6a23e64f85c591493e17b7536f23)
(k 7 13 0x313895a2e6f2b408c7cd7a0f994848535a2e0ab7c3248d1425bc7c71188bdad0a41f76de93e711f30917146158307e4ed31091463ea39b388c05bc6407cd865212830522e118023229ef0071dbcfc4ad01ead692b5762b06166b50c388c83cbd36d66b43fc0528b2f51f2307c64378a53fc2c8a47cbd5242684090a4040a5feed7a6f2f3021bdc71db7aca76883b749597307))
(br 125
(k 5 8 0x25c4de2b5324092cb225b2c683ba9765947)
(br 215
(k 7 12 0xd937d38487f63f103ec1e07d9e8c8082f965154538e0a4540a57f5bc153f1013fb0730f9afe8088e1223b782a1f88087d8cb8807ecd18de0f0106fc9148a3162a7a160592c15a70be48b7109014d6a78829ad2f9a730c7797c83ec54f404c120e3fcad150087d0976008aa2a3fa2156fb40b6ec1500f787948d92f4547f5daca2f484aa290137b1f60b4292f50fd9c707)
(br 235
(k 7 10 0xa10c309378f85216261bc1231191246f2f90fd0d38a11f35e80fa1290de8e049bd541f632e20c5bd7a03ef59425aa8161e520e0c824168fd09421e002094f117a8cb882dbd14664ed0f82aab76079481f60f650763)
(k 7 11 0xeaa5081d2423db8f80bc307c1607551f43ca44907d91c0723918c80cb882cdb17a8323fa3cf683aa8321f602edbed070f6500b2f901002de0fe8589805edc7f4c47230cb8c58ad01048515dd6d082c2932839768e648ed19650fb0bba1ad0581c3c03ec7c0919711762a5d9321965831beca1f60e0597665070f7ff63))))))
(br 181
(br 131
(k 7 9 0x132964f8a7bc1c00dd801ef4c9480e00d0b6d32b22843fd46286fc2c1701ea6e52037b5a519641eb8a847d3f808f9c1812f7bf887d9004a3073f91c402a39101c026e520584437075900b911b80869cb711f32d)
(br 185
(k 8 11 0x311e84603d4943eebf60f80ffccd39ac6f1680f599293d5fb9101013321cd7e47a3149025c3afc8267c410de837878a66be4a406441c389e8123d04399cb71810cb437104424b7e5988236b9f66442aca484d3859230ac133227c6f46dab6dd0ab2920eaa08e141fc81f0fe8cb222e3d21011f305a5fa12ebde8072fd0fea441be440448809e8020e7f20049e64203a4803ae9e20f8990107b72919)
(k 7 11 0xf98b9bc04bd410e9cfcc0191190bd47f217ac88de8e17a8043296de8df3d00b787d8383791808973380afd8091de46023e638bbd6e5216e4602de3227d4a407cdac86121eafc461702073bcde2887cc4bef37918097a8282f50b17a86126f14f22219de1f884b282b8932290fa5609bd2647ade0264444ec8f4ae1c5194723325905d323d6f830755)))
(br 185
(br 180
(k 7 12 0x3f9d383f98bd39ac047d92193240132424647cc48809541f337e480f9a8f78494b9911dbc6614004965fe02403226d03edf795a5f70025aadd700f5afa3583207492da5cc801173e8098384833c5e5b6dc054dbca44c9445b114b0b5161688eb80f8fe8c8da568f9b6510779b759)
(k 7 12 0x3e6ca078656405a251101bd2662c00d69bc6deb8015b2453cc039695a03aeffde48853170067ede64a42b6ddae2b6dd25545135c112900e936f5a9901d92110f79596d1bc0781d7fc0f7915a168242d0490dfd7fcf24232002ea5b91084662eec03d41d541e195947))
(br 187
(k 8 11 0xde5a194920f98f8968780b6a35c7cc250787e60a6dc1c1882daf684a3eb32e164831f303e202de2889f3ec18f988601ef9f51f07cc51cc8f88a39908aa301ef910f08616093783c3496824778de3e232bed58de3ef78aa1b882a37a660c1d548c16b062ebea9705a431fb10218047b363f022d43f0b2fde4883c910fe6041c09b5155da1fe0c7c168781cedb55ff6303c16cb83ad5e405e0c715196dac5dd8aa5d8f96a2d2f10169f9d8a15ae1fd1f815947)
(k 7 10 0x1545688878aa8e1de5137898fae2aa0d6f3222dc14ef09bc8f8ef1ad44de2609b1f3f1ef7155238b324b24701e556503d643780ad45137aac5b9958ca2a8098116246020a3e10796711897ca06d46507caa0b497da22b20e003921da0222b35a00838b3060fe404e21b67f1159072d0f69)))))
(br 127
(br 107
(br 111
(k 8 11 0x6cc08fa835764d67f272c7bf5501ffc55e47d5acc61b22e6332a38cf68d9bf02e193906c96ae9cb4ba8692fce5d5ac259153dc0abc8463196c68081fd1b054e6fc94318540439bf471f0454785f66043ca2d08c61bdced7aa4bed18ce7d517ead6960ff90225ccdfa85b79265cf0e2a738b6f3233e21aaa1394f10e4750b96de4957fefc791e47c569c9493fa07e39e2ff09ee3ea2ed6f22a0d69fe521491c46f32227c8fe511be23ea2ed61191a172d63190137)
(br 99
(br 131
(k 7 9 0x122174b2e77201457723596c052991c70c6791f502a631f5ed0d6560531afdb48778b57f4f40515a7c80ad6114a6db0fb568dee5ac632489e47915518510fb778fe5a7a6fc8521fad87de44320abca7c81f65c9cc3229ad11effa398a54ca315852731ff7f2d6337)
(br 66
(k 7 10 0xf23ea2ad219ed0f4250f10658c4b8c8f414260fccf41f99eb18bf20feb587e67a0a377208e0fb3d5fd13e47a0a07e6ba1b19630725223151f05407ded9e8de21452e77fad750f24f7150f29f3222d8c8b216bbd5a527a5e2059732f12d0a5cf5a03d59a5be76f0f10479e1f0c8a428b7e87e5facf5b9937)
(k 7 12 0xd3da02914391508e2a3fa2d1f1cc0fccf57f43496b18e613c57464ac94170325ac631a84575a8e1eab416e4151aa0fa87fe3dd6b4731ccb23ee290b6b2791492853ce2d8c97886d378b873148ffd68191ff2d0f10b7720c95cc9b8051bb480fb5fd02a28193700fba71ff37b97e4194f903edaee4ac34f689f21f85dac290fb1f02e462937154b)))
(br 114
(k 8 14 0x3188187371da76e688dd93197a8cb1d1207b34dd147686f12c6d23f84a19079fa844f94b2b07b8e3671d14079f98e2cb9a5958b5448f6e4439eaabb5a57e43995a24471581e5ea326c90e7b8e0841ea2b7f303253078735929d7eca96570e6e0f6e41fc9eaa85d5ff285023d75439bb48ff81e27f0d21f28917072526db981e9ff51fe5ea323907da5d41eafe98c1c9a54f655634913183fb206626d51cd91ea243c448320f2115bf98e41757fdcc3d756937a3)
(k 7 12 0x2f4529600bdad6631135a1bf38176318d6b82811907a281e5cad44bed6902e0fb4b0795afc83f903c3f4b2b6b12ed4508fdfc34dfa58bfad81371ff2847e02e3f1f768c8556350c4e08173f0e776597385d2a8fa8cea814df83ecde85fc7314869bf0fb03ecb147358ba58a88f3f1bf545aafc87fdb5890816b371317a383))))
(br 131
(k 8 14 0x1864f13e81e27d53479b40071c7f40f107fca67a6db9172241b94df8528910e6f7f420cb1c6d1b634fcb900a538f7e16398a473c30a51434b38e772291705415a1056443cc0fb148967f0bb9d282375148789923fc5ae452da0a43c45903fca5b4dc06b40fc3ccda0e62f1693d630deb41b8b8fe11964bc42eea1b6bfb8e519b9487880968a201e60215df978d68ad0f33f0a63c40a8c3c4b4470fdcdce63948b829738a214b9c5e94041552b068473d28287d8518040b8e37296d83)
(br 119
(br 171
(k 8 13 0x4a51c58312528c3f810f417860c47fc7a96ca1aa1596ba8a5654a28c55cf246c85437d1dabac597c86b31102d7066c9f986b830d62a62119f4e6a27f2aa0e67ee2315146ca73119686b150d62a02618fe4c1151d4436b470608cfb4619c5405bc7c0ae84b46a8ff9ac0b8acd6962a39c7fc2a0bc42e2ad703061bc2317398b5176aba83f0845daca60c1bf947ce5794096d18f21f728f428dd46b2979150137)
(k 7 11 0x7311aa80fe51c5556246481ad446b6f0b73b9012b0141fd1bcfe43d3f300b536f05010020a02dac4802b6ac9cc7c6c28f5481a12d08e25aa8a81423bcd183a42ed62aab03061e8479201e2a63d6f91099a335c88dfca169eafd8463616db45b23790137))
(br 125
(br 111
(k 7 11 0x5191e4785ff1a39d396847a72053ee2653dd7f4ed62e966982e6f2302e6f231c8d22c9948b5fb391fce717378c8faba8720c8ff8392ff0c4690c8fa8bbc8377e4a3488b1f50f9c9da328e07d172dbcdd85bdb3f82379bf5914e62bfe714e15316f37d5)
(k 7 12 0x44afeb402e32ce0508e3382a7033821b864478953153f05915190d86e7296620f47d419c1538348fab3ea837394b11c6e07f8bf62fd8fab4eac081c864df568cb4170c13930464c1156b3f0191f56705d471935817191f515d508e6baf36080f9fe09c86aa3ebcc543fc119a303e2a691bc733f190583))
(br 95
(br 185
(k 6 10 0x368a86d15310ff0a3358aaa9cecb1ad5a2a36158cc1836191bc6dadb91aa536f036bf94dccbc4eb5a3ea1aa0f16f532301)
(k 8 11 0x2fd5a0db78691b0bd4660c6d5f8da3ee83059148fb97887f299714c53171642ffbf44ea8f5d6b40fb6a85c0788bb55fc0cb7b80f1195d05c1e2d52b5b46d4dbc04054f57e011f70d37e11c56240463ee322a1606efc07f8c853971b165a47dc0df58e714978a5c5e2406b474a7b80fb15890d2568a8ddf8a23f3f80c18320c8a8360c8a8585881f7ce9fe6a85c6c07da2a8c659c1914632ce2353016f1f))
(k 8 13 0x1a4040d85829c6b0cb4de1bd14751fcb4d680afe81605fb1f7692d0591f769ad3780b189901e2a6de07f8ac2e51c47aaea9912ca61e35a0206d0ff2fb65d08757901e262334629a8c910c87f83256025a03c4b40f16f1322ea20b93dc0f1bf4b0a5176506f17239909f263170f10116c31171ce633ee1ff08d5a6cf3df8005d6148dbf542403c45daa0a8a61f517eca5721ea2c4eb72d35a0207a902d20e70f131afda98e77517ec95a40401a32d3d37))))))
(br 122
(br 99
(br 197
(br 95
(k 7 10 0x2e1fe3684bef1c5ca2e062a0bab46981f782dc853ec5dbd4c0b05dec4f960832e7ab430de5e203e65d1f719970de37a7f8c81a9962e705d7e6327c9b6e21fe5697ec10b43dfbb91ced20b946e5c210dc23203890bfa2ee2bf11419536f67)
(br 185
(k 7 11 0x6fad1be6403b4f3986070a2964f972d38f26d03fce5ac15064843905c4c6fa701f2b89ca07032c6e5a7032424c97e173901f2b8c7b8fe89937d3803ad379e8a60e639b6bf13e22a0f5173901b894899531ce7ad20ba2edba70ff2d)
(br 75
(k 7 12 0xe7a53e996441ce40600e328e13dd220e37832651949fe91aff17713909fe32063fa17e1fd8bd49fe17ac88bb884f7bf1976c79194bd45c7f213defc9f6092e85b617a8bc8839c85d4ff0faffe2ea7f8cb4c0ca4ab0e4d22e2105d82913fb0358bb79c89829ad699de6f190367)
(k 8 13 0x3e69fe108c9a42613e49eea60e0c8fa5baf13483d339c899cec10f54dc20e418174c94b9eb4de0f4e44c29949bc0be10707ad22f52c58e650fe8de5a4f88bd4a4e437d381c73b919713f301f3c78f90bd417acb8cd789bc1bdcc6c6f39131141ff144f49f2a60e1325eb8e638d98e3783e62f2e3203e72e995307ccce8a0ff3971915fd132d21ce3607f47e68e3372e202e532d690701cc91945d4ff64dc89fe527a1f46c7d653ff8ba38a283fca7434ff190363))))
(br 202
(br 179
(k 8 13 0x3b42c258383eee27f61922c7683a843ced00b5b2f3108e4fec7dc10f68cbff8170b1c51205f68fb816dfffb594109f4b7bf7ed4ff19631bc0e05db63ee9f0b0ed1f703fa5b977b53fc5dfd4ed3f119050841ea1f6f41f307cdc4de428a3787cd6cad4304ba16f736dc43fc5f8587a388b92cfc4140b00fda2f90ba423e9743d4b75b3fb6f70be4f419084fa779bcb7175b3fb71159107a3fe07d081e9107175ae6b817435d210bf6bab75b1937)
(k 7 11 0xe42789327f2bfa0516c9930ca62edb0f59107cc971c42e8bb6cde7a42bfa1be5cca0b738e00e192101c074cc8ade380c6bd47f418d7abcd28d60ff9104f85f35e5222a0e721e80ee20f0dedb535f901ce20f9fd03d49f5b996d37))
(br 187
(k 7 11 0x5b473487318fb41c9776d293c45b07f8ae443c716aa945b0709fa652e95969b807cc85971c5b471cc3cdd9bd1e5ee43eae8f2bd4fd03e6ef4507cc3fc84197b43e6bd4ff7f503fac60505b63ed650fec2dd3c4847f45ebe8fab765ed4ff0427a27e885c6444fd37bf7016d95fffb58c0a173da7a5c8142ae322373f103)
(br 182
(k 7 11 0xcad237a2516c900b15c944a2e444c1fc8ac0f55e87ce471c6d03b48795a03878de5a6e22c0a630f6985e87cc871ca18b016a6670507e2bac902e2c56440cbd0f999404c6f7a1f30f5531bc5d1f30079fdc701dead8ca05de9bd0c0f52e9947f201d7e4cb62d204a7f27fabb1a40f215d07cc4a0f652bb9)
(k 7 12 0x8e7380e1ed202e4427e441ef405c88f9e38b103d7b03b185d5897982f3b4837a8bbd751c359c44b909e8f9e3dc93203c0ed3ce39c6bc7911e5b47939e441c7f473b1e446f162f7ceda132daf2bd7383dc9b88b01d3fc07631bcc8630b0cb7a0e1ed301c7e205c59bc6383de9420b1f39103)))))
(br 107
(br 148
(k 7 10 0xa5f46da7f059554288a8f9c84fdfc393ebb8e508175d9f0526e228c89f1769174248f928499f29c77f01fb8be5b4915c4b40bcc1f179a2f3b48a23d0cb7e329e8f8513d2b4c4dce402d94937e310a2ca4939972b6329247cf71c56e781b8ff9ecf83719451943d191503df)
(br 85
(k 7 14 0x32b98bb19065940c0f738ffa7a3dee86f731f569019451711c24819a47c4cb288a8e32290a4515d8c90c7f858a2972d2e273a65ecbcc0fb49fe8321a572297f3d73830ca1bb90c8328af68a6151f030b0ca19470ca56e60ad1cdc1b5d9940c1b87f9cbb212edce5d3297982e3b5979c5d1f3fd1945d378b8a67fbb73692d)
(k 7 11 0xe7450a2fe7a56b9cb4160ca5bb6514b27cdb4b00de4db36e7cfa6da5949bfc207c579ce72fc2c15bcb9cb51c0abcb8405e7173c2e7830d9bb7f3cb9cb5a7044b12ca49927c2dbe4ca59f88e612da6ec3d08a537699830153d07fdb37e3e16fe1e9c4a1065621f3ddf6fcf)))
(br 95
(k 8 14 0x1b5960a5966e69150d3ce6502dcd066f10dc4fc5540b00b29c70ff348d81f314c186db92fc5e9fb96c527b8e161e5cb542397d856447b2183fd061bcfb97b3e348621fe5ca1b8d28c8d30938e10f75a4fc4125b41fd4737348aaa802e7eef60a9e8fb858974fa25ec5dcfba7ce714c4d687b6f727db8a18c81fe0b1b1f17a626f15a2ae2379c4fc4418797a07f94d6d08431f724887a63e0560c19dedc43fc22f3fbd7a863202acb820b87f9da1f634f88b4704b61b7b9487f8513f71fbf0b03)
(br 119
(k 7 13 0x60b4187202e440c12d54ac1acc454562d0ac2ce40782ca01839510b14272032dbd284e241828ecc38a22aaa1fca2ce4f402c55540b39d529c2a059c8f80d1c007866203c2a8aa2e20974a259b9c84b3703a10ff)
(br 131
(k 7 10 0xc6f62fc0af681b1801ae5cd8d7a7aa21618c2a7a18e290ffbfad019d9006ffa6e1fef61a4f5220f51cdc239e8ac1d082a0aa382ad200ccb69632d0a28ec725e94da508632fb19030ff71)
(k 8 12 0x39b78c9b80d9f9afe8ac2c553101ec18ae081f1bb90727e60cb184734c18aaa81ea39d5572d22d00fcc9f8aa86436866ee20cf0ab780fbfe792eb40ff1fc96c65a6e064b4156f0a6b40e845eb7c5a2882ac3a10ff373106f7a00c7fd8cc718ee40a82d4763191f1b4912b4f23e19473707c48de80fe9b83e9fe5f6156319034331c1f98f9124318c88c829ad73886326e698c61519030ff71a7))))))
(br 117
(br 197
(br 95
(br 112
(k 5 9 0xf4641fb8b94c0c0182e3f6d3f700d4c6d8c3e8cde812b90751909ee3fab703532301)
(br 222
(k 8 11 0x17e1fe0fc2f2e038e05c7ec61f87f95aef1f95a6d17010306c1ed183fc8632318521f31f87f818064b8c8dad50f998e03170ff1fc630325c650ca603720bf1edec081f1c0ff1b11c149e976872e3203e63fc30a45c4b0fedf87f83e6bb2b47e568b948b229328fe83e6bb05c7e52148fed788533f0f985f67fdbb4ff63033f70038e07cd94655bac817633bc2e02520605c531f3630bf4521f3011923)
(k 7 10 0x5bbb3698e1947f40c3d46383e6061ea2d97ae6db7203fa06920b8fe5ca40f88f99b40bbbc7e011907f02177781949180c80f3d2401b91cc5bc70b614a7e86fd279948fee7819fb80b8f88091cf8236397a8e63612cfdc59328ef4b292322cb26507ee9eee5291fd03bf)))
(br 107
(k 7 11 0x63285246731a2f67c23d90e636c6f61ca38008f46634191c9fc83d1906cbf393f9d908e00918c80c23391503fa8e299187a0a80b986c3283d51c1b7b03634f10a31ed53642a7e2d17f45fa39ef640315c102f5bfc70a45a737a35afc9f22c832391f9853224a0ca3afe83239150111c1f85c548c731b0a4ea5da3817837b03631f7)
(k 7 12 0x4548d1ec058c30c6404118deda0bb9809d48ebfa17ed1c2bc40dd419470163b93d00900b98d851cfc8c1a10526509bf9f7234de03220b68c127d2380109233f91764783204dfaa1ccfdc47235113dc523791808a9c80fe3586014ff150313)))
(br 179
(br 95
(k 7 11 0x19432887b47d421239947f4379091c7d0f9b2dc88e65230fca229b788c6380974840f9a2c00cf97c91b2b983e6513788c00b7908590f98fa87f9768e3b43fab20067e2c6187ef7ea23e6cab61f8a6de05dbc7f27ca67e36c60b79bfcff78a6de02423076c7e1fc19b6174b6536d1ec3084ca18cfb8b83e6ef6d85e3456a4b6431edbf0ff29)
(k 7 12 0x1c14838247b02ddba30f03e0812459bd6d1c2950afc3ff64c308b5b510f0525f214879080feddad81ec3290c8324194e09860f0165186520a1bf1fd6804a43c3fc5dc583fa328e2a329b2322924829210b632ca47ed07b1fd7f507b5b1fdd900217295d8b6a20bd56d9465af100232009481fd5b654ffed0f0b6a24706f4ff192116d940f50056c47af18b032294ff493d63))
(br 131
(k 8 12 0x1cc733283fc7323e9dc8650a217470033e1f32940e2ecb72e65605b825ea1447fcf42d4728c05d943e77256021724346195455a1ea49bd0960e835e83f3640b7f5a1fe03fd7f40a0252078afc27e849f2e522a63e77a7a07b3f7a0e32bd8052f92f4521e8f9dc9866b2f49f1f33d91015bc7060a78e388c4f11f52f503fcd63068c1fe9e39223f689117a87e4624b9b285b24e3de91cf4230460b4618e97918d30c2e298f98fb8473eb67692e9e21fe13c4b465b92b0119)
(br 119
(k 6 10 0x45847811cc0439814046c2c8081f8962eca02e657725281fe329fcaa84f8fdad874a7d910025e97cc8856aa4901fa597c856aaca4707e7fe29bd3f97339)
(br 107
(k 6 10 0x657316c5a8e5e8a42902a53821fca381529bd39046cabd0311fd16ba8b6ca8e32aa0d8735d0109227d442e259f95b9b280297aa1f1ef45b1aab632174cae6872b47b9)
(k 7 13 0x289f9b04640c9f9afe812de8c958239f9afe851215e91d8e040f9851c3431913e421ccbff3a8c9f98fa86f02ea26f3f9210642d733f38d23afe8e611fb47f20b2e6867e632c602521c7190a23e64712d95ccac042f5698b65e83ff4e040ff1b18e1b5b06d464315b98081f52f508e3ebda2383ff4c860adbdc219fd87f5ac97ed0103e69f378082b24b9b2af4ed473d1905))))))
(br 112
(br 197
(br 99
(br 95
(k 7 10 0x27c2e4f85c54123bf942ead5313e1756d191401e98655aa77227f87334cf893fc6ce729e58ad3ea987cc034b8b8a62f3d519671a45ea14819aa0aa7f89f0f9a2825bdc1f34fb48121788a917bc3adb8dc5fa1f3531923)
(k 8 12 0x1687a5fd00d8c5c0bab5c47a152f903bc2e2afa726a87cc03cc551415cf298b91bab587a0366f717711ce360e0d85c0d8dec56afe80317633bc0199c46e22e0e3ca9feef19cfef54551cd539d4c31839cb4e2654dac1b4062fcae23fa04d4e5681f2803891affa753ad21290693d53f2884b4170a83c43f10a839cb4e078b58523c886536e0af783e65b8bd89238ee218e7fe14e6be8ad7501d4e5e256cc8a7e503b7532337))
(br 85
(k 7 12 0x146982d880b90cd30971551502405c25ff4146405c24140c001c7fe7855c45ccf4fa8a1828a1b24dc3d8b944643d8b9440c269c238dcb446c180673df0525d030917447191b819df1746e12076e0ffa5b123db11700619df05c25441c6a85c1c1eb4914140b8286d5f8fc541f7c34f2dc446e583968061ec0c64bfe705ae205d3091b)
(br 78
(k 7 12 0x7aaa2ae20bfa3fe7a15130f41ac5c55c41c368fd7e7b0dbde1b8b9e83ef80c9bd38191502e2b4ee20189a1805c47aa21afd44de9c5f80f6401df82e8a2ae2132fa2867dc6b1523391cc6c060fdf9cb723371302e8a7b0d6362fe9c86f5d905dacdc4c02edea4699d9bf071c5aa0d7a699738d87165d798ce7103177bb509)
(k 8 11 0x7e45daa43710173957982aaa05c540dc4d506c06f76a124f93e1700ce7c336a284828120a8511355848a2152148515ab83d50bc42eef00281848cd5be8b5048c80c175ad38d9ef638396a382a8ab8806266aa7c7117a71434e0b838731705df0037dc318fa6e7d500ba6999f10c263881514732d87898f3219d3fc0c5c2431cfc5c403130e22e24e3d383dc71c409d917072dbd))))
(br 187
(br 99
(k 7 10 0xfa8a4632d14cf611ba87321050eafa8f721193f4042ba1e34e3d4f107a5beaba87b320b65faba1e3222eadc5fa10842122b2d334b6520e6e27f82aa7388f64410db82e3e276bebd8c616f54217d15471aa177d07cc843feaa7ce507ea997e82df6eaa38289fa07f4bf452b60bb3e292fd213703)
(k 8 11 0x75ab988603aa8dc8c430285a0e618145a8f9bd85fa6e120605fa7d16e2ec62d07551ec3987d5ec240e0516fb6d5a42d5a401d3a1831750184ea85a81c5e14034301d6a108c7da0612fa0f41c7131c1f640905e8ed4006e21258838bb196a3831cf41df41bb88293702ee2074e866a81c238bda80ad5148634ff64b1df463be8e2634ff1703092d423da848711763d384717072dbd))
(br 182
(k 7 11 0x6ca4ba29c0b9683dcd8855715a806120246c2ec1d58282df3c5ec41da4169e95baa390b41d1c099c554065a80e065a80f4c2402e980aad049c7073d9f00d6a0531c1c5f7ef407896a7c2e1bae4368a4dc1701e39a2153b9b11f452673f821375391ad0c61b41e2a60b721fd81e9916c92264407f36ed247b1b90a40cb700f6f6229372301)
(k 7 11 0x370183683f390cb5038460612d200f54e7094701c8ec713205f1c059f91090a191a709a181de8e7692244cd50f47cd1a0f58dec3488d8dac8e1b74cd5039b45c7a0b72738d5e73ff31c1497e91c880f1e727e65b4dc7b1b80feb1c14fc74c17edb87f63e247230301))))
(br 107
(br 182
(br 148
(k 6 7 0x5d2c1904b9137130115a2e0a94615add516e17ad9fdf15a00afd2e7c3aedeb45feea5ea849c70c8a403b51709)
(br 184
(k 6 8 0x3fdf0491a5a03749bf09cf09432020b5243e2094ff7c16d890e4a168edb7cf494b65001add5055a3891c8b1b91fdb63f872b2d47)
(k 8 12 0x3a45cc674807840c9443617e137c4a418b88e976a0792cb4fd740b8482367c052f8412f04c7360476ebee4b292d0133d8067ce92e4045f854403c0784255d20d1c70cfa581912f0ef9be4b1b382630f0ad1cb4fd940077e139e16b7d94090f42e3fdf0652e8785d8cb5a41705c24079f87e3fe1a43c2ec65a8e0fc535a1a4b43c149b9a48c04ff4191a6b463090555ff6900f9b69c108e3db10ac5ff690f1fca634a38cb1968e11f501fc3720658cb4079682a96ad2901bb)))
(br 192
(br 99
(k 8 12 0x7892d3899637b1327f31bc8277a7687c2392dcf0a88b8a218d44329b8a57a2e120deea21e0bbdf0cf81f5c8df9c70dd84b7a0fae46fce2faa14f6c15450a42a2e46cf8290f06e522e420c1e10f05c1779379f033da0304252158a36e217937158ffef0548e0a8784f71511b3e15ef03c664dc9f3183e031fca66e2b1fe078dc0f1b878837b87f0b18a6e1050e11f5ed0f8792537152ff03f19f370a88d9f03d1a0a15ef08d172599cf3f)
(k 7 12 0x3d8ca7fced216bced21fb9c591f86e3b4fed79da73dd20dddbaac701de98805425b53fe76904a6d3fcfefdf04c9f897fcf9e63372642e1b2a22ec606071174c9f881737e7cf74806c7bd910073e1518d7a2e420176547196380b899b37f9e633713251cf74af44f85d44177b6303a709))
(br 202
(k 7 11 0x99678bb2f30845c813f6374c186e5303c0f65b18737a8a5e81e5ea1ba48ff81e03c8c6e3281b186f7ae9a32d03c3f9084dc1fcdfbd141f768ae681c9283d7f40363028391f018a97a809320840d8c1c8071a5b7a0422e07d207c6b171500d8c0a3bc2e4636c2f1e7221370109)
(br 82
(k 8 13 0x47b511c560c2b08f6ad9cb2d04ababb07e31fe36425ec6251ccbc85ab4ef8279c253fcf00c7e0d247bb2f32663fc0191df4fe0c5d81848df73b28213287c6ec3ab4f3a396b1ba47683da7fbe81848031ba7e8228f8bd8dd948e18db22169252dbd1cf6ebb00df402b851403238a8ac31819ce6e123fa27dc28a1b86f33462bb92640547f8595ce460a67f21049b879372b06effa711a5fc8d084dc245d53632d01)
(br 72
(k 6 9 0xf3ea803329f8d3cebd4cbe834e798f7eec4f98cbf40097ecc88f7627ede837e8f89d5a48fce348d2ea372380f9bd7b652d)
(br 212
(k 8 12 0xa8847ef0bc5451451178e7801450b68c169e801ef38545143ff7d1c7fc88a211eb6edaa2396d386274af42d013705a7a16808f9c8178f7a29ec00a9a88b467d6ea802a32edce8a00815a105405142d3d17a5a23f7d1c7fc88ad28beaec01d5a70c4bd748091fd16809b815118b4047ce4bfc5ed695a6fa88512280f7be809cf1cf5a0376007bcbdad0079f549911f9c73a3805fc7fbd2d6f3)
(k 7 10 0x3f0ca8ead20f9f543184806ec030060201848fe81f47b57d07f471f10fd94b43f1ec7b01d50471b8feae406ec9901e475d2cbf88f7a5e964ba651951cfcb400f7815dc809f8c6090975a4b9f80dd8965680ea8c66dc886e722d5b382633f2d2ff1f7)))))))
(k 7 13 0xa2caf4dc0f41f081e01e2f7bbf5a0064415809b8c60dc7fc194882e032fe43762c67d96e4ac04f4030640b8ffc0b48c686e25a17b237e0a232860a5f86c911901f3e91905370be417c87c5ce95ed682818480f99fd7a01805445c2446856fe00e19e9d201172d0fcc23806ed7b225e81202e937017b1012b4b13))))))))
(br 170
(br 192
(br 124
(br 102
(br 166
(k 6 8 0x3b46e3b41da46b1fd8f8a808aa098d2e3da04c3ec69559b0a6f21e54d7e40dcffde5f5ac0996e6e1b79252f11bda0d2aa5e8d9b0a6f28d2511)
(br 196
(k 6 10 0xa67e2897883f26b170dc018481e353e710fae21ac3e4372f10901c5e23f14a9bc978060197c87135f7878299f373b45f20f3b4dcbf40187d8061e371f0101e5e614fda6ea603c0eb2378d11)
(k 8 12 0x96e46c1589972154fcc7c6d640f039925fa01c7c0732585545412dc8b2c91f1b690552f790be5843e06d845c0484cbc0b6300e4ba40c001139f3f30f2c2bf2b2588a417b78bc929b801bc8da2c3b27c06c4b20086fdafe200c2f59b700c032fd0446b2f131dac21be7c0427ccfcc9444dca54c7c41df787f75515725da1bf5e4945c1f018f24a8b1bcf3936e324f664878f20bde46c94fe6c1115434aaaf88a82f0897889811b907f47c11551b597d)))
(br 99
(br 90
(k 6 10 0x1799f89d87d8b70fb7b14e2f0ddad8422120211708a99b8f62607c9e81f4762ea67f131f458909643e4ddadbc2ea98fe06305f42b1d81e2512507d89f2f6a67f130b)
(k 8 12 0x3f9bb798e23f25e51ef02a03da4630300e6f2137b753054178a8f88de9e6fe18cdf920786f2137b17d07c5f20f3b46f21375d170536b6f174454691a0f95d0d61f26f753511745d1ba9b19ce2ebf89f47d0dd74031bdba98a839f8178a87c828bf8a2b6c2f078876a21f2ba1145e1fa2283721b10bcd745df42f8dc07691bc7cc68a37878f3807d4541f6c170bc546b0f16f3d803098dedc1306e3b21075d51530fb))
(k 8 13 0x2f0f836d26f1bddec2e2860880c14c3ecbc05e3833efa05f3e3f6b07da9a89ec4c1754cfc516105e6151f85dfc5b9291a0d85494fd4cbc1c2c05e22a8dc3f5c40f16e8543b018df641cbfbc070ab62e2192fa3e031b040b59ed4cbc4c2f044790792553292f1f13e82997bc8aa14dade484076e6e01c443b5f47603550553cb5909b97ae8b80bdf4de9c3597898358d9767d29d397bd85baa96e6e030dcaab17d61719f09)))
(br 196
(br 154
(k 6 8 0xc08f39b9882212172be27f4f2026fce0510fb03010f0703caa07d44552f732397c6abca7c3f8d07d5440fb1e51c9f052f030b)
(br 184
(k 7 12 0x1a058173e01e7c6e0f0d010d61a63b604c6217c67c2cbc408ea816119f6f901f0dd30039f2f92a858020ff0fb7511a6a21b0051f218d9458cdf2f05ba89ce363e1a0234c473e468688b789f1103c150089838020f8d83580e988d4422de2fd9db720180351072f904c0eaa17c836114fb07c8d2f92adb86794c0372a21b1fd050441fe0196e1fd9f010f0b1542337313f)
(br 204
(k 7 11 0xb9f178a8800bea88bbbc239f42cfc1eb78015102817511f8985a184defb785c0bc15bc0045c148e23cc3f43ed444727cde0a7e1613e1677838087818018481e413345517cdb81858b80781e0503510b3f005030bef0fc7603155f403476fd3)
(k 7 11 0xe3a607d8197f788fd3c81b4d44779bd0c1e48fde23b79183c0c23868051f00feb78db86a3b7e9a284f878683e05f6a181b8091c8c070f03e0a1e43e021e1e4bcb76f1470b0300f0bc0d442c2abeb788e0880a3e0c5de068f361f5e43e07f91c3cc47036de3ebe2d60bf40408d7dc3c467c340be5ade42f97680bcd4fd1727f2ed5f106fb93f90160db91fdb7476f1d33f))))
(br 166
(br 180
(k 6 8 0x4c3400dc9623ede8a0aa1f9b0d2e43e556f3f11cd21bc4c7dec310d8442ab496e3e110d1e43e553f59)
(br 188
(k 6 10 0x7dc5dec7e03ec3cac45c4c36f60f226167fa61257ed2a4ac8826aa4a826aa2f512adfa4a925bc646fc9505c370f86c88fdc41b1626fd17130ec6d9ff9b98bc928df0705816010fbbb)
(k 7 12 0x1f898d23f9b8be049bb5dd826310c41ad6b21a40937bb04aa39fdb788bfc717f131ba170272a7f6de20d8df6c349fdbf98811d5068e27eb24a2ec63aa005ec3ec09839f88e8fd00f780f8a86c4713d30d203a04628fbaef04cfc9469590d0aa7969001915f1d898130906c456e80a7e261ba603424050b0f2360689dc8223169590ed489e44d7c0969bb2f9b)))
(br 184
(br 180
(k 7 10 0x160226e122985ea8111f100c3637b70d01bae04ee41ffc7c7f4f2063c9bdba8806ee40637b79f07c40ddc85f2064a9e4026f6e1ade06f27d413530d006a616ffef36e2a8dc3711022de0b1fd73f)
(br 100
(br 117
(k 7 11 0x5baa8981e5605ba4b589aa9d81575cf25e1f8fe8f8d81fd3c8f27e4a07f4043c1f5154bc1f8387e1e3fac604a559b490fe9d91fa4f310ca82f976813e51fd611363fa3e4dadc7e420a06084f51fa1ac0a3fa028427a7e63602f1c19f67be81110cfbf8051f0fc440ff034442f3fcd0d76e3f215313b9)
(k 7 11 0x7ea6089886ffa7088486e3a5540dc7f53cde69c3711384fc1c6ff06f96748a83808a986899be0067c1b62de7a0180abfe00a123e3601aaa82034ed161fcdcb58444ab58147c4f4c0a6221a260ff0f))
(k 7 12 0xdf315d8df07839f8dfb11f74dbc1f9283e899fe980140f7eec7f6f8260f8d8954cfc2c6f0fc946f01a7e27a60154c536f1789bfba3fb7eec7f2040e06c1f64038db181403bc8f2062aa67e17365e17805bdefed805d30020d97828580387c9baff62028bc2f7dbc6f1bf4c1e29a7c33c14c69f00e3fa18c6ee54edc0ddcbec687b0281b496b532f0b3f21)))
(br 154
(k 7 11 0x48292f0241f12389e9af81fe09110bc02116a21fe528a6a202f6179440ff7f0fe5e52621f637da41b82404b7cdc55e4295e4dcfe41bc682799b90bf86e1fb4a29be5e524a1447ed21b86e52021e0e0d91c071e44d7c3c9487f058b0f24f37f6f80a8f36318f23ccde493e0fe68f3be3c87edc1f9420fe898b8fb922059b478b51030b)
(br 202
(k 6 10 0x1be5e1780dc06e20fc98a7990bf9f800d3cdfc3081efcd88c0060e9e6fe18ef90a28461b80205db8620bdf03216f)
(k 8 12 0x8c008142c46861bec28fd3b084470fe5e0a7e1fc15ec2c46068fe0151e2c043c0c03516dc2107d81a1e00bdbe80b3f1bc16017b7f0388fe819da3e98064882f3f7ff7d0f28e1b3f90c22fdf15f2f2fb922a88e04d25e6443f9c4bcfc3fb7cbc84ec94d334c46f6026459fb76f837b707143551bbe8b908007941427a603fc9b01d37b076a24a2e4ec1bae4eedc1ba1ef8b93b7d21efb1)))))))
(br 157
(br 184
(br 127
(k 7 11 0xfe0ca706ea60e0f0d990395ca88582a055546e1f87d183f0f050050ab59fc0c181ba4aa87a72054f40f9a71f85eb7e1e02ab555395c8de04344c5c8392a099c81597adc83928728e10272260755175064adc85197adca54ac3c24aa83da395372d)
(br 199
(k 7 11 0x905b9806376f13226018dc24030b2f03c0dedf3ae1fd03230242d00c24bc036f211f0019f828580d511065228a0c7dc1a7e1e1fe0183c0fdf0135137d38875c13018371351037130786ccdbb085a0184839130785803051b83c3d07eba1b9541ea77e248e4031b91815230f0f9130dbd)
(br 208
(k 6 9 0x2f51fa5fb05e8689dc878108383ee4bd4610370dbd30a4803efb790aa80f514caf4bd30c58de5e96d390616b08aa376f21951bfc20cfcdc40e07e77a470d135539)
(br 100
(k 8 13 0x12a731c97a1f3f0be4b95d0f8fe806174fce1a795ed0e6392f137c8fba238deba7e1ea1bb74d307ef8de7e4235d8401c1e42a630d69ae1a17a61add76f90f91ac160f47eaf42f210851cfdbc4155240592caf681f0d34c1e05979bc8fd2387c35747f41ffc0c7c4a92f68611f987f4d547b10eb400aa67a1b954541e261a47e87c0689de9fa4eb82f6b7ac7330e687a130383cad23f41ff1a0a1aa630ef91c3d41bcf932013539f5f902859784fb1b3f4c130b6f21b7)
(k 8 11 0xf8ab561a2f0ad06d583e5eef400c25073e388bc034a8dcab7a154dd84366407f9cc5ef65ed68bd1785838161c97a9955132f41c340f47e8840303e547c1f747833f01a7b0bcb43e4ad05e6e5a52178228986ab4569b9694de83903d62c340ff5597f385687f9488e5fe0b416a641b58428e5e1ce1fed61743fd4c3f9470d3f01f8311868bc0482f5424806b923130d036b6f402a5e02856f4344c3d2e4140e160151f136b0851e0c83ad3fb781)))))
(br 179
(br 196
(k 7 12 0x9fa17ca380d990428e05f68237f303d51e04fc08c7c42fe610f686f214717b7024991fb888f066d8e28e2e2383d40b83809177121914a8068251c8c070492da883058161fe7e0a7f62f4341204815bf241fb79da2e0fb0de463e26425d711bc82507d8860a160945c2484bd1fa0fc1405d30fc3c3fc3ca453f4251f87a88c0fb214751)
(k 7 11 0x6110e480d1f177cd8df0a0b76c8fd1f10fc1a04ab41aa61b8f8cc94823170de4601ee8a1fd10842471737de8e12812ad2888e2e0482e42014847c41681ee260b8491a39fd8092104c07b8845c248ede2c06cc8fec2d81013320dc133fbd72d172905a0150f1ba991868985abd8260a462509c9bd))
(br 159
(k 7 11 0x1ebe03c441f80f0b048ba880a556f21730090460dfe640b80a0f3f0ff01f0609115d040a48987f8479e94395a820e8c3d17c8688c58788321b9026a77907f62f5e758ca8130d0f0f6261bed424e47c8cb10de3eba3b03d7c109c4a211869bec48103fc589186a0c3f9c83288f25f0fe8f21ea1a6f5db947)
(br 129
(k 4 6 0x5e8280b0509c097a47a7b9)
(br 124
(k 7 11 0x6d8de8bdb900e2201d76f4957c14c5c1c3b41cc95e8444d7434118305ef69d83811253909a51721f7b01a2206e48a40db702417071e43e1aba4a027921a1e4608cba0e052fe425d8308cbd00ea622ba1a098ba210bb92474e177b47921070937)
(br 119
(k 8 11 0x4fd24aeb981ad703d74dc49124340f1ca88120a722721b7b4a1c8dcef5e87918bd0e4aabae61025b7a2a9e574dc3717563067a20cdc3c03c2b555d730393d8b8fef6941fcde8ec8f72162388e3e17adc8126e46422f4fc0ac5ef5ec238ac151c9e54cbc3bbd510bc17a3f7b9c3f4086e4717bd2d08c14cfc11a9a888ae8be2fb1e4aa2a07a8f2a208a2b37de728e1a11cbc2308cbfbc0542e5ebaa2bd0925)
(k 6 8 0x2f73a3852462f8473fb01b4e227eba0e22e11a70de045f1b83de87a0adbd813717b02476a0fc9)))))))
(br 162
(br 184
(br 124
(k 8 12 0x11c67c110d9693e42b3536aa4f87c1906088789414909b90610b8852035a0dc8437119f4f37f0017f90a41d140728a98712f105e2be31a03e1e370f3dd107bb623760c262047f4dca4550780c950f92aaa36255544c491187ee1ea6688ca4dd4c340f1544c1194ab4016f0d62f2109379fb703ff5508a264a3b4c70d8f81b0fcc6a3ccd11a9aac2af88684a86e147c0444e1494830f0715f12137c96a5ad8db8268385559f7d)
(br 100
(k 7 11 0x44c40fe838444c178a499dba6fac5bc267a37f8952b0940fe8aaa9d8984a458851cdd1787f4140c2c14206009beb87c8550187cb394e0d05803a7430076e023fb5a116d6cb22c4d540db584c398df4e360a3e4a8de37a38147c1322c3fa0a1607a6014d725032dc956b35c940a02818f9628506f0d1bd7550095690db8131fd73723)
(br 148
(k 6 10 0x11118482c230598ea8130b0dc0a4dc444c3109dba980f04d5615f434058343e4116dc3e44ab7c80637297f01ad31c061b65246ad3713cc03d72a9ae14d69b89264c58d23711257f2d)
(k 8 11 0x1611ad01b051f0140c2405ea80b2f5281e37230d0104a1a9b154ad37a5108aa372331047459b235be56b751c070f210df237292377403044dc3e48cb406805df49154061f40a363fa637edeb5143f9893f6227d9edd130b0051b1f1be92aa028c40f4e0c239680702efa48261603e360a00c167f4c45116dc22886017f2f910cdca6b484c70280c055a96e065f20346cb16ba15f55408642a76e034a4b71fd737236f))))
(br 148
(br 179
(k 7 11 0x94a47dc901f60231048008ba7e65bc22edc52035a14825171f12d21002848f812bf92266dc0d5686ec9094fecb47c4a48c0b9281a1284a635a0a35f73f8b9b84a7f65a5206e02be1fc901b96948020921ad078122b4a4950dc84a191172d25c7d7)
(k 7 12 0x37fad414fae2e1fe6e31c0a68c4094afb8b9b8372931c6fd37171f100fae6935f1c24eb9bbf9296805aae482d08c3724dc2d129d89863b886fc91d89aa8466e862f96a0707b480e042035a1f8e008556f174f9921afa01f10d00e4918072d27c5a03d4447f07ad01213799))
(br 124
(k 7 11 0x6384f8f8c2adc668f89483ec1e13cc5c1a29250302f162f90847c00ca4343c22ebd43e420680d03818854ca4dc370df1c419c21a1e37c9192d60f01703150344c94089280bcfdb81b24dca47c400e6c940c793361a1e31ec554006bd614ddf48c64801ad41948ad1066e0f9f294f37f00fb6f90bea8a20d7ed221e5517b17da5)
(k 7 14 0x31ec51c840f88eaba600c6e421b837031f12d2918eaa219b86e8b0dc0105c90385236f0521fc2c1f60f211281845e692845e692b4e1401c58135501b5c5e04c07be681c5a292cd9160aa1fc5e45cd0325c702d5508b9a064b173663d890a386f8505edb2d2915401878c70dc880c966c1283e44aa3701c2be82533442015bc6f45026bf2055185038b4723ef))))
(br 177
(br 196
(br 179
(k 7 11 0x7c8c1faec7c2c008a98c0a5e871634a80cc87d8793f2540abfe3b4f25e4d9e4340287ab7e990a7923470851f3ce683d429649ae3e66bc919b89fd17a8f8711f07f79a0f58b7ff0d74f14fe8f9b9280b3f0b40d3f470fc3fc73149e4ef8b0bd47f64fb00e2a1ee7e02bd0f)
(br 159
(k 6 8 0x79027f8680b184ff0105b90f28e1e51c4ae2068165ea0a3e518b41f07f858f207ee20b720a87eef051f0d0f)
(k 8 11 0xe338bcca631a28540422008f2226e264dc1f87f06004011fd3f0d1300d3f11009687e4879038147c710e23e02004a407d8085e1783ec07342f0979379900a5ea03fc3ec8305b90041f04c3fce43101f61fee32a03fcc46697899c4cd077937e7bb0fccc90f01fe2f069f8c92d03fc4c634e458710f507f8bc0f50d3f015fb0dc3897ec4d923e7201c0711ed0ec71078220e768a41ee014fc05114f105e0d3f45b8809f9dc80a86898293f0704c0a9e201404bb13711f2f525)))
(br 148
(k 7 13 0x231bfc388083fcdc206569c291223704eb91c5c8108a5eabf3ce0e5a4a02a1f62507162026e03ec2ec9ad0687cc85a03d6f180bb89fd8168243dcfed1c255684a9e61d22d174ff094fec2531d7290dc0a1af5a0a0f1b808250509c903)
(br 180
(k 6 8 0x95f4c91291fbc2386a6437088068edf0a06efb325c87c6e476fb104bae228b4112537801089bcc8f894879b90bd40d0f1fe7)
(k 8 13 0x14814e692dd817889293cc07648130fb12978b919a523e1f60a879162925010020d0f111f19997003dc0f362c946f8558801c58f8ac40079b16a20245bc47c40e2f341fce6cd9792dd92ab900357d6c60ee74c245c4340e27f6272a9b2f25e74701f60f03ec370794a79809afd92879850fb1b83df664b92e409384522b220e0fe4057ec0fe4044c0f9fc84adf29072f54a891070021f647130cd29993779bba5))))
(br 182
(br 148
(k 7 12 0x719c61ee24ac80b5105dec01ad210e369119c693625680dad058160682eb5243d471b48b2e349b111a9db80d233541a7fe01a47922488c0dec024878e37816f7922e42591f100c9b07b80b7bb1154063723c91622e3782cfc85f41bc0c8c0340c8cffc37819f8008030143176f1bc167e4201bda2149595d)
(br 196
(br 204
(k 7 11 0x7d978a88496988ca5bc0b4182f0b4187d84fa482c1efe01e376cb6ec2d17a0c013181217859d80fb0780f0a885502e980b5597899a6030119ea204d4ea629a7d97a18b5bc5c0acbd540281c065f200cbd564401d18162d2b0f03d35d190c2cdfa60be40c17c8197a82f9031ba19182f513782601838ff85a6fa7154031ba788532f6f31493f)
(k 7 13 0x16b7805818781ba6233f05e510bbb2eda60dfa67efa0aba6036f05cb42a8165eba60345ea1e55033f230ed3f03334c7d75920eed247c3f0464917124fcb4249f8be42542a5ea495a9faa8492d0fd334ccd0fd1bae92b2049ae03e573405cdf3524b405d3f9a930776228fd))
(br 184
(br 204
(k 7 10 0x6e9ba160887968012f114802a103c2c830167c46eeb41feec0fdd2d1fdc1f20ac44b9a17f36c3fb8b525fca6b42f8aff972218fe983f9b914d0c4fedc958fb86f11f72fa97c4fee927fae01e5a00416a10ac9222ff5b763e2568a6a20f616a65e2897895a17b79480e316983c2f0b3fdf)
(k 7 10 0x6b9a637c37ed293a75d2734336ddd21ea5682637495cba42ddd2939a3faea227ed1fae97f35c9fb7f47e87e6c248b7491f74eb849293a75dfdbf9b064d83d43ee07a874d6a494892e93fdf0aa493f47eba4951fd7a5))
(k 5 7 0x2dc91084648806921b91909482b4bf52429210567f2c7d7a5bb))))
(br 197
(br 112
(br 179
(k 7 11 0x8431bd83ec0b36028924299292381ec248664937a0d86ea205b4cb50bc15266c1b9906e0b568fbb4c1b16a0555b74921590020a07a88664471561ea0ba601c3ecc6b501ea2fd7f33700b3f2f05495d037b75900a7f6084deddde5208ae36a00828ef9b550425f22fd6badcdc8eba2d5ec01049b8120105c923)
(br 184
(k 7 11 0x22c48c0521554a81088c9fd06cf982808220e0475f55bcd823322aaad22a85380868fe61258b5d548c1301222aa9211823a710d8802232a6e04423553d1ae46490ada14395a70926920cbd4f41c951b816230501c701300888fe0cd334df52e0445e0a93361574c3702a4ae8121f94e3d0d112546e0332058b59fdd30125e1b80cc86e02e7dbe3f0549211b)
(k 7 10 0xde9c8c035ec472123092426e26008e2a7c70bb0a0a8bab1a74a80484dd0c231c40e23690043d0083e380091e48865b97424b72e80909bcc8211b028a77f355238b5794a871152c69d544c9ec2447131545f547713923d3)))
(br 122
(br 148
(k 5 9 0xb110b24dc07693271cb463b880b2a1553a182d711321a260703)
(br 196
(k 7 9 0x14a14494094540665f4e403fc021e49bb006671c00928848624dd80e0a48406645da480199212d3705a5ea0b5c4842d0b42c19c3d406657fc2105ea7939150287939109b9280e5081c5407630165e29054903)
(k 7 12 0x21a12660ca6ec66a6eec09f217150120d8e64a40c003170b9a9b108d20060f698bcd04501418250103699b016a20700b1c0f1cc590ddb9d1c07f872ab0d21871008d8474f9c03ef85139d141c0f128916b4041634dce73878a5c937e7939d2ee307760e306fe01f90145857d03ed6a28088a1a3880f7450183e799a5)))
(br 117
(br 179
(k 7 12 0x52232c974942e83fcfd763bca246021e2e9651c2ec02ba1e9fe2a11e040dac9741c28a8436b25d94407b9fa7fae87b180f2902641879facca801ef2e217f2f9b08e0f72fbb08ca45d8febc43f0f75d0bd760fba88464194846510d02afe532f3f5905)
(k 8 11 0x810479501256044c2cca81a95010ba592f52145259958105081a30691823e714974b211964ba1b721e04a5eba248c601070984906b18781fe41b6c0ff249f948290fe9f86822210541a1253c43eea67e5e0ab2365d8251334c4a5efa0fce77b239ce292513a501c991f852423de487e4a2646720d81f9ac91c057f4599537f976590712ab24a92b2e49bb0f0340d010010ff9705ebf2f549bb0040bd57b1ebfa1814305c7))
(br 127
(br 102
(k 8 13 0xfd31291f780e494fc4c07be88f4d7412a1f4a03eac8f4f9c29f4c242607468231e9c91a3d690d22a2e8ba46a60e13250b7c9231e592ba6e1f5743d53d28d3a71e9187cc9d2324dc4ef4d30384c739788c0554c1c273203bfa92881b51a41e341e84e551c13568287f379026aa92004270208d3226a72a6e19c0419d4406b40a83cc8a10f127e9c2abf3389899a72d0f59)
(br 111
(k 6 8 0x664dfe1681697f3e9a66d4054be65da06e92b2e90be66fce706e2ab205494d605ea64a6b37990107)
(k 8 12 0x37530a82bde055fc319fa9cc8081fe11aec2314ac86e0a8ced21f32035a73803da95a522f3f5903f94d6828d3a3b5bb000b599cfc2e1fe11ce45da7c9acdc54239c8b27f02f3f026f462606b1513810170f150105aafbb59f807b5bfcf8fe2f4733060021fe491b00e493904c94929cd191851839283f1c40da87a55128381ee1ed20bc3fcd3a300f3fa2f47dc590f781694701c03a9d25034240a9c1e042fe7a0f4603fc84992ea7d84699a701372d)))
(k 0 0 0x0)))))
(br 202
(br 122
(br 188
(k 6 8 0x10dfcba0d3a68a1e472926925e70df009b908dfad0e2ff06d3764182208f394c3414d3f472ba3b4793769e70199)
(k 8 13 0x992ed338e5d8853206129324212813c494bd6e4991890c0f4c80c890e384188805009c79c1e1ff7600e7e60381fe62f2924a107769210c03a9e680cc909b80a8983fc2513f66405e51fa08a03de05c0664840d7400f15d012f54a924943881cb532d21681a5d990632a4a218b4017adb753019921371a4a100ca95a509681ffc9f3375f72501b72100242009286d85ce6b4b75c07a671c03804b45c99315d03bd))
(br 127
(br 185
(br 196
(k 6 8 0x20d24169092494168785a3f06918791376a4ac80bf396825060b4c5069376518c49f0422e1ea021fa7c3f0f524c18012d0ba7c2411b34fcc4aed0d99)
(k 8 12 0xfe928305a1e00a0cff5a299fd248419aa61a4f39503c96bfe6a499a4332b23780f103d564cd10cc80d695a3d00f473229e8451bf83a48e707a93b60e01006b604b4530cd53495903c56aca9eb86de81227e660c834f842035a106d21e60d26ef9e9406cc80dc92d05a27ce7f4aa1ab2048920d1096eb87c85a3f0b6f4de0687e1286dbccafbb9c005bc7eb236d644f89be5644baee72d1463e203b34040102e020e120fe6de2b7c90d995323))
(br 181
(k 6 12 0x147321465307068057f401953d2b5c60b726ff20c41b6cfeb25a05d0f12d5680834a383990f)
(k 8 13 0xdb524928be441975cf6aaa0852a4aa4dc85d250ba66bf92a49bfc17a640756bf8a37f83b52f913227e660ed44c89a0c9912ae9fcaa9cac81fc185d2f90d0f0d820f0418a483da97c81a094fe41ca32042f99091cf36531776c99ad0db55539230128339c143faff92da80791f5630f23ea2affe4a0e0382f6932052b40e4b721653283010035a2d41afd87881b5029460e2fd02411da8fe5da1a2a165fc3e2e7835569)))
(k 7 12 0x9484041067e67ebd0043642b20a2c8ed8e053213b9903642b3720e0de02bd2a9185e9fc9cac8d6129087e1fe0b809d898b201aba038e1e118052f90467e1eba08c3c252f791640f0fc15743fc2e8380382f93b4880ae8b9280abf80a0c3c2f0bc315d3f0fe020625f2ba5fde05f2a602de0a42066ff)))
(k 0 0 0x0))))))))
(br 176
(br 162
(br 154
(br 108
(br 179
(k 5 8 0xf51f2571c1f0f88a563155fc3d46407aaaa55647105a4432016388bbf817363e2751f78b)
(k 8 13 0x38c88d2bf63e0252863011f0dc4c44ab4ded5e403d79cdc71691976a6916b5a5290eebce6e2a07aa5e73734cd2e302aa39c3e0a48b9c81550f42a810f55a7f34cbc42e023ee207f89ad654690597fad739b80a85e440459739bb1cb1691f15a1ea0ab37ced3120e01356e20f5fc1c1e8f8c41f77f0fe9e22f6a0040f87d8a8aa12e202826d41080f5cb04aa8023ee21fc3ec5a170707ac63f8aab262048bcab7117b55f52f1051dabf90cb8071e9b8023d1f8119))
(br 100
(k 7 10 0x4978a04811902c7c042e21232005d5035a6e02e2c4c63c8864376386424190b0724404d3809551c43d6446455024161eac60269c253fd7912b420703d52a16b204a2e1202a445b950b8b03)
(br 92
(k 7 10 0x13612e2d367e202a4b16fe3af383f8af798e0a8c858385a9fc96a5abc8cbf9640ffe7311a58e0eb0e5be73703e2a5109b9da0eb5190aab219afa1ee252dbc8195b8b0309055f38e22f163e273a2c0cc3ac87b86339cbc49544a2dfc7c42c819a43de6c1b9fcb9c2f8fa252ab20126fcf16ea18d6a21824fcc091719212d)
(br 188
(k 6 11 0x1604a58790b0ddb2055a8b62d4063fe1b80efcfdc96fe1b8f2060cdaa284ea80bd19fb8bcc9605c04db43eb03701b1809b61705dc4370380efc251400a186e01d551606b5097fad)
(k 8 12 0x10eb4db16b162e38a19687103f78865a84d681ee68c807190921968458f89cca3c32d00fa32d34c244592a3fe0617aa0043fcbe0050c3f70903cd6a1fe6e0241feb2284021fe098b03ad757f0b50184ea80fde4ba04075a03c34a572dc489075ff0d28907875096807ef01c388cdad6807ad079423f965c45907192d21013aa738240fde1c74c1e81cdf9c164ddc43cb45a83c0f1245818fee7024e20151bc8e20900a8e2c5a93cc0955115937ad7545)))))
(br 184
(br 100
(k 7 11 0x1f1541c06160181c7a320b795131f2540f4c01de66c0701ea06074f1850beb36cd378ee9282541ea16063fa0199c5e004263e1081db87c84225012131f1d41ea2103d32f104c0589d28167a6992a1087a8581eee182f131e86f43190123e07c54222f13106de07a604c063fa0140c2500d2a3ee27ba17aa0c56eaa4a9540c1f01b3843030024303b71fdad)
(br 166
(k 8 12 0x31d507c1eb5a0955f5eb25d88b58b2d65444b4098680e1fad0ab1208cab54811f0ac1cb40386b541f3fd685f11a6dc7c50844f654b5d5140f968262aedcb604d50392a19b5312f0ea3e0d2ea3f024a8be23e0fcc7f94b58bb10336a620fe1ee3fca8785a0e1a41eaaa1884e56d4460c1fd2546f0e41ab4950db1154194ad389b554a9fe9881a0028b5a04a0f542d654aabea1b560c75401ad7f11a5)
(k 8 11 0x3e31d30586e8fb8436fa7060782c1784a0f4c05bf84a8185ee98ea818aa87f4c07fee9ba8aa5250d05e2d4061ef07a61ba0e8a2f0f2d0420fbaa28408f80c01e9daa2db8ea2104262df2ff5a059aa625b968d50ff2b4d5044f425072d459b056db81803a1009e856ad072d211ba6218b77541aada5db2b401e982d8e5e01803456d406623207e14b5018443df4c0d0336b8763060380c16229fcf4374b4f419b534d8e0786ad216f)))
(br 166
(br 159
(k 7 11 0xa569136831218adc644188edc454188c5520654b6c452a0c47624a9fd823b719051f2540d178588f869190215614560c48ca9e696244c06a9e242544aa8110d128b654ef4181a6241968cda8128681f01ad07e0c711c47cb5a400bde134504c8d4a1a2d05ca31183890f)
(k 8 12 0x790cd283745850098f8869182a8986d296a0b89c186ff3102aafad28680551ee85e0c4e3c1544c34b50119bdd0550d23ab23c462e27070a0f26e294079b5f555312c41fd8f88ab0a07c436c48d4a036ac429543775df36268a03fc7c403cf43e6e9babea5f107b1364bf23e28a159023e201d6ad20781caec60c03ebeb5a03c0fbafee2183e07455f1b110cb5039021ed23e2465b124497c3fa00e7fb125f34969169b117de5a9fd83fdef9b2d03255224334e3fd9b312f112262d5a4b51931a525))
(br 160
(br 159
(k 7 11 0x831221c834e0690454ef3f13b2558e09455e44163828f81f790910fca9062af543455e62476929ab2a11f2e2a700c8c49d89865c18340b86d3c481a1e43482d2ab6a1141601ad31c31809c5a4b41f63902e169830f0943e9512a42de3887f61203dc4a1f0117c44a0a7fb88a98c04a7f62e136af2004050b951e512c7253b03)
(br 179
(k 7 12 0x2e8f07c40047c45d7fd146399c3fa0250a1908b48b22e145a0043ca2c5c24865e2196908581de1ee1f1531bc808b43c95154b7168fbc8422d145de5fa012aa7f6ef858b23116795105e919b084ef1c07a9da78807acde3851057bc862c098b944b5ef79af525)
(k 7 13 0x5508e14119d8aa1f1ba190845ef0268a1a8300e8a832d1fc8a015550c810380e2e8300207757f2dad1540beab7952ad58791f12ac286898b758a14341f2ab49683e0344de477e5aaa191c4803aa9d84d9788cec4c2b415ef7109aaa184a9e83d145a81cac8416a079b5569232d25)))
(br 118
(br 214
(k 7 12 0xb10d003dd0d03dcaa0b81ead584a01c58ab36b14b00601928680e036f0042e431a1fb9aa5a008b485fcd300f13620b502f2818c86f3d02e982d114592cd807bd5ea9364a461e814b502af88021f6428a064540a20464f5a60387a238b130077f005bc643d0949fb221e82c1f642761282c13238b0351)
(br 220
(k 8 11 0x60187dad8061ee44af885aad96a1eba6032aab60f70643d40efc40fe980c22cbc0387997c514feeb125a01cecb58b15522070fe38b5d31690c64890bf71c768a8bf464950bf4653c42b76e340587dab5442310c1215192f064028087d8df5a8b6e064200f1cb5193540eb51112c3b01ed80613510068601d7e4b4265e035fcc01038fe876c70c80c279a8b2205b1bb67f04c06a200612cfdd2f0f4a1035a85a0e5a81cfe403a0a78a29096a0540a3e8602a1aaa26038b25)
(k 5 8 0x5f18905f189232d01391cd25086170b76e34d3218b5fc4351026051f1ead42d074521)))
(k 7 11 0xb91846172d5bc514232d890462d1f05a22868cdae98411f0385b6a4205a42aa0140c2c41968513d4303d0b80c182e4207da8818c9aa0540a323e1aa0d8319b520c0553922a7d5511c4010287d9081e984589c88326e06b5554891aa625107c45c64518b032385))))))
(br 160
(br 154
(br 177
(k 6 10 0xb2797552801b90507c010fb7103ec0c1147cb400d8dc839721e5c479011f03c8fbae9781e983f117223f87f023e3ee0045c5ea379130541f48838dd8d1165d1f72f05030b)
(k 8 12 0x1087cae383f133900a1ea17fc2d1f7cd950306a87f9c898161e1a60c1c0ab881cdb28808ad010bcb4d3832f103d486285fc5e510ff750e59428808510f50b34e0cd30c602a1255c43c050b0ff031f0fb06aaebf81707451a4bcb437091020f060017f0ff22d681f77f05d145d3297969020b69c18f8002fe1fe42a2d69bba8883d02f340597a1ca906438901faa16963063e05a1e255d076973))
(br 194
(br 182
(k 5 8 0x34ee8bc7ac55062aa57ae154ac169563c5a5740d3aa13d77a1fc83fb695523)
(br 157
(br 102
(k 7 12 0x981c0f5032051e2d701ead40eaabead23744c3d2d0f51bde1ea8b361463c405ed4b40aea9127a4085ed44c0f507455d0ca32978173f7518f104f3558987a81fd07ad8cf9f58b52d44e1c0905c4c7f46985c4c3d516940fe47ce4f23c89e2431fd0323)
(k 7 12 0x172031720fe81a887a85c838995858204bdec4c0fb021050fb7b5681a19a6431162d4e47c5c3b07f25f2910f9c97899de0fe884bc5abc8fec2607dc8cb71fd90bd8b81848a13881ef43d8c6b571038c6fee8a1c4847103a2ae88c1a556d4488fbb5c0c2b2c45ff796907bd1703c06049a41c71112563cb483ec80603959020769b52f2d))
(k 8 13 0x621fe3540e03da979681657516d41cae8734a261a10d721690c0db9a7710a2166a96818d297b5415510ff0a22fa50d130b43c5e968387d9bfcad00c51dd118581120e8a03de96888211181858b82243fcd25a221c84f195030b2f0b40317863712d692b4ca2b4160a9503430712d2f132936061fe1f607f63c7e04c2a1fe03d2d117787aa2cd8698f12d4061fe13c43d53f68f1455d1a4734a3c806790b230d1f)))
(br 114
(br 179
(k 6 10 0x16426505d6fd30587a8ba00e07db887908de0263c5cba470a0f82eba1ea0cd751f236541046d35d106450f718d761469ae87a80b8be8c07450f655f)
(br 159
(k 7 11 0x10043c5f20b8881410044181b93bc894a889730226102be415fd318232a1faa2e4230e011955989638edcc69448c772827a205221c9fc87a8195023aa0d03607644c3900473226303ee55c401105c47520c89460b3f904654c61e3e04482aa39b5)
(k 8 11 0x7c02e54f7b42e5167a825ba141ea3e422d4447f2283875edb74fe0e16228a71e8d28707450d0d57f2288b792a03c38aa82348f83e075f2fe701c418590645070016ac2bf88879906e634811d50ff2f0f591cfaa10edc7ce717c82019102f2a812b4047dc410754552bce547f9c4d6a01eb0e20c0aa85e730887e54f43fed1834d22280fb857f1a48cf47fd0c683361143ff070fce0342eb745ad0789)))
(br 122
(k 8 12 0x82f62e510ff0765ca0a88b941170b01c1fe0983da703bd8681fad05286bd8ff380c48375f50035a0b00b2a013d7b0f7ce28d6c481ebdde9fc006b4163ea30a5690a188601012a3ecf42f61fe3197abe021e07f0531afc28a21f210ec0f630852a0af616060581e89caae54a1a07c5621a52b4c18020d1a60e3c07b561b4a6a8051ed586de80ffa55c81a0b008fa881a0147da60e14690272a0343106e2130286801028b87fbd81f01a180a28b887f80403348e2050ff8321d3)
(br 186
(k 6 11 0x26d337f9125913646084bc4616060680db90b02405014fe8b9850d2d4b206dfa63e1e48c0f8583d640f1181ee16060178364455e44c0b0f09fef207a6be0584712d373)
(br 98
(br 159
(k 8 10 0x12ab200e143d428803070a00e143d5bc0d059955ac4ba96a5ac28f888ba04a7e8036f1743614a50de06ba37dc97e80307b858b9011740dbc59214b3d6bd04ce28a1a1eabe01283069067ebeaba4a954876ba0edc15573d77a1eab2e60681eef62d61c6f068feac8895c918230d4517447070a20cfca57b0bccdf0a5fa0f89061ee4fd1561a018485e1fe2a83c0706babea0ab13bd228681e0303c0b72160f8b55d03090f541)
(k 7 11 0x10406c29ec3d79c5f517c3e0207dec5abd815ab135f50d230d20f502f559ec247c48d042e9fd80b1717434236f8502d940bc3fc3c092305ffa30f70b2fd07ba10ff1bc2c3d57c0c115b8178a9fc4c064f30b0441583d5ce0c1fe1cf341fe39958e61ea161e2097c25445d44135dd4bc4183b7e759))
(k 7 11 0xfcf651418fb9d401d644d83c4f38060f8ba40a08184ff892e504f44f4c341ca0ae4832f434821bef79e2479208b9211f8babe0fe8f858181f01b783fcb500ab51f0a2ba8206121044c41030bade4a87c67895c899e84145b50d03ca52e8183f0d0d63d029fa881a037bb90bd317)))))))
(br 166
(br 154
(br 177
(k 8 11 0x7f96cbe56444ab8814051c40646e40b6ba53e6978f88ca0f8c18125b7507dc794f10e22d9529de47c50abbaa6e255c4389d41f87fc1ca82af22605ebf6261782a24f22e5141fbae6cea5ee2023e5c82e5a5c8b448b556cadb92e4b5d5fc02dc8243287d82eba5c99a6eea5a8a025944a1e68c4baf887dc5d7409750973448e692336b65e0d23e02dccd9741f0121517519b8881f5c87a8155f15d3f0248915918307)
(k 8 13 0x985a1e070a501d74bc5a47c3ec01e0d2a28cb45a8aa8e0dd4838737083370701c4280a041507831f69110240dd728a3d978087d82c27f8fe67f4b9049b83ad86e04da8975b07056838b87a81fc3ec2e3e2bea8132e6c185a9787ab5172d0153f0bdac182c011887f2d710160c3ec5b07d121fb040f5048b96fb65c1d7405dc4241601de4b9218d306e21f74a1472b9a014e21f6863b41c0048a1ef5a1fd1a2e5a83110f50228bc1407bc120b5b7519))
(br 194
(br 92
(k 7 13 0x7c241fe03fe25ec3553666ae86f781e165a84e981a110f856894107f29b8905dde76b60387c43e12ae39b22be2616af21daa8272ab648a557c6ff03f32f10db5193106927eb7ea59020710e6907d9456b8111568aaa79699b0be03e1d7c67ec1f0383e076307f8336abeaba011a740aaa54710f03c3887b900eaad2820781d7c6ff1dbb20e2545c7e60245e45c495b519cd2d)
(br 148
(k 6 9 0x17c04192f8485f810b16a226ff009915f159a41cb41881c5c313f01c810bd55b354f60268af6866d914071fd05ba5ed6716ee4040ae9e840234b887f2b072d0fb)
(br 188
(k 7 9 0x11d5044627e07f823a6089044c3ca556c37f8fead464c45c0c98913160c43fc1f01910c4443ec18d3a44188c87f316911fd02679410c466d40721d6234a26167ec0b848c40fd50ac1c7f514870fea5495bf0641908caa7882609dabc80e1fd92a8f11113892ff0d)
(k 8 11 0xb422504a71908969e83fa449a4b41c08d5811d90af7ea838e6af9a4411e4be1f244663c41f04c3f22beb121f61df73aa1f00689e6dc87f6456c06734c52e4b25c07a8c97f34b4090380e3881f64b5142080ff5fb5f1316a960ff22988820ff01e5c66cb83fdfc3d044c60e8a5b3e61881fe5a188e2631c40fb25a8a1f6033de2d3d0b42eef070172d19b50b40cf780c8bec969e80ac8846ac2e02f7ea82d3f01517899107450d5d))))
(br 184
(k 8 11 0x448a5d0d04541d683445d43a9bc1a323ab28007adfc09457503d72312e56a2706220c8091175104320ce68626f752f07e3ee348bc1b36098dc823b654673440bd8c495059a68209ad446acdeeb076faa22aacfe01d148b7f8101f91fc8ac6e0e8a1a08974089e81f975074530c6211836f03fd562a8457f7873f14ec1b5310aa820dde52abeca0dc0fb2078f45f907630eaaa0bc5d65428e9e5466d4440c81baaeac3e68320fc9f8410cead5cd91a5375802c3d8f5495b5ab75b72f2d)
(br 159
(br 114
(k 7 10 0x1121e1221ebe19c117c40aa8c881b9104228189130c68941088815fd5f0fd501fca443e2463b9412040f5b9193d12a588082e31d8d383302e22a8118995131a4899102cfe428e24465411630f1f104551041b96a7034a3751119b5)
(k 8 12 0xb0327a08bbc7c341ec2c1b7a2e37af46f8308d4a832fd02c3d444a950432066f43d4bd104de476ef61799bca50d0825e61048dbc5e7e0caf40ca0a2dbb78817092042f060cae42c17172be1907a8336f561a0580d8913066d444028c4237a5c9548c010cc1b7c2ea8418932c6400a56c5de4a96e320a3e4a86e94b562aa70d07c06244c7b0041f716902f0608bbc36243c13255c42faafe8081f3fb0831f77b20d7d6c46f1141b56838505b90fb))
(br 189
(br 114
(br 108
(k 6 8 0x1f743fe83b18b51ff41c5c076fa30220e412b16a20db803888fafad896abad2088eb7f0715afe0440ec6ba2e6f0f5)
(k 7 11 0x7d94d91f10dfe3e2b5bd154b516e1a3f6237826b50d1f1232e81f61fc3ef042fa31bc072f96a3215762bea58db8f869183103ed941b4e0140deef980f01f68a5d078703c15bfe8559b69074112a3e207c881ea0ebebf20fdc008f887f8d22b03ec3fdfc078f81d157d48f002072f30043fe344083c7c40e8a1ea07c7c4131ff41c3e06dac7c81fb10f8b49186ff1f11e80da706e23023eb5bd17))
(br 122
(k 7 11 0xdc94e051f03403dba280f0a37f81d7d4c45e868bd0aa7b561abea258abbd0d374fe17838503f889bc66dfdc41a09561b0a3bc5b6f19b1561b7b6e00805858317bbaab0d5f545130340204f741303a7c80e6201f640bde8a03fec407fd8bf80f03ee80f0dab9b830ca0203c263e218c0b56a71f0dbd0621a07a08952553c491b9b11221e953fb5f5a57b)
(k 7 10 0xcf37065d04ef434b51868f15130c6bef6035148f8342ae87b0106de8b86f012181eb060be261a07f9f85e2081a075b45b76f10de374442e08cbf423b7ab0d1302a8a89ad434c6142d48c340ff06af906820261b7a1ea01f0d23418c86f2341b77bd5)))
(k 6 8 0x10372371a47c811b87c640c868e20c858eade41d514e325a0c69c130fca8b9450f8085c80a9dc45287c87b4fb7105190fbed))))))
(br 159
(br 154
(k 6 11 0x791e47dc40166d740c02ae8f27f22603e722610f3fa3e1e3185f18c9b3f5b2f05030b07f21f2f898621fc87ce40919b51102788a7751f01b88c806079fccdbf81571002267f2f2e10fb)
(br 184
(br 114
(k 6 8 0x2d4730b0627e5e29ed42d494bcfc07cfcdc4277a1a0631f3f0f096ea2f6d85e0d419fda8887a0320c624a8323e068fe8dcb5511b56f)
(k 8 13 0x1604cf40fb89d285d51030d2b400d4c2cfc0b0fad5cc2f102c1100d7c3fcfcbc03fd9a5e03d40d6aba1884d6b4a7e0f92a2f87a818870b07dc4cf5443494036d464be0154ede00153b96fb703f0db5111f7d04c812dc1eaa28204e046218adf6c345cdbb7417eeed9962e6dc4adc80c3fba3ee07902263fea203fd061ee098ff9f8585a96a2b0662027340544cb90fd3a1827ac0900c3e2b06a2de07cfe41f952b4161e29e54951f20c190955b511d5))
(br 196
(br 114
(k 6 10 0xbcfc0f878b70d17c5c7e6f71630ef2f30b8031777808c69e9f868980f9f81f19ef0d2047e82e3b20e439018f845ab0b8aab9cb0c69c65bc3f0245d04390a36f751911b5)
(br 194
(k 7 10 0x2f16a0300d45045c2423cfc3f2f355cc07a09220f50317510b14a1f8f02682e11703d74a097c4cbc4364be1f1303047b2050a80fd9318142cf4110d62a0cd398da9f8031da3f3cb0fc16d464be0e3b20c87f55ea0ab53f1fef0d)
(br 98
(k 7 11 0x5e2317983fc2aef4347f5b04606b56f8502f37f2880b7f28ad8342f36f850f5009bd1117a51850b0242d58c69052d4560cfce351410035116a320303e32031583856fb702c73178cfab17090625e21705c47561a089961f72147fc2d442d504b5118318db2050b3f0061fa429180547ccb0adab9d589f67f006c6055a83e0315ab85836f5f5)
(k 6 10 0x5a88811301ff0aa22944cfc06614f7bc3400d44240f8437223c7f7206a2160047c01228188b6ade01ad40307e6d514ab5f509f6b55f11448b1f0ae90d170f5))))
(br 148
(k 8 14 0x391300b9ec4898631edc858782e44c363c2e2243eb90d0fb0c6e2b52db11cc2d411c41bc1b6e2e3102d456c74ca92bdae600f551a500db71728adaaa089804b6e2e511309425040cec378082c3e1bc44a161e03c70de1a09204b40a848b41bf54e91709012a78c0d585828f87f2408585a16b1b88de0fa1a1281b0a1eb56160b72015bc3e82fca0a63d384818112d08a411705a965397d42d75d51109b519)
(br 118
(k 8 12 0x3ec51979eaa3c5a208021f61e815bd1415a1eafe2e0fb0017103ecf40afe1e81515bc84104321b565a80dbc8c0ecf4340aeab78061e8687a1607c147a021f6a207d6a323b0e2228287d80f07c4d6a465a2541b103e02dc858340de0a3eb507c420632fa08822b6064831e04c24bc4bc0284c0c0e4fe504ab0a8c9ead434943787ab50d8d3f80d3789ad5140f8647c4b52d4fcc94bcb433c8414164b0140d3d03e0a3d01510067d0f8bd80242252f0f40a2fe854e50501450fb9b)
(k 7 10 0x1065ca29460d005145c632d3d063712d1f05c192296da96a0f80876aa023d5154f103f901029edc81571173566ac1828f811e58474e5a169565188eac1da8c80ab8804109882aa34e05c0404c7b82eac146405c70385))))))
(br 165
(br 131
(k 6 8 0xef0f43fe05906fd4403904e6ba5a4a03ec1aa22d03ec261b20e7e5aca0b507be24750b42db94110651d501c073f2d7359)
(k 8 14 0x2d1100e5a837a4281f60396c4ae85a0de7a172d7300e039e96a0d88436f58803f1a2506f45a8b9070101cb5d45116b982d074159ad01c00a8a146f2125407b959130b004013d0a71e9163ee895102ef43ecb6174fc9174a8b982a3bc74d18f54554e5044c4a88809868b554093941b501fafc9945cb4174b0685d0d02e7fbd2d0fb2d8516503f9f96aaaeb99126905b7a0729626ca1fc63172d5d5502c175fcb458899752dff4d2cbb9410725))
(br 168
(br 154
(br 187
(k 7 13 0x3d0b0f8050b035a807ac197f906c301fcdd47c3d45eb5fc108b8ed03d47dc43ed440e21ea1f60b1f0021f60b035aaffb1806b503ef9a5b1c43d40b41b7c839f8218b963011f0fb02c021e0581809d90172f911502c1203d5fcba5ac60ef26699a5e0f6e39a1f62b5d4b6018bc29223a9747c03fc04132206b51f78b)
(k 7 11 0x3161f8e458187d84403f161f8e4a83d49b0f25eba0751f10fbbfbd9462d6c0c2c42ad8f201cfc1f736ca4580991a5ad22c0701ae92845c8815518fbc899222456de41c953c8f21f78b030b5f))
(br 190
(k 7 11 0xa233da01f191ee45443ec0707817e9f85d7536320f9196c480343ed75142ad0734ba5e02e0eb5468683ee731e47c8c04cbfc369416e085cf65e7e3987dcf21f083223c8fae80e0722683221fcd0326ff0f23ef1e1a0fb0915f1317a55125)
(br 196
(br 194
(k 7 12 0x609a3e146ff2f10d1bfc3ec0b05fba507de4504035f00c79391f130ecc45c01989460e07f9780f50b00c031141f64b43102c0c3fc5c1c864f41fd87a8180ab645d145e05c23b2058d05d441c188cda869f8073f003ec96bf9145c432287d83d0383f07d9064156a8a03d40d4434488c80c6ff0b9f891192440e2c15790cd91193b2fef)
(k 6 9 0xd03ef0063ee7e0198f51065bc6f059f818b83277c4807a9bfc2ebeaa206117bc843ec06817d9074505dfc5e0bf48c030b007d9035a8c9f85f0f91817e82e1ebb206b5196f2d))
(k 6 9 0x84640c019180bec98c0d6a325a08cb4028c8840147f1c228f81f66f2119030f503201d6a328a232d0ec5e2232585ef))))
(br 154
(k 7 12 0x3cafe682f5f9b652e8131f0b41c146fe452d11107161f67b6207b6a2200e2c3eeb4b507d83ca88f22a0ff0fb1f00e07f898f92206be0fe425cc9417fc7cfe445994fe4d5950d70fbb99fcaaa44653fa2c7c4c950f8185815070755ff073d0122d0105e3e26200b881f60f53d0042d0f504839b86207b519)
(k 7 12 0x192e80fb7d8823135d2104c1fc9544d6baa2c5556a5ab27787a5a1e8f828acaff854515d07aca5d1f0737f8ef0d0482e5f90ba1a7a5b6a0b50d5d0153d5a86b29f82f0908c37bc3f91d21aaa3c8fcc6686824fe47c6697c7f2ca01ff1f17090fe4cd1f0d5d915113250515a92ac8aa791fdad40f5915d0460f21a260b04928a82e0685c96d42d0129e2963041c2c5f25916503))))))))
(br 179
(br 162
(br 95
(br 154
(br 188
(k 7 9 0x53be620fe0fbf5a699222924a59435b060ca848b1142ff4b291709e6320ce992c29172f0912dd656bf8128b1fd924bc2f02f8b1f10fed22529b7f9f244d93fb0a2a6488af69466f776891c9149ea491f27f38bbf0b)
(k 8 12 0xfe5f36510ad8b9b0f717ec51cd25017061d60cbfc2b47c66c41a48ef912505c1ea1fad757f291bfb607c44a52fe22dfdd46f81f34b2f117f978120709e68d5f97a7c2dfe6c0b01c1736058f982fd2defc2e2d456c0241fe535a1280725754503fc123ecd97802f5dcc0b258b5101f79b7332936fb067fa2b424ad83145060e568fec3298c375dd5103d40f54abac18584f3ed37e6c05e18120bdf752f59))
(br 184
(k 8 12 0x36c69e1a8848c4002e212c61ca711f13810c6e5006342412a089a8868d51501e1a26310a2875b422880aa8ef988385e230e61a40c18f98db6500724016494a21c72b6deac0fe808d853132181aad3d813542fc33b4ad0f907f5db7efe627fa5b8948f1d70c7dc5bba896fcc3210031a07ef86ad7512dff285be1ab5d40f5428de2851fd253fd1fc01c307cd4cb76b9873f7ba6f8eb6e0f9eb97b9a885883c36f9be2f01ee9bd3831f4adb7233ff1af3621736f)
(br 148
(k 7 14 0x568398b99c398ca980b783e2b72042e2a40e187cc0d066842103f424a2e861787f6ed171bc25175f31c13ecfeae3162f9768b84f9095c45cfecfc41507010908bd30027f61f230027f6328f928b82e2300b7817f4022ea1650f0b7164094e986ba0e48a444b25040ba1a6d567f63e207c4d7653ff1f230d1305c0b94e988ca3ad04b9211ab44a52be0705446ada131)
(br 160
(br 194
(k 7 11 0x18e899fd1de470a7600bbc170987f7a608cfc4042408c7c5eb435d44137f3536d8475a0fe88c042e2cdb0b8298b8984517010d08c8d228b816ff5a520348c8a0348f5dde0935f22f51b1aa4686918bf5d4cef7d02462ad7f9b)
(br 180
(k 7 11 0xde14d68de1442e0243ad068cf6d8491e020d22c535a1f3ae1165fa428501dd6ba8bf4850b6ea617e86fc93ff1dead3ff17e908ab37ea8bf61452fa048010902e8a0094eac4c340f987cc18535a0c40117456f1f1)
(k 7 12 0x6f311e81d90be9174a1fc848a535a3281f71f1a522c3dc41a96acffc7d85024a614b7e0f77f37988ed1f50fea8c1253010bc14bfd694aa28642161060c1f302c2e52021e1ae7f7163ff10a29cd052ef3ff2160c1bcfc4ffd166c4182c3caa42fa374a21763c580b1885d3fc0b1b29a5d3)))
(br 130
(k 7 9 0x1086f0945051a306858a2170de3f21f145092302e1226d1414e6c8eac342ac8aa646de1791e5323511305e10e99f88525b528123f94dbc8464294b629908faa88bc2c117942ff288b8488a144bf4e60b8f8a9b789f606d58538f510b2301)
(k 7 12 0x2102f0109094c6944622c1289a0d28319045c248f128591a8b284a15afe1ef36290828a0976c25513f90ad817e8954c973600053c4fe723ca964a5217e84bae10afe609cd92a5c591f781f1850df9b4534dbe2dcfc4320217ea14521642b60e51f145293547d2fd0c445171f185236f))))))
(br 131
(br 107
(k 6 9 0x3185e2a05296fe77a282a02afeb7de5fbe318228a9fc87bc0448836c61a594466e7fa0927fa2137592d0f4028fb0d3462fc9f242026e518376401633bc2e27c85e0c650d1599)
(br 117
(k 6 9 0x77ab68d43b207ccb27f011504d7e069e82cb9868ad3fd838150821590bc7cc06547687f4040d2d63)
(br 99
(k 7 13 0x4b8bc1ab4a52209e227cb88f9b28174f13894ca8b205ca41fdc7bd5b5fe9fe0843a9069e62e7fa5206acca851bc82517293fd03564dc17034171ff2d631f03e7de29506520b4f47cd7a2e3bf942d77909b82e1196b18c8bd17a7c847b60e23e6bd0d8101a463fdef0999129056ccc894d28a5790b4a4ff57a2ebe5e829bd5fd7784787d8f9c1812bf9fe96417bdada1)
(k 7 14 0x1657f482990bc18ef0ba982d8bbbd04f407e6c542c8fca8b27f337810d0b24adeafeab507422f417292ccc82085fa52461f88822ab733de2ac7cc02eb6231f3652042e53321153608c7c6ad96f40ac0ac89832de8987f80ffca8650fb0685c56660c14866441fcfeca654ef1465e0a6fcc61b324622b5c7510e1869257f3fd204bb633f8e6990d592d71))))
(br 185
(br 180
(br 99
(k 8 12 0xa36e2947828dbc585a525fa16bbc94459feaf4b21bc5ca6b41bff24336e37c28170964a14ff411424ff4de523e203e7faf2c91323e21d666b51e52fa32614913a948521bca46cad378dfe1393ae0ff40d9937c286f174fb246f1b291f103f4e3d02e3ee22883dbafb8c9851499212948643e2c84a520fae0f859ad750a4425fb6e0355a079906cc90c81eddbc7c54c073bd6c64a2e141f76b8dfeea855901cdfe1729094b)
(k 8 11 0x15a10dc4b421b881aa66256819b51a55a19712d16ec90dff5a537a63022b4295b93c459149286cc8497fd3496838b70d08b8509564e52907aa7532fb0d7f3130830a3aac8250f89fe9aeb21285a991f129db02fae1f11652c6ff310591f5501d430a094791f13fd0de3e22529171307c40e0f8adc4f8f8948b99238a083fd250785997f31041045de5167fa0b7750f88bcc9486ffb759ad13cc85215542fd6f9d726410ccc28f882d4c97e80753b78fe621991f1b71909))
(br 188
(br 124
(k 7 11 0x3ea292f864040c81fd148b80b8c181a010369cc40bc183d53a05fcc2a010d130bee2328a4aa5b63d3820865c54e9fe034974e2082fff2c8afb89488f108cda8b86531ca5c45b63d3882199f1f5ae1e57c21191f1172f09204299080852328e2526cbc8b84859328a64b298f0d07)
(k 7 11 0x91444c27e84dd853d09bfcc46ff091641d244a87f4ff40e1e6f4b2069485242196f4b2293fd310ff4913cdd891bb4b22c210fbbc8f2ca3cdd9223fd5d948b84928149669cc4010707ccb204f34fd07a8bc8dd848c8fe45b7c9167917324037a03f8fbb5c3e47d5be56401dfc005fc848a2e7fa1269c4201bd2900f5190907d94f4219a0f57f792c8df7f2907bbad))
(br 184
(k 7 12 0x5a074192c1f7429076e32086deb45dc186207bd003a4dbded68ad11e7fa1bae4b0b61a0925be50d038798d70d03d6dbcc9ff80e03a9aec0d99144fe142fe1f2df203dd8a17f4c9482acc526f53251b7ad7501a26125d4241787f54449124fe70a7901fe492dd7bd0710dd799a719a3fa0487a85a09d78b14207492847f44c868a229add73fd25)
(br 192
(k 7 11 0x1d401edced8e28af61421295da49763790c1203fade3e20242320a6ec3cb1c52637a4a04c34131dee27e2378f80f890b88c8084f8f8d38b72f5387df4ea0a49406d3832e2149be42087cdb978f88b848149e4945c2dd4cff9e0954d4404510d0799)
(br 160
(k 7 12 0x900eb81a091f100e7a2798524921ad02f091be4375cdfa0048b5a07eb45c03a28531a530d07f4715f9fcd19e9f6f038bcbf404978121f8b8cf80e2b4023fca3290231298f0d3ff997d1e44523c435af32003864ad7a9ff85a0380ebde8698f102f3f68a5d8022e5085eb43fc0bd683e0701d77502d56d0a18528b0bd461779092125)
(k 6 10 0x21490c40f320b5d412dd41e64216b8cb2829010e21fcd96869ca18103fc04b40097c5cdfe3c99a0ff7517f5e9c6514909882949147af22148df2949210725))))))
(br 122
(br 107
(k 7 10 0x7a5eb8e3fe5e809da718fb2ec364c8b7763205a65958c99128a2995b0b625bb16e644cbe9774a253fd7937c52bffa447f452dd94b32bd4ff192643185e092c51df03fa02dfbd651502128929fe8322505526f45e944546f779440401995b3b)
(br 119
(k 7 10 0x3884b0101f399650a29716e21062cf57f4bd2f59471539423f1018b95016fa2502f71ef05e023d20c96e2a316096827a310c43d510bc917a4a12d6d7b32ca2a4c8946f02d440f5442e656c7d14494ff42d26434a101bd3b)
(k 8 13 0x843e6b49903e86bd0fa1b32bbad09965bd2d712f40ca7f8789321febf9bc3d46fdeca8a12fb03fdff419153b311bcdfe0b6bd19ed07ccdf8e50c59e83e66f0fecfc5c45eaf87d426ff07cda6ad07cc7e332e21437b8e50c583ec92f4df8e8b5fd3d9502fef713bcca3fd02fef713f179264dbbb288960bcfc5c7be2c0b1f303e42dcca98f4179fe832b6e2de3881f35a3298de8a85a3d0b7161b328b6bd197137fb185b192b49742021c7253fd0b6f46f5b3d1327e22d9da1fd2119713b01)))
(br 86
(br 148
(k 7 12 0xa432a143568d371032d5b1b895b6b024a9940ff25012d15b4e3b1bfc556a6212c325a1085d5a288422fa63ea042bfa2e02095fe46f451537f82d6308a2a9fe13f4795bd31e494320ca49d8d94300817652d91a702e5a31b5091d428644769fa109654d245bc58fa4fd0a217b75b3b05a2e811894862b3a6288955fd00d083b4fd12212a601172513)
(br 160
(k 8 12 0x18883bbb50b4f475085f40f510829310a56e1aeab20b8a41383188918b2ecbb177913fd7652134ba6116944228566dc75bb05d8b5d5fe84de5207b9d408b1ff831f1004017f1223ff0653774a0a694845eb424b18922f99505a4202329644addd288405404bc16fa72ab2a2ea26161442e1d98817012d03b970043fc5c2403fdfc5eb416ea1fda84a2008b96a62ad0a1d9915a8492a3d0ba50172f0905cb4510b2125)
(k 8 11 0x228b41690db825a2848b4de521080845c2464416d9291613cd444c2e959429129164180105a85feb4a5d407fd42a205f348b752f0908b13510b5b01d62c912917138302945e992cbc31bff94e9fe1fd866d4d95a87f3fb28b8c88b84828c8815518b130ba5bb2b416048a24a02e945287aa88de008c4a216422affe37da84a8309544422499465128adb74951753b0a10597cd296e2f92102c17898206dd4c022616a210651130bbb759559)))
(br 194
(br 50
(k 7 13 0xb39a3c8ff4b229a500bbbd5778b411405425259ad752b499170a484d5254b41fdaee843f707f8bd69fea7984d91f7805e442696ec0b61a1709a70122ee216c5c14a98b7361a263645c37e9d45e441e64c9189947537e8b865a74f3bd4b1642e063ab7a1649b3fd0d9985214f25900fedfc542417aaad9bbb7d05e4d9641eec09188153107bddf)
(br 68
(br 107
(k 7 10 0x4c8df652d2ec490fe9e544e632908a976169021b32149948414d03321a7fb6a1e492a224b985265210120151007bcff4ecef1beb776148011706adcc80fe97ab285a09c7bd1241a1db1c04c7093fd91)
(k 8 11 0x690dc407fa7b2aa216035c56b5a50817715096d3845916462f513d03b0b510bc153f171ef0bd177137fd68b26b9a41ff7a5a020a616a2096ca17bd2d04b9b232881deba98a41da6c52a6b732298d75351590fed029b04f1951fd0102eea9b3bca217d7533fd0d1300d17a8d382ea763021792f90ff4ea17baee25eb1637fa49d851d9284a2285bdc044cdfe1482eca508d9d717bd1047f67fae322068ad3fd17b509))
(br 41
(k 7 11 0x160b82f4e1203faa2bb0b194b5320e0982c0685e9c249907f4f2a273194841c5401098dfe62209bfc2424cf9e42c9902544497301ea49513fd22492420e764c829ef45dfc046ff310583fd0d1450216272a389aa1218862bb1fea646514cff45c24bc40a2e64154091e172287f65e1e8bd4c4cff4344c9085a0d3fd07b5)
(k 8 11 0x10dfea101ad0587fa0e1484959734582e31124f2134e2a054c4a10117ecf245b89bfc244902402152f9125cc8902524ff41cec059e81fe1fe96b880a4be40bc7213d0fe7f6e2021687f337d3c4df5ffa131a79505a1682cf4ef710102fd917132152f2f43f1ab0a8b82f42e2120fe5adf2f50bfea1bb1c547321231ef4527785f2a276021fd7aa21e4df5ff7fbb1241e43e4e22e5f3322a0f22388ab712f75424229febbc0ff6ac266434450b5fc0d9907b5))))
(br 203
(br 50
(br 107
(k 6 10 0x1f4ff41ee428a4ca4659164625e9fc965a3e89e6fe4bbb01afee3ed6cc9fb8992b5653ccbb01aea3ff997d14b3205596f4b2971e2c9336e4cbe908b212ed44b15311374a59bbdf)
(k 8 14 0x6206cc8a80ccc8aa7f8460b36e83a607fcfee6655c431164465b6a1be8c4c8685c436f264fe3fa596b88df3783454dfe634e13c5da76ec8c816e658d3fc7cdfe05b3bb75de983b2f99937f87c4f35b9f4641183f1a59913cc194cbea7f8a80ba1a64542d16cfb327e3227f6e22ef4c5b8685f2e3320b9bcd30b67d71993f13fb08c2c8de98ad2de6dc6647c23398174f3a519b50905b0d3bcde594cb88990d53b705e120bc18346f0b7d071bb9b13e120d38cc8527f73be6c8c995901b0231bd4b13))
(br 59
(k 7 11 0x4320d6832d34a96b88326207f6e222cf42e542d26436d6043b4547ffd91901491c89fd87613c63e4542f2445f6465c4dfe1ab76f2698e3320b8ff9fd89f99378a37fd4f94b562e336a120931fe4ff63488817fdb516e595ff63906765ea13fe0da40b2b4465a41cc8481628ef82ca8858a52ca8efdd8160d991507)
(k 8 12 0x10eb4d34a96b8821a6457bc99ad5a82e04054ed630b533b2320bd8c21b1a7f8f9bfe9c290c9640cac968590d99b518c0b8c9bfe9c17cc8a81fd91968b7327e2e2120f4349676aedc4810b73223713fb2ec5b2488d3fc26c8d9406dbacca8591948c340d6987f646e36a3e01ab659d31452d0408d442b462582aa27a2ec56042c4c295e83e7fa5e94594b21956eb25a0a216b659bb01ab6599907)))
(br 212
(br 68
(br 110
(k 5 9 0x5e805d16dc8ce67fabb050805feee5c46524c8365212a037a9925546dca1bb59)
(k 8 14 0x1061e81395266d60434594ca88a2ef3bcb52c25899c44ca892c24511682c7d9907ed04b418ab8514564344c12c4c4b0b848f9bbcb48c05dc4a20476f16292c8689859b505dc4274c17848b5062d964597d0d995fd0b2267105b99130d1151e433bc2f510b8980d5b99093bc5951166641d4c5138a0c18c2a5e510b07bb11ea20b805caaca882da98acc8684b2edfd8cb4133362a4c9dad88a5123ef01))
(br 110
(k 7 11 0x45db801388b8a61fdbed1948418ba8ca69664245fca4090a77c1ea45d1d2dd86f94bf80b96bfb982e64db80685d7de64a48c024022e1e45c3c499a31f10fe53bf4a7fa003922e005471e522deadcef40b508920e102fe0f6a249d8dfe0b2f4a27fa19559)
(k 7 12 0x292d6f4073b3116813761882d3b073d015510a2022e1211407bc147021784afe807942e5a460b25ae205cb5de02288ec1da2c5dc56a13a605101953d015edbb0ff76634ff2ee441c2c3101b4e120a2167a020b4bc830b5061e616a0c7c45c8b22d7ec8b4aaf922953fb0d7116a16c9fa2e2a5f21c4a4423fa2d887b440da9de513b49294b665910799)))
(k 8 13 0x7fa9915b6e64c291806dea64de64f7db8a56c05ca881b5e52144f3298f592640d6d91b5dbe0a113c9234b65084b7993bcbd85146ec0d64ccad845db9083b494ac286f77908bd818f3bcb4a48cbf4034ff66437cd98e4ff04c2b5ea66dbcccb8debd04f86898bccad85589a0cdb2d1f31140bafe8a7b226ad05cb6f423d7f4a62683569fe8360b5c4022ede463e204cff41f1bd16aec0f56bac8ca592173)))))))))
(br 168
(br 141
(k 0 0 0x0)
(br 197
(br 95
(br 99
(k 7 11 0x2e12f784628974945d190d05c1489577bc1c1f312ce545ef07cd441707f8348a0b8c895743ec14f5c2fd5d191742fd53236f0de37bf908d7e55123c7f210fc25172ed1e1712bfae9485910bf8b2a25db905e2c14f7176294ff0a5763faf1e52f03e7565107e8f29ef0965d2917230b)
(k 7 11 0x241f3148ba4a1a1f839061f60f9853760fc567c034a654bb15bf0a4b21f31faed3c41f31faec3dc2c07d9fe964091f30340d0b3f03ec2ea885a18289fb85ddb184a2e86883bb07cd443ec17288a2860bbd847c194dd80f77f3f0b0ff0ba1f622cff4178a88fd6494378b9de860a85c150b3f2920c0e5180f77b2fb0a6543f150bbb2f))
(br 125
(k 5 7 0x1ec254f32e8cc08048de181b097b6f2ec4f91798dec3fd2507)
(br 195
(k 6 9 0x79763aaec956400b782d8675264921f6250228b8087d8341febbc0577425d8467f010b0f29)
(br 85
(k 8 13 0x4804160a43e6022d07f6f9741c2eedd459017362c8c8d8a1a7c902eedec5c9334e066edc4042e866ec1c3ec324525d010fb50801bb070027fa0ff405442e97982d5d3fdbb0b0f0ff41fe92ae80e6fe7fa5a1f30a43ec3fd0f9b095746c1ae418f8c5936f2292e8087d8510f0b0645d0fb0a4ba2e9798ff43c4a0f76ffe1ec292e87d8086f752edec4c974043ee9c7b177be1f60e0c92e808f98a25dbb0b0a4bb5d070f4ff)
(k 6 9 0x2ec0a7bc05761e2fb976292e8b928730f8cd9debb05e64a40b84bde020045ca45eba1f60f9aec2fd5d1bc0e520f987f0bbb750bb0b13c30525d130387d8515d8581c0f9ae85d1729010f4ff)))))
(br 120
(br 117
(k 7 11 0x1772295007fc05470c7cc1283ed46ed6c171283ec01c32902a0f9ada880b85f7eb6a37631bd8b62907fa5d5f148a8510a45fb58c043c1fe4965165d05c3f808f986797f85d448b1f807b9f97ebf97ddad83f1517d8494f118fb47d41f31fd0fc76b180dc8b207b8bf6ecbc641f315a2e9fc04845c3fc188f2ff07c85c4b2f13f97dd9bec32fc9f10f77f3f2905)
(k 7 12 0x59148a24a0fcbf489255d016b88c9775aea028176fd6f76c8ba14b7eb89287b1f30f1643e2291284aba1a0ea520a4bb765fa3202e5a521e2c97494bd7c17897e89400a8462508212e92808b949fe86207d0848af8669ca10f3180916419482812d74bc6842594864bac62ea8b8dd831987421e4b010f61e4b711f30fb))
(br 204
(br 92
(k 7 11 0x2641f61333eba5fa253996e03eedcba5fa251909953014ef150484a5afe094ff7c1c17cb9817618cbab78170503c17255d03c8f0502a0501257f0fcdfbe014070c2c168bbbc019905301196f0fb29)
(br 99
(k 8 12 0x1fd863e60e23d75028cb781714932ef0bdb83797edba98632d14bf97464ef1bc25ef9f174522eb60e3bcde1143c45251702e0f32521443c2e83ccad814a990f5c29b183fa2a378a63e69fe0febb4eedc4fcc9bca2255d190fb0fedda10c147f45973037c6a1eb93e3f02f9178d255d02f1a99c301fd176307f5da4f84a2e5f22a3782bf9481e8de0afec31f32e4b71fd148b8a21f60bf453da1735f2762be6de54be4b71fd9f5b0b)
(k 6 9 0xbbd84814641f61443ee841329fe2e1b2903edbe0d85cb412320e17ecf4568ffe0aa7f8c9ea485bd91fd005295b8b8731751ed0b)))
(br 211
(k 8 12 0x14639070644a2645ca45b30d7eec2401e6416255b29c64ec05d765ea8ff058385fa705d760e12c6017321f6252f83f4ca7e81207532903ec07251902c1fc2dd41e2507bb150a5128b9fd82e9183d4be43fa1603fa16488941d441f8532225073fb5b00fbe51fdb885b0fb07f495ffc640fb0385d3fd0f29c1e2db8a26457c3783ed7c323b42c3ce25d83fd2e8b81f77721756d441d8c0382d6ced193b01)
(k 8 13 0x1f337815c163cc80a0f897615821326f1f9fe54be68c378fc171c2c16f2a17920a217923e608c7ccde2508c4a7e52e60baa21f66f01e6464cc8b7514c8f998f7612d8732520beec7eba16b62d89473128b7db9201efe5a128465a3e6129f81f607dd682c4b766f03ec810f992901e9fe6303ced0b050a3050b07caaeaf80953ce1407d8a9dac76f3207f58c7f760e2122d0d07d851050b1fdbc7cc63e7883fbae1f9bd336e5216e764ff48c483f37829fd8de0f1bdd45b0fbed5d19))))))
(br 163
(br 182
(k 7 12 0x648534a5b118465b5d0a41681c911fd8be42cfc193b554290097cb7ae96484591f43ee3ee982504be979aeb23eb5c6bacaecbd6e6c420bd74c1e2507e322ae9895f43f5a82f5194ff2103da6b6ba3e2eb25da91448090724402ed804be42c8405e3ee3e16b6156240483802165f246ca0be5daca01f73675d3129a74a0943e27f646520947c34eeca47e6f3fb5d69)
(br 184
(br 177
(k 7 10 0x58f8787b091bc021784d380b7b1283b184f1c93a42312b28fe81fda02ca43e21767fa3f0b6505ea527d0f707dc05dd8f886f670fe83e25efa259b1f0503fce9328fe81e3e07bc9d20496c041cde03d452ea4f32654e119fe8f88651fd0f928685b1f105a1e526b8fe64f31fd252f37)
(k 7 12 0xbc793f1258c210500fe97be9f825109241c05f6ffe7fa92210f630bf61fd094bd42f0f70343f2f9b49108283721084a43a87b80b00a7d5ec1fd0163e5d66df5bc7c09009a4421f265be12a642425010701e5e3f1363ec6108259b1f050b5b03d4161241fa466a3e4751fd9b0ea07cdb181602c1fd17b7becd8280e6e923e07a83fa0feb7da81f19f01fd7f31f16f372119))
(br 180
(k 7 11 0x3c019102908021fd650fec6e132a6259b0dc05e4029fd825149fd83b49956c037bcde0a3774829091242c5505fa126ede420521f37507cc7c47f59464911de3f3794974145d07f4b6526e0098c0997d854121745ea7e50137797481fd0e23e7223e2c93247d13faffe3e23fa0696e44a40f79655f)
(br 160
(k 7 12 0x256c7824b4c1ddd282e9bb48e25282ebb421fe4a03fd24128fe80e150bc14be4842c0020ba6021532f0900cc815830087d81e0258c1fd01024bc142df41a42ae21a34c2ae21fe1a4dc043e925ffc2c947c07e9e61fe1fdb4948e20f4898c14bf98539a148fb9bbc992488dde407bbcb25a4090082f050b0de642157ec174c0ac182c3c7df4054c82d290f655f)
(k 6 9 0xea5e0c8383e16ba128623c8497879092641bbc92808383fa31bc87c2d6c9104c125e12252255f07f602b60e038d3060663e43caf932513cadc88087d8b616c04c6f2650ba5)))))
(br 171
(br 160
(k 8 12 0x7104e841f8ccb4c310de849404008a87569036f4026e0e1822a5f2070ca2a7a03ec85837996980e1b83e2f6120bf452b7370123021289287f80ff25130382e884dd2a4a021f6004c307d9e8a8409784a026513950b1f0091f0baf2118fb88a852c90a6947903eca596446507d865710fbaca8015e948bd2907c40129659900900bcae8a48cdd7c2fd34af430e442c81d30ff0d36a95590a42d7512a1f1f17b230f646ca1a4bc162d47cca5ab4868408f79e2e408f271172fb5092541)
(k 8 12 0xdd757c651969407d8131c42463220344e54a74ef4489fd9241c4fee4492aa24a443ec4905ea3f6a24c892aeb980f97c341f6f0042ca401a3e62601c137a5aca5e97a5ea523293252ea1a4e68bb70a22047cd2e6c168f8edb2bd8c9993be6c2d04a64913fff7948f2b548ae80928bbe6c2d04edb292a09185e7337f97c14851adb732aaa0834c0903926541b51cc755f37f82f9712d41702832a3759))
(br 160
(br 177
(br 131
(k 8 12 0x3815178f8519789b2942d306194d20e5a0547c2d0ab28581ea50948263cbd85e0fb71a51c407d85e0c4cf62d650ff01ff925eb287d790f2fa52388165e87df6ae80bed016fa9e392215744d87a87f9afa3e03e27f74a13c725f44f138b2c88a84f91f34185e25a07fb883f4207f8542c1752974cabd0fb953bc0e5282e511505cca1fe1f613dc55462fc87f8582922293ca842d3483fcbc2917fcf2d20ff0fb3701)
(br 95
(k 7 12 0x648a4057a0f8aec1885e8cbb4f329a507df42901ff4376b22ebb4a52ea9825461446217a50ff04f33747deed642799f83ee02ba3e1ef6c1f70a53c4cd9f0122c9e62e8fbddb28581f13fb5da949100ff1707f4c6953fc7f6179f54b76520fac86fbd0feda4bb1f1da1f5ff27fbaaee985214992137a058631f114848fa1f9480b285d2fd1923fafa291f23)
(br 185
(k 6 10 0x17a52b200262bb29a501201290a5641f16bb28070d00fb656486f9f29cd010de6b97bc8022f29097d990291f5e8682fd324a7340414bc85fa291f0923)
(k 7 11 0x53a6197642a12010bf452194240332d303129a532c8d38bb0703e12569bc041f2e838992932975c53fc569680416cc8035b4e0042c4e5452bc976cb22ea01d942ee94faf203825976409079d31184d38160ec60b35a23a701602272af65e83c93ff94574c631f456640ff03fcc407fd287d15991162ba6034e03fc37b82ee322022a262658c0107c2c019915070fb))))
(k 6 10 0x21a50b0c35912858212517b7025012107f802166204a1eb8e05f68460241d26f5cc148948c1fe07c48ef407aa140b0483fca4a34a024be48c2f9252141))
(k 6 10 0x5012f9290b0e2108de5fa0a3fa3214816092105f2251304dea080f88fe9bc6417c9085905646f02c1201769258e420261abbd2002272a3f10c8260941bd73))))))
(br 182
(br 131
(br 165
(k 8 13 0x87e7f075d2d084513fd05191111448574068f983e2a5171754a7e304ffd4aa2ca263280e63d68294be5db2a192f27cba1f3b90b0105ca885b29846aa888898c117e5f96309e81b3d630b11a7f0b010c62f536e1d941c7f3545d07db1460e7e225ab214a235a2e7841c5d098ba02096b25e10bf87f2f0fcff3e3fb1ae839691a0892a190100e425afe0082152e18bfa54b0ffd759544174f4647f63cd85d511f314b2a0f5246564658b2f0bbb)
(k 7 13 0x2f4c1f868981f30d349680ba5ea3e1a262e9685ac21f9ec0fdae8e0c07e7e8cb41860c4ccd03d6542f2f50105fae5d2d593fd05ded511927fa64de964bbaa004ff47c4177b53fe94068e25a013f301a260357ec0d2f50b051f0e208d182a027fa0042ef6474d7c1f317282419fe81a3e62605e07bbfd1e4871613181a023e65a0f995a510b9510b1f30107cc0fa8868981f7f2d5997))
(k 7 11 0x5d05eae868b81aa2260550d5d130ca5d0535aaa0e174b55a0741da8516b699c24182e510d6b49144944d04e41452e7c5a0e15125d701f7ca54b1715a3adbea8b4099be0ea2024bc5d4956404da83fd0969441a263e6566ff))
(k 5 10 0x7a852920e320a44a1abe024640987c4ba1abe463604a0e32566ff37))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x44002100000000000000000000000000000000, 0x410002001414010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, false), (153, true), (151, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x2c0002100000000000000000000000000000000, 0x6001000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4.result

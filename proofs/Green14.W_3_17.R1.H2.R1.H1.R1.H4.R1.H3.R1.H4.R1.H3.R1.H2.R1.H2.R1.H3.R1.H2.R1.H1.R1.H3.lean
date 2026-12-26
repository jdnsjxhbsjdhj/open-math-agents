import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 6 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 132522 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 145 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3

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
def choices : Nat := 0x337ec285ef98927210f50f0504ef70806c42120fba5c70277bc60818833f9e62614bd0562d72869da39144002cf86fb8458eb738d5e045120f4401c7535dd0fa7b335f82218bb868d31b0ec80a06f0dde43f6c8b89ed5280a864ec23b75306e1823db63e5a2fdb4bd63b38b29a6321cb0382ba7db8cc7030c924b21b3c78d2222f0e8e4649056eaa68920d873493215c537126d7c4e73358c8c0232a5b0512eb413c4c62955223a6a1515ab85d995827162185746725274c06b5925d62566596d44683c934bcc257ad566a5349ecbea3212d8c6ab381f4b895412e594a13ba9d0a9936a4ca45a3a9fccc6f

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
theorem closed0 : ClosedState (140 - 5) 279 (0x1000040004110000000000000000000000000000000, 0x100011000000000000000000000000000000000000) :=
  (br 156
(br 154
(br 192
(br 104
(k 6 9 0xf506b3b08d013b3f072101c6add1500b288a9aae834805ac740084a647f1fc7826070b331a88d0940e7afa0f48584070940fcad61a4843d073f3b0d)
(br 90
(k 7 11 0x1a4141ea07e17dd58676020a1f87e30929d83909741f87f2a6b0027b4a420f4839e9f1ac6bafe51d07a3e210ca90403805ac7fca761a239a46e0fbe823e180e6801d333f7d2abe0341c0d3701a0e3933c84041c8ec846b0d695b15)
(k 7 11 0x15374042c2b4cdf80f70bad084004844b8e004858434ba10974108084d3b250d08f9a7d2f8ab7984715374042dd4dd1a4346eace681d0d07a9ba1f86bb523cfcec1c84040c2331f8e838683d40d213d0020bec2760e42066008f9e9d67e0e1add155b)))
(br 82
(br 104
(k 6 10 0x355d0d4761a03e22ab13d0841a76358e97b82d908acd81ea0fad2076b0d0dab3355d4101ea6f0700e130ec871c07810d01a0e355da5)
(k 7 12 0xf511c536da93481ea0508242a6084cc546f9041d1acef94cc3404074213be5670420a5d1d5021b4a02b746b0d602421a5d410f901323e68dddf0dd0997bc0d29e85307238aac80fdccc24347a1043455a407a85da5813d375940dd3dcf4f3df33c5ee822a1e03d5bc0fc1c854c14b166c2107a3e211cf73d3cf7ccf0d6425ee822a104ec131ac3a0e661cc411d071f0d015b))
(br 72
(k 7 10 0x541568cd803e435acec39c5b794d043b02813ed46b786573234ec730dc84f4369417694dd810f90ba9b5fab05da53d0aad8070d5763c23a0564355d2f492f705d3d17474240f454841a9e9bc3aba03a3b370907432af9dd586ef8530f4340de51d07ea25b159b4f3)
(k 7 11 0x1d102662e8541aca7a9b5fab0050843504040783a025941150dda5590dcd20f3777c54bd6c0f902a055d8ef7d361200e43d60280a721843d4308a909defa6d6c0f4d4a501210108284a1a5da5750f9017564be0695240a9e874213b4d87a976701a022e802070d3da55b2f70f1))))
(br 130
(br 147
(br 181
(br 117
(k 7 13 0xec6e1f613be05b04808ea5d034a05f6810fb0905ef873092dc8cf9027f01f68609df07ee6049d8122bcfe02b62b232a0c875da150740a8f8d79f80c808cc2b2a8d57bfcd821d596cbdc1db78a5e44142a3b22cdff581875a5efc0c0057c017deb090fb67)
(k 7 10 0x5f0f1569bd5891730255633520fea0185ee16ce2dcf8e857cf95f2a8ae6020fc1fae62956e0ceb057ce5ee758bde6c0ae04cc990580cf8eac8995a1ff7d220209b22b2b639d34b5225fc897d1d6ce9b225ff2c040c2fcd829605943c4bdc950ca6cbef5b38ad7d9b03ab25))
(k 7 11 0x5efa44ce75cd8e8381d0120c3bce005fc3b36260547459004744c01d9882a62ac07363a4a621962e3337668820c8766d94a5208074103a30132203a1f6120bdf02c0905a5c0b819f4107f3a1910f5e8b1d9b018d2cd4601b2c16e61985c2537094675618807ce0b591d5d))
(br 133
(k 6 10 0xba01975bc7303a0b595d3f1485281808539b1d020b495882021203c7f0be68011d599b255040c3ecc432d587e9119546de0600b674d9fd781203a3079d)
(k 8 12 0x91595b02df38aacaa6ac0a72cfab20a43c622e063681ec8b98822a1e99fbe1642d04750c3d02a7a1d2fd16623f3a0c6819a846818781d51c68fc1c07d85474cd00612822182471e182c0e6d4c04838070b1220e120203c02c05be7d04a303c297f019b038d02a5602bbe1609011d6ce75cd818ce1d4895e013d75f1a024868a0b1d9b073f47030c8ad8389b5301c0701910302dcda98383ec07854ff66530331259d)))
(br 170
(k 8 13 0x38ac199a424692ca19c8a40a8150b279ef8150b14c0d9c15919d1220e1ea7e0b8e7070c20380cccf4a494448a4da122b424dc51a784a521e8ce2aa3375b07a5ee069cd9fa52dab14ce3198c5d15281e695674f3d5189f292521c2907024526e2a060a1ce67151d05415e72d086498f0490aa3f3b0b78674312a7eda37e54ce1fa01801ecab745be869e623dd4330b1fc7e87820741d4f590dd0e653e8a8897f33e73d355d)
(br 194
(br 160
(k 7 11 0x2180a06e125e62a0eaed6807a9d9bc1c0a108a80a22474d5742c0fc5660a0fc4d6762a4239c5c0e87eb9cd40aba0617b81c9746216dea9ee058267c35cfc40c863750c06162e8390b3fa802139f3f1358733613160c50c029080a739aae8186b15014e413310902607c80c8400899c9f8835216b166e7355d0bcf2d)
(br 157
(k 8 12 0x4a1d0abc818351d06a3b5e1a8a8583743081a52dab06a17650146a3791c5e8c471501ad6e70e81f664a062495ab601a3b461a91c54219aa48940cbc0d0280b5a02a0a72bb2d014b3379982e05390fb01d37838685f6e5047e72d2f135dcc5c2d05030909215070340a062056415030b46d448e866730cc743f4890cd1f9d24d42e7c1942cd401e4a06620d530477fb15b395)
(br 163
(br 214
(k 5 10 0xa8ec00c3c090700c941fc1e5604808581e068f3a40803de4951c0c13430fb53)
(k 7 11 0x7090949e0601f63a53af00e2c47150b03ec1311c940c07dd58ab0387d8ca5a860751c1a131ac940de43b1ac725a1284c3ec25098184801131a40a8e838921e7e23482a0e866b001030ac0e663a05476751c2e7c458a63935dc96826a5358e43ec0991f34130ff3a8e5e20600e3a7e23482a0e8601c35ac124cc023a1fc042ab307c4038b539d470b9b))
(k 7 12 0x7637008486f0ff2781d970d032e40785301470306c585805a45660a02c0404809d86a0480d987d9080e41e0e16038040dbc1e40c921f2203c252f0042c0c3703804243ee7412449032f0c33f93c8184cb80ec04243ec010b810d9f13a5cbf819161f61662901210338b471a9160e01e04d622cbfea68e033a0d0b9b))))
(br 90
(br 226
(br 102
(k 7 12 0x1d3782a6f74874c4a548c692210d29e8210501d175d250e61d17008984a130f4dc3402a2d2f1035cd745c211288a613e8980862154ea3a7d87981682908210506c68250d310f4de06b98de1140434742900434330391c02448b98968980e8b41c3466b9cb41437b9cb43a2ebb6a03a26620291cbf0740ff2d2fb175dd7)
(br 152
(k 7 11 0x721986902448ccdc9b1520d0287998e45334ce0696acc566a5c59a2c0859f29674b026648843be764d9c80c68129a6940e92a34cc34b30f407008e998012d39133105a59d28282d050b9c81881736946e07335d)
(k 8 12 0x541d5d1ac153d3782b366f82b369e75a01a57520ec35a40f73c3b2f3df4d877ca1e892df4a0e378540e998ec34042c031c3cd3ec04ec140e99802693b006ec3634052ec5419399763a1abb220e41407999868349d80b76320040e764214a322105392f92e46b0db7639cd8b2ecd7ca228cc39d71a40a0706c7a84a0c8e4141a1e74a6233414af0d014af7386d28b60a79e94cc05391ce690dbb5d2d)))
(br 190
(k 7 12 0xa725a5f2166420a0cc3ec3a308068ea73a00d8436346983a9e75a5d9683da51c87d80e03b082a2d47033101d0702dd89d0294c10dd868547c415068e41dbb4f3ad07439159100121390fb061074703a0e1a0e8980e4721033f)
(k 7 12 0xfc6248c68d207c30b4e5761f8187a00d4a3b3d910034f13d2d0b4be407d9d81a3f2e89e6201c021a7a06cef21e800414ee341b9d9f8723b3d911685a5f20140e76cf1e054f40a9e87b4b5a2cc76620a9f82a068621086bfd29e8180685574f401a9a3d217f01a7a7600c0d5b3d1946e6905153f9195)))
(br 82
(k 7 11 0x2b40b574d40e1e8be4aea40fd746cd6b29a8ada403aba6aca198666a833d1ba2e9a9697cac8392380821013f0a512ba1ba2b19108283416a56b46d19c4ae9e87c81f8eac9a41e099741e69cd374d223876833f2eac9ba1e7a0694a6703c665a621075e8e1301c846915e1d8ff070d3f015b016c09986833294d609e986969883b0d042a7364ac89f8a5568380e212d2f949)
(k 7 13 0x558b6379067a9e60375fc3c56c81aba53d2f72ac3ec00eb61a7a2d9fc8ca85f2029741d82836b4ce7a008415baff2a028859e94f4bdc069ec8a180fb5303ec745f20643a834f30af19108f897ba44f407fb34210120cf53cc16c048644130fb3f9b)))))))
(br 161
(br 178
(br 76
(br 196
(k 6 10 0x15b00f5d0a9a95e0e054bc040d176f62a56460010f036247fe94dd3edd90e55be8f938430700d1ffa52b03efa294bc8c350f9010fb)
(br 236
(k 7 12 0xde4b4b81fa1df380d3b1aa797980725db81eff2a559248606802ab0fb5f06b6e8b4a85cd8015f0d43e4008d476bf5627802feed4bc10341601e495d0a9a80400af839181ebb374023e01a7afe038041adefa0be55c49c37808552f44071fc0426299fe240cb56196ac04843ed7c00b78068f9979a6c0d6f4f0520d9b0d4271180f69080b2f313a48ff801248585e5f235ba5)
(br 204
(k 6 9 0xd0bcc2c03d74d4020597c1c8c2f32967cddbb2241e1f5dbe9c49c07008d52c03d7ac742a054e46f0d05c2a0d038d6dc0b018b2d)
(br 220
(k 7 10 0x12c0b2d0212dc13b5666f0680d21092010b2f316add2b7a82dc105a173662801b72ac021e63ff4b3e0344e4b97125da3fd0d402008a8e20b8056c35acb42d378010fb5f156a2179a481f69f124bcdfd47fc2d5ba58b)
(k 7 12 0x3424ad8593e5a4f87d92e068052e008e80e0d0090ad8de374024e3ff767f74a0685b490b258350f901aa88ff802035953fd7e96ac3ec00a48fa00a587c8608fa8ff96d0c6187c9240107ad85968007b4ff4b403ec87b4035bfc118681a010fb3f54a8ff85a0086ad8e8720d008722b038d42508c1c34023fe03804010d5b6fa53fb8b)))))
(br 109
(br 96
(k 6 9 0x1c058a95826118512903256128c37af9449403bd8a8b89625a3807290b4c48422978294b5f01d4416260207ec150ac0ff228087ebe97801450a82b921848c957c010562a017d0b05)
(br 86
(k 6 11 0x5cc96102f25232b02a2e856d48cd4388548cef1493b0c04094034a1f627ab02b9e06a3780dab59743f361b0af81512b089114898086117aae9a8ff8673f916de919771053259d7d03)
(br 82
(k 6 10 0xc029200ad48c3a58b9e3785744170280401493bc562c0f640087b83e809de2bb206ce055240297c854ac15248180e82be9864e64a480a015c44f6a7d23012f)
(k 7 11 0x5e0171d650aa583ec5bcec89a268ff82a967d2f030024d00501e33e82a9a5e06be11444da82f14511624962de4871c40407bc48059c01bb5f05c3ec48280ada8288a4a560a80a15b5350d42e1511414dc259081422829b8291302a1d3f311516f20b6a014a7121e6d51494378dfdec5057d012f23))))
(br 197
(br 116
(k 7 11 0x1f4560a65258560f1005016d014acbc9c0d6b595440ac8802979593a1802979586a1733c547b2f370bc048c6e9ea8c0ae473c541f015b004254be42af62e0f574d417cf19922b652785f2010ad92ca3a00994842a10807a1157d0503)
(br 196
(k 7 9 0x1827a13cba8ca518b232e5f6b0750f90b05e6e1780919a851271f1478203cd5e021a80a010d3d02bd10ac3cc3f457ac170d41a7a1a85c170d02d18171587982b0f30fd15052261c43e40f32b05019703)
(k 8 10 0x2480a82959c8923e11cbaea430048c2e9181696926a00484231511c02922384d2f90a8b829132380df818390e7ac35d3916081f05402063fe358e43e0681e7e88027d0560d1af693a1e86808ffd281a8048c0d0375e8806018083d0086bed2b7aa89d6951ba0d3d07c0694058019703a5ef1241702805ac15029c8923fa60582e5185414e4028380e02170300217031f1f15b)))
(br 65
(br 230
(k 7 10 0x1a3a5db05bc310683adee36e002df5e116de0def950341f64bc16b05b00dbb14541537d7c882a068079818c26b6e2a1fa1481e61a5b8ab581a83ed22a215afc56703b8a28aecbb28afb7800ceb581a0fb1d11602af0043cdbc7fc3d8f4341705c010f30d6f5ba5)
(br 252
(br 200
(k 6 9 0x1ce5d802b6de13dc0379fae2dbd443b07b23ce4228c5c2b05144340d04716de0239c0d00b7c5af85184603d600cadd8ca013740200b7cac58ff816069e80b8b015b1d)
(k 7 12 0x4eb088b1d1713aba0086a391502a02834f4511180f58eb7e881687e85402bd60ae781cf83783e1a7a87eb8b0de7aa3bb1dd1e70764206b5ede00aecb6513b0fd00ca25b159103e2761760a81cf8f887e82a019233a0d0ef15879818a87e85583cd167fa1a153beb67))
(br 219
(br 196
(k 6 8 0x1f6027607dd29082e15828a615828d67d0d010fd01eb0e07d808f4740ac05efeb0fd1a87c051287d05013b15)
(k 8 13 0x19e3a6fd10302c862305c174d0542e8e1ace37e020621826df82f45de07b31606b0e162704e0537430048c0108e166a92006440a8b86f292580e886bcf01c8ab7e8f587d1da58b1226f010de029221097222a3e2065e1ad239e01adfa291eb02e1a378081d011ffa55103a488a8b87d2454a8e061145e9660a2d4a063e02b64882e00456ca0a1fa489094a1e80a4b01d11dbb))
(br 167
(k 6 10 0xb9cc5072530a472027fa16e280d030ac1a73cf173600872351f12896e4448d78ec6281cfa2c3beb67)
(br 185
(k 7 11 0x4ab04c54f9df765ba51bc068ffb14df3e6ea8eef44ce0346ac205628040361c0d3d0325f584bd10721a1ff29f3e780d6f034c301c50057cad01c02461fa9383ec7fcb74a3786f010d2d8b)
(k 8 13 0x123d61a81a35c50d584291d9bc1d89e294a1a02308345d35046269f40c943b130680c7ba48019b8285c1747065031582dd8460b305226280a520dd138d420b8b3141ace06020b73a0d610281a37ce80a281a068d43fc5b6102c0985ad9226f069780a48563504c9d07068926ac2069bc37d7a8e445c0fb3784f537d28680a887e872188a6bc31117ce3d0d1ce02534a1a86a0a12f444b029ce1b1691013b21))))))
(br 219
(br 54
(k 5 7 0x15867750d48c350b6d0ac27ab510dcc7015f4ec1f5a414e4171f5b)
(br 32
(k 8 12 0x310c1182cd5241738cfa02065e0040d82d10dfa291eb2ac03010041afa25fb42b1a81f60d019f1ffa551035bfaf7cab052205c94922387c069402b483e03a6b63ac0d51cfa0643970a25b11cfa0643977f59106f7d25f5886232dd1bb0ca6a04eea0b6d3288c0413a182c4609eedd4ad5602f97bb915b03e9587ee094b3e0146a7a0f80afa0200a1fbde2b15eb034e3329a805068543f4ac0d09c2b7d0501970367)
(k 7 12 0x43e42c2d43002490b11837ad55a18fec580b350f823015f670daea2589c276701a56161f249015359107d89d0c1a9b8048cbc0bb5a926a249583e020034a1f627ab511bb222d2580280a1c052b2f27288052b430fa023e9b91dd81b8b8171c34829c805015f3744305bb0925a4b1f5b)))
(br 230
(k 7 11 0x258976e2587d3c59837149e25977df6f2a03fda6b4bc10c5bb0f9383e1f6ce378b6160510d8b006dc8dc51ff270a21a29628d43ee94294ce1f204a0a56861aa4978076b1c8d54400d07255f6b034349782cbe0a72b603b743d10c14157bc5bb9105e9209cbc2767750a54895a4858a501a0e3e4ea2258029b9857e44690b5b2ff)
(k 6 9 0x5a482f751186a16da01d240347c1c9c1587dd5a881a029b8053703ec5e3b4869d8170d1f414e44b1f5b)))))))
(br 130
(br 196
(br 152
(k 6 9 0xa4113d010f4069e9ba189eebf4085f37008b3269b806fd03d61211c08f58fe945d4350b8eb3d01d90232ac14b87604845bc013debbf03)
(br 112
(k 7 11 0x61eba8788e206b74027a1ee004f6040f43c5d40f70b2ac170336205f59a2e9be7e944c8b84aa7dbc4c0437206ac360c3dd19bc6e8a21afa37e69e8166f02ca21ae32e6e82a0d6ea7e80376298514083845bee4268788ca879906eb69343c6add4011d45e2ff87512840f345103ddd1b878ba9ba01817deb)
(br 102
(k 7 10 0xecde2e0f43514114f0f4554a0b62eba1e8a87b1704f013d45061013daf0d005b25b0c201455f97ed951c16f9700d3d011745c0fe7a021a0d4f45514531ec01309e868f62b5e2e87a2a8e02e010f1750a2ca4d0d42e8600beec99a08978df8439905c02112f5b6feb)
(k 6 11 0xe86134020e5dab0caea034dc0e8600594308116f3080df838bb3732c653d010d09026809e8683d406a6b7887b226800b783d4f59606acbdc05fb0f98f8a948d972f7015b0b))))
(br 190
(br 116
(k 5 7 0xb6096f7b0701c0f10105a126e1a6e82ff875127)
(br 96
(k 6 9 0x15650162d17031130b0107026054ebed3111010dea2151703043a10c47ecc20fdbf838153f818b8060b010d)
(br 216
(k 7 12 0x2c248deb50c618582a49ad1c6027f07c446fc0c034dd568606f114d058082a2e07b20382c49ad07d8c2ad273ad4a008d4710daf0d413010bbf866bf88fe53fe5f6d90022635c30f06202171c4d4440d442d3690c92001070697b87888d0d2dab0044dab2781)
(k 7 12 0x2b44d0682aca1e3564900d6503536ac26d58caea02005b50e164e0dd5607d88a18151701b8a020042c3c378085c440c4903ec24150e22e012bc1c340c1841d0e4e492ff0d16f0a818781f622a2219240043c45a0e07aca1e21b560013d6503d536ac00b6a1c2c755127819f))))
(br 184
(k 8 13 0x1162f74a828cbc59398200216b65ee2716c3e22d80e1151c1036f02f00d6c7c65582a6002b6fec10dd3fa4ca8f88279f16e54512d97bc183700978010b0012fbf09a0b01d9038b00e06a200e0216b72e1a0126693d82d1032f9f02405cbf0c1705ec84f010b87c404c042e5e309c602171fd97bf030bd262c098085c304f4309ecb8386ada58860310c0d00a488603d98b02c498b5b2d)
(br 200
(k 8 11 0x2ec1c355d02ea20605e8c376edd4a3d64e5d969d64096cb74c6f374f41380cbed5b16139260406ba8fcd5a6ea649eec0381a02160b80e1a06b72a0b8251d31468279709e04f439c34f4171d0bdecd7406ae4512ac01490d1ff2f7001492f0eba2b951032a44380c1c5c28928a281070d0223a1301276f1d4861e848015a844bca2061f6248137600801e746813723a49812d9f)
(k 7 12 0x127019e86966ba0f4dfd612f3c0a834f403315b01b5a4b0f5324f772bde2192400435260443bb0c5a6b610eef440196cc47f8d0c4432d8ab5821e045c023a156f01a014921887b20081243150d40293020d61a011524ade981203a1ad76a2ad0c0109019243cc03092d9030b0f012048081eb563a00a4c0cf83703ab50c12032f98b2d)))))
(br 162
(br 169
(k 7 10 0x340680bf80112435ad6f3e04809351ac042c3bef00bb94906b72125c81cff28975b06a120300135090166a920b83bb50780819786a029e8ea0901bb9f9109f3e01e52c21716e133b01004d41d808692eed037808ecba78b603f24043b65b7058b71)
(br 157
(k 7 10 0x1e8bb950b3079ae6cf82a656ec34094a846099f353d911025b0f204d4028780a0d030121b760ca090f36b03f34d67cb40172e1a0589014249baac1705e556c360c0d39c5c0a060b8143c19a30cbe88cdc90b8f88497892231fcc7058165c262c07918da6109813571)
(k 7 12 0x34e440223b2a0e87a0dbc760a0114d030743e74091bc9a064191607ce2d878b81187a0dbc0f2916c5b90c08039f00ffe6979196e560c07db88111e88816595cd1f13b012ac1202200c58e9781876955b0571)))
(br 170
(br 157
(k 7 10 0x1c26062b6810739c1e524a02c0f418559c0f8107a90076f1d05b3703928a60c91338a8b8710a9487108c133e5e0a47aa389670a5120302abe1eb66e388e2151eafb87ba60e0a08c05097110c05e8818669ee88df22118062309712f9f0121619b06da063691b3809150da1219c2594c40a337452a673dbb35)
(br 163
(k 8 12 0xe9d15292ea304e03974ab04f59c056013d03cae883e200d025b0595710a32b230ac0c28cac8c1d0305004e24ecefe01c024f24d28062dc04cd07002079f2d81cab880798089e0e46009381283dc12e33e0941c1d0195024af4a83cc040703cc04965c0d9dbc0107aec08c07772a0012f230f01e0723bb01cfe880beecac1e128112f0f01231381e0f3749ec57887d623caf78881b38a807e9adaec21a040782a59f2d)
(k 7 10 0x15acc676f00797958049c9d0700b805bcbe7c0b805bd9c0c219580443ab0486f670305711bb2207a8a4b40ac4b062ede0060ede2cdc4cf4620ce2957f05bd3b32ccaf1437038e5bcf4140aeec038aeed3ed7a29105b0715c18232bbb016561e0385c292b0367157b)))
(br 210
(br 82
(br 96
(k 6 12 0x6e9e80ba3e63f36517b5030705d0dcd0760a7ad20b8143c0f03f6dd7b374c41d2401842050f3101)
(br 102
(k 7 12 0x9f01a088283837c197c8b8048f3600a1e111763ce2cb51740a1e11e5711122b20d2e0eca0e808459f6405056928e1a85f20a1e1c4445c7d38809786a1a8781a350343fc06a870c7ec1c7b2b40eca111c4ba5f22e379c48e7d0151)
(k 7 11 0x8105fe418fac095d480ba8802be87bc0838ac3c3e9c4bc04d7ec674fb2f2d47d47d0f7810106501604d44087b838a541c095d49a50c32a2dc4712f0e257021d40d02c095844b2881892b3101670f9026471c4054c44bd9a438c49a804343d968839b389235aa21a8340f01810749)))
(br 190
(k 7 10 0x37430bdc810fbab0f6310707c4341d1e80f2503cf4bdc140d0f416b40d915b0d40e371761ee5b1f5fc22810100530a043dc1c6f70cedee3f34087b8087918175b05f22ea217cdd810f280e3a62021a87a0a0e8b805fc008176417308156c309fca2c5f2a21e0e20217511103)
(k 7 11 0x1d756e441d802111d670441197710316c0f1b8040f00ad91c780105f26e1c62c04bc2f9bb006048c0765d9c11bb030c4ba0380d9ce24b81abb22b72a1e9c45b17c9c406816ac0e110d40dab0760a0d073d672f70055d1886a053d670301c077b9143)))
(br 218
(br 190
(k 7 11 0x16c488e9a97e0b8fe5440c0d05c0a1fa212446281c688c1a3b762d8a26a028c4b306bd91eecbfc01b392223002fa10a381a880f105068e56cdd0286db931244060d7b08cdd8d375ec1197c82be8910f1014050f15f81a189d0347bb7f0022881988885ddc96835a914c57760286b1a5d97cc4048c549c8218d350fb81)
(br 196
(k 8 11 0x5dbb176de478f00a0d3b1a87b768601e340d03bd80a1eae9a81a05015eccd5dbb9100e0163462027663804d47b0ac14375dbb2301a7a2e9a80700e3886be0382605108097e04ec3ec0b8d5743d8fd8de15cb47218020a82be85f61a8040fd2f1005f5e41d11cf6542f2f8172fbf437f0219d802053dbf0fd07b3b034f5e544189ef340500434f4740681dec56d42ed0c6f47311103)
(k 8 13 0x3d2896c2307d8b79439696b40bb05018fa52306f5cbfb36ecb4be40fb0187a0eaee885d06a9e17602fa3ade462e81d2f0becb979516f0311b666f0025e5480604f43ee9433476ecb9812d0035dbdb78cd350181700e6ddc68391a80cbc391a80d442386abb9a6e815f6ecf6467c069ebbc0e97c82edd9fd9e977de460a663de669746698f7dd818ba02854cd3fb0ba4ff3fbe52d805069fd86a055dbb3d9195)))
(br 76
(k 7 9 0x6d054da06854042cbb01db4c206854048c014f744ce0c26d8d359b07a1de5a50fb1ce26cd796e4390043521e5d30daab00e18a9234048ee577160099a30806e47422d581ff8d0121a52d)
(br 116
(k 6 9 0x1ecacb81b382301aed2846039b09e3ecbd192ef65d910ac0d650fa2ee68eda8029e8e8355d910facd1da50f32d)
(br 86
(k 6 10 0x921a651867a7b070789375a0ba6bcaa523137561c8387a9b1d8e40400e3984625d350fb071cb3e8080d308f986748cb80d010bed844880a7df2bc8010b97d9fcda9ca1bc4c71319b1103)
(k 7 12 0x8c1f66a89156470f111efc0c911183ec15e3865028915997a9668b8eda1e48c1f6026a08af21f62389e54ff1a46e0580a1308e3808027200803225d0494fb05cb8683ee241bc013d2f108dc4141f6349846e66925b574d41711c137d01054175c6fc5c0ebe88e164888d7ef206b880da867489c404151711032f))))))))))
(br 171
(br 96
(br 162
(br 147
(k 6 11 0x1ac423b3042ea347a6f1f8b116199ebfe9968d63b04f2d0e8f81f1d6b1dc5b885d026ecd6359df0a0835ae8c4199e8fe98b70e9d83f5c117ba5dac131f71bd)
(k 7 11 0x1f20d847a19984c4610b878820943f4b57a0a00784710e83871e29aef5741ac3bbe41e117a660fa4aea3830b5c3dac0f710155c96741dc7b84715e8e9a5062623847e103d767423818060ec20476985efc6802f16f74cc43d1d83b3f141e10778205efab805e28181e91a044cec6bc78bcbe0b0f710121))
(br 102
(br 130
(k 7 13 0x6f0b6d0105e1bd045ad34d85a4ac8982f4d264c24c8bf2c9917a6ac93230a8879280fc229b435a134b233419902b4200855645a8699858c21fb5107134ba2341cba250d0dea2260a8152e97aa0888b8016b8e89b157b02ab2ba110546151198664d499d47)
(br 178
(k 6 9 0x985a4e99684160928d30fd5296ae8411688f4a62420848e020bb8a8e921ac820a07ae92ce83dcbb389d5d01c8e0f7b8b15)
(k 8 11 0x42f72d749410de8ce4a861284a1a20c4cf65ea6f9b1642e02f6a0f4203f61a33070f6b21099a3a488e13010b09400f1a8492e22385c0c45c0a221892b3a180d8d188648950d641bc950c5c1ebb3e0445c1fb9f8213105d76d41c08ac8042e8fd6411170fc06d44c17045643144564111702a222c8980da8cd1c2d042eb390407ec5d767c02813c3c67c059767255d3da18088bae867597b0bb1)))
(br 182
(k 7 14 0xbb1f623481a9201cc51a7b01dc4078123974cc760cd66c90746621013105d743c2c0681abb3e3d81086cf97694cc76bb090935a02adfa1f359810021a2eeb80d33070949200834c42ab31e1775c4086838935a120097a0103f765db835ec556413490b1f)
(br 92
(br 154
(k 7 11 0x341e04372cae8070980b5813591b46e19d4c4c040ce0302056d5857c1cec010490b5d23d8447c388d0ecea643403020e66174220a1857c12068c2031e0f7603d4427a1110e0e532ea48b7cf0dd0eb7df02e3e22e9aee50437b8ba1ee26ee6047c4822d4be5d9c54732d51e3a0507421410866c3735ef8a8262153010f)
(k 7 10 0x2e87cf85d9f2ec810f8fb106e1eae128051e0045d0f7133883133d801308390cde08259d03c02426f8aabaf8015dcd833015dc78480fdc34cc876d07174133d9d88107330ba2706b2015b4831983906260203d4260221e045301330133f7018f0f0b))
(br 82
(br 111
(k 7 11 0x4c690384c11099c436c684e070c1300de5e120c6e39d80fda4348410a68391ccc19c1c1a7f0603fe3d6a1fb998140fc4d682df33f08a878260cd433a0b88838111e879363fd08a38a8cb3d0cd6acb1d076341fad4b51d59130d1f)
(k 7 10 0x5b70461c31cc7189fb9986a483887050ba66176250692bd0d6f62a1ad21ee048e5d11c4703c0b14cc050444c0d7b3b034ba1e822822706098660abd90626870706615174f77a0e0eaf4bd208e72f5cb2f4836a92261a3eb208811c95305c660885c676e870711a66bd0ccf4220a0cedc33875d01e6ce570d635dca0b7c03dc7c52e5eecfc25d3749b7b1f150f))
(br 72
(k 8 12 0x3d860c7f087ebe0555cbc7b22d4c2a3eb21e8c47e6f26c558217d1fc21f87070ec69d2b06c4114115c541470d2821e1412b815109ecd8682fa1d88133e9b02ab24eb050e0e20ae8f86b1d1e90536055367f5b78b6980a1eaed2f097b83be10ba823e07e6c3d8a974e105df04a0a5d410f302a055677c7c0a8177f84070297aba836e2e8591f811749402cd9ee08e10fcd97a25410d4f3)
(br 62
(k 7 12 0x5d1ea190737820f46f1e87e80107028c22b7605584ef7c184543e6f842ee0b7c01decec0082b93c260c787a0d9ec4bd1c47a0859ef50d36091c45f43b10c3760a875ac0f5847c4ec11c56ec0b8ab587c66c0d21a075f1d0782a1dbb01e07349d85d23d1eec1e2a3e2ce028349de383ad61e87a3a0e8f4858434215da5e12f7)
(k 7 11 0xbab31e0049282035269784810ddae03402bd3307009f0a4d289282bd598f04a1a0691ecb0107511f01a052ecfac402dd835976e43c5d23dda081a5da5e10024907eb8f6130545e89996f693ae0577d4abda1591f2f))))))))
(br 116
(br 154
(br 92
(k 6 9 0x2a0e85415ec210b9b83a0d08882136be6e1a150bf8e8f532101185921840d812ff3318402c909a6115375f0c3920d56c782bcb0145601810907)
(k 7 12 0x221b6b4d4026f86e2b015b4bdc0dc540506979e88110789581a1110454dd3ceb4210dc1080a086a58689e8be4d1157b0144447370093ba856034aeb40350f0221e06b4cc024ea20177c07015b419d7c34dcbdc1028fb7076d034ac07ec3dc1c415d069bd686e2103a692b1bc3a3d370d00e01210ac4d370d414b09))
(br 178
(k 7 11 0x345d4a22a0b20e177459eea865a10821c108745d52c17442eb9a05d1f10f175174012181d10434a2e8847c704518b2706d1b9aae8760bcac6e2af6054d412ca7525e0242462341c1e9a82a0aba1d855ec012103)
(br 130
(k 6 8 0x2eeb96400896126e1a4d8432f711165ec3d9585a8612cdc3d3d9584868390e6eb68dc3d9582f93def85f2830f320380ec206b741101875127)
(k 7 11 0x8c0601e02432f174627b7904262056f2f62a4e4385911431ede40d0402ade36d79aae88f077b10c432f1edd49c047cb5d3dcbbc819e08cb4702cbaea181d8846032585d8701835238f00601a1d65ed0c5f81848462e8070f77b271ec0de496825f20378f0ae048c7b03099b))))
(br 86
(br 102
(br 178
(k 6 7 0x7b03494760085da5472101c530f0847f470104c7f47490ff963fa68175d09f16a61e4b3a038ba5335928419d4701c250f7b15)
(br 130
(k 7 12 0x5f66f7174de7e73ebd01d97bf6cb381ae203c56479d0acd8312e9ec941301044265d170a622133d82eba1e0983db7cad50e4e4a069ec220e3d8443dbc1860e9a0f11044a6260a83decac112e8f62a03d4c2683ee4fcba719d4741)
(br 194
(k 7 11 0x3d92e3d83e2dc42e9bcfcd6a1845d472fb0911c627b094342a0b84a1eaf23ae82e0f044f63e23d826c20a87e18227b03c5ea08df9287fb7bccf8f61301cac616f2fc4d0be29ac70547ed3e70c39573967f21fe2c9fb91f32fb479b0223789808223789871b53785f2112f55d171ec010d088220abd95838920bc484260207f3a17c902a0217b511470b)
(k 6 9 0x17d8131281c34baf20a9be6c1700934c2174bd4256f0f03c1a3d845be6c0df6a26020de4e2608ae8b9060fcf24711fe19583892108093a1711470bc1))))
(br 112
(br 130
(k 6 9 0x3c611872440ab4cc340f667025fead870701304c45b5d413fc7e74a4a098579d256104c230e0de4b4a0fb6d2f01)
(k 8 12 0x10792da871997f8381e02224da239983c04174de4b3f5601ea5f20e16234042f918c480b4f808797a08069dc49a28b331163ea2f0f04c9d32735564e83fe6da9080c4956010f274010ff80e01cd2133a55700d1fde50f68d1f101ee50400a08940943504ee24b92e5043be5331cdbe43dc88b10f325d37cf8fe87e62fb941172a66ebff2878613fc489dc90f0949d43c090f5a6619868330d01a5e1))
(br 152
(k 7 12 0xba3d8e8f5bec102c8609044ab01ac247018d03ba90383cad56f65d9f4101c158381a02123e094d20f7b1a99a0d070840417c7c77c1d8f883b1f15fc10d4011ff1ec6b9a108957e2c7b102077b069e86121010fcd9a699023e28b5f25a5ab57)
(br 92
(k 7 10 0x225b5740abd95d481297854ac708a9761c3c359283c359284ab544898690e38485b46125067e13b4189867e1384ae5e1ea60200881330af242c07bca099240999e40d008765e610b36947d4beae4d879331acf848ba492f80240b245f0961330cc99c11023ea4097fc390279010fe107)
(k 7 11 0x2571ab794105d49d7038f9c2572e83e1a30c240e2c22b091f2f7070f11c3567087c3c0fa481aa0f0d5ae8922a44bc3561a0bcf8486493848649c932c862b87dbc494712786dc2bb85fc0f56f0412f3e11505d761c20786ac921a0f5a0c9072bad01c34869586a0683d6807c4c34045d352f490b)))))
(br 76
(br 111
(br 90
(k 7 11 0x660e62084338d9f0447c3ec0703b3d469987a20b95ac94342618883c2429604b891f317e86a42da03d41a0e3881a07dc6cfb849f4b21330b234250844f8419cef857c21891a8073101c3f76d8d3323)
(br 92
(k 8 11 0xc901e7ee893300f4b1fd0cc2c1110cd837c3c847c55c108cc7c4cfc2be1986f9f0f0840f4189a580fadac485fb0fada8781e66160cf9414c3c3f13b1f10cc299087dca08330d37d2f0cc8051106ada18c4908b53b08267b58313042623d0e149896b2348d571054a0ab3f09d9281507a574b21250a64352054a762044142a534108242104844d2e3c2103d5bc2f4e38a429605061059d384ae42a619c83c25715b50f2f)
(br 112
(k 7 14 0x1281107ce36840bb5873682b070bc1fe248163e7430e2bb84214685b6e19c63697e84ea080be31db51284a133bbf1c3320c494265e92708aee1a5218902a4390d09b40590f180878dafc3325aa84bd243c4b04442130b83031214b01eac30703d1c8d11ecc3f7af1059c2f123bab0c842ccc02d434234a5e924a9a1654226560767a4a0f5284461c253303d473116d1f)
(k 7 10 0x16803e2eb4a42ae1f60cc84269619813c30cc1302c4bab68583e03fc2b20d2f07cb406cfb8406b4d1f250d2f4b027ae1523eb120fe311c1e1fb83998261501fb5130d03e8e0d20c852cbc2d24e10e107335f05603a68f8788ae134da1e23e5a0a55f21570fb0d64a0f9129933066624a1a039083a21134bab))))
(br 101
(br 108
(k 6 11 0x1d3441e4eb9d42bbc897c21f227ce2ad168331f50f993d881e35028840f134b12f842d03d49c963f1e0d40a960fb09)
(br 117
(k 7 11 0x58b88884232180a610906266232243e860f8d47b33090f7b702c3146974242c57ae2f60bfc3ea162e84d29991a218e1530b04bd9d8123f9207b53331f5385241f0f78210a9b1ccc17f9991858350b05c7c0bad431842e3d9983a3d998ba42df631cfdc9a469745c3f7330cc8c5a4bb90987)
(k 7 10 0x298231647c7417106b2de0fc4c31175305c3ec440fb03c3eb203e47466224bcea13c39d82bd9580f911809310fb210740e988827e1f622058e105ba87c81654979181f43113ae750f9d908d66049261f1c091d40f9548ce2409230b03c49891fbd5d35)))
(br 121
(k 7 12 0xd71987bdb89f923eb2862721c3863c1f50bc9334903abd998257b1f590496aa507817063327066161425e163e925602c568bd747d641203ee740fb210c25682ccdd5743e45921c1c875d4935)
(k 7 10 0x10e1e08c3cd407bd80d0f913002c4bdd483c4b07d87c92958152c815ec352112d1e0f8788783b17a3d591f0d1652c4eac4323c3f56218156f70d5826dc231eccf2403c5cb2222cbd8861c4c938241ec3ab23e07712e33d33ab0d07))))
(br 66
(br 111
(br 102
(k 7 11 0x38c9a0ad64a3f09a4a2987c6832c74c49434b100a470b2fc923f8204b7e9a0283de46d1c43c2c7103c0a4712b7cfa0888254b388822598cf91607dd2ab9096258a48679f12f9475062c5e4ae045be7c6d32684272383a7f6a168212dc53e572113)
(br 92
(k 7 11 0x2a9a0989584188431b8e0c494e1111093870869284c05116b89094611fe3484225a8444cec0c2ae1f6448e31a96426a01444422d47e1627062095c4102c75bc0ece8280ef0a3c4a222bb8674e12b90a985ca086b9767e11501f120f08767f5703a26a971214b0f)
(k 7 10 0xaeea6381310e391e246d350b026238a8892120c595a8f898681f07a383471214b0b490a53397bf0a7c6d1b71d12350f8581631e367c3e1f60697c31e34842676071b90b6b909a93abd04a1bbe3e961203f7e9a0797e3f0e03cac07d0c383a216d0b10e6dc31c22312509b47dd411619c257258aefe1286c49c20ec7935ae1e1f4927)))
(br 121
(br 102
(k 7 10 0xd709642154d21c0acea68579d2b490749207e22166ada3089a0f15d3e933bc6007e4f1997ae4aba0582a9a299778e741c574a6821c506fc445c3d97c92407e19977fae2b892151f4d124ae0fdb26c42f932444bf2507ec313de4a4a0a187b150ba15b564a48ce7120d5e71c13153e6741110b59)
(k 6 9 0x1f430fb0275c0fa490d6449079380fb830221f63dac8f8240f83e96150b4913b424928450e18587939584904a58ae1f62b40f90b4308f4936d686d490b095d35))
(br 91
(k 8 11 0x543c03e4d2961ada4344c34868d2250fb025691f078abd82a05112b03ec2a2367494157b0982b92ce82af6418882825d70427a5294bae93127082aaebe830947c34dc048e2920fb0a9080f90fb113501f87d854445c0abd96243a08882882259fa867c120a18ce18a347b6b04ef6de833e2fc93823e0a9ac0fb0abd85f25b58ff1b3a1390ab9283a41104aefe0e282570fac8682c88a0a0dbcbd208420f65cd19f1d714b1303)
(k 7 11 0x1f5d07c4d521720c1409c4c3117110141f0fb7b2b14f74208898e236ba584f84988443ec0a0448c05a1ec8464904e381243182418f2308409692485deae9a84302ccb0fd82c740b831359007a0b788816d75d350120272c9574105743c1d311117025835d0503))))
(br 196
(br 111
(k 7 13 0xdaea10506da1081ea1e661ee164e0f2da165f15cc901c1e66161ee07847ad57ec3c2dc3324600718b1a6b254f9d0aab8bf1f04a1a078884de4110985a0827620607c240f8487d83e9927031412bb85e45725f857c0de62f28f9f02621c72ff08491a7f81084cec6a16ab02682b12b8ea3e7187cbe1e17ec423df8fa68470f038344708e836a368f888591d130b03d9)
(br 91
(k 7 11 0xe1232fc3e4e13d581f2f71641f2161b9648c2fab8223e1f60f816348947c3c49dd40383e1a5ee0b015dcdfa087c3ec2450a64bebf62313ec10b28e823e62c507821e2ea06f11128ee0ac427c243e4a45916c16f1141bf17e5f85a08751fefc942aae08856c47f409de81a7a1bec43e4a588590fb165bd04447b15d903)
(k 7 11 0xf87d835d90b43048ea0b271820567ec482ea60819ae8567ec45c84a0df835e303f9665a182c5c20ba81fcb4305acec8183c87b81f603d94323caee10ae32c95040de48c0fb10635792320c184f43c47c9c7b2b8f64190576c43e06ea0466a0449c1c3dc1a9e86a22ea023ad50765646cda9b3922e220616014bdc162e41c8c0d4bed043ec0b03096d)))
(br 206
(br 154
(k 7 10 0x2992c042c4bab01ee1692026b4490d4252c4780a2412c06643cbe460461e4d44cc93a7f8920335f97ab4b0ac7501035242c01e030e07a6cc86499838db0e2b03dd86618780f0f733010b2704f326d17c660797c3dc1d1983f0d499901231fd)
(br 162
(k 6 9 0x1e475d00c176f4fd42b0840c21010b1fdd305f23d0b048060580c00c3cc043634d35c98812475d2d9f)
(k 7 14 0x1740ce21740247039f08c0601a6af8168383524213d8e222015ec0f917aaeb687111108087111470301a5d49124560397a83e4133d8149f5d6d2bc1f202315642e07d808ba928e060ba5f24e06a48028887e26463f8fc07a87b80fb6fdc30f270100f424901cbd4560f905c0a4faeb683f8fdabc444207c898089d01248da171147031fd410b26c2d18eda010fb9f09)))
(br 216
(br 56
(br 102
(k 7 11 0x3c90c0c504ba6a0ba5ea222e2e8285879e304f5c1e0884c2c0415de78c794ceb8d71f431642b4900871c102e599b38a08885a387b0b044f64335822054466d1c7b08b8a088dc7238be0b714b05442129240b4111c847b155f506b251083d7cdd5c1305444f61257d4ac0abd82a22de08a741115471f4d)
(k 6 8 0x1a8ac47870770e6d010b5581fad26426b8c7a586a0695813d70e2d70f99010b490354185a081f65f571745a1b8da0e35d1d66dc250d1f43))
(br 111
(k 7 11 0x3d07843f0e107878c9e641987d049613e5a96005e371790714737a68fa08262104c436aaf7e060261103bf00f332711c4e0799a487b808b68cebc09ab87c8135711a1a238884d040f0c2c54cc8260884c3dc2c00f218d2d9f17c8262643c85c52c108781e16648bec30dadf8211fb79035723)
(br 91
(k 7 11 0x11d68460e21847326e70d58862355e49322483e875a1385c384910cdeb5561a11e347b08b78f6378882a11479b0277e5f23d845c4150c45f27102af6116f411ecb47c31634d73a15084261e6085040d3b084b47b108ada93a21084543d5c2fb03c3f6239bd680996cf918ae04c4225b571bf4b03)
(k 7 9 0x9c16669206b6f5a862182a110b8710e2e2b57eae1082f7e97c62b49dbf1f03f77ead570955a994b059981846088d42315e486ed79749c470e160be48c3e0ec436a0f5703c17234b01411170b036d))))
(k 7 11 0x41ad1692e3c073241a5607f5c0f99010b4901e2ad16d88da1aa48584b8583ef7c159b125046b83524b47d0c793a83e861a8142e166ba64790fba83c211727137a088808b7a0898580811b107f3a2962cb243d84dbc5eb6a160b42b360be44cf611411f4d2c41657084b40a8f82a1736086bb6202b6a9217a238c04220a97c83e15b2415b50b49414703)))))))))
(br 121
(br 155
(br 196
(br 102
(br 153
(k 6 10 0x145026546f0ff3bc2d042bd2bde2b626200b45010b8f89a0f2028a9e0ff14c2d063473c8907821f02ca64a8ad881e07e9b84d4526c970b5943413f)
(k 7 11 0x2e9fca60de34199bae9620b53c5001530aa0ac45357ef005c680acdfcb35d0c417144043d4e240de68bf8fc80854740f03c167ea656167645f6bf2897eae10f64cb26df8f8b60adfd8807ccbc54466ca365643f33150c4a68d010b07196663c87cdd4e327d44bec530c23a53336cd740129c684305a080b5d9f7112a975ca089a43eb3fbf09))
(k 8 14 0xb776a601d0c7c03deed94bb07091bca61541d88b601d0c7c1f0e854ba518041c24bdc0910c2efad3ee16507e6abb0709bf0011f07eed94bb59750cc1e04dd80ffae3c1c7d6e445901f2f3a906298f8cd6d64ac0cd6edd220e198651f01ccc24084541788f985fa1ee0e661fd642a0f9a841c7d6c042c01ccc40ac8ea563e861f61980438a890387b859980833750cd0cdc3c8bd0d323a90633810b2b27))
(br 206
(br 154
(k 6 9 0x564e0eacd741b804847eb32f46b4a808ea58d601c240f011d1640e03de9fc88146f402b61e0a2024e01c6b0b015b01c24ccbd05633ad09bb53)
(k 7 12 0x1e7e2b4ea32ece4844c451aecf8184e088bb3e00846540cbc07e8d3301066113f2b2700e02b6314fc3f6504392039f8087e222e8fc1983b283f88724c4ef039f8085331468fc45040c2c1371a3f910702d743114e6c0dd765536821c566bb3e06121aaccb3e70b3778483a20884091def039531007809389701104440c135140c66bb09953f4b))
(br 191
(br 154
(k 6 10 0x72b61c8125ee910e56c0e524ac211c80858a974448dc0f97958d5257614cbdc1602ccc17958fc8adac86b53013766e0f808d52c990a2668901176a67f0543a53392b27)
(br 178
(k 7 9 0x6b29866bb370210b330f808a25b02c05c0e29987c48a8dd8381f6288382103a4859a85dcd1771429cd8a7960067c2c3cc1f9698910fdeb002962883e09f94a69b3d4ab6bb1d651e087e89221a51f17f03)
(br 226
(k 7 13 0x180e0881c884b03072a3070096f392b2ff00bc5644ede72561c8080096266de7252892823a0f021642b461040c00c85252dc444c40b0383ec00ce4040902e040111076f8d009e04cc7481710716c8609375d)
(k 7 11 0xe3500c44fc3e01a0401989756ec40397b831576456ec401ad87c25ce5bcba17825c823160251606ba0447c64504038886eba01a040086a5e920881c5916c15b314b711d63fdd8180188c58033f4583f075bc10b01c0055aa25b072f70b2b6160fb0fc115b06f49118b031f9b))))
(br 102
(k 7 13 0x1bd341e67f08830b88096f079cfe58248fd97e42ffdacfb8858411de75d27c458fcd93e3fcda0c6817198e202bf28946897de054d4021e60714b21010e2ba6f39074617107b505cb1258082e02624045ea6d8ab38933eb04989469991a0392fe0a8fe15170fe2e3890634420222623acb1d34ac88964ad8b05c410c16e2b68218216b6bb9b3f)
(br 117
(k 7 13 0x93021101270a4c681249e70ff0b26224f08a83a46b78960fdd7fc628d0b711c40bc67c2616316f016e31b2e188099b70c6bf9988670a8891514084b083a9b0727fe30fe66426207d44120f888de718100b5b1f7f8d010243e26c4b711f13320c3ea205a0c0b30816023eb677a44099bbb3f)
(k 8 13 0x2e04cc0599a4886c2ba384ad2b4712f10b5d496505e9265a182f490bd0c2d640cc709c4bc7d248f41922711f5b4b00fa697a4896258fadac81f5b03e9612ca06f2f125c09988912cce04240fe23fc65e708a9061149a39f1978fa5a4827e998732f11f59104626ff08a9065e9c47d2d6c2c04262e18949384a2ca097021651332701066b2274680916c12e396e75d2ecfc5b16eb496015ad2584dd96d943327e137))))))
(br 163
(br 149
(br 123
(k 7 10 0x492d0861684eb866162a198168605a48da61095d07d81fdca5fc61792bca16925d89fb300f284a58023a8e3ad2f1fc2aa2ae2b94a4160a880e119f0040708e0f2858ed5f8bd343bed59233e50b4b2ec7fe52092c4b1e8745a719f0903)
(br 111
(k 7 10 0x2d99c2c3327016b605998a8e501d6c2c5b092d07d88f269ca129201d4d2f4916a0ec7a2ad878224f714e5b322c4f6f0201daf1e0b5b334b394a20a978a2897781d5c0707e82221627cbc243a96a330be50e5254d05ec96a256b80b490912a3bc65e2289392134bc176a335b4b03)
(k 6 10 0x768575ecc09258922bf6857eb3d02f95fc09d70b4e4cc490245104e480951036101249c91c80ba112c1627810481640a5a4db80b65249865109033307)))
(br 153
(k 6 10 0x1c43881b3938219f887da228b818d574171e80371ed4b01f2b430fe8a4f28825671fa08187d8020966c0c4d9f80b81caf7db97609a5925411156a25b1036715)
(br 133
(br 102
(k 7 12 0x5ae198cb3d012503f12a08cebc2d0fd17009452880815b3d8ac82dbf0120212b362514a22e2db940b58b399bf82b38d139a144ac95fc7ed7027eb2c7e5d25607163d712fe2deb99f6866b24cc1c2c9f8de533f8b805f28fe944ccac048b86f2554c5fbc09edd704a5616f788d3307033efb74b011d)
(k 7 10 0x2c7240bed324747f4900ec08f8c98133430756d640e85b2d0383efb47c21ac81c326042c9ccc590e84e0fb00b49812ded392b09402cb56c7c025ae5bda721382ddb8ea584b0f90fb04b098123c3f70b5b2d3301))
(k 7 14 0xe40ff1988600c879bae33591946bc7b69aeb27499bf8ca6b8a27504b0b68614310c43bdd75903aa04176a2fb19e3ef7a465049279ccc742ce889203049ce8270dedb875048ea09036167153504a663902484b93d2fe6633467b37f17890122e1d0aeb8d700c556464de9622882c921ee77f1d39224db8e84c82c0b5b0fb7153307092160902c1f6059384a1503672b7b))))
(br 167
(br 145
(k 7 15 0x4d07ec094cea65e3ae20a6c416711590ef03c702684bba903e1e6488beacb0f3c51df62570ef2f4302f10f71fb50ad8fdb8b61d7bc2206ceb26e1981ce1ee811f5ddba1962e105a918f1f01de2daf2f1658f87bdb8e42d6c7d15eec0b672643f67385ad81ac8383f8954c3cc831380ecc5ae2b9c9e0eb96b20b2fd03fbf06726689ea6ef128b7062d4b3b25fc18eabf2503672b)
(br 157
(k 7 12 0xb11592a40cf2edd661159371c20b59071bcae2b859cb05cfb84030fd9185c26fbd04305822073f6205b5a92031f708b507fb084f380b2883e7513ccbd0c13be2ed66444a8f81291e1bd3d0e79105a184fb84eb22c2120881706289d40ff0961036735)
(br 153
(k 7 11 0xb73615aec159643d76cea626d340f1053606b23bd6c3e24dc1809be911cf2a4f3414d9a803b1048ad959caecdf19745226bc2012720300c7c7c66fb4268180f0b1360bb91d3df2a06821a84e9a0b254e94aa692a16060187d88158388a069a2540c2c5b0f1f673f)
(k 6 9 0x7aec066e070e412c26ecdea41e83d2c25998482f15d45340c032095cfca91538a3e2c718eb61e639cf080843d727c0c01a095edc090fa96067a02c3e451490cf663d09e135))))
(br 175
(br 149
(k 5 9 0x2ec39070e58aef024160e0882d8cf8794ce0f221983e4e5030fb01)
(br 153
(br 119
(k 6 9 0x1e96b61656c124337106960fb01706a656398b1914f0bb924d2ed65048300b590fb410ba9f62ce03ed04834be51642fae4f3a6c4b4ded03)
(k 7 12 0x3ec0183d140fb2b37b981e82e0d7aba07db484d82c3edb7b46507d9744db849635cbca3835a07d92e04493b6044160a88baad0ac1e2fdd1e50b6d122ba0fb04f9560ae92cf405825741f6748bf52f9515ccd435043674103016371dace86062453ddb77627083c433516dca06708eac532a0ddb988225f2806b116dca670b4f12c011796c6f670bed8359))
(k 7 13 0x3ecac2d8f9229b0b59ed00f8380d679c59025cc0fb815d83a735115a032f00d2c1238af42dc3ca284a204a7f3b38fe2ddfc9f62198b36e3a3958221ef92c128ae67a6aba15856090315b464920d465dd09ca926e1343f63a248fc80b83a11421fb05ad97686034f07083c9018599ce105e2a10b1f3d2b597b)))
(br 123
(br 157
(k 7 11 0xc133074330b9f1443c02d6404998eb3f380bc50d679c7f479ce4b833304b451d12dcd84f44f96812e1bd074e6bdc51c271bde900c960e61d9fe7090099fcd1c6f42cbde1e52f59c25bf812cd096126e2b5037a12d1512fe66420132abd4b733db3)
(k 7 12 0x8d0ff738b202e624892960fb07ec46afab3534517d1f48d4d370303d0b496911a0e378067a960fb6d0171ae159ed17a19bf84935c2787952c135c212009c7e570a48593e4f97c81a5816088187d801a6b8c11e78d07ed21))
(k 6 9 0xd703768722dc0c0304f383cdd7439024dc56f6384ac9b591cc732b02f912a9818bbd8845901e4b9221824dc73a95db3))))))
(br 116
(br 196
(br 102
(br 145
(k 6 9 0x44b1310ec342c8ac2be729a085f592fcaec4543b05617df564447441056222f83d88a82841110099548888ea0c01eee729bc83a08a82f838a85e5f0ec95537911b117)
(k 7 12 0x468aeb13f0703f09070d03d1d208241c3d0aeb11eb28b16f372f106591d8bc96abe0e1b994623d2c437f59046f0a9f67c772c24d42768c2afa368480aab97a8431d5882a659f4767c257dc890f9055d02a6210454de7e0e8cbb1155d035e75d02a0772ccaba12622e1f50416415cba54fdf4bec42fd06553e0be3bd6b11c65ebf4143090511))
(br 112
(k 6 10 0x1b81c5403884c404081997b2b150db1a025e0f20e863747ccdd79750840fdd2f5704402a5e56eaf762438bc2e8b2f61ee044831f455ecae06640545dec7bdd751f)
(br 92
(br 154
(k 7 12 0x1e1d0dd4cba02454024202f532b1707e2562af62e81352010d08117bd9024097889585a9f54c2d54cbc45fbe89087537d408490843c089efa3a22020a078982c9439021d204c27a1a5fe0041a3a15184843dc015b6dc1e95868fa81010907)
(k 8 12 0x8f071d5d1748411002231a084040e621aae80e2b7b044988090821988567e0a22224226aba0a82a0ac095bd97a081507d15350391e0a7e221121ee8f03dd7c08b687a6e5e6aba02a6ebe2f7bb10f603804857c116020a427b0372f10de24d574bd5c110153b1a005410121102020695839880fc4545d526e0e8822a56f60de211965e3b8e6a03b966a0d79c7a7b6f375d09))
(br 192
(k 7 13 0x394f606a3a9de55d0140503ce9ec0037e0f7070563a0a227e4e83d029a8eaef581d5dc10ba15750ec2a1ee1741a3a1e9ec565c2eba8761743d8b80445bc4743dfac7c055740f8ce8387b81ee5c54bc1ec565c150543dc7c43c56c1ec565c5d374547c5d55c056860a221d4d57416cfc4407157bb1)
(k 7 12 0x22766fdea5f845b9d83fc0020e59116f0123aba048054d3c052e9ef587b3b0e8f70401d0d740343d0743eb3d9d6ba1206812f65d1f02b1500ba8113b0f63e5d15528013d97090532101000a7828e80e7622069e85d1f1155be12f7)))))
(br 181
(br 154
(k 7 10 0x2582a3a92ef574c50482a1de29183e979d41296021846e1bd6ae9a908b213d4bd8024dc548702594c537c8c126e435217b5a0a849b86e612135027df5113cc12a55e9983f5aa8b980211b088f4380f181e2185971e46b20be2ad275121c24cc747f0ff3c19a89962b0084ef9be95bd15070d)
(br 178
(k 7 11 0x3ea861c310708c692d01e61fac11d0370fdd1153501c3d48754851270312f233aa581f4bc8fbc5abaa58280b740dc8c7d0315305740dcbc8c1fb2687feb1fc75f40d2cd484218ac1d52056e85d05037b)
(br 130
(k 7 12 0x1c2441c556402aea0a849bd494259099331d0acb818998a2c23a48813be776a528b6041d76854268089a66fe579fcd8812b096be48c7ad84c8ac8a189a1988165a58a9588148bbd2c0426541c3421e646d7527dd)
(br 162
(k 7 12 0x2101c0935024688e828880335211020e01466611d0cc05308cc74b574367c04a44d4018ca02121f49a00cbf49a20424af8c2b00df56474144400424066a420048ab2809df1d3f070b2331d5d0d95)
(br 170
(k 6 10 0x1180f440245e461f81e883f0881decaae803a5e46091c65e07a21181c17e8af40e5574140ec16941581c5744a910c1217824acef0305957b)
(br 90
(k 8 12 0x381400c7918865d2d1220d7b1885e8398844bd7b046910506909f88213f8294c1a0ec89f86a1ad286a3abd5d9500a5a3487880c2d1a43c40607abe85b02dfe3d884fc4213f9b0b4054421d7f105030b42a088285a0bdcee305034301506958048c5b02dfe01a5637ad0140c15068179c06958de64169f6d42211c0809f885a06815edac16d48433e81828060883a15377f1355d9f)
(k 5 8 0x6861a40321bd0ba0d215f50859403034bd355d1d9500305219b)))))))
(br 191
(br 154
(k 7 11 0xfcca0ca12961501012ca6e1399452b2918961206e532f3a8252c0484088a821094b35044ea0852c24438a8723a5610e2a38df50e3a220fa2232a1c248c0901d2f7d5b4b2101050fc812f70fc8c4e5d06b1ff1a244384aa59404843f1745c32908e62a07e722a4608dcc26a4dc0907e129627690d)
(br 178
(k 6 9 0x533d4a3b3a0e6ec6912075d01c448280691076501cdd2701f20a064b2f906e6a018cf0fd9107151be3e20185e4f4a08c154c40c5b7c55220bc8d3e5b4b0121)
(br 190
(k 5 10 0x280c84102024603213101481231680e34cf118420603484461081f59f848070d1f)
(k 8 12 0x2e0445f2c0881103091d05002979180a062ec88881191168f805c441e445a5d0bb9a21ad8284805cee44452e340e820c08e868380eba004128242015231382b094bb1d11be945b1620f5a004248c04a19740d0444c42e8145d2d0ba5b3e1203f3715212e93e212e83f458233ef20a062e8894382909ba7181c15e49c2e8496a08dd271f1960480d3419404244103351041444df3c9be7ea9f214b2f9))))
(br 145
(br 117
(k 8 11 0x2a5e9c8aeb16f03e3f6331f89964a18de119de072b620fc0ce7435723c2d01fb3f0f791431f15593346207734e1bd6f1bdc250d79439abd11b22227607ec46093703e26afad8aee1230f07c4615d639286b20868a8222da246ae062a2e012fab6431383b135439a12da1df2a2a1d9c8155758b7818283ba10ec241d1db29c37a16904136be124dad9b83f43591f082df3fe1150d)
(k 7 12 0x328f84309690da7d0761cbe42a0e4ec3915650fab22215c544d09112f2b50ba1a12ca1dbbd3e222e060ae7e1f1502434651742423048ad487d091bc048f9f4ec7eca08b5d0fcca1ad1f1fb3ead83f606659f48c2e9147ed967d09151737))
(br 147
(br 154
(k 7 10 0x1d4480908615b690a209225be2048c24e405943282b535a272595a4b5b1844daf456a48c4d0e6398f9745d944d8a936e60fded4849b8ad653086e65008c37a460e9043f9b03c51f7ab62047e020e8bb7a3f370907)
(k 7 10 0x3a9a0e08a3e268e83ca82a3734832a890c7c1d09079b1959624482761020296092d9f034ad968ca379d099b8d04105c0145005be54741c01258d2008ebbc2484c465838cb2a0c23a0e01c74961f650745a37099f5d))
(br 149
(br 127
(k 7 10 0x13e08804218184a092cc401bac24179189c873e8bf950f91f4e40d0407c8240406965f24e8c392012bd4b01b30543a82446820211de9d85d0937c61c521c5b614b011de103e2a503007922a2596c186d5927d2f2309cc27d030157)
(k 7 12 0x26c68c3c207e3c21e2b993c2c22a0c92328b0f0ce8825707f01574515ce40499802c3c2621c38ac9151c22bb84548c313bdc25718a28ef1d97c95cbde11891a59c2312701a908230f08c4542b988aebde15d35))
(br 153
(k 7 11 0x3b2e800d1655341e7e01d77ca81a580e12cba0796650908a0e3e6201201311d1942a4688c1cef842ee58153f4d27c15410072b62620259784d46f1633a2c45b3280d065454fc6f10e542fd2cae922b9689f8034121d2cbe45b0876fe301e11d05)
(k 7 10 0x76241fb3362431396d1f5430e009e11d31071940ecf9ce2b9628d7ada151d2b240825b4741415368ae5ed8b29882abde135384e1351c26aba38574dc3f1887e61e113e122ea5ac464b0804b609e105079d))))))))
(br 111
(br 196
(br 153
(br 102
(k 7 13 0x3e9c47d0057d2f3feb01d3f9b076540e8130fb2bdbe0cfc2f04378fa1d9bde53c315c674764e9f5bc2e341d3c879256b0241d790fe3a16e2620785f73607bca540f3e854de078b81c2ca7a8b9d9a1299bc4c591f78c142cfd041ac12cab88e24efe038d64a2a620461e4a82c1c544aa0a99fd88539d1051a3d3b00b07dc87d9f83a1d89895bc0f151f)
(br 112
(k 6 10 0x6d3f4487607b8e8783e87d9bcfe0c062760fd143a150f232f0fc1ee09a244511879785d886565a6c7e3d751f426dfb8cc8752b03abf6751f43ddb42c75511f)
(br 92
(k 7 11 0xff9c1e4798a0bc843c08fe81ef20fc163c3114cfec4bcc15f0c4d60c5053e7632814d4241d8539d0a6bee761ab7a0c681a83cbf043882856c4039d86ae263a3c35b56b413101e2a53172379f43de0c6d3505efa1e8220c1e5f827e1614cde0fa7e2a60fb727e23a2a1e0ab5810be80f889909f89ad4ceb1f46b25c71ac7d3f10f153be1)
(k 7 10 0xd43e7082a3e5ee0d43f02160281f9df5ac6fe44310fb3e761f9a820e582cec9b3f1e8f87d848b10747602be87f0834c7c4ef84bdcb101d150f0b24783e39df082a3f221f454412d4fbc20e01cd7c2be8307e0a02c780afa1e09d451f3412741c7d05c3c0f3f151f0b5b))))
(br 149
(br 154
(k 7 13 0x5301eb65ee29b1481dd0a702120681c2f75301d7c6b869981983a987ad8583301a07b501f5cecdd0387adc88448ca893bc5050d63a204ccf465025f46bb56b98b02761a1be7a1e1b9bf6e766b150120f8af8055484ed4b52d57d8502dfe5e9f89d8760a8ef143e9f8c483b0ec7c57a7e20e1e6b5323)
(br 178
(k 6 8 0xb6165f055beef2f2308cb7223585e76288be949c0ecbc8cb36681d9791c5c482f11646be77be070fb)
(br 194
(k 7 11 0x70f3f06b38f78681cc402c68fcc73897dc0fdccd121b5e6212034a71a3f1c689c50a834c4bc3f0fd125e1a8ec63b0988fc243ec07c68fc9931063120e38a461e5e4e034a662cbc680e2db58664e4b81c655eabf15c4c415edf61a53ef09cb60a6461e2999978827142fb9994c0901ebeeaf5bc5073f0b)
(k 6 10 0x1c4621a150079e39aacc771a3d0fb1220bf02761f71a1de1a461d87d98807da4434ecffac5597ba4431230fc3ec1942789c503ab60e625794dbe1acd241da8d653335b073f0bc1))))
(br 133
(br 163
(k 7 10 0x241e0aefe8a510a67e82067687a0ad042dfccc0ceddfec40248c172a5a894230599878e2208fc4e16b114da2051f962097195031d0126f0fd16ff6e02f04255107e273d2dd1a16660583eda41fe89c7e16838a2083a719539582410b533b)
(k 7 13 0x1fe6cccfc3f99833ed3f8f9e83e3fabc2c15e6617821fd5e4e3e7b0608a7a591f03e7b0600e171a5abb423ded47dbcf43d3f331d3ac820cacb5a9fd02663e7a0e9a67a1ea062d5c09074acfc00e2bc10b3f02dc087e27b50bc113251271f3d8324465999a42c2d858d6476a0093fb330b0746b332381e13b))
(br 169
(k 7 12 0x5780e9e01ccdfc09244890485b49c26b2047e3e0e3a1e90ed23f839d83d4069a87e445829e462cbab80a12fe284cc25d042c0c2da78744f32c5e047e16f2dfc7c092fa0c060a0e418b63e62813223781c530287989a15e5c1fa3cb7f4f0325007915b03ea24e0a65eae29f09182993e139f65f155c3e9e91030532f23019ba075b0b0f9d)
(br 177
(k 6 9 0x30062d97ef182f5726513c2461e17c060a11f082789018709048e243cc49435f08c47e1aea40370828d6624a1a04e0b31a10f5)
(k 8 12 0x1e0780f8c1388c5b0b310f502d8f9aed4439180a6b0b81e10072a0715f7b5032d466176b0b3107c12910835b691f4b6d6167e1a0d7c23a48b867401ca81c6fd05620689003951d0d6b312500cc463a621e1ea38bac57c197f04ae198ef847f16e0c7f144676a760776a7fb70cd3ea1af1fdac5465a2996b23299996d135f18e8f8719f6095c1f48daf842703ec4e0e81be81f65b2649c7f034d1f250d3d))))))
(br 181
(br 153
(br 130
(k 6 11 0x3a87127510586f030bca24e5a83d09d8517d01dbc6fe25e16920917a5e06966a0da492f09aff02235a2de3b51270f5)
(br 154
(k 5 7 0x6ab27e227298591d0a24e77220d61d133b1246509354b)
(k 7 13 0x50ec3ec1a97c3b0fb810d4073b7d077220fb3feb13646031442f711c080f31d87462b20303d49c1f40c84711d052f0bc100afe53b103a3f244139b9c60c0465e4e6e4220db4d11f89ce2b23a76260e83c27dc4713eac8e8840c72ccaac07060a01fa297c781fc79785a491f5601fa78743e3cfa5e463e850a69b8421d7d2f032544af28fa0eb8cf978ca458109354b)))
(br 149
(br 162
(br 76
(k 8 12 0x1a238706f5ca00ab7250d89071d4997156e62388e5b76b1fe5434cc548a8fe5ee283b9a54db9887843b7c8e9ca1f5becdf287df8d07111afb7ca1d946502b140f8efb4411978262c1dc10d891be3e2d31fb90e36952461edf200a4abe07c48c0a1f6a1b41f20b136e760ec7c4058f8cfb4c2dcec1dcd9503e277bee30602c572f0f902cbd38ea4fa5e4609adf219c4a2d5802c7f191e9f890935)
(br 96
(k 5 9 0x22b09f418b8bf8761fe551e2fb083ad6250db507d0f33b2d4718f310f)
(br 66
(k 7 11 0x1389fe3610d40601cfbe812224fa6a46128dcfa06fe609cdc4d3e9184e920fd84a374d3e81bf8c50e8697d0609aa1130d0ff2a5ee29acc40c491249c44c58187177e356e3e2460fd86e6b0e9139ab74d3e819dda81dbe8181627490b57f3109a7d6f93f8891b8f8e29d96a3715230f)
(k 6 9 0xb490e36a38b45f40c0f0e37e064a845790301e4e7199230fa07b3161acca27e104f32099f4a883992f82c05be81ec88732d580f990cc2c9c0b031fde5))))
(br 154
(k 7 11 0x510fdd298230f1b952ca16cca166f8cc0dcbf7c3c8c6f87938f89ba17c8c6b0b03c9f7e1c54092df25bdabea1c811faf9d8fa3e89ed47e0248e04cc0f3409a8463089c0b13c3da823c581890d)
(br 178
(k 6 12 0xd90300d7e2c2703c0fdf778136d7349cfb1246032f02a460fb184fa0600da57f890760db50302add2f0f27512d837e1c543743c66891f17f271682347c4ef7c1983e4655fa5ab0fb81)
(k 7 10 0xcbc613e879816334141b123c9980ed40a918ca0b119683ee047f4085491c09980d2316d02ca2da04be3f823b78189053b12281053513e5e07d6046032dcaa6c3447918465bc56faac146509cfb6e1fa984e068460b03120284e1bbedd0bc1))))
(br 147
(br 133
(br 185
(k 7 11 0x831a281316d67c7c12dc4d63f62589c7f1fcb0568a8721dbe43bcb812508d0227388967e02f9fcb2b438038b17a0534168be25f4b4d16b3e16b63eb23284e1fcb13416e7c7dbc2593ff940b5b01d44fc6d426da84e1fcb7f097ca7e168aee125e89be13d2897a2719f8133)
(br 179
(k 7 11 0x6981f18157285440fda8058fda8a1d30f9ae0785240b03fe5ffa51f388ca28e58df6a1e6139963efe0df0fa67132cca1e61128f7d34b7f81194fccc0d76a161449c7f7c0f8e28b6511f7183)
(k 7 11 0x1023e5a03e6f0603e4b83af1031229e5959a6698f8b634cdfc1bc18cb2b0dc3cc4fc08271f83af33ed0cc332706606090ad447c2bcce045b126047cb41c5fd5e960adfc27af1f832500c0496d1492511f00de548f7d2c5b1f8373)))
(br 125
(br 130
(k 7 10 0x11201f19f44f57e58e37d024df512d8125b2dc0dfcf2c3cc24d4803510bd56c730a8ecbdf42d0adccb7152dced36d40324816c4a48894d0304c583f37d16f6a9a2840f2d448f1788ab500cbd34031145ea4a97a5e5adbf85ba55e83c41f607c77d7a01d4d2f49d14b04d0f1492d824b41daa61c66448d1492f4d2781)
(k 6 9 0x1c438cf848060ac1c7f896b4b0d15127346055c12c463f61444782877d6b1449ca508f445b9de98a53b199383b0bdc770455a249cbd4b876b81e1))
(br 117
(br 76
(k 6 11 0x14bc216460816099f1de3c339092162284c490e0912d6cd1075ac8d7c4aa5846ae0e8ef84cc331c69a8717a962d33ab01f1df4b0673e5a1203b4abd0b05ef7a9602e2cafd32d5b1f)
(k 7 11 0x3d4af150a23ee60b63eb2144b63fc63a0a20fdcab046b711d310d62a309ac740eb09df08e7151d83ecfa888f058a3965eeb63a01b6401b298544b75e3f6a2552cae0a1cb03511c69a71ad5f4b50ee5ad8fbf80605c19426b3307c1d395be77c2a21cc776eaf3586be51d5b3f))
(k 6 8 0x7603f1604cfc08e93e2a08cbdde4c8465eb53fc487e0ead4717f8d4b384153843ee65e5b0937))))
(br 143
(k 5 9 0x4862660a874af0ec09fcec1c09a8a3328c6938168e988385b65150f)
(br 163
(k 7 10 0x3f4ab111a1fa5a03f4a1f6164e42d8f9c714b6bc650e58b5e8d34f684e289644a060f1445628b68b65a3e26e3411c0cab44af5bd88a62fcb4f14b4cdfc1ff69fc6f5116efe304ae9f276f493b4de1bebd1b8a2bf15fc7fb73300efe3fb898ab73f693b1642cdaaff9fc5916a0e5ba599c08725a9d8a20b332712cfc164676e9604969fc7c0f9683bb74b711d)
(k 6 9 0x1025669205647e13994712fd06f858fadac8a213998780fb34c4ede662ae1c6619e596a3365598100b69913f3b))))))
(br 76
(br 153
(k 7 12 0x1627e01f682345be9474413b0568c294243ec971b3e0c3c13f0b03e2311f9187e1f61207d83f1f107e3e21651271f9b01682b13f84f9182d05bc0924a76109a98a5b880b27c248c0da496fa51f27049253b0da9209354b2f90460ec7c41da5276f03f11f15e904ec271f5305cfa359286f3987150bd6b250da1249354be1)
(br 133
(k 7 11 0xa7120a07d87135a3416248765299d86fe70598d6f9f082a7c2438ac8715ac829c804e239f39417116e76ae1cc3a160cd942119c491f0868de1f1c8da078d02d1d1f056b2720e4b41a0fb1399e5812039635610ac4161266ca094da822104a4e0d07cb52402d5c3ec8d2d0b40f82cb74ce2577f338931)
(br 149
(br 81
(k 7 10 0xa7ce6b097663b0e82fd509f8a98297c86b051360a6b5301429deb5a5f08577f26ca5570fb02469cf859683ab722d3ed69662389fc574da98099f2b87d809b90274d165a6fb94058b4b8d)
(k 7 12 0x28660e0a65e246fa1181c2305870c46d438282f90501cfd4c1a90eb3c74b12dfce12e51736a612c12da0492e1c14358c4cc5334d165a720f1a7ee0fc3ec4e1f871169a8482817a87ecc4e41ce519a0c2f8a1dac2302c69aa5f18122715c3ec96709445b5f384243fd0e25846be4d8733e135216d7c09330b65))
(k 7 11 0x1d8d0526c1d6083884cfa09882a739bc7e6b410ef0869c8720f500ff18ccc474341c2248c89276b046be138fc68d60e825a4a6b583a0bc2041892d6b3042bd113e5ae552a785a4b491d310d25))))
(br 153
(br 154
(k 7 11 0x280a5e35a6d4a1e2b60b6b2de0fa99a22d97b8a858de194fa722a532339c516f6985b5907414fc43e144d4fe441f9a97ad6248cab63e964c88b06f493b1247c7c77c1247c7c6440eb7d297872a502f1f1df68a949f911f5127)
(br 226
(k 7 12 0x16241028413b6f0163a4b02f71076832f7d2329471410304a05075f4bc9dbcbe40ec243e1f602c9ca09f89d882e21f9106a49122a50351090079639e395e2fa6b38a084928818a17d719b42c51651f6f0978b714b8d04b1d1d9f88416f25b5836e8d893871b783ec963aa31f0164207505bc3472484d1254b7131)
(k 8 13 0x37c7cef3101d85e0bae44b6e53f01bfac0cfdca5b090378f89fa0858161380d44378540d6c7e6c91058460b0063e20f8a2c2dbc0b02c8a08c5052dd88098f8a08915b0707c49c7c31084145f9028128876425bf030948c2549318b22d6d2dc4378fd8bc091782c8c14428be9785e083fac5b7a0818a52f0e37e36924bc37d28de71c16fa88f9381f89da08350d47f48c1f42d040e2c0146242493f5e54b2f9)))
(br 175
(k 7 10 0x24b637073221be725e16d21af8c34cd96ce448adb94741c3414e0e6c5348814169b391fcc44c04e23e139df0d27d530d21a60a9c78d204b28fc86b1f926ebdbe3450582720ea2244ec0b83024090703e501c9b09019be60838585707915b21)
(br 87
(br 133
(k 5 7 0x1241257d58ab1de1390d0afc7139986669390de2d1d1f31)
(k 8 12 0x1340a12d2785ac94049a428c48b612abe1390514d02b58721f0a24e45a5b5f09286801c4978beb62586bce054969ad6298653b1ff13416d7520fa07b22587fc3a3095d4cbc14be42d8a61ff5705076fa273fd0a6725b916a677ce034a65ee44938e5bd4b6be10721ff18a4b71b70b4fe1984bb7a922d8a72e2d7c61c9ac4bc730b4809512db284e13f6dd5ee23f8b49f4b6b893121))
(br 197
(k 7 10 0xb10b626212d2445a6f8b47e341f9b0b41f10c62cbcd62116624296e2054424603d46b139085e085a0f51f1ca763898a597c88d234dd211ff18e993a2acbd45e434a7583121a56f50066b0fe791a018ca1643a6b6028074498898dd910177c2fa58d0bc6a337adbec13b1bea22fa5211f157)
(br 219
(k 7 12 0x13a4a04ad61ae61305405530d4536be1014053514e94536b57210a64a0873ea59ae3994e15302d561380d2c36a1cbc241485bb1a1ad3a4a730a7ce050cad7c216d943ead82ab908573b06b3be10d132952225e454ab60b77c0fba503e4a328144bc7216ec8cf80284cf92c91e1e58d4fb)
(k 6 9 0x14a42ae0e4142a1a23bc21ad6035cc0744f84e5bc4f8f86fb4486b58e42614aae2a5ac72e21a3893ed69642621083ea513f8a82df6f18aae6eb167e447108c91039f4b8d)))))))))
(br 96
(br 107
(br 130
(k 8 14 0xa1076659c89fb1fb85b2c0c059788762bcb0563f343220e2af63d82d7b810ec89e7cb08a2f55f05ea9732ca0dc5417a8bd2cedce9a17d3428415374b5f2b6672c758197c39d14bd6b50c0e85644915ea588a5b1e6587ebe2658cb15b5a11975e8d2f50b033a55e8592c57e996c08386819968723a62016762d4902c766626cce164b83103c62672c954fc782c4aa7e94cf026610d15847e3a1a2611e0b917bdd)
(br 154
(k 6 8 0x681add8904cba3f390c23fdd0f00d09c7b0974ad0963e71e5f01d0d0710e0ef6130b8133)
(k 7 12 0x1db39c46723488f64186cd8c27114c670d489f80fc741c34cd055d9520c5ee910620e068607e43130d1c433c19fbd8560d3103a1aba160985ba6610b4be3d81a183905068b439155d5703d40e42f4c057117c068619e0c067ef60df39152519b4a044112f039533462720abb6202b3b31130838fab188761fca8e83a12a3b026683130838f07655c4835d250d4b)))
(br 117
(br 147
(br 130
(k 6 10 0x2a8a1968b32560fcec3dad79d5e2bdcef6738875f6a066582fc8f397a9b8ad08ad23d5afe9a0b12c5b026606eaf5a8ad08e7154561)
(k 7 12 0x4d8611d17eaae541d279a440eb381a1831332846606163090c07ecc36a3097fa062430daa04ce7c241143c40c332d46606160a8ed7d5c1d578ef1fd023f331d950cce6151ce8a2b13e3f64f99d78eb5a0c2f8ceac331d1f9da58bd150c23b122f4562a722f47ecc22d5843d43f0ff0c313427624532bd15157023f3b1f502611d33e1))
(k 7 14 0x3e40994a21f397b01f0e4741f0ff6f027666266200cc45d0ccc6c40af8c440ce56dc06623a204ccf67600905bd8c4572a660f1d8269987742f6062a3481fb31158e85476720a0c277c287dd))
(k 7 12 0x26dd00ff1914acc2206b4cc4c0911e5a4d8b6b47c2fb28328fcc958955f1fb05f4581334b250d0338fb10818f334b00d4b078c484786a599848891bb0942ca21d68088ddbe41a87954b5f0501f251989b740ce651e96075f446e3022150fb2a3a568a5e0e4ec334798af82b7d19858287807e1672f62a088bf0e17e9c8223b370569)))
(br 135
(k 4 6 0xf8511fc1270d4660e20462661f53)
(br 123
(k 8 12 0x59be47183cbc7d0305e28c2b3450bcbdb3814b1038a092b8122f6ce052c14468ed06de1f4bc7d034b01f2f13eb787d2f1c53e0697da1d9647d37c2d02018bf952cfc440b03e4860eb121f2230b8102210c485811ad43119780897c4fdcc3f1d5116f521d1c8a27f0e604ccde10d98e56ff2893cfef44487403d3c431205b48773414735ed980bdf588742182f7c0367833fd95d)
(k 7 13 0xc41816062226081b309dd4cc062cc7c299024e66138fba80742c3e43c590749c7cbc138fd240fd888e9125333032b130cc1cc4390660e2248c4e15c3ec7f409395d9bd886a409018a61d2b0e43f958b271b18310656048138a6e0482d020e349c9dbd88721d2e04121b21f22702d644f0f890301d2f0320ea4dc4f0cc1d031c989d21fb71e683ae809b301809ab872105))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x1040004110000000000000000000000000000000, 0x1100011000000000000000000000000000000000000) :=
  (br 160
(br 182
(br 90
(br 102
(k 8 12 0x33da656839d313fe2efd0c398e4042c1c831394f78b9b0723f20ec625f71217db095a20b34becfecc705c260284f1c077d2e97e81d0101c8e9fac21e61748e391f908bbf79897f0029b85de6fc13c304fb791fc8b97debcf807a908659587e8b8622832577e260207754a61509ad66181ea5f7727e2687fdcc1c26ea9362fb55471742a09974fc36829554c4d0bef5c11cab96560f98261e2bf4d1ff73171b)
(k 7 11 0x1a4471beb97407e7233a9010720226dd65072bb2b04c329d9086d3e9d8fb7632077d62fb18b683f121653901007ce3a2574ec54dc86dc72f105d12fa726e0a0d7aaa60c56b213303d6ecfc1d099880f5bb14c61009083d4ec31397f70d20f53b1c81eb76fa0c236bc99694c445b14ca427614a622672bb7307))
(br 82
(br 102
(k 7 10 0x1301c1e011501ea314fd28b703f15541eb9e5fa7e2c01005bfcca6e98e9b982caa928d40a6380835e380899c8355d09807a8ffb98d6618a7b372c53f070e63f663b5cfe3fb3010dd3f703d5f5cc4910874fc4507f8321d4d150f1b)
(k 7 10 0x556e852d6ae9aac864c0ac9b46d026663559ad070550ace414042119e1f89ae2ce41addda62a4244aea09a87c8312a48431130ba31d50e61d978d490862275a0e2e81947f5dd4abb5a22465df5d2ff3549))
(br 154
(k 6 9 0x6266350846b860e128fa470ad5426b26599490c535329086e19404192b2ff0323280832565ff021b832573208472eea575050f9)
(k 7 11 0x15a158de643e434dcf9c0e73da68b653d1baca07314302e1fe0c473a69e3d27d8358a8011ff73014e57f4556e8acd345aff9eda8170ff05f6bf8b0bec62398e45f4d3f5c11276399f8b678553fb2788c405189ce9bf818076c233211cc626a0e0084c17237beba6b329209baa0e0720e622600fce3d5d3543a7))))
(br 194
(br 102
(k 7 11 0x1fe7615350353d598a8a73c5987fc5484470022a422e86a0121174b201250ef551510a3ba80a1a909ba78aa0f502826aa92b74790599015475508415fec07ab784237050fde90e44703909476f7307a83a1b2e7374f3b0d56629735d170295d7313)
(k 8 13 0x71d43e437013311e9783a18ba070dc3e43703a18720c40f53b0901ea76860e1b86f32e708d359d877840454171a9661514843048ff9d9bae8fabb8ba2e81ea0ea2386652403949cc99738aa1807ab983805375d0dd32e715442022a123623b74dd1b843109ab746eff6e71506e120a03d50c0f5090706d173503b599aa1824dd76b4dd042020f90537402555a409e1011510e6d14a243e57404f487307a84f08733113070b))
(br 190
(br 102
(k 6 10 0xa9fa8feea0af77135307a88453378a4538514c1f15c94bf8523f8080a1e1600f6f05535f190e9855303d4b3211d2aa13fbdd242be03fa40f190b77151b)
(k 7 13 0x1946ebe1e20360bc2a201f57701eaeea20e01ea0e1a8531dc7c8bdc1e3ddeb78524055646c07019d6988389d3a181284cac708a9a83b03d5df841b359f464260f5a37426b20fa83a1858dd1500437ad1853cc374081b8ca98e5f4c2ee1084fa3298a57632360a298a4760767e3c2ad01eafe151da798a6291981eb76099c9c276ee1481eb7636fee378ec260f57d0709))
(br 180
(br 202
(k 7 12 0x8e050303a6804fc84551d15401827952e0ee601807bf9aca41f0af1f9148161e6eed67e6f07056121bddc16060a3210c8409ad9351bafa1825238ff84223ea8477fb07ef4c2843ce6c8781cb9322a84f5821352a92475bb0269b8f8037642120165f2fb03c0c87a88429a47ad4f90164d1443f0c04a3934bec7d44775037715)
(k 6 11 0x471595015dc1dc42120e05817be02484024dc877dddd62a0642108e439e2b2a6a9ce310744caa215337f2818f826029d2190721a7))
(k 6 10 0x5c4f1d966321d355d11417190e89818f94a0fd69da1d0ba773e1f7702e321d032ee37f2cf818175d07a8b33493c060ca6db9b3bb19051b09)))))
(br 154
(br 182
(br 90
(br 117
(br 173
(k 6 9 0x173b1b4e70ffd5039013103189690046b5298c3fd27544c2acca1fe6da90ec32e39f80908db07ec2e3180c48cb2b05c1fe6f76ff603ff6c00e5dd8026189690d)
(br 96
(br 62
(k 6 10 0x1c85d8aefe980f4bccec73a60acfc889fdb670e45d1c8ba535e27cbfc0d7f3da536c0dbb1b)
(k 8 14 0x490677217d5bcc336752afdc085de9a957eeb4198bf5a4bf60e53cccb269858a0c8e45c6331d3679fc818d2a79837721886418a4c48453e9853eda74c0c44c1a939ede78601b869213de940aafa86b5f518e1e9829af0adca7dc78a505afd83f6cb06645c706d786919e991e229a72e7cf407ed7d4c222e5e98aa7d97f80a6bc2b72ce1c81b5e3da505231890a42a1ba60fc7d63b5e1e780a8fee5ac15631b1f3))
(k 7 14 0xbaa6bfe6212421dba5184ba76bb290da5bc49498c31bb04229aea79a677458fc9a618c95dd166276378fc170fc053c2531390671777c2e9fec59d861248fcb7e94a42998d7fc3b8b31e50ba3fbfdadc661cec242131bdcebbb6520ab183f2e86dd832530cea6ba761f8c4e6e5fdc3b0638db58c9f8055d0764baa0f5b10925f6176daec5413397d)))
(br 147
(br 173
(k 7 11 0xdb1a75f8ec66e01fec6890d71b5dbb3717031c487f853552be2514044c3587c8156b0b9b8ab5631954d733d16a5c76b010551b005af5d249431e98ff1644d28552b22df4a55d3fd1f9766f98f4cdfa506faea50067e2dac2975cff44d308b661a50f100b2b2de189a57eb94a167fa03fcacb61e2aa15934790043c596ec131841fe1fa8bdb1b69)
(k 7 11 0x365d690024a2bc7e25df2916aa5b536931084262ecdd742e9daef9422404842614c0494132e8fda4bc413033e5aed782636d2b6103564a03ac226d2aa520ccd6021f802d62a99eb632dda9b48622f166876fa00b34017d6b0876b01552515))
(br 127
(br 111
(k 6 11 0x54260ce659f5ada7543eb4aaa98da0ae38c712369f6ec641af1c54842247dc8a2ccff46245d3811bdf425109a4fc42b18b5842693f39)
(k 7 13 0x19a90943e576561af543b5d1ac69db0a6246465224b62e726e0e4a6d20dd742ab55b54c5ca2cdc15631906b0ff37105b4e71c2133574554096d4c40e687e22062dad548f67ad9c9983fa05bce2c0c884720f7bf2fd8c717d9798a6291cc08f980d37f16a6620c974a46b391f5b931829c0dc852669cbb8523344d8e73a60e4bec39794f34fb89ab))
(k 7 11 0x549a421128e425239990e531c8b51fb7303cc955404398c2568e0dea433472111cd60cd1f5439dcc396b015525d70818b27d87373ae5485cdd7402bcbc47e4fce4db73a9210026226dd65))))
(br 110
(br 111
(k 8 12 0x1560bfdf43990b08687d530fad215191c8c2420a0c63f1fd225e43dc892ff3740c88734e7123eaca1f465c71f7618662247dd95e455a68c7252b1998eca7e7320f980a0d1843dc7d4094ac7ec2b7d16534c21e2ea3e9ac2399994569f63ab0ed44730e275c650cc842136948acfc2c0d6e61a36a241484594706b2b0514cc66bc70320a14a56621b12359c8b21d1c8828b68a95cc896b552511242396581)
(k 7 11 0x6a9281adce2494343a92854140ab48320a1cc760f5ce24736b0d252b1955222c7dd320e4a6da1cb2c082832c48fe844b28fe8fb83e61fd754c8396b6999c0e5947f62e0496ac1906442225b57604358dcd2e605333120fe8cdaf5aab5d4906218d6aaca53394866731cca62d741bb9869e872078c84cd5a69083743c58a556ba6b90e5fa3ab0a38a9a81521dd))
(br 82
(br 104
(k 7 13 0x3307b5e24449986a3ec4eb838039f999121083eb808109994823995758e0e51dfcbc5120cd74a4d40991efc350d74c258bd92b9903f0aaaa39ae332243133d50a41f93f39909aa261ce24341c11c54e642224e7473306dd33f90562d9574d6b4470a419e991f4a62260cc1c18c48527d55690d5b)
(k 7 11 0x7a07e2a448ccf41c331c89872ca475903d41d5908a33d305ee7a1ba58137594194843bba2a1e06954ca3d0d6489f868ab48421fb48d21f90e38d23599e7e422051463d7b4899c81d1311473594701a3a67e2829b567695503a31071084c2147332946f99c362b9e6d3740a07a8c41c1b03dc0f70dec81ee3ef9e2a8a07a8c45303d474dd6b15330f01))
(br 78
(br 104
(k 7 12 0x55253287a4706a2b47550ac722ab6ca4473113590292559548d7204cc96ac870527f3ae055960456c387f3933470cad77335ca624d57414ac88176b5eac9444ae9a8372944d483587f9284c04f1ca484040a8d731e9b99aeba7d3fd112db3154aaae62a948d8ca18daee78e7d6b36c025b3f690d)
(br 108
(k 7 11 0x164ca6369833052c9973ccf1cc1eb2b24330fa828a8e6015ac798f915cf6300133269947d4330fc34732e8ba7eb2d700787f8a9cc7cd94fcee46c7184aed014e4ccca637704a651fd31e98151b01e66e31281312b5c72663eade37302204cc0723eb02660a269f4ba71c0ac8810ba4a811f5b9d70a91aae8dd199e83fdac7f4204f4330787f8a95235731743381391f5658b)
(k 7 9 0x7f9141454dd650f06b1f868a995a40987e438e03c646939108280fbcf8856dd1f33f3650103f3f31b0788db3731c3ddb0f13f932c0f1c74782a0797e8ce05bf43d4899d4a1c974391323e98635c8a94a09976e4a4db731b1f359)))
(br 104
(k 7 11 0x351564a03db652262388e189b65312ba6ab21a912099480916b9ab0d035871f4ceb4890340dc5188fdad80f871030f8671d68fa5930ad9fc81ff1872675a0cc3dce3c30106b489f90b55b40f70781ad57f890b252311083f334486adcf882918c481e52ae6061c34c36e6520d62cc4b93fe31f507)
(k 8 13 0xe368046eea0fbab50240a691614ddda68b81331bcc334390e3e63eb73565c95659d35286d03d41a8a33070dd2a8ebf89d4913f296041c8a47e3a1e2b27a108391323ac87219108285ca2ec81bb91f3114421e2102534a0cca59c3b914fb070108e0133005569f10dcdd0f3f94511d64372381c6ea287b3872555d807f9f88094cce5c8d87e78330701cdc19838080e475907cc1f73f90f91155b))))))
(br 170
(br 192
(br 90
(k 6 9 0x1db740751c4a02aa2a5d019a907c9586f39094ba766e0c8a6aa329c808287644876170ee18490ffdb7d1a64f3151ac6d7c6f1d8d3279ef8773e2a1b5b07)
(k 7 11 0x2250562a320a5d6e834858d9ba5f6501cdd03af80e1e26e87219050b010d25f6b1d8d6853900e8595a3aab74556c0fed680dcfd640e3fa5b07eb21283ed978356eac81e3503d4ba760e9fc7e9e2db586b1d1acec7fd60f1e158b20e35c04d71f86cd60e1ee09426562e9a8b203d625f41eb4dd5b0b49))
(br 202
(br 90
(k 6 9 0x6e95454ba16e32d62ec6455136f0da322a89d9855cf2ec695585530503a4283fc714dcb58586ddb19aeeb45c9d34bb60771c5f296b0f107)
(k 8 13 0x174d4ea06b5ab26d8663ea52d683a49ba03c54020a248fcc1e20eb62a8b329e7a16b4cf0aa5dcfad95007491f5b9ab154dd03eb43702a1d6b073a4325d2ab4878ad8b62c81c0aad330141ea356503d4ba008aacc2a855acdf155ac6bb501c2a1e7a2a8521e3a0543ecf3c190a85d150665dbc37b595474055ac14055553852f7ab5f0ba07d70ba6a5283d680706453150f348281f83cf40f1d07dd5b0b))
(br 82
(k 7 11 0x28ac338a87aba6add03cd26e8f40e93cf7cce2a0e374dd0f43a9e7be67150e4320a02b6054acdd0f934807a9cc055baf03d4f5b41c5301ea6612aa8a8084823aa8a9745dd308d129d8f49e62a03dac9e65dcfdf026076f06fad355da549)
(k 8 12 0xe8f57eac1bab27a374bbbe2a5eb6054baea1be9524e9174745567076ba2eb7d286f050e4aa2a02bb6c2490de723b375ddf090aa2a052e8d207a974ec6955670ba763d1743703b0b7d2ad80aaa9756c1e8ae8825052e8de2e9ead8355d49a52f70f1174530d5773c2e9d8ba7acf1753cf7c5d17454830a2e837594644a2a1f20a85d3d174753cc274412acc148104925bc250283d49355da5ad))))
(br 186
(br 192
(br 167
(k 7 11 0x3743dc852674c1441c1ee1b3f31f11433fa5f5684759016640d839a42b3746c3d44fcf3d6c04ad377ad5134c3e218e7f35b9e772f025c72386a473f9ad99490d2471ac94adba0be320a2d869b91a4f0846e3f26b08d1f93590e3b5c1914cd64a599ace45b210503ea3eeca0211cdcc20deb5f4cf5b0709)
(k 7 11 0x6e01e50904f091b07085090709e5993c246c154c640ec2414490fc76120e720281b691a8210d01c502287e9dc63e690810e98fc9d80828691d0048434241b01a6b2f4909f1f935868ec1d3b9aad61f9191caaf1f92109078d))
(br 202
(br 167
(k 8 11 0x55bb8690341d6d567e6558fa803a9bb843accfe4a61f9f5aa211cacd25f9b85f68122808a96519724530082bb86e1291c6fae6eb281c551357d2e0047df3c147d40cd481c23e7a480a0d37ad09005069b84aac590430b567e66e9035a084040d3708e0537ad090a92165194fcc65ad087243ff0fe4dee9e60b56ee0dc2402e3d59ba1b84a21d732d59f981eab2c8473701e473f949196acb6bee03c4a21ab05adcf99)
(k 8 14 0x16613523bb78b617e6159e129e0a0685b16c3ea3b89f9e5499616b5440f50907156be5581e6d32d687d5442f8f8b94ee2cc9f8f9e120a327e0020969092a209070d0010905002a24905f4d07f9b804243484d5156be0de1fed554d5a88b3a901c6ede120a331a009a93f092255104ea8380734ad95a9949002692fcde5c013488907f8f20f8a5c5e78e3ea5dd6bfd93dcde94240126e59a5addb0d73))
(br 212
(br 167
(k 8 11 0x4a59102a209070e485210349e3153d7001218d0dc85213f65007514901c2724065015f0f740d5840eb996652412eb8df216500fc90b0af83849d810808ddba129587c84d1fca0664409341c29999341546acfcc0247c8f1a3f0a2920141a6e120ad44029b849fc87e84210864ec32a1cd40d378dc7042ca6e878dc8e8d1946e1bc6828ca0d60524370906e1207fa4a799dcc81a552ac37090553ad)
(k 6 9 0x146206414210d3f092108483865ab0af81ab04d682801092484907124cd09011d01c00849277cec36343b06b5402d598825310c4ec05195ff0fc9e0fcca051985af53))
(br 232
(k 7 11 0x6b9e7824b98694c94469cc3734528387e0dc0efa3f730d3d11c2b1b83e437093f05bb75ff03f31afe03e435cf4c28d583737c3cbcbe1be1ebf237c3cbc5f373f95b1446fe397a497623a481fdbb9c3fdf0d3709cf15)
(k 7 10 0x7f1cc346b15d300d1f98d0091b9f881f21b84e986b9d291a0501f231cdc25cc343d359054c24cc846e39242b03b24fe74d447327aec920687e4d66e122b9e1cd944a29d781f302298370d73091440f98106b0d37091585)))))
(br 167
(br 212
(k 7 13 0x65158df0d370f10acaa0741c354443d681ca2084d7ae07b5c04129588e6a2c9f41eb42d248f94aae421c041fe1a094cc8d29c3aaaf83e62fd689a333f30942481f0f0261071f551ab1ba3a11c6efee900f8ef874d61abe0e1b8d60242393f04a55aed946e1adf4615f070fd00e1bce108946f8e038e44a032c29e0fe377ccd6b21013b176176bfb0a6b010d5309)
(br 218
(k 6 9 0x1f50756837560dc14198683adc780a0d0913b21244341c07e1fe9e75a14e1c59459e8dd5af803ad81f9fcd587e935a9e637cf56607d6ad1f30a8b1b00ac3cfe414690d5b9151)
(k 7 12 0x17c5b510ca87195ae1febe1541f56a2002370d1f0a602aa123ea3600e0d5f0d2a27e6b617fa61957f7cec695500e370d1f0391d80af89eaa3ea13220ac6eea493741bdd86f221a55092cd0a23aa8e929b481c356c3c4d700e47490aa661f61808484f23908429c808363f69078287e298c5853f690d5b0b0be6b922d72a22f9ae4246c07ba2c04921481da6855b0b41)))
(br 161
(k 7 10 0x1e36523b00262a60f4929e602524d14687e6bddd22024041ea367e0e15994618fcd44040da897eac3b1f8851f8788a63f0b488085207e4d61fa6901d3cfc6d6caf0ec7f220dc7d5aa0404ecd13f7714cbb3f1b0905)
(br 179
(k 6 12 0x2c91a290b722020f507036b580819ddc611fc8848090c682059424b602720a1e86eab3592809370f41cd21f48418424660e10be87986b21b508604073f018d0d)
(k 7 14 0x6bed06ecc7e020a14a126e010d8d01f09372ec044914a9252848d839490812a98a51a1e87aaa72b214c7a625293cc10a4895dc3584372ee07e486946ca41c1e809772e41f937a7b8bde946ca4690b82eca07e835ae50a660e224dc5c770a41fb4ad21236309e804efbb90a361ac1c770991018d0d1d)))))))
(br 157
(br 170
(br 123
(br 199
(k 7 11 0x1461f20eac8a30f9225651c9101b380aa2a1b6c1d1db7f87619964772c1ec2942330a40f9edc4acbfa79b8caab06e656f0ea182a650317156ca3706c6591bb11466628e98b228e7e1b84f16e1e2b96079b87f8033732dd8e62794b7d1c65228cc2cbfa78743474e3cd30b49892d)
(br 210
(k 6 11 0x42d381d853f96daddb8f01ea78746db4328dafd583e41662aacab1b07e16ca065bcad42e58760b4e156d6df0f319c051a5546dfd0a1bf9e360743ce141b673f3d43)
(br 67
(k 7 10 0x1b53c141e0361e6d206c3cc64158d851ae9e1b464ce160540c921e0c95e0c87ea2904a70db8b469e558ac2b78030f3384fd113e44cd679f36c060b8fd94aba70648e2b0a3a1aef206079a1806490b0541fd7a78d2156b0500c490b0f2d)
(br 56
(br 232
(k 5 10 0x1b62b4ad1d8537c569f9646fa2114dcdf59673d4328c1d1b030364796879bed13d49)
(k 7 10 0x1e81e881f93cf7465402cf77c83a61681d3f0543a5ba20a89e153d1ae923b9e36218865a36858450f15081b3836d1a7847432340c54190aada9e0661c6e2a7a29c430f12f72ac6ccb3e9465ea063b0a067440fcf74654df16e99be2e4b744df1adbe7a0fdb5be3b9e3610cb40703670ca37151f819152a8367e3a1be2b1a0338a06ab1b6f850fd))
(k 7 10 0xb63c0e8d85a1bad0323c8f193391e5bb656814ad85092060c8feb4f50c3d06f1de5b39b837218deca2a320da441d3781b0391853f0291b030cedf37ccfa27a86239ab12165a2482c1b0be441b8f338df3397fab4b76c2d0b43d3f1b2ad9c1bb7836913f85433f90fd)))))
(br 127
(br 102
(k 7 10 0x25036ce526ed61f86e7a1643f4cd4153850f41606e7b2e0b670f4415306e7a860b85019f8ca4dcf4e3024dcfe1e4275cb67c1b9e87f51eb3a9ca98acd14a079abee4b47e5204c2f42718dd67a4bb0ddb417d702ef30a03aecdb6d3f531b4f)
(br 108
(k 7 10 0x51829373da50f614bdc048d39a19bae1211626053e9409d304f74f334a64fb98f21b39690e5b07d4cc453490266204ccd3128627826d2451145369a514d54532d95413cd33090d2359034a9ea60dd644f293d5f1b)
(k 7 10 0x6d8f01b5f4f0b42e7605b729eda126f8243d16a762a5e0fd3c1fa78ff89e5e2da860ec5d0a6b0fc2d6723e8c06dfdd4c336d348ba7ad8244bd5b4e86148ec1b1be761e2ce0a5d34e15c910b1f46b62954c0fdb76ea452a798b42f96dac6ca4df339bf5a1b61e6ced16f968db67913b0937)))
(br 133
(k 6 9 0x160300c338e7471b03592901c0603840b7c2d599ea839ab354521bc24528e062e00a72db46c245c0304acd9f2d14c531a49e6f29cb1bab55)
(br 125
(k 8 12 0x14e950a5ee04f551dd50f4a46c67066520cf9f5694b4216ac4fd59159c558d8592f16b80b5989e72dd5053591b03b4f59670c8ce11d3c6cb4a41ae09c7cbd52981e522e063542c73948d62a13f9f563c321b424cb03170716c1200cb60bc79cdf3ddb5915033ab14e840ff968771d3c488b76c73968772d6477aa1acec13e94b4d73be706796db01e63b7181b09e806610f2937)
(k 5 7 0x293f06cb424298d81e438a853cb0a885531b090317)))))
(br 174
(br 130
(k 7 12 0xec2b2c5f6ee59874e6361a6e1210a6e0f1703f699052fe858f3709ac82f07044c7bb9f98428e8eddeb564356c59066a40eac89821e0475645919838ca3319467120ccf43fc8f5b2510ae7521a07aca1e26b560761eed9b84d64074fa0eed92ac8333b0e83868660dcec321fe039d5b4d43106f0697ac2b28d99956879d21dcb1703)
(br 202
(k 7 12 0xce643557d280a278b4d4651290a0e1a068535e36b78528e2e060f4a42dd50baa41bc5237e5818b8987a2a4f417e71dcdb698519085332538cc236e14cc1c5dc2b49762e3a2a4f41d1ed28692a4d34a549a5076e15cc345989ed66e297a436da696cc4f6b190a806198fed21b6d29ef66368af297494f5d029f4a0d5db690aa7980d66b493e94d58b6b2d0509)
(br 146
(k 6 11 0x199683b6d969b805c99a24c4fd425e4b6ac55cc9443fa2cc1a35ab790db37092dc7c28b60d5dc330cc7f4b6ac4901eeeb71e1980a76bb099f)
(br 90
(k 7 11 0x5fd4593de94b40a495841a17030b3250ab8f6b050fb054171d035e40c36c143ec050b8340d06140287d80a5a22cb4ccad224b433e3a240e370503717039a4b434ec4596dd8c2130850ff070d02813cb2fdc61fe471705a410a828c3cb173f9039f)
(k 7 10 0x94ede40c032d06a598b8340d1e0d43ec0513cd4471700e1fe170e8681bcc282d07dd58658bba80a3510b5a1a2ff8c5c3fc0386816243a8b8d51c0c2ecdcb75a0fb13e41706ec84a3b67032f9f)))))
(br 146
(br 123
(k 7 11 0x2640cbbe2a32b6dcc523602a1f0f1e03fb5a0a97fb2b5c06eb847dfc935429e78911d126599d30e629991b0b49102662247f4151b65ab03698b5c58391fd112534b022b62ca5ab0dca5fc732945966c5988d253ae2cd6fae812ac1dd145b98fc6d2c85c2f51bd5948d84083903562a3f6743)
(br 108
(k 6 9 0x1c9037266152534a33078d80d6504a0d2f501e4a72663fa06663720a624cd33033312539d3062763906652066624a734b3e122a6243d1899833313943)
(k 7 11 0x5ca462b20a4141602f4cc5a403c5d6c0d01e36b6bb9908e17cb1e9b689054305c06cf9e82e3986e58df17448cdb60a126e01a0f870378c0f18998330d0b4901466068e85c3906d19c4a7de998852311c94a360e46663a616b6062ce76395d831a5ad0e576b68614cec05ced84bb371ccbb291cc78922d9985e981a2919aec6fbf89bf8e76399f0907)))
(br 90
(br 202
(k 7 12 0x14a1a23aec4734aa9f9765515023e3ea9558455378b8ab522a4f435cc051cc1c6587f8baec052ae040bf38d20a1e60b815fc0cf3d985cf387ff5c348dc145e25b0ff879a780f373b081e7521773a51a4170305c27d7928da5799828dfaf69ab5529)
(br 226
(k 7 13 0x76315485caa6f87b2235624765505cd3771654976896937c138bd7a50d732ecbb372ec8e062a017738b1eb9c113a60f957a7dcb7d9cec1be386e0d11c94252397896ccc253691c0c61198661eb08163d4057f22d9a1a436bf5e26940b818330975e25c669ab552902bf36acc4942534aa8ab25a90b8330b8184a3599d59b404e26ada43b370539)
(k 7 10 0x6ddb073b2a80cfe427ba2d72a6598a8aa52dc94a080b81988cd3f0dc54310dc14e5e41fa4aac15378f2ac029c83d3b5db99b8623d4f111c0d0a8a40539370f41b9c8a414629e31e54869290d0b41d3)))
(br 82
(br 202
(k 6 9 0xd22045452b214a255a1cf7d12299949351d229690341e14d283ad829350520a149a87874a38a84a14c948f920a93d9ca5646ab98545ca94e76a5267b444fb93f0703)
(k 7 11 0x330d054523288e8914cca49a82931052d21ab600e92039662cc407238a805014e75925af0e7255947290300d692cade080e150552c9281852ac83c956ca59c149035ab2149035a198f6243e414c491229990cae629ad490b21ee148546b8cca42a1ee920e0a494296904a52129c8541d6c01c346535730aa4a722381c541504d242279ebdc64a2482f159254729039f))
(k 7 13 0x657f0a75d0c07a5332ad0f90527a1543370ad9f0da18380a19b28664a02e4a43c94cc0d659906d0c3fcda3282a52837725209694138b699c99c0d58522fe8f74c1508eaf3fb5c94891393357252fea1542ee615494e41578cf4a42b173e1a85c47458a817a10668edb25291b03))))))
(br 151
(br 102
(br 125
(br 182
(k 7 11 0x149b7173e1b61e523636d241cd69fc8151ccfbc82c82e1d4d1f3731b6308267790bec390f120cd847291c801c302e8e5f67f21e87a3198e980218d7c58472967799f09ae66d9968e523612338151cb58082fb016ba382918a38398b6b11e6c1514b3a0823d99495ee6361624404a79ad9e7c0eeaacc4f291bb1)
(k 7 14 0x1f0df789f5b1a0db98b3314746ec41ac3653de1ac36528d83234ec6b0b87a6b0527a6d83ecc6c4ec414593bd36523bd1c049a26aac6b6983e4ef0e9ac6bc50fcba87a1887e47514046b29670471d01148e45c0db5fbc61359ae3e479b0c49a43bfd84d87e763e9150d61d291ac3a310363a2a0d7a6821b73ef00dc3837963a6b1501b5900e58d61b4d73630d))
(br 133
(br 170
(k 7 10 0x14c0a862e14c5c6d0a72a431709cd0da1bca6126756593d1233e95490ea19922ea09799f0ceef6f01282a72a42b2491428e99c2c0401ea62f421661c56ab0fa82b1d0b49029e5b6a241d4d17090527347016da336b041ef7f39a982985958a612291d011b)
(k 8 13 0x29124c629f7857a9cd9c8092165f84c5a0cd948e824b18a683de004af74858d8e91b57924020d01707d78da9b19f8249a67a1bb541298306619df808314fa486d8c391486c2c18998796dab07eda021c8f25fa1988b84968166d4b406ed45eb28201a5eb2c6921686d2895e1b0bb54125cc51b579f58c1b1121d1b0a2568997631f0106c0fd9b40400b78bb180b01d799f2ac3a368a0217f964d1b172d0973))
(br 121
(br 167
(k 6 10 0xe61a8e9efd71f416566b8ac6605be83cbc4fcb51f5d23933016fa5f159751de3e82714040b5cf15de6a0259d4c20cc75fa5147519a1c5f12282bcb870917)
(k 7 13 0x1146d2283918bf9996962730363a42d8a98523902b1ff1b730e4c4b45c1aec54c29ce83fc287e6c4523a1cdbd3dd42be6c74e60783617627e1cdbc0497f2d4c5c312c85c079487f078dd88e866173900b8b9f0fa09450b8db9968086301637620ecd9f89b09059620d42cfa09731b2d49))
(k 6 9 0x6d90c165a1acb4141f218b8014183617b1058d3a40a915e416075bae6365a0e877d08ac6b74fc1ca1c06d454f24547901170f))))
(br 147
(br 125
(k 7 14 0x2e1c0b4a46b1533090e78e27c365a12031096b0d9685a48075cc52be1485863ad448a60406cdbd6e58e8a92232eb40b891b73148fac80f86fbdccaf29011cc1cc5a13961782534ef1485b58e6fad2b603e76520f8a833718bdcee3e1d3962a42b98df78739f37ce6151b2dab)
(br 133
(k 7 11 0xb50dded2590740403a7ab602d6da49b0580c19f8d22481b09692d07a0ac2c6d6474a40585aaf016b661268160ea6958d84b48b50ead8161b495907d0b490a68a06fbed40b695b02c15c88799f2d45090173)
(k 8 11 0xb019b8310636521685afe621f66c854da0856c6024ef0b5b16c5d5e658fe1656362a0481687013360b7d01061268d848c616d7c12360b011d116fe0b08b7f53090fe8210e0b017f1bef16c122456c09269f405fc1b56c3b18ac682bdac24b4024c457b5cf96a0804cf804e797a798b485911500b1886792bc02be0ad242c01e3960b2b5f92bc8a134aeb58c004175f3e07882c2b4d5f92d091b73)))
(br 127
(br 133
(k 6 10 0x5a2ac226bccc0269092d39069092d290298d82d2fb6b6d010665f2197b81a5ae94ce579a74c24b4b7358b31484b480969531babb1)
(k 7 10 0x34cd65a053048dd8d580905b380c68010a96821c546c5d4c1705c6e343c2c4632d433d03915630a62a1b134f6c41b036a65a13563ea34048a8fa76ea3e809278dc6a68026c5f4f45b0c424e4b405a4039416d2d090a5de469d86b671501e20b67b1016096b2d5b025de0370e2ac60bd880a53e243944b58f27d69092dab25))
(br 107
(br 182
(k 7 9 0x1cc6c699e8e6368608e35492d825a5ab8f02636099ea1d8857a39885b474114c25290a84a6f9ed8b384a7d04d0c2b0e692398e56c051e7c130e66a921286929130265273475b1b0b)
(k 7 11 0x2f05f1874ac588af5b0b1d0113039398e6390b5b014709226ab029658531e2285ada381f5b2c6ac17feb8ac2941837deb6162602a60867ed207fa406d6cce3a024a00fa1d6cdbbcfc0788521ff785ad8080b1b0bc16ea0736a7d43172b4715001b17503f47151e88e132b4302680c7d88565e08e367e130b4904c11e3c7c475f16275284fc268e1602dd5b91))
(k 7 12 0x1ec67e0867ec61b73691acce35f48125a0e8294d072125ad6024a3bd0cc2168beb60c51424040903cfc58979d23eea568e07e921684d8f86cacfd0da49b237bc03f23a6b46998480ef7a283a6bdf5b670e4311d025acb4944901f9684a49de0e8ef8535a9b39361b316c433c6d09f8e66b1ac746b671896ad808e63387c2854dd237b27e0bf530969752b470b)))))
(br 163
(br 182
(br 82
(br 226
(br 121
(k 5 6 0x1802db199ae012c9c8018b2480233090313)
(k 8 13 0x39af33010903389196124a0206074040e809283a0e124b63a190f0350d490356da46904a3fe374921f5e69730690113129c89233a78e1a40e068084802608380fae129a402077f3743cfdc25349ba1e1262c1f1dac26586564a09ab4252ff4904c2501194456b0703a261eb612aa422b68386d89094266602130200c4c33068d5a41fd0e444d2b9848ce2c9b62c3dcbf6c8183a1cb49fc439655b0743))
(br 146
(k 7 11 0x865b0ac3b4e41d0c04d28025939471f898b252b4868004240134ad8c82839690af5b39590cc3c199c8381e31ebce4044c128086a6b070d4093a56dada4374c349d4ac0e0381333010967)
(k 7 11 0x22c6d9d5861e26184a56358106989199581c6a8604c4ab2198083c12878b4ad819838982bda5ccd435274cd13b88e6bb911cb20791d9a596f108e6b4f711e3e6e62c0380459034737469038956dad9c2bcd64a0035ee6d21a005cc1e639ae7f470301e0496da4ac4740ac88e6905609c7af013913d341)))
(br 90
(br 226
(k 8 11 0xee383a0e3080239e3a38184a1cb480274838e92b09404bc46414195fdcb635b983ee866809e88b5255804ab00e38330155c0956018e78e02d64a18dfdc6b0ead8653f1698020fb6b73070b7d27491746d6224fc40a83fcad124cedb5b9b486843691980d690386bd580736240701e24a6940340e01a53374dcd8c5b05c0532abcceac3332809c8013f90bf17892fc3322514fc405e4448ba1802330735abf17470313)
(br 190
(k 7 11 0xe42514c1cedce778073b8be52a4da391284c2481a39788395d959763901094264703cd004d2132ec57b5b486ad976070ec042e54e94070b85b692b009c8985d9ac3ce2c3594c3cee4369c4722f34b611ce43a53072257f76bb941)
(br 196
(k 6 10 0x478380c2534886320a549a41ead83836cac6665793f100ff00c05e53c5ac943455a25b635cca02073301bc81ea0d280c3d634313)
(k 7 13 0x7d26b1c8151ff055cc0c9788e9051ff39d3815734f702ac6b90547a5e3d60f4723fe04c1c1a6573410cb7666818008c828e61a194e44e9cfd41c89b9cd67f08e0639cd0542501806cd8c31898c61b4e1c873520e744c67a829e2f2009ca5b070130501066c24907a704c0e47418f0d21a05ce44c6e8f41c8e390d21739134106ed4b28c9a48e0a8f41cab2fda40749136343))))
(br 146
(k 7 10 0x124b606a129986d58fe80d04ccc1c87f8690ff010f4cc129986b2d5bc8074903461359733644b8cd57f118e61894fbd3075b8f0b60e1aaa40b76ba6e6d22d8bb8b69b9838680b9c8cc1c89648d33933ab1343)
(br 186
(k 7 13 0xf4ffc9ee02656ab03c080e2c8cc4d274c20596ac16604941e691ad948eb60564a65810f902549518130389535b67f38e470308e0715183a63740e5fa40c4d299cf50e7c030f50c07a8a154f10340e9812b2d58005947dc3dd460641447d704b56010e71256cb021f200f4a673d11c0e2a860cd89129f891e94470550cfe477a3039f79)
(k 7 9 0x6bab00e7a86098943d2f1031021f203039d70731752ca22ed48b7f3d43d306599ab1b6250d0f9039d71cea594471515607b53f9565683c59ea18391287f826250cd1d3ca508a1e7f8b3d039f)))))
(br 186
(br 152
(br 133
(k 7 10 0x3669c3e6330a74e204ccf5640cd64f41c6da195a3e669f87a0e1f8812b1f01090d17314256093f0103f0a9511d4c9415a84660e2799c82951cf4404d174ac9e8184a8564a09731e9f88333d430be77950660cce456874e09853fab)
(k 7 10 0x64a9585dcc610fa981f9eb4894612180084b08a907433b01202218241cfc641401026a400a9812e6d20533f12a5ac3e12563294cd62c8f819286d934942ff3e142486e6308c2594302f97d14292e3f67033d070d))
(br 102
(br 147
(k 7 11 0x4a8d1013d6107a02d6398010e8fac89853329f88638aa6805acdb008e62e3e4a07a772f9f4a82fb5f8c87a3a3e4a819a304c2a7c80fd182614468a8125121b9e983b84e1cd8fa8518547d7d444ed88973004742b961ac95957e44f304ae615d3054e36d9368e14bf64250a86b4fa30ccbfe7f0746625833d6707)
(k 7 11 0x945c25e90c87a4fd189847a3670018d066028e24a1802326b805cc4dbc002321d3f066df68e12a8c7c8626a60f44a760fdb44a1f90c4e0c2510db42510c1cee5fa0f54736a227e8c6b25831905374dd0f14443a1067741c8e17c8551612515))
(br 212
(br 42
(k 5 8 0x151365fab248be12430701f246e2b741312848081243070d)
(k 8 13 0x2189ac854ab07ca71297ad90c1c057a514a712ba851ab14412ca97ad8a96503a18c886260a28c1c1f209404b26900e3ea201d1f59308392ad25eb60ada42607430d021ac89a982e024874e261fb27d4e2503d47e1909a4978385425098b6320c82402464ed1b03a62984cfc40a8cb58260266d2a327e01c5407a7430505614d0dfc43e96905e3f21ad8a75b59131241f234ad928124087ec1f4a97ad90c4349070dad))
(k 8 13 0x26193f838120a0d3d11c0e2a860d21a1cc24f41cda4369c690f41fa5307154385015cf090e62d90c573cbe7c04a9c5f048ac281243a59b004959644d4c190fca35060249226a61289226fe0e04a2e3f3b1442fd5b281f2512b2d8c8280e5b01c4f252b07e0fba2a2a5ac262a43cc487c95928e61ccfc2fc75b0e78e025cde4733f2b6900fac9a4bd6c0e8d2e6561249070d4f3))))
(br 190
(br 130
(br 147
(k 7 9 0xe808060587b061d5b590530b592bc0f12b1de530b5b0115e6640878826ac0c8741d578587a1dcb01075640c94769e8153db70155b256b1fc453f8ac681ea181e29b5628e14fe062896ca31eda87b0ac23222ca47e15344d12f73d1d07)
(k 7 10 0x3f5907d8b31c94c5c7e068e07d82a0ba9819282e078045361191a2a30a8f51cfc1c05ad856d70a40f190100085928ea981850ad8c87403a31fc7f0303a025ee7a5181d295181f1ade02d6c594353a70700b33010fc7a14c07945314c7e039a2fd5a4a0159030fb13))
(br 146
(k 8 11 0x69430be860e1842404094bc424ac204a64a03cc20f1e9e60781602072f70fe3fbb07bbad80bec356a64a03f530b07d95a38a617eac93025b94d8453430a6328e0f3a218252b009654c010512aa619866928e35ca672860e01d0c079f8172c9c8ea6687561f626558043da91644c0cdaeac9405ad845ab0244a0b5b6b308a6863f6902b1d290c1ab33358b276874cd0c150cc7584f409a3070d)
(br 90
(br 194
(k 6 8 0x4c1a163ea1c99c0503f484c1aee1282e8e130942647cd094260ceff3a8e5e20614c94530d003cd43130fb)
(k 8 12 0x6d28bcc1df28182a0d033463a4720a771ea3a4ec47a37f7704c00d9f2b343ec3f2f96c0a07e0f3aa6238be0e2a0fe150706a79d6847128a8bb2b0c23f19010504a022db4868615f07ec36f706f701015863c3c56c1ddc7f298a67f11c573414c338e1fbf808fe53308b8499d0aa397880372c94260218494262e14f1c1717eb08fc1c530aa3af81813030a64b52690531eb0af838530d0fc4c3b05010fbeb))
(k 7 11 0xe02834830ec940ea0d3ccf41d5ab6094ec036bddc57b287d9f82bd94142630929fba985e67b5611c4aea6ef4800c547a0e8605e316068ece00e018dd304903590f41d0c03ad833011fd240d1c4c054b6d2861ac8b1d07030d1640e0f47e0e0044d4d241283812878c84a760a20c043f690d5bc10b))))
(br 174
(br 130
(k 7 10 0x9913ab15a26b6b216c7296ddc267415848a50593f78f77ad5b130703bd6adac83315d5929b65b11a197709070d0de8e253b4a611e75bc4c428090ab2164ed01cb0f4b29a4a001e3857336c7f4519070d03)
(k 7 10 0x1af2060472f17903670e907069e6b46b134268e3a84a133f13591de40e7c0302397881b3a08ce6b1d9dc850eddeb4610551c130380ec26b0551de40e7c2429577d2ee67007c7adbb80e0681cfc48e06b5d68ce770f19fa7))
(br 194
(k 7 9 0x984a070b93bd22a10c0c131ac94d21e61e83d43d1510c161f882a7fa06e76ad70d1d22a23886730189a98e316a06e60e0fa5c1f358799284983018986ca81a150b53d0744c4a1a03d61251141e8f3aa610c1c29b09281e3d47150367)
(k 7 10 0x7950e9bb0d1d8546b007190dbb8500119051ac342b2aee14c33928a97880386c299de4228c81925238aca8189501d03e500fac839553130953d5907404358c87402e0e54f4951507035ca85816b2b616cef2a2f7ab03aeb8509a32159503250d1f))))))
(br 169
(br 147
(br 186
(br 102
(k 7 12 0x21c398d924dfbc21d94870907c804841439bbc0072dcc24dc17a8126f0eca2e22445092115a3ab226008c27a00aee322688a02331d39c55ac010a84f5191d8543fc0eb2832268e848561c008ffa4819e98a99e3a7a3f2037973d06e7a3ffa61b33e7dcc3246c842a00474e715d503b461515e3a1509870544fd2b3c61eb1d3d8507)
(br 202
(br 90
(k 7 9 0x4d0bd73eb5a4076fd855a3097ce63ea0e6f843a287d72c438e8541ec8b9b2d7808e72b56c012145c0abe3201c2e015f2b56c5432d6ccc694d2245c45011d0027a0b8970fa9fe80e58bb63d68dbad694d7337)
(k 7 12 0x24844a9d35a4370fe5a6b56c652b5b66e19605691ba7d8374d02e6e6965ad5b5f004074901c0f9ab47e73605695b511328956b481d591127e6ad695b03ee7e60e892bea0cd26beb41c064e63eb12070453bb2924643d7307b9e3a268a8eecfa7ad3743))
(br 192
(k 7 11 0x436910a9baf0e752053d2a454dc0744c9b87c7054ceaf6501fe1f75f97d9473659f5145b39e39b8089228a259459112862184b4ad8be4907c8fa03eb60f91f9652ff126243c86510cdb79c498e22b28fc8480e282f5b12e7a25f9c550c9215a87a6851e40e9e856b67d360be2bd697670907)
(br 72
(k 8 12 0x860952a6c21886925e1ccdc274c53a18240550e9c0bb99521715093785124151ff0289a3b00e92321b81c567c0f90494e17cfdc37c915438504d0ec2a1fe126f36ee07a861f24903ab24d812860250cbda56c17ad90c53a1ac886920e27e82a730ff1a53405d522a129ee00ff2f55097ad9246b0ec3a151f9135cc2424e99dc3b8769e150c1c0750cf432c247e9c9b0f8ee4d4315df374f3)
(k 6 9 0x19489372142a0e86112862250e9c9f2f6903e5e0eb61250c21b38920921e98ff8408aa1c2807f9b835b290e6eff60a9d6423bdf01099b1f5)))))
(br 190
(br 130
(k 7 12 0xa90170e0221004022af80e58481286fe2e21826a4dc5580c05d3adac81f998e80898020a875643b8c8549114412ee3ac2074ccb201810ec1db09087a16d14fa2de5a78a86384d3f4cc3d611ac6b65011d0f306f42591645c1363998cb5b438cc877f1017f0ec718c28a023a0860977df153f07)
(br 146
(k 7 12 0xbe039d9b80ef7c3ed8435af87733afb08133f33011b6fa07da940fb0028adf776b5f37090665f070a4760671f4a35af839b83b070cc4d6417b82f76b0b5f0131c16db00a17bafa2b6dac2cc2dd695a56c1021f61243890568fe8fcf1da42fb4083ec243f343330862637d86947603fda407333095e2f7016b5fab01841e3d6c3f0921bb861070ef075b37172b6be431bbb)
(br 90
(br 202
(k 7 10 0x17548df21066275e0227874d613e74421da503b0a7f0543a7ebea0ff143317c05aebc1c3f6d9b6192998a3ab3a5004c202d7eccc4503fc035ebedb6b16eeda41857c04a95cdd83a6dbe9b6b60c8546fa6804757dac211bc7427dc7ad9b6fa27b8bccb36f5fa537)
(br 194
(k 5 7 0x77a61a4cc0a016b7f00c72af98bcda66b0fb85)
(k 8 12 0x3700a79db943da59105ea458f53fbb8fe718ff8180101c0f14b3a501c01693b335ac3ec155980e7605c034a055a40f1013b01be809a1eac14151fd8e660ea91f5524d1989adb05690fa4fd0bcd7e4457af8180b58019110e3d37b504cd21d97a80fb330be0e77be0843a0e078b4ed8798065297a81d0703c5a76e1584a901ff5e358a838914fd07f85f154d691bebe1d87886b159107d88a0fcdfa841fec303013feb)))
(k 7 12 0x7f1e90bde2ac7d41f9ba3eeee43290d566a0555f0a0602f3ef85030eac3766e1fa13c7c42cc7a2a1d851ff589eb3e5c502a6e1dc543a0e0ab49bee53b8bccefaf016b2ac44b0c046540d58fa840c79a7b81ed7bd7af99d2b38f90855e372f375a50a51b5b2c8360214a360e3e8efaf1b01030b))))
(br 174
(br 130
(k 6 9 0xee1d0c21b80f19d2308062e011dcb1ff087ab0046e125b7701e3565b01c008e9b848d8820b8ff8cf2e07ce00d9c8b0f88032f7a51b3d)
(br 202
(k 7 11 0x40a14cc00bf8db07850303d371a426b99bdcdd8208757d55e670707576db69c51b60e6db481d0734e5822838e841db694d02b5882e9028f434d9b9ca93d02a2803e4f3996a9851e83d9d0c82d7813e74e67a198e838c235475670a0569dba509)
(k 7 10 0x15114740cdb01c0de41b87dc78061b6d61f6568bec0779038506b190a81b3cf830818120dc243ee3ca52ac3ec890381bcc2800e69856b090fb0ce01df4c30a5e3f83d4fd0f41e15e40e7d0467156d603ec24cd76db85a7)))
(br 202
(br 208
(k 7 11 0x16d35a4ab011526100815dc05ad869af2ac6e8a134b120e83ad604d29981544804cb566a0caea0bd5a56cad13596ea6ebe16da426af96c22d2b99b84dd8098f9ba82f5a0b97d82c008994a1d2fa8675e0e4bbac00b79960aa6bf9798de2f3a5375f03)
(k 8 12 0x1514240f57d0cd40dc879c049082952373dbb0141cc3a0efabe0385c240c01828071ba7ce86407150f5cca91a8214f39808a91b804879c7a0086f3a19054fb0f327426808e86a4b8eef80ad60d41d372a4438df1c06bc7fcc503f0f527ae76a2c89a6915013962e00cdc2f3528594a3513d46937c7cb0d534040a9a94a027a197726e6be700216529ac24bba7057f06e34d3885fc37038a8e54d733f))
(k 7 14 0xe50921605efd3816e46ec642a2451e0a7635d38017f1e8ff58157303d790397003cb01004f415f25ea860e0f9b9af9c35c782a869a0254e860a0385b098f8086601690b7f411d722208580553dfd2e820fe7a3fd606ce52879190edd85f617d8e854f2060b6ee5590eb41666bba785)))))
(br 133
(br 127
(br 102
(k 7 12 0x854607f3b37d612378779b77948251f80a787a19f7a8e744214abc29d7802debea3831b164012128c6120c6cf675046f01c9a00b7a89125083c18137361eac0242c6488c600c8e985f6b418863f4f670cd094385000afb5a78021fa336245307831bb1)
(k 7 12 0xb20f1539b8339d0c6be32199a4dccd334bed60db18e404246300f3f008d98c64199bce80ce3ddc1605e986fbc3086e94016b02c3e6cc74eb6219041133b36ee0531232361c81ba519d187d848cd09b9a3642c617c865ee669ac1e331bb1ab))
(br 117
(br 155
(k 7 12 0x1e8ce216de95bd2206649e9a51260c6ec42483911f14ccc34e3a06c07afb8670fb488798f9980914d281e63ec27a0164983127146cfe6c248d8a785024921483cc3324bf818b61e374a0335f03048d80f33a724e2f78199843e9c064d8c29b0fb09a078a121b762061b6c24099d2848d81b5b0f4334f031fa3)
(k 7 11 0x873673574e0480c041171d92330fa0605add080964fc01e37de1fc7e033632520fc641f5bc523269010b60200f2c245c04d882c02e040b01b16f3303d63833bc3eb7b18c80599d790b460480c6ec68409ee7de3613c0483fd3dad0637620267c8627a86437731b634dd5))
(k 7 13 0x2c6d3f56c49b318a484042e02542c20a4bd426ead08438d9b72c874d091701606636eb564f82c0fd1b09b104d3eb1d589a7def2d4cb6d228487e20f15fc684523202de04d0909a13462e0614b8e03d501f9ca1d38253b375607c0c066167f3612021f62456c862914f367e122720607f8fca733379d59)))
(br 149
(br 186
(k 7 11 0x17e336384d48a80833fbc54c5248c91b8d86e87851519350306aa92685b916706e6154a7983f2a9e72a40464544d298763ac3cd379c398a88639848dd48af9b00c1236027e0e19a5fab004246c59809921d92887520e2ccf461218a843a91b351901343ce1450a19347e454430183f212360e00e6ccd1b013f05)
(br 190
(k 7 11 0x3fc520ec204d48d4090106a3f8081853ad80c6140848082803250a8523614d382a6137074f01c0b5b06e03fc9a1e6c20e03ee9404259c070520f522cc5404285bc0c00818580f031f3518a0229c1203660a321760303ec5f5d97e060bd6120ee120b4e0254862b08a8f806018d6c5af0b0c286508040d7c1addc3e2bee5091b073f)
(k 7 12 0x1d4d40cdd045400bf82a7f370c8fc1c014780b01a706a017f410509d07a7850050aa085b385d82c046a2a0475f37379a81800a7949ce2a33ce8048fd4a746b013f07176354309ebb0109558024d1bc64013f03051bef)))
(br 155
(br 117
(br 170
(k 8 11 0xfcba74c1f85ef87a27b78dee99fa50de1a9ea186f0d4f50c3c46d8d4fc47e43ad0fc2e1441ad9061a8aa184f419067a155b0b0a310e5f153c74cba8e0c0d9c278730a27b3d78037d3092827c290a7f8a2b220c85c7e1a8061f72279346f1974802f593e44fc4303c0c5f1442a085b85012c249814fa521400c14ffb442a683c17ee40c15bc28d3d9e6e0c2ff76edf673d0c2b64de9831b)
(br 190
(k 7 11 0x13f154a7486e9e3153cfe0c0fcb38069e082beaafc513e9437ebcfe0c6c2c2de9447c54f08e6e1e60028e9efe0666e8e1d34a6e370a05f47c5eb3f091d2fe0f18405ad8791c7e45bba694a9c51cc2807999d2aec729f4e004c200216b60310d851d9c3217001a47ad9cc516c12431f977473f1f)
(k 7 13 0xb6f8a22ee1427ac0bba43cce820f50c16006be6a0187dc89e02cba14973f16c5f030fc501ff0517cc5079ae4265d3c009247e5fc05ad86e130a2d8be061f4a37de0fbb20609a7d8b032f42827bc81b381ebba7019c7d2aee147499f167c241969e06ce3e0dc3c0fd3c0c7c4299f1481066db3785a5091ba3)))
(br 127
(k 7 11 0x61171940184ac586ac1348ad6b60320c750361012502e0600cb67e02350f1b600b588a7f3635a8e7c51af885b612500321f7e9bc8b5613584a0822bb97e6c6b09052e99b43a7244e952b7cdb2dc8e98df431ae444303670ad48c7ad8d6125b94c721c8d4f50e16c4592f80244b6ec46c9d66c8974d8af8186b8f027a2f7d29ae9c74d29ad7d6c1983f28b4a6b091b37)
(br 123
(k 5 9 0x1b079f9626e279de9b3f07817991c0fbc7781a080f215ffbcdf3db1371507e06a30fb)
(k 8 11 0x7d8b202137a4a60fb09b8eb26e1d2efd5148dd8461078b861374d146ef1503d4c040c22a856c6b13f53ccc1f6045533f6b6501f05adb380b830f9fac89b2f107a41588c21789984c2a99229b244ce7a41a6ac83ecdc03f212cede03d9d4c2693f46c1ea7b3d198b2220882eb6706fce279e80b19d7c04134057cdc3c6fbc048fc864048047e59c290240905808fc9f81b9987f375017f4f9b0347))))
(br 159
(br 127
(br 170
(k 7 11 0x9f2227acc1f85ef8024dc540d8c4f1280e2d824dc545b0191d31b46f55886062e184940550d8c1c31d3d6db4645b18c6361358484d318aa19b88a690041c6348b69fc286b5b1d26e0a83a18025b0b18c038dcb62ad722164091537039b44a06ce2057c834d0dc8144d5a184fa51b45f3734b5ad84fa51b4cd696b090db593736816db25031b)
(k 8 12 0xc030034a03091b0a81ba55dd3f794a07db58d73e6daee9c0cb584f19a51ba308610db44a06135442045c6f0ebe4302e376d36c940c6e0c6d824073e216954e36d79dd0c41839b46f2284d5f83370871f62a46e861e6d236320199c377916c12024dc4a07039f1520e2bf4d0a07f935dcdd0c3fba5a401ac9284aa90700c7487fa18243a50c3fc65acad8df7f4d5f371b1563))
(k 7 10 0x7503e0db1e5d581fcb375901b06d64748553b1037b68306cce3f460d82c00424b6fe3fde0c82e373f12c80919a9630701feb06e2a008c8df793e528d94a671fa302785cfc889f4f67001152854de4170a06e9f8ea109e8adb05ac8dd88509eb0830cf87cdb1b59cb6303))
(br 202
(k 7 10 0x1e4a06522ad52ca6d0a2061e6a1ac3cc526f00d3c63148c67e5580cb664afb7a7984fb131f38384183f2b363430dec6125e22cc4f299b3a567620121fedec6be2cdbc521678f4a28ca5ad3d6cdc768db666a07e58c63ed00ec635f79f82f56d134942fd598e128b661e618a1346ef06a04e395312da25b34f0d644a7f7948da2896c3c6b149064fc5076f01)
(br 186
(k 7 9 0x699530a860550cd442a19b8b64310a2a6a10a862a6e9e60de6c071baa50c28d596c372a41d0cfcddc0a824dc2de28c59b0901136120aa183c88de0fe6d449b21c1850e7cf84a2f9b9425f07670945f3709abea107851503)
(k 7 10 0x2959a8c294d7670a34c3b3f59101f783b09f5e7e0e638ecdc1fa787e760337d62db945ba3076da6107861090d63f0f10fc2d6c043baf81daf87d9dc2454b58ed0cde6e9c41b79de087562182d6cbdc4f03b3850b78ae90b60e010b1d22a4bb781b39662500cb30913d6c040701cd46b5b1591b1))))))))
(br 175
(br 170
(br 143
(k 5 7 0x92190540185814ad8e878d85b32a798b414818b61e351b3d07)
(br 133
(k 7 11 0x1560a0165614e5405058d84808180901828508581829ca80b495f97c6c0c24041c370126e0a031bd22018578acf51e0c6c1e74248580224845192980f383309025b41b0242c06140c348d2d612ab0fa836d0305d5)
(br 155
(k 7 9 0xdb586a6b0f53c64140aa0d4c418d864768aa0d4d843146e446748a98df33c19ea7817d946cf4d41c299e853670b03d53670302b53650f5646f032141f90f345be278b706ce7a0e360383146dcc1f4407e43f4c57307e79147)
(br 161
(br 202
(k 7 10 0x13c6a6e0901e6a20c0c4f0901c50d635bf9b906da0f290246d032b0376b07af8da7d0310c037d1957e0eac0fd03f58415350d5a421704a7da00ee5be0c135422b830f3628a5aced315bcd5914f07)
(k 7 11 0x182c56b2d0374fa70ac880609f8a7a1ac1c5746542b18a5a91690a8070616e441f6841c0b6d034f6716c00e2a86c606a0a83b1a1979d680f2b0385817eb6a787aa38303d6e15a854c18dda1e6b73b54e841c540c048bb432ba70ac0f307159185))
(k 4 5 0x1b5b4f6d28cdb1b69)))))
(br 186
(br 147
(br 117
(k 7 11 0x358ec1b04f54d1b6b1d67a01851d03d037903a7a86006cb5e1d9ecd843af017b4431acaf650321124cf3d1d1b830e765af0655f2dcd935ac854d8e873917aedcd60dc023f61983f21fe5680e84a1e700b2d781f99703f2ce850de7937d63a7a2a0d803048da6843018a806360e8bec694d098505e6074273e1443d30939e979503f42da18273c0ff0ca51d3dbaf1b3d73)
(k 7 11 0x4dad2b52a850df7824a6a19c64509a9043778e6126f527782404842b1dab7d20243fc1504a685315028129a1dd0a2b36b606fbdbe09012106c538250c0fb9505609370257e46d342b50e9c431b004ad4d15a9b76db0985736926c3d1d03ab60ad6cf5cc091585f1b02a6d6da4056361f3f301f3f32b512fad81d2b030453d73090113))
(br 149
(br 127
(k 7 12 0x156030b59c0084aac65030cb560385790ca0641d581c6f549db9a3d374a126a041c554f0a0be2a0ece8605eb6ab56bb80e3384c884307dde4bf561f617803d08be02332e568a1368c9953e42fbcf09039510c1843ec04246187d4ea1207360c2120e2898e12021948667a8c183487fa050ccabf56142a617c1c02ca2a6e8123c97e841c0232559922fd08387daf0183031b)
(k 8 12 0x4dd298789ad204a38e9a9370855310c126f522ac135203f27309a915024b405baca13752120a28185a9ab01f99b09010fb013594543f748377aac9b09010301ea03e84044304d4d786700e543c04caaa435e981f72ac3ce0bc7dc64b0aa41f74d3f918606144d54bbc09e3eabe5b09619b15037094f10e1420f2465c7030497d88607d7254206099b152a1512840c3c430040c18e3fe9faa73094d1b07))
(br 143
(k 6 8 0x92032541d1b150c81e0e8a1af653d05491169e81e579e8db9827be936ca2a1245165355483d434f1b1907)
(br 133
(br 161
(k 7 10 0x719206079bc1c5c0301b2f509072b1443466f1c241684b285b15a897e2fb738f40fb9b09070fa57cd83dbc61afc24ac1581c7ecfa0fa10301012022180c1c20c6c1c5b15636a217e8480b7830e4807420e2d806fa3e88b8e12029e20e844345002038da7a88af4b86d45060c31b51014f7d1424501092b05)
(k 6 8 0x4d81f62d690090fb85730280487dd580c0b4259415b281808b922731de0c27af80ca71ea187d8b5640567a0e05830d20a5a012021f60db0ff072b3d73d5))
(br 161
(br 202
(k 8 12 0x6a83f201f78ca031f4f2a232afd58fa15e9f8eda1202368da8607818ca6d1957eacd44300fbc5fab17c1f91b4d5454fc709370f40f9a19526380a896663a784b68060d614d6b3510f2b0af5f0302a83af23ed84d215e3e6a21baf9ac2881430d577678f987d544c7090d450c1879afb586a0247d43d430f31f90b63e61f5219c6a10300c7dab2850d7c50b540fd0f37f71849aa15f1423e645c7094f07)
(br 190
(k 6 10 0x28ddc0601ddc07152bcf50c0320d941cd590a7775a041c5403a78d32798fc9d9eaf8038a81a440bcd3c3f3a257c287d95eee122b43bd69b95a568618eda0207e71c3b5f3709a7)
(k 8 15 0x5a53bbb38ca01038ac1f2ab04806090062bd677056cf152ac3ae79587d801a88aebddd3c615e40a9695eeeb30126e0a838a7c1351f907b5b0603ed3c25d3c1c5407d9bd38970312e0e1f62d3d6720c1f3771dc2407da79e86a1c959a4390d4567a6e0bcc2f1f11b25e5f17eb43ef9e7f21357c242f38107152b45607d82a77ad37a78543006094f5780fb4f3d04f432b08a699109a700337090e4ac03218a10309071595)))
(k 4 6 0xec836d0ec1c2850c5a3b3d69))))))
(br 190
(br 146
(k 7 11 0x6d0783b07ad83b6d090109eda0f2b03cbe1aa1824dc0126e0a320acc51be1e67a6a2a8f3a01f602327683ecab1685a5596ddfb564e44c15019a399416122a017deb65d848280908372ec04841f130d)
(br 130
(k 7 12 0xb20fb3d2b02a178d78582404290304f5f9578d832228eb0861191f9016b61ea1c183a38b2830b21f7da037060f3a16c17f446d841c08aa10b5b070ca0bd10fb016da2ff45440fda7a28df420602322602a8609a9018a91b0472df48b6a6c22a0e4204857c2c186b9505e75f0a50964b7d62a1ac54841985222808fd9c6454d6b0f584741c0650b5b5903aaf0b0183130d)
(br 90
(br 202
(k 7 9 0xee0f3a01ea0e4703210a68e2f9f58a07add8e70d6b070031f1bb09a0e016b21150216107374b9070dc021483afb590a770051f5a373dc85ba2063740c0f50706b0fce8afc8ee21b307c45e65f3af05bb19)
(k 7 12 0x3701a38060f507722018c26b5f2d9e868385b07065df3b19808dc47032114cee3745644bb2d0a6c577168be3d91073bc0aebeeddc5a1d85644143b0fb0042e0089802d1b35dd223f229b37b4ab6105f01132b417bc0c6447838ca071bd485a261a4ca02578c8cded130539))
(br 82
(k 8 11 0x72b26a4188365ad2b20c1ee569e8380a274f41c2bc644c20cbc54250d78390808d21ab60e5640641097f8761ef72eebfe3bd789e7060e9201c8f3a1d00247032106a8e1a8341ea6b0706b072381908a802ad878d4350ac6a1e0146ba27786ba2c5af071df5e6caff44040c642bc1f44316bc044c019a2568e077440fd7440cb75e0f3a2bc04d2688d1032dd7838684907017899b2a841caf148d1af07010321831b)
(br 202
(k 7 11 0x8eef3a1d00247032111c00d7ba47a0e009a4e9006bc3a3d070d00e3641c040c860c1ba383bfacd11f1af3d29835af9f581a3e3d20e1b80e0089a8fd66694dd2c51f103211500e010337414828082905371ac9e775ca441f9c0dd0c1c7703d116c55829b802ab01f9073d35651ba41a7bc28351f1d101527af9f58352f377ef03af19)
(k 6 10 0xab834f301c6a0d01c1a1feee0fb021069340a1e2b60320daf7707dd580802108356c0987dd5e68418384f192ae0c141a9e6913d))))))
(br 182
(br 202
(k 7 12 0x35431ad6c642609869564219c1c3486815108382db3eab482b5826213301cda012388fce03f62602473d0421fe0a0420e1148405ad340c1e86803b5accd2320b76121a44c420b2265616f141f6c07aad878dab9249a83bc1d2b6b067144c04216e878d60fc854e6ca0fcb3c53b9688e99f8a6c8aca64f6707067aa2147030b)
(k 7 10 0x10ad8565b0fde6835194ac3e4b67a6e83256198d50c028371439655baf004198390835730d4906b214d01519e7028f5e4210760e0519014e63c03670918a024dc7e46402d64e44c01005940a42156d6421b86b4d69730d0ac014df6c240dab67a7))
(br 174
(k 7 12 0x260d6b0fbdb5d82fb1900a32f20601f6320d85a70b23b8383d67034705b07770640c4c3b8f50a261a3e03a3d034700c1c13a0f1eb61c6a1071903130ee3a0e8f44c340f503b8e83a3806273a238a81f61344d1587c4f6ec3e0e09a2fbb909b5a2fb7d0703167760ad524feb6b0519091b)
(br 180
(br 202
(br 167
(k 7 13 0x21d7a3ce83443009081b81f965af5f3491cf426a188e370307b981e0101e60a0f0fd1903c32808deec47218190cb80fc8d5fc641347c74a68ca0b771ea01e6f3a0129afb8651f94287e90bb805078c81a7a0246404c89eca87f3daf11fa41347eac134dc0e3e120321eb)
(k 8 13 0x34a68041243c1c07dc81949082613c1c841a8a610a7819b8211e81a3eace82109b76d21a1a57c1634924420e1b9a44887e8041f4d210de503c912741a12072ee61084203c4ddc85970921ea7a382e13d7c044d4c0c4328803142b65eb0a10879341f9278b669eb3d5f09a061310849226715efe27babc1e6d6ee160e01801210abd57d5100e32808d64f2bafbb0902bafbba70519))
(k 7 11 0x84210843794008c80e038a9080ab98384c024dea40e421b2a0347c13108580cc2bba440f80924055b0be5a70bb0701ce8ec48838084f54e540c48dd85790ca81828c84201484ec4710818a805024b70aee0345b058f33a16469c0390807210d1feb))
(k 0 0 0x0)))))))
(br 133
(br 147
(br 173
(k 7 12 0x9a2b0b482c31220818308df78f837d503fcac0af1bc5e31d0938b6a1af8cdc7ec891ab126ab58dc3fc5a8ea2b0838c66dbb437b31b0830e8fdda8dd0ce36106e56ab018c6410d88b22b63eb22bc456b2d01b040b35a0c068208aaf1fdac2624792d4ff40d06360dc7fa06018891b9fe8d84b1822b2cac74024a25fa1e60e95b282ce59581fecb5e371f01)
(k 6 11 0xd62c819c180aade43acccb53a123602f742c78dc18f85a875867410674434a5f1040c3f5607c5b41830e90642022cc6c1dc5018370602d053a19c36b7061d1f5929))
(br 159
(k 7 12 0x318cf4286c8ac61213424dc73010cd46198564d19a2b1d582f84808292d2f82b1963ab050c656330e6360d87e8c4d2d0ac9a3363ab056735185a73291b0f826d5824563215b9b1808183eed147060399f0dad8496b483f8fd1ce8560ad7f41f9da30ace4641569ea3fcea283187c24dda5341b3188a691f2b7307)
(k 7 12 0x378081c835882407d992958c8558c655c09f891240d583dac94ac58d5837ed4359390432d590b4024252012666137158ab03cace43ec149b82848a3aace411ec4cca31f2b01fb03470e415b7d8a19bac8075846ca405489c8c20cd4430b6c0633a5091b06119818d8fd18df1346757a655c2806ce028cdfc2f8cc243f999343347031bb1079d)))
(br 147
(br 117
(k 8 13 0xe81d01075866c69802821b00657bc549580c1baa43f7542887f91582c214594058dcc2ffa0c04efbaed4739374ceb1b7f0b7062df5c2f78a154d79fccb1b8ffa2f30f8ef93c3cc2b2086e1d0f374866a154d7c2cd8123ac0915acacb5bcf7fb4bc8851cf0cf2e5e33dcc243ec6999fac3e20df4cbf2269f7af3c1f96999e5c0d8c542f736c1e20747e49e85295cc246c528d92ece09efa8a20a5dcc971d8503a3)
(k 8 12 0x1c637562100aa2b2d58c815955183ec6dc2883de04b18d88b225587191424047385516ad9439ab78c0abe9cd14dc6401e236e6db218e6126e0788bdc0ff1bab21a9037154d037ad44b986e2a4d83a365201f32f115858ab2ad8910d7de16b61ce8c3f253448188a0642d6c358a8a4955198dcc0d3404ad0e7de08aea024ba143fe8c0c0ae6c542b17a94a674287f8ce8d96ac0a9ccac0cfbe645ee0ce6445091baba925))
(k 7 10 0xacaba9142322d9bb08386e489856d6459065f4450642bce228094d840c070520ad9c3595f48acd8308489e06362c804c2a7464a00fb01b38a8666c0ce12360e06c64976703a3479d029a90fb00361549b83703351521))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x140004110000000000000000000000000000000, 0x1101011000000000000000000000000000000000000) :=
  (br 146
(br 108
(br 178
(br 74
(k 7 10 0xc8b759b2ae81bd286663aa354dc33175d1928687328c928151a622bbdb831a2bbd98cd480aa182a676e225decc5dec1da76340119166b25999804c44c228d7be3bafa81da51fb0712859b0881a55999c68988d2f52281ed28d6ee858ddf370d)
(k 7 14 0x5984c1a15366f6c608b52188bbd815916ccc44c1b1214818cc5dd4aebaa2959f660bbabd8b345056ea0ae96ccc44c3134c8b1a1a6619ba4330521f3a01ff2ff3c8fce94cf549c0f191d456598a51dd8ca5663352f612833df22838680e8ecdfa5330d28c1ab39d0023250cae241e1596e3f65d14a57666662260c875615d3551))
(br 186
(br 145
(k 7 9 0x376617043853f166861913d4876a79fa5443204266c5ce43f2a42ef20b99352861f87e4d439505f775f31dcbcc54af9473e6c0f89dd7c598bcc82e64d4a18d8a87eb307e3f60573ece6c0ff24ea39439531)
(k 7 11 0x13e14e49a0f00219024e66c26a7809393f71375614d4219c87543950e43f79218862cc5d7e6c0e45d0e5444c405185013f190b24313e6c092881207fa18b84f5f03fd0d6614fce4289c80b8e63f6b30ff0ccf4e50c3b9f916770fd660f99589e739e87360cc7ec6f067925603fd122e333943953113))
(br 174
(k 7 11 0xa2066393f0cd74fd41f9c8fd5447f40d01699ea92865391986c68d50b9282d89309aae82ea97b7901a43614e6340985f450a1aa14b5748d175dc334e86abba213a4e355d3d872270aa33e072ee7e1663352f60362c397752c683f2f111b86fa75099b)
(br 182
(br 133
(k 7 9 0xc887598b8043b214450934d0ccc36340fc1fe869b1704333851fa6c718fd9648121999e869c8333922465719c8cde4003a6f266204cce42459998660cd3f5129e199e8b22c9122e8244b49da3b330ff394331)
(br 147
(k 7 13 0x10ad2723584a661a5ccd46506665b90ccd165d3790afb904aca1943fd12d3a69f794d848e32c8cc1c0ff08ba68589199295e89694339310cc6501ccf4c330cf4de4134ffe9493b91b0189983800cfa14e5a5e536121d2660b964e74c1ce980ff3985b9438d)
(k 6 10 0x59430b381a5103330a6610a86660d289d30cc1789854339311663110ca4cc1e0278eac28fe998345e4ccc4246c988634a0b966150ce41b06ccc1cc28721ce3829b9e79f09355d)))
(k 5 9 0x1a600d099f81a7ba6f204db98d1e868dcc83f531bd)))))
(br 123
(br 90
(k 7 11 0xb4d9a46e72008dc0fc8083f2d2229b8714d82c05b41464058194fd26c8b280b02c1f35fcdc8b28089a1ca8c01919b37113f039011147352ca6d01ac20e1c4441f9c59435a4c41f97e832070b8170b0b5521f8b546d31f7ada0c81996c78381907328bb08ad8f05a42d1c7e58a38f05375d)
(k 8 10 0x3106f3ae60dcfce41855c14620dcda0a1bced48da3697c8c47e021c404a3990022a2b8fd143dc51a44fc91579d0f1900e0f3b0011929710fa5e6d0dc1166645941b87b9d5f4040587b80aa6ccc8879f8881f865b6a4330463c6d44baac82a2ba64a328c761ff1e1f9c546056458e5182b233aae5e0a6e1ca8c510ac3815191b9143dc8f06e5fa4589288764f288e68a150ff990f5d))
(br 117
(br 90
(br 130
(k 6 10 0xac299c34f6103a29e60561ae70a62c60031a309eea8c4267b0e40ff3085f6031a1cd84c434b418436340d3d94815a798c0d2db918403a2026020d2bc33171)
(br 70
(k 6 11 0xcc6a9460a00b731a1ad6699d8a9891ec3fce6fc33ad05c33316a8104bf1cec15b4234354b12638340f3133b08d0d2f53361)
(k 8 15 0xe20d3680d09b09b40b989ecac30c04c58f1c0d1887b188bb68e23f70b93a2618cc4a58d0d618905c176d0c6034267e25a6256723d8f62e30830d03a685392d319c4c43418809844ccde47b06ec62a0a97c8c28109edf204cc369451829161ad66f9dc683b30d8c04630d310347b18e3856569bbe81a6d81399b1042603dd05c43398b183e60f700a6e6140c481ee6618863aa3d8c45c310d392d43)))
(br 94
(br 72
(k 7 11 0x3b0272a721d87613399b0525e9dbda0821437cf7b156a872150d3d07b9e2a4340d179ec281339056e61b2a62c60228cdeea4e4c41e916d116614c4e75439468598b688b30a621a5a07cbc14855ec270e54815370b91564260a8c4320b6e2745f051907bcf370b86456442283e632f37054333107e35640cb18cc1d1f2b0d57)
(br 48
(k 7 12 0xf65231234c21a01415915730af8f60e856bc0c655c48b572f3b04f8d0af6e62154505413db98a3999521e8682eda1789d188547b18ebdb8376502b209852891786b08f8130bca8bd7b09a0953360b83481592d39)
(k 7 11 0x16f1a29417117e660c74d0a725a18b18871ec62725a638b21c31988681341318625a73a2174b4e32216f1a29076632ae209cce62c60676cafe54c58c47891afd5e2c1da09c40a85659393d1b32a6732552e262c7a2064950f8a81937bf57912f)))
(br 92
(br 66
(k 7 11 0xf63195102b23fa12d05467131819a92cbc8315303462e61b8c671273b9534d2a3540a6ed618b1abc482e9b80698b1b0ca802b5463157d372440983432d60cb1c5b0abaf86a854ce7a164c32a62c6189ec8d1886b886148ce830879c5a4754f630a44622602a9a6e234556405474331691610d571f)
(br 78
(k 6 11 0x205644d3713a262e8622971050f00400b7baf89a81330290ae8a45bdd021e360c53a050f8f23c09c0998316501054388c8287131130f7901a9a069022606a6ac82a9d0f1f)
(k 7 10 0x89056bc720023a2377ccc46ce8c515c467c88c20100232188987c5abaf81a0a9583e26b6a88b21f0e46e6d338f1349b1355cdd7eb49b448063a336724e661473a8a0c4cc4c3c5913a5fa450a878b92f5354629d0aa285abd04e6ce4ce3c0a8c4004c745c66c0dc540f1991698057d00232130f8b575f2ff)))
(k 7 11 0x720d5f50e4bc50f1e2671e15c31712bc300b0e519c4c69a5198caf161c654310c5c47f440623ee2572bc32f014056d01a9d010346339a9650afbe15e751c0c7466ce4ccd502857630c6f257891aa31631f612f51))))
(br 111
(br 90
(br 133
(k 7 11 0x3102e3405c69981dc17dbbe39fcd8c8d161b887f3662c609f71191c45b1a31790e23f1918cd8622f9187a67e16760665a620d32d794d85a16638e7d048e9a14b42c16c8cd9f9c8319725a7e3232a4c852d082765f27224dc409f178e5f60fd164c06dc81b16165b1a5098693710b30b412f930c5f62cdb466162fcbf458b932d311f)
(k 6 10 0x3901fb961b8c6865393f00b2d1f0332dc73898422968f9892822469c41f4fe6d8c76320a0e5a4298f8a6664a1c9f87d2d388cc764d87e34be969c8372d1f8d0d))
(br 92
(br 133
(k 7 12 0x3a0e889d8489d889f8be4448b5c5264162ffdf33089dc688b5f0560a5f3f09e2b3f0f0114497eb1ed432624bf53c2fd1d18c8b57513b190bc56345c624d15f005939c726241db53b144790fb8956a8a1e037bce2c687f84bb70ec2b4f533f714c3a5b94cec2cccc418a67364d906d41e5f218c5a7e2318b49cc4d32f5232a9b3f39)
(k 7 11 0xfce4148787e1d0a80f3f63110da3684f455f3f1165e5f57631f42fd045157c26cfd3c63345c4c48b13e455cbfc31a44fc0dcbf48a9ee3321e320a116a214878c8be41c6743e34116ae5f8e5f05b8e273914d1a661384e0b4a6168a1ee990f3125))
(br 100
(br 84
(k 6 9 0x9b393f15c08abe7ec6228e07e3439690d0045157cfc64760a00ac618d9d5c649b3907c1defb3c68c6509f9428e1f310ec3f392f913)
(br 60
(k 7 11 0x655cdf62b8803e85c4fc08b420b8d711711038879f8880d99e36915ddc5458c0b052ae0db184f2908b8a8878c8283900aa2c6d21a22d5c1d82b88e445ab80b8b2d077be1d88b8c6831bb866d08fc5ab8b420b066408d0af822c50eec60aa2e262019e2b8c4989363f392f913)
(k 7 10 0x3fbd03ee21c5a4393f0b634341f9c43d1a0a3c82c1dc68e2631202d7ecf25642904c61b06dc52c4c0fb88388c878287e34b88682d3f338be41d8c88262e2269ff72234140b4ee346306689792d31138b)))
(br 86
(k 6 10 0x13015b41303226ca09b6839470c51a4a0eca61d31468d19b3913332ff0220999c77678223e33662c62f90d50cb1b38130cb191a310c44c7ddc19928333113a55775)
(k 7 13 0x1e43f952b818b8898f978309286226ae0da67316317c8188658d9c0162464468c49431131f7711c468c47c318925a5572f750448d0e44c130f870228996dc81e1fd903c7dc1f2f2243eea238440e8e4a10b51464be44f0cac0763a320a0fc76320f8ee344531136d00bfe34b4afaa4a14cc47219c3dceac38d13330b)))))
(br 105
(br 90
(k 8 12 0x6a88d1fed8ea331c76ca4141376c727e0e20b123304d85addb8d0d038c6c4936635f1b76c6451c4b6d74e30e4fc4dd18db692d005891cc3fee5c6343446d98c652318a8730ff17684da76768ec07ccb50c412f94f98f376615397ba906386c6c485d112f50a3110761fe890d8d07d772c0738e1c86c69743fe4c0bd74ecbe33043458d890511a10a9b4fc71ad375273660c87d2b393f18c548f07f873126d3b7b17)
(br 94
(br 72
(br 178
(k 6 9 0x1221307e318aac87e17e44545c290eebf6752f60ee6dd2ae94807eb1bd97454772dd674b1a3a56efa0a96eb322d4af8c8281fddd0b1a2e3588a31be8c82a1ea2b9d48328d690d)
(k 7 10 0xb27baa132147e8d0d08539a91d8a41cc29fbd8a9151481f114f3c566c069c90baa21442ac8af3dec54f41f95e8397b7700b7a3dbb8d819779b01e6f617c1465aa03f2b2f6721a4e43614fd8c0730a5baa130393b0fc41ff662e0eecc59cd885b32d39a97b2f9))
(br 84
(k 7 11 0x9d07cc0ff3359031ac9e92817d2ab829481707e564fc440559cf47b2097c83d104be4ae5e0fcff8b2dfbb26d87b17348f87882a1ccb2c67a1c8264a86dec0ac67e0fab8f99593a0d234140e4edec578d1789)
(k 8 11 0x5236e2448ba521ec7fa685392d05202ea9698e2c0e4b47b63bf05f22c9e9cece88089fb38ba6a90a567e5a71911c414b197e0347cc7b2af162081ae20a4e2f63542a0dbf3d63d10567e850192b35444fd9ce22696402ed97881e9ec540519db2b44abc897815029aa913f590760e4fd6552f6052f102fb1d4bd814a41f07e0ac62214a748d0d11a1b3630835527a0dae313d16cea5ec4887a450d6315ca4718d05890f7)))
(br 100
(k 7 10 0x2e03c76c638b8ba0fd051d64e63c318287218cafbe2a45173541115475f05f37a0143cd506816243e1180b121145cd21fe0acfc0b61564e51d3fee40b8a3c7058d05ca3055d0a463157b8b00a671fd09febe361f7599)
(br 92
(k 8 11 0x30c789a5e174cd641e0727a5fa330273d4b05fe671a1a0e4f49a1c87ce8985e1d97e8db5d132f6c62a3d9331a5d331d451a55c4c64e8458cb1e3b6d5cbc9ca30150ff0f75f07e2907fc793a43948fecc87828a39d08b575683dd7c713187d913584fcf45b1ab978c822a78557ca331c91db572f5d0beae2682a3ee6390e2be22d5ce25f1a1a0732fdc53b0ae5e22afd98e3bf2917c2455c67632fc7157ba9)
(k 7 10 0xce9b688ce71b98f1331340a5e3888533b195c7b02b897ed80d250988d0353a7a4a077399ba3130333f594ea383d974ccbd5b60b1e0559c132f904c1a12a680d4e9284cf4db05572f75)))))
(br 112
(br 66
(k 7 10 0x633107210d8c7262d21a2cf1c220a318fc399d4702e72a30524ab04ee25b61f712e415674290c1f9c8db1f9118aca815171f637b1c4170c4329e1d0c504ec31630f4172f95187e8563390f46db88eaae622f91f13)
(k 8 13 0x7b1c44db7863d9a41dcc55c4dd416a7d81357014f613637911c2607fed8260a82662319ca3998f9a1802344e4988985f2324c59decb47b06b8dc814bd835c40e4c44c397b2dd104536b8bd8192f9258982978dc5ec4b136f9044188a5c4229b5c6cdec2b8c8da893113c904c157b871124489969c8261b863d8530c489392d7b171ec14189695d1c0fce50496053a531335713750b))
(br 109
(k 6 10 0x2a8e1c87f978915ec0a0d87ca31cbc898593f4e81422cc83f71168587ea2f61c43732188fd1216518e5444f0c7b0e44c310281f39139923)
(br 113
(br 100
(k 6 10 0x393f470861b996d82a660eac62a3e318625a10d8c5a7e72f61c84c841990ff59393f0c6a6b31328e721d42e24c44c098cc094c8ea86c6169c98866393f0d)
(k 8 12 0xf631c763bf0e43fb200d3104cf77231cc7458f640ddb2f04cb56d87c660ee7e0ccfe1536c6188fcb4e5ec1c9f8b519b19886d69aa12af2c636d8c7ccc419cc4441a1cbdda87b1edfc43c47bd904c157b1f31f06313310546d291cbd8133d87f81fe4fd0b1f3337510c0d619f8397b1ae622613f4c434cc26dcce21c9f868eaf6034c6430e4532fd03fc34fce26227b60169ce180ff2dad3a9889838e1ab4ea62157b1f09))
(br 115
(k 7 12 0x621a47018a88f86b984a0e67eca1a7201c55e2544158c761b4141bb6391907f1dd99882e2a1d854369d805710db19481238ea2e21b18f5a86c6369dd98c8660fc6cd14228a85f221cdd98c82f14317397b)
(k 7 12 0x4c320e7640688272263a8e51f0c0f9e49fa2605fa2e05a413f2fd13390c6f2ea8f320bc664a1e42f91f990e4bc1f03f322f392fd19899181ca3afd83fb21c82647365ec7c13db2f04c13db04cf63e08a624a0c45d1cf6133911cceb45f536c956a1058e5a99b7ebc826089ed8db6106f4e7644702a8e1892ed8153a47a623947331f3754359))))))))))
(br 111
(br 133
(br 186
(br 163
(br 130
(k 6 9 0xa2930a14519cc9a20f70cd43177e1983f68a22d0ba8ea0bc6423420e72f87a2a206198673e1981fb4f454fd508814f32d09)
(br 178
(k 7 10 0x126c15280328cbbbe1813979182723498bd86a2085e44e086fd1c0e2c19238765fe0bc9ca5338bd1e2400c7ccf22f975e9583fcbbbaf52dd41f33a877bf03042ca335f07193224ac14452151ab)
(br 214
(k 6 11 0x24c8b2399015e1aae0433750f903f97bf3a818f98661b2ca33ab498664732287646722542478bbf19c8c45239427eea06f232a4c1987b81aac750843dc8d7c2b08e9a06232f)
(br 190
(k 5 9 0xeed10f7459a28b234981987b9fd5af8a6335dda27e7109)
(k 8 12 0xeed142cc8eaab5f08cbcb92e43f992334fa18b4f1345728b2788fc4ec750fc43f20ac129e29f7211824048889f2e9e3a27e3453cd72339dc73d19719dca0483dd561da227e53c37709e0fd111c83e2775fd13cff2fa29e2e2f203dc337581018ea032ad447cc032f0661f2750cc33ab510f5a275179183b8b6c8b4689cba8ea8e1d9cc9c5111b881bc8e604608e3994ec67e8b9bc9f88677971099f)))))
(br 165
(k 8 14 0x5e099f4a823348cc76599f792384a33265649c0ee7d44b23e4986600dd42b511268a49995a4247e140ce64bf562c8ccfa069305c935903206934b0ca3e6499957eac791795ba8be5a8dcbc8e5468af8ee13367e166cc768af1739846511934c7d9585fab01a4c46b27e064fc04b482e681e050ad5603499a24609176f04609348234159af76922e61a156a27f20cc0c41230f7047a24394467570201f99b771f5093b71)
(br 161
(br 175
(k 8 12 0xbf560317e4c0f90180ade6fcbe07274231cacca2fc98da27a2a845606ea36876a10847da1112841c560602a845fe08ac31bb91108a00d868b4230c6c15e4ae4c02e4b1c616f0772fd6f0f3269e8a0f998e0a5756a24a9a213e552c68cd8887b86487b9d57c6c8ccf3392649b385f6d1285d6147c328f481852f509e27b089f038e0a61c98d8ead107ed8e75771159a6195e789ee1f1679b09)
(k 8 12 0x49bc07c9262b5104a7acc140dd58441b1fe92a77cd4b037729f26c0aee127610b9a50a981b2b13d735cf546720c9c3e2fa1d0603e447323353c24be3e23666b89d9e82f1f4ad444d5f01f29a0c37151052bb31569a49814b373bb57e4acab1935602958ff87fae607c80c1b9311a5942057d4fd50c5758308b4f4bd50e2be0ade0463e3221470c51ab315d6949f6700c1b517717c3fdeb00c2f234b8b3b57))
(br 159
(k 8 11 0x8503e27953467cbd1b3b1063746449141fec48466e1a3483f14f5892b0ff59a11d153d53413cf84f589348dc6cedcc019447fc8b5e96e5e84716a69e08c0d8f8bac89dc238b3b4b08b3fd6f93347fa3f14501a7fa1b294fc4f411c882b7508544891b91d28ff821512ac0e14178185ea33ee6ae368cc5fab1cc0c8109012ea5f610f38420a284842b7304087e8f88d8572a767a298d35608a36be224293236961147cc31b09933f)
(k 8 12 0x8b575322cf4221e9161ba4dc4b5448dcf43453d5c4ec35cc0f40c460e0e8f4ac932101b5f179183d671d66c0c0dafc9889f875b308b1f15e8d8ee8b5716e1ffcd713b03e0429ea3e236713b0b23a24c5c0517e4d653c951dc6cecfc443fd2440f90ff93e3b1624c278ff91c5a45cd5c1ba7874448de2da2910ca3a9ba26bda27fae613e663e264123e236713b3d0d35e1a615cc3d1d3f0d4b)))))
(br 196
(br 169
(k 7 14 0xb8b01187b83e1282499261237720a3263f22e222c8c060b00c7c330cb7f738bc81845931f408496840d284bd2e69fd96608697353dc9f4b99e976683fe785f2e7a018cc2cbc4ffc198587d66c4a7a7be289f3bdf750cd1fd3b0f98a072201ebe4613e9783232f0170e3307c83f260ccfaf24185897832f1158e7d0ce057c8cbfc0cedcc43b0d038b57)
(k 7 11 0xddcb44440247cb4afaa126091f0123e5a833f00e1e6117ab120183a79061f819583e8fc0e440ffea81f6f1676ae32608e2689f80b2d534105f66d293dc52d994c83cd2b07a0b2f114d6457a7bafb3715d41796af27e219b065e5f814985e4e0cedc2dcd038b5731))
(br 161
(br 178
(k 7 10 0x2142c05c28184661a440c911388d06429c42391039f2f08ca507cba83b085957eae04278ae154a0eddc0fcaddc0f0c0f8078b0a15bb803c515d2ba876039104f45b31670a77030560b8a378c43e83cac1694d33b9dd5a88814187f549b739dac90edb9883e24715f4d500c468328e2da80eb7db8787ded2ddbc4b1d813b8b)
(k 7 13 0x761d9e8fc5101b1fbab479516be0c62c2c0b14424be66c4d8773e4087e30cbe604ec6c268c5c8581f01858031f1fd8b0160608b7e123fca0e4243f025a1c8ec55a6d4704498887756091b0472a41883d13b810030492227e891979dcfa592609013860bfc03bf27d1511f71))
(br 181
(br 163
(k 8 12 0x52b4e04b468e59e502e216a6fac09f45c45082c0c450ce0424b47c5f319a5f207d44099f0763951076397909ab713fb39744669c99a5a02c9e0e2d04d1024060ff7e06091f8b0b795e50e4d304c0833034713c5a09a6498247ef468cfb8a58062f013e2d298b0aeaab03f0a62b3694fed44c30670a15d2ba81f14fd28a233d3ab8116a060bed48c95930cda6ab8108a511981a38063e118cc7307c0633cd51278b57)
(br 159
(k 7 11 0xb4267c408cc7746831b006092d1f12295030d25a3e830661f8b06ef49f913b4b00c8500e44bc178fb88c8319859061199afc59060564a211ff66d29167601b134a48b7c7c45e6c196a76e6a21087c213b2951706529be528ff97d9bda3b338157)
(br 165
(k 7 11 0x2b02c65815907120c0ac9f81c6067c7407c2e2c02c9e1c465e2d52c3f02b2209c43e21504964e04609af2d025c60494342b0fd941c47e82a222d2ad338a097adf38a58124b38cfc0998ea1f96a3e1619837d2c9d576b0e106976a1f6581593b)
(br 169
(k 7 9 0x8301440829ff34a1c5244e22276024e21f8b355c84372d57fcfe710305f8b1b2d406c3d306c5104cfb89d893450de84b23e0f871c51fc7f946fb89beaea21c474fe1f1565a57a505f98b69ab89fdf713b81330d)
(k 7 11 0x34d1645e6ab8fc45abd18687616ed1413f112f913e20a0c0dac8ec59d8711844e5e1bf56e219e98957108e7f46041b3082d23810bc9e2cec8422d5ce20638a2e0c1d1fc1f71d572f522d1731f02737211c40eb897cf97ad327f46040de8466fe17e232fd307c363b6a34c8c1f209818b3b0d4b)))))
(br 191
(br 163
(k 7 10 0x44ec7e2388b0b145263f073602f04511fbd0a3820249fc33fb5ca098228546e40909d47447dc40667316160667302120ac2d26226fc0c123e5a19412d7c4d982f5f33aaaedccf69a14aba51d557023287f6d3891f107555c099902528e27f6f23a858be267f34239942189cd1263e33b78b57)
(br 169
(k 6 13 0x4d8a3cb309f405710b60440b88b71e7c24cd19902113b418d80b04c08fc21cfab27224cfe0c713b11411c536199440c2d091664c7c459d8128cc7ff1c3307d557)
(k 7 11 0x1461bc5ab86b98532b109a21a217cb36a3113f16e533b0ec60b89043ba33f112f90638d84d185107d0716a60a2568e42a8c10c0946948300cbe7e2489377357d514c2ecd014acb226e7c6581089d8821447c1da8a04267dc405e086517195646702513f39)))
(k 6 10 0xb29e73393f0fc4193e4d9a00dcd355c0192b7ea82b87c944cc9b2095c578b9305c4d5905e2a26606620032d8d03f227e6fd50cc1f23ac98a69b5e9c40b2d0331e5))))))
(br 147
(br 169
(br 196
(k 7 10 0x12e8237c246ee409f721237220fcdf1b06f941b714084845df9d40ccb22a04247cb466b1452084d49f3b0fefba80e629a9a66fc981fd750f93b0fc8840af87c86faf9183f264087c97f83e1847dd021f2084d48cbc07038b57)
(br 161
(k 6 10 0x102351b01ce7e9604243e5a668ec66909a99a351d8d887291f7110ae213e5e6b229638806238b08c1f30231516912f507d1544711849f23912f57)
(k 7 13 0x3756e245b7d5e94116bfbf0e22ccdd357893b2103e9f2f728be0304c59b83fa8ab8811b090ab7115e2e04ab3fbe942127611824e42ba88572317eac1302664d95c7d7f38818a2285c45a12459c40c7c1c2074c05a067c361f8b2d0841b205047e40d9db149fa527ee53c1b02c3b1c84cf87f7dc41f0a2abd30163ddf20c59d84681047bea23a842418b2fa55729)))
(br 163
(br 125
(k 7 11 0x1ee9dea583332c0c2c01858271c09024e4298499c0968812b418a26614c338e073b58b51179381ab8332304813560a5342912c3c72c0dc429852532b0905e160a474329a1c672d13d2bca72c0c7c15f0cac1223011ca8e94f1c23813f103dc0627f0c25c4299583a6197b2c0c7c268722fcb032763)
(br 117
(k 7 11 0x18ccb3217a88bf5612cae637915cc6be186d5525e4607534ca0711d3d41082713d4b08cce11978458fde1a8ab84608d844f1611e88cb2f0e2a23f786c76a1c786c60e8646665f1df9a21c465c786a23e060523e0f67ce5c43c818cc33228f99c3367c4b8b390fc0968bfa90e6c20e8fc58739f4d8e63d71c36309)
(k 7 9 0x710e36eae139c58c1053ee24596f68e61d63390ab20426a4cc0fc8758d840758c33b72df355e2457258e23f169c8961c6a4258d948419d5c3ab0b187c8ce4b02175675708471391d59d8e4c351c8719b24cc26579630969)))
(br 175
(k 7 10 0x7e4a3da21536124b630249604b1806d2b2296c6e66e3398c524203f7074239398ed83108e4e7c60a8847220cf401e8a458dcd9420c8ca36a45122c6e607f941f41b398c7e4741c3920d9c79056f23ee26ba81cabccef2a20e55e67799993084e639096369)
(k 8 11 0x2882a191b8482925a68154d0905496145cd340c9405ec7a2a2399c4960aa7ea84612d457965219d8c0cd2e2e04b4241cb897a965f87397d161b18183828429513d0307144259f4f40c9417ba9452622cf425dd58c253ec5b7818c85120c94f463210ea162fc58750f9670ce71186442fb09f62c8cbc45918427d930c28a2bab5103726116c271232f08a7d9315a882f1f7085d4751b0f963190557))))
(br 149
(br 175
(br 186
(k 8 12 0x660ea8ebf26188181b1954919788775708c6ca4619d43a8dafc98c33a81b455f9325536068e224c8bc17da888c664a847a291c91442f4dc3030710aa20a28a9a03265947cc1c8a90f455101ea206f2152f30a15f7b0a27bbab865d995014ca36bf560146462067447d59e6713c22028fc8b33993dbe4afa1d50b31f53c157c028fcacc3722a7e38c8d9a24519e1f9453103e2eb3bb3d14a9af191dc1f9d1399b09)
(k 7 10 0x62957106e214ab809410d90639ed06cae527ff020a42c831b1067a01772e2528220c7e4911914aba881609024414703052161e052168307ca038442f89c1c126603dc2cae1e6086c82578367))
(br 163
(br 112
(k 6 11 0xb9710f4e25e0a4b433628446d29710cc338919ce252821607bca160cc2c3a8fe4337905f2a2c0cb400cbe7dc52c33998ca333a81e33ab5117811f362d44252f0357)
(br 161
(k 7 10 0x120cd9f81092d19a29351d82203c06165382e2128e2615fd1fd4b5638db8ee8b1d506ce2adc694a55c2301289039d859a2d581d5c57296100e668ff94b88c33ac98feed2fc8c34d2f034763)
(br 182
(k 6 10 0x11c2c0c3a8594a4b1d42ca5099f8103d2388fb296061167c262c3a8fe47579031a65215e8e0696163894b0213ca058e252c084b3822de40c61099f63)
(k 7 11 0x6352afa4e2d5c148d28963610c6068e31ccac614ab88904b1b091d9dd45bcd8294b712247a47294478b2911edd5c55b88755f23044e21a41d84bc6181a3b186523f68613fd63194891f8984e2c67627c030b712900fc617c49942f291568a2f87c8bd8c2f31a4c14a898cc32f034757c118c03919788eea09674d))))
(br 169
(br 178
(br 196
(k 6 9 0xccbc50e4ea208a1e461f50246932ff5f0d502270c27616ac29a6a465f161d8d4669aa7b8a64b8ffc9ef8e520588c9f3bdf75)
(k 7 11 0x698189a0b184760a67e95d44e29435919f230fa322fe45340cbc61829a5750f90df1f1c31793aae0491116ac14c52c34aea0534aea08a3e34a0283f4eac9ca569acc07fcffe94a52232a20871be3814d7b4232880c488c9a8a84e17f423d3915b8c9d80793a985f17a683863a6af87dc275105a4627811ff298b))
(br 162
(k 6 9 0x172091664e17ca00c366e0761f3203278b1663b372cc76332205a042f1b85241e684f05b3199f7121403216067c2900c910b35e50038535148099f3b8b2d)
(k 7 10 0x2042f408dc3267710c222bccf99c37cecdf291cb4b673f025a120266c0955a442cc5232a37203b0509b9677137cb929167720ec6b72ce0db8e053522cee0424b46c1daccbe414a7ee46e2700a49c3dc2c351d84dcb3b88296701814baae59c2c22cce5e27181092d41)))
(k 7 12 0x4e7a185d58c185d58c7567138a8c65b9d8c6d55980f98b3b8905e460e11676630f922ceb2696036c6655f18cb34551ab1915c4980d5c542248eaf3e1d8399f752d00c113b0a95247734d013522ba4c4b0bd5c0d1cdc4702ea40a4fda028062bb7c9c2587a78a82722cb52cecf40b0e4245a1db881f62c16dc3db357192f9))))
(br 153
(br 175
(br 186
(br 127
(k 7 10 0x3546c930642aca3f21c79e3a38c19e8197388a56ca72024ac1c24d3d7c55af82a1336285bf415cc9447cc509171c24197389e1dd502a591f9af5f1b01baf9308d64ed1171d0656f2fa4988c50c9807ba78c8548d7c2ad868a2a05fa5756c319510f)
(br 121
(k 6 10 0x6f0cae64a23287c85f9119d2a0fcc7c59e3732285170c228f97dd64c2fce41e2e452fcbe454d3e97e9161a88320fd9f56459398b8172fd457503)
(br 123
(k 7 10 0x5939e300cdc37451fb18e6e454d0766d6f39d14854a809d19b39651aa4f850a10349a7ca8755f14327325108baa123615675830aaf8266df450cc942e32294422b2afd581b87baf8f3324612b5691990a17d0f75f030f)
(k 7 12 0x1ce6c37368460907af03f23fd4f03f29e628a18b9c934f345c4718253e140349ca8d1099b391fb0032fc24ac1d345f048628a0bd5273239849589399056ea064d849cb284635c8b263c91cc811a86bce3390c516640f75f030f))))
(br 196
(k 5 8 0xf70303dc3c2c05dca0848849a83c6c499443c0ddcb44651a3e06ee40bd183)
(k 7 11 0x71306f401b042c3f2206dc41bbd2ac1f094104f2ae0c6dc460a7856f40b04cd8f8c0800cedc3710b0fe087a0f9ffa087a0c878fa0f17a9bc8a6a2f522c33ac9a38da884d83df914822587d05aca0a38235f02e7e21d0b0f0d1c11a38217361782d060c05b88da65090da5fa451c6fc0c104be514a28e3e146fa6d07a08537a026ada2e268cd8234b9135e5)))
(br 169
(k 7 12 0xfa064a49a3966912de6c1a84d1869357113ee2969a1c47cea0fc58bf1f0c71b2301af8e213ca08c133e1f2f3708b83388d87c964e0361733e9e82e2520be5049f02e2e6c20f282f030b9d9030b04cfb881cc084d1f68b812e4f091b0f20b030bcf20b0941b903b091b917167)
(br 163
(k 7 10 0xfe0813360ed3c2e821e82f7a9604167173b0e5c11933a9803138f84a09d447c0b9c84628819285e084a0182c722e8252e2094159291d9dd40ce714f29254d0943e01a384f5f91141ebfa7393c2787a992b88c865096854c0247c4168b89c9d8099f00c7c4127b8948b86d4f9787a0551d9ce2019467de45f9140c7c17918712903252763)
(k 7 14 0x2901801f8b609d9c8b809efae66e6ade05dcd1c0905ed0366f3b04fd16f298edc40e414268c64064e414f401e9e3637e0de81443c1293864142f04091b024a23ee217b040903c4a9a094148eea9e1741292f9))))
(br 155
(br 178
(br 121
(k 7 9 0x1783c660cf02661f20165fe61ecc5829195100f1751f6793019b5bf09a5f05c5ec862c5a46fcc50f4a5d59c14f19f445dfa697845c697888b192459d3f3f622f0c67751f33644dc319c3da575295103)
(k 7 10 0x7af8bd9cde341448c23450f08b66ca3209cf4350fecebe138a2760e144a4ce1f1a1794428839d8d4232ad2229510f190504651310ce4613852c591aac65443c1d545847c4d0a43c14ba91629513d19c3262315225e18b4a9119513358a2094c586294c587dc591678d0325))
(k 7 13 0x13e9e2f411023f59f13c66351b0906cfc0b87a82620161fca913f4b065261a232062fc0ca24e4a0f4968e0f84b6512c3cd464fc0f0e41c6181872164102cc351498f87a968e064cea64a620d4646e67062a7b7d22167f6b933a0806a9ece1372361470cb9d9048df14a3c985103271f8d71))
(br 127
(br 161
(br 178
(br 86
(k 7 12 0xeada09c0f7d8b0c27d8b2f095d48c62c88fb16036c6f25f75114711fc3b1f52f16d071d3292d4be2564886c9159e9852b371890fc3930da3e8fddb818ca49584b53eb6d78dade063276eb3184d40de9a2c5f77830faf24d2cd869438c983c95e7e70aa5610dc79857b55847cc61b695e1feeab0bcbbb1a28fa638d53cb1be9284f290637971b30f2bab)
(k 7 10 0x1b2c6f21847cdd438e19d41f70e4c4e1fd8b1d59c2c07c988c8b498ea1f2ce0ce8b0f72322e4c2a51596ad8d7c3388ae24598c9167611f70da7d630da7d633f7502bc31f71b5d49c33ba8073ea7c885f01d8d84637d8b232f))
(br 186
(k 7 12 0x94da230da073b610da5e4e038f4ed0953ca5c427e88232f67077d14f10ad26ab048ea15856a356094f1857901195bc92e64be1b49c465f2a0cb56be1d615a257bb99c01ebd7cafc3cf099b1d46503cfa56328a1118795bc90ab300f8e0f4f4b9901c560adf46d18514598795bcd5a889607196ad7c07638d56630c1d3c3e9157c7dc71f9091b3f)
(k 7 11 0x1567e1b9b0a4ab03ca46dc57c03ca5c42903cacfc1d8da0fb38901e7e56291b0b0e4812d0fa8d9f20476351ba30a42ce3440afe9f8a5b4d4761486d813b0510ec6b69a87f1f9399f71091a61b1fc88ab81714b)))
(k 6 11 0xfc57670d27ec60ea3ab0855e3a25449d5d8c94228e85113ab8278963419285719cecc71219e4e0da4f41fb19c8ae3f8da6a5a1a4b472833d06d57350c2278b83678d))
(br 163
(k 6 9 0x18214e94a4cd0671bda2e7683a3d144a6949c018a65614e94a5d59d5c11858240933012ce06390247cb411824b4471704f53610a78e031f23ba8462999c36b9cf81ffab57512763)
(k 7 11 0x1d545840a545845105396ea8e06114b41f58c640a5d55d9c65ba96818337d075635161273d0531481b085327a90960a72d5c0d1c1f138061f2d3d2f9024515712c2904ea2ab144a6955c0c72334ceaf061445a6787198ae2925818812d091f8d))))))))
(br 121
(br 102
(br 186
(br 163
(k 7 10 0xb8847a0cc1c422a3a47a66198b8859438d122e722905c14eb4ea2e26560ceeab2074a63d5f508644bcbab3998af54941b4a4153f350a2da560827fda128433f454f3a4556414d645e28a890fe25294d24d87ae0942b3f14afa8f21f367751711)
(br 145
(k 6 10 0x2788706222920c1925086b2d710e0c445cd72685f4d1109e730f70e4bc467291f49a0e4d84ace22b20647ec172f3387567252b15)
(k 7 13 0x6aae2a110b285739287d6dac9eea807cdd43326d6d186fcb250ac667baa26328ca5626e8c7ab2196a815612102fd77193980739a292a429e2b1062683c6483154501f22d56d350ad92648792f52b751365f60f1e57f27ae5f86ab590c3f4e65fa2fa9b7b5069a2e36c4d751f49b5a26a4cde546d9d47ce6c07bdfab4ea934359113f)))
(br 66
(br 178
(k 7 11 0x2fdb60f70ee522b0380e1af480a89535dc3047c53694a4fef0c03ce87baa0c8a84a15db02587e80b17c5d52513b3e13b2f8ace2b7f2202faa52ced186e2b2c9342e2a04d642e7684c17307543c534be6b40c928d42f5129890e2b1a8a8172902e254d3105c9a2a0a53675fcc3085cc4610b9487a2894ce8b2513e8ac4e948d53456d43d948f62a1d21ef6ac331d78b)
(k 7 11 0x17e91618fa1ee22e217821cb73b21e86bac85cc4425f2114d53a053ae4dbf1711711f09d0c4523f5930c5c45c42ca742e7b2e84e7e8c1e988e93d15023ca7e0254d590b889eca4be504110227f2a298267b160443b3e0aa74f47f2203d1302c5f6582622f9bd0fc3d950178d119f714b))
(br 86
(k 6 9 0x623f9b05809cfd18be416820a504350c386626c9b2c3079d711f04d299d0522a6a4e93819ad62d237e19936b4d504c6a0f987d5357c4c102b9ec11f06a3f64d1f50f1c30757)
(br 196
(k 7 12 0x44fcbd290b0625a047642d04d50ea4a52046341ece844a5c47c04a6232ce9ae2b177e22c9526be4987d43549ee91170f179054c525054520ac97547fc151e497347cc650c5aa529492afba8d51e9946b948429ffb044f97c5d52500b3ffc5157500b2b6b988d74192948be0b158bd957)
(br 206
(k 7 10 0x291fac8522e5f20c47f36be085e4089fa0af52c1c4a415969c4c46a98af52c9471110b06a354945f2b25a7102d0b988fee4eb7a3e274533e1a85cbe4164cafc595e9940b8ceb494b438cfc5b5a14b541117752f91f0fc089fca809a175634113f9103325d50d461199890968215d754be4750f81159198a611170b31bd4b1fd)
(br 216
(k 7 11 0x2e8602e5f37fc62fcbe4cc2918858522fce46a38c675a1edf9895abf292d1f0a6099ea0af40cc84c4b52c0543f0c22b8cd4450aac89a130553a6e66228cc3e62f5a0a5841514ac89d37438a45efd5c110114104d5cd72d5931056af3a518d72f92e968baae6a15936412ba68d73704535645414dea8c35c55ed3a3b54dd2295d5717d9)
(k 6 8 0x7a0b9497c85d1ee8d1811710b1aa292d0e452e23e02216e2966a8a4e23345c6a1e5d55bab0a0582f9ed0bb541715add357)))))))
(br 123
(k 8 13 0xc6388b4ce63b902b85e4a1c643182aaebe6f160642a3fa105414223227eca0b6913fc1fd27fc7ac86731af87cde642f938a8c9a4c944712b858c85751a89fe182f91468cae637903c47c1659d5cc6be0b75081711b0227e044fc6c2b4ea36ba5a16168be42d8d1fa5849a7ca89a931b09a2262c61d45445db97c86e1924448afbab3ce83230ba85ebab6a1cbc190c25eeb3e05a4e2c9117a155f75675d570f9)
(br 99
(br 94
(k 7 11 0x1f0bfd13948b181f3907e0409aba890e133c8157b08862263ec75a0c5aa4099b6d5c51338f87b18b7e9023ea03125336fd79062ca0e605647cd8dd40460d04d5032f7b6835710adb4187262220f75462260257531106b27e15db44bdb184e84765c44ed693aea07b3a7b1591570227e164f7541a75dd4c47b15631f2f)
(k 7 12 0xab3ba806226b23ab7ebc869111f639918c7504d8c61d1833227557790fa882bc5ec99c2ba8c88ae7104d470c045a765d42c51bd8c3814b0157b1b07dc621302b2a0a8d99dede58c1074211c3d90e27220f250f5e19bac08583ee3b5040fb88b19c811310fe7457d50a86215cf5473a110af68150c42a22c65715e8cbf76c2bea8e208b195cc4579d892f27))
(br 105
(br 66
(k 7 10 0x1aac6ea3558c09f2ea9abeae1f2042258ad0d4815a115c95676c084a5c4834104d2cea9e883ad3562cbe444ea87a524a418ea8b134b3223e2aae04f41ac889f82252134b27baa1f8079ab8227e3d597b156343)
(k 7 12 0xea863e04e856855d7e4c0b6b47c0ab56b55d0c93059290b21ee2a2c9c8fa1ecc58758f4c82e3e1d64d7f944c90c7c0523e91430f707c296a854d50a93ad50ab582b8b26beeaaece254d5570dba86b942f62e3dacc9cc86dbd8a85f57d50f901049e72b2227e089483a889f95256a689925593dd50ad59109e8fc43d683e6ea2fd5a5f590f77b154363))
(k 6 10 0x104c67e5f520f97a134e97b08811f02a489fbd84d8c19f642d811f0f707db20b47e040abd84d8eb4832b83f7b17a62263e10b067e7b1926226c65eb254857513327)))))
(br 161
(br 86
(br 108
(br 178
(br 99
(k 6 9 0x638a8451141e1e36752f6296cd46262ccf407bbd187d1dd4af346be2a105063c70198966638abd80600ff1f33f31c5e516cc3c43035f46b31e394a711f5146b3a50ef46b363790525)
(k 7 11 0x10e4a01b167a0d62c546d438d5c943b09287a5b8a90e6125d30e70794b5494c9039ab0f52184946dd503828da6135af9f310e935f355520529434f4068d40b4a02bb83502c58d54d3081694068d40a9a1a81585dc7ce8c01ddc340a309a8a80d1927e60e0a64d480d0e03a1c63d5612545))
(br 186
(k 7 12 0x1a894054507179252b073522683daa6a1dd9ef2432041208a050e14306bc9e6eecf9b01c1e6d03dbc5f113c1cd535134440fb3450f21f50f2b1b053f025312b02b113f0e238bc95d183d2b39051305401cef9c071fb116cc59bb856c98521c56362b520386d54849c838972368a25b30f50225792b057b)
(k 6 10 0x7e068146c350d41435451c83ac4828d48a374630a046118414de0d4fd146c14b08d4a3053780a031aa28e4351b0971)))
(br 117
(br 178
(k 7 11 0xada6100ada61452b76c48bcab586561aa4b523531c5e27105002c8eda19585fb0ed40292b1c584b22c25e4e8d445bc86a612fb1f6b4a51842b1618495df0d14508fd8d42fb6106aa7c9bddf6844a9a5e1fd6943556c299c611ac8ed8f2db1bdc3ea3dbcdf8fb5a1f53e4c1679dd165e3ba2c7d48b79c32b03)
(br 186
(k 8 12 0x15898c21a053d0d6520caa11fb030d7ce561a0ae8c026a5ac56520a19c0c0aa91863673b5958abd82a56b0c33bc8e23e309fc81ed812097b971030547a1af2561380a032a4d14f1025c4ade4031f2187a068489584bcc402586c1b94887a10cac4745c40d40ccf097900cc23e438533d2e056f213729167039d181519a277030dff5bdcae44739e13361868c61452b76c15b8ec305092b1b3f)
(k 6 11 0x1d8e4018fd9840ae21e9c49100e6c79713f547d1b0406b46c2451ed86352b091b1841a13a3f14a68cb5214b0a7f80fd342f961c103c301e1fe1fb00921a93f00c3d2f61d1711f)))
(br 123
(k 6 9 0xda15b29123ab2c993e1f8a46c6d1f926ba36926bb3f463281b6d3f6309031bcc8b294604b898c15c5947867557936907c1b715180183722227ec628f0c1f5ad0bb461503570f)
(k 7 11 0xc652114d309282944b0878e209848b8bc82b181c676cc4cb305571663195f544c2b82f4363157b15c256328cdb5710d8ec6f61ad2065835707aca055ac097125630d024151e8ca7ec60957f42959c484a3f2ae0a048a5055aca41fe0cbc4e366ae3886c63baa189b26dac48bcb883f2229b6cc15871bc709637ba92b))))
(br 76
(br 108
(br 186
(k 7 11 0x2b01409ab875051b0131b054d2a40aca3e62a595e43e4250947ba90738e2e1128a3fe3bb8828f9a1801626a50c072ea7a0a35224eb52ca2cc2a45a9875f13622cf989c6226cd1407177b0633e2f966391f59b045b31f50be26ea361dce4971f5710509)
(k 7 11 0x3fd1458068e6a5950f8219705c41c86a8b3e06a371669a2c3502874434b3e5a1a9a20f9b469459e39d88a6a399f710927c04c0a76831b06a0d02c6cfb8a584a05c8b25831f30ad522538c9a6a1f20940e45871675252868d59406b29520d878b5f57))
(br 117
(k 7 12 0x2a2818f36a40a5e42da0358b573458cbd840fcc8169c8fd68675f0f70f022e89858cbc1f3087bab50c1460a6a8a12c39e2d8cc4344e9ab6e8d84a307386e20163c9a3a02a289a4b073a2e242da1200a714b8f0e2961f9903fbc345ab8f6050b523db0370cac0d61632f27)
(br 99
(k 8 15 0xd42427d2ac620c6b16ae5e15cc75a2cd5c1ed14bc3e6c6ea867184a8a136713901a3bd9cd9c40fc9cc356636c6f78edb1a84d483c0b8d8f6718284de4960f62e3682846751170c4d8c6189ab978078a7dc48e24b2be185938131460a1f422b98c948907b8c3d2cc6db4260360ada6a0e4b4e2630355c94740f057c763251504a5e391aa2605890f35a1ce1878058935450f9)
(k 6 9 0x2109021e338d94a317ab2f1c651709610875f0f702d1e1f9911e3f5a1e7180b750c67ea32b8092f5308ea09afb1d450750b049681b60e1b88b32f957216d0f9))))
(br 91
(br 186
(br 90
(k 7 10 0xeefc0a08a1a0e08b560734ea899e83bd98d8690d7300ae20389e0a36522150c3e2cc53a215e7b586e1583856370fd0ae4c6c55ec7330d56e2611c66c178382e06863680c2281838f989a202c280ace1a9a28533838f877ed01d84cd0d42e239f360b86d2b1b58e5f37051b4d42fcac8a1fae7071b3f)
(br 66
(k 7 10 0xae1f2095c646088950c128fb88c86c20e1a40ef604d5e8c2321af8813431100522c48af8e862b40522c48af8e86d64a560ea0aae15cd6f6109f8a81feaf8828881a0557c414f412c155c94dc1f8543f0a80ff0d3d5f10c4229a9f8887a311f82af7420e0a87e222e518541517054f43583e44e1a175703e0e27312503)
(k 7 16 0x12ab9423627751f303ea158f9baa1808b561e9b81c146cfc351386392b48dc08b8d5a1804f0f3598a959380aa29587c8a105ab7b08a0a02958dcdb648388a0f9353f1b1f30dc7e640f90387ead00a1f2ea6ebe142c9310d1421a2566455ec2b1362b3f1117022624a88a3e7e6a022562e3e8a1610f9eea8980a89c6d8f997c3e5ec346f172fc731872ee23e60b8f8438b5f312503)))
(br 66
(k 7 13 0xdb371a80e7e34953f910d43f07048954fa59e9825f203f07018b8f92c13bda3f070b81e088b883518e6f1f3f466d8713fb030144a1b414264892959b60e17c9abf980a250e20a6e0b8182a6b6a28e940381e186e5185c0eb41ac29474aea00e2a763506b46151281c88f88252b36c06038a896459c351388c0a895ce130743086272b09cdc0a49c946a1703b58b57)
(br 196
(k 6 11 0x38db88ea030b1c47c00c5cd37e1a4ac1f2ea00e353e1b0f8fc3fcd4ff1220ad2601cff6d3fee46dc4241503e45f0f8b17c0543c44ff1b5f0f904a3e61e8945e27d0f12b7557)
(k 8 12 0xc01b88ea03574b1d471031f008b885f21127c33a958ae71030b001cfc683501c696a5843ad5582e015231fad0f03572ac0606a038d4b0f96a8cab0546e1705c2a1e06afb31606e347e2d26417c8fe4451fd2d04a11c371031f03c1f2071d4dc9b035f0252d389581e17030b23c0d63e346b2d1ae8e7c3f22c8d1fdc9683f35a31b0fe6cbf4786dc4228bfdb22b496801e186e03bfd1711f09e5))))
(br 81
(br 186
(br 163
(k 6 12 0x5c0c07116a4359a0a9b343ab0181b6072ef2e201ab3791d47cc5f2e8b432b250862f2e566f25635112cc070d3d)
(br 145
(k 7 9 0x3f659b9d0cac3e4e70fd83807148561bce068860907ed19421a2d584525329588a136752086561461ff06061a025dc54b2c19d8b82b09e56524a218561f2158374f09291b1664f0d1d9e82b9b83bcf9395978367109a305)
(k 7 10 0x22093b0b31b3b0501f21390da4ad5213ea4341c9d829e8252a4f4340060f92f52bd513156f21f336c1e9b919780d9b91a4c59b2d5af9562dced660d650916b3715aac941dc8857660ec9e6e070d3d430557)))
(br 196
(k 7 10 0x1e86dfc9f85091671a291f2d029b9688f92e00cc44704026e4a46dc47486c59f598b2e159ff9e807cbe958576a4aea1d8d43606aa4567a0780c964415868460f96503e43dc03868564a5e094340c45c96d4170f038b57)
(br 66
(k 7 11 0x6107b0a308c27b3f1a045639bc7cfd183d950440d029ea582117c81a7a111fe50be5460b814444367a3c267dc402f4a440b8d40bd2529fd0b665f201b04ee4bd2a168cb30075a5983456eb0a25e9477227a599520683c88a597428560391250d45238d997c86de29d6440681c2d1cf83b91086560385c0f9c6ca18c2358b81cb8860b8e7250d03858b57)
(br 206
(k 7 11 0xf53e024d46e341894d1a2f95f0586a133605f256350b02e063e02f9b99f2a46dfc311a87a5786e34361424b4018587f61a8a74436122cc6a0d0885f21129d11f7110a7508b562e9ac7cf85d351ba3)
(k 7 11 0xdc41a9688603711f1a60d4d2a975852d02508e19580dc42c55e9803ad00c6aea09546f3570aae0fa8c095a46a030b0d47cb414265352ff932184387afd581e1703570a610c1c6a0b81968f87a0680a0d3d2d4b0a3350f4983e4861957eac1703571fd8b)))))
(br 123
(k 7 11 0x167e0605c98c612519662843e4155c756d82c0517849f8059f81825dd1428c13ca7e04b083182c3cfc446504828e81f058225e4605c9c18088587c8228ddb36cea045d42e4c0e57c4710ff0509690b3cd8d088710b05e0ae959ab97c85a06d9c5ee2630921)
(k 8 11 0x5992bd812d9ab8222504b1816419eea898260c4841d8403bb46384809c72295d9bd85f20905e86318fc62120e435203eea0b1fd018b192a198e1205819780e2b09875059f8c662220f84b48754315c118627b7579630318c112307ec86065e12c942215cbc2140c9764ac2e0c5c1c8fb9d41208c8612ed9782f0e9171c24dc0b0483d0f10723f6358c71c94123a07a285f065610c8312a8f6cbc0e4456371c7090705))))))
(br 101
(br 186
(br 163
(br 102
(k 6 11 0x1988412a9ea12b7a1fa7e8a222e03e763a915aa7e226a2999417090740e97e944427625542435912a67791780985ad61959f888981fe07f9584e662b45f120f9e5d45c27d525)
(k 8 11 0xb8128911debd8797514cbc139785e1f30263843ad6909130fc074bc9c450f91301f7543048b8883aaca18ea3a8e87c92802939c89f394304617390903a7a1f82e3fbd7b0129a36d34db3fbd2105c98477549c94271f8464317112f070750f95e824841703eea173b03baa7e226a015d43ea0947dc2d0cc4e05e40d605d42504f0c12ab8273faa098720a7af2a205ecce204de67c3d9b09ab))
(br 159
(k 7 10 0x3604f3e1b3b4b06e9a348dcadcc2107494016ac032f7d0d606abcd1345140894adcc4087c80d2c4d5c2f03b0a15a12369a6a0482f4d072105e0304c2942025a4acf44c0e86ad2f21060e373d519780f7c70761431c75ac75bd1b09053f)
(k 7 11 0x2a4fc1a8bcfc441bc0de43880c5cbc086065e2ee60060e0195bc86e10d6443172b10c1cbcfdec2140c4aa140c4d091705f226a7e0155c852c4d9372a07c88431ff025941e2e213f0867e1bd48562d0acfc159f97835cf969367e120a0853f38bc818409581c8c1f88a18219f8881978d61db883e716f3447768b880fdd13bcd8cd2fd853f09177b39)))
(br 171
(br 145
(k 6 10 0x383a8242f0b2fd690b494ac1b8fcd70192a0ac95617c9782c2d0ecdc24330be4ed5c1463b494427330129a1c4bc9c1c0937a9)
(br 149
(k 6 10 0x4d610afaa6202d31811fe6af43f0902b97ed87cf43f0937a90078f82c125aba024b4c4598d8440b0dc257402f060422168498b880fa111a9a75815735)
(br 153
(k 6 9 0x624d02f2f938a68718d2e9b86085de807ac85a09f9a81202416e2d283017b8a6c693e02c0c3d7401879f80b71314117)
(k 8 11 0x5f212c74572f47e96d27a03a6ba31b2595e340346896620064ea229634cce933c1ab9283a8272c1fdcbd042c5c28ab826ac188bc3e19ab939063117070cc7a6e04a4697aa8ab8a2121c95c712b9797a17090705f21a62443836dab978db41348cc24dc140305f2eb264f97824c5d04be451348e2823a8dde8586928de8f80305c58eace11b6cea5e07cc08a9755157081171fb88b58e28c98ce1f10f02511bbd09355d))))
(br 127
(k 6 8 0x8d15cc48d25c390e8312caf13aa05b02124b392cdaa7b1c95862289c8cd515725862392b92cbc5d12f54622f63ce4241c090afaa4692f6c3f2b90e0c41392f37)
(k 7 12 0xbe0c51958961b8ae0c444c0b41c093719c0937b37b0978a3f21a900ccb4e41c943484099938fc40938fba8221fb044a67e196fea666060ccd38a2bd28b2691fb32b13310ae0ceaeb23a01cb46e25939986757832500776e8943c0a599d5828e7da424361464e5fe448ce055c0309cbc83814b2b13d5))))
(br 86
(br 117
(k 7 11 0x360f28db62097b0856021412f61106ae3cfc0f611128f81ed81f110064af65611a42c2319c4255718c7b08b88f8197a680600c11d1711f067337b630879f3ab5705715d8c9584bc9c015dcb38abd8fc15b38733d9f316300c1e4aefc240ccc27a3fa20611f3d03c3026adc42b1ec39c597871c3db030143f6dfab570d)
(br 108
(k 7 12 0xd048f65d0eaba7b06848dd18b9251f83412c786d7c4d1a44a1a12e20444b3e109f8f213cf86ded8c06a1c843338f1c9a0a86bd8d40a1387809ea484f60506cf98ada40633f377014c266e38c6f20bd5857e96bd3c44d48ba661883d8407b0a1c660a4e31cac6619bd8662b050d2557)
(k 7 12 0x892b8a60161fee22d4158dacc43406f186375089230ab18692bd83c06325c7757b071358cc94c42518ec62a389cbd86b481c47c44ac38a0862c60c25f16ae4e0605d3f15dd64da4046740d1e4d0f35)))
(br 145
(k 7 10 0xb4d155b88030bc100733092f8d833073481e690ceb206161a4acdb3704ab2065e8203808e183b88f80b218596c9281c580b2500dd59c349582a6e032f03c0eab81570421115ef41c2fc421fe330325000dcf45ae7c27c59dd5c990af3c3fe079a78d2370241c346c0d8e9ac2ca7ab44038b3d671563)
(br 149
(k 7 12 0x2405ebe2890883c1f262064a2b8240a8467a3e6f521780cbd089f8df046e5c4cd578d02409ab09422060ceacbd461142c607b61c4ae065e620e0bcdd26031a5025583cd37a1db82e222620130eb31b8d35)
(br 153
(k 7 11 0x2b6903c062e01ac80f07c8d2120f81f2de81b09a306909670d421a7d043e0e5e0f8bc3709d1016090072f171281cf8092b17e2e2503e5c31a50356e20a31b073f01e071718e072b19c4f7103253163)
(k 7 10 0x1684c68259b8789b663093d6928c57070037100f917c581abc692ce80cc14f634d21f8ae090a52f57a38d1cd3a1b8a83fe30fd6474311f8d6188eb18c202625c75702667a0e1ac0c4e590acdc3a9b86b8b03570d2560cdac331d0331250d))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x10040004110000000000000000000000000000000, 0x1101111000000000000000000000000000000000000) :=
  (br 146
(br 123
(br 157
(br 92
(k 7 11 0x7de82a8a0ca8f59ad1b41f165a329f8ca070bc3c8b2d2b8c85097a241fe5ea1057b5a184fa2787f879e89e87e116825e2a0a054776b960e7321fe2f4820ee89d814c5a08a97879b8374101265c7b68def432eb4dcca895975)
(br 104
(k 6 10 0x3b59d68ad8fe90138610c179e8fad3f2651eb912f45c40b5710e6532dae4332a7fcc91e0b0921d1e4784e19126fa94b323ce614fec59adc54b73f0d26d0b3977ad2d)
(k 7 14 0x148d8fa865bd0f11687e0e4b47512c5b1f7ada0f25ac78feb5040feb63ef43a83eec739792b4eb1e5a6e05d2c39ee43dcea5ac2120feb41a6b4fef42cc6eb55c052afbb483eb2bfb662fba2ce6b4b4691045a0e452ad0ff2f537e703742abd682b616dc54356b614e4b72c0dd043fbdad0bdc1ff9cc281fadc12d3d1a40f71b25b5a75590b43)))
(br 149
(k 8 11 0xddcc2b8cb78c207b878310f756a18311b9c848d5769c88f769c98a49680f2302d6d0900f57191691988285ef486198b6984b46e1254804c203dcb43ce71e8c26280879b9180b005671fde3be3cb90b2d494b023849684632c2264b42d778c879de11fbfa4b32b8019b2646fbc648f10f0a2691ddeb42186e64120bb9134990f23f796a48738490c1c01006a416b0f38f44c87f932022f0f233715)
(k 7 12 0x3a691b430cd9c4b759968481d6d03cc7e6e3bc7e8a1c475b40422d5ce23894933de021e4632092e68e0928e23d2486d2e623d244611e8e69ad43392d0281247012233f5e81dd0bc71e9210b1eda12075b48cb4e52cef35c16db87432461e0e5243f4d8725a1ef7a1b480f3f06459e9ef06286092d471555)))
(br 117
(br 133
(k 7 12 0x6681d190412f104330e4e2e0ad440f490104e1e218b9c9d82e0085e94611440149d32f4ae03cd74fe825e07464acec3e2881d192301791da80a4878bd5908d7a9672520e416e1958cc0433009a207b92a5ee2198f879185b8f8e466b28621994119790c22809da72165605a727a0b4e40216664e1c82d09010529d97285ed2d39334931)
(br 145
(br 165
(k 7 9 0x139d81993988322a7684e762f360d5ad430ec52466e18bb4762f7a065240573eb50c1d854dc3246ae086096f171be561190d6454159be85596ff1b45610ea4cc4359c50d6121db0a6bad4317d507fd56d0ecac090cdd56d431703bc576978998460928245ad4359312d)
(k 8 12 0x10c16a62e778c80ae7862beea618b89399a0ac664e0ccc5254cb4299385231e906415270f5d82e313b0dc92270192fd7788caeec49063ae15230f2f0f302e332721b5419828666208ef4bd4c17918332751066e2410def50ca7042993831230626686b22487712032152f230f09ccea4bb0dca1273305b704e332c949760cd4c523b270509c1db7f874b754334ac64bb06bcd990f2d1587))
(br 149
(br 163
(k 7 11 0x15c6454b9802608a9d3b72f0cce4ec3b1ccd86119db833b7629cc7602e23080461198232f0580db8e55c9c19919248603ea4b949c908ccd09011da926d08c12027686d11c789f3476a490c3f1232f133392d)
(br 127
(k 6 9 0x3dc5b978c878193b0906413763341985efc68de21f34dfbea60a30ede21e3c3eeb52d5c4bcec079182ca5515727)
(k 7 11 0x132461e04e984d0c879b0419b76f1ce4e079b864bc230c8cb23370b4e757273901623c3da6392313424b4118794419e18589a0476ae2570f2f2701134ef193250e5a1681f0e09ccc1b9187db808e6fa5ccae2488cb4e6a4145ce6c0b5715c644691cd6662652499230f2d0115039a93702c9c13c391c02610046b1b9cd49690e014dd5)))
(k 7 10 0x1c80b218b9d82e30939484799968dc0c6f45c393703f0e14a6285ad392d430a70e0e808de720f88672073be165298999693ea85ea984e3a76054271d2304dd83bbd024b42e1d824dc0bcedc40b2d0870b330543f7c198585ea2ae4eba144a42909295020f33b1443897936689536ee262461e15dde4609bb1905))))
(br 111
(br 127
(br 151
(k 5 9 0x34bf948ec3881b71df15948e89851271a41db68e89a98048adc54c1bef19)
(br 116
(k 6 9 0x3b1e5a690238f6112d343b0538b2357479383a918277c2794c8fbcfc842311646be1188b235f04cd87d092d01ba911e1e7d4f23ef19)
(k 8 12 0x1d42cd5108e31a5a08a1890e1859442b8a46442ea4e0e89c9318eda120e9589828da995262b1316a464a01623b51d6d1933438a7a98bc513bc8c779192c11c4b0cb4274c84ec074fe4c2f27894761d230fc3f450d32ff8f1a28b0bfbcec4c14c3f7bcfc8c439780e94d5cbc8c314388c2ca24e420594407d46d442d991de7e18b887ec2e4c3885eaf160b53627b8c5a982f28ab9483897ab8711fd4fef23190f)))
(br 133
(br 162
(br 90
(k 6 8 0x24c62650578e167613c765a058772a82720cc745b94cec3a4614dfc3f4f1de9e951d450bd778e9f8853170e8edac413f0b55)
(k 7 10 0x3b20978318f750b3337516858ea075544139d709eaa1f9c4c514455f0ec33d70e5642e4b4e2620fd3d5516640e5e4fa779f87b9d42e4c5ebbda6bf60ff8ff66c51c516a65ea2682cbd255c43cbc39c7e0f413b3911e22c7f42c3f95415e92a234a6b78b689db8988761ddb84a3b6b298160165eda456f90a47639b50e26203dc2d32450f3f71d5523))
(br 112
(k 7 10 0x2b0f3f1d846b6997146d2d526245715c2cacc4514d83e0eaaa09481e52858c415e18958b2308e3ca2e21d7151629093720a61dd5440edb4661ee448cdd5861736a6018c4e1a4dca2c19c586237db4396f99dc87b88b6f998721c8e916a6192bc30b2d)
(k 7 12 0xe70c2c39990ec72cb26188e424ef2302c75036eabe154b6647d154fc2e4c188ed7c310c8581ddc96cc876059884b28052eebe0b9b01ebe0bbd0f70c41b4a92b3627969d8714a8eaac584acd8aa8f0b18deba89b1246ceb0d909d89917a481b3b1d55ef2353)))
(br 149
(k 7 10 0x721202d8b3ac37de1e76a60b77c0fcd6725a1203c64090bcbe466e076ca3f2c53fef238a8b30bd23a93b3707f51e3aae42c390e51c24b52c233880fdf5703c0b52c8c2599a398c781e0566cbfceaa21884b33a90b27)
(k 7 11 0x1854c6e2d0c4de03ada0c51a5fe66165a4e23e4c1e23e4ce407ed3267224da41e2a165905a721927126fe3542e3f931d02b27ae1deea9912e3e4d648f1443c9d1c31c7f51e77859683a02c52dee61492cec28b98a5c40e4c5d44583bbee6390b2d272555))))
(br 105
(br 127
(k 6 9 0x104ec1e5e0f65ea66ea2f9c6454c87c989934d7c4ab895c825e7602a3b5d09e4adbab8c97879183697d122e763309)
(br 133
(k 4 6 0x73ae9c8923e0f9ce169e8822d93393f59)
(br 145
(k 7 11 0x59175a754224ed0cb70878a72d5076cb665a046be20b99da73661c9d8ed1049e7792c5295da904f2d067daa613d4c7366208cced745c1c843568ace51d640875cfe76118b36509bb02d999305f6e461e4c82408f1c266c2f91ab811c5cc824b4e6a42b499de22d985716d69ca19de2d091715)
(k 7 11 0x1047a865256856969eac88c218593d752d27d5127661351f543901eba393f0e443272e823990497a7204895415e9197a59d8048578b06fbc8eec090b4e7ef231fb70fc739b2b812ad2d3915a921))))
(br 133
(br 165
(k 6 11 0x1882359bd04f9a6ba4cd812048d22270c9c2d052c09ea1feed652ab48860b1722c1a466550bc485e186b85c5816ef5a4e0d23343ad3b42321988b9ed3f99592d)
(k 7 12 0x1d8a407828c88607dc41270f2f023e9590ecae2d2708c4e6907a9e483b0f93ba81e94ccc231f59089413b104b92d1f27b3310e76637cbc668a468b6966ccbd0403fc30bb9b32d2703a520a1d827417f2cda4254244f663a960ea66b217803366ef863bd68596939362cc38bd241385ebae449be42ecc139e926090b75695355))
(br 145
(br 112
(k 7 11 0x11272398a41f93959a09ae5a0fe8a63e639c7ccf2820f9b5c395cbf96ba8b99b0898f1b92d0aa9515696cc0b8fca24e6b4534385a720cf8c3697ea24142e1cb4d9e183b0514c5c34f3853c68210e666d530e5a453224e45cb5d42c609d98207414891795531cc52392cc73ce05c3b7f43c1412f)
(k 7 10 0x4f750b82ea60e4d2ea08ce431ce48e6cbb07f78c8a62aaefbcbbb315ce45c54514c876120c91964204faea1e2439d46c0cf781b797523bb051a410c16a773922ab5407e68ac383a4cc5355435900f13ca1ac816edd427c4304dcd49d95454b2816eecc1703f1b30ad48b319176508bad3aa1ac87e28b23392d))
(k 6 9 0x750623d752d1182cea44e76599b6ec5115cbc3c641436baa1c3209db4276939166320a3a926170e6531cc625a86eab2274755)))))))
(br 116
(br 180
(br 162
(k 7 12 0x20819a8953f0b9d803814fc41fe72540ed62e3a22264ea021bf5cd4310289a0e1e9af48438fb88d32022d4ea0a064e07fcde0465e6fa9e7ed00bec3fae3fe2a6fa9b716f52353d3721003c040687171d1124c093a9582d0bc9895e931034755)
(br 202
(br 161
(k 7 12 0x28a647c9c00848386d0383a564791e4602120a1d5e43ea13c3cc75850301700bf84210c2b781afcb8073aa180a37978802797d031d47c1709a02420abd82b4f599268fb91932601158f2c3032f102206378ec04c32b7d0509002460450e2e085bcd40d7ddc430546181aa8150edf47e477b305092d)
(k 7 12 0x1427468440e1ea2a4544c878143b1ff271340521d344726aa50c57a4843b1694c17d64dc5a2af76e00e47000e18483a683c5c0a220a89c051390e6d034f7b2900a6a016cc05752b00813cc9d4ac023e08ceab2be03a157b08828486a17028e61f917da15368e05a120a0a8b51c53177b0355))
(br 130
(k 6 8 0x2a071d5dc092d2dc7a1500f3711176e89a532dc841c8c21f740e5e5100f7a921046870fdd9939c7a170df0e6ddd7527)
(br 178
(k 8 12 0x430f70192b5121978377b10865d40875c5410dedd5640e3ea06a42be02e0ef61087d4a808c82979186e8f99e5d4158c8321ea0c41c6e146a46202425e4e07a8158a9351c4702f482a6e11e14fe2ef61ec3537238a94cfe0bce14350383cdddbc85299fcde7a0a9bc3177b7210d93a9799d206a43da2a6f1d405d97f970543f10153dff3e141f8296a3f0050f34f17f2f1374159bde45e0afa5f771903)
(br 194
(k 7 12 0x3f148424607a8a47e060f656ea109561c468f03d4427b431ba7a7b79270018f23cbc3f792305c21089f818ea3a818297b0c484bc9c14e92dcfc1b8f56e421bbd91847c302e865e1b81ea78e783d4f1d34a9fbc8182b993a88e07030ca420213c5dc212ae788e370fc4041b908564f7be78b1ef4c211b91cf72a5e4e2a1ec7b55792d)
(k 6 7 0x5190320e1f856320aee26c5c171f4647e0e1f4644a8c9f829187f178802fa320c5aa0ef6552d))))))
(br 84
(br 102
(br 178
(k 8 13 0x211742e268ad1dedba0448adf414642f132e2429355d6d1f512197052c6a37ee9080bc6ddda197d0508943ed177b2f426ea8d484c105d4ded1c7cc650dc9a65375f53e57c0fe7a7f68202852f636052f6360ddcd749e8ba7b293fb41d307b9e084147ba77a6287bed1487998a195b92e2e9ff93dca6d4290f4527f6ff4a12c842927bbdbb829a7adc329ee2eacdd21b91cf7aa13fa464392788bb2a054ff9e2d9f3d3fb8579)
(br 162
(k 5 9 0x50441fd0f5e51c084223e6361fd08422f20a823547a8e045e4111b05bd)
(br 90
(k 7 11 0xe63fcd29ded4fe0e5fe614b53602d2b5547029cb47088b32996bd8b8225eae9a842428ca8c7b2e968437a0a3637988e004a3357d6f3c311c368285c6a362387aca028d402fade61a85d0c7cc748a72cf61f8299786398fe544307cd0a1488e5a78050a6d4297f2f73d7941)
(k 7 11 0x1fe68b555e90447f6e291b48e14845ec238472cf6bfb863a57a3fb73174227f2a5b8a402c48adba029ecba52fe60a4fecfc5f32cc73ed149fd88a78fe0a6d4297f2f716a5608b773411b301ea157f7419efa4d3293fb3d029779b1ec052100aba029082e0511bd1b5f))))
(br 135
(k 4 5 0x5716bdac87b412dc6d195727)
(br 123
(k 7 10 0x386f43e9e48d0444095e9040ddb86e46422a17a120caf78419570f117a12084bc1179410655c8c28c7444422fa8cae32360a03b8e122dc5214848dde98e14852363ea4c8da372f11e79370923410465e20cc483682bb94abae9c22ebc8749546414c75d092d)
(br 111
(k 6 10 0x3289c96220248c0dccbbe462a27182ed5baba590837cf52caad209db4e409c4b3fe312d4641591d110fa30db87e7a462b9393e96420be3627570697d092d1905)
(br 105
(k 7 12 0x230a46ef429415d258b9d24b12f541af6e2ff15df0e607ef57c8cca0f93f483f65090eeae06d2e6bdb8a8ecd5629edea5d49082f826cc732f9183c848ab289ea415768b9aa5b8f4562a29597b)
(k 7 10 0xcb53258b846270c844168f85fc217a58364b16ac839411cf849d1d5416d4815a93d0122f0b5e6a48c53168f41b29590e639054f452824ef632c24ca104a31b258e88808ef7845e848da98169ca095cf46d0a8363a52f60367d099b0fa125a328ca5e27d571905))))))
(br 60
(br 102
(br 178
(k 7 11 0x1b66bb4ff8200af621c1d300ea34a08e3d91c7d5343f828b31f53c8d80b4a2387d7b0702bb8ca88f626a380577528caf9fd8474d38c9c2d03d4424e00bc6a1bf1e4611f5513740abe336a04f6e4247d78b)
(br 194
(k 7 10 0x22088382a8d9fca384e01c29471751790a107272f0d41fb470fc793d45044aa239fca683f603fdcf2ce91cb3d545c243c91f2c0f50a955f4c21ec8a125a2388e0391d3e47b0391cfe4253471bca647d6b97938e30a545e4718fe8a2f25e11c0f8e9308e9a3d91c3514aee59fc83f6cb7909178b)
(k 7 13 0x5ee444175d01d7d05191b05d3c8281705c6b96ba1a83a0afa1a814cb17799f19e02bb8b522a6a4c0b72321479693355d01c29bf8bbd8d84968290b866e5823e91c3d8b8640bb98f8814dfc6429298be787d3f92db91b099b)))
(br 90
(k 7 13 0x1d040c8ba110cd18281c6c4dc980539519587880e961775c0d2fa1b2ec5839693d976e64c06e8c8f518c48f1d3928c727e6a0fbaa728d062d21d19016d081397b2b0518e029a8c40f518e5935b47b2b072d)
(k 7 12 0xaa5a560380e828380510ab90405b46ea09baaf0e03d55c0f507316f682565e0fe496375047e1c07a8150562cbded04ae6425cc800bbabafc98dd0f3491cba15c360203f37719572b050847086c7d400b09f9a084d0107881e3da68fa8611900f1ff1f58b77570751)))
(br 48
(br 228
(br 182
(k 7 11 0x393501aaa587c7d6b80cca372051eda02b740f52a8096e6a7ee0e4bbda2e82af76e2e8e5543fc2a893355dd71745d46b68287b79034f11ade2ee680a76329ba05c72ff3748d1c97415fc0ae5a4dba01aa8ba0a1e6028ca0501818709)
(k 7 11 0x1ea5d029260e828c848d8018c8481b87884f0cd81b430a602948d92696120936594848d82e949fa86d2c0c0446c0c172a484298a46d74f6126e0181481af85d29c9814246cfc0373d8adb9546c554b09e1bd))
(br 216
(br 182
(br 212
(k 6 9 0x7bbf35c3ee81431ede55c028fba4f8401aaa588e392ea046e86d813e97416de3d40f50e4325d050f309)
(k 7 12 0x7019e4554b00e46431f1ac620ff0c7541aaea7a040f5334c4056915401311d00c6e0f4edaa022a008dd3e3d4936e80b81a39a554064733e7e25d064ba360a1e6120182e122ab74fdc690ff0020add3d1bade209bb6e76708fa5d2184e6c3807331ada4371dd500401092ff006f2e110c7c2a89e652c391e80a1fa1d015a4052ea78487981ea5d174049a9caaeb91e990f7f5))
(br 178
(k 7 10 0x5d3503a186a83a187882e9a81d0c6c961ba0e864e0bc4bc155f3d806c3d7c642587d27052f2101061065f40cda9f49c14bc1c304beba6e0dd7c64d48c438b8426e769065c3748705bf271045c1b0df0eee336a2e827b721d703)
(k 8 13 0x760f53744f0519091b060808c8dc8c191cf040c0a952e68f1b02a426e2048c0632120dc244fc3360709fff4c3807e1b73b1768c431ae762a0a4dd740eee0f2122e804111483978b81aae8482a0b87a6aba5e6e46088240f48427852c1e9a81bde444d4dc0a50cbc3b0de7ee0ff2979170300eed4fa0a0e0f484048c374bc1d0c371540a07eec3cc8059935c0c47bba0e17432f032741)))
(br 188
(k 7 12 0x430497b8120254f85dcc100ad4909b8f86f9b909eca608884120a0a8f41f848ce91fb040c01f86dc7b386decc0af6954e1b773154fc15243c36e02a6ef621ed2aa980e3f17c2ec9848b8ba7b37291b0f42a9180da9aa818ba32a4c44245c231cd66070843d110109e14b)
(k 7 12 0xa9180d7c03090965b8df496ee93f0f659375ccaa4e385cc73551b06d2ecc0309d66297f00c540084a652cf423054c53f030252dfd5041db9d26051b3a4520654f04190900c8280918015309e19b055872905c6eac9549ecd460da3c4ec1126369be908c1109e13b0e15ffe90e77c0887faa45d00c120a6ed4b7f9ba4f6e07a9480203553f4177))))
(br 216
(br 36
(br 102
(br 178
(k 7 11 0xb4154709e32362241493355d1bae65d14c841ba78b6dc5d291ec8e2d0d4dcf5fcce90731d8f8df938b405d74ec3da6b99483ae93fc82f1bf08cbc655f3f719061191382b74f6d4053c60aba748dc27b721d7)
(br 194
(k 7 11 0x7109747b6c86eddbf0becfedcca31b4ec792d4f28c2e889d8f25a115cc720e65fae1788f6836527f607b1be94d85ed9036c1b5bf6f7335c3c9186e7b1b7f1743622763e27ee26c9b0db781b6f3fb730dc3713da82f210dd775c1b2e889d885792d0ff086120a8c26e272f0541ccf9fd4b4010ca226a6e27793d)
(k 6 10 0x191b0211f1191b8438213e411dcc6f3efc266c23aa8238dc980ecb04f9f171b82e8b26f21746c050ff3f96f243bf092d)))
(k 7 12 0x6480419a3091b24c1bdf84a580de4d2e6423a280b1e324028af20d88e5d9f258788356528c7256370dcca037e125a0380e820412f0719994054437039791eefd04ae649c06a6e720116a8e641b8789bccc72ec9801370b8234728b3e1b012d790dc031e121ec6a13838420201ecba9213d9bab83da1824078f1702b7b0727084177b37412f23))
(br 24
(br 102
(k 7 10 0x2ca19f5e506641bb6a7d3749c2e86825e1445e8216a5889b5572fb26c2181b0f327dfde424b4268f98e6551f50f401044d4dc7328512762e2d79411346e3d9765c370ec5c5a26a1d127319b557bf)
(k 8 13 0x52587c7dca20280f07afa825603f93b4fd0fe5f504610281ea210a87abc393815c1d849d4401c3d9581f65049d0cbc03a086c07256f2438f2560f65e5687b2824e1b8564e96008e4554b2d9905dbf410a4e6029768c6c1e20b8350090f0a5800bca28d2155a6d46501405653900bc80e0500594bfc7dc6503d5aa0e21ebcba0a328ba0a5fe0dc1cca2e82879865029c8ca05011940e05b97fbf2d09))
(br 76
(k 7 10 0x1f20564e822d990b2ae0ac0eae1e24b0563ea0d55c642a50e3ea8257172302307158430eae0520a9ebd95a0939781b208fa8159c80514ff2046f6560390e2f1050fe515b4bfc2281c7b232b1f52d09)
(br 80
(k 7 11 0xf8794116cc8370f107d5045da310c5fe1b80486f25a122580287ab8078c8f66eaede67923021b503a0bae0e88421df0f01961071b81ea566e8161cfed5cd71188e7b2b07d42eaba7c8557d3f98741272f)
(k 7 12 0x2e37090012d091042206f217f95d7c16af6071b9386efa821b89c0563878f6057d572f0074100501dec9d0413b24fa0e3d9bab91978960e4028a5a05fbae1ba29687881b9697cf32646120f282461ba5823c9a58471b8f63723a2c98496ccafd81ecac0e8207b6a2f53ea09baae06860860601d0c4379274100643792d99d9)))))
(br 228
(k 8 11 0x70a88bc056aa5a973206f320d5742ef2df96a58185a2ff0023603017032241fe0a2aa2a7d96bc82ff00ef61c99415e4b47dc24c931711028d807360bb262ec3828f6ca0057f42b87070551b79032dbf0902419e3239887040d7c23c98190f15f8d80c266c1f0dc7e091b0252c0288974421b8295f3f1b077821b8da581de8559900a2aa2bc8454f8f07880a0057f41c7b650aa7b1b03bf092d4ff)
(k 7 12 0x47c201848148d8227e2951ae0f150ffb30431197939d274bb4fec0c9904a5b98434c9386c094b24c0a067e01807a959793835035d08cb774818a83cdf8bc0d32094b3d41009a31b0a7b2c104a8c17eca081c283e0906e0109230040dde4be8f23091b03799930dc8c12961fcf58260a581a9b9ba55e97329847553f1b03bd)))))))
(br 86
(br 111
(br 112
(br 84
(k 7 11 0x874fb0520a14bbc8923cfa784a3910d488301bf9ebca08dd11d5507841c8cd3ec21831ba238f4bc47ccd13bbc8185a83b3dc514bc89886955c2509889074a49429134101ea3211082e55525ef1f)
(br 180
(k 6 9 0x60b01edea368860c2cf64773f31f333d2e3b9f9bc81ab807aa081ebcbb22081ebca7e67299407af2994fce645fe3e03c050842c0c4755410827703573ac0c87a9da1ebf80f3f56f11e51f2f)
(br 36
(k 7 13 0x54e63e3a28b186e784490b9541d89f72a61ebf898f8e6390f4aa2a290de15ed04ca417bf9ec583e03d6fc311ebc8183d2104c8e2492aa97e8a086a83b758a061e8b51f53cdf80bd4f24618c18323ea626212ff1840f104fdc7abf032f8b0bcc3e07a622621a50434a1f2f01ee787a3e23eb7e7908473252f03d157)
(k 6 11 0x7c1f07d5cbfc22504ae9f60fb7b83f7e5e26c10999947961572ff07cbc388bdb41f4cb28ae0b03d90ae5e0bc7c7dc1b2bece881b710658d81ec8ca3f3e19bb98f1))))
(br 102
(br 178
(k 7 10 0x2523bc81ea214d1f84a1291ca45c0f745fc0e6dcec3a21053b45214c5a98981fdd28710537bbe183602d28b33ff85374bfa9f7775005c377ef27c153f9bcbcc9fa5052fe1f8283a6b09e8a3d7f15cf0c42a053781e7f9f77d100d9d8294c6b15184e2df6a0a84c7d309b2c371050f8b19)
(br 194
(k 6 9 0x14898fc3bc44fc6c21042f2ea3f072293a928844c141d0fc44110bc580f5730e6aa2e3fd1094726088bab784a471de8e2e3f15)
(br 202
(k 7 11 0x8e0440ee60a4948e398940a22214f4d01eaa213f03d423a9888e6238a81ea6aa2e148520a0a5162ae1b898661af82e6cd53647e7726abadea98981f5bf1d4bed864585853b919e08bbe1c5afb4405dfb644949a7f811bf6cc585203916a63791ca6e4293fbc30a745c43ab0c4c2fb0706dc32b05a305f61798fff0d3e4ea9730c3e239bd7cd90be5ef19)
(k 7 10 0x6414df461d4bec08a7c80e08a384dbf70e6c08ee6190ec45bc751d4f411c3539b1f43b68de9a210812978828ce1b885e0982688eaa61d5bca7837a0ed112a8b8654c0c85cfd4192f36fef1f))))
(br 92
(k 8 15 0x791f502c0fe12ff0fa9f65e16e762639108e12ff1f4f23f72f1d0a47e222b8c828575f1517cae4106ef45715dc2de1b0b73b131c839131d108422238b05c21b2b8c828d6250bc3cca1915d100e6503ca45c1b0f41b0e504ecae0a1850240b1d7cf22f57531306c0517ab8cc5a7f8213f0ae5e2e0bd5c2a814246c67bc6503f210244d9422af8ae5f1312b0a983ea5f194fc25c70b51fb6d03352caf2610575)
(k 7 13 0x84108322a12ca064099b464ec0cb6aa84828ca2bb849b08f3126e1a0b84241c5503212ca13452192fe2466709370c241c0f0647090864ec135509051b1f509feef0f5d5940cab828e107493f3026150fc164c5e348ae06d5c4c115ddc4459ddc55c831b1905c30b))))
(br 117
(br 161
(br 178
(k 7 10 0x15d68dd3ed686cc37749027a204f446107c59783e7d05e24253a9ad2300589648c30fa268a94bc056e8a96537524dd877d375ceb49c3bd694a3a4feddf0c3fc281f89bc15f4e2efde04c3ea5e64fd287e1514e780f502be9c46f0781eac57f9f77d10bec3ed68bec05c30f0f20bbf31ce67d2fb02c77054539ef20142c3f6611f5c3b58b03)
(k 7 11 0x3641f5c3b96881803d5f40eb43e82e1e081e02aa4e7840b814e43fc5805119f030900fa8b8776fd0fa82e1e080170c0c246c609f9842f1c872222e3ee20ac728900e7c016b4ac0f5890bec3ebbd6818d84d1815e19d81e0285f69707f3b3ca160636036e5a9211fef))
(br 171
(br 102
(k 6 11 0x7a81f128fc45346115d7a0a15d7a6fcb15d7a0aba18616722f47c61859e504bc441ea2e0f87b0f54103d55c9c04534165e8c30b412d55cbc87391713)
(k 8 12 0xb84c6c85b6d680e4bed861e20e63c1ca0f0d6b684083b87c31b1f507c3c5842402c05871713fc81ade16d07d84130587c1ca1eb7848f0f9787918c207a9f84c03d5054b5a08f40afad6a0e1f0a486119a1f843e0723e21510e3e2e7a2419ce2d5d3203ebd4a8301fddf378e5043303d7247207f4660fa81ea7f21e830f5e1610e438e6bd047f437bc38ce97843f5a15c82762b8fe83121cd4aae0b83d5043c611f2f27))
(k 6 9 0x7cbd861603d7a4413f0e786b46087cfc19d6f0918058943833e1ad0143e5e4e3553402da938827e061cc2700666fe426215c8754e10e44d03211547)))
(br 102
(br 121
(k 7 13 0xaa064a60c8a95a48752aa08ad1dd4a7e64dd5572726c05f786a73782054df5a1fd4d8295d0e452de148abca085611148e61518a8bc953089cbde2a844ba52be149eccb31cbecd561c9a987549e48a57443aa8a848d807432a7cbde17796f415411f0a6f674ae82b44baab5dfaa438c85d13295717)
(br 119
(br 161
(k 7 12 0x1fe6c29cd868df85611c3710bc11bc1890eaaa66fef1f22c36e18ca618709052e561dcb442b37c585824c2caee5a2088225ea6f24c3f0b2bc3710db8687a303f8619a292f51115afe81fcecf28586f0fd29c3f78d86f39184adba2e87f97e15e886d07e481fd9f11fc8bcbb6b5a1fff7858ef2fb8757)
(br 151
(k 7 11 0x5a9de821f2d4c47bc7c29b98a7360bb5a177b821bca4a629853a2074a4a786e20890e01f5e5dad0b532b4ea537a398e67fe2984407a98e9cf97bc6c01f92ba22074152f379284caf35ae82f5d11293442a21c54876f733941)
(k 7 10 0x3c0757a360a5e94d8494cb32db4b55ec3b8c6bb8c2c6485a84c21e3887f1af572bef72c95740e828572f53116d1575e9960b41104aebd2f5083c672ba2617a178201e5de5bd1f1de5f61cdc57b8a2e848ac6c079f9c4059798165e395d4111)))
(br 109
(k 7 11 0x1ba07a8730a87aa680555ed40b250515c398f9ad45ea821ea4e0ae1b250513290250bbd1c66c29af9b4439e1b89a209936b6f5de04cfdce204eb6f43f13f7858d9a2098fc4e1682aa30815b0a989816324de2b0b1b06129c90a43f36150c48e27d508c33f3612b570519)
(k 7 10 0xe914a0aa852c215c20ecf7b6ee815f54cc65ad479d72f515cbd84a4ef09ae66bf48e4e3136d44d7f1d75ca5055494568d8f21caa90e3cb683913f5de40b2f25294110e3c978da8e35d098152f138929487d6d195705))))
(k 6 11 0x21c3c11b0e1e5219270aa2ad488755172311c05cd81e1cf16ee72ae320b83cd270a3aa8a80ec2aaaf63a46db33b2a81bb38326cae72335238554058b5572f23190f052b))))
(br 76
(br 111
(br 112
(br 66
(k 7 11 0x32770c42b24bff2898424b7101fc7c4670ceaee084feceb4a0a8741d0c8989643a25f83e0a884321e0de3210f6be9c70c7dc4716ae01d594b3904b0f23369084b1311c5445c48172b4773029778b1d5541)
(br 82
(br 84
(k 6 11 0x3d4521908ae32b1981997ead5e42fdc307f53ec2fd5abfc85a0c8467c7cdb67d4e30bf5864fb3fc83e551f36d0aa4a1333b3)
(br 60
(k 7 13 0x1b4663e601eae2529f61963eea17181d19452b03d40e1d8744c42661fc80ec5b79a7dc7cc1d1541110b8e2b7e93ec6f337e8469545c7346e28746dc4312a96dc8088651ade5317bb8cfeb6cfa94a169074c210886476865c4feddc1bcf64111f337e8f888d20c4442158c8db88199f2db9b3)
(k 7 10 0xb5b4662308a5649368cc47a27188da33207d6422a0e2c5725e887d7f90f9857d14fb771120f1b324192f70c59366e22db96d03d43b0e89884d101ea217116dcd99987d224cc099695e3cc099bce0dde2c0cc49541e33d1230f7)))
(k 6 10 0x225b41333750ea5a961d44c0a4f49426823a968f8561243b211f10bea238b0841312aadc968235503aab2a829609387a6770544316108b23e649b903a8e11924944283c21f99)))
(br 92
(br 204
(k 7 12 0x70888391882f0f29171f8410d9d8983a0e94f082bbfc4817e87b858bc3c641c1f88865133b0551ca089b84744205382be0b0ec24c171518c82855e1083c2d61d07bc2ca191501ab04f484bc7e0a4aa4bc207262292a8e85b8f8b88211f1bd06c168f413b134b)
(k 7 12 0x1948a095f0fdc270cd95c5505f0f292a8b8be2606dcabfc37a1ee0ae2e192f0ae5e7ea05a998bf42c7f664125a1283c092d044ca0883ca41155170f21985a08832f2fab898ae323ea05b323ea4cbc91ebe01f1e1707a0a1da589a0826ae5e1545c9b168c80541168984a7f982412b8361da59043ba992d5c4c03b7705c15f03153c1712b8c809a58aa19770b2d0f78b))
(br 90
(br 162
(k 5 7 0x1d8888eaa1737bc23b6e4b484210ec3e0ec7555b446bf884469895474653b3313)
(k 8 12 0xc89884191565384e20e07e221307eda421905032ca0c884141f026e2660e3ea360266636411863e20ac5af483c2043c6450d4aada0a15750b0028cbbe18064d44fb392ab68283e607a98e429f6caea087b4aa2343b211cf68721a8e414351cb282c667c191080587b8c8a642ca0ec3e32330cc841f96e4108213b064d4aa10914e5b414134563ee10b69d8e43e1081ea317133070420146dc2de60bb91721f1f54ff658b2d))
(k 7 11 0x12c2e7849a965e01cbc150b08455251fa5e8816c78265eb20b63c2bbb9783e19c27502509ac815d4fcc7087b82a0225614b6a082ba858ae03e60aea194bfe2f84196e43dc21750b2d03e65a1697f8bc1944dc25fe128fc4d132fd10fc26e10652ff8b2d4ff0423332f083b650b47666261ee169c20be5033212d9f754b0f9))))
(br 117
(br 161
(k 8 12 0xa5e29a280a171d0ae6a1f216d308a347a647c4da2c3dc2c52b44775284215d11f105c2b16ae5e1e06177d107bab55c0bdb4c2ae1f8b4314603587b92d1f711b0810dc87316732d0725a1b716d091862b21c3c2c43c58577221d33160db860f70bb92de1294a5688f881e159870c471607f6ef860be881f1616ae28c5c7c9c01eb723e21a96f0864d6858ee1c5df4452d6b0c178d48d46f61d11f12f5749)
(k 8 12 0x568b4ad01ea8a5e4602eb5862f784bd240d4fe3c39e103b0ea30d4e4b4241f2b487c310e661ee160f979386207424147e0bd241d2084f085e0b07466460d80b1e1c90784245c28d243270c1ee16667641066f63a4e03c111f99054bc0fd6815572097a18169902af65e4e1edb42534a401541e1c3192675a6186a330b4e786641ff197a4835198fa835412f07a0b4c44d647d0c04ccd840d63cfc316af09aa352d6d0947))
(br 99
(br 161
(k 6 10 0x5c0f5485c492d65023a9090d472b90130e398b2d01e46ae2a1781c93db6a4243a9687c82813eee50e08a3e2e36786028b5d42c618b8720a0f073728b2de10b331135727)
(br 151
(k 8 12 0xf6130b04c7d640ad484811eb7840b1789aca484b0a9a875410e40da9def08725a0a0d95a5a104ec3a0a104ec3a96261f205af7520bdec43e48b8a63302c412fc9135902c4170978791807444f786364b2b4ea1cc0d85a98e70cea02d4f96e407c16a79205c39c21f398b2d03b398798730bc159bd82a73598b360b997a383b398798750b17e0acc4c04f0cea161ce2cbc3d91d6413e399394127)
(k 7 11 0x26960f6ea390f9050e45e430265e460d43e5d5641d4c44c3907cdd43e41cd687287c304fb1fd0f9e5882f2ea16298a33b0f89979380f7b0982a4a0b8f60fa0c4d64961043a2b904ed06208f899384151bda0c618825e4e1c9d43e475091d056d2905eb207d650c12055ec96e11043a152f2747)))
(br 123
(br 110
(k 6 9 0x3aae8ea5a4b174a5b45905a429615a518496a28be09755d471cc753a6f41e2a12d1c755d38c74906b41d8b6d392d550daba718092d6d0519)
(k 7 11 0xea19052588d0c828eaca5a610ad3d1d42d74c20b4f411550ad3d5d16a3aca1822934322d6da903d8f0b978e33905e231eaab223c9a5202a1d8f2f0583a96aa03dc2c2d1f344e208b77c15d572f190f2312c52089745d074541d4b0f55087168f95aaeba324c897a2c305abd4b0667e19086871f2d5dad4749))
(k 3 3 0x2703ca42719)))))
(br 66
(br 151
(br 226
(k 7 14 0x2dc9cec1284c741640985b6a1c74fc41d5b40609958ef0e3a4e0a7089dbcba52166563a80e9b4423cd47d012302fa20b9fd818013fb0e4031600e893b7817035d7301d230f2380fc93bd84e8e5603a4a4727073ce2e061e84a3a4701150245d230a4064d48e048bb7b9818e6088171109bf8f839771cc727f6824e01e2e13a39a201046ee06265216e1d03133b4b71)
(br 206
(br 162
(k 7 10 0x17206260ba9de82e130b226088b8184a112783f1111739c1198ca8980f7814c04744c164744ce71711023010b2220f03130041fa81ac8941fa818b8e8e10149bd01d2b2dc044c1aedc04940100d64709180c94031711413b)
(k 7 12 0x1711099383994c7c0f0470a49c24660818176081ae8e1009180d4ef40322c8988a2ea6060c8250ac4d25fc0ad2473808ac744d4c9c7fbc1d06b2901158359480929ecece900744dd11c07bdcc2308e024e0272925d1036f0b71308f787b089f89c41d2729051cc074d4227e06b17d10b29035d41))
(br 194
(br 102
(k 7 10 0x2a009ec08a1928c21e9a1d8e6ba164e41d5b8a10107c96444ed2c4c10ede3a521efbc54225ac94ba7b089d81e5d01672dee62e02e8aa17b21c876a0f742178622942fe268ad0f6a0587d68861cdfc4715efd90e6264716b0e1fca53473d725bf27)
(k 7 9 0x568152b2684c2c0085802961206b5ab2862c82a2eb987839170995822078445c1d16e47889da58980918730460af7bd8798e78209854475ab99c958d95fc383a2b17e3b0e0eb68583b0ec3815472b075b47dc0941f12e60fdc94260599a3b950f1d230127))
(k 6 11 0x530e64e17e76ee07820980f1fa8bdc0ba9cae78018994cb8ea5827eb0260222e75a544c8c11cb938081385c465c0c7447154bef))))
(br 121
(br 102
(br 226
(k 7 11 0x1a2190e83a1225845249fc84b88521642e52ba28d3c109a984b3d2270bb78022a820b80130988295d17e30c41504cc4e962f68261729cbd702b1637825317f0ae8a684d0bbd9aa1713ad57)
(br 206
(k 6 9 0x744202edee629bd4b052ba3bcfe55040d46f4d11450249a922e8e85da305fbc6435211f)
(br 216
(k 6 10 0xc4668c1dc64e6e3820a9c52c2fd34f204d2e548662136fc3d7906f590bdfa194855043b4842ede3da0c325203f8c9a10eb988fa4d2fc7bd9d71557)
(k 7 11 0x6fd1429a28519a36086ce8b06f52c3f0c42a7a05235434ff02a87b20bae61543bfd12570c10854d4290a8fd6411148bd6a0821ecc28ed770f76184bc31bc2a2182a9a9ffb2052ba6f731081fa2a0e4012f360b79fc66ff4415159da135938c4b4d2e9a9da7b17ad57))))
(k 7 12 0xf9ba180f371a87c82b4902a56c187cdc6a86b21043e8609057ad4905396569ea186d1cc2a6ebdad09355d21c131ff180a8feb4ae6a568f86d106ae1aa0acd6c5a18a31f4fb840aaf4d6b4241c0d5041885c4c742a01d84548f95a6a6e421206a124d110353770848bd729aa690a4a588a4113456921d10821ac9b8045720959c8022b0f27))
(br 161
(br 178
(br 216
(k 7 11 0x1585836d683a1889079586f0101e029a4483cac890f83e1c7dc89432704e56368386a170a871b5079829b83e9c414bfc1f5bce20b6a02014ac0636ee7710507174d4151f4e2de021e460bcfb4de2e94c2a0285c0eb880b7da8216f0a8ba37be8b52371050f03)
(br 236
(k 7 12 0x5683a181f2490b0721f0dd870e4ac7df0cbe6ee21c563ee6ed6d280a2690c1c132b1bc6f1f701d1270e90f03cac351f414dc29d283d682e1c4a5d20a2e9a80a152b0140400b780177001217f4ff7107d12307afe768bf24c4bfc283dca53be18e985528b3017a4fed82ef5a2d5c5d274ae85401004fd4012f3184ef82de0b84dbf057fd103)
(k 7 13 0xfa71a90782838d483c14ac5d350e20a021f6b4610c20f77713ee883918029628087f2132b1f7c305672ea7f6ee0ace42b038e1bb8fb88c043f44046e20ba34a4e3f9c50aa53b8295d0a94a0e4fec1eeede0b8fa71057fd103)))
(k 7 11 0x4603b7d77050d5767c13038031700a9823355d1f049070b0ba05d123174074042f86bf0503005ba004c41cde006222e18872c39380c4c054c7c1de2c8c7700ba3ca00b86ef160782e206107231d6464e0301753378182e22809bcdd01ea8a49017f27e51fef))
(br 111
(br 191
(br 112
(k 6 8 0x3a535707a81da4bf898033f712c7203370530518eb862ff1242284da49e50926f1f07c52dc401b952c491fef11)
(k 7 13 0x1cda0987c82a07490b01601c5c24269d9ac3e0ff44d524441b8481626e3a490a581ff18426e3e88e884a3e8881c0a5325f288d1b8471cfa1ab09c67c11134fa2e06a9642113711a3b1c8294c4e2c8c225c6422080f9f78c4adf8277a588a684a105de96222e1824112b79de961f78c14447d26909b9422b8461f564daa1c5410528d8257531303))
(br 171
(k 6 9 0x51e9d87f6b938f928270f0387a84e2684620818b8381fa08e828880e5dd047450818ae41230ec14572093bf82724f29c57a5753104bd209d80463fa72038b411d4b13)
(br 112
(k 6 10 0x7f1d250887f310234b311d1c41ca5a09d8988208a35fc3d4018dc4a0f570ef0fdd41150a67f891430e07ddfc0fba0bbdbe2a9a05497a22bc58afde461e0aefe4b4d0321)
(k 7 12 0x6a8a15cec140f8981c3b050906a42929609a246a12db4151f0904c1fef490b03dc111085744c1378820a530452f94042117568a7be8d10f6138cf8150f0891f8201444208a909b8620c2968225b89d89c5918394752c841f258884a2107c47040ed2c2a426e109f83a16a77423882bf94c5e904c4413b0c48418a0a7cefe51d4b1303))))
(br 171
(br 101
(k 8 13 0x174f6768281e263892c1b8b86e6aba0184c6a053b0149615cac9c1f2b982578b4f818f9a781ff455c13abe09be7152cf8e10707c0c6e8f9392f95cc5715f042eab9c67c70a997497ca76922586e131a81e2eba0888d171a86a17029bba43da1e080a37135d3b006de1ea8204d040513813138581b840b888f92f94029844e8209b8cf8e8411100b430d48c68ac8b5d117035700a071a9186a1b828860b1703415d83)
(k 6 10 0x3d44a1644c172c888386e04e921ea1e250591d11076f00fc0c450475060a03e3a2696128035eab86b0f417b15))
(br 102
(k 6 10 0x3d4c1045047d005efd90be53f0c143084223ede10a5a683e92c447d5d351f414dc0fc3ca6d52b0fd64710513097de5703a0add4127)
(k 7 10 0xb2218380a218386abb5a1f814b22090c3f49070b03f0b3501c08a0af4d424176b42ed6859aa4a587e4b0b3e3375d2986a1aa0826029b87e6a3a0fa0a6e35835912cba14c7cac3c0288b531274b047e6a1f00b823f830723152053700b121f0707c1307aa78133b4903d504131d2b27)))))))
(br 206
(br 36
(br 111
(br 90
(k 8 12 0x26117bc64420a0743f45190bd11e77de3626a60723064427f17f96552fc4d4c0f9e5d5bc3717ecf51dcbbc645cdf8984f111e44c191082ba8d8180f510b28bf10bc8188d1086a03192a8d807a84c0efc7e2c1a8ec6c3e08c4d57bc0f898531b4f9083e49328142fb085e40c641e40c4d56e4b41d07c3bd51306535731d8880fc7515a4530cc2e29a28e8e1233b135511e5a1df0865613d214b)
(br 74
(k 6 7 0xd839f0de82621934b17aef1b0aa131d1c2277a964614e6c96299c414bade82619ef1b03)
(br 162
(k 6 9 0x6b9144c4326238f1157e0d5256f797503076822d03e4a13d501f1f9ab99de76221e58f26030ec9c84691a493118ccec22a68a66677918e898491bc0ce1233b255599)
(k 7 10 0x230ca23992707e0ad938c37852ff1637e8df9380895829bdd40c1688e3c6893827b92d99e1013330f5b413022194d4571cc9383d37e888a0f5095be8ce20384c0709dc96807af1917642a83d5149e64ef06645135306511453689a4ade5f81ea25792d75031f))))
(br 151
(k 7 10 0x1922eba9a812561d5642e09894da4e09ab277878daf84d1322417d9e72db45c240982e221281b11131def04c2e0f01f2260f3b01e1d131bbd05cd54f89894b52c36899ae08a692826b22fc8a220b6244c4d2508c79756d171f03)
(k 7 11 0x17c8c03d47e649c9601c24961bc441ea3e06005372306c0d7c2303d40c7c77828ca072d0dc8c1703091325a06e4f323e5f1460e1a5940f8feb57e0e5a121c405038d8481ea6f1f034d1904b933241f1aba91c786c89d041706eb217cb2303d41cb1045c0f9e9fe49dd5e40c1180a96b975015ba169a8962d07b706c1f07c6a325b4665b0c5f67903096d)))
(br 56
(br 102
(br 82
(br 111
(k 6 9 0x1c47116c685ae6039fdb8b91b0d611c11f865bca421022777a2a884b52c210fdfc271fa591a110e822098eaa98a1d191b234321106514820889426922d5bc55451d1fef)
(br 151
(k 7 13 0x2e278705cb22605e1c274d2502e36710f8224eda3bdc47e16938780d9d9cd04e22d01e05c75fec1d131b0ff7b78882ef023de04cbd44a0a12b79482ea65ee05dec4a1686c3c171f44e1f1217bd2225937aa6be68b6881dbd16b7db0429898fc492db96daf0524a2c8521f20a0a5b4d422de82f52941175d)
(k 7 10 0x17a07aa082213128e8590445cbd4131287c83d67d42c8eafd06495f50dd8b0ff45041fe8de8116eacba83507a8f813d51a8152fbc27388d106ee476f40f507e134905c263a37de3742efee2ee88112e8bba80f57fef41296d1fc2e0f00a17b91b015a2e2015bb725a1a85cdd00f96f11bee4843a0a171bef19)))
(br 74
(k 6 9 0x210123a9cd8aa354851c550851ef52c23c58015311ca6e42aa98a5c455155aa6aa98fd1c537a002de321cd143aaa155aa3a2147ef1b)
(br 130
(k 7 11 0x2e40047f72f0f8dae07f70d34188a4aa4111c4519a38b3b43a0e8c87f7b721c6bf204c048e6e5fa2111c312ab880f5012abfa2f7cc82e3eaa8350b9578c557d470b4210983c214717b9aa6fde9b5a1b4d42e9949a3fa2e0f4fa13c8a5b96f20740b88dea583a452d1fd0175)
(k 7 12 0x7504c4e1f84d642eaa11542263738da37e08884deea023be647dad02ebaea8e1425096df8ca084dd366412ac85c25084dc04009642e3a2147751fd1d532361f5b47d4708f92374d3f902509ac85d542fd109157e098941110afa8426eea02354b4822a8fbaa3a2147794b))))
(br 112
(k 7 11 0x11e0841312aa80b8420c04ade41b83392a34d0525320a8e2d720dcbf5061560c0f57f45ef011f99020ca725b41c05cd386aa2e4298643b73deab92560b9c33b05e0db420897de56ab0e32cad0e0ada2b98f120c1e1fef990abae03caa3b0e1ee08a1e7788958088ff7b6e18567f917f82103fde22da1ee1de4aaa03a37de2221c31fb010b)
(br 110
(k 7 10 0xad014053500af875055e8aa351d404b7847506d7505172ad3ab6ae9a86a0f718e0aea021602d250884cef213b0107e87471320b113bc8404d40744cac754c82c5e9ac94ecd102ee41bef1d01554b)
(k 7 12 0x21c0e978621c1c439aa587eb4005552e64ad007190ad56b72412cfdc25f78fdcc808582a91cd40875c3dc052c005d46c15442ea0296be174d4174d43dc69755510e64e18966b8fd743dc3496852baea6ada04c4296042ca5a530852c3dc1f82e1826210846c4b6b04cfdd410a582619051fb010b93))))
(br 162
(br 111
(k 8 11 0x1de5a17260aa17de461561c660587c81f8985c9813888251144c745aaa16461ee0428fde1f91e3c09aa8851623f79683b1110ee31d550ec849c77898209d9de3a267792aa91cc81fbd00a769311ea8762209cec8453129a423110fc23bd0a68f132384e23de3a23894b555d4751d42c0471c8e0ec45e416088fbade93237a5423eaa55e4111f751d42fbc5f9d425235508eea0b212d03)
(k 7 12 0x460f9015aa290b8703e6eea1aa265e828ba3f35ad3a8a40db41ac9835210fd0414b56b405c66dfbaaeb7a1a88462136b4ebaa5a068e11c991304f320f83a4e170e1043a2647752b0a6261108f2a045d4467ea3a02b0b13089da0803c76b4fd41775bd05c0eae8786a8460b53ad6d13e244c4a15baa66870b233d575472d0355))
(br 130
(br 102
(k 7 12 0x29cf04aaa3ab695a51dfa68ea07a9c5477e024e128eada094225205fbc6534bf0dc4a3691445d4046a845d51dbc148ea7e8e05c8e52aabd11e8d740445d54756d02c2289ba8081719baa3a98ea07a8c986bf375d4043ab685f97a9de8a2e590095a56267492aa818999aa9a3bcfc6255e3ad15433d575472d)
(k 6 11 0x10e0bad043acaad6816c3b687b9d48c3ab68e3c3026660881ea134fb6d750101ef0e026aa56ea2991a53331b70cea0216374dd294d2a80dfde1ee8b0ee304c7dc65bf019927))
(br 154
(k 6 9 0x21eb414eb6f4ad3a9687c8168087b90f5a1b8aab20fc14a61f9680ba9181561c87008dd34fe40100555066430db41c2e4ea5a3221cea5aaa56079045a04411257523010b27)
(k 7 11 0x551944603324e0aa473f14e78331578eb57e4e0b84eda3f822de0218822de1a8a5751dd40c13ba80f9753749c0c0b89e1c272eba87f2e938137f08975d40c073a8fe1f9d5bc0c07b788c9d34a45d138de1cebc9c295d03550471e0fc15d410ba9bc094de1ee75552327010b))))))
(br 216
(br 56
(br 102
(br 121
(k 7 11 0x10b85a7355e33e8e32ca7faff5c350b4deb2378ba1815591145c0ff0d5147d40aac80444bc8b82918bcebdf82a17ad570aa77cb8e854054dc55130bbca08623caa96a58ef553b484718085c6476909ae62552d05aef45151f12c290a8aa2971778d815210d4ed175d575f)
(br 111
(k 8 10 0x6538dae3ea1687cd2c4106f2742e315427aef20322dcbe338d9414899462d190456fa3114d1f010f1938fe821710433e5a284fa2602942266e82f208a3212e5c75c5de07a84d047e640772ae2960ece63e20c829cf0ec523e222e2ef1b35c0f4d1da26134fa1e32bea05484dd5d7c148d826195703a4f110cb88321d03c54154742a972e83ef0e61ea55088591d398fe1cda9d89a080eaa867bc5503c3d6dc55392d0b)
(br 151
(k 7 13 0xf1b01d0f0a4a62e361639a5c02e22961b3b39a78130ba5a5c7506e225f7814c6a1f2ba360561f259130b2164a961284a13591f2d0da6a158986d052701fb71c89ac8fa0745efde4e5d0f0f3c64d38c9b7e431ecba39bbc4473390b1741)
(k 7 11 0x4bad0ba0add0b1e48603e41483375049c029747cc3a2ec1826112ea08b858157b1063637a088805a08787aa69482d0b03c07e78e60b9d8f88831720c15c5de0a96858d8e26e968f8dd02c140742c143e41d0a8bda8151707d1f72c5e2165f89050f5719))))
(br 94
(k 6 13 0x1642c4e0dc7c154b47f040566aaca39547cb405cdc56350fa382d3555410b28e23958d55ce4471b42c375f87ad09c0e5501ea390b47c160e0442e1db459038ae2d35470f7)
(br 100
(k 7 11 0x3ea0f105fe0211d646e022b24543842130b51f5c3dc063d2c0107880296be174d4065740caeb49ab6812c2a5d0f7411b45d0f34969a8ad54710b40f1b02696d601f725ae21ee359c70c0d4fdc11c70f70541905c31fb010b)
(br 110
(k 6 7 0x2954ac1f5176b416aaa59a8651943f97d2ff4b0106dc215bccc83956aa8150e4b55487193505b12350270e650f7010b)
(br 82
(k 7 12 0x8803e83d70f7b7106539239070132aeb80eaa90623ae3f61ee1575c551fbc3016d02e056eb681110554741570c747ec061c39106ad21c7386da5241a1c573919104153bd14839225bbc4b2d20c383a41224b4e554113243c3f620db455452ff0321e1108a26111fbc3012b)
(k 6 12 0xd22d552b4781f37106709ca39de3da0a1c0b62504e554ac41b2862210acec105e51ebea085947f4e40a8263a56aa96194650f2de10e3228884cac0f5651f0199))))))
(br 102
(br 162
(k 7 10 0x150c402470463aab2e09fb40a67f3c3d2a8a65c7404a229eaa773b7105226ae011175523a7c852552fd1f3c0cd55861601e3aab5a008253b55bf2741014020a8c51c2523847cd05daed42514c4c8efe2389402ce45ebc830a1c53c27876b4fd45d0b0f552d)
(br 178
(k 6 10 0x1ec5453098072cda83cb4175043ca5b41085a277e020c42e15ad04d6f1698856fd1cad5f8449347ceb4471ace2037e23b503e5f64487eb45d0b0f19)
(br 130
(k 7 10 0x4ec111d01eafe2f1388c80f5c317d88c054f6fc04154717447152905cba2e938024715554108c09df80831ad054637e8e0d63fe71b503d5fcad0f1909439e32388705c39413ff0e4bcdaed41c98bf8298e45eb439bf85552d)
(k 7 10 0x4610c392d09ac8222e9bca4118fd84f2d43391738cda4eaa138a17193df82d130fd91808e3ad0732716f1df90d1c270fe4e5fa694826270443f7860887eefc04130b8330cdfe45d1f317ad0020f2d2ee1813590082a5d168bdf8da1c9283cb503ada3e7860787b8feb5bf27550b))))
(br 111
(br 92
(k 7 12 0x1683b11078551d89c7fb885a13c704caa4f32961549c154747626e21567cb425898aa5a109549d05e49502913971d885c41307803dc4146463a992c4cbfd5d7c09554b4134104f7552d04d5cbfc08955c425b589864638799fc1e5a06f99898fee4525552d04a0f5541270f70b)
(k 7 12 0x4b0581f72f8472d8f047413889813550aa8abf472d994b0822d1302696d60321e5ae2065c47ec2e4c0b61c7c5f84b11078fb9583ef0e01ea3f7e07a8fbb297e05a1ca0c789584b0ed063c5947dd7d4bf026963ee6f3212866266d17f8330f7064da2a99e18789622096b70f2d0b7c30f416f10b27))
(br 121
(k 6 10 0x5a06e725a0547d45d0ded5dc352d571645f3706ab22cafcdcb47eb50c1aa1599374b930552b990ad2c01f7552b2d99e127)
(br 151
(k 6 9 0x2e1c594302e160e4b52e4c6d2c805e21ee1682ba1e466a2188c7b07816264e03ee4f32431181f214eb4ad5f5271185c380b932188617e8313321cd0461c49685938161f23392b)
(k 7 12 0xb35a86519184607e64dc9c43118371f2702eabd6a18050b930dc1a8f879182e05278919014ad27498371f232b50cc901ee3270d5a0283d43dedc17029c938380149eb405c3392b08c931142e460b815ba4e1ee1049eb4376dc965d27c3870b6d))))))
(br 102
(br 82
(br 111
(k 7 9 0x77442e4a46cd1279b2dc3fb2905227a2820391f8569ba81b2347edee4b40aa5b6e29b90fe33a2e206744678d9724f36088fe32e20885c4e1b4144d042ac2b4c0eb9a341b19b92db3)
(k 7 12 0x6882d1750565d40bb1c4f36710b2ea821ef445c93cd87b3fb0117f379fde9b45040508b8a69481cc3f44170143ee46c14dc938272ee8ab86eb341587d98ddc96803977445c1581c53a20ae23205c6cb906419053a4524a148be8b881641f66e6291c9fd8ba1382876272e898523917d14104173389d22c9cc29fd80746eccddb773b92d55))
(br 130
(k 6 9 0x997100e1301135ae8e42d683547af2398e47f61405d4b4990aa8f5a1545c238aa14290888e2a2dd3017541)
(k 8 11 0x2aa657cc211e9ae260a78dae8e05c4fc6aa0846e1e89808012af19651e67443eaa8fa8f5a0f4fa176d214aa290fc4f44f1ee88de2d0dcfa9e3dd3011c60214854aab217477504d3ea3d68fa164fcd1dd46b91c7f89d1214da3ea3d68108a47f3d41168080bae855045a8eeaf2ae021ed47850263b0a9482a1d47d10553bd1013012a9dccb8855021756fd1aa55757947852d4b)))
(br 110
(k 6 11 0x39ad3a872520a87238c4828c8598e6655a752d1d50554ac3a968e24c9d4e43a96aaa582d0f71f42a96e3ba858095a571725bc20fba655a9602a5d41750c95a3e8338e5d752d0b35)
(br 100
(k 7 10 0x1c20ab725a961a4140645a1ee02832bb8616852baea6ada032e22d15e182d350f71a4f20b565f4baeaaa01b2db90ae4b13d10f70542d08a1d197105c30cf570550421084e4b4fc4831b75010b)
(k 8 15 0x2b408808c91c838398ec3ba20e69e83710aa21392db90f7104155cc52e21096dce180b680b9c80a173b6eb680f2a9723a1ee2e4770c061c2a96b4455ad0a41b1908a1d0c89844040e73da2b91d418365a0074505570cac2c0f9b8209ca39061cc73725a3da1cd1b31ca0aa9583e5f30731b41b881e25aa96dc883a20332003860d78c9a87ad8f055b92d25cc80200cc81f2b064d4290d465be419c9ad0b49)))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 5) 279 (0x1000000040004110000000000000000000000000000000, 0x1111111000000000000000000000000000000000000) :=
  (br 163
(br 186
(br 102
(br 214
(br 196
(k 5 9 0x2b621bc7cd621d2ec02470321e00838948e5e2b2e17cd16a603894f6471541)
(br 84
(k 6 9 0x6d050146d055145c446f0abd86d5914cde2e1985d8e02260b804790861ee1fd1700918026f0d60297624a5e832bea58a5962de7497d4e9b11547)
(br 56
(k 7 11 0x7c12d357e5d7a2647c32dd805e40e8551442bebea10c7cc32cc90de40c9a85c110c83a2621015f0b217008021f320382a2e863ebf20379bcd371eb4863e67190de44b10c557ec4193781de52082f7aa61502e074044f5c12a288493c79625c4c972525dbc0e8081c975e928680e25154d008da89ac8222e02a5ea4906686d41c052688a06a6ac88a151725432f)
(k 7 12 0x5089536b40385c441110c668421d692804bc56a647cc1291d34005dc5464070d2f4901b45cbd0eb40028a9a008e32280838fdb79e18070085cbcbec24178125f029a7adc54ffc19378194f5b8acb97d79bb92f1608de4a112844025e02a2e074d0de2e076d05c0f760dacb2288ae232112f01093fb4f9))))
(br 178
(br 230
(k 7 11 0x3a47e21ff4f5f30558a39856df4c01a43da150ef39ce084323fee2749f8a7c583880926dc0647fc3cc2388e023fe1285e02dfe425ef480119714f772dc3a1962842388c8ff842004bfae232de1c464095d5e4be2f010da503a314f464343d1567)
(k 7 11 0xe7279a2d313c1b177a0aaf43fd0008c8ff879a7c5bb8238a94ef4b774e99ff916a509f16ee042021a108a81323baa594a4f53bd4f702f4985528325ff084922aee0865fb20658412924bd0c278cb891c7d4218f98bc9e2cbcc3d03a14d3c947abe61ee0e83eb06920a69e1e613d4fa40053de4be9ee13979c5896531ff8471d07fc857cef40700eb6320743c0e25108084f214715eb))
(br 190
(k 6 10 0x19c7ce2dff4299bc7f941e8cb14a627bae5bc13ee4be63e2bd610a2a0f75f03217d1c547d424bcc0553c0a8be51191f53adcbfe93c40175f08d86a23212491f52f377)
(br 130
(k 7 14 0x491de2c09e38632ee41b9049d917da789b3d60a81d10f2bae2c11c553def40723ab4e32fb09002472fb499f517a00968551daa759e80f2385b8e5f692bea1684f74fbd04c0e1203c025f6923f62f492530a8de15b97fd1dd3c424bb9ff8153ff093d27f7d65f0a044ed7a6f02549730f5042510de8699ab77496e4f1bd0f504468688fd3d62a093d67f65e88e929e23ff2dd3)
(br 94
(br 220
(k 6 8 0xbd212f5dc1ea08494173086f4340965ec5bc365945f4cb641eece9109ec1711471503fd11cffc7cef4ad09047991f3492d)
(k 8 12 0x92334adf2e0d90d4f141064df2e1397c5e104bf64bce2c2500e5e92ee02216904943dc1372eb094320e86434b113c65bc2b2e1681519088943fc1102220a9bff85b990ac8bb21397bfe93c4953c074342b2e7b16ce368228b81d7eec5e8688e1933a98126d1251ee4bd168eaee7fe529dc3add91ef53dc7cc11d247cc125db657cbcc1509c940d92f54f2f3eb8b02a7ff7a090da0e47492f85))
(br 58
(k 8 11 0x192f754eb3d1d44e3f66c89cbd620c87a3a20a98322509e328ede0940445a5c1eec933aa38ab384f8b03f10ff9e89e021a208210108a7a58da011449e01196f97713ac8b0aac4153d4104cb70dbd2c421ed3987a2b2fa6034322594d3e2c10a78012f197705b72970534f418b6705a120357cc9ef7a72c5c28260a101d9131049d2c3280411473f1449c54082bd3d07bb1cc2625108086821bd2dd34f1)
(k 5 7 0x8f7b0a0222f7ba63f94b22c2124bb97a5aa4c281a27d303d16c562d041597672f)))))))
(br 111
(br 162
(br 178
(k 6 10 0x16ce61d133341a4f215f0138ea7928398748c730ead838d11d250d0744c5bad88c5bb0868ea714f212f)
(br 214
(k 7 10 0x3641ef9eb67512437b87d6f64238fe846f20f71ce5dd4128888e3a7310e7cc8309ac94261873c848c05c1d135f723e781113c84e613dff4e76f51dcf8b5b04a210d492f1e40683884bec7914cd71b71c8a225e9f2074a6113fb08c8b421284dbdd4088a976051d3984fc721cf09)
(k 7 10 0x19e13c28e6250444a47a62284ebea7f202a21d35b084111ac9443a6465e1382423048251dcc93b8813979180d0991815651193cc809d0de8432eea08d8eea2d09d3790b715d30f22fbd30933c2a024b62ba6712f1f)))
(br 182
(k 5 10 0x275f50fdcc82401db9278b9902621b927884b38670c9cc9e2239904e9bc85f6d31f)
(br 112
(k 8 12 0x3d43c4a331bc0adaf203225d30052557977975094056d1cc3ccf9b25c0ae79dc238b4ba7886d05577903d44a6d1f2ff03ee0ae99c4d903c7dd9cca4b91697712d553a646f201c26563f321347dc8b0565c078ae9892e2460fb9d40f5039a64a064141905f716a69e2daa200f1f72fb1143de2c0aa2c974c0f71237902549511f094472b3684a6d7503ee5f607a878940f12a480adaa206414260744919c72523572f)
(br 92
(k 7 13 0xf717d814f3cbccbfc2f32fb9b19c15085de5477179cd8131097f9d40ee421a8a6f0f7575f04a1a6714dc4298bec3c154d0941f8e116320a0946454195306b0ca829879f80ce992e38190506b0ab9791638bb806cb9780dd338849fd86995d2aee5334c54640ebb94c4c2f085c42f570245f2a1b9e1aca60d09ca81ba6ea0278ff90874342b2e03fea527908643a1a157ff6779)
(k 6 10 0x842d8381464991304c0f9210d0f21f1301f21a42ea2d80d511f145e4cf5f1fb004aa61d10a7e7ab8213f0c842250d955b2f)))))
(br 147
(br 96
(k 6 10 0x32dd81f0b50c4c0fd9965e3e16a192ac8ca0743ff5a99090bd1f2f2b50d641797cfe4c70917ef584430bd5d241c4310cbc024bd0eb4338f99682f954b69)
(k 7 13 0x98234d252b05e46074f50c123089c711cd5d25441c0ad434969005517a5451352ca6a329a44a03e41dcbea50c9624ac612b50c464c9449c092642731ddcbd0c09f8c17bbe3aba8a4838c8125cc491d132b550399584b48320cf4952e63d1cc7a6aca2648c13cca1830919784f32138b2272f43a132839d69877202b96f243992b0907bb))
(br 201
(k 7 12 0x2a47570266c4f215a6de5308f0a0d21fc83afe7b674c550c08432de6a25c5e6de4c827244bb78ce2a2b97997839184a8882822bd044925e0e1a895230c91c2482f9fa624c28a72a5e0e2aee1bc45ba0ca49c999184da43249783938050b888b623cc826122d8c212492f074b)
(br 84
(k 7 10 0x5489368287ec36829a64a5a07cd0c1112a89381d13129b52c3c9192c698f99e49c0cbb84a196f0949511152552e5c4a8142aee3d8947b12e9969d20f8883f0a574bbd055a9016ec8c5dbca14693691d772a9612560a847152d35)
(br 75
(br 219
(k 7 12 0x153f2384907298550cbd0a819050a83f0650c141915adcf01249071f57701552086f661bb36839182390f481f2ab0389a580fbe781f74f71e5ff62d0c04bc80e3e23aecbb5b438507c2485634491943d32d06a92a8d58326503c5447492b064ca251ec322a490727)
(k 7 10 0x320c8cd191512a9ea79e10c920e3ea094541909a98120547c1333a19783918223f08c12075589a58095e546ac11978320aa9cc8112f432b1442b32cc85e8649072711bce21826142ee6412f216c7cc0f7790844a071f743672d))
(k 7 11 0x433b828320643c547b1284d4c8c118244d2c1904cf40f238a88e1349272b092ae049250c4bb7867bb2686454129255cbcc8c5eca8192b90c173c129184a8621a48fabb86d0924826b6960ac862a10c077571d45b49457492707)))))))
(br 116
(br 178
(k 8 14 0x1278d0564480b681c0f4ac0e01233a47a065e201ad8c8012105b2fa316cf27697808cbb80e00db80e7a170067bd20741c424e0380eca09c140465bc0cc4b742301c5e4e09c1c0e840281b2807190325e461f818a211882da0f2f2701531a48e00908192b0231f7289380878c32196ddc790057c1703c64bc8c4308c865e4e05c4f6e32c7a4e58b38643cc6713c28a607ebd8ee327e060e2a06a7a01214b)
(br 162
(k 8 12 0x220601e031a0188aa81a04838222101b701c411111c0e11264fe40cbd00e4675970420211412f194210105417b70879444fd47f40346a0199930d40e462384202ea0881c3ab2a3818c7450da2101750843425e40b888347c008241c350391c4711e903d2b03a381415113f11c0789581eb64cc980c0ea28ca0e6d0911170241d00fda0dab985435986d474f41c6531c246b01210d95)
(br 130
(k 6 9 0x692395804540d21e2ea992b01ea116d01270ac421a05b7a04f3611cadb8abd8152b00888562d8081d01074f6d43d02a611591ca9f8b609850d07)
(br 170
(k 7 11 0x1270067aa306b452313808c8012712ece36c282284a3ca818276703ee4f0a0027b2f232f47b970395076f1a48e3d882e909e14039502e470367114504e5e010f0f28f4a85ece460b8330a0b86654790450d9c0cd307de149c1c543dde832072a9ed9c5180e123203bd8090155852d)
(br 194
(br 214
(k 6 8 0x2057321a0e460ce0e1a05445d40c5b07b150701a4202460545c508386819780a070683ca3c348406bc83919864f908e077967014f647750309)
(k 8 12 0x73749d2223d847b40081c8c03a7818024f6e13806015b9f9e8a8023d8030121099272d40cb5233d077900d1e43090d1ffc23aa9ec24b4078081c018f218da070450c0c1581c5410918db1e024e3681c6d039690c241a81c54074f41c34368220e9e0fd6a1a7a061e80f5530101e5601038a938070903e2cb5e59c1f9094c4708e43ae0080ef67e2a21b5c07349f8688f98b2d9b))
(k 7 11 0x3d8b88a17d35ae428e0c8011933b58068e01a18380208a862e228cd1c0c190b83a98d2228062e0e1f99c848f05b85432f726c3f95230425e206002421fb697896ddc6414255ac0343071a402015a7a4433d03f6016b00f1c860e320046407ed00f8ed61a7b4fc3487880e0686421a035a46900586a9194508e067b06415b4768693c67d5072d))))))
(br 196
(br 178
(k 7 11 0xc8065ca60065c34418a61e560a9a80f4342b060a87978382575021972ff20c3dc2c45084557c0a878321507442130d832f01230a20fc508b3ff1faa5f14288081d01890bc2f018b53a50642a02c04561b064e20c27973d0fd42bd44bc65c643d87a4b061d09ef4aeb04e7a629c4965c643427ba2e954c03894048b588af8317c3f7ac1f890cbc4bf2e32298f4077b471503)
(br 170
(br 182
(k 7 9 0x551908e3a8d2bc0f1519b91b44aea09ee1e20798f9a182c0c8f27893dc2d8c824fd68c16c7f2098d1b40e0f198f02406f233c540fd34c47b9af33c47b9158d33c079abcfc6e47411c1e255baf03f11dcfcd6b0b01)
(br 167
(k 6 11 0x154128880f113f101c4ac2024600fcb7d928088808b8e4a22027e2038024ac203a18ea3aca817114325c097665c442d1c0c01a38078895aa80f2f0180f2f07b82597030b0127)
(k 7 12 0x20091a2846031904aaa5180db48f12e1ee16024e2d8972b25c1cbcea4aa5c04a300b4c0f0380a6b019575804dc4d65e032e462382c25430120480e4a5e87d6026e2023aa38da470ac0e4a8608eca2381c26021581c71358092ec85cb8716fb1984a3d4f1c4740022545d96f503a02e32f2a0628e14a54f700c03d600f06550bc0d0c2b0940c1987b825d903010b97276f)))
(br 194
(br 82
(br 167
(k 6 10 0x7e43e341192888227e208884fc01838532f10f270104a07889f884a158793aa86a5b8080c2d878d40f035f71540f031147)
(k 7 11 0x11a3889c84040e9ac94aa16c9426073d04a7a0f50940e12b884a4e03b58e85799ad9080868aa5b04eb7a97bb88fccf01eabfeafb9270116c3b010184803ddbd48e0496dac04bdc0029e3b2e2470300791978b5d90303c3dc049e2d4c23ad8aa5b07fc4f71d2980aff804c427fe03735e2d8340bf6b64a9ee16c94ffc0c0f700f646b5b018b2d))
(br 182
(k 4 7 0x6a7501a395421264069ea90116c255509)
(br 112
(k 6 8 0x129541d09894831990808d7078a352020083d4f54c030941e210100554541e83807aa8a958254f1e86d3d12a18184d1f71541e460ac7dc035103c8de46d8f012f)
(k 7 11 0x700f1e02068d40e1288a425307426250c23fe71210d01791520a879580f3d07022aa0f18e4215094421a5395026a60d7903a0e07454a61f1e025e17d80a9ead87a4612822254f0344a0eb0f7b55b073d43002250d0c2024711d0d4c12aa8048e2b2a5e07e717ff010e2032a2383d4f40e84c4a021a0971c0092aa85117d9afb28a7547157903))))
(k 6 11 0x9435210d41c5543154fc400474321ad6038358e8d6a5210d0ed4c21184940e2a024603554025a06b0123a9802476f0048e2abe7915402198551ca25f614447152fb2f03))))
(br 96
(br 162
(br 151
(k 7 11 0x8e3592811bd3f50023d690884c8f1e04c4a5a3e0340b772f705f160362c0dcf0b47a0b880ded5e80d748af5ac469098d6e947017d24a5b0a00eb5b683c5c440d6907422e947005818b888d608a7808d61d0d2502276208236e8b1d1395)
(k 8 13 0x12871d71ae14841fca8ec128bb581d0702c947c442102e062274a3c3a4222e0674887142c211f0423e74c1c281d13088865794017e85a28183c5c44171994210998089dba386b0f83fca41d300342e0f3c0d8b4171004710301ac210a3e29ac4711c4c309ac1c360c21003960a8386906263f0a087a47e066e202730ac023a2bcdf65b91c84060c4c074041d591306b5fd0125066a13b5ae0c6b1d070d953d))
(br 130
(br 182
(k 7 10 0x578085824bdc490484a015785f2b3c24b0c0c0927eb5fa0603868191bc6bc4c042e2cb30942e12ac81c344905d540792924a40c2c81e3c22ca63449190b01d30935a0905a3c0359807b402c0d1c074042c9554010380c0724845af010b1985)
(br 147
(k 7 10 0xbd1a6925217c5cc3a7a260e8a444e5912167a4ab2398742f8b2c0c6f91aed59637cb2ca10fdda9fe8afb50643a6b853f70b25010cb4f0042ca450819840b01190028aa1718cc2ca8466170a0042c15cb30da8e6153f3d07)
(k 7 12 0x9284305958b50b01130f432308274211b71de8c2844c2c041c08f19d4088047515d2008024a2e044023a211301c126844c04640cad026020821dabd3f4522602b2160383c8c3f08a6ba4ac8cc4c1102c045c610b804640d4c2c816024a6e802321e004641c114bd1f2a23ceb2aee2cd680228404442c10eb8174511034715)))
(br 178
(k 7 10 0x2f8bc430d08b1f70f04202be464183c8602e132901c643cbc0848c04190d5f770341f8082a8e660a82389a98096e1fa88f9e020e1fda143dcf0e25e7161b060010519711f82a8e1e160744c3f211e8ee0844cd70d8b291dc1286c2a94711dcfc04775287e9f20e1ddc47e12b0878c84a0c8a4041f8657d42c8cc4d3b5e32494bd4cd7154703)
(br 170
(k 6 8 0x851916e038cc28aa3d01c6655bce915504550cc287a0442c0b8881a3801550780e01031995151544308eaa190b852d)
(k 8 12 0x6780231d847a01078f01ad2518341eb40278e0853e57e6c138f012306485552d01c1a01e3c8c2acd9680baa8a83424bb8135507a3c8c06e20141aaa03555dc04ad2aa1b5a0781eaa4602e87b2072a5e33c2d06c5b58060d431dd72cf3f274cf458a8b51c06844fc01a1807a9e79f9e82234b58115916a1ad286aa6b844aa3a55474aa888aa3ca83d15002d61a0921e525ba6022aa1e9fa985569033013d070d710b41)))))
(br 206
(br 162
(br 214
(k 6 9 0x1f80e0b17c187e1f8fb8c21f1fc184a1f88887b4040e9281d035583a022600c4c0181256261705c7c7445543ab640492154ac242c8cc4c21004771c1139825d91d170347)
(k 7 11 0x21084bfc042f01821cd04e168203061ea34251155106160f90420326090cc73c71d2111fd0f93a110b1704c6a9684f1c840420225d90b8303470ea0383021cd8304443da02008420600c84d4211f09901932480e0d1c53749d25a09cf425e9835585))
(br 130
(br 182
(k 7 11 0x292129240f749924042c0929a3208a494d2555093c61fe494929a8f5a0948e3faea134564a0111c013251dfe524179b4d0a4a3642e8a094275e660237887b47d3278a48fe858180e0100203558509)
(br 147
(k 6 9 0x2607128031583a880bd249c17a4ac89895542509a066107190a24e0a4740c22b9814ebac8cc744c199385119032501)
(k 7 12 0x472b558041b4648c1c239ec21114d0e23a8ae9000e391494745c05c2db41110852111d4d00802d710a38980e1144c0401111903085061280ea201c843ada52128455418544114d0719044321d1d42f0b1301270170319032c445c0db41a4bcac4d540c81a3819230131d470c81a7e8061582e06aa0a22e330347ad09c192f703206279b2953)))
(k 7 13 0x8e0e0381995012300210802476f3042029f25f2a9b03154559b2d0270b9b4a83a110952f13010e2164a97aabb823046031e5e13bc8472a9788e0e0f41edc0622c0f7cf27010b00c024bcc068e23804fc47009385cd83f010bd54178580d1e554c8303d8320dc403957901ee4e950d43d83d30e61d071280642e216020120b139582fbb88e808981d0325550d41)))
(br 216
(br 66
(br 102
(k 7 10 0x261755bd9505f666b5ce9edd91feb08e2a10f687a02f64ed27853b44711c26aa3ae32e0263aaa47954b1d20789a4a22aa0049d2c12aa86892098021bb200886924ee203d540b83d540247d9954104c4e09884273d0110626109380e250875c29404841f8a0b9da869480109455d29a170a62e0100587ae264e93a380e270e3071c406dd4b6a1c54c716f0f1957)
(br 111
(k 7 10 0xb12a3ee963640d412b858830f86a5a4809aa83c5507ca80d07098261f1e8201355418f034421371084260987caa58138316a26388c87ab91851eb03efd6075541f70f974b046aa0f0847608c4cdaaa0f71410469fe2dc325e61347df0c6fa50f094926d1f5727)
(k 7 10 0x3e1c504098348c0f2757291244e8e01e472aeb09c9229415b7230f57190703c4068f83e12038aa1a875a02a1e60d412b85809835550409aa8f80f19572301aaa9602a1d554b0344971411547c1f57272b)))
(br 86
(k 8 11 0xc4700c666c106f24e02006e6521a7484f1032706cd8290d714101c0c8389f24270102a2e10a5e3d6320645e3d641270301c01928080700cd8c868f802068070c4301d1c1b5a00834c30583086e18fa9560fad19770340d3507c1c028c84a1a02461460d56d2a0eac796c81a051097f8093842139e8212701c4a1a520b89d1c768a94cde3acef3607a9bc9771b752da86f710f190357)
(br 56
(br 102
(k 7 10 0xd10d3c7a71036542557c04aa05c5a7ea95474b1344d470648e8606f97710105c9a71b5ebd1d7d5c1251f8c07969045ee9a0878c47d705536640baa82f55aa2b696a113ae651d0c7c04556542acda14b42a822088b83a268f2e2d4b17ada0c809bc4078c91d7d42480b06da0986404150560d1ebd5c168f5b408b68e21eaa0744c2d0f0881e13af0103c151147410b)
(k 7 10 0xb89384eae248190d4310cbdc06a6a3d262aa19689c7c0a9a81c350645a92104ac9f24550d1c4ae168f8bfc16a0e185797fab9045a920bfcb40980a3f615d7c1ab80f38cc8db86824e021611d240da565fe1602c3e566599265240884c2c5f0272e2d0b2ff93014b))
(br 111
(k 7 11 0x5a0b6652c03eeca961f992712c3e06168169987ba480f0991d5c8236834269603d05a6852d9300b43d070c1ef5e4e1604f323884e1ee168201a4f95f2ff01ab8de0f09c220f0b018217199026e2572ff4b23)
(k 7 11 0x681a16059692e4c0d490220f89325b48c43118469a2b50c05e4ab48db40593a38384b9911c2c862307c110b27518aa1a5609b5a15434b44e3f56169c52a038878c918faab80789eb446aa2685b328e961c68e03cb47f9248b47ed36b40981ed40a8b8886f168c87918f85a19026088b83c7ed5416e192407b925049db4b51243c4111470b03)))))
(k 8 12 0x1a068542a8654c2a9e40c56140063200c87b42701f48ac28ff5811770ab72cf155dd4c212a92e212903ff9e7a1a821e94a321041ecadcc3ff4a5207fe946434c51ebac198501a2767948f4334aa609c068e1915570f4020011adba38f423f4aa8a81f8c19e84aaa1a1cc425515e5ee7a1ae28204203da25c2080e793897a568869e84e3165c0c57b7e8897ed278801b771770976f29805977771a519576f5)))))))
(br 169
(br 161
(br 186
(br 202
(br 111
(k 7 11 0xfc81908e53bc28ec3d3fd0d01f375030bf4d263a2cc83ee7917d84829320179544d307fc0b721fa0680e52421503c7a4c8241f95105970d51f3750481e22c988a0a03c7cc9e6401995d57c030280aea3c93a8bbd79720fc81e7725a358be27a8a2792f87981abcbb380297d849720293de2c4f7a500aa3ca078a91f905777939475775f23)
(br 100
(k 6 9 0x6505c4388e6e2a6a061133209370240ad4b572479753501e6ad51b81828d203b0e2e0621ebcd403ff1da4090557ea4094c90e32a7eaf8b8d24505370d)
(br 133
(k 5 7 0xc9070772481a6ea8435089a120e2e37b54032905)
(k 8 12 0x27038aadd09a861d35030126a3c8a209a9c90126aea35852ae060a428024bedde14f63d5f700c15e5de50c0dea5ac2414341d835cc3b95f2e0ad66a8d4353482815af1b8eebe314dda43616646eb282e251bb749c35037850dcca091f9a96ae48653516cddd4141703fc52134df5415ba3790a2a078dc14d40c87028d442c38b90f521356cced21e81417ee47feee10eb532090c2a95f75f2f385370d0fd))))
(br 178
(br 147
(k 7 9 0x67970ff8b9e0f4ff58a34cf5fc0dd7cf14377f04e2321d4db8af584918b2e02060bd24024f4a0dcff58a1a40ea22697a48872d9a69afe2a2b4052f24c2e0ff48ea57cdc7f1278c1e9c451397c3e9ad140c01af9b8455f232dd0a3f9ac43aff9fea68b603052f0177)
(k 6 11 0x289189c2949f907ab3a8cb81e2808cbcde9c17dbb54578d65ea25202ee0a6aa58009381e69707a1e7d606ce314ee6a69826e4a48d33587770f37f0275f3eb00ba61ff0bf52358577b715))
(br 190
(k 7 9 0x24142a0855f43370d0d3678497991801512717cc6fb91bc0d3787e8010d37908179afc28af582124bf8573c0c271185f6120fc9240c0240415bec090a852fe6f04e1a81bfe8de479b7217c87098529d9aaf6b0d77)
(br 208
(k 8 12 0x492709c541524c5e03774b168a70a804cb56056a41a4e1a8041b26258b700969dc146996952ee1a12034de15eb3b818015dc252c931aa15a91a83424b451270a28b04854d41a28457340d3c5e4150a73f305773746a0d6dc142655bab0e0adb8396837c3ea86e0add271dc24ea968492f36f003a1c3cc878fb4d1adb82e35cd15030dc9224bac0c49270540b9a6d2b74e31da524b4152bc5e1256d38692f49770d43)
(br 196
(k 6 9 0xeb03a15cf4b8de15eb030c56b0054f1151f9cf4b8034f42a5e86378547fac9c57e7a2c01e62a9e39e8b1f907ee48beb2d)
(k 8 13 0x2e52ee500ad63fd7285e6034aa062193cbbfc582dd0c147e40d03d41abf2056b7705492512f84e0142a0d37014d602465e24c7f3bb3c252c5a2ac0501512701c6a2f3a80e370d0f40a02461d41a25dcc4bd48fcbac05fc973bdbbffbc815125fc9c960a812962893f5851270852f940039a49db8a8fc9addc5a3e0540a6e1699a7f278703f2fe02b587983fd730ef26056b0d0540a124bcc8c02b587e5dc3ae5c2af60527b743d3))))))
(br 146
(br 117
(k 7 12 0xd01a014f1b1520ad62586eeca907c1f0b2680843bb050f327424979802614f0d09eac54cb8c17d97ec2404173089bab2d80af86b581702d690c23c141a5a0c23ee8f0d1b5bbb850a41a9d01a020682b582e31d6c147d01bb10e2e011f7f0232489b085c249d892232913d9a2906cd676420230806741ae6467358aee5712f230524fc70029d8f615b050f)
(br 147
(br 111
(k 7 10 0xcad61e68a03cdac7fafa0172e05879b586b0f33fd8701bbb4f00a0b9718e0a1e6d6421ac6d36e613463c48d68b2635beb4863b587e4c11426a66c0a6e2688c1f0b0a36a1ae4d149305b4e3c3bf85b1b2ac9210e5f61205a49320b315164dae2449a28934f248b616fa50914170eaa2d8125a1bbb85)
(k 7 11 0x1569387170a30e0f955144900a8ad60d9fd363e26c8c5f93bb37a9026ea9851402bf8432f014c2a94585896b07d43e3e98fa49d4935145f1063bfc49fea2a1c9b4290a3fcde9beadaa8611843c58f264d88a871b5bbb69))
(br 127
(k 7 11 0xb3450a5a62471915322f5b0714f04f4577572f230f0360b6d0dcc50798dc1b1f96dc7096d60a5fc8c3b86d0a14bfb5c9c484a146a4a908c1b4fb25e3a7b6aa8ce0de1a641606f0d442586c7dc1b5105ad84ee2ab8776f1dca58ad608a6e1bc4e281fe1b97e916dd3c8c3c57024eb361a5b45b452d1acae47b398e07c7cd9192c22ad8230f991bbb01)
(k 6 8 0xb35fa97b3710e4f4708c1e3b21011506c6e036764209e7e1e0d82cec4c0928f0a161430b9a4f4555014b))))
(br 162
(br 206
(br 202
(k 7 12 0x1a050381a0e8281892230ca370fd09264be11c7c99a81307b79663b01e7929e02e28439a6f13c771c2aa7bf809321a87c84d991957eac014c82d242f808020b1f17c166b260848a02005fc7fc352a9e800b787e956141d0503d900a0d030340b8a068f81d053b5b)
(k 7 9 0x19a335a5cc0f41f6fb690d48736cc2a81a555f9a106b660f869e8aa052503da13148734551b885fc053c1702834378287812491bc6f8b669fa842490b353340b4903cc9e27bf86fba1cd015585))
(br 116
(k 6 9 0x12eee24ceb2e0056c462b5340a127eb220d5222a04f012f91055702a6a03cec040155001eb3d2cc1700f58c2010bcbc9868990c91f5930935038af03ece641d075acc7b30901051b)
(br 96
(k 7 11 0x3589b085c37b141e639341ed606c7e8a3e7586cec4c04170850b036854f452500b85cd47015503b91d300e140f2a8edc42500c1dc7016b0976f031b05042c38a8b8056b0709a05452f836764286d55a4eb0d8776a8363ad6be1ae14371b031f50eaa1f010d)
(k 7 11 0x4381e460ca3eb2e2d9335005992703c8c0d933703799270b64c57230100d1ad6c281805069b86543869891b86c980b0d493502c9205c98162f87c17265fe24cc808362a86dfc1505c021a00aac281ec80a3b0f80a1e024141a6e2a82e1a151541a02954170d85972b818e207dc9cd90309cd903eb850970d6b57012f))))
(br 178
(br 116
(k 7 11 0x6e81ea020c26b3a0e3281c1fb29a8061848cbc04328047cc308097ad8280791414046a6ebe807008d48c309a9227e6e80442cb9dd9e6afe06be01e6c507eb386c0fd0153e465c1340f3a17f030021fac591cf1bb8e01775b15)
(br 196
(k 8 11 0x2dd280a0d0a9185b970357c3e17c0d0f15ba51b00b2e5f16c2a2756c1c3c0b3a82abe6b2203e4012fa505e0e178087801511f2709ee04f1f35b4f71ba5244ff9e13e44fe13dac3f127d281a1fa37d600a02da06816845fa0021f21a3a6e93a0e1fc04351413a7e6bc360d13b8a02a7c880d170283d40167e7149d07a87980bfa8cb811e4c1fee39fc047eb9e1a8377f07e388e0f9301e6fe032f8a0dc146a0d0fd1503)
(br 216
(k 7 11 0xa59d1ba060e61f8a1aea83c881d279225e23bb89a86b0053dc4b60bddca43c3581d1b6287ce835a8bb9485088ca2e2290f4f030506a014f16c1d01a53141ddfcd7e40ad61380cb74b2e03d5943e031a922a50eebf2056b010f30d614340fd4d81e359115)
(br 96
(k 7 14 0x9a0d86815ac9d0a8912f0582878770d1f00f98281548af80507ce83a023e78a0dd5e0a0d0fd1b970d66f11b4285f23d64d897c515ed60053c3f115c53ff91cf034910d87e9229bc505e0ad600ad72e1b6f57701a5f971d46c1935e9e0a0d3ffa503)
(k 7 11 0x2a3f35037f85007d4164f0cd437887e8fead60603f5fc056beb1b19e0207079a63ad783ebd6016bf3cd4af0050fd4f850254f0fc4557cfac0ff4d7147e21287e029f9e07222ccfe021fe741c0a004bc03450da5006fe06d28d651bf82a01d19fa802ce8fe6b0103977701e8ee280ad65787e8185f77f0f9ac050687ebb8c507983b55660da51b6f5)))))
(br 202
(br 116
(k 8 13 0x6e81c61a8a6404350081f93f9ba1ba1cd4030a061a805dc5469127430e0a9b83ac2b090e2eca09a6e3ab287883d3703010d034279dd86744d03c034d2101075f07b438b8aa6a06008389326b4817e4cbd454aa6a21c6e2a55a932ccb37498b845cb268428722c98ca1cf1cde140434038053d66114449a90c9dc8daaa3481c6d0fdd8e8a02b60a1200554350b71e3689e0f345090105b1)
(br 96
(br 130
(k 6 8 0x2c1703fe1602065a1b8160f758165a022a08a26020e0382797a8798b522be90f8ecb7f010d)
(k 8 11 0x3c163c0141f3a012f75c80507ce8065c0c4b96627d7d2828010706814ec0082845690d55090556386b487e09e380a0f523aa8080a11c7426021e0141c1e3250e4a4990f6aca01cbf6845cd90bc47cc64b1ebc13451ff284d945931b54217a8fd8e8a1ee02061605fa4a2e1144c04691b83c3b9303c6e1fa1b808a8651961c5c32d3ec170e02002aa8ad21a035347b059341e2e1d80626c20d22fd22a6b5845130f01075f))
(br 86
(br 74
(k 7 10 0xcb266aab08c04695586793010d03d3a118083893610650fd87128b86a1e03c474d9903e741c17897c5869f232c7cdd442966069bebdbd65c238390adfcbb2358bd48a12b78ebd905e25fa7f12fb47670103)
(k 7 13 0x6a0da0f0501c30346a0b91c3f40f0391e7402809145ea3fe00764015bc50bb23e63240bb207e18fa8014fb0053e45a8016f142e4ec9fcf299e5c07f3cbb2032606038228082c481aaa069263483ac480b697a829a8079d005c72fb0111d3f40517a9147fc1723c9818481a073480d0ff8187e80d1ff0101e060d931f))
(br 196
(br 56
(k 6 9 0x7501930b10c0b931f1d61a075f25c378f5a6400c9ba8f83ff2d728278ffa7b96a0fb96f11720381e602de29f2e1613f940a87f5815b3359725f34f975f03)
(k 7 10 0x224865f1730e1608d7e642f9bba81f206814dc0e123a80e05090ea930f11f2fd580b83cbf40fc707cc0f5f4d1d05feb0fd498a81806478473224cd49301751f24c012301f29a24d849a8e08b6a9a0f498081af81a050180e11c25015f032fb01c47828091847350d43e030857c1f450193094ff))
(br 206
(k 7 11 0x8e640dc064c4603cca254d0454d4f93a8081af80a1260f969053505f69a06309b4ad01a68380e17db0c1447829199679084925f65f0301090008ff8021f320632aad260709a03e846e028a008030a0f1d134024206be3289c0280c98b94c80a480201e840f33f9c4051407aacd94023a3746487c82b2a8463e28261db901213746a2383d341ff0149030bd9)
(k 6 8 0x43054509ebf83c0c0030b56930d06a7a278fa2b0a0a8781af8034300292005243a062481c690ac382a49035f50b2d))))))
(br 170
(br 196
(k 7 11 0x270b97027a3d5027cb9380aabf84f4f700fac13c0485430581cbb781fa0125bd50702a78aa6ad79aa55cdeb0dfd6355aebc02b5e28629298a02de2ae6c280580938c59d10c010bd5070b6432f0b602160a9f2f222aabd465a04f97c5015ba010fd0309e6e0701c074f05bb11c8623859a88e4391cd413d7351cb703cd6f9e9e1f9015515)
(k 5 7 0xcf9112e1591d302a3f1379680e140872e9e2a018aa01272a4aa2a0196c12430585bb))
(br 130
(br 190
(k 7 10 0x29378540ad480434011449c1461d846e13e1c0434bfc33ebcb42a7e1d8a40bb305c6a0580b786a01150f0a90086bb9ba138086e438086e786f1eb6709c351541eb4206048684e3788580c079407a9547e4d6669bc1a15eb8b7f)
(k 7 10 0x4efe5b19a1b7601ed624805fe2cb427b78dd270dd26490d0b44e02ffca0fc9e6f0021e627bf86f2b880dc348c27869bc0c7f3793f28ab0d1261a152303d7f0d3781ed503d3c3503e84f4540c37855ec03ce85fc43d498434de7a4fd617b8af02f95bc6e516009b921af0f60b1f9154f103c0d10d780f1938b03d52d515eb2d67))
(br 190
(k 6 10 0x1cfc2457cd4aa036703097a9a828343518402be0e0bee14477f1f81a880d1f9d81aaab605c6a0600838020b88a02d634a186806012a83f015b05bb)
(k 7 11 0x2c7c8ad85bca05500bc90c3421d782c8dd8350702a2c55e50430d5f5b0172fb0ea02f2a206038ad0de3f1c557921868865509f71e435b05bb8523c4286a18610724c040a9b81c0d0280c7918b4072a8d40702c78078f06a1a07435f02e01070051e2a805e455430d0b6860b7722054a25f601c8ec2289a893c713a0d450a93dfc05e422878926be2f430367)))))))))
(br 151
(br 102
(br 153
(k 7 10 0x5093878a1272506ca214cbd45e822e761fc360da08b81b1708e0517dc5c6eed3c0de23e7a6364112f22534567b10b513c382833ec976ea5aa6be9a8450119c4f10d9d15641390f4c59218d81ece9a4a09305b3a2aca38278053494c9508785e207e48254f01452d44d2510c434d10e8734cb0bc9c2f43c9871715)
(br 125
(k 7 10 0xee689b6639d3c139361734561c2cc29cc04efe1b4f67b106c2c8dad98c4f672dd501d5f14b184e36e2dba81f8d896e9e2ace01e9e9615171440f1c61e168e35a8514508df23fea25e4e39c7f4f598a44722dba7e81f5b1ff2d01)
(k 7 11 0x4d1385c06c3f4bd40b0f93504e0a0bc2c5c05b4248277919c2c05041eb3d889a170ce1651271b0022e961422e020b8fa9a6a2a1e1b50e2e13a8a05939980b455949074e602e450f4dbfce8b4043e9153c0be6c38757d351547)))
(br 147
(k 8 13 0x1562ea90960b010025b7f1b08a871b0b63692114be205c38d808e80483e46e1cec008db9819dff5417261163c16921f49326a2bfd5817a804fabee1f53f4dfce6b602df486218d85e8f0586d2e1e9c339f8be24d184240b3e97c56e14269a89a059997c429c178f268a14f0b42fa0212c161b855b7f16e826318e143fd5bcd80236e66fa3ca731a1a6c05bfb7d9c8f0584bc729cc75a0b7d13c28856ff1fe90ae77f1b871569)
(br 111
(br 112
(k 7 12 0x11c6d1e964c850cca291815970d90545e44c81eaa27a3e1b41b47f65dd4eb01e3fb2e46ce0781e87153881e03edc3f22ace820fb84a0f054148c0791bcb180a91e9a152c6d1f2f05f160df28ea1b436cbd89047f43dc08c9f72f62412f670b)
(br 127
(k 6 8 0x29f4c2d928170e6d1b03ad22d92a69221351e5e460b29c4782b8e8a120756c0ecbef83e42c6d9c04928456d12b587f6d12b1c23791b2d)
(br 107
(k 7 10 0x7d16c6c948eea01ea8a16d1c542c4d16c2c6c058d823ad8583605cbbad8c8b38da0e6b616258ce17268e7e17eacb6231b64c50a388c6d1151d6c2c5c24de6646d0e6455b29e4d1e3c42ecb9447a70c94fd2f89151d6c4987b83faea5b670b2d)
(k 8 12 0x111dd162f747a70fa3f0b51e9e14a737c8eb63606e1c123e87c2d366851e4c229f5a41e0f9284397ea790b428eb6ce09eb62e2d8d82e1fc5ec411d6c5c54092d83e4153fa396c280a87f5b9f88d61e64b0a5a17b954e1c47f4161b0fada787fa13582a3fd8889626bcd2dc7f114f17454b01e2e05e9a0ea28b4948b01f1fa60e8bd48a362e961427d170f08ace278453f40b2d251523))))
(k 7 11 0x14e5b29d1e53ac46c5c21c15d321d928a222e4390e21ada28866d75255902a2c514445c432892938452d94ace2d1b0438715630b4360df2836c69606d9c1146e3c8721da48708a2a1add882b741d1a47a490ce21a4eee444564690882819e4e442ca1a4dd5a41f526eab28e119343c0b144c21e47871535))))
(br 146
(br 117
(br 153
(k 6 8 0x338aac8230f0505436358ed2c0b11b38493b13012ec3b6b3889aa300e3865090291d8085ad8f81b8703e3b1bb74317)
(br 155
(k 7 12 0x11d3c2611eb4010b8517fc1ba3a799226fe61c4340d1b0eeae710046dfc23bf8e21a1b8519c2390eb40d0b8510aeead0042c36fe6674a01866e3c3c56c86ee04d8f0f10d218d89b0d23bb016050d05c4d017f3b0c2b6028cec24624e48492dbb88e8c17010f)
(br 159
(k 7 10 0x1f565ec0a6e4d11e0b2d1666433b19fd4e1c177325b0a11b3d18c60f8b9760a020e9cc591ae5cfe5dc28360d90e158e6407e846361150549e7f59087763e90d8c7d26bfb4f38853fd287c3987984534b987614171f5a5fdac0dad824572363010d)
(k 7 12 0x9a01028134fa02fe760d82c1b0f33f824afba7a8b69e5f19c2b590a12e933236c61a309525b9996992a9372682361192a90f2d01e9e9a023390a5a05cfc49a0f34384317b71b01f90799f8e4a8c218b8b6df9c116dd642ea6f61e98cbb8505b61bb0465b571fe708c363b09ac66630dd8125b14413360b1f010d15))))
(br 111
(br 147
(k 7 13 0x17e4c5c0aa29fe82a075ad2e1c6b549240fbe83e8a9e0fb1e1dfc4926c8dcc1278e9e87bb0d6e609a36d61f5ae2576ffaa0854949c78cc1fd155e36bed61273236c624de4377696d25d81c5ae4c04a7b0c4828439186d8c229186eec545b2258e1216d26d71e0b1dc058b27b8827ccc9aac6c5596dac5b63854b21126426912636be630ab5f1b3b1ac9e853313)
(br 127
(k 7 12 0x291107f456d12ea86d19c970e42778e168768f4b0581bd51d87f6936844cd2103390a7a2ceb5c981bb5ce91c486706f0e84165114413a10553a8b3213c8415110167f3ab6228279f8a888c2a109e1fae51859d14308e2f25e06de664de748c3c22908c21b63c6dd44c8db389b0926dd45b4c8d92c27ce844a92790919f91e01275678f6d2dbb)
(k 7 13 0x46c61f0d60f0b12ce81e592582842c7c1e2a4b4724c3b65022ad824dd76ca07f425b0f0b151760f3f103d3c02f4d04ed2c5c4403e754c288247e4439d83c2c0f268bf20f6283f22d07e59d8d144daf8a1c50f3723238a806c3d3c5404a469fa6769642124670d909d89319c2cde76b2036460b3b4b13)))
(br 105
(br 147
(k 8 11 0x9aad32d64cc08c86eea42e05021c39271d8c04e590f264dbb065bfa7a7e82fa7e87ec38b8930eeae46be0487a1cf1c3fc8c7c32c8f9b7323bba915054398faec7389450669fa08796937f89036e62ec3c5fd35a47f16c89438507d2287ea7ec98b821b4c482ea85cc7a0811a4e647f4234986663127537612f21a526d71fa61cdacc70a0ed6c24e26e44bada4d8c93bb99197562685c26b60988417af13c2ea945935f1b4b)
(k 7 14 0x46a61f8f64703f960ff729ef65baa24d1e756411c7543b28b88832cbc1ff6f5242166be2dd66be475204be38dcc8461b5f2142f31b2645e75d343630991b5b11936d323c6dd6ec229f6dc7d65ec5401e2a3b598b8888406e4c5c4baa964e8291102d8dcc88a86b3aac613c44218b8b643692cea85fa13d0cd6c5459d890873a6601b0f19d5b00ff314ce8aa32f9d230f05))
(k 7 11 0x5d799ac85c1725b361bbb06d8c1cb1f0a57770877689087766335e9968661f43a1fa731adfe246f540589aec05e9a1423e24268eafa28db5865d7ccb1a5b48111084c6ca96510c4c9d47543d52502287157b0433b1113590d687330866644912ee07636be96c226142549362755acc717f89a1e64c89f63f35f10eb614153f33690dab))))
(br 116
(br 153
(br 202
(br 170
(k 6 8 0x283b4108a4721dc8a8b803f5348a9e0a7a028024b87e8865b3a802050917c5fd903b91567)
(k 7 11 0x1ba9a3504f1fbca0acb980b838153c0b8180a070102e06bea33a21ddcd201cfcce8203c0f07fc1d9c5d3cecdd0279fa68392c4e02002ce124b052102e1fa0fee5044524e8493590042ebfa2e41fa7e1fe3345c4f0eee3f89127af87e802964029f7282ce2bc7f3f15f300f26cca4edc1a85d7f40c1f41f5e7e37010023fee987776315))
(k 8 12 0x37403ca4e151f09c004fd45646c413c15fc2310c0c547ff13c7e5e63d9141021230189dfc03138ee3e1384e4d0b81a18ab180087a066e4d350541417a08fd4151f174b017985c4e2b6f62588ee431563850040a0fb7972eb5306a3c80a0ac454b1076a68210d040142f2e87622a063ac42151f05c0a1780c56c49c05c1701c047cefac02b48d502f5a7810c9a0faa054f9704fb91643f4fd40fd9715b19167))
(br 155
(br 178
(k 7 10 0x3801a903602a34f7f05e021b8beb6751b1d4024e2bc0715cf00e9fd62f8bc2f5b085d45b07979100ae789f2f8a3fd28381b38023f8186a477502a6a4889a7d0347370dc0e08c7f7d2f01273d)
(k 8 12 0xccdc1c0d3b81f839bc8823a7db8f40e6c008287e370709a3d4703671be2a3d021a783c889e140509c060e28d2f2227019984f1a9b90a01dc838ab3d88033709f1e0e1b96464a38043a8a9ab283f2685d1c0f454d46547370307a21370d1844d1b85e440f30e485b610d13627a69f818614d068083af87d32808172681a381e9ab280ff1357d1c0c3d39869b91e4d1962e2c70d340ccb0845f474d3707091b))
(br 167
(br 186
(br 208
(k 6 8 0x3003219fce79383ee01a1eb41bbd90e1a12ee006754303425e4b41f71e5d4032fb00c6e0d04e3e60ffd7dc7d61eb4993a86e0d092d1b)
(k 7 11 0x274f1cf1f903f1417325cdd09c046e9e23f2038dc28938b4040d091f1b25a039189c038fc81a1e981203139de6c008fc813721ba3f373166f9bebe72e2640d092fef9ba0501c6ef63f2ee3666abcfe1ba06cf163f8dfe5f70ffdbbb86e7508c966e93c380161cbc9c043761dfc7bcd7381e8bf0e1e69e23ff6703cf57))
(br 196
(k 7 13 0x5b3a824b42f1d49c1ff8fd43de44dd030841e806bcddc507ec89ba4e6e81cbab810a78ff720487ecb8d80f504e78009083fe1a9e1182f01439387c584f03138214fc59707e411cc9e45e09a94385307001d37f0d09c853ee50402301dc9f880609d30d89cdc04e983f1b953077bb1)
(br 181
(k 6 11 0x9c1793ef9ba3791cf027573741b9d4125e61a3f9f366fac52e3743cfe005fc35074c13cb84e5e6b18506e6e9ef14dd0fd10abe3de28df370fd0d971b)
(k 7 12 0xd7725ac43764dfcdd3d9f85e794789e3e1e8222cdd0750f1049b81c373c7e6c0f7232fa68b06e6e938789e1ff7f06e077b3f775705c1a6e8340a1b965ecdd16835fcc3cca1198f6b207ac3806a69b806a437b17f01ce60f53746e2ff87e41decfc03f22e0ef643ee878d86e0dc7d6a46586d78a90d770dc91116a434241fe5c1faee374fc9e5e6ae1f44e6e07b185))))
(k 7 10 0x3513cae278d8084263082e67a3998c1d399e8d8681ee7b1802d78496ac4138b42701af25a86c70a01a7a0284f58270d63002d7f5849463e5a047b6a7d188f6d348082d8b384b1d57d5))))
(br 186
(br 162
(k 7 15 0xee760176d2691eb4fe40a88cc806884048c0b888356cbc39ea8126a81a38035052ee62d9933c5a120260d7f970343f11412dfadffc05e42d0348439c4404547f4c2d108138091e645e2a108428e3981a2a069080bcc280d730e76799bd677010d1d0770856e2f87a5effd6021a2aae004540d1d03ffaa0d730ec05e14440d08a140455dc3b03ffaa0d73e51b)
(br 167
(br 111
(br 202
(k 6 9 0x1f836bc3a81806f25f049b9be019e4beaece068840a3c9181d8fc47fc3f15f71110abee1a6eee3c802d7dc805af852e4356e6be15e66421092d)
(br 178
(k 7 10 0x865d9ebe67978d5670439a7f33f59ce670b80d3d24bfe781800d9c7cdd603d53d40fa102e7a886e129f40c1e03d7ccfe6766f5837c70183f3cbc9c214211ff0297ef83fe1086db807aafc8173c3fe438bf237eb0d7f77)
(k 7 12 0x4e09f66e0f27232f037cf231449c5a144ea063a91807cc9180f97512716bffbc81fc44dc0c0787fd449c5a3e08cbc22c7e5d64607e5d6ffe060793bc81f9cf758a24e2d1f6704e5e19c67c7031449c19cc9d4125af30a0181cf1ebc497f03cf0240d5f779b)))
(k 6 8 0x1b8d8eb03fd6ce375903068850301c6a4206c0c335340c5c3e9269a06b20be9a3703351147))
(k 8 11 0x1300bf8060093b3a1407fcae850d8086b9857050273bab80868020083867010505f737010d1b1d0052500ad75e120047d243ac26bceb8b670090179006da2524a1c28428180a03096d042ba8190a05991f300c46f2428d21d0509011b2d02e134ec04290535562009d93bf852172674db68b83fe3b89e6c13dcbad9c04ed4c6719e9404f36ee0276de0080567a539821b91a40321e50278701773b1b11)))
(br 171
(br 155
(br 202
(k 7 12 0x2689a0624c46022791c0c231d49a26ec81af84d030b02505038084f280f07019ad7201c069e3b5cf2803d3c3f38a6b0300a13728200a123c91808068f4ace03c0f050689c040f07a0b87a9a3818b9068660f019f3006ce271cb8a07dc9fa383a884a02c5c3c011b8010b0f0504c3402c014f0fc5044ec278b8346747a5075b)
(k 7 11 0x5f282701a7c5bf8d61a0780b11770fc1f85c0c021ea61e86b88932d80423b788188e13ca04e060d0b8b9b07e46b0d0d64e0fca2c0c27b97f15e07c5a7811b91f9536702893878082d87a7928a2010b6d64aee3380087c5a09dc03fea24f1609c04251e81b3d2a98d6099ad8a82109167b4a1a33c012d88c3d0397677f57))
(k 7 11 0x94140eb5134278094a120afe360740cce01ad8b61213da62c97206009642c6d6c7cb401c6c040510313f280a9833809ce2ea6820234f19c2c4c4e1283808164d6c96c0751171b3b11))
(br 181
(br 96
(k 8 14 0x37454029bb74052680a6e033a03d419d650c473885cea0827cbb3d88e50b4b02baa489fe741aae6a8dd971ba375feb150050f36f145822e33a00868d81801b3834244ffc0f3c0dd5727cb81b3d8bacdd3d8346c54d506a5e2867b103381a98340ca7fe7e39f233aae07a81a068eea80d0719c1ab2238020e66039c4677f030dd670319c043e746e94057adbc0081c6e2b421d600fad9d146e2ab20541c15010d1f)
(br 196
(k 7 14 0x6f06842471501606c548c508a83ee719d2701034462f74882a0d00deb4b8aaf8d9a815970155727cb8d81e606f1010f37f9d03cc8e2bd6412742b62061fa00c2f80c065c362ab1c527482b103f80ce93ab80207a88803c069ea6f51019d1ba502840d5f9eb7f01151f)
(k 8 12 0x82068078ae79050aa5275709e0d0fd6289d4f0697982780ced28d8a557035041ff748346dbd4d503521150d41306cae6e073a8e4e81fd506c462b86c0e74dc2612c03d915c3647a5909aa94151f0d1bc410dce882710bdfc0c570352f1401a5ff3a0797abd282a3e4e03164e81380ce81ea38ce8181a6a820343521d34b0844f23ce89d0113c1a6a6a89e719d030fd6284603404240d51a51b1aa8e0dc1ae61d011fe5)))
(br 121
(br 196
(k 7 12 0x16c2c3c0449859a805ad89a268b89a0b59030060b011f24c0dd7cb327222864c59430b019a8a8884e07e81b114f030e8034f129680dd34440c3e1b9a8aea81e16d640f2216c35adaf80f5ba5010b0cc0f199b816330780939260d616a68207926861ad3dd2e17620bed7c3f9fd43f4d7262c41b85c9a5fa9ebe3585878d80fd91045288087a986ed52989e35c51557039d)
(k 7 12 0x3549b84d0f011a8a9082e3502e9a1424507ea6808782dd0808f8d45444271a84e0e03136821b8b163221b06b33010b037620021711410221fa6b1b0b035b9d066a58b8d442221252c3a0d87cb7540326d04048389c9304810d79f84c9e0029fb26ebe278170fd110b031b9de5))
(br 167
(br 130
(k 6 9 0xa24e0ff43f3724f0303d4221601eab6169103d4756ccd95c0cd93a93e78221380e6c288196c3c17c1e2de32327d6095d41249b64255b0b2d)
(k 8 12 0x5f9100f2e161b2081eb621286e18597aa1672c9a1341b45b1c711250fd0301ea07ae7ab89e8207ad8810af8d8179182c4e42ae07ad887e82116c5a1636548bc168206d6c463c8180603d71d6c2ec6e43c2842e119b87ce90e2f8fa1fa3ebf9b8685f0587837b97d11024090f1028be463e85909a97213cbdc0457cd3f4c698883d6e5041fa86c4415f8fa63f10fc46c46e6c42f0438e03090de236508de441a215feb3b))
(br 155
(br 202
(k 6 9 0x73301d7c0610c986a03818088381a7a84a7f370166a423fe084a57f091a827b89284f1f30d7b2510b7f030504f322f82d6c0bed447cc517905d7c17da88766bd90b030f)
(k 7 10 0x6a1a80ebf221e5fc0c790fe0f2f270a63cbfa7818c57f0a61faa522d2f8a9e29811037f6b0b410fe532314ceb1ae5dfc0ceb05b054f3f50eaf23585cbc8825c8cbc3c4b858193d894a09c0fd0305c5066178793827d7e7bac4f8b035303cd8aa304f03016064e1e60140c0327c5977f03f4147165dfc35097232f0f01d7c458fff3c8beb18a4a0797034f9157))
(k 7 10 0x79d282c6c16c2c4c13d6c2c947c6b2b86b0d1a86d031a828d87c744292e1b06dfd3c946f13cb4b97f0dd28fe379fd3c0ad635b101643f4d2ffaa07ef38d635bf8d72200c146d3ec40189f9427a99bc031447e47ad6201da40b2100e6f7f50ffa78d8e753413b11)))))))))))
(br 175
(br 161
(br 146
(br 127
(br 123
(k 6 10 0x45a9099231e425140594d20fb9148623c9e8a466e2194412e3045794782c2405b402ca122a797f8d64f99010f)
(br 111
(k 7 11 0xa2b6090d7aa0dc8a3f3523e9b4cf454f231f41f927b69d81613d2c19c3c684a236339142e6422858d6deab61421fa17bbab89133dc8880f3776b11e05b397f8ce33c3f55cbc0fde4e841b1d6e51fd6745994f230f01143cc6df6646d32ba82d0dc7ad8fa654285b1e1b4fa1e33612078990f4f03fba7d0878a81f91506d36ee4f452a4454f2123bb)
(k 6 9 0x5e8ab613cae5e461229ea64d86d2222a21e0d8ff429b6a787d11150670d879d98ce1b1145bb0233adc8d24f0f36303ee179224f2fd455b0454f991ac4c97e9153c4f572f230f37)))
(k 7 11 0x12684a122a7878083b10808d40153651526e3d9584202078ca329d67fa8a1187889a8a81a554ac2c04985550b2b0d59324c2d54051c1a5542f0f2b0455f930b68a27918781e03c3cc763616d56142c044c2699664009363d2426a284802a4f990f01d303c02364600832a2809181bb9490b354b))
(br 186
(br 102
(br 202
(br 230
(k 7 9 0xa807d551af02882b58798d551af7703f2732bc9f721e60baeddebccd50f6bd1f6399ac02b597febc3cc950143cc09e39ec6d718f21f3a105af4f5f30d44f131ec1e0089b78125f1347b1f551070a23f24c80f2f5514f0571)
(k 7 14 0x2493dc3b03f43cc49afb90d53543cd7c4f10a7bc28af0843ce145fd04c3cd3d7cc4f07e89202a78982107ec29ec0bab73ca2790ab96687e84f053fd0513f3618bec1c0f99144494d0fd01e9ea63ea0228e021709e5ea0adf60b81c6a9501d3c056e87f9250c029fe9b4012103f428828083ea82e15b680a175b00a93990fccf21f37503c45935f011377))
(br 104
(k 7 12 0xee0029a0f775701eee25e7ca8098f98a23eaee334c74f15cf9b03e6487ccfcd44e527b8a13f92f300f26bfe9425e67f2158d47f73eb41a8bc54435092fb1ba9a33c7ec860aa69788260707d097802359985)
(br 230
(k 7 9 0x4f37e896ecd0153ddc6f13c559c2b05117bb99c1404005dc01cf4f338aab81f377026020287cc45bc0f098265082a78093507a02268a96268cecd0221e074f2f5334054fcf19a4fcf431595)
(br 90
(k 7 10 0x8153ddceb670268bd68a25f63e0153c2a870a2e4be7d60ff21f32f3750d42e3eaee5794c1ec288e074f15cf9b0049e2103500a2a78840397a90c57acc317d82e1084c053e4173d81426eaee2981302a7a582e010851c010715cf95)
(k 7 11 0x1fe0aa202418513f356b0dde86bd9a19fac53cf3d19c079d08a1268380afabfa3d8515002117703e86a1e9e2bd60140435278abbab9d61687a2b9ece728af5f3eb0ad3a9798f986a015f7707d2843d3c573e6c4b06fbb92f9a7887ac25a7e784d89814044b38d420a22ee0780f2f521f583f20083d3c0f35cf15950f7)))))
(br 111
(br 127
(k 7 12 0x373204e37320da88f9813958372625b288e642711823e51b517925425d5d2ab6963a89a15c0f3e83fa27a7ca2ca95cb8fb9449c571de548cbc229a8ca17bedd9362d0454f954b00f3776b04c7e4974f1bc709)
(k 7 11 0x24d407ad8240905fa9e4a86e857e4c4c2d0cf0995024090ff1e89a5b280f97ad86c17ad8252c2d210beb616848983803c6e65e44a9e92a0ae799c3d361d5dc6d7c19d4c3c2be7a49783612e54367a0dc982f55f0842a5fe6797dcd849181e5103cbc514703c8eaa0790f23991327))
(br 201
(k 6 9 0x1405111bb74134ca8a0f36829a8055b0141eaa204664129a218220f5512489a133d814272416c87422a111ec0a12492f07)
(br 84
(k 6 8 0x5f10893994a90b9b8220abd81b270f52c4cac6a0a8132b1b85f72220d47cc51791b0fb76350905)
(br 75
(k 8 11 0x9c0e00a9e1201eeeae2589c0f0a935e259a6954283e683503c2843eb00e4eef2a6799c779501e153c540a35eeeae179a5c7e4d53b8038497996c280ffaf9cb84eee9e361197c962586599289389612f2046229ecd0b59c04a589e147c0491849992701222248253d2e54049189e6c0de649c24cc8241c51048285127024a20e0563eaa20b5e00a97b22893f2849990489c03a88fabb81f99900a8f71f9092d1bb9)
(k 5 9 0xa828758fba5c544d49272b02a0a6e1e8b64316c872e2a258490a0f4907))))))
(br 162
(br 116
(k 7 12 0x4bbc811910bc22cbcc82404fd412f222a0aae238d403af86a070f111c61888384a6801551f403af80e1e205ddc4715e784a6888ff82d8b88878328099e0691353d0088065de4ac150300c7d5b2f02efa9303ee3e60f108a2b1f7796509059500f32282a780ad2016bc4f0f39702e35032541e69a9301c021e05771b)
(br 206
(br 202
(k 5 9 0x2a8d40aaf1d83502abc3502879a2924fc435005540baa014565080a281e63b6913)
(k 7 12 0x2706022ae0c44af1ebf802009fa84180898d42f3403f427222250e6892028d4668980c1d784902fb85916855405fc00c4402ab2228557375614005b78313012490649110f402004b7061940a12d24911ed04c0a4b9243ee7a0b81e0a2dbac1f765450acb61a84b492446440244cac6a0b86d079a80554170380307979580fd4f08d2706022742d1cd95))
(k 7 11 0x2b03c0402f1db476b34d69a0e35b343c445c4886cd60202db41e2e1dc771b030028a490f9d03c0780818492b04550e6bb9fc042d551c03b085c03616d2aa83079588a3d15450c2bb83b0b6919b2a02e86160dfc4078c74f1f4500ba1854ac1b68089836005acc9b70225e4bb3c2e443c150305)))
(br 178
(br 116
(br 167
(k 7 10 0x1a6950a37f76c299c6283f43cd2b232e5b80e0090f6a6c5b806bc751fae89bb46fe144052fa303f52e2197cbcc3cc1f89797e5645dc370798040fcca80e1ffbeb3a6c4f7f030008ac0e0a5efa6e81d7c2f5b91cf)
(k 7 11 0x380a06fa5b01d7c950560a350d6a6bd940bc8c4e2683908a25b0a232ba8ff803af7d7916c3557e7ac8f57719f3df45b0564e0348becb978280816e15225e48a8838919705b0fc5f644bfac16f1c02a22d8073f17d2f7705a3))
(br 196
(k 6 11 0x6294c7d0172f5e6798a0313cbbf94c5f1c40e440402f4f039197a30b6be1c53d5e06eb1b2dd8a0a10f3050fd0333c7c034882cbe6a04f7d0f3058315)
(br 96
(k 7 12 0x45184f210107324025197822bbb3c5e202160a1e016020e158306c4600838f8005bd5bd222f98d5512f82dbd46c00ecc2cb87f8548f58a34f909abe0a8042c0b756f57714c921375ea61782f51af050126cc59115cf03)
(k 7 12 0x1551bfe881a8af684e0065c0dfe146b1c40c1ae89afac6c0087946153533c0e4434c159efe01c024e054bcc7f97038500cb71fc0c5401bfd1833dfcd6fa01b88280bb86a38850838d43f53a01af6a8180700878d4d107980ae2d503771b6f5))))
(br 130
(br 206
(k 7 10 0x1ba0105b010b2d6506a014535484011aa48422905c228980e381e1704c040f49c953084079a8882e50914044dbc0c36ee8dc13012708c230908ca2092a4bc3cc13b70171151037d0a6ea90818690bbd84e8c6f0a1455b130107)
(br 196
(k 6 9 0xcf1560e03918a24f0a1d9cf15030022a0a9bf34aa4fd62bc42d18435e9e224c3c47b8f2bc2c6ee4af07e4573c3a824b6420081275a915eb2d)
(k 7 12 0x24e3f82b9a069b004061ed1403470706afe6f00400bf9b41e06009aa067b073ff771b02e0102cb59437008a8a3011151704c046ddcc9378020f15eb15b0a5a060184d5087e89b150bddc3622131708a26c21ad36ee0fcddc6c02e85144c041d6c548059401271926ad0836222e0107bb)))
(br 202
(br 74
(br 117
(k 7 12 0x1a7bac0f558460207a99c355fd5edea679707e63ead5770351077223580886060083c26a284c86072e05c0c058980bbad95e1f715e33a781a18d2009087dc278840d0fac05dfe486061348405deec55a896c2101364425103e5)
(k 7 11 0x980813015db28d54d3284426171a867130108e0107a7884470053c4707a88af0121e500451177753030ca370d43c0cdd1ac9828b283cd46e1fa010111700ad86a01bb7724469008dc1eb667eb15))
(br 82
(k 7 11 0x2356509221b9031542b1a9260372078756cb49a92603ca1c42a07359715e0a87980103a7b8cb81b386a01e0a038637a81e67133cb87e615e0f3855c9fcec8050f03805e7940d440278e020e00aa80288e4822051144c043c0fd9340fdb2944cf420e1b4146aa2a38a14513011b42a5117035b)
(k 8 12 0x1caa039a803917542602061a9549703670020a15b0c1caa08ad200b682817ddcd1b241cd41f414046d1707ec9a61ab4ac61a6a283986790d4bed1c0d443d8380203fdf41c368081f1c14aab62a47b2b008d594054ad1c73170ca5ea4d499a818488f444425ea0ec56171087ea74029a7b0701c45011668a072b114456503dc8d25686a0145650d402da5e228c45c92b1b4af079a280ad827abc44ac030707e4112f5017d05bb)))
(k 7 11 0x48a14029360e76555b014352300acd1ecac88b7941516805039d954053591670022d650f4f60d21fa9d9164a68041c22958040e32946da0f4228a563298e8f6d012f11464888958221789a542fe508471c05f4289462f452b134fa36936912453d171c2fd22c780ad82dd84893c012195084cf519be51e43da280a432a2f980aeecf10cddd895930475515cf6703)))))))
(br 162
(br 153
(br 146
(k 7 12 0xaa049ae78350bb94106a00a443d3ce63b16ec62a0465b8064e64350284bc82d878469355011ac785b0f1a85a0e98012491eb6ab0f2a8478084816926b0a0045dc8804d48c2ee64ac752ecc732032600876b223c3d760a5d9546d3b09d27a280878bad86a2683c5c175fab1b)
(br 116
(k 7 14 0x10400e0f1597b70067f3ca7ea0ea092b4700d266a012c62a0af201341f2e07e78a8badaf83c81f77997272b2d92e3f5939903ee752b0142ec73ead978073b105cc1ba686eca3b4d48e057d15030f40a0b8f40aca30f3c37753b4c37767a7c8061147dc05bdd34050bc984ca8173482e82e60b9d81e005dd8c05194990f17b7151b)
(br 186
(k 7 10 0xd44a86cedb48e0b91dd4268b8b617825341edc03c5d54569a89e6b2549a3fe0f428bb68592545dcc1b04573078bca8aa3818761782a3b79d313ccf1541c281ff413b8824f7303ee0e27a15cc67cc97c2f1f70f159513c4f9701e37d8ffbb9d84f9573abc0f77151b01)
(k 7 10 0xbb983e2a830e6059503980c1caa3f68820fb985995833d0ed5b8bca8d30f099d8c91921fa8a1e7488a1e8e2aaa2d817ce55060c57c180b2bda020929a2b1f1a85b0f0951745039d056161782d24060063ce90b004b237955b83473b423018b8008ffb68061e133b55e5))))
(br 151
(k 7 10 0x1016560269d660a809eb4829d7d42f2472859782f1490a8190a3fd0543cfe02126428595d38284bcac6b0a2bd28e16c5a349de68569d3d13cfe1fe14b4b73b01037561fda4ac4f1d81e857f01a713)
(br 147
(k 7 10 0xaf5b15143cabb0d72ab7061e89b4e254f54f520ff95f0a4a9e89ced254f5bfc044a8f8e303fd958c0419654f6ec1c328369b76058bb930ad346c2ad34d6169da5cc41ce8b2e639876114f5cd8c043b0eccc6369a713)
(k 7 10 0x36124704f857301630692b733d13d5032c2c18980448ca83c19654f41eec03cdc4e9c4286c010b5ddb891731070a20927072b5e39882fe37ca5d83c025d958126b4e728360192283e5955f321482e51ac6d2aca1a2fe3695eb3d479d))))
(br 167
(br 146
(br 145
(k 6 10 0x50be916ec3e87e8b821978bb7d7559471cc48b988b4816910f2b007eadc893c5c0a2444f1f1dbf9225d87c3ccf40f3735937)
(br 153
(k 8 12 0x670b016d2491f147ae6556dd83cac1f07833c987858087d010461b7d036fa57761320b9308b8e07e41fa5e342460202c2305a28095936478d82d6c3c141f2a855194de47a491004370fd1b0ca02371f319551437559220b5b0f170e648f4a68dc2485a39ce1041fa8a7fa114b323d24286c39c3f46d3722e6ca3a922d2489b96556048369b059180be8512dc2d2426684374501230f35)
(k 7 11 0x1947a0f03c39996ec1e6e012dc1b06edc42879c89e9aa382b298b22be947550563e4dd781e6af350afc705b0a32a4c9a377627e8049a6a158169315879aab9b48682158da43426c0911e2c8d484d1f136e77603c4c69ad21a6e0b792a10f0cec54d919b84c97ca245a91f96501b0f1bb31b480bc5470121)))
(br 116
(br 186
(br 153
(k 7 11 0x678460321e984e5e93c486070a5c81fad10fa0603f20afa0f01af74bb89f2e36004255a218bc9c115941b87f8219711c6f7abe07ea64bea8a9a17d5345f626aff8214d02e38e70ff2cbdbe8f9847430bec0a7b7d2f0395)
(k 7 13 0xa1653d0712ae6d21a1946e428fabb86e750e66e1a011b0040480b280d1e45e03526e461b91c0c841189c1f9c91f4a6ea562843d59b73708c4e03f53c1b13d4c04bc90d2a1b1f9b908c8609b7c90703da13483868730fc95b746e4297fc0fdd087a80a0f573a781bb9179b3c95971f907037b))
(br 178
(k 6 11 0x6e0100d22f648a98194c33ac900d341c328fc809085964843599114c64935421fa3f2060ef7da14207eac9b83e90d6459a10fd077bb7)
(br 202
(k 7 11 0x1a4034701fa56f613ce99504f21af1fe9fee50427909fdd207ba4910fd11976712a20dca98d33741b7282e603ebc0f1947dc65078bbb8e74d01e772e906b72e7260f411103f206dd07e4dc57cb81e6a60377c3f3ce07e41ea9e2432c87e83bddb80f35f301a5b834fe5b835ede74d045e617cef421068560d7b0900e37910f60e1a9b81804650d5f973d)
(br 194
(k 7 13 0x1ffc5e6139e3d8441082e227b09ed07b274bbc8050b889ec26dc3d9189c473d818f3227ba63a51c227b02103178882db49526e4203bd806221ee07fb225081888463dc8b984f691e1388c113d81bc80a0f3d9782247bd84db8068049c6503cf09c09035f30fec17efaf9c89eca8220465c03bd84411031eca64ebe6088fe0627cf4f67)
(k 7 10 0x3dbb84ef81e2093a81a55450136ee62d824eaf65b0a3b81a915b803bd887b401069e8ad09078db979e7cd8460f1034460ac0f737992700d3d036ddce473c91bd007ebd8380e43da03d4c227bb77795)))))
(br 186
(br 111
(k 7 13 0x23837730d0ca2e4a84fe7254375e0afa578d43f10dd3c5dcc04cd86fb174d0283849a11379e17caa28a2360678f9caa292664a24e179182b45254954da7e788e22a545cfc40c3c442d0240f2f230b437230ec9ec7036fb16cbe1b1689bc717836be47be0245e4603cf21)
(k 7 11 0x3bdb741d742f60e062157a5babfac1c3400c44a61e1a835a55408a6a07d200f33d39ac9b84e39ba80cac595b80c1dec07211644e39d2649879adb8e939c1e8a6a2495817ad0fb5ee9373a4ce174359031147))
(br 196
(k 7 11 0x12203eb03fd6361421e0d530ec208bfd6a61e420180faf03c3f407aff58d8064aae42d043280bb93fd171265f0168ab62e1e2856c1c7c4404008821e221fe94c7ad21581f92b697b5500335eb5b8a10f01a98ebe95502701ac9b8592f16680f01a7a854cac13d09641dec0fe281f910704e1e0242022ada4c7fae444e1d3266a49bac7c05ad878d9d60d5140b5941031147)
(br 96
(k 7 11 0x6ce603bd805ac83f40c50808f8b21e220888405c1821570301c22211f47ed08ac9110adec3986b4859111642f0b2b03f260f082220363f61e6e616028eaa0bce5427859535ff02c5ff03cf17fe440b17fc0dbd655040182654034891ead01c28ff580307859d2079a56f40f310fa7ad7c3df58f82a80f4c0f306cade80d5f976f51b3d)
(k 6 10 0x444206884f401e66a367a7b109d6018d46c441aa095c1adb8d835411ed5c3606dea8e0f6361e0ac0236d202c041b034755))))))
(br 158
(br 186
(k 7 11 0x2420036d7b10e682f210107101794d88bb8f60190833cb819a6854317e6c45bc10a9b11885574d818090d7936853d1dd0a9b115312442b4dccf4578ec4c328384e6e4d9db982f230f4ae9b0321010d)
(br 178
(k 6 9 0x108a3034714800909ec853b86f68e705a8ddca56c009096ef77612f4625c162721017f67)
(br 130
(k 6 9 0x146f6108aaf64e108a35903bd80107116f07af61e909542a8a45c44138884eaa02a62ecdc0165e67ab6260eb2305ad9e8ad6551839a6ccb8cf6ec1c0713205b3938950b5b13010d)
(k 7 14 0x127019a6a23bdd87b33dd67a4e0040127002fe067a1ace679dc7b02892010dd300d9c2489d10a98091ca97829834ac06a4838034f423b2be623e9806e79e845c40c211a4ca1a2be6c1304ebc5f2aa608d4c4407940022255955307a0e4ab486ad816c8404343d7f670b41))))
(br 159
(br 146
(k 7 11 0x44934e892e62d472441f92d1d855697f7b590354904776426e3f8023fa690862a6a4417a6134d456a6dd85a6f85aac2827aa69a816079a6aa8db9b4868166fe8b76377b0362d1d8117dbb01210ae91169fc0443356905)
(br 186
(k 7 10 0x850697603057701c1a1341c0247031b0360680cee038d84bd81303b7889d8da108080e06c04dc1b690d7304973024874c085e4049ffa1de83ff43248d2473684812035f0a0036daf07ebd84f132bc1fadaa642b980281b691c0308c06f20901211b2d)
(k 7 13 0xd5cc2381de8d8a4aa0398685b491c34bf8d276f6360f65a365200601cbb98d9ead8951f2bdd85a850420610c8ca811e45cc248251cb6147c1ab98847b4e8070321291ec3986b4aa80f808596c1f0701fa531ece85ae607d34a242068e37ca7586c111e80cae084040300f951c6e741b1efacec1ac2cf6019554c423611c0cd6c2c044cf6211f2d67)))
(k 7 12 0x11944a61e1306b0f111ac3405b954fa60f53cd6cefe2381c27e7ae4e59b2e59c3d4d04211760e00cbe508580878bb070b602a70f7753570a72d8b60351110175b2e5440c2783f43cc0fd5cd789eeb94101530f00dbb37239094e5b1300c10e280f4fb9670a6110f5b05c808780d4c5c8788a881872402429e3dbb071b))))))
(br 151
(br 167
(br 121
(br 102
(br 196
(k 6 7 0x8b0b4102ec404f58b795b18500f35194f2d41fe158b98e079aa285f10b16c934316c2d1441755911)
(k 7 10 0xebe92dc110f318dd7d30a0c8eb19113afa654737484e438ac5c4421d17a411270570e15888bca82e2d3a52d623a4458e179c0b88b760bc5a09ae0b88811170cc58f8e91f53a835158c822870fd8be7b1cd8012c888510f2714c22cff43cdccb439808e65629c390e59144ac445c2b1a81e379fc3cc446403d14d42897b9581e35d14eb960b59e91b))
(br 111
(k 7 11 0x23ce855b1701e6de3233853c7c983eb624d1424b75c0b72d6c1ccb4ceea12e64a15f179359085d91ce9c855b2d03fdd928a9e4c9b0d9624fd508b6156c5c1b05f1604d396e14642156da46a42c381e63253162415b11670b0a3ce095872f1f71430f3217a887836510cc4187670b27)
(k 7 10 0x1b5908693d72d0e70587ba18251419127ae1150d67a6446100b7d4349acba9d207859ce19c3e7a5161c0782c9ce919ce9851905e862896c852f0b1702c672f27910a23204685522e2843ee5e1799c2c9e1c50f4853a18bdf564590b0f22fa127752b)))
(br 125
(br 111
(br 161
(k 6 9 0x4fd113cec03f3476ce03edd0a07a78eb270f88b7b7d93603cedc079dba284e23d367cf19a3b2283e4116f670dfa23b1b1d)
(br 153
(k 7 9 0x9b0db18451f5b1ce9b7d0d8455b1f4d0a25b1b171d6de1b2880797ca86c17a681f94f4508d9fa7cec64e1183e160d88c0607d6c2dd40f279d6de594501f0b5b0bc8c1b0f83e66bec8bdf40d34268fc9bc230f2767)
(k 7 10 0x2d8b49a0d1e81f9b0b61a2d1b01fcb0d105d6610f86d9c02e1cbf4611fb07939edb80f8b318c70a035442d5b0345ac6360189c73eb92a13b347fd8c1fbe4380b87cd1843e27b785006276304f924d0f1f9671d)))
(br 96
(k 7 10 0xbd650f2c21d5843ab19686b3d30e21d960f4d0b9489a268648df488ace86b2219321f08b0e869a2e0b2df28710f2516ac441edf597560457b0b02dcebd19e672c7c02ce72fb7cb0d7951f39d8ce75e8dbda1ac85e8db9df47b05b5c9ae743690d)
(k 7 12 0x6422ce0c8ea21c388b18022f3928727630ebae13c3866871ef5c346d444d0e8362d05eb287963382f277b1346413a8842e493964bc6f10f2c3a0d98c6537a61c1043f2ce3a269ae17c393bd9480da161d963a0632fe7590bbd80f94d190d05c6717ac875b9cbe2c1b021e9e48b8d32f27e7630dfb20f90c5c1e27674d1103)))
(br 113
(br 147
(k 6 10 0x6e140dc2a990a0dbd8ce15879867410deba154cff41382d9c5b15a1da6049a6b6fa16deca6873617ab6f642a98dbf80f3a714e1fea087fa7b0f36f10b65f10f35f91b73)
(br 111
(k 6 8 0x49af890e16be9348704535179c191f88455b438d81da980be7116703cc7632fa0a08a1159c7c677d930df1b7d5b0b17)
(k 7 11 0x4526888330f36b9263e83e53445d402415f453d6a1828848288f6c82a185f28bde38d8a24f0e07c360f85b387567041758fbb3979383db9cbc9c512d8b6ea09c7f1f672f09fa2f43870b172b0ce86219346c26a49ce86510aeec0fc9b3c88734d99c7a045f48bce8633c98e63d2b7507a8603ccb47a191b8735)))
(br 145
(k 7 11 0x4ea61f90880ddd89c4514ac2295965562d4288bed6840c50979593c38270a36a66a295c3d48218933fd01b7f10f37f4d03110508facad9f43406d4dcce71ce1e6fe12ab732cb0fc684ff4445301b42fe732447e5f4ac5c2b0f)
(br 109
(k 7 10 0x672fa12b05742082ce5f6b0e4e0ad1403f45f430e02d15760e81f7b1672f2b27110444f0fade22021bc3a3e8df4203cf24028a7fa225632047250e0c82f87036a392a62881b5127110308c1d030a11791a9be837c38c992224e022e09a5a3614e9a511b1d08c034d1568a00d344551e908c06cefa225394e01a887e80423611935)
(br 153
(k 8 11 0xb616b216a02ab23d659f1c28916ad0c17a85f93421fba28576a4e08c16020581fa9a060daacb256aec0b2d57d6db218ed52a6cb39781a18956300ffb9e5cbd8c0b4787fa5f62ce31aeca228858d938b874d0d59d24d1340d64079a29620f95d8c81bbb6719d764a9d6ce5e4e561649533865bc9e3f61159c9fce1786f3fd3f8c83a02dd5fd9cac04116ac03ce15aacb21179c059c4507c8560d81dd81bbb59e9357d)
(k 6 8 0x857481e607998d0ce961085bb0fd008d9a8ce3fd04e0b2b07fc6c7e4032643ee5105962632f278517)))))))
(br 162
(br 177
(br 133
(k 8 12 0x10eb622d381242b34bc29ddc6c198518d4e2f24e0c7f33876fb0163602f662c09631043abd2f53dc8a71967a0b2f6906dfc45c3820b688ca866691b3b0d39a1b190f32b20c1719964833886e85fc324a866367618c241b111d0308345e720e142d81f0b2b0f30f40a4285e6b481ec5c18e7a71b117070afe3787183cd19116de39d3d46f2c8ac146ce23a23c5eee73916d72a08c3c690e828bd5b0b1b3b01)
(k 7 13 0x3a690b23a224e388d236320d90a1b0852f0b2b0d72610afab61602d22281de38ff9adb41f8b3514074bd43fe3f7358583b96570e225396c710d81895058fe41a1712ec6c043c5c53ba82424939784e4903f21388b68cc194917edb343926c8244f0e53ba85833228c685170909c0b19490646d228b888183a2d0bd850fd215fc5b16a843c5c3781fa7f851b190147))
(br 179
(br 153
(k 7 11 0xc86f01270f04d016b01f29a09f4c1f202363fe0784a0578eda25956b0010b6d21e4dce0f710da0f0103feda0f031bc48269d31a4ac6c5c73bf80115b595617023d307c97e808ac6c7fc394060c011d6f075a67116c9a0f1b5913)
(k 8 13 0x4ff43406c1405b41b1ac362f0e004143c5b818d65606c3e55602b5b1b0d690903a56aba7036d2077cd1ff028d9bc6406f361c7406da8b5050f33fb58cb34879836fe1bc5c6fa1198792a1b63b70113083190eca9ae1961e70e0116f5c7fc0a0340200ebadcab58190103a0269ad82b88175b078065b075bc030f9050c66b0101b964d5b0b7665ea0196f4c00d0fb3ca630f91ff1b25))
(br 161
(k 7 11 0x14e68b58f40b318b600424b6ab4516c92174f0a08a225b80c2800e8a142c008496cfd69c85637101d6b010976b01014447a1e84dd81192404bc07a4a029e334d68a1bc3c6b3880a7cb9240c0313cd60212c72a02a7408879a43f425215c4050f303adeb2a020092407980ad90f574e0142402849a8220607424be075af44450f301bb1b)
(k 6 10 0x2cac022e29c6c9474319a89c01253d0d2228e80da28e9a895348500e55764e0beed64ab8826adafb8d8e8b88837a787654b30e834bf8e29f661d0103a6f1baba713))))
(br 170
(br 196
(br 102
(k 8 12 0x3794c4c8502c3c1bc5c4c0b47091900b1d470de533fea898a64ae68711c42c0f1144e55be5c64040a61e7d637cb8a72a327a05a13e55bc640437c19487d2389dec27a15bc6413dd2e3fe954f0fca147754942509802b59fc4c4f3f8243fa792bdea9d6970563500bf83c740f34f191b01ea9e758e82f431046c590b3ac03cc7cdb5c645045d90ba197277f03a360ecbc892a10fac361db34050b9f8ca8e92a1b415311)
(br 112
(k 7 11 0x91110f42f11752b5582140f5116d238f9ba87f9707ea03c3c65464158e88836a1c7f52a332e3ee0fd46f07ca8c83a9711232f0642220c22da0c8332e7f088fe87b87ea1043aa72a37811230447dc7f4234fb972f0b01)
(k 8 11 0x5483c1f474441e0e898083d5b0947aea53094a646129694f22298f7aa362d88c758e83f46c3b10d763b2222b2044acb60496f245b389b2870e6c96c1171010b39247c38112b2f019954797811713585809184a0e9ac0435808c9680fead9790c0134dd6231e0190113c5b0fd113f5b9126011fd0079b5808c8d245115b970b9108c089aa1aac03d4463c0c844042d6cab04c2b6a83cc642b1101091b05)))
(br 146
(k 6 9 0xb42d853887bd513c446d64191661d192b03a222d0744c2d88c5b856b075c45b1b190105)
(br 116
(k 6 10 0x9cf40313a44442d23c193ca3c24144b9d4049c0cbc81c2853230222e378c818024f2a04305074824d17d0c0c5c0280ea28f98b819388816e3c1d09010506a8a1d03191b)
(k 7 13 0xb22ac441421c2c9411590450a1a42cf60f1b530940940dace2148746c44145c078d92a074042e360606eac110f1b41b3897e8d67102c6d14712546c74040580b4828c86bbd0bd0bd58500b59094d20a4282c0f546cb41900881a1898641e9ce22864efe6f2f4b42d851bc1937818d3432771019533781808a9bc8976f07b9e49532f279563))))
(br 171
(k 8 14 0x4efec62d0c63a2d670731709a98250042680b4899d802004953c9a07fa01b7f8035f70fd8711128b8e82839b1d2938264f507e8743489bf84f470e8e75969732d1b07a6702e1380b586b251e898294d04298784e4a01f20a0626373a07a4efe12868d6479b017819286803016024f16fece04b32753c9384a1a0223792a1818ffa07a4a061e80bc93b381798f981cdb184e03ab20221c87565b250d1f83)
(br 173
(br 158
(k 6 8 0x1e52082b00b8b183e03e5603171108c632701530d20201f5b5900899e8d30316c7c0363250d)
(br 161
(k 7 11 0x66c1d808010b07958d80ac6335492d1b033940094dc415e99eb180328f28021580794a2164389a06249584f992880b18d938023952494169a4041ea6c04958c13d16a44a4db4d380ad454f0f5213d41e7223b2d40b228799fe8089a0241f292024a29eacb632cfa4509059bdc04531ec3cc633fd2b691b0d)
(k 6 10 0x11bb9516b941a79d0a5b4e4a85b0ac605d6c13531386d0b818a6022500d1c16c2d65a4b413d5ac0449098a2021d2503cc092dace14512d83b4eb31ff0535b092acb74e635f9690d1b)))
(br 202
(k 7 12 0xf2380f0081795d62383c3f54403c2d6c5f00c44031180b182b0511d38031180aec2f82c056d4e8a03d3f4bea707fc0403c1602462385c0c6f02cac144545dc05626a923a7e87fc7e50a9211c2e01850ac3b010f1b4112b03c3b1301051d0147f0d69)
(k 7 11 0x9b5100205671d0017d056900d6154a481aa93d09b6d255930e2e220a21685b6867638bd47fe1c9c72a6d3d45a06023e42a6c3381867992726c8c16b380736bfe0219cec139591c27a89808fa0f056f1100246032152a4e7ac61c4041a1c4040f2b05a7)))))))
(br 145
(br 161
(br 147
(br 186
(k 6 8 0x569e4a548ca2ee60b636d20d9b942128b81ab83e1b00c564e018fe37fa7e384f075487ecd8857593c1d527a17cdc695b0569a17035715)
(k 7 11 0x2db1d120a21fa0e170301703511a42eb6be0a85c2b7182e1fa0285e4c26ec6c0eb67159906ba1d50d567a1150fd070a2060a9b8b8f80b0d78a0601c2c4956036707f3bd48eed306248386b770dd5817895b541c509aed4fe2e06a2142061f1ac9f8e0e18e1706d21dc17061f1431f61d03175b57))
(br 127
(br 102
(k 7 11 0x126a2bb01c2c6c0788bec5e09fb20e1432fb20f7270b6702b2a0a8dddd88129f4ad446f054b3512b171454213071ac0a43f4bc4b636509422afb76ae0253c50a78072501e85bd5c1b53c6c0d875b4270da8929480e03fc07a15743145424e03fc2b510f24307a10fd1b1563)
(k 8 13 0x5398cac0dc0e1e6361bd385226c279d544123653720ac940dd5dde9c2a1ace3095d53ca46c3cd8f1c5728c57b32b02c5e21b18aea26d0702ac66f0608c3d36895444f0954f668a565193835d1b6838c61b69d3ca383146d613ea6cd14dc570b6a5b31d8d8ee1b63ab890fa65368384287e49b33a78ab18b3091b0369eb3a706b9109027671ea79acbc950dd9d88f202b22fa5e0789225e01e25e28a7d7543572bbb))
(br 167
(br 100
(k 5 9 0x69c75d83cadba2ec1e562f8ae2e6e4603cac2c47056be20f1703)
(br 221
(k 7 11 0x509baac50b1818387d2dc3f29a03cedd9a00f55be841c1f4bc596dea137170cd832f83c1c091f98d5b15f37a917613b183ee8c605e20e063601d3c5d8c607ab0ade31a9e6c13b18170621f343c2708e9c09b112e1e6377603f31fa0f31b02ec40d9c16c1e0ca143878070f300eb723760381fe514703572b)
(k 8 11 0x1b80f0b2b05c632b958189e2543ecc6e8f9674e27b1cd8233702416562382b1f9170781b386e119771ee7d2b06e2e6907adab87f2b1ba3e2ccae9c4f3aa1cdd03639b3746e6293cc57f2b5703f17f3754b7400d5d4ebe603ecc3cc0305d895b3bfde381f85318c72a056072eeb1b18c03ccbcc03eb638518e541b81eecc636de2ee9c030ca5c83ccade49d8c038dc9c1bf5818f8bb09e1e6072eeb1b6799)))
(k 8 16 0x1daecaecc59958bb74dd0b88e094ac6e2ede062c6cca92c4c657aa0df62562e36997749c1fc7e49e27b795ccd0925791a729cce57a36bd50a59a1ea0f86c18c3d46ca664124874218e5f1b51870aba704a8cc65fa0ff03e6b318d9fcab01b7d0a6824e387da104ddc3a8c451443fd420657aa0adacae3b142a232a86dca10f36f1709263a840c6c3d43f428d6d56034d056d6cd06ceca76f171307))))
(br 167
(br 116
(br 196
(br 102
(k 6 8 0x13613c4f2f97950bc13f9c1de5042cbc8223e8be1656c47f0450fd077d0ac755917d351d5c2643f15f3af1fc4f0fd0f397265042fbb11b)
(br 112
(k 5 10 0xb1209788700fd97b12095978fb9442b750dd0e0eaf2c61d5e50410534fbb2751f2b99)
(k 7 13 0xea5b7fc507ecbab84dac92e56eb4e00e127ea0383f65ec6445b4c87c3187e1424b4079588a6e4c83822bc88a5e56048bcdc229b8372f0f17c952f873f1c70b20e0a65eb203f4bc5cddf407958222643dc5e1e7f3701ee2fe70ad4d320e3e4603f4a62b7503c56c0343f4a66e03f40ef20f12b01a6e2b930908c03cd5ebe63eb2e2c8f246822d991b)))
(br 178
(k 6 9 0x3c56c0711e4c0c148367a11b19582b47037501fa11c0d8caced4880c7d05e46435901db838b805d6eb57c2dc5c6c3e1e22dc5c5e1782fb7171f2307383dd1f156447170337)
(br 190
(k 7 10 0x2721807bbfe8bcf3c0c1bde99ec6be019fc173fa146c750dc1a1b97988c051cc5c0f3d8c24170fa2e18dd50cac2308d7c170937a700f488435907db8b843590d0701aa20b8342469752b046be1d6b4751732c5f070d09371f)
(k 7 11 0x21d882d436318cb32d1f0b4079838e707b7b1538774f70b44e5e6c70a006273703db96e3e192174f97639503f409a7eb6e0e2e4f18c01fb5e5e70a4c87db968d92a244acb23e3190415d8c289763951332e362547c01cab1e7938d1079d887c1f4104ec70a0dcb32b1f950955bb31b4f06c09e558c634a833990495a27a1851f13c2bbd1b070d3d))))
(br 146
(br 105
(k 7 13 0x11a1ab99e099b0d86793d0e14465b81e736ee2e53d2e771b5f05c17c70076f11b03fdcacc6e4c170911e3b39d81f9c703d1f9634310d1ccc932d89917d4918782843f5341c05e5e24617ad839a4ac9310c99936909e86478bd32b61ce5e9e460eb2498a1ad0cf915f9b5b171f)
(k 7 11 0xa901fae2e1172439ac83f2d2ea349661c173b0d2ea173309302dd59c5ad222886b22e3e16cb43cac078843f4236702f1e7299985b591f16c3cb407be84d09b0b0fddbacad8f8660bc4fd4f591f431707))
(br 121
(br 102
(k 7 10 0x6eb627b199c3d0f58c450228a1face9a05b45199bb5f1c114d1701763339982ea25607eb5320b06eae5e0dc22fad70221e17b2039d48a171683e22978366587baf9bad8e635c94e62e2d264370ff2f86e8a1bbaa78458c751b86e07264ea0b2f18fd26526d93aaff817a297d6c1585ec84aea9e03dd7cea0b116759)
(k 7 12 0x3e1ee16ce02c7cb56d644e07817a4ac8f807ed42450f31976efe3eb2b6048664ece0665f4304eb8b62fbaac85e4ec66e0755b2d1f09c27830f9e80b9509c270b0f4182d5b3a82d5b3a858fb384e05e3ee4f0e39894b22775632b))
(br 96
(k 7 11 0x785b398c6907abe9801aba6d8d0c03818ec2fac81ad207630b58a1e3605eb9f2c349ab24a0b74c3c019689e1a0e3e0ae07e8db38ae1a0350d640c0d0350e0c0d1189a0d2850c2647cf3d640c36c60950dcc856161ab20ac034d670ebd9a1007d7322bf382bcfbd0d071f3d)
(k 7 9 0x861fa06ae208477a3e082760187e39263ece6884e7a1dd0c4f035719a4fcf9b0cf1f0313b380497ddc3f57a36c6348018fab8c60f1b4d2ac1e03672a46369006361f31838684de7b18870cc0687b967412751)))))
(br 159
(br 171
(k 7 10 0xa75eac5bc630847cb42d0660651939465b62095465a3ece22cbd77535701dd5b69a4141d8759c632d5903abd07ea684c1316d18384cd2b39442d632709ec633d8804b734a9ece761449c74632d031b)
(k 8 12 0x1b0f819c0c7cb51c07d5c5c5a03e0e462d67a716451999640c2441ef4237602c9c0b96444298b81665b1dd564940c0300c4a81a982d83964fd64446ed9c2d378bd5316806256f854a84e09ea62206cec602e0490d16ec087129e2e69370506c74a7bb46f4887eab846ab67592442d8513d0e36489220df1eb65b0a13c4d870fd1b6b0bbed3ac3f6455c488482f53236707a7b1))
(k 5 9 0x2ec1d9cedfc679101d671707aa994e02e3a07760a0b8218380eec145905ee3e0ebb0d83))))
(br 178
(br 161
(br 127
(br 96
(br 102
(k 6 8 0x3ea841e25087d51010945c510f0b0fa2963b68020f002fa5e203f2464e79f9b0a887d0115ac60f423e60c24a2e12a84a328545f41c1bb8984714287eafe637d011849d7d0f2f)
(k 7 11 0x2b403d38054409e6e1e63486d388a510dc4f6abe9181d4f4b012f01c690fcd847cc4883c47cd0c171224546017d3281e2860071c8603b0827dc8958c648bf80be97dd81e23f3166560fcd3d23921f9808f987d0f711724456483ac9c70df96fa02160374f29518542901c71223eec25b8070f35b805bc071966b0f3019d7d2f0f))
(br 102
(br 86
(br 85
(k 7 11 0xd93f90adb201dbc2f12faa84ac3f41eabe943f5771bdc4265cf5301eee0781ea0f2f3a4e83d3fce85e29e5ea6ab78a1d91f995808f983f937be78c96f07a8ac4e838566f012f14f905675a5ebc0765e4369383c1f9895843f31297887f74f91f99bde841c615097fc3557fd867e42f31be5dc40373cbcc67e287e41e6079eaf580d896acbb58674fb3f5012f)
(k 7 10 0xd4543bb5808780bc072c9c6395b586f01324ad84940f9b1c1b4bd4040ef23607b6a0e274535e2b25612f1079892f88781f92079942b1b138ca1bc753a02d60043c650bc041d86d427309bc2707eecb010a67ef92c25e3c8d78e1d71d84ac947fc15e4b9e7fe0da2cfd4a30d9b207e1c59798de2743e8cca01ec29d1ff13b6ad603b7808de359bc046f9d259771))
(br 116
(k 6 14 0x108d90db443651b40de4f1856a31d4043ab7b2da8ff86b0db181e8e885bed52c002de9db5005b47cc02b0f36f11fdf58579e038ae5cf42a01274076f1d4ad95e42b50a8c2a012f7d)
(k 7 10 0x56a19ace20e2f2461e2681efa43004afb50742a1e17b2138009fab79c47101c02fad76a3e8e201d3e5f48c3cbc6d118bec6786d1ff3ecb8f9ba8418573c011b4ac150f997d90b33c2a67c1815cf3f502a5e241855f7ac7118bb2fb2e5ece508ea3ea1f4273ed0d681300cb86dd47cc250423d0d3253e843a928cf4ba7a0cf5b46d33c8c05e43ed08942a012f63)))
(br 86
(br 108
(k 6 9 0x1f4713e81e0ad8c941e2f2ee10d145653134fa020083c5e40ac3f4947d46c9d009123a80592c26daf379aa0780f6179014527)
(k 7 13 0x1d5b6a49369079a8653ed68fa63b6976c701f22a607ceb09783856b2835e39192d481c59c9878651ff2b5f6ecac389f403c7f47d838b31bc87d1c4fb12c6369a8e27d0fa7231b49c2707ac23c8d97885a918c67e6f23feea03e83dbc4e2363f3791b4fa3e9c43c2e4f0c108719f713afa5f63f30f0e34a639aafa71636d2718eda5ab098e617d06f71b50a73aa17d0f232f01))
(br 94
(k 7 10 0xbc6a1ac342f9142c482fa503c4166a2ac564f06ce0b306bfb59b81ca92b4dcd69c3285637a7ad02725c6e25e41b1f353ba80aa9cdc8c4e5ec607dc1c3e83978be22b1b4cadd08aca565e27d75bb)
(br 82
(k 6 9 0x1266a17f83db207979580f931181e2ff0770f640791978086a20cbcac2ff07b8678fd43d06465e02ce004d42b1ac6b2f1f43dc043c2288ac30f0193a7)
(k 7 13 0x3ed695806ede47dc06d8c1f405b6ec7cdd406b0197634b0de0200a681d7d03afa02078a9593800b19383e89c05b42729c27017d2bbb75030d38ff89da7711433afa1e319760f8f72ecb329878ff9c4ac1514ec7125182b4e1e28df4e3066e06ee38e5d93822d9e3eec91ff38b1b0827b6dd8634f13e62e0df40de5e23eec227358cee250a741d6f7d0f01232f))))))
(br 133
(k 7 11 0x1e4a0629f241c3083ce8832b2cc520628ca4a76f07170c6ab4b0c6564e0f42b530929ee2497984da5976f630328c9d15934f41f547694c4b6b0d696268394c3cc07fcd6c69633803850df78e3fe0dafcb1a9a7ea80f2f5398c2f82e2c7411af8060b5badc18d68b0454f4b138a13a979a5c0c5f2363d56f06c18684171645b7818030bc8c4d05ada7a8385e0b272901)
(br 147
(k 7 11 0x2f171445b4987edaa8a02005261de6d26c6c2038034509c7f032f014d6b028c3b28b85165538382e650a24e9a4a21d94288381e64a9a1446c2d94754851d8b03c40f177a77d016f022d3afd59242b525350c4d538bc8c4900a8d48269b9a8d57d35534516171838920da182a5307f279b97f19184ea35200cc6ea5f00d6c1b06c3cc27d151013d)
(k 6 9 0x184dea909c37b081c2801615084e23a93d00e03b786e071501ca58437854dc054bc8c0a97a883d48498b0474e0e4b01e4603d440c54d48421c023d51270f5))))
(br 167
(br 127
(k 7 12 0x268dc2e270704e0e6920c1e3500f54dcf4070781e1bb1ada9c019b81e4e020bee2840d3dc1f711ea5f92fa13ee78383c9eed4c631a6ec31b4a681b632443776ce00c01510042f8767bb2721)
(k 7 11 0x271bf3808595b32c0d1c08cea5bcf2a41e7d6ce7add04311d4d380128544eb3385f3717d973d6cf41c144042fa68b201cb5b3d250d09c13b482f8b374d03d6c26838b65b85beb878bad49bdd952349a81a0e02f232df3838466a01b5a8639eb4e72f23a937a70494d030661ee2daf8b65e17f5dd43503374721))
(br 159
(br 133
(k 7 12 0xd6e61a530120c07470963586b9809e83e83290d61a31c054c005140e0036ad620f2cdc35ccf40520d7aa652b64192200a9d8b381388e2d4c1165eb6368180d65e716b65e0d6b693a137af80d7a5801035b1d6d7c040103bd4b210490319e9e02a60199a0ffa780a58119b81ffa53fd010d7363)
(k 7 9 0x7a4b0611fb453292129c8b3180deb18f3cf52c7423879a1452069e99ec61341c039e849119bd486d3b98a71729c02419ece87aa71d29ca71d074f5a43d0f40c339ec185b1d632516c07534017503632105))
(br 155
(k 7 10 0x69ed18035d9e8015367053910082d3d884200486ec4980c04835b0041e07bb3d4b0065383bf9061e8563ff1216c0d066e2db58680204fc63fe00a98381b8901e641e79f882d9b87affa980f011440c05c6e5e06b6d64a16dfc07c81a9c0f5b6b130529)
(k 7 12 0x226a65207c4c0e4284f1600c4605ad8982f23630c206273d73010844a0198c4901c583173d64f477a312ad82127ada80611979b81627250113290d0c60bb4d03871a8ab0ea7809e82827898ff58c2302c0b2ff01ec807c3cfad2e3a832f09e427325c3fbeb00c052fcf1d63008a5e9a023e4a06b0f31080b9830cbcab3c744c1d0740e9157c1d2f1fcf075b3d0d4b)))))
(br 181
(br 133
(br 159
(k 6 10 0x6b3960e1441b9b96552c08c24660089a0bd903e50659c493497c490319ad8d8b625808843203654361a53456158d29a0e1b88a021bcae63e12c842b190012b00c029a960d7363)
(k 7 11 0x2c4440120cad6603805bc640e8840a3188306b222523187c0fb989505a098ce302cac0b2f31f595b046119782d0411b9b1825398581699271f01059615b254d62557dd8c31e98b72b062bc6372879a28f80a586856070ac030701e33818d94a68960cc9c96561983875bfd8962291b255ca96068e0060f291b06d2d6c710d9aca30fa79d))
(br 167
(br 147
(k 7 11 0x3a6a402196a48426d38635aa68454ca18249923a708aea228488eeea4dc05e2160bc49fa57325b8bc46e9ab2b62d8a46e024a6986165adaee541d7f30ca0bd7d8544eba717fc2b652f5856ed406ef434e657ffad3f58c15a885eb9e856ca1017d06fa6758da6bf8be012b41256d5d38137619597da284c21fa9fa0dd344b615f5b8507)
(k 6 10 0x646ec2b6164dd1c271b80800d1d845f23a68d342dd8bb23b70857511ddc8d49b94e348dd3407858667d0cd8ca2068e6a420024e4d0fdd))
(br 161
(k 7 11 0xed4d54ea8d52c008841eb52a6298946a3b534b5610703cdc6d521506395249572c1b9a6827a2c7bb8c1ba7d781fea1d56107506ca0208e0c56c2a485fa2492a07e8da2ea9dbc6e612615d600c186e014f53a90d)
(k 7 11 0x17bad89405856a2006d4017f4d2529061075b0c20f761449c05cc34076144a1a41b380d8ea0d9ca40733c9c0060c54da87e8741c01250ffca3180fd91e585045a9bb20c0654179d38d9b86b9ea82390ea836108579b80c290621d3e50c20e1841eec6317ff94bb8301950d4b))))
(br 161
(k 7 12 0x18cde0605e921e0e12cac4283d841e740bcac9c4b18cbc378d92c75060620cd29a3787466a59be0c3c1c5c24c4f510a843c31bb81f94f52fb812bffcb36a6318ee1e254bcc334ffc36b663771ff4b3b03c0f6f1260f1b1dc234f635329010a4063b259221b0bc0ec400b780e013b0122f77094048de4a794b18230f03c1c1b2d88c3b0901a705)
(k 6 12 0x91013b1481ba70501e48d8dcc360c18cec0404aafb8ffb9c04ed8c06c47e9a0809dd3888352c4b009073640c8e5b1b290491b070360f62009b9413b4ba79d)))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState (140 - 5) 279 (0x10000000040004110000000000000000000000000000000, 0x1001111111000000000000000000000000000000000000) :=
  (br 96
(br 162
(br 151
(br 119
(br 82
(br 111
(k 7 12 0x310d672fe6334fe730eda0453f7311d0c98a18a2c699a5ff14a1c4531530f0be2d6078397f079fb8e8d6323f85937cd791431398f18d2503f87ba29887253115fcbc422bfd080c87644bf61d1cc729a1c536d16f1a1b71c8e7d537f13e85c71488a622b0b434e5a40f439b48a588ee7c6d4383a8ad612d080e9d8fe3ec1f875bed14457f4fd11)
(k 7 9 0x749422d0b4f1a5e9cb4811470bc1a0fdc242272d2560536aba3243cda7264a3a840d09e1eb529114665d1832ebdb1392508b8611cbf4b145c910e459307724fd4438ea0c8245d91103))
(br 70
(k 6 11 0x445e9c8395bd888a289a3117c3c47088830e8fd89a1d6427844fc5ba799b0f1a0c6550ea610adf6c55bc68c131429c96e23628a021283129e1634bd39690d)
(k 7 13 0x7f404057d008a1e351405341fd0f07f4dfa2c87f28abf60f1939903d261a64c34129883c0bf495648d454d01a8346a2c980af834836569c220e426b2453e822134d13e8a1e025e029340f107eabe0f145930902f8980876223f60025e5f078e480a46d3f57c943c1313202469ac3a524a0be3e65ead303d0e5e58a288a680f22a1d7ec450f100422955f9303)))
(br 121
(k 7 11 0x1789ac8d232524692f13f07f0bf54f2524642c08ac81f997885811455949031fc5085ce8741991429591d1308a228fecc83c418b48310ea7d998a61d18a28531cc28fe62b31e189643918b48c58d324e46b3f989282c8ccc63c31451d0b2d197c650b243a1609eaa63e1d451901)
(br 133
(br 113
(k 6 9 0x6b94acc6382b5cb27232c8a122f2b03c47d4183bcb1b991f43d8330978830e8ee541de59346d7c1e96e627ef1e02214631e0c50b1e123f09e5a158e9489a04d580a9f1d3b0d)
(k 8 13 0x2f38c114503e6450f12f92818830a72edc835320c44149280fc9c9592ac10fca2d3e1a7a111d5914c29a28a6665a0da27aacbfa9c191e4f3360c18a9999d9060a70a3d278fa28c83d230763d5f2511e4623c3f5c2f056d00b024d2d42f47a096b8a3f606ca507962d6059613d6d51e3f67ab20476ac7992f8be2cb0f41e7ef1e660f4fca68a3a023696416cc8b21d82af83355e7ee5baf1e6613cee323b8e8091f2d45ab))
(br 125
(br 147
(k 7 10 0xbe994799816104c4523bcb02c9a1de5db84f3d0523f24f5ee58c475646b9c6dfb1e090fdc2c35ebc74a44d55874eda438cc46b188fd8330fd7e583a165a38c3593f2ebc74a46b13c876b1d3b01)
(k 8 12 0x1d08a682d452342208988223a9a1e0f596b210a725eebc7968723203e5a728b565b876d61d8d6df291d06b8f8c4ec44c58d2dc0b35d7c1e3be6f228ea784c819fc88a1191503323fa1f234d2348c5af6fc699231392f10d26b234c566d7989ca2858b75935874590624fc5458d1a4d61a56614198598a6b669fd14b262731e5a134462787c3a16de076c442e6c6a3ec0ed8b7a284fab13f244f1d051901))
(k 7 11 0xebe876abe14fc49d5874ed743fa6827acfbf8b7142dab19b4e6218b3e3fc5a78c44b9fe7c7e47634358778b311d08f0584c284782c26bc0bcd312d0318f21462165b7a7203a3202065b6ac450449e1d2cc228a321e0447446859681bab1919a319fe83f23b1a074040bbd390d6905)))))
(br 133
(br 171
(br 149
(k 5 7 0x3610c6d21a09a46c73b05e62c791878c92f0301)
(k 7 11 0x7af8292a84da0940c5c375907a3b2f00c6c1cf7b3a721e83cee3d040d8287659613245c1717c161c3b4f0b2c2718363f60a7a0b9b4cd1e90440cfbbaf436b23e603f832e279041e9cef92e367f62fa1c1b9706d3cef403078cd9f39774fb1d06ba7aede29ac6dc7a08008f63ccb35e3c24e4b40e5dc9e0a323587a723a0081fe6113c0434a15909a26af929966309053b69))
(br 181
(br 163
(k 7 11 0x27a1401166b2069981db720dfc04bdc391de0c788b2d00d8f3320c3a025ee5ee08f81db72781d80e9bfcf800db8e80700c18753ccf0ec423e2ff2a178b5498cc3e7320917ca81c839981a5993d4e5643b4181fb5939018f41)
(br 147
(k 6 9 0x16a76663e2289fa30da83f378f331d0844f4187cca7622996663a021693d0641b283b3327877063e0fc7e49f835e8eac820ce874e4411081f1992f881598f333bab)
(k 7 12 0xbdc47a0af62c1c9fdcf8e94210919671419839647c3910b283b110ca41a295a8464209d874699072a7672b27e108643a18a0242225a444c0999c9d8283683036c12b0614fd186865d820e3e2c87e6e110cc331d073b01c55f3a28140723eacccdf0767d1e1f59399d)))
(br 146
(k 7 11 0x2fe68e866541400904011d953100ad605f4799b6da43714c71a348378f4a9998c632f81901064be54378f0f3f00103e0afa7c1f11bc43e2be36178420043f42169dbb788423e2bf2a01d0f34d829531230105c3133070628233598f3b)
(k 8 13 0x30e0d664cfd3a5ea0c831f103f01830eca9880d9f89fcd15e2cc60c00ff5088ddc04bc0d8f8836eebe9f22085f011f1d93b6301c22a849f0a50f383c0cb9a421e27a874b70ff4383b22669969ea1d4f1ff0b5299181c07897c3fd95df9cec042d3582fb29db48361df34c9008ac6cfce766a2d2a13d5dc3e23677062e0bddc379c802767ea072be4a1929ebe02ae13eccaf003929e7e3b9509ec63b1b0519))))
(br 147
(br 117
(k 8 12 0x2ce4c47e1091a76c63b8bf169f318d30062e34ee9ce70741405c2d75ce02c943bafb282ab90a3182c68c8495735834ae858c60a2e0675eba8d3597a7356358e83a4f5e8f8395b8d783da2dce4d68231a78b73917b82d63a625205a41855e9c89207f664be8f333b4193a3b2487f06ca41af4d63a3f9c7da0e62c02bb4e7052a3a62004c29e1ad7a022c91584746108f8b3b01830995fb4d0be8f9d61331f3d)
(br 113
(k 7 12 0x4782c313f39062721dc6b185f4784216db02d0b8b36e7dacc71b4e0143cc93428253b1ca5d0a67a5c5ec60aae3b8ec2f8bddd8e34645d104321d6b0431a03e23612495e89574ec1910b186bde988025eae86bd78e80ff05e08bdc1e6d7bd31cb04a09cb0945dbd0b053929)
(k 7 9 0xcc125f3d0e46420414a41fb19814f41c87c1d313d59250e46318e347617d5948a724203abe0a0ed34f46b0e81fb1d718fe0ef6e59c9892808720eebeca12828c83b31d386b1d198d06e7621477063253b8c6e25295d17)))
(br 127
(br 161
(k 7 11 0x5203a1e60e762dd8c14b58ecfd4075ac1c6b010b166c63b9d8dc6813d8c45dc4f089fa8005dce65c2780e08583b88a1644a708db82dcbf4443c3a9f2a2789e1fa0561fa22b300f30fdc94f0f1d83e227e79dd8c6cfc1232e1d8f88454f937bbbaf8d2648785b2869078584d971a5560f298f89829d775f2503c721dd7d95561d0157)
(k 7 10 0xe54e12948f413c629bf6c6d38f40e9e8696303f49e05a092a3a1f4e7e2207602632ba69082537017ae058783f60b0902c945c0734876690e4b4bc439450bf564e8ec74dcf41d876290f171b78a4e8782f0f3b37a75d))
(br 149
(k 6 9 0x191c1f070392d308069a0e6223ce9be4f0ee323174dbe5a760520f9a0bc7dd1f6e1de080f02d1f1423994650b07ef8e478fed392d3101)
(br 125
(k 6 10 0x4d170029a538b988079bb080608b492f1ed3b4cce4c40643dbc76310721981858161e522eba00107bb8caf89a1141d84228c809e80f370061613ca43c5d741dd38c1e93d319d)
(k 7 12 0x29c63539dc688b390e495b16303c0fb75981e034e6200594452dc641f74cb1878b71901cb70d8ca9c0fd914bcbe00456ca0f99636fb4fd066842643facbce00832720393122321e6e7e2846421727b564620a183ed14216327e2e18b9614f383c7a6e170923e325996611030366e2e94e283a1e8465c1b6f8f892e1b08bb8f8df3d06c05ef86c7c41177b7833f9d47)))))))
(br 157
(br 146
(br 117
(k 7 12 0x1225a858b81a6e23c8c0d916127434898dc1402c688f05e28c4a5462d46e3f60523d85ac362418b08266d1b8283a51170c237290d3b1453240af8316f03452519897ac7821f0c311487bb68b8b78d0fdcb269290d0b330c18f6118a740be74dc1402cc6dc311906d1e0b29170f)
(k 7 12 0x55e90c6242a898663b32d5494a5640914819e902cd752968485a0b29db1d2625f77683f70b02f6ca4cc23e8c0ce3cb4c416d61f99821e20b4c63c290ba50a28f3f30bd40a1e20bc58918ae662c68362d0b9af410b2955690cb30c48cc341ed46534a3b5911b8a2fe48a30944869b6a32258edbc52928d642271674e3128cca43c141d162291d878af8be8f330ec0f1290f1737))
(br 170
(k 8 12 0x1460e19d3c8f6929590c219003e707b09b94929d210c0c440226f4a769cac9488f5919845591981988330703307b7066065265e29bcea382dab0a4228eaa1461d34838c8390f14507651ce9e85e2f9987e65191265ede0878b48c900c457a6d8ddcb05469e526e0a74823da74846dc41838c832566dc49a1897670b91115514625088163e6061182c2d4945aec888581a091e03059987e647872861e20b692917)
(br 178
(br 171
(k 7 10 0xa510b477c10f105c0ba8878181e06f3a720f770197805078375fdbdc10c20f252300f8b6099c944393f06f40c4eb0694bdc51dc3e27636be164bc43b1644933092667ee0e248d3c125690d0065a8cf06f46bad40cc90f25170b)
(k 7 9 0xe3a5641307310dc629b9220b07679d0be18862ce74f6819788b86e0701cc4e9091255f05838b84eafa8cdc06ebe1e64aa30705076ab0162c30c1f4b4906e917eac5c1b5ba446ba3070d19))
(br 202
(br 82
(k 7 10 0xc828787e2959032a66491c4427acc475f111f5c9422522e4e80f2840c64146f1d81e1981948b838521ce299d95494a564890485309190d7093b04f5aff3baf07ee4a09db2969066492c96a3f6929070d)
(k 8 11 0x1460a01452d21a0e7190d69db09d3da3149980a1700e321b81c6bedb494869d847c281e3961482b48053486802a1dc80ace0b9a63c3c6ad5401ac9540d3d05c0f9d01a0aab1a0445c0d3d03555cc078395420dbc766e20dbc760e2e0ecdc29a78ec1c14558b829c287893eda40e1a320873b675902e1e460ec1e6e1701566c936c35a43c423e48768b11ee59c078bf4bd45c6617a112f5175103295f))
(br 194
(k 7 10 0x7a5e20b8883f2858674398e434f41c1124849430342f1e5ee1b85c178f2319c679f06226c91b85d0c0ca41e9553e4558f1181a291a42e721543dc34868d20a3e6860b9541894833073d0d8f2d0902908aca3859029f83889658fdca45b9f8b27219924315929072246b8e99c241fbaf424c94935c94a5a43411142596488aa803bd0e4b26bad40c1e4a1129170b)
(br 210
(k 8 10 0x7e1e205dcc7e065500e1a2ac310761cd01ae601d84373083c154c946435cbd4d7cb13c4fb7701a180f771641e471e4a05c6e8f7703c8c932181de94837590646e0a03f661198e8386869115840d590343f59029b87881d590381a18309641c8c07068d21c8eac878c79e8250a4356432512d72529691ccaa1901f3288cc0c94a45c9d04a2e3205c662cc7de85919868063317252907eb20c46414a1198391d590d3d070b)
(k 5 9 0x39018969c828331c83869e8170b034278bd40734d7869d8df69392d29052392d55)))))))
(br 161
(br 117
(br 130
(k 7 11 0x1140c285442d21292dc03530a27e6031b9d6104429188447212b78e839179182ca11c9bc5e06a21bc6e0c5ca11483fa114888a1228a1770a46d44fcc1483f742a2062d130108f3f31fb04fe71fb1ec5cdc1081ffcf421979c7ec32a88b8187a334c71c28d3cf67453a8d5f9d842d0c71a1c9eafb877633b010d)
(br 146
(k 7 10 0x62518285b82c68c2621a0a414309886e0a1a068529e62b80ac1297748afb581b0d034a328e382fd289948d7c1401ac2be4662c6008c292650b8c6029ef04b9378ac6d44247942b1b3fb1d0c2015316989d8136105226021225e6f1d0a4de0597a88b8919d0ac8a05978e85e6e7d050f)
(br 170
(k 6 10 0x27427946628a05b48284f08a3a2289ebe4b2e5bd782b7839090f59a165a19e5c4293c16340f57b0144f23c443cc67f222f80f161874040280af8780a028bf48abe06831b)
(br 178
(br 82
(k 7 11 0x27a76bf3e448b2d06c27979c580d9f9b2c88f88068e43c45fe3f36505c0a4a418e42901f9e1ccbc89f9809fd80639036a60205ebc014ecbc8802c30c5bd4bfa0183e7704dd03c14399d8b77006835fb07b8569d1061ee363ba5d0716ca0685c0a4a4594c4bc58ffedc3b910167)
(k 8 11 0x1421d288c38b3177204fa3e818a6c11021e2038b03c6205637709a2e4581f2ecf220212e062741b2f22ce149ec0f9d20c721a18df415de8c2522c042509a4a651f122d2ece0609f179e1ce4a57b29fd93a0d679791274054ec58911949a1e22e611949731b7b81e28631b08292807937043c522268c7268788fb8280bb863196465c55d089a024eb2e7802ab328f880280b7b87b18c15bdc0c1de0878bb8f605671b5f))
(br 186
(k 6 10 0x1222319e1fb3c8800b08fe8c21281017e8280b7b8d918053fc8bf46c1fb095840a1743035f0921a30a048ced1f8142e67124c5dc3f3385c03335dcc6540bc89424903432f)
(k 7 10 0x14c532f70fc2680c790ddc01f02ef363081e2031e461fa553612a18183d3f910030519f4ca42d1d80ad32901e5e0303c054cc49d0282e0c484040a1e669d8e4fc2c08e3d86089227e1e27605fa768301405010f230d276008781b061e20b994418b815fc45fa0fd840a418ba181af84e8b8760a1da0c06340500811010f4182e05033f0b1b))))))
(br 127
(br 113
(k 7 12 0x5163588bc22a88525f4e3ba9d620ec1e39c1570f102f8b08b1ac417c5ab81b4e2182186b1b7984c894e36e9c24b464b643c4113a434bd40238e9e4db318c35145f0789d2290486ed8d811551c8891492897250e62d5c551b052d655a70d0b)
(br 109
(k 7 12 0x111b5103588488649f995bb9295615b24fcc05455c1f8893c9100a8d3808c45dd8c29d14ac05fa7eeec6b111950522b77244574e08cac28bb9480ab9785344ba4b111950ef83362469c6f27aac5202ae2ad4d662cc9f93d22746d9143f724fc444f291b5f017e9fb85fac9d98917892844452c444514e94808178c7e8f4bf4460eb682564992bea7eea2096cc5739452b0b)
(br 111
(k 7 11 0x39558a41c958a42c550a226075b70caa1212876291322af8d8b7550184888aa8e514551c8ed88523b04b66b729922531155a709151074ca1672035714ea228914bc5f1b03f3512b07e5e510ca7ebe2219dbcc26441b8ee8a278ac132a3eab978652109a224084a2af918cb5f1f4bc5129196be2f110363)
(k 6 9 0xb0a422be4a0653839c7090e4bc29128e57cdc110942206148ad12c23a448ca12b081a880e43c55c51631f30b31d9543c46c24250725fa63a29b836b1655fab))))
(br 147
(k 8 11 0x15c3e4a1940c1cbd9b8caab30a890eab10f1a6e08e1d847401b19461b570cac23f062e1d9bac60f442ca4198c94c42f85a16095592aa81485c39560319612290b2503d45dd651f01025550f10a46239a2456aa162ac2b0b14c25546cdb0b5ac2d44801256b3113631730acfa15bfa9aad3829ddcfcd445e5f0ec6239cbc42b0ff28c5dec3c4b31945c0216ae2f8aa65158aac732c5c88ca1946d4f3206cad4ea22f3f36369)
(k 7 12 0xae5e09130ae5e2a8484a135f610aa12fa0fa36aa160211e5f2d4bc4c0411170f083133f3081f110ec9ea21130102883c47cc125626238120b2b111707f7403e122602170023fba5aca0524ac20a5851c9d128212f1304d6f0bd844ca417b18523e3182636de220220d4c2f87c16a712095bfa46f2907e5ea0b0c58c511f111703))))
(br 163
(br 182
(br 146
(k 7 11 0x12ac9a50c2c89e483f4607d0c19bd8863c19866f71e1fa30714c42187361f09053c514ac8760f1e26020a6aa36c8b1e3e3a63ccc53255903e260f928088f05998309fbc782c7c1c4782fa48d398160ffe9db23c1603c63c171205a7f6e9402c48255f7450a612e9db6b04f73292bce67f5355690d)
(br 130
(k 7 11 0x8f058a3070078f1301ed01bd20088e92a611e0b255902c04012ca49caa803d6494590775c0464aca4c7811dc838480c46892f71600801258b01a0125493fb0b20f2511a1d6d010b2012549b911c1a03892b2f60390de8594801031b61a0063c4d6445198661d0d073d)
(br 90
(k 7 11 0x18f072021614807010dc85d7b49486827d83972471e14cccaa16026681716034171652016d35e02da62d542f301b1e7f67a728200e69290d1ae8c02d587a650295e00f14305d787faa86b49c8aa00b02653f90cb4fb07886c78ca692a95e29210b39019f)
(k 7 10 0x305382394780c3914639078f3f9b100c722106907e0a98922539550e46e879a40d07c13d0e4a10668e9205ed4170f250308159252f4920e18a39c1bd15495a434a4211e8079e8d2ab8222d9d054c329a443da1a71456aa72018da0ea3495541a704840fdda4db5e82724694c421347ee17411d0f29010b))))
(br 147
(br 146
(k 7 10 0x11e66460f624ca0a50466a64ab206646261186b290cd4c2c940417948a28f893051260aa878844b9db87f8b53148422ab997994a748aa2b44a9ca9fd85b49328f1783c41f0a43f6661613c42c6890421d611f1323f68147814ed3f7332307)
(br 111
(k 7 10 0x4c1cf6838943367c5226298a494745701246c6420e5a40267c744c1f04856164a1cc3b6e07edc7da7239b1838065adb8e41783b190afb82285b483f6cb250e40704b1908288f3912a3d0f4a4743914908038e884e42f040716ecf0639570f1)
(k 7 11 0x5e80fb9af5644c18e25649405309410af05cc2da40c61f490eac8981e224af42da4c12098c630482e2d4603a6b0b412b8163f7a0e0b8d231a7905642f42f04823a18da48494a4318063e00c7c890b25591fdda0f50c23e4110704c6e6528e42f71f19a7f61fd97ba08398fb17b8050b4f3c11d073d)))
(br 177
(br 119
(k 7 12 0x1495c071f01e9c2f4bdc749e773055c9b60865478082dd15ff3d1eef2b4e1e247832c5a058d7c121f2315452410a55c291f28c4a28512658b3b41b181825c100f8e0f410573a1147002da0e4ac2282448af0554c1023af8a79b68941e825201e0e5eb31ca411101a70b)
(k 7 11 0x3e08aa6301e9c0047455bd0b2b98c01e741ea1682ce8a4a853ca33ab82f41d1e74015e8ee080f53d0070b01cea3a098d4e7e1a44131ac9788f04a7eea20217acd38bdc008e95c34cd8011d34ca89b4a87bbd3878812958cc3c0f6d4cbc94797ac85f4fd3285f04ca95e0422d3c780918251d20852ae124ed06c61988a99591f0313))
(br 127
(k 7 12 0x80e318e405948418c048444a7018d217b20862043cd217627aa70f4c67e2bac440b24122baf80918c13d0c9214e8744a1e0216ce8a5381d012f03d2f73be0852ae095cf6087bbd387882f0f011255f19424048c00978c60943c0e0e80e0af818986d12994e40e0e554a305d3bf8c12905ea307a77717)
(br 187
(k 8 12 0x9a4a008397b2b1723c293b4acbc5ee5387885e01124a48c4c7696252768a41363772f3048f08d1d396276ac461008a57f04950218f0fc1a70f10651726a3c2602099631e5219821c14d35c66478089d3919ae1c99a9c332685ca45b8a45c042c1c008380108a38451f128cc1d3403c044a5207170020088b1849088058cbc008a70429575f04401039791401c901c2201991f1303)
(k 7 12 0x3197a9c1f2f70031e672bac4a3a70f103307adba8cf413a701e5e33af962a78f0123001e5e07a2bd8bd39ae334705c0f508a7e823422101b71c8587e1326816661702e222107ecbe1f130103))))))
(br 165
(br 147
(br 186
(k 6 9 0x10f8658380978120ac123f2763482f2b33c24cb070173910beb2328a40e2f13e424048c00978ba40129004655f03b7d012f0703)
(br 181
(k 6 9 0x5a1d0117a0b1dc108a0e0e9db06b21da0c3fb0bdd232e851d011f047a647c4d6400f2cca3e0b08c16120227417898ec285ef7a6b0741)
(br 151
(k 7 12 0x942e01d248f89de8428912fe582f047482e64ab20af45cb731043e3a059c620e5b98148f81613963a4a0202dcc66c880f1af0ff07ef5e165a0c5af732bcb42bcb716f42f04014b42410b5f723a05c575ee6bd0b4169)
(k 7 12 0xcccb3eb48482be14b4250405b963f6b23e15f0a827e1a44c0bdef66c492d1f09b133dde82c8047492267b1f05e0839809ce05250bfa3be7bd1341027160b40505a0c58082d0525519162d0f71ee5fd77bd5729))))
(br 127
(k 7 14 0x1044c20817c3fdde755d626e1703b82570225e0941131a4265a5206669132d608262d41589e834858d2125a34b04822660904251acf61d34de8c51d3488d88baa8024ccd2f66e018b80917122821440412ee26762163)
(br 151
(k 6 10 0x2e0b43c0164a5e25a12898080b25008445c0c0ac2282631245e8ea9815a4b987a3b223e2609a1c1623a4494410a6c6f4b111172f48f2297a2e1602c048f059291e13491f2d59)
(k 7 12 0x587cb434969ccae1f1cd8cfdec16f685a7a08d240feb8e8b4a44c0520e7e423985ab22c8b25a520182dcb1f5a4660e18c3f320be447ed64ec4c04009b81663eb27b22273a04564de2cce824c099f016f133df680bcee444c29978de0637ac4113b917b63074092d2917))))
(br 158
(br 147
(k 6 9 0x24a12a08e9251b551e80103818025f1b630bc0d9e8fd182b3d0a1532b0118c5f1b05b496e6318c0b1b3d073f)
(k 7 12 0xb7473d8633f1104773010131b3f115509d4737008abd20058da39fac9540fd7c6c1602220600b02e84046c5180b1b3d597b109f8269be10b7c442d9e347e06cfc05c681b4d00542167f6e0fd1a387e19c0b3fb7518d9ece8382e2c8f410d3c5d8c6306cf42ef6213f00e0a1010b1be53f00f88da39f9ece80f86c044c6317c16362e00c168200d7c170b1b3f5553))
(br 155
(br 171
(br 147
(k 6 9 0x4a16a1d613d028fca51840f3a5017153e341c2b87881fb70acc23a2256ac2a232e84c2920e5b8745a8bd2fcb1f495913)
(k 8 12 0x1020f05c4634278e844fc2f8e83f6ea316f42512f8189808808c2358440c5c942086c448d088b8780f0891ac22e01806669a0e01e9e28d5c1983e9d3ddc5f6f81e60f4f1b8d0f42f0f2c40c44dc0e87888c41030b20f0197a86e2b8797bb81f32f9b80c6c4c142380e0a0288c064f1542c3c5c3d0381e462b8187a1107829b810437722217236220a1e1e87a068e2081bc5016f80f1bb91840f4fc1073f53))
(br 169
(br 147
(k 6 9 0x122123963e9e0e3346c76002614f071f3d0cb0ff26e285c020299ac55b816674a3b003960b1f07a7)
(br 117
(k 7 11 0x14d8a910ec3fbe0787d3c0848a161e1f116716e132781e0b67a504c284077cb79b079f8f8453f04c6e660442ca13f010220145284cd37151c518d81b133b0c2263e7a05cc20ccdc16dc23c3c3eef4601a7)
(k 7 10 0x22659280845470bc44a11016e841111d80dafa3e29bc8ac81e47045426b108fe08a283cfc040107a4f5f2095d1cdc53cd8034593065453e80858aaa70f17532aca70f122821b077c5a35bd39b8df55016221e13edc42114d03cfc030cb45110f370105)))
(k 4 7 0x788a39556462a3838c51105)))
(br 170
(k 7 13 0x630edec3b0798cfc0e87b4f0ea2b387b455090cfc4782c7cc7b49a18baa8030a4041da840644fc1c0014f02e371434e68d89e1d915567022aa92808551d155144ab21543c416d29a1e8d3da29370578d9496e911d5517074148792a7a9e910674f0042c3c1d031b3f05)
(k 7 11 0xf5002762e29c820246008822e060ecfc2680f2f51349d8b8382aa18ddcc1fb49d83f0b9d85837731dced8c11886061b85c861d9563e44bc1d954fc129db385a08aa3f1dc451b17a7590c64200f25131f8081b293f85f77ed1dcc51b4f37a705)))))))))
(br 108
(br 151
(br 162
(br 186
(k 7 9 0x7e37321faf83b888b866db8453c9940bb899d89727bc82625c4d7c1713c4c2656c412664be09896fcee06588b197d313e1429a7aa5c4f5cf1b13502ee8a17d32fa4ca68cf69090519)
(k 7 12 0x5885d0e00899c66be59281893268788fb90e04cd20205ec4464c22c3a4c78692b07f43e16bcf18229b320fe88a870342666be0cc1406c4ec5145a1234c4c45126bc456b08de88d03f4e614b4098624a5aef1e02cc6cfd1464d40d21c6494290b75904a228a1fa346dccec45914cccec0793514644c0d033b7b116e66762646a784d049fa89a091b19051f181))
(br 170
(k 7 12 0x2e8788b44e21818090050ebe0496e32704450c3c4142dd76e4b460a19384a218da3300515e42466ca80f4ff307646d7c08bd8020d8889802138892df81b3869a557dfc27848f243976f094864ec602686218788285cb059c2cc647c4d15cb059c7d4146c479ff968044c41e7bd76d01e3e70e03e35127b332781)
(br 130
(k 6 11 0x3d87e135310cb4008228e80ac8e44c310498b2d39250d00103402b26d311c804a2808c898322d0e434940c6b8e7c64a004e5871fd0694dd90f11f738c22899a4ac694d9927)
(br 186
(k 7 12 0x4c15a890c64191b050531312988128927211976f731ec3f0b88894298b8fd7e0c7701e1a8440f01731b024250ff436f0122e2882a98c81825a10b20e6368af60f34a6cc832390b98f92347c45e70636a2044d2259904abe209724fcd450c0cc1e6d04494c4ec4315272a2e62187212e4992a90151197927)
(br 90
(k 6 9 0x23452ce5a2fc8af214a359c37bca881829a296653050fec3f671bd440c643d05b1a0a068320a017241a1e2094269febf035108a3ea10f1a191f505815d1b)
(k 7 10 0xba067343604810860a065dc3544fcc1775e052603ea4ff4581430f101f5e5d72812a1988659c1f99fca88183d868870b82c681e7b3f8300a3d6704429069280a170a4940c14929f9a8873b70cecce30d03c0b0f02ba438814343868143e9bc1f2ce0081f42250044ade455103191b))))))
(br 161
(br 162
(br 186
(k 7 11 0x4d1da776501bbf034d353f0066a14acc0484090245c81136640dc3af80645090113204773c87626c6cf844ec8014d1f51f13b8454dcf1b9912e570013b1f13b8db2af8278f8a5d9e77790fc008fa8f89dc0f9cf1b0905)
(k 7 11 0x4c042e058905c0a114d030011f0f11f724c454d8f0ac3554b28ca0a158c1689eb28083b1b4d9901e4a41868d40ed867402260fe43e43909050039609a68e50632b2c9a6a5b8fc098dd98b3210848a26021e17b96e85083af3fd13f50267c5c9a96676831b051f181))
(br 112
(k 7 13 0x9a3281ea1fa2a68dcc80089b78720a0810177059b014de02a28da894202a8a1800ccf190c3783fc5d520523137dab244c0454b26bcde649926d01451b4e41545e44d2180a0ffe968c4380c4c0f36934c9030501034891840cc4610f17c592893698464b78e40c1495455c04a02ce630318d0c07c3c0d889a7180861394061c4d01ea9bb21e23ee04ff45016503d4016f4d991f)
(br 102
(br 86
(br 178
(k 7 11 0x344fd53f4a1ff8631b3fbcf0c63192b7809f393c27bc92b7c584a1bc046f253f3a518c6c050351456cf2e02803d3e70c143f579a304cb5052783fc37898fa5f0fd5e4170c040780d1fb1f5c34903cc21f980ff3f31870c7cc3f579052577)
(k 7 11 0xa00a28e4def20c23d3f33f9c102276088d43e82809f942010260225616f0d5140500a7e6a013010f16f724f0c0fae5936fdbc3545091b06a451b014bb80984188fddcac4d4c0118494121f50244b7e0f2122e61077799f00f1f314bb8532e360226de1dcfc773b012ee7200f3e8f73cfc6c5f15a80225c30953c7af25604c6c79096f0563))
(br 186
(k 6 9 0x83b1480d79146c170210913015301199124237e0d4277e129a08a122602de08743321b70c2409be80932a7f8867dd9895f05)
(k 7 10 0x25b7e049891435e1fb01b5bf5709a38c7f406fc1b5f32c01452fafcbf00515e4279411406643293404010ac14f36219406a2a6808fdf83e87828ca7d015fd9114135b2028b320028a3e9f08a9fe3603f65fb0f980a2bc8482e050453eecab81e09c9841beec828d80af8c20505c2b057f0880f5e6d43fc61172c24040d40a37620d8487e6f1f4dbf67)))
(br 182
(k 6 8 0x126d6250c8b81206c4c34f86ace05e6b9351b04d350702cfc08481201ea023ee4304b28610f13f86554ecc281203878a691e09010d1f)
(br 62
(k 7 11 0x42ccf46d9c54abc0889a90bae843c158832afc08a93951570c96f4d09a26023e0781f6f4d07f642687c09446c1c0776f98143c15882b2dce407b09340439a33ca8ab96621a7f856a2811443c024a4056e409dc3e366762057e0c6c1440e0906360158faa192c082ba51da0c72a207c4ec1f113451b540c5c18dab865012a4650108a369bb2309fc1eb28081ea454d671f0d)
(br 52
(k 7 13 0x815887c089fca045f0d401518384aa30d25c2b2527e8c15455c3e00892a981002be00985441c40a180230d924ac208894ac8618427e7959285993d15847693f3cac05e54430d14052644b288125435f056377102ca0cabfca1957e0441a2a8868860058d7c4310d7e046117dbc0d4551071b)
(br 202
(k 7 11 0x599a8b3352a407a8f9884054d940051476ce0d5154483194ee0434078096f4d670129a2fc381202c61a82101438789a010be870ec7020a4041a07b781a8aa20e2057c00cca685a8459c32b7c83dd8d7c2a5157e050c350026b020da451b49a423e297b3114058c240a5b41492ad5840436986c202096f2ccae598c683013f4512f66010260f01572b5105)
(k 7 10 0x870d0f70e430732c087f0432af99c43aa5940bc4f6cb52038be450d2543810021592868023d9283a8ab9ba04a1c0481a90c24d6f05c1eb0e3d8d55272102be510f14412624d010763))))))))
(br 111
(br 162
(br 186
(k 6 10 0xf2125f11ab7d3081048f887e9dc8272761dc27cc89ebe367e0fd7c0245c9e627693cfde6c44f93209311704d07078b9f8d11f1279dc822676220a443af932334363e2beca033b1321)
(k 7 10 0x4d347ccf2061f71ae5201c8a9a873d8f044728d04ca407c378c13074421aca08a69ecc84a1c8687e220733e6213c6908438cce44a1a09c1a62421d87417f5c3c844ca45f06d8220ca9fd92a16c7e99062d9f0fc252348434129c8844aa089a652109c898f333b131f13d81))
(br 163
(br 186
(k 6 10 0x980f510838fa82eb110812df8cc05513b108096fb11303066263288af207a8fcc833135127)
(br 196
(k 7 12 0x2d0136f068b5e40c0f103b2a07820195201e343a3d2e54cb407dd966421085b46f33512701145d908a3e612024941d13bf14c52a206f28200aa25f0f1026218141938b41304efc1f15f0357009136f04a064e012f28fb92db1)
(br 171
(k 6 10 0x3405069f9809b783814570f8687882e048dea22612884340cd70fba6433811bc0d39512b8e51d1f589381f71f11e091f8b7286657588829f09812d)
(k 7 10 0x513068262b826de0e2f82414211c86bb82e17f9489d90fdd1202e5a88981fb070989457210d03014421ff81b1672084dea2aeb1099e325098f938422c4133e725a0f8b10507c343c4029f8d928bf94c4c090947c340c994080d031ca8ac4e30fb89b323e4e0e62d6227e04248f07dc1316e51f2d3d))))
(br 165
(k 7 11 0x9834105444c0c055887c9c02562273e5a0a206591310e208eac44c142075c12265a0f83e5f04c580541112e31fb08d773bcb57510128257810d2900fd440d043e1a2083f161dcf80ec58f86969e805130b16f130310732510873b51132763)
(k 8 12 0x1f89c149646c00d9c6cfc1431ac8633f0fc9a760e06d3d620a0c67e42192a27d13269d8cf6206288438fba84ec7d624f1a0821e7e04d1f3d070d02ac4571f98069499d5d62068f8789160ff28aea213d056251a2d5d9c0c03198521eb12b87a0f267940fb87b38f93c6ce85f0703e81c6b39281707c9e3431829f888278d1ca67052b8051b633f2115c1e838ce57213f0d83))))
(br 101
(k 8 12 0xc566030b4e40660e6e93c7c0d88ddd9478f8ba0f107c355d1c9680a061203313310e4d4448d472120b02962586b8fec8789621f35d2e3c0b41ba55d01b3848392d1395c2e9685d31deccc9ec4134b02e0e1b0620e1c829680a961302102ba39270941711030170f105c0c81275d5700a1e20309512920405c1fbd8c4720a3e60444a62f2060887a624ea20e41c360280af2061e47626204d41305214b0963)
(br 86
(br 112
(k 5 7 0x66030ba66724a6300f251dae831079290803259d57)
(k 8 12 0x102410955c390704c22ce4241c19c0904ae4a1a06bae0d035cc0145e1c170389434ed746c11eef821b5f0116f7904ac23364af8e41c09a081381088ae308ac4c95dc14772095c1aebe3e276361a7e602834360282538c4b3a721aae1e21241c2630928260bb9ae8442505c440222e0a1e251841a273a09882089cc6ce317c43d0eae2eba5ea098953a5602b882f21e4a0a260ae20bc87829745c41124d725570d3903))
(k 6 10 0xf0841c0701f0f104898196807348480e3e1a098071f0d9d1bc00c6ec414440386807cec0899ae1ac08090363214b))))))
(br 192
(br 161
(br 146
(br 123
(k 7 10 0x225740a0702c1a09b1e1785a59f8078f0868a072f09d89039785816b32a8fe6575240ab121e0780af81e64808589a1ff1740e7a1841c021f80e33a2ab9b828113f0ce0aae1e5e23c0a1e550221e7f324627d1416075b414e61b99aa339e380b490ecde642141d8405379d5d01d9545124da166502d74229b9b43c82db404329b4bf4be2e369053f09)
(br 117
(k 6 10 0x570d1ec1a10c1dd7e5a65e46ae0ac60282f1f728817ab8291926743c4a97856165fa1842c3004c37e120093c050043c843a464f8ae5e6a2549841d01493b)
(br 111
(k 7 11 0xa20789f2ff03cbe240f2b2304c8791824144ddf8145127014738158c23120bc8447979a88743c8cec4c27036d987e49f8e120a09814ec01ee1651270994f0523110f3f0e61a36829240f04d03c0a572a5e3ee4383edf9783a45c32b0b28938732526c25a7878983a53052355)
(k 7 13 0x1eea40eefc245ce70b8ec3415c7dcd3b615cbfc1e991d2ae5e460887712860772abedb09050340452f4cd991d48452f270506d051ca02874932a5e264e7602c2b979182878690d0280d016cce752460b43685cd2451f9599cf0c2c10b7e17623b8ee86c6299cf9404ecc227e0147e54c4973952f27552b))))
(br 186
(br 86
(br 117
(k 6 10 0xc3014fcc0c28dec0fb9382bb87b1e8688f91b3fcf0c2992707a7b3f30c140e5de43b68d9e46cbcf80d9705e60acf0165c0492ae089250cbc67cd81a00c5deccf057909)
(k 7 11 0x120a0281f517829184b8fa88c140297f87d45e4f1224c142f27111263c9182848083b899186384966ca697b0d30c1f50f194115e48d86135212e3eb261784f5cf792301052b0d40a0b8162427ddc93971717e369b015e4042425cfcc3498b898ee005ce5d5409c98f3863c92e3ea1e16af2463f30fccf79c301052b0ee37d08846a173f25ceeaa1e9ca773f051103))
(br 66
(br 174
(k 5 8 0x8c7c43f770f60e051380e5c0f5028344f3e0181a4601cb80d237757)
(br 196
(k 6 11 0x27e6cf84f5669a4421f95d3dff466a79ffe78110f727c247c410c3dc9c0108918b38d1f81425dc6d828862b93f6c1c09e7e0f7e06468f44689a8907ab8fb8084f3f112797)
(k 7 11 0x2a86a0d0ac14f40d2aa483f051104e235525c7709c0e0fc82cbca9f95c0400c4602ae0d5250c7d435047520766848115347dc9c658429b7e0600b16ae460246a54074334d2e8b574900f03028924f275509c678189c0b2a02a19f88e48c2430048c0127024f6110302b958fb93822460dc02460fc44024e0489a22077eee04d6f3185e4860e12276917)))
(br 90
(br 36
(k 7 13 0x4fb9402e8ae40701a05374503499056901c07860bf660a0d9300c0e921a46e1a01ade69a0e0b81df9fdcb8548069b7e3643007865f0068e05c0d36fd3e41b1197e06ce08abec31e48d7f520680d247d47c46504f89a934868210dcda9f526905018f2c30033f4dbf07cf)
(k 7 10 0x92461a64d7c170281c1703c30043ea4c048c691bcc1fa26c7c4849b7701650fa27cb2808ca00b79a68386504f2c041bcf73e3e22e077e12e1f1bf6508cd2119964d03bf01f3b919a7eee3ee1a8f7121f8083f4b01a6dfb2e78010301a0537014ca023ee00918fa8b39709f9e773ff0079e0281c7dc46ffa0281c06231f1679f7))
(br 102
(k 6 9 0x176c050385c4501237907f9e679fc81789046424501790142e5091492023e7322280242be00e9a7e01c229a0563e69aee2e12646a107cd344c04269291c1165f2404111755bf)
(k 7 11 0xfb8028d5e6250c119a80a6e070052ff93057051fd0ce9e02bb8671f1210f723015f0041380c4805fa0af24632846f24e02220028a46248229a1dd5426021a48b1208cbf48a02f24e560046c8632810879180bc838009546cee761663e2971b8d19f2a0ac6a011f11b3f4b99)))))
(br 86
(br 178
(k 7 10 0xda2c519fa8061cd1cf8039f0025fec32744e8170c3c0cfd403804bfc0097f80efc3513a050f03c32f38b7701b122b0009786b581a9d39070010501d270cd4390fc3f44f9f1bddb164e805c38b772ccd635670397)
(k 7 10 0x5502839050119493051e48cd401634d476390702ef206328440207045360624b6c079241c025fe00e184925c4554970fcd860e3b889f8185e082b03e18e63f0aae63f9724d7ec31f9f28e66704f7ff67cf07f6cfcabe0601405015500a9f6233519c3fcf126f2c30177304402073f3fbbfe503091b))
(br 66
(br 178
(k 7 10 0x6e9ba35c90031a8fa8f8986ee00c436da7f8f8986ef93160180a464900c0ec1c148d9c4900b7e772fc7c403dfb381cb8920eefc0c4f3380a0f1f100b6a029bd3a1eee47160207e6a4627e747e0607c4ce072e05e66a460377a3)
(br 170
(k 7 11 0x2186a061460a6ad20fc44dfea30fd03583e6a8c07e9a69e0a227ea2bc141608a18154ac7ddac2a88ed9399a1a804050083a780fd3f2a8881cbb380509138675503007a59aaa85c07e5543f45507a7b39ba6e8ac258180869008584aa8ee6864bb4ac0ea781828229aa482e0605c0c0f30753c047f07514ac9c0e9583a060aaa2206a0f2303d76c1c0a270b94f9d03a39f)
(k 7 11 0xe602c071a1119cf79439014ba6a0281d192a4300e0e959e8440205c037e060181d242f049501a3b40a7ea5f9242cd402c24926a2780aac6cb849350166a7e391f10171101f9a03a02465511773b01d355510a2a8753e5c047a05e70a6a13c04740317cd8d9f4b)))
(br 196
(br 178
(k 6 9 0x1dd2e218013f54b87c8fe80f98901eaf23015f0ec3b8b518975f012ff056074f047038043f6746a8a2381c8b4b8b81401e743f4073b01bf03)
(k 7 12 0x97e51ae8c4bafe080fefcd4241f88874039f8453c0c0383e2024601d3c239f888192e0286a08a9e0206bfa1ed3c1cfc1a9f9540fefc041444253fc6c02c8c11931741f8453c1424d41104aa8560708c04070440411890f715413c3ccfd41b806fe5c1425ac5527c9d37b365dac25c3f4fcaa2228d9a2a88cf8566dafc1c5511974f03b1))
(k 7 10 0xc980246ee2d3b04f37052a8ed653525c76cbc28971d4f018d0920e010043d8601c140b0145e60b23012ff0ee3b87ce80b0f076037e0a06ae00206360b154061341c850151801a6876037eca7f61a401bf65000d561474fee3435a39f09e5))))))
(br 146
(br 162
(br 175
(k 6 9 0x1541a03c8c01091313211c2cbd244702d1ed21206b1e921a9186287654bf6c02ca849bae81e470b814ed1d954230f0119402079180eca972831e926a6d88c119aa54358f093711)
(k 7 13 0x4e8d6371bcd57409d992eb9002160b8ac27dc8084cf8eaa8069181a123a1105c170465e4e85938389f01f72d34fcc92a5e4602ed92a47cf849bae9b603a5e254bc34dc0e089340e8881ffc50e9087809183323d841cb947a548f9f0109133b))
(br 157
(br 123
(k 7 11 0x3a9d8f11f324e979186f9f47848854fc782c2c88a1e372f230374744f3833a28dc7f5733e0dc2e1bb9d9e5c67c12f43067430d27e170b9702e377947892173e136204432b4849f84cc4a48651a5329d89492c858b27a1a4c8c53d430bd462b9c7e5e7a0fcbc3c8ce7116744c9e93e8fe72f5093773)
(k 7 13 0x780ff3b7bc5a936c54e2c48680430487fa253c140f47c59d05c07ea782844eec40363d240f2313a66120058923e2ce8376e8c068e8de4707ce93a1ed7dc178287e9dd88d707ce8c23b0d7307))
(k 6 9 0x399d201e5e4e562607026462182c358f49023249d8983807859786e120bcdd0c149d004ecf6014bc31979582f0f013f1861603ef2e0b0cf2ec1432f2b552711)))
(br 151
(br 162
(k 7 11 0x13c06344988c044c80c3305fe16d3262301392d02256138340ec983a4626027637c74418d00211413b017124d44f018d1d0111303249d84f074fef34130e8080e829389e00846b23a260480c5c46c67cbc278089e22098122e4f9f16e2604602591308c560317113b63)
(br 170
(k 7 11 0x4e0213977340e93d640ed672409e7f606b23a260048c062e02397792b0742e064e220245c4b93827230480e7c2717e4e2f8bc5c0d0c458c1306909355d0020a27c4b97a78972f1d2349ac801d97237fb01159793859165143f469cf805dfed15a71b2e9e01fa8b2e9f1d031167)
(k 7 13 0x451c26164445c8922436922c83c2e2202da46917093501e0785e9216348681e0a2484564d404c3a246a2c86a4fa78b841173b110309c270492827410f1cc319384117593b11018d0562142c04b439808ac03130690a5a821cf04015be853fb5c8e9cd04034f4742703411e2d049c05ce7cbc01b2ee78204e749f7341510b2261040c5c2495938492b0d6339)))
(br 121
(br 155
(k 7 13 0x1f0dcae9623472821a80ec401a48f872c50fa8fb4038fc7cf42ed1a3426c680627a3ed0e54601c4c7cf67c1b89ce4961241c4e2081c6c59780f1c9380d87c7c4fc4e0e0d5cc76899c88220c5a7e340d440951835018586c030900c7e3794018079f1f1da2207dc8038f8a7e28d92e0f3167c3e2af1a1746283d744fe2c683a79acc50060f0fd3f11b167)
(k 6 10 0x6a0593f3573135660b26bda0d4069ece09e1587e97acb19fd88882e3501a96445cd8cfce40459c0d5204a5884b7818b8ce39d981be50e74fb1673f355d))
(br 111
(br 165
(k 7 13 0x58816054100a82a200a85412147c4e2c17006348488cbc0951139f0762d1f03426823049d06cb9041d898461b3e3a5e1d81a275e4160a82a27a05cec03ddcecfc0922ceeae730d015a8856af090d730230480e05511f10fd0091fd345a553ec14108c5e0fa7e64d14f81544054da7c25dcec4c0ee3434113f2163)
(br 162
(k 6 11 0x2143b118d03406ef844ecf40b82e1f3f1104f1a420e80fef8f89d9e978279f826929b85c9e1074c4c278f8904ee7e76220363401a4c2f23133b2163)
(k 8 13 0xd42602797918781fa4f033f670ec4127812230fd3f631101f07270054fc53706c1a97994a2821f3d0d4061f03e29e3625dac078281d3ec40706a461f1f157672747607fc37029a8160682194246f511b04c179b9a84a210bcdc2617039f1ca51271fed0073a3b0f86f4f0df2e1f1ed1d8d8230189c3f43502b4d6e9f62ce768d4ed07a9f89bc2c9b9a62669b949b773f1dd9c03249449b77273b63118d)))
(k 7 11 0x304fcd574089d9c8133b06a425e9605e733f350a2762e13c5d1a13024467e0484e5f3e0bc5d0ec4279f8179f9a8132f173b0267642960280a4e06a2276213f01e079d9f821889798606379cc9f3b097b173963))))))
(br 204
(br 162
(br 146
(br 179
(k 7 12 0x62174f2547401212f0cc110e86662022b0b01c0597f86f322f352a86a0bc9c1cc4184bcdc1d198380e8787b81d9f8f11e9f320c484951d2f01132304c6e03c91a7cc8980c986e1b45c03cc75844cb731070840c53c191d255519447c98951d312313010903706ae9a81a310749)
(k 7 9 0xba0bcdc1791924d46b139d0bc179192a120e609a8271103a462602620e8640b8c9823a220c8878f490b405c38c849a81189bf8640ddc8190b970636f2a058bfc133e3a02aa4998c6bc98011d230f3146aba0490d6b070af0f3190808d4c408dac949316e5a12d201e461684928120488f6d2301131d5529))
(br 186
(br 170
(k 6 9 0x13c011c8a413c0cf47f5b809889883010b36e7692a9e027e15824396d3b43f0fd278098888391113c49048c9a84909e2619232f27c2404490e47f190fe26620e404792517970355)
(br 179
(k 7 12 0x32f3570d8073e0467c0303123012f04c253e400a4c925e604465038cafc802629e23eaee02608cbc127e22da1e92623188069311824e44c13210bf262131dc1fa11a79f8880813c06dc4c1f8088aa82606aa8832320c0c122e0041f9053f0ac230113650029311cc84dbf030d40e01091f191f1)
(k 6 11 0xa41c844fe0c0147c4520d5706c01e14440a035031b83af00402d78099511c90d4023e9e3e20297fc051f9017b40101c0b92038fa7cb80084a4c440905773f19)))
(br 216
(br 171
(k 8 11 0x2276eae1c8f77cec124bcc36ae32118327ea02726099180cf8464908cfd40d0c8c4bdc1180824933e5e0123a26248cc0bb85d1704c7dda2a8090940d545c550d0f4030486f1fd2301131d1ac665c3901e0642278821390e9faef81f130925e810d2f70846e6c8b84607c8cbd0201ec89803550f86cbde80eaa8c5021f2f7006ae5e66d83a066da843910806108748c4c047f41909eaa3a21813f52d)
(br 179
(k 7 12 0x13c5a130b42f70441137c85943e311f10c4b4f4040283434c99a80d94220830305b50143cc23b204924225e03d5c930fb803bf09c7dcbc9301ec89a0f0f47f48c4c0408492ca028e8380904283650e918980c08c82617094343486958490180d1d812504706320283a1a1380c2f23b71309c231704e231d13110155)
(k 6 9 0x97bd01a5ee1ceb2010d971d001675ac75db2e32008628e19002810f97b8bcc127b63dcee0bf2169ea311d3f5552d072102ee3a1a6f1957)))
(br 226
(br 66
(br 181
(k 5 7 0x26892023e313b0262a868010d391d9700a13cd40113551d0aa9a039381d011331b1)
(k 8 12 0xf6239111081d310130102382e9ed31b1470669580c4e740a668224183a4602267657193340f3344c0422064d4920b826428c9580f3f85c3a326b9a11845194909c496de095888233b3346226390c83208f344c9e04924478b84c8c447406c554210c8390d2a846263a0ece432210643121495ff07432210035d170c848355d2aa4d78ba0049c9a421913a194f1dc74772dc19014f0971fd011d2313cd29))
(br 76
(k 6 11 0x1c988048aec4c51c3b04ec404898e94807c9c8283b04b08141c6a3209801e465899988593833130f90f70764e03317ebc9d9189cc83b130901)
(k 7 11 0x352a8047ddb635c0887baa8dc35c4c3dc064c010043dd86931e0089c5500a4804e17b111552bc303255930ab9292029ae31490706493249da5d0604f1d1955b1010f70b0023a24a5ca4248f89dcc8279482555026025505c66fc552e8642cec7c40653cdb058e94cb84d1f3005e455db0176d0d42e8eba05c643f8c9251c0e93c9c321725550bb103)))
(br 76
(k 7 11 0x9e751c0ec4c442747550927224e481eca32149540f92481f249c9328c9a8310933a7e8e57af4396ff1894812491243f0f124e5bfc1f8142492ca320e0883908884c43b5527062723d0d13a3b76889f862831081118842ca7a76260132a7e5720c36571f509c4605c91067e57651901)
(k 7 10 0x1ce9f83e9bc44fc04907119d3f47ed17a2624ae8314901e477a012129013069d887149700e54c400898341392406740d211f3d015da1a883974a809f892249b89256011f500a1d808995c1302c4511a69a814ff24419180c11091702204cb9f95c1f9a89e020d3d1f19))))))
(br 157
(br 146
(br 123
(k 8 12 0x3443e1c7889b105ca50c03c3dd870e6bcc8522e6c4e6311487ba181b9b4fd68c5c87ba1892249b53edae18a2c7849681ee02f8eda120357e32eccc824d92f03418e49687ba4858320c85f6a330d47807f97f8e65e1a2d4bc6584da0c83289493280b2ff064bd1edb52648e61a8f59051978978c9323ead4bd140c97c7878792ff1325f2f50f723db47333a8c3fc07875cd622923c0f1fda32f3723)
(br 117
(k 7 13 0x28321086b091830948480d2d4913fd864e0dc2951862292f27050210c9cd247ec0a13b086b5c4809d1cc6c4370b992872704e1662da8d7021a521189e8ccc0b0ccc22f5108f612109c5a6251cea48c50646ec2421798a74a303a379d16a6227948c978291878463d817726fc9064530e0ccaf492894868490b00a590dc32c2be0f231840a816bb0c9d0f272f3b)
(k 6 7 0xb30bd3a3bb118b3a0d73019a3e2ce811e2c486d184605ccc230f2f50473209df09c0f232f29)))
(br 121
(br 102
(k 7 10 0x610b9799c10cfc1c52038d72f45c94a42f041ab9906550166aa27e126d9bd51291b0fc5ef48660e0bc59882e249a8c83f3a40e6306ce0170f51250cd24a55c1a85c2ce90c7341fa83024933e5e0121e326078ed81225bf00e29590a45c0b35d967b1)
(k 7 12 0x43b12f8110f12481edb272f0bc2433925641ca48ccb2612902d4913ab8662f2489ec433093110633593085e0b49184248902ccc9e741c5f032a267092c4125a364d96d2c87b807e371ea3860f70d2ca0fe870c3f22cb43df664c2f07e65498191fb2e4ec87ba48d249090b35))
(br 151
(k 6 9 0xb20d25fea3261782078a42485825cc6c11846223484b3d8805c0ba8928594e081445ebca46c290b826172f0974f2967b103)
(br 161
(br 117
(k 7 11 0xb50305af016099742849290f2f502c13b61b6cf6221d920281ec85825b402c3dc3c06d82bec2862702d24028d71c9f6109810523b1f8d946035706caede2beda880a3b184166a0285c0d820c4f59a00d9ce708c167e8ec403c9d8403c8c062e03e22f34f030749e460a3fa3572f)
(k 7 9 0x283c0ae5eaa2522e04812f6170bc2f090501bb30bc36a46d9282411824be8c1624dc59806ca4958f4837230194886511685e0f2303c9217121b4514085c8c073e24c4603511b0935))
(k 7 12 0x4e0a077620a6e0eccd1d83a622559d3e9f620a0e0ff04361b2162301b3d89a8120b814bc24872876204a0a4e618b8584e170857aae24d8978618f0b84838bd589789f2309049d917812cf1e048b859a9b60905817b22b8050bcfd8924425e0605c8c170b03b091b01e464904a769d124bc9d5c1c1717a0b9285e0817735e8d87624d280f3f5bd57035129)))))
(br 161
(br 147
(br 178
(k 8 12 0xd2493507751618bea42f692b023a72f3705e06a6ba7053729d3ac246409445e22414511fa72702c73b097a4838872f0585ea205a481f0f107ecce172618d160a0b1060e2500f525385e716be53858297f8a9070fa6e07052f230103b9fefe8c632521d445c09ea9b7ec61ec4f051df9e8cbc51894c4a31282a8838fe2b1964d252917e0de1a8861b53e80b465e0e03a5a2887ea5eef6a13c7c4359bd7e49ea3fd77638b0103)
(k 7 12 0x2314402070303d15526a4d256019241c0216145546c430d83700af892012f231ba1e95cc82b3b9a664a2f2124ac30a483804bc9c0637e8389288b804a332400bc92988381b18738904ec6561842fbd4a4b58432711b1838466a15aad384d17f125117030a4dc429e87624c07471316dd148086505e3ee51612736c1fb269183f66112ec69a2680df8973d5103071f))
(br 127
(br 202
(k 7 11 0x26af82c2908a8c98090211724021607a8958860f9041dbc4a1838866e1e47dd020440f2920c1c8d7c1481c2246930b010f70010ae042c008fab19f8ef47322a86a2a80c09441f563090bf06012029ff7e1483f23a210ac0f07b207e0e1fafec1b1852024fcaebfa3d5103)
(br 182
(k 5 7 0x10b3f5179c5ab802230ac0794808586a862a801313509a7)
(br 212
(k 7 11 0xa20bfd86a2810bc101386005e4a300978a325404bd3e40a4043dc5f82461190ca21585111cfd18a3229194404bc9d8c23018bec603805860560207c303511163ee5103dc28e1afe2c0c1481c3dc0f13c58e2c8c008526e2b1cf3e1f10723a32f57002d60048c3c07919a98c0f0f3526b4630c9c0081e0e1ee1662963078086e4e879a8c617989d4f93f50f072f2357a7)
(k 8 13 0x41bc91d1b18474e15a4c8609024832b0da120e158232609010b0860e0b3452f892b270b31f5078224e563709e2b08978450fd090100145310e86306192013151979a7839180c41e240901bf4181d88060380807c41cbc8c074601c564e1584f52f34e8391d3ab84b818252b0941c29010bc10dc2f0725424022710602288481b1813942b523b70714d382b1440c946328a2c040709e1d2301a7576f))))
(br 117
(br 202
(k 7 11 0x39c2228ce80f09a12021d98c1ec25214584493b0a3921e039d1303d5ec24e4a8c0f9384f320920c0d9c0048c4f32093920109a3f2ee00cb8fa8486cafc044c4206c60f2021ec3048639703513f)
(br 182
(k 6 8 0x13b0ecffc0b2f38b57003bf119798bf030da013109e50fcaece3e28c026208cc43c11824a44311988f8427635a7)
(br 187
(k 7 11 0x9c610091d3db82492808898802317300c23a70224e03008f83e0b69987042108662eec6523380111e50860600c1ea23e728462217821eebc22c67e3197fc419f9842e01af0029e2fc8231384a011f55f92f30729ea5f93f5778b0c24e7380f130123a757)
(k 7 12 0x1ea1db460bd88995e74a70bc012301b18062f008034eae1256e03ed0b82203620f83eee4905c4901159386379538177b2f0487c8c3c93a5eae08d925e794fd884dbf1f12401bf0903a3310cf2a17e0623a3e50a1030d514d23e267b10231f1a3573f))))
(k 8 11 0x6a010e5dd5c171a86a1757e906c25009258c1b45ab9593e1b11c6a1725c971301630902e124910e2e4a2480948392b0390f8489808d4048fee857670050a1b0de5e6149ffabc58196802b122d5c05808db29031f0ae9c098aa0f85f626222021662ef6113673a5898cc44c125cd8d4e0fcacc0b9788d8aa9583fbafe2a4dc0f2881f0e538941b1447c4c4404490895c00879569c2a858aa3bb1cc8f613031b2b6f27))))
(br 163
(br 182
(k 7 12 0x3dd8600a3c014784825238085d895c0f41c3d94954bf47030e404bcc6c8187201125b2065e600f34ffd5e2c0567aaa129240cc3812902c010900247bf031fe50010f701b4c1db94f12bb387489886b97bc951843690d084d4992183a2108c86b97bc90240924bdd183e4303a662182e2524341c09005824fd5bca474e6013a6af292101a7)
(br 147
(br 146
(k 6 9 0xcc9c46262104b1211878b98080cd648c0e97938980fd491929582f0b0661692398432f890f83a664e10bb4b751bf895571d16456448fd97ac201732307)
(k 7 10 0x4a69732b0741eb08c692a20e0e8c64a0e838172504ae60667b823a0ea20604e26692b02497ac8983e6325035507a29230a40c250727a0e14908550a4e43c5cc2c288a23a060e8980351251f04f8ffd2b983aceae0fe73060290f75f179185e0642018f22f23736301))
(br 187
(br 146
(k 7 11 0x5817ac89919863d91c1e47c8c4cbc9cac0b0221d8e899184a118252ff511304c4a224e023b817b70085801084bd3429164676e1980899181f1d83bb70e99e481f51058080b330f87b8010bc30c2006d48c3c5107efae61231f2f2707)
(k 7 12 0xe43a2e13010701dc311efc5c4b978983a9767030a4a28b00429070189e7c2317e8e060843a521284c25110127e51f044ce472a80e03007ca01a88f80607698594e083090838270840dcca55c1250c1c2b0112f6d071cc220889809184a0c35f9581d3495ec420adb419a48951c3b398089818250082501113b09256248941c9701732763))
(br 127
(k 7 10 0x48bc8c07271123feb71081b1b69821db183d08938064f0459dfec5540448ec43190844fc04842be50826fc9361a88185b9db196eae18c7d42f67b123130a4c6108755c0e9180c110bb1270102e160081c0701db17f01132300226ee2884211230cca24300eda879190cbc1c112b27a7)
(k 8 10 0x588922305c0d8c6319c7e1e2339627e162c4fc32df9981a3833878962670b0907e8e2109818260459ec4ae0983e297676323011d2170b3a42b0ec044c8e9c0bd8c17ab867628e648da5f4e0e0bd8c1eb1ac554b1470c913225ec44bd84626f25f4e560ac4c58898955431ab8492f05d8a3818250ac4c4911e511e0b3b03e23474e39813655b87225113b6319c225444c434eae089232f0189813231263c670b11b10127)))))
(br 165
(k 8 13 0x12601944345a3eb113025e2c743b0ea88f869e80810ab87e9f60f6b78b51cb115ddcc12bb78ae1ed5e2cb41d8fc0aae1f00c1603826023e5283ff03bd57510d290de0d168f80ecfb782885b9868565b8209f01277f16d8aa8013b05c1dbd9549dfc3d8380bbdb6954398ec4c048c6d0851caa20c4c040c3dcb8ec9dbc038940caa138ca790ca1eebe029791873071cc132fd94ee2c732903010d63)
(br 158
(k 7 11 0x1420e7e06f61100dc760623630d7301b318986800c6c1d8c8402c144636227e020220701b7b98567b088c6060580c67318d839fa381101094e91b030041281b185792818d868c600834473d818d9f82611b155)
(k 8 12 0x3d876020f6265e124bc670b01550fc1c0059d660067c755408cde9caa1383a7e038a204ceaaa71b0500f339fa3a9c0952fa71305f668e561284404768fd1c51a4d383bf8aa0881e9c1413a8847088f883ace0e81e22a27e0e924493243d4423a88189811808783a0e2892817d39b80f94d06d440c4c142503313c3ac27a3e3f070dc019254417938611f23a707130d299d)))))))
(br 216
(br 48
(br 111
(br 169
(br 196
(k 7 12 0x14d5cc60e89e29e360e9bc277f9704427a9faa5c9d4f12989719b75701a6f19637705e0b0518c0c02c146c9e0c0924c2c03845e41218c1effe07f414530f4f12f0448a0d0b231f49d450493a119907f6fc0f3e9781a110b0309e2060a41ea7fe18a78cc8fe14878593a08766f15ca441312d)
(br 92
(br 228
(k 7 11 0x5f20415263624cc60733e412d81092fcd8656784e5ec617d380b82f0e760ea7878b72087f81e071083a2637914953cc52c7f413cc427878fe4f319709e5b3e96028d8139880f27054f14105c7f31637901e114b06864df1543faacba582902c08d83f9280a1eaa824e208661b259060455a72d0b)
(br 212
(k 7 9 0xf575f05a160e4a56eae498321e0b4b1fd0169609cc41e0b4116e97052dc3d5cbc02c7f40505afb589dc509c26059e514c43c1906aad381d90262261926c347d427a90905da1ac14673c1895ca9792f2763)
(k 7 10 0x2fc08612f1fd0663ea3e8cc9c2c8304e5a87978fe8ca22bc80fc732a7cafa7f8258641a163fb2618b36df16d382f34b868b55c07fd3e5c0b5542f7c833b49f9e5bb7c9e5b3e9600f135fa709cbf02363b44c32258960d574d92ef20c8d8fa8731bcf638f3)))
(br 112
(k 6 8 0x1f2f077363104c3e9ce30338c016e52c3f0e2581ea3ecb3203c222f7124075fc601e2e5f9147edc078b8aa3a1f4b872049d0f03c824b12e040fa7af330b)
(br 102
(k 6 10 0x2847efc1112416bf846febc2c7f4190641b5e37632741aa132f8cfa0885a410463cebc2f6406e582c0f98f2c1612068168f3d97d2f)
(k 8 13 0x5aca18d85022fb28282c4b0b40e538687a3103e9c5e971e168342d24630d83c40167e04b40d034bc2d810b03b875ac1f4f9f0d1e83f97e4b6e41a1606604c60a0827f278e868bf20da33afb9812d314b09264120347c121e25387c125a03cb44f1925cc61a2f705b320905b7213d725a3fb1f5e960643cc2203d4b43c5ee02834348686d17f8799fc49199143cb47f44b0c8d21a078fe0fb92dd9af0b93)))))
(br 163
(br 92
(br 82
(k 6 10 0x35838e419928660e1e608a330d070cc33228fe9297f839410952c25a77f032ca22b6c0853c11385c8a221989232198b89c3314c0a2d1f7450f)
(k 7 13 0x2640a72b4e636f326d2b021201d6a18c366c22884fdd5c7ec131155f1c65308fe98257815f0849fa1143f1c20cf8cf2a07ef6a262157812f0129e0492e540982732de0983cbc0d138b4e504130341d9fd8c964113b554c184a2bc34e466968533f76f0b4e44ccc078fb8c20fb512d7dc5725d78630d3921074822d398a720b587ef422d530845a05574579))
(br 90
(k 6 10 0xc60f101f190cc5c1c0a1284aa6731c86858ce6303094729d06827948e8ec4d2c04a21af292bce62e6bd054e9c39066a6cd1ca08212fe8743339b94b812d)
(k 8 13 0xdd319529620f8c471288e5367330b09c29d382a844424f4e17a5f1c781a83e9c0d088fe8be3c0d336b85a4835e9e3cb41f0f1264450268b4211c2621a7d78f4b0441e0452c320d1fc4b0f2daf0fd896190688e690796ec88e0506d3882045047f44aa9d3b385c981432a3e241168fea59ae3e33b6411631262e498cc4c4e96198fcc9b2be0841fb13b50ae320de32f0cc02ec8cc9425110b03)))
(br 165
(br 151
(k 7 11 0x5a58090500d26234b130443e4b209383d973b904234985e8f05a4de868e80b2727c35cc53259dc640f408241cc6f6b0bb94101717e476e42c9f6b0931e129a42e177a960181726091f2d)
(k 7 11 0x182d94463224c1dbe88aca7a1a3e03297e918c9262ede07edce3a02605afda630d05e920b86441258ec380f10d0383a0a030900977190133e3a46527384123290651fb4b3d0b487164f52cbfc22198be2f230f0240503a96413d238100623832083f14177633b13))
(br 162
(br 178
(k 5 7 0x4e8520521007db9d86f23291300c0b930519)
(br 171
(k 6 9 0xf1d4713c1e82f7c9e3a02b592aa80343843af2603ec25ebf084db0293090ec326f9082f0f1d2313)
(k 7 11 0x745a1903c5c11a4d043d2d09ea47061901287051d135504a1a21c1e3208e1c441100c123b85cf8221e03474140cd0e3e1d0d3d2555074c64981d0f2307fca6c642118744402ca96e112dc753c118b87c9f028ec3aa81f19507fb6e1fe49b9e1c230f8753c64332dc84222664c123e0c89eacd216501223bd1d3d133b)))
(k 7 13 0x311868030d02c9d54050694850b789c07918241c4f0e877630905291bc11b194840918d846c61389e1d23a7005811b31849d80906c8d3d45387e806539182216ee83a116926418748c120aaa24a4c06278b4247d4c0d034de3b92603971bc3c16dc6f06814a41f09e0ac600ac2529d0f535719)))))
(br 146
(br 105
(k 7 11 0x9c1e260292627184660f0ccdf51878291cec68431848c1c4e18c2f1a1a2182418e8c57a9770e8630797e9153c8c14640d4740dc57301f3a224158a1a0177cee346b08cd400a5e466a1388c3e768c0f147120fb92f843049689c990fe97c8c2717c8cbccbd4270147b029d80a6a124438a1e465e084ed9217df295d)
(br 117
(br 104
(k 6 8 0x79ec07b089948133323c161f3a058685187f8e7121a193508732218481fbe305a6a123784e2d47338f06b721a8cedc330d0b0c9d70f046320d352f31)
(k 7 11 0x2eba0b98811cc63d2d843140b17295d0c81987d3c165a62860f6311702b686bb24a57447313301466864e27462160f81a5fa0999ac86a02cccc419056d08d0ff07cbe7403fc357d74320c9149fa064d43e5e62c2064a53a311753a2753c8a21190ff15252314e8621905890314e8982bbb8fa9e0a325fa3089c8414d86748d05452f0f23))
(k 6 8 0xd15c3647824b4731485ae80b14ae8c52d24015b464b21cd140280a450ff9914657052f190f23)))
(br 121
(br 102
(k 7 12 0xc9321fb05824e404c68442b824dc5a195d3517432089ae26b238c65845d088b9488ae32c984012a6f7121117022b24187d267b048445f5c4c82c7f404df97d3fcccc42581711830d464352d8d0c612117303bae33062122e08aca9839a493cb4c10d887174b1d295538c198fcc97c0bda9f4bc330b83c2c1b9842e5e12119d)
(k 7 12 0x169260b4e50d643327290244f3a031435701140a1af8246c190b5d00f9499242c12ba5a02492aa24c921649b28ca59a8330b016ba017821b5f0447ca4351997c2d13ab85a3e6286178c9351985a4833309881f619d0907))
(br 151
(br 102
(br 119
(k 6 9 0xa496499c8878d14d080b3903d9643059480b074bd4a418a183c1673124a1178d0e89368bfe3368170e5e120e48bc62ec38c30b6d08c534305c4829c38f88743b52f11)
(k 7 13 0x1840a03bc6326a199844c199b4146ba26fd32508cc25eceb8592938658d90b89250d0e64b020a1a4da94829cb1050cfa225e26b202fd89130d515e46b82fd6ba849ca11322c4bccc97c03e4bf492451fd0226a6b92ec85819050a11941b1852824b132f0f))
(k 6 13 0x58d1b0048b8663452735d124342c190691834ae948490b04c683e09392d00f9812d0bd392d2901e5a1b4240f230465e0f987198d4b35))
(br 101
(br 161
(k 7 11 0x5e3184829b8230245d74430585a1b2598c2414d46ec3924409780a112486a8a02c1859182f1242c248fe8bed502ae3085c7d0c3938cd43e120e0120b1d02e0c5c2f1121e16090503)
(k 7 12 0x11a10414e4354b05a6a012ce8a21824b4448cc2c3e4e0e1a84e0a06620053937231392c0de72f62e084e4140b91824050445cbcc40d8c0460b5d170161e5a6a05d81088581985c08c90b114318619c0ae848b8029c978113b014e42e862f7026616084bc163e4e0e1ec0a7201fd41232f04ae9b813591a8260482cb43a0a07ec1217c4942d740b11170329))
(k 8 13 0x93701828d5740189c7c2705c0d5c344905c290503125266a9620c07a81634d46cdd00c3a69171f0d52dfc0ba992c0a220b92617918281782918380b490160b261825e0a466a106462e07674622905030f126490d10c120a02e1a0bddc8a06c1829b918494986a581791828349c188345c0ff1081b060a43c1f29e0a06c60e309230961797f0574b54c828783e4d4118054b09610050b0840abe2d5842e052f230f0781))))))
(br 60
(br 102
(br 161
(br 186
(k 8 12 0xea2263b44c4a61310451f1154262268a1e71fb30a8838687253034948eaa1545f91298a9829278532e0c445509467cbddc4dbc4d3e8511f07ecc41c34041fcde9a0078d420912d35defc06f1a849b0614cde26184343fc53069bde5445c0107cf6c3e808020f94d5f0441103d09c67d012f08424158443c2ba7c87f4040917838290887826024b8387d40d8d6ee4f29cf795105)
(br 153
(k 5 7 0x2e015314c2c551b1bca63e0281d1285cec0553554b)
(br 109
(k 6 8 0x792587c15928042c7f41340236be0ac941d010bd90012fd0b0020e3e00ab892965e0942c00838f80e29398d8526f6786100b78020e05775751)
(k 7 10 0x130105c0d01071f003b20141c13028085d446c551a85d2c2a9a83a0a1849412a58ac149c2a958d51c025421a3f607f4093151610241b16e4aaea20a0e02c4385a89280b51a1036795109170a20bc11446c3b148720714b596e29311f06205b7052260d074775105e75701b5))))
(br 151
(br 66
(k 6 8 0x76390ec0d1d29045cf0418b9a0d8c29988260d390482e221744c5d170b2261a52820683d1d165427626104243b11174b)
(k 7 13 0x246d1aedb29251f38d3204e524bb604a022b311c816878082daf2e92948442c468e40d2941168f84a12844ee413b04d068592844740f1e894b52c7f43908974831b0524a1c87236a0d780906c120888580d1054c5a62044745a723e2383a223691ebc2f82f243a5082c5d752f640982e22963100d1fb3173234a60991c53174b8363))
(br 121
(k 6 9 0x2e8d40bae8744d212914c175d0e4399f1489856048944cd75d7318c970612d344e4262148162f270167253088a45c2583866b53909a61b5291f4294d11139d)
(br 111
(k 7 10 0x51868981e05290512c829da730e8682202b19d8a2522672148ec420e88434139281c1f3a18c9c3e944ec4c2917118d01a2d1f0b41a8238c34fe09eb809b78f90447b4037040d411d108425a5214d1a7341898e30d216331)
(k 7 10 0x2507c3a4202e3a260e8bdc9407213111a4a5a8981c1f3a3781444274144c112744ce3318730e8fd942c36a1a0e4e80a220225ea363c8221682ba2ea212c1435028cb0fd95899883905021074d1385c53088998b181e08a680a4e02898095d07ec5d0b1117296d)))))
(br 112
(br 111
(k 8 11 0x1041c842ee62ae09d2a87c680f08f198d381489942451288c3823c63f1e106a77d6d0c472561880e32014651a1098b68571341e3e3239870ae3209814e479312b2f1f721c41b1bc82b390acc4159887722958cb19783104ce4ac7e6419948ae320b40880d2f871dc11b50554e487155b43f9d788257815399c6839083a1228383de4acb70dfa82832287cde5b46e87894dd6d33310b)
(br 99
(br 66
(k 7 10 0x51869db05d38267b0687f8c61a58c82aa2fc2c13106e47de9de4c476a751c1df0474e624a0aa9c88e0ec7dc20a998d38491d00a3b2e2384d7282aa96016a6aaa34a82e27829552c4f37f85d46299fcc451cb8312951bbcf82f2ac60292405a35719)
(k 7 11 0x52a70e4aa3494a9f6c4b14632029cc087c832871c9e4298450e12604e5552c3f32088396d23d7872188649d47a10195314e48970e259c88ec819c90683220aa9c8bdc470c83b8b4e704110b4e48e96ab5f020452c551918a1c190da70b))
(k 7 11 0xa153817ed8cb0801f1a295d324c69c2ccc0f6523133a7375ae2b91f6cbd2418c78f6311420a184c75c0518a68fb83a108429263b65e234a7310cca7241918844bc02c682e320b896761f298705c2505390b6d07)))
(br 162
(k 7 13 0x453487190ba5506866841911930ba19871c834240e554b43253824192f0d49044088245c0be84220ec087c8244d5407caa82c13c3e72414640125a048eaa898110b03e41464e4130390955690d2b01a2f238178739c3465840bae8c5b430874641a314907)
(br 82
(k 7 10 0xd191c8725d0172f310bc641739076d0641c868cc056d3101020aa969c9740e95974643e4a71c91a390a26a1c958c82819515d29c34111686d0e43f6d20fe712da4687a88c82831690d0193)
(br 182
(k 6 10 0x1f0084363cc4069c1f0ba010c41e3e9d24570f900c959b6a44f8287c80cc38e5b41c054f8e42282904c406043587c1c0d21fe561a0957dc1e2498283f60e02625da709)
(br 62
(k 7 11 0x5ea70e454848ae1f2320a5383e9203632d2121a5603e2e1c89c9857190fabe0ec2887bb8cd3c981b1909050e4c2048148c544947d241c89812d3261a020323f60a44f119778117ab836a70907)
(k 7 12 0x52ae8f4929e4d642297ca2020426202125381232590ae32109880a4868311489e218f18cab8274a43403c06043f6611957511c60d290a69e3c18d381d80988e4130694a080d9b1c879108098b18483821c3c1e9c03cae32290751005015f01923ae9a8190501519307c831d48214501002c60e18402631f1051901a19355d091b)))))))
(br 36
(br 102
(br 111
(br 162
(k 7 12 0x990fd85a8a460371fbd79147312c9790e3199738c7fe9f2d1fbf0cbe36bbc845659906e9a026434326bfb20dc260f47ed97c61e72c240c844427ee03992421489a781fdb50f9ea6df82f51fb65b5c120851d352413078c91fd4d232f)
(br 130
(k 7 11 0x1e54409a887881306a88260d2f49019e3991973a29988e432639340644d4c250dcb2951d911ccb38c4634068385314938349426099698807a7f63a1b2e034fed04e32d39214223fb0fe9a719bc3671bf87e9c69e3e20a5bc5171824365c492d19bf)
(k 8 12 0x33c5a1c846228864cc704024c4493f9006daf18629b7e26918fe9783f83e74231a0345a520957e54c291ee6988553f705a621fe01f9b5429fd868b4f4e5e50409acb13bf00f499fbb2d4c52be3224d9d7e0459d44460cd2f5768cdf8480d23e7afc68d807814a6742f4cb410d16949c80e89b781d1353043da1d0d03ff79bf2d3114408c7c5bc11a79254c3c1d8a4976f3f71443fc2f49b51957)))
(br 121
(br 104
(k 6 9 0x174220cc9b1a110b4321994ae9a8b22e89b8a2d0ff0bd4121593727b42d4c9998826df8f82413958ba3f6045bc969a5f3a02de3bf6d8f82b0fb276c865e0955)
(k 7 10 0x511f0487889a65048ae1e2bf261647cc510497ed818a2833322ced9447c112f1ae4d2586e36220bb29ae26b7982e864abfb22740a7b4dd644d07d0c5c443995c1f3d9d17cc5949d14cc42a8a662c63e60d862aebe1494c7ce36b8529a964a05a66621844c9b3a4e9b8392e882a62d431709bf))
(br 151
(k 7 10 0xda199b44c1aedaf3b6990114b4dbf25029a1248c92f11131b62665879db890d044896b94a692ac822eda4c4479026825e930bc935fc9a12484184e83b62291bc8f2235f250f11ac64b03908cbd0574a611a4d2c4418d0f64148e78d124dbf039bf1f2f912f2464a17996f29301ff964d1c65e0ff43bf0917)
(br 161
(br 119
(k 6 8 0x129940518849fb85612b7a68225f849121104ca8e85f92ab89a9706088f24a5f848656337897575d0ff51)
(k 7 11 0x18494610f3b53a07f807fb1f6a6809311eb0465508242f49e71fb0d36c0f5e6d48c39c358d6b7ec20e0c49bda61174c21e6a10d7c432f15c5163791442f4d21ec86d07f945e4512fdb15c96289fd6a137e03c57fc60f980e2bb564d0803b244af2c61e4955d449c17ed9260afb2f21f3db0bc1b79238904f1ebcb186ca107f825c94f57510f05))
(k 8 11 0x5d0513b11171742107ecf4e414048948c4e324fe4f203fc976f64208844412492f08a6a0ccac4c6d93829e9889209017cb2f04c1fb0472c5de48c1304d646a0482ed8071ec4921182923ade1ec7cb4c40386ce81d4e9289e1e8e8982f0f0c41c852d340953a0a2630807fe488a68bf09318a124e585fb76a1a0e308b50d308cc1c11052fc571f335cc23e2b80530eda0bc929393a1106f1cbca08cb25575d175129)))))
(br 90
(br 162
(k 7 12 0xc9c855690d0471b69e339209864bc691087481190c495bfa70d6100a32da06a4838764e814bc02b691ce407ca5343b0148f938da70d37013cb3717c3ec2650114b6e5e4138f31230c43e9247826763684d54bf260daaa5a328686a13db554642ab686206246653d3b33138101)
(br 92
(br 111
(k 7 11 0x1ac2e0d414dc3cc497c6a1b1a0340a1694c4cec6a29aa8c8d6552044c47882f21a2d9f390a63214e544c9b4a868084275e453f5790d4671e5a0cdfc0a3ca3c341083a4f7947dc96cf895810135333cabc833538f4131)
(k 7 11 0xc8ba6a3705a5d0426e2d396d174720d550dc5d4686d381a9f0d53e1a8d85a3e1e60db466a1b8f8e5fc354fc0946390854c210d6319a90260d610d48f3123c2e72da1961a19c7ae8618f18434c69c28c140fd9869cc4d47230912f2816306263611f1907))
(k 7 12 0x490d1f0c507470dc044083949746301c07a30680a0d0d4be0e2f80c08f883c4646c069d8b91b35024a2b486aa8690ddb1921e80df86100df838921a3e07c1fa9248393e1fa30d2aa34b6d2649a70d01e247df926e4829f0f80988db0714e1a1269e8cd57401392d)))
(br 66
(br 92
(br 111
(k 8 13 0x1e3223c3e347914e543514c3e3cc69c01c421fb899887ef1a3fa00f310621e720a4e0e41c3403f34c40f3913b5006a683c7f40f798d3700f133901a7a2987c68260714c3cc63d041c8981421f6a6226a6108370f9d16e4f37878c829062104ed40c8e414194d370d5700ff9aa683c843d0d1061a09ea40f8f213103f7170f550438a1d884c43d1d09a3fb92074a43c874f4ecdc278f554189ec183917189ae451d0f8f134b)
(br 105
(k 6 9 0x1307a3e429606a920b8894b683506814f418fb43f5235491906b3a35d751a1a0526abbce174a53a1e7b082ba078ec229d8d0ae534f1905a7)
(br 117
(k 7 11 0x234112498839374c58c961f3d092866d8c2f36aa91847d1e0145c07fed87c24ede08b517aed87d4c9db49d0852d34a40f78c6e988154db420e858c318f8c0b08b5610b8143c10cc58c64b0aba48c81a35ca675524e97553ce7b024e4a188621a92f109d1fae62050345d0cf3814c95a87c193531610525ea2743fc13610c40eab8c82daaa41aa743fc216109fa6229d78f0fa7)
(k 6 9 0x2eda23d74961e6a0a7a97b09d922629aa453b50f31082aa720ae0a1e1258cae4e20e049213c169c0d57a9192b))))
(br 112
(br 88
(k 7 11 0x2840358c654584210876405516d1843d81ea2131a96d2751c0c47c55cdd035858c65241c06b494223a845a98b697e8aa0d69d9072da06b48f982398866845506b4df820aa9c8c6571904c136f31492b00a2212cf6849d11ad21a0651b520b4e026b25223ce813a70d4937)
(k 6 11 0x469b8f2391146400988e5043e5611c258780a6852a72a87f5d2402b187c1f612480f0e506e424898f80a88029262449390708208b4ea15fe4b1988e4ac5d0c80d49393743))
(k 4 7 0x1a76c34d40e0d44d0ddb374b)))
(br 78
(br 111
(k 7 10 0x322d0322d8d09a5c98ca2682621654b0969a03e359446b2df8f9383d0446f0f2fd8d05a421303c0e13d73104cb56b938b4e41b5f0765519027260de5faa9790f8d03c26043525af22980e5b1e634e1341e76290ec4423c725a272131095543113c07a097e9d882521945fa76313d134b23)
(k 7 11 0x1c374b29c9608d9492370ab4e5632a62c8b49623124494708e9c1c4ed39da9d47378d0460f939589607faa48c054d12c4e8e6e07c9c5f0229a3e4649072908c4e138f83508af28f0723a7a30f2c61f16837630ac7c9c0c9a84947374b39))
(br 92
(k 7 12 0x2b03819a9034d40c8fda04191983352f20e04d4c930d03913068647f4140d41bc80ab8078f44c83067721fd2d31014b01a6a28de41c0c81306ab988fe8083d8c4cc1e0e6b86b920d3711a4b0f084d733096530ccb6e514c4063e9c0f00da9a7072a40f234169cdc8f6fa6c31c1026a60e4dc39130c828a9052a4c439930d571e4ae8f4b015f)
(k 6 11 0x16c78be6e01b42be0296490548369cdf6c06b08cc24e48db3102d48cd5c0530aa461c90c4ce9c61198f89b8d26cc40cc360d5c1489866650d1f015127))))))
(br 24
(br 102
(br 56
(br 111
(br 82
(k 7 10 0x3a83b50e4521e12ece4a468ff5928e0c83c16745a8383189250d01a724681ea60b4748273121283ca45792a5aa8c16f0d81f13b4b17b89608252a64b170cd7982411b48a7d4b2f06c0ffd7f55e2978d416711)
(k 7 11 0xd18815e40c496191393a11927f1cbe3044dab7997a6df826874823e3fa03e1fc66508a7ee3d7d799903b118d04c1a720de26c6570f8c8b50f88fec62d44d05e40d1f3103ccb2511a9acb0ae1ef39204635f4cb0f826f3269e093130c92e1ac624c4d05e49d0c832390d1f3d51))
(br 151
(k 7 10 0x1347f42c92a192c268b886b23e718b2218bc4bccc809d08864a3c88ac89a4310c941f3cd08bdf80f3d05c1f423e82e86225e159648717078320c9a8b28e1b4bd5261b5be51287b50963a4141917245c44291c8720e94e084f291b02e1a114b250b)
(k 8 11 0x23ce83408a3ac81a011bf4d29251b4d415844c40f838ac96119d470ff0440792a881793a882db4bf04457a12f01f2caa1088580be5511905022a20ba221608a693a0782d7402cbd4c0a5d115129096627b0a574c926a24a20ac942e74148588a383e43cb83644ab8f8844da928442c0b022172e3a09422160fa1c5ab28ae4a110b975101ac644ab92c0ac6c964a110b831917)))
(br 68
(br 86
(k 7 10 0x31bc8682b82c7d4a5342b82c7d45ab0bc8c865ab8109fbabc98250d00b6a32163ea0285ab0b2c1cb5650d0725f103326567a0c40b96084c472378cc99fb89bc80864aba4c15ed464106d444a42c7d408c684ca131057260487f82c64024bf2c250b297917)
(k 7 12 0xbc481bc44a50534022250ff1755268171f34704b8cbccfb80b193a11014610245ea9a0e00e3e434d058b8c8262d44c1e4876ac91311590414302f5e343da85888860b0917550bd40590d640b1711134c2058b84a381b84b8de404de4272c4e8647c228f9b79a68120147d40e47b50b012f))
(br 92
(k 7 11 0x13494027ea0c89a3ea3e3fa1922a85e247c7f40b8fa88788072824b1113551540a1e02805370bd534a44d07f9840fab18eeae0a320e0223fa43c910c4103c225fa3fa5ea09171927d4f912c4db504c214dc91fd012f)
(k 7 11 0x6684bc4125c01411fd033423e809785811c02508131fabc82c04b52c7f6664c09c3fc7ccf20f982c610284e455508aaa1049c15b5e47f40280a4e3e606489894a5840a4ef2a2238aada0dc45641f0291c595e8e885061e202a840d591f301a0e04e85845a83852112705512fdb))))
(br 90
(br 92
(k 7 11 0x318538fadf8a31e14db46e5e17ec1e34e5108ada0f9b97bf847dcd397f85fec75223d84320c91e6e0f996318f61a732c2f0b0623d8c54ccc6b1eda0e2a80cd385839510312d55a78f318fa81b48aab1f4e059798d7ec066631f4e02e9c9772632ff01)
(br 88
(k 5 6 0x69034dcb4974e0c26d074b0550d690aa05696d0b2f)
(br 68
(k 7 13 0xe3a91120ad21a32814053298808071746d44312e91a00988685231c681f01310701a6e328140732988096d38fa85a1b1569c371841c1dc5a023239651f0f10821a06a89690d01286d799cc4069c2b2f0b047b08383b073480ff2363ee52a6e1a07ea2a89e265af20ab1a8b1e0cc346212aa85dc98c3104cee54069c07c1d841f372f4b)
(k 6 11 0x12d14036269c2c0c8340ec6005446c1f53878862069b804b40c80809e652db97901a70dc07612f4b03e0f8ccc44b550100d692b06ad2456d2f0b1f7))))
(br 66
(br 92
(br 111
(br 46
(k 7 11 0xc42998ca80f31a30c51a393f8311c828621a1c89da8450437186d41b8b57719050f5701961085341ca2938fb8196126da8196126e4b1813d34d484370d03427213103d54375a89b921343b611f709e244dc92f507639418f134b)
(k 7 9 0xfa6f30266217f84219630507ee2f5130c4a64219e747719050f5711a1e4a988073108a08833d11442833113a8a1d108ab061e971e055270cbf9b686a554188853c107719055707d17554b0f0b))
(br 146
(k 7 11 0xdb0f8fb8051918e4899641e2540d5719a901f3a0f83ca44b3d83e1b520ec1f1a0eeae1e320a6e2e9646e0ae320a4b0ae328f28c7629375d0f351640a014cb615d1b4196131350c23230988f862314a53a1fe09a75845a98852a39d13f4b50b19050f07)
(k 7 11 0x308ac6e261b90a58440285cc20e5495a88baa3096071b87880add5f13d06eed356e8862917116d02e1e14c7c0763259e80f3503b8287ab81a3e0e37a30dc050f111901159079a87283032ee29c1b1872114103c3d134b2b55)))
(br 112
(br 88
(k 6 8 0xa11928b08824b0171c41536d0727450d494e1159ed0690da7611b41f7a705370556d2fd01b4ed23487884b18c96325fa068a64b55691f709619a11ec0a0da71f32b)
(k 8 12 0x8d0187096fa0143c29551ce4958310cd08c6550de269d0c4d1b4284bf4d21f0e072ab2a01f92620e50556e47b0887455691f2b0b0141f0143a882095aa837a7c700a6e1c95c4a1ec8194ea6842014653a1e07a68080a0fa691a1da58260551016d0013b07a69b8aa630f81e555d254ae07b180d97035ba03d8405dc7c641483404e61c2b8577763191ec260d00542f262099541308dca587711026824501392b1f7))
(k 6 9 0x1f41100a682a58fb84b4d12c01d95f8c8581a434ac83088223ea7070b00e068d50656177e86db)))
(br 78
(br 111
(k 7 13 0x17b20146c5a3385822bc8163f9bf11416bf74e0588a3ee3fa972601eaca3e603d595e4a20e4ac79630265609b2a5852394389d3d651f1fd21cca0e59403d634413141b2b1bc80ca0c72aa561600b47550995821890c60d952c148e453832b01eb1a83651fd92704213104131ec7f893132d4c4fdc7d47f41540f3f71f58f11a313f71fda729c4b1fd0b23)
(k 7 12 0x7c071189d8c014ace52c12e4c0f233521c1fd09f64e4ad5401fb24ece2304e523e13b1829c94b4d09c25c989c7f40ac2d0c044aa56164fb28e13a89b60b0a50e09a580a2e968053b4b379308f0fe879a80f97e89a66b21461ff1e438fe878384b03fd74a407f8fece8a31fd053723a7))
(br 92
(k 7 11 0xa9651900a09c99fb8092c0f13b6c0716b8e023fa0ba4ec68c4cc1c03d84669fa0787f9b8aa236848a1e08467924531018fa703c0cd3d494e53ac94e1e6a0ba6a0f0ba1398e4a1c1a674e0e03c141a20c355c2d0178ad43c1464053286ab8fe819550cc8a22969880c9143c14aa0d8da7010b)
(k 7 12 0x9600da73337438aa1f539580c69ccc2d1371b4f0f1e024e0aa18afd8099866106cfb2030e1569c01014550106d38fb80295724690da70da3a4512e0c0764ac2c07c31a73307c07fe4a1e9d847dc0fb68ae1f650ae1fcb034612910815e4330b1f7015101f5109d06c7d39b8199a50e0d0ba72b27db0b4014b0d2323486869d9289a834ec94464234aa39d9690d010b93))))))
(br 102
(br 56
(br 196
(k 7 11 0x833a004ba2a80414bc4630783037064ea088c6801570027a008442c04c05e4010bc941310c6ae2d15e5c1b2bc18c8318ca5d7a2d4f06c7407ce9747a04e768407ce94414c3e742c040e9fd8139d3ff114129)
(br 260
(k 8 11 0x28c4059c8362208a58317363010ba6a15c977a2d3117c531f25822173a8e35c0532436d81f990226ebe00242965e9a2e8bb0e1789a0f1f49512911a2e94822969e17862161f4902216148447c3602ed422963aaa0a61636002aede4b97004b402a5b6ca20092c01572f02eca252489602978085da81592858023e16ab82973168d878012115402920b8040aa21bc1a028ac607d4c961b1119)
(br 228
(k 8 11 0xb1a01c225e622580b02cbc4411638d07c16134bd8cc40446ce853411698a382f01e8216a61782216e631802820b88c690e7d2682249db004ba471922e22250b4b550a61614f3c29e783a5a1636298f81a5314c0a223c81b9e379fe5c1d8c5513c147636c14171a963250b5ca235de4be3ca88781f992f8bd3424cc863428607f8bc134dd3c47491fdb174f60c808f623aea48325d250c91741110b29)
(k 6 8 0x5948970601af3b63ccc81a168211c02165a0c4175d0b20806a789880bc94c9c8f84f1295713c4553f54bbd))))
(br 44
(k 7 10 0x1b0165282129b43391808f332086229a0149afb18229188a116d4be2dbb6f23185a97320524e8224cb52c2c7f44d5ab242843ed4120cbebc942860aa8e860c8342d242a8065c0141272f)
(k 7 10 0x8a68058c07a7e81e5eaa202e3ea21e224c3c1fb22b68450fe28a963fa10a0c730ca2b1808521f4041e320c87f87d07079ea8bc83e89aa93408a68b850948a163191f4171f114d070aafa1e0969a6e0655c229fbbcbe8097804b688c09284dc3c40f1512fdb)))
(br 90
(br 76
(k 7 12 0x15451228c84117998c7d410e3505b91f3035b91f5232d02ef200a628a5fe19833721c8317719631f5076d00698bb835191b1f501f3b9194f9681d8324206998fa83a5b08036320a3e65a1f23c8161c968ca130c8229882ee4b52cbfc438320a5a068652c7cc02ce6e43611a1a198992e33725f4b1dd361b631f501)
(br 80
(k 7 11 0x320d4b4d03179230652c040661fef22e80bc9316d07174966e078862078a6b7983123258b4caf20f83e3331032daaa16034e038041e2a20c61f792303e02db07f21e9dd3e41c31c04327f20ac20f8ec2281cfe635352c035a4ac0bb488d1f456d0b2f)
(k 7 12 0x79330bfcbf5205ff534e1fe3cb680c9fbd386c5fe0f108a6222b1bc808002ee32c65fe038655a914c402e38c80bca88020f8021f7d370623ec25e1785d35178580d02c04bf4f26184038dc3fc9fb534e115e4170b6d00518b1bca4c330b01235fb01fe059b4bfc229682d7ec02a8c1a6e1e34e1242c13068dc694f94b2fdb)))
(br 66
(br 92
(br 111
(br 162
(k 6 8 0x9a6a422f87f4340d09c84c4191f41e2eaa01f72287a7cab87ac71436a418fb87bc89a1fbc08dc4dc91fd13)
(k 7 11 0x2a83e34e501ea72a6204e0d0b5fb007899c80f1f731b919e0de414b38724e3709c27927181a13b5811fd4104db500a0d8d37032c24dc90e61941886d6047f40781464a919cf4339eaa43e3411604216104c321f6a09db427015143c7dcc5e58c0c85aafe874c54c4c0a43e7413311c807f4fd43cc6ee320a06a1feb1bb8c8058f3205dce41081c14b513830d57))
(br 105
(k 6 9 0xd4070d0284b130281a4206a49486a1702b681a0d5779c01fe6aba5214d86743c1b752ba52f6104579d290ed3a6d83d3c8b1a0c6ee5fa451905a7)
(br 117
(k 7 10 0xb879853e41f28885341cbd822493107c089276c9c114d2936c3e7ada3044f633d05c0a224907f940530c1807d1a7c8632b9a97c02b1b04ae1f02ee3207f5840142c9a0e86584c4d419184c47c2eb143fc07eef23ee63ae2d53a261e47dc270cda90b084e8fbc681605daaa4c44f1527d637719050fa7)
(k 7 11 0x324936964174a45c9a3054e0a321e6a0174b19871ba6202e62a64b55081a919056d0324e36ac8a71904edbb752f608155c95929cdb1f729c7c9c4c050260531a70e496aa09d2fd1f7132912c5705190f2b))))
(br 112
(br 88
(k 7 12 0x28b08a146ec80a208214fb931469847ddb42a5b765241c022daa12fd1da6225aa835a764052081e2769c4c8e258c97e811310681a4b55691f700d29d9492b0daa1d928405a71f709b3a0d4937)
(br 76
(k 5 8 0xda7212c4b8d010ac643c4b55970da4901096aa392b41)
(k 8 13 0xc69f1c078394e29cbf43c720a7934e41552b10e6d551043c042c14249552b0b0188641d8d0c08a6955a70da5292566491afa02178e142562080858784b4d002da1c8a4ac2ca23fb212cac2b3901c050328d050442c05b418cfe534dc1cca8f20885dc95e381c92e563cc1d17e856f229e1c02d39589641010bb90f026190108d07cc653c131d016d06119a712c0d728de0d9719018712c69292b1f1f7)))
(k 7 11 0x19635701cb2034d4190749438106e4183a050c92014dc0fb61e2268641fd14e0e05c220d071f1b54e46d09aeca18608c8380169205b60e1a921602c7dc26808ae0409a6a11d54af642c038166a320386c08071901c340d37db494b)))
(br 78
(br 111
(k 8 11 0xca12d542f640b25c08960b4901f5a705258160c4ab4e5a03dda1b01e5b1b4e04755099697e8fea5afdc9865288f99e41f53c8ca2fd1f3811941cb283141b2b1bc81c8c51a821e160ca630620cac5f587554b02622a0c44ac8d651fd92700cda858fa816bf629c134b8ff1fd04b170634e258fe96878b50f01ff4f262612c3cdc0f0824b0f2f51060f270e45fa276a0e4622667021fdcbf61f50f05e23722878450f114c43b130ffa71f77923)
(br 76
(k 6 8 0x13b181e198ac6a8e03e4926a1c95aa82bc907ce1c03a4e08c85849190554919350641308e1c0796892231939552b4b)
(k 7 11 0x4d0b2589a11a1d4656119bd38fe8ba2d258464b4d2385536c860b0ff490471161d552c050152cde4c071e4866e3241ca3374d23a75fb08c4d27288051e48c3c9d0458d1487f829bd38fb84692d342c5391c653241c551c958c85a4841c38e42c0c4d69cb50c2587c1b8f94a68392b550072aa9211c92b0b4727d9)))
(br 111
(br 92
(k 7 12 0x641a1e898ca07c080353c60ea5e55c31ed4ca6217998e2ba2b18cd380a632ee9f3360641418a34329f21a00a0d4f14f97933e6d8c9604c0865c5e6621b020bcd8a260e4146210c98683fa8a9f2aebe114be831f501a622292e2d25551fd08a41daa04251fd0d57025552703325310ce343415c143c6a5519a70b)
(k 6 12 0x1989a587cc08204152c3e44e3ee0a96d328cc051f7795385e602c1ab8ca194347dc7c9d443486a4c2507dc8a562fd8aafe6da0bc5542f131330661a1b21f71d4b5587270b))
(k 8 14 0x118b4650588c2582d761c64652c9a43421c15b44e8c69ccc3336d8c308160d02db570a47c30862663ef4ea20834ea3a9c3392538685a48be6d04f9190b31827291dc655d4403fcd466161369f2c2bf4e460e03201a9f262078cd391a8802d534727554b11caa29c5541a393e4988aa02957250e3205aaa4e03a6924a5aa8c9c8d2039070232551a4334e1a165617d1c068878d0501ebf61fe46dba737))))))))))
(br 228
(br 48
(br 146
(br 117
(br 163
(k 7 11 0xfeb88e660d43b4b51cce3c3554b5c0d330b4902c00969025b858bb689623e04b5845192c331a96c7835190685a48485377092a6292d08e664e860d41f0210cf20b414a90243c18905343c10326abee5ea3043c536116a1e260787c9cbc02c487c02b69a96ea33144fb78d04d4ccc0042c7dc6100816d401330f4523)
(k 7 11 0x1d3b08846b1398461f08c3ca67402848294e879181e01491900a32f6036321129011938085c44ec9b0140cc2f7ced2c34df08c7c218c2463e19e2cd814519187cec68520a58421b0c48691a23d184e0482f7c36a797a94998e628cdc0b02d0c5ca4d4248db04490b05dec3324d798213a097829051244e1609c2c133fbe76198298f490a3370cce82f3729230f5d))
(br 111
(br 162
(k 8 10 0x3b111081ddf20aab6853106355442660372c0f01fc6631e0687f19a3aa85a4822e5892631e115542133084aa9216120987e074ec1d29130f016ef91495542c01f5e4e20a292822bc878998918426f8681a113f03c42620b4820b42f7e340490e450b17111151e0b1ae5582320ff2a22e0c791a3f9f8645a168eaa08b12f208a46417903c07a79d8dcc81899eb81a2dcccc4b155458f1393)
(k 7 11 0x1143a46014a6740501437cdc143c8c4e1362646059380f2311417260a231a0b42416848282913069660eafe8a6220e9482918524385852464e320342c149680a0d0b930da1602db46d22c9968250b0a4b434240a5dc6493078982246e2a2826a6149684a1a4609b8c463166c250da0faf29410b2731))
(br 105
(k 7 12 0x1b3b49e10d04a634140461e0a5214c3cfc2a71493df0d0cc230f058d9d02e1a01e52112306aee120a324aacc35b708e66352cd4712bfa028d44402ce83423350d4bc76e086cbccb1047823fbbd1afb8ee218d89d1f14232182e0f1b04643c120846431b2f508782412f290461e9f0d81ee6118253e1b29df5d)
(k 6 9 0x5a6211044348b94ae8966109174028cb696428d74968a0a41496321e460227e1098a582d4304887590b4968b1e2dc525a0825ed20471db409473f0b5d49))))
(br 186
(br 162
(k 7 11 0x84369f8881182634053f1b190250fd623b1117550d40a1a8f86aca06ddc5c640c0cbb81a1341022133b01464148ec4c846c1b2484a1304c3221653e81a4f641f81ac44213e540f028d8ce784b8c9791a39104ec9712e26051b19992701)
(br 112
(k 5 8 0x19370771937422624606463120c904a5bb3202014643ba9988a411c5c3101bf1103)
(br 102
(k 7 11 0x11c210112ece00bb8c8aa310c427a981f366010502e49b2c6202a60082848cafe8e609e26020b805bc1a0519290aab265a24cb6d20d1c5c0c9f91a762918808192287eda6a0caa83f832843f45048c80b7817cfe0d62021f4bc0109190511)
(k 7 11 0x3724c0414868fa81221c181f202848c8d822829b8113555037110280537532f0321705096d082520fe84241884443c293120c11210779b0d888c82af8418988432108644414114aa99792620988621a0ee62421905090123))))
(br 196
(br 170
(k 7 11 0x1260b17441838c8b2aa154dec505012300b0168f266aba2a83211010504432430048c1c6c010a5740042c126a3204b7402aa5a0aa1301b7064265dcd03104d5406dc192ee6afe84e9ba3807144e8c51c250168d9a320e2a804591642eba8e220882211c441c6cde2d11c8201ebc930587c8860b474f5d2903)
(br 202
(k 7 10 0x1103a384202a4c050b11015180609013268e058be0b03041110b230481208297110bd993018d1260524c06230f9d08d26032f82135018582d47368db0212ba521182908df81806be14c1dba004067e224980f94f03290b02c149ac980a11cd40189914064d3fc0042c6d0535810919)
(k 7 12 0x11a1900f340a79486427aabc9e52625a20c5b1a2900ca32700c46668a42c125a323e1480432623010380c2cc6f7040454cc4118d0045e4129e29501c2216a66201627c51694ebc231a021a80caf5d02e4603110ba6a0170791bc82c942206aa01674271681d0f03d41c4a210b31012941)))
(br 76
(br 111
(k 8 12 0x160ca62165a044fc323289a580878d2d94088231a31106191b14c058d41052827feaada106344131330b270660e29026620cc4c3d2c03c4d2c279f2f06d82be04e22621053f1a0b7040f19a0989486433228110c8d8721481635049c20938725a7feaa164601504051b02129134b00a722098968155047d42c8d194460b028c8d8190b04c320a963e20d8198d0342652ee8f0e40d6dc6429398d3343329312d9f09)
(k 7 11 0x2d350fc648cc2c648cc2d0c19ae8c4245c104e41b330b27070b4b10489c1d1c0450446858d85d1b09259aaa812c3cd402c3c6c05c3c2e7c1c8c06c350171e7c1db41acf805351b610919))
(br 66
(k 8 12 0x11a390882a08051110a5806b10fd3a019887fda968e2f52c0283d74221a8263f033109d1e1f8580a0948088053f014b95190224e8d0e40931130961102207836203982064b13f6a38ba088230188ae8b849073040c0188c740488c74141d4b01130ba0088bb802824e5208804cd304440c1182846965892c20e69496222062607202824eaa0440442c0dfec44b08e08038166a92960977199f)
(k 7 11 0x4e0300d54270194892931550c0762218865a27064d729031f0878f4911e03260fe8373206960b8b42c4445c6a8e22524162cb92920e13c382517028440c640664c2206a49a84b14928051903a45b1208b8881aa80d0a49633260fa1d1b190881841273281e116ba484a06620452c0603a7fb14b1906506412709434190952c1b4b23a6993392d55010b))))))
(br 60
(br 146
(br 112
(k 7 9 0xa4c931338f490311710e760ada0bfdf295d324c4cc2c07c6855871578c64130380e11e3310fb87fdf1b46c3208882da33310b0100ff04c44f6c55099ec2098819050ed1226963ee08262a6064141487e89a5ed9786f9054d5459bd9660da9aa8c87b06cd8537b41310b2b)
(k 8 14 0x174b34b0f62e0c828172f310701a160a6d21a068c9685504c1a62d296560141a161b41cca4a61a56625a0204cb4036a21e320a1cda4321a0c84406cc89a58221301b118d1da2610969881b41ea35e2b28d15dc11148d8c8282103a3f602d795e5a2662155a46434064c14838ba038c85607310d11a290d00f298f071b012ba0d212621a0243506c7ae8358f31072d0189fccc82411082620f5d8f3511a1a31074b49))
(br 186
(br 102
(br 153
(k 7 12 0x48ca38b14d250529a14a3ac8da0c8785eb22689c94270ca3aa84e2984a62323988421073f0ecfe1429e32214186282a625c29771927e0dbc4c0404c7e0306189080bcbf6863f40706c3d442880848c8281146d357c2388a9a377e0da88051f505232b1cf0917)
(k 8 11 0xa6aa51bd8f60e06813108fa808e651bd84aa65604d250d73109482690e6894a119b343fc6cb8340d210107310340d0c4de2882afe8081b66b78af0d89a98021a0090746091e41e06cfcf202a20a5604ddca60941e1e5dc054414010d026de0d0129e07a8828d948ee18a54144c4347e5c920c6543ea068a20b9e12068fc269444cf6522f944146c1c64210142e3209248268b81464295509afe4f31254b))
(k 7 11 0x192b0141a020700c8a40424341893632120e3ea02414451011f50905001211eca40a120e323604d541a03e44c053f0b8883f4502414641b45c6d3109074b00cbcc09582b115186d3110e02a6bb8c80839cb88a8f6c36838da02188772fd228c95c081ea438c8c407067776d24bc00a48321f32587e1c1ca8492aa053592289834e4044b8086292a30022ea31b192b9927))
(br 86
(k 7 10 0x1f50901158c8d839016d252192b0191b9306c2404340d9f873da0611f524ce8d948091b1907021e328c44c4071053e231a4e83fb737812a6628e0a682c13104635546084b8386a09888201c347c0705c3c8e36c1c4c6e74a4c101c530fc1444298388e23da8fc050f293ff01c22299f1b1903)
(br 76
(k 8 12 0x195d259a82655147621b258c9582d311344c0ed88280807b111c16aa864d419074b4901c95aa8024f9794a08aa0426202521b21c1cd54060c22958c8aa198ac0252823e2011ed01310c8ba159894cf8593a0d94864190223e2aa56964e2a8640c82818a68621686d745ca40bcf8c83b68130318f4b1681a3ea520d8c83b08960ace4b43e40520e0c828d8fa862068fa8581901c3229319f2d0109)
(br 66
(k 7 13 0x1040302c3f030049d040881d8822962083f114bed4712c2e8189c010485a09492a01d889202e221249954b1902c4b4903216066bc19114b0928c02aa8a444084a40e624b0efda238214812aa12d5420ae94888b82204674d77698a384b12c46c5547720948984b771da2382320600822e6088969252a3279f)
(k 7 10 0x11e0f1023b60603e52658818d8194711e6a0355494b04caa95932024e6b8529a991548fb6063e0a403191b0551ae9e1d291b0325027552b07358aa8a46c0c440364c3c41903411038d1b010b))))))
(br 36
(br 102
(br 186
(br 161
(k 7 13 0x6d929b605c0a3fe9351110bf0725b286f350b814446d81aa23e4b2e01e7e6a288280aca005db1f31925105792f8783f0ff07a1022aa2888c79db05251b14c2f01d3c2924cac1fe4f510501c368c7909a61070bdf84812131285347550683f073549)
(k 7 12 0x216f258440de4ae662a209c492f1244bb262013792308af22f0f9edac86f3f3508629bc91b645c45b41287fa30fe569226213107e6a0c4db219fdfac97e2e228e0270636090533113490a4940ba09cc09c6de4492f83026174bb11155))
(br 196
(br 170
(k 7 12 0x97f31768367e320e316741b190102404e4c2404128c862020f6e04c4a0f5505a0e325dcd0175551bf86d87aaae8aa134fc020e00828d888130cb78b4bf20807af6d8cb43474f5d007ed81e8e9eba134140e1d0af05bf41111b29)
(k 7 11 0xc805e419bf2d0a7044b8b4647c14c24c4008442634092941045464e9541d4eafe81283c0f3a2f926f222029f1a0045624c04257f40f028f6053f0701e053f11190111d5fd0646608a087f802838be1f3a01e7e3e23201ebdb6475d4f291b))
(k 8 11 0x109624b11062824b026c42ed892fb51c259745d04c05371745c450d04a44ad8805c44027f2e04926552c64009491a6d8c8366da4948f9b61b4b0abb6430037edb79b10b1012c4443c40c956c4412e9484d474b490647ea12a32f9f0411bc6c4634c11bd04c4104371b3a2087cc51c14d04c46284504371aaa60824c04257f4298087e0a220fc840a0e363260812b98a73a3e29f4101a2701c92273a1ec07973ff191b2951)))
(br 90
(br 92
(br 111
(k 7 10 0x11f4e0c9544f9c8988d0cc0a7c2a84e3e9e6cbd43501a21678d2a89617f9e6243ca5aa8e44e4c04c46c41bc48d435112ac6879414f9c895a71e67c17e87d42fd1fbdf9e6046c641404e3d04a200e13338f9f23c1153de51e82084342609c7cad385a043524f4796cf8071284dbec41694de4078f416731)
(k 7 11 0xda0c958dc329260bf604f28a8f6d3502d553928c72318694ca72d1546c64ac014bdb44b37d7410a263493730da737a9196316113f0219c78298bc0b1b6828b2985e51e084a6da61811903f605308c84c6e1a8dc31618f0615dcb234142b310da707))
(br 162
(k 7 11 0x185b6490028cb6838028c80555136d1542faa6b2c621a1333018108427c286c6461369241c0f90864dd8c002373f5b115427c6869681b86804b505e413c34353f2d0dd2762188132280c9a0c7926810fe973f29801b7b13f567853cb1b4c40989fb554501938f95a7)
(br 182
(k 7 10 0x333f52188414fb6948da320e00b12329a8e4390c8da3329319f011540d1b4a34707021819f013101c2909ead3473e014a47e361a83102ed8380a036232ce0d43cc980828f60d604141c9b4286819c092419c09268c1c19839949293011a481072146903c5164c046903a486988896d869461b946d21a6a0a6a36167428148b8631edb0249075da7)
(k 7 13 0x339d8640d1f58a4c920383383a380d8100f1a4d0280b0210c9b380ce8072a8527b49a3b3ae82b6da4cc651409a44090914aa021a1464c2295c09a431cde6cf7e045cb1f3670948a638d5b47d604041405288c2c6490da52309086a0b020f107191b))))
(br 66
(br 112
(k 7 11 0xfb688a8c27ca5040f51528662c6920e0293a926e05292821254c493928c954919632b14462c684649310aa46728225c8d2c0436a8831131429618828831e1e46185440c404310523e743c8c860e13b128601e5207ce899ec20c6864148c3dac84b139d1eea41dae8963264ad4a434af8c682ed9b852d18059553190a5a37f087824153312ba7)
(br 92
(br 111
(k 6 9 0x2694e1e0522655416f06204e3c3d0423c4c3e9d4c0cf6b028206e9a3fa790261908b3c0d880cca9e43e9c14210418123ef4a40c63c3e9c4c0c85c3c4d256d4a78f13554b)
(k 7 12 0x1740ada0641447d3ae8bd550ca9d2c3cd4130e422190669c1449148c6aa1953a995892134fc21e48b8881760422da2e24898429d2584534a401f639b023180fb16760d19829232014c407828a6c23210564c20513a707092520d524649d0df355de70d53a1e052bb52f6236742094ac574951905a737))
(k 5 8 0x104a437b101d240475c324d3503835db374b)))
(br 78
(br 162
(k 7 11 0x1260791c22966ca363201e7e374e9203464a72329d241c0cb18a90bc984ea3c9e4846e591b6c46c4c986d39b813878c5240c8843c624624cf833cb04c622a831628628a9e41130f23154118a68aaa1e06e34840f117e91422a0bc83fc290a43c233b3f71393a701)
(br 112
(k 6 8 0x623906ca48c56020c91b19124e4ac2044645192b79630a906b28dc64a320c32ce51011f)
(k 7 12 0x29cfcc328c8320a43e1e2ce0202959d4ae8d20ff44869b8058d01464069e4c03804930da74900d0c8dc448ccc4064c0341d74010cc1cc5269cb40c6042d5506ca431670100dd4958dc1b071963019338d80af807191f03c1684c1a62192b00a32324a5beba6e0c805190acc724125772c0a1598868380f8d3040a6a5260a0f1b191e4078f3101a723)))
(k 7 12 0x68f7534e4fb60092cbe031450119f1a19379b07b189983c1c3d83f04dc02666620fc1027e298a2cd80c7d39180f11f00998a34325326c34049b07a72319232148f80d028ca74c92398d392e0a49524314c403f5cc5148f36dfa7012751)))))
(br 146
(br 90
(br 92
(k 6 7 0x5d05a32560286aba6e224dc3432c62c31e0e4985a084c434352a8c8586a094269653558f01)
(k 8 14 0x12e81880a28681c7d6fc690142ebf0706219050680858020163eebf0105126021a0585601bf0701c36915e4455fb04119a9858fb844c982821330732df809882951805bf498054fddb0d375d2d0b120a5405e419808585647b0844bc89b1e1a6e08d4503866279665791163c10998580df86d02d55014579026450aa8a3ea037e0f24694e3d14040413127c6a280c4afdc980d37db4b))
(br 78
(br 92
(k 7 9 0x146419116245eba1e0cc4c0146c66a42597879586f82c680a3201e5e5254c4ae952966e0ba5fa2699ac80ff351987cdc18a74cc5d0c82878382a84d2cfcc24c64624b3f71fd01a5207094260c4fdc3d2e3c210428210969882b115dcb4551b190b01)
(k 7 10 0x1c5a0af642c448a46c14ae96952172241e0a0ee24352c034b4c405068c8aa59898352cac04c425a6200a05e29698c4805a99685a325604c1e0a522a80a1e17ec8e59a2c6908333f7134b0193))
(br 66
(k 8 11 0x703102b6a88056d00b0e3ee015b4c2a2430700a9a016250c9d176a40cb691ad20bb66e0b55fb89310554bc912f642c508748269530da0a134bdb053413115495134b1f72b2704b271312a320a03e744b3dd4895db0653a1e0a6e0c842960783f14879bae9a831130c54c2112a3fa1143e3c4d2c3bb190409988532b19950642c1404590087c3094802629d0f0e7375d3518c6a6f82c31950f050723)
(k 7 10 0xd03862026600c3822b0896671e2bdb06601870aa32169895858068fbb08cc199f98f20b1f7015109c198049e6c27462660e2366cf607f879b82a8c8671b3619914c4450f018f033520f174b20f3506b9202c38341c0ccd80f2a8c88a21312d010b23))))
(br 186
(br 90
(k 5 9 0x1bf031181e5bec4bf1903671440700e0f8828c8d8cb3280a58fb8010701df80193231f5)
(br 102
(br 153
(k 6 8 0x276c86f1146f647cc0d90764011069f924ef2a22689a0e07cd356423a992c5c0d8fa845cb2264de406fcd91342e0085c19058fd05c6f0145a30178d1fa583f351cd5473016f972f)
(k 7 13 0x6209f46011905027828c98a983f7b1cc12d89ce5cc4d90022fc7cc5f2ade0d972840a11764a2db5f8f98d8c9581a042032e58d19886dafdbc1b2e068772f05a33657e5f80aa2f236320e1620d9725518ee1443e4a0d970bc770da32646100df80abf107cd85446c64a406442025f92cb8652682681464423e29799d91b4b))
(k 7 13 0xc20d0280aa34b8093a887e61b0648c07064ca562881c864ac7ccf23ee056332fb223012704207f6656323624c472e08c64420ca28d80a5cc803888041dc641c0346460e72e2200aee33461350e3ee0892e32a22301272f)))
(br 196
(br 170
(k 7 10 0x4980e12048a3191755409864220a025e4619a0ac50117e02120c959b25f9b33a020d97edba30b734641c07eb202f645d557411c037e2ab342f646c4409865bc04c1efc08df82f646c5a1b236825f8250bd917b6cd938efc170b474f5d2903)
(k 8 11 0x11aa50a5465a25c03bd310ce09462925c5b1a528a32797003bf092d191f03480c034702c054c24c40049c076e0080622131a01af4017432f0305888b424a50400e027f0600c68038fce9484e0b19000ec8885a8c070029d972fc0bd941118d029ec8583816223208a4cf6144644f9d1f3643207483b2221652060140e49ae948a2552380a3cc980c6803bf49893975119091b))
(br 86
(k 7 11 0x445206621904e02c2e2206aa0220e2313978108580894130b888194a088d0231aaa29022aa15444fd1a290a6566c8387e2229190b031b01c290093817138880384407b42b08aa988023646c1c53111914818f80c8dbc8008d8fa8fb8028320e363ea0f1052197903bf031018f2309)
(br 66
(k 7 14 0xc0300c4603da2908c95031907e160313bb4bd4b80113b502439013f013014dc5d17034305c2c44a5040b8caf40905c05e5e1409953f19110243f0301213988fc4443da04d04a4013927f2a3202960076213846272b08cdc2a82c89aa864142f62062200f0bc1231380878816031b75e114b0076d00c7918487719a39f)
(k 6 11 0x9300526160590c03ca46d464f3204d218f9816342272602f2377e12c6e6419a0e3205ca684258a4648d0caa808b1138b1c917550b56f9077245ca4b119111b0b03)))))))))
(br 60
(br 252
(br 146
(br 112
(k 7 12 0x1a069899c7a48056d09d8d1886998580384443c6621f708a2287052320dfca1b6fc68c445b427c68a6626616020ab0ea112a3a608f60c82cadf8fb81d4b3940d074165464e56098ed9796659ce80a2214c44588883f2b3190514d6259a58c51d54598c83ff2906ccc5ec18838a531690d0b2b)
(br 104
(k 6 10 0x234625d062021a23ca4008ce3cc41c074c8baa236009690d0ed338f073103407cc9aae9685983574111e808e4b063c3cfc034240d8f9508a418fc131350340d31074b)
(k 7 12 0x174960b814058707166320702985b498868aa8703fca98b4d98352cac0279a625a4686dcd00e45128ccdbca034acdb2aa6621602058b3036a21e320a05c440f3483f0b47552644d2c18bd231bf98b486822130266203a1e7e2218dfc631b19050422883c4c5609689988aa63190d0193)))
(br 186
(br 102
(br 161
(k 8 11 0x668a226809d8c25204417084041cc42295aabf81f55009a6e6bb86c5d2c08a9b664a610941112cfa85542cd34a24a59848b8950900da8a3895bec4411149f411a113e3615cac532ea24f848980b7843a88b8043d3d94222afd341eb347ec3ccbdfa89883868e306d4743320080107c8da6af831970da8f6c010b8487779003bb9be5c055c290443c111e4ac043f071b5105)
(k 7 10 0x1c80872aa1483439419cd54188090f187492aa842290341c12031a01c12da1286c12aaf605dbc3fb15cc09b1310c5ec27dcc52de4aa0d2d5404804c4851c098529a14a3ac8e6590b14d27250a14b3b5889aa8189384dfc096fc9c7e1353ea13b136f0107eb11da58b8098fc060c3f210511))
(br 112
(k 7 12 0x647cc191ca8de604ac08a8cac189588701e5fa02a2a68cbb8080cb487ccac08a8caeff6c010661c1894232411f3064bf48a57026b8330e0c495192b064620fb6925e07d1f31101005241f4183e324b870a300b99880880bcc180a0d01404110de482209808b801793113e7779a3192b99)
(k 6 10 0x10be032601cbd24930241c7d4071460c0100faa8c98081f5010905038c8d817028883b130762766395501f20a320c8685e0c862720d09074b)))
(br 206
(br 130
(k 7 10 0x1549c088b41a024ea384e03558d09c060345a277f0105bd2124ac120153550e910b781a39882b0753a0e92444049c1d03a4a1a10894f65a9d144de2206520a4040e0341c0b01270511b3794835b32a81ec20229b7e5117e90319)
(br 202
(k 7 11 0x551fc1a3401ae9488d134448d0cf480be5a4c1d4dd9019274443cbd45d475129035f00c08d9808aa012eb98b3870440c175980c688700a98a36632018074205c0c44044740d2602056879fd27810040c845bf40d44a42ca30046d00c0c680d530140617b300a6a03a31909)
(k 7 10 0x5d35a30031a310b234171908e628de90048e19a303011290304401ae9482200c985211031900c032500c44069bca4a602621782084047a1100c11008581e9a8582206bae60240c08d981ab3298238a02171a008f422022565501a567a010b533100c1b41e62923d2700c628093bc806d798803312e9281a7a110b2941)))
(br 86
(br 102
(k 7 10 0x426239e30fc3913110c4175d4701a82c100e7e5d1b3d1cc0885904e5540140f2e00a8ddd5c028081c3e07d41c22178207f9e0acfe5ecd46749ff8119774a8e7c6c64065dd5c0b0025e1f0342e7f040bae83504172380be30882e2683a3ce80287e9dc7ba53ff191b29)
(k 6 9 0x360c852361601e36320c95836090970bc1044521554c246c640414248c82b8aa3633520d8a41b19692b0f4059e98816551e9c80f1059c94982148d8c80868322907))
(br 76
(br 226
(k 7 10 0x1c8389c0287c8392d058481084714c419859c938089618862561c8c4049c0c5b41c2d01093d01305010313506a5a48175b4bcec20b68cce43b1c958623901272901b052b12d243906c04cd3b86cac9c2d0919)
(br 236
(k 7 10 0x8d856010b134322b4b0210c9a87d40fc9254c52d24038320c82808d82c96120c4313d15c18bba086ca4950d8c8382a8f656c4ae148f50412d549d293242e33660d1b2b0188c8a5dc0c8a5dc2d5c05aa8317729410213f902b83c56fd0b1b0127)
(k 7 12 0x274723107042620381634104c4b40a720225831070c49d472b18b624101270961883b683602127a0cd2b7f62938b4158732b270bc10299395d08725a82468d85a03e44c1d89a991cad2d544109b82164b1466a2b008d81662a786cee10ac4ae058dd281e331c8720204e74ad049c13ac4971e1b4929)))
(br 66
(br 226
(br 102
(k 8 12 0x18a4a8c08534c44b1711034391305c393e89888080a0acc24d3112e751c0d013d1cc3a768765d6225bb8175d06a09487b66d882385b8c04e5d201b2e4941292341d3d24a5962410900a9a029384b3b1fec44cb13f812ba58a58b88aa811e90aa7208f48220b849242b088265ecdfc0b8fe63639a022494bcf12cde2a80273ce0353d4df9b2f8228c44015189623ce03c11174bcd15c09a37f7719)
(k 7 11 0x269a888042c188f422da2c554320365cb10f13d1de8c14bb477550b112b0ac15988567201eaeee323ee06422da1888e068e9c8647f112b0b012701c1e2009383107052558f06934326a96920680c8695819052eb685809b69e817cd278cd351dbb8c89edf554b09))
(k 7 10 0x4104403314b072119500d5c82023f84fbe02656c42cdfd1dbe960049c008198a09e849df13aa357770024e008440c9282522b8494b1b43ee14a8c0d5ddc2b99a3e4e2b8050b88a58185674844174b030f100c96920b8037f12c3f03cd1f099519))
(k 7 11 0x4e0701498fb102aeda64ac9901271f24c0b3e9478f35071a1d648b1e6aaa929608e551b3f909b7edb1f335c088c8a535320c9544e8646d1f6c7c0c015b41c0d13a8e19a103905192505247162967f0daa93889582a8a46c942a8a46c440c0c8282910e3a4139550acc49c148d818148746414690d93010b)))))))
(br 212
(br 146
(k 5 7 0x2342d31010221446414148c8680c9862189485231070a62d312b27)
(br 186
(k 7 11 0x2883ea03260320201a1f80cd8c8211d8098838fa84801311d8188083c1946e904d015f00544a42228802a88daf8bc1c289285129011842e01091f5190300061c2b8c4054656325e3ee0060ce300e029a3206188f3060440c1f88a8c1b1f32b199927)
(k 7 12 0xa60201d18190a387192b8fb8221b4c43202164e5195c07088a4078467c67040c125e17404ca41404292bc1022022a9c8662b0c404a43657270012d9f098128c222b0078442c67041489868080506808a41b19091da310273a520a4042902652020d82c1ed42b9580a520d83878a6051119c10351)))
(br 236
(br 112
(k 6 9 0xb1017023600f64290c978f8064ac7ce643ee022028706cae6406434232e0223e63236077ec602ccc0c41c52df0b01006b4df9787dc190b2ba7)
(k 7 10 0x1622f714f2ae507e3d14a9cbcf7c1f5897b85819052e80e174323eb021747d544240320217b20433a1901a7234ba0086a8c98d805c0f2384674a46d44b120c2203fa4223202c078f82e7544a46f64010c81719e9148020e09e029795110175f05c037e323601b2fa6038294d00e9b7e09191b1f56303))
(br 220
(k 7 12 0x99f5897b8c19f307940465dbc830d6303052ae06302ae1f58cf83b310da22468a404010d1fe520419001bf088181880b986665bc0637e2206468c665fe5d8c11a3107b7274622be9174a5be174e4e062020ce081f2af020042c0109a72d)
(k 8 13 0x29c9c5b3e53ca80e474e602c5edf633e4e02c310102d55033e5aa7c1064de60ae94ea6067040c3b1464fa5c05bca63e05d39383ea72de50060b0221603b1409467dca0c822020593d38d8a70d9ff86353e0979836e50164f4e7ea14e125a318185d2f001390b0055e041885d393cfd28831f901632148e8062f73168162fb1c1012e68316ef82700e8c7c03048d828818f853310bc1e520cc172832831b03634f3)))))
(k 0 0 0x0))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1000040004110000000000000000000000000000000, 0x100011000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1040004110000000000000000000000000000000, 0x1100011000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x140004110000000000000000000000000000000, 0x1101011000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004110000000000000000000000000000000, 0x1101111000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x1000000040004110000000000000000000000000000000, 0x1111111000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, true), (164, false), (168, false), (156, false), (152, false), (160, false), (180, false), (184, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10000000040004110000000000000000000000000000000, 0x1001111111000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed5)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3.result

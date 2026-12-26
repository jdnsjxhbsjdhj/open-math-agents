import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 81377 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 155 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4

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
def choices : Nat := 0x87d894421d0bc49ea1b07041fa23853de0d0481050241f843bc5ef3570583cfe138cc182915ba5c6e780070921874385e8cd69bb4d2e5168e5f0fc6f8a04c4a18bac6a5a792a1ecbe6f3748a4f7810c58d90d0ddf4dc6b89170ee4c3a9b4472c26c68bf70081783611344f03b52339b63f640f8544061b9138c01e9053c554ab10e6381923d8ed53a2e91a6b55359c4cf37349d8b2362dd1248391898c75230c182d42f15c78cc578b968502e340d0923fa1d529f30b617aca1d1ed26644ba9560ab2b138987173215664d64ad8a8912fa893a79329dd96b142314cea3212b4a2592214d847e2d948dabb5a92d4e5d332e542634ca04fa6f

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
theorem closed0 : ClosedState (140 - 5) 279 (0x10040004100000000000000000000000000000000, 0x413002492090000000000000000000000000000) :=
  (br 109
(br 82
(br 100
(br 126
(br 137
(k 6 9 0xae20485e22a662630a3c8f0f702b82048442a8e088be2a661a4790c1788a9989843b1db67)
(br 129
(k 7 10 0x2983514c410c435f532516c0bec64348b19a9a2a3b389e4313c765106613dd7a9e5f68a0ff549ea56a7b88698e089124514ddb5170676ab105615c1714f09404b26e31612116b11525330b2c48b9701e222c3c4245f315478f11c950485494cd9c589284a6658b942e2bc14313)
(br 123
(br 157
(br 75
(k 7 12 0x1da630bc44c0ff98c7c44f8d0f90fec4f9589621a631f19107ec0ca358db67f61321a4fb11f102c2627ebf59b831a7ea8c65889ba82d2b75dc5b66e1af6a06a3ca62d712fb1ab5ae735c640d6b8e2269e9a35cb40b0cd3c5e2269f227c9141932c5f69f6ac7cb3a1ba9e02cce5a5aa6427c899ba787cd2863071af1dd134f2523dae0c8cc3419633f93)
(k 6 10 0x3bae8ee128bee7fb0f9178a786c87c8bc53cae743d11ec60d3f0575a158688f2d09a787c80dad04d3f5dbd40d6504d3f60345c161f219ee8f40b2511))
(k 7 12 0x23c2fb370b6d89a589b91434b14b88b0b2c53e3c6ea79621666266d832e087ca681adb23c8fb5633711ec68a0e002e7eeb45e2e2331ea1705f61694dc45427ee8ac06e48b3195a0117450ad2e178b766c44c58e78b0b06512b74f7113d7))
(k 6 8 0x36d0c1a6515016392fb0b63c04114640f947e9c97d8cc531c994c2862209f271372286315432d07))))
(br 119
(k 7 12 0x8b3a11f3a6e0e7d950b64310c0e8f7931f676540387afb081508ad86e0f070b408160b50c1c0703361229c81c543ec0c22623a187d8e63908c1cdd6c440a92e2748d0c1cbc421838cd7c3d9c392d88b0b102d58b392fb11616398f03fd530cbdbe9aa631aae27245049a891a8d840fbd52f70701)
(br 111
(br 175
(k 6 10 0x22ee43e49a190985853250702ace8128f5440a2b44fc40878a38260486827aa114ee05441b80f18b13dd0127228e2c4ca306b54dc3e418ce81c190f101f21e12a2160a01c54a325ab)
(br 161
(k 7 11 0x2b5aa9b0bdc325f6331166ee21d70f620c61f64049c83e20f11928c4ccc390bf265ee289b872438c9d6b60794f44bf62812fb0be36634b6a26211702eb068c8dd4c078ba8199da30a33a2fc9c589b8828328bab)
(k 7 13 0x1304f34d704c811932881099291c3c43133a8828479d4983c407c8ff675263d8c7954735343e87fa0f10343e61c671186756747d038ae4c3eb1a0426a2c46199d1bea8935f1f58d02558df54ff4168c3df1f43e5167526b7360b43fd0d071726fae1ecdf34bec0af5d9aab9d0f899aab9333a5)))
(br 123
(br 161
(k 7 10 0xcc636a89e31b98aa1821ceca8932f70078fd13728d0c54fc4aae4ce6e4d9c466261fd87ec0f99d04d5a339ba27631a56b9daa5699cbec91165d6c7449d24c4f9d1563432b01f65ee0630fbb5b918d62ce75923620a260564c03464c722308af96741f68638b5c9d00e2b9db5630e2a32787c87c459c89325eb3aebb1375b)
(k 7 11 0x2180e43639d0a8435d275867c10d3d5b3a4e80f99d03e64d6d74c23355a439d08f56cea4d0c543e90e7526bac74a03e22ab6098431f107a7493164c73a560b41b3ab69a1e22748d1e339f034261b84c0995a1e88038a9f9269d02b3a8656c602a1f32615b342bc1169821a130432d2b0f99d5ba567))
(k 6 10 0x304117a21e4ace0a08b5f145a256261628a5c668f6761848195ce9a568fc117c26330b026a202a530f1478f05f64a16c94646616cec30fb)))))
(br 92
(br 120
(br 151
(k 8 13 0x98e45ae6169eb8899719f0b47dc0e4344786996e623c34e73e9e23c17023988616ea03416033e3333620f54c3d0fb83d5221c9627347a791e33321a1c8581eb89b9697d8034f975cc0386e1a027a5580d5101cf556025d8f233ad2601604bc09b6809eb1f17c5f3ee616632e25591c78392287a9e8f981cc08390d29861511f3714f00a519cc08570d2984f52bb7893dc5ea3e6e2322ad84ab8f08f051ff1323d5)
(br 141
(k 4 7 0x7c1f1424a0f838760f894070f9190f18f01)
(br 129
(k 7 13 0xa603e64d0f1c109a5e22b6d13012269f0349a1aa2e4f14dced4b92338898788232d068f9881343c7044c510bc45626db02478be996f717ed40cb7ba3c4c2c4bc4ccc2187ca0ca2518bc4b62b136d0b)
(k 8 11 0x611ba261bdd6c132b0b0160f89b08a62d07c4c1a1e207cc9a26269695f182f1830b48f0b0f911e5aa217883c42f10fb7b89a562702da11c7c06a8b68f43d0b0161f223c35441cea8182f7610bf54f4041c3302c240ac4d3f409a7e85e20995a6c086616e8c562616da20416621283c416a626a3c6eea832eea6c09880f95f7094330f99f02c09d53563c3c54e84450ace327a680f1a3144af54a30b136d01d7))))
(br 114
(k 8 12 0x391444fd45eb936fa261f5442f1f0faa23562d263e04c14fa9fa022e0bc02fac222f54d54d00605910bed1e02ecc58fb3822ce43e0ace00f1195b0d513192f6f76d0459283c774251443c764145f24c5f2fb39245162606021609b26f742bd913d71443e2b04c5a2688c2b1308c353f415987747cc3c50db4313382f115b6b0451078808991c1405898078919899d340b43c5b423614303e3)
(br 111
(k 8 13 0x818b0ce9a8fe305b0f1470394fd8d11fc64fdebdd0468f17f5c78e7d7403c63f753e17dc7ec9a23c8d6207ac0cfc581e25f72af745d868455f71f48a67d607aaf6067d3f4bc19aa2d7dd5b1c6819f5d19a033357e62cdd3757dc912d57e4cd1fc63e20a2b61e204a1e23fdd76f70160f13301f22f147cafcc080f94f301c3c56e26742d2ac8cd730c8d7dd1e2ac321a0cd181a0b4f90e416d706a689f24dbb35ed4ab23331eca13ecd99a2468463ae5f68f8193a5)
(k 8 13 0x3eceba0a18984130b09044f49327444057ad2eea1f18f883d2044303e44f8e97667403e44c1189cd81694c8ee43384c8c350f8e4cac1f07881bb3ada05c6bfa9300f8878a6f19265ba5dd38ce31f38cfe7d7409a43e3dd09bc73f065eda0f45b17b68588f2fc300a02c6ae89a9145978cdd923ce8fb27021f4662b0da3304978d28f88158a62b2f1a51f4da1e3b2479d2d43107cc4c8cbc3e958668f1f93e3a1))))
(br 76
(br 114
(br 91
(k 6 12 0x7dc135cce6b8f984783b198429838061acf328a1aa156ef589e0b6ad18af5c067d130e3890aebd080704aa60ace1281bbad900c4a3fbff023ba2b37aeb82b33516d43)
(k 8 12 0x49dd9c6ab3943c624c2b82433f0faff6120ced7e3770f18f1f4d501335843b898260a01226dbafc69fa0fa021dc5627c61215a014521b6982fa7ea2048140a814ce840cf5e84110eb89b5091304a2202b464a5177436d0b02c09e09822a04c958222608222609af998280f13115b2ace090310c0b0682b0589eb848263076c33ee89a188995122d58913d711026ce1501a1367dd776d21))
(br 98
(br 60
(br 117
(k 7 12 0x478cc4da98c4075d9a11c660963c25531880eb8039abea47c94433dd0041532804fdc3e57f44702cc67a335f311c2a088dbc61e8ae48da3d7b334ac618a9987e832b09e84add07c82a2f9b743c40b3642b5e21f2260a998c20b3d6d43)
(br 111
(k 6 10 0x2fb11eb9b8463e85318a788f5cdc5eebea11932262f713e56a168348c2351eb9f4dd7f40d058ac5ee08547ae7d37ad)
(br 123
(k 8 15 0xf9068ad9c0e3d81c64338f98ce462d450b9137af6bca3f103f5d53446058ae442b338f987b058c88c1f303e5753e644c616b97b8d706e48ad363305a0d6b9099c07c946d42cbec211321ace13d9d5a17620acf44f158a8672d279ae321ac638f5c07c9684c56cc8bed1e1ace466e1761fb97aeef19bd407cb39c61e2ba37b88808d4f8ee41104733c61a2f72b03fcd7678ce0b3713f6dd2d04d3d8ebc4cf27983fcfc10a78ac1618e640b159ca990d37670f91543)
(k 5 10 0x653d08824131bd41e22b0869e21b284f2fb371fec64559c198ae1807153d21))))
(br 48
(br 111
(k 7 9 0x1bd4ef4607c958566f701e26ebfa0607c807559fe88832ab03e5dccf106afb878a387d0dd47aa9e611ca20e1e31223f5c6303c5d23387ccc80f9d7375fd056da0cfca8a3703ad0bd4c617bd185eaef728c87250a8ca1e5d737d515)
(br 123
(k 8 11 0x1b87cafeb3ea44f0af1430f9ad2b030ce2f15d0bc44a3394d486609b389bc607c8ff6b4aedc5108c485e213c7e10c1d9c3e5742207883709ea8ce861f257b2026429e2f11f81f25603e4af5c27c785e28f210715a13d70bc44c908aeb50c2c0381a0f9774d0c616119693207cdc869b80e4c86a2832a682c5a1f25e88bca58cc8688a0739b1a185f3996a9aa1f3bd0652d53d34845645e5136715)
(k 6 10 0x2a7a1104477558a9868e0071515a1f256ce07820b513c3153306515670dc472f7073d210f403d48451c17883c41f29e184a69f23aa6f1be8ab330468f613d15a1)))
(br 72
(k 7 12 0x676f502c0687cb3b2887c6db6e1e8161b83e686ceda184f55a17af182d0bd50db59cfbdfba0cd53e3a107faf6228e3068430d088437673d02c0589eb809d7883e53cc617895bdfc63d85a1845098f988a139903e4dc992f47cd0d9db45400f82ca1e886ce2a42091c609ab4550c150dc131f326b7c8cf997180f9de87cb7a863ad1543676d03)
(br 78
(k 8 13 0x568421c88c6d719f3cdc1321f1b680f14701e2bf6cf75ee808656a887220479ece6e0981e287c6da1fd91cd72feab7744d136ed6a1b91e7809fb815054cfd501a10872204f4de51321f180d6310c8c155fb0fd806ec81bba153f73fb28c298b41c160defcf376d0f90fbaa00a7e847c60c77a6b91b69f4ddec03e76421b3eeb6942fa5610c71a189b691c6d11c0f101fedea1f2da0bec8454dd9c47e83c41f27597f4bec53d7370103)
(k 7 13 0x2ac240200bd83d36888da57ba04829ef8ff5ec451c671ae354649e269a45e535cace37b2accc5410c54032205a2a9bc6061f4047d11d9c6d3ebd88861189b41f3387a6d6f535c054f74ac0acf59c6dd715024210599ece2a158461e2d7010337)))))
(br 110
(br 123
(k 7 12 0x108260d07db3cc82113911b813198fccea221809e3d71f230c63e0f9359c09214504ae8959f81613f78c4d672300f14d673542dc65e742fd81f212970f10871ee3166864d6705e8886a40485884d71f5d)
(k 7 12 0x58789783eba1203eba1261e0d080b0302b0c0b0f8121fd16ab387d92a03e59e2a67d49742f1fc123426e7ae83ea7b2f05f7321f39d0bc156051f515999db10c3028aceb8a385587c80c3c4052503e7caef015c57424558a87f62ac9913bd0ff00ac3991f503fdde0260ac3991f5452f3321))
(br 94
(br 120
(k 7 15 0x1f319d8cd107f3c0ff13403aac7c7ac62687ac63f67ee5e00e3e6ce0987cd87ac28e78672530d1cfdc3d5f9de5024090319805b190c2b136d0acf40adb50cce757e42642db40ac307cc00d05afcbaf588464214f9967b130cce4635f8c28b68da0f988cf41d85860471e1e9c868071c9ea982fc9b9e968239108e6410c6809eb10f28f98e51f3d5136771)
(br 126
(k 8 14 0x7789ee3e608e3ea2b326b99f567401b045587ca3e788e14e3f5223ea5e0f7740a8fa81807029fda3d4866cf4483ea254497c5403aac54c3a1479db50ce338a80a8f52239de4ffeb17c88330dd331f59107d53f7ac5f6e91ea40051927a38fa8a93eb133b3219fbc33f5e7803eb8937b13748e0ab540f583ba150d2382229828544e445f905423126e36f1f5802e08f7745f1501f3150702a3d48892f8a80c8fa8d50ff3fb15479d71)
(k 8 13 0x151440637444f59dc61b47ae2019122b621603fba1e34d143223727ed88673d07b43ba0f41f27b19d0a3867370323094da339e83da1dd01e20f87c8ce851c091b81da978c1dd07d1c0945e21e22ada1b83391ad4473fb371f035d0113ddd1c61e23d4707ceb1868e02cbc5b4fdc3c40b0bc46ece7a2b5219cfa7a2685a84e446e160603c4947e2a0788fa2312da2881fea8a7983c6240f11e8a82a511e829c7c91f302c33f70f147a19d)))
(br 104
(br 120
(k 7 13 0x1f436d02cc401368ce3c0b0fb388f0f114811e87026705878bbb680427e9343218d0878a382f0f11f8d04d5fb4687889fa00a6e888e330086705bbb68f889a0bf6bee021861e20bbf195144c34fd4700aab5fb1fb52f13455b08c2063382cced433a79343e68a0c23e71e4d71ebe5)
(k 7 9 0x1b4ab058081636a6f188e1502db53f401005436a02a9ada23d0f1822a380a7e978020b00f16d4de30548e509564645014fd5d0054a68e1e3c60ba107d9e0caceee0980ae3431fdd19ceb345dc2c03c4cfba2f1431f156da9))
(k 5 8 0x3e674041f2ac047a220e3d69d0039e72642039ea380161f2264a0a0309))))))
(br 132
(br 98
(br 126
(br 123
(k 8 14 0x2fb1fca885f6160cc5f726478bec3e42fb510d23c4c0ada85a9f217d87c85aa2054bed1e1a16b271ec60e07e2f10ab7a8acb4160ac2213e59c54b40a8382c152b24e654c3e42b454b54428c549f3764558868b5278b4ad62260184f922e58336a2a15a9eacb0d009daa7d788ac9b1a182a2b05f643150435315b92f11123202c5686a69e23185f6430b054bc6b41735a5f7260204f9152f113e4ad0c030043e2bdd9b13d7)
(k 6 9 0x9b09e8e6205f66245a8e3e4c0410e24440205802650d150a61eeb45f65ee17d93e48f2187c968a839e85609f26660bed9419a785f61ac2ce2a090b10d0349e5f6d7930103))
(br 156
(k 6 10 0x23c9b086da1b2610db40063cc33621ddc9d188636c9da86d431aea633bbc34c65ea19a4debd0a998ed53e40bc4a67f24d8ac4db403670b7340bc45ca984cacfe4159689b2b53b56d4323)
(k 7 14 0x35aeda3e81a21898fb08130bef5db42c2fb1b50c07ab69aa0f53d0d28cead51301c2b6510c43136d236708d1e7d0312fb4787ab575c074423c86156d3f0da863e338fa3d9b022338ab6a1958089ed18073d09e86516bb68680a9e80c97db390c35b4fc33868da2a08cbed36333d2b08fdd4d8e4f60ba303f92fb4dafe9588fd71508d368f3d0cc8fd70d019363)))
(br 94
(k 7 11 0x150447fac0ba90ce460233fbe9670f45f6176a5e0e59c16b50668fd8fb081e9fbf4a259c8f5433f4823c1c7db447839e85a0b1d23e061589d2be90da7ef527acf6ac600b6d63b5224891f23e3015673d18c0592944bf22ada4a855620b42667b1b68a62d13c4d9ed40c2fcb69ba153d19d1ea40481807153d0b40d2895baee2098344ea36650cadd7b16d8921)
(br 102
(br 56
(k 7 11 0x6ecb6b38cd0110c397167d502306b69f8252884891869fb6b380905018f00ecbee540d9c2fb388140419c32065f60ce5f6ea59c8d88670097d81b16e2da163e81306b6cc7620999a13516b91b685f6630c65f643b10c4026136c6103d62c359dc40c7c0390d8c479f88623c2a460e3ec2007a86c5b883858c203d4362c15ee8547111c997da3c0743673d)
(k 7 12 0x22251ece2f31b8c05edace6780f487e6680c4eaa8822cc64a06ce04ba512448280807897d8b6858893f009d29344b39e8290d3544c1b50c3d07b5630b1292f1ff03e80d8443672300647c6635fb2fcf48c65f9931f))
(k 7 12 0x8e2f6771810998181418c1ca27e12ba27e1604cc6862c4bc63e9d71f0d12e9f873a7883f5ab213114312a38962875a1311d7216d02c02544b404a88686626219c42db44abb8cc0fb1f0367b7))))
(br 60
(br 98
(br 156
(k 7 11 0x1160b55a7f246058fa6684db43f4d7ad4d1f4cda1558237d1319b42064063e47d2d3fd9b0dabe6336846699d3426da1fbb20340dc12641ac14d2d41f00d189b699b431e0980fc78675e846d30e857cc09b6d6998c221508278aa682b1fa37a843ba15006c65113e4462772046a33f94d006c651990d1f04f0690999f81308d4ee453568a95a990d2b6d43)
(br 180
(k 6 9 0x4da6ac4c3338048c674788c3d40f0347c3d0a9581a099180b1847b08176245a10ce2647d58bdc6756d880af8130105f6dace3dbec0833a136ab46d1159d562a0121)
(k 7 11 0x30cce01021838040d9d7c3d02603ae5081a2b0f4fdb50c330080c4501a5686dacec6065b402115b59ca107a7e2b6d438108a0e1e87eab4471e8066c17b9e87a8a00eb8150322b397d867c98f23c7a27b3ec88a395599908bb131560251d08ab0130e86d57c1f44c04cda16305ee7a0540c26ce0ced48f4fab210f7)))
(br 102
(br 156
(k 7 11 0xfa0273643230c24630868b4558f989b88f836987ad16e216007af2acf445feb8b718f15636a191a7e801d733845ae5b75cfb0218826670085a313f1d907ee021f331b50c01369443f10ff3c7e6c8c0107880200e780312a21ae7e3160c8127d2d33401d78be5d1051e50d0a3ca261f9427d51cf1f714d)
(br 180
(k 8 12 0x7ca23d3f03e59e892893c404250f4fc021ea3380b710f5334ce19dc43d4fc06cd8bece20f4090d710f501d11842301058233317d83d59cbc2301f89fb8fa287e2469ac6058fcc0fbb38ce1ea8a2659c754c85d88cd6107dc8f136723334478f7ad9c0168802190486833192880613d616e2be23db428c78713b190109a058c80b71136dd7006b68f5b232097102c7a5f61f876a2590b416da3d8f671347a8fcd81)
(br 164
(k 6 10 0x27bb1a685f61e804c38f3387a8338cea21ea9a0f467510f52fb2f03d9b19a7c88fab2fb5f30c5599b3b1da81854794c333935d74416a3d9c66aac7ccd3d6109e0f5066c231752fb0b5f71)
(k 7 12 0x16a6191b441f1e89fa0f43e5ae338fada98667452f30c026710d1e4611ec3cae3a21ea01c041c9e8713d076107c3091443071f0301c8a7acebe118ce1e87acec30fe083d67618031e83aac7c3eed58c04a511f1863db4a11363903613d4309fadbae2c82d4d0663db4730304323453d6781))))
(br 114
(br 156
(k 6 9 0x5a9a03670594d2d0843fae030160ff90998289807ccc4f5e841f0841582268159c109f89a0b6d48cb91f31f6d43)
(k 7 12 0x27890c7c67008587e3385f60bdc26bee3fd8b751fd10fa433f116263e04c863ec267059787d00c78fa050fa26023e66b083ece2862c2d7c07e512c8fb6a1b5ccd338fa26a10f70ce0745334cee60b0022603a2c7868e09f81a3e014d8b630ccc11840aa14707004dbae0ce1333238287b80bd7ccc190a60d714f1f311b403ae0980c066260d194705678b21))
(k 6 8 0x512b0870210d378c7c21ed0863e55808f42ac047c0121063a107339ea380b130180bd7a1095f))))
(br 52
(br 156
(br 94
(k 7 11 0x14ed42a860a89b68be0f0942a5aa397d081367369088e0f8472fa7ea96848c0b0f8ce6d2171084da6e83e8f436b520422b3a1a2b2122684d7113e6d44db6a412827443e2453518a60cd7e532269f209f286da16b3b18436d4d021991300ac3134d7104cab67230fb)
(br 98
(k 6 10 0xfa28c2bb5136d047aa0201a0b4d35401a302ed44db40275ed6863ca11b5121fb250a74424497e43ccc6110a84d96eb445d00ea47c0b2a774bc41ff2b6d43)
(br 102
(k 7 11 0x861c59c86061899bb243350865e201890fa9a335ae5e20133745c63cab4fd0c30189b8986660181312021990db42cd71f407026695626311f47d5fd33427b3362f998c28646374a42d0687d01e089b5f4407cc460d1ffc1cf35c26bf266aa41f31ff5f711f)
(k 7 14 0x1b53433c4d35c51e6091c1b58ed47d0c2f18c84bf610afc999424d1561f63f6e0135f747bb8890847fc9f0aaf89999889a05a42470f8241fd9714787310829989b3803efa21f9b6c8481fa13313d70560ac109a06ce0a256ee1f6d43a7))))
(br 180
(br 104
(k 6 9 0xac0b68a56311e27020236816a405d080fc7bafb88a5f60a48e1e25592c781fdd1ba3e2a55ac67ccc04bc0b02ccebe3340416479c59c3d44d52b18ce7d810f)
(k 8 12 0x6d6187c02855c484810bf3b4221086b41f12e8811f18901a5016be1c59c334480ea801d70159c869c509f5846d02858da0bc4c159d0202ae2ce338290cb88a038a1cd5f6119baa52b18cdd5890118c5e8bd7569d6200232095f710b0bdaa97039eb74af8be5e660c914becb12280e05238f00b1ce8ea805f5834657dc59c6d1b75c3d019aa856317cbd9c4d17c8ce39a01ea47c2b3b5c6401cd89810f))
(br 188
(k 8 14 0x7dab6a183d0f07006dd6d07a1e0ec2295060e52b575c04d530a3f0c17b6824020f43315eeb6421b081da801b08f8f5c43d450f674081e01ece01d50228180d2b1f2ce86bea80b0d0261c1a7e81e80cdd1580ed5b50c6eb680f3d16a86065f07616182d50d8db4027463c10ed58db40c67f2863e062f87221b2ee8be2a7a1ece0cfb28e23d38b58fa535c04d7e6d41971679721a9)
(k 6 8 0xf53187a9c1084313cb3a1c6ec0f0f50cf4ea54b9085083e3d2f6ac75203d4c333ea956426199d8ed4618071967d5710fb))))
(br 44
(br 156
(br 104
(k 6 10 0x18a6ae8291e0ad9d3427c936044d2312e5e2548f866134b66caed44c269589b020353f49a4686da459f55652aac7c404008cc552a52958d1952387d2ba5a92d52a472fa1)
(k 7 12 0xf83668494bc1092ae8475f7056daa15119c867512307444208e260a0907e84431f3532e2186d1537c448f019d0fc4204ccc047c41b454221562a668f019d00442bbd2056660adb50c7c47fcab0988c0b55a682b139b0548e8f9972863c11935b50ea69407fc1666260cc122b13d70108299a3c4d9c0f8159c13484447e2d43e623e91f6d43a7))
(br 180
(k 8 13 0x3e0f86199e3e6a4274403d62514670f8cf12e24207c0b2697867711fee8ba83388e88bc00848445f13aa044047e228f8223f1147ebcc5e1f88fad1fa9630ce2204c14cc368075ccf12434e1b4c3a100e8822ce80c08015d0cfba222f514545ea2c490d280b0159f4450aeea98c5e810ce2a0307167110ac490cb80a0105422ae80b185280aec0881a111f56132683e8a81012f83)
(k 6 8 0x30c4745aa18ea4a921b59714250b1d48558ace81500cec4956558ce277b52434a048bc421ff0fc2f2d58c7c4721a9a7)))
(br 156
(br 20
(br 104
(br 72
(k 6 9 0x432f5ef4ca7c8656d4d0dac619db534efa1b51347d1f57de6c0ff5b465c1788561f4d0b43f0d4fd6d43233bd162319c1f6d4d71)
(k 7 12 0xbdb40200a3ca1368acb51497a687885f3e0ff4669fc87887846b52f1f01f0f1230021e2ba268cd26d0da8daa1232f13447b1942014db51566643231f1006150f11f49b21919c47c0f8185e22b4a1fd21c62c27e87c41e1ea9f21431f6ac610d1e1ea11e9b6d008ac9b47d0f2da81f88cb6b8a68674d27e9566d33c889a3ecd9c416835b50c7dc7d3f123d1))
(br 80
(k 7 12 0x2189f2232a4095f74d02775e8795363c0935d56130100674cc6d43a53ac1f07c3c5a20f85e21fefeba90bf4210cdf136d219d970129b4781e2670bc14cc4c1f87db50e9c368da9fabee0041ffd34a0d7814d11978788d70f50bb26cbd44cb3aa26c4cb2ea04b5cb2e29a3884fd6d4323d10f)
(br 72
(k 7 11 0x46b70099fccd90c7c47e88bf60fb99a7f39e3ee21e458423e64d1ae671f331936d42ff97887c8e5c430da3e76a21a7c886369af436a04c5b9623a3e47d2d9b1b63d2e33996ef27b6a197aa6826ab0fa5b36970dd2b054bc4673f6d4323a5)
(k 7 11 0x7fa27ae1219c6412e2304163c318f9b40147e9c09a693f43f050c4d19d8c4d7111cb846712744d135c4461f63690cb8238894221b68045674668ce848f04ccc047c400a688d76941f009b4130523d9c07c0d9c0563e6232d3f6d43a702f16d00a542ba23e801afd9fc9483323335c57c7c1e235c9f20ff4043e9a218cc8f746515a50fe9))))
(br 104
(k 6 9 0x1e21f4674228486da2a11ca89a023e22687de968918794207d89adaa1b51349f9b13f43fb207db50c8c4d71a9)
(br 88
(k 7 11 0x14627b8b38f711f31c41335c27967e2388e272ea35c26e24f71f34d0e4462196b1e3e65196aa33f10cea3334dba96a3e69afe60721333218b5438f2f504c39099990d3dc6bd389ee1ee203e22f33130da60d089806c286460e2ea29d0c2f334f709e860f89997a8980a02dd8ced72f58f4dd5)
(br 72
(k 6 9 0x461b53f6dc05c587e594d0be3e461e2ac8cab4d07d2d4d5a85a473601a9a136d1ae9b431e508b56307c5e206b3a68dd2f1236d43a5)
(k 8 12 0x2aee33b044409eb99c24388f98310ea2a26e29a30f04da67d50f00921b6a84bc004436d1510c467694004a11f344275c2326b38983f0fb6a1d38478da16e3160cfaa5ead15399ad7810049788054634750fbe8b8a68512f1f7448c3e241f516026cd08daa1008f88010316a86da434a098dbae11231afc8f8fdb50c2326b3d39160f50faa21f60624a13ed2a68a24d45b89560300d9c36407aa86da7d230fe9)))))
(k 7 14 0xf9797c7fcc3344becee21f617d8ea9a34644899d30cce1f7aa0a3aaa919c48ea80c4c68cf890a21f33aa922c1f7d2be07d83d46199cbec9aea04d820d19d9a9e068cbaa44670fbd5d1710f33dd6e90d94d17da4517a21e55a84211105f6ea68c48083e745f318853617e84431f534a338123f0f84d0f2f0e21ebe11c1486242f07d8ff88f3f19ac266b18f82c2fb8a3d9c6721a9a7)))))))))
(br 70
(br 98
(br 117
(br 156
(br 132
(k 5 7 0x4d3e409f326a602178866a6136dd7056a626e7dc9a5a26ad4132f317cd)
(k 8 12 0x16c562f5f7334bc4219589f3668b3348e4c0f510cb69f2bb3bed406cfb87f25b21a7c8868f1f32f313e42b1f36bb3666a45b22c55998f41f313232f03ea5e219808f8855b5cbcc7cd166c90d3e4559990c8e4e1c875480097a87a01bb1947c9826cd2746cbf8b2d1e618c66e4cbd43147979c58872ae4ed4870023253368c64eec01364bc456a90bc61cbd409a3db46b95a98c4bcc7c43287e25a3266a99822ac642e9bb530f2c022631234d))
(br 132
(k 6 9 0xc6b635c565e4784d6db42c1dc132b17cd04b1e3126d4c0364f9c0d2f4bd5fd59ada9b188bbdd5d701)
(k 8 13 0x33604812f404bd142f727e8025f9d30ea45d4e8a95f9f70080b40cc98647a0c0514be2c7ec6361a042f70058c1fed48bdc8abe098059b0202ec49a61a297c5c98408fdcc8408bfa028a9faba2f0d7014082ecc9a35ccd990047cecd1499187540bedb42e44bde74335026305d988c7ec336ce05868a40a6461912f79302cc31f319ac20b99a95b01f00a7e98752b60bc47d4669788047c46d668a25f717d80c9c09ae61d484dd735eccc3239330ccd810cd5133018b2f87)))
(br 123
(br 152
(k 6 10 0x2d4a9235b0932b5b4301799beae8815daae81a5695ce807068acff4a326589229f352b61601330c8adce8c22b9381)
(br 132
(k 7 10 0x26114512b3345917aa020b40995c5e880ceb94978038c8a819d7295b0b02c5a19534173201d341610c9f22a5a760ea9e9a4f96aa2c4c45e88660324fbb2fb292f02b93332fe9630ab61ace14c33ae0d04c330d4f90662f309e2d2f12f51f14de3)
(k 7 12 0x2a471d484f9810bcce1c4c2b02b4ac8c578ea42f19c3a18b6e338ea434e8a048b0cf1e431f1e30e3239d052cee3a95b7701bd4556ea516ce8122f8f040045e3c638cb517023e30e9a08c336133c3866ad0081f32d11b0813068c81a46ceb64382d430650fae3e68b8145)))
(k 7 13 0x5b8c318ca765a034e4cd9cf40591610ea45452ce6e2215237e3409eb7d82a59c5704457da708b0c8683f622c7c5a49d5b774d0ab1fb8b07fa339d690bc15d9956473ab68a17f4a407ec3ea521447ec7f61f5334fd03ea67165e2ae2c521478cce4c2accf8c7d811f18722c054ad6d1e5a05a56b6114c222a7869981887078914cf5c1694852355ed442d2b337d3701)))
(br 114
(k 7 11 0xcc4c860671726044a43341654cd6d145ee1c62d22eb998c2198be6d0803316160a6619829014ce5644818b45005ca82b51e36d33430140b10a041eeda5ee3360442058456c6de319a8e0b734cf1e8624042ce2aee0665fb8ee3c10e36d7738ccf820620ad7e3a14d01f632f87b8426760add48421f4a58c81108f9a2881932f71ff)
(br 146
(br 92
(k 7 13 0x1f40987c6562f1c14cd0ff4d9478f8968a4454587c4cc045b2e85e6622d14a45eeda338862902dae03e7661f1b9228df6c2866604dccc25eeda04ccc3967050fb0bb062e898258309828bee134bccc39e6c044c17a98ba26da0ccbc33134a6bee0263ae1345d131709fa8b832dcda1)
(k 8 13 0x5b0e36d4d0668667451ff03ec9b8e63805c78b7680a21b688638d0ccc847ec22e547dc12f18e4660c5cea685b05f1d340be3f681471e74e34597afb85cd7211fba117bcb83ba7e82345916d0439926915b43eccd07d99a9fa336c40b7119a9fa8b23420c3429f2230c2b3a111b88b96d1ae2631a14de31b4023fb1b64c1c44db4151fb771f40b8219a7126889fd866cc978fd99b274317060082610c54253367053048afa2f769))
(br 162
(br 100
(k 7 11 0x116233fd011e9349130c33011f330c8f018b19d8622e3c06343d40107daf842a688f0d236702305670fb05b662fb2448c9a02b6044f41f61fe91e5b0a63b47c59feef8ab8f15010951f14e8083eccd8c318281a63430c2671f30f58ca46d2d0c60a09d5998c35f730cff4ab338b21)
(k 8 13 0xce372f8332f14233214fd5486d5097942be1688f42559990c982aca43e025e558ab15672101f6ca3c058c18d098267111577a3fd1f213fb18cc32ad9c864e2c0db52ce6329043263387d998d721a10025e1869efd61799569ee5e4210d4814b3b6815eb13dcbc8411fac5e4343263699c67e50fb1f30ceda01508020b4525eda6bd08671986342a62d098290c8adc19525f2a4014fd004cf2203d4062cbc013082f1f3670fb87))
(br 178
(br 116
(k 8 14 0x13df4c100157de57ada5c46e00c38fa04c0d6705ca82cbc5801c32904be098810cbbb8dd9c1467ab151f40bc65bec8701ab1f4dccc1ff0dcbf40f517da37979d24d3208e338b9d04fe7339371304161c415374fb3558d702b8a6484cd1f4ac5e5cab11e03268b00f8963c064ece1fac19b0a6e3fe1087ec9a02ccd1798e6629ebee211f45cde5c05b5cdc6130c3ecea46308c4c38f8b872fa1)
(br 100
(k 7 11 0x26e0023e30e1b42d865ee01597e80a3e2b6da162db39bba80137630042317b8371102db586ea04c131b85b690e059b80d9ad81f6015f00555d995716e20550c436d08b13670582cc829650090a224c90c29d76d3721eb)
(br 92
(k 6 10 0x47c4088047c56cbe0c33387d805d566b617b8cc6100d0aff583d36804a40ceea3e3726180fb2367731bec0b6d10c72cec2668b00a16c3a12f)
(k 8 13 0xdc548bdd6d7ca110821a19302926e09780fb990438202a1c8f5833bb8a5b6a4a901752719135cc666b08da173342b6179424317061425f52210a11fb218b03ec67085425f5210c0b17d0d48861b50d9c16217191086c2508a1b36d0b0dbd6a9086da0523673ac3685c290ccad8a945b3886168e45201472661e94811732db367019856d029736db30b5b0f40cdaacd9d8c3099912516d01356a8a2452dbae2259f668b67213797))))
(br 74
(br 202
(k 7 12 0x67371ff24c2ae54cfac3ff8e4586b949566603261e804c3009b6c25233809f1a199c3c41cb3b0998bdc3ee1c61b1c370193185861f6d271b1c5f1b56c0decc378b95c79d1afc6c31c6da0755b086eab06e2a5a0e659b08f9a18e4cd9c3ec6384a87f99adf5856144bf654e30f9a2c547ec6e03e73ab6372f72197)
(k 7 13 0x34b1d0ccc9731c02d2321981f6d20ac1090c3ed3b2a6607d801a7b97e908acb8fd8c718e6663a1aac3ee5c5587db4f68670fb052c6d206d2d212fb056073d63973718f2a6d0dc0400ed8dbae320020e1f6718fa01c71f12d0638789850c3ec098080fb6fb2ac071c7c4ce1c009eaadc397c3ec2d86212f7))
(k 7 11 0xa10934ed0a38e34ed0998fd9371c1b59c2196e64054de3c15584d932d866b9cc8629bc743063059ca1e3015438e21aac07de397a5e99a2e9efc7423f603ec436d50ad88641d08436d10cf466b7d8f6853df8ea406343de1ffe303eccd1f6acc13e8bd0e3a6cb80200ef801ab291ae014059c4c6d4355998076be39afc6c30f4d74d23f44a12af83e02989560725938f01a187)))))))
(br 94
(br 146
(br 102
(k 6 10 0x1c9e978932715f919d9b120a8be0e2ca1032119346fb8b136dd73ef182f143449ae890fa5e9a52188c26622d459c0c1f1ae2628be97d0c380e48b1911116722a7d2f13d69)
(br 126
(k 6 11 0x1f310c542756d0ccc678b00a260559f040da9e27cb0f2b8ccd0c278569502b1626dbaf423f61e9b40521ca8b619e2c2a3f6ee16d16cf82026b7af429a2f7)
(br 66
(k 6 10 0xa2a331b50c029f56c05c71b47ec053ea6e08163d2d81f3e505c1c8f9de8bd3345d3dc8f8c66c193de2c7ec0ba0f8c51334447d17c7265ca3ef1ada6d08fa04819b423eb851177da187)
(k 7 12 0x19958fa03198bde542a0a6fb02b822da1a1db400a2631df4f531cb69e1e959c6891b61c874485651edc71f48e6b8aadafb85aa6e68b9c63347bdb8e17bad88d086d1507cd16368a9c636c58fdb88da7d1f62c52368aa68fa3694c38cd22dc47ec66e3a699a9d328fa0b0f422f75d))))
(br 98
(br 126
(br 152
(k 4 8 0x56a7cc887b529d5b1b81f3458fd9563d5b2f3)
(br 132
(k 7 12 0x16c4c2798a382a44d087245888eb8916a5ab6a915673d0a466099842ec48caad01ff3f66f54f5b05a9f24da967150311f42318c8030d034a4668b28c9f209a2aa213b52d671621a133184fb102fb67510998ed4b42d9ed08068aad99a1852158a82a5e202c542186454bc6b41aa1e31342168649e8b1513d76d)
(k 7 9 0x74b49565594956662749fa5e659d8d0ad8ab331cb3a4fd71a2e847ecc10ab608cad8a86d5b2900f9eb89b68f686a416c570414d49e85b771a5c633436d0ceac459fd8d51b53f94d55fd07a47a9855ba14d)))
(br 132
(br 156
(k 6 11 0x16fad3416888d74d318b5b42f2dd0da814cafae24b66699ea4530fe4b42e432449fc8fc4b5b59d9bde1ff23)
(k 8 12 0xa6a5b423610d5b558b685817dc3ea465352d5672f1520cd3d5a6bdace8bdb466d883d07236105e56d9b55b42c1508c5622128540c331676259da969636e052eaca2642975650d0980af7d99d62f752d236d675b07a17854153f0fb68111505fd29156d052156d0367a900ab395801e748d9c44f433948cc14ceb4815d888e745e8688cbedc1940e46ce338883f7a92f1156d5b63))
(k 8 12 0xe33d6fb04863a97182d8ad4b3952039798dc65485b15076702ab6ee9a54a1c4c87054ba0ace84cb38ad4ad83f64d43846034222f1a319c8edea78d0db40cb52be45917525e3f630cbe1c23f589b9e9130d3f4912f0996d0b0942b873a1f5843d0b0570ea56c27c88d6c5b1fb055f29f9831ef235b4d16e1c32ca6b61ff4d07ec18ada69570e465e47956263be7cc03707bfad3e466b5d56839f33bfad34136b9f6d4870fd956cdef0ff99aab4ff23a9e3a1)))
(br 178
(br 66
(br 132
(k 7 10 0xfa66b08da3d0b51f6dd7631f47b8e2856e296d0b0e56a8b07a4d23458a80605015bdc4fb51c998da3aa6db816d52ea9a0b6d0ca392b05444f4a59c309989ea1144cdb4508a5b75c328a9b4068b6721)
(k 8 12 0x54b39424204f0560a8486641f16086a49a0f49ff53220738208a1b3942161562a559988315a10bb300a5bb6a1aac33a1632ad822910d56666bb3c3eb424332b650a749fa2acaba10fb00b431610a84ab5087d86e99f587d53f56c3eca80b82ab00b10ba91e6105c5f5d0ce8a15587d8523eaaccd3f47ee6430414fa66d0ba89e23016dd3f4ab0fb4dc70f43382c587a6d29024c36fb19c3eccc029b42c13c3a187))
(br 42
(br 116
(k 7 11 0x156fa221843756f053e6408cc87a0b02d3ecdd402c46640b718ba1050c4cca7e986088559dd46719d1333164233aac3ec19848fa5616d127a7d110a3ba128ac2511e909f66211f45c7d115b0842e6688c4d08651cb388b67051537)
(br 126
(k 7 15 0xb3710f981915508431f533005d693c0a2a32330149f43660cc2e16656cc10673356d202ace3f62259dc62c28a25b41495b12dbae224446515077a79683228a7858521a2a896d1d28915036737)
(k 7 13 0x2182c1567032844727a2acf52016da1789eb3c49a4c30890f2967871a7444303ef0c910328a9eba9b83e6910b47aea7e60f644370ddcc32855b5340fb0ca6e227aea4604c1ba796b681c9b889ed9b38ab0fb0cc7b420442a6eda0e66eda0cf748315a1b30b5b143160cee29917b87d81742b66903ecc3a1875f)))
(k 7 12 0x22c2fd0bdc3ec9105ee7a21999d5b03ded9d0ac2a5b30ccee21f78e02fa51219fa58c5bb38158ab39e85ba8b68f42d6c672d54416339ee39421528467155b44909b82f71bce952be17b861d9a2c3da4b619a2c5ef0e07c7ace5496c2cddd45b3480adab68f4dd8c1e88956198f61c3ec3e8f45215b537c75f9)))
(br 74
(br 210
(br 103
(k 6 10 0x2842063e8870416cbdb45b6386d6115a887d831f18fd90a18435637d8c371b7d978261b43c4c2861f70e0d2cec3d502b2fd69630f)
(k 7 12 0xc752ce2fb483d0fb19b82f16d55f181f31fb1b90867abc70c60a0f1c8e307bd180f76763952429f21f71c87e32a4a971211f331898422fb0f58cdcc119c37210318c1f3e31c63f617d9b90b68370703c6ece7a2a5a19d1f56319b872638506713e4c6088f9b09ea18c66e5a1c47d872f9687cc7dd73576c3d02137d70ce1f37076d631929))
(br 126
(k 6 11 0x13638dc02898f98338980e67c11f32d007df5caadb1c6e524e801a1aad6fac0fb03ef1daa09f187cc7eccc0142a3f6005eb15e90fdca89b040a858b456b6eb9bc5802c58fd81f6b6372f7)
(br 196
(k 6 12 0xab1fb1b8f8e30f0ce1eab0fb1b978b1c192931c5619c4c6730a187d801b3b0cbf5c61e662ac3ec6f6e6197b80d6383b5c079e86eda160e54c1a1d80b662f313678b)
(k 7 12 0x1f30fb6705807ba1d17520fb6710f5255aa45ee870fb6105af8873d0861f60f16c447d861d81f6b607ba2c7c37459eb38694f906e220f2fb01fa31616ea458233a00a0588f5c59b8ab671e87de3813026da17d61ae331e391f40ab9f58cd13218fb968f9813a90783e814da27660db66265e211eb8be3))))
(br 116
(k 7 10 0x4311f3a11a109fb1f563e81405c1218338fab01f71e38cc2bee7b423f607d8ab3045e3c7b430e10ece146dc2b820a7d11e1e209a7ed599a6683ea7a2247d586214675f45e85340ab39f47d1f41c0be082c787b0ba3df54429b1984fa673d37)
(br 156
(k 7 11 0x2ac27e8781e87132dc83078ad4fda915430a26694b7d9b815b39f4b4ca1ba1f5c1d6a6dc2a869ada6682faa18956263e668124185c7cc092af572cab419862f6a26df66683f11ffd3df2d6a26314da109a377d1b41487b2b38156d433d)
(k 7 11 0xa161338cf163f603ed9cc30a56ace338f9d48028990d56cf3203ef55356c6d308278601f6dee663694b3c3821c787ca2da145b47a36b5c3d071f6307d21949e83d07668fb084fd9f894654d6d021b19d9840c0ab18765b8beab6a880d09b68140a755840503b1818f8110d158178dc8fe41143150702a5a65293d6737)))))))
(br 76
(br 98
(br 178
(br 132
(br 151
(k 7 11 0x3011a3771ccac134f6d1841086b28e42d2b034160348407ca79596b68560681aca06969669e42062a00d03211500d03213e8082a871113c0fd97bae143b02aca7a6d232b2902456068e404cc01637a86908aaa42f2b6db7)
(k 7 11 0x218332bd76d052098e4cf5c04055b543ae0cc0d156d431ae15a1b69f83e948cce74781aa742478aeb80b182b6d66b08130669e1ada06342025b802134f6dd72106227a980826ad1430e321585e116ed0adc2a86da030b))
(br 212
(br 60
(k 6 11 0x55956465594809e5686db8206406acccc31b42ccd55b08c25321826cdcb29cbea538f0559233538ca788cd710d8c4f53004661767422784f568568616dac32f7)
(k 7 13 0x5380cd988d432210a7ef5839c14381742559d6558fad0c8855866cca4156163f76666235ba7e9795655918da21aaecc11191848ca409e512b436d3069cab01330cec32136db8c3013697b8cd81335840a978b5c2cc1c3a19d29cda4717b87d3f930f06840b6bb0ca70a416436d671530c6d67b7a9))
(k 6 10 0x49833b6d49f88c217bdc89a9eb516a8a6197bc982284c27899690db59d87523e61f44d5636a1843ef3bebd4c330c161fa2f4ffa10cc2fa1870cdb36111e13a1c330c847d634591)))
(br 190
(br 152
(k 6 10 0x2cc47ac30916aa18f605e66ef69fae4209c08088ae442bdd0bec567429cc82609ab4ff4a32326a90b6d)
(br 132
(k 8 13 0x57ae670ac0e1ec57ae18ea4672b01af6279690a18d71690821da96b383b6801339848c01c2667309195afd8674304cb4840c546bee85a3d19db45467111f42a3ec9808fa6d19a3ddd0ad499a3d93334670d3375c47d6565202786b6a1908219b068e424084bf686da108dabf72619db443d6561580d9a0788ac2b1d8ea9b27ae02661abae022989bb5130bc4a613d766f1826034f41c9b368026213d721a1)
(br 72
(k 6 11 0x5594e3d43292ac4c909c6996d43151f4be61863392a70fd0c32242f19c69a3378d86188587f2c332bea870f4314738df66c3d19613e302c13e3156d43a1)
(br 92
(k 4 6 0x287ac6d0cc040584db4017da19d)
(k 8 11 0x55998609b463b29e63e97ecae867455998ca32d987221b08b9e55aa988f8e864cc11b4e521432ac8cab29071a18e4af040480d599861910da1672b0853e5b3156c2473a3094d0a14d3fc8f8c29f18a6161fc82cabb56114ce561b30abb5612393a1eb38c2878e7ce9c11f1f58086db8256661080e776d558a932d514c131891f185589b34fcf96867430c076d151b442678201663e59904f19e5053b59932ccb43e53f31d4659923e3a1934d)))))
(br 214
(k 8 13 0x2acab335b8ba328064c05b284a61e09b4629e1180ced08123d10db55605b0e86a41c9487204c04bccc5d548033a1197d0c387d19b03425f6368cc26c1adb225a0be46858c9923452b5aa3e9b400a7998420ba11ae0b6db72fb1b41f404bccc568bd5b6dcd709b34668080e3ea742c635db46d6323ca15301194430681a26da0ad8ca606ce466e05f6628f06faaa6023d6180e277548502122a68f2fb0b6d2f7)
(br 226
(br 34
(k 7 13 0x2ac72ce8e32393a107d10ce8c31519c9e0805816017f51084796742987a32319909eeaa308f8c5589a3c63331f727429a024ab01136864cbdc108a80d4250e78fa14818fd831d92857421150fa52023e8fada7386684467418a68227a00819420d04cc7460f838a363185c64686db266e0fa6e43290636d3700de30598db50d562a3697b89aa31862a475f530cfa1fa43a1a9)
(k 6 12 0x38d422f709a337bc5cb72fb2b370e571a68bddb42f7110080f74da15fb9d0e347a1375b43ed08c323b7cfa91568715642014d1f4026e661b4fa6e52438466e084dc23e34da12f))
(k 7 11 0x39674a3931263e69f7eba10018cb38aaac3187cd7f4b527f87ed0d486d00d6d673ed3e08756a936d5e32f324e0685343687a0e065b59d8c6bcfb8ea3393e144fd54d2f3370842ad84c32ad86d47cd464d4fbd09b4d5012f7)))))
(br 114
(br 117
(k 7 12 0x4a162621c4c638226c3e18a6c2c4c71c4944150b13c2a3e3133d7084164390e161087c1607c1622264a43e0a1887810263e4fd05e2a6134de304c2c49ad51389112105cc4ade5466a64d89bce2619844892f1190bd76d01751877d)
(k 8 15 0xddc05819f61c112248a127700405e39601144263e77e2da1f62d403231236ecc38f88eec13692a7760828a80698c87d733a2b681f457d2901f11ff433e80b6d0144c8a029ae054500b896d433b08886543e8fe099832bbb381624a2642ee3311ee3770456ab8e54c4fc114e29e627721c10502c0b10998c22133a2807ecbc7c2195510d13b03416bef2a7e8611e0e17de550cfcce21c16db7))
(br 74
(br 110
(k 6 11 0x1f30d3f4158034ccbe543fc7cc841f30c0633951b4ac13f514bc1f602c14dc26c4674f9a74d50f87d804ccc8e3e6338482a7cc1f69d2171)
(k 7 12 0x24bdc085c48a663fe255d6450841f63fe678e004a430ec43e29fa1440674cc3d01658a8b68f47c42887c04da3d290518105b6872ce0254405b6878eb8ce1f04c2c14cc4f91d6c4912047ced4166a6169f281d52f70fb8721c7a4510f2221c047aeb620026eb63d622da16044f443d88f882bd72f701370a2662c5b451012f7930125ee0f10d53fd2f71b8da33870b2882f7073d0fb69))
(br 66
(br 110
(k 8 13 0xda6187887d3407e8534368f9bc680950ea89fb5233a3c6d338f9bde86d61a681f6319cabc74d30cce19908678e3e65f23685119c3e43c42125092841f330d34851c0fb0498621a1368fc6a298604858c33699d062ad34ce54ab0930d1c3c405828860b6d052dacea210db44526d08c2a1369b8f82440d9e5401e08dc7c2ac3e4061e209b5c94245587ca3886034e64ca7ca826a7caa1818999505558436d373321b1)
(br 104
(k 7 12 0x17de0cc9350e10936841f00af1b6a1aad3f4e34d231429a6303ec7225088467031440fb1f10998f9861a698e641f27e88646ec0f93f41997d90cc82863d8ed4014fd10c8dea28670fb0b51f45268ce423e6286a404ccc14436d02e861c01339ae2540d9c851644031f4da2129061433382db4870107d81853c05a7b3ca8186713c4c172a0a426635c846d0ba199b1)
(k 7 10 0x2105352cf1f284450fb142330f1109be3850c7e389fa02511e846119488f1e91d0c69424515619d143eccc3d291871f42477a06e55a7e80949866602dae6f42033050b33aac7c4ab230fbb187)))
(br 146
(k 6 11 0x98a8cc15a4136860c83608bdd423687c07dd087885ee07d89fbbb43d70f1a3b84382870ce0a0432b06da2a09adb06872917b84d83a1715d0843ec1d087a670fb5f)
(br 162
(br 126
(br 34
(k 7 11 0x3ec1b4a44d1c47cccfb5a450cc86719c16c644618ab1567711f3061e099dc47cd760c3099c7cc0f9c28c7ebb3b15f1223387a8f983707da76ed34255be40d4aa7cc9de27ccdd8610359e64fcec4298366453b30474a828c223e0855b0f2868a97e8187cb82ba8f3a0fb1f371b7)
(k 7 10 0x10a9919c0b2363061329b764880697ab3f7839012df396ce0e4be41f238ccbd53e646181f6a9672f51f3b1b70090ea2667621498666e3da284673219c164499184558ab38f982d19c647cd75c60c9935c1981b38f985a00d08ceab33b15feb))
(k 7 10 0x31c15008011550c19438e1e21f0598999aa7436228412010ff07d619504807ad442864f1c670fb1f5f30c61d898cc30dd9d349fa33b0c339b83ed34c34fd0ff0f10671f1950ce3e21205db58e00a3e65f24d67cf510368aab43fd74670fb1fb7))
(k 7 12 0xda2aa1244cc93548333b6864f1c558a87b422f70fb5f254121522b436d6389504b6952090567510373f6d1986e12161f1349112a3f61f60a82433952fd4e88f53320240cdc86dc19e65b40a0cc6791950307a67388a805152ac8305950899b480cc0c842105d0c1893011572642d2618ab15670fb02455ca94854435599816d98052105c99861f6e20f4ab230fb87a1c75feb)))))))
(br 100
(br 98
(k 7 11 0x182d91982a860266737d11146ec65649854ba7eda439562ae2cff77c1147c5dd0e689b8bdcbec2c62f7c451b8a8be812f78f21c49d5af998082a2f83886c124c09b5c547c40acf9bac21a7c8f8c4974ddb433ab21)
(br 74
(br 202
(k 6 9 0x7d334d7d501145260fbc708b250104a158f22c4cc2df7860118b7b16bec080643ccc3fd11662a25eeab010dcf42f71b843372b6d0b)
(br 178
(k 7 16 0xf4330bdc0f8b19c7808c36fb1e87a0102997b8286404ce5f21e9b66cab2fb0872b6d430abeb49879985ba8914983ed140c33393b3b52cf443c0550cf40221959bb1817b8287d80b33668668b3d0f81033870b21c031e2ac7ec8a870fbc7)
(k 8 13 0xf4026e1b2322a0ce8f63db290f004bdc0058c02c3e7d65fabe1e666a83729015b98998667390f3363bd0be864383c3d432d1bec6d1e87d856184f57c3ca4ab01f78f0e158025fa0064c2b2fd6307ec30865bec7a5fa1ec9af879986d0b6197ba7c81ea00b19178e639161676a1e933363bd4508a07de0819dab1843b507b6a663e606401d9335af1e1eb161e0a8bdc338287dc697c88a290721e662f7bd21c5ee0fb4f981)))
(br 146
(k 6 10 0x76661712027d1be1f233a89e878021987815084cc4c10d445466ce0a7d5f0fa22e563c7d1f4ff6341becb5f5c77c67155d)
(k 8 12 0x15a243fdd10a4ab8b2119c0120fb351678f066022adc51e4319e3b7d8f419d5858388cc4c860a19d590af81e47801eb26c68510ff631171e5ba899a153362dbef1d743099c03d6334678e7487c40419e38661f1010ff19a33c707c42a3301eb6fb01ece7abe0bec9a71892dcab330bec2930ccf17627189ed03e628b5d8716e2066ce0a19d5d8af861c5ef9ae31a18867105304da5a23f0e2c548b5d80a6d71b75d2145))))
(br 88
(br 103
(br 98
(k 6 10 0x2f0f07b861c897c38870cec30f2861ec4bcab219330556178563e3428702b1788139f3df4f91fb0460265e342bf60ff4f9930fe307c4336c585c6672f051150f88bdb403672137)
(br 66
(k 7 11 0x71d0d38e39f726a043c6e01730b7de38f9a28372253466aaf1dbec42dee22aac6e5231cdca111a6855a6e3a287fdd8431fb20423e30f08e1c13370dc335bec8f1d16f459878845a8bf261e3f6c70e49107d87880936a840a46b31f06d176b82d865fadf70e09e0d1f6719adf78e2137b1)
(k 7 9 0xbe211b80fbed0f8e398f9e07d0ff0fa1fe3f7c61f020fd926285c45145c7cf18e10f1d08c7a14d228f88e31fb17e4c3e9c71982e24517bd38431fb205c6c7712281f0305fa3e0b0e1f65589571e301513abc7215f9)))
(br 85
(k 7 12 0x1096e1c44742b75dc731cc7b1cf18eba49b8c3e0407b04546d63a1c06604ceda1e5219adf78e2119b8e4619a6f8e05c3d8d0978df6b70247d6fbc718e3767215f93040bc5378c42da0521e870f110b3d3845284da5ee30f04da6707b87c998236d08285343feec334bc457429f21fc62843e3c638e84be1c0ab3814b6b3978296d336878c052ce1ad76d2137a5)
(br 157
(k 8 12 0x2ac3184c7051331c3f1e10801e4c3c0f0fb1f32954e71e3021a50337150ca07885840ca401f6e32a2288a9f1dc76ece2dc456303f6ece810a501a1e3e2ac629411a2878a8610f5297bc0c98f985e0a21f63e7024097ba861c17d29622f704e8403fe4c3e29f23453ec45484dc53c681e671061e252d48f81ea52f106f4a5613e69484540561e24ac1a70bc407c4ac4c53056a7961589978a7cd2d080fa7b7e36d)
(br 175
(br 202
(k 6 10 0x1771f3c07daf98ee307dae81cc98f9a1dc61f02174521b8ae38436e19c15561f6bf23341667d510ecebe334c23e70250f1982295b9822a71d0e38d7a121a7)
(k 8 14 0xc719e1c87450bdc03d64c7cdc61e24db41f70f021c671ead0c39aa6a918798e8a2f7a731c2f707cc3c36948bde1e042fb5185efaa1f3a706e0fa50bde0438e7dc3c5ee33a6d39143fcbe4376390e8a17b83d0f02046cba114c383c8a2f7a705087de394fc69a2f722821a5370ff01be391979c6109bd284de31371e9e7d6ec0be861ca740878306871c8cdc19a5f8e468a03e642dac32f7bd0c621a90c611c0878bde4c369486d299159942be818708a0aabc719d8e2137b1))
(br 184
(k 7 12 0x1150240885c4810cf029a4081e5e2845eec34e3e539084517bb699e964c7cca505eec20b33d387b85fa1023e0ba752c985fa752861a12f9119c52a10fb87005b699c3ecbc0b338339194a84be9413c2f7add76d2137)
(br 193
(k 7 11 0x2c1c0c858875e547186e43af5a1aa16813578c2f75b90eb89b683729184e3a5a17d00c1c65e2420ba102898212f7037210738c451b90eb8b5b90b4f11c61b90ebd68810566e4210f1eb89b6902e36387c37a57d5fd)
(k 7 11 0x213b4bb8e21d7cc743ae8ce151f4a43e040fb31d7440b699c05b682d6d01b38aa843d6f9e0fabb8e210a91fc107db40f8a8436ece1f6bf21c84ccd4f1083ee387ccb47302098c78ccd61032ad09b68596213268e4770982c424d2d67a7)))))))
(br 98
(br 92
(k 7 10 0x1bec3e9bd4cb4e0a5b4446d758782f745cebac3e22875d323f145c980c083323134a1368048c7c4219486d433343fb34217e43e22fcc9809d61e669f3c6268ce010cf8c8c3350829672319d86a11451203177a1b4025208a67035580998eb428bb12f)
(br 156
(k 7 12 0x45c98fdaa4d9728192f10087e4d36841f4cd8b4d810f1aa4991d0887523346266c790c6649ec84ad99f5a14d06614943b2330ff230fbb10cab0043e00b34ff4669b5bef64ab2fab542fce885beccc87423f60943f4236a850ea410a1886d9a14d28466d0ec9428617897ceb17d123f7be5f9330f4f9)
(k 8 13 0x19cf43cc3a101ea9632a59d02da07c53e418d3e796749fa0203cd7a1630bdc17bb687a86064c7cc18c00d090dea28daab156425ee336043687c5484be204bdc04334165f645b12fa1067451f4cf625e1f6c57c33666c6043e4ca70bddb4ab21084be198f8425f9d17e7dc40d897d082fc99745f424d0437a8a4097baa5ee02009b23e2f2c57c0a46dd999b1810f1fb8b156043cb3a17c9a2e847ec49d0a685f0f66cbd8fa1a908427c8bec85b5865ee318c77a4f90f0f7)))
(br 92
(br 114
(k 6 11 0xcdc733605146b8099ce47d1f444b643c4756fb0fa7faa20213e605c6da3e25a17d0245ea8be81014764c6362f5414040d7d9018bd524d1702da5ee04fdd7810bc42db481cda1)
(br 66
(k 8 11 0x619fe998da3d1359ca4670c2df61bc78fb9349fa02228a43ec0914cd4263c588f010f4da523390d566661d091de80f684d9010044adf78f1605e64c8fc5345f2023ed0c5c081297dc077c19c3cf46722b691ed901290df68f6d1e9b20342471a05f6ce520ceea1e26199d14ccc3a10f88ab1e9b48f0f50d9ca461a7e8dcccc3a1230c3c7331e8310c85b5d5602052031e0780b1f70133678bb1)
(k 7 13 0x8b29670086fb5f451432606606006a316e35e60cd718b1fed02f1d90f101fec5ce83c40403d4e31726daa2669447e340107a8218cc0c8c02cbc5b62ec423c16da523e998fb421f684288fb6c5b8f587c085ee22ccdc56201a1f31f76a99a2f8c17b8f9b5428949aa660080b148fb6c5b8809b6c5d8c0808c5f587a1f4047d30b7d99ce8222aca4ab330193c75f9)))
(br 102
(br 156
(k 7 11 0x1e8c8a8610b35cdacd9f723cc23e65206272610b0a2160c86cfb87cccc05b5c6415de8444e2c0fcd853b20a7648607f8a4ceec50ec8db363321de91821a7c816e227e82e25b69c50b68dbae7d81)
(br 132
(k 7 10 0x1585efa2eb7507d3f1f404cf760099ef40583d3321b3bad8978c60f59c5b937163e1601a5f6ce458fe8856b763b1052b71f08b1f6d0b22d9c3462c7a160100dd18b670f501a8b67d5715f9)
(br 164
(k 5 7 0x5ee14a2c0099cbf43d402dd4cd7c0c97e8329eeb7d571)
(br 60
(k 7 9 0xfafc8bc66b099d7c07c3d0717e59cfd6d58c1e8b438afe93dca45eebf2285c57e041183e0bb12f0bc3d4c6016eb621e99ca70b715f17ccd2f91d4673357e66c41c85a7e2058727a320a852daa2cecd71818b)
(k 7 13 0xe2bf216ee2bf3aa0576abf2c68102f013e8ce61409e948021f1ed093a4fd335f02c4567005abafcb8ea98c45588cd610663e159eb382dc57ccd0dbaecd2f906b8cc7c28ce3382d7e66c4214659c0fafc802b5c16de32b120f4cd7cec02c659d9a5e28371818b)))))
(br 104
(k 5 7 0x2f0bc45935f102408851574a9179627122c9afc5826b8ae843a92fe3)
(br 86
(k 7 11 0x19c7c673d07b953c60bdf543361408312a47c02109febb8219508684ce2c508bdc7c10d0c5c9833508fdf1d394e149566611ccd33a7a11fb0673a198cd33a1a7ed0479191f163ef1a0f4a46fb10d092666066cf3317621e8a10fb2e943263e22d741f6df65095666618330d678b217145c7)
(k 6 10 0x409991654d540884bdc8110d0c583e0cc6766a2c5ca83e1347c45e38f5a3d0e386619a18db43c6088dcc71b998084457e4084ce0b75b12f376d06ec74531c3387ab558e215f9715db7))))))))))))
(br 103
(br 137
(br 111
(k 8 13 0xe9a41e1c8b6946337c7c26149681f200363451f0522c8aa51147ca45cec078358c38874340fc383c5c4c2cf398c260d39d50454b12c3eb76e0f116e307983dfa53e5b5f10961cf18799273e2ecbdc7d205d3c412b74a1784bd522cbedc49a892c3d4a3a9a1152c712283d7c42517c41e32ff60761f3ce251702ddbe54453ce4597c4643e45f125144a30f313d3c40a2a3a28c64451147fa194b0569063450f306963450deb7e20f95f1051f8f)
(k 8 11 0x1f11078174539a591622933629616296b6ff62f884db14b1709cb617e5c562963e22c9c9d5b2c4994d07f6cf1f1f34b1d04b1db12c41d1f345692101fe70523c432a2de2c1a4ed8d1407c76dc852c0d2c6968a1e4598c631cea8e74b4d03dc72428f11e0a3ebe202e39d54b0347c1caf88be2964212b20fa2139a5d888a0483c6f4b7312e15fec09108de1e9f2229f4251152c3ce30792e22b7a5848b84981246b12287a881f3452169c7))
(br 125
(br 111
(br 162
(k 6 9 0xb212e0d0e2587828191303e632a69e298631714cc4ec374752aa64274a142e2998a6cd81f294c5446e1d0a625dd8e9720c9453c5c8b3112a0a0ca98f9d8964f8761ce55b4d0d)
(k 8 11 0x1a17b9046de318bc762c0ea58819b03a0a1a3ea51620a1603755846407d6edc12f55843c170f9780f3b16c1e9a0b41ab6436203406b098d2cec6300f71610dd5108e8610b4a643363fd9161db08ff6a63a279e53461278cae43694dc41ca81f272586ab8ac62c1f61e90f0340a28ec42e1cb9308c3360b0ff61f4f306e87154f105d4d3e94108282f4f327885f933f894c5d3c27a686ff0c94d3cc3aa1a1aaa6c213ce94866c53518e2538b0b1d13))
(br 120
(br 162
(k 6 11 0x4b14c2998c14c336171e4993b0d3fd12ed407dbd3f4a1d0be1c17885bd3e0793b3986814bc85211d4b0051f3b108a25f9735b1f3)
(k 8 12 0x6a86b08dee4f3bb98b52f2940e979e8e63ec21e1e40b7215ac62d1da326c1d5286b08e203f32c7620645a632303e1d5c93232c762dee16c74b10640ac65f6ae66e06414a36d0f36a1f32d0a507cd6a3adb720a52587e8f5b4768d8c07cd3f740c8becc61f30fd7fb2cb0a183db905c3e1e8ed180bd2c5c3b462c474841402f0e0f38cc6d51d2307c3ae23e607a94052f26c17b68b81f32f53318edab98177303a22959b14c1d3d1c49f2e61a596113))
(br 123
(br 110
(k 7 10 0x7e550c2125e08b68a0be241f4aad94a294b373a452f49780c84fa5cc258c948f8789602c3c965e2148f896b60c66e1373268976207cdcc9a8a5e02c5b0d1509c440b0dea263e6294b211d)
(k 7 10 0x34850c0e9b888510e90a5cb81ccc4dc43098fc2904dbd41e2b63a974a2592e218162919e90e9788524bbfd962114a617a493138e97813204662c0998e6c1a8a04cdd199b14435847c3c1712c1ee6108744b09a1f397217fb4f10642110cf970ff694852ddc25d28e645529796c0ecb81d1f3a5210dc1))
(br 102
(k 7 11 0x75d2a20b0752c1489c742952f497829611d22225cab98f88a61590195f214bfa41baf88a5e3a2166c1a0666c1f10a5e3a1b160f813dd5f1d21d3fd8c8ff6265ee60a00a32c6531685e5f14b9916450d79064862194817a7983adea19a50d03e3a119b613d)
(k 7 11 0xa33fda50d308441f074441d0bc1a06b54deac27fa0e94a5db81b84c74c222035e46115a500ea5cbcaac88a10dbd4740d0358454398f876b7b8ff452963b2a0ff86e1301a968a3a236e42037110c41d5b4b973d0b69502713114a8e90845370b61fe90898b60ff534cf1f321451d4bb705)))))
(br 129
(br 157
(br 119
(br 179
(k 6 9 0x39878d5b51fe8731f35f51d0ddc94507cdcc7c13f2b6be221390dd0a8798965f15b970543edcd3e4109c80a8eda8c7623191b98469b07cdd5f194569)
(k 7 12 0xdd2ff1a45fe1e616da42523879db9822b4849afb4af89b8dde911c2293a4f747c6e8f97da43c658c0ed8dcc079d18d24d731913047760f9c28455c977461fa2a03e65e3a0768ce6d2da01d2ffa37f108cc93c88e8cec63731f0f21e0790e1787ddbfd8152101eb0a136d453765e3a148ec163e0c68a1e17e8a83e5f5f105485a4663c17c2c4f9631939))
(k 7 10 0x4c8e9a54c1d1a6c44c8410ad92c39c7a3826f1cf8b673ee908dee0e8ff51d2c4c992583c14a656daa3a174e0ee6a8eb9a588a3e02ae62c474bc52c42262c60c1e2c60c745193c0ab766466c61c2c3ec098431e761585f2f88ac37b9fea58e90f38be059585f0e75474854c2f8c783fac79d8fe2e753951f59))
(br 167
(br 181
(k 7 13 0xdd374447484364744a1b874e60f9a2a3a590e1611c74843ec41cf87fcb64b1161e22fa587823a597c4b5b91458464de303f65b0f10568e97aa6e8a68e423b4e1083c4079c7848451143cc12960487887ac831ec875640c9aaa63a27a3ca30b87dd01)
(br 189
(k 7 11 0x3a5e21a654dd1d2104617e56c232fd9042e2726218d15a429b8cbc44b5b047b25e1c54c22423a1f63ba1c377a77c3c0f6902b530a90823535b374891526d4cbcdd0254c2a222f8bf6474f45f2d90a31390d545f4c29d21ff0852c129cada7c89a0d17cb7b262ee22fa43c8b22c444dd91c69f2d547936d42fcf92c0bc79c2a8e739290b7b916d5391da7)
(k 7 11 0x1cea807f4c283682436147406878b4c78354756cbed27a3543c6ac58e8581da707892c2f96c741f60321e31fa22c7494042c870be2725f178e9ea7a805e968e0fb035bb6e3a420769c1f61610bcf361ce9ea3a2db4868dfee7393d11)))
(br 177
(k 7 12 0xe6634e1cc421f6084769d1c39a7c9a43ae70c8e6627e07d9347108b6aa5a7c8c69dcc42a603e6423a05d1e45eaa587ac80169012b2a707dea9b214f640431a78b08b31d90b9621f70e16042965ba71b8741e08e0d214b0232e5f118c1b4eb62f89b83c2dafcac61d3e418cdd6c1d5f17c50e2f88b65f151d3f6910fb60bd7c4429e617c61cfc17869dc6e87d9313d)
(br 162
(k 7 11 0x6303de90fc7c3f69638f1641f87d9647ad213442fe262a61a43e5905fd9693dc903f1e597f10f43d312549a0752c199f8f074f5a4a721c3ec7cfc341a58cf469188694e3187cc3ec690c5dcf54dcc812c80fb3b28d231e1a17d88c2688ddd0e7e218c461f66e00466445916a3e210fb1f35317)
(k 8 11 0x680a587323a98347c7301a5fdd110521e20fb03407642c6ea985f9696305f149f49a58c44f473859161a1e8889e8f318c6818b7f10f5cc3579c9eb90103de9cb22e0f4188ea59f87a110014b1d3f0d00d313d730293a4b59f3f2d562a342a3a5d38bbba6817a58967e1a05c0ea59f86808c64783a3e589f8687e03aeee21f8cb9a987d8e7530c6d31e03ec4be247ac4742f8fd7c562d21a1894c34c7dc858a7c8c4b1695319733d37)))))
(br 113
(k 6 9 0x3ec2283c54c9b0f9b087a1805642963b4e0125e22b1d0fb00ea79bf88b4241dad2a212be2b0f39)
(br 157
(br 123
(br 97
(k 6 9 0xe645c7511f89f11258b64b5f1c118e3fd0b0c7b50f9b98985a0d478b6b50f9b99ef480b1eb1982109ec787a0f9b989bfd8259f81f61ed3adda83d5b1f31d)
(k 7 12 0xc3ba7a3753cce69e263747b365a076f22139e082db4d183b63733d0d0f45b29d8fba0eb2ffddb169730b18c5a6e9e84530b7a83d25896e6c661096fea738f7fb07cc2d2958da4ac3f4077753cc370eb7a80f121c3a8adea0ede4acff44787a3b46074f6e48a731f3146ad2d0deb723fa83adeb46ad39c7824e8ce66f4a52a282b4b1d63690d0744f31e9fe8be21d690b3f))
(k 7 12 0x374f953074641529c0e87e8794b08035bd5a47296a707c4510edeb62d21f61a472c60f8680d6921034b7ab19baf8a9c4f307cdd0bf63c8f61696f50f29790453b518690ab1304c17fb7486e377a43c7c1f31d01e3ed2c62c4340bb50f98630d05b4a9b980b43cd3e50a323563f407987881e6be2214f953390348e84f766c2ff1c6dd2ff4f9396111))
(k 7 11 0x1cc093988b68736d1ccf407422e67a6382a963fd2b49e0c4341ddd73296d10e0f725a2c7429f38b80bba681d348786c98822d91d097739027a8cb98ee1a614779c448b0b82ae627b9cdd8b01d693d911c56a6973116d13))))))
(br 113
(br 82
(br 119
(k 7 10 0x8b0107fa2f165458786f090a24f30a212be1fad50f3903fd095f11eca2d0b5b23f8c7c5808980a010c6ca8b2fb1b2f204c59160a18c9a46cb360126a0a2153646cb1e8a18425328235f070f10f088142d146614b3f6d43)
(k 7 13 0x22aacc34304c09ab3648b051c809970c2467fb5630b0411b1b6a1a5ea86a8089f752b8d0948b09813647fa45848d58b25d105a6521c69aa5db1a58329fe90e367c01ed417db28b4cb43bbe56aa2f45b5342b458e48b1321886da160453562cff4048b22ce45f4522c4c24146ae08650f9770351426259144b433f6d8f))
(br 162
(k 7 10 0xd90141f68618c61b1c5cd885408f9986c68696763290c0c5e516a20a9a0fc80883c34bec089ccdc584d82ec858ef87a1bc9e8da2e891d10f186c6976e0040aa210cf43de4092ac040d42544143d0f8b8f)
(k 7 12 0x22d8213031bc9287c14da865897c6acd5458eb628107c459967f0408b6bbaf8a683e60f65d8c0b4f913e49c527922c130a52f5430a1c7861433d3541a82c5a69189a478f3d64798e754d6f091871e219eb0818e152dbc48b19d7acac3d478e62ec41aaf2c64f9430b4f29a0f473dd84e4be8c8c7a18978b4d235f1024f20132e9b1610de4398b3d810f)))
(br 111
(br 137
(k 6 10 0x5f108b1963098e4746308c5b1dd54b22c5a58914bec7c1c8b46ab7f93c597167fa438468ab74a2284b160a3164a03a7c588768e1d16329e202a46be227c8d140ccd83a453b8b058f)
(br 129
(br 82
(br 85
(k 6 9 0xe42617d88f244b2b12c9b3a13544962f937027a14d14862c2390839c92062cf53dc45a68dc72159466491c589ea84d1f124d440f14997c45f1f13d87)
(k 8 12 0x1cac426b28390f91e9f835b1034e465395166a9a13510e451135b025354f304d94350681a72135113a8a510e4f4fcff5bfc472586513114ca8e421fc53ccf41d675142d87ca58453fd3d3f0654d3d1348a1a1027fb1e226a336288166e3283553214500d8b3d1fed161672355d50e9a5f60329e23253c44f74374df194f1653d0d4235332a387fb039e9921a1d832ff616019a345e48789fec4d4414e743e472459b876394ed3408e7665221a53453f8f))
(br 162
(k 7 11 0x8c5f766e523c8f8791364511d61cbec87831093ebd41918a8c64d026530f98f14486dc4791cd49b23cd4f40ccd8bb0fca33f32918f0d06adfe1b27b0f3648c7a9bc84d9d8a60d7f109f513b109a85cff4171f9449a02a6aa242de11c963d0266a0d513b17c4de9a0694c87641d9f85c234881ea2f353358f8b)
(k 7 11 0x459bdd7324d042991316e42174d770016a3270201b02a2be316721d6c447c888f351031eca2a462c5031e1457c7662c4e1c3d1444c28c0923621448d62de58c5938a22f89ebc805afcd8db878259db18f41a4da3d4c23c55942e265f927c28cf8510bb76f01a0b750176e79635f9b137)))
(br 153
(k 7 11 0x870bed1e23d2cfdb23a23ca23a5aec878ee08ad474e43cea91f1605a3d8b230c12b43ecddaf88b745bbd28689bc1f217dc9e09f8119ec781f207ca5adbb9aa8b43ec8ea6823de4fc359a18c7414e6cfde417c4ff43a7e118b3d45)
(k 7 11 0x4382269681f226ee0e8e48f04c62099b0be2220685f71e23f1d192e46589b68c40688c3b9201f23e20f11d87192d773d01e97d8e9b83a03e25f653a513c4a63d1d373f0818b045a6af89e8c938556e364532d0ca110f9193d0f445c78bec6317da684c3e40f93f6d1d770b))))
(br 119
(br 102
(br 129
(k 7 10 0x4ec419812286f930e629a2a1a5c444bc091563164e10d7c22116a336479a8a663431f790471eb12c48f239d08f23c78706b1e08cbc5948198b0488a071447fb161951e8bdf095f1d)
(k 7 12 0xb4c663874c76ab7a69189b6345a280a9aa858fd5f1072321e2f26d846352d6102147e58d7e43b6a2e63c5a5a83aeac631b09183a18588ca2c0f2e0eabe27ea2901607152f10638108c1585b173194c68a6eb08c61d2283ef85f91501c8a4e3e86222fca2c111b50c1116b28468b072704521839789486f09328de37af838da07431d77))
(k 7 9 0x8c8f4dbc8bf25f18b05026bc82af884d22938a4450c290a82421af88888a1f622823293c8513fd6cc5af882c38379084842055f108b275f1117706caf894b6816c75b57c42711ffda3a12ee2c4c2651507d8150d12dddb50c258e88608c2363434b0974a1d10c6e3fd5f1153f1144210a58244b09f29aca435f12907c1))
(br 123
(br 107
(br 157
(k 6 9 0x3f463064f211a7c786846478ec54230d2d01e4ee3c119d968a8381d9f1ce941d4b0d3f0db21150be31ea50be22a425a13a574a07c9081f209da84273db4b1d77)
(k 8 13 0x454f92ca42f8a692d4a1a16d7c42f8adb992d4a04cb483192944b6f1167c25ad8e9181326af8a7c780d1517c4a4131d2177052be2068f2b763a508f14b7a588f168ad29183a08d8f1e212903b3ea51bc3a967e0e81dd52d58d2c421e434c74bb2321967c96043b22a689dc7f10b994ff41a227bb0d21d9295f10bedaa259191e752d884c76a3a0e82a8f90543e4fc06ade3e42e434d53b150f9d9a54d01197db2a681dd963146234d08c343f13cc4f33fd1638f4507))
(k 8 15 0x3a0ea187e8a00f291f83815141305b108683abb2d9188ac6520e05828653b168ca2d23074364547fba200eb99d152e92d6e94341580a46de1d07c4df4ac67e6e05621131cc2c4401a1f26f4a4e83f50343e4ad2c74fd0edc08c1ca41bc8f640a3e044754594d885818c5a7fa0e52b104452be20650d291682d7c5dd3402c94144c05889dc7e86085dc03c34a43188e3cfc1c0471e1e21f23ca434260a4345c7))
(br 107
(k 5 7 0x258438e01c462a58a94b40af46942d211d0fbc3)
(br 129
(br 116
(br 162
(k 7 11 0x551e3c27a68f23e626a3c8c4328c471ebea1f207d8c211f311e483e61bdd5361c470a2421201aa2133608e6a29cd909fe8bd7317c5340a2deed094a8694c87640f37ac4299a87a88c23bd8f8b)
(k 7 11 0xab0900745a8a38ab510923c8709e2d34863e1e5f92740243ecab8beb99268467507d813170e0a43c4145cdbd1cb70904e2c3ec422c4e541490bb85204aa2473928c9f2345898ac380929163b28f4bc587c091623c8c4784c5c3845939187829770f2379453e46eb0e098fc51778b4d5f1))
(k 6 8 0xee4fc3c093e8a00f94b5b4702c24740482d9bc4d1c76c4098d92553093ac272dc685f60acfd822d9531d4745b7))
(k 0 0 0x0)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0xc0004100010000000000000000000000000000, 0x10411000410000000000000000000000000000000) :=
  (br 184
(br 180
(br 186
(br 94
(br 66
(k 6 10 0x18828a8559949124624e1c84ff3f1076160f71f7009270b57351704e1e09c2a160e454c4160c1f887b9de723a81ee3ee016fd5cd41c052652424cc8581ef961deae0acc859c831051fd37)
(br 170
(k 6 9 0x1715cea3201cfc46d8ec15d41d43c1c038ea76521db24544e0aae6a0581e7e21d8c83517096b)
(br 58
(k 7 11 0x994e9bca8df1fb147a45f2704769a895ced781d83832075e265dc06420e417320ec7dd329f61cab8391f734c061b574f3715164060901f8a8ac2f4c2b03376b04659a654cc40ecd47dc0c9d8361735570763137990b05164530033b570b0d76c370191ea80a7f4f10f)
(k 7 13 0x158d9a7b42be91ac051fd0dc6b0c4160c2cafdb29007121bf690637e9150054aabd7c7eda257f495ebb4a028445d5f503c07dc0bb302d5f543c7ec11af01fd574cf49befadc9d1c471e50fb807325fa106821e4186aae423f617c7ec77e9af057d5e937150226e1887811af0122a6b1244574058b504b2030f2f12bc030f1f27cf))))
(br 202
(br 86
(k 7 11 0x1ccc43b0f717fc761602e653fc02ebfbc1fd0ec3dc1733ca228b40080a765fe1ccc6647f42ff4c8070f008140702a789d87bd980b8083b7305310d6625a265920ba789d8bfc3dc03c023b7f48879b241bb79923bcf99354016f12ff0b57)
(br 78
(k 8 12 0x1639ef0c4535901c173f859dd986a059dab80f2943805948cadc1287993940fb30c41ee0b9905a078240216bead543aba881e09596f02d3b016775efde1884f1a8fe8f61ee0bafb990dffde1883dc5f56f8624e17329f603dc270b18cca7f8620bfc2ca62d591fc0b319903e0200827def838f82d0705ca8780f70593889dd98622d1cac93512a1e01089d80908d997f84f32161d8fe31990f757cf)
(k 6 12 0x17d600cb36616abb780b4fb27f8a202964940bd50762e314f1b30173b0f713c42c5aaf9e001165dc2dbc8405f580b4fb27f9320920be73f5209dd987609c042c5aaf9e1f1287)))
(br 178
(k 7 12 0x596b1c9686a17d5d32ee132be0a0f030061e1c8d4160c2d1a808fe8ef8301975b300c0300a28d47dcec00bf81ab5c1804390d404bd7fc179367e676ea139bcc8d50f5286a9d8765f599015f0c404a151b39a5370191a97f8d87662648d5fc04bd5c2c3a9aaae01807d60ee033100c7d5f3c9c3c2d6a83901029057fc3f1e75fdb)
(br 214
(k 7 12 0xe6ff324d9c8feafc9b2c8ec3b1903d4e413ae82a8aaea1dbce91a4febb4a0544e02071b97cc859362d05c05e020f1f7598b9ddc8073b1917403aeb7807e9a500b3b4d8081f91dbf838dcbe643dc07e67f6fc1f9b30fb87f1f95700fe780a036f270f21e940382ecc172fc1c010a85abae80b0b8fb80e0a8585d5cbcec66bd99a72172345)
(br 58
(br 250
(br 132
(k 4 7 0x2941a8b55c2d1f707f4011dc7fa6030b995f)
(br 111
(k 7 12 0x7a87dc3a9a8ea1ebb60879d0f548d9972351f701419070d43f880dbf4fea3216ea760d47dc353f107b16dc99a723d9a8fb86a7e2bfe03fa0316cddc8f66a34e1cd2933975230763fadb126179392a6c3b14bf85cc87b351d8b4058c8e47b352503b190b1a8b644bf65819031698cd86a1fd0be6a3b0b7f57)
(k 6 9 0x4d96b5853394d9b66a0a0d6420912427550f06449350525e70be8705078180fc4d53207b8cd7a78760fcec645fa4b2cd26a0a138992f9307e03193b09c7535bf0f07)))
(k 7 12 0xec3dc16fea0e4cd98ef0be641f9499119f883b21cd5333e22e8770f66ea0b87e2912d00303c88fc88dde1cc0e1705c88039b753b450be16b7ff79c8ea0b07e22f7e4d80392f617f9d4756ff024030f1750e5f013f12d3507273310729b31db07b81da7886e5edf21a53cfc4355f50b9957))
(k 8 12 0x3a8253500c649c3c570d5d43584835690d49c043fd74070949c00ba80b03ba9d891351dab87b1cba91ae8ae008dc8c073b5f450023e031990d9510712ab8493ae8574cc98224e047155702e664c09270703bdf991d40b9902d5e4c0c4276402aac247c9c0624050753b0b55d32224c84838038b4310a85ba9d88c03954c4313f85cc8311fd0d6fc5aae030e062030e2b0624e4a5d832f))))))
(br 162
(br 126
(br 83
(k 7 12 0x439aaa9040a2e97c3ab203db01d178527b83b17bd0f70b244a1c145efc2f4e29eaa1d4e26a0a13dcea0a1b39530443b96574be8917d061dc22ba5f57e90ec28e207bde8ee11224255c5c13d464396ff2f79fbc589c53d444876155db66a41844ec6c216fcbe4418eecef45f17dbc5f1d57690b)
(br 193
(k 6 9 0x3a83dc175130a5f37e27bf78ea0c5d4fcc27b8ebf9918830faa4d7414ae80203898d003295d00e24035f6f0295d00e25bef4058092687031d57)
(k 8 12 0x2140f8aabaf574006deaeef125f0252604844dc744f3881b0bef1dd0623b353d4ad05b355c171540407b66a1645c3ec180c2cec1aba93dc3b77de8028dd9b8a982bb8e483b0f70ec6ef4bf0146c17c9dabba86ef87d112c8020e9a445042f866119f8319a6a5101024525917053040d0909e3124fc3bb9120372c2f0e02aa07c049ee18c38197f8690b77859c9b8df85f0e8bed2160172401b58839305310d5791)))
(br 216
(br 66
(k 8 13 0xfc81d4f700eff7a1a01c7401dbe407154f50fe0e1a01b060a3d82c1a02073bbd20c31068090606fd4f5cb1a8483c980b0101b3b0107d60c14068ef7c1e1cbe6fc0d9a87e41ab9c02f6014c45c3b0b80f3b0147e4c41efc174181d833706a120147cfe2a3d270b0147d0543a0b061cabd273864c2487051fc3c1c1d079229b870100b2608ae80a4688b4474dc355c0baa817afb0c9afb571d2ff0043b377f1040a37014aa02179b23)
(br 46
(br 170
(k 7 11 0x9f0f6058798d431068380812828ae2f9071101f9068d4be41c264c740283822052702a4ae9094742a8140e024f0f4e00b06888160d15070907d51205f216071d0760d07df87154770b06a3b570727015d0aa052500a3a06094fe7e60e03b011fca20eae3ad20124a1280aa8ee3b9282818ab9281806019284ff3b7f07270f)
(k 7 10 0xfc8ec1a711120881c02ba014dc02071d0d5701436460dc7402c04240d119bae80e86ab84d80c7891b4af98155dc0eba1219a519d1d01aae019548d74041b0edc439049189ecd57a787))
(k 7 13 0x1743a2542a1f11b846033e20c530680de83c75a4a5078b3715d00a118308e941182b4cf8b2410280b1115c460a6e14c776603b1103425bf4fe5f37e0f4d43d3b144fe050d57070a60d0b888191f05031d930b2226900384d9b8a7d7400b480e03828480b01d4cf44e8081c3444742543544071115406019fef42140cfcdc403a083157031dbf0f27)))
(k 6 11 0x6a0b068fb93dcef006051fd06b1ab10dc742e155c03407943ee4606e9efde1fc3c0f5103d0485779babb88ef1d83dd5c1705dfc8c0b9d88239828fe807195371b35f)))
(br 170
(br 126
(k 7 12 0x2c80c0945c1402cfc5740e3cc41cfa5d3dc0689e070a25c34018043b1b4f0b7525d3dc4480b0101aec68aa036f4bab8c8974f71070a094032643edba97c8896f4bab9a8752f92250e01cbab8ba05755016f6927e1f6f841bc24ef121dc12912b495250aba1f5261d2e2ea5d0e02a12ba87933171)
(br 196
(k 8 11 0xb91f71f88f60d751d57235233847e23d864076df09b66aea5f20bae47519bd00c2e09b0b2ff4f01e06069ec043f1073be103b010d4d855010ec0d3c643b00c021e605f6dac1736c053c750799bfc6f13a8ba97079f89d839aab8a78727d80294e030e760ec9c3cfcc039d80d0b9da7dde8014ea9e1c0d9d81ef4be459119924a989ce53074f5b30ec008e81287a700e270101a0e12bb1a0036b31038fd8068185cc43b07270f5771)
(br 216
(br 66
(k 7 11 0x7b0586a2e3e80a4aaa8c8aad604814d60c050d4620c8d4342c0403c3a07cbab9a838161a8286a2e3e827ee854646a0b0606dec0a0ec646a1602004bf8697cc681f89dab93fc0501bbe023f8fa97c9a83c38190b1a86a2e208141900a5f26a1609e5f232630602832620ef840d9d8c87f2f9350b010cb1db7e81afe5f20bfedfa7e632c755c3b32c94097f2f9350793)
(br 46
(br 102
(k 6 8 0x449bc2250418a8828081ea89a838e9120c476e20c8d55c0ecd55c1c764c0cde80b1da7d876233f30854f51d85a7fb881d8390a166a1d805850b195727)
(k 8 13 0x1580be4d4326b1d11930500f1205f26ae1071d005839a8881607e15d0924c1902a161e6349a86a0e1a80d7f30ed3ec4f517fc34073b3f371065737a06b84320ddc8070d352f90640d3557931d01d723b8ae2f90de103b4f0b1913fc7f429bc3aae1dd5c760d2f9355d0101405930077109eafc235004664c74004fd40084c9ba4ac12c9ba45415855b2024e0081d9a0581c240b191d87a7))
(br 60
(k 7 10 0x951280a1473c0c7c3c095b8e21f125d01a9280b4803073e088143e85924821a829282553de7c419289f98d6ae1e0615c5f3c21be55c092f935071b6073d064d90d9453cc407efccbfe9ee1a8655c610edfcfcce10c8194f352f90d011d)
(k 7 13 0x158e83f419447404008e8780103444752ea7022e1090418ff0fa8e80ae8d2128280efe0ea081d0a948056f0ea88097a254757b3e207c1894808332a3a7e603b511f4a92e4b9e07cc4753fc0ef08950f894752e6a0ed0a1632ae061e4e4faf44b9aed96297006a2de007cf3b4ff710faf))))
(k 0 0 0x0))))
(br 178
(br 161
(k 7 12 0xd6155c2be155dc57c37388052fe1e66a03cc9e6a5fe020d4ecdc3fa8bfc1e61ee2afaa42806991c8690d809aaff834874be664dc21cc6cdc4842787e419389dd989e1f906c7d00abd3c4ec5e9fe708428fc9aa77c201406014f191ce890a9313c0d8c9d8083f6b27a8418ea94ec0408a79c9b97ab8188324f1b932f900200a7c987f002761560c029e63265f20c8e6764f4ff2f9975)
(k 7 11 0x18677a646ce4778e2efb35f08c7606c04bdd4050e3de020e4008799aab87eabd8391fd07dc1fd49efe2ffd5570212f9990e47dc13c1e33a24197abba8682116572ead6778ae4f11ba9c8eae25a620e4854fb20affb9daa10406bfe0e4c79c8406b584672078023a35cb80187212d75db))
(br 202
(br 82
(br 164
(k 6 9 0x821e00a9c410f271a21e07806742b81ede3a26e02402052f9c6882590bf667f3378a7b80a414f10f270f5)
(br 161
(k 7 12 0x53d4770e164241e27a8ee4f44048061e641657424030f0de21e6e027245f20029e25f2ea0c55dbc459b39306c9e9397cd5aae0261c7a0ddf8d0f5007b78e8ab8019d870c92f90f004121d87d98220900c050080e343d5c9f5400c01410fdcfd43d43d0e0027e119d09dd55709d3a1ea1e6ebe036233ad10a25916494264c018721)
(k 7 12 0xec5a17c37d553044850521c04d5371fd7b14c4643c68031b878030f0b49e2f975024070f00d9c981e0110e373a5680a0187578d0f50070dc380a9c4f31055a061e2567468a743d43cdd7c5300a0100c3d5c340d80a9c0386c06761c5737d501c8da9812872d03732570d932131)))
(k 7 13 0xed3ec4fb3728053b7b168120fe52ba023ab55661e621086f8c8fe55090f502f543c0782232090024ff00464121e5fa1ea1880493ab85ea88624570c40913b7c3d5bc4c8590822009384e4a1880b27092b0fe160855cc456361c0f70627f0f50b02d3fc1d87bd180040aae1a62249fc0f5310b01c25050f7195fa7))
(br 194
(k 7 12 0x1a8e444fa03fa0a79a81b7fb93b4d8082e494d4ed360a0dee49b39610fe642008033eea9703672e701ea3f1352f4e45e3f6c0e808f7720b8030ba7ba6434090096b580bc3d4427e61f86c740bc7dd329f62cc743d60d7fc6690f382ff0f51707f4cd1700a0f03c9d0ede977710e3a4b97c182f9f05c1b2ac9b78519b0b5047e1b1d01753931)
(br 250
(k 7 12 0xead51d00b07b8eb555c4989c741a87bafd9d183f9c85de86f871467205b6c7b0587f9a9b61543c3a4e3d80d1931877503dc059c92a440b7f570117c35a30d4fd456938c4c232064487b48816fe179285e3b1b0e0961d121b64b0f1a0348e3a5f260081d09488f64a6a2a97c6c80c746202320bd1c1207b8881123f487bf938380b350aa033119830f5)
(k 6 13 0x602074f11fb5f1384e5e04a832f0ee010b27878d0b6f45f0164f073e07ea3e241932031a11c1c1f5014197c391a0380fac050163235072f271d0f5))))))))
(br 132
(br 162
(br 110
(k 7 14 0x360d82d28cf031f40a120376203815c73c5f2a0f880a5e56b63181f030fc225e63bb0530321715d0340486f788c1f70fa7e110fc14beec1d81b7f4a82422050d9311a1600a5f2604c686ab80302a9806059301412118d237500d29888190803da994ac1509b931f1103631d)
(br 82
(br 194
(k 8 13 0x2f6053b0a6421cba98ed41cc08fb80fd18cd6b405334a673920e6d439110099464a98297f8ca40bd8ad812063c4c642ba9c928ca3d8f60fd4f7ad6115a860d076ad0108bd82272657f6f12d4b53fb4e87fca308f37b1cc788094102c7ab8058f1752747de344a8453c39b507b36ca2083eeb503ad02c9bf9830868360302a9ba89b308690815b0a18225c89e6a02f62087a36730232853b53963e5)
(br 201
(k 7 11 0x298368c394454c0186c23ca1ae2068061b53bd07e416185d4421a3ee01d88bdc08fc8a241b7c8f4d3008457c2c0a8d92a0ab101b47df0c4bfcfe721aae0c21ab6bb04604019981b0d4721ef11c47210f7)
(k 7 13 0x3f253022010314c1434c60f673111ec040c0a5fe1d616aeef07ba04393ac4ee92963850fb760fa7e1b208be3f2182c79d40b0690ab85f082030d4721ef00e391515eb415fbce444088580c0604038d95a8216a0e2a06208480d198d93606027489177abad7ac7f1e978e5bd0edd443b593116319)))
(br 103
(k 6 9 0x13ed2011c8d90c0da0e7d4a14c449b14c34537b015f0304992b4b18bc11a9834b6c507c1f34ada7d8e941707c62bb0d07217851a50c8d1f6308c1763535f05)
(br 89
(k 7 12 0x216c4319582afe07c2a5601036f5ba502201810d376269d56c420d9a463029e26885022d9d3066963859f0de37a68760d268e3a246ea4281a06420f97a4601da18a82887a63f215a65415ff0f5a6873e1a75abfe1f00a3256814ed0c0e158d741d2738ec9c0d8e14850c70aae31a7b876460280532c2e98c60776de18e1485bb03dcc69ef3e1fdec7f39076ad0361715f)
(k 8 13 0x2504952f93ebd0040b1abaee07d740c31cf89abb07d7542c6ba4031f635d07b1ae90f806febe220a52f859e83f2fe2202cf4fc0b0c6ba7a36268221a06875cf974458d0c045a411839f20c22bf02822947e760a64a1f2f830457c110946c3d430fb18280dcfd281da6ba8958321095431b2944e3ec6ba07d8d7c0c1040642ba08af81b019920a5e22fe980a76de0374a5e10801473ca7ee4ac6bb7a1ec723b10ae806055f712315)))))
(br 146
(br 161
(k 7 11 0x84479c6988b99a75a0682269b5b9841ca84413a75b62062be7a25cac070f7f01e064a84a0236289c435a300da63db11c888ea78363f022127a026b41b07588121128c54e50439d8818c81df4c44faf63ec7a49a600801e90a9f9d8fa4a8047711074274d4412e1d6b2bd302a020e84a09f60c32d5c7e20fec2ca8e6821c2e72a1118ad657a62149d1da3015f2d)
(br 163
(k 7 11 0x7203001297b85038a9834746c399580f5390021b623a829e0b50d391b0040c6434c1b2a0a9cc2434a9544be290e80a08608a4adac109857c040cb40db08353927ad4ac3996ca92e298d45a2aad0904d61030f49)
(k 8 12 0x168a52b1363b2a9e158649e0a5fc293d01d299525cac2737474521e064606b857486c07c28eca81877184a654220fcd22794b595e996a181b60838490707a0e9e6b2b0ac03610e902b7a923e063d070f04f751ce143fa78e92985bd39c3ff3ba8848c5f09efe3d1da34300c288a8064a0d744d27a0194a79825a0ad8f3250327d2f821d8e23f2fe920e221a408a78ebaae4b903017b)))
(br 178
(br 161
(k 7 13 0xca07980a7634d7fc76d6e634daeb58c4201e4e7a15bf92fa60fa5f7624cb732ea4cea884753c0eab8bc4b882050193cce280143476d60e81ab83a20814220327997503b3203210229f0f5ac114a8740dcd8c643160fbc1ccbeec2783c74b61e9f4bdd41f893e2ab873850d6e6eaa303d0a1b348ca1eb58ec8b1968652b0487395088ac0cfa12e69d32b18ca60f0905b7)
(br 165
(k 7 10 0x3d01dd842a7a88c0dd435e59cdce1adcc5ff07496e4d4078e96f0e9581db81a87b7891b184615e158c1d182576e48e88238e9597dd8150740d1d8242269836e0c6649a9e0fce64ae3226982423fb591ba8687e2909e220f03c63a50e959e8b91520cac3060cad3c179587a09767501e1d57628860c461a66b2b0bc6557fc658a8780fb91d63032d)
(k 7 10 0xe775230ea46c2358681d6b03fb4daca615cc0a40e542ff2b244461ec2c61a4118ec549e36c203a567e0eabb2b1d2901852690e9eb59683a9c8eae69a13432360781821135d46ce4e6005040a9e1a3e802060093c2f0f412d31)))
(br 186
(br 58
(br 194
(k 3 4 0x5a4cb08612d2b65)
(br 176
(k 6 9 0x49bd0f00e32490647b039483b2949990f734c03b71a66a923590ba65aca018b43eb4cd469cd8ed5b32920480a392bb70d3293901e06321a5241d8a9a42bd32999850b)
(k 7 11 0x24e98198540c7f424e990a065bde06285030922a24ca86ab938a14af4cb47dc328fe839b71257c2c710f70fa360721e67dd349001310306ff9515a4e9af96ab824969883e9f86e3c15e9804b42c1681e92b7715e87b9d803310ca0a215ec0c7f4030c80606d3deca4270a56edc29490f707ebe01938271fd7e1415c2bd9485269490b99)))
(br 66
(k 7 12 0x51f0f11cc1270ae0c7fc01e92c6ca1257c3dc15a4adc2c418ff87e115f02a823d0f2dbb0f43f02ad8d1d9a5bd01631838ca0b039f98b4462a0285a224e0ec3e9fd97d5cc60588fd3327e62306211c12749014363e8886511cfec9929cebf83fa53052bb797)
(k 7 11 0x64108c7fc65058cc078442d24088553c3be98053cc3d0c20715030f2d5f0088fe81806020592a5a824e2540c2d309324cc984addb93216c2afb881941733d22a235b80a57818a29507a480496988120f4941279700b004b47c57c31a14461ff7a97a5)))
(br 194
(br 165
(k 8 14 0xdfe4ade431d227630f41a5e1e0063d0f6b002d61b9200c973d0f2d0de148fc74042d9504a3a12892775f3958cc916bab790cc9993245a1e1e37234a641e1111abd2f09aeade4a6098f245ca683ab7a6e98018f5d58dac0ebaad47f66c1e81f7669cb9781e3a5c8c135818d64b8a9e877bfbd3756f2d2b07e1b0d0b92b1fd11c02950d9b568920db78369e008291b3d0f2d6105a821d21)
(k 8 12 0x569e5a4d8189e411c81f87e56291dd31eb5829076527a148182a821e0a5fc27ee82d1db789e3a520613cb50654410527641076de1d8e818785a9e0534a06d656c28607a3e0d9fef4053f861108a8dcb9780a61052fe56de029cea31103d01f2b1b082dd30c26b3f7f2b00c8474611856c1f7953c01f2b0ea8775d0143d4a0ff7a225e0b40602279f4449b051d751fd7b))
(br 202
(br 164
(k 5 7 0xc28d0ba7e1f5242744168782d2487b093dc471380796a8e88070f5fe10f5)
(k 8 14 0x7ca968186103af9d5aa217b0057b1fd0840f7312482238d9c8820312a154f0083c6d84340303d4356653dd44236a603d04090092a0f04e896c42365a6201f070f0e4fc221464c3956938487a81909007d7cc88ad0f6f1572d01e5aea1c85a16bad7c95ade21eba215a513f2b4243d56c01c76993fcf0b7321f23443c073ecea8ea92aa3235d69d2b0060a9e9fc3c1d7c2897c445109210b))
(br 210
(br 82
(k 7 12 0x359047a0844417ca5acaf4c1ff644f078846c3400f329e109c8d80d4c0d9c96988010fe5621390d0570669a7980aa0b4ee4836b4f07a5e5f0be82011e87a87968d64281e5a1e207e41b0a03dacb4ace707636503fb95e87fcbc1ff11c05b90b47a47731fc1c2728e884102b989e0ebe1e1ea037725a23836f48439a8d2401f9ce693320ac0c3f9581f030f07b9630f7)
(k 7 10 0x25482039e84f2d3117ab607fe7c3d45f1245a5f7605ccc5bb712f725a0fb3fce7349630f705f3d690d8070d13c5f3d2d1513e5a2da4c070d65a573e9ee025632fd9f8529099631f916a485b99078b60e2bb765))
(k 8 12 0xe1bd01a0a51a481b4f7080a01a30b8f01d5f13dc343d45be88925e9aca03d43dc0753dc3d434490f4060e0353c4931654d61126ba004367c02a9e9e2430f902e8fab7887a86830b7887ac1e886204476a218c18de21a1ea5e1a4028207ed3a1f10f503074f57cb41e80d84a31a347ca4d81d477a1ee00c1d5e7d1279c0743d26de24a926529eee62e86b1d93a30b0076e609acb435878af9399496563))))))))
(br 108
(br 145
(br 170
(k 7 13 0xacb6030b24ba88f838590fd13eb62e4b9744f5b036b13cfa32ba95a4f03190b22c848122e2f5740eb4ca5e9923b6f02cae89cfc5bd7a1e2cb280923aa842b35a2c8b7820f9ea7839a8dbb309eba12366ba270fd50bb26db210dbb3ad16726db4f5b71)
(br 114
(k 7 10 0xca5615870a47e38a798ad08b88392a47047443da39081c493e69a7987a0e308d611532781af81ea07ac6a7c0f7057b30f78d011272fc687a84f51c6ed9f981ee299941ef3f6a14bb5120a7b43e40f846240a8fa54227f9e0454c0b07bf285203df0446349c3f8f8cc0f7115f715b)
(br 98
(k 7 10 0xba9f0f52fd27d8c0f703dc34329a8bad6c7a201af8a66b1c899636505b036b0f7b501a8fae97c3fc0f7bd2245613cc2a0e15a542a06be0ca323903dcca6a0242a17327e6b6de748d15d07ec519d5fb397c5)
(k 7 12 0x3f06a0e3e04e1fe6aeeba2e8549e60b80c018c8387faf80f78903dd76f407a3e6d84938724f012ee1fad0a2093f0fca23e1f66ba00fddb03f43dd3ecd7dc4045449e600c7ec557c5103f4574038f93cb9326305dcc859353f10701a98b4c402a51d3770135a2e6a01824642c28af844d9aeb7a8bd354c9a63b7115174be270f0f700e3212a09590735656f))))
(br 103
(k 8 13 0xc43ee24e1e2ad0ae2be2ac061e018ab1fd0580afb78011f3485b9f27c6f55b5f09508cfad806057b4db9f015fcf0c2060580b78d803464040cc6c4005448e296f07801631081479d55a4eb1b5b9fbf003270f023aab488e4a818dad81b5b639f0151b0baa8940150f91b0b550106f5151bd3f2a3606be8a27c4abe0c408c4894ab5f148df39862f9bd53cd3ad08956d36b175ba7)
(br 173
(br 114
(k 6 10 0xd35f224be4497c7c4092734ca53cc35848fc226994ad8d90fe08f4360e11b82b60c436b62a18f067c14ade9bb895047444312255dc139372c441bd5acc43652b6052ca621b5f03)
(br 98
(k 7 10 0x1b580e3201eec038ce2807155bcf17ab6b15d868b6a205e22ad37701a8f8a9e8392649de8a23d8af4a7c04346f574950a85203d206218877a429bf1562b6c60a404d30f880f21e89493cc56f035f)
(br 170
(k 7 12 0x378801b5869444f2236ecc1f9868e2a32203c0406018393ba807ca41f3b8a49c3fd9f7a59b880dca9f9b61513889b6ef3eb6289643b81d440759ef6d9b603a88a92e6f29211b6020300f80fbebab3662735c5)
(br 178
(k 6 9 0x32897d12dba85b1949d8e443a8d7233e0dcbd989e0f1ad56be09f6de9a32b1c883f449a50f3e2aaad7ecc048518c635b0d662008546d7cfc435988ca011bb303)
(k 8 14 0x2543e4e1e0d8020f004b67fb21884f1a062124ee2ee2ac9d7a2acb24ee23eba0887c1f00f662ae2be2e8be2a0b20e3e4f2e3bd0a428c6cce40d838040ed76542a3117e140c64070080c28b4ef8975100d7c54225640101b4d7e3fc1fe81cb8011f174b25f28b48762fbe01d44035f15b321c0fda4057c7c401004c43e8541c023e078045c9cd42bf28150f95a2e160a98d983b150f7716f)))))
(br 89
(br 208
(k 8 12 0x1121e5f031b583f6278ff0ff5dbf0065100c9cb204ed6138187fb1ae83f6eb0139faa358c0c3fd7d1400d8cbe1e0c60e7a2683b5f07b181a285d9d4c77aba06b0327630fbf194590b0b60619bf15602558383206c78ade09c3f60668806bf120d6ca0617e5fbda07bb787c8156f68bb58c3f5271c57c18c940c63128ac6add38055bc0134d947ec0d7cd300815114058c0fa40b02c2565009e962aa58856156f035ba5)
(br 187
(k 7 13 0x8eaa362a836227a250d213cbc46527df98aabb8155291404c4d3aa838876555808cabf12e0fbfe94680dee61fa7f52fd3eb6540256b280d611158c1c6c5fb580e06b28a962bf013103)
(k 8 12 0x8a7658858e718d8ed835acae8064e06c0d6efcb1002d33b172c4c1076908e062536c433b151b06c6b553114e97db2c8a7892da38036f4b93cfa87e805c3fd7d141840c6cdb17a70341607b81d2d1801d9af92f7e0583dc0bb100eaa076c236068a11c2a0e11c2a0eaa15a3b611b03bf6f01ee0db081d2a884705c690bade0aa8315b06236021891cd210c6c541cf4698945c1648e9ac2251b0365)))
(br 68
(k 7 11 0x1eec87a220bee1fe70b3f9284b9154fb20f88e08390eab0f41622a981f6429a280fafba2af88808892f11941508a14fd462690fe085f7cf2aec45f7451824755bf01772fc07b1f480e770b622b11deffa429888ee11c58dcb004476f500764ee625fa5c1e03a381a07117f03)
(br 153
(k 7 12 0xc11f8aabe0beab66e2bd00e5c05a88aa7e23a5c0dbc31318194057dd265fa39437445ef4a4d8cbf76157a42aa4c767e6debd4be2d29821b0883b0b068be475331aa8b32cc7636a603d4a5f1b630345)
(k 7 11 0x2fb85889e8113d1b07e470d0447e16aa072fe164a0e416361157e1a2fa1c2d5404bf2fdfc45309946c328d98811e7308314708b2afb8d943a94047e328d82f103d4b0bd222160607ec60428abf0d0042c3e44380a88de67cf897bfe947551ccca0458c0fbfe903dcca0bb85651bc6b7a6ff2c06b28d81a65310377)))))))
(br 204
(br 68
(br 114
(br 145
(k 6 10 0x2382408ad8bf0415c18446b330acfaee3f8f42d292a848581680c6403a99a87aafc418a612b6e22d81c0f814d3100e69b060c3d469948f499c15b65)
(br 173
(k 6 9 0x6c8af041114b64041585704bf011ebb9a6072ac044a8785603c86def2b06063a1ac2c088af4d0c5cc1364248303106d64a8f5a603657731)
(br 187
(k 6 12 0x8aa8150d8cca01aaa0718c1514b10b3280440b768ac6618dcb2ac36405141431a29840c74148b61a078181d14076505bf82982ec81204a0ca483775514c770f0331)
(k 7 10 0x1359402b4cd40f6b1cc560743006051707abfe0f65304d6868ac600e2e0d7503c07436300c0f037e2fc5cfe0b9546a622fc5c053102c06077f1ff01a2e1a98b29a69508a021e0041c068e60b4cbf031ff0acc22fd1c1cbc2d97c0c3d1b21b820eca3a9e0582f834302c35b182529b182a28b817053133))))
(br 102
(br 162
(k 8 12 0xc641978c6419780a0300c7c816918972770183bc531828b9997f847d9800816ee3d5c2c9a15eed8a0b81f9296505ba82e0b81bf00a3f23bac8ca7a0a858de1d0363850a60e9c4038320cbefc1dc78061d17dfabdd8a65702c5500203570d3bbf0765f29aea29afc18dfabe28778d164bf03208ec0a7818417022215d95dcf40140a083b5720d8c140140aa816532ba040150c7c111d630319)
(br 171
(k 6 10 0x187a9367463830325a4d31d885901b5934412c9aa06877e0ce284901968343fae20592d0e32a1aaa0c819881f13ca40c7a594381)
(br 170
(k 7 12 0x668600cd404430513594550181a860196595ac14a086b655907fc4f3148f89e6291d0310cca148b81d1f0305b939cd621ea8554701bb902218766b761a1a902d66203b31354f738144d6505aca02954b2378740cc4032c85b5ba80094a083fa0a5b9a5640e9fe81f296f03b92b1546b6506a56028fc902e20bb5858aa6602db86235aa8cab9412d38440959a906d6714909)
(k 7 12 0x1adfd6c4018c86b032d0ee7a413f8d61903b173057c93187a092af9eee5b8a15454593ad5dde0462b883d7f5082e65fe0d81b1090b0246b0488203732d00c0915aa8d65a05a0d814100d5f7775505a35b30373b1310823d18c0dcc0f531848c639906125b8a738c60600dce7463830d6c64d75b165))))
(br 111
(br 82
(k 7 11 0x463fdd616e3fc3fc7ee348fa8825f82c682b0b0ce2433dd03d2d0919ec95622afc320e8e5e5582c6140803455319056075300e04b431006d90b329598409764141f50345364d914605a4535f9351c1d3e7432cc80386b289e07310f5318c76216b45c40d53cc41346a2683baa786df806070320e090b8193)
(k 8 12 0x4997f1b961700328c3a0e053a4090307266222895550b4440b144b64e05a4575dac42a81c5a620b810aa11018c8cc29d9a0675157c0f858c4089dc0776712d035858483e0e1fe0060e1fe9e3143fc0243fcd6f407599d5c48d07fdd96df89a0fb18030ff46df8160d268628dbf4f1345501a983ec6328aba2383e40698e49560b6b2c5be1f6cc3889092fc2e6c98c39563e5a229563e31332f))
(br 99
(br 66
(k 7 11 0xbf05208fe31552488abf5b0c58a21534d616924d6fc59451703e150b188aab7104b25a5da4df81f05451650a20954c43f6220944b2028353fb59b7238ec18190d1885a1542c62338a169d5aa14c479dd86a4f082a958ab0e926b7e18ca6328a0e2a882059b262aa3202d5482592d0d416154642b35314981)
(k 7 12 0x22ad82b0700f7f1283005bf07a80b760147c7159d11158c1c411686293023b26168623f26b02c590c55cb5c42cb281e964b42dc4740147cb61fe1d5b8bb3ac185ce11a8385907714917abb2b964d5c22db89acb6fc63166fd6e0147c055319455d))
(k 7 12 0x1d0b07799191598d88be198672a111d4525c45038e80e2f12d88803b4a0c663a577e0ada50611a8a236e1d9317e45112fc2e660cc7fc3e01efc1f451116262074ac0f7e4595832f0178a0b21f074181aef1e0ca9841b487c658d140ff0ea3412c6bb8b618c180eee9e19a2577074906a2277b7bf5d05)))))
(br 100
(br 82
(br 146
(k 6 10 0xb4314901b5fa285882136fd44322d0702c5b26020865a82420d9240910d842d6b5917e45110a20b43e47d64c3c42d9d410f)
(k 8 13 0x631681a4d1ac020f636514c2cb5968429a6229934c632ada0c169885a0d31b28421442546210fd09e9a328ca1a32ea160362068050f5f108820503bbb0155d471eb10b02c0e1473abe830553b302cb28140d018d0797c80d05214d00f26010043d8d1415c6857a228906ba0a434a326b60fa80f91f55b344c60154d6e4c2401f31a22a8a78fa8412d02b510520c8e2281d45053e74135d4472883a7c9808b2251045105010fbf))
(br 146
(k 7 11 0xbe5b3e0202c5a03263082c6b3088285bf2901b3e0a60d9f55430525f6f1ac333e1666134c4569adfa4814524822a62144d40119358589f33699050cb484412c97c2486c825f8665b1b6610cb48dbf85890f)
(br 162
(k 7 12 0x8300a8f073b27c429a0ee076fbb57002c69bd6c2f14197e80507935d0167d8c5b3197c13defe7cde420f290a41e07766b66302d7e433e0280d29aa8c60a02be6600b26215d02a8a908aa12050ff5bb7)
(k 8 13 0xd54c5a621686ac6ca04884091a9ac5c0cb84240a8c828381933010b00bb33187e80bb3318830b4ff75021830b31948190433e5f830b3307087e80af86bc5831acca43632d03c2107ba8a632a698f9c0b648550d859990e5a02df624993e421ac24512104a0e28908599300e1f26b8d09495bae820cd52575622ecb8c60110cff580a26a7eb75d070cc2d9adb9580a35854170a25935074916edd7424022dd743c01c54026b550a41a5105216fbf))))
(br 76
(br 82
(br 60
(br 95
(k 5 7 0xa82a8a42678527ee5340a2424389888207bf01)
(k 8 13 0x1581e9c07010a412ca8a4154e33d443129013302d7e06a289a4521865321987c347fd07fb44291f563a70e2163898afc04fcbf3046087f9ff7b4c1149fb819338917e453f60e785f72799f886523ea1a0656216435f9158cc3511102c07ce08bf47b87c88abf27da073cfc650287d57e52364227a5f9f80a2955c7c97e1f3121a19e7e250f4a5941958afc2c41456301fd008fab78e233891566608868f862b102dc66449815109))
(br 48
(k 7 11 0x2fc8a7e330be666c855322576419f38a8686f7228aaf9fd38078ec8d80b99298b4fc019882c8a663281c26b080f7e454f470117e453f0c1d90ac38fc521a510b4156122af97e454711)
(br 12
(br 114
(k 7 11 0xbc4a0ab79f9126614823a20a844df0e048ce241fa1c12de43c687c80f96e999a217ee8882ade3ea1a088246f2902423a201f046f219f89e6523eac63744437bf582b1a008f89f8dea11456343e266be0f8a3432849b20e45e583)
(k 7 11 0x1622382dc41104a288e20c1654dd06e24c644a891c4403df90e0687ca2808ab8923817dd7ee261c66a202e044dbf1040a8a1f2125e11c5445112d44145106042427a7f84d00d8f9514047c402a2afc35849c414b0485141104df8684509630528a05104055309835d))
(k 8 13 0x2f8114547022be0a74c7ea0cc632b2918c47747d69c41d38836b2d6b424b54099e474f3b5bdc8a225880f131b500d14047c4111f9ba6e81201633f1f500200e08f80387f9bde9c027e11764ab0b81edc0b06f77fd1b0d89090f9112220fa903b20fadb8491687c8ce2425440fef74052a2884a51b70983156192fd24244d58afc8a1901472f0093f70f9418120ff468031bbf5cf075ee94808fccf30774440bf643e4df0143e4de4f3cf091f55d))))
(br 114
(br 103
(k 6 8 0xba18fa358b8e719028d89e6b490b0c60d050be27b86aa81a6305170162982af80205304529e4f70d1b450d6164914c190d0531)
(k 8 12 0xc551b0d034c60a8a6507cfe2f8d8581610a0c34c4016082421de802c104b8bfe81a5f1b1dc41858f8ee3b818d84d38869dcc454c13b85c09018160d3f27da603773104d0d894397c6c7c4b4c11fa646f2143ea2230412de3fc6812033f8f88ff8681fcfce34de3eac61885abe60bce8621f4abb8151b115f2c4bf8d022254f170147cb10d65ae2278f89891a1faa3432252fd85832917e761c4c471bf0d1943f35fc6852608ff8467c1105a5f3b331718349))
(br 162
(k 7 10 0x104162983816ae07e2a60e00c6c7e0a760c44708ede0636421a008be0d87e0c158c47068033e034c60210fac457c3b0683ec60c60c1a9e26afc018083e0ac70aba520c60a2d41a0a62028046e7c018a8a6222998c140b0698c057c058021a024345d5405cfd8c171f8682979982a80d9e2a2f2101b959d498bc715d0500e2a6517414052f09b7)
(br 170
(k 6 10 0x48130a008245c049a8d835c7a89ef721a2e8be0c54214867c0243fe1574a42110cbccc20c3fd74072f003849a934fcdbc4f79f084bae2922e871930937835092fb7)
(k 8 11 0x2dcca0b4c4990b710242d010b4194c85de9782d310b49963650325f57064ec1963012323324cc85b7e28311bd7a5a123b97cb5216f50c4d610570b6cc55c4c486040b5b8ca5a0047e110485c280297858f81690a184c8c80825941900805950886602266b43ac660c145484b7090b1b0244ff01024423a80b6602c0b6642322a07c40412521ac19010b03414cc17909262f09b731b1)))))
(br 92
(br 82
(k 8 13 0xbd157e499584197dfae8284983a0e34491248a2e0700a2ad30fac1978314981090476e83a0e340d8348e2e5fb2c9ea0b43d44e87addafc344d5fa38380b065e00c7c45e1f506c2d6f706c7f6757e9cd302805359883e223c9a2819088a358580503988810d14c145307451321aca01d4c213aa66c50216322c42c0b24c7f65100d754d1a9783df8c25f83b282f818c9941f14ea880e052f454f02cbf07aaecbb5f97885021a10a05440fa979033b065f2d01)
(br 145
(k 6 9 0x17e281517c19066f2691ae26265a71f4a7048d42153b885e9f4d31810096f1fbae89f8121539060120535269f98424d4f7072fbf)
(br 173
(k 7 9 0x24e0ecec4016f17f060367a18aadf809789310809552f3f327cbf66048ee02170046c3b908240f52b93404c47c60401038816f05c891bdf234548103d6ec7c4340aa37b48d1f1054be0c1f15fa7)
(k 7 11 0x221607195dc0730996342e8bd147c0b7f1dc01cef0242a7031dc1214d7dc040d3b90aa806a2a98be2fb105310428a224348d83a740845115033e022fc5c3e4207c47fc6f1f501a36468ff87c88d9383a74f2900a55809782fbf0249f1780a28b82280cf8120580978d8123e8080c9f3780d012f053133))))
(k 0 0 0x0)))))
(br 164
(br 192
(br 202
(k 8 13 0x668a02be2f8042ca4a14242485fe4f52fbb8044909b32fd0920a0aa2dcf770100b96e2e78493ae8492702f668a3242e0760f9e5b660b52404968b93e28780f2702ba2890ff85199808c316aec3c456ee3f6248cc00c691a3feee02804fe1e4ebf4e0369c16dc859b90fd2757cc1f808245c8081c3f443d411dff40402c687fe9c029280416d983802071040a07b3270f5f0220701025740280e369c2c8149402032cc1c3c004ac00e48486f34f070f3fbd51d)
(br 186
(k 7 10 0x2e5e5dbb0bfd3205e741da48761ddc96aedd80b47dc1c3c490905aae432f6601c5a2e4b42fab97f8bdd8f880102574170240fcab83a487de80b55cbe025e0765a02095dbb00f4bd5c3c1c17a482f172d099727)
(k 8 12 0xbc0b8297a033a00a2e662f968012f05e3fe0185a0e1e1ea01d1e01c3c5d27542c96908eda8274f9a201938e87a85f2d4f89221125aa4e3b6a278b4ae4487fc0c2fc685f17bfe8be2f271ff17bba70aebe2b9137a1bcef43305da47f6ae3a4232834ae030381dcbfe6d929e8517bb45027808e8035250a120e0e80ae81e8347404beecbb1f55c14c76ec570ff83d241f544485a595dbb02989578521bf)))
(br 228
(br 36
(k 8 13 0x1c141227af406ec4cdd80657ecd1a7e62fa26ee8cbbb5a70028e0f0050083d8e157aee00ec70a03de884540846d769e3581410b280f63ad0303c420e0075ad36317c840614a42a84f97cec1a9e3602078199a282f3f35a8324973849350241e320f7a00c10ca8241e0e32048c2770197a0e1e93338a0cc0402d9ae83c2784f66b60774619a98b6cd7e9c02ae8071918524072d0fc571)
(k 8 12 0x17e9c001855d632faba282bbb82402ba0fc50cf5be2ae877a71843d7dc40f179fd827808e8238fec741cbc0c9140e80ddd1ad4335384701067474e00aa60f194527715f013d351c450340701a7a688da8e908a55d0865c0783804e2be1256f2e7f62ea5c490f27c50193f3a301a83f57d404740086cff677a8a04f4d471db51bcb73fdee287f052169f91c044f739844474228a746bf4f66008923ebb89222bab7c5715b9d))
(k 0 0 0x0)))
(br 100
(br 228
(br 146
(br 102
(k 7 10 0x17c5ed98432696c292e2a9042b0497ec691c481197144591788b23d11258d1540715ac8fe3d110b506741284a531b264e0b4e49e02af69e0e610f4390bbd0c2391b0e5042b30a19182c87e9053c044367a414fbd428b24123451d)
(k 7 14 0x1ec51a285998119f2f96822a8cfc36161150429a284f51a945ed341c1283e4a2221b0b4f0357aa32d07f1b7b231d010393d89a232d019f05a082728a4612135ec1b28859465a2091808ec98234503a9e0e9189e431a9342e3c06aa90c92c20d7140ec1a3a8a249ade8351da30a39d1d4d0fa2a110091bd825d5d44466a4b81b15009473a3a9a0ab05a641432d21))
(br 162
(br 111
(br 82
(k 7 10 0x570878d5d11c43a7868f8a690e1f83e2420346c7f1af64663046f611a997c119fd90857268f6463e3a3c210e9a12944823f2303f745d5fe43b2f4472fd1a98be2786ab8a6035053f6c2103b151e8353dd534335ec3ab0868d8a64d05239d)
(k 7 10 0x2e85553e12345b9f2f83e741d8761a3626ce89b3e0389a0a2694d561c4f1c825553f83ed81b7b304052521378420946c21555ff014aaeb3e37a7c6318dbcd74653d8633aae9c9281aff7a462a0be1f13f0d858532507653251b17cfc1403f4642f97fa98ec2c510d5533))
(k 8 14 0xf150821e5e2e10239f378a908055d0789a631bd3e37a7c949a462a1083ca41096c3fc2108c6dbba8b700d4f0ff08e7c5484fa5297c0a6be6431dc7e1fa12918a8b76e1feba198663f1482331c9928129091aff808cfde4d3a4aea2b3e0f8a7474160c21134c61e108530517c3c0520908ea783f20d2981b1d4d09a07f3f26c60a26836a6432a18e7c051d11048be208e878c804ad87f842118d14cae056eb26015d674429a631db707))
(br 98
(k 6 9 0x1ce46f61283fa8312ca81c319295b28282e4c23646f61683e38a16268c23087e99255752308cc61520cc637af8f8968c60680a1fa75231d6501)
(br 82
(k 7 11 0x18c5a0e2694c5a6227400c9ba96c0d214d00326c6ca328653dbae898cbe21994841964c244d2ad84856c2daea760c5c97daa217b1844d050d45a821fdec75390eac21a366208434050fd0b47f0d00a1e2093d75650123)
(k 7 10 0x384cadb0936c840508595d46318dd4610f0c47092858c6ca126d90f39b62987f4210b330d5c27506421357087e936ae5a0231824023857c3cdb004b4841c2eba83c65195d42409a4aca56155843c4d1296c279c194f7ce094542f9f8f887edc8128aae848094557595d455610123)))))
(br 192
(br 82
(k 7 14 0x4070f5f1948403c124a830fe1f4050dbabd928a809180a8508d720207bf01407110b306930936c2300a471adb9d2fc329ec948e4c04288f4043f44bb1188bb64210816ceed8088a1ebf6658868878570f4f07bfd5)
(br 98
(k 5 8 0x13ebebd1063fa0385e288315930502c1343f4c97565230be16662f8bbc5b32d01)
(br 162
(k 6 11 0x4d5fbab78eb3e62ae8ba4200216ae235f001cee29afc95d5bc9c3c01eec557411baaee7c0102b6cbb535fb3)
(k 8 12 0x4cb2803b60080519071936685090a36642161760e01b32d02465250245f0f77166f6568b594048c04a4e1f66c56a8840580827770087af8ca36c840909d7c3ddc650425f330b17c872fd99680b7d880024eba01c9c3e35d40f0010ff271fbaee283a91b783c0b0903ddcb92c45aea022ec3c0f9707b3015634249c92ba0040e4e1faa01fb1520d243fd740a485250ff2f90a44108c1496ec4297cedcf85d3f1025153b858b48edbb36f21bf))))
(br 216
(br 196
(k 7 12 0x51a7b144fb131407b4c2e210041e3a724611d8988c5992681e2a8091b093227d8815d3c7404c52f474845e9397a3a1f02029021e13c74048dec5b80e3a560829e26838e80822738a249070508c2ac38ed923202ba0075502a7c6b1484490cadc013791801c0a4a023f707e69e0903c0c7d938022690c33ce0b90d842c87aa2414f071d0fbf)
(br 220
(br 60
(k 7 12 0x762da795cc623011a780cf802a6a9e033e1942425038289e02ba1ff7e16e7eeba9f0796eb65b8b84fb18c802e49ec3fedc1d1418c141e212502451055b00ac64503c164953c16fc1c6318f141909d3efc3d9a9348c05bc2c48a235b032166522b182865058c816664a8ad0e5a034a5280394bf95482591e8784115016322d019f81)
(k 7 11 0x6f16c5b6f1f10058fd0abac051dcbc402de0418d29150f71aa201c59438d2581270f18c008156c8c27758425b0047d5bc010023ea2a028252401278dbf21c8700b1af646b70b61fe007110f9028cc693a2ae84087f48251490cf806a0e937e008023ea87238d5d7f9))
(br 236
(br 170
(k 8 11 0x700f1a222889cb2ca0d4bfe596535c980e03ca846561bd3e2c88c74964c0bf6140e4a1909e2325455d0508c359307b0d5548c540ff03555238d275d09c1aa891c473a1a847722394572039ea7c98e808190b1686f1be5d5cd4328c93e97354727d2e46420467ee0aa4a47d64e0fe4e7ef7a055192193f5d88593f70a44a2b276f02c2e8105a6a0f2e1649416a087a0a020b217ce05a7c086a0b071d0f)
(br 162
(k 7 11 0xc8154f73a88054f831d8f62dce4f64a022010a85bd97f9a80bb11f90d4472cd18aa051551c1b02c19653c029e8c4ed4c03b1a279855bc9c3c1540e0519275d002055d2fd017ce0784a0b6e0880e1e0ec9414664d8c7b2789e726503a02378ca3b1d0f7f01f1e23b6123)
(br 146
(k 7 11 0x59867c0d53c238d5ebd819253f858e8086b090612d9f05a622e46a9e237b0a219253f858e80c98013b81d06b7ac5979d0964c542c628a82086c74e4952e624206cb25e29d164610365e27ef3a0f544b27f63a0b42191b0c6c4849208825a1593c554c435968e7620a47a1fa72163088c61b143270f)
(k 7 11 0x100f3fa5ce4c40161025c96316b2b78017b0020f0141f2e7f3931004010f611fd947497008289657442ca1943f43c6518832160a1c8cc65058c90e5a02df8a09e162d6b1061fa1945fe9e5a01e1fa3fa46720e4012d313281e02c182ffa3010b19014420f43b1))))
(k 7 12 0x63076514c29c9ad989274a185765f51366d9400b78055b4187e1b0fee06a7da6b2808e989183100b36636503b3f3190b6fc514b26194649e23770166519042169e085948c06c4270e873190841e9f620041e9e06ccc921527c8c4e04603260f1d3931003a781d87a88c9a9f263a0200f3a03c98e87bd8038e80803808ec98592a9387a591d0f6181))))
(br 60
(br 252
(br 146
(k 7 10 0x3c3b1866430cc9f98419fb31500e022a9043c9c05de8161ea39d5a1661991d0590f270d572166e43d45c8ed1d99681521048448d0e87a48036c22a421100cf87210426b422011d1141d610f23)
(k 7 12 0x5d801a50f52fc21df9148c842d07a803de9adf8dfb6114bfcbf19004a36b01c2701352d5703f419425bcd48a478a03086908eda8c2217391ac400bce015b6fc5990758a208460a42048b81cbf6283d9a8e494c246020e807e283a43ce4a0b7141c13b7a94211d0157317b4c522c186d95e66c4b9bf2282e0a672022982929ce0161235bb3))
(k 7 10 0x68ec57e035076f52dee28091e8c4942e06473be0c4e494c20246064058a9ade8c2310f50008f53c32163b470216f145bb100f8a0090df803e56c64651a9180d2807a48b4466a5f9846233027e22d8c38a0b646dea52d430ad86242463a02030869098c76d46db7e2838588584fb13119042727b15486c24618a4861231d8199))
(k 0 0 0x0)))))
(br 92
(br 228
(br 82
(br 146
(k 6 9 0x2cf623a61ec11ceb08a8f6220642135242d0b090230d08d4c0c2309a365a620d4cd1b01a78b4288191bd81b108360323d46753c4d2d0b01)
(br 126
(k 6 9 0x14941584453820e2e8562fb8a93cc6132c7c918c21133194117b470300faec998287b16b88c2652314dc22683223539d450301)
(br 114
(k 7 11 0x6468a0051416720e4526680a780601237b00c9b6f809680e0b188e2237bd501c9891ba8621329a0ecb765e11c062519405fe41ec068c028080d1400ec8a68e0f3abe0227ea03ec88a2a00765a67d13454fc195fc0f125d91b9d5b)
(k 7 11 0x3d906d51796d7400f3af6617100d1444076a88d150f8ad8bc240169e2d8d4980b1911fb60385a78fa30ad97cb675c415c9eeb1a0ae4d8d751f1032a7a6ba978160d0eaa6320a84d750c6cd6c5e2982c06be9f3a8a1fdaa3fbabd8c21b02827987eb08198817ef80d29ecce828a6068a192314dba86806752d652301))))
(br 114
(k 7 13 0x1dc06bb2ef7c0198929fe34653f9b262062bee200c032abb815151e02816ee313f9cc68a8c8f6311ee8c40b7806158d1ff06d9436c1ab6728f1907b328c56c31816f19432819fdee348ca43e858c4bd38806117f1c535ecca921bf667e627833364626c8dbc3aa0526f44197c2c9ae21948c0389cecbe77c18ca46db8ff0067670c190cca236def89e654dbb2d)
(br 146
(k 6 11 0xa20200d453d82c046c6266012aa1f0da28aa39310367f017b230244d011f40b011f0c202361548423388489f23185c404c4b40cc2c62425684d2f310949)
(br 162
(k 7 12 0x18140e43953015502e580602cf8c2e2620483f55d155b25e021dcfd4050382990aa809de3407018e203a9828f80614c85542aa993414c4546400ae8db11aee280c40c040abab6212900c0201988124f8160d2f011b33)
(k 7 11 0x560c236309896808996dae84832a4ae8ca561ec2d3132dc8f616b2ba82d3132b080824988eacaba12461c8390281cc409e64242c640b03a481204c181def8d86a62025a12424310502433215b0621212594393105830dd0d96b283906aa814c4048cbc0b41c2d012f05aa38a1fcc218452367f650123a5)))))
(br 192
(br 196
(k 6 10 0x811f47112604263c090053ec42c01403629e0423aa771497b0928e1ed5ce20701d276c3fa78578d0f806fe320485e0e924e1f41200c36574f018d0076c0917657014f071dbf)
(k 8 13 0x2281380aedf8932f1006012d2b17e2393150ee030096afc9e9c2b865092291aee28018f88bb1f1014506516ddc6d3af869c1d382d0707e0c2405998bf756297e57bb2d2acf646025e5f82f4501c077e3e1705f7e924203846a60ee3c7fb10b0369e2182c64937e2f69c6586c2c04b6040938a071f413031e1d4429e108130227fba8cd88582f1d24ac417ba918938af662ac4ad236599))
(br 216
(br 212
(k 8 12 0xc87ac0b141913c75c4091cc642100a7d886a028e2029e108049a00a423ae202c64cd49c50145521233900c121553c04034e4e63217a782d8988b10e8621d230103a0a24c66de24c819d4f1d01516681b119269cc503fb06460a118071d0da78097bd8021924801c75c562020fed3a78b10fed3824032a8091b0805a7d89624dac4030c536023a1a004bc016f084023ab1124011d9b4d2365)
(br 196
(k 7 9 0x2d3d44f3b1c5621a31449817b5702c38ac53dec010298a68a77b58ed802178286a614902c1a05014ec0dc91910c6a6482f013b190025e0be419578da72729c0d81cbc0303ce808ea7df8434f01fd0500a7bd8d6050153c1b0295c1a72625380655016123)
(br 60
(k 7 10 0xbc0148cbc0c88c9e03033e136048abf09a36471a0223e30253a394f0653ed8004569e3400f58034e4200caad6154c4f60302475ea36c924196d38840029f7e7e65e00407058a8c81f1832d17e324d4981af90029580bbe0677c069e3400d1e9c12018107a2255062654937cdeaa1202c62aa0207c240b33052f27)
(k 7 11 0x9e340ac6a2805236f5d0761607028f60085814cc2680969245fa482aaa14c5a0b3747d48eaa020a663bad90031a2a0a4e5e2369dda9f11a2a3e200245238d5d1db4e5d2047c4150777e2d2047c54449472faf97f9))))
(br 252
(k 7 11 0x65308c802832d11d38612309c3284843836123bb2f2940645aae016360c9cbf1407028a4bf229997e9200c7c861279c2ea646421841c1128c042c6b0d404b4921edac8e0401c669c460c31b4e0880475c4189942361bb2f06149a70140e309940c6505808e9094a0073127192488cbf141cec42c090e404c43d8e4c48c31498199)
(k 7 10 0x309c2a03474e05ca3308081eecbc23d39080c49d5cbc0025a6a0380e0232aedf8a0880435946025a496f91245463021869cbb2f046711d210392302524c604058c4bc328524931096fc599)))))
(br 196
(br 76
(br 216
(k 7 11 0xc509a1caba7d88e2b10051fd069c91989b609e9b3aa771267146da7d88533903fa0a27d8fe7e6029e46f60111d9d7158b14b14d29c0246c2064fcc2180b6e5fe19e7034172191b0833111f47d115d0de2f3f321005775d5397e83e93adddc22479d4fbf)
(k 7 11 0x31d185b6d6a2f6cc0485abb6f14134c5260421408497b2cc092731a77100200dc885ec21311c5848c8101cfe039f475c4073e8a74908c776e3cc55a80ee229ed4a73eb883fa467262314bfc62409c423b88ea784d810454ee29203f4848dec38f79340123619de5))
(br 192
(k 7 12 0x240e3ac528c3302038266b455c98138a484c7ac42c0aeff629e5389953c5497b0863a03dfc00959f44f53a8020fbb0141eae0e3a9e3e8579b09191f43b828276c14d74241dab83b571d0edc453bb0f0749bf)
(br 216
(k 8 12 0x18a8103cc52ff08639574fb106a9e31664ae4d15435d315c5c8ce411872ae9f62620033a1a81c3d4ee20043cc4f57b1007bfa68fe35574f04d070f49810536d87a4e28355715ce4afb0c4fcf148dec06cc9629a0b14a8fe87818aa0246c215cbfc3200a469f11f99a992338a248118187a181da68783b085d0508e23ce8e8eeba02a710c47551c432060ecfcc4d4fb0f32b9764fb005927e66a2183b4fb4d0a7760f6ae767e6128c4573b4fb35070f4fbf)
(k 7 12 0x1887b8d9b6c3557c50c2e2460ef46bb3885877497b00cc69c0785e8387a4bd84d490e48cc6041474e5d04a0e1e92f66114ebe970c2aa030f3101c0f0b02335393128c0e07c094607711f48dec23611d9de5))))
(br 60
(br 82
(k 8 12 0xe7278580f93f700e7e06948fa87a8193f23c276c1843f464328ca023200d0fd02d7d4be4053dd6c4108394cc613dd47f401a698c03a793607190d6502406a78080642636a3083931329843f4650044721610309a614fb1946243ce00a0d8fc04e4c401a6b2802c2ea46248143956b94ea1609e22be60fd1feb5ec364369e0217dc368e42126b424c4238d8fc239080d314fb0fd07f6b585c41115a620b0981)
(k 7 14 0x843883ab41bb1090b31562ca6102bd9bad8988268db280320e596236c2308146509109891902a70ca312b0141e94b1408134a0f4ca613f51847c367fa7191940fee586d84134acc2020931232904fb10b1c5ec38ac42c6c048046c0638827d988c96c414c4cc194269408cfcdeccb4e7149001988f91c84589c4c6541fc547f0d652c405713109b7))
(k 8 12 0x14ca46ba0490b1884e29796207c5292f661a7014aee2a9414195d48c040626515235d0313324e288cbc240eeba296fc511a048431866721617c4a36290bd25ec09a7eb0a1b2924b2d3f286280bd994074048d4e81b900432a4d3839f4774781d4d652108e42528463a0211a04e23888c74458408918cb6e2c42c634a14a9f620280da9a781b471f9c809881351d3c042339847ce4f117b000cc405348d62ca538b50d1180e654d01611d759d))))))))))
(br 196
(br 170
(br 180
(br 153
(br 82
(k 7 13 0x22883f28e880ce93a0943d12a8abe887804ae8125e0f03dc5d40693d4e4110189de83e80aea9c472f424bc411fe8c447018f8aa17288d424d104ccb352f250f572702466944040542427d8be44f51d97aba8faaea202baa78d0761fe634091f52f975004a7d9c2352f9758d0faab97c38e2012167d8d5718cc913bd0b37a3197a8d49a71ef4b)
(br 66
(k 8 15 0x11c1296037be030e0f570249a95dd62404c484a1f02535756f0f2704d8d1f70093f9798ecd40081495921b4f80ade26eb0e2ba59f981104c480fa8fbf1aae96238ae025bdd5240082634540fa8081207d5d46dbc5729c0d708e46a130104bac6efc397c813cf88fcc7dc4ee380b0e048ea1e4e5e60ebbe15091d46a13052f901a938543cdc2120501f3f8884a6a4e1eaf2e02624969709c3c04c4a5c1f4277c2b84a4a5897270f39bd)
(br 114
(k 5 6 0xc8e5604e571b0e0041e5fb123886a718d4b)
(br 102
(k 7 11 0x768bccd15797054418900c824ee22581494455c425094277a00cfc4a2417127af36f0752f506c12855bfce43be107c4a6aaf2e01894360fe4844848952409df1458e2a1445412252739bd047a8ec9d3edd44492f7c0d0fc4ec542c9f89441241273ff71cf)
(k 7 11 0x7d3781107f2351505f7cfc073d2c259f81134e880d782a9f40b9e96258541fe2baf9709666a7d798e112f4e2961c71f84530a8c727110ff090d3be1a5445452439a6bcc3f11a96c71511a97be07c137a4f9e01f5112ef855a429c70358d3f3025c413bd270ff015d)))))
(br 167
(br 129
(k 8 11 0xaf8e5e12178572fc71104a123a27ddc2f0e84a593e048e9be25094cc009124aae008ff22fd25751b2f87064a882e3525216f1d49628cecf89515cd67475a40bef4e3124b0694f11100e54349244469249a809dd1725271a2d24a82251090446a4a4e3a1e0481e23195074eb4eb4888b211254f7963d9881b24179e29a61284ee8b8ea1f881e6af622f30d2ea76c93521da20905fa152f251b97)
(br 111
(k 6 9 0x1d6905e3b0e17874f46c11c743d8f91c3c9c64869ec1696065463a13dec165f0e06174396f690e86acb1a4220f7b2741)
(k 8 12 0xc904410188236f60f904693d0b0486486c340c820ba1d1b4f0694f1b3b09e60f8187981e379292c20120f3113d0124a0249429a7ab4c468c11013b27b929203c94638a813be223d1b2c81787424441e827210a35113d13cc6163888f5241dbd85e63c29c80583e92221e61cca8130afe20f81f4befd786924928783a075edbdc96b71102c24d564970781e2488cfe8b70f0b036b)))
(br 111
(br 82
(k 8 12 0xab1aa23ea04aafa21e1a835251f94746742b81f509d100e35740a43cc6b1b3a0883ea1220a39783525149ba7f115cd5443a83faae6a82374948eaa066f4b346b888e1fc35364d894d4a55c0c3c9c17a84aaeff22717ae2019baaa28824d5d46eaa80d5c28cf8a3ba36ba06414f60443e4521e6359d13a1b1f706ef41dbd82dba1f51a88f70be5fe6347f1f51b750371a0286c7d55cbe1c5707d4bc1f8282cef1f50ab1eeae0a23d9fe7abc28e20179f0a9b57358d4b)
(br 66
(k 7 11 0x274fd741b02416241100a2355d7a16124789145124111d541a8f8187938bded01f33bd0646adf0a39e89338d574b014aa238340c1f74a7c7481956345423818147b1c8def80a030f806626e8b8ff2288fa8d9980b5506abee06052787)
(br 114
(k 5 7 0xaa12818783538af4bf415057a4049a93c6c383b9be7e5fbda38e7857358d4b)
(k 8 13 0x104a33ad33e0df893fc703bc6c487d45455225077da444954248d112340b5114bb93ae8051c6bc014d4aa0357154077a128aaa24a81b8938781abb8448d3f9f4b1547e0300db8e8d791a962a346bc97be04a8212110bd07985a8b05dc9d773c4ecf95f128705cc73f1c42a80f3d5c852c145041a9286aa20a5e83ccdd2523aa80f9aa8832520c928193878695501882031dc9612b4aa8a8aa0f8187206ed8def88703295d6f))))
(br 125
(br 129
(k 6 10 0x13a572f01995032a23e0b90a3dabf08641f35250f271bc3a13944be1c679bc3b3a1a83e0f195713d4311fd714b)
(k 7 11 0x2f32b8793f080d27aa7b2c0f858798c8115d0d52d4e2e89f2f5e1d4ec9a193881f993ba9a87b081117c392c8710a6a964205924220c8d52ebc295784a4e04452fe3d92494082dfa761a3f8590a12affa4cae887bc823b7a5a1d2e03fce2ba068590b0f34a8d65ebc0b98d6e2f9fd05c533c9a9289e2b8bcd0a1a3203e1e662112c8c619250b0f6b))
(br 181
(k 6 9 0x492c839554b016fe1a8e5543c2403cd54646a39113e81603d24090b7f0340d1aedaab583f6b1a9dc6e859ce721907722db352505)
(k 8 11 0x6415de784324282cd8d6f61fc4149a27a89eb7a322b8aef61f7e10b085bd57390724f55022f69ea118d6054f5072aa0147f4169eaafba0764f50b7f154c45349950d64f7f00a0f7949350441e43828db88a60c4166c1a7b008b1cbe43cf84d6164286ce40d15c7b0697cf08160d19009590b2ab58d41b21404ac879859cba872050f83235079a48110b1b053951240a1e69ea13c3cd54051b317177))))))
(br 108
(br 145
(k 8 12 0xe31207f81189bd0d611892596dc7b4510d68eb62cc48d301c26b20651c0f152dbcbd388ee039c47d3c1447dc4092d85bcf3f04c7c3fc1cb1944260fa7b78a83f1c7bc1fbf696f15bd2c0b87e29036f05c061fe2c8a4591f14cb27e6c8fcaa5909716b5d09c07c9f3ef4cf33e248904fb5fd3fcf5d164064ee233cfc12f3cfd744ede1e1ad72f25abbd84cd04708b7e898d4cd710d0948e5b158b8653c2f4a76a0e13399f)
(br 159
(k 8 11 0x18809fc0f83e69113d3f8580e44476ba43ca4f6050c289a83b068fa181aefa583e1e7e4b8733e22037041c9e83445fc1c430e5c41f3f8383b5a54408b649dae5e05640c9482c3d03cfc0f47070fc391e8d20f0b512380aa80e0d01c323586c2822df2682cca9788ae5c165ac349a088ce58a34b2e81a4d0c87c2f48b200423946ec3d341c07b1535ec3f06404190f35869890e0f022b22b977f03)
(br 103
(k 7 10 0x1543712154377ab608eaa035b25b79a60dc487e112a82a36b60613594b4aa80cf4888190f6847551d202060aa1bcf818900169550040c9c3ce93485b11308d29e2d9c83239011b9f)
(k 8 15 0x35818b80b81ed8e911c06896f76959da5e2b20d62e064e268e4622ab48036b179f50fd0030ff5d4bd180369f6827970ff10c0d0711c2a615503b1b61036f510e728dac7363da0722a010e41a176b0ff5d01c268381859430b80dadbe14431ce3b8053d546127818684b9ea19c808819579c079aa9c8aa089fc0c5127d2e4a369e1601602775501e0207885753fa7888193886022b7ce4a8548e9eaa03cde0210e8dac0d0c43f58412b5804221b4f032919))))
(br 84
(br 82
(br 99
(br 76
(k 7 12 0x581e3fd7ec6f0fca31fe7f6288fc0747cf067ded183fb6f3b55337ed817aad7b58db63647ebf61f9fd87c87f6a208cfca39e2481c1fdb3c1ce51fbc0f91f83f0f928a3f43f6f59f506f3f0f90fc523ea8afd99ea2f10dea21f39f1f6089da0f93faf58d1248251a4554050bc48eaaa67d1f5)
(k 7 11 0x1040a20892b214cfa92552c8bf682ca3bc85e037847d395711c478d71490aa058d179fa83d2cbc8a67d2ca4f6838decf7683fbbd0fa978513f11c472887856a6aa148fca20a0fca25579078d0115464a0946aa3201d05e401e442683d1b7e8721e611f7792055cf578da3e14981))
(br 135
(k 0 0 0x0)
(br 153
(k 7 12 0x430d299340c1f2a8639f6e91cf4fc01b093704590c27e14dce612b4718c7c0c239587cdd0a9f9e8e730a3a08787e03e42a7e7a1f0506a3e07e47b553034a7c23094ce41761fa3f93b031a93d535e41a869822aa3a985ea0d40c1fa41bb4d4f01)
(k 7 11 0x607e34b60a00c7c058cc09822aa3a7808410187833130182806020071a0a64864068c3c4550181e9ac092226bc81879461a8992e42a68196c14290fd5442f470475fb6fdd1045114cfd563fc2aa3ef8354f24572a3854d012b15424888fc9d4703095279ac898c95d86b6a7f746b886a5a9fde56740c3c278190f74a8d4340798ccd819821aa88567edd550161))))
(br 110
(k 6 10 0xed97006c2050924a12e2000eec7d63444fa0a62eaa09ac84f68090297c802daf7d885509bd5b2f)
(br 145
(br 114
(k 7 11 0x4c8e5e2d88e0cb873ccf5b850727d57272e5463911c263907bd0c2068108e720e7e71a064725ea11f785bc11ff1f40f7b3e67bbc13838783081f046103a3d987291309188ec1278d71)
(br 102
(k 7 10 0x48e1ed0771024fa315c366019383c68063081c3f37d5425c7ac551e4c20295424fa769c3be0f9383c68c9093e809129c83de8721c848aa5a81b0829d9f083b8e7813231ba7eecfb30bd41fe7de861031844c357083ddf6806029ac72561444c24fa5c8e5c20eae018ac39091541183cd3ed2206c207716f)
(br 66
(k 6 10 0x73f04c130304d03071e40e7fa03aa882728e427d3b4b617c9db7676de8981c84c3e4570a2d9fb8395727070debd278109)
(k 8 13 0x1900cb27e6710592ac6849df3c01c73662c80e15dc2a92964520318472a2662c85c595505d021351090f239208f207279ac9a85c7903aa89e0d5e4350735e281a3b782c89c27dcdb248c25c401cfa7e3ebb80e77092dc687e03c44e299677e34b612e39e1f8253f070a25977213e8df13039be3f00759df289fe87ffb4b607253e1b30e48dc425bd743f18cac3f0700659770d6b20333104068e427d9f))))
(br 103
(br 208
(k 6 11 0x17c6a7c154061f9e01885bc2a81cc4c682928aa0fb131a7e02108197ab83fb67d387d3f2a8140290819782e488bd634d33eb60043c4a700958aa121a554790321ed)
(k 7 12 0x16052a8a34d0319a9f630b788f219b5519382601019187d0b218020a11a5e004529ede42063e4fbac5504c15bda43e85800e7ec8567e0a1e484c206623e81462b798c8067d33c5e3ee2ec1eec56f00cfa1e0163c1ef3e2c814bdbcd3c00dbf14053ecf89f67add3d985e1cc78553900d856c6fc52317))
(br 159
(k 8 12 0xa2a9882104aa8c542958841404aa9040ab7ce2180fa3b64d2d6b211c84310941810c123ec81ea20488a08420a1a4f4090b024350a959f82b2f475501023823083243a3470561e07c29fa86ab910985465191c1f0bd20b5472130868c223909a988194e189a5bc312f03fb29f024541f74a39a4fdc636284735530ded273660be576b563182061a2d434d4bb2bb149f0181437843d390fcc5f2bb4d8518247410288512e62de66ae1032707)
(br 89
(k 8 13 0x312b048620e1e01c867c02e3923097100c0e0aa03612371214c209b10f214c20702cff5861038080a011ec2e061640a4a12817256b03003ed85012b05c0203f4641ab89181b087a0342838780a5505c0f0a1c918481747105a43b19104770511c0e1485bc2707c5528c0e14e21583e0f7bda0ff90a7ea1187fcc67c0d0b805213084f463200d848c738e4ac050190803eda30946a3907858da7)
(k 7 10 0x82308180601029f40c5c414aa12de6192021d90392d20498a091a01109840c06b08024104ad6ee4206b247212aa10a42a3771f4fc121f862ee1301cb828036b25c140186b086a7109a780213392315)))))))
(br 192
(br 82
(br 68
(k 7 10 0x522b01c4428b4a79c6808020040f1a12ba11c0b038880885552481c112a8ff849785647004cc5509a710c0600c1402ea08e8255010a69e79032b022821282825c9490a2470155093e829d9b880929a49e6d431879806f253bb0f71e6357070f)
(k 7 13 0x8e0355cbe340335fefeeb3710340eae1e03f2893ce3406741640a561fdb44244c2ac480789555d47440468da93b76234fec1282547455c1c3da4db00e3c87f61f7a309eea5f20581eec1b03ab978550f91aa3c5303e4a29e0f3a020081c40aa9240e5e1204d3cea09b88be40101892051357a78d87))
(br 68
(br 145
(k 6 12 0xd22a9501c467c696f210446f438262b91f760e3fe125e0ffd380a23c8d63868aaa6e212ba01d5c130019291de4ec1e60916406a60f7614cacc92a848a6250f81a530907710f)
(k 7 10 0x1c80321078f81a9581c3dfc0f691a54e0243fd74024bccaf6203dd87c28032f014061e01484550f693300969410bbb23b84c441428ddc150c850fe8023f534908ee014084aa92e0147c840c64033a803a700d185d01538061e5603d028201e1602aa12174043f9784841511fc947f292c91c7f030f0779))
(br 208
(k 6 9 0xba0f29c5e3fe0125f1258a343c008262403848fd85f204a07096f57d15dc7002de2b8785fb3e036ec090080d0f92c8638287fa883bc812828244c4100a1fea20260dbb6f0907495d69)
(k 7 11 0x3489f212e83c69334f26c1a2ec380289aeb48c85e04c298f83828e212ba0f4913c212f30e438a7aa7d1873920844f5078f1c897a3192922489438d93ed26623f242243cc95d0b090e2bb462243c47e381ca3d443fc28ddb7b4ae83bc8de078ff829b887c48190ffb6c867c6db880c06da48438e4848998e18209c98f0d4b26353bb009c75371075d49b3))))
(br 204
(br 102
(br 68
(k 7 13 0x4f4315404552c92a29128740dac430534f95124944c14430145ee42cb58aa020089a711a92828a60d0363cc8606b88f26a062185c6f05cff40ee401954045510d6423248740dacb705752b1648209829542404f313491759092268200aa8866288ee42b03536464f3152a92260fa7413eeec8dd4d41183f46a2e6492a5e61ae206c27d)
(k 7 10 0x4b9c42f526984ae308c2feee23a25fb4495bb897e85b925d449714eae85ecf25ce2c21e5040a490989c711a3b6c7ae24254b809254e8ee3eaed6f5d0011f500a2f109898d0de1200959fd8022b0bc4a22509d1104209660426012b154b241619d1d69))
(br 114
(k 6 9 0x74bd00e0347048e85501b58ee0701888aa032f1ff2709e3a18c447e2484c68298d678bc7fd6c026072702627715b8d4905e1ff4f1d87)
(br 126
(br 68
(k 7 13 0x7fd2e0284b79744a9a9c46904828aa69154052ab49580a55092eb586a0205dc56223d600a3e4716c46342a80ccc492a848ff8072e5e0b203572f17434ca825bc1ff34d88bae20aa0379310bcbb798694a825bc870445924848ff9781209888098887fdd9c574014940e037997758fb01bc7fc0c54028e0acb806b5aa86a130b828051349092fd)
(k 7 11 0x2497ac8ff804a4ac8ee090589c700a016f7681488bfc8bf67c0d27c0d6f511244d75a41540509235d76a7c09a480a49232f871240a5a5e492de04d24bc00aa6c54913b305c9a0bd889e3c9a806861480dac3614eb3ad9eba2f231742eb8ac5bcb12fb75b))
(br 78
(br 111
(k 6 9 0x1a3eab60e938a2038680728c38a2d23a9e0b82e11e6c2e21a62132309a2898cd4350d2b02c243185e6855f9807761a6a1d88f3d90d4d0779)
(k 8 12 0x1242489da813490e36a0e2a0b81c01b1e6f20e6a01d4c231731c795b0d71192298341d244c440685808ac89a48922ed612388245b86bb80e24adc241701dd7453b8e0340913490bc124617824761c1d02e4a130741dbc0fa813495b97eb7ba8130f1048257904d241c3fc0e9583a0f3ad23e80ed207c3fddc1a9286a71770a69226124e14c2e0d2b0482e634309c12939582463024341cd40d8f41d256901c44b777036de5309135b05))
(k 8 12 0x27c1a6549e5c16e8c4d29838880e0bc7f827ce03a6958e828465e8a311cad5412945a4144d2783c68e8090e198981d1a924fc1c430988507f4a69e225268c4c3c40e220fd6c230dc39583523bc8cc13bc88e1c3f239da23afd847bf53fb11e34471f55b044074727014460d4ade4614f13c1e1c7404053580a26225da2e130260ab76e099186b0b10edfa4fb2683bc8439a838d6199ae241d270d6c93f30ead82205871349092f)))))
(br 216
(br 68
(br 48
(br 102
(k 7 11 0x49e20048e6a3a0c81d051c9a80205c52539c0d298aa329e104ab62732a09453ba738e49e8e4a816dcacfa00554821249426b22c6542489e28069f9919a85e63206c2082d2471d0a72a0ea385ee29a8e29a39254907)
(k 7 11 0x69082d22080c0f2e2a13e5d745b80633960c92e9eb71716d244169112111c2f003c13b8a9463f8c88c6c3d384a8e88805f4cac75a446c39a415ca8e9993e970959ebaee0a03832ee053150aa2a11198da707eb7a0443e4533653d7de34be1c00a42070ff5d0167da4551183900c353cc078100c030753791f46401998b63514c1c4403a34943503a8b48aa07474f1d01))
(br 36
(k 8 11 0x8170516c1ca798ffa483f5871e4928eb707fe2554242c8aa1f915da8aa2a1205ca2126f97cc1f12c68311924e7bb828412a848df2a8cbb80ae8aa470aa1200daddc7fc0060102928788bc012b8d87a708e8203ac8291dcdddf250501cc2095917012b20081d042504bba3f56f6782a88b23081d050c0e426040e0ad644d0c8d661351c84929dc02aa176a674d8a781729a7958920e1c524c513c1b2a324fccd48c311961030f)
(br 102
(k 7 12 0x62c80dac1925cbc1421c28aa33ce01904590940dac0314c9414129a904aa03014f003920296494e41706554c90fccbd571244e14e424fa04913594f3092b24a2a8081fa07eb248c170c879849130ce285259350641a14c74b10cbfa7926540d84390d41a1ec75345901a9a7801888a4546129ca9be2f279a3824091671c092f254907)
(br 78
(k 7 9 0x27cb80eb71821fe8d4f112104a03e7bb828222911a3a1c80af60887c87fb49dc04590380e1f9b51040e551502c130d0b2c22e20954b27214d24f20e2214d540e020c833ce24874598d390509)
(k 7 12 0x34a54029c84b78410280c640380e54412a80c55e65c01a3a5c494b9f40b2a0516cc6afb83ea9e70e0204bb21ff657de343f8fd43fe24b600cbef1a333e8ff812e5c69fe5c61039f474447d03a72b20443485394139c8539551127ea2dc683f56cc68e828721719272269213ece49a2683abd394907092f)))))
(br 76
(br 48
(k 7 11 0x52ba238ccbd4e323f8ded2f207e0a115d17a9d243901954179582a9c1ca485eaa0319eee330521230de2f211a4775d158d32a0b6e01cfc691f8cc07250505cf62306a9a3906a56070d0aa560753790c8156cc38550f901d45a48e9e027d1d)
(br 36
(k 6 9 0x46120a61403034722a2923012dc3f7438122ff1f56f678284a8464a7e0a1f8724623bc8081c918a813391f9a48361282956dc24bc3f07fd242329a7)
(br 66
(k 7 11 0x3ca9f8280d8aa3908331181f87cc68a23ea3b0e01f25f75fb0fa8ea3808238fa8a82692331e4134906492858d2f91e6c433bd11c892fddea34511f51d1103923150723666378a67e6922a924469282db8074717eef40d87c803a7da6afdc6801d4f649e61f2511f51d09)
(k 7 10 0x5bca87e6eb156f0240722a1246e201425bc0f90440929dd00a92d204809291f51504a0b6e1fe03923152484e784a0f10fc1e22783809f41b1f9a201cff3c1b1f8a43e404d10ff3c441f5469bc3fcf05091d5d))))
(br 92
(br 82
(k 8 11 0x145a42a0643e453ba0209414510e48c533e8c8a29e02ff31a1ba231b4e01cfa2206c2c39490281c2437c6d7ec2f9032377a7f66e81e340186e3e5ba051344d4f071f50101b251840c0f4e1281c14029243cc6a0991c6c0e1201e3403bc88c7d419bd03c4ae3511c0faa343c44c6c530be5341d3c05fe4bc008682200a78020a320041305a33907f4e1109e9a191c816051f5010f300c43f53cacc2026a0283b4d14c474d4f01079d)
(k 7 12 0x25ac19050653c5d00cbc7d49f10c7f0d9c9244a031241cbd1c050bccc190171404e49ca489800b7ae80155018140481cb7c4808d9980302e580e05313fbc8130d4341b194f01ce58a925f1f609e3937dc53e02baa70390c825741402e0a03295d016f0611ca48660a261092e0a061a963be069ec726615012f23))
(br 100
(k 8 13 0x9f0ac740ac0f7a1f501e3474041108cf20384c510992a4adc233c87e03a88264a92009e29597e92dbb7874143d8347246154193f0f901c412a81dbd45e413d447d47405740a23eb1a44b7ae800c4b7829119f0a20212a4aebfc8490148d6ebb3a422c624890825233b14bf5841164a225490552fd0900a5fa4b6ebade01b1788481e26340704f3090388e571ade7f61441c02144249744010d4ac209ab08514f079d1d0f)
(k 7 12 0x288c94fec556e5e2541674104546609e6591f585498fb108ff80a066020ce7d41fe2206dbd6e249984c7d97c4817b3e3ee243c012053525009186f090259e01425be240701c142901104b7050de4a92378384e8c7d808bc8391149079d5d)))))
(br 240
(br 48
(br 92
(k 6 9 0xb6f346973797449138351c9080300ddb080772465e01149612781e9c039f828068e40f46f211d545b1a8184d47074f011d)
(k 7 11 0x13c5ea39c8039500c943f8195dc85347124941cfa3c8438e05cfe220f279702f6e1081f1c03804faee3a6dc7d03a4888fa1e4eba0069e7d038782353c051c1a83cd84bd07bd18a3790d41a4d3354d3c1c447d0534f47070f271d01311490a40701c1423013e9f87d4f2d584270fa8726086ded18882081d3c051c7423908953f146ba6f7705b75b))
(br 102
(k 6 11 0xa4a0101a78022c929c80212ac98a077220964a22c8145c3955093e81c85c06ae5ec088e250f88272e2921650caa26835445303790727)
(k 8 13 0x21e7d6e970b7556b224b60a12010c5278ffb784f879f00a5501bc88e5c5412ef20621d2e062a421540ab64910e192730ab55b491340848721fbc8577987012f024290aa1277271ff0564e1f80c925f0f4e006d3c0d840e2a01a0659776b21072071502eaa098aa2e92d61204f141b3901a23770b62317092919a5104e1ff46ee0b81c0d714944c252404d6c241387fbbdb82887390724601c2eee1b4f29015d)))
(k 0 0 0x0))))))))
(br 164
(br 114
(br 202
(br 88
(k 6 8 0x2e5204c6c0517332fd0cc3a0b8fd8067f05609c90266c5c9f840ee08a42946a3806238cc5cfe09e6af51d298d274b)
(k 7 12 0x4f2213d4c2f5ebe0449c28c44a34faf00bd9ad89c6644330b8ee4fc2be0195f8fb1fd8124f220491c51888249f84741f91d2413888fc8e7f60b9f88308a5251c530b984cc3f43f9254e8c1542a9a94b0b7980bc5bc45cc3661f91c75fdc652e340063249279117c09e88e8320927e100c07490fcfec271257cfc47f0e88e3f490fd01406018041d2f507194b0f))
(br 82
(k 6 9 0x36c03da8781909aba74a35dad49c19518bd56e44132389c3fe028db1749014079f4ed09174927b5e113e520f0a40701d187fc170380efe01b75876f0407ef77dbb67e474b)
(br 226
(k 7 12 0x19a74ffd5ebe03e5233ed042ee6180d1c490b9f829031f6f4b077e11fb00b82bbf093813a34882fc33a0881ebc2702f663047e01a39fdb3e144eae51f6a5c6813bb8ccbf48d09226018c97eab804a48983e22707c469b05cc567d0493ab8bf080a51cee4f1acf4b1ff)
(k 7 13 0x2d87fe441ffe12f30ad0b866bc0fc235e9170afc687fcbcce1b59f14c9a02e192dc6d784d09998b6922d8cc8813ab8bf097980181de40ff87fa4a9870c28795e0fff0ed8bda97c8920701ec21a48a989616e447fc0c8c29ee97b6de9f1bc41300a075f2d8cc88a61ad68614b37880f22321ea06449135f003af8342633220c892275eb63580e03194ba38d3f3))))
(br 98
(k 7 13 0x17ac507806a0e9ea3530b87d039ad6de83a0eda878a3030053549070058400dd83edb9ade8b80a17415256e278b3a0743d760743c4bd9e2cef084f066b4a32f35a824c4ba664278a1fe0a8132f13f706468a4decf803bfbc8c5071927d257e740bd41c018c9487f0779bd5baf)
(br 82
(br 202
(br 84
(br 46
(k 7 13 0x245373051030f04b0a480d1240d076f361190a64daf900e1e23862a202de69e14c07048bf385307730c9030f077be597f700b0b7882695828aff0516f29c7d87d5bcd6c242b3083212020085115090051c0c8084753096f3079101c0a69ea3f95db79a6828471fa98aa031901a30fe0e1f82807170900ea60272536071701e1)
(k 7 11 0x6d8481e091309b057240ccd8c5bdd84566487887818410c82832410f04838192f9324474f184099b6481a0e325ea30a7b89a27ba9d182e2782f6a03c88553fa9d1b79de8c203366bf74614c240d0bf77eabd53a36f3db5b))
(k 7 11 0x68931a12b60567e29888289e63081d3c0751a980ce82e05ebfe6c06b098818848b81fa0d03724018698b0b79817fb798b807987dd85bce6c1701989387c8853090a63fb019d006a68f00a590ac0c13929b038b87d03a983f9e4849f63c04cfc8fa0084e4a6c23944b2fee0107173fb0fe1))
(br 192
(k 6 8 0x1e0ef2099f4070f4963006077900c0e92a60144c031e3e85e122c908963fe01c04423455dda13b61fd84e1280f442c80cbcfed5c3e8faa625499d0f17)
(k 7 13 0x5c3509a9843b61f41287eb341d4c3fb981cfa2e1e03c5c854f701a533181b581fa070241e2e6a0387fc215cd5d3a1e27221b692032c8b8638503ec11729a7d5810a99840c00dbcc377048ede69e16dbcd254c42f6b18387d632c87fc1e1ff8b6de7b62e6a1040ae63989e49610d092c2029cc42614f1709f5db79a78c20704a4a98920763134b)))
(br 186
(br 58
(br 108
(k 6 10 0x1e0bf66270f490aa0e0379164060f26a5da68b84d44c33041c3f59a9e01c6c075500ead1515a3649950319)
(k 8 14 0xba0f0ba26ae02f6f7ab617c0b976ee69491dedd74144f17c54ba425b87ce9ff82f1c4b60c8b892b72dbb82ed2ba0a139a41f98ab3d6c84711745eb61208e19e78b892276606c2e3ff6e3fb185a40c67e5c49c3e44389eddc124154c1c0d9981292261583cb300f32f34da48bb57e97997fd365feae710917e100bdd908125583e06425fe6602e12aa030ec69130ec5c14640fc141c0798818332e4fc145de42e9f9a40b94c27662f090035dcf0f494b))
(br 66
(k 7 12 0x483c5b111391132b6264455d2c57027898645d5e4433088240664e020bfc9c245d5f8400afce81709848330cc2ff0c8493adc5d5d2eec490b84f120249d74b60122e49275ba5de855208ae064e00e4e06f2b797)
(br 110
(k 6 8 0x16c5d01ee297272dc8805130182d8b84dea5c4112ae618b0818220b9f828925916c14175509714b)
(k 7 13 0x76109eaa518280a1f88183a981e0b9c57ccc1a8380a07530143559177904b71af096e21e57af429bb8fc30a58782ca9a58483e3087896135ee2ba920ccee0cc5ebd7c7c42c817bd5d8e10557a4bb8aa5901464165bcdc52425740c8b89f6324762f66018062e0290479033106104c8abc973f229986d525bcdc43c5505d64820b818821bccae1eaf03199727))))
(k 0 0 0x0)))))
(br 178
(br 159
(br 125
(br 163
(k 6 10 0xfd20805119721fbb65303cb22b02a68b8af03cdf6c3b5681e2f50761e67ff72754d7b14a42a3e7a5caf0a40ff4fe4a4ac3c2b017f3143fe07db88e6ed617ab9cea914d0d)
(br 127
(k 7 11 0x13cad4c1643cc3ba54f4d02b1701e52044bfcadccfe4158b896154ac52250f730fd0566e4b5786b183faf01e252250f01ea53b010370f0f137b83fd0d2698ebc45ec07654fd4aa712d4a022151faafd2b0f0bf0e9704f30aeca573c3c15a5af0b)
(br 82
(k 6 11 0x8a9e14e19510a57e10f270161e6a587013d840175ef4d9d5b03c4c221428c32a0613ffef4d5b4b0e6411726b1fcb990a2e561586b18852b0b004251104a1e2610f7b37)
(k 8 12 0xf2586f70788428e37a814cd2d5e3588adb14b51fd6b41228f0ad61a0fe5adcc2b2983cc148ac4d11d33f95c83f91f9068529ead62e6102e3f9111adcc0f022d62f1608b849a08b58d62e05ed61f0a56167ea3dae4a54aa680f0885b58866b268d64d5b2bc874a2e11c22950f01e6e2bd1c1ed7be0443cd4a1b82e565c13efbc1e1e6a54d3f92bc5683ebd8c636b0634fb51d7a68960f3785e9))))
(br 133
(k 6 9 0x7872622993470ed98c979c70848fc250fc94f9c03c94fc0b0903a12b27ea29a38b8393d11c9e9b530127ea024763c8f69024a7b21c83cc7653150b01)
(br 129
(k 7 12 0x3f21843e7251a6160d0e76469268e4fc0469858340d09425c90bd90517b1c9e94c1a0b110699fc948fc94d0c0ff44bb20e42c1a3ded8a8e85e3d8a8f9a4fcdc1ac34313594f64cc530102cc553251642b0bd317)
(br 121
(k 7 13 0x1a43f02dce31730c4ac3cad1bf4c97f0d12d5ae1390160d4b1c817c2e613021e81a8e06e088e52872d2a39206812162202188ec022f69ea9a1fdec11736303c222d81e111d73db3d1a4623f211c34a1b25446fd3f151479c08c7984b0407e389ea208f0aa551c9182470fe65545ccc4343f0883f089d8a87e0e88e983f9fd68d21d11090b37)
(k 8 12 0x6b0e44614d26e18809e9a61acdcc9010d7f0a41f902ff5b377307e45cfc090d7929b37008373f91461a06e490ae6d6034fe4e444f41589e75e56894245c39ec857a6254135a64b5869b84de9b641b9214f4c1a2ff17017f0b01a2910296af0d61a6e7efe0697b110d61e535e055ec7205fee6c6358694817fbdb183e850d11373d431166101a220faf17086421a4ac121e078432f10d286d9276baf8159)))))
(br 180
(br 167
(br 194
(k 7 9 0x79b24bd44f3f12e4170f3572440293cbfd5c029a81e3f809a53cfc4ffc0d80a2e390f300a6b7201e5e8f19dc91f70e406c315c5c0d0145c1ffe590e02694f2e49e72360725ea3f311e69e053ff1bc975)
(br 224
(k 7 12 0xd60340c049728e1c1441002110b26a17090b0f3db27c44b6f12cd613ec9c44378a82cb8d6110666f03208086f9d055f0040b4a0b22e0d058e424438a8286ac94495608858f8097e280a0084674208173cde9612c330dc48495655c48089715052fc71920db2404d6f604412d6160d8122e3306a173f5270e85f12945bc3ad20a1ad1e20959028123641390f)
(br 218
(k 6 10 0x5785e021788c2e28c9013592e2505036117f05c0a1b25390f07f010292e7f117b002760177d2e22164292e36037be15117f39027110325c145c3cc17e2816170f91)
(k 7 14 0x76350b02cb205170ddec0297fb88221b0145c761ac1e616079829ac8d98dfe5c822dfe6a1ac6c9282878020a82e39d84f01358661116466110b0d42e4a0a8d8297f9720fe43fb1c45d4346a2ff9fd06fd850890a889c8c5d434762ff1b04f0135bd82ff172e4d414353925cb06a0a02d7881d84405ec0a9a8283a15391b00a095900f03013b02a6a3b00a6a172ff110b0f357))))
(br 161
(br 132
(k 7 12 0x42f50f3ef2e4890e87997237fb981511698799aab83f90d61e652079a89798010f8189b7f1fc9f81d011b0fe44402802061ef6ae0880400846243a08cb879f79d8013597a8faad03d12d6734897995a0e845ac310bc443ae6ae1a0243f91a8a8a65c3a1723aae2f373db)
(k 7 13 0x34c72e103b0f335035d4b90769e1ddc9a8722a8fcd60fdfc638a8df09d8089faaf854693f9384e3a6a1e6ae0215eb43d9d80b840f00b5819662e41e6352f906c395ce28760f3049aa7d8fb9c23903ccd4bcc1db581a92829f43b01b9398154b26a1372359d879ab8b8762f329c1e0ed7c3a0f013983a09c245c4b83cffcec3cd5c37f97a83b2f525cbe1d570f3ef71))
(k 7 11 0xd4ec389a8648d809c9187d11014947d0d415dc1a8880fab9a828181e0ec0ee42b87f084f55103772467207991e20f371076078edc81d0f08879ab9a80bd80105c010b919c8fe806179828370305c015501f6e2b9b819fcb586e721798d6050088ce6aee21a621a8231703f1048fb8b9ab08e6b91cc03176b31db)))
(br 194
(br 167
(br 171
(k 6 9 0x164e57d46e5ea558e47e2de23f86c2e2ff2ad7d6449b2785c0053c5cbfc2c9563672beaea0ba6c0f3649c801034f3ff)
(k 7 12 0x2e1b02e0a410d908052fa97a8427ff920d82a618ea58ae374fb1fdcaede20360a3fe153ffb926d9200a1fa2e1b5732ccbc30d80b921a6180f1d0a83cc6cc7044362125055f575072014b1b8fee2f504aae014bfeecffee47ff1b93ec0f30d9a403220798bfc720d80b2cd2009a6ecffc840365ec31153872690f074043c406c14fefa2cb348e41b0180958370e402b6691b21754f))
(br 163
(br 216
(k 5 8 0x1fa1e9a6b17004556b4f03c0d6b733343fa0d39)
(br 204
(k 5 10 0x813500a80d7d4413ff358101aa597a9f8b8b98e20d604139ab8908683087986dc44f3517)
(k 8 14 0x73032b81e21810e61e4b90b886a3903cdc45c0b9c53c0f32405ec0f06c04e4335c4e41674ffc1cc087e2e20e21e6e613d4e40369875cee55c0fd16c5c17f83cdfddc4b900c2e1d73574fb15c2aa7821357304372c9398113c154853cd4309ae487b0302904cf37a5c3aaae6e23986a9e649c8b9ff8730316c3f4399a8e55c1ad693c0d390432e250423fe0f03737125c0d4573c3c55199080d4ac1282550d00dec554f15482e60823fcf97391d812f54b)))
(br 169
(k 7 11 0xe25713c726e38a0435b9984726e5ea408fee2570d6e62b8de1ddbad376f104b0f810b8fee21ad5b024b839802c236e23bb66e7fe07f414d600cb66b11006377f55286c3c02c20040a3fa722b84799b876867fe391b4f75)
(k 7 11 0xe24f0051d00a3a7fe6ee60780783ce440f754d170522b07edd94cdc088361e2e0440f34b211d4079b8a587818324ffcea3672023fa0fee866e388826ede202e96e20a4258acfdc0c823a6e7fe00dfc2e2ac3c7c2dd38030b93878031d37dd75db61))))
(br 110
(br 132
(k 7 11 0x1a034bd54661630341cca43414068a81a56066209e5636084444db58229e560612ccc2218ade69d30bc441787774ccac05c36deb61d090513146c64a8d656034fc25fc4ab98730443f96d6560616c3e32a1105e4a4be995818895bd6c3a120a7d0b)
(br 84
(k 7 13 0x4e81f51709f68473fb1857ec0b0244c0b30f78faad8052a98886154c5c4945c93d22b53502f14b50ae3fa0bc5ed0140b095b170620a30878840c1982823462096422c2239da22425581f5ed5916c14244f3c6285816060489886032d41642c27145c55964244fb4099f51c7e058530513095b2f)
(k 8 13 0x155bc3dc4016278e793ab8786218e7b8bb81e0607898770d898ac018d2128d8289ca81613095b0ee2b0883b9397e87bd81ac256cbc3b80c9c3c2c0156c7c40256c14bc0e806006df27ea225e4e012953f50f80a036f014065e4e5fa1e26ea04e26ad908b65e26879881ad6c24bc135d40971270f0b09c02b781b152fd5b0f898e2ac0a12b65e0158bb7875c4ea4e1e272223874d204d6cd2348250b0cc4d6c14ac1d44c16542f139a444254bc111d270f9d)))
(br 201
(br 82
(br 158
(k 6 9 0x224226005ed44823895f8487001479d5b751820113efb43ff712101faae11c3f6d56d2c11d044b0781b086907f4544032900d1cac470c26647032137)
(k 7 11 0x1329606c29a0d0e67fe911d4b2052aa98e61cd04aa96358e5d5220e68e824c8e46cdc34c40e257270fe129c1f604064e1e03c9cb602ea1f6042b51944052c11528a40f08e78ae27df7835b9ab86a643e417af78fa1ea26e16014030e23844dc08ad89d018715c7251934ae02963ea29c430e15844dcc107f6428e963fe1a5d4690afa26e562c9043703610f13))
(br 89
(k 6 10 0x3614d068b2398ec2e1a6207e83b1101b3f9d8180bd8aa3503f45c3573310ea0f33b05cd4412182e061fac3b60d8c469d3abddc35b4ebe04af07e9441ba301073db3d00456fed3370b)
(k 8 12 0xc03610680a2a80d84298280206f7b60721fb0a00c047caf2a8e453011b0d6f65306c3f4af81690b1a6610fd2980611014061e6531ac610fd07994c5c03dd4abaf0fd85e91869ea01b7b8533d81808f825051852253b504a0a616f703cc612ac543f4e48757851151287e82f872dd18a50337011b24405531ed44c3084143f4a5a3014dda44c732c8260684d3d4e6068969112898b82826391b31)))
(br 208
(br 89
(br 161
(k 7 10 0x1146b62d848b69f37874052c40988946b0a894bf4ad35805025609c043997f8347570ab8b89115f849e04243c4fb4e540fe1ed6e6dee1ada72a52808f88e60bae4e60a094221ed656378055ba516c7424dc04c08f5a66baf)
(k 7 14 0x398020f044021387ba873888076f84e714e5636dbc853ec5ea01a637306325e72b003be4d214fb17af6873a7574b18c6b0d6d9b84a56a6d7bd8ad35868d4ad3589a0a2e1d5341a7203757b94c8fc8b537104d60f81351321e4b1b8febee1d0d7331))
(k 8 12 0x15cc268b80287e869c9881b3900bce558145c1ffe8f242f3e70d9100f1b391462a09004768487f3e1837a52f9ce4a0a1fa26708ae2ba5abc57e13904c1a3eae4d62e51826b6440fe9ac5c06e61603d5cd2538056c73b6dbcc09f38e4bcc01538721eae4d7513ec1f349798d2c757e10e607e90a7d863e718fce265ea7383909d989a637f74fb39ca3132f55b0e4391ff8065eb721cb982563b7cf082746ae9609a721fa6351d7803218682505db00c250513377b))
(k 6 10 0x2ca1b0801030863a6939c1a360798b828987d29f0836179107d17e135b985837613981be7398ffc3ff0dd5e8c018f9a43673c53f90dc7fe30bab145dec32715ec7d0b913c5051731)))))))
(br 176
(br 146
(br 159
(br 108
(k 6 10 0x1a4150e44435b980dbba329433a407e5347c541169073d03c276b590b2a5bd4915a174f7428a5bba312c1e13dfa694e997bd03)
(br 132
(k 8 11 0x398ece51fef7243f8ed18069ecd32b3f7f044f50c08d187e4fe0958c91d09024148fc8d4af4d2427dcc440e88d1839948fcd687486a38157f04412d20f88e9e8564bc1c903b4606959da08f60ed184124d692c0e8788783f9490e8a4c942b7b88b98220f0768ce7c9034ecac0c06bb25e08cfe089725e0a08510fc543c28a393e52349fa583f91ca387e2a564f93ea25192e9fb5e9113d12f6a4b8bf44baf6d4be545b2f7a44434476f43c1d4b0307)
(k 7 11 0x74e019a43cbf45b3480420924064e1f2225c5ea496474244901803bd070fe10030f009aae403078835ae609a1a354906a93921200c26a4848ed181e912444f809f98013b07eae6ef945c8927f39e50023bc37a1347b6480c04768c6789c270997b5074b)))
(k 6 10 0x9672e5bd01d3dc4612c768c2d4648a8d8a791398896a820e3216a221b20b9919920bd761da3112bcbda3393240903ccf6220252cbd114137578bdb50f074913))
(br 194
(br 167
(k 7 11 0xbd56a037730a17ae49b99269dc8fe213ca3966c91008a58eadf281b4937c9610bb5a939a46b02cdab83ab62f56b920beb7a9f62f55ac289f6b505ea0b36ae965d9bc402b78390f1d2f500b936a6ee67287f3bdc98b)
(k 7 13 0x39882649e8ba01fb76de522ec9ee1e258af94740d84dc0539829adaa9642414924b2120591458f604984614b459c808b60796e440f0d49e2c3086f8523844ad6c0799a80fb985574b03012722081407722080c2f56b5ab987b0ded2727a0541e114102e7e0a3f202924d439c283ab624d28926a07922086a921a8922b9fcb981d6827baf62d2461433b3779))
(br 114
(br 76
(k 6 8 0x1d09c2807096e6277a320180467cc0ef6bde4791e6f40c38201de4fcfed2c76d457bd9ce1333122bd0b09827bb0a5abf6c640301ce7331461283c29fa581103af793f3)
(k 8 12 0x45d1c69f98468cbb8ceec70dd8ff804c664401bcf0dd8781601ed44c4310c090bbbe1458e93815e927c4ebf5e27cfcc00406c213838c80ef3765e88bcf5d8270b6d9e4fce3442de8f27e66d8060779bb6f08f1a1f80c47073fb1d570138504e2ef40444f047e3a07e77018fe0f1b4602c0479030f38214874fc1ef4fcc791e67c3b6a044ee36c74fc00d84dd07db291902cab05c7998aa070fc3f070379bbed4b))
(br 98
(br 210
(k 6 10 0x5ea4d78821cc5bbd85050bd05a349039b898015b0832a07e5042ed18285bb714ef40c3c412095741d09382259f850923f392563f87a4fbfc7983f3d8f1745e9fbd073779)
(k 7 11 0xb68b2f4490077af2b75e4b86149458220280c9276f212516161eb3e07f747ca5b8880422c2f443c742dc2a0a5fa22cf3a23a08b2b0506c04bf67c5fd0fd91679d15dbd370f35e1e80c4103869335b82805a349131ce569f016dc730072a7d04d6a4807151cc0f3e03818c858493b568ba9f071768c004565fb3e68ae856072fbd7937bb))
(k 8 12 0x7f085e0f0bcdb0fe127007097901c4d6c0056f6c2c96c3fb678525123ad8b3da0e12159041f91ce5543fb6789c292891d6c1f29f68380bc82c84812b7921c81ee70a144641c4d2c0440c72410533935d1a48062080c641c4c2907e56fe3d0d43f7f4901b46239a21e1e20895818095f30061e470f11a6e60911410e9474103fb679f8a8cf4b473d12c29a5a39a24b0f03077937)))))
(br 180
(br 202
(br 82
(br 84
(k 6 9 0x768fa831030161ea4d072cc4cfdc09d9816135707e6213288274609849ffc680d54c070de500c7f584f6048571f50131ef)
(k 8 11 0x13013111904d380201dec03a6accae26233a0087b011100262039644c088047cb3532c8584ae8018feb0806b720bd8062b8694c03aaa6988077507aacc5b80f455c2c649186a07b301d5c4c3c0584cff2278d003c68a8485207c944fc07090517f9dd1b015d0cd7b098880a070d8325166c680ce855093c9ec05019895600818120a26430e0063fac203c8c14c45667f39def7b14c06e34ffeae1aef312cc0621fa2ffeaeef0b37))
(br 114
(k 7 11 0xd40724a98061a7b036074d07e49950846c0ea63346c3c8092c1e19224241c34c44b4391246c386895088030f011904938de26687a832cd5777af858961103c224e151345e6618153d40b93808c811892352c2ff27a89eaae378979afd18922349e1c49890913)
(k 8 12 0x7ffe51744b7ff2f525c18938792c111dae9ff89fd03cd3ef947b0344fb3b312f5ef031595302cec351d84e4b2ff13b30399fc988685fe351d9ffc1d879f7858a32ff1d89ab86497f8997a76058399fc8bfd22621a5e8c47626ae4db947617ab942f57500afe23c868a60f33b3ff314d324c264bd853af2bc3ccd64b17c04c7bc048041e2e24a3de41b7b01401124361392260086b090065202ba10404494b84a5892051f85c1496437a25f1fb2580a4109402aa03270f31236f)))
(br 186
(br 58
(br 167
(k 7 11 0x1ca4617fe445febd0bff26cc2ff2f41c0b97f98ab87e2bd06ff3f3e510e7623bd9d0fe4350ec6dbfc0b988ec73658397f8173bbd573ff10424929cc2ec90515e0f008583f92060a83c02038ec1520ce94a9737051b1f701b4112a4e061e01b58270be1c0c044b82624090943c4ae5cb93856139284312d200312d32f87057501f73f34d06e254fb03472de2244e6de22f5afb2f385)
(k 7 12 0x19db1344d0bcc9ad21b4285ce42c0ec1d340bcc5cd417391fd02e1203817350c8187841039a80807cb819bedb08171b918341e4066c0e6a03a6bd8b34887dcec0b00206a607dc1434fe43b02e033b0b05cb71b8187e5512ef221032445cfe435ac3a8bcd4c1bcb869c80f3571d8ea2f35319034073b00e750d0ec3b0d6fd1b01c3b017f10ec010d5512c464d9d842790d034d31))
(br 94
(br 66
(k 7 11 0xb2683fa0b33e2068ed3ec7dc09258124eae162e0c49c2698828182f3ef0fb8390b570f21a3b4d070824a80e3e064e2c9040e1213ec7dcea0ef2c2e1b06c2e62ae0a260584d6e15c7616130bcc3ee57311537)
(k 7 13 0x22ba0442abf3a01a06069645c4d0e5359f127ded83b08b30347dc5ff57390b00e9a0fb8688c0d26cd55dec01ba81d8ad7a74ea1d9b97a846ef0760e9a0fb9ba7d9ca1b8fb84d27759f102c460581c2e760dcfe4355cc4230bfd92bdb332d4617f98ab820814167ff275703157279f1750820564e580a2e2243c0a111b01e9f620815933e24e0d86e1110818621b05151f713cf))
(k 7 12 0x1f883244c9c6489c3ba918059b811371389016ea0ec0422270e3ee07f2621a1d858089387a243b87135702b93879749606d283ee572f0b2543e02924941047dc0385ced5c3e24962bae85787fe880a8043febfa4bb4a0008145cffced5c8925805253fc38fb86f1852f32f13bd)))
(br 194
(br 167
(br 213
(k 7 11 0x882a0a03eed2275117808971fb138482f1b2f695fcc0d8ea94079a3c4ffdca10e220107df98fb9781d05b79d0052f8700a7fe2f53951e27e66a00497052f34d2ba8722781812114914b125f4b8d10242b123ee4b824d10f2f51d0537)
(k 7 11 0x3d3a029b805350b89e01028dbab781e63ff1cc9e0547a8279beecfc8fb87fe1ba7d8374f9f947aba8fe2028fccd794744f018920d9cbf889e0fc53c145c0303d0417fd5ee43f92ffc882b9988f60de186f9b90b81e66a0a0ffcd41abacf8ba690fcc479b7f9ff956031f7011b4f3b))
(k 7 12 0x370b82e0351f71d0537db0ea82075d5544d06dfcc2775030e44d8bcc7f41ffbaed9a8b80b89ee3a9a8eed81924dd840feb341b1bc1f9e4a6c74d5d40406170d4c90d1920301089369726c74147f4ddec0feb34e40552a9f4c421fc40d754d0363a335bc4da7a8eab80dc397a7cde688aa4e2a86e1c75d4e40407435ac0f074044b06cbc15340c391731))
(br 218
(br 98
(br 167
(k 6 10 0x4975002af2bda5d67c3482cbf2889d100dbc3c1fb74a742081401028d92a5ce94f9777cbf49d06f88cf8fb9be883f86c7dc00afe802051fb85372fbd)
(k 7 13 0x1d341047f030d796106a7612e723577018513915cd4041d8fe5ea277af9b8fe80be5d41ced3437af404975e9b86bd8a60d034a6320a20a031fd29827c5e0bdf2e1a6e4d3138409078044bae9bd3e6e078045d37a7cdcec6f4bab8012fd0faa743f60f86c029f4baf4dcbd4426b7811771fc1c7f011bcf8221f5970377f39bd0d03237ef2bcef376f4f837ef975f0b))
(k 7 11 0xaa128180b099580513258d11c6f0936c275e0c8bc124f120ee130503c0c7ec4e0647ec4f1a1899a190b09cfaf8db09f681512979b7da0313f37553271b24e02ba4544e346dd69b6dea012b80a04e621b06a132f9172fd010470995894bf5d2272f756f87))
(k 7 12 0x1881c8dd7c94377f0b01a0237610f5000869c8ef0d289b85de81b81dec751b98a7a818babc8317527cddec343747820838046eeaf607989da684295e762fdbd5701d1f79d1b83a3101ec302805ecedd5344c18868190d2f8583a9a0ed5c1da3075344c03927bd0b5701a6201e4eae161ea1a8ae33b601c17c389c45fc1b029296657a3133f3a7)))))
(br 182
(br 167
(br 82
(br 84
(k 6 9 0x840fca0f3048e0ff8b67f69e088c97a8014f025240880864114907811465fe48a8c72924889eb46320e4330880d18c14f52e822020e9ee2042bf8dca7db945ea726123)
(br 192
(k 4 6 0xa073480a07874fbb)
(k 8 13 0x107dc8bb02a4d187621dc5760e3089eabb53a34f0e71c93c440303808161c00844840fd0c8380e72610617f7184ffcec5291d6c0d845bdcd90180c380d87e904fcd76d20e9e088a6324097f81a5d97fa7d1cef289e5b0030e69bb0111924f38e40d904053e0401c3c0f0649e233a1e60040aba0041c373b0e0884701064474f119d5b71006d3ee3d4fee0ddd9da78e48dd41279c9e0083c089ea008168c0503f46400c3a783b883ff4f2391)))
(br 194
(k 6 12 0x1360d75108379ddba8b83cd720a258ef0c0fcdfdc5dba97f9767fe769e2146e9f62f51fc536853ff2e794ea720fee369e7f161)
(br 145
(k 7 12 0x3cba4b03c5d4b7107e322e51b8764f07e87fe87258df2eecbc057080a4221c140c090cc120a2ec36fc513b8a078b623ca0283c5eac55dba80a028b84f9f1137a5042113901fc22113f227b1107812ecb6850225f230dbd3e5e66183ce53ab847feec61f2856110f7127a7)
(k 8 13 0x9e06c3084a752d1828750a3279f9f2979946752797ad2a04c31967f26f903c507017711d6ee9c078130f149c011474a1a46c2f8a0ac330c10e281b2fa3051928c01808f80a39008b84240b7b8de019787c4041f1a31b295a53c0bea1fa0f339755d806c3f4e5d5774e8100ac36f5de2c299827d9865ea9609f7969776022ba394b7112c5b3f304496029bcb9782e4ac122e0ac36fc502f0537a5b7))))
(br 169
(br 194
(k 7 11 0x5c07d6c089ead7109e76016e4c55b3a0de1d010fd0e55ab9109f604350d4c5c7942789e3930f287e85c2e794e49e728bd49ef5b0218ab5c52c610d40772ad370060ac50025f53139003310f06a6202c24f75)
(br 146
(br 159
(k 8 14 0x3150063ff4e3480e3a0209c1c3c00c768c11d44069ea1a8fc06760e13d38592e43f1253b070f10e0643ca00c554e03ce6c0e311d80ba801dc988ed5a006423a2f91da0e0ec1c04427e7ca084fcf140ec0c853dc00c04768d2c3f13d5a0601e0e0601f04a3039e946047041c0d3d544111e8d27e078040711033b069b8154309615e53f07cd2222163413dd46b547d20a4541aa8e284f551ad3103af)
(k 6 9 0xaf1bd68258e9cab4cc0782f937c9dd1839ca723f88471d8381d6a4857e9cc9647613efe08a4802144052c7704a60943c1b1a86aa203010fe22c1493b074f))
(br 202
(k 7 11 0x2b4361706e4bad4906af26202ef249270dca34bb7cf022f272a4d390e11c0422b6027a383806761c27ec8028eb7ca13c04013503c1c01538840d8084f00a383cec38223648e023c93c46756dd427ab484059790f303316116e8c1d879a65463ff03f40323a7af288e0fd51a49324f54f074b1d)
(k 7 11 0x4f3b071d9d00e220753c041eea0fe310379af076028927e03796f13c01988ede67cdc1d83b842d888de020f75006f35e3c8fc49f7f506db249019d8e100de430819db789201bccfa895a0bb08891845456de30cfbc869b9799c247049756f07fe7c9c4703fe9ef3e238e97ad380e0fc23326e01c6e920bbc87975273b40d750fa1a6f0a5783f46e073f36f031037997c5))))
(br 163
(br 177
(k 7 11 0x7f53a979b161439604421a314e33206dfd51d4d240e28eaa1fa017647e40aca7a855472c9a80a3f124d435e400bc802420798b87d0f05c14b96683f4067403ccffc0798e97a87f11d4f78106a5eae2174b0811d0fd13d46ae3ca02804078043f57d4210d7523)
(k 7 12 0xfea926a205e40329f940a920e01e92f20ea462e0a0014755270ed241d9abc83e2808e7f2060ef2230fe235090ee4703211641d26b42c8180255314b70e8d83a190fd0848c0780505e40c340d046561e4ac021a0618af22799187ac8b8068d9b81e0846c23b7ebc8681e1fa0692068078187ea482e550963a350dfac1490d03790761))
(br 171
(k 7 11 0x15f4a01d1c774e2792e258ea9c1e064605cd4b20d49e46590300c030fd05d640779419d2a78186d188600aa94a0f303cdfd46a29d4afe9e1be5fc340f18adfa1a4f49033b02380ce83c35004fc01034b1d00d0175092066e00c344101a3803379f2f307e0a5fc92066f774a259c52ea50b3ca0f00978afe53943c3b016fc50341f9ea393e1321f2474b1d03a70779)
(br 161
(k 7 11 0x70bcb9d5a12105e41c4f09dfd5a61d01d03c20040e03973364da8b7e9f80e83f0abd55e664170641c518c88212f21a04b1f070557817c538a0425643705ce2120eadd3dc51888b3a61f4ea4b711f604753c0d01e6df8b0a10604e5712885f5698880387cb7c9f8658480828afa8483aacc8e281591b2418f30d7939)
(k 7 11 0xa7002d200824743b02b7648ae5bd53d47cfc1c3f0784a0709096c109594901a121d83871090241d3d486822c8046e2c81a4298b7653b141fece8deedbe4ecfc1c14bb14ad20e424740423a9812b22e29d3d4475321576a50ea9cec1c4729d241d87ea8c074396f9407911d7155))))))
(br 186
(br 58
(k 8 11 0x4a48aa03191b805730d80e210300a3612c840d240ac3c1201330660a0284a48b8980f02898130910f2869219d01713050aaf2099c45c24052a90a58666f1e07e92795d0f33a01d452c795d0108c1297e8ac0e4e3841da43c1ff2d82a0101c03c2d211d5d2c8408404a41cd7c14ccddec5503c0c41558e7de0840c4bab350bcdcabb0fd190841e062066a02f201f03750f154f612c0c5c0407855049707c33170f03372361)
(k 7 13 0x379350c86e176352c4c3798c82e83d792de5844b1bc782ed7b7987924a582a9ede466494b1ec133da4d7af8e6184f6962c80ebde414c252c7b0fd4ebd2576cc770484b0047b03af7ff0825501bc9ff8793b8803af1845503a9a587b3723026ea0075effe324e104061e2a80c070902a58b203af7997))
(k 6 10 0x920509692a60d81c010286c5dc4015242ff2355c5c9c495e849271db5a7124493f9384f0105601dd15c1c3c21870a60e966780ef24f37717b))))))))
(br 178
(br 180
(br 116
(br 111
(k 7 14 0x255133e0f09d7c3fc02c2677050c33f57700b3f5853f9822e0c9c4c4fe7d2c1449c143c5589f9d1b335fcf00a4a01f3551050f1461d120d8690646c5674288287af86d9442cfc3b8540b29350c4fc158696de0c4fe0c6247f18cc82a760d0b3f55815259f8bed90f050914c87de74cc1ec977e1c1ec1a22471fd11c54ab33891b2f)
(br 132
(k 7 11 0x825f2a090360d859788806f3c1b6f150262fd05270909c1b2f9513202e6457a5123747b06c2c57a4413f813151b89eb00a260d859788cb805e2a227a7f0b04cbf8c50b9f122789384a85bf9b2625e820250bdd27050f)
(br 167
(k 6 9 0x72b23fa0878886cb7cbd04240d88836138608b4c4a9502e0ded0912c120f01e121acabb5a49c0c57de546f1792db82518bb86212047acded202f259d971b1505)
(k 7 11 0x7b17e72350505f3d8c4147f405bf012fe028d89eb2202bd802b7ccb985b884b0917c62bf0d76c5f4aaa4310d41ae2963fa0a048d24a98a08310d1cc6a3fa0a1eee3e825179f84aee0a0be3e05e98721902cd49414444b5b84e4b97225525987dcaeeb37a5f683389014b24a164c47d2c85f6978480685bf822b20f81385f68480b3525050f17))))
(br 126
(br 167
(br 109
(k 6 8 0x22427849504979862a44abc12cfa24253ae2475a4440477e243a09e66be060204a15335f0565c0ea892a2457cc557c39054d4e74f256905)
(k 8 11 0x1966a024e4b5642f9b4802092d13e1d691141009cb5919e18d6245323a3d8f808160364404c4278b587b1f1ed3c045c971844401358176b13d84467f40347d324f111903a1fe8f88807272c0c13f7c44112ff4b812970261c115f51d04aee0910f3f60e92d64472c093b8ee9703311dc2203cdba5fe21f7644cc59091a609dd251701386df1053cc4a8122b060edb888221d0d5bd4434c13ba2e488de1d1f735256905))
(br 181
(br 218
(k 7 14 0x599f2f90e1f4b2233e97043ef89c467d2e4a0dc59839f06cb212967a65cac6b0dcac1b110b3da1312358d62c9fa9584e22bfd6094142788f8c38110c8d8dbed09892fd384a1b89cac2c848a2591b95cb847af0b23e472b16424031dc2c062434958175ebede0497c2797003010d0cc2e1c0503e560659832f)
(k 8 12 0x3ff2ff034773e37a1b66a7e217cbadf8e1753846a4bb89f88e23f15e9ff918161b8d816850dde89d1787c58b0e12c5fef70a02f74377a7fe0177a91dd1a926365f3de164bd3b0b0c48c235e8871d7542ed8030f301603856b1230a6b7e9fe2fc77894fd406dc84ed811008185b580b06f4b5104edf789f6bd233902c3f24886a292261919ec11b0ed9228a1283fa25011674c837684859a8ef0b0b42ff35dbe11f7))
(br 132
(k 6 10 0x75144b97998868315f31796a088a3125c625a055bc149991c776c0c145a74c4b9887412cf8568ab7c4875a50418bb8752e06074041212ab45401031b0b)
(br 202
(k 7 12 0xbe911b2f34502f9919917998868b4413bc620a224733d8f9d86246990321d3e00d2dbc1b5f046720d1690ef63a020621f05a70075a208a8443105eb831fd00c4b097a614bd59803323a1ce64c437c497c3a971b0b0550640e1c97da06c04ee4b6f0162d850111ac182967a4621b9f32c621b97bf)
(br 195
(k 6 10 0x411cc0c396118806f63fa0c4bcc48a28fb868391f71ec72ea1ed3fe16fc2ad3fe15de144360a2396554065fe3abbe6cc20e49e25acaa872350503aa2190325db)
(br 216
(k 8 11 0x559ae240342d7f3ed236fb40b188f8c383e02dac229e22f12a114f111c0b112f11e4c741893cb92e1ec3cc743ecb0160d6b3187030470d2f0467219930b4aa4d858727b104351c2d26c2c0d9ca3c9abe24224345abf6f02c5a0d1d6901a1d8c40f3190b550323a1682c1a5e070e020d9d21f1893849df87f86b08aa907ada4314c8629e02a621f2f05033da0ab2c621f2f038783)
(br 223
(k 7 12 0x19a358f66a22068256935050c4111d07dd320e86a4a5f0ff694105f69411b016048225e5ab20fe83416c902c440d05b990a04b485e3e6a0a398b40b4bd2e14d93117c5f32798467da504b702c3fa5e052020be605928fd9a8acf8bd046e0c0be14b401244c40e889de142c7be11ecd407e6142cef0d4503)
(k 7 12 0x5f834f60c858a3990f61e7de27a9ec740d08395190b3d8d80d453d8f9fc8bf3d8fba672c05cc8190b1698a1b22620cc54220680833150883e02bfa0042d3c40885d68bc0fb8a823db121d17f9e77b78df2f2f49ff9f060d47dc1d4ffed4b85))))))))
(br 186
(br 66
(br 167
(br 224
(k 6 8 0x32c55e482c0f31b0900641cb0d41bcb390f05c1b1fd0d4e495128120fed012110daff8ae5829720be48366a749fc371206c34760d9acc8061b0f0f606ab32476350b1f01)
(k 7 10 0x6ff0fe72c0d9fd3d960f9dde89e1f91a9f88763d8e72dd41a9c81a3907fe029f7a0369e1fc9a9ff8058fb7c8058f809fca7fc8808b7eb24040532422026a1fc36ae1886cfe029ef732648ffc85e707fe721f893e30a3ff014f1ce4f1c9cede30a10e029e7ff7a1a9d40b02216174ff8505c6a7fe1e630c0a7fa028fe8169301e2e02c0d563e4e8701912f3))
(br 161
(k 8 12 0x7d132720a07c9c0a82c3ba8ae1fd3c83e0fdcb5837c8c8fe828187d419646b0d090d46b3b0fa765e61f4ed5c3c1ddc8646a551c828b803cc0dac0a7fa4c8acef42889c9b84d83f221a1be7bc378503cdd4873ff3b2f30d435830d4fe2ff48a6c9b1aaff8680781b580186dbf4342e8a353b1f713c20c3ccfc43ee6a04f737a09ef5d4451a8fb9d81e66f9ef5726c74b7ec289b031f244c4418a8d855797f9901)
(k 7 13 0x16b003009d8cb7fef1ec3bbd0446e01cb75571bc4032f522021d8b9ff9798391640b970677b2c760bb2cbfc17913f808fba2820d14720a48808fb897cb77ab82a9fcb58017f48a28e4bcc48808e66f32621a008e477b5857ef39312d1ec0a078445c1882818410f3e81f3504a36398d47d14393105831ec2d1aa0a3c1cf781720c6decd47dc453b011fd)))
(br 92
(k 5 8 0x280ade07ea03af02f581907f571f151016f5f049ba8240434179ba893055713a5)
(br 79
(k 8 12 0xaa054bcf37820c4805172a93f580a45c148255276f104310f938410de5882051fd2a97ee78780f93878052fd4b003295780a3f69ed054235201826019645f7c2a97d6014063e0280a0655310fcaa037f12c1e16e76161305176f970275e0797e81e2a806bfa406f395e2e578985a0b37a9a50699d07f4d2960aaf0340b16b880a260d9646905170f0823f62702ade2734ce889a513809d1a6695a47c41982a7ede03c7e2b9e9607f1f1a503af015f)
(br 235
(br 86
(k 6 8 0x19a36590f03b089fab347f510b0101fb24b3649c144042c51136919a3485c1819334d42c0469066251fb1b131505)
(k 8 11 0x1640a979e6f025088596624029549c1b1fc4f58009f9be365989014021f27cf094524b014aa4ede1e2bc2a74c2cdca415f49da9623d4ef906130260a7b1067e0daa5d222166e2a2895e2fd1574a240f0f938aa054bcf0554b09578b2550f0fc151b371b6ee068b8166e05c364a260adf2e02b5e0f1442a0a04a162a5101e90ee11008581e09888046e240dcfcd3110b03c1f68888d82e8355a9a5))
(k 8 12 0xe95ac331286e1bb7cba94155e013372beb08393e90526f5244e8d28d33f87b7f03af5f110fe1b9e8fe07d66f208626dbf9f82705052eb0573c9c0c7c05c7c66349282904059287c117f035f0f1bc00dac0b113713ca96788d780b9a42b310b09c4cdc0b85b6c1a134b059706f32830146b029b86865d483efa2220513a500a8fd9a674198184ad2198aa582811170444c19a58547f1103af5f5f3)))))
(br 86
(br 256
(br 167
(k 6 11 0x221fc443ccd46181405064453cbe4d796003a6478889a80205cb8506b8f13507980a6bcb711bfcd6265af2c0b8086a17050f31ac7de8c0fb8681641165ac1d0535911ac658fb829227f0123)
(br 202
(k 6 9 0x7357778c40291e20211357b1fd08f139aba29323c85d5cc434013c8c4b4398685692b982e1e66a215e4010f3ef1ccd306c45dc061a936f23f8d437220f301990b)
(k 7 12 0x3d9a8311f70d0d4b4a32e46a41ef26cd30e9acc858045ecd4463fa036fe621a428bfd365a1aa147fa3192f20f3ef0b5702c7b0042e64ef451ecd40b6b0351f78508a3ee03202fe850bef01e546bc1e4d80bf85ccb7e8ef4298899731fd1acb4005fe8c00bf867bc01228e6330a16ae0651816c9017723efde2280798fb859ac880e4c53ec7dcdb4ff03f2621fd0141e010b578517)))
(br 236
(k 7 11 0x12299388fe835708b95e01712d1567baf01ba3cf0e808660cc546c1d272582b4af5b48289830ab45c723fa488417918b89687a4f3019043505072b21a82afa8826e8d4153c44c3c1718817611681f0520bd8fef7800cb4ec7dc5e60fe4ecdfe1c89e265e6384269e7e2460392365a789cc9ce17efdb)
(br 200
(k 6 10 0x1606172f02f9e2f4b0500d05a28e46a5ea0822b9e1f94482de96136910d15c2c7c0b4f2f0115602031e45c2d05957ce0621a0b6f030d45c0b7151af)
(br 158
(k 5 7 0x17fc73e11bfc7603fd4482463ee3f103780f6a5882029457d4174f10f85)
(k 8 13 0xb09979f085a0b0690535139103fa7fee23d87d7b350fc8b4e11060a7d009a8582f010bc144e141d86a0b4fc7847fee216872e7658986a384ede4018f8c43925730b85570733f5208fd8411fba500d8bb4f68050d80cfd4030da08fd89fac175686a6e8ba78882035fd6f05c05d901613151b0e679e142818261701939797985a450ec359107e46b0a16028b2053f528904592082e0a9e20177db20581839151b0142203272f131f70f)))))
(br 66
(br 132
(k 7 11 0x88cb57990360f9fca7d8bcc895eaba287f24893ec913f32f31cc0a398d80206ae621a0d61a0620c7504625a1c81a03e3602f6060441a2d011ce231b06c44e5042647444bd11b2e940bb2c44372e0f4452ad9128782898ae0acf2063f028037902889fe82505104372a0c904398f81b4c850d9e88a7a81b0f3bc44e40363e3b06138781915a5010b)
(br 60
(br 230
(k 7 10 0x9026942c8980c3c1581b1325a505a7b0137c161c870066c0111c3c12fe04813a287251d8f9002aa034f602060983414551f80c599501412011f51d002821880216aa008ac0e94ff41f27889f0e026fe2a04c55ff5d34a00a262a2284a26df265827be22cd88a137f0d1d110b23e81612362e02c3c0c11104244c0d168822613c643b2f6e7840d9b0b0189)
(br 238
(k 7 10 0x3b06b840b03514720fc8361b72738982d09e58f60b3b2fc5a0d8584ee7847dcbf0ec2c279edfc4c19058340d13912f30b3120880474058080b068081a0e54058cb8489391b0725a385ec7f4160c8e43697bc3d8fe9067b0d0d61e088030ff41454c4370602322329b010b24406dbe4053c0dcb1399)
(k 7 12 0x2e1b13114005fc36e437ee589de8475ee0fca6c1be4642c310d86c885a39014061b13233f31ccf6119c8a51103a36a5090460ddd5297e0d118d878b86b22878180a9cf4a7e0c1c8fe8e17b0363fa737e3848cb4189c8686f9ef4d877c21602079876362f306f91be71040a068147237963ee0182e0a1b23134fb)))
(br 92
(k 7 11 0x20d54137081a0b1903112aa1206809bd8251d393d1b035549b05a1fd3fcef8426f607f3de8a1335864340c4da7faf417ccc8367626c0e0c3f97c93ec37bc2c04191c819011de8a0c4be4640c34189c9147f4068eef42f4be467bc2c3644a2e1bbd1305)
(k 7 10 0xf801470897e0b0984c4818a7fca8120021bba2204d7cc033f86cade80289804242327f8dee09ef817367f57111f51d01cb2f740b1f5130900c272b2e3745ca23d00504175903f06068b86e9e8e9fc41029fa898888a6e91cc4010b550268e21474441684c1fd0085ee8f88a1307c737f0b95030f))))
(br 170
(k 8 14 0x249d111d4b81d950514f1d016903712b704a02839f0253f0500c3d8e49406136f904c344425090337a07dcbe44f57b908cc43f08a541f27ab822361a023b2606c443f0dcf83e0ca784f1581b5cbd78104a7ad9f1204a2e0a0484a02aa148172a82033ba3e70864949102e140d7f0372e540c9c06c7c2995031453ea0200c0a09570d928410d8987a02d22a802820087c0d9503271d0f)
(br 79
(k 7 11 0x160b9798570fbf0968e17b05f6c02237cef6261ac220180cd81f052f404642c0043cf84b4ec165e4b4051ae0c03358060a7616208161237db02d864b9a4144c7e44897983ffbd1f72bc9312e275f7aae1a0fe93c2e10402f24bed969ec62279ac412c89e362252a5cd20a5286e931d011323)
(br 53
(k 6 10 0x390cb9c2b93fdadc29b04ff0f30be6e7847dcb404ac80ea5d5c2e0c4bde898371d0dc0b090f342ed8fc8912f303ffcbbd1f732c017f003733697570d0096b311534a02844123a971323)
(k 7 11 0x156543c0d87d492b3e06fbe221f14a81107ef8556e37120983cc55950dcb82d1cc2cec2ae255c342b32c4425159962a36261880a558e40a3626474a1cc9e7a03ccdc021bbd9f964025cd44220586e1a7e0a41809288680aa81a0b0980d0109c9805131682c570d371b1d22400c192ad33e06c54014a86f7d520f8ab2a4e1e0ae3dd2a1b97bf7)))))))))
(br 176
(br 132
(br 159
(br 129
(k 6 9 0x7e50c190472c2c110d39d46046672c0f85e90fc2214998b92e0f03f9315a51f10a919f12e524292f584b0a948940d22a88a23f194864a56de0565fb3e14894255b93a569)
(br 121
(k 7 10 0x27e943b3995a160fe45409b92d024372c1bca403270f2565c004221b3f4afe37a94288098f15ed972542d06958445cb28b4e14311444567da43f23812be60a4123f4b07dc80fe700422321f8486812010fd2c0f10f10c44f4569f82d095f302437f85676868e1e2048868e5111151d)
(br 125
(br 81
(k 6 9 0x34b9cb0bfeb96b1711d4a97089fc9464bba87306e5cc81f0bd20de4e2f0f4b8e70a56ae60edcf7677a64bd4367e95fca53853291830349723dc44fe79c0b9cc3b0d7f851d)
(k 7 11 0x244a539c76d5142d8887f32a35ecb992e1d0892c0346007643f122991f142a3a581da51356c457dc6c8943c3f4b294047f518996f7730b67f239ccd788bd80ed2808960eca8961d013f09e65345147d35e22162d8b9170b75e153f90b6d61a7ea5189597750f673cb9942f48730f52bf92601088331f14b0d12f10f10f1d29))
(k 7 10 0x39864f4044563f2527f1cc915183e85b50d0852ff731cc151f93f90d21d4b0543c3f41f3586949ea18b97b05842b581535c2a18685a0c88858111d076141d697b3d0e76b056d6861a5685c5f517fb98761a1669b9ca30d7b7f3f))))
(br 173
(k 7 11 0x1840123bc2ea1ac3e140487dab9830958185661411338409b9025cc3843cce642c89e817913981b59f42c2917256056523b47a60768cf42361430e6ee0e8b92ffb9c2948a50ea7980e95e98733f1cdddad7fc0df76562a1e7a17322739f18429d36095a081e614b9b2c11b2dd40f85e90c2294ac53722a36148ac85b9037722a20caf4c5cc888cd34ab9b58b991611d0365)
(br 187
(k 7 11 0x5c24144c16ae72a14dcc4448cd834040c14cf81b4a21695bc0ad28f81fc81ca82fb52de452c4aa60a8a358d60630a08031ea282a18363f0180949c3a1f031173065bfadd996ae65888b9779fd6ecb9570103ad02a221a4364a119f01f1152a28182873b9068227a1ccfc1f090500893874952a1f73036b0b)
(br 194
(k 8 11 0x7b032082952e366915350b828a5a307b46d6ad0143d6b7301e87c8d985f50f7501e520798abfb8821d94ddb0a1835dc80dbdba85772767e0762ade81c1052828a958982b0f007a96ecacec25da6bf40795dde48a8a911158e9e812b793a9415f4cb89625dbcac749587db80a43c3c6e40eeeee47f0df3877965632dd576c22a172dee29731d40fbb6126c3f93b26c77768f52b1d0365)
(br 208
(br 89
(k 7 11 0x110ec145cad13fa6e68607ae6d6f61d814d6088d33b050947a1de981afed6e669873d39f034fe3fa9cd47a6d75a1613396569ae986a1eb9b58063d12f380501f487402822af035b27c1e0239ee504c51a6c15fd7304a5ea0fe72b6f902bd373433b65)
(k 7 10 0x9828e60947e4e60a8600f9c0950da5cdec1fbd8221604869652b056167b1acf635b2869fbf85687625730b9508a5e220e616d6075bdc7fa5283d3396ca5606012b4adca8b6026252fd5b692b6f0fc220f2f05b7))
(k 8 13 0x173981a0261069732445d14260a4ca8dec6b06c031f0564ad229054307773431ac3a494ac47b8943fd0d2b3f657f0ca2a0e616d613c4fc52770946d94ac15b28a68a2206049d20590c54441589998ee0994897e95b7b48b90b2184c6c941414a18ad399f8581f87c52d696328a85ab9a280fd1d6996e61665950298697a2888c228c2dac990e84a36ca56060940c0d450ec159af2c942c6581fceea910d38b32260fc9cc2ba343056f9b7))))))
(br 204
(br 159
(br 108
(k 6 8 0x1fc8611c7eb6295501955693f9a62e1601ad702b22b43214b98321b0a0d6be3e25b1703c27977f03)
(k 7 11 0x816b0bac81d830f4520fd05adaa84b8305a0c868ec0a082e20c180b41ad6d2b239b24692b418110bda3f87fa73308ae042b4ac193818783f87eb2807819fc96817032900ce12d41192821fc9344d2b16d140c346b1fc176b2b0b65e0fe4d6195b1d0901e4e00eed2c170c8356d142c040d0640449cbc97060f851b3ce3e115061fae7690440306c2822432281a32b95b1705))
(br 167
(k 7 12 0x1739e14410ee4e060905cd31be494d434e29941b35150b752ee0ac3b710c2e2589c3a0230cca120102827750f69230020641003920499e18078bb88a22093f5012b63622b4828c88201e560188a0b0936596b04f16b0f826e476048cb2f0c0965809411d105a4411b652d)
(br 162
(k 7 12 0xb21b481e62e05901c7a83f5979c0300d6c01816ee0dcce70bba7079392c5faf13fd6ca45e145902800eec9dd400eec9e0c3edc028b8d2020303a06088145c4100ddd170507c178f8743c0c9c4102b4c181f0507c043e806112f50de7024020fea365ea0a1fa0085f217a7f828bad87d1108255052d61103270f16c55019380817c182e0d018063e1e4e5383e5eb669057519)
(br 165
(k 7 11 0x2f4e7309fe76a34d0af035f51d87e2097b50377ce6a2bcec079392cb67ea1d0b21ed2d620cb6560305c3bac896061ed76e5d83c1a86a7f2b65ea1a60d64013485eb060d26a5ea435b0fd1ad0621ad8b83a012ec3e040102a1e861a4ac069a03c9dadd48c05572af3b30819a609e129caf0e86c0d3416424bc270f01e0601a1577023a696b2d)
(k 7 11 0x460b8280649c3d5e060744e1eb491abe05840303e0f57818b2af810bb59684b01518ac7f0f93d5cd5e358736b3ec185a02bfe00eb41ac28660319050b4af19010fd00ad62ff13486351fd41ad70a359686b009720d05bb191706ff734d0145fe39c2869c53996b581101b58036b028bea2ff117319750b)))))
(br 212
(br 159
(k 7 11 0xd372121faaa12c741e825c9966975051c2761dbd8192beb7bd9632d368c32d5e8c49b4baf08595e0e8ed96ea1d53460b2b25fe8c34040d1fdec07e4e6527a8610ebd6407e5cc1a120e9a43d060451875972602ae4a3852e4e6b509a7f285a3e903c4c22b07946023a1cc3dfd2c1fd6b4ca730965b6b0d8528c05835af2c0f52c2f481e4ab3cbe2b97002162ba57faf03)
(k 7 12 0x731cf842c7b4d8989639d78960a8600d9465b28241ae2897460a1a715be44edc204a56c03f6b4e616519cc5194aff95c3994f46521faca5189a58260d7021ac62ad9d9fa825a5e9036529af850c30087eed80d52c255f5ae139809405fd4075a01b987e8d6e100dcdd42c1a82b0c3482b0f849b611319))
(br 220
(br 108
(k 7 11 0x628537705c17294d81803294304eac0080f142c649b07e994e60987b690047cd714b4e707f0fde7c510c2e4ab15fc3e3def2218e72965058ca0d516b4018d5979c3f4e77b1dc0634c25032965058408794a1b9805d6f787b1cca40c7e401949ec6b59e77985)
(br 84
(br 208
(k 7 11 0x2c806d305171f9b905c1f9791185ea01e326a8a1fb5a0c83f43d898fce28262cbc8352f500f450fd293cb280063d4acbd572f7ce208116b4a57fc0f570310c018a8244a1e1fa05d894bd41e6a52ca00c3de79c01814aa27f94b7888a22949e53ec3bb51773)
(k 8 15 0x9a040cf38d5de038a064266a3cf3da88173194bd48c73f7adc053d918e630ab5cfde3b5c94823350139c05193c8265b6a4095d8a23172ae3df3f79cf6a7f200481b33b004e679b96288c21bc85a0b0f35b88fbce7b5bb1f1c24b8121f1edc511f583cf39da1fb8a236f08e05a420802163200d948c7b008398788ac3c0c7381797f0762184f248c03cee4b446003727d2d350fbde0487e8f217a7f95ee47c7843503ccb41301514645b79b517))
(k 7 10 0x12012f03e1e4fc230c241f0f930b77705026775f1109c2ab7092dc173a918296f07fc287d48eb0f30c760c9e79c3ac3c9c1bcac141f6f72029948e4c4a986223e80cf8950ac067c3e80af8f8807f88f4457bb7afeaf9da4f9ba8193cdc856090fd5713ec4fb1ec9e29feea0243f479b957eb270fe169)))
(br 236
(br 108
(k 8 12 0x26653b1a8320c9db2dd409b2c430f9a968430302e06ee21d58cda82e629686b0310ca55600eb42c64218f80b0117d4a06fe0ead6b63ad28bbcf780b8990cb41702c2f1e60ba2859174379a32ac730b1ccca5a229ac734309c519cd0fb6ec271957c69eddf1d74aed2539c36698bd4948e6558f8ad008557c5f76b3d6c6cd2661645c01d69cc2e163d8ef170b39d3eb2d600c2c640fc818525917437985)
(k 8 13 0xc50de10c97ac9c3cb5005fca32ff316ec0f3d64eae17c590292f585f6fbbed07712f593ba87f0812010033e1d250b24102da8e1091043c413d82c05d7acbd0266a015cf9ed43509d184102da8014102ddf080b09078320237845259f1169415d45409da9d70e4c5ecf81297edda83930b2290a4b267da1f6a7688a0982e283e17ac5e8e7095cfb43d8b0ade30fb5061867ee21eddaa8c379fb8fa7f65fbbd5b1d0ed1da3814b))
(k 7 11 0x15c9c03f25bc5e47c2046fee5f4605c8c25f3804bd44b57ef04c1783d14c302898c8265a00bcda82f09005232f1ff0165c03fc25a1faad4649c195bdd64e461eea026123fe057ac736f0f0132f11048029dc9477296f0fa9002132f51ceec7d1f67c1497ab78013f0297ad817098282e0cf9c4c240901ed4b85))))))
(br 192
(br 116
(br 68
(k 7 11 0x1665193c85900879861200413ba95772d0bc2f1ff0bd2cbe1643d36c25df3c16bb8a5bc3e1404c485e963e8780104969a80b191980f3b80824b7745c3e8890cb24b83c147c0125cbe2204c0599464f32e82120126e048442b0282590f7f27408f692b3e0ee0b2a015feb0ffaa25f0b2ffa2c8167cc94029043c4fa44805df2509eb0f69)
(br 208
(k 7 12 0x1589258691519f686921549827f0027e67bb9faa5cf80a8fdf582bda1df3c4119842eede963bd4af85f1104812f21046c540087fc7d891b332f07d1fb5f06603c5ff4573c7d0eeed17e8827f6127d156f4b0b240a08789f4cf1dfac6d87efaca46613122077c8129204776f15a90f)
(br 194
(k 7 10 0x3285c04b7b48fa3e3e80412361647c6f6927c5e366601312972f8033fd62a43c02096f290b41b9a84236f61d5bc00ab876eb7e2d40b2956052ac972a57c146c4c5402ca80a698f79)
(k 8 14 0x5057b47cfe96055cc15210962a132e05674ed3f85d2d52be18665058093eee558de0a26d20dd05fc44b7a7c108598605139704d7c6c596d9860913084fabe2087c5589b486c54b40fc8ef6c591d85873328feafc4f802dea21604412010bdb1902a0104b7965b600af969480b2c8f800ceaf8ab019f374138fed6907d019f04422ce80af8d998020fc82d5c9f2fca80a698f79b3))))
(br 132
(br 126
(k 7 10 0x5a7d770890b85225965a1b6522d6f694102c9520e14b414b5804560165e64e222e3d8f81812448162d9f29083190b194b454758aa240a978ffa5c0c6c1b0952e0982a25db69089db0b09848268e822765c7b33085816547031d)
(br 146
(k 8 10 0x1480dac1a6091d2d41790b92d41130467a3b8230329106118788ea0dc8d6139a652118e81b981dbc8b4fd41d8a8d8471eb590a419ae98e95b287309c44d3ad850072aa30072ae60449c24643e8799cc412be585c091b2d1a609412940f850b818e6090574a06289fbfbc8fa2b0fc242b104257cc049f54454093d020c1a7f81fa1f957af90beb7a00a4d5c9fe0fd2c199d03e064193bb99b91d0b)
(br 186
(k 5 7 0xa6626076b92b4f0111513848c8587d1712e7a5ca0b485e971b2d)
(br 66
(k 7 10 0x3791040367f39ee46565aca104cb1ebfa958983c9f803792bb904a1f03698f5ccfa16083d32b430153f018b5e5ec3b10a06f20d96b2873888e42d410f100e80b2d3c0c0a9c8d958994a0ac283fe3e20787a224e0b95793991d0b75)
(k 7 10 0x1d41182e6074ac1f72ca432d00a8ac9dbc3d4a1d95c742c209684fb306a4305231d1305a2301fdd6f270f1e5061311d285a0ec3d4f0b0149e2602544b6cc5c968222db3db05afee3db7982615bd81b3ddbb3231d75)))))
(br 204
(br 146
(k 8 14 0x2d0291d0db28191f10bb902d65551263a16120183a16420fa5a6503a567d0b0104c330b21082592d1263aca04f5079b79a66f49fe5e1fcab327916cb89917de977263a161210c4ff5d96df88226158e606ca00dba56044f4820fa540dcc3f8a8ffba127d0b0f270aa167900c0104a09682b10819f45c2c9680c9e849f42c7c0246409790b7f03f6505dc8e60062b5fbddb90f0b4593250594208a85848330b211d4b)
(br 126
(k 7 9 0x5f060742c330e89f683a5fb782c8b858660a8e89f68eda7178679f069605817331309ea160b72c02879b145c4dc4168e2170a015140513058b85f89e265e06051f832702c618961508828c956412d13009c94144c29138821b098a858270bc5eb8369)
(br 186
(k 6 10 0x190f22ea68a3c9688a418df3321fa03c127d831738858558172424c30d9a40780580939797987dc5ccc07e89bbb1f7092d13)
(k 8 11 0x473b3e0f003264184c033a04cf43c74970743c00cf8061ea729c1e3b064e016033a8305c0b0105a12262096441018757ce0d2c0cbce7a1e004058f878185c0165e6322d0913ed1040b0163e1e228081c19397801418f8845ef9d0133eca806747d1bc3b3a1ed2069959d051c42e13110087fc1fa9a43b3a1a8d31fda1e4e4283e22e114fb67d605917bc0fb67da27eb1beffb9e013b3bbed6f0f4b5f))))
(br 212
(k 8 13 0x1613195b613001570b09ddaf82607e85816024cc4c7c1780bfe281d6503a1fa163b4744c840063259aec8c759400c093d1d0aa12fe32160123aca0485bcc0855848983c95c98240fe88d940f886d3dec0f882f94f1b1d0b017528d76be0bc040584c64f2138a0988c3e13aca063a4200c1fd09a02063a1b65074560d832fe3e221154242e061c010987d83099b6c5010fa02130f5f04f89d3fe0c270eb15d42c05014640db79993a051d132169)
(br 220
(br 100
(k 7 10 0x158067e4c6f0f061888067e4c158653d92f59387ba805a12aeeb270fc518a0215facde960b426d10b4264e3ef6f587ded0025a13576f0f5f0de4e04f3fd70605296de0a4be139284a13154ffebed21)
(k 8 16 0x810de1b3f808151fb138fe3e34ebe4081ba5a3f602367f1f11827fa71542415aac7c049cbc0c89fe464e02607da1ec0c4e5e3e4219e6f0f5f08c842cdcb0c3e89c6f29dd0f8af86f2919908aa7d81045b3531480fd133314de420cb25e125b8a2e09e5c61b78267bed2100501d38fd8060280dbdcfa3ef689c83a9eb014427d0a4ee02de1980b03028ae7af906013c82103331863fa558093978863e85c08f837b3c3c678780af8090b817f4b))
(k 8 12 0x567d008e804898e8f8b6c1141561ba888067c008a8ec98164a7ae24750166525eb270f44a1e808e8794a0822b133787ba827134b9bc248b8a20c5641a588a2604d171414651684c8ac50f68bb60219674e67d0aa0fea08143fd143d7c0acf81341cf826be2f81706028997f820bacf827da4a03605151397eb00a263a016027605abfd70620814c3331689e28830fd2d44c09805040173aa97f86f0ea08732781d0b390fd5525db21))))))
(br 82
(br 126
(k 5 6 0x3612a5c2d0342c240d47412749d97094c2660f21a8a654703)
(br 146
(k 7 10 0x14a182786a080cc43f0529e6b2b008721d435e445ec0568e1a820fc042223959e811510ad1c0d943f2947e0453c1fd6dccc87c801088246401d290a5c87c9fbc93c3415825e4114f5106c0941830b)
(br 76
(k 8 12 0x232d005eb6f1db26c470b4fea431910d0239e17ccfc41475fb11c5f33f0fc8e227f600b2a33c3f404fc050143f42443471f1009ed7fd17cd4aed0ff0027e2081424229f57cc473c034bd40c1486828460682cbd6641840c0a46016a435bc4fde4c11c046c6b048cf0fd013f1b6be64311eb0a254869f81a8e5eea10c1f9d88ded4c432d0fcad0f928858252fdb3cfc2b5f311c22984fdcfc540302c248e620ac12721f89e1fa43613ddbb3)
(k 6 10 0x5c8a2172560707225a08f226223b281d81c8a28697207c342b83910b08f52288a22886888229fb87c9441a7e479306c1b1f0e4fc8e0fc3e4038323ca8a2473752a1b0d113fb75))))
(br 110
(k 7 12 0xacbf43f9f8de02cbc4567ee37528900b9e9607f3f0fc173d2f1c8925908fa1b00b14b7ca8296f27694ac0c1f816139e02c2694156c0ac078a58ac35fcfc7d1b01e29620c2e544511016d6650b41b6a1fc372e058fb7b816329e434627fa56060445c29a282c6c3331052f)
(br 66
(k 7 13 0x720186c0a110d4500cc44886b287e07c0c10818dc183e1b110b0e4396113eceabb0063702045d4421aca460b8826214a023e208396ca52808e4546cb41c8b4c2363d80a1a1763e21a368a1c80c0d0531330629641ca87e475b0eb334a0443cd4abfa09ff4aea3f1489188e17065474101a8ea503311f109a27d869580b3f2094a3f0513ecaee48a218579)
(br 98
(k 7 11 0x58a90b2919801328d80f32f115804c4b46500c2c93184308c53cae7c0542dfea4a401989988621bf86531411fc22af0082e5c869fc0d312b0379810865279006f20ad040a056bc560652620221a0a2d004cc1115948d85a1889af21a1680d290bc502c6620bc811410194c0c282a578051b150f217321f216a88a68f660b9949f6b3235b)
(k 8 12 0x16888062e1f0d8294488929194b4fd5dc19818f81ff031b6f1523fe23a5816a090a067ea1681583031b210f206082f28e7ea0a40c5494bb80103333111c5a08948010302998dad81b6520c2c0c5dc34019890aca8e1942b31418329198194c504159881a3845e6067c328d801d68142cca2080285d98d80cc41b2d06f1b65231502c23650ad12a963887ac0d968e40422a36c29e4ad6846cade52408af81108798067f957997))))))))
(br 202
(br 180
(br 186
(br 50
(br 79
(k 7 11 0xaa054b2f85502a5cb8b241007b31307b86a9b9602c6c7f41077da0a3fa12d7c4e022589d543c138bf42711155ac831f8a848aa2f8d964931f4aa2cc5c1cbf4fc1b410f0831fc9ef83f62a00cee621f27015d)
(br 235
(br 78
(k 7 13 0x7c961f85e2ee2b5e138aa412cef9261682c9c440b07dbeb2d61688f56485cca0c1a2a1200751493d0b41a0a9be1216aa01c161e9fa824a22a4987eedc55df1b0947ea095bac81a2d10612164a89a08781d835541b1f92679510707fb21f3b858a81306a080f73b0684c1f7c0c7655431412701)
(k 8 11 0x88aa088fc152c57ec8923e082a259951640a5525271043fa288080d05ccaa823efb6504df749fdfba58160500e760d264794d393f01613390fea083b0509c51df070a24f333138580c4878113702a0fdefc48b2550162a824e1e164aa5e22a8ad780502c2682720c4147f42f1554b970442a09892150f7cb0c90d0597a8f33202a17deae1920aa766720892a11051fd00505ec8fcaf1b15015f))
(k 7 10 0xbe2b5e156bc00f2ebd7cba221284e1fae80aa23e1c87f566575f0f12c22444dd5e3bc240b098c4152e5c0fc56bc26bbd2cef6b0908817aa68680ae80a8cd2c140fe889b8470f8cd2c2ce5888990315af5f5f3)))
(br 58
(br 92
(k 5 7 0x1a7546bc094b028bfa1faa5a7403144a4131a6898d51df5d01)
(br 79
(k 8 11 0x3b8360509211dc2a98848aa8e96055473f7a91043155270f0027e1496e7e76048fc52b70d2dc4cb7595d03bb300a7eaae2e0280a063e06a6d920343dcedfc5905c7e0a358140c99288256eaa632e0c27fe501fd857b309ff87a8a6004fe4b4004b4bfd92260025fe3f907029dd98f6cb0d45a1e63ff0fe49b1d82e5a1e6168340f33b319ff5703b0f7059487f4069884c1b13abd7f406643715e521501632373301ef5f)
(br 235
(k 8 11 0x90041b00a38151b0901402188b455dc862409424ee209551c852c578a2027e01cfc011b2c8f8010d1ad64242bc540b0125a88d62584ac80226eeba1b9f4d60505251af04c845402e991d12104a47e7689cbf42093908a87f9caef04c5364a593c1305b3af7970ee6b25814288580e989577358141982a585219a886c793f0189082960f00a38d33f0fc142d410055e211b155f)
(k 7 13 0x17cb32bcb8a9085f15af25c141444e063e5f0f2541fd7c0797af066be9721150ba9757132be6ed604c6499268315745214b17d2e4b050004fe41e67fe7512cfc63d5347286f78004bd5ca1aba1ea1a9640513b3bfd5f3))))
(br 78
(k 7 11 0xd6b243a14bd40b068e40b1c929ff94cd41964e50d02c0e5ba78a1cecffc3d43b068a60e54c94ffca2c8ec7f0d0ec7f0d3f72f5ef00e03530c60c5ba9ac99235006625fe262c81c170d81efe1677660ee1b1521578966b090363f58711076160d03c078057d3c4a431488624a2fbf8a81e0d41b369e21d872bfebebbe16402099ff270ff57)
(k 8 13 0x1deb305602ca82b9082848052cafa9a29e223122a87e098377c4a0a97d62cea44e04c0a8581ceecc3ff04c193bb309b511d8584c1aaf121fe1e0ffca0146482370dfacbd7bc850c50a5ea6584e4bca1da14ffc1d9ff95fca07ed52279fd1d8353ec3fc1d9ff876e502cfc53ecaf1b97af587a8731fd05fe1f80cfe4c592a617f89817050041ceecc13808030d8a89c8405c369e23f61e01d786e1be88660141f7c030d8a8fd8820327eb575f))))
(br 126
(br 82
(br 92
(k 6 10 0x125aae33704129e612629c684aa81494095582e190482898263f50541311190971aa2063b40c9447d64c3fd37a827463f528c6818160d374c554cd0263193090501)
(br 60
(k 7 10 0x12b584abfe9840d2c02147b44e154065900d4c9e54618fe8b4010b18434a4ccb34c8aa597914c1a8a289641a162c83cc2a92ca98259288164a3662618c59226126181af27b2289e226209540600c540d011b3147)
(k 7 10 0x8c68120d88f580b11e90a213a22086e7400a380212254cc8e12848534500c4a161840c4a2623d60d446745fd13cc0faf59a61f0ffb711104072e0221feb200ec8b22c85e984ae9386604c452e479d01201a39fbb78051314404472880d2703ad0471f5035f38d06206c304c4428816523ea6602c04b21309ed4b)))
(br 114
(br 86
(k 5 8 0x14c19858ee089986c4e8c3b8282a360982a620632098040a1882c61130302a3f6367eacd)
(k 8 11 0x449c0101402532600d1c04a4fdaaa13122351c9f17e6b1b0609222771304c8f1b461dd5425095dc140b094520a020f88ede07efe340c640a57ec442912bb9868e00c7c1311002161377ed026ee6180d1dbc14e0802018fc198603478d3f54b0ee01150ac01150240605259302aee01e90041500844fd4124e04c5c0ae08315501808c815c1009fab342aef91252272acaa491509ed87))
(br 162
(br 58
(k 7 11 0xc0d9677c52208a8480aa896745dc0d8a6068e06806050def82663a88abb812938284aaa04c146c262405402061b4706c28808362a066663bbaf8052082c315325638aa032142c2a808558977018680331135759801c2c6b1efc035dd04aa03ef4b)
(k 8 12 0xa836550931c44209549406960884108928b21916505dd2c668286282088146e0c5502c3cf80063e1bdfe51fb052ee0d8a447a44e18fca1eaef06ecc4a8547ec032093ab87f8cd0520862060fd8df5af8e9112c81211410124a2cbbaa862088f8181103e6b77c110a92b1c6c3be99642cbb8245911410124a2cbbaa8112c8b8c49303e49c7c0c9324f7c9325638d9fb80106e560c412c849de53118355e06d7c7eddce9638820327110ff5d))
(br 170
(br 58
(k 6 9 0x40d92836028e128aa1b0109036efaf7706c1306c0424517782a3ea1fb775d2ccae4285979298b397df5ee962b8019a8a92e35de025640905c797)
(br 34
(k 6 11 0x8a4c09424052080c552a4f2e0085693c6e4e54591f164151b9710659ad104922a09565ac0212094a3d21282aa23f6ee1548207984d648d0327115d)
(k 7 11 0x2b0a8ee2a86c2277b7890368e638a5dc112a8161c410d847412b0144e23073e01894872b20c54639190602c3a7fcf849093b86e265c3b8df11878d6381b1f09c445909bbd7998e06c27038d639f8862018b6546a1bb326c894385509278d63ab91836030924a7701918820881938950300e1e0c08a0822062656824899388803e9638121f276b594ff5d)))
(k 0 0 0x0)))))
(br 116
(br 162
(br 102
(k 7 11 0x87a0e0501cb70507f50413838147cfe40fe8d41a1341192352304b52890449efc140f70f6fc1f2c0d5f80a07d900f7e03869f988b2410829e6098121a2202c52761486ec83bf8590341dfc098292f90d1909c2425b70517)
(k 7 10 0xd814240511eb0123f054b0826e050dfa69607ffd33a598cd1b4fba9110056f4b02eee110dce80af80681a52188a9f8083f83904162b4346cdc03ef89c04440b9fc36160a93cd04b21eab43d4b09c1306ef8881a2a036de2a098377cd9270107095d))
(br 170
(br 102
(k 7 10 0x388889253f00989770ba7ea09073d09cba2e9fa82564129396e0989051122265838963a44625dd0441238b2410291b78b2028228264ac8984b449e8122702c55040aee174240905165fc2e9fa85ddf0919676a27a5eb2d041c0501cf)
(k 7 11 0x25807209673c0952505be5c05817d6851104911124544d3cc411add66f4906b6f49592500d7f2c8f4443d4b01f3dcf378a83ae80d0953d4293f4b1bc3b84f58e9111fa5db8e99504cb26f1df3d2e5c144b0fe7e06854523d1b5d01))
(k 5 6 0x1b03612ee1746c04208143c0de484836770480a1b510113)))
(br 86
(br 114
(br 256
(k 7 13 0x89a8fe94f240b07bcd8025a31002a61fd2642eb403ce642c0f3130026a1ee23c1732a74618862a6014940648844042c071dc4a05808287b80e5581c047713d4cc144cc888898c8074501cc405188fe9364c93d5cc9b0641cd43dc5687a89b6fd03cc5ce635570e6641880a4a1e51a6c453d42c038783f93838880d4e70a4eee0a267eacd)
(k 7 11 0x1ec7b18a981e5a0f70c4315301ce18f11300f1e21ee7ea14d96911300b1a1ef4600e62a6559240e0513001129d8287b8cb341d9a9cc14c3fb3f1a0080b2b031fb1dc770327ad01a6203ab4e6008e54c2c071ccfc43dcfd401d4d140d3100fbe06dfe542c0709d520a1ee32cd0f5))
(br 82
(k 7 12 0x1c370e223346f5101c2799f859fac380aa4cd08e150700a093c49ee014071a04564148457f40e3c4028889ee063211c1c0207f6b40d049c3c13cdbb1a2768889d611d7ce343f953bcad8d11a901882a987f45a0b4ff01cbe61f808160707b88c6802070c4162096caf7ce85a0503dc1c110fe8042ce94ea7880798587ad69a29d4f70f37)
(br 162
(br 256
(k 7 11 0xfc362b08aa4293b81f0b8c99a58290e05c363f6879d27dd210494fe2086607dede19e7a58081e47ecd41aae1cc2c1a1ea3783141668fd9186a0d26d3c43dc3c0b00e2981c789fa8d30b0c435440583831530319af06b663f87a8850fe9a8355c730154c053c844341f0bef37)
(br 206
(k 7 12 0xaee0280c37de0f072051fd00a36a60f70e70a0e4546c2c9453033ca0f0f70ffc3e8386eb40f86c57bc2080c375a0ff0fa9019115480e0fec2a5828dc0341cf4075e0397d55a1fbedfa0042c3d008381a331f82802058702fbc0d0b86f3f0ba788797f86e0fc2c1b0381fe221b5e00c9c1fe27986c7e036f0f7f)
(k 7 12 0x1cc4ce139859d8cb3ff072161fd853506e7fe2b4ffc3dca1a3980f5727a81e761603dcc4c1a86deca93fb98697987e2e113617399d8d6143dc27a95c5e60f7f303cffdca460155ea2410627f0d059bf786a1892846fe0fe83dc0701c0433051301c371882839af028046d4e340e48c6a3fa0e48c7f01482beae6260b87b87207530f0071901c3f9053753efb3)))
(k 5 9 0x7f2313f91f1a20f7a5808dc030d9842d0b40de44f10b59affe62130f))))
(br 206
(br 82
(br 46
(k 8 12 0x48293a4e9280b5ff18bf8050908d49b81f507b8187e092383a0d2c024dd068f0b0350503a982c070d45092058f70160d371b034a60e62008dc5123f087bafa81e63f93d8a63f86a28ae729ec342c2b858039ff9fca99ca3f92b8698d6825a8b34148300e8a0b01cc4fd59b4e058631e2058c46447d97f23ea0ab75fe57437c7d9fe64c0386c3c41f218cc9be75459a0201d14568081c83df0b053073f9310987)
(k 7 10 0x44120f0443654cb2ba6cd48488220808b36e0f8452a094a4eb0357ec7c6195ad030f2715a1e02c621e0584928c3068880d172887831590fe8a1a120e0f41a1631019320c0d07b81a048472476ad0bbd0510b3f034a213261d49eead0b0a29eead310f37))
(br 114
(k 7 11 0x295fba917ec01a38c8aa1312014aa035fb270a42a8493827194b002190494813be0493c3b788e1391c7e3b8627e32973e004a422890940ff29448fe3d0952a064e1fa204a1e4e138290b83a906f8193d680d3109c0f705efafa8623f85d69fa81ee0d09d5c41afaab77c652c0bc5bc2f112c99482593748a805809fa8249c253d8070c8254c090d66a282a270bdf878d)
(br 162
(br 102
(k 7 11 0x9d3be8d094597fd18902a1ffd6e8d49a2238aa59250193b780a434b2fe4196494070188d065900f261bbeba03adc2383ef82947419643ff0dad3356e9e35207dbe019281aff5a4f1273f7)
(k 7 12 0x3634262420d1bbe25054beb21c22a921da225a76349400c1abc872fd2bc9600c3c6ef86e4b7f9f003afe5012b23705cfe16764063e04897949c2c84844591f933f702a120f8a22a0594d7b7814929fc1c81d4d9a3f86c377c04bf408bf8a20d2903f5e0443e7ee020390489550927012de004124e9ea1ec0e02760254d9a46196dfa6a568030e36070ddf8d5d))
(k 5 6 0xa3f8081e0161025091fc05744b0040625270f31))))
(br 46
(br 170
(br 92
(k 7 12 0x1453a3a2b0500d3f3094de5f20e01c541d1240e7ddf115d0903ea0d81f7c4e1dc1bbedeba3742a3ea01cfd43f1500e550d868c775fe406bf999a9f6247242306aff80ddf3b3f31ec0e0d09a127f201c377cbe64ccd1f5446a669441e7474042b0a81f290977c09c7b894564dd203b8f77f30235ff1dc7b894fcc09c7b8021e2252f9931d055530927a7)
(br 60
(br 102
(k 7 10 0x70bcd3d41b32c1c4c4600d3f91bc91d81a0e2f37f30bcc1798ef9c2d230f30ecd41d85a3b6ff024a21b9e0021abfe5b944ec746d3ec1293852128a57403273f70521392b79184a2913d38460686a1b1291aff80e144f4d72444894a236073b1d3f3)
(k 7 11 0x6c067c02848251fcc1c3fc46240f84404038a906068388807bd33d12de0212ba1f8140d8f8460d3f00e1a31470102607150ec51073d0023611e6760fc7ad7f8fcc5bef97c838688825008d80d3f300a261451ea4f5df0d2f907091d))
(k 7 10 0x55074142086aaa2a8388ae8480688889412255424cb2abbae80856048ed38117f06a1201c6a0d4701550291280ee82892050683e0e095ac020683ef83e0fdb92ea27f20603b1229090f609c947410f)))
(br 92
(k 7 13 0x38a8483ea27015d06e81c37be02bade03f5df931f674440377f2a23ea147747eaff201c4d4ca3ec31af31b5166c985319668366f3ea8ce808070fa8a8011b00a2606f7935320f26123a001190f12709c03a987f417be4a4983754c44070127092b07f95311044659a00848e81f096687605cc88c261e6499d3be3f93515a7)
(k 7 11 0xa23f3109862161048cb50a09a9c088582631931d023931d02c050d89451b05d5309eaa60d2f377a2813930b408a09444cf4091f9884704c9a64014d0d1d07011b700f12270f4553dfb808c257514091d538230d5de235d450d6120b4164e220448c4eba2380a124c85a4623523a6eaf5f3)))
(br 170
(k 8 12 0xe974242bcc3ea3aba020055409148532a821bc3a021929ebba5b9441c7c0d10a1b220c82c3cc495301c073bcb95030f0233e07cef9e4f0df1bcf015d0760dbd97224254554403296f0a21a0fc030d81d4434ffd662ea5c4e9ff9e1f5e0256f129f00e12048120553c444011f2f9cf5d05e838988ecceb3f30f01e5e808688c31098024766192021a0c4048c0f02cf60d013b3f307e021d8bd010d1101a0e01092f91d93)
(k 8 13 0xc4beae65a03831950dc1964024220f0264c741c4d4c011263a22188023d1327b8780f088dc746c29858b4e72a7611401135f30263a00111131d9319609c98ef2a789a80447e4e253e0264d741e09c3e9cbcc08c483c3941ce513110083c550d812be6048138f5114f10a2f6044120e26312f50fc125f300d0709888053c4be64c7534168011d5d095383c0f5380f0c424941b0253c49ee023b26036f62d1d3723))))))))
(br 164
(br 186
(br 58
(br 102
(br 209
(k 7 11 0x540a8244b6692394bf6dc6105e6c173b00cb4a4148322d155b8d83f01dbbf85f00c9d6e7e23e8fb806c3b31709496279af827250557f4419129481b2c8767e5fb35d499f916e365b856662e3fa394171f78f5cb)
(k 7 14 0x33c83603b724a9801bc83925843311d24a92edb8b80ad9ae8032086c556efee5a0365a49b35b8f207c0c1b152d5b89b030b8b44f315bf881392096a40f8193e883bb35baea4cfc8f22d05c172db30deddfdc0bdb8feb798be12f7406c1cfc54fdcc301d84331703631dd036be2a5b661880a2ecb272446ea9b74f1))
(k 8 13 0x19a5419959b85224bb8cc1482b4c663f374b052dea0651d2c3f0d95456bc0821b292d052925624a59b892169ac55039e45549168ad48412a9e45a2a2aa482d410f93a58488e11ca5bd44913a581b7f700ca4aa2b5f2e048168a84a58497705bc212af5fd089290652c132f9a2a22b5e0b5c22a01de4df2d0b2db0fd494b09092a61d8b892ee0905b35d03f0d8a56c6b2b370592d6b090e52fd0482f113775d05b7))
(br 50
(br 110
(k 7 10 0xee3f0d9b8921b029325fa12b60fc367d5b04846a4036265e22d9f828440156f9402adc884ae803209385fa0063fe5fb22ba019047f521e1f87efe1f8440c2e9f8312503ac87e036fe47c0c07410f07efe590a659252641ab6aa12044123f490247e62198fc310917054b)
(br 68
(k 7 12 0xfe9552c2425854bc4591faf0f4b21647e5c188084b054902e0a32ee2a9640b828c859310f4b23e5a12835533d03f56524257401988022e02904170379104310c45c0c6401904c43e012d00c4107dc0c9512e8806bb3f22ff92edfa3fb0c22d2f10fcfe83f9225b516406018f9057d42c80cbc495410fd490f)
(br 236
(k 8 13 0x2c1f8aa838be0aa61ec2ebe6603f46a0e0281f89a9883a98593117793643e890761db0b7ba595e89004f2476fef1adee04984a6aa972e146bc0fcbd807372d6bd4d7cc30878f75e1fabe00753771f8281fa1e1dc7e511507c53289fa581fa1f5e03f5b65953095d492bc1f07ed4aa962887fc1f8a87ea40fda8052c011647ee243c2c8f43c18a5808e117e92d44b2122c8fca35eba104dc312486c3cd31987ebcaf0b882621b015f2d)
(k 5 8 0x25150cc3f154b01f154b97012f2ba00e36a6079f42a5a07bc93a4b335f152be5d5fd))))
(k 7 11 0x29a900c9c05ece2405ecde6a43fc1b0b80287f8f86c2e660140ea62a8145c6401c04aaa60fc66c5de57c1b26c5c598065527530ec4e2e3200a3e05bfa98579b17795d0a4b62c83ee1a962ccfeee59d74ae82205c15747f0f80905174bebb7)))
(br 170
(k 7 13 0x910010d09e15d00d915d4bd785b86bfb8b7171754eb70d91022091757832a20c8962e8f66b60e16f495ba5825b8525657414a59dc4bb72dc51a481b6e7e214b61a12ba0a01d2c0fc34b40d295d01006839e81a0a24acd481745165844d0706217090382e8a2092585fdd0a962680a2e02512a9770086c880a02808490d07e10fc7)
(br 182
(k 5 8 0x7287fc1ea07d41f56f04fb479cf4fb3949d6c09efee9600ebea9ee7e50f51d)
(br 192
(br 82
(k 7 10 0x480400a886e0100426e4b4070fea98132c888023e96426e45c3f1b8045d090d0b4014fabe62edf216401164276c5c012db901e09124dc031e00545725a39cfa220103c2d2c84dc8be887a80f127980aa4a90ffd38053e9281c9d0108905171682e0f661e03fe674e038042c8145c5b661e4e0887e1f8087d4f110b4a6573a00bb27d9d00ea6038b8027d2db30f375f)
(k 7 13 0x64022e1ea0122e0280280c7c9d4c154049c5c643d429c75d04e2e0c85c17b3c70f00f0b39802051f01402371e03814f233531e403948db1955010663fe428c828baf81ff27167121ffd100ff8778d6f3bb858f1540a79146ee92335300c878083fe1977b9004ccb40083e0a7d1914cfa1fa0a41f4bfc7eccecc0087e8649c3c33056a9771fb0443305271ff175fa7))
(br 82
(k 6 10 0x881b225d4e8299284d491e1f969b81b02954c21e9680a2d5f319014df2126441102af99ea9ad8279c6c88027ff11ca7008456f9675521682d191240aa7664782205537ff375f)
(k 7 11 0x54b00a97d78e00c7c1f7903661190143605bfa9ad80519034068883e7f9f6f8eba064f23e814030b1e2a8141b138880a7f7919a9af83fe03e5a321ff94248989e34050db2cfe1fa4e7a9ad80c8d8ee011f2d00daf9379c2c792227a89cde7caa613e34491f4b464198d9fce5490660a198d9fce5496f353b30fc401190663c19c88bebca3f1537ff5fa7))))))
(br 192
(br 170
(br 116
(k 7 11 0x6e2402565252c0b41c04490d90cf82d01c7c03e780ede921206c1404ac86d24865c24825151b051240d9c8728f29a4929b22d04f50f38f0dff221a166cd4d241c2409f6414223f0720d144f4a46c057403a080a07169fa80e051f01a392903bf8250519226122b51c3d150f81fa4a06a3c243d5307490f)
(k 8 12 0x3b0b0b40ea601c042493bb69e04190ba0a067b4ba063e0ac2bda5d492105a071f01d246f0330b1a02b1a0a0c818f8556f49214b08a075d0aa2d24ae848aa0a825040d030f0b4920707f2104b493727d0b12c1eb4214249c96124374e038ae123b26254745507e9448242954249c3c36048d248231680e9206c2c6a583e56a48b21f1ff01c554783614072d0242607498d272191))
(br 162
(br 116
(k 6 8 0xa170dc782e660760d050dc781b110385f1b05c9c154c64034a7ba8f002be00455746dec051723)
(k 8 11 0x206628281cc750417051305e64203392ae2f3bb0d8f00caa0641ecc07a04bef205c147f0b8195464bcc46a66298a168f00a17c14cc5c4cef05cfea33255a07bbb305c1e646a64282e13d4af0a3f20142e1d570d11c780e0641ecc46a72296298033789d7c1de3c0353055d1f0d82e97ecd4cc9230122cd4c17253607911700021a9fbe36008320a0ea6024020e02c1a12058461a02aa1082c78b353911d87))
(k 7 12 0x48b801b903bd80e0f849685f2d3701ea5f013678b0e008362486cb4271c06c8dec1b2d376f05a020914c0d0104ba97c07129080e5101c0d2f983607d17510bd802090832a1e8386f443f04856111f87a1e09d10f50ac0e4a81ecd7c09212d371d)))
(k 7 10 0x56ca8195a361a4d8e60aa60147c117f004e7111b3254ccb0fdfc211bad7b1a6fe40875041d0515a1a0142b92a63672198664496eda5c33104856f2d0a639190fe520cf6ce615157c06a5829828a60697d60fc362982ade7dbe284b12d6edc3111b78006628e5fd791ce167c2310406951a9525fd077997814d))))
(br 214
(br 176
(br 114
(br 180
(br 84
(k 8 11 0x197ca261703efe0e3751e2e4a8180ac31302717c10f81e1f19077f302c0cc28185c263b8fe1f2905c2f7f3b8523f8205ce4db193f07ed001efa3c687e09a397807033222e0cc2c693802d300c7c1f02db6327e65a44034440c2f0a47c1dff040c8184c7f0b8592f6801e580a5526c0e0b03192504f303ec9de3704030281d96011fcf5737d3e33f7d3e7ea3b8f8c38f03c68d3a930cc1078d1d83)
(k 7 12 0x547c14079f094520180607051f0f07dd212cf80584c94fccbe94550d84c0642cfcaa1b01005d6ee8887b0587986c040c3f1784400c027ee8e3fe9022321a3d071d01315e9af00b1a158467c1553c45501aba284708efe06561e9dc96343c045fc0886808f41c070090dc1024f405541781a07014700444470881119950f031d27))
(br 108
(k 8 11 0x790540f87f94d48067900c0311465dc57a41f0b84e1f89dbc15056144f9eae238a47e0526a07b313c6c08ee1f07cf23300c54fcd329ed4b0ad031828aaaee3907a3981c0c449c488b877c119fcb4a0da14fc544e5a3047a223f0c17f2b0d615853f01cf62206f24287c361dc23221f73cfc7d2517330129fa86c0fb400e14fd43e1b6f0558101e5815191b007662e1ac39650fd34eb413ecb4c251543858d295b)
(br 84
(br 204
(k 7 10 0x13e860e0181cd634c5c0e86ca0383b079b398be62e8a04e141156d3dc27c1516145ccc0700ab573038981481b59f49b2a82c048d33d6d060a004747f219483a28c906771467d33148b9820081cfc0f01d0e0c74148042c07431f2d)
(k 7 10 0x39bd8de1d34c071aca02c863e098e812b989c29983f838584c645194673850307e478511e8c1de40581464737b0395ae17f3114732d17206f22291e58f25cab4e607297f05fb9f46845236f290e6455b1163ccc7727173f1))
(k 7 10 0x10ca6372c016353e5215bb8b80677194a429451dc562a814a6343c0241b06aa0891c65290308e063d071d0a44dab5473ff260ca6c79ad51d482dcb1b2113317e60b4d0e34a45c051480a663e228d11fbd4a1841978980e865a01c2c01b5844028a3205914ab13331d915b))))
(br 98
(br 108
(br 145
(k 6 10 0x2bd200e54d329a902a25056a4ba9f79329f86a1b87b8377f79098f80067ea7ee7f61fb03f68f3ea40b7d4826650f38203379f2b)
(k 8 11 0x4402061fc0cac03045fc1c0101cf5a656994d6063f8f67e0701d540ec95ec0e3593efe5606f201de40135bd80e2603a2c5ef8f6628981581d6a187b3f2a8f60607790aa2d21bb886722a83f29f7f0dfb51b03071908a1a3907fd10bd7a4641c09b9952e9c57b8b15015814302ed609550d6862a6159432aa465e985810080fc8a8f8b61569073d1ac5b3f50646c022f2b61a80e982e0ac2b588a23f42a11857919e90329))
(br 132
(br 119
(k 7 12 0xb6b325360a159741c7b0e422b487c1464430ed944b8788ac28c3fc46a5ec8c5435859ec7b230433297ead84fafdb5814cb530a2a66c64a412979742b08d4811156cbf88605038f8d908aeb4bc85e66057440861f27ee4dafde8ae8ca087ba5fb07c86655fd2311a9006022b0867b23110387f6af3013361fe07fc7c9f8a30466c3fc393d82c76018466c0e433f70f9931d)
(br 75
(br 66
(k 6 10 0x50ad0b3d81c0c0a3e038ca8b03829f5243281c0c0c916a79207344ca760a360f6022172cac0e063285672071b344393fb117f)
(k 7 14 0x56073f72e818ee88d101f973fd2feb440c0a7ee9f31bed111018143fea406cbfcfeb61fc44051fa903603ad1a816071911a8c110d8c95681c3e40cfdc764c039fb97f45b01f467cc2b688560605a900d7f790ad25160880c3600828cc98fe12804660a0324a0a365fb3e00a561b2fd0e8523f82585052fd5b052022b03ea56295b06c7f91fd9f944764c1b01c56061d852398505a96f))
(br 97
(k 5 7 0x95092565fb3e1257f43f624e8ae8124adac22060967c25b705a9)
(br 185
(k 8 13 0x8fa883e3c81924039ccf292b77f2b2f1be51110bf424ef86b297f93950067f6b6095cf82b7f0accc2b049485e09b75b00256e0efa5d7404888111f07c56859e526540c290935a6b328a6540a66dacac79086d65222fe2496e290924c7c16a400f45740112a07be0cb2a6b033e8066c3fd0788ac3f707f888052a078043e407c9442c25fe4c291bad67e23889046b11c0f91f1103a91d)
(k 7 11 0x90ca08d6091a4924a0a05256b69f056b615cfc9849111b2f214ce524acbc08a4b740709a3982cb52fe04c44020f2562f820ac5d36d60b83997ca96e4911358066d4c26c46a40e32060187e179586b2b03094120b6e12998d600f45261e3d82c06023a568ec2b54bf84a0a549527606520ca576e3587e495158594802820483669250503a2f01c7e545601035f3b9)))))
(k 8 11 0x2419012f50647f79c59ff931e4ca05a902b1305008066cf7c042dc14025fbd2eae108a170ac4c3c8f8f22e8c928322a0e0a158322a3301f256071d3840d2b790193690b65fae15487b800f4b480384826074182836025e749b2128d84a06832f0f1fb00c97a838230f0307632c51180bc80701a7602324197d4012fc50b1040232456760a6588cbc4c050980c571de3b190347b36ea0e8345938b)))
(br 82
(br 132
(br 162
(br 119
(k 6 8 0x1940e8e0ac0ebf67e961f8d13f9b01015c94da081c241f91947243cb016f273214e464393280f38b079b11)
(k 8 12 0x6982236088250411031262200c0f2a5e07c127f66eafda59f801ca8060c044a49b2b032081f854d822320e8e00ccc018312c7d0188806027edf3d20946c0941018fe032900e2b2f0396f3fb375a6bf6960c82be99b013fb919635ad01c823f2047ad43411c918ad0b0fce40906e0c8e3e80d727e0e322a0fc82037926c76ad26c062c2f0a882034b1fc8e019f888769b01190d))
(br 194
(k 7 10 0x3d6b0224d81b582b0320b98531b391312482429ec7b151eee40c078443b03023a6d13f7b0f622a9433d79041018f60447431ac3d250f0f107f724d81f8a74c9b26cf6767a8622eb5264873e90fee47a2e40c7ad7360f5d49bb93b2b65)
(k 8 11 0xe4108e41074913011d3a909495d3496503549d300e523d9fbf87e820a43b03a39fb9ec47022bf6748d61a8f520f850323c763dd1811a9850ec3f27370839ebc8490387b88249022410540c641c4c1fb4d244f30121a730387a080d01c64bd49e6530ac0e1e06f23987e41a0697a93cc3fb58943d942900e0395db82b3f797f047790d08ef25603614320e0611da6f2238ca08290f05f0a2208d484779073d43b5)))
(br 84
(br 111
(k 7 11 0x9308dda3ea5fb17ec03eebb63dc2a8fd15bcfec0ca8fb4ed3f70fc7abf611464467f76628ce107799916c0b9ab86d43dc37b3d14850f7bc850397f90a1ebf9cddfc59560d158320e3281e04039e4d6fc0b03816071526cf4409d82a80ee4666c19070d4591)
(k 8 14 0xb2208178b5aca79898238aa082a7e1f0707f613c68d6038fe7ab8181fa91fda343fcf830b215194f21a3c9ec8c0879f43e87b9237e2fe456c1e8888e5637a0986b62cf68982ebb3f98515fc687f63e8fa97b3d5c678523f6f573f501753b507b237eb648859b307b8b3236bda0e2ca44364b21f25f3768be44fec455fb01301cd646fe3407eafc415f3d9174be67f9f06328bf746e51966406a48aa2e32504550719918109))
(br 102
(k 7 11 0x20819951481802064d7ba24a3c0842bcc0885b9bf065140c3401a28018ca280643792159604f4209540e0f4bd5a068a0f69b03b91fcc01c28d722ae1b7e32c9b9104c0efe603badf8ad1ac5c6b4acd81806ba9fcdfc49b3b0745938b00c01c0633c27f6b50f7122de5fd1fd8094104191810086902013d2709402038062f443d02a09810f41d0406a8812073d019369)
(br 60
(k 7 11 0x46991940e81e56901a8a124f44c3f868f41c5c9681a2e127245a0719819111424964bc4c17817110d1e855141e2c241f8824a1ec4a461c81c64545af28680e7ad2068320e3cc0afe4426cf49b3aa44343d85d36ae1bb9bf8b01)
(k 8 12 0x351404130641c0b03df81a8a03c08482247155722488eaa590d204f4249e4400516443fbe10f702a9645c260709034473d01278b122179e87d0602104b2b9068f6441040e2fd9452e4010386dfc584806a280e132281a3dbf09915b076c89db16bfa164ac59412703e4411ec8ad8481eafd9387d4915fd01695d0412cc180fbf954347a0e068f604099145520c08170b2a81efe456c450b8d6111303c58175b0f709a9)))))
(br 146
(br 102
(br 68
(k 8 11 0xe90fa39a42080de40f8fcb841e5c1515c683d2a92a42924940ebc0315406ee41019037909a4c8e78923c8182386aa92e1f032c8653d49912f254561acfd4fe694f10f452031f0075e2f2505234889e803a38a4550412a49a56407e46a449af07c1c0e5c910d6155a42d9119291508eb223f4190f1470abb8150181c64a52c01cf44452248a40e06126bd64018c922921f886bca4600ebc4332c8c2bb9287add0939655471dc3e06692b8d3f7)
(k 7 11 0x3c818f4bdd21240dd21f90a8e24ac81483fe145425148ad24f43c85c93660651c292492c281d4d784104b5eb3dad23c92407169e46619a4d988c3f8a806597908e1e2164063f64a921e46722006070edbcc65978b660e6c9153f104347148aa032515e5238d3f74b))
(br 94
(k 7 10 0x3c8645906a13c9492f3482d248983d15a4b28b21fcd27ee82f296328640541c4c1507657a6ca922480c95411583f019aa3f2401905cc135a02b828212c640c1f9709e83bc9b832819682634c9c252b6549011073d1ad64490b82a2bcb0379af)
(k 7 11 0x154b637154062d02206f20b998fa0cb92073d09494b0191180b480206c642985195244449888ac7304466cc19526545112888b65201ccb2a35852ca565fb0ad26e1e4ac11cda287f19073e80040cad4109c1d1464238188e822383bc84760bc88ec16549374b9f)))
(br 162
(br 66
(k 8 13 0x39370120508ad87e01c0c0b066e01c440f550243d1f0504407008147c1e064e3201809024347b260046e7fd2ba01c252c1b0f80605e905c3e4a8446c360c2c81c24090fa5a0c0887c34018f9e8793816070110b031543619070f03e06050dc18ac5817008dcfc070901f070101a02055b0fcdd2c0ee2c1c8b030f7901f055b458dc1e0de140501a0a063e0184a8305174b33)
(br 78
(br 159
(k 6 9 0x30f0487fd30acb00a6e07f1e7a0e3e0fc4a0a638d93f7250b014dc5112825608f4b21fe4e0ed20296406024943e1a6253f03296f17)
(br 89
(k 7 12 0x3612b4e150cdc033b98eea04adc680500c3c09c140c7c640bb580c1dc7e414064e0f703e066e05dac5b03af850120186c2e02bfe590075a1e0181c7e2c3fcdb0b9b602071b836028f8180337230dc060040e32362ae586b03178b077055b00c1206b222e0a1ee00c582b1fa81d785b3f515b04c11f537856f)
(br 180
(br 75
(k 5 7 0x82018687300eb4642c850d81a1b2ae59c83d730fcb84324764a361f1907)
(k 8 11 0x1101082131a1f104aa5907c0cfdc770f8821f090faeec7208063e223b8533f51100f1fec712b487f1110380c7c043fc1b07a1e11082ee3e8384c683580495a4170dbb807012c9f444090881e8388ba95a6f1a7ee1a404370e43f07010900c69011b868075e00c7cd2170959e36eede578171f41eb4d6122a80c7a1e1bf434253914db20d9a494271f07012a4c7e9095066e8941e4c4102c0e7a5927110ffdf))
(k 7 12 0x12b48028e4fdc94dd8e01b818fe8b1c1bbb86cd24ade1dc7ea1b1540ed38206cdcd306c71dc03029fa8efd23b9272a3601d541bb7a08c9530569253f705781c29fa802c8adb1c7703d78d81605038fe78031f1dc03c0a4aee0290c1e7d118d0141e7d6900c7701828f9fb88d7701406433e8883d053eb480e0dcf4a20a031f0ff2719))))
(br 102
(br 68
(k 8 13 0x148453c4fd4031f0ac57a2cd2564a00ca48b2b00e328501e2c95d63423f51d3c49635ca894330192c77258d01703ee8289512c14644d81c0b7f16063f9e08c327e212f283f14b216bc19864fc784208140e6a432a87f0f8c81f2805daca61403790aa020f818cc88aa09414aa59170640e2d5c4d85e441763918a20295494410281f1c01325dc1f03911905ccb2140e2f7e2a80ddd174f18b756f)
(k 7 10 0x4c0663838c846852918e0e037907c298d0573c156f0afd9df04c060f838a8074f101c075a521ff16095067901c5577018a8aa0333cf2141fc5807470180e03153fb00e0345ef8a266209547e0315cf576f4b))
(k 7 11 0x521511159fb9b92a0367ee4a11151481b0a4f2820367ee4a0b2a128a425149fb9597e80d4367ee4a0a0520e2505065166f2a1ba0c7d3f71193690471fca8943fc0311c067f07138063f83bc8cd6ebc2145466b60fc4715198a56dbc013c802521bc6ba41ba3bf8b22f98ee4a2a2a9989fb2b1b94802928a56c20a38f24a293704a0a3fb83df693f74b))))
(br 170
(br 180
(k 6 9 0x101a1f9058bb589b0103d0929cd838161f91739016025781a1fccec2c3c0c2e320ed92f60b0062ed60068ce4cb02e3f30a17d184a0b3d8362e760a0713)
(br 204
(k 7 12 0x64310c04ad8124eaf176b5d15e862185dac0ede2199807350b91a858bb58174d8289db86514c3e0957839a81e95b2936123272cc9478fc85d360a03d789a480d351721d868862b5ac766b5f96060779)
(k 7 13 0xde270049728ca3391a8649414bf41e03ddf164957424df2608ee40e9601f5211ba9c86b02804be8f1c00eba03c9b4ba82f505d3deb43ce585c92072e40e5f6a0d426124ddc81f152cfc4b50671403bc864071fa48321abbeb4b91972c649fc9ae2b78b55b01e5c6b01de4391915a071f495d0ffb3af)))
(br 186
(br 66
(br 132
(k 6 8 0x307d2ab62480a1581c0c7c3c0f818851100c0e3f6e3308ec107494b0163265c58077f0ff41115e5818360b6e34e6cf669f483407154997)
(k 7 13 0x16073d9fc79cb01d245bc9aa4b700307017901d252e646f9169240d6921f0f030241c0647c9c042c2b03c92850303bc866b70930ab74b16401c047c0c0a0f415249c4e44299c8aa0c8183b1907790321e0c8389602044660c2c49078141b0128dec64c88ec64c915dcf2c4e2c00c7c9c0262c7ec4eba6180c45878241e5c090089b09019160207c641d5d2cb75b0f7))
(br 58
(br 78
(k 7 11 0xd2121c212d2af650656e1ee012d2af657515e52458595e69790116c8b4b0497919af03009b724cd8023570bd91620852aa249f80de47d018143dc641c2c945a51607d2ea23be080a4a2a3483e1e92879360fd0902a6551af4900e2d92bb8690ac6e543e1e04a0aeec309b713)
(br 102
(k 8 14 0x1a55e0384e2c6e2dc3dc0fc540f9fba38388e261481d7d48567b065770190465013f50a4de14411ccaa42b2bb9160202904dc2b03cb001bb978ca8ee032504c6e032b490032a3b804ac011e92b48073d008370d4320ea20a1581c0c7c9c850fc49c0181c64460010181c5466cd179e00c7c9d5c151161679011242514b4852429f8a8383300a89644c490a5fc3e07da198a292291047a0327374b)
(k 7 10 0xd32a1fc651ba90907efe0302414dd6c0f704c0e09c2d24f689815ed07094b0ca06328541c01924544ebc00c641c412482a0e15828980656a48576e8b0b0d62b4911b28922316e5736077b3797)))
(br 78
(k 7 10 0x24794588916ee458ef5e03dc656e7904e2f2cfd4af0462c0f7066bc0ec642c27162ab71b0f2270122c1ee06459e45c8180a5c8187b9e4641caf458064e03944556e263e064d61ee4580a1eeaf030d4320e0124f22078243dd16af1349)
(k 7 10 0x4c252c132dc3dc12a48033f0f8ad78e9950038dcb1dd24940101c1495031f271dc3e124955c07e9c81513bb8ee1f03cb0f20e83558d4b0f01f8b2702bda27af124af03182927f0f8388bcb1fc92018fb7b91672262483e2d4d8995e060e432921f07574b97))))
(br 58
(k 7 12 0x574b03c05733c81ecaea329cc0ca7b4b9f90ca09b99f52ebdd5f8407b840a8943d95a5d4fc413005a4134b03dd40e405b913692b0eaca1a4b4ca391309e50049700aea7632d5f244e2c73025052086ce4e68b1312e063262c540ecfd041d9f828e67b03b90d203c90867273853d79174962b536baee15b4806efecedd5cb2e3580d9dba82b3bb3250f6537)
(k 6 9 0xb63554824e61c202d1bf99461c84f289e3872030b92ea30044a008d9d8379227163981b3939a2c4c214ac0c1cc58a87b03b9085110fbd8351f053d7902b15430543d250f6537)))))))))
(br 180
(br 186
(br 66
(br 167
(k 7 13 0x85e72645a0fbe4a153c0d9fc068c23a5402970f9fc882058530d2405048179c499854046e3c1be587cb326498676ae398939272a7a14bcc6411992ae0fe8fb8bcd3c2f317212011f7a3004590082b0cec5c1ddf992461dab897050340108f6b240c4b9e838e6250e5864fca3d4096fd071b0dfa7b93be0372e0a398dfa0ec903151f7cb)
(br 132
(k 6 8 0x4c94c1a14c462383ee221b122983695148317981a5c9d8fb91e9b1dab8769b03d4b0b321626e641a1961b3626e641af6171f70f7)
(br 111
(k 7 11 0x1323ef1228801958957fe947ec0b81e24f61d94c5a0d7901f1519c4a950617261be3ee1a07b82e6401a0e8e3fdf19aba0d2c2d05834288f80b251b1441a2e663f8a83b298b41af2014ec1a8bbf0e068b41607b94c229fa86e585643ec8131205816be60d111706406888641c0a0570b9b4503dc3d0b19031f27)
(k 8 11 0xf7228b2057b0ae8a194c8580f03426e41d8580a1a8a059c83b0f70fe876164a16964078583dcec6b0ded17013a2864443b2281632f22283dc4d9fe84eba16d61e0345c3facb05031969fd1d4ec0fbe5868a50502c3f20d092fc3f24ff9d8343d5d140f7190aee5090992ba5859972709110ae2a3d06879c83865839c822051901b1fd299cbd805170446417390b03e120280c372a114583))))
(br 58
(br 167
(k 7 10 0x10a094145101c9e72145a17987df253c20b98825ac305444ca8541487077be1589011b8f1cc9127838e67624b0c090082e48c80fbe4a140500979a780200829d8b8c30fb9cc1c733b0e63f2231d86e091f7c9cb)
(k 8 12 0x36b2d0e4a62d00405372306bd826c34766f7219034e41da6c040e1da6cde642c1f900cb2a60dc2c3ff179acd4cec171c8123753669186b9b0b8dc35141b014055f30153c40c07a2932320e0240a8a191709b1f70d1d9b87b82e0105dac32d5c0400e583827ab964bfc462e721ac249b11834513b0101a3b070180151170ec07a90762e4eea0543ead15d00c05018b93ab87a289b5700205753b19bf))
(br 98
(k 7 11 0x164c27887f480584dac2415482bea4f10ff0fa901f86c7c830384f7d7d49e21eba10e22010064c008320e1315afe9001afe902c27260780675740f1ac4cafe889b8830910613df0f0540b37c4c44dd7d401d7a78d49fb8ba8303c6e5d5fd11407191b85a46015dc0e011b868150b8303c7f110080112c48289afa809d7c481b84c543fd9f525d4f1d1)
(br 50
(br 94
(k 6 9 0x17e9900c1ee00c9c7fa0b80d742dac2b8eefc640b8580e17bf3912c0a3b854089e80e063e0d9244e821e09c062215af006226b12c4e0a152113)
(br 78
(k 8 11 0x3c83124fe5402d7e2489ef928021fb1264c4927d90904e7ea008546c235995d25dc150f77c05ebc4fd4924e2207ebfa89af0b2423f60055e3d06ef80e0315930d6b20300c049c7c15048446f8824e1257804ff64088042c924c81aae0e3e11a64024024e162d5777004c493abd5d7f4228c909088991907321ac02ee1107ec9601938fabaf983b7527d8127fe08dd6cc01c544e1e0102e8a131c876333fe358049b093ff57bf8d)
(k 7 13 0x1103dc261202e12160f709a58099093c41f8280a02d987222be71a976e4482a9f907640881cf47c9507c949c156643eeb34180942d567fd5e352c170380708a08987b5307b8f61a208984a160312bea0c84e8a208044d3c42cc1f71dcf893ba80fafb81c9d5c0fd8f815930fd92877252701a3b5989dd41303b2c6584894e4037664c772701578907dd6683032399ff574b8dbf0f)))
(br 34
(k 8 13 0x2c9ff7f641f08894557d4104abce131645c09a3839fba7883b8a8cc19df5f5278c481e111457f409a0e3fc517f04d064a2a165060d4f12903f2535905c51073b00c2e460d1444a89130fb2707be578556b090b2121f00c8482220162212aaafa8a69e2024eba04ebc05dac2420c2613262087c9c209f49e344401325e93f70fabb512d204c548309ef83e532604c5d36098677c0c84e3494748887c55698ff27015dbf)
(k 5 7 0xa4299da90a417250aa4a00ca44b7eea4e11823e504ecc7ff3a0eecc9b23755d))))))
(br 170
(br 116
(k 8 11 0x1f3c03d69adbc0704c1307113587fae859170164906c2898493d3f839793e01757cf4b9706c2c928b8120e09eb961709132f0500a2e0ecffc1c028b8c91332c1c03bf8120a2f9e3f992260701a2259094145cbd5c0b0b90aee028051902c361592260ef2c1dd43c1287f92c005b3510ff699d02705cf378784ded8ec1a7b3f022fe0e0a8160d290521fe7a36ba1fcfc0448f12873d1b03b06c49f83c1b87052f01)
(br 216
(br 66
(k 7 12 0x3f807e75c8e71d8d81c345cc9034ec0be476dfa1a0f960340d9501a02051b3b1905a1204a565c0980585038b8fc99246195f301fc91280f2f961d8c8a92a02c4c330a04b2c2639070d270130c8281306828260237921fc4417050f6020c82c7ba54068287a0d011b3b87)
(br 46
(k 7 13 0x324ae1d8d91826970011b3b7fe708f3e76f910a3f21cf3bbae401c2514266b0d1703d834440aee0b8761a0227a87f23f20d07450820212a1476c9050063f20d07130938929888821e2a4244a0a06cfe1a0272048ed0ad7960021a0340401128541a0a36762e81e4aa98519)
(k 7 12 0x29ae5c1b7f3be706c8c1df385a131d9181204c281c7e45c035540d050f41a0e8a1547e45a2a8b40e1a72028970e97c88a1427a9bf4be41c01888040b923b1302e0d85034edaf2c09eee2a926bd3d40b004225f21b0a0343fca86c2c04974286c0d95053b19)))
(k 0 0 0x0)))
(br 162
(br 116
(br 66
(k 6 9 0x81c4406809f80f41028d947049d2220f960796409a0888fc6c8780dd90904cdf0d11077f05403e434444715004ce240377c061c6c034fc07117f2c80d3f0341327090517)
(br 78
(k 7 13 0x241c3f0d80801d90046d84c1afe3d07112087d0701a167783808df116c87cdcfc1f088a40107cdc546cfdc0b9f80220878592b41e4c2407838dc1d8383404fc2c84d7cc0b039e9b613e937434477c01164243d2c9040e224e27883fa3f85c2c1b5a521fe004fc8706e2583848057cc1b804fc361bbe0dc1f073f1501c6e01296f)
(k 6 10 0x4a008130b8284c48ee174b014cec6d48224e0385f3c1040aa2ae1051ea41fbf85c17574b6f04c05170a41c590a20d010985c14df07890ff0f)))
(br 126
(br 82
(k 6 10 0x390581fd05835540a2e045046904828983fa130ec2dd204ad2870b1506c5fe9103dcaf361a02068440452a320897939984ac989c351c2f87031a2110491d04470337)
(br 58
(k 7 11 0x1b2cef85452120f86c511536c1a52ee00e140f71705e740902e4a5133055dc1545f7c2a8e0180a031727574b0360d85c0d1c0b829543612028240312c1437be0d80c0b06aa8abbc48251361aa209b9a08132504d441412828d9827708ea6020ec2c7553255569)
(k 8 12 0x95501c3c686f8887cee2080cad0a8d928a404aa80e1cfdc6fb49d2938302569412c80c9c2700c3608a577c112783154b256819480db4ce81b20b4f492a1b93164820327253f70ff5d0110583037064d8464ad21fecf0b21b06c4c5917250550d92b48ab0e02438164a06964a417eb492d0fbeee06c441b6937104b20a8146e0cfde7c11258030da384e131202954070e10406593f5047a43e1b832f)))
(br 206
(br 66
(k 7 12 0x8c0dcffd4e0c8323f4802073d0f49c1b01964074190647375f320c8fd2008226e2c91c1cf4741c82c047b0311c1c238ea94dc0d80ce5324ffc154c3f0886c2e0c54058480ec942c145c1505c140c2881e8e2a0e1ec0ea6138580b780301c87011b0270b05179d11c2e6e002391b53832f324402c181c6f520181cf61b81f2c2fbe0224e02377f0d)
(br 46
(br 82
(k 6 10 0x2c2e335ec270b068080908858a20a6e2394447289e8341ca95392c114eaa4dd7cc370a20e2a0185ee41b5a018574b0e4f60b037be1aba14c64a2cd9d0187)
(k 7 12 0x2bc1e5680b068093ae893254380e6f80a583b9284b5a4e1e1f8535a230871b03ef8a4340581c94370081f7c2080f7c535bb620844c1770fe5220928ee1f03ad00e1c9d74fdc1545c150709077236d9121bbe290721706efc38088e139284a0949d5eb43dbc07e47df072ba582a270182a0b938091e1b2587a7))
(k 8 13 0x2707f83f0f0a44e02baa502e0aa70d27f3f0a6349fc2c1a32aa4484b4a871b0b80806828160d1ba5379f06caa3e832eaee170143f0f0700d0536c1aaa32cd016f0290fd681b121fea52e95e14c460c0157b486e1bb48022088c19fba9c1b86883074b3e0141901118fea90da502a1201c06af5eba1fc019392d687b781e088241e4e2b4041ed22085c061e8341e4c072a4143ffad371dd1)))
(br 216
(br 66
(k 6 9 0x1f90ed220df2476fe9b0d07e401f2dbf4070241e4e1d9bbf868fb8f61db2434e91e805370d9bef0e43b7b0b8052a87f206a60d9b23)
(br 46
(k 7 12 0x34167b8f70ee0d0fca225155d00a01df0ac484609c98dc370d1d1b00fc8ec957400ae83e277c128fca2ba2a2e83f20d0f273bc7a0d1d0714e371d00e1201a01cf406a67f20fcbbd36166e220377d3611b48464e02babe602426c3cc36033a3a00caa0ec1bbe3608c3ccaf3602ba4d8011d0a879813874066f741d1ba787)
(k 6 9 0x24988c19a67c270f0460226c7602deba098349b23a5044120f03da4090b80a26078181e4c019040e22010af3607e6cc3ee23a905371d)))
(k 0 0 0x0)))))
(br 114
(k 7 12 0xbe6cb40e48cbdec0553c41587090ec872243ba2ae320943796248140e321f70113d1d4ff1fc4a465e26ea478e18f01c0739190b039df01cfe40380e06fe02c9c955d065ef61ea224251e7920c5e6191c85872f62598643819ba221b2ff0121115c6e241d87224969fe43979c882e1b251321)
(k 8 13 0x32008dc760d2f30b1ce375106f528e1ee214762607b835061eba23bdc20d41bd9c20c9b87b97d28010048474171c8de3c0305a02171bc7bc80da640421e100a5e6e1923a0a008d9c8febd84386fa23a36a50b85a52e4e58360dcb89205252100a619d8b63c011bc705c111b00a2e4a0b492b216845040a648186e5c9505c931e04412874b9c8041104ae8de381b7b0b8365a0285d9602d295fa391bc9752f1323)))))
(br 164
(br 186
(br 110
(k 7 12 0x2a4ba0796cba2dd480e0b8282607cb3722e029556c2423e587c09088b90a5e797204ad80c659a8641c049f4d40516426e45c0b434244c65839f40fbbd8562f726e5e0132fd0910f282e83ee45dda17adc8804a6ab6560addd7414420ad743e74329addc030a5fc3c2af68297f2aad84d4801dfc1b052b7b0ca052b17376f)
(br 68
(br 66
(k 6 8 0x21e83964190500e32063e0282409b90cc8e0c84af98113043e0206050d1711d2e0b82e264882fc3da120f47083818f8b203970f49)
(k 7 12 0xa469259d1e432ba00280c7dbcc640bc8dfae87f80c8b888063e2c81f468c925dc6b095d084038f8922619af970063ecb014250c804051f031703e81d444a7fa5d5ab79a487e782487ea496122a80c591faf00a25818f8825511c0f2c03f0abda40515aa4328fbd7805034b17211a596328b47d2087eafd2459170562e03a488a071f030f6f))
(br 236
(k 8 14 0x2dae80ca2ae87f89689244e7af003198b828808bb2fb6352c094121f1749a90f003190f85cb417792bd25740171684abae97ea740643c1c064545549ed0910a5855018ca7400c655d7451edaf97cf04c0303afc5a02812072d13190535e02a03a8a4d7cb8132d217b2bc094b0ee0a4899296122c852775eba3453aba164fddda1fe7a5aa43c5dbc24bd8322d0935e2e76548af175b47a5)
(k 7 10 0x7dea43d2e1fe32d2c4b690b27ee05213153f7a90f06ef67900ef6921a84cb4131f55ede6332ede0275e264af133f79de91cb3a4cd7ad9320ddec7dea694050581c1933244a6f21a864008f89968190703c122637492f))))
(br 192
(k 7 11 0x9d1b8a61bc797214c04121a2e5e0345fe2e1645e140fcdc815e087c13720d172d2100dc744f440b9b97ddd28092f007530040a2e321ea278d2224145c648409c785d078bc3d4422f0a05cbc8f009dbb9170f502e0d4f02eae0d19211d45)
(k 7 13 0x1cea639c3b0735ad1ac06e71141d826ecd41c340d004ec014bccd1409024bd8e07404125b82ad9a8b88a01c037e5e0993a5e029af511ed1eb432b74a1b8260a54a984c9ff92a01b933c56743fb67a59b647a9ad2fc640fbd4a740021a7f1e6e0997dd8a6098dc37858f211da3)))
(br 192
(br 162
(br 116
(k 6 9 0x78bc098c817db795d0145e049a57408cfa88f0b8fb8bccfdc00a3e178f576f0f2702a02929385927cf07f8133f705c261feba3d85cbc0901402ba2b5ed1e170f6f23)
(br 204
(k 7 11 0x680149cbcccc4c004bc9d0a1741e4e0aa122a80939797980121a2e4eaf8a09e7c5e02e890a5a5bc9c208980e1a3aae4202e4e068ea78160d190f58f007a978ea7902f20bce0c261921ea2f3bb0d1953)
(k 7 11 0x2f1f037828f8058f1bdf00a291b25230068c87a8f646a6156063c740f505e6420f084098c9fbae804f155c3c42de4e095ec0d57fc04271e4611e53010f514c1a0709908eb48ba2f259a4810bc53cb14c0610828bc3804d5dbcba42d24e1a48437826bad38a4f8bc174b81233f1)))
(k 5 8 0x138e02af6ba6eea06eea104f66e42463a1d4012924f1a1d2187a7))
(k 6 9 0x14a1d398ec1771cad0bc45fdbc43401814365ea501b7b155d0223d431ed3606051d530a5152f0378e378ba83766ba10a0410a1a05fcc129fdbe42a3db31d39)))))
(br 180
(br 82
(br 170
(k 8 13 0x1f24f30fa8780225d1024ba08d38f62080491034f709441dd0632206ae1e091015d10425cb106443d5e34088343ea0d5ed961e9ee0f6031a5f2044470f7b0121288c68fe02964064a1f960141e3f20d1ac8ab8cb3ddc922629fe5e4e00112abe88781aa7f803a757ad3584ff1ad5dbe4570d110340401dc9221a2c904aa0681ab87938594ff004bd44697c91a5eb060d6191f5236a4017fd6fd0f65ea0097c97f8033609c8bf999665e78357b6597fa6c0b91574b63)
(br 162
(br 206
(k 7 12 0x152fe63d85c0f03024d10f0700ab81e03c945d063443cba44b44be3e202d20880e83eb0b212015d0141101c2636a401c263432c241c3d058d40507ca5e2a85c1a829540468a347fd188f4bd5c1d06188625e061e4e234040e3181802030bcbfc1f57f5741a59521c93ceb11008176c0823deb11270163911a98d37)
(br 230
(k 7 11 0x4d7f5bc4e1e370ddffc134483f20147e57cc9c0f34e88658981104c683cd40281f2c7e49cbdd4551a42c02422aa05251707f46a13824222fb4858081f54b03dc9c0c13a0822066e420b81607489a8161e83a9c6e0382c061ee60041e169101e16e7361559607c89a8030f7300c07b985cdc7a882489cc1c7e407b981e59cb3963)
(k 6 10 0x1b908fbbbc0bc1d0612a70fb06960bd41ee0f3488ca6c04ef376311c23a5818072f927bb191ad107b2788780a8326c6a025e5f24f727754d)))
(k 7 10 0x4c376300b1f10107b8dc3d40bd4afa2c6157a2ae1ea1785f06210471f97ab87fdc11ff43ea7fda46c1b1a5803213180187b909327d63a30c41ee7b0f5084c60f40600d5b1d180f634d0c4050bc1c3dc037b0f54ff27a7)))
(br 70
(br 170
(k 7 11 0x4180fc1403da96013058d4b832f520c3ec1a5abcbe4094bcc5f3ce096220a44ad21fe5f22e17c8272597c8b89112979affc19084b1743fc071c08a9e0c3b80aeb1c8d0be49fe42d202277d14ffaf75)
(k 7 12 0xea028302cdc2bdec1ee1ea752f3106752f320c068c934c41ee1eb4e3ff95e372f30dd0604fdb413736e0cbcc842f30dd35d43ea7f8190726cdcfcc011babcbe40dc0216352f53e8ea379b1fcaa052c8ba7bb18071900ee66200bd81673bd9b62e9e21b9784731b7a94af0222e01690ff002d2ea6d98cdc2f83bfd0f545))
(br 58
(br 186
(k 7 12 0x998ebc2f3778480574098a92c0a1881e62a05375f132ef7b658ba0f0ff18c4d071125e62e0789f68baea01417015f374f15f84e75004c0ccc7e5e6be6e5e3d81ea4dcb0035e4b1f7002be01c062a0f174be8901af09b96108047dda43fc63268030b099e4637b990b4063efda0ed8c7b0f575134130ec039b0b00c5e2d37b99035920681af65297c4c0c5f06c4c769b2d1f7373f3)
(br 170
(k 7 12 0x15d2f915e015d32c270047c4a6a12a6d96dfe04e4a6ad61eae00d92ab9792c0981cbe41703abae8483f5d0108e29005444a6a171f87e386a0317993dc1652c5cbe40080d7402bb869050d80c480a0305c772381c680517c74b5721004e397c4814e380ae9a2a91226a2f32700203079835477b6593978780090809c72f892bc89015d2f975)
(k 8 13 0xf07a9d4bcc01a357b03c89570f70f53f30124200a030f27752f3a7002af5f0be5e64d210be442079799120f0f50ff3bcef2f3006be4d0d203db2f3210be9eec66e26cec3f23c9a809e987f4d43f21e4d4fcdffc44c680f00aee882715189787a836209b8245a42cd40405828b8055dc1f9478907e52c3dc0c84052380c3901406e65e202c073602b9e98720b0380de4590280a01031763571b712178a2170c602061e4e00a43125d697545)))
(br 46
(br 250
(br 114
(k 6 9 0x2ae59ec96fc1ea07ad480e052b47f28fa3003ad41d48943d57c0f6024e835707d9b0e4793d9a92abb187b830f54b)
(br 162
(k 7 10 0x751547b03628ae044024e5e604f7c030093dfba80701d78dd8d740440b521fe0158c208fa7e110226a0ac7d6ae31e2af80f8481f088f60b2f30f64b7eea1e4e4b08eae122ae0260b227b2f32775892f)
(k 7 12 0x1f238f61311890120988c48031f1eccb13110f07e0c9c0ffa3ee1a021340e0d2c418412775009aba0c4e38798e01c16c603e381eea121ae0c840318e7a55090958a6fba8ea4e0d8ff1c043fd740120e048987e110280c4e381f090028e09890078a0fba878221f83270030dc5318274491c04470300d8c01c75700d472104d0103c5834b2fbf)))
(k 7 11 0x750f6195f0bd2c3107bd487a8750f1d6a46307aa58431202713571ec0889af9a6ba882032880e761ea0f43d8d740063e4e1e006ea4e378918d2cbd144b00193ab80a03834ba7001c7890047d63022470111c0c7d0fc190a59782607319d402c289a84c1cf71c047707d12020f818014f83215dbf))
(k 7 10 0xf2e81ef52d103dc0080a030f1fb4fb5f00f0f5a91b60097e87ac49125e098070f71ed3fc3d40f72f35fa70630fa94480f6300cb22c80d5c85740449d75120f2f45001c262201f2c240501c7892f002030443bf3b5ac908133841c242701c75dbf)))))
(br 164
(br 170
(k 8 14 0xe8c827a9ad685e4411401e1575d007ad00935070d0126a2f2201a2e44e3a4b1725a1f4cc1217120244e3a4b4486abc680f097dd9221743fd3e9fe1a4965b911f507fea3a901a11c369c018c97cd1a5808e7e6b66b5a005ac34039f9a685e440340607bbed009275d0de4e19e7a583312afc31a4200fc8283a6d4803b7a6a5842035ad5c26979bc219f5b9101eee4f808de9f07e1c7)
(br 176
(br 162
(br 132
(k 7 10 0xba00a3eba038157eec01bc8cd6e0280af2335f00af2bb1a01c543f01bc8cc170ab4c0652de3b844117902e0a663287656e9cd8073997a8c87f3fd0ac23a6c117299f02b0f4440336060fc121173410ad090f446349b00c67942c1ecd8067d19071d)
(br 108
(k 6 9 0xbb1a0b81c06de0016b0194ae96a03ddaf87f85501c68036f0f0037914c6829036f5d1bd7d5c0667d549f0cc19296f035b)
(br 84
(k 7 11 0x1f6ed9f1a2f83dbc011d02080c3f3c27a71f4be34018cb4c077903c060c828bb7819070189b1f5011d5703e0a7d0140b80aff8529e67d9f00af203f44f71705296f0fc120fc3ea16027d1d5b)
(k 7 13 0x1e3fb07e400858020f071901c0601b4c141e4f80cd97e8fe61dc154e0f0ff0147387a9ce5eaa38d5ba928d6a0d226065745c1403760770185dbc3c9c02d383c5e3fe03dbd7c4d86414d20b2120c82c693ae82e0701e9c021fd878eab9363281c0a3f201c64a77729d7cfcc0108bac008440a322a0320abaee5f201c554e011d5b91))))
(br 114
(k 7 11 0x768e55ff17aaddacf82352c0380d6ebeb43d56a04a526a130039b256ba33f303fe5fa0ffc8aa55e3783e9f07c7e0a5cf6dbca38ded4bbb26c072507fb4572d56e4407e8d6a1fe1fadd488e3f003c11f8068e5e7f6758472f1f511dff49c27d51a7e7f60ac0e7d3f1f55b0032b03e08ffa1f53fed4b1d)
(k 6 10 0x4dda5b09026ae1f2207d48ab011644c068081e0613cb0241e7d174b0061a4108efe0e6e2ecbf552126d4b75e3980346728baa9a3bb02f3e1d13e3f7ca0fb537a5)))
(br 182
(k 7 11 0xe6e10f5a501f52f39f07a8869c17c6852de098aa073b9f3840b83f4194f51db997c8728ffe36bdcfe65b1d0f500aa3ad97834998b23b294fb01c067e6de7283fcfe600f956c74851405c85bd4a25953a225908e82f53f094aa7a90ff12c4ba7ed0ba42014ec1cc14cc4c4103a39780ac7ec7f7ca1ff2fa537bb)
(br 192
(k 7 12 0xb8e87a91e1097c5c17c5cde94bcc03ff6621a7178ba7c1b87fcd113878b802ed8b908eda8ae07e55c26c3d55c040cc16cc4e3c2bd981d57210325f21ff8aebe3a1ea2e8a02f37a504e9cb4538755ca5114041d1784801028bf6461814cabeee178dd38982fa5378f0fa592f5281f57e343eaf8065e3feaf4e0195f058d0bba253c6884092f019058d5f574517bb)
(k 7 10 0xafc78fa0d17eb40087ac7d3807d1a334e5a5f200e322f8986f4a5a0dd5e015f1786f4a17d548925808921982aac4e9e3eec1ae9c1ff87aa2d682600c0e327e6b503206070644c6f765a108825482ad8049a6ec144c0ca5808011b08447014116ab65f05378f1d)))))
(br 176
(br 82
(br 132
(br 162
(k 7 12 0x560ebd311291f943052222fa3838091b2b402db26cacfc2dfc064442c0a9f8e60fcbfc3f1f9391143047114339a6c1cf469825cc1fb79a69e6819b07e1f88e98113d090a8fc873110083f156f4081ea38887e1aa38aa18ca080c838a8748fecfc8e0e5e0a594ac1f1991a7e0f807b514a1a3a581f7307c5c408163e1e627b8bd5ce6c441f0b84f12798aee43f3d9b0103)
(br 194
(k 7 11 0x72821cd044c1c87872026b7b054b9159f8a926cacfdbc0942a821e21044469cd9fd483d35b4e6cacbd435a387a23021043c41513606d6561eca1f9fc113d1e414dcb281822252543f11d3022f2651c8aa08391cc76cba61f9fc9b036b2b43)
(k 7 11 0x398e6ca087d6b635d4d1953760ac0e0fca080de4011ac45ee0401905cc41038980f0301a324f30643d05e40d0381a5ea4f30821e23f9581c3d9401905e43f868ca0791de5043c43f0f4d30aa088d4820bc8fc81dbfbc8695847190343f2fe078180f31f93d070520d7f09504073d7343b5)))
(br 84
(k 7 13 0x2d5761fbef9fcfec8d7fd2343ea419fd8758fec051401235be504d934fc7d56c07d4ffa067fda8399023b050c5cab130451f53f2381886018f8edc10f9f91c1c10cac0e1ff3fb1957f1b074e0511f8a48d7f1ab65581c7c34f68d306b21200f6a2300e321ecda2f285fcd97a83f2b22a798fa8080233c0426455700641cf186bf098d02b03273fb830f91)
(k 8 13 0x397808550aa8ed3592f156411ad644cb50741811329ae3606a42422b78ca454f305e2b4701c450e9c030cbba030f1194245fbaa0d025f81d483280774067a8a1e20e9c22801f2a297845e51f10120432919157eba0581caa5e0d66523156fe36a42437b29146e8accc03e08896a553f194a96b0894a1d3c8ad85a88c9c3c37848b6011f100e45270fe501f54f32c84804412c805743fb0940222ba8b24181270f9169)))
(br 70
(br 108
(k 7 10 0x44ad490dd943985994f3761244c279a4b2da821da968ccf34e245a47916e453fc15a7e25eab7df7e00d0c0b038390fd03a18a88639006013f088580300a38021e8a9f83d4311072cbc86e5b3345)
(br 132
(br 162
(k 7 11 0x30863f212cd9cc14018145c9580aad15433b608079b28fc872079b2cd83f205e5d688195088433b2b73d317fd03ce52038c1730fca086a088a45aa1928fc828b51f907e58205f38b81bc8833b92869410d807b503f4e75a0601852860b2a029bcfa0144779031ea1a580a058e46c4d97aa040c0401839f40b02839153d431119)
(k 7 9 0x1cc7324b28730b0e66595a48a594f3761cc4c77d493f643cb182922973650fe1e2a90067f432b79b500211790034a696500e261072c69b99520695e5949259403ca80e222085cd3432b79b581))
(k 8 12 0x14ec708a0a2280b497e8a512ae845e50163ba98f5204322afa0e9c9c052ba8a0a0bf51404655f8528b4eb611575a6440260b23061f4e67e21f9a402b6de18e7f522b4fc522561226a4325070fc522b4fc5225607013edf814bb82e663f3f10fcd2b60592192f5b4c181f99832029abcf284f30d5b6ef6f5b3f1033ca198a47d50722027d4500129771991a7e3b80fa949e4fd4fc66b61e4527ea029437f9238d83a74b)))
(br 58
(br 132
(br 186
(k 7 11 0xd80c7c00c7c9c035f0f006260186c2c1565a5003367e1f86c49656904adfe12f744b064040d6e7e604f2c13058cdd801858cd98520d80ccb9676bee05a2a030a6ec3ca9a5057ba5783c0c29198aaf819655057da4bc405692029945652d27708a962b3f04c057b335fd3)
(br 194
(br 226
(k 6 11 0x4102b989803c550ce6821a4d5720a1a97d25e45f0256ff60bbae88d359fa58032504a156ff3c878878be2dd75dca9a507714818f5ac1fd89cbfa064a150f305a65c882d35f3b692b65)
(k 7 13 0x397f50771e6398e4bfc731ace5fd5bcc657f707e45b6b03dcd5dd4651d21e865ea5c87f517f9c97a872398d6725fe07b2bab7884dbfab798bd4328d6875faaf222f83fc92afa583b65ef0be1501bc8159d92b287d9804aee3812690093f7255d25802999dc01a29f4fd2c56bf1a52856be1dc125f052770d80cfdf3e42b06c247d56c3c9ff4ae8208fc0772f23290cad03454be53f3))
(k 7 11 0x22b5483940de4250ab2d2c08029d8725e22a0186980e6ce6be0a66057a603bb0fa8122b0aaa69456e9815b9e9a7b834b997880fb9818b833033b02b9b6539ab74eed7ca400e2a7ad33f1ce730862a3f2d2821f83f191a87e3f2d20a0ae0d7a6ed7cfc01a5037945)))
(br 108
(br 186
(k 7 11 0x3c994157b0ccf31e65f806f2dfe008134914b295a6503d301665010380c15009944cec1481892d20a4f4062a0087700bd8aaa47900852ca17e8aadd2803790320696018362669859a6f601bc809a6ca1f807329d8d8071903155f3f30fad30b328ca698322a160222864f20e269140b01c1549791903bb)
(k 7 9 0x2ec5b25d38e5a58104db2c081579073d039c0a194e98ee038a8cc23838ade4ad34e6c56e9976d62e569e46b0ab9835470719290345006f20f8fd247385f4c065227b95c4db286b5a73d987d7705216020d79c296b0391bb0fbf))
(br 84
(br 114
(k 5 7 0x8e063f1dc7f9e119149c148feefb43be0846bb9fb94879cf3f5b)
(br 162
(k 7 10 0x1e4148080614a0817252b1f8780a010075a2180c64e617bb5f3f13942301de40f1724a0a2e0d38d25050f4061ee67e20024e5e5f2fc037917c5c3e455c02f285f0506b5adb07e1603c577809f88015f915b)
(k 8 12 0x6a1f9738120f2de383f2b90d49ee1a97ad69f880bb5ab817b90980e6a02a56054d426122080ee43fb6ee443d9e6649900fd03791932c4cfc4038099e2f095b04c0e010481fa071ac0c261e0380e021e47e424fcc03948fc6603b480cc89e41c0403892265fa1201c2b13491487941558a81fabf01c640997e8b9793f1cb03144b2ab104b37e03bcb487ddf6e29ca1cc4cfc43f3480413095b0267e22e5e7940cae5e40113915723)))
(br 204
(k 8 14 0x548b25d03ea6fc125642445a708a02be1ad5d8a04d5c8c3985c030355f71ac5cbf5dc7a5f2ae8a2184c3502ee6fc730b80a03194505609bfed02643bf22badd879385f914bf229fae82802e597826232286a6bbf5d0901b6387d5748d8a02117044529a75b045015f07957230792fd574508c2f91640aae8a4e1e35994f200abfb76263c82b0f008144c8c00549130acd4ed6b2fdbbbf00203f2aebe250579455d69)
(k 6 9 0x14ec50538b5211574450f02fd055d08c0a93a2afc3dd5a4014b2badd87d481309012ba0656f12fd270f7502e89b78848756f10fa923c7)))))
(br 226
(br 34
(br 108
(k 7 12 0x3ca048a1e000a78855aca594088a859e4653cd4d2801bc8c8010b329e694358fdf80600cfc03072cbc8016b0194a2ae8190440215a50b09203a500e054eca1650c0380c6715e40444e060e3304402030f4060e08acbc866008431f9073d699a2270329455f)
(k 8 13 0x5538279826b2125e3fe17833130cd169d7c07d15dc1f0116422828f84ae801653c80f05130b3221520aea1ac264576ff1c0f022f489cfc5d40909d164575a40286c4503054441e5e1f95206010921e2330f088130507e110b1240a088389e29784901bc996043f04ee929198183e330501419cd8180829a911455f03e0a7301c1ea1852271f0510cb705d369139938f81a2ae80f1fb0030f11fb5d12a1614b29e4c515a9a537))
(br 46
(br 114
(k 5 8 0x262a815146506581039e80d16bc9911644436df69b679834b)
(br 66
(k 6 10 0x106aa07fc3f060a1e83d25550f03fe0f43dd6ff1c550556f920f2edd645bc88048ce46ffb5060a7d4b03c4307d14237f700c2203a39fe82396965d37)
(k 7 11 0xbb5e4b3a8110828e02b4bc80a66be0147c028fbcae9b8ba208451f97719b1c3c32c3d7cba6e1e4caba1baf81f5d00616075f45af01eae2e9b802504aa1f237e1b9741943f4f332aa0467ecab018f84184a08650f1194540c3f2f152f3c1950c8b5e34882e50068b5e3702ade221df8b232aa81f915414591270f81)))
(k 7 12 0x4b03e4e122322480c7c9e04a913c4770ee075e4a578f939224500e6f8a979e1e0666c8fd4a7b52e9c1e6bfa40fed6526f534a0f445030f6381580d29b80f27e1f01ed418dc3491044661f373d0053733e94b2f)))
(br 46
(br 250
(br 114
(k 6 9 0x10c7fcbe1a68632918537e0a8a516456c0440e8c0307a9a6329ec862a10cd6520746b75e0cbce1ea1140c65e7230860619486520940de6668c01d0efc0745914b)
(k 8 13 0x1dd072204a3f221b5c887f875c71ae4435c887f84ae8963712c01472462a08bc886666e0cce4ca072a8790ff03af5f029775b258f2d20549c9613b4848d32901d78031910c820501bc9baea2834f1594226e4895a3c9ec441365c5af8120c115547fc1f5d0908f1c11013231556f7e4540c884ad8c52b08d6c1f006228aba6e489065c9b9188309194df141f8f2063337454b2f))
(k 7 11 0x41793293c88787932d78be8c370dd2c591a414018f5e4dc018a8594b165ade40bb580ca6bd7405d5ddcd21e8fdd2c14aeaa44f5e1e014965b9112cdcbd1435816a402964256e2f4bbf))
(k 7 11 0x10c92cb5e02974b621d49b81e1cc4c399b8bf5eca0732f4917c1cdde6d41e6bd6cafa90f35ebe2fa3811755f7e07d742f5b027915d6903f23d01ae9b81f80cb2f205dac2703295daf45))))))
(br 192
(br 170
(br 116
(k 7 12 0x208259248981c24037603804008c8343fc1384c0fd89c141c27010ffbb5d00e2f573a88d27236a6043c0102a82591252c1240f1eae19b78c481a0140449130541eed74240a574654b05faba57aa58ca51270903ab82306b78ba8788159096ee04aca4825693b8290b78ee028960e02008eaee81219f)
(k 8 12 0x1ff4190b143a00e3fe164063ff0601112825900e3feae24c18497800c6c185903f31eaf1a12ba07404a080cbe0c030340d092f574087dd86f177da5dc18eebb478655e34840939627778a0681a1211eae23d5eee34858b229637801911d04e020f75004c240f77da0a20b764ede05fbdade01cfc02488487faee280149eec250250527bb8d5d05fa1fe1798be44713a0d3ffae7cdb09d5c225444eaedbb309ffbb57916f2169))
(br 162
(k 7 11 0x5d80f03314144c5c1040a3f22f300a262c9040e2e83c147e55eee3c23268216f04eed5c04eee3c9a07e4421d07e6ee3d5e452c4f87534c503a69af828b8981f90043f7144d9f0429a3af604f141310ab8433e04b2e83e455dbc2104cf2ba04d7c3c3feec006343d42455c3d7c0049d22e557211d8f69)
(k 8 14 0x121b825771c8c0ff9bc08960ca168984ae885a41125e3626651120234c7fcd2892b25bd9be28be4c7007130ac02ca6f033e204814f8388205039bbc8a56914ad27e2102820379372d05d02370ed32377311b28de2f012048ac3f154ad2c71cc4902ede0a466e277603e049646885a47404ae8721e17ce45a6ea71a401ca41f90680efe22af611969be28084b4ded4085ec212d37231ddb)))
(k 7 11 0xcd211d39033db391680852c076ded778a04f150094acb021ef9715bc450440208e822381bc924474194b2c0cf81897d282f03446de560be967c8102e22472f0a9298102f72732fa50365bb4d))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, true), (112, false), (127, false), (133, false), (145, false), (121, false), (115, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x10040004100000000000000000000000000000000, 0x413002492090000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, true)]
    have hbits : (mask true fixed, mask false fixed) = (0xc0004100010000000000000000000000000000, 0x10411000410000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4.result

import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 5 of the center.
The branching certificates have 120412 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 174 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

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
def choices : Nat := 0x11308c341e0a0042a210e7c87612050c849e60e0204c29020ac060610843ee00ff7ec11fc337a8320c21128bdbef17c078341b76b8c4e1611bdc562d7b3adf4f07787c30260e0899a2914399cee5102988add1abc8fca0773b1f8e8750a87e9043091d23b7a385a4381bb54622c6cb69b6306738068de55125aed16321dc456299f47232618f46c822223db04121988f273540e89cc75f9f07c9c722c9a6bb26b40a0996a0b8e43c27919025a2b995b84830a558276641313a6857154d8986b324b6605d2b59440622f0945d5a908bccb5812d3c5928b3142b660160ea6649add726467af4a8a2339dcd2b12e2e0deb44bb157c4755a0d846d3f9c4a4a34d9ad52af5297cc6b3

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
theorem closed0 : ClosedState (140 - 6) 279 (0x44002104000000000000000000000000000000, 0x2001000010000000000000000000000000000) :=
  (br 160
(br 114
(br 124
(br 80
(k 8 12 0x8de7176904eaa292f193bcf6210ca5e850248e004fc4a22420bea72da1c8d8a12123071d002ca06444745ccc20dac32d20c8ca4ef61a035a45087c9420e0460ed3d272142465e60d68eaacee2239c4f70a1387c509f9441c950078f0b0147211a44c9887c52b62987c64c157173700e87ea16a404090b4441891a3ad80fd3b054c64219e88653450b47f23310245ace299085f50fd42d49385f56d335440ec28421d37230703)
(br 90
(k 7 12 0x233747931de0d88dae42660bc3f0891c84cc7423564cc5c3899c57348bd28723491c5dfc466e10a8f52060227c52b694446423a4281851670722ab58847c3a466e0e0f7473a388079901dc48cdc56aa46ca20437732a9230327)
(k 8 12 0x1ec2c513909e140d0741f238cd0a6eb29711a11838681b839180e423ad2d60c9a52e10a5d45279d214850bc6807512142eda17b84715428841c8e640f91c8c6b2bc28326b00e3a038fabd2b89b932a91c40389c8ea6140c3c42b9464f3a01c746471047335a064c88d10e69ac10bdd6a384535c427e0200a3821190fec4202222b4b2011b07eaa466691b5ada0e3a0d2b2210117332f)))
(br 76
(br 166
(k 6 9 0x3d22b780e4d6d08a3607c65b47e41b25db6a400e665e19cdd35b44d6f990b4390bb682edf7e17c161c83c78075f228071d396d0d21607c5c5140f89fd14d2075f6f83)
(br 194
(k 7 13 0x70028a198dc1a0ede6d00f5e3f20593a976da927423c984ea39157c9cbb010ce7e6bb07ad06e0d0708a475f1146a3707010f30960213ba827171f735503f260f8c837350dc323a0f8568799fd1684341f0471109cc07cd11c472297b97c0d07ad83)
(br 176
(k 7 12 0x2a80349dba01554b0344e0103e078b551d1fd074551f10749a832fbcd0aa3fa2fba50641ea3ad80ef187c5bc21a387c554040bc04743780983926e0e1e61c6074be6b442f1d2aac485f60092c3a0eaab79781391f0cbec1140e4759ad0dc3ad63d8343a37e903401370e9b25d59c36f837f)
(k 8 13 0x2c75af3f5bf08f2fb398f83237402662e39832fa6e00a5858457f39baaa968dd07c02b21d4f700e01d9c053df340323b2a621f3241c03ab47c426aa7355afe6023fa1785c11cbd9c2efe6a52fb0111f1010111f101850111f1010c9780c988663e3a004c43e6e2ee608a071d116d424268b92c4d1789a19171d3108b0a0c97babfb683db538c6086f0103dff1c7887982fe32bd36c905eda6f0104d376f0b1f1cd137c6b5a52fc0bb57351))))
(br 88
(br 180
(k 8 14 0x1b86c9f9bd086e0b27e063745eb1426e0b22125188427f5a4fb035d03f093d884368c02404341bca8b811d0ca8eb48ae0dd14370f5eb08a6eca0681ea6f4613ee5c390b8d64fb23375d0161a0de54741bca8bb49ba1701f15f5395cfa4ba1a923e60c849176881ea1a0fc240d641703d4344903e51bb2e7286823cd0c8a61206ba0240c76a41d00f940fa919cdad9a1cc0c32ca1cfa40bb9b2a492e19012730d808095d3f03ad2f)
(k 7 14 0xe8e606b1f101eb03d472df6466e228e57d40e97d434732d57d4466f320186428e84bea1a03e501c85f94342a9210cb85f509035d02a174903d65c5a9e81ac809025146204a38120e063b52da032cab21d092bebb63443a031b00ce91feab5746556ac832bea0380c75b6a4398740fa9f8d13f6f5f503992f))
(br 70
(k 7 10 0x78f3799032d201e3cdecc2e82a6e59573da4803b752e5c01d64354b97a1009190bac82f0a9352036a4370cd987b2f1548852f1046421ac2d480c48dd0bab9ec0baca16a524a40d9b92f5201cdc0bcbd4d0807330c8320d9441cdecc0d43b0a37078905935068b28ebe05ca5cc0b94a88377117c230a171b49c1)
(br 64
(br 92
(k 7 11 0x8411dbe7406b40f503d4baf62e8182af1ab8ae064f95c64459dd1751baae6e909ec45ab80f4400a38424f0a138ca580200e8a0c0c574ae033a031f58207191d19e1381c6e6c374229093e796d78032a65c040e0ba4865b419018034512e4eba07ad24817990bb5ae3837f6f5f5)
(k 7 11 0x230f14b80f13dafaa48beaa103b0aa117d43c40c2fa878cb8178549a96d03c44b8dc1e84190621f0583a0f1e02e62dafe6f66258fe6e938211e142b9b85f50311cde142b9b885215d976b057cd08f0deecc351765c8b56bd8fe5a8076fc32337a183))
(k 7 12 0x3f25ee9f09f6070a2bcb8418276f13295c03b68a476a6140c33c182f826e6082c819395e0deecc00ea657114475b03ace88183a0105c671fd6ac8ae038e87e81088e885c0701c447614dd0ad592511c7404751488e3ab6f66628c9c008e88e4f0a2be8ce80bf1ab9ec0703d40607a80ea564dd4b21972f))))))
(br 104
(br 92
(br 108
(k 6 9 0x6fa84076b46c52d606c7d40e81d07011b2ff1dc471b9b0741be11b8941d8b23aab881ea4e80d1477c1042061d606a1011d07002a2006b2029d1b4713)
(br 180
(k 7 11 0x330052f44015a404115641159784947d228099ca8e8970112f2605bb8ae4b9080867c24a0f66609b95ae06167fba06c3ee5d825263fa2d8043ceb40056c3cc079808d8025b1f716c014b1fda500b3f03126ca962616c04819f90817ba12c063626c941f14e858fb92601848fe80c8813488184cd6c2942650fd02d65ad7b33e147)
(br 204
(k 8 13 0x3742c431f14dba51c5ba87e4b0c80e3a0202543470b0064eea09c944208cd11b89e4c1d647c01939260b4711c3f1d07011b06e02259141ea04c964a7093dc051c2c0ff83a4a6284d3c784460047fc4ee63eee6292c24ac90ca61ff93c49fa023e1c68468c6e59247f39b29a21d1a2ae8ddd24482067eaea5a0e83a24a8c9c1d47590663a0ec583a098263a8d4b470112c753fdd04eb26eba9ba96238e92af89345219260208e3ef5a0968e3ef4a912d03a66064052c821373cf)
(k 8 14 0x49ac04d6b288c6577c51c2a22332c0e80d05946ebc0e8d896be03ab23e8f494030ae65710143b4a96023670a45de6c07484750f8248ab2375f520884280a595a66ee5104bad03a6603e162a898a03d691d7cc813244471248e7e25dd83a0f52592d29681ea4b09b9cd88a3d0a7762385a880300ea492b213928d865ad07cc01acb8a496d7e78098fa80e45af5103b221289bb83d2fb3faf83e10c2c255f4711a9603111bc1))))
(br 99
(br 124
(k 8 13 0x23804143f408f22ee516f716aee517185e3990a4ad0b35aee660249c0e09d54b43f50e63ea4f55fd492273557716ca5059438827f9395e3f66423bb8a61480a8f1c28ca008a40751990a20e15c0b21514783e11315dae03d69a603908d3a7098482857471c4264f0b961dc25167840a1680a2b04440117e02ee0e9180090888023aa20e0c5dc3621495145fa88382331a327084070491e253f532884d304d6ac88507e8e84a0b210147a1)
(br 100
(k 7 10 0x10a3ad62a5dc5a549bea93fd0ddac8c261347fbbe01d55c409c8f4ea63c4290856f52710073311c0fa63ad613ada10045514bb83acf04eea10d1c7554008fd5cca4b42c8daa41bcf07f4a424074a5341d5704e63a3ab83f5674c772a9fc26268bc44d3f5733765)
(br 108
(k 6 10 0x85e304523c2acd69ca39615bdc72c2d6b590a2b565be922b8beb0ad611c47b501dd6172dc4388ae594e97b853d206d441c2c90a74e95747e1059ad09e74ae8a070033a57478513)
(k 8 15 0x10a11d09a68501f73f752d9100d80c297c84507406173c4c5b658216b5c6cb32eb808024953fc868eb6261ae7e690e6268f969a01b2123f189895ad1cd1415404b35a0fb9544d1e642cd6a84551365e11435a0fd0855a42a9c0d88c0795ac0d88e3fa0397223742486a8c279439bb81fd651cf2c25643a9b5201f7700929ae093f374028f220868eb6329dc11c7ddfc57e32cd9288e120227be520221f06c2c3ce3cee1283aee3a84a1636fe0757cee29910120b051441c18825848a117713c1))))
(br 169
(br 108
(k 7 13 0x6f320646ed2d6428de84a10213506b484721056b65e289d0d657eb038368e6f426983d46eb22486b3747050bea92f6e2035c6b20881b11c11c6368e0a7b17d437028191f06d1c878da6341c257374707aac8239b834853a1aabd0982477b13)
(br 180
(k 7 12 0x4b198013334848688a4bd112c01a3351c21a249c21ecd77da4943d99924fc3d46e84a3fa439313fc3fa39a1bb8dd572489109e58c2420a50925969a7e0267e1f14d83cc6c4d81e65a09cf0146ec23ee067927b7f1024fc86e60147fce6093d90409911fd010b22c81fb424201fd21e3df8533e147)
(k 8 13 0x54ba94c84bd112cd47b1287a8860112cb4e14884ddcdd008da38009bb2e8c7b01ebd66506d1d64cc470028e0a9607a8326e23a5b4c6aa8aa0152ea46919821009a821d15902a5b299e2d544238d52c6e13770354ba923bf04b257f01c6c00c5919dd56850404ff2105470423e1fae5812593d8166434cc509b8441dc041cd4009b8770105474bc5037a51fd04dcc0951dfd7c068f85902a58888625471b07e120d43f054b110fc434b4777c1)))
(br 176
(k 8 12 0x1fc7b47529906f460e99800bf8383e3fb241e603162b45e6b2050ce0a028e96aa1fd5e169fefd94074054b1ba384b0e8fec5b2aa86952ac8743fc6a2c29d655435eb0f402434a97528228c243e1d08aa31b07554041e83e29b0125dd03fa048dd29c2133d01ff9b1b2a80a39483a0eac84b8d07f4374a130d07c3b1625809591bd1a3875a30947e7bbb8213e21428db585900e589f1d004ddadc44581d54362fa88ecb593d1a41d1b838e32fb0da380c688e974280e47511383)
(br 183
(br 71
(k 7 12 0x14a7d8bea55037140129a318241590051ac10aeca00d0a08e87b4890404154077f84a44a8941103808e93e02e582207990dc5331ac8f0d847375571002071b2fac690a12804cc4a8044a665eeb709c8e110f901b4709d308c235107c510a2f19f04f3a8e0f50dc6aae214d4970d071383)
(br 78
(k 6 11 0x6c0ed293e2949d6644260dc6aa8378211856acb9c689f9d138309a7e0eb764c07d46c3fb22130129001331d0470f9038082825e34160c698294a2307330dc5)
(k 7 11 0x4c80ed4d0a0813285073c4fb07abaaa80699cc8038e998d6871401ebc118f51315dc07088de08a55911c47256e9a235539309599509992784470fd874079b987f49404a46b2b4f7be069ef14110478e3406a88992f9868d5ec039aab88f3a270617d59e4fb4fa84935e3a93ed3e51d09255449c107f770d88c7d4018f06c7f8fc10dde1098d81f8b23558371)))
(br 190
(k 7 12 0x1880686fea427c52a9ba01290350771005ac2b8389c183112efea40701c7f143481c7d54498fc7c06f1602971a8fb4a8ca47100f8ad61441c4e0c84348f81c34c35464e1ae7e0e3b8a6e80434f1434c5098e83c19ba6e8f8dd1f6929cb)
(k 8 13 0x4c3a198933d948fd8751c0e020052cdd00b9ba813be84e7aea20da68e0eb486b4616be841a38d9e8484e037151c4b113112782088041123b888e270604e85073c075a5461204807741ff1cc3e2218fbe49926200a0c48808fe84a3948022d1ba363e09e7a341b2388ee207a93a8e270604dcc1d513b83e378213e22270f8683b88998e8211669c1f9f33024021a8f8a0672a3a1352f2213dd2b49a03ceb44d2f709a010d5387ed29267703ea361f72747f4064483134729cb25)))))))
(br 124
(br 108
(br 147
(br 182
(k 7 10 0x454982c07326121f20422b1e160a16b5ab2150342a3384c0cc49c0c44c0c050685f081b3910407c90898a8c71f5369181a160e0340a16023ad39590ce720b118287c8ce0b11838ce1c87c84662094843ee670b0301)
(br 180
(k 6 9 0x18f424613083a6119bb58460b26215ac2605ff024bc4947dc5ff04a067b2f11b1f5cbe106eb2349ec342342b2c1407988cff43df084c1e6231f52107b21cb084f766130301)
(k 7 10 0x5b50b450370285f080a1c9b83b38392ff19c14390fe8441c4504c0f84242182cbdc399b02c1c0f1074139613030101f2433707b05430b24c0e3e0eb1c05430064e4a6210a1e20a5900c1a4a043420f1085acdc74048c4f8146e72708183369a288213150f40e06120f6262a7080a7a066208c1c219381dc2063e2284672085c27bb3078862591303016d)))
(br 151
(k 8 13 0xc43e042676d11d9801230f10302b3e0a828d3411bf5be8031f0721cd3d4260fabf92bb813031cb683ea7f0991988018998a8ae801575b93a4e81ab2159f0141d009bab87c871088e2cd419fd307b2307f4673f8fa9865f6da51b31cc732328e58e623007ac255d0f106225119b47d45af0862c7bb02be6df98b9825444c0d1400c6e7e17d457370f9312301a8a0dd140f109819f84662014f54272da36f7d42bb176071e2847d5b6460849f590334c8d590d3d5107)
(br 163
(k 8 12 0x310380e060c4311f57f45334e4070a80302838580e8a005142282859f8120127c07c24a004838fab5bf9c8d8621c84872021a8142c4fb58188faa28011f539a17f00612260142c0b3100c9785dc2292e05070103a354f83e991802e11c205315d0170405015a62744c0f851404e5c8d6584d64340689964b3d31643c405b09761f22c808130dc72103167ca668788976bdd824840b8d050751)
(br 131
(k 7 12 0x1a404e41a404e4091b4c516541306f420ddda081318bb82fb3fd983c426da6581e2133f1b0820089dda881800a85fddca16d1967e602dda846ce41900f1010fd5f56980aa1d70573910b58ae21a101f33f210f1372307)
(k 7 12 0x18053334c582609a8822a788e5ad9610898d813036d07011909f85080ac9c8383927c26421cc683868ee1f83818f80c98ae832d20306218c5b480857002d21f2d301a9a28063e07fc2c95c05fc22c089bb81fd1c8480f117a9842c044109a28d8030f8a8c91f3907fc57c9456d0dbcd411144d443701e257109b80857851b86ed7d345230735)))))
(br 90
(br 105
(br 147
(k 8 13 0x2cfe02e65be463f9a6460484216094c5fc1697b83e421d323776b127922d254c416ae03d919b85dac743388cdc469ff5c5c06b232f781e6230ee2911eb8fe8db1b3b8db3923810fc12454ff2101067119b80b1c288248454390846b37231d0729407e843af5b660025ef4a00f5eb6640fc8b88a390597b8720f1a0a429b677288b48400d4a21251f72890aef32086163436c52425ee17ba359c220280229210fd2fe1)
(k 7 9 0xe6946c61008fc8c1c011703701709880208724cfc28a1b43655410da1b39670dc7e00ed8d73f5523071d0248d1702c467fd708a42108b88bae022280f84d3228a3820a1093e07c9ae02423a59816398d050711))
(k 7 12 0x1e221230706ef60421231374703112a2f086e14409ab76c6c24844b8898e6147d3070c421250264a1b98d18620e1a67b7f0998826128e4e062a0071113f081842839a803313a806ce2145b4c194d4c4ea1a88406149d04118380048ce41c7c070150c028e1d462f61b4ea017f004850401c535d317f004848c008282107156727374b))
(br 100
(br 60
(k 7 10 0x680f139e6805bb878e9826039dc3c4240772822938120e3669a15dd943409848c8180e4f8468b039a8f80e028d80ba62200c04ee0081a75d323007768b04e15449c05bb8215b029480d0751065857701474b)
(br 48
(k 6 9 0x1382e3d0f82347291653e0e0b8c82147005162eae6602337071f014052d69888a75b0055c0a8e00867396d2fd4419404e45e5a27e946ed323274b)
(br 180
(k 5 7 0xb88a3a1cdac6710aba39988e960c44a090c4868eb61903)
(k 8 11 0x8a2580c04ee0bc42664b2ece64b036d00c429992c2703819fa87f39002720312c06e62580dfcfd4b46f8181f3321485bb4b1cc0f1bb033f577bf01cea01ccc07030928c1a9c8387f272ec1c0c042712cbc2e138181201392d024239c85ccc0d0887c39014b07f4371f07f404298c8490a0f12bab408929eaecfd40ddf6c270d43a2286838960301074ea0e8082f331cc0c7db4005cc2c271984e063e5a0964e1ba381c0400a3858a63997987273371f7755))))
(br 92
(br 105
(k 8 10 0x7500f58022e2cc37013119c09210423767653f0cfc201450ce3f30fc046c1ae7f5aaada35cfd96460e3a043960fd4b5976c1f9846c464683f0fdcd6d03a210fd3ded8fc80e771180a076d99110dbc614b280b76024742f78d00137676519d2a07e80908caf7d619596a55901fa173ded8365291aa80ef81d008280e7080908652d0a4aa21e17b07f6d990ee010b05a5ee3e07558dad47)
(k 6 10 0xf66e3bc259f310480a5701192381107c12b60704f33c22388e996d051501d6603e5829b365190300e471381803ba8040a4e321a54c2107002327b1559c9c0147374b))
(k 0 0 0x0)))))
(br 129
(br 147
(br 107
(k 6 12 0x376b8d2493254b68131ce640621f7ca5d1b9184e84bc4a53417d2402aa0a6840a258a40181492d0521604b68372fb5f1749403016b41)
(k 8 13 0x2c08128582417934b41202520942c03033a0032057ec2c150c029786ef7816440571490067b591dc1504052c0d653be06d6b377f16802371b42490841fa1ac6bcd297b03e20237402d6f66e5e2cca40dc0564b4dd03937811480b5a09983709a2837455f1244240a2841810505302136050c15ca534609ddc49b422495d043ecdc2c3d814213d87d8439252019242d058105e4628535ec042de6d71a11307135bbd0a09b988294d489044d08414138d8189850a0f28178d089ce871a121370915))
(br 151
(k 8 11 0x548c8ddb5342aa34de8467000bfb8a5d48cf7112202abbe920022e84ce812322c8a8d8a101b384cf6018c9b8a65d14dec1c45a62a6061edc467099b83d0519014b2f02ab201a4409191420359151b1159e0aa0686729f17cfc0900c5807d9b50ca6fe27d80989b816b3e7812f3b3af8f61fdb4d4169a9293e5d3d8bb2d0353310068535234032559072362d07f651f17105014b41)
(k 8 12 0x1ddac5a1b8d09d08a96d14a680e46c1fac2a17426360b5d452a6068206e0f4237e443fb78beadae2920282901a9a48060e820dc1b1489d080a40d4ddc0a074100371df1ad22520a40d052424234341544f7c0b8d37a1152e29212e34121480929035302403509b83a0809a8050bc820266469040a4fdd4290b4d0d091a96f812823607b1294efc881237416b0bea6a4b7149dd)))
(br 149
(br 147
(br 108
(k 7 11 0x6e140c7b00c4c04c7404bc4134999c0da287ea21604e3cfe621b80b8ab801813a6b23f9bb8a480246dc41485d3ce817a606dc4dc0ed984ca229085e3b30272c0b131b03e1059a73308253a620812260246ca715c4ca7840c6719e3ee8611424ce36048c5b4570ccae5ee02dbc26670301376b)
(k 8 12 0x529a05a085e0582087d9b989221320813295b09150c710948252903e5dc54410a5374c3d1c2524ab212095c2521f8241f625770bd10300412174a436b89b8161c483a612b22a920bc04122368400dec6cbc82b20e634090d6621080bd97809032b86797b88685ad04740e63684011086d6b673d9780157248624333db4a10180b5a09b80dc2f7f84df4905ab62d9ae9406cb4aa5e26be12f06db0809245511ad96823a16b412933))
(br 99
(k 8 11 0xe85e088750594095d00b808d87eea221057617730eb767e1486c9424f4013c1e183104cc7437082322e021480c97a0c6b412fb04a33823a126229825696084922412744cd4012b292360d9b41b3f751115c160c94892bea025046b93674f7a2b22e10c2e30494c1310919012bacd062ba2604a08d30904cc7860c779c70c18368ad480221005c2b27089c18d84159170821241898a441b884c3124a09b9a8411ec4b848c44f860c0d65ecfc241331d45)
(k 8 11 0x4169d100dc26f6ae8a6a0d619393109f97026d26ed64bb4f8441098f6372f106f92d670872313769b8aba28ec18088c5c45d0f90c4529a0bab2d322002aeb21b974c4645c3d0dcc415decdd14d5243a84a179f8483ec6d09041ae6df4bc07441cc68d63983208220100392048c821250dc05acc46b033d65e210564416b0cb29f9782f20ab8b283062592f12fe1029e125046314fd016b451d33)))
(br 119
(br 108
(br 64
(k 8 13 0x16734415d1041c69ac97d524010f85f51193988ef824503682a10721046931f1e86c19c115d140dd64748503070030d84ac8dcbea925fa15da60e189144fa0838e8a1073700a0e59a4afab0824ce52c228b0108525030903d496c10deb28a161749c24938452cbea1d31006b2a10b2574280a5869ae848850b2c95c046c6f5f50dc0dfad6462821bd08e83bf8197b14c620602c03ae6b2ba286bd09095c57030713)
(br 74
(k 8 11 0x5f50040e36070a0381d07233706e690b06e1a11858d0020601a28e5034907f59eb143d601ac8d8360091c0859031d07054d30300fcb0a1ba841f22ca5650a42ba07c011deb17614e50303f260f8741c3108e2c0485a5044508485758788381542ae8375f32e90a109bf583a08a64286e85772ba280be52b8ae7e1095cc41c0c3700407dce6123e17d61b818a68d02403ca57856913)
(k 8 11 0xd24503a880e4501c2ddc4c03a0f42821ce770b6915d146d1197c0595cfc509095cc5bc1c4c1640a855f00e696f0b8d00b771f51145f076f13e37f0961da96688b1f348ee8b4500611909ba2d020e2602dfd9a34914810713e35506f5492a56621070f100a2083d985d01059ad1ea083878e6885078d06f809fdc2da40b00c04ae8a15c3ab21516484ad031ca465f6f52142a59818160321e307131b)))
(br 102
(br 64
(k 7 11 0x2d5911037d920ac8f882e17b0dc13cba477c07410312d4b11182006123682b207895cdc7cbcc018ee02aa1fa87e4039baaa096a18b697c22858de0bf8d3076e81e257306ccdcbea2a906058403e0359091b1a6b2aa1452c1f2e8221f591bc103e3f8021fa51b59165ca0f14b0fe121c954060400c3ed6b2b308a1f11f50f15f56da9)
(br 100
(k 8 11 0xa5150b82e84d481bfb893398f8179ef819a42d540fc582d2230813534a722f95edb390d3165253881ebb70f4a9eb01acb28b21e20a4e6cdbd46c2940896fe25b7c8293106222961bcd2c36291f2f301f011729b49682a0382a3e5e600c274c1f0061fa95f07cca53f51cc730945807a75236b202ce40fd5fc240e0407da7ac2a699cc0ca45f1c9d63e1ffac1c0ff585da4e503376b)
(k 6 9 0x362f4b661f300116d281f1b91550b27bd91ed740046d54690a87b1f73929a56bdf02caf8e42b4a13e72b329911b17d4e52912211d3a56ba9)))
(br 90
(k 7 12 0x4283f6a454ef8525e22603823678384b9b83aaef86f82e21b844161b8081194a9ad89c2a55ab21dd3026361203c4d6e235989b83a08187b5284d1a1a09800aa83b05c51a6e4296c1b5fc5a624e07cd95f9893ae8425b690dc9321000b1efcc5dcda0f80554bc446bf83e01217107414b)
(k 8 14 0x78827038d8983a731b407058d8a4250a1382c058d83e9b585d8506c4c0f4bc53fcd66983f59b52b2012b21600a9836d307d1001eb6b0c49c1b2a8d7d60e6eca0600701e4c84fe7200eff4a135f5d00c8f836034a42d20f80418938aaa62fc5ae9160b0f8268d0169126360062d541ea40b0da020b09c0ebefe22c8693010f82c0b49838d80b22c1c040711693213484ce65e22cb88faa8aa3f9c81f552fb0c4160297981f189386486fc19692d654b41))))
(br 109
(br 151
(k 7 11 0x168dce5041d6026e03c47e401404e594b5041b16802aa0ca5a3a057d0397a58072f03a1309086536537410306ca52d0391b5f5a90032c92cb4cf006db52bea009bb89784b2d0e45a034b3d6366e82920152c062585f521235fc5f13315d02fc6aeac88d5d053d83)
(br 163
(k 7 10 0x1060e024e41d17330fb4e054b0c407810152c0c7527c2ed60bc689f25e10943912be8036d813a849e9068d00a96833040f842c150585c0ba08c11d2f3300a1630635c25e9667821b284a08e6248420e5e0f42506a582060fb4e96330396e4683829c20841c4c0e0c6c074cc014e5952c25b281a083a031952cbc0b85e606822f492d)
(k 7 12 0x5e96188180806170aaee0b8242a9f9b948584b0bd25cc499d2d1f02f3f2112c1403124342401324121a00811aca3c0406887ad82367e6e3e0eb83373f20c033f309104385652c0670999782597a0d7d4140213feb2f33018593f1880f12c9f8c7ae0cdc3f309011d07)))
(br 99
(br 184
(br 100
(k 8 14 0x2e93a58b29ac307885e22f911dc47f0a48f0c4f5148be44b71ad0a4ee1f8d81d55076fc52463a875fdae840db78ee9ea1c87f39ba87418bf9dd3d47f3bc09fa82592bf83a81731fc4a1d3b9fa84a72df77e0becd173750e86f3c004a64e967503f9fb390d1c75542d8fb9dcbf3b97e02e652ca20444814706ece4e61852812f920429979ae842827ac7f3d3f559650d0a5022a8a77e440088605674718e052f3338885567274b49)
(k 7 11 0x372da45f87d4047e8a01647420a9743984ace5a3a69421fd5522920e816313f50361231db03b928fce7a2ca49294ddf1c7224d11f342388edfc614f45943fd176b525c423e693449913f500b00a3a5874489c3a28aeaaa6880899c04b66601e68a025bd1cd16c93239e488e126b28fd8128fa80b85149201e6b79a0072c772df1c881b244f63ef9604ba2911f76be147292f))
(br 169
(br 194
(k 7 12 0x20c14a0f763dc83012027f41077a9050a7763dd240077c82004ff3dbcaa00949966b6682c9fb7b89be82274043ff1fbb89c1a2877679577c770378492034fc069f849dd34a477025c24a1b82404bc00c28dd9ae110a09017089c1a3822aa978131b97a0f8c477710552cf10421138309070773f1dc7e4a220b29213b51294217f084a0d137747c1)
(br 204
(k 7 9 0x10c0200a5802eb9e08efe4abe2396c37071064137015a9188e4911c23398fd894043584e0c2103fa8e4a5fc252215c4821076ae21311d04dc128b28601474b02f501692452441472977)
(br 214
(k 6 10 0x4d126fc68a6cc8239c66b372faccb7978ee3bdf84677a941012b8d096a26ef8206e5eb3cd17d41bd66cf0c7717d5bd25c5c60beb9a2cb8c286f5941374ddac2300ebeade771383)
(k 7 11 0x2902901ad6f05226ee5e14b8403a896aee270616b071e5abb902b504892bea776f05f56f2f31c466f411dc51008011359c79dcde0c5abbe08fab884141bb84620a0ddcdc4191c097d41dcfd4c3747df84ee4a1ca59251f73b86e4602524780051ca47ddbc41bf89077e295a9197f8828f2f8beade1cc240251dbce6025260a0c41899b8437329773ff6b))))
(br 108
(br 64
(k 6 12 0x12ea026cc376b590e8b22125c3e4a60e9887b591883a0c44a4e1bb590cb8fdae8267f14c5f5316f2aa280975164dc255f549037895c4cc4741c0f6b29d431b00759e11d47)
(br 82
(k 7 11 0xad5495c079715aa959432a4038b28fbe42d4aab7a80e384751c470395c450383a8e1f211c750c271763707138e98bf88e072b89d47431b2f10432e53189a46f3b9543618bfa28311d0710a099d38412855947e314c0beb65c7ecd21b845ba1187c4e6a68a1b8373f188e83833f84743f4ae42843c20959476b)
(k 7 11 0x4b90f1d987b04266594bd68de58ce2103f475ac29709c671974114503d9bf8f6149290a37e355114970719c7b1ff19cf6868e360aec22bd48229f70a2b8072f01cbb66432ed79a30c4bbac6f36cc6f1bc6c11d644b9aabbe0b24a1d7325c97690a5642437794a4dd1b850b28e31084311deb376b41)))
(k 8 12 0x1886a3a6829e881ad1e10344e841d23b441d0d86a689635c8a4835c8a494d48464881fddb67b89ff80729e886f42497f039889e81f6d9e364884ea1a38d94829ebe88dc264948aaef9ca7117409479d0dd2c3db58039082aa3b39bf1e699845590aeebba084ee0959071c422b5b9a9e8978664b12874299d554361d44aaa1bcd7315496290b23fe431b154521b0152d7dc13ac84e1a4a0d8a5dc5d838ec28b21accd7dc53770d68e3a6e408cf3d038d9021f8db688e53290941))))
(br 108
(k 7 11 0xf1a960bf8e1980c58230046cfc1cdc1f48a221f2341c6c3480b846391436120e5e2039a403f2a347dac343d9b91a1a1ea0286b04d1a361a1f21fe4c7a510fa1237ba0e16934c1c3ecdc690debc4ce7b054302b8ccfe743ef086d39280946868ce19ce84a1047f425f69c8d7b1ecce2301e22113e3048aa1b8d370147)
(br 102
(k 7 11 0x1b4700f51b410d0a777474b1ba664b1661b0e67ead63e824b504208dd48697e82d12c14442e0142e5ad3708dd1d9c0f51051ca90d2441a2ed204a8ee21c5bf7c12eb43f2e25e0df472dbf1bd55041eb4d1c9621411d3410da97f)
(k 8 11 0x8e6937083421a0e3428e1a53423b8934dc4711d5cd283a20b634821a9f601c03e38f8ee1a45aab1a03a2538151ca94680e05410d4b00022e6f4bbe0aa1e25ee0d8b4442a969ae0f16b178da105c358f86be510a38a10117371acca31c464257cd06b175f98dd108ec12f111d82d6f65e1b8090dad0456c22e89ba3e038083f8096a3ab8521b0523ee770fd46e4400e78a4aa109fab98d10fec346e7eafe0da94169fabf80680554bc4373f523a16b4133)))))))))))
(br 166
(br 108
(br 124
(br 196
(k 7 10 0x3e81c0484d2078d6359ac28076624d141d078041c15c40788a4f8613878bd83b039a42c3a2701d0e1e32438313b038670e06438783dbfccacc0a0199a28889701c0c8f07d8ccef0c088040127e509e643c44503a5c0a0883ccc1d696b23)
(br 188
(k 7 12 0x2cf340315b321f3230f103215118fb5866088280f1010141e22a1666eb29f029c88fb30307057990500e991fd0047c6cc7b01eb51a08b599a2800b5918009b81f19356b3903f6606d27fa618f64e815c5142281cd44f0a00e3a3513e1800868d7adace40f9a80a2227150277b2cc6633860871c575981f11fe1c37104457064cc0ae167cd033b)
(k 7 12 0xc808787b8d6361a5ac8c0f1067330f0021b8246a0e72360088510998391b5cd8761146c930146e0e461e201e32111b1a48a058391b5d7803c41c0c7403c41c0c443e8ae2107010063e99814ec599b8660a0ece11805670f67786670e1f1e30c01e18050f11d697c91e7fb660741ece1c83c64002d26aa6498043c8dac39033863fa709ac8c01e181087f187b0fc31fd8f3b29)))
(br 64
(br 196
(k 8 12 0x2cc461639bb730e0380f57d2141ee47b0c8851fb0331010b30e3d96409a14c40c06642f3d8921a83ec8252700c5e02ba0389c3701cd4310301850b2164dcf7b26ec2c380998819649d8501998f71f409072288b04c1cd41e01814b91fc95749cf4070183c1ea160167e061b81eedb043667e060c82838087d83a0b0dc277bab114921140f0a3fe176744c491fd15ecd42b85874070f1993018ae8c8fd86efa1b8b36b038795)
(br 188
(k 7 12 0xf6926a19038927d03f2962079300e6a0ff5247607191f03e4eab07c0c2289c0e8b0fb4985d7b1f353d25cf64288af66a0f8c80e95c1c3ec3e062740a57350c8c3e50f819d8081f6b2673c01e18064902cc80e0f593064063e770e05d39371f1ace13b1ae1c0d6ba857fe7339662fa9490395)
(k 7 10 0x2603c025fefa579d87a0e1ee04cfc00878c407b9db1ac261f40e1f6dd2ffaf1b003362e5640d988350bb90fb6e8620fc7fc7f4575c8780799f8c81e63f61639012ff8f124391f838fa07008056f73d03d5d3b3e81c6c3ecc75c8040701cd43b273d0f4fa071be501eafa07049dd9987af5f)))
(br 76
(k 8 11 0x8a0f0b076020b8f03d0dc0a0e1e32002d23484c1c2c8a6a3603e3c19b58713a05199d86a458506e956b1d801370640e3b5672da0c4d50e088d47b04616ad14951a4762281c6c197f011720195870f03f434f19ac76260143c643b43bd85b781e5881cd4108e885e30d03c4f56078c80e5d1083c2703c29a9e81dc289a2413bdd58690f00a3a3507190106605212141933eb3743d5c87b490a330c9c60a7610a26670d070b1ba0fb51ba0f8f673746f004cc3dec0f19875f)
(br 82
(br 84
(k 7 12 0x1bcf2f87b0b8f23e14034e83ccdf036bfc7ca003af9a9e86a0f50385ec801f2f1c2b7b9c32b3606a540d0b07b57d9429a8f981600c05740bd91ba1600f940614038c8ba7a0a606ba022741a7bd90b0fb05d15cfeb0abe6a07a81eaf617260040c032f956f)
(k 8 14 0x5f37b92a2f0041f6934caf81605d98160fb49a657c95085b2325fc6de0bc745d032d407a15a5bcd41f321432036f717442b49a80e5987d88a0799036f010367ad0a6ad214a3c8a07036f70e65ff9e10ad26ade161bd74351bc0c6f0f69956b00063507ad70f185fe1f36b4f1cf1ba017d01ea310481ea02d200ae8091a8183c7b85d7d2281d192cc0c6a0e1f600fc65faf9ac98627d956f1b0856f75f085071f3cf89))
(k 7 11 0xc36f032dfc6334bc38d7fc0d9e066b419e36fb31b2640c81287ca81b7d9c385ad6ccb7dc7120a73401478a5bdc0ecb8474e3e6335ec048181c07de6878cb79d8850d06f0a378180842ac8f98def6a07b7c389b149bc8c2c37818de5412642de1e2f8870f0dc012f076f1d196b)))))
(br 92
(br 114
(br 88
(k 6 10 0x12e0fdb4b32fd0bad154b682d5387c47b3d3fd4f750313fd598eaf98184e039a474292789f6549b327c2937849d6653fd119)
(br 124
(k 7 13 0x174af2e03dc524f0f331706f08998e80f10998b80c040fdb41087c8f53c744f0307065b34f066d98183f21d9cfa787803b64110041ccc84fc07042669e123a03d3eedafcb4bf29653494e7615f9c6618eca78b8c862450c87f5d030215d9d0ec64065a0f73f3a258eb663256875bfb3034f27)
(k 7 11 0xec249d968492d07be78211b2f92e01a5c9c0ba9a4864b6bc030761dd48081e5c0701c742e32da05d21cf1dcb8640f67fae93b6db09b6fe92de5f86c01e1b03c3dc64ff6fcb4670b8bf330103817bf196d02e661385c6532de078f52a688387b9d2707a120f4247419a7cfc3c951e8b896b327194f8d)))
(br 99
(br 124
(k 8 13 0x38a662066ca3f607010040114c02ca637e1c227310cc047ec0900839228b3201454b319199d80c9f9bed9469038323365db19470a283e20f9af20089c3d07991c6dee0cb88337f0678734edb402866fc0cc647ec331bec66fd94cd32bc9c60cc337f9a765a0043ca427021e313475ad6519b3021e30427aca1e108323a0f0733015991de6821598c82b4fc60a0321e0a86447343aa746d128a888193d0f65e14f)
(br 184
(k 6 9 0x7fa92225273c761c78c76191acd25d1d8083a05499101bd9814659534cd248bf03d3d9c225f8a42f10744adee9ef6088a57e4f19650e97b0cb7b8e919712441119cd3be1)
(br 179
(k 7 10 0x3887bcd89a0620e3736be0a722718ec4e6c9a52358ec3b13076266786676def3606612196b174536789f1aff829b58ca681d492581fd48380e7632e2da4c86ccf4cb88028ca69c4924884ba332d60c9a322038a405dacfff3c5301c2c1931bf13e302632913b6f)
(k 7 11 0xfc3ea73b6d17fd3c6f2c5b6ec4f1c4ee745f03c1f6590242775254f09a1e5207443052710c920738d3c7622da10c44218e8149c278943ec3dbcf4713744abe2694801c3c07d16b05dfe646b08a3113e3bf04c05913b6f0b1129e269d66f71349c69e3b191c524250620f3b6f112048d87d80dd8848fa81e111bc24953c750881fb3f1fd3c240fa928923b3f1f6de195))))
(br 105
(br 124
(k 8 13 0x194b4076d01c1083808fa452d01f27e0fcf41db41b4f41c210f94f111140fefc7d03ed908080fcb5b8c3dc19652d064050129010f1811210f53fd967c64599e82a78786245000909fdf80111452d00f7109d832b108b29f9c2191f22b6801950643ca4065c23f23b0f901e33c601e7e320424a23c2ca9e0081f228ff8056738c00dfd6909fb68bb6507f5a1f20c9ea7838e8109e8781e0f41ee1e5a6d6b00f93f11078284f1d084761ea7878c89b3f07b9b407bf181eecade290117)
(k 7 13 0x2e24bd8652d7191ad7a20dd3f2d0fd895ecec7b3446b37010764203e6f168a4940a6b423eb213f6bd11acdf8654148b4742932e882491475ec148b4b2cba34a03c07114f8d8907c2201dac763a2782e13c878d7fc0fc843c3b0138c767b36014443d0e365213f0f2da51b46fe31687e43f82e1e828882d210fe34f8d19))
(k 8 12 0x3d938070ce3f6021e368b4024e6f8a13c1c0b47a1e420a278ca5a4e0f25acf9b074a40624008e83c085a42d1493d943cdcd113e1e9e4f838221d0f40a210f653f17c5ae90c403ca168f938ca581ea171d816b48b82e2b2a0e8008ed38152e242714e3b6605a4e37650ca5b669a05d5c1712cae3a05c3bb6df66e20b67c091d1c4df840e8ed7ebe03de50f044864e369e0f8960b8f8089f77938e22e7a2c45c4b58843bb1f271b6d0742e5207cdc77f289de707d0e7ce54b272da51949))))
(br 124
(br 114
(br 80
(k 8 13 0x3bc3fb1d312379e545c4f01fa19694f81ef63a03c3dc1480b28b99807ebc9ecd2d6a91a41c4e1fd837908485da4640a4be5a534341185f6c0f0bdf83e03a280e1f390bb6899230d3b699176f2ec19a729039071d08c9c0712c643c2e9e0f82c2e21d3c3e3cdc13bc82747988fefc4d0c9320eda188f68a231a76d32de008870f192907529888ca33af997eea1e3206e321e0c83f4741c06874c40baf9a281fa7b75274f03)
(br 88
(k 7 10 0x4b81e2138623a1497cae8181f5d01c2d270780f29055b47f641cdf83fbf3f53681ebb292780b1f07c7d29b81f28c3cb40f91b690a429687209f64f4069eea09f64231e44574092eb787e01292f90d)
(k 8 12 0x36c0b8e30a6e033f50a60137996f0060185f6dc4030ce020737996d38c03990dc0604f5a6f324b80ea48d3c0648427ce564010c87e0e423a10832015917330d6f61edac5357179706431228623da2a782a5291857aef48ae9fa5392d279d04266695492e696b04639694b8393e7b2701c691f2e83f0fbda76946434ec10ec83435bd87844335751eae01170a34305c3c61406b082e7b215d2741a0b9ee1423d94f2779)))
(br 96
(br 180
(k 6 10 0x6a007c9099d38287b33930149f1b90e0ace0868c25c37b48c783d99908d712021e03ccc0203fa7e30f0517)
(br 188
(k 6 12 0x2204b650a4e2a00b1c450fc8078e0a0081fe388828b9980a0b9382a03bcd32d38883f40c0517c70961f15004e4670f40159c8a9e3ea2206028bcfb86839229399c025bddad86461737)
(k 8 11 0x6b8901eae4d0441485271507c8a0889cbd41e82e39c2050b0d0c7051100b3f213595c18e434e7e0a1e088427e29c3c0b016b0171a0a0083f3d0f57173311fd26730c8c2e6e05c43a78f186e1e2af03c433384341737654f36f70ef3d9380c5413b9b1c3438c15c2220287999d8638940c9c031100ee10f007c2638288b380e069398e709988833a71e87a284d7097e808e68d828fee1af091f54f)))
(k 8 13 0x2100e2b862be6a14152b857a7cd0503005008f71e06221adec0fc84640c0a1e0795c212b9ac040a2e660a8646e0599c05cc9181d732df227f4bd9d878682293a7c087a4ba053b13cba0599091513d320ec47340e123d34fa9c301fc2278a5c2ce17cc886d27f088b28681497c8de3aa78eb07f4f43ca6cd940f700a1e118f04e095f1094a7ce9e0243fa7028794d48c81a68718160f0140eb664119a83c005143ccc4f9ec86970fa36b000b49a83d2c2283f20a1e674a5271806ca03d2c0f33a54f89)))
(br 180
(br 88
(br 114
(k 7 12 0x47ca8a7a2064072a3a25c06ce2ba7c451ea8f65ec9f108dc643c03c17d61a1537c0c6ecbc98dd970f40fa303d42c346eef819f81a033d804b486a5c5d34819180853879f83a2c47a1e1a036a40c2464be46e8743f403438370f970166e15019fb382f13925c8406f64b96aa50fa9b804972955a6e033f230213f0f195f3)
(k 7 12 0x3c6419870540f193b074190687c4a491287008eb0ddd00a2a02c48449fb4c0a1fa1d8048c3b130d02472d4cf814643e8c2496a1d1228c7d40697c969a30e0047d43f87992550e89492f101e3ea026b5244a9f805945a87e47a21187e0492da8680f0f9f8cc3d486702c02261a03cb41f84858064405193b03))
(br 102
(br 70
(k 7 13 0x7b7307deac3d87c4839d3a3cec12d7816e61f70161e71f560d42e1d03e2403e26e43ce3c33a247f467391f70f61e3d85b997f8f9802e3ee73bf560581fd010f893741e0785e540c8e85c1e7a2f861350b92858336144809dcd87fe0742e8b3d0e4739e8bca83e6df216a42eac1a85c4da80cad4d42c1d0088a1d0f33907bdf0f30f2d)
(k 7 11 0x2245a81a2665be07f5bc5a3d865bdc3e67637c0c73348786a8b1cc3ee1e7a078083ee1f52d4de7fe1610a3a8b3d0082c1f1207f5bc05ec41e7a01fcb4e163e67659913be3b06a2285d4c1fbe1e61f72d91))
(br 96
(k 7 10 0x762d05a760a018ec032f9814b405890102ecd80aa5ac1f3890340b034066cec4c1aa5484891ac283b448f99123b9b07722232d0b095b516b280b5c89745ac4f4dad44c02d2ba2d68943d48912d3b03e1)
(k 8 11 0x3d998026e1912f264ea5c042d190708142c02de0c96818e107f4e0a6e80a1ede161bade420202f741f71c8af6b230f2d33913b001affd480533005a47cdac16f185ad676075adbe3b0ec0f84214d41ac28143e8c709d81898d20741e7e5aa3cd55c08cb5a4041f90e83c1d0fc1a3d80878f980d0f3b3306ad20d402d23e60142c03529624c026a15c01693506aae197b08f1f301050fa3a589))))
(br 188
(br 84
(br 114
(k 7 12 0x7b538333a4b82e322486b3adef36002f6663da482a172e82e7b59971f3057337b15e5c1c88a4864b408cb839eb2b9adec0e9c8c803d40f51ffa935cb8b26602348c8bc681e25d0ae3b3a1623b3a0f159a4b883207ce45183d47bd21f750d4d)
(br 102
(k 7 10 0x850cb7b87cc548851d00f970dbdc17254547ce44350c875bdaa4d47cc13844f43e339c96d29b21f300ea47faa50650a42818062b8669a8c11150744e33d29a03b6e3207e70cd4571747c062a02e2b86e97f00c2e00f0e44272c43e2e325e60b3c76f55283c4d474ce83c54a33520185417196771)
(k 7 13 0x2938a9de3204dde2e84e6407abc97427d29a1b4602433b29326b015941107ef4b7cb0c261a028ca689729808d6052d2547a01c25740a2a02421f293ae81466440c377340c6ebd844c337c8bc694600ec20fc459c0c043f959133)))
(br 76
(k 7 12 0x264368d34350668a1b8357e8de409088110103a2819b10062c350e83af8325fa3cdc07b866371f1010dc1c321e203d65c99374d0d1cf16b71bc9c86e54865a4691a46602199a4643c46b7917ab)
(br 60
(k 8 12 0x84368c5187d464197f03ea32014641a7a9d1b04a3f2308846588886805091987034d1652202898052cc3a68571326a467403146062621c0d3435e403072372205cd403e6a271b390b8cd281900d3f13d4e818d811030cc3a686b0300a03a34b0273f103162b20f1171916e07e595ae7c1f0fcb1c1f0bd2ac88ac712e3e451f5b303e451fd87e47d43c4d5c5242d4d42f2e0ba152443a8c0f2e25c3c41785497125c009c80f5eb42ba8684a29a55ca79254743d592fd07e3abe6075ba1e25975034dab)
(k 7 12 0xa34d05d320568d3495164370f1350f66ac26771490266a034850a138ad1bc807d1e01572641cddc43d9991e6f662cacc6c9b2cef61b8f6376133878b8a49e40d0743487c8f6c009c887d90fc248e64dc07881e23ea4215794dab))))
(br 196
(br 84
(k 8 12 0x90304602c010fbe913a301646110020b0fb13030d03c0582818c8088257427051a6ba8502c2e0a1a1de210fb0265574e510828c8181e0f43c646e87a421f46953740bb58213f050f0b062070305da4bf638b203c30178cd64202672203c642f91feb0c11e90a85de9194d1147a0e82dc3032fd057030102fca16c216a7c883a0643ec2e060c815c317cb7a83d9a8663e7a5fc2b8c96257350062e16876171491a4e99d479ac193587884e970742e8751f3d2fe59b0a4b88ef6ecb85d2f90d4dab)
(k 7 12 0xd1001d17f047a30f32069a00757374b80e061e20d22b9a4bf4573483abe75a466e17cc2d14c4b0e5fa2217c9b64f4cb7a8ff46d87c6641f74fad23034dab0f66a01815e9ab4d0b6442c8b80cfe0185735558bedb3dc52405cdc17970dc009bd6936641ea285c7f5f4fab8d))
(br 84
(br 220
(br 184
(k 8 13 0x6a0c8b297273d0746a0c8b90a0e864f6175725c231cceae93988391107dc3c270b822173fb044615d3909c171d57314909a05248643c890a912157b118a6011927a302bd385df48f3d05c0f5fe4aef74a913f0f2958e4784a233f3d23c253f02efa0272226608c9c1e1e8c44474a7f94e852ee1b880f717a93a7c320c49d2a3a9a0c4740253078052f56388c88180b0f6118f31330f5)
(br 176
(k 8 10 0x13c3c4f272e4078c9bace9efe5c81ea1ad88468fe97f9fe380e01a9b567e46160660e7e07a833c703d46646af9d59fc78083f7f704e4afe20d42efe070343c308680652976ac3ec2f5309fc75ab25274f04e0f0fb09c1e1a1989c1e070131c01350343c4e177f01a1380af9d5c79e812d18081c9d17f37f1e6223e3dc0e47dff381e588b83d5f4189381c0d0c8d6c48fdd4f00e3a0489c34bf901cffc0713c9dfc42f530a7987d80fb51939281e07013d1b)
(k 8 12 0xff1c0bb900c0409695247e27006331707f43c04f403b842c751564e4a7a389ac3353a74251c9e8fa9c23fa021ee0f6170bc70444e7a05e540f50b67026063f1c831198b8e2130b244e47ec330cce407031d05c06349c8c827a30fc2e6609819280c78ea049bacefe00632170900c1e211671563e80e7e63e928c8481e00c663222ce72360b18f708785d9c173100649269f84ca8c7110343c05c94440b83ec949cc45f11f983ed8e0c9460327250904e3903ec3c34030343c032725753d4f)))
(br 184
(k 7 12 0x13a07c5c061d0078622f4bf819c361490618bab9984e138cd5c6807abd1847bdab82ccb81ea1a9d7b270213f0f07c9c66ac0f08845270e8321eae1143c192734c44e40f5c8fa4d281d228cd5c1ea1c525121903e1066a7191ce310cd14739170e9c0f8407c079b7f1e006dea5f20067ebd6d62788a1f07d849e1e60f9142f701b08571bdc0d869cfff0c71df4991)
(k 7 15 0x248be8f9123c4c3d81987b85a1c33248937603ecc4dd43066d6e1248497f8df58934f9e0cc9216be18a54311b124dd0787ccc099ecc41f1b90d0b43c78f995615302365f036872fd30862ff1e92e206b170b3301a330c87833eb3f501efe0bca82f0fd20c88b56729e068277b0cbf956198705c1a0f50b5f8d)))
(k 6 9 0x12e4e0701e168716853394f19ab2a40b43cc807d1cc9943df481e5fadab4f8910e43af85fabf4822176b2d4f701b0e17fa625561149e6872d6b6f779))))))))
(br 130
(br 169
(br 99
(br 156
(k 7 12 0x5f3b81f712bcc3a788138304de419099d814f1d0a0c71c28d63b97f8c4de419099db7bcd867048254f14ddc87b8814322ae46cb92e4eaff0e0eb064abe578363ea07dc4b720fb895d53c4b901f6223623bacdbbb891e0160c1a520351c2504e6c45df140910286066e61cee1e03ed0c3f606a444307dc1f18244887d835dc12c53934e0925476f)
(br 180
(k 6 9 0x7dc1f5232d7901b090d4d06c9b523b00bca21048424a82049141d8243f43b1304202094135b1)
(br 196
(k 7 11 0x376513553586c5a6196e2121d9f8621cfd4aa027941f10246c873dae8425c389681bf03ef3c239b8873b87a5aab2a08470ae5d90838d89821c851c3cde0c00155cf13b90d45b0276268826a06883028e0ecb41f7268adb31950425a155870fc5)
(br 184
(k 7 12 0x1d4ad1b06ca27ea553a59a6579194c30e69681651acee07e8849684fd465550eaca1bcf10e5984a43d79a2be1c1f7283e9633476b084ce5f278b2bca08824d09a414484a428e7ea550c787268ca8222f38a07a91c2443d578c758f44133115908266917900a2119864471400a623d22888a8214104282226619813b)
(k 8 12 0x8e00838079b04c0ee30601ee1201f7925547770f07f0fb770483a0af8204261e63648aab88eb361543b098db8871d3bc84c550d8070f711c6c4dc53c4373c87151139b831639208ee23a9dcd87b83b115c6bd7e0fefc43916eebd3c46c2895b723e25d8d8652f11307c57209a8cd821b90d879aa8a91361869042d24755a904a8ef2d631cbfc5909c48eaaaca09805e51ebadac6397f9559481c33b7341cf)))))
(br 135
(k 5 7 0x4cf275ac8683c884ecb4cc6e052f269891a504294935)
(br 147
(br 103
(k 6 10 0x179dcce1338e0813838930410d08bc82663bc168790d085a6097bbc8210b6dc7ecee829660c1e2862b7e845e0b68504cc430ceea43c18359)
(k 8 13 0x4b0ecd7014a85201c9077220f25ee1290d0a0849983fcb64013656514293a84c1ce88649085052c01007bc1480a0674010a654840041097b92c19190622142652521415933a714e21590b22d2f14c480a485e6544ed385a291290ac99e89a22082fc6a0aca58008843f71421a733050268d790ce8d42828f253ceb4c518d4510f823c934a413837584ac84101634a20d2df1b8242842265306134b413c179c50d))
(br 119
(k 8 13 0x6419ef154b92fd1ddfd64810041f00f594d88710cdc8523e1b8643d5c0b4a644a91903f660a404b30f0a47fad05a41321e3460f198adf38bb9b82607f04266ef20a43e3b88d38770d8a6a465242ca154fd62f8381f6b8729c42084bc40fb7eb03f0f8790c381fb733c841e845f0febe0f94811772d7d00f0f8fb9fcaa5a6f87650e50f05ac23f6e0fd3a48e710807217fb0114c35aa87716d0c799090a21e50f0d612dbf586577211f69414b)
(k 8 12 0x16c09888a0778a5a813fd73304932a096863acbbe0a58871022169608ca5878348c820b985cb4ec9194c185ee348ca5a98168f8ca0c0fd968692ba08652d60978ca5879b8c15907d7cc0e5093fb59078302909193160da47906b0b595051a22b246a24f242a0e299801c85e71473ac8fec4160d3882c5608288816a080fd2d79c50f4b0d02bd3814608790978c8df0222f7598da130445117051ab2f214c485219052f312064242d45592f33d1)))))
(br 99
(br 163
(br 156
(k 6 9 0x21e787c620eaef36b53d0c410c18bc646c189d5df143ab88258f599e41f70963e87145cb14953c40f1841e7a1fba8f21e9e56c428684579334725b587)
(br 188
(br 92
(k 5 8 0x1cc5f6ca17d9fa8e24904a9617de2b2ed82fb753346d8a763282533cd792d)
(k 8 11 0xb54190679c5510870f9d8d876f2c52503b7f3d6781f2a22c96231230cd6231bb8718aa23ea7e219e5aca8306ea43d1623301cf05fa7abaa070c4de92d3b7301cb53d4a83b332e497620201d47143ca2812a284a7e66765a3a82fd3ff252541dbc99bf81f1252c6e48e1f1c2d534791653744761d5c469b5dac1833795c81ff2868cdd45902a5a0c399e17b867d6094bc5941fc97af35e475a7425213346d025f8fdd4ccecb45900a213b331660c2ca682665790dc547))
(br 184
(br 124
(k 7 12 0x134652f0bc8206a69fa85f2b3043928684a2aca9a0625f6ca5fb60758f74c62ca1a154d02133cb0661f51f705475009997db297a78654b11ccd5903f4c4347788421a7656599bc81f03f42f65619e8c454778153fcb229d070c4703f4fc452521333b)
(k 8 12 0x6e988d964188943666f21889586dd07e66199eacba83219ba83247318104a661b5c98e1dccd1dd66c128c46c0326200bbf29d812b2f2a7ba8669953dd56466df93d2c19f499433cd792f06236128f564250bcc52c32b7d98607d8942fb39baa05941ba13f5bf06f3c674481f750946236ba61bac7ab20a8c73988f0cce04ec759d69631c4bd666d608cf412884cfaf3433657941))
(k 7 13 0x15e8207896aca4d13267438a2244d8da89784c8ce84f21646565e986855343bc424a66770e54810b7c8435b3208456a6849908ea44c59802269e3c609e21a3379cd51c54f073019b10f7204d3c46e0c0773602e608b5ebf731b41cf))))
(br 165
(k 8 15 0x5f08c762fa09a8412850626df8a1821e6e03c591d9f0beb24e7a1041a0f0dcb30ddad0475be1c595880d591d2c47e60e87c9a2b2423bfac669707564dc04438211d13a8a78831b8e89e1ff0f04c820bde6534344ede15545b7159c06cfd7d06205c48141af0475e1448d3f141dac4045f0024386eb5053c487233f300fb2f8b4c3f9201f9087d9a87c55053c43c89efb70e474218e763fa23af9eb681d3d20420998e80a1c1ac74b30986c1847cf0761cec6c198eb9c4e03ed9617bcca686e2b792e379e87577c5c109)
(br 168
(k 8 12 0xaa8e076aa0b620223c38831b06dc40dc1a7890e588d81ee578d87983358809127a549ac6dcd0423808730799625f61fd013b1661335a08476b489d8da1dbc2441012e486cc4ecb91e8c504d438cd859913b06242890772ece398aade2706238556712ac85525971884a5caad8a080938910549c48ba8eb4ea11ccf43cec752195479250d6b21e5ac34510d8948512129559c9c0f703e89751eb9871a11b0f412d)
(br 158
(k 8 12 0xa381284a3eb2a523e608472904a8e79c1b50d11992a383dbe1c07dd04c514b3a38f25c9d8af7903ee86aa821e0fc740ecab927a1e3c86566bce2865510a4ff4bc1fd947fcd794114e66768eea5a04131bf11d549e3b2d1547c9c195044d11de71411e18593d074c50f5e0ce29d9685a410154d99c501ef8a11c3dcb4b9873b6f012a3da9e61f04379f8de3fa0c5a4764620865a24a21ee6c402887440bdd34e532a085ba25fab23102d258918e7a438b494374c6f1e476a12303f54e412533472909)
(k 7 10 0xa9bf3857b5450f05771116d5b4051be2825b5874716a290668e3ff13c447717f6d950912e39ba83b4f55f97875219f83b970ec5486e6821d65c1db98a88e878a5a071b5956d04a43b5870419e6d655b41f5042f697258767c11f)))))
(br 149
(br 163
(k 6 11 0x7c8e5a1a855b5250617b1417e28454f11e48e1db40fc8c4a5e0eca11da09f8828a22c288a2503ea1213f2f1d0ea08c87168408de423c5211f472d33)
(k 7 14 0x52168f216978c1251d05a5e01f28242169acbc8d1ca4cc049983a02cbda2cec1b44164f36a086d5ed14cd1c6b170e074cc1ef060da2079b809236086891949b62ccd1dd45c9aa9835688cc2b161194cd10b5217b046434e17e8998562ca4830a8452168998372484af36a0664a15b529055b42418a42668ed116ada6ecf82054dc12e3a3755490f2d1f))
(br 124
(br 108
(k 7 11 0x509180d27850a8381a3483d4c1d2b8d2590280a410d478b870452753054460e0a888035151e2c1511876d0b20521407e9cbdc1fa13cb0d25c762ca4228883e520762c33868b20499c34951c15110f605b50f622014f76acf321f0f87c1)
(br 105
(k 7 12 0x411041c1062c347c27cbc8a32d4246120e3a009252d14e1246b60bc21a12307114a70bc0f9297b90e48ea1fa538bc128090a0c5a3804bd603f47e67dae3a47a123047228969cb410874942d23a1cb0a89bcd52942da108653f0f93e7a13c3f6847407ca7f9420221052d2f11)
(k 7 11 0x8b0887c940723cb0780a8380f90918554c2d0f3700e019651f2d53372f06b5323021a38f968781114c1fa1314e9c8f2c07e968786bc807470ba5a750aada0e4e29865532f05aca07151f0ca5a28435652d151107d2aba89f252ac38a10f703dc2173651f2d0f414b)))
(br 119
(br 102
(k 7 11 0x1be1c3bcf0443f821a62ca497088762d9137c76f6608feda1554cb5c514416083d0907054dab68f882020a61f2ce316be013cea61649c1074d74241c0be6da74b8b168f85383c5052c445444802aa608d2826f1bcf104df0e0887a4bcf06173411f2d0f)
(k 7 13 0x11220bc96a98441f3055208c686823df0780e03aa939b88b5f078dde43489f2fd2e5a5f73c1f595cc7c1f0ca3e1ea604afa28485773c5f07270690a948f8e20083a7a3d854d23ed6be1720129a11be6555850a8368ead5957c1f0f1628873cf0f01f2d651511414b))
(br 109
(k 7 11 0x179982f83371d0b47c03d3fb595f1d020af87a5e3a0e660004b27f67ebe5e3b061203f1d1b8f9683e1207c2407b983304be20c381e24907d940854c7e3e5e5a961e1fd81f3e1db2c1fd8e979983686f04491cb969e02b29697a580f178e80fc1058311)
(br 104
(k 7 11 0xd08c281a1f9e0f21a1e68847091d082121a0e075641b16be01ea2707e7906bf360348eb383af90667cf5514c33136668f16520217e0c1111d78b5213883c0b28f076b16aa0458514c19a39290c5da94c38112f0440d0f4906ea61ea3a8bcbe37e84ca03d614ecdd294cab2194fec10efd08e8d665792f11332d)
(k 7 12 0x12d93160e84406823060445eebf267968e4a132922ae58691611830214768c585ab511334501e5fd0582ce8e0e8380860c83923a05282de344427e12a2da81a33c9478b5f07e3a0163824a61a74e05831074e7b209984990c18e83479d18b10641331123066122590641331115))))))))
(br 124
(br 184
(br 163
(br 105
(br 95
(k 7 10 0x108fcd283f200da75a8d3f5cb15a46f1a789ddb1e8fc97872033b0fb4e068c70d3f3d07b1a1cd387c88d9d0e69cbdc0ec8f4fc617de9f340de44687e63c411efc3f269803ae9f661fc7e49f1b5a2787e4d33ba5a1)
(br 109
(k 5 7 0x3a9f8427b3e178fec252ac652f3f211d07682084f4bc5c2103)
(br 158
(k 7 10 0x27c060bdf4e43e99c425e27cfd624fefc00f2e2447295f4bf6c439f4fec12a751e7e0488cf4846b8489d3f1e908181e390f47e074ef20fb83ccfe9b1e87a17eebc9d9b3f0fecafa7223cc4310859a7f1e6d7033b)
(k 7 12 0xbc17a101710a3d083a7b1097ed91e63895fcc7128f6a72f11d44a5ee46f21f87b91650fdbe8f5097bb4cec31c25f4161f48c16ea31dd4164bae017257ddb36c08c94342e2108476fc1dcdbb9f9421fdf76c2fb790213f3ecd9d9c812df805909dbb93cfc059f8f2721c8e87939508bbe8720345d701))))
(br 117
(k 7 13 0x14214aca325e0b29f3f513e7ebca1f651ec0f9f14e9f67270c8147e504cb1785e4132c15427eb137e508050314aca325e02a840bcc4021f61f6541285963bc3d96276c2381e02d6538cd03b3194a76b415b0066206be8a141152723405a39f4bcc020af203c4303010f21a146cc5107988ce57fa103272247b32b654a5e3232e2453f1b35e4012f054f)
(br 99
(br 95
(k 6 10 0x2f20934449372d427ea2cc5e6226acc5f2318705eb3e347db02a5e0435acdcb4d4f14e5f207ef180fd0d2740fd3d15cd79123c60c464d715cd3b)
(k 8 12 0x4eb9340fd138f24fd726d5810d58ab17bfb2a78ec640ad4f0fdab03fa79887e8a9389fe21558cadf0a73b233fe18aa6d08219c85f673bf9fa8fe89009470d07c55342f19db6509b8626e689acaf214e9a19c31343d19cd3b410f26994cd33d024c534344d19af24de5ab0431f188621e9f84a6832a69e4311e9d84ad8a882328be45e60857cc5f39abf19a5f3ab4f4d0cd315b3b195d))
(k 7 10 0x1347c4d3d23cb0142c0b390d09a3e0ba9a3f768f1de2127f64095d4d13414f43d938149b422a0c807978ca95433e007df5d2a686a38474d07c00be8fe62721a0c49e7417ca6cb81fcece4c43b1f195dab))))
(br 161
(k 8 12 0x6e2eae8a004195d173105c690109a6e323e0e5345d65996d23b190781184663422e9c9b93d18b9192235d770085e326e0c8780ce5b4a1407c02d6078cb2a08f603fd6d682f208c7cee2080d09a8413506482ba752ec0d3d975445d055ec3ecc49d2c229a8a145170e6576506ec2baa11f02e0beb8fd88517770480817c86a682e0bdd812010fd3d981705eece70fd3b2a08c8a21d904d4b3208ec5d6c2f522b9c286d53dce45093a81785177caba3f89ebf23a102eca02ecafe89bb037c37fa141312703)
(br 162
(br 151
(k 7 11 0xbab215082122e886620119a308219250f804156704f2f194308cbf672843297d915e4413b7f3103021410103241015f907d142fa0242823e882023179354b0063a590ee743b0d01f625310ec9e029fe055841d8693a0d019298806cdb387632127e0c87c253108c3b19015d11c32009b9473a1e5668e4f0343ab)
(br 147
(k 8 12 0xba19dc2b942422a33076794d0d1843343053f03407d908a88726771f07904a42062a1e49434108a94ea133053f3b8330a87c84d20846f21a0ce1a1d1b67e427e6664a095fc33245e76d0d6c240502ca13be9d0eac02d09667788684a159ab370d29a33f580a591e5f69c340467ec9bf4d9089b5fb3b6c5c2b814ec821ad7486f34e19cbc33414d74ef21095d04fcc19e6db74a0143dc46a7d687983ea3bcdb6c43bf231ec7e437fa13301)
(k 7 12 0x171d146b6121f1a5464b05ccc043c820df8bec059409721c9e307e3feca0ff9ade43e9b8468b42023a672a0eccc0a5340c2f333f28c6414ef23b7d3300c1a1d99d1ad9263e10c0c433ea58320da30843e17e4a424f3f025f4254533010f)))
(br 169
(br 155
(k 8 13 0x1a2695cdc2d9b801370827e0afa1056c0b0e9603dcdca1170170f73d0231fb5f9421ee427e7615c3f0f2a13f2521171427e3b057d07ab62845c217b029fc39983d5b0c8321f08d22193f1e9d91e5ab34194f703b4f55fb0919fc381809030345703258cc14031985c7901af29a6e0eccc2106bc82c786e0280f907b908b99c984b00c3b338f082051ba584667421ee028e07e0612018795b0fd34343d80cfc64842932d541d948fc794bbb0ece3791f71c74a69fc79020d109e87b33a105a3)
(k 6 10 0x1d99d08769a00a3d8845e84ce4c3b8f03408c3de84cc04b606866090680141371231e048082a38826a23c5450804dc1b560151c3e2b9420ac20768d9d0f70133178b))
(br 157
(k 7 12 0xf2290cf240f43ccd040f43cce4403dcfcc3b9d33170050f4b01fdbea9cc9a1050fa30351419d09e40d0cc143f52215ccca74b0de85051dd419878f22ad689aa13cbfda84dcd2840f55a6d6e48084551c3b260a865330f5b410a13706d580f5733178709c6e034cd144d0ce44274115055562ba5d2c01330f00137ab01eae0133171f)
(br 158
(br 173
(k 7 12 0x17a5811989d81938324381804929e8054f9ecfcc093d9e90e224340afb4e7e660153efa874b13efa3d0074e9f2500a7b3306856e59ec3624fe8c3c8903d3e878687e3d814f455e4599bd5805890435565410541e02a9d0d0ef2964f87b2f27c94051b81eef61e7e60fa520f71ecfc3e9ccc4332c760a3c8eccc2308d840f767b330c29cfccc435565410347)
(k 8 11 0x1285c129fc0c2ece00eac660f71c34208edfc7dca31e482960f7bcaa060b8037f67324f4cc943c04676060dc06462e80c668c9c0a8182092c38a7250834e7efa3e8fc11be929e998fa00e449f19069e821330cc34109e8192846913fa30f19712ab02e415387b820a9c94fcca4cc0ac882a7f60564446520a9ebc8cd32978910bb2a684dcb290ca820cc8644ec094ce9c430add90a413d79034709))
(k 6 9 0xc0d0aa6826d59b85f90f7339308666028e198767abf10c9c431e476063ca6c78863390ccc05cc018cc33b3610672642498661a1d55c753301893f)))))))
(br 180
(br 169
(br 155
(br 179
(k 6 9 0x28123b037301ee1e6518cc471f81b7962258cc7ec3fa303cc036f477fd210961a23dcc12063d80e0c4c1b03f05a30146e8e1e62309633470f605a5a37389)
(k 7 12 0x21a30d1ca120606c331f7210cecc26dd803c1d728c6612018cf4c3414832684da507d1f5cb20c7dc4ed401e987959a39b87e5084d67463c884790d0decd1c1402d182503474d0f302e371abc80d79034ec140680d1c05a34d738f00583470168c0501f20fb471f89484ce4c2f4186e961b9ec0a0ecfc4a426602d1805731b8e6e53bc13e50663eea3213f090319))
(br 147
(k 7 11 0xce9491b5094370510c4b26010f306e7700afc837613f0060c8c0f36a6e3c84c540d4d8f0570fb109bc9866109b8340403cd6a7eea4315c12020b160f26e6603cce64213151ec75359bc980d13086f2e6ee3b96a737504cb2b34305c1)
(k 7 13 0x730c80316296d46cbd90682348cb99b209235322c6e16a234d019f8a3537701ee231f5066a3411fd082139d9b01090d07c14fa46b8510dc8136b0c8f9728b016939c3e2b9640917bb480d887d5315c323e2c5a4052c026c4040cd400366ae34a69b8b369190e604da8e6c206805154c0c013317)))
(br 157
(k 8 14 0x3a0d866830ce944b19c89082e016ee45a404e41ba4d1dd4a3028d2489981b46022459266b6120821e1787324839a136f0a1419090f121e269c89a509a5040f0487e269442cc8053334d2b2c824d3cc88054700da35b0920c7c4ed423a8d5458e4a4c47b921075260d556e5a451828740d1b8151dd4b92e7252600f0bd4c987b8096a1282555b50cf24bdc130f706e5f72b63e1e600a8e28c34a323c480ba879c91b44a12e486e4c9a25867120dc6a8a1769011f73)
(br 175
(br 158
(k 7 14 0xfd9cec7dc19104ce9426818cc650cc84ee440d1440c4c0f57f43fa0600c7dd76104cc3cfc13510c10f335180c0fe8540c413347256f1971201b96069aa50214c83ee1fd654d030250f0551c7d5e64407d187a06276a2c58406d880fb98ae55f621ea763dc0c3f00e3dcccec5d094cdf40d2982e339569003251b7127e1f4600fa899ebc8a8d22695226061ebc86879a7334723)
(k 7 11 0x54323986e4c77003730f878ce081b1e8789a8e104cc01b123d281a01146361e19a3c88254724c3ed418434043f2be4c021e009b669d7c9a3919c839ad41087c9186d18e50d4381a4ca302e23d703771a54613427ca53a08470e06320349f99186d183fa05c7dc3fa519b2e49e3f2305ea289f9ed82f361fd73030153))
(k 6 9 0x11c1e00c375b4716c3dd401f70f33f374724c3ce4a62d8649287c98235b08c3cdc3048f3b970f731f))))
(br 156
(br 174
(k 7 11 0xb6ce9300b213382232938308f2742de02233079a058445bb3068118350a98f20f10b90f29c180f8129d0d6daa7b88350aec05d30f1e41e0640d4c241702c58a6251e56cb31d8c84686acd9b06791c6ad1f7a105117f)
(k 7 12 0x1931e6e731f07c1d078b0a632071e56c2407c8a80d1e4195606323cad81a1e479210504c345409196130dbb030711510068e0f22a09a440c0ee441513035b470830d1504c516f03fb8efe060e05c0d4c241160c0903134882e31c240dfc4414c47b5a1ad1120d470b8988e0344a66036f910d42e06886f28947730b77))
(br 188
(br 162
(k 8 13 0x7c97980ec2226200a5e60141cee9e22ea3ca0c209e52c42817360d84914f0cd06508ec477919a0d841dc8b4c58063e9984e829884b5db135c0a66c22352c8d334f110100a6b8309aa22fb790cc0a76066052fb7901447333b9109a9e068009fa3801bf11333ba5670931bb3a394a471122c1b8d62e4c0fb271fb534c20c3e4c420e4c7c23ac60d4658a580b09388e0f91c4e0720c3a0391c7ec04dc11d36723)
(br 163
(k 8 14 0x106fe286fc4703ed88e0703e23ff1345830d3031e4833c898f29a2a8e4f106268b6a0bd423f21fccbd3c0667e3d17134544d03cd00547038a89bc82707360040f9070908a07a141e991a8836c240c4dab01e0dbc5580b062a268240539ca29b76079a0c81465143335a1d95a839a06558ba7b8ab0a1794d284151c5082998a8d75d029ae66509420526435374c0c44a9bde26cc9663b3c99848194226d5850a3aad3400cf73415e45dfc251f83b1908e060696607569a05467420e120ce840a4dd32387)
(k 7 11 0x9ae9a4d4a30d0b8a1770b5872886a689a3b195056632061225845091743989809881938ce3261c105fe1ca22a450909b861b87896699ad0fcfe1da66bcaddba10026e41b6caa4e6d84a891838229068e26ea268f81c0ae4847154109b562e2ad34268ad6da8a1552d51401684f23ca6a38a819ab815e4c30ae6e0dab4d177f878b)))
(br 192
(br 162
(br 175
(br 214
(k 7 12 0x1e8a832371d2761b460678cca10b3586990bfd953458c892e1a01ca6ba2af206734cd32c89d8a7084a6254d15a1030d703650041e4700db2225e0041de42951a8e528882807d88ba8041e84cca76f8bcf24d5987d40cc670cec09e84434d370020e669da5ab)
(k 7 11 0x1974601c6ccb510355a685e19d08cb1955a6d28087a59665034d0ca06333b1633a2399bcc883626d28f3236a1e542144bec4a9b3603d7807af2184d7f709d3f4942714a5e3261a95347dcf450818cca219e58fee51186cb4daf329433cb4fd9b0123))
(k 8 12 0x1f21b7622068cc191980fb9fd707d338d059b69ba807c9853f40f31fd9b01b3792932c5464b32c58bc9acda4c8c05dfccc038181a0302a59ae0762fd746838299dd8a102a580a178ef5c1764817dd839f41634ce6c44040452d56323c8681e1105c08bca841404cc33006220a01a7c9f0f2429f8d0d1e42f330025e3228c344303f404ce34141eec4b93e661e00a3c9b4c498784d3f470961e5101f6fe3603b421e61f9bfa183803bf119fc32a588e665e55a68a73379047a50189c3cce70189dfc7723a1013767))
(k 8 16 0x5f903752728c0612a207908d34368c17a918040fe9182efe9a1903098708c00fee38481803d31b87b3bf80f009b80212470e06424150240d9c0923510708c230245401c248eac1dc12977c67e3d012f11a0b4336d30020a1522802460e6604e1925178566da69601c040380802bccd833010f3cdbb00f420422b429ba6299dc36010903510004240d35bca13c834c1684cc3c791731c4dcd00b423a8958e9ba61355ea60102a9b8e2509037f00e020187e664a0a6254d0319e984a0109238711))
(br 196
(br 174
(br 190
(k 6 8 0x121a128781e63812c21a01070063325095ce41934342425d3110830d0335e0612550371b69a067e131fe2144d09031753)
(br 214
(k 6 10 0x12a6904ceb10781e01070508ec5c0c254c0f2849b6a4180267920020d4dab178b2648219d09661980e86ac0f47b84a00b663b0de9338311)
(br 58
(k 7 11 0x685b0583c64288485423ae815a6090d1103011049fa81a4c660396d5416fac0ced040300b5b0d3b022069b560143c3501a981d57004162c0f0342a12184342c0486b38380d07166289081806123200305d9b2c851a1a01051183)
(k 8 11 0x3b302e0b9ec356c0d193b00b0d4722ca62e9a03566b60ccaab6820ba6b28118f2adc4aa1e203c1c079305c0fbb16c0e6e23c9858078311007a10061a9b32008b64bb6166063207830902e364528506a219aac062c1281905561049a1a150720c1720d440d4c0680c0dab4d01e4a39cdc06a742078360c2c0181e0c4c8180a0703c40e0c24442093434a62d9349417018b4f7ad))))
(br 182
(br 165
(k 8 14 0x8a1a8342c46089844100fb07c806ec0c444642284dd9cfd4270899a2840c4eec0240d354247b6216ac1d3308cdc0240d3436643300c9c3a4155821030e8064f42aa045bea13513834508015ffcb2309c226109c00dd889086edf67cd3a401f295c006ec0d42425e2df13bf08a1b8142f34450026a1626238f02721068a88c2322826028132f961a3613aa8113506858bf0b06e4f30f34501ad83)
(k 6 9 0x3dc239993557b628ca3228184a980098812fad2a3034830a1137703534505c838f01f61ee028e161062620c4efcc40541a4e6206bba3809a17a77e06138bf42713834511))
(k 7 11 0xbf2a8ec2c61a689e21ee5c8d7213f07eaf8ff0f73b0660680d3d034d136ae6403e6bc3dc413f0fc4ab93d3b7f10664dcb00647ad59936af6c240d0468e6603403620cc051c0c05c0c254c0346702120e698410d03d019dc899a0c24440899855412140d093b030b77)))
(br 174
(k 6 10 0x17262e62c0dd1e842d3dc06e1f0607aa8241c07c1c5bf8691b834af03090dcaa32e0d4221532e583184cebc241c830a1370cc241ebc49d0aa8834734c83370f8f0b23)
(br 186
(k 6 8 0x830d09041151984a386906942af286d40c254c4184849c18cc1987cd7849183820c667ba6578ccaf8309230336541012396b0242a0313837f11)
(k 7 11 0x20c2403b39061200a9603a9268674283019b107a620e6c0441cdb38761da6c0288a6d6ad70612fe0d30b1ac24ed049a06e0e014b02405a3c98aa02088243b1d0733a10002aad68e6ece2284400908026e24f64151c2c06d1c1434b58c8e5cb0ccfa394bed74d203e4c2421a8346fca0ed7366985fb6b050d2d63b1906a1d6b568a64207e616b7f7e507af098323)))))))))
(br 118
(br 184
(br 84
(br 68
(k 7 10 0x9af208818059ad1829c29a87a808b74a6d6cb85038903da3809c80222375d5162c80445ac6e9ba0272ae1d51c01ba80903290f5b33039330aa3839971d0b8ba02c73462987e7caf4a6a254e41e110349)
(br 79
(k 7 13 0x12018cc040ab08f9c806220787c07dc5b3d07e66039e1e530042500cfc3c8e160183266531fe5290441e0f50be42b8ae18188e0f51959a174570c0f9432c14cc19bb95c322791d6c069f8281f1ba8571f07a1f0f031d08e570031121d7374220a664979)
(br 57
(k 7 12 0x3d46e98832490967824842d662062201ac29210818f80373858492ff47a2c7c0f51dc0c45646c28c3e7c1a198bdc0922c29740c1eaea12a72621745fa51b2cc4d2fd2a7a8f8850f031d0e3890cd185b8503e1eba060c8728840d1c10cd99409030f5b33074a600c7403178acd87ca1e92520034dc30d764cd5d15044165861221035b3302e352f905c2f735c34979)
(br 189
(k 7 12 0x3200622b272a142fa51d4927c0a15c95d3490062206adbaae8120d0f81ea2204524077203d40622eab2215ad8630cfe734a07818ea7a9ba0d0f84403b9214743306a7c0a16d750a050375e322c0f3903a120240d1c5fd0247dc3d6ca461a699a0a007875e0794ad81ccd97c82e35c34979)
(k 7 12 0x2999483ea30e4cc2da38440d743a16d740a491999a82f2198f216248021f1b02c1b1f5914a923a03b2add3130c1ffe1b68f82de42b9e44901f285949c831390f8cc1ea1746c0c0524bc888490183e9ea1b590e4063a01803e50b1866603392902b86cd796fb8f)))))
(br 100
(br 102
(k 8 11 0x3f650492c3e1a3495c5c15e5c742ea5d5ccf164e5a45e5400a9686813927c9f53b7c9024b690fa3001a3391e82a77d1a7d84a72e80f656f83ee33edf228ce4ef2ca7c7cbcc078be3fd60587c5c17c8bc5954a148e5172e804bc6cce5a4d4710fd45f22caddbec33d65be5c45903d2a1485e77e3e07aadb978b281d170a4241f0497f8537ff04574cf2982fd70b762d8459e7a195ca5e271a76b0e417888621f531ced8a40f55df03)
(k 7 12 0x1492c01f4689a54b051bb4603d564718911e8e955c0ee160087d5c115b593318e05d100a160f894b0728e2ea7d346e9028e720052c3c168c0b0e76c5211ce4d32c8882c0b7f050b2cf14848740453088725308df9543929770759e12c7a1e27c0aea8eaa0fb94ad81b28a3018286a035b0d406518eb216f81a6e186a11cbc49fe061c816396fb05003396f54d6579))
(br 92
(k 8 12 0x645d0096e768c2b93e5b0851a0a3880b2eafc62b91a0b971201444054f878ca5823f284777dfd10280bc4546222eeba29c59210d2a7ca299d55f441100855715b5d35ca323e680b5528c572d8051f3dc4178c0c890195c0a0191a5702c4f485751ce8dfd70163624a7275bfae07c60153b460281e6bc809795740c4b28c9603e53c87853a5a740b460bc5be6b38ae81a38349fd99eaf2a0317019a52f103e312f32b8085719b322c4b11591d49)
(k 8 11 0x1a9650a5390aa77d16c24190769c6a72d2214cc5b692489397120e5dc3501ad91265d3996b33549790ba0600f0de40a69eae7d2298061f962ccba3ea0ffc6e94e5253414cb63929030010f1f15c2c19c58eea65b32e94a62474d181cf1ab934475b037903104818882c0f239d41ac592e030f1f035a57b0b550720fa314cd406078cc3d87d2c494a4ef84f0140799ad8330f1f00a59333492c2d5624a328e74e989798d))))
(br 104
(br 180
(k 7 12 0x935a8a6e629cd89bcf2980212da94646b61207602820ea8d34a32314633099b00f333d0a61f476b16458fc25d48d23b6b411a40f53b4d01e353b679961aa4aff84ba915d943b6b410934a0680ced35cc015948e23a5805333746aaf461ab483ee0d62c7f526943f0fd4c090fe8fca3249a928fa8268143f4cb9128fc24548293435498b3fdb50b)
(br 176
(k 7 13 0x3c8580e51c58d23492dfc2d5404c0f58d7f0b01ea16aa09d6c0663f093d0d008387b17367603d42c0ea5c586ed185825c9a2c2efc8c008387b17365e075a4ae759acec0b066b205a5c9801cdac84a2d950445e49167a01d4f4353c1c251604b3f0d0f0b7fc1)
(k 7 13 0x32a825cd8897875025753d1100faf8d0903ea961275ea61fba87e35254f101e96098ccf20781e0a975f1a16006262580d7fc2c2aba86a333c9a23282a585c6b9825751d59c1fd14c3c266ddf04011590e81b2a08123b208bc010063301110059c1040dcc1ee124a0793d73090f24b73010f08e2767559bcf)))
(br 84
(br 102
(k 8 15 0x1b4338e9e408b4cbf4ce3e6154bf4ce839e1e42516069a66a0799c86354102e0da50123fb866f94d0b2900939182120e8b0aac1593c85afbf803093a8755b1d40469dbfae85011e424e53c790d8367922c7404ea676d03d1b39038f203c4e7236ce3c8482e9e837626b16be34cf4220f471031d0e4733d79090ae03593c8063acf9e3768c79094594cd80240c046a1b5d33c011100c248500f4c2d641a8384409c7c4f4379e3a0481ae9ef81e47e50b296f)
(br 105
(k 7 11 0x24ef1bd1a1a164d8da4f5f9118882ff78142c6b8882409a300e54c10b0fb790240111b680e8b1bc2d7c11022b2df9e3600db467cf1b48c0780f3f0b5f3680b8dc17f01ea279c9a60612670729e2336ea0151c1e10821056e8d62d9080221050fa30c8488e058b00a1e0fcbfc8c8203f05e50f6f0b29)
(k 7 13 0x240294858b2079480a04a38d7093533c9de68c1a138c809c221f62621045640de5e6210b2dfa626161a0844c3a8889f943a320a0c86fcd0075da6220d62f95f368d6529a03b4c42de12ba088de170a2c829eb53e19a6856b0b7d60a56c296b3dcd4103)))
(br 129
(k 8 11 0x138c872279d0210504853014052c9c64004e4b612154e59e4d82ef1b7e78d93ce978004244f9f3601db5fc29678dbc8359c4717f5f2f02496df6f002a593e78e5b44597888b9b378d837b8597f91736299be176a0243dbdaca524155b4e41fa81ccdd28fc8d867270382c358b553caf8490b02bd4d280fa5730050f656f0b1b0ae37b281af2b7dcd242daca43c9a99c0f174040e1227cf41)
(br 149
(k 6 11 0x96d9d0a89a008f2172c48423ae1e74424bccf41031ac572dbc99823da859362380ed4249e009411b73cf07c7f09036e79e0358b1fb5396d49)
(br 119
(k 7 12 0x7ef42b586d2fbf88507138d8590b5502f7590939615ad940c2900eda02ddcbe6de37f1046de40b379b4a54caf8de3697dfdc405e08df9e5f0d27f5940b68378fb80f2ff730908b1f7b503eb1e503eb1e56f97fb98594b580e1f0d3a6160412f169298b551e4521c8a6a429df19e0b93166590bd30f2be3914b3c24298b411b49)
(br 109
(k 7 10 0x3808749f0587860b586dcd1a220e884e68d2739409e300b6f4d84213c60a135cc038e84d4819781e9f0582f0bc6f5c4417e793852148d964039d01ca70bdac5d713d0a4032f1b1d0949)
(k 8 13 0xae7907d97440fb286a59822b86f29024e79ed68266608a4045073c06b594b980108b9a15a6096f017c1773057dfd240869d3b52023633a5e1c8a77c26d4853be4b94d625e20e6dd86f1b5fd061420e785220e797885220e7b5b989ecf33d04199cf3db44e97b78661cd894ca42437d246f6faa4096b4d2907771853ce082de8815bce6149329d6f092f1e4710a77d2429049cf1b73004ace78a46c42a596555bc1561412befeca2f8813281292e79e34c8c81730aae6ca025bc097349296b410b03))))))))
(br 100
(br 184
(br 102
(br 214
(k 8 11 0x539d94f7e08e6e01c086e354bbf0dc019befaa8780203424a30d52c0425218059c9c0289481430b10d7c3eac92c810d014707d61092fc043ce45cd18c4ae1ce326e0d0c4d26a720c4dca30d0626e6b420b831b93aed9027608a17727555030624e058ee026a96a600b849e8c4d67c02a540285cf564551c0785f6c79178167ea7a1b6cab34205c2ce4cc05198640b02f94d52c2f93285f24092d94fd46fdc9d497b61ac81c3e53b0311)
(br 93
(k 7 11 0x12f653704a1e3b2a0e51d640f2c801016ca0a8e1b8781a58031d057e71cc7cdc3c641ed146d1f3939c3e009c8d6b3035303f260e824041f07c045e2cb337c2a8a47dc73675a6f8dea39b30f306c734a12c56d981e78be2011f730f35)
(br 181
(k 8 13 0x94172389d0d54558704709d2c27009b9c8656fdf81aaa882580c440887d445f2737e36148aa1f527889e2079e3ee1c8b7710ddac1baab28187103038b29baa9cd38be0f2a8aa727a6799eb5bf14c47258e26e72ab5a9ee0a54c170e34e14956b4dc2c51cf0536a1c5bd4716fd6aa9c87980aa71b81d330fcde5410d02728e27a304e0f0f84e0f393719a514c0fca8961f191541fbf030f02a171f258ea4b031173)
(br 203
(br 27
(k 7 12 0xf8a6060f8d66539a701f0e1f3d0aa0fc7dca42c5b9a86ca23e6d9c46fc594d561c1497c86c00aaa89c85f214c372f1b7064bd9455716fa7bd68aa00b0d7c3c9c848c3370d52c35790e6042c30cdc64b7351f0f30a65e07c7dc3c810d52c55149b859de4b0680d299b8c87b4b27dca7ba33539a502903530883515298f97e290b73)
(k 7 11 0x3fb629002aaa200d656fc594d561c07e594e2dfdb22ca6aa3892c29aa81b7aa7b816532d87981de1a7a82e523c83e769e2e60d48eb60085c2e8f9a81ba043cc2c0d0147390143a170683e02a59ac582f1901e2e60600c7c340d2e80c5d4c0c9e8f21ad7886647e53906a19bf1f00a6a962feb43b7303112f3))
(br 49
(k 7 10 0x12450d47e2c090171940dcd7c4ee3ea621c5d8fb9af88257377110a7720e4c47a03090f4722230c0d1d6c0a40c2400cd54ee431458e80d1a8b95f13b865376fb981a98f8a702c592a433910d0eb68e1c8354b21d9e0628df8c712edbbd696a2fb096be23ef4a0c45c193d0db7e3e1aa581ef287dd4cf4b0373112fd)
(k 7 12 0x7a4f6c67a7eaa816cf1b0cf2755510299b822b2ca716fed829c3b2b7d546daf96adb7114f0eaadea9ee2042c0dcf2983501efad87983e0482f7031f5303ec55cf0f03d5925b7c0c44128883e030444b350d422067e6a6ee1b4443a86879f876cf016cadf555b73))))))
(br 90
(br 158
(k 7 12 0x870e51c87af790475ff6b61df81ab48586f81b7cc3aa830d1cdc551d0444697b9951d64cc0aa1e6f121a5acba14c99448702dfd54d52c21d3d4fd59e3aa1c7543bfaa87252075a074473711d64cc07c483f809c82cd52e9407889bf117d074ec315f852d201e521dc33b030d4ba0785f26ad2965f8a40c70efc5d29034723)
(br 151
(k 7 11 0x796b2e98676174b35aca1ad651c3aa299e7547150ab5a1b8a6aa14d3eefd74cf474b0469639a31fcba3b07c1c9887c7ec07c54cf856f90ba01396781f60f1f217d4b06e73466a2fc7655530ec031952efc441bcf89)
(br 88
(k 7 11 0xeb79214734ca60793f4af58594c840c619940865dca463cb95fdac0c340e51c095387d18024851ce414848788e221e46efe30de423e19491bb818a88b23078373f5bf1d88b232989)
(br 81
(k 6 9 0x534aa8c87298753f0f8903d4389febacdc4b1d74a2359d10475933170b005c947e46161e68a9bb844a28b21d3b08cf22940a399837a34b01)
(br 179
(k 6 8 0x3ca5fcc7dcdb00efc6c03ca47dc34a589beb084eccc6e94bf299b60bcc6fc44790ec4bbf1b397f1557e3440c2981a5ae8e50e999d8bf1b408160be4d52c5303296917e720b4723)
(k 7 10 0x94441e39bf2a83703258167216475030d52efc01858c3af47791101217311542e8a1aa5a9bf800c543f57998f95e12df858787611de4775e3a8961992d1c96fc442befc7c1da7aafd141f4b532321c0faab3c0b678d81505a5c3bf98520f82d9e3ee678e416374a15479170b7f04fd878b1c81f4b5303edd079992c0fa9488625bf470b2393))))))
(br 66
(br 214
(br 163
(k 7 9 0x2ea7d9e43f507b7275db394ec39c3efac5b059cbc81801584c4037e078b64a010142e3dc01bc8fa0b00cc40a8bdf42f318f3bf0fb4b0b23beb1e477862f3acad2b6fcbc044f30c40fb3f05d3efb7eb607a2eb20b97842599f1933)
(br 162
(k 7 10 0x2f80409008ded836761382c5f014051de402e04ec470142de6bc374c41909db3c847090d4861679409da7a9464b12c3c0d52c9dba6222858ee7d24c4a3b87d8273f37d4b4086c06fc0f4343c470b1dc337d03347724b0155)
(k 7 12 0x3c93cc2a83c7ed7e07be84b01aaa3ba8550307a062aa5878f200dd5551e1c0ee9ccc06df00cdc014fefc1e82805552c1b9e40c1fdf832b5554b5b006333b12c077f02160643dcae68a7d83d41725faee0f518f29732a188b845b93aaa8183e9aa1cbb31e509417261386ab901554b53)))
(br 202
(br 158
(k 6 9 0xde401bca798df9e03c223101e430b3f331d40c0f39cfa22977e298b90303d2c2c1f43ccc961f8184303477555)
(k 8 12 0x5c1f03ad28c3e679d4127a1e258881b818f896021534bbb1f0f02e660303c052f4b11bf0079e27cd30a848188852553647925c6df8583e750163f6bf0325a8cdb17d80b8e9980c0f4bbf11190f26d8eb7e06221480fa301df85a69f81bcf33c4f1456d13f4a40b044940b045f43607bac68223a0b8444b0f19bf2fc14e7a7e8ea1d8b0370329d2c654d54041e9986a0fa80827a87d8788fdd56a1615c3c5503eab4e04b9c627e606078aa3e96a60767ea2f05e3a32660befd2c1da7a90275bf031177))
(br 70
(k 7 14 0x518111cc79a58079fc4ab80b034e68c39002734e960a12c441e2c8dc0f8049c1b1107a59c8c813a7baa82a331542f294b065a47dc0cebf3c1f52901e114b0e68f6c0f939121ba0f39a302c72960a0e52c9c11197f3bf1bad039194fb17e29530dc2c0df6fe6377e2939a34d0aa0791ca47dc4707a1e47330037e294b0f75b)
(br 58
(k 8 12 0x1a2366797d81f7cf2ab7ca3138390f10467c66edfcc0eb4565462746c040a0967346074bec755db7d4436064e00c013927078064b1113ec061c8bd2c149cafe8111cbf997ddda7466fc19ac86f460077e361f701011059a87346960e818283e3912e8c550aafe6a21f70d8193809ce52d6402a580cbc66b40bec1eaf2b23b09c1b462c8b21a15030527207d18762903194d0070e14b78371d9643d19330558735154652c0fb8de8f9e37ebe1d7e2992c8729dc87a477555034f75b)
(br 46
(br 238
(k 7 10 0x21ebc289cdadf81cefd780f330740c7df3c07a7a9442394e4c110dc961e330e14d3d5dc065f56ab25a93d4dc515793d52ce76c09c6eaf460cb4800564e51c0c8e80219370f331d4771d56d3d4392dda8892721ceab7be060034713baad80eadc3c58191f5306a3e01394b55)
(k 7 11 0x36caa0192c9c13a7d84b9e321b655935fd8700c47ec0c9f3c019385e326f5adf80208f9e06298e52c9d554424c4f5f9e0fa94822044029f67228f64272528c06339fb62f8fa311f85822138647c02720043f1604a079e2580ce49c1c82d2c06227e60fa8c673b7e360064b0b0faa80252064cc44938623f1903cf1f7))
(k 7 11 0xaa27d9c9b84b01a8867373904a0139778f322c729d3b8283301e78cf0355006a7372387b84b29c9c38a6ee1f67dc3b81a38dce5ac0568e2c795311c6e729a2c81e7a3927d8aa9637f3d7e21c3c02530f405477555035b))))))
(br 96
(br 74
(br 99
(k 8 12 0x1b85eeeb471862f9473945b3d397acfd453053775ff17cd38539b978f5a78b98225b02ca62d8dfac392ff9ee1811870be45ee8e088ef0fd17ba9ca73309eb8f17f07f0e68a389aa7eb0fc1519a38b547390cc3feb07aeb1519a388827a9e9d82a33475b6fd37c0588aa6df2c3eb3711c225301eee273d0420133a75ff230be62a331765c0fd4b8cdffc0885f6727e259388e875b3d11cbbbe054242539c253fc0b0089d140900fbaf1484ad9983107e1e47335b1debcd)
(k 7 11 0x4b2107a8e2a1705ff1f57f11f354edf0661a6685e247a3d63ac1ea1a037acccec2c1fd90bacdf3bfac5453908a72f10728e5efd6672a03c0090b484e34a9c040107f2a4c5953916a7691feb4b35))
(br 58
(k 7 11 0x333af4565464e8094617cc2c0c0307603117f3d0d674141651c5d598ec34df15030ec96a335270a606210094fd1c84094fd1fad642eac95c0f445903c4f46174420892842127e2703154d11c870545f8747591a866765f833eb0c35d1fb3d3b046528e1ce9eabf7f87035b)
(k 7 11 0x29cbe43e60a6fa68064f17305f3018f5d668d3cd97c8b23b1342582935bd69c7cc238195c37a81a6ef9186a031d81108d1d64763503f4ba87067d676071e6015110dc8e72fe2d7ac3b1525918183e390443b259cbf81c81848532dbf884c43e466a4e02a8eeb59054ed462f9821153d027150687e81d5f71788079fda8221f6bfe43d6df034dc3)))
(br 84
(k 8 12 0x204144e0305c3a6603d5c1607a8c9f603731902a060e81d0191949981d030a93803154d102160421e52019799180f3327d8810ef5a9c0dcc670c5d0cf94408183a2940999e8528116c7403e421e111d0845ee06408745ccfadac0e8c83d4204144e2a19a33ac47078755c1d0728e0f295b0c99d29467282a195d03006d6661383432064353ec27069020f8e8c818032905c3a036b00c3a3267d609c0c6613ec6534088c8729ea0cc0bf80ea7a88e5206b67a2389c9f6339dcd)
(br 48
(k 8 12 0x192f2ea582f193309ca30503c0fa3258ccf84b19ac80f1ea5d18a32f195761811c546eaf46330b201050012a9c8a62507a7f3e8c9c009c94c9f2e8890e08ce7777e1e32961e202247593314f1234a7cd52c0a6baa37b2ca5a7c9c69234d25d0166a3740273477602d54527a2ed3a58281ea22e884a8e95084e3121ba013907a58568d5c690295d0fa306e1f948799808574e49c2227e8c21690f4b19a5)
(k 7 10 0x647cc190197c832e20ba327eb8611d5cd1950009c93a5d18eb2e9382ab3c9d2ecc594d0313e22a300c1f044cf277d156e45272ba339a0e4a40335e0cdf8de78b619298fd0009c93d18395d193f528c66064e4d12385ab85b2f696fba5)))))))
(br 196
(br 174
(br 190
(k 7 10 0x30c850f122c018e812b9350700c45ac01ed66e1600c5aa819b3618321e204516b20581b59980f6b22d740d84a2d648b1d3b0dc2595e6ea6ee08837160212c8412371a834edb58eccc8b5507a1)
(br 214
(k 6 9 0xc72d8e83b2603e0cdc5b091721d259fa89625a8493b63b41b8888038309483b5124aa00c34ec5f83b95903d4062aa482dbf89fa95685066e1a8cd262e5844ac7554b0b)
(br 58
(k 7 10 0xc801072dac998cf2adc8a40c0ceaa1e11bf1160385a88172601d26161a8062d56b4555b4b01deb030a43a667617c1645aa945260a6f9bf7e4283a06074b9357f317d3dd66b41c198784464010040e9e203af83a05819986e0481806540dc3c8e168b551d65d35936b83)
(k 8 12 0x330601e03b903c74b90ea38be4a879bc1b581ea45846d4033700ee4bf2aa5b28fe62aa7a8222a97e2ed524a1418960385c280f072d80f072e56c2cdc53038d24b06ad2920b91e847b23c185c9800ac8a4cc03c1c026a9600564154552107354b004010f01cd68e840f2c865599fa8014b55149aa4812a3875649303c3a0e6b07163752c3a03e2be0e53079b99e03c18481d0912c4ba124973070a22002b2662f83c029612c0f37db0055684372c8ca2897cbd40f0b9b9aa485f5901c0f3735838b4f7ad))))
(br 169
(br 84
(k 7 12 0x1ab580a470b8d59586e60247e471ab59181ea05cd022015b08efebe6797ee407025727a66e78d849c3006cac37308ed64607ae694ac80173669ac920b91ccd248fe8c34d07d5ac8ca60414aa804809dc32525b2306b060c8181ea030d5f13)
(br 74
(k 7 12 0x1290079e0fa3eabf01291b0810d9998e012a81f1011b03cf17e1e011a22f012ff11c1e015529730061ba58977e03c8e96aabefe24d2c6e49949fc2e5556c1ab4409024dda404a48e8400554379e0dcbc0f00aa949fd241f724c02e6229cc26360588f880b481cd4130f23af8032e402d26a095a43c23472983)
(br 64
(k 6 10 0x19245092544b66e3446aa2962d800a89fd2d95423fa4aa801d2e86b4939e1666e11403075159cd5083751166a21e67f4983)
(br 194
(k 8 12 0x15c0683131a2b2026b40c3db4565463b81ab8960d0b8dc3703196503c9a33c0c1e84149fccf736519e5503df00f370680eb6cd2403098350183c18661aa5826949568d7e2a97f9e0e06ca15a53662cca40794b99fd9525bd43480c4c0387884e0c1a838350751efd080755006277e0040307ad022033100dfe781e0109746030528c069a52776505573510090369cf496fb)
(k 7 11 0x2f9be5983c4270601729adb3490cc1b8ca587e69dc9cc6e06018960a2ca4a38062eca2b9d6df832340bab96f7e841487dc0751ad05232772db99fd9414d98feca006e79fbe922b80c358306e354b064ee39cdc1fb07dc1ee56c0d94353455c085b96537035ba1132f155)))))
(br 168
(k 7 12 0x15a07b8bec9503c05cc030260295833ff6b09302290532a3d02381e18fe808ffdcc01b3e684cec132286e4fb04b0a3713010321391e8d2a6e00b9b3aa80c806d6490173146518c83aa30fc0c2ec181e6066a0f5a00d06e6d637c0087b9b4a4848922b40c849f628c370c6fc0d95423b13271b)
(k 8 13 0x249480d3d2c85f3d1d09847c300f34261991949d8a29520c7f491d82973818082903950924ab594d184a99065501b5f3f5c9442400603d60f37138be5ca040c4181a1deb3f3146ec6c5c809723a7a12320781852c6eaaa24f4608c76065b03b0ec7c46caa0b38e378b01eb1063b8b3d5f00649508e3063603b5b06491c68424a8584264eaaa26a0e124d4020040cecb6418193100d068a5d8642335071b5111))))
(br 190
(br 180
(br 169
(br 109
(k 5 5 0x5cec179300cd2019d848a334a98b9690f37)
(br 186
(k 5 8 0x48dcff46b4312035063513619d80fb89f37f1af0f11ff3602aa0930f35251f56b)
(k 8 12 0x34d1601848a31b28e24bf5ac39a600c541a12769a3c835a569294ec79348ed341143eb2a31b095430e07a9ba3e0f89106814758807adf8f81f1f50f23929dab8d21ad0a0c610d8364b7e07a81fb8b184fc4a1f361284abe28ff07c6cdd12af8f88a30f0f91ebc0f2981ea4721c69351f251f56b930ec1f70fab581f76b2151676895f707dce644c58e60b8d62efc891dcd87d494d117ed268b35b1007ed1efcb3617ec947d5ada4068cc8433e528c33479d3b0901)))
(k 8 12 0x5183f2a01ead19353871dd261f894640107a019b00f6b3daf3b1372628f6c04a32bec4646ce4035addc320640e5406d18095e0feabcfe1d4c238faa245081a7ae7448184795333b5b0928c0a5183492c7dacd42385c3b4205268351f1b44a8e108eb5c3c980f88e12672a355b2c4a31b20da21ec1d4b35696b0ccec084be5860bf70a1a908f8813b6108fab5b4c382f06ad2434a6b066422558874a309a189018b))
(br 176
(k 8 12 0x1e849527902384a7a9e9dad8fe0117e7e61f11b03a37bf870da361bc3807ac3f1a61a4e07e69ea7eaf093d070d20717e3e36796b418ec0041c6e8c33519a4077ae942677120f8351d0706a1d6d129f835b11ac74061e2c52df8fe43d787d038da266c8704e26fc7e46904c0c29e248b0d7ac47a76bbf4ba90034fb01c6c4cbf3fa1dae0cc3007bf0f11b438090d008359b2f96b7903d48e4582e854583f1b09eb05c8f3ab223a740be6b0c0bf5b59999a1af211c14060d012069fe07a80d0c6a334d3c37f83133b0b)
(br 188
(k 8 12 0x1060d41d543cca90679011d5920cca881b10c809d8374a8f9d41904b0f17120c963bcd22c6ed63e202aa1384e138f9aa542e8fa4c07c7e49cdc647f10beebecbb49bfb862a35f73446b621b8c808d9c8833f409060ce0473818ef5806e70d43bb3420e00864199da0c25c723c2801e2fee3f2ba361d11de4241983e9889464d03ab5470fc99b6258e8436202096423a0dfac21a135078b87)
(k 7 12 0x116b1d81d8181c26bc0bec25ac7f4f50690bbca0e0381b5876321202493451b02247836b34c61bf849d85d78160105f602f2034859ab5c180b6b797f19c190d41c24796d9525f60237367230cc76b07458c311dae4ed4836da7a8698789a6096b0c858a30f120dae2c018488b79ef0761e093307af87))))
(br 168
(br 169
(br 204
(k 6 8 0xd24b5312c983e148783e0f371903c5061a9294603258690f3719344031a52cd6c4043b09603b900a7f8494b355b)
(k 8 13 0x2bd19a426c04bccaf09791a60c1aa4a0c260f89b802962d83e2179307da79b017911403023ea1a3260fa8096cfd4b94f12ff1265baf5f8a4110b824265fbc801bf811f51d4078fd97281b116c271c330d4130db10c85212025fe76349243d0485fa92079143f275e0781e920fc98fc2487981965569247f4062bf61f6fee329247f4bfc01d685d818f8b5925fc404a4b103e4c694939c324a5ce0762022043c311f06ebf6030119bf1b0af1fa1f9548ec3b1312c76d616f4c048096cbcc03376589))
(k 8 11 0xb8092a010a81901172ff12a23b34040c95173b44832015512a1b490170183d7c4f46d1442531bf1b191144b018fa8065fe19866252e6c43206760c4fab16d0644ab109562077e362580e240444618c803525b0a52414ca8ea81149e8a317c4a43d76020f43d9b7d408fa87a639b6543351ac42e0f012ff6b00301df0981fd01298928c0a588cd462c47ed4606020b9461e06b3d5f11fb51818c81f588183c068066b625fa07a7d010f69491b09))
(br 180
(br 169
(br 204
(k 7 9 0x69352187a48a31d8786467493f0fcdba0787c94b90787dcea7261d44a352187bb81ad88d81335c19626b1fe095fc46b830be2d63b354fd1523bcd1241df2892695929d2ea694b1651fd01)
(k 7 13 0x495f763d204fd45e204fd424a19797f8810d1a9027ea0d795520686a09d3a532b341a825240219c31fd3b03c1aa043c1a87a4af883e09066d19243ce3fc3b24bf88783b0f813f1848107a8fc3c3f26206fcbb17a876a5329247f5fc43f519f42434a8c061e3202435a20b23b1fd65019ad8808d834d48ee94d6258020625c583b0f01a189603356589))
(k 6 10 0x971de54498d84844ca94644818084a981f9502a3e6a0782e1a879d95436893f012b5aa86c7e4c2f17f8ec360926a3eaa198744a0989018b))
(k 4 6 0x88801b58027651116d))))))
(br 184
(br 180
(br 162
(k 7 12 0x19db5a83236032173f0067ec7d4190190bbb8f5fdcd28d5619a508e4a1fb08498dbf9ed8cb1fe8eebcce703c8eb65aa4c933f2511ee1f23f0119ca305beb0a7ecd83080a7e819cb0fdfcc6efc128c29faee25c256c0328c51c09d8681f35d4bd594632023ea461461e475b21828c3c8eb65191cfc2494dd2291e3c01e881a972f9b26aca319010f3)
(br 161
(k 7 11 0x92d80432558b8fb81707c2e323ef9a2283e192d8047de940fc99720207c5081a2a48047dcb61e61847c018485c1747eec657c40b146321e177701e32018b80b984f5aa7c4b2601102d205cba0bdf819da8ddc315185d731f1923)
(br 169
(k 7 12 0x8ee6f60fdced4006adcc5c23808027e460947e361f83dc3ef4a11d461f5a5463ef7208e07ca7925146491240f94d1793f0f3007a20bf63c0212866fd0c5f81925bc032ac9203e5035a2f27ee63491d0e0ec0c00ceca1a389e5345e4fc8c3c127a2f2491ec2e0d3b470468e1841fb21b460b89412061981)
(k 7 11 0x18194903dc3ee2e87988eac0aba90c0cfc1265c7fc017d0650dcc39a396a8a075d97b4507e01ab0f1f438638047eac5ca307c0fb8f9f9461f01ab238b00f301e792063253c9f252d41e67f461e07bad42d454fc1f819287980f35a8191a3ba8626892806d19283c87991247467e1e28c8e2c03e4fc891bcba064a1e61284fd253f2347095b))))
(br 84
(br 188
(k 6 9 0x2e920883e111ca3bc85d11031b23e204e68c33a3902a60e6be27f0911030d0d97485c55e4377a5e41759970215d11294e436ac2946c9c1753015a54fb03ebb56031119)
(k 7 12 0x47018e817b9156f262a600bb7ce6ba6ade41feac8e120349dba6212aba3202367207e8e0f55908cfe069fbc858068143e8c2c8a87e1a8e0f5062a60464e623f5b0375156036ad74c43c8a8f21a8e0f506372058466236188fe7aea06220285f274061605c221a195d4f56fdc84fb07a865ae9881888d88e111d0cb0e6122a19031101406028c809030d0b816f))
(br 92
(k 7 12 0xad651772cad49006196524aac5580c45bdbec0314a32920ed58ab0188b79fa83aa9832031166b28bc47fa01866b41bd180c03d1448a549190443a4fb44b30375ab3f50d1752b5940c590181f1d0e4dc65240184474192ccba06eb56df77e51996061b9460f525c2356ae81baa9832ab19a56dfd5809c8924b866ac6599451bf7503114f)
(k 7 10 0x6437ab156a65588a7805e8818069214c0f5119700f51753059b8220757be0323e394904473560653ec1c9bd583e39490641c9bd5c69fa89f60e53dd24391166e4757b60110bafbe6811733ff4d580e51c5565460b82a1711a981573118884f7cd39ab1f3796d))))
(br 180
(br 114
(k 7 11 0x7d64e1d4c28cde556c07df24fc4bc9946b10128cfce41fc394602a62e858808030bc7bca97cb48c90da35b091633658b980d690928ce6093f4987e93007ca12320c64c0207cbe6a67e6e1608aaf12970090bb48086845572ea8c0f83c3b260169378b)
(k 8 12 0x34a54471f80416061b51c4587e13421f30da30a30f4fb190a13c84d18f20308e06de0cc0858fa80c849c947163c84a451f819462a0092f1a1a3018694632163600579470b00b0547a300fb899f8168e1206298a68b0fc795b09a307e26790240901810b0d0079a042ba0612327601ea7e930947e12a628c07e98240cfc32160ec5547170e21c124a3f28d6c1f84a54a30124c1f509875300c0f53b21da407af28de8c2ca38b89))
(br 188
(k 7 12 0x58824ec5cd8e88060f276722b2a0e49c3b0da3037523b190408a6f21206012b2a37900e12062a00e12061a19a9040848186864ee1c030a9112ed16723601835d5741d81eb532e0d2b40704d481ac80e00f52721a031d009878b03932726e365d21a45c3a5d688788f98212f1043d79a0b187b7170090db70a222431e3d20f1a979ab)
(k 7 11 0x2ade451ba8056c00c27049e868387a2383d5640f513035e42d7c088ea7266cdd581b44aaea48913ec6c335642eaefd7cbc0d818062a19003cd56ac876ac036124c85e886f0e06012220d838370e27ad818bf0714e1c4f5b37abdf00c2da1c16062e84e8c340596c24640dab3b6f))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 6) 279 (0x400044002100000000000000000000000000000000, 0x2001004010000000000000000000000000000) :=
  (br 108
(br 152
(br 124
(br 78
(k 8 11 0xc867070023d19338787b815cd808010f7b12e0205848010499878c8bb01578631980cd8899c6c024f47e0af525f62b0110c1d028083a7a8a9190ac04184be4028747cdacccc60f360167e32930cc110e97e90ec20f5e4601c1408c1c74231e86c44c4028051ff3d6388c3e1c638387d1b1e8881e8283a1c4f998660a761ece01e21e060d1a8f656038e82b839182c9300ece21330f05018f)
(k 7 13 0x18071e9327c802c07ae9f20200c1c74018d8883d3c400c6e0e3a39c0c443d88a07eebc1cde643c8c1d11efa0163e1c0147fe3cda0e1e07bd80a23c1c74228d9028fe83b690e00c14ec1b8353e661bec8760a0f1e1ece358060a2200caf4787828c3af0e356bf8c7abcec074fe35edbad2f90707c55e00a85079b0428507af2f96b2363))
(br 94
(br 174
(k 8 11 0x7edb5f8f6016125e878d8cd78078f980b1a07e1e037f54f17b01e9e21fc3fa1f1a32da07ec7210f0071a10c3c029e2f60080f51ff5ff3741ff0f8d1902a3f98e3fa1e5fe6e8051f32ff8ece717fb7b87a78b3c7801e7bd51f305ea7edb30c7f5bdcbfe3c0781c5fedb0f88f981f12f91da78b68d13f3741f1e0e824bfe0c2426ad1024211dad1f307af2300e1e0301e038ae1cc8bc407864aebfe0281c7cf542798fe8d67f4f13fb8fe08c3c1ebc1bbf2f9b5)
(k 8 12 0x44e7015f46d91838482247919880fcb7c4d242e43dbb5ebf932bc0f957ad4bfc1d141f84823117d1881e0a84838c819fb67c0a1e0288b622481444b536a3c3c6d11839a9e8070475e03daa2e881900cba19071b01c8c4783dc823af00c0f6a8a6a17b5e3e87a0f363601e6c8c1fdef405430159f9c7a7d1a6865fb383c7878586e0ce362343e3c460e0a23c3c47ba23d846b429ba07d91f5b6bf4def8d874118380c14d400c16d3ce078bdf40888db5141fd07f63c3f07e1efa0c858d936db2307d101))
(br 82
(br 194
(k 8 14 0x86d10490381878064508a1084ac83e88025616005f48a074d875b480daebc00f22f5b5b4c980609b23eb02c0dada404cb4901d1a2ae8bd6d25996a5aa2ef8f51e060e7fa57892930397fe78318f1ad0ad9af1b2ae6b1f301c03a78b6abc03c2c7c693e4ecd4bf1c9522f5a8071bca3483a0f079303a368083a7c801849966b1b9e3e8e45e375f40e8240cd12f072ff01e036baf6f713e44f9d93b19)
(k 7 11 0x3ec3c3480c748f3b0e5fcd41154c0ce508d3e401e3cbfd362194d3e40cac0e4460e3a6a0200c3c563506a8f07e30061e1ce12d2048395e8ba2064244f9012b00c8a08cbfd84036f97245e50ba452ff93af356b01f1e08c241e1aec8070922c280f57038f997a458daf3b0b))
(k 6 11 0x12e0fd3db446a0d8580cb6ad439d8fa2060f8f87032360cc387880b8f07b93351b0671e6e8c8d61f2c873442c6a074e421d2ccc3ced03196b8d))))
(br 162
(br 124
(k 6 8 0x6c3b0461e1d1a47a4ed65207404bf070ec640d034eeb40f838640db380434010387cddadb4034046c4509d0c477e0741e3202938611f70129cb)
(br 64
(br 114
(k 6 9 0x1c9f9d09f6f99d3b23cdb660e9ecbc8509d2e7b09c65be7542f018dc2eab85f072e90cb92e9f138dcd9429a875a5ac6b2bc1d6d2fad)
(k 8 12 0x52c2920c4a6579d0e899aa1b5145627da03e4fda0280a962f826da3094ca4ac042b166ed2b131660ff695a48d8c8292b0b01e921267c0a37ed02919310887c3fa485207fc7dc1ff9b0f8b6898095ca8be005267fe523f8ff3faa6780fa187f6bb91a404bfe3c3f9e8d636af5f09b013ff0c20cb4b58db68308fbabd6a7fe529206f3c14ee41d012ff8f00e011b57af8920097f8be0e809ff86967b59246db4af0951f16d086956b1f70021e71e5fe2d49d26013ff291335))
(br 82
(br 84
(k 7 10 0x13e43211e9f2561607c02572a1b7341b2f801cf47cdb7b87cc071e8069d2f130c644ed68bf4300e86db87d60f8318b0581c063d3e4d44a8a847a7c8583e1780ca958365f478025f3680253363ad5c47df5a3d247cc23c062c8f07c02ae0e9f26bb201a27ca3c04ac2c2b9511edee03f1696bad01b4adc804bfe3c7cc038087a4e8f4f93585)
(br 194
(k 7 11 0x12452ff070301c8a6a5f136b535056032a136b95a8f8386cf59a8080f930ae5415ec8f8cb688a3506b2b01953440926c040c768f93602368e8c89b08a1b8fb5daf58031e6a0e9f27fa0d64c1b83e572a17f9aa489e20ffa7a8bfc048d235ac2b2f119cf)
(k 7 13 0xe6a7395a7c80c793601006557c1d0be25d1091386d4797f8120387d87e6c5fb50ae0e3480c9d3e4d43713e4ac14f943e2fb7bcda340fba3c1d3e40c0e97e6c6d1b51e5fe3e61a4f46239a3e2c1f74783a7c9a80809009480fcd43f0fd95a1809fe3c2cd10923f03a703da33e0f9b9aa35465740fae7ad265c9fe3da42fbfa49a83e2f8a51e0c85e21f32ff6d012b956b)))
(br 76
(k 8 14 0x189676cf8c806028ce58ec9509da213a58cb580241c0f1019b1b03d1f79b578af1d832d2d6ad0f70fe021a5ad5a32379e09d0c11139886e0e9841d6927018f0321e1381ff4d93c7ad4f415ab20e3a2fc3ec3c6c06df84e4519c1c2b41d9c337e1ee0d2f61e0703fed24f1e02be0c81e0d2d4323a0e01e1f3f191147a0f8670f0887dac190f1a716a1b5a0e3603f3e332a04b838ccfc469c00dcc45141937016dab)
(k 6 8 0x2541a838788d91ecb1ff54ec270099c17e0e0602344042c8dac3d8752a020f6031e184048c9c05f36ce361aa1d018f2307ab)))))
(br 157
(br 82
(br 149
(k 5 7 0x7af80235691888f0f0d494156d1f03eae0fa48de479bc2c47949bc94315f012b)
(br 169
(k 7 9 0x5d151b89601c075fc70d12c8d5a8c6de0e6e1e05f59c76900401370593f5fc7070a40103ec6cc6de8ba217c0406c280121d1892b0acba2eb485fe460d21ee8b6a1a45662450116abe5a949b25d6f4906d1e0f5264207b80af80fb0f0563fe02b96f0735)
(k 7 10 0x1d1b292070d01f4407948698510cbeba4e1b5142a0f03c6b5d5f490de5fc7070dee2232f86d4531d7c1c0f1bd14ed5f491b350076f0f0757dda17da48a07d1025290757cae2437912521e01db4de2923007436d01dbd140a5a4f41ff4503a3fe43071bd1e23315f3501)))
(br 163
(k 7 10 0x351f0926a8a3600e2a3e0f89fd14f43d0fca826cfe0e1e7a0d9cd14046303b8423114046305708f893e2543c2aaf86228c60b320157f30abbb5c5261c0f4a8570e4aa1c1476814ed3563493143187c383843199e8c436d7ec65e0e0365f67f0745016f)
(br 190
(k 8 15 0x359a83b7307407d12fab22487448d7541d0741c2f0117c6f0127ab710ec01d1f3d13f0de265bebf4515661c5787a01296b89e11cc68839780a070340d1aae8149cf4d13455c45052bc1c2c1d17d1ed622ae4be0a06a7e0a021374fafd8fc3cd11d07cd41ebc1d3455c1ab69a2184421e1d371ad783e186d478da36d78387ccc389f21481a8fe1d7c7c47cc6910b470ced1bf4664369bd84428908a076fd12f0163)
(br 91
(k 7 13 0x27358d06b0e890d552270ac15c754029d9330f9629c7a3a0f0da17d9157e34e22f011bcbe078bcbe7a4f561a8b74491332c317879320ae18bf455c4b0d4f4355d2712d6e25858e8c3cc88a5ebe0ac644843cc8bf46578489015a66c9be5deb659ab181e4b254ac4fec9620f96e8bb23fe27357149)
(br 208
(k 7 12 0xf598703e1f2a04507e1e8c386bd19508ba3121e81e0e1f3503c0f452fd5c684e00ec62a0b1f0d44fcaf081b61e641d8c3c3f4270dc49351f0f50e4b98c542ac9cf57c7409da7541bab8960ac66580a1b61c1d8ebc4fca8d40dc6a0fb20dc6ad6bac7861a6542bcf8dc6d0587990f71)
(k 8 12 0x8a0a0146e926a12614ac04351b8f90a18d2c1469838c69624ab9b81bbb56634318c6b2a7871eabcf8791e01ef462016f05fb269158c6921e83b6869249e804a40dc1c04633d5f1d07c7386c2c04438e8c58f248789c124ac9404a426c349c21d2cfc0e18e7c96353d0f06a7a07124ac057c15808020082b0b4380494a4da3e4a8075f011d0523d7d0ccec9f02c393e921e98a058058dbc028058c63c56d070f1ff0fd))))))
(br 177
(br 176
(k 7 12 0x9d8c9509c642763c318c318685a56bc6ec3a543748eac04214f6e356634b087e14681a243dc6d584ec61b32558d689e112a138cea9ba27ab7101c4ec65e37e24321bc740d0093b1833bf802dd1b9b374dd0b4ad78011dac66a3fe138cb7b8a482ec64ac0ffc79a80cce958d49dba0201ff8f01350d7742c2ef64646a1d9513)
(br 196
(br 82
(k 6 10 0x1382576888d825273b422dd039bb26366a0bcac430e93e4710df6818234f9351bb0a03847b28535377b58c04dd1a9bac6160192f012b95)
(br 102
(k 6 9 0x32214f643cc93e40c6a138c29f29319711ba013b5a41fee21a8161fef600801450346a4a5e62202a6bb2ed1963)
(k 8 12 0x18b96e1030598a4655b1444c555bd84e02bd99622008011f1579084ed246c604f0a13bdd584e11c502b7b02e58c85dcb0f6111f32dc0b330a038ab1a58326e956c5113327c80a8f402e35608e2cc83b2a00c02e2190046e808f88dd87af230361392804bcc1b009088b1cb8fe3dd592a1acac640c9ef3419e3075ac5d0ca1400ae885eeb6adc4950cf092a6e8581dd72b81a1d375843ff3f93d436435a03a580f50288f68083a2719632f)))
(br 180
(k 6 10 0xe1248e818c8c74949cf40ecb8bc71490262f27bb07494178e82b278923010561597807fe3c0dc5247f40bc64ac96546e87f89495010b)
(k 8 13 0x3dc2f1b02e3c0f705e3b02d7a3e626369e203dd1e3e22ac3dc369e2138d01297fdfdec2719631ac16358d8990e058bc08f6de8933a36e21a80c8a0b8daf002e600c78730363f0c07c1ff018f3b46dc5247f43d0446c540c69222368a04f1c00a4c7800b8a481a2636165fe0634911250bc92bb04494048f0bc065403e38951312a261ee0218c261a0fa4c785cd8010984e3fe1973254161ee07f44a0b010049e3c0b13d40ecb8343b13bf01234f9))))
(br 117
(br 202
(k 6 10 0x37beb3c442f0a8f8d80a0d40ac6920d5121d25273d1ba056c80a321d63008c4c29392829e29493e48c04190f8d119010b)
(br 197
(k 7 12 0x8753888022de1c640c76e330f3e1e7e0088f870583c5121e0085f6f57c3e88330891e1f0e3b8e0c8038a560c61e114991211011f301e0b190b9572dc2d758f0c07d742c1487808986957059ec110f83c389ad742c4c39c455c5b85aeb1a49a806c283aba18c743cf43eb7823298917474e75f0127)
(k 8 13 0xea243eb69bd8c0418db45203b7808c8028714c025201c050e0f40e02c6de4624836262484ca42900a7e63d6f0045312005c6ac6fc59901f1018f0046c3e808920e985fd5e1f9f47c61db4012be1ca43d01ff2fb1f839f404368f883f307af876f630f2c40926a24828ba4ec61e7a014f407c9e9f43c0402d883856634579bd65c66437bf80a7e1e9f47d1f13780b187c3af80563e8832562fb1c6e051ec6fc71b912c50599052006b5bc6abec782b18780e3180e27aa10c436f0719350b)))
(br 102
(br 64
(k 8 11 0xdc16634a81ea09d7c1f3e32014440c11474590f8705a5435459d68f887c38121614ca81e980e1f0b1e50f81c38be2fc480e060223ca42740ad90fb499d86f193728cb7859581ac642e3ced0930f05b597f8d83e071f43c8ada0f40e061e81c07930f4fa0083b187807498da28ae9d3d822ecb18ff843175841c642dbc02663570f3d03e542ba741e6267b0ff81ea1d958c859481b2ed63573d0f139ce0cbe85869e7955f35)
(k 7 11 0x1126d11225ec37e58c81b368d60fb8ffcd61602c1c4e85a28db7a7891e02c7dc7fede8908a6ff2b78de58364481e69b1b1f300b6b3ff3f86dbd7c4c2be580c192b9be01e1bdae81315c165f7beb15f2f64570349f35eb0d4359fcb1ec22ba139121b0ba60be43e6be08864cf9e1aa7c010589803251130d966b196fed63))
(k 7 11 0xbe6a4480e6b9606cde6d47a7897eac8d3580e6d11cc8026f07e3f2f141be661cd3031322f6b8912e7bc34ce2f080e3481cd401838530336624ac0444f091e2788d836de0e16260d226426bf0a04d7d74f49c3d3eac414098d836450fe9d68f236d004161111e9e205d79181d010ffcdb1b0b136f0763)))))))
(br 124
(br 114
(br 162
(br 188
(k 8 13 0x42572a14b3e2a2e8cc1b750d110f6660d01878061184475cfb3998e81f1702e26cfcb8cc6e1f260762e518f44f99ba9f878074cdd4fc4459ed8d22b7913f2a763e320474e27e9d9c3c221181d1ff0748c7c5144507cfcc11339149b578fd38d8c210a7c3c1a064bc1a3a7a0e0cd47763d1f444230ff8382ece6905c13dcbcac2ed28600ffec9f9a4bcac59b48bca81a0641ff2981f64bcac35bc83234b5d98bb0833174e8349a00cd22e0db311433219597e0cc86c23f1f1072f1d01)
(br 192
(k 7 11 0x3d22cb8781e11044374b866033f0f5f307b08df9fbaa683c8b859af89e849260fb9e87a120cc8433a70674b3eea7e1e1f824199fba888c81b0f0a61f20bd665987d8e8da282b43ed5e1a36121fc341e03e4347406d38673e2b1175070f41b0901a3ee1b2bc940f90345f5ea68a09da51f776cf85c030ac067e1b2f4327)
(br 180
(k 6 9 0x3a0cd843c02ec2a6120f4bd44f9db0878c82e23fdcca3db5787c9823612186925308031f7433d27043458ea55a414c7d48c0befd0c6b5d730864e951f76101)
(k 8 11 0x27075d409efecc4cd681713ac9dd7a1801c06fecc008fa84f5e76466dacc06838120349c0e8b5e0bd40d07019b3b1b06c298b84d331144d9f0bcb88a6e1f2607e362207a762e3f0f190dc0bb0a98224a0c4bf3f231e45c313e888d8791703256bf2f43270111d1ce3f9b612305c1988b08223a739f49ea86fe0769ea8605cc4178b1d0f705c179b03c019397e565e0ccec5ebf43b4f91b012d))))
(br 92
(br 127
(k 8 12 0xb43ccc4adc87c1f2e1e83f1b919b780f973c96b5866033fd87e01ef86607bb49be1d573f34f7076697fb0333f2134a7bb6856330183fad0ccd2d69eede199a40ea7bab94866034f90100253f6854ac451b34e852b07aded2228f41b315d0d13c3a4314c86ba064e39d3c520b1de566901077d2e31b35eca5f8017d6d1e42198df96865bf2914c229efff7615962e3b307f669c1493d940f0e9984fe90ec9e3b667a0a49eca1c55cb7652b01eca5716e7f6572b10d2ad3b207ede2d278884f650f33ad19)
(br 107
(k 7 10 0x334f7514e2b1f8b586c3a020de4fb3091908ab96d0366232ab4ed32de0883c3f450ad2ff5d818d845753d4f0706c188fc64461888968c211ae8fca4290c4742a2c4ec1911894a66c613f0d262451b6f0620da28f57cc3126516bc3f754f27)
(k 7 12 0x13e1e019386100b793c038524f4d01a74290fed3c66cc7400dbc9e0e00c114f76f148469f2024a8742b808fe2d2788f6853090deae29010fec808806fdbc37b0948229f6632560181a7650c67bc27d980310da49f66323a07fa1454291681b00df87b0e97ebfb784a128da7ce93988279a49c7413d76444f112b8b)))
(br 192
(k 8 12 0x222a0f8b06e1b838643c08dd43c42c83c5e4549d2c0f006220a878c8120881be906d3c42454031ea28674f10f407d21e0f5d48c1c4501801a2af9a7888c079948455f33d03d2c07d226932762a4e1a2983c739894c07cb38cc7a1e0f41980cbf4961c0319b383a1531118f05f7a512c3c5e45703ca6bee763480c3c878463c6cc646301bd2528a83c5e404a3a62531d63a5943b3032717)
(br 72
(k 7 11 0x230709ca401abfa56e116c475bc05b08742715310d09f1bc78781e215274b00227290071d152281e24fc88fe0ff3e0e3e2221edb1639d72fa0f8c574333b03ca631044112fd2557c38951bdc9145887e1db4972dcb7236321de4a41f3e92e760c48a6e976f6b931840319b7806336d1cc3301b7866036d2f90cc069f2020de8a5d032717)
(br 202
(k 7 11 0x2560ac2b1394c8c581d0103c6445115bc524e1a23c3c019bc3c49d2ca909c028f3b1e4a53587a1f5f16c9db685bd2bc94a14c1abfa31c7f49d948038d00ea4228068601bf0017d22dfb697ede0188af613865a4a6cc29804b11eb5b78a4192c47ad6da0ccd27a749487c330680f192fdb18f3b3fd17)
(k 7 12 0xb9180f83e02762f1e0068dcecf21e0e018b07ace1f4383e14c3c61c1f6b9301e2d2078ab83d0f9db5808bb682c8b834ec0d01d4af4c7856690117b3292a408419e9b10d3b03c8a93c584e960b49c341d949da0f2996ae42c9d96ef20dd2e5a1e21625a76d7260b20f12d7927171f3af))))))
(br 94
(br 117
(k 8 12 0x3e5337198b8331706b1201f29ef205cc9b87ab80fd879b9126a6c8cc5c040a99a24060da4f0f2049e238e1a09ece1e6e4093cf201857d9151135070ad4f0b3674fe310246acd3eb459a7de8fc83a87eeb53cf61723c21a04dafe07cc7a7b3cc87808c1e047e46d37cc9663a9ca570710d8efe5e2341d1f9603c1d123f231c34da1bc40c0f11839ecca7888282d3653de407855ecdc3ce18f211948f9811652f1741fe699902a253107a22ea9e1a0021fa912907e1a911d48c07868ebb205114f8927)
(br 105
(br 127
(k 5 8 0x555c0366f0d2f965018084f3d1327e034fd3c3e4990305)
(br 107
(k 8 12 0x11045ad940613c2a890f0e93b812788a6822c087a2285690e5819fa7888030f66604295d4fc2f8819ea787828012288ada22184112f04665bcc465658011108c276c33b688c338fe9bc118f3d00f8f6704916c410f48be46765033b011338fee387f0fd9c7f5b40788b78c247330231d2223090ea7a230c7053d670f01e1b1143e4fc0f22d88050f91761f21bcb031d412c703e5146687cf2c11d687ce640fa9f914bbc7e3053d114f07)
(k 7 11 0x1444bc1340b221e34c14462c07e2ace1d9183807150dfd79d0420e2a060c47e45cb1780e2a38e7d32060a2219476478fe65340e9f822679f0709a0799910ed321f48f93f9905d30f81)))
(k 8 14 0x27839193e1d49a9e7e053d91202a79187868039dc08ba990145c4d029940199819109f0708817f18ec67990f264d74f9d8882c08a8651da645e4f0ee053423076c22f02665bc31c7c4eced99178af3b1783b32df7259967b6478b3116f992ccee04049f88bc1d07ec284d0d4b121cb11ed04436b70ed9a78393207e8453d0a0623b8607e97ae9388de917c863d9a7f188d04487a45f276568ec15e32f05cd3110de4f03f63e3ef8c6d1b4defe5f203f6e46f2ce3cc40fd08e3ec0fd2f4fad99050d03)))
(br 118
(br 96
(k 8 12 0x8832050f07c9c1aa7c542f2b8b0cc0ae692b8600f4ab82a4e11734145c33914023ea15afb80130dccad34e413978050f13a584e35004ae2c15138042f051705c190f1382f050139290569615c588f571702fb8f170cd79860012b310bdff48028bdfe69782b0441e320883c14fc1707c980a36c5f6869502d380b3a02725a22cd4151792c1b4e4754b053f12e3c2582806178287c82cd2c5f9ae9051b071107a7214cc43d754b2702129ace3fa419a3c44141527174f)
(br 84
(k 8 13 0x86dc2105391901d1a2102cbe41c93c1e143105828681836a7c14e42e0a807d942b480c0b0543ec394f9050d01a009b4010fc7b99fe82a008b8f983e950045f0c934a85d3c56b68025a2917326074f39970dfbfc30bef7a1cd3f184fa7cd0a43f2d6fb592e0360f2e5b8e466cc8b0020ff6fd599889e00b68025a720b5a5e5601e0a0325a1f3e72268145716008156d188e41b04a78383d8b006229e009c828680f70f2b8b2020071e221e83e61ee390f051733)
(br 92
(br 111
(br 48
(k 6 9 0xfae4d90755c042e8084f39a72729c813f102201579d001812127d98c80b2115ecc0b0ff01c170222cb4316f33431058192d39ad03216d7b6290105)
(k 8 12 0x59b7d98b781926b7d9681180c080e7505c243f9500b6862950583105016f03f266c80a427e15d84d2025bb60c2430285c98fc4e0f893e43145828094802889f9266cb94191d072dc0a4e1f21fcaa78228060402a7d84df662de00803b20500432df65a0d8071b00a36030200f021202accc405016f005613f3640a025bb61f89c6102809489a2b467645f30cd999a40ef83695ad054fcb))
(k 6 9 0x1e0b120149c64070289e1493f2d3246ae938686f4093c1c3a47fa9f1a1480e9f5a0385707c83a7f18282703d684fadcb2344f902d6815054de35d03))
(k 8 13 0x9900a671613d32661a00a9e220f0533e658293a591206d9f9d392709e724f89f6d014a4e4115ee66043c652041f88a7ba8813f52f909f960a1a6604e9e02949c80ac34c805a9265b4527209cf408d070f9085ca0fd3de93fd054f0d00da70340bc617cb2df8cb114f03a0506c3f2d27a3c0bd21b524780d0700b7ccc08188b73167960172e2c1a9e06c116100df83ea656d0ea0d6507d72d3c2701404a4e40a998658082f8c14598172d3c00919141606818060b05a9812b4d))))
(br 86
(br 117
(k 8 12 0x2808b4da088321e008bc0832908142e32078ba020b86d0f1965370da3e0c80fb205012bdb06d0f1bc2c1ac7edb4056f01379914c0b8c8078105110320375270670f91c21f27e26e0314aca321e9e0bed4b1e0880a2e08c2e4e528ce1d781b81e4232ca6901405192b2f03e4667088a5c303c3e5e32158020ca183e942785028bb68192709c0a2e0b8542f0145c6444a5028dca519f942e321e9ef226404008ca8552bc9796852c381c321e274f89)
(k 8 13 0x1c4e09dbc691d968051113a78c978ed178c8b80d888387b0ed9c3c6d1686ca74f11e103dcb4f19a38f4f09d8cc08189e03ef21fa0553c462c0f9b693c5d02004440092a4a9a4076c02809db78270d2d6024600888a607c1efb20200f68c9698853769683eda57053570fec81fbfed191b42529bb4b49c34ec83bd94f737876da1da7c808b86b00bc75a020c803de17bf00f719d901c14ee04273d80187c838fdde9511024110949cc4646c8c9da5327174f2f2b))
(br 78
(br 104
(k 7 11 0x8cb8270299c9f028c8786622960590082878524e9647846a51a6b4a421e3c3c1e446941c4e9e1b320ad4b064129f80444af6cf25a2ff8569a09d2c192bad2929406998ad340f01fa6601a36660e2209d2c112ba5ad4f2f)
(br 96
(br 192
(k 7 11 0xc705110143c07e9ec3c25c7888254b270b8a84e9f707e839277b09ae102dd85f4e8f110545cac3509cbc720d40a22270d40a1e962ce3c45e17dfa3c5c6422f080497f0d79c24d14c64e1384335e70865d46fa4e1032be652d7dd887af8fb7134322a03866a33a41e9c4d0c7331107f09e8670f8f050d)
(k 8 12 0x170152ce10d096560644ec21a0c8b81a17bb12c1a58a3417fcbef34645e3c0a9389617191da3376064ec3b4645cbee3ebf0c709c61f374828694e56001bb2b1398802b58a643bf7ff538f45c64bc01404340bc989c02562ec6c138d84ec2028097d81ee1260a025f75ea0086c271f8d40105619b0bfed75e32720143c1c8789c2e2a139356e150ce1e0a1a53802a72f701586390fd0bc01397b0b9581a1ea3c5c0d0bd784e2b03d4e2e5e0489c1e011f49510c9c05012b61391929))
(br 111
(br 192
(k 6 7 0xfc051101c0dd393df81b0713d692a7b00a3695114d14c089f988695bb31005ad5f8d8481f889f98221da77519)
(k 8 13 0x28c848d856828d80ed8f619001db23003b6375a9f207e0087bd69d817090363213b4806daeb4649ac2621853dc11866b414076c451a49ee1edbf4320a023d8613f300a037632637ede07c1104584fc61270141cca908199521b482e2545c6239196101db0022707f2ab7028cd69d801393d802223669c5c010e44439a70221f4301406ec66fcb45397b87f5a17255ec0e49d0ca62540ad2218fc9f20561011929))
(br 105
(k 8 12 0xb8749f01444811d4d01f3e1d7b0de2d0f67a9e0a1ec143c01174b09eea1bc5a08cbfb5a9e7a0f4843c14168031b0545f31d23414f53c478436e048c0499e046c096f067bb1b0244d88ba9ea7838526f1f886c37838e82d378a6b41404340f60421dda78293e1e828789e8109e7e81188289e1b64f113d8107f76603c098848e81e0b49e220a5942d4f0fbb03c0a1d3d1719)
(k 8 11 0x5231067a70f0b47a230200f4e07ff84f43ce11113a7897ad1740a1fa1c2054f8d0274fe10287e84f7503f41534f40fd3380a42057840a9f4e1a0765a1db78863b34948861b0ea7d9807ad050ec054fa701c056910cd2520b6b4ec10c9c75da0543a13c21082a79e8c80a04fc7ad0727d4fc2174a4420f4021fad274a7938f60a1a16e5a009493c9c0fc5deca861493c3c5c2053e340f2105194b)))))
(k 8 11 0x56990061aa54f12c0586cc80f4b0682c868643e953de4188e8539d8885d3b311501e9e1a2787ddda250ce1e0488c083a321b49e118d054643383815110f43d3c27310fd0d651023a014c40298a78033b27c9f65528ac08889e8b06d65810453d654f110d33036195e5b4652d0ca1a054f111e4190b4678137650866e9906ef34a0c8dd953c3c0a49f320ab28684f7b37274b2f))))))
(br 180
(br 102
(br 184
(br 162
(k 7 12 0x227255a92613928499aa992687cf5e21827e8ffd2a44d427af5ab0893027a535e7af00f93139f49ea9e03c695293f3d7a18af451147e3a498781510eacb5350cd2800cbc3a8645af7127250097201035a5a90f8f0f3)
(br 127
(k 8 12 0x2bcffc3ffab01d480f325cffc974f7abdf11e4794ebc3cc7fe6fb0c58d6e58fb9d89fa05f3665e20bc5d396c32f1965f3be14ebcb12194c03254f3b0f30c46f819862f96fcd92ae4139294cd26f81a533b61af3ff630ffc0bf474943ff6107f81f22514c0f7d4ab0a7eed9ce2553f71c73a7e928fed44f702a0f9aa7e8947e17edc879c78024fd18806184f43d1e0a85fa3a0cb0938c2024a02a541fe2f8b0dc859cab09f8fb8b2d52ecc7074949d268f00cde87ea9cbdab525fa2cb55a44aa7e8ffc3ee17b7fb42f5312a9fa4f7d561af71)
(br 155
(k 7 12 0x7463351387e0fdecc647b887988f7b03fdc47fc1f7918b23c3ee5793dc0d64ebcffc3ee3fe1a84b114d695ec8f55912960953f43ee12914fb5e8f35710f30614fddb4787dc49f39467f5e3204593af3ff04fbed4d78798c23ef23720fa93f41ff05fe3f1ffa51f71f41f53f07dc7e9a0fb9f4453fa50f34f)
(k 7 11 0xc49c3e5c94c0041f7433115e57a197dc8c93dd83e23c3eed50c9adc858a6024dc4d43cebd4ee41ff81a8fb8a7eda804011f78b4501ecadc804d423ee71c8a58922571615ca8e8c613dcbd4c20865f5f7b5ee06b960c8ad2934e36a0042f5b90fd2ac6a1ac4a5c353b7b05f4a325a845b9af710f32725))))
(br 174
(k 8 14 0xf983b7b0cb78458bb507dd720fba781e0f301f7b92ac6a4ad21721e9e5fef6670b35613de3c279f97f9a8b8f980ac2fd35251f8b0079b392c9a3caf1bac29ee548fe9f8bdad289e2780f1a9293dec02a591eaf35171f310cbe0fa9282edf1f11ff83f1704a3f163fb6a0c23ea5f2523cc205e3fa43087af8f8b7b1833e987800c7c43ee5f3562b69dc8012b07c5a68560ea553a590a9cf5e0142ac213de3c1f50fedab39f8b80f4fd0fe87c4de05e5422b3832d21e3ee0798bf41969afb91121e2585474690152c2a2e0e83a5fa892b8b71)
(br 169
(br 84
(k 8 11 0x2e42f260b90ca7ce24c5d72c21587d614487fe266a2744cc22e4a26f9c0f3d0bfcfe2afbb9002564487f59b6135136c21517251f70919321ae4bfc0ff0d4942b3184c066c1f0080113174f903c012b4d73172ce07e2c6ec9988b10f30fedc97f8b96703f163105735158561f8bf4d7947f6e4bfdc44a804ac0688574c480958ff855363c0fb812f48f88fa8be7fe262453a48ab8ac2b1fb1718b0830809883fa3ffb90ff6f)
(br 104
(k 6 9 0x71b9488e2960a1e15ea7722501f5136a834947cb91297204c7fd34e31e05fe26879d2a1b9809580f25188250107c594a098f9832139b0bc413d571b935)
(br 114
(k 8 12 0xc9edccaf4783ee1eee63cbfc7cc9f26fcd872538b2efdf17b505f36a6f0f986935338b21517df01fede5ec61bc151f3993a6cc01fedf5b32579bdacbcb55b87287525a9bc2c807ca1517a703e2dec7bf220f8821f78356f5ae6254ac1a0fe503c7fc0f154d07c40ff1be2e4b6a1eea41a9281e35936930d786aacc5c72b90f306b726aacc5c7c63c0bef869b99506e035f103edc0f4306a4ab99505c7e0161e516e952b1ecd5ac61151f771)
(br 94
(k 7 9 0xbc982ec204dbe6a26ef45c940fc58e71725b509a3fa0d42e3fa3e6128fac78b317cda9229a4897c41acac78f987a0ba464c43bf2f017956109435614fd24ebcffdcc1847d47c4610242b5e63fa0b8026112be86225093ff6f)
(br 74
(k 7 12 0x24cde048c256309a9291e0041e26310f4e40d5c4158d5c43e627d648efdc8fb8ce6f8bdec2f191843ee6faa63c07b787fc891e47f8ddbf8fe91731e7226e65fe0ace9357b1728635190c2257b0e6d4309cae465c40098a2c1f7578c2df73222196a6f38bfc92b66498944f9730561c9ac9dad484b051b8345622c4ab971759a8f985604ad4a32535df133ff)
(k 6 11 0x958b12b1e632602a1e018b18b78016112ac22e04c7cc26a4a879284a3786f5901872b4849a8c233720645c6935255f110cc205c3fe3fa616f010c262b9128736aaf933ff))))))
(br 149
(br 127
(k 7 13 0xb13523c9f29b2b1aa565880cd44c07dc4cc26a47804ac0ff82424cc474078e6a2ccb385c724c04ac7d5c4b973854015db3e6276816c4065880c2413e4d36730ff9e8788f31b926d6a1dd7f8df9b3ffe735630ec5eb32ccbbbe3083d720066d6a3987dcbff7cb58f002b99716566df693da51671e6facc7dc2f1748565d507fa0665b31f171ab)
(k 8 11 0x128e40316ac61ffa69c57c73563a0484a3e04c9404a3fe3ee731339012b04ce2b5172e2250304a3e2a1b41fd71b95f05fe26cec4c308fbb8dc9c9a835b913d8c15147726a261a99c1e9abd864350cb182a5c8f46d3f35139b0897b35172f7561a99d8c0f8e42b9ea8ee4d44c7cc1508f9f7bab4d0d55603d9e9a8567c151ad18ffc584491e1f713a3351463e211e5e2df691f7abb9710f))
(br 179
(br 104
(k 6 8 0xfecd81fd9b71251140fecd92b9938519adc802c88d68c354b730f0941e3bc94ac1a8ae3e4c389a8e2560e89c6a3882c88fe84d73458b)
(br 114
(k 6 11 0xfc7c51e0bf194d4373086e69ea0b81f7272e4e61e861891459b79c49471399c872388bc58e84d388f8afb48711f702e3ae61fe021b892886723ee05e4c394373270e471175361)
(br 94
(k 7 11 0x1c44c5c0310c3c3e87871690f7b34716be0280c59b65c4b36c8f9831d917c9b227bed22e6a22c7c51e1287d02dc8053493b74c47f417c4ee45f34984c47c5bc22805b90f07422ec8747fc5cbfdce446cb087417cffc3fade5f22f898275f0b805171fb0e85f27251f31ccde07f5bc3fc6f612f4b)
(br 84
(k 6 10 0x13445b887f8dd4e8cb081a00d0cbf3a051322c031cd1e9eb522f9460a260162c3fc6e9c80d864438819cc0747f5c63c9ea2f87f98401ff391f73997f81e250bb7a183ff6f5f1335)
(k 8 12 0x3506a620e5a62c74128e4646ac20140cb20940cac050623a250391184432f987643493a277212188cb698b1d1be6f89b7929a80e44a265e33a7282e39610c476cc0eb494e37abb0978c9ff82a4e5d2f66a029ec56365a4699703adf6930bd9ab88096a5be065605f1cec894ffc7fc2e50c3c39a19c81f11f35f2ff35130e45e17ea44c07dc89472e2321280f1f70620645014f61ee65fe2e43c6f253ff916b)))))
(br 189
(br 151
(br 104
(k 6 7 0x2183c4307ac88a5f07868bd9b0e21e6429dfb3363ee0fe93e43f881e74a3fb36e621474090db525)
(br 114
(k 6 10 0x174b50bf780c9427e385d38b493c592fd251d03d84b53984d734f51c4bf6031643a1cf7a68fba1826aa496d43937ca5a925278798d2b50dec64d4f1f15f)
(k 7 12 0x18c3c14430e6b90f059105fa31253086f0f768957c07f7bc1fd1d3176a18c81f75a9c8619b0f04b53225c83ee725f37c0c4c610be6f094bf3722a54f10cbe4f917dbc4cec5f129b403c7dc1403430253ffb55f1301e3ee34c74be129b6a46d2d4943912a1825b55f2f13ff18e03e940fb334d7494747d5a4b9617110c01a18b8b9610f0749b612507c4de4f5f6335)))
(br 155
(br 119
(k 7 13 0x5c897b03ee731269e731f91e1f7b92ff7b1f3224c207dcc2f6175f19b2cc7b396e5ad123d8be3ca77221d63e7ca5cc98e91f3891d8983fa736f85c97fb98be0fedcc78f98e6369fcd88f2f8f887f5bd8c07fce461b91f7498218fb89985127e03f7172607f87fca0bab81fd5f2fd80dec7fc1f107983ef29ec2fd572ff1fdb98f71)
(k 7 9 0x1c4142a3967c6912bd8f60b220964425c7cce20a9712113723f9f054243ca6cb36f6305566e22e320fb8a5b37314f22228fdec1f713de3c5c7cc1284861259f2945c6d309fcd849a78798723ee1fb9a685c8f884ab30f38f2e53e7b2e47e3a348bd6615171f771ab))
(k 7 10 0x4512972259131c8b563a18486218b369711dab1701304a61b57145049c89b3b1bf6acf4db19763df39ce0ff1d24d85c45cd40be437b4502eea9273e1f6255fb93505447e3c889f0b9fd584a91388e238c78c6893fc7351d8b)))
(k 7 13 0x90a673ba44934c61288f35b92247fdc40ec15121a07a80798f9a1ae4152ce52a5be065786f535f107d55f260f883ce3fa4b90fb8ffc2bc7a4c7fc8f0f37135024544c0927ee464218941393394586935152897972cf80c6305b9910f)))))))
(br 92
(br 179
(br 114
(br 160
(k 6 9 0x6139db3783cc22c62e23ea4612a72310c5c44f53f2302b61316f1f10d22b13d4feb430c7f93d734616373)
(br 69
(k 7 10 0x3ccb415cbcd8cd0747ce9c03dfbf01ee5a03b4e3e65ff9ba90215d349be56620e8ae2dac08cc42f36374c4730ff0460cb79890dfb1869194af6c97074645d988e42e57360c41ee3ea1ced82b8b188fa73360b8f8d4b8869e33743a1fab34ca1bc7c5764491f1959883a0e88923e32b8b4d)
(k 7 10 0x9ba903dac07969beb5a46fb790c3a560e4430f690623f23128e4ad344b1d93afa0bb4b88e6378f8806c60fa9b67fe0b8fb83a228185c852565cac7c5c49b3784bae8fd9f40e8bb480fbd69af7c3a56e29ef1fa1185c0fb81f5a92edac3dcb46912ed6bb361ba62ba4534b7c881ea258c2ba3f603d65c32fa0181ea5797450741f11769717fb)))
(k 8 13 0xb8c40c667d0631718d13166614dac631703d1022968ece40140fd388ea749da45d029d9881c88028740c028fc9947152b48c96809a44ca3f669031ba057d0f2260569196b3957e0c85dcb1cc7e795f41f107f5cd958c1300b22d2098644afb129610c0b2205d84be22cbfd0c4c2a5c7545321898165391030b4711881cf1d28059c8c585c53e75402b58ad3b169c8c644051c4debe1881f7390ba9a1898c82318846720467f16311ca7cea8311c8fa89ca85da74c464028ca68e37104a3b734313892b))
(br 184
(br 130
(k 3 3 0x244c4274b)
(br 151
(k 7 12 0x634b086065612e94530ac3a4a29b08172b43d505361194952d8c6423175ba2e818431904aba431765630c225218c8259726c9ea1f73f234d0c225db1841725095bd7f41ee07d4943cc128fa9186200eb45c7dc25308064075abfa00eb4ffeec5c01d68799163123af71ab)
(k 8 12 0x39c4a6e9c8531fb03d5f6e45307b2e430f4f18439374bb0f4f43bf0dd4b6302c030f9100f9103254ac0ec583332a7b97cc3ead349510c7a0b9d80f3434f0f193f09a321ba962984f5fd296bd0cac67540c998ba1baaefa3f23757f5952d8c374652c05376bcdd298c95c89b609e8625db0c516debfa13c5c620f8740f91f87c58fa80be69958c0eb4734dddf14dbb532203e5d3ae203c8c078ac7ff7322d63750ca60f19afab93)))
(br 169
(k 7 12 0x1eade3918c862aeb5bc5ce7219befc1140e44962244cac38d58309087a581eafa0662e0f5ab3b374a604928732ff432b1908a062b035a206b2806688353e5748a309babe431295d5a69f80be8864cc0f5054322f5639c5d2c1f90cbfc2521a7c9121fd5a68760bd5b786bd50dd053b911bdb635d7d5b895c98624be1)
(k 7 12 0x764ead165584dab9302e3f61c8e22ed237a7836a58fd8139b26a79f8c87886890c61e1843c4b8792c4a5817379369f8e1c6246f2e8e928096ec1f6d2de450ed5f34d4f5f03ee8a4f43ab2705c2ad1344d10bc982bf38b8cd58120484611988f85cfc09932b95))))
(br 162
(br 114
(br 88
(k 7 13 0x331b8330f07e53610543a4a4347968271d00cb3330cf543cf400c66193f0f959f0953f2b28c1842d2a7e8f2bd503c0f515ea8c8868f18486169537b70c27e010ba7a118087a03f575475233ab4ecfcbe42700a7c8681e21a3cb41ab3f26109f8730fba2ad49c3cf43f9507fc42690197)
(br 84
(k 7 9 0xdd138042fe83a7fa3e61380497a947e681a97ad9111e16d7c992e2a66c5c042c8365c4bcd80847bd8798af97232d2704f90a9f868954f910cb67c3f574cb8cd292e4b8080ac5dbe7553a00cb939aa974f93ad5b71971)
(k 8 12 0x6b25d5c7cc00d2eaf222553f55e2565ca33f19138611f50c29fb36034b5227c0eb4c29393e0d43b0ad2d60bad6f613c2a7c19215ada4bc409c2e33de17f49e144fd0047d55e09c7c5be5eea5c42e93805be138045916a9fa6e83ebc020b81e61f1eae6f8549c7cc05c6a27b122f588aba068b2b7170d6b77b0045cd5a6a695e41eea40413f5840f8f57184d202218045a4e19a50323480df83e71e4e82e8eadf3756a64416ac24e194fd0192f19f6b0276922818b7db17f49fb6bab520183e3aa5b832a917698f71b3)))
(br 98
(k 7 12 0x646a95790034a1b6d51e27521a8ac7cc259a46456e2078050f0c2324e7a0b4a87a8f255b4951c5848c047d427c9c4d44a8054a8fb80a3c4c8f71254230b4d2b01f4e8f08f0f138c9e82c1847d48d1e03227611427e7af0d4a6c21392807ed3f47ec33602d847d4042530afc129846425b5270562e28ea6441ab0da8a971af930cb0f6cb4ba91d8c876cb2b718f5fd2d)
(k 7 10 0x15864ec0552a5e23ea2d12a4796959da6832350d2320ac043215a6d6a6a952f16b11e9527404ac17c066cd4ec4c0100403f8e8c160a3a9e305014d1f511e020cb6ee9a919184025fd0047d46e9fe803519fe879c7a69680302ee893190f035160cc643c2506939e95e8f0b00a2609814ac660d010023ea3741e335e6e80d0524c643cb10f38f2d3b91)))
(br 157
(br 114
(k 8 14 0xe81ecfb983d7b11a7878232f8e8c71f738b81ebd98cfc7b971132ee21e04bc48f99182287a1e9fb6ae74a6892e3e644b985b5f2205c9a8d21e1d1f3d51f10428f99a87756bdc5ac0a8e8b52fc3ea469e07c8f5cc3d364c0f3883a0fac49187607bd9b545c11d38466e17f4514a9179900de90b2443c1d1374b12463c98c5dcc0438ad42e224bdc8c7cc150785c25234f01e0d0e9288a8607d8944b8343ec4a9ebe7a00f75fa32283a42c48f98f883a89730127)
(br 94
(k 7 11 0x50f911273e05138a81e0517d12020a939a812c9a28ae02cc84d9f4cc884c461e05f1f123990980e880aa68f80f9a44157c017327e0ba648a68782e2683f22ccafe8809983a1b827121e1a85e4c0eb98087301270745a9e82e1f29f50f0764cb909f7a2f9b4f4998f0f050475e03fa1f127a4e3285c8f5f0fd85f4c9947c754171d011f34b)
(br 104
(k 8 13 0x1220b49d22e1196569a9e28e454a09c03229f2719900256268a913909344b09a4256465ee10a4e9607c0242561fa1a8adec4f93e0a854b12a0a54d795b8ea84e0b0080f0b076420266004d44e0147b4bb5ea8ece6af0fa3911f300423c9c3c16011f30fcd1004141d82cb84b05710f34c2a4e3c80a9b27c9d9ad192a07e0fa8ef84947c2c0b14a5e2429df18e2cb0e238c7cfad3f48f545725012b13)
(k 7 13 0x20a57460032e0580414ac0143c2c5f0280999d92a3b0d52c028f9abc0513091c3a91d81df090b2c7ccaf7100a76266a0a971358ec4c0654acaf02805d1450e23e2130113809d4937443e8f5487013a3f2c7cdec4613a79684391e88ad342b1af09462d0c30b00959dc8801950ada215a30ac2e8aa542fa545d15b5352f16b09f0f1509a8f0b4a92a05012b3b1379))))
(br 127
(br 94
(k 7 12 0x2a47d5ab89e6495138d1033552c040d4bb36b5791913006e6130cc14ab27df00533910a864355c666acec8f0d3564b198f880b4b02a16665a93d5e308f41673ae6547c6ac198f880802edcdc2a960057dba6627e8e23e3571eae10f32654b021328ec7c461af0b3305006f49c5be65af11e611f10111e3e24f3dab271f3)
(k 7 12 0x591ec14cc2704c040c3b0b64415d484a8c93a05019b3b137906a3e604c0c57522592a56e22d06a3e60cb8c384a89958020285c89dea80f51f4a91570ba7a4f3257b8801991be9e9904e9e13d78f9d2bc81a4047cc7c4a57327d9813f53e5ce94e25293cff46ab8cc83e2af1c63c4a8747c4040747c4040d3d271f33bab))
(br 117
(br 52
(k 8 12 0x43870e8c3807a7969c30e1302656e26a57a1c996b0144ee347aa27cdc27abc8cdd0e8044ee3aa0a8afe909c5695e6acdd058160583a154fa81687610f8f5702c279e887998f0f0508cd512898be05805d50fb9128f884a1d730104a5f01276314c3e05865631944cf4630d44c9128c4c163c3c2307e7dd50d4949109b987808461288f27ea83431c7ac813213ea5c943cf412878251385012789)
(k 7 10 0x1c75413b8c4802276316af223c2c020781e6a274fd6303c022789132ac1302c1d0199630009a8789c4e25cc7909c271203fe7a0da7a6a321e1cd366f0f1693b1a78158d42c02d181898b40997f812898fab88e211e184618486321e9e5baa0196e5bd2bc8e2489c6649fab564c81de7e5a1e9e1393e66694277189a9))
(k 8 14 0x25018867792d5939e84a2304a4e9e5a08ee43a478564a3f2a18d223fa2512223cecac4c2b55876dd911f15f03b1f1910953b132b5586b1246020050b2b09a162d033b2644d871689a518ac4cef54e1016353b137907cc0d43e8c4e240b00226099d818014787cc7616028643e8d8c4d1344d1f31f102c02e6afab04492939e8465a17c892b09a6344918652213032701384dd8f00859881953224a363027463d21e3d348704ae4ce559e8c879122fd5803d50a64756632d274f0d)))))))
(br 188
(br 92
(br 114
(br 179
(k 8 13 0x6edd83221c6878de3357cd8c453e8f53e44534c68660ad0c5f21be8663ea7b92a9f35a3e2259f4535f310cceec53a7254f4fc5c159f87ec530f705c560f57d03dc82e114343a258b83a5752244ace70747c8d3d176901c956a874ac8ba31625c7d536038f892e25ea4a9cd9b15b52cd2d00e369b0560e3e29f3221f41b309f47fc2b3592b532e3ea1a73c0f51a4acee6c0f530884612b34edb88071f103a3eb321c7a26703d40f52ea1feaf9df892690ff5c657b69a0f886bcf9b00f5191f91f47345cfbf8d39)
(br 189
(k 7 12 0x888a0e00f8e3f11019908c9f87a581d0703c233e00f2227bd806573967c5f21190f136ea227e03a3fe0e8a720fc3c221f01a0e3dbfa2c585f0f2545f0f6b0ecd2321f8b33fb2f9b192a3d81eaefe0543aff163f714917)
(br 149
(k 5 7 0x388183f1600c3e26cf9f84d1f2b39092e207cc1f171492c409e719ad17)
(k 8 12 0x2b8b0453c0f2754e2b14ed62e3f2605c7c6703f1d7117b11141a5c45eec030bd38782e451f84de722bf88a4843170fc258cd3e7f760fd387875e71d5f43e0cdd4fc446419c3fe110d2c7440ff9c8ea282409159f987e032581ff458b0441f54d8f914e69c1c3aed8ce8bbf011d38fc586e8fd7857a7b91ed9c82983df5ce1fa7179319d160fe2c7ca73f9227e1e228fc31f3915fc447114c3eb1bb39c3e7f1fd38ba481107ebc338881e435d8f9f8b80feb4e81ee4fd14dfeeee40fee8221f3f39192d))))
(br 149
(k 7 12 0x767f220c8b832007462ccc17044a517150ae389e8b87c2c90c57e71703914939c2201026db54a683fe023e01b753f111f436467360ff968c8d1db4d3f1f1f4e73e8ff86f33647fc85a23c8aed93b133f013907eb1090864e849fa49632615c1ffd93f01172b)
(br 109
(br 184
(k 7 12 0xf7128e52c791984edd1a3aa08f08d1db5fb18fc84a39654b7d38403c5261f79a54b48b4807c3d4e644ec0087ce41ff8c3f23b54b8811251cd2ea830815f4862253912b00fb4f8883cfc0f879b839112b18c21abf9cfb720767fee221d29c9380f5fc455c0fac4b1032bf68431fd9711749)
(br 194
(k 8 12 0x2189ea5a448f186f78f332b1a78ec0aa78093d811c8381801c3fc67322563a694e16f7468138adc6a42a457d1073f1589f8e444f09c0e46a78fc97e0fc3c225e93a7b2b1a5876748bfed7224d077d20182eae7b6b04f27ed656303e0fd8939624f8f8b80e9fd8387c54171393e52c1c87d0c0e115895d28ad1a4ff41b8ac2fda1feec8fced9d27634e79da4f878744b2712c3eb12ba97149)
(k 8 12 0x3e8863ed667b18431f07686fa198ec922b3f1707ec21959f8561ee10c0a960f57d0c6960f7207a8432b3f0ac3dc0f50ac5df46d8fc8c1e042b1846f33f0703c5f42b1527fe92e20560fcd84d1af25fed6099c44f90ac1ebca07913b390c63b170222a02a1f6090f0ec460413c761e0a889f89ce42e06015811f87cf83a0d09138e22e9204349171118c5f218be4219829f8922e1e39c630f5f09ec63a05274b3d)))
(k 8 11 0x22888651db1815119106d9fec8d4a69f8634b27076bf1237e8b03c23d93411150531754b3dc465634b04aae36c94542757c76d7e86228f47e1e5391491c421a9898a7a200f5f0e87c94c099b85d0f552c2481d5c03af8743e472875253a8605fa486a72200c0f50195d840f50740d9d2419c227e1701e2ccf44e710cfc118fc80aca3f65f932651fb05f55f41d538266e38cfc995c8fd8663a0a0e2b8ceca07814f60880aceca3f62b82e5e6671d494b6301))))
(br 84
(br 114
(br 162
(br 179
(k 7 11 0x7a9ba6607ace87e563501ea33520fcdd9d243501eab207a9a67d47fc1bb499dae5c2b1b286d20643b660f886f4a1b8ce343c44fa8f8ea8ad9111e9f34a07a8ccd31ab23fe07a8ac95165b286d26a83c4cf94d509f2334a07a8b2664ab4c6b58b84f14ddd9367a29b08670f5f0cca60dfa5d63d1f69c6cbe1d070d)
(br 165
(k 6 11 0xd524b90dc7c341b8e8d4b90881a0ff9a83fe3a8a5ffd603ecc26e3a8883e6a1a8dc3c491d19c369c6c6727c741a12e3fe9b91353d)
(k 8 14 0x4af587486b7cd392e3385436b408869e83d1f8f39c168ffdc82d0a8b87f2e1e1bb5e5a3d1f07c19c672d0f3747e5e9407a1ed22d0f47c5e35ac07cdc3dba9b262e43ef64d8885c350b93e41f9b3d1d2f62287c5c9b111b044b41ff87ff5a1fff488a683e1d08aa4371aa2fca0bcf8363fec2e206a2b2510a2a3b5b2207d55a1ef4a689b38934f47dc0baf88db3a48531717237ba0753fbb0fe9c6c3f9539c7e5a068853e0b79c5cf43c1fb39d45a222e8cd4e9d24c21bfb83de3cb47a12e569f3f951f19)))
(br 127
(k 8 12 0xfc681f8d3fd4c81faf1f30b4b18729c7c2f879e8079eb384f11870f47e3d5c07f641ea330f14a81ff57198e81ea1643a7e6732228667e066be69ba54687b8667a218fb98083d0f47e3407a8f6353c8d2353cff4643db583d3fd2547ad63e66f50ba3359ad00f5e9ef1bd43fb2f9f4d9b18eb2ce9d3c4599ad3c40a8df48f982c9f80a547a1f4f9a50e70fec87887fbaa2bac43515d623a5eeddb37149)
(k 8 11 0x1d3743a0f89a80f52bac5fe75c514632ce945d52d686cb18cf480f51915cd45737710f09d710f50aec57cb10451db18507962be1e81ea3203d40a879ebaa687a0e9e1a08b23b208a781e87c981c027fa0a81e8f87c988a0f8f43c1c0f011f308a010d002f62337990563a0fe6ae28a2443d71352c47a3abe05d3d1d910ac1f1d4f888a86e1f86a9f3d110fc3e0ea7cf5ec1f0f66a9f3d910f498b)))
(br 118
(br 162
(br 81
(k 6 10 0xb4d5028081dc35684d24661387c64d51980f5b719002350e9b28595c3166058fbad49e528c1f350d4852b0d43a050301070227a0fca83e0cc0a7e8f112d15)
(k 7 11 0x254fdd4ce01cd41987d1a281ad90f4fa320fcfa3fe1583828662b950100a02018cc0a15a34a9ba1e8049c6402a5c64028be4eb1f305a7ff5a360f98fea4c7d97a83e1395a3e320fc9f11138c9e8450fa300e819f8add4171fb38352ccad247e5419ac8560327d4cc143304d279405cc0a8180713d1a549702b5404ac0735404cc0e953ab8600c76b406bb2051f38fb13493f1))
(k 7 10 0xf55f03d6140f50f0042bf387e540fba798ffcb40c010b40c0f5018f53c3402998010f95ca87103ce33e7a1cc3c2a3e116b4028a9f82a3e566a0549c029989f028bef67a921f47162481f174ae7a926a03d524562f814cc3310c140c042b80a7a0615cfc3f012b9517))
(br 102
(br 119
(k 8 13 0x1fa85406015661e1530c0c5d17630640c9ed3c45895c44b17b1f307d625a1e3adec2d192781f1eac5ec3997f8d6362deba9390a83e15d522ba78f9d88bd28d98107e46e2e8ae1832d9d539c8a294f62c110f43c6f503811cf621f88154a7a2efe204ff40fd0fcbfa872d9b7a8fa92e7b0be3a96a42d01e7b161fee22c452b655fac2a0bdec45c069e20382e7a570182f62be2769403809143e9f21ec3b1f675b597417de96b54e0a0fa83ee7b23e6726c8fec056cab8be403d57113)
(k 8 13 0x1b8143c0f0261f461758c26061a13a33722e4fc4f64f94504d2b0a16e33d20b400f7a77a4669400a5585c4014068c1f21406544ce49d27694266a97c15f9e7694272a2e16e320fde91625b5a6193bd29a12b6e03f79677a44cad02e7e20f883feccff4b370b570c0ea7d41ff66050b43e3940db857b90bcef4b8819582207a1f63388bc381f460ac062239c12562f2a01839071e87d74138387f640f604138d9c8384e171fa51915))
(k 8 15 0x16e6e062600155c3e04458ba3131503272170970381e103e0857dc7ccd4b101d18d90d02e395f7137a6740a020f8022e0f804e6544caca314e1e1133072260d05c130d033512a2612a0f70f8f88f9b0c95132c605c4268e1b77109c08180fca91e5a0f8a5c05c40fca9b20226721b232e213172bd5005990f00a1f02044f41db15180e83bd29a0882c084c0c341901307030d3513e1e810680f0f446040c4f87c07118b07e3d1ec0c3c230217331563))))
(br 60
(br 114
(br 102
(br 64
(k 7 14 0x3a3507b42a79bfa6c03eb1877b42a7981e27ff5e5886a4a27eaf90a0f172874f61fb60e9621f2b1a8f8dc89642974ac22bd9a90a3b160d9432986b621ecabdb5acc1e9ff94e9721c030a3e21e22e07c7d4078a75fcf6c3db5accb39d0021f1f50f13ff39)
(k 7 10 0x159146b0306b7b1f30ffcb43c4287a957b6b2149569b3171d27fe0fffa4deb66722c5ec75bd8780f51906b62eb7b3905f4ab5bd83db51f52a3d4f9ef07cd645c22888ac4b589365f3d1785a50ac1ea2c434570a0c8a326cfe5f2be1a1e17dd40f8f4dc8187286f481d1f55fa281f190f5394d))
(br 162
(k 7 13 0x5bce803dfc68183d0f4aa740701e340c03c3e320d23eae228cd37f1a023fe13ce3469a56b03cb8789a20d0e87a014501c9138809a85a3d12ad2022faa0c8040e01c970b80cd83207b51a48a5b4a3742d171900d0bbecd8094e0f1af203a0f519b703d65c1d1141ea1fd1f283e1d5a81f0e9fd38b51f145070d4d)
(k 7 10 0x17e340e97c7c5342f83807f497dd5353c4caf81a039a802564ca2c280f838681f1cd14040f2e1f1623c044a01e34e2078f4023e63e203d7806018789e5cc0c8797d3d2c46bcb54388d23e6d60787cd6f21eb1c2547cc7c55ed7ab2639807ac38f6353c64237acfc6ac68f234ea8f98f88698d730117)))
(br 102
(br 119
(br 64
(k 7 11 0x3e3d1701f935a8d8b4e40f5fcd62e0d8b4e694739147afe5c8d8d57f1f906db59e9ff88a1ee2c2e7afe07ba60a13e7ba67b6b1ba57f50454f37f116be5983c45cfff1c228f807030fdc81b45812c457968f81e27a2e07f5364eed8d8ffce7b407fc7c611fcb4de68b163e8127a451663a0f11f17036020965c3fe7d1f391f5)
(k 8 13 0x64b17ba50989f172ff6f74a1fd7c4c7b0986cd73604cbfd0e099621f1ebd827d63f56b1f301f7f79107a1f192c5ee94b43c07af6ff65fe0f5fec19eb3ff0024a8f97f87a7fe13e4019b5a9fff58980ff785f2dea1eb596aed03ec4f9434db98b51f1f5eb131ec0fcd8e69f222dab7a810dee9dfec195af5b5d28d82287dfdc0fc7af6ff62ddecb21edbd67c196beb3ffa52d391ec3db5c88b50e4bfc07d63ec5f272dea362f83d1b1147ae672d62606096030bf632a1c97cf5ac4c0f92d2a03f6afee1ccd8febe7ad61ec7cc3fb587a517))
(br 109
(k 7 11 0xb6952c2c4aee5c40497a89a1f8b8dc85a6b910ef0105a863e563893a5858dc95b77b40c0f8f44e4987c3d7b40f54b0f0952ff1ffd292a3ff7101da5272d1bae26ed285dbe8f859a50f5ed04c1f5b3911b390961f1e8032b956b03e3d4ab5a1e9472a7754b20fc50d2a1db307d413ed0f17117)
(k 8 11 0x8a1d342606036261f461cee24b9f81f171b11700527ca297dc68c2d13a362d2061d344ab58be3626169621f6588b47c6a808b50f025894c0f1870087ee7951771032b0b41d1307e205d50e8173f13571cb5c41c9383c008149dba3d87b8d1a58436b0d8866a8794cb4218781383ebcfc4078982b88b46e81802dd3927d6e0519ee7de1e3746014e41f1c818713d1583d6b03179591)))
(br 98
(k 8 11 0x5f2040b87b80e02be8fa9c8273907c3c11072d24f0f173d05c388bc082e03f4a710f727392d1907113438b45c3d84e2c4091916be4240b89a87e1f2f826711c407b84898c8045e54ac710433213d13441f02078684e31c0bde1e9611495011f5169cd185a26c384d874f026fe2d4b30c87992787a1f53f898b84d1fd0adc44507b96817d10ad34e30f02026021ee134266b389ea544b0ff92b46023ea246fc8a2281f91bf0f72d3903)
(k 8 12 0x29c8ca768c9d13a024e8d81e5b0214c53392d34c6c340c0889d02170300504c3c604962544c5c0f44030366aa3130d07c2e099224204d2e14d413a309b0271962d62606560369e0d43e1e26961682609db83c4096ebb7a40983c46c5a1f60617e9a9b1b4394a5a1f02057c6158a52b951eb5898b83e014a80fa54025fe268d6b04e264a93a03db8fc88d81fa5254ed1f912d391979))))
(br 76
(br 114
(br 162
(k 8 14 0x146691ff4f8791703e8c03f6363d0f39e545da5ae4c9719cdc68d182deb51df833d1bf8cc868a2f5bc8bf1b26cf53cfd1e9a6e8f22203d42ef23743e1168bccf8fc81e110fae8e70f8f43da41f87d195e5f0459c95754f1902e8a05f94176b01e26645518ff9080f14b022d61a1e5f45f440b9992d46ce03ece0fb37228fa5f17ed6868b0f6545da4042286e7e60448a9e26c443ef34e360769c5a96ace1e11264f23f3e01b0f9717c43e21b6a8a7a03a221ff33d38211ff01e2611f167370107)
(k 8 11 0x679e40380cc80f2fba8642f87b8f43d03074f00ebe278519eb98329f1e07d6773010ff3208a7838634f19eb0f4b07a4c809c5140ea78071d995f09e660f83e27b2603e3a332023cabc2d5367f3d114f09e23ee1e86f5a3e26abfcc8387c586687349e44a8f5f4d20c23e3330e1ea78d2872553e3d5c5712c7e4f23f88f1ff2ba788fa6aab8f8cc8336768857614534b98081f1e5f495697312c220894e1d2a3d4f1917))
(br 96
(k 8 13 0x706c3e0413171c801db826be1a173508731a7af845138b00c031b02c08e41993aae74b0c658c1f4a6028a6943b58be8881030e401c0f86078c0c9c80fa301c09687481c089d5717639109c6a2f80a8c05c444e0f1905c7201c4d7c0546d600ccf1913032036789b58d8320beed7d6bd2f6bc0f0bc08e754b416a195f0287819370315ed6578c8df20a2fab0e0650c0dfac66dc0110f6e33d274adc5ce95b8180f371980731cfc3f44270643c5917a55f634b)
(br 94
(k 8 14 0x1a1fa346001990f03f21e01c3cbf33a3161943f2990f810811f94c808645ccc1fc4c0cbfa78b8fe0fe832ff9e0140de8b5e7b2c080d330040517d1990301ea78c93881cf21c360dc1c4e057f07a3e21b04fd2fe329e1cefc139fcf53d94438ce1301370448101333a435eb06bd626377ae04647e40dc1c0b0e1fd7c8f01dfc1406643c205ff3c194f39d1e053540a03320086cf5809b80a409f404cc8703cf4219a805ba338f45d430feb191f9170191f109a073c638789c371902a781902a7b28a30599034b)
(k 6 8 0x20473c666266042d0d0304f0d030e41f875f8030cc3a7a5808864578c8bc3a58fc8965180c175182e05034b8799d5))))
(br 114
(br 102
(k 8 13 0x1623a158884f1138a286e0ff0d60f17f507f8d5a526a7bd81b4a98c0d4d4f1103e4b69912e43d4f670f035112506aa71f07aa71f2f30f43fe2c0789346c0d0e9ea78a80d52ae2f6d637aa9c769ffb887884506b663f222ce442b0aa68897985983c46d143d754f0e23a33dc4d5a4538e871078879bb39c859a50f68517b84a1f27a9500cc80dbc8769c9f2c92a1fa14c3e5bb4f226eb1d988a1f2140ff7b3b5a5ac0776e7d0baa07fb3ecc10bd6576134ed86e85990f17117)
(br 88
(k 6 9 0x2640abaa78010051614158f8a88a0081a7af20090e014f19909719889ecfd3c3e2cd1004dc3c8a83a15caeacf827b44af54070fcb52a6f6e0f52a224f914ce1e1ea547cd5019739)
(k 8 11 0x2645c693937715981f392645f540a83e3d0f8b01eea670f47ce42d07c1f4fd2787c61c0f3d17054279ea1c3c438f890e9e2e0fb2a3d1f398f5712ce72283e2c22a789aa15d983c4b3078b555cd56b1f11703a6e0d257713707fcd72e1e25983c5e42b348a399570d286956bd539012643d4f01f16318d3c3d2c350087a8a3c8a8636a8de641148bc87c58479bd980f1688d4991d3d2640754344f48f03f69e29ba701a5793907)))
(br 94
(br 102
(k 7 13 0x7c7a0168ee43e4413027661e6d81f1cf6ddcb89a801dc4d402b893af8f62cfac713d1304cf605a30461c130fd8087a58666900a3aae2b8575d3d95186a559029ac598e80a584b58858f387c7bb60f47c73d5dad66599674af26a2e15f654a138d9130fa313e3e179515)
(k 7 11 0x1a202bec8788ba2f3162a01514be3c878f22a1b46046021f0d3997b03f0199910f01c022316003a30a0fc1c994d6987b221e158102fcce8808b9983f26500e2af20a857638389c3e8c03e2c2058f1a20ffad53c441c3ce214c5bb0c7ab8145e1c6ec39b60e0f41d078b5f01e2059919c26f203c5e4e63f601667543c053640a6e3317014b))
(br 102
(k 8 14 0x1c57c1e349e4e22e96005690f05d713d179107c54010f8db1fb88b8b3a7169ac1371392b9501c404e44cac0f00a4edd07b8a581e2a0f7321e099ad663607a815c6468c1304ce46b170eb7b0bd28599cb7a89bc80041c1ec263ea1e7a1647fca5098a8fc580e5fb900e3e81c3ed2602168d2131a42776363e720440087a55a42db1e70a72f75c9686c7c2962da48b133d17db15c1e2b305f5cb58bb49721f50fef5eb91b13cf7135)
(k 7 11 0x7a0473c6674605d2c6a6883c720e20272572a057c69a25839db2b71034114840f8c5a043c72d7a33347aa0785c0f1d11a3160080272172b9505440e8ea82b0a8d8991603c4e2a3723460b81787d505437222144523c21c89e217c2f4f7ee11b133579))))))))
(br 196
(br 92
(br 114
(br 127
(br 102
(k 7 10 0x6c9fe9ca99e929c150e9ec85e53d6b0af7c1ec2c033201efd69324cbd9d2b34cab87a298040ff3d2fb0047c457d6807be2197ccf5fc1ec7c81a01977b4bcc6d958c3b4f6642d06cc408f6874f40ff3480ed83a2b0a9d8ae03349da537fcf71)
(br 109
(k 6 10 0x1d87abf1f4575b8064bef2fd0d1db7d6793ebeb5940c6b40d804c47e6fc330fef443d65255a73c10cbe7c6fe14cb55f5a9f1a38cca693647e76c2b6bdfcd39e3b71)
(k 7 12 0x38ce2635f84505998534adccbd685d9733e342ecbb8b58660307a8c6bf1f45622b3d3e6b55c0307ad22b4f309e67a5e23e8f40395b90c2712b3440d4dac04312299e7f0d27fcf278624fbf8d09ebfa1b23f5d2e300776cafec62e44f3fb1d9a418afe90d765c2990d740eb4b4e70ac5decb4989144b3483d5f4040755e34432f995d8c030683a0d696b3b41a03ad3d27)))
(br 177
(k 7 11 0x7a801632703d4852b03d40c3ae23764c02006423607f808f49dec0d3b64ee2278037ec65f93d348c219380e93929e8455f31b066610d8663a420222159243fd213764c0e07a9b256274ac1ea426e87f82bec95b4808862f894740f8af8740477b483ab32fd1b279100e3a089b60f70ccfc04ac2cdcb2a560d04b2a3a12275de8633c9e4a3a12c341b008e8023defd92719)
(k 7 13 0x13a985f493d076321e938360e4f702d622703d781e82dfc1fef607a966b72b7287464e94d03d40622b081ea3d0ff01ea321383d5ec065fa05d7b183a0ff3081ff1fa4f703a7a0b09c6cbf40baf9149b904e7a0882511272d0587a7d038169ee1f4443f5305b987d2725014b09c114049c7fc2717fa202460f5144501118b)))
(br 109
(br 102
(k 7 15 0x31be808b40dc89341113b198df856e5b0ce56b910b53409f1b611f906eb72c2becacf0c6c97882e7b1f96b05c660052f65958c18857b918bfcf689657d91951fa0d9fe801610acca861fe8eb7dd9b8ed85c938b4d22bacc3d01f6bfb880305cf7b406c44a601172cc9cbcd8f3c59b882b09f9427308e98c89d80f10c9d8c271fc44630f2d4f)
(br 117
(k 8 12 0x13c3c5c4e7a1c62671db5f8080fcb8edafc9e5a0be4e7a3880a0295b58083f5568012b2f1cf0070118ed84f9fc60883c4e3f23634802cf5f958563764f6d7e3f2298453cb6446ebe81d008289c1c0f1384e0f2d4f09cddebcb1a2056ebe83a01070040f008380511689a205017dcf0c4176ea180e037e1383c128889ca6095fc3cb53c7e409cf413afe9fc5f6377440afa5a06f44378be8280ed8621880df84e1387805111397a7f0f2d4f6563)
(k 7 11 0x3b18c407a1e01656317330c43117db29a400988380181194c6fc063c60ad21883862cb9e043111383d8cf42fe478cca5a9e188109882c89d818621d9cfc673b88c6547138c7626021b276e24d2d07e038d8481d2ef640a0e020740f71ff7f185709f1ce8760da54d93ffa74078c141d026d63f2569d9de1f81cbb951de3b331912b)))
(br 149
(k 5 9 0x330125895c5e4c689fa2c13076ae1876c1efc6039131012b)
(br 169
(k 8 13 0x5d2c34c8a49c21705f444d2b056e292168d11885cff8c6901c6c21348acb40483f18d6710e3aa257f904a4ed83478c6c1c939e125c43de8b5ccc8818079111491070be882e0be899815c5d846d8fe8627f93e824ffc3fe4524070280e3700f9e1ef9cfa3fbf050f014ba02be8257b01595245d2d8c172480c05d5cf693220d91749710d6ba35ec898dd37c0a026217912b3b)
(k 8 13 0x3b3853c53092961e3fe14c564e2e1389a63491103c053b04a220f3f0761fc3222989a1d8998b44e126426d600afee29296057e30729c08366217f8b4311b062ba1882f18710949db0a65a0c6b431e3248de78d16b38cc85d02989dc885d03053188180aaec20380a621fe9219e8827e72ecc4139e8c40ccf4620aca3f602253d12f9b58fe65052fb2fc0285f6c0bb2df8fd8bfaa1392be9a21d538dcb9176229e61d050702efe0144402888d90517653d8fd84e4a1c5323fb7f1d494b6301)))))
(br 84
(br 102
(br 82
(br 119
(k 7 11 0xfc72c3f1ad0f98030b2b97c9aae2ba17c8312285d883d4170a9c55f64588b9620315c5cc41b27a5f2c6570be463ad03b90501f7a45014049f1cb720a7a114150b988e89400f38f48a4fb8bdcc7655c01abe167fe2297c22d797c2dfc22c08dd8881206e4145cbfa85d740c3edc93c0b310f5e9)
(k 7 9 0x7d0393a0d310741e078a9e81ea5704aae0298818530380a9d31032b0100642878164401eb96368a0280bd20656078ad181fdf480c241ff81a62de20b92c88030f0b8a802037a4314f901ea6326de20556e5e2204177f5c01252b0b))
(br 118
(k 6 9 0x47a1682cbf4028180b9f509f97bc031d3102c0b00be80b3f0da28fa45b902cdd1b0f88b12d075be020b3ff316102c3ff7d07fe160e0e814f42f8080f5bf184ffc2cc43fc02f62111f72d4f)
(br 64
(k 8 14 0xab02a428ed58b8061d1902b560a8c82a2e09c7fc22014ad5635b90165605705f4ef8f40cd40915810066a15178f97f02e060100e53188082e16152ceac0f5353641f5b3193ff02c008b81703ce05c2c2a3647fc2e6a8a9e60a86429958545e1d8403a6a7a3fa17f97d86a1500e2ac67fe0386b62044d4f62c0b4350b3ffe706a193ff7d0be6a7b720bfcbec05aac1d2cc0ac693350a8ff86a27193ff310ff)
(k 7 11 0x6a1abd8dd031842c27c987854641537dd25655bd82aab1130c0d058ac2bd2329a2741b561509d1f917cba764d401ea1bd35637d746ff596257e9d9357b0570f0140cd5560341fe7a03151115cb11740c056cab9a80e8be63ed5a9e206af9627b0555fa6ac5c05f0d7407a95cbe4570ae1ecacc170ba7a575883d4d45715e91963))))
(br 114
(k 8 13 0x374e2150444d4b93c585f8d0d7b25d19c893434331a4ba0699c680f5ad4f170222a0744527009192e33118b1d28a748587a2a00a3d5e4f230d18e61228c49e1ba626e94d16b6bc0f444dd29d7c38165cca8a6ddaf318f570cc3a951aa37576101ef2ad202034c48a3d0d55701b0b620f5af2d075b20f50127171f33740048c9e2c1d0624f5f2717c049a1a31c253114d14af5f0c2e73e8becc463878f57138dd33011799)
(k 8 14 0x130303c22660344c1ea033512ae20d00ae31602c4600c041633c20140d340c968060213e75c2dc604430280f7232f9b22f87b83d5c596030101ef0216951300b5d6c8c895d913172b0144d04c140c02a041a1e4f834810682889981a0f500f022ea0403c28986819a81a02d430fc2c133d0f0867a2302060f61e11810220a070d0b998ab18dd330049f23300654ac13c0cf44f2d07a0171cc40c040907a807428140c1eb72161a0160a064a806025603e60a1601331791)))
(br 76
(br 114
(k 7 11 0x19e06068597e0c97e7ea1e22e00c194bcfaf19e8a0685803dcfd406fd9e2e3e6018272d1ea280d4d3faf845534a85a4adf8c8fe3d27174f15c4e1701a1709ef617275f630445f0d02c070025f64ebe960fa03ae57178f000a788bac8356e13827591701c357c4b0b8033d12e42024e1ba5c1c3c6b409ed423160d4d99)
(br 94
(br 117
(k 8 13 0x3a38605c041f1c339df82e17dff0c1b003d25f7f1302c7d01005fe04810020d1b13cbcf02e0f2fbf827030a63227204145c02c387b28c787cb4f0140117000898ff8790e0b3640a022e6e081050f0b20404cc53068815f4045c010f1726a008b8584a0f880af8981e3e9fc049f02323f22f83c298b97cd50f18e1e0e058705cd68f5fc8717050b06c899b8788277fd506e275f0d05c17d111e3e27f13050199)
(k 7 11 0x3e04cb4c86e8d189e0c8ba1aca1fc5c02e88372c7f06b28fe9e263fb2cca4f8100215c145f46640c0fc93c5c0cc08091e8c932731f604045f4402858049e09e062200f3c3e04028599e9901179133))
(k 6 10 0x18680643afd2c096bfb965a0175f7194b17f72e1d3c3302f80a1e329f0e963f205c03c168c05034b8799d5)))
(br 102
(br 114
(k 7 12 0xbe08f486a5f0a80c223480c66b116458af9621e8becfe1fe69e9ef6517630010ff17001b08161ff7e620d8c6c217d87f8b83d2fb0f8a7f481887f93cbec011f15f91022fe2088076c01a4cc7b6626c9352e00edd66c61148dc86b9f1db9eae34d9869db0f11771)
(br 119
(br 82
(k 7 10 0x5c57c7eed81f1cf3a4ffdac008187a3e26d80b2fd883d47e4ffd8c01a753fd25f3b43fb2785fb107a8fcf4b1815f673fa5ac18c781eadb1f900c315c89f51dc8c7655f3dc5fc452b83d417b117c8a31bf1dbb207ab65becd90ffe3f5c76c7f1fb6c5cecab812b3030125f17b1cf1b)
(k 8 12 0x3d8c236d846c312c5849e5b2206c171ec7e5fc588bb4bf883dbd03c051607dc8c43dbf806c20c5eda42c2b98962c21ecaed6fe02dda7a00bb4c5a45f6c58b48441eec47b03045af00c949fb98f9577f062129e938f762d22f9ee2116dd6a01bd803ed1100c5976d88b80f505d31ed40d8df8160f501c6207b6c21021705b107a99eb92fc5bf688989662e065e60181d02f6c7fdc434d76c41eaf60185f3622ed259bb4129eac4732c40e2dc45ffb40fa59604e0f3ded5f4f63))
(k 7 11 0x5f808df4b2c4c3decacc011ed7c00899ec2c15c42d4390e9e0b972313b45f6c7bcf711fc2501004d66db3dfc2ccf1b13032b0221787007998b9eb181f46078441131031501eb720d8b45c09ed826021f8c4133ff0942dac04cc76c6c3f0c6fc9e5a060984e0f6b0d8b68ced015ba07a1ff721f460972c1e17015da06025f80b720f504d3a7b170b6391)))
(k 7 12 0x7d189e99038102b463445c02c886ba7c3c220a2a0081c160081d940388c2c0333a302060f732d3088220880667462c99028045c6e899910fa307d03cc8785c2c1701e440604cd8c04446421749e658c9927a6813c8d8c7cc270dd36662c6317ab)))))
(br 92
(br 212
(br 184
(br 109
(k 8 13 0x752c4b1031f43d4371382bf6b883e21bb6c694ad26e4e7678bec537d07d113f39c9c94533a817e8ccfc94445c90eecea01e6ea7f7a1e9e961d2d535bc9621f069430f8fcd3869cf14d3eb6ae34a91d8b105f395b9e1fab07c030f95fb525c40f5022537d14d3d2c431f63170dd0f0a50f3e72743058dd430fc94442fd27da3600fb46930eea18f9c803588a7722e10cc27e3e00c1425bf8b8ac07d8cc94fc442bd583a0d4b13a73a9b8958c60a0efd54312872a65639c0b76bd4ba52731)
(br 130
(k 5 8 0x2c5240723720e54e88b740e44c409cc4ad4f034b)
(br 151
(k 7 11 0x1634a5613c8c015958c452c355c4ac094a692e21ce9ea6c6054b0305ccbbeb89ce7d27b18a9cd1ce45a7710ec1b30d482fed6c6a797fbd834edb88764f632325c1f5d07c83eb24f9751a25c287f622af99765c5d03bb2342ecb80d8f7c218f81ea5345a717ab)
(k 8 12 0x12c25b18562182cdd3103913f112564b00a952b9112e7e2a701659eb08abedda77b076c625ea4973b7123074dfdd9100f97df14dbb4e2e0574ef6688ae4407e5f7d4e2ed7572602b4b89110370f08a582256254ac298140d2c0f0fa457f53ab177105d560fc3c2e29894452d8c114e403b90f04a06222587d621293dce062e07871b11c4ba1695179303b03c30453c0d02c481615ca8620b03a93f9149))))
(br 169
(k 7 11 0x2e8644aacab38644ed14451b08aab01cbfc251f13b07c0fb6460ab171fb03a182b932342b711903dc8fe114ba8d1793731143101c910c9f868493a2e3606c869b125c45ef73c7d2fc0e461887d15b592276ab170f75f)
(k 8 12 0x92f47c079c8b2ed17124bfe3b525c51b72138fe221c40e74c48d04aed7d270780d76dc83dee781204425273100d6213362b52c4b638d4f01cea09228071f34d8312293c6a7817435c832120b84319bb0f1720919070078db90e42e8a06a74c49f3eac00c2b0f731091da362ac0f72b43170943e1d0064ac706f9c5cc73c0905cc408bf8fc31e19b031048cd5c6a782c4ac922f8e0feacab588bdc8499fb9c2b086aec45c24e70b94997ff5a9cfc333f31248d10d587d8b1b9ed0f5f95)))
(br 220
(br 184
(br 102
(br 118
(k 7 11 0xfc319512a7f623a0067f2ab1170e42e3e0f8175f13d0142efa01a24b1a93f07c7e0f8be3ce05d7c4f47f62f605c7c96b1790f30c0bcf8ba05039d04a053131cc7129fd8bd831588283e1f601ac71c2e079749fd9029ff2825015b2c27e012b1f5ce0ad858e5fa3f1c85fa3f0ec0c564a128fc7d01175711)
(br 109
(k 6 10 0xff57e089d53c2ba93a4e56b00d3e57c312f64075945ccd8c4b15cac2b03c4ae2e27ed710dc5c8c5c47e1ed2c449cb12c57e41d009f83325112ba501f0f37e1)
(k 8 12 0x2bcf9f8789c07f3e7a1e1f1ff03d9c2e0f89a6357018884e09fb5ec15768b82b9ec444e7fa0cc45953405dc63f40b834efa40cc467c4e199745d958eac1b8ce2cd4bd94e032c8bb882e028fc27b28b8785d172731c0a7b2b8052fb6533c94458d2c951624a95112c4549dbbf56034488a687d3b51203311105c1f729d2a4a227e309d4ed4480c949c253e885893109425950b01712b)))
(br 130
(k 6 9 0x32ccaea069e0b191a9245e49e07020df679376a40288b74ec0e44c4335e40c014444f0f3f194b)
(br 109
(br 228
(k 6 10 0x360fb083f6107b86cfa02721d42b010f70440f51580bec083601045845f00986ec0c23f4a573a6202236ce309884b0f754f)
(br 84
(k 5 6 0x274e4ae940f503d5fd8c0f514e723101057b23582825cda93f91)
(br 192
(k 6 7 0x5339c173d0f03d5d425d28a54b631d5349c0961e9faea7e04494ea0dd58ea05ccc064b11637f)
(k 8 12 0x53171982f560b9fc25095b2053127094c27e960f4622e03cf4fc0f5004ea5886662c27fd65f600f5a9ab05cccdd0c7a2051f900a2e27654bdb04a014bcf0cc0a0e445024a97cc27fa29109ccb4af2fa0fb8395ebe81640be8c43dc0427252946252bc80f73e8c4013971a92ff690e71125152cf710c2734b722998816b91886225117f0fb728106ba5790973ce419bb40b763640b96579d310101603dcc65404ea07444940b8e44bb60226239a579613f2b))))
(br 151
(k 7 10 0x52c497e4f634b011a5892b134cd336a43906cc49e5fef61d98ca927a6918012147dc361d8ac1d5d25310bfa8d26928627d1b391fc9a188655d4b634f110f4678ee5dc46fbc93e341283625315d25cec034f6317ab)
(k 8 13 0x3287e52c1943f296c6054a9158ecc40e442b558650315aaf6c018ca1b562c57c4a890184616088c654aea40540d56ea9e9a7e224c66634a04720606218d4b48ec0e442eaa40a0652a46246533cd5bf1f9634b03f1607b81f2c272250e5f407a9880672738064a7d17df05cfcc0f92e337d1703d40f57d3918dd81eb3b562a45c1cca84b1189a50019888d4a683f218d49523bd51fcd2612249da98b1763fe07aa1444c4a717ab7125ca615e74c43129818578b07fcfa723195912b01)))))
(br 192
(br 149
(k 6 9 0x55862091b03d588ba4af8803e4a7ce062b117f31c121eb541e97a87d8957c7f558030f0fb0faba9f81ed1e1)
(br 189
(k 8 11 0x75d562120fdd43f6102494171b11092363b0fc4b0186809028192dd58c3c18fb5241b0f69f0f6c8158d2c9c0927ee10d0f00c44270d99f25113a40e45a2013bd03cdd4fc3c1fba80f8e25110cb3286b193a5c4808cf838ed5f27007c711064094d0f01f27697a9857c9d7cc1f9f4343f1d0333f190f0339f0703ea1e253f1103407e86f483cc030fb04a22ed0353fb20443e425315d632775ab)
(k 6 9 0x6563111d425312719c09912ec96049c8883806a04241c2c69d9c1225de8787d5884896ea129893817671f5621212988254bbd1119)))
(br 168
(k 8 13 0x3ddcec700fdd44a3372c77331c675c8c81c3dc2ce712af425858c6ab172248902f1b569fa4492244afc83c6ae3fc3fbce079121655c7f87f6e455b7d7c4ab1d07d2715a5c495633018ae5495cc0ec152a2600e2697124a83e87a5c4c8853b5c6912e3561ee021564e198c4957d010387b825190ea0ea2496ac9c2447ec0c44bea5889270d24e7268a24d21e1d9a45eac041944817eb5d5a26440fae383fa02256349733d)
(br 176
(k 7 10 0x157720c42e7fe7fc712afa2502efa5598e3863ce026881e09190c6922e0c85dfc091d4fcb117ab3d0627e038af3db5fbe857997aed9577e7e1603fabf3f3101156f2559d9e918022702e5897d9edc8db013e80e270bec04f62c01c34744e1e8c72fb0bec9d2b2f530a7980988048389eac0f0fcc244e3209cbd43f30709cc4957d01391b)
(k 8 11 0x2e7a0c71c12d57523b670b05c4e7a1ee094258165603162ac04e6a402e2c1f99585c941fb308bd4ab3f33901db00fd58ac062c0fb38e73e95809c9d8d805018ccf249111a492790f07d11007793d0f6709d2b113107a22b107a3a0e123600703d108c1b192b090c66639c7a2a0606c1eece1fdea5878583c8fa98c8c1af44569103037b87e415ade4643dc0e8dc7d172343263054b1f40e032b1b0181)))))
(br 184
(br 192
(k 7 12 0xac26878441712d8c9a4f5610c9c430f03e4446422d894c1e30807d8ca1dd888864e061589ae1386440c0f1940f08f18ff53405d8c3c1b114904b6501b193d58c26e83d0c03c6d9c2703e4441e874e3081381b743cd0eec657cc2b018620441f4a6e8c2bb1191431901b8fb06cfd467188fa811153b0363050ac04454c4960a9f81807eba064ec62288d36ac089848c4b0f1975)
(br 162
(k 7 11 0x671191a328ccd2308c2309faa195d28c8014998486138446c642b4d490191f90f703c220c938d827228acbf4e306cff57cd36ac218c80407afec9810cac441ea3210c0f56103d4560233265f61f90c611f8091803052ae4c40b081e6e8fa18c801878fe9c0183d456be617d82dd8573a021ee124323e0c8881f62fb014a70c959f98062b9d011b91)
(br 152
(k 6 8 0xdd088cbe84b63e700f91e700203d6ec45f464bec4b0c8963f03ec42c188888b62063601f220602c043b0f190f7)
(br 177
(k 7 12 0x7382ff5d9bcc1752f3a7eb097f4610081f6fa2ed0f9dfc95044645da1804dd5fe702e03265f60097c010faa7e91800644ae5400c88182b0110c7c4e323385c271900644274dab0f73b4950446427030fb00803be0087e0fb5f902e2b011ff096c60089eac11138c86e0c9589fad3c4fcc0b811912b190aced00c88182227ab9d1b)
(k 7 11 0x2430f717d86eac490acec087b2d1012b951629207a8ac06ac00ca90c050b0391043e77f31c5de38057d014fd2c57cbec24d3a7421197453cc6d8c3fa48ec07c1f0080352d13f912b9505f7220027fa2662f9952d8c11138b19de70bec360dd8a28450f1388a021ee198962ba90ae3301d13fab8b)))))
(br 192
(k 7 11 0x7a1807dce93844c40b88b387e607d8fcbfd1a0acfcd3a9a120310307f9a0e3ea5fe0ce0e5fe3e60127fa07dd38fcc1c4510c3ec0c834067fa5fe18ce93c681f8faba80d09089f9a6d58018bb3856ea066c4242b6385c4307b984c7bb093195)
(br 176
(k 7 11 0x568b24ce40cf3874c417f9f91a07faa1f166e9887b8582e1fcc71dce1560e7e3798267e624604dc7aa25a45ac7603a2b8b18a686217d9f82e0b8c6ec67eb53af9c6d587b808950909dd70fb0685804c703514450cc962b3f018b07419ed0fc321703ec324e1a12c567e63f87fc0a139d01310123208b9f1a4dab0d113c6d58ad3a2ff01391b)
(k 7 10 0x676346e398f2a31aac63558f984b6302fce00c5ce74b8ff0223a3ef571a0200cfc018c91403020caac1924426073a62558ab3101c04fcc7cc05de39131032586209cc4024539ab8d1bcf))))))
(br 84
(br 220
(br 102
(br 184
(br 162
(k 7 12 0x2ac11156f506c1161e9002612b1ab526ab09ab881bec75beb227fa436ac138c99c541f009581e0023fef6008cb09a8331592abd1e0f22be90d0ac046c46941ffe186a129fa3ca7016f591)
(k 8 13 0x1281889623d0f02d620949c2bb105879858d58d43c7fc58af82cb10f192c47a58878881e88ac40cbe5887c8dc80195808163e054061d192706a3fb5895c064a226217c2a56350ff8252b0bf626af6078ae2a22158fc158a88a693a059585f079e87c1fb1350227a1f157106b960887c54015f07c3e462c0be4363ed8605494020f80d621bd2356a42aab13b86d52b7100f3f479e80098ca8e222ae354c422061f04bbe3d3640a7e30aa405678fb19117))
(br 192
(k 8 12 0x2717ee40d44ef43ce91d21ac6054641567a50540f18824d44dfc0f018e562588ce0939590be5d20886a0488839c8196e9a7a50935b10d012195f1cee8d80f088be7eae2445c1b5fb1153aa25030113f673995034049c84ebe179103a868384804b78898642e1e27c064a222a0e4745f2701a7ba5318794a2f5605405173106c4a120784a0ffe9bd3642609d741e0da500787c98e0f3f2ffbd01caeb1611f35f353d)
(br 176
(k 7 12 0x5c98efe12ca80f57d0ff1dce0e4bd494040d03c2e2a03fc7f4c26a1a85dfc1fe81bd29a6ab885eacf4bec5cbfa541f81ea255898e3b9c1f1b90b035c709a711f1ab3f1c8098e250fc3c2e0041fe3fa099c5fcd4f63c09c34027a035ba9e600806b10d3db918e27b16e83d1d0c809885ea0e9f98260c8d69435ba2447f47d064c5847104e44bd404e4090085ea2c584012f52fb27251b)
(k 7 11 0x5d5e12a2ece2545c4a06afe1a9eb09c80c7802058f8ce013e801253d3747c5c19c5691750cc331593a32917d611c459912f501391b00d45cf404ec4fc2f1c58bf8fee0ea249c1d7f3d2505c3e0cc5cf4910304ce405cc39e559c06b2a3e1125017259505e3988250bb902c1db90072a2e0ea54949539018fcf))))
(br 162
(br 114
(br 200
(k 7 12 0x1706879eaf813cf85c1a7a6e8d9881f970a6d5cd388b20ff57f756345c370684611970539706c68b9388fd03c47e4078789fe81bd31a078b55c40f97a844d506b0e681e29cf8df213f486d28c80da506f6e9706b7ca69682bd29bb542cd2b481f359078998914f90231a2f8223b4ad61a17ea495699701)
(k 8 12 0x683b386603868566e97acb808d9721280d25273d03da51f7010950eb38f6944e03b4ad6021ef9e6e89c48868387d6103225972f5015f03a9fe878ba6340883d9c1b09035d694094f4249c294346c7a0e3aa6a78be6e94cb1518cc67eb19c3f4e3d0f19184a60c94b3a4a299720f0892cb8e98d668eb6cafb8542f9eb5d286831538f6345c9c371b34faa07b9f4cc1a0bd46cdf6b97012d))
(k 7 11 0x48144c0b0b41600cad292a01132b0024f2f899a811330be266a2780cbf85d270c8163dc4c34d2d2bd513d72278144f2f8c9731f2a022ea9e138bed7c5f8f3d019094f0ca9a04dfaf8b95f374c63c6c9706b3c034bd46d7c9703d40a0295898363c045f0280f5eb1e81988929fafc64044bd464e75c8443eaf1e15c5eb2e0d012d91))
(br 127
(k 7 10 0x194fa50d495028e91b4f255622e8fc2d7c644c15e5ae2008995ea98c2d2563c4e1580a6603220093e4e93187b4a1e9394a5bb56355d3c07a83d8d16aba79fe875a9ebcb4021684aa79887a4aa7b3829b0bfb96ab83a0f1018f1f3ab)
(br 157
(k 6 9 0x9c4854136a827126a1383c2a0799c880204a4f46954f0e3aa47c896858dc8949c02be561697c2f838ae3d274fab)
(br 107
(k 8 12 0x164f902a5fab489fe8160103dc7a9f208c9cb4be00af6c6044541623ab00557231e3e617f54271a84e2a19630b6470cc70a89415448358f630b016069f207aaf89812b99e8478981808260cb98c6ab8f0b0652200c9c3291af2d01ea3e60b6470c23c7e165626bf7203c0e1f607a998066f4fc3d8c07b182a0158c3c4dfc0331aac0f5883d401d8c4c0d3c40f5891e07962443d43517ab1ec57c6c07828220f52ac3c64ab31939681200c33153f0c81444052ac643c558788c558783f752acfcc257c1cab273d4f)
(k 6 9 0x5a012b06a230a4a89e5a4604f98535892dcb71306b2b8722062ac1fe1eea833864edd24586254ac4c057c1f12a3e560315))))))
(br 184
(br 102
(br 118
(k 6 10 0x1f088df03f033ffad89394deaad38d4dc9ce0197e83e0fc79867ec2034e3621fde3c0ea45c1f23c440883c940f5347d481f93354fd1ec2722988a17b1005c73f114f)
(k 8 12 0x8103c2aae02cac0f35b130c22c0f48229abd845bd42b0c81f7c331ad0318605c6a4a19e9570f85f2c30d433d206c61380f9a878ff80fac437a4567487c721c83cbf626a0e889b10fd37b03c0f9c83cbdcbe0583ee4640d4e43e5720b235255706a1f6239d311a517203170ac440f8c8e8451154d622e15888fae70ffc720061f6a62e8a158d42f631f2fe5880c066dd3a565880c398f9350ae1803589a9b257aa159626b02c2356ac592c5d3020beec407aa6a29822879d8c08033fdd52ba971))
(br 118
(k 7 10 0x1a17006aeab00a56338b006321a7fa1aa5633170ce4dc208834670ce70f9ce1f08c788b451890c1607b764c0685c78281e356e80add0680b6f5a0f8441fbf3764e9cdd16fba3e118f1939)
(k 8 13 0xac3919a50588182cae0784e10f9c480685c0c1ea6a0b80b0def860703c222aa51601fab703e10cc085c0539712bd50062a19630bb0f9193b7407cb10fcb9193c58b17b07c8c079fe8c8680f29b1861185f5ce166e989ba3e0cec40bdcdd2fd61887e3cdda757931620f5eb2145d97bb0743f1e078835ab4e4e3e62e184c43e0a6dd8d17930e712cea3c932ff7b034dd9723354e23765c1b1a2e4e03e1e10c5c9c5ba1eec681e0feeb881e07e5c9c43dda51939ab)))
(br 160
(k 7 10 0x929145032079c450d10c24bd8533513457f003c7310d5e731171ce2e132a0ad120685eacbb49c887b8620fa1c7832631143f0342e1ee5ffaa89057aa37458342f56461609c3e1387d6502864581c3f7a01d2472248b848dd490941b160d44c273752644069381dbb567200735134981451b)
(br 76
(k 7 11 0x300f540d0cbc8570189c484f0d8c82e660d910160dba6e434870343e636035ba62435cc78b92a09c841a36450b70f1645dba328672068278b0684e2f323fa54e57c0f374278b06af81ea2717d5c5c7f4a807091b394fab)
(br 64
(k 7 10 0x1ba390bd5803d4d0d731e1fc96f436920167f05e1caf5415ca82e4417254e6ac2c45cb1b9d502f749525495f08f07b858330e5600c5432c608a1e1d39c111b0315275460b3a61cac05de952188e92ff45131b354981)
(br 52
(k 8 14 0x2541624c3813356a82ac70205eac92438920d02e660d2e524fcc6fad4e03644937a1265416875f1c26ad503d58e041a98c6d0f1e9e20d9461e0b087b10f2c42d24068d8362a0b310dd8f432ad22491b39016fa9307b88607ed0c91b90b43c792201a624f56491b17034930c71d732a871721a6a8335702c88b9242d7c11868249a8544c3c06878ac2a6ec881cbc95a241a08b621add49351240486f48127356365ca4c6a9582b84b90257d265405d24d4172b08eae1d3c709ab543563812ff)
(k 7 9 0x17b72319ac6c340db1837222e01b574a2f644bccb95e81a3626923562c2b55a1c912470c2b130b17172161abe02c7480edf26af202ef4027a454e9351b491300ea2ab80c54127a40c310f5356381)))))))
(br 114
(br 109
(k 6 9 0x5c0581e5a967fa087e94b0f1ba0f3761d2d7c298244b31e92f9ab1e22e9e0d39e863550c129e2de94d607b74dd1fe96a81f0f0a6621f270f12d39)
(k 7 12 0xbaf81f171c9681e0b07d627d278bdc86add1ac0bd5173103a25cb43e2c0b4b01edde937754e499278e9df790c7eb5396ea8b85f8b17d2c033455fd2d3c879c8d2d50ed45349cbc8bb5c986e3504f0d090fd18ebe390e53ed41c310437b97450941cbdbfaf84b1c8622f9e2580c2e00c97a445394f1b13c72278e6d46fbc8f26954ea8a9d539007d2394f172d27))
(br 96
(br 184
(k 7 11 0x35ec2e068d62fa202a24c313b19468744bad7baa05fad02396b4b275121cc78cd811ca2416446a8b85f0d1ad7a138d4351b87f5a585d1fa97fdd2c634974eb6b43ea8be182e0b07c09d202a3f2c1f5cefe3fbc78bea84e18487d669176b3919)
(br 174
(k 5 10 0x102064091e2fa208819431640611c70b919351b9c38fd60cb86f43c278c886c78f174b)
(k 8 13 0x17d19508696172f817d12e466042c8f0064e0c87a781abe37c19e90309d7dfc19952f4075f1a2352dc5d5c3205c7f4bf86062ae2e810352fa45cbeb9dfe3c2d8c68c5810de87a591e190d04513357f4a8bd2f86b1e96171204cd4cb1932d4b122580d8c1701e352517a4a42594b02e449ac03e9133532d126598d7dc396b190dcf08ba22443e8c0b8ed310150c0c4413cfef43c640f01c240b310e9e1034535811b)))
(br 104
(k 6 9 0xa9352a409a78fe8b33a20c72b515666744ce2c0ce58d46613e440c3407a785189e7816a1c3d7dd3f2c16922163e75209e7fbd0f03c11050530f4f6383c38050f0b994b)
(br 94
(k 7 11 0x3667468c171024f059101f2d1719330341b4f0e9cf8f8120594d199030d1c32d02e0f874f1aabee036271f606f485c8d8b4357df3c408346c27029680f1915a1e0f0e9f960581602d5c0a2e6e1643c2e2043c2ccc0bea94c1a8142c4c0b13c3e04647e403079fc0702859aa1bb1c1c0be380f174f0587994b)
(k 7 11 0x2fa20d0325d4896e2fe01916170cc0bd4a640e07440078f331e1ec32be0c8ba7a5c387217258194b12f2d3c1705c27eb5e8652c7e4193468c0c8b8321a06204723207c1633d6bd4ba92dd5))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 6) 279 (0x10044002100000000000000000000000000000000, 0x400002001004010000000000000000000000000000) :=
  (br 147
(br 124
(br 114
(br 165
(k 7 13 0x18d0c1b8fd8740e6fc757e4040547ced5e2bca14f13b1a416308099d54bc498f8240dd1a7e61bb08123a1aed671540d6117a809c8d83397aa8020fc99183597e95ac235908f84f121091508c93118f86ece72da0e5bcc2a58736ec0f318c3f4b371b50e41bbb058880f33905b3863d7fcc942509083c60c01bf2351)
(br 179
(k 7 12 0x7f2f01da17f390771ee607c6440f89c8ff942219980c5c451cb5b68391b872375f923dcc8f2d0e46e1c8dd7e43d7316cb53f4bdc1a474c41b8e9c87c8432d8fd8c25b250b3317b1d032305c9b0b0063e26dd63e28f0b7307a122857ec5b9b05a7ea063e5e023eb1f110e9d425ee2875c0da99b019c8d825c5f6cc4db390078ed988b82c2f399b16c19ebaa4743e40d9c8c2c7310351)
(k 7 11 0xdd0c0bccc6e366505a436910d9c3dc7c129182ada622d53cd5e12b68481d9fd8ff43b6d978d8c6a21220d2f1b1f05e3b43c45e0f5fdc5f90f73baf230030f1230f58d44c56c4300cb40253fd594303054346c0acbe440d6709054370d00c2a6cc0c742a00c9434b415044d2670d513127)))
(br 108
(br 130
(k 7 13 0x158cc048987653964a0623e31e295e897131b0f6e65e208424621f206810ac97892a67eb091b4c43dc0899c274d141485e2a332cb03428aca1812b9948621f16d114c6a23b862182c978acc747fa3a6dcedb41f990c7c12361892e31bb0c515444c0c03ee863f615928f8992e6318250fd730092f14786898d81a234373cc07b868386318e6c4407b9fb38748d88fe9610d13e5510b)
(br 82
(br 165
(k 7 11 0x24febd02c01550098f5150ac2c01d48c72ff6f72043ff8f3b554f30cebb030a802169e20ada4ad0302a13d62f5391b103760a83bd62f547c99181f200777ae3d04f1e1f22a2feec1f56dafe4c8c03de6ea40d8fa81ee1b1edad681ee01bf390018b2b0b51)
(k 8 11 0x22c7c018ebb403153105d51150b3b4058fa8ff45405a8a7982a02d453cfac2b07dc7c171e0842f19f1512a10485da5e61ee59bb56e2f15fb2b6b930b28525152b272158583e4ed068349cd387c8a2850ac2c0d399b2f10e5da3592e3aed2b01d5132c3cd1f521a5ee0e81d0d11412b35210d675c0c0418c98011f18b98151f054c4120243dce67fa0a809152f502a620a8fc79db68009fe87d4bc4151e807aca409054c403015127))
(br 78
(k 8 11 0x4413acd67613894027fae60129e63ea479fe802a184a02165693cd6a9b0981017db383acf343d80b99c8d805a756855938f063e9b383800f5a3d542c014798c0801856982a2f117ac99c8620109cbf41f617323000b9a798fa83ea0f329016e7360fb802071f509c176dfe5fe1ee0f6b5a016ba3381f25eb260a19c2f1310f9270adb51503dce401a1e75a1ee160e3187dc0b731180df87311988fad700256ae46854142c2fed40b0f3ad00b110f3cd1265febf23078f51)
(br 94
(br 213
(k 6 9 0xf66b042ad031b8384a1d264108a9d83e25f6da4e0436e731f30424600dfcce216d9906c4c8fa8211fb0e9d91c0823015105)
(k 8 12 0x128040447c47cc6c5ad6801c870c7cc0b8dbf510317f008286d990ce4702044119082df81615ad51070061fa11e98c36d1421f2a22a4e02a14179938a80a289381e7ab7f89923678811b5c08232f485cf0c0ade82a47323ea08dccbec0d095c3bf21001dfbf85511ac29eb74c8101b5aa2420e398068551276ff06c08b7e4386a29e65e20853603013b4aa01809381b0fc8e0415058041185df80d03ad5107eb))
(br 86
(k 8 12 0x124f71fdad6687b3100c7dcc0ce0f9a00879c08022500c7c12e636499551e4ca0614311ec7fc9985030b7413dc981c56f40f90dd7fc428de3d3c4010161ee05db8f98f8801310140216083a637670083c0802016425ee13818f8012f309cbf4b76931732300f7a6d9cc33c7e688fbd083521041cbf4cf9afee6b8ae5fa23c0d9ebd4fd40b4c87cc13984072133df8670519c0e3f3406c475cdb99ad4f1011030f30674f38fbd1edcc0a80e3eb7a419c0cc400c7ec142cbf072351)
(k 7 10 0xb09c5402eb46c15bd0030a029b81726470204e0e852334c4285450043fb050b0f71e0513861cfdb78a7cc0587ef1838aa880021e77ea21b2fdb7344b8e92a4b8eac80e2a4685ebae05ea37532e0b5a07b2f117ac98a86e0a03a9ee6e93012339))))))
(br 111
(br 90
(br 179
(k 7 11 0x5a6c2639c527e25e392f70fe0beb95cbd9425c5e04309c84ecd120cc721705a5ee07236b25c336503eb81297bf58525e2ae5e3a104ae5e132266c17e485d941784d0c0fbc09858460e0305)
(k 8 11 0x120b0fe05c99cb5809819290217c20240c0197806725ac92700c0316813810b430500a0f9383e7e23f60124a4e0703014112725cbf27e20949c0cb40f8c4313f1570c49c6d4083e48135709484050c2a20f02162a2057e40903d380e0600cc400cc48dbcc2e5a04a4c498f91e3f1315712e07c3923a15e7fa133104a16429881ee01ee52e2412f1cb5c984ff3107e0987d90859b6396b05e69fe05c2c875ddc024632e108997b96621b70595))
(br 92
(br 78
(k 7 11 0x10e48aa086161ee53261dabc134b94848219714aaa827b2d01200c9948a520acc416516682dfa527e7d61365a760ee7202abbe4b9bf449ec8d893d976cdd38771f92954e3babcaf2dad3b0863eaa01eed7260c4875a4e062bf20b4f3770fa12315b29bb)
(k 7 12 0xddbdc8d7a52af5940dc7cc841b9186e1f516ed64b9fea7e93cef55405e6d6837aca7ea76984d2213b0bd055500400cb8020a3eaa52910ad6b30bcc696fd3343cc3fb2f505021b729411f91672e568281a4f317ab58d930c7c90a5e79aa53b911675ea17adeeff259afee7f554b33880686972915a1dc7c02bddf75510ca594150cb9ee2ceb6dc573f410bcc0b009fd95c147e4bd014065eaa53b13))
(br 100
(k 8 13 0xb2936c584295058ff6bc0094e774a06b29c8236b32c09026b2040b8f9909d80600944cd0fed7fa4b1fb1d8f99080e0181a90f115c220297cd6e863f214089097a8212f3a53b0540629ddc05dab6d463c44286aa80b73076148ea42a8e810dbabca835944c009c839097700f7098b510a21ee0f9d7968a200615a6460265416148392d1cca57ec04fcfac2d014af6e15c15dccb4a27e77e3f20a3037f5200aaef8408788ebbc251f86d38130a5456c0a5456c5507ad084510d40d4902396b0a21a810fe822812f305bbcb)
(k 7 10 0x52100c349701ee2a0a0122ac90586d78f9806044148442c790b4a1a26068da0a7792f6635dbf5de0a025ae0b4b5a0347c127780d384a7780ef9c8030087fa1f3210f100642651307337ac788ff5440513cb89))))
(br 117
(br 179
(k 7 10 0x425717a13180f1a905f64432d928b6ee8209c0e24890e1673706e1712ca0581f78ee448bf61f33f203077419f9019c833d3b5c67371fb19c898f77070504d5a277081605f4b18198dc1c7ecee0a1bccbc4613928460eb607707651fd890d)
(k 7 10 0x1987c28818387a119441c171c44d385c05c48371f5b70f78bb03eef48167071643190450c69bb3c08582a18056d2d54451708ce51050b023672883e38198fad92868a1db1e8372fd2d6243e4520b8860a0843ec1ef444a881526071923644821a11b0fb21895dc2c5b1b8370187d93827a104f42da5b0064e4ac7211f15))
(br 105
(br 118
(k 7 10 0x655781197c8f8e18af0214e216bed006b61a04484566457052d60aabe585b0d654102aaf14806da8fe87eaa4280ec69e2ef331227fb401ad86821570e30517194847c47cc1486246b602a5f2da01db4523fa01e4c8c7c70c5508d1e555f9031235baf24cda01c5410c9a15addd3c664073bd5c0d7690cda1df7c09a70105393b)
(br 107
(br 94
(k 7 9 0x82120272e3e45b0280a1620849fa8cb2f1004b66593e212fe16530c212f071f0141088986ce9e6eb0be42f96ff0fc4bc72c03f477841297adb2818053f0a21f37fa294143f4d367b8152f16b02bd8772ae380aa714eb66c82b7eb7f94e0a96c84bc402f84942a5bebad99)
(k 7 11 0x85295288d036508deb6b0f77a2ed457b86a59918f3603f624fc4cbd8db1aceca5e0e824670500612e7cad8123a048290bac70f583f1e103a420e469ec16b6ec3b2b56c148e96dad0420b9808404fd58206295100929ad2f2b40380a888dad779989cb))
(k 7 13 0x2df7899cb0852a038ed9b1805f0874e195efa103dca93fe64940b0e90c484f87ec48216b2ba080915c531e21f22055c0857ee6499d71329e6aeee5ead978821204b410ebd1bb96c0c032b902112107630853197886e5ef322f07b0f743930bc9f9330e3d5c10cc8bc14048c622812107a115)))
(br 99
(br 113
(k 8 12 0xb4ff22f085ae5b27c1d8c090c3ae0483826b65eba0244d226f8bd961cac25e133b0425eb32c60a00721c3630788c605e6898205bf6dc3c415dcf3412275208625bb2703a1684dd8127ab62a6fcaa548132106d69f99021793ccbc4812f5bb0bc5e22f50bfbcf5df2d0409f288436848410f1009cfd84b7881251e331c7c84fec04e99c83816a084816a08487d0c3686c241c09c785e13224269fe4a6d0b55213c33127a1)
(br 107
(k 8 13 0x2343acbdc4f10ff87eb2978336a4bc5de8203f4bdc0a8532c48981301634f497a7014a72d04c24059481b0f33fde146d68264682c48d35b0280a7ff014f4a3a7a91dc5a51a5c2451d3ad41cb026ad728b741653100921050b4bc882f99fd4095a5e05e439a2f92373d5bfc1087eb4cbc434cf56fbc69938142f0b70d3cdde2df59d84a489485b25510be5dc61d682f30fd186b35b0280e31b7ad6fd6ff1a63a69ad978825b70272f310aeadf5cc899518c56c20e9938220b75825270585212a7983a5e21f21fa074be47799d3e16563)
(k 5 7 0x14225991433206f433286b21d03a0089c280b210591)))
(k 6 10 0x15c04164401f242133e09dec0a820ec3dc41630578f10f7084ee272b97880a5ef426e2a0ecbc0287b94a13090580f7052d9783d0141cb32dde010bb3e19c94256cb705630d)))))))
(br 114
(br 131
(br 179
(br 92
(k 7 13 0x17e7ad0c26ccccf038d0df9aaf985a11fd0a00c0dd96fda70d907e9e6dfa2f51fd6d1f49e6de0ac1bb217b98ccd56b4135fcce2a879d686f1ff33e6f59f989b33079850cd87e89b49a79ecb7e81b9b3697a8a94d08e17ac7c42f9f954678f30459caaa18de624e1bc1f29b2f119d946f5fd70090fd91a99d)
(k 7 12 0x6185a0bd5f46ce41ba952272126bf3223cb43616b083633d98e61e39e731aaa0062ee622a88edbc631b8428e4ec36b447d9822bd8ff99cb319b545e3428564dc1f1333bd70ce1a00c5c390dbf13d664198fd4e439991f33541f11c869da68235110c96235640c1a9d39a96d072fecd0d6b28d2f7365c425ae9275210ce4395fd77b06642036383))
(br 194
(k 7 10 0x2527450034d13a284ecebe15ed7261221ee5e17d78032f6f2701ee5e6f16448be86d7ad84821e0a3c2f934d0252f675b1f05ece0bd9d640ccbd9c31c8d65447d4432887d823511f409afd0125e049c9f9b38684895824bc67396d07)
(k 8 12 0x1cf3c17bf88d7c0cdb47c6d2d5442428e083edb26126da3e00d2551c13798c7a6817e7b38935f1f15e3797af85ea2122f8ec06d79798ad84a6719c86be2ecd92f2945434831421fb1a06624e17cdc0ccfd9c3347a4d141cdb4018bb9d44fc2417ea3822340db63cc5340bf3d9ccf090bcc56e54199782f6705fc6121f498771e9a05f9ece578cf37f1978480f707d8841aaf2f315b086cf18831031733c682f9cbf99d8ce6aa1b3c123fabc516f312f272d)))
(br 117
(k 8 13 0x1f2f02a3e015ef34c88fd482a61407de8605868570414e5a1a7b9100f56765632f4919cbe07c8d5f590d07c549c05a88c6be1b94431af9443ec540b5ad8d5916b1a1abe5a88d59068da8e388def538dd0c1c1c8925990c1e23f6d5a96d013aab1b3a44971712fde3da5f347b16c864413b3b18fd85a0427e79ede668a767639b256a9782f1b1ed8ce30605f7b2273d649c7b07e2662e0bab4370bc781e217a7ef6eeb8be01e672be1b55036725f6da98d01)
(br 103
(br 76
(k 8 12 0x1f0161a362f887c7c42f89a26f285af8884431fb5002b66b00bef434ab76d5c46d2886d9b1fd5436d0cfb8dae2721c816a36a058fe72360e40c4d610e5fc369453c46b2789ff4bdc01e4cfb802e39a2f9c58c7c59c2dca817d64fccdb3ea36f78b29d0fb432741ceb8d8e61886b0c7c405ec9500fb0b18cac78a1955b01e24f367072d60788f8f580f14d358594d35f587d677ff8f0d6da6fa10117)
(k 8 12 0x2e3f553819f64047c4188f8b7da6df81e253d9e787b0789ffe3dd601c8c0fe9cb38022efa4adacc8508aa55c4920161f62a2f964362485a18490b0486d8f31954dc105c369cb883dae9c98c139cb887d817dfce7345b710baebbb4e82339a19fd2746d11d083de69aee2baa18fb0fb7f30e2460c495016d2febfd8620e386397f4aafcf8f88726319c490cf36720207c8c01175f71fb0a5395f02c87888db50c61151f9f05c246cec1ec075c4e0423e2ced663059ce80eb89c956b7183))
(br 89
(br 194
(br 76
(k 7 11 0xc6509be3c437abc3cc8303e022703733fd20c47c1a788f9860b785b9e0667bae846081e6855157356c2a838aab75a1e60a13f57f160b793a0f703f68413d681e7bf819efc888f4cf1f632f033aaad42fef274bd6b5fcc3480801878d793b9827af7f39)
(k 8 13 0x4e97ec2803a907cc72df2f7660cef63e601b52677b393b0435a4bd48974eec8024a5ea0120e222dbdf58d13d80793211fb0b5264a460849c0e4d8040f52019ec972100e756c3cc0361407d1e520c0bc79b05b32e422dce893250bfb24180c963f5edfcbc24d4b041c8929e7b21c928390f1970fa730a774a083d71ed6c3fbadcd0f49d5b1de1b5a49652f63003cda914a727600d94049eed89276de08734ca0f881f8fad69fc0a8fb9a79d481276da228d9495f0bcd9491fc14d))
(br 208
(k 6 12 0xe69352c113306c60244ad7f87a9e752da24e0a68076d02d4401fb1e2ad072d879899d526d2815b5eb26aa4f157cc90672fe635f8d)
(k 8 13 0x51a74faf89a73d668908979316cbf3e139282151134e7548c218721097cf882f5f5fde312e424b8361407be7842de5f1a3795e5a07baf8492e0d0cc2f1cf6d3813a2ce09a66971f2f82f31dfec7c7ec0b2523ad11f9e399180eda13e7ea3fb491396cb44401e27254afcbb44848d318bb3a284845d8d9701f44bc0089c3614090243452b1cf8a87e80b4ed1f966c6ad924d10027e2ce9a6605b2fcd0c15ff094d2116c4e0fc6a45f21018d9717)))
(br 102
(k 6 10 0x1ae97b5c704179b1869cf912f0092f929da7f67a7694b36720f527584ece90fec14dad10a152504d28253da74bc096d91a9)
(k 8 12 0x26abc1f419d8760064f1a1da6b99fe80208db5063e02d3427631982b2e837301ac75e3e60169e79e6f608a90783510014f3a92be34334e8ff2e760439a0f06721c78c4e928421260a6803e7d7956344e9280221093053401ebf3e35fc010486f9d25268555b1541e343ceb409e74c14d25230d642031ac04d6908695213aa6b4272df1cec880d2701bca0253ce3e5fc4686a75845bd102c838515a4e5b5521632f))))))
(br 129
(br 118
(br 152
(k 6 10 0x7ec14124fe9c06e9cfc873a12514540218ca482b50bf8c71b1830efa48bcb764142c01a2849159f23cc22edfd0c1fb010531)
(br 117
(k 4 5 0xee0a1dc150401cf00401050b)
(br 180
(k 8 12 0x2744e92a48dd25af016ebce8219f085ec54c9ef25310063faaf0047c43090c023ee59b746d242c06d34924a13a364a12084cc0916ce809c8160c5b455ba27d673a058fb9deda861de74079415002c7864c8ecc341af00225331d809252180504e400f8c0118d6e6674bd740496c4e2a1dcec2500a7982f2100d94553b1f18909a5e2a92a47c47200f8cbe749d06ba9ef4ff276cc7bdd4913)
(k 6 9 0x17829ddec486d0ed5c15240108b0abf218cd86d05bb0bc267401201333b39012639d2f0a9bfb6f80b153b550139eda0083197ce9242c2f096f131b))))
(br 117
(k 7 11 0x43374973c4304a93babece00f12132d3ce35540bc4e24926ea09282f09843591dc15c524430f40fd9dd55c45a0a8272338c64f38d18cdd4125055bdc9775f010926e71842ee0a2507bef490ce46afdc082a18493706841ad5086771a3594063f67705010b)
(br 113
(br 100
(k 6 12 0x66e1bbe95c0a6042d7c524049e55f71fb5a9b8264c0c3020a02787420535924dcc4250b27425dc05a861f609b69b886095927)
(k 8 15 0x78a2af84e12b20874af628565c4dc2f0ee6f8209cbf29fe0256c2dcc85e3424ae243291389000f94bcd6ae26e0379502591ba68716d3bd3a388789de9d29a92077c05aba74ec4d246109c421f6219c5b41a3d84e424fad5920fd0424ef64bbe0777b455f04ac803ec84c43bf94ae210fb34564db920b3ca210905dab883657c2c368fe83c4c43ec59437b3706f26184146193005294fb00ac929217731813444906e121f2b7102de2f014ec0cbd5de15d0aa17705262095b053b2a1272f11363))
(k 7 15 0x933a093be52109bca9de08b2a426e04849049b5148941f6f6be8a0995041275f00c250d662431a6867391640d240ddfd4c41b9f9242d844105f456716c256494340427e40828585f029dc243e40916c4c2db38256494341b5927d14e7847e49967eb2bece208bece17c3ecdc131b033c4ad92867635f290995d1))))
(br 149
(br 111
(br 131
(k 8 13 0xf7130fb931aa9a05435f04989807225eaa15c4c431997928032f00d045c0d287aa5e739f44d7c15d8419b7f8ab4adbaa014ec434b97c8827067202005bcc008b81eebe5ea2fd104cc00c149a7e3257c6c97a8bbba18144a5046aafc80f7e5a9135f930916c17224ff5cc1057e4cb67305c7c47cc171262d7144a0a880ed3ec1ee42461b8240c831fd047fd55f006822e2600fb2452e5ea420a64a45ceae12b5c9816a0a448420d08cf55dcb604d7c33250865a2e23012f31)
(br 103
(k 8 11 0x8cff557c30877130fb572681482f7e2c22189a4d980fb930a5443094849d90fb43d50b1bfc437d3542d9490e482e05db47c45b29610b68f2f71242496b8a240bd6c83932ff1245daf643ecc4d50d9126a89f780b3f3264c836ada86c8417cbd45f936b1cd34b61c7649fe921f6120aec22f414482e39104be846caa8ef7704b650421485b2d706263f9b2c25989a4839a14e8ae337d1b2e2410982f21a105e42139d29d501)
(br 82
(br 201
(k 7 10 0x26c93bf3391bd7d5c04aaf377a2202ee65e614e682f0f710ca75c14b887f5f95da1993070a626880a932f301412a0b98ef4129f548f0593cd13a7ff26dfe79c9dd1054175c01850b05b179a1af80f71703dc8cd55f3104abe510b8b)
(k 8 13 0x1f90bc6a4bc2f1109d80335966e23b5519e3e63b6d60a48eb4b9a403016b0055c852ce3c8b2f5498310c5f930040139c4a6f04a7e0171d79b00286094c20306e621a0cd76a9053cc0943eed46adaa79f58517103ecffc0db8cdd281fb43ef930b0053620c3dc6f6193399883ad7ee4c021bc3ec3fb5435f3540a094fed40fb1053cc2b87d93cfac43a577c98583ee631618818c9908a812dab8a0c52bbd7cc2fdeb3f0b0929))
(k 7 10 0x7e62116ecc2f01412247214a1f642208097d08528f9c4a7d8e600b7e8179d69050fbc1ee2494890159d2a4816f247f6e16ecc391780e58013901f52f1712fa14104d6f1005ac011f969794408d34ee0bfe854f26167582e9ee17d2926460273aa188d620979a7a82187db1f3e5de355c45e74a5fa2b94a16316149e5))))
(br 108
(br 121
(k 7 10 0x2518c2c12e36a5e86e5ea820ea3d9cb50dc2cce358a10f33fb884fb7b0886ecf9b1eae0dcbd4019ba0966290b50f317dfe3d646cacaccddc524092aa8ab22a514595fe83a1fd0ceda8a7f66b030916a4f51136a0eb3a7ecc8676351063457b3381feacda8a4591fe8db8a4af837670be1)
(k 7 12 0xc90882b818d8985fc703febece07ece7090c0593455fb53eac801a70b55fe1eb37f813edc61426020df08799488b1304c0babe4a2f74504e7d5e4c09cfa480497aa3d6414540a56b8ebe0857c2c3775986b2ce5a96bd62f507b6a9e612126992f50cf3f1eb20a2c81ff59c70364f32f27e9459c1f49564440fb83e527ca06c3dc199294908485113d47d2529210be1d1))
(br 118
(k 7 9 0x122a10ce9787266059da613b2cccfed2f33c03096d49057170a9833a922a67445048a8394ff7694a769daa8efa91db6a48d898399d018b680a6b5417abad0c61312f01ee2d3b8488501cf89031d)
(br 113
(k 7 11 0xa135e196d040256c2f577591ecdd8c2ca6809d113037058e61252ee0265212b68206b97a87d9b8c20b16a421252ee1badb18180982c13097729012b3129f6136a49fe02ebe8bda23d3fdda1893fddafa2676817615d098174ff2147f60302b886b4f530aef294826698ae7f3087de18135f189ca12da6e17df43883c4fec9a03e522402c7a944d5c04412e33e37d35949)
(k 8 13 0x4cac837d700ff97894f0cc81814d3aca48927087eafd6393f9f7d6126ce95de1251412ba5263833eaafa2818c86659c5b41091d12413e3baace0620909b9983872ce12f10929067371484e98c70bd74c24148ff814c4f097eb3ac8ce1b041213f3099cdc30f081f605fa420fff097882d4d70f5a7981290a68143ccfca42c1042475821eb384bc624977ca400be167213f02ce13843cd1ecf92052bece11c70ef6a209484ac80bf87559cdccc016742c02409eb8dd51c5042085beac8119dc0b5209a6ea80a5b41294fbd1)))))
(br 169
(br 89
(br 113
(k 7 12 0x3e849dc699f9af844a4d283f3092f5510dc16bfd826ee9222c1c792600b273e3c624c843d7fb507afe123180c9f603f1ea5ea92ee0fa0e7f639225bf641f1cf9889df47eb8b544098260c34cbd51eee6984a48d87d841f1b5f94777b0826fa6048127e60dddc0e1f63e86248771f211a692121725)
(k 7 11 0x1262453a483f1a70d21f66f06861f8892be60272df44a1a538bd1e1f866e1090b8333f04869283e84b24d7169faf912831bddd10144a0afd9f5778931ea7f4e0fe9ec143da48ba187b1ef248419bb8864f312e7807cf3b897269c2fbd83ec35cbd59e7cc14458052f52d4117014b))
(br 104
(br 117
(k 6 8 0xa20e3382828839b820839087d8a894053f895aa8601c86330ae1554216a47f434670a47edaa770501)
(k 8 14 0x1c2433a0864cee2a4a122ee4a248dee81f749124ac04150aaee0381583bf512b01f7e1031ba0683d1124548b3741ff01d71449d25012611f70171012c2b65cc060c07fc07d55c7fcbc674941f71f55407842fd432b2901df094818488124b3add0341e883fb83018a8418a786746110b3a4a42128680f89294ee8f62a89ea0f8948e11ff55ad3d9f99361495494121e6025636264181ba63d80987d90818a9c207d8a826863b926bfba365ba9d13012b37))
(br 94
(br 117
(k 6 8 0xa84a1a066e125004fc369c130083437e84821f62a6e0ce1a1f240a187e6a1538ce8d1f78c7edaa770105)
(k 8 14 0x446c044fc854e3761128682741a065e24892de26360933bbe124495d0986a76dc2487c414041793ec663fa861984ef7f284cd3095bf7d246ca417aa8664612449556f178d861010c2936f0bc7d46c068180a663fa530322354198570319909f824967469385d60ccfd3cc0702707c2dfec209928685fde10e1b7292520c6f774427dbb8922112ef80321083211b2f5778980981c0c16bb9270c3ec1a6e219242d4189a6602a4c984d51078115))
(br 84
(br 118
(k 6 9 0x3405010cc026bdfcc292004ac0d4903e25665a4b7898d8930fd7f413ba198491244edc3415c98a928df2b3541415928aa18e51f100d6f11b218660d05a70925633df0129)
(k 8 12 0x125073a105744912584dc342517cc2bf30103427404940097884c18d8496e92849b33bf550c2f09bde9202375277c068083dc0dd6b7c3d406a4d29c20d097749d012f1132902b89ce8086f101dd3709a5a149c2492d2512426a4f78d70f709baf7fe04c7f1e09934bd4bdc150c118286c1b2f5027ae0b7643414ea86e83dec203025620481030dd0256821ec8302102560e27060df0c179958680887a82fe5a29427b2091b814915))
(br 117
(k 6 10 0xa82e8da485494249b80bd9c57abc216a4f783f671c702d52b054305ea860d086ce2b0501)
(br 152
(k 7 11 0x6b441b1445a7e66adb849b75786c94029ab3fe25610101ef3a04d240103a0f782f1302504150cac01ee1b2d4d06c43a9e10dfef610129001610ad0cb41fcb5c2aa996f00a5a010841b9de1292f09205430b405064421898552d4903fb7a4efa0e3c0da88b52b430715)
(k 7 11 0x3460c09784125f22608542182401252b01c560d22260085706eec7ece2bdd10454dc1ac4cac048dc885a026446d344368a441413a27066ea4959bba2095aa134309d2f251b91e13bc1f20d8360d0a87b928391fd4324775dc0b7bd846fa48125e360db24c29ff4e80f51b25017ef69432b0129)))))))
(br 104
(br 179
(br 117
(k 8 13 0x208138d0e892326f44c1c1b83819264899c91931b24ef41f72d10ddc13f696f41c1b0f8a34498934fd3f31ff24c7c4773cbd54290a79b630a64cbc330303989978cd83a1f2dd23457632f1923fe4990c17b8a0e6cbc5bb0a0ad0c66079e4a04955bd05e3a24a5cc60ae207b16aa154740b26263fe1564c9e224d3f44c834902fb3f3df07f69d7a5f922341fd468c63a252f550dc1bec8158e0d9c126ca1f1552f415f)
(k 7 11 0x13a3ee4a5549094623e201b252a9481898130abc25e063a10cbc09a18260867fe260f0a208864187e4c4cbd541547b9ba52f154097d1f47331291304d510fd6b829412f10a1fa18b9d0aae263a4a074bc384fcddd4e8f04af47f01f1293f31b93135f2b))
(br 189
(k 8 13 0x6e81525310499d256e8480c424a40cdd26a7744248420f062a2614485069798c7452ff830b50a06228034c8f6928633829492ff26e3af80184a492e990a41215a2c617c240903e3812698387d9a2411258cfd4bfc01d68824fb5b249798069a2ab218e5e155504582eae3b757cdd0388616af5544a3e22e151a65a080da7635f03f76052936aaa106d57cbfcfd4154fcc5fa154fcc6c077d14e3b7409c34940e31d544a3e2169da2156e9061abf7ea1671dba152ff2f300f90d6eaa80dc7156f34b)
(k 7 10 0x2b5e02f5533d10449f64fa48abe86e95a086c0bc57242f410fb3701242031c25f2250942064fb1504d2fc90ee9ea82563a106fc0a33621d797dd8224b9e0c6b29201eecebe0959f3c936390c7cbd552c70818368a12c9dc2450a8f9815f092b98026974c2ab29207dd9c610ab278e431f0150f91b639c2159f928482515312f29)))
(br 99
(br 179
(br 117
(k 6 7 0xc7071659d2e19c0eb23fe208ccb600eceb2be1980533670cc1c743e470958376715f78a7670508d41175943)
(k 8 13 0x255904c4a1fb430c66f118af92e21893a86265206c3a4a971aa1cf9426d25237105d62487ea740b020985e411ac4ca126904271e67fe0bd4272c3245ee2707c23a860bc92249cf946e4ebadde265210c8c4b0210f242e17cd0cdc74c4ac025250c1ff3bc56bf743130664a07f5842d11ad98816879ce8e16f30af24392def432904297983f4ac099d431aa094305fc6d53105810bc17f0a5c621a2b82f2f5179a182fe1319d1d91))
(br 177
(k 7 10 0x474241151868a09104342da09581449e850454708edc65f223a23db47747a79891a9176257741bf0dc1a3851f76209353a4a563b8a9dc0827431ec152703ef23c24a01f73b91c300fb9dd7c897825ef495b29)
(k 7 10 0xe10549d2f3c44d30a965020a8410f751247847424b2d6c1274c6723c252120c29e63b0ec260415f7b8e34c2a4ab612527a0fe9670e78888138474ac7f150fce11d40c88483a0e9582920938a9c2963e8614902c6411c23a1a05b25091c948dd0981d10e42de7f29c29d1d0433f0a784260644106a4aabe1f0da86250864a521dcf4b67)))
(k 8 12 0x19c2602974a706898d80f5e529102074c52e1a9f6274bc09cbe7494573bb6515241b1182381cb1ba530a67220141c13e60f1f2fe2f41c71a79e78986f3d921b3c0d06e9e63f3fb07672f06c0db397886034bc5ba7e66ec281f2dd2fcf2500a0f90743f1fb4307230665e21466411269415c9507ae9d6419c673f31f3169bf780e0f93e8ce661a126461ff25ebdf3f417a359c591d6ab7f89f61385055f4b))))))))
(br 157
(br 151
(br 129
(k 7 11 0x126e288c4b50914462093f1e70c7bcf62a5d85f049bb09a81bf38480a67c7b1fb15e73beecc54c0bca4920a08cdeac1043ece44d97a8927a3606ce412a4af949a9de1fb1280529092b10441051b86e0e5053ce34391fb4b01)
(br 114
(br 176
(k 7 11 0x994509a8b52326bc63558d1d6b20681c74ec0eb48692c9481aea8a0e839781d648f754452501bad07164f475310d11429310185192b5af1d9122b348d2761e87aa21d9c8369352534a005143e0fba967b44bc68730606eec3a5e005ec069e8b82494d28739a9eb52188635218bfa83776258082fb31038ebf82500c980262114050da43b41e4c0743615d)
(br 162
(k 5 8 0x2943136451f05997cec8848d80f7310dc0d3d0d83a88c92d03aaa46290931fb9b1b01)
(br 92
(k 7 13 0x567c3a8fbbc2b3a82b4ffc5258680e3a046866206cbc41b4d754f5057222183a46620ebabf81f0d612f30535a7f2bc8c21a0e14657b01e5f3429c7c06f2974aca53408aea3ea36056ea1f1b135ff44e8fa7a94c8d484b1fb04d9f294503a84398535b9200e3eae2470b1209d251b9104d1d6284d2329013102c868d928521b011f0590d1b0769)
(k 7 12 0xf7da0d8251fa71e8ca033a1587b6a75006d76b4372407bbabda281eca4fa963da2baaa826a2ba843830974d891456ca4c48e140f73e5745750c55327c3724c403edda1cd349724a4972d049294d07b8d8f8511b07150b21a349241d8e8011d29d53117))))
(br 124
(k 8 12 0xbec3f7b202054d47c1589015a14137021cb06c4ce469038a64201f26340ddd8367aca5e1a086013905002d2006740a7206c04010513a1144168ff6bca3522dfbc02d206eec17c906c3cc016585443178f10d45dc900c289a0802068124b96008b4a25094226530a29834562406e96445301a5ee20b280b48136e34b425312155b407b8f82b920fb8e64fd2f73280948090f7038d899795873453245400899c86587e8b73b137303a02725213e571d28426720e0341cf445074c72445015183)
(br 119
(k 8 11 0x4c1a520be6e1d0101fb012908d923aba62348dc01291f0741c06c04e4595f02e10ce4beba52620d85c499b9657c2c8d85c595f692e8f8591f0363fd6150db6a209b46ce41d2449126151f038983e97055241fe52e83e0f8d83eaa0c57c044ca4ac0bf263a0e0e4340d0a2823a5a02a3f6f60d0ee4988499c97a80f95f3d05c42b7993fc490f907f13bf17decaf988082a6f3498364c526bede6021557d2e0b4e4c401c6dbcc7bc9150fb1f4b)
(k 7 10 0x8abe36932211892124c5fc262cb4afa5806ace985f07c86a585307dd44914c1a5e5256148ea1f554b2d02323c559917afb49252c3109d29134505f5520c865227961154c630a179812a6572f2b0189)))))
(br 131
(br 114
(k 7 11 0x12aae0b8f9b96eb3448765497ea958c10bcaf1c1925fce56ea05724c417ee48a71646c8d925e2c8a8fc985098accb26e0ac243f3a0482e8a8d8f8c4356c2195817ab49ca58176902ed22b570565f263e0567fb0d390acbc6906fd9690d04d69a13717310102aa231d7d5406846da3e1b4150db548848d82b0d456e23fe36c882b2f230107)
(br 111
(br 149
(k 7 12 0x1f40208f9dd40253403d68601e6eafaae017540209043c975008135f093f9705c862f828052f30d5052f3b711e9a5b073aa17cbd46b3f321059717409bfd884155f241302df5d9b56ecbc36a69c8b62fce2d8415b17090a29a5f324e42edb4e441bfaf8999236d348c9d5f016ecbc43170131)
(k 8 12 0x142f4d17c8310ade6aa26156f4bc1f07fae4c0743013210a4bc8c1fd5f310102d97bcb8fa14d53545a1f11f328831c903e2620226be12e77aa8339027120f8284c724856c092a83a08a9a8eac724c936d5e8f815350a707155f90905c17a103f65f225a027660d75015a575c700715094bef45a0541db47d543939d4a7ea6f305424e102e3e62f169b55c7c89168130d5131c90e4394985d2f31215260bb9cba633f33605f429b1f4b90c1315c5cc4bdc738fa4c861b4e4c594430701c5))
(k 7 11 0x1486a2407d1014a895072693501310beaa098d8c915498c915e1c5034b5899a808f81fd898a8e40be9fa26391f550c7510f92f50263a88d8a2738a688726a020f060c5041a17d38d1070501402b48460aa5e7f7a0e031210565aa3f1882144d557c1c9324c6c5a3e304c5c39200717a899cc182e5f4101354b)))
(br 127
(br 114
(k 7 13 0x3312adf26e0bc7c1f1b92cbf44ba91823e376109752769826ec27e06cb4621b8483625e386e8abefe921f57c5306988638698f3803794a4c462869581a66121182fc5097241f434946ca47d6c0bd7d366615da427f90cacffa6ae8859d49de5e921c57d2baa1357cb61ad3ca52c505f69d52a43f617db755252c3491affe3e20ae76c20a5448d3969a13701)
(br 102
(k 7 11 0x15c608a5a6449615d341f5f0a644370365ee0da697c4cacec2c8c55c15f9d65a473cf8a8be60bf85fa52370620238b282971354ed341480af8995ca8016918201692fa280129310521b6906c1b296501b5c56556d4521a42c6d7c7c086ca06d97647ec046f31f4b35)
(k 8 13 0x4880d9ecec8214a6c8ac882a1002b205052b683238a347548201b1f5b1aad202826a00b426e0363eb60141c54b16e0244d6c02825ba3c5714a04075404fbda21482413e75b0369a250480a08a91d898ae04673ca53899480eaca800f7db18868480b0de70a6523e5e034240de706c1ee3e82b64e84eb8d0ca96c410f10290b2514c242d4fd65062ed0c614665e108cc259da19b01c52b)))
(br 171
(br 119
(br 102
(k 7 12 0xb249db8360e3486f2e04b4f39712d5269591b9318893bd164bec3702fd7fd6d931beb5f0a469305942947b96b82be60839c20341c4e6c03d980fda34acb885f7d924c956a1484f58d858dab5126be9602736160bf5b45964cdc98d9c8b204cffeda595f026b22b0715)
(k 8 12 0x318386964970096ca40a8d2e2d66e084dc109bae839136911ae21a28a5d21139f0362601b5f691305fe9449086b58080ae4b698b320540d23e344216360dab36ac54fd13037425a95a3626058be1b59e5020b5898d8789c83c18829f0685b1ac842d908aa08416b831312e5b399c23e23e63799745f17dac04155b0508584c4f089948159f2865c0725dc40715004e1290b1c89e2958720e7557c04e24c652c5054be82b66af081eb2455b406e38ab3d0a80d3d0b0fb5f0463fe0b01074b))
(br 111
(br 124
(k 7 13 0x1c82c16c4cbc257080b1b5baf7650bc6e970e43f42f9102a17ad948a6016d0029e64ea245e3ea091b13026163917b28a1130b6525e5e22f56c5e866025e4a390b42cbde6c64805928abb5ae4c0d89f080ba265eaa52b61ee1b58e2aed07)
(k 8 12 0x9409131b1045e491aa461b133715ea604f84ed932517c04a413ed63e62997c992422898961a09a1f6262586e3809826433a0d29250b40fdc2264a708fb94a9858130535f3135f71fb066ea4a08c4f5406247685e9eb52d10ed37e9f9a29fe5e0ae025e48a4b88971f32487191a44ffb520593a03a25eba521225e7e68b889744b44bf8c1182b225e124545effa00a7d803a2baea0a872497137ab))
(br 115
(k 8 12 0x1480dc9afc192c1b9785f990f6de25e4266004a4373302fcf89b918be5201c7d46e0c1b86a5837010befa1bc70d5213f007418d6ae3a585f41004a53ec63c984fdc70706c075f0183590b053570b0252157038082475c8412136442fe38f6b5f564cc070118fe858380a5c48090d1b92c8d20fa4e44faca9c5b00e3eb5ac64d30413aba36028af6165ecae9d912f0f4021e8459301570292f015306c6e4b0b71ab)
(br 107
(k 8 13 0x43224b0cc0101c8c00afe580cdb2423f68d012f4b0967a2b1201b455d133185202575242e8d884ce4414998a80d96c043ec0081e271d2c2c5b0da5f9074ff005746497f08896b112970c28aba360e1925e36b602a1fac66497f09991232e3402c722636420e06c1642cb0c6422bc3078a0081b2286ec2020dad891027951a360e162457430d49a48d89011931a62846c91be50708c32e494823c70a72491091b5b2f03d5f0715ab)
(k 6 11 0x46826b2630b0e71449150040380c49920aa0e2a581edfec04e42a3a813edbf6945b0f3c90a69f62d8798bbca474e30c56845b9d71ab)))))
(br 175
(br 115
(k 7 11 0x38595a8edc083510bc728cd41e64559e87b2a0558d13473e030908583c18ac89a30290b890068c9f615913c207830f3130a32f1751ce542b051462606c2b29a32f010293d330531256b618ea21663ac9f5020b3060a0d60e7fc6c1d040b73e4241a30e5024cce84cb1f09099801294fb01305a32b91)
(br 107
(br 118
(k 6 10 0x5d2f5b9d17b820f67ca969291774c17b4a7e7524290081d3ec029098d56810829f63eceac839072da745b21c533182ba27dd58526a01c6c1ee17804a40139c52b)
(br 100
(k 5 7 0xc5330d41304ca714ad6c2b0102b0b518a8d4cb198ac6ff83c507)
(br 82
(k 7 11 0x434601e0c21a3350bc0729c1e28052bf34b7614f3858a30101ee5250845834f3317bc3fb50d28d85bfa80d8a4ec20cbcdf6242c1da4a268c3cc6a9d9c312006a5c25e20a6258bde0a52546350a6258b4a22906c55153c92b)
(k 8 12 0xa32aca427616ac6d7469f3aca0420c1eac03d59e8b6107a71a0e1624d183d03e5a0d578a0c2c7070b174b34663903762ca05fd4f43f6d455e6a950a05694dc1cd5a68073555b1704530e15d0f32ba70178e7a0c6bb46156ba9a518ed06c6df62071cf459c128c6a03d584d5d2ba70fd2ac7d40b147f627d87d1bab5d071d417ae8fab35601cfec8a4bf785f4b8a6602a2f5d2cd58c78b46134a4a3136ad7502c52badc9))))
(br 111
(k 8 11 0xeaab6281305249ae482aab0b6eb46229a8d8430500b6e49083425bc1899a858b607eda8aea0fd146e543502b8a189ae48c5511f46c1f92948585bc59510c130bd6dc2f54d497083ea885ad8fdf794624ca82ac5518932affe02c2b2a0a2994695150176e27f94c571c05ba82b2a0bae28c16ea1691416a6098529229adca9f884a009d7f09485a9805ae948535bc595efe728cbe0d85b9ca328c94be06cfc1be70a9412f1fd12a4a5ea16521a46c038dcb8211b753901)
(k 6 10 0x4182a6908636694502a526292bb760633ea3d7124813134c1d46bac21c85d0b07049bb29a301))))
(br 179
(br 111
(br 98
(k 7 10 0x4b884ec5e10626154e43edc512961462438a48461cb68993673915b423552f95754083fa052f8395f350d12f5fab04672490823fa286a4be4d232f055713597f8233fa703ee54aab88ee744e54518929)
(br 197
(k 6 9 0x6c2c0dbaa294651ad81b120a32f1fd3f037de19ca97a8582f5231146d7ca43f49914261fa4c73452901329950de289b1b7539)
(k 8 12 0x4884d6bc8cb84ed0c2957a20a6242694d59180a68d34c507053167644bc0501eec4ebfa97b8dc148580f7637ef0a3059103c60c2b9d93b062a9065fb269194c4eb806c3f230b2989d113224498534816478a3267201a5e4985348ff82d8533f217362986f290b2f70f31301a5a1983ec8652218354abff816e74987da7e97b81b18a28e46f1bce652169a820e4b4360d94c8803c75d4a17afd97b85e9a4602f7f52f726cbc881797b9365c0b17886a5ef060a7bcef858913e31fb)))
(br 119
(br 117
(k 6 10 0x24b8892263febe0bb7682720071f1135f003c18ffafa79c684203c28039ca182fb27a83afd78807430314fd132488272beba02671495f3fd50071b391fb)
(k 8 13 0xc540b090c295f8302fec87dbd8a50292105aa1fb078b1c3963f2a480dd750c16c7e510a16592183070530a9718c6b0d13a71428beda0dbf83122dd9cd48be1c878b95ac4e0c229480e2501bbb2939e901c1b39095aabfd617cc40e549040e5f45714969083b28d082e39f10e47ec17d14fe347c41b524e4194ece66c249caf81cf2af8838d80b06b190a8249810e42a5ed257c3f6072497b5f2529a3))
(k 7 12 0x416317e0c3703ff3a5f5606e1bb1e0d5617ce17d06c614c36ad15a40f92c806f45138d831b0b070079901cbcfc224be741bcc82f7232f590ca361a8a663483f0701be769016820e9e71a164175453108415b44d38166e3f6961785f29890817b0d0cb7b0d2f70341f94c490a285741196831a01357298915c57d9419f1050e41e60afd6522f0bf8c3f64615f64578d4137a3)))
(br 115
(k 7 13 0x1d4ac7a3b64c0f560c7698d83c19a812acaf8b51bfd34fdd4508d902c20f46298b22b19e3875ace395e20e3d71d4c41e38830fb15063810fea476b6ea71eae2ac3e685530d8df8e6381b4f306dbfdd4fc0de0c7a68d22b0344181a3050532b1348f083088f5c75951b50575f1610bfc8355c720ce2635181013835fbda8b3c605ff078f0201a13b583ed1b070b)
(k 7 11 0x933e0a1b571099bd182194da4b705830260a5617c6c6929490be1b885a60f066986d0292c2ba34a8c563551ea560a14f085208161d90be90ba8f5308585d8f530aff586275afd982294fd0c6dc2cdab65aa31d31da52165fedab1ea615f71497b04c366dda617d211252a12be10dd8a628b7a13485f48570a25e3d430b642da706a321070d))))))))
(br 152
(br 163
(br 124
(br 108
(br 94
(k 7 10 0x1980c2e81bb9ac310ba5f94503114d55c08516dc672e84247b39d81828188a8aa8aee154ec07fc075c55351f51b23c350fe5e6135f9021058f5bb1f51853dc8c5d02805bb150b57fd2117f6a268a2d4d40a16235107)
(k 8 12 0x2740a35c1484039580e0a2a15c82059f066dc235480e4201c7fcea02f3b0eb8180a00e72c20ac1c8414734e66f5c398d0e426840317a1f5002560751d79b00cd6036b415b78acc6c4bd6a883803078d006021740c1f5eec0ad4f11b28838a8360376a0eee721caa20ed70fc4640c244c01efed44783a7b803ed80f1e9ef9a00b079b5ad480109bf00307bb8f1301c17d83e6803cd8123eb5200f5e3c4c6c5d809a600a7bd68120495401dd80a7be6801ebdd81a03091377063da13e829707d323cb))
(br 111
(k 7 12 0xe361619a06179e59d8230f10622bdf97dabf2ea4b41300e078e120581797a6821dc1c4be382809f19f8e4060a3b63f337ae06cda763b83f237b61208602aa568421e2765a5e21836770704c1401d442c0700c4c03610100b13515ecdeb809dfbb80e3606c4c0424155dc5fb521f404ee7fd17e908416b8bc040ac25a016273a098285997fc3f6dc2cc3f5875c3b1303e1a1)
(br 105
(k 7 12 0x360e190901d8d8683e9e5a08770120a048683d68457b25932185dc2ab38de58991d6526694340519e12f00ace1ef8456849d114544f8a8e81d0102afa00d9d178433914308184b78838681742f2f4c11e2bc67606508064fb09798960d8fe89601bfe80b38990d21070563)
(k 8 13 0x2a08e11b029788f0701d94051a62f905079906c6a2eeb814ed8c340ee3c14450481782ae847b1a7f80a5e764531770ef326684cec313ac7a09989d8268b424c85fd829fe78c5f25bf49db1f083ad08eac64219d86c6ae01ac2c3179b1e9838a809986e3c27632c2505223201c0c03978c865e1015e102be81d8c341697985ace0052f3636fbdb34cfd4a13280a1e203c57417d80b296805cbd3a9414b))))
(br 119
(br 108
(k 7 9 0x3807211d00c141dc2807858d0120e8342018ac1bd3490c4aabf39c1d312b01b037706c05140b18863360d84a48574502e34519b0422a120e26188ae2618908c30efa40d245bab80b3bdb86c0d142a8d8aaee18f3616a21476cda55230763)
(k 8 13 0x1dd781754992a81fde8ccc6804f86840a2a76c60085086e383a08183183a0a58039d8760baa0b6fce603e3831010385a0958189f8818627202694fea2a031bb0a82dc76c1ceff3e25a3b9843602abbe52bb474b18182a0b6135c0bd36f901897dab53dcfeda0e5b69455e1a900412157a58c01b6f0899d817a98d483f85df9798c70305e607ca2b09002dff5be7f476e2c601ce43d02c1c0f424627e20b7f03d34149))
(br 169
(br 184
(k 7 10 0x497f41af4f30490365b18065bef2c03a973039a9497f41bf0d92440d2412c14cc7f0363df0027f638d0326624a58ac010c692fe065eaa0920a6627d8c84d331140c54155ff5469d68defe4d0deafe55e1490fe7fe3fd78ad7fbf412b3b)
(k 7 13 0x1c4501c0c76bf203345d107e8a0703a71541402be80155074f763002aae60ac1c31ef9aa7625a082e9918fa0154f3030563838e70539cacc72dc960a259583a180be88ca960c95be8d7056ca3412c15bd36e11907012d4de4882bd9495511eed15b45560d146c00f360c36cffdbdc402b13079b831b073458306de383c1cd834404fcbf6de383806d1456f6351))
(br 109
(br 189
(k 6 10 0x18909d81875638303d524124bc0e446ebe9ba923a83a58039c828124192e3f6ba07002b6c6c18ba05633b034fb20c1c262753b2481f2467090315)
(k 8 13 0x246f400c541c1c9583d506fa121f9dc1182a03d57c4fe5eaaea0e4ac1ea12fa11eda12a79d480e526a5b41541bf03b4bf58c0c54232b4e4ac3fb1a7d9d9896836219c20e07a9ba9612f84e11b0700e2b0b52cfcd3aee5eaa3b80f505b3656fa312f10c62064a01d8c5a4615856fa1585afbaa2e368839b8d0038d831b51a82e60d84849a90becec39a0df83bd52482b912f552d3901))
(br 179
(k 7 11 0xcc0f521407495f40e452f33d137446419ba4a0e807d183558506c3a14a0e0a5e61ba4a6eaabe82add8283b38dd03c555f744bd2c274c466dfe2b8cd847f717a8459d2f430492ec1dbf6c25551b114028ff83e88b21b05d0c3363886ce0a9612a5ca61aadfe0a038ea0ac262029cc9d2f432b03)
(k 7 10 0x63658fd4733f9dc37dfd2405584c5ddbed0447b68e12f2091e124f4bb317f6d4f31229239d2418829f862ee837f525500a7a310708163dcf462c666094243b849e9143b9fd8c82622a14c24ea07f6ff712695f529241312b3b))))))
(br 165
(br 131
(br 179
(k 7 12 0x209799e8813cdbf54a5e3fa9603fe2f5309f98d9b437230dc12723220c7fcb21c989a8390d1040ffd0eb834087ae3fe0d0dcc4e40988577b27e5e562ec23cb450122608f5e84e60f14259f98322c8684653b6a587c8464b430fc0561fa7e67fd1fd22b788c33bb1ff08c231143e42343bb3103)
(k 7 13 0x8302bd67e61cd390602a270612553513e70988a8343235c122a00d8c34cc0fe8b51f54f3027429eac7090ad09151c8339dd0a2b683731232ec46c715a2a3909142825089a2a8c18da330c6ee4991c1aa804d14bfe0c318bb451c89c1a798055158e3fa0601a078e2847f4631b97fa2c1b38a1332dc2f2e922631fd0d030c76e0d05432eb1383091bc5))
(br 175
(k 8 11 0x9f63202adea21874c6c2c31b3a440d9ca08c76d0c25363772a4633b1b0306cc606d3cc15212989c1e281b0a6077639011063606e0c6327d87e06dea217a20a15300bb8020a82a9e65e2191bc516e2283f17e8fcc0d8ac21a361656058e4130082c699c855dcda02f94136390b4c6e0c05c18309f98d9c80abbe486c778d85d09583631c6cbfc1bd8d44c9772dc0feed914bfc6f7c058d94c208fee38820ed244cae84c73d0335)
(br 179
(br 119
(k 6 9 0x230fd87245771bc51c283f6a919bc2d7c41411858ae3fe3108c6498bbf483177df610565907336ae3fe0e66e8c1068cd72f51ae5eb3e3b200d8c824dc1c68492f5190b1b)
(k 8 11 0xdea2231f508d54be21e23b88cde04bbb6f1a306d9b6701696fab2dfe15e8d7c414003534521028ff85715e8c14fc0288b3f627da0f5cd2c61ac2258190b35c97460a0a16f163a30d154831fd325b48ab2367789725e146391ebdd828bb1b1bc0d5f12ec6e8c2ec175c1b8a2ec6c3706eee8c5d8346f153cf64028468607aa106ec2317814830dc518ebf237708877606ee0d86b8788c497de6ee1192b))
(k 7 13 0x4182a1845fd62ed858f6fda062d42ac99186f1d643188f5bb1561298bb2375a30c39217c415a4ed71c31bf882b3f1d56123068af897ec7fc830bfd56d4309db7afc8910324f0a4c6c2c62b898a35f143693831317e02f945706bf293415135))))
(br 161
(br 175
(k 6 9 0x1a168ad22ecb46a3b8079c1a2c25aee8a060a8614500c65c38a05415a13502eee06192d0fa2e022286f455102a616f18494afe7290b2b)
(k 8 13 0x1841aba4dc217a2149a2160ed26e124de9c2490b01f203bddfaf20c830f7018a9aa284dec9586a1a958fd9dc5192f4445116f4161142e3f2f708346c565d92b08ba262b54320c9f88398fdb55140c91989095b7f878802e7e28a061bd1e88059363fa62a7e97ec863de0c57ec199b10863de137cfb2018c5dc37a40b269ce060590850e297b849a362b2ec8788463e98a8b7a1f45c73968ff858c4fc4ad8423c9a17a8191817a818b916f4230b2b4301))
(k 6 9 0x256919049399335002a5b1808463d046965f102808c86e098dd241c82b9c0ddbfc3c43905014ba375dd))))
(br 162
(br 149
(br 163
(k 8 12 0x22866b2198fe06049af7f4300fb7f492ec1515741b525144c6c2b0e7064182a28e88a7d0068a05a7e5607da2ae84dbb914ac4c6c07d1b1290bb95e28584320d140c34492975d1b62832909f9152e3a662184c17edcd0c758a0584c198ff8e836cdeb81997b0884b714fc39898bc49a2157c51e6428147cc6617ec6c2e6df4ac04418289f7d0023627c740ceb82b69f9981b0d3bb6ff0cb69f818016d738d3511f452cbddb5c05d36d3f2b75)
(br 179
(br 127
(k 6 10 0x18ae5229aa62c283b1a13514dda6ac0ed643b2211636ac0c1da490436cdbe892df354ec2943ecc4fa826e355b4d53b1d275bea109aac388993ac2921bea949422093f594a19bc52b)
(br 111
(br 97
(k 7 10 0x1dc771fb0941d3add87527dc98524abf6399aad9930fb0a4c55fc89906c57f0a53ef24c4c900c0a5fa6dd81dcf2d314518ff908753b4fbd701e6266e7e1bccb52624c499d82a7d926c96b5fb07641bf126be23987994a683a295f1bf47e20a5bce8c7b430345)
(br 82
(k 7 12 0x7155df1da4877aac51ac3167f9a493251acbc66c5da283e326bf060bb3e226d69db7662065949a216ecf64deb988e71993eb0fd2612b5df449f6a14c55c9d1285e2ef477e60d8625226863265e66a825935726e68525f0180fb310c4c50b3f9bd70c4defdc3107fc8a47988626ebf20c42e6c6c9dd04019895e0dcc5f05262255fb932f7)
(k 8 12 0x20882fe12865311f8a5268c9057441df29053aeea06482626ec2059f418bae5e6fed18f50d707db4f383a68f5b5df47fc198e8826bd7c843e73e9f9866f589b5b563e252284d68219c52514f9a0afb322628ceb8ba26c675c4f996c7cb08520ee68dc0b28c663ffae423ae8c370bd13f18a820b714730eb14bcdfc399486436b9b587b628ffeb83dd2b5b5c6be28cc7c97620bfa8db29c92f36108c39a7ab68323a509b99239a7a873c9612921091d71d123378a3769312f)))
(k 5 6 0xca440ccfc849d45ab00c1ba0d18061b9980a37a32fd1)))
(k 8 13 0x2f9560cf1ee36062b0b314c427cfdd412f760a373f2b033560d5760cab33134179289b9ae606584b44d0c9b959882b7508d0c97d9f86dab04e0e3cc79c741daec5a921779c5462bb8da1b46c4c47b69b8a524ac14a4d590636af9264997aa3f3c93124bd51e36af90616ba6a85d989db6892821ec5703b78337077a14198e2926526a6286f06244330ecdeadb4ab290cc0dbaf4b762d2b0de0c14fc2f8160e3c830da568331771d45)))
(br 151
(br 124
(br 114
(k 7 11 0x65e0d2d311d0a454399688c069688cfc4022fe625a1a4c48c7404bf13dd3d42faf0065e5a294302fbced295203df91d08bd44551489d9f1f42a1a764fd099a00e9d01bfe68e63986b5c7e81dbfe6c888d768c8ba1a03ad2f1b)
(br 90
(k 7 13 0xb50dec1692bac1f30cc4ec1284d19a60e062a0071b35214550415374b0fe863f82a098d4215bcc4c55041796ce978928431307d849fe0a504bc5b4189a8523743b30063484ac33a052f018ce978afd80c4c04ac00828f685150eb236d03ef9a07c91a8cf831c90fe62070f9b702a2f36681f54f1852f10866a14aa93a03d601f32609352f51383)
(br 118
(k 6 9 0x2dd5adf052b0240d8482818179d280a265600dbcc21804aeef5c014ec981b2e8183b1b2b092f001612b0052c004ad844214d4dd801b1f2c2691b2b0941)
(k 8 12 0x5b5a03f6b40c34010184a01a31906419bf11799a4ac1a6421a060063e401692b094029682148aa14cfa18290d0101401577680252a3060540c0886a58315d0050c00bfa84a4c0375843292f1cd03f23b1b0863eaa17b80c075c43852b0291b00958354b15856120340a9632cbc4aeef3406ae90c01949ac2a085214a18624330806850065e621c2b9a4c8c52020e77f6641015ad00674bd456aa8f7acec310c5cceb851f56d0867a03ea060e1f201518313))))
(br 114
(br 180
(k 7 11 0x9d1b2533807996928251bafb3f74a6702f9d10ae876446c240e9290cc421dd809b53d24ca343551146d7c51929f4190249793917fd04d97a3034371fd1365df484910185d1f8aca6b4817b488b52068624dff44249b494636be12df43997a87f4c4741695df42b07fd264c86a36101)
(k 8 13 0x6c1173c6dcc2dd500e80bf9686c0e9686ecc011697d4a06c05cc3c5540eaa8233e9b8463afe62f8f8893072f89361348099c2f92e02ba00ece223387b92f26b2339bcd9ba068846ea2ac8466e3e528b322135e367648891067113bcd1b5937428e68aa585a038d8e8a22457d2c2f93d4b47410cbdc063e0908c1c6ebc0064e44430479a911b59122be2f80a583233cfe4f7ad39c6a447554bc1b8e8bf1a0e87b0137cd83))
(br 129
(k 8 14 0xc4011906e0053eb7a18f9612dc6e9f60045200aec12379a08606012985374dc4cac375b84c54128180f13501e25ab22f86ce237c3c4b414052d040080161df1b83b430028366dd132b164862a0123280898d801df1d8093f18a09b862095fd41ba084d9404a4d41a818410826adea361a968ee7d0ee0a52e202969204964025240424e5c04186755e8212ba0064c12263618926029621824251fb09487760d8ba12c24e93a17a741b49d7bb0364b2609012991)
(br 119
(br 108
(k 7 9 0x4b003b5aa9b855492925a08fe0ed0821948799fd25c4295d862e63da3c5eb262f92c85293d0740e97f8a5c42f94b5831429485f31373b010561b926ba0ebe24d2c43371f0568693015513)
(k 7 12 0x130c4a4ac013711f32b290dc132b3bd504c1a1944cdc42898265256188ff26004bd4530a0064c626e2f8ca17ad48788625d159a684b52d040fb69be1339d2682b537002e21c6a5b4078d49a49337414b17c17fc98081f07a0224cbcc7d3cc498fe7d4b6922d32c8dc071b899d859d30fe0e6e82360d325693d09726020fcad0c5f218042d8ff0865aca91312949))
(k 8 14 0x20843292b08a3710ca504541d02a1d31254b05f293101fd3129430972908653af760d84c881eac87c82f0b5bc4143a629602418971a27d848294900e0c2aa5c682b7d091f48625989b8081d899b8561e87d296fd3b17c88029d1e85612008017d219f982b4e6e923612c09402466e84bbedff80d6a352f2c00a5802529f6820ee34823e8a48c004fcd1e3d4ba5d5086009f9a9cdc1d959646e360073cc2524b492d19)))))
(br 165
(br 179
(br 103
(k 7 12 0x338fef3aa9931e510557f3cd062c23f3326edfc1897a862c226ee5584149055b39dcd937be33f74a2083b9bab0159dd2cda4bf85daaa088a0fccfcbd60c4c6c1d0197fd13c90fa3625a7cd0ca3d1034759db4308692cbf07c4bd4c9750363f6db5f608a6147c1a7a8138310d06fc0e97f83abf6218fb6afc956c5bb23)
(br 175
(k 6 10 0x143a61c57704c30aef6c0d45fe263eb069ea04e0c832ff0913b0d4ba798bb0d508bb0d0fccacbf6f141105f63fa3ac7aeb9064197f87d3feb0956911fd089d8687d1fd979b1b)
(br 211
(k 7 11 0x13112b1b00a823b95d1906418986ff289186dd43aaaa59223a062a8551b75258830d08cbc76ac0685e7d1d770740281f88b7fec9dcac18868eeb9184b0500a4bb7ca799dcac19978e82f294ee4426852ad23ae8d0d1bc5)
(k 7 11 0xd34462e48697b8c9d10ed382aa5cf9861231ce973e65608d2cd401b3ea3a8a18aee1a0371474ac23c4e0c6d4b0e8612364e29aafcc286a0489d8dc7bbe4815bea3ddc155bccbf656351bcc5ea0587fd843b858887d8d829446851e560fa03a75082b3b6eb862b3b680d8886862b3b69fd381669d2ca70dd1c901b8a027aa323152e0c4483d1058d9b))))
(br 163
(k 8 12 0x1f6aa16c5017a610c1f2d3c5752315626e35a78a7aa21431b36556481a62cda15a67ada1142c7f1d67cab458d14430a880769eac3ed9f5c5587db26366c2195813ed5a8186755ab03b6615f68826f9245577fe1a419561b1a05e57da028bc375f16ec1659a27a91c1897438a258350fb0d0bd30f40adb834fcc0fac19aaacb705e3a75598331d591f50134f3830fb07d4a54129cdb330197827060765fe3ea9bab0dc5091b)
(br 171
(k 8 15 0x1b90c0ac98308748e84ddb412e564b12c7c50e4cd407d9b4d457918578c8f8b6b15d7240595f9fab7504dd5afc6824346a7a1b88c2c7695861131b8681ab2117b486060ddd4860123a1d47d41f52ffa71ea3c4e0c539ba48db22320a9da5606f433e024acbc7411978470641898ead70ac2644371467629422695342ce03b6d2b93036eeb5fcc2f074ee4457bab5c8307c4ecdc0c342da6f264756648436b57d918c541da87b3612046aa590fbbb40bfd55ff5b50c55b685ba78b6d989149ed6193351b)
(br 175
(k 8 12 0x4983e433aec34755aaeeac6b9205f61aea7abe004e841f61ee4207bac8e85e4189aac37140261b8a1ee16a203a7e0038f5671db75901d4f3c502f1dc50262a7504c760c840fcbc1f9c1db8eac8fa8648ada6066a20f145e3a1f620c92fe26e0c4c7dc135a830ecb6c3ee296d4fcd053d409c1b6c244ed3cc1d97827065fe3eb8a41813832ff2441ee07491c51fd671e9dcd8c5132d4f4a545af0d1b)
(k 6 9 0x198826da3750da36034af140b02c235d1b62e9a4c30abb4cdcd4177061bd5a895714508ac09d0c1e297623434deac6c036146ebf219dd86dab19c1f5bbc51b451d)))))
(br 163
(br 124
(br 186
(k 7 10 0xbb1f500c2d2b4f729c3315a7be688c15d8442565480a760682009a65a802aa9ef5a2fc019b005553df344706258db092b02f03094100776018481ba70ecdc1898652d0481f92b2f0640117b81aca6606cb401092ef5c0cee442ea59a634d675c6a2296e5ea0b060bc2fd720d5fac01005fc412f3098017d21ef2ba1)
(k 8 12 0xea5697a84ccb765c181632544daea560574a15942061236fe04d44511466e34158fc2ac0cf5fc6c2425178561fc0cee44276dc07660d87a1f2b73bab2d19015cd8e928f4219540c1f24609b24188e813838d9b0068d05086260563a62c3af76da05665bb04afd812060becf436c96fe660495becd8d836057b655ad2f0ac054b09b2a8fc95978ca0b9994ebb033b910fa0be24a7d2f7f309585697421783676074cc3e433184acbdc4303ab2d01))
(br 109
(br 184
(k 7 11 0x7a80a4333076bfa487d919b3b005b48210d241ea0edf4cd646c12694d591a9468861f69c04bc23edf5fcc2180a7a87e6360dc68013f31e979a0a580bcacee444b0ecaf540fa373676688cdb42b2fab1d)
(k 8 12 0xee16075dc0627e3ade6da02076934a0ba7706260099e446c2f04e8042cac3135831307d6d0568f1b431f18836ea037522f1da487d2b8312c17ed3d5f46d0404bcdcc2adb40436b506dfc0f303d44f2436ea8fe0067e429f13831b41beb0dadeaa55d06ceeae6c12ddc3a80555b436823686cd63b8307d011b0c57e3b1d4861d13d46df5b6adce345108310f6d053d401d480f53f30776fd3f3a71f674ab3d3b07a68be89c1cd827d7c4037f493daf1b09))
(br 114
(k 7 11 0x8b06066623ada066311d06dd5b51e9a0d8375206d613fae8feb236760d81b915f106dfcbd242f3747cc1e8612b7d9b3b0097d136fade2248788dac8236ff3087a2a81eb36fa36ea3747ecdd7d24a582b9795822c6b59344d4680dc6cd934ec5c15cda349a5e664b1d01)
(br 119
(k 6 11 0x2c8303f4a0034b529ea419a682fe921582b014104503018302c8613676830bd70f425244c6c0f90c63063a1059415c4e0c8256005b7d898d8161882eedc75c0c6a4252f3412d494b)
(k 8 13 0xceb221a58560c5bfc14c20c4141582a1a5856244bed3e2664b82b20efdd5c4c96117449616c8ac8ff8bb45488ac1fb4b431b0120c42a087f0656450418be53cdfe3dc2aa087f06560029eb068aba0fc0f5491b750412b051c45e41494b0ac02245249b1221affa426102549af0ee9336fe004ad5e0ae0e6c4c6c1ebf8fc7d0111ba9d8960ccec5f2208ba2060545c1a66219dc7d014b4114e457712c044b058312c41898a71525cdeb82a4b85698174b2d49590b)))))
(br 143
(br 169
(k 6 9 0x1deeedca415814a40416aaebc014923eae2ab29510d193292ad4493228552f012375006c8926bcec1355922358bb2bdfd1334a4948252b0df441492a4822d7bf8fedc3f0d411b)
(k 7 10 0x2d5f7d011046c12f2676360c2aa12c65b5f406ac1552c49208dc99a82768c04a400948212ae74a46e4c0367736036b2335e0c833ca009094d5be84836024ec9d490dd044b3457c44b0513a9236023217dfc25c9e895224ecc9a521fa4cec6c3ea597c43603560026e9206ee21ba080a592722144a96d3f0dc7ec1b2487e321a01aba375))
(k 0 0 0x0))))))
(br 127
(br 149
(br 111
(br 124
(k 7 11 0x185ce620a65f3a17a7f629d097b581631577703c5ce169881331290a19dd73f05a7e29073291cddc2c099498a7eb282935818ecceab978a95101f97bceeb97d0cd808b31f9666237022a73a5e026ee120c4b57ec1b8582d3f315714a0ad837571481d96ab86ccdeb852122653e5978b3094b81e26e2fab19)
(br 103
(k 7 10 0x2ae03032dea2b97887e49d3b131ac9b4215c7e46b3b004bc71a84bcfd5e16a8ea80db82bee9ae6085314dc15102ccc53705447ceac0b0a4c430949de7e018c2526212052ba4d610a49a5f7b06baf710aee2bf1611673ea3f113034505094b28529a03610d6823b130149)
(br 131
(k 7 10 0x216f40222fa0da252fd0efaa019f997a849165c0fc25dc07b9d67e1232024fce602860521203178c8ae9d01c8850979685ef180c6427540302f7572f3730aec221146a4036fd0a4bccb4019addc149d80d6c2919094131)
(k 7 12 0x7d1273c610b1104b9fe8f70903dc0ed5f546a9da4a166ca1bb3981f92f1d800f5d577c769200c6781b9e6803018539c25046c4c00ce97416adef85b2fa1001550db98163b091305e062d86576ac1bc4c045a0c44d5e4ea884ea805a8752029ea2fd0248604b8b0816b0b8ef803e72ac5e69ea14c190b09615d082366a9d80259c29aab30971134929))))
(br 99
(k 7 10 0x2d45370dd040eca75c35a29b89a49a802f1cce02ca755679f444e8482f309a4261682565246c3b2217b042dc68092f0c1e72f8d1b5909a8a0051634dc349642443450321226d081926b6d9988e804c7887982f09ad668548097e127f60a352030a024740959e74d29ab)
(k 7 13 0x2c8881157450ae6e7394988a85f451144c18b08e204898f6bbce52176ba2b97ded14dcd405f591b2d18ab8e75969910590949052924b9cc39dfa841dc13757450294909033859cf5c0f78d048c8575949e706e020dd5c52928ad21cd24320679d74b3178032f8a0290969191d0d67b77b0874508788c31db3690d91dc10d63a01a157184bb095d3731ab)))
(br 161
(br 124
(br 114
(k 6 8 0x14e14e565e1a07c02ae078ad81f0f1193701f5b0097bade5c2d2e8a9318505e6275d2f508188c862b65e622b383094b98624551a9b303)
(k 8 13 0x2d83bd4b2a089868308faccec8232105953b220015737a10bd65192f2ddd631cfa522f5cddc066bce63f608be96b2837218f88531275d414b00c3285b5fbcb2d05b5215d84ff477cb7328835cf88199f12f342b9819c919404244d041094826d6c94fecae3f2019d8210ab7aca7ea168168f80fb58442761e20c4b42ddf53e597a3b858ee028509b012f30eeb627cd03c75dccc90527e0212265e09830eb8c2d65e5177061312f288082d3127a12b))
(br 114
(k 7 9 0x3988cda2d1f0028a285fccec45c1182df21d97983e42fa325b410db404c4163e26e09c315b2d00d6137248642c08cc56c0c55c4503e56101293546521808064e17a5c6eb605e5ae20be9d831a321665e5a14d28292d71494b)
(br 119
(k 6 10 0xb55d946216ca4bf60b4a5947c090b6120b2a8f8412f307692266e0aa2d49432d9481810aaa260f11fb652e83243078ea804c7dcddc40897e80f12f3412d494b)
(k 8 12 0x189f88987c40ecc6446f21862c256521a2eeb624a1a583161030b8a49595f225209f5400ad81e24e821aa7e2e292965a06ed5654b12c12370a26faa5612cbcc120fef4dd240054e979606131372b0520badfb521fdbf59506f52f541847ca40f103c5bec29714b492d190323e0f50309f808109fec8f9b81212585be0fc4a122652229cc7e15cfc04b7108935e731f373b2b0012d4105ee5a9216b54823296488612b370262744f5461492b2bc5b2252067542d96974195b95a08712d494b030b))))
(br 163
(br 124
(k 8 13 0xca5b8af59652d4104d80898032f4200842cb289680212820082847e6740b199bd7064021228412a7e9fa882a1106447e76c05d78320113f6f49554970c9d9697958a20b5beb65d8467aee5e016bc09419101456028ad099986025472c2b0312f31909130ac4f514e56c21db3e58bb551d899780533174bc770bcb4128322001139d2ba10308cdb046c7b3cb9d96a64074fc0436231f11760f53cc24093f1b1de7e048cb680203d4f33b7f310212b0847e76c7f550859a0cb7e9d9f96978a90307892f422f51ab)
(br 117
(k 7 11 0x1698f5eeca0fa5a836e1c5266c0b2925a86125643105ea823f62ca482808183609ad4fe178b9c689ea6ee5968558d2a4094bcd3d5051a5baa16a48c810a1f00a185a623f6ca820139b71d72a453979a096a49a8d524802078a4d4b681549c12b4ad851250b2232e6979aa355940497270061e2d52b4cac12f198dab)
(br 131
(k 6 10 0x48b42b96ea958560f863421a0625e50a89685603aa1cc7c2dc68a29a5a1447ff42db02cbec6cd88f0ee86343e47d4d3f0133ab)
(k 8 12 0x56248c849124d43984d59e8ab730b0af91330c8010f12d93e2196ccc9416b1cda2a0fa1b9d5beac830969580695858180615e580a9d905fc07fb4ed8524640b07cb75da012b65e02584749dbfa49285e0345f1ade07d84fe76e660a8d58d13fd0d6841d97c88d1732883230534cc2aa2b040cbeac4137c82e60f80c94151af22019aef87a0f56f90f44a07a905ccbcdfc3e8f8b412ce92b20ec0c6881843048c95a08006d73b2b730b076e6091935c03093549131b))))
(br 151
(br 177
(k 7 11 0x980a441d4b0965a320b5243a069bb711941e2a12d41052412d494b350255b21808015b0d0a816f7a1ae8af8d148552c033981a2e81c69ae1a5be34046906850e7aa6340c46ab4fcc3b8f192d1dab0823203f48396910d08541050aa582156c943450a196804e150434cd97ad90c04ac2184f96d98e818035b1d95a3d2f0dabc5)
(k 7 12 0x7c80807ca596b38169577e45031d003560047b5776528603a4a7dab01ea4a02c89818d874947fcfa0204a51ab2d67cf0abed7d0925a864b855f6cdb75f40ddd8365a875e06ed44bc9025b79ac9f404a58d9b07d008379a535600d0c2b8b764a10cac061e8d49a0ecbcc4d24008151f1056eca494ed2eb14035943ab731f))
(k 0 0 0x0)))))
(br 177
(br 151
(br 117
(br 113
(k 6 10 0x5b8fd81f60603ec9fe6f1aa9f386313fc1482061f34601889532b2482f0724d585321494af140158c0e8f246288207897c4958251fb025a16f302818a625e7a3007860d00cee2553492d)
(br 176
(k 7 13 0x3687c9a8216ec36ac0a6945eb7624e0e3cd7240bd3cea427aa0ed80d4105ea17ad6a0dda3c0e92efdf9680f91923ee725351361f2fb0d3d0d989692241f607fe6dbcc34112c747321c4ac4c5d065aae2926a64a3c8f9ff0099fdbc5c45a06168c826c62b7251f127e609e65f46490f90501)
(br 190
(k 8 13 0x1450506c641c4800ba95804c36eebce6fe20041434c786bfc81a0682bee285d350c62607cb7f8280f9c55b1978ad514c1ac66ad5d780203e42b8f830d89850b420dfd76e22d355190756005465312422ad1252224a77c8913ed8c65b0ebca25a82019e703a9db83ba98789a82b5b448683f62f50ae3c320b8a061041d2f503314bafa16b4862ed8a4b405012b0380c81808027b0327e2210353a32f)
(br 197
(k 7 11 0x208c83a0086b183a1e80436241a62437143da982dab0f71469890d0325a0d27f7ce5d011d2f05b7ab3076840f8a3dffdbcc1de701304dbfe8624082ca2f2d0d5b0e97b8820ef38b61d0fb156eab7068378f29040475fd5740cb7224340b47e43c5126a1a8f402220183417ea885712dfe1a86b6e06c4afe8bd08cff86a0daf9afc985)
(k 8 13 0x9b28490d0239e292d00529650189074910dab0020a029896515bffab4371402641650501a31cea61cea7461f257b1f246d0f89cc1f9d6b7ce1a12f14cb6348ecc80864a7fb1c3a1939fa27fd185ea37e7db7882809f9adc9101c7fc075756c5b0ea7997881d6d63b7f80ea38f0f90b47a1e8b61d4f32f1192a26496882da028ac415d03b7e8071d5b978b7fba8169f88d43f1e7850da09b2665fd574a30753bb03)))))
(br 92
(br 124
(k 7 11 0x2d07bde4a320fe1eef62a01464291c2658fd94b2922179b1cc93a761a009e5a1a302742762a066d80f71febd469af3b0fe5e669db230323f5db13aca4e97b9d9689d07f435a4a6ac21a988cda04e17242ec225e669db1a4ec23292d0763e1dc46b7b617686d21ccbeefe27d8929012b)
(k 8 12 0xed8c6de11d1a49252020601fd4f300abe031f10129a3010cbf44bca06513caea37490300f13d87d9b8e52d29a315086209294841a9750dc6467ba87e39a194c486e015d4cd17984c4302b494818833726dd41fd1cc3992afbbf88ecfa53120250804743cefea601809b84a2496809b890e2404a68cac25037240d3d03fab65f07f50c0405a7fd213492ad97c69435d0927a018672408c2abc23292d05a292b01f1808d23533a2f86bf85f0d1cc9ee0642baea56a84292758cf6192d1d6ba191a6744503011dab))
(br 102
(k 7 13 0x568c36a182aa60f902a1f65a0bec3e2be026e1b404af36904b5d4354d546862d17ddaa7701002b721f7e486f2d150892bc90b402086ffb5216b4ae8c9351305a56911aef818449bcacb72c2a4a3b8ee7a015f29)
(br 107
(br 99
(k 7 12 0xa61fd2149448928b49101691585dad808985a3244ab602ba014048d20968ab4f50415bc34cbfae808ca56c044dd45d18c1db2d8dc3222ed5808411053c70c23731fcd44b4741ce272c41915586965b866407eb4a8b18253f30ec3b8fb63832db94eed3a1d8451d8344c79f887c863510a2c77614a3c2daeddbff828b1ddb86b7241fb3d13c5)
(k 7 11 0x6a448011dcb0ae28698903ad24f86ed216e591854653ec0105a3a09fa52b6168e918168e8df6448ec93c52ebabe420bebb92113146e470a3167c56ac1130a5f012905d29ab7500123850a8fd4151f0262a0183c52b))
(k 6 11 0x3461061f61f123339b82b3507ecf4250471ff5e5a15617ac2a7e85655c496d348c12ad84a86060f8af809483b3d043150315853565a0ad12056ff08d6c05d40643b15032d003194fb011d)))))
(br 163
(br 117
(k 8 13 0x218c9254c2981abc63394be2434652e81a7a448543a08633820703c99f10c7a00eec01ae919682c1bc2d940dec6c5bb231f42c1c4910f946483b78818082802bf8084fb05efe6dfa94102500d4a0a7a839a0802052fa9752d3841617a3d7a5a32105ae17c2808825b1202c510462651d7bb7080942cb0f99445e5b8a560380165250862549094f455a194c55a492e48bb1fb24877412b0380818a649038f420a4968a85b010020f8d7c959821f6e7250b35)
(br 124
(br 92
(k 7 10 0x27c0a2a4c80e2667c893fb656319f2c341908cda66119b45b2d0dab1dcda03816df8b0825092f33f5db0f4db510cec64609455b6ee00b6cc85b4e8693e051500bc2368b42464ec0c048fc9ae090024a0c8410c8fcc7cb082fd8096cfd4191f92f32ddb0243b9fe3e42fd2f32d3b2b)
(k 7 11 0xac144760c2d2bcb0ac54891d4350fb5499f0c699180eda779918c7709130033ea5d0546b9e63243ef1fa009fd8b43ec2b755103047063d95857d60079989510b60b414487cac0e8988c0b5183cb06399331582b071ef84cb0583150ec6d1a85a354f10da3b63afc3156da2453c5de64029a68289cb558e1179b0982cec6a223c321f20100ac7da118ca0495e48f56c770b13030d))
(k 8 13 0x5617483094ecac342cbb1183f9f1767ec903029e81125f36564a6d112560c8291808199f05f56ba118283fcd9787712192b0827ea195cc0a24b360ad6ebe7f4bf6c24a082fd3d575cdb412a798259b57ed97d48248bc619fd5d7f371853afdf3b032d75054418a8b65f56065048a150ec8a0ed3ec543407e4a32562dd597968560ac848c35450073fab159568a15e58681992a24ac2ed8ccd9219a289adb2bab2f011d)))
(br 149
(br 131
(br 92
(k 8 12 0x384e10fd05e92908481464059d9108a02318256c019d03f23052a12f5c9013302466ac41ab84abb610de24d713122ee191273a4ea289ddb2320cba43104ceec040fdb9813d6247aeec1348e0a8494bc4770964c2d488482b97e974120c9992e48c93f1483741650ba270607d9f88090849c8ef98deaf70e77f097f50245b924a2d85a023144d23bfe48a7bdd86d80909a4264766026a404d4a0c093f191fc3fe9116bb9761baee743720d08085997e8573f125c843ecbdc124888291df35d93d52b)
(k 7 11 0x4f865220267604b88fa96f8a561cc93c90095830754825792424605ee26cb830e6766b123c63257ec1ee4d6b21026bf627da0edc514d712b4513ec1ad9b262d4104e0c2b8f994427aa56be0bbcd0642504ac419103))
(k 8 12 0x176ba0c818ef07b8fec05a12fc5026fea192c24a0b490166492b087e25f9325779cbca40f118a82ab730a4296927da88461194b146e26418417f02d84031d9c44cdcea143930a03016e585ae23eec2165f294907f7e601a0c839d0069f74111d09b8da1ab365a1fb6dd88dd43b04a775fb1466f6f1426ddc3e227a87c5cc9477275cc2c6f398fe8931f11569a030f88ef3ae646525e020037b07ec7c5140b294935))
(br 161
(br 119
(k 6 11 0xaa4821849af125457f7251423011f104a118f968436add88c04a40116c07450f9120206009915b030dc508c2e8ae49925b0491ff43bb192d50323014b)
(k 8 11 0x25aac0c9182fc90c8a9684b10eec0c2597918085b2308f14e11b98a6517e496801ad91808129694832830a68c1dc4cc95f9071225a56e4ad88232078a121a1b86d3b97e28509788aa2099b65e0186dee2e48488681492ad97e296823c5124e14f123cee465a3e1426e5e1aa9201979b8e6ea3be2a298a0073eb8a8600f156c1a3540d2c418b45312259b78a8605ffb78a295b2f23012b))
(k 8 12 0x2ec1deedda5e0dc508dd40b42b8477bb4b1924637c6cd1d097f78066f97f69b8c51514463858368ad18a2161f66e368670cf77ca1f2a38a1a12649a6011f102257e48c040c23f1c0c37140570abf2462d858108c8f8afa59a8ab6d0bc831518f760cedfe1951368481868bb2122956cb75af86fd0ad8e1fb76062ed7c28dd91a58be2f9568ade0a15f92b37231dc6355b789ea6f23bb2f011d)))))
(br 182
(br 117
(br 163
(br 169
(k 6 8 0x1582549094acfc64958fc0082802563f6ee0280a4197ddfc49b8f5493d0593f0103ee0fb051a8ad0cb52d76cb5770148d0d3fc707)
(k 8 14 0x67cdb383aa918d9eac67c50a71ea978914c3a9980e03c683ec3eed5430054f3473a98143daf6d01f65300f78866b2e0604f56709ae79ba970f47fc041361fb771e8ff80e580d3d01add3d7502d9b19cf3752e03f7367a3fe025e304f43d7509b1b3f31e8085a15cd87adac1cf032515e16ebcbed827a068867a0107230ebce03ec460d071b06dcfe72d0d4c7028d5365ee3ab1c0cc7073d15))
(br 151
(k 8 12 0x1681d1f996929463d0371ebcebe3e80c7d1ce5f360194928085a00be8011473e2ecf8e4dd8e72d25cf5305f96929f862959f8c5bb0dac52d251fb0f707ec2ee24ab2fd1fb1b093251fb012905d948d87e5a1a1b4b4746e9280be8174840c5b0d1fb0feae602069a7d8fd94ae9197c2e82889d30dbb3d75113ce738bf4463a8bf40d89bbc505ae3ac818235902fdc7030e908fa81d16a670321150fb07eea03f6af1c346c3a91834c840dd4d30dbb3d07)
(k 6 11 0x7d0188c1f74624399bddd6c2c6f037366f28cac7d1d2f03b3e61ab186a0ec2afc83f66e0edd9181b17e82deb6160e02004bfa1b1ce02461a232ab3f5f75dd)))
(br 107
(br 165
(br 194
(k 8 13 0x156305255608b04abc53f53d00ea8377b613960ce2ee8b1983139666009cb3f892b04412927f604cbfc2d8d506bcde047568b83420bdbc185bd044117e2ed8bb8dcf2ac04a0d7b16a401fac7563a11aec47040c66d09c2091306b420c7d23fdc5cb3f5023110262a138a356f30c22230848164535005b08f9e59c2017d23e71e0597889e2ae91aa9ab2ac06232281207f3e3b2420244cac9b8d0b0183)
(br 124
(k 8 13 0x3043dd3c42427048bf47436e64bc1ae438e4e07ba8cab6fd0261eedfe530903bb047b1c18e918ab99026c6083777ec1cb046ac0c0235f98f5929f28231a023771e53218345022ccb188b9619d8c5a83cf1f2c0c450ac191b562234c8b0603273d07bb663a3c0c8f4503ac6158757e41dbb2301009aac3bf2b1c7e690620c3ec260a2f03bc7cc81aacd78363211131dd620ed41341bb090b)
(k 7 9 0xd475091d4f406424dc2c3710627d228f44146f5b04533d11d0106e1209c9aea7a106126e4d0b01d8f1308c0de3c4e0efc2f05cd80c481618e0d8260d7faff86ea100634a1232341d2fcd08c0b8d264bd82c63e209c8d593d18e12370bb5ab)))
(br 163
(k 7 10 0xb67b04acc501f38a6684a123607ce558eb8202aea4a920fcbaea126ac2ab2c5330bb5d0ffadd436baa48eb82067a058d12eb055e7a236bc01c1b7858d801ab1d0167087c9981790e5906263f02edc0b1b03c545)
(k 8 13 0x1c270ba8321ec6cd4208d958165f4fc66ac2f74672ad14be114946295915f4244182dbe87e966acf469ae82fdeb2e97d924559a6ebc50f345030028a559a78afa560f575270078a3ee48b4e10b07d2d2518b928a07f460c81849561ea16229c2175e02d157c6dc0fa5a4a3e858487d0b015b003c51f42c7d2d09150560a56cee350294d0b3fa3090fa16020d68ce1559372464848598a2901458953)))
(br 97
(br 163
(k 7 9 0x629280b3c33c94acfc06a264a361ea118cc09c945dbb1b09dd40cf40ae0c6c5fa02a63f681e2dd831c87158cc5bb1d437a6460e038ab2ac85ff455bfe95712b215a0c4c6c22507a63895ca8e81ff03015031583ddb4c0709c545)
(k 8 13 0x1ab0fc41d48993ecc716c324206094a59e450102903093502431a7dae82d0902d252f849f958017500521083ab1267a6351c58a568a3b2a07a7d2925339461cca6ad143d3387bab455f00ca92ed265d92948d83a5dbe96804243d80cf401806e27bab452acadd49c0f50757b3140f252a00cac05154c01514372301028c3edda368a060dc4c3723013502ac85d4f42c97e9d4150fb1b032707))
(br 194
(k 7 12 0x1294cad98712901603294db086fd7070102c4aed048035918204c0d643edda8a0c2de16020e6a1e84bbe3b40c094aecc0395f6b0ae96601017ddc5bc0e0fb44c151a84a41ca80e1206b22200771db1f9166a44576d782c97b7c593f57f101f6dbc0089514be2ad1400be95ba8e7590089b7f51d48a1e64a12524e182ea325180b02dc44c64ac02564ba1de3d41226166aabdd)
(br 180
(k 7 12 0x2e9584e5fa002166ad22544ad4a0c2cac2542514950b3509c544c2f9394c7d2ecffb6e1ff0b3ff03d45e8369854270139503092f80113005a4c2166ac6054695485b8869710f307a0927730e23e62fd4d282f6134b1d5813950091f7399294c04d50127ffdf003710913533507325012789)
(k 7 12 0x1a85a287ec4ac1a2556062282d12ab110541ea0c854418faa24ac4df469818544a9583f53039aa29061600815c189859ff8b415057133f02b9feca28f885fc1a2da9ab1aacdc1518226565182a327fe15968cf2f41b4c1e888ab18c12b892a4679b55ec65ec1ab75))))))
(br 202
(br 163
(br 169
(k 7 10 0x17414065556c8c193046d0c12b284b9e0203edf42b1fb0d4892b2502ba72f1901a0082bec69682189a080f12144d0420afea482189a0978aa87f30bfaabbe65a7aa09687dc702a062d86d38d4c70680fd9f9b28082b198260c7a9043289925fc34582a78e017d8977)
(br 179
(k 7 10 0xdf6344cd89789dd11844ee81e8ff9f60e6c94651944c92ab0a4487a15875f5540adf4bc43d298562d86df4bc5566c09df66c09b1a26ec1fb1a240517d9e83f98dcdbeaab283b8ff9f62774bc21bb843493d03)
(k 8 11 0xf417974ac3edbb4c36f7881a492886218a83ed5b6e485fb431b02ada433d077531250c0c44dd84f55321aa97843b710c0c54b47c30494d42fdaa84a7a219364a325e0892f75ba49a8a820b2882926a218aa4a5a3050c16e197494f40ef4118935636375f44606caa23632f019ba2a9bb7ea609546ebedfa8d88cbce24248d9b6acf421aa80776154bec6d34c190355493d0aa5e374dd17f77c4bcd56242fab7d2d75)))
(br 161
(k 8 12 0xebba5e8648fd96ba9380fde880eec0563f6ea262f886eb63b85e232560657c4773d9ce32b64e5e1fd56c8606aa2302dbfc87d85b3f1e7218c8104fcd6ddcd43b85633120890fb069f9bbade8858085b0302b2f2f706e5eca03c464775b03c50ee062e8a8da2ebbe28d16dabc9176158bc66cbd5db2978775b1dd0c0c04709784301248430106784bd5441151dc06e837f5f28f19232d0771f31687d8af29169df9c00624a4ee0c83dc5ea5ba2779a41ee248199a6e18bbeaff2cd2b430b1f)
(br 151
(k 8 12 0x1760741d2f16e9780d546f318d12174bc5ba5e5181bfa8c609c48e72f16e9780c7fc1f997ae492823010d52e0185f4a17ecac928dd23931ba5efa17a6ac92f46c94547c1563afa1fa1743f40c135a80f5933ee4956490303e41d0985a32fa1b436023fe3e8935655aee497aa80d808658c41a4c4889295a87b930a34d2e521f174f40c1ed64f456175652e3f62243ccc5130cbe979287d5d8a7145a2a4185e0f13160cabeb7d0036f300c49580c84d8d569ea4fb5d2375)
(k 6 10 0x2ac13890831202641018925cb09389012f089410acaf920f9bcd562f8808c9788983036021e24a03e1e232224942b19012375dd))))
(br 163
(br 169
(k 7 12 0xbb0e7034915e1afa2ac7703492f7c7063acb2addf44906c9faca39f1c7f6e07cf665491df042be3595f66c343fc8eefe22087bca7b7f493843f77c103a7016bff3a49a8387bc6a06d3430bcef06ae9683fa04c0c1abaee1781b5dbbb280c1a35012b)
(br 179
(k 6 9 0x3a76e836770d40e5c1d006572b770741d2f2d8fd81b2fb01eac685493d1ff0d50c688e84eb26384e9e20acbd966c2fdd7d)
(k 8 11 0x2ac0cce14a4e3f490e72f34900693763637c3d938acbd25fcb40bb8aef92368495f927abb9e8e1151767e6ee179829e61f997db380fb03431b1f07afe2bcf48c3e8c85f56230e12f196d3743fc49bb7ea5e65d04e5e49ab3d1b15e491fb0c82dedabdf42fd493d2d750925a05749e735b731483608ae926b360925e67a609ac282d27eadc2d9b19629786a2b1243dafc7314af2ab3cb4bc01f6ba5aaac55b03bd)))
(br 151
(k 8 12 0x925a73d19cebe2481d0f903a5eb930a0fa3a5e2dd2f25d460617a80f52f5291e9467f91663d79d7c0439e8d9c5a51dea982b0925b9e24949f82a979686503c5049ab1b192ca2e9781597492d0472602523f60e11fb5d8d8af179f968687485017d07d0dbb03d40406e993ec9591fb3d75018d557cd45f010d65c6c9cebf31a17f658d647fc01eede6352b248d8a833d58646c0f53d37405f40d46c02de60f5931f)
(k 6 10 0x15ab9fe8b9c642175c6b93d485bfe2442a48d808084664c6c7a0294989cb0c7125e49af808fee849dd00fb35c90e12b384d4a40fb770b1f53)))))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 6) 279 (0x44002500000000000000000000000000000000, 0x410002001004010000000000000000000000000000) :=
  (br 157
(br 111
(br 124
(br 169
(k 7 10 0x2275c284a45bd0a89c6140d4dc901a4a434951c29588087e8125104b8604de812a2de2dc736b658f9944ef2185409b7c329410694ec1b780200a88861f008fd89d4480d8889012dc1a8e4d855123e4a092913)
(br 113
(k 7 11 0x53932e07ca429971303e1fa02f5871d0fcbe48da26a78e753936049ea22207ca4710443eaaa227420981121a15e9430e1953542049423e2653122842409bd0261c04436c9a9518104487090f83a43848a132b0e9c50a8e48f9084db41cea47665658f995271510121fc9024c91d0f97ee18ef090caaa048ffe5d25c91f132941)
(k 7 11 0x4173279deb713290535e2de853e1c2383e59201752e4c94713c061c1423aa204c74041c0a72413e71d23896290175001a15187558507c658d868850d0078929097bcbe481f9f710f289a71453444078908110f9acf8652910b2c3504005d43e52038021e46fb41e2420ab4283b571511345)))
(br 119
(br 100
(k 8 11 0x491b2ade8aaa216c7405dca5c38010b071a11b518103eaa07c6c0eae41c3eab7a0a81d153f1876d03a014b0b5872a85fa131b4904a3637c264aaaa23ebe09b2cbe098a94c65658024357e1804ae4bf72d24c317245b5655187026ef068496e0d145745f1ef085de5dd512dc9120491205b113010b03a2a06dcc24490ec420df584a2a26ba19596e65093ecaa2490365f21658544dffc2a86c845b0de591216155457c4904aba0913150fb1f29)
(br 104
(k 6 11 0x124263b0f7360743f4e7b42926d4079b24474e851f30f692e22848442cd89d42d0b88152a8fda97883e7602fbc0b0d214042f71f1f31329)
(k 8 13 0x260e8a65c40e081d6d21c861d291ec26bf52098291f30144f2cec02e07040b014a971af8994b8ea87b0a44d542fef8d817ca6d6a45ae096a523db7efc38260e61b1329cb03a13a10f826522a7603ebeaa0d8fe1b5fc117c1d2fd17dfc26da5b83e7b2fd0363e2652e292009cd8d8fa1ca487851b487294512f820df2f7971f30ec4ca44081b43d88f9d3881053c63e65ef2e06ca44c843b14a1e148c04c7cc6c972d5ee1d7c1f30523e5ee854882dcec363e60dae41b019b29130b79)))
(br 104
(k 7 11 0x4909826822489b0113835f022d0daa8857ea918f980fb8943cdc48504bbe1d71b5490824d02151a1850d03b0a9206204a9ac48c850a26021c69a4151025210f23ea60feadb94e8526868f984d0fd38a48d512a3871208799a212f79421a46121622b90ce928414e87984a46a63e38fbc04f7ba4079849087e87190d8813d73a06207b8fdcdf1894efb18501130b29)
(k 6 9 0x131d4b9b76183692016e44f050202a04106751f0cef0d24a8e128fdb8ef1b17ea493a150280a8e3b46c7c024e9436901ee37633a6a90a9db105011329))))
(br 117
(br 119
(k 8 12 0x98f81d99630a60b1ecd907c3f6357f5407e29920707813cb026161ebf1ac60583c0985f496c7b3644d7de43438ad57c0b1eef4be3dc3b78be2fd4b686d1f0596a7b38afe083e0d96b0ebe0b29490fa220b02d44172aa0e038bb7216a22a82c550089c1ef40043e4c9070f03cb60bb9876f154648f8a80fc9e47d41ef40e8a83e03f53c47e4491f52e43e5ea1f0eda2e61c1447436421744c547c435885948c6552e61c631303409aaaa755440f9641b6a25c0a02591d495f41)
(br 134
(k 4 8 0x5836a88305e7ce3f63a482805838711)
(br 124
(k 6 11 0x10e2a27082b2ef02c151c4390f3e821e2341409d945431d3ef43d8cf23282c01486f43c651541011bb058851a7951029f644eec7ca432a08c74f11bd2f0d)
(br 94
(k 7 13 0x6d1493c830340a2484c75041d01a1d07a7074530d270b16511052f5503a2702dc83a0e461bef4da1e00f959a71d0faf8411d0880fb503d04b9110502a0f4f002be1a60baa1fa27e2e4740d0e9180d0367c2f327828eaf836d38e8a892af185bc20e7f0c92da016353c3f261c0351e9c438d57d5f0f394d55747050b)
(k 7 10 0x7ef1c63de87d055f0f1a74e17e34ae0a3257c149fba804851c2f8e8168e11264821e1c5241507a7811c19047499208790808c84749905d5004990f83d13f05443471242a419048c10c192482be3a4c899837f26482424f0fc987)))))
(br 108
(br 115
(br 82
(k 6 10 0x1641d7c5f448d2b2023188e4502109071a6211b4563510570fb00a28244715e1b234521290d38e2c88c257c2c1f1a48ea2042168e058547ca40842d1cb51f5f95)
(br 163
(k 5 8 0x17a1c23e18e25e5113c4a26a8571d6311d670e1db429919140cc7cd32464559c1)
(br 91
(k 5 9 0x7f20a82b8f2a3e054b20a965170c0eb4e4a01004471092ac9f82a05449725f59459987)
(br 190
(br 64
(k 6 10 0x176e9f15cbcba03e4840a0b0088b125223ba9123a11edd3e0a42121e7ebd8c7cc3af283f59f63c31d7ca2f8a55cbc08e4216026be1c025332238e74f83e39ce1214ee5a607455159)
(k 8 12 0xa18910e11c842f3431c2c5117b7e68d6211f32f70871f321c87af0f8b7b5d6ac88b0a0fe45d2c9e42c08bca1daf6b65c38f982f075bf341fb8f859213c8587f0e3e65ee11332b2a106c1b6f2fada718699b508a07ccc380d5d05f2c321590b6f0be7a0f880f0e9f8a61245af871e4592e90858f98c12f8be2ff291f330d336a0121aba228050d0917c0aae2296a1b07094168e42b21d6fad63))
(k 7 12 0x7eea2750f86ad3a26646ad385f4559c38710e5f451445e3615cb28eea12a3e075f1d03f2a22c388e450b290a49f508859f635118cd24a812458759c301f292fca89fd54483a228092522d788aa252c6096e41e090d5ed5f45598799b571)))))
(br 124
(k 8 14 0x1f2e1da8a42660a87c5221fb51c1f3e2390e51110503c2b85257a71f1b4bd28ac8380e30f9e1e7c54740f84734e387e95e224288504472087cd32c605564419f0fdc2a03914858f0ef447b2cdf320cd641510b186f25479b67f0e1c2dc8532c608e45bdaf02c7c4854483e4269736b04721af04a8ee796520567c5b83f7b7612dc870d8d44448541f1b290240da290807278501f975d1551130d)
(k 8 13 0x15c256491485661c0f9f02308b2a59b5874708b0e220a0297c1601f3792b4ad1f35dc921870235f1f3f70d043accf90ef61e27045752c99a7cba1a15c1eb9c36ab83b1cfc38e8a82c848ba13edfebecb10aca380d5d00944b1a651d643c0569c618acf8a73f11c2406a3e490b1839c541eda5f07043c95f0243d1d64761c750e805943b5a73f0486110ae81e21594587479504c0a72654860f59026109d20d80ebe4212bac6590d0bd3)))
(br 105
(br 115
(k 7 14 0xa53226566375465a44a481c125400af8552a53320680b0d10baa0421598d045291160454296b8f60248a4ae3da98e016f21990238f3eb3bec60e3a53286a6499df02c99231f3298918e219505f015918f820258e46532b320586bc83e1e47f1c894501b6f63268482280a547dec021a1594f95112f)
(k 7 12 0x10e21c9e9b8a2a02ca4efc501f791b5d654029485c8a38468a58d12204fdd0424221b44d290bf82269485b18268594c4c8810b18e52989090a47c5445115e4658858c5e1fb845a721084bc08694ca53125ef921782c5a82f1c2f19627247c3f4055b40090948f8d617b2b2c25040f8a83d6d08dbd3d4f2f11c50d))
(br 102
(br 119
(br 180
(k 6 10 0x2fac47b4587038ea836128ad20373a0362160d8df9f2fd06c4c972d65436d20d8f60db4b8a281fd4965436d2160d904e213ee237362a84f72587b55f074265d151f)
(k 8 13 0x2f50e00236b531c023a0e3b5c41efb5c66c4bf6da8fafefaa80fefaa80fefaaa8a1c4da8c0802136360e7f20fe66c5a8741d54f43646c041a17d826df1b3f71f5f410ba1d870aa163dde813075f03f4b176bdc3ef87ee0541ef4be03584b22e8ba17720ab2c761d05bc3943a0d876f41c3e1e21cf4622e8c73fb1d070a99f10426ba3a3e2a098e2133b3f72a4593c84d521ea08395227dc4744179098fafb690e5f05816622f8385f91089ec246d6f5c514552e61cda2a86d76dac3af8161526ce2b55f1b1fc1))
(k 6 9 0xe948410b022ba2eb2c26827ee1a03db4be09c0ae65201a02531203ebe0258d12521a1617c741d3fb17c1656440fdd74343a1383c1fb84c57591b40888c9871d9f15))
(k 6 12 0x98bc8109c6eae881602ca6246a102518d09b68be8207abd36826525e0f00a09290b47c50d0a40f985332b30e10e091491932beb32a12a4782254840a0d290bd179))))))
(br 117
(br 163
(br 188
(br 134
(k 6 9 0x16c0a340d0280a0d0fb77bc826920e60ad6d524c19de0d0fb7a31052f034055f434074e03cf8920fb7a312f650563)
(br 99
(k 8 12 0x6282aa254865415108221d9634141880938866afea7e216e05556305b5292358b43fb2c6802f49e86f05e42b0b1052c47a7e2aaca0d8b465554941730d31b253a856054347062a35443c4411563414bf40f108738cca9e7b1a0a6600a7a5a02c3e985a0ff814be20209efe3e30f6254887254115c710c711b234f265c50c562430c5620a022496e15a90b1b70ad4bd89217dd48789e45e9476cb1550c6a37e2fb652d2f)
(br 113
(k 7 10 0x411058c10e1aca288fcb184fb286978a715b280504e9c7ec2b21e9c947e50400ee2c3a1510ac4e0f14098e2288730f11fa7a94900f12ba916e1e217889a48b72dd471e847321428cfcd384cfc4871f9654135)
(k 8 12 0x4955c70159212e380e0263f209b2a0aa80b1851796a8310b50e4aa209aaa09a8335541924198283f31d0349c435882aab2853068b703be90c769d3e2dc7e4310b55594146419828264fbda34a5793286e2978495504c5e8305eaa838a2985e8658828c8b987008021f62486573415535074d106e489c2781ef446a7c3cf90e58802fb7200a1d95a60a07e5e43993ef5941a39a096e574935630f))))
(br 156
(br 174
(k 7 12 0x4788f54128d88d8c01ea98e4791b1e18851d4c2c71281bc807aa31ee4c733928c75518e4a238f4fd639900ca183214590379094462c85f21ad1992e4b511a1a4c81a0dfc940be4360c8f0d8c03d5af06d8e31c2c02b893c43ee40a80e9cb5352549)
(br 169
(k 8 14 0xc719c95cc431b0c6798100a2b431fb14c15c08577286326298c94af31886abaa46016bc1d4fd020a35611aac246399550c1f868323eac8a1318bf94f257c68687d9923e87d81e7f02362bdf4d53f39e3807d8fc34c703a710cac01d79a92de807d8dcd8bc6394e632fe9281a251b9b491d4860d4062a43254f111e1f5637309b094b2537f490146baae2398c761e880a273630cbe40571034a6258d7f63284c613c5af77)
(k 7 10 0x57521886060f10c1e4f81457a18c5c51a5e3609e236318c6cc4429c7244f5506ce2923f80636f230c94156106c4a5e6018553d8ef4d40aa3d27b18695f077a01684810c48c99bd27b18a9024f3286202bacc81ade8c5bc4af2a93c5902bbbad08c74f7903c5)))
(br 124
(br 192
(k 7 12 0x4cde8fa8b346e6a8818329f405d30f0d0bd650d150146870c541a05995981b18b7439297a9f028fa1a1e3a80ab72c97a8868e014ccb38e06f204a1a218280fd03029ec0d01d3ba81a0300c1404b42959a0a664c9e434031551014053307b9932818a8ad990570c15650dbd2f)
(br 184
(k 7 11 0x1450caea40c32cbe4ca1a0a8060a66c61fb82b02979e58cd035179017b6508fc8ca318cf2c00d5595967fac3af32c7f17d9fa81e0788543eea6040ae8454c305da90f11756f439a06a28200f94c30655cc37b1f90359aa5790253127653940d471ec0697badc07caba0c67d958406d386207becf862473e829798057d0bed940547672f)
(k 7 10 0x19e5866208a8ce2aba81d080d231fb80e2a4cad4ce4cbf81b180a03808650d00c0aea67552f006c60ac54638d41c05e69581d098e613397a8815bab9c0c3eed9780b3e86b1821b1c2f56165db11c152ba941bd81)))
(br 108
(k 6 10 0x1be922498e3c495504ac7af870340a07854c70a98e1e03e7d8e4ab30e190250da71583ec6ac802320a1621ebc05493f7cf)
(br 100
(br 184
(br 99
(k 7 11 0x32c344a7901e22f409466c5107dd7d480f1a935b2d5425218c7752fd04a55bd0546535a10169d8405677f90b2c3af0b24302a3994bc2fb5f85f6bfe5811e4db5f9622555650bab7a13c8b1553ca0595842ab2b3a8e682dc0ad6f229efd96045f95594bc32d4e18ca0a8156fca33f0cca59adcbe58c00894012fb6555497f)
(k 8 12 0xc70aa8851050b02b4e0e89d3e02c342b4efe0ca1a1da703e7c1f58e1692289cc55b91f918e7d0b145559414bcc1d13a7c178fc96e921455594159d8c178769c4387cf82f1f96585517997b2828165632035036e058569c791447e41505b2c2861dea86dd4e1970e15fc7d43872d38a83c017969c2d2407d24a3b642b2de59432b98caa249556f918e28f3ae54c194541ee6fa3113e3aa7054bf2a8fcb29287d5953a142bc595f4560a165e612804850b02c627d0fb2a815731f2140b2fd51a935))
(k 7 12 0x350085785818922b190e7493e87d9a8059ab283e6657963bd005bcb197e1a8399c6e6d4464a1b1c05bfa1c94c71e80ac555efe4a16095ac056301730730b6343a8801988c61337c257149af7f1b142675108659a8894bf403672cdbefe9205602e60a802cd03511355cf))
(br 92
(k 8 13 0x4312846ba91a0231a8aa86385f398e7a1fc86df47103282b099c7e58d466e040d8c8bd9f19414030fb7b1a16c3a051f916c4e5e867760acb3602c69e07b05493f701bca178bd86586dcafc339b1f903a275394a0bca0e8e20aae29586ff261a95fded241d1386ccd80828cc9f1f4620b050d65630a7a22dfac218ea4d380f659f0cd65a78fc8163f700801e57965051900565630569c7904ec6ca1382a43c7e5055edfe4a91ab52f6790ff25d1fec5e60ac6cafe0cc868e65cd032d)
(k 8 13 0x2d00a160296c0b181d04a6a4f9e3d8163f7a70d43a805f4140ad382a6a008167d2f3056100239be82b38ef0041794f60287ee5f6cafec65a92006c67a17b02063618cf2fa17ad6f20fe360e036f5f58f3c2c5312831df4343c03254f01e1a531284a9ef2d58702047e4ca1e3f70d40b96322f50e1e5e9fb81b02e7858687ee811d39e4f0d002a210f3c6551817f921c2521e7bf81b190e00d457a01c3828a28735d5558d)))))))
(br 169
(br 147
(br 155
(k 8 12 0x305f57d8c3421de9dcbe3058c83a606038eae09231a2fd1208181787e982263b97c178ddec699e5f4103c92115c68ab88242b2102aa06be95d8c3bb788185f1051aaaceb33e611aaa388bd1a4121031aaaec608e0c2f741595fb050eef238ea867772f2dd042fcd8b45bb283c4aede578ee234f1168ae206dcaecedf5a1ca5eaa1848c3677c1711559e119df04576f130eed5b741630461bc87240fdb7b3de82f67042b71fb412dc537)
(k 8 14 0x1983ec5f0789f81821b384223185cecf026e2bb702b251b0564ac2070261c45a5e6362b39b952c52b43ef017f044c825ee07d84beb7a73f34d4e0bb82261981e3482439254904ac2f20e285d0f95b8e5612f9a36e0974f269c09f4adcdd8c3469869a669e4d3864af8090ac80e206ef223143dc36ceea1599d0c0b504cf6e144522d4103dd9c3c8fdb548dd46716e6f1199659d7ed0cc520b8c3edeb3e3429d5018105))
(br 155
(br 119
(k 7 10 0x3884cdc09c6868135d34b04658c31a1d8a5b81e2425b9a4423fb8232f20320f891dca0707542d063cf136f15ce23bb18770dd48710f159b48ce0a485ddbc38bd1b1a50f3c109f4215bddd7968379761eeca616cbe1a728bd5a5f6e4394b61b01cf39c6510b49ca7f4927cc5b86dd81f265697d2d7307a7d2d8141)
(br 103
(k 7 11 0x1df0460ea8822d37b05dd8d8a178532bf3a4a1c0ec1190652d411f41559cb7412d1fb6310409e0b1bb835b0c1f10b2968d39e822dcd20fdb2969785e79c1197302d33f3b180f72d1fb6a99e071981)
(br 95
(k 7 11 0x5a2caa87763490ba1a1dc3e4058a33d8c00b7cc8839924aaacbe831acd7892aa18c835e31a4b7c382b9f8b2faba18f5424aaacafde0831c68d624b1a0e780fc9958c325e1adbe6555067945cbeb1a09698a234ee1ac782e6639848621e78923395f8e628c6dfce20b143dc7ec3d30b1c0dc7b98f24910c9fe0de820be8192f2087bdf8192f552d81)
(k 8 10 0x790f22f46f7ac8698a07ea34bc03a1c3f432aaaca08874917827ca7946e08182f02641c959234b968be8bd03f706dcc13eafe4b186982734089241d31258258c0816cfcdbc1d83738e067f6182bfaa6096e7e790fcbc643c8bcfc2fc50d01d0e3b81c3f8221e358a0397826235e5aba382579cc078101ee5071c43c6b14072f0b4c95cae81d0e8217a771fd791c41e25fd5c13f0321))))
(br 171
(k 7 10 0xc2bad11df1430ae90c654cdc6290fbc2a078bbc0f1211e4836e3c8512d41c5532b053ced1019615f070d0a2822d03ecb71049584a414827de14d39a79cd5318a22916a0ae813ef34a1a981f6c10735)
(k 7 11 0x65046a91e0851616385686de149051ee21e085d0f12dbea983f619414a6fa338b78e37f79642f4190838e702a094c05378a4a692026de0294a48635d028c8e716ae814a682fa2f902aa1272449130c9ca409448505bc1cd43797f546a85a82ba0f2c252c5ef032f2244261f3be8319206820b62378732d354a584b61a4fc4b9ef43532b01))))
(br 151
(br 124
(k 7 10 0xca5e1e8078687ebebc85e54a8a0811899450406928a2068991bc81b83764210692a3979482a0020a8fd91869783c7c105f4b405e15730d1fb290b40d15919921b83456470a069787b2d1531530078bcb6918030685e9e6d0f9150c2b50151f91307882a61a1236d0541a536f5507)
(br 119
(k 8 11 0x21a10991a897d041e0a5e4920a4ab722aa8a0814504b48c2a62a61adec8d130e626094da263e6df04e358c1304cda3e603dec2609b88e20946cb4a6a4250021e5f0c7924ade0094c099ed2f924aabbe92299f42b3483a920e8a87f13026fe92be6214c54be5c94d554459a485f7f0d898d2130acbb920043f42afea3f20b5240369c70840fdbb7c3ad213292541cf18caa04d8dbc23125c45f136d17c2f8d8deb955514107)
(k 7 10 0xca5e1a415b01a4a128791a255fcf1ce09ae97a141ea60631a2388e311d0c4b24a145640b62839e0a45e5f95545043e0b7078acc7526a411e8544755898671156cc741d0a8a27fb7254941cf2d03)))
(br 184
(br 161
(k 7 9 0xfdde928fdc3f71787343350fdcac043143541cb7328865371927737c50866e325e0df144914504d4547c1f50e6ec6208bcbd9f0bcdc640d0c90cb28f9be285ca482e77df5cd073c49069bb65411f350f)
(br 155
(k 7 11 0xfb8a20865c52f5513d8c4187124c60d526a4094d5277c6598c4397e9a4ff47f43e1d78fa07de535cb691a58dcc59b2c0c73350d6a40507a7d73356937c6e5c9abfa4a0e785e1790c0c10cdcbf1408632f2636d086b10310c64bc10e7c6e321b6c48607b9776e697d352c486068203c5960a90cfaca827919c7d212fc5731f)
(k 7 11 0x639f4ce822f63021250e978cf14e18bc10dd99d45040c0307a46f261842a28201ee43b21e8f23f6462b9ec652155066424a5f8aeab6006837200c1fba48bb03413500a063f72b0105124a0818ee7802551fb1)))
(br 178
(br 155
(br 119
(k 6 11 0x21e089e0329e7b82c60f70524154f48692839e1f10d72a62088653c1074c6556d0f26a9e724bdc15d8e345779194f07)
(k 8 13 0x5b11b2e3fe0387c90c299b8158c4f1048460cc8825781525572449079afc137cce386f5986ee2928d0b34955410313c368f88712092d793f1c37b0d3c427e8829eaaa6f4933cde61b68f884b5e4fc963870863613dd41403879972c9ecf87d8861f0394c0a01c6c833cc3909f87e1250f3c4318c637906cbd3c1ca61fc91907b648aa3083e53c7ec90507367278fd9be0ba90ea60a8e7823e2841e22f030c62f0dc90329f3e6495ede2a8aadb723c8bcd3b34f3707c5))
(k 7 12 0x433f031320289684f2078aea155d42658cf241038717c056d9e087823cb6918fdc3e0422f1b3f0067f0e11864b941351d03f433eb685eaa01f13f236f0b2211ff0743ec6aaaa200e358a087243a5e9e0206e02c61d48682192da6f075550c040c010830a3c8186ec92f0dc5470702f1583557142a8ab0b726a37807c917aa85607230153))
(k 8 13 0x154beb20e0fdcdd4c24a081573d040e1c08c2f5559010067f3e055bcaa2c8df0ec60aa830e078e0e3a1f0c70760af86f03b057c5f6786e0e02c62373c32504846e0e4699e8231c0b322181527061c0c1b815d4875b18eb237079c70316cbc341f151c5f17d8c0dd3f0403e2da37820ddde049f1ba78387c0da360e9ebe321b87cb78a1551f822d7545ae1b18828331b78f88de924f870f))))))
(br 147
(br 111
(br 169
(br 124
(k 6 11 0x2f4475f8241c301ef43020990404810514181b775071851e30fdd709d0c08290a149a44d1232c7cca213793053412968a45181410d)
(br 84
(k 7 10 0x5221091c1753fdb70dc1d48445e4dd0d591c175b71f30dc10b7ebc91c175c305a9a91305e46e028e72ade9df05d412b5584a5246aa180aee129ba8601cf007df2b0ce814a44c136dc265216e0523290449d539196ea8de37de8a72a88968c21329491bc6fbd0c243c31d4876e5a218876e186dc231305294181)
(k 7 12 0x1be327525340d5bbc836026ddde922dcb5e4b721ead494843134082381047c611d489ea8c39d06c3413b309486128dd48c21dc36273a0982b8a48d60867e46298117c23e33586c4de70442f28dcf20a4be1b0d10c37f48246e741b379ac2937f18ea2971b71383005218fd8ea43092dc96050409c1826822989)))
(br 99
(k 8 13 0x8703a62e9848c32d048c32d570c5209697e852132eea0a24f2d751bd821286026538a244ed8a1e54504b4c56c10c24043a9890c20baaa83179252dcf03a433ade8131d4baf4045b835a604d4e1b2e120ab66a220f0db44bade84b74bbca7dee28386d2b8c5d43107602a098c081b31219765b87e8aa5b97eab9d8ae129895505d4b48709e0e057500eb776815d55cedd30261a07c82989d60f101fbae0aef2041e6ef2a8a9a116954a14f51b743c511)
(k 7 11 0x9aaba8099280e781c53969544400ad81d7c75038148528396b643833a12d1125013290a40994908487d6c0d2072c0f34e1a1f2011dac27500de90838311306743024f1f44a75024a1750f9211123c5)))
(br 115
(br 169
(br 108
(k 7 11 0x1ba1bb745775b702806f0485d42304dbd9e5f0f6e823211b9e4115d1b2361bf0d7c4c358c46bc84c6eef8dc07e86bc84f3c5312128be29d50be0ddee09aa52432a0108ffaf8377b832a0cf7b82ea036de75875e813b9cf007deb90ea8fa12be1e2559)
(k 8 12 0x8d4aea8811d6670408ac89921818d132421335a42b240ceefb1a2410812b7918376f67ad0b4458d125e665482667dc9d41d58f3e063406cea423ac0b181340879732a265547189843321eeebab8206c3f755f03659112d2e4360dbae08ea520b43c0cd8484aeea07b8967604bc0c09626640fd0d2f97b020a50fd09c4af83e2cbea049d3e81f6ee288064a018ddf92a034487a771f9f69e6c44b4bc05293541fbb87ddab4e078a541b06dd4230dca90881e3050bc1b139d030bc879959164130d63c179))
(br 149
(k 7 11 0x62f04806ce662c8be0fd0babeb3061b47a120fd9c12b2060bf1cce093375c11640bde4246759698184a2f31c2f2d750a45ece08f0452378b4109294978499ad82c96978da0f97998262f07dbd2f2583059890599909baeaaa875592f04ab25a0bde5a611acd21793320c3d2f596d0311)
(k 8 12 0x1aa2cbcd4859165d56c2c9281f213a21330855d3c94332baaba889780257d641c2f564bc440ae42f2198f2eab6006caa15914e0187e81e26b5723ce9495e444bcb6240160d5c088683f4c01f242f22919c22ea1a66045e4aa2903e0e2433ba932f24ca0d1201665e49941a2499790f95702332dd4e9993ba60623411ba8977ccc5f08b0754112a8a624368a54457148f98222917f0665e40797c1c0d87cb1cea2511835987)))
(br 118
(br 99
(br 169
(k 7 12 0x5eaaea792d1d4114031a6f131bcf023139d04b3b7203dcab7a0ecf2fe2788fa955ddd704253090c358c71b5e18ebf042dd8e65bef41281ee87820375e3a595962746f8dbd8e340f7095bd073c03defc9d552f2d810e6ea02a750c7282419b090868364300fba91b099d1c4822f058129)
(k 7 11 0x861dbd0701252b6048742ade8250c62075065c0933cf0104612e923a79bd033056d0cc336d0918eda1087d8abab7aeb8204ad81e634cef4796d11951e43a430bc3c97948761d97baad849411de78129d8bc6c6d278bde4491e50427b0cccec4e81ebca79310ee4f252aab97ba8aabf0059b5f9897886054181112d))
(k 7 12 0x2e7a484c8a4856ccc05d2f6fd38812f0b77c152674378ef8206c24a5243437d873b4e21052c21b0d02843ef029d998580ae5a5e220ba703c0af4f3a05112d025368f9d6f705241b4441fc179042052d2d81782ea672a0f22224858921e3c97968f39e2989))
(br 121
(br 108
(k 8 12 0xe90c3c126701e1183db45551c506136e28698eb206f24ceb90f19c1e231657c761c1c0421a06818d98e4492acc381c52586b213039501a460352a4204c340db714440be26421e09ce80f2f7024fec4c84c3d2a42b203c292183f25649d0946c612913a70272a08c43e192426decfb305ead687192416fbd679b2beb21e6e08d1b635d1b809706dd8f140246c095f0f12ac8360de7944520fec42a77d1484a8d1b5f130d0b)
(br 105
(k 7 11 0x9903c52fb398a232f85214a083194e9a4a1b8a0612cf01a890131a61a0818e83389a12061b8a0e01883020680d6350908264853ec64d0d03c5110dc819d354232a408c64dc50d0b)
(k 8 11 0x775406c2f040481c74171a048613f1024ce3a0e0d8aa0de0f4889868d0a3c76608824cf32b78ac601f1c07612f865c55b05a29096797a512a8130e0e3a820a13fd23545675c2359564efc50d0e2520697ab250888a716645f1073c256782ca44e24370e8128507ac82900941071d870319c262906f6e820970452415904d09d48d81858f61fd85a1eb2006b39e76298949)))
(br 124
(br 108
(k 7 11 0x843ef40107ca142a89818090d0b5103a909183ef45b826a11d23516d070516199908590eb0f6f86130311003bd0748ecc04d9c6c3407e0f71ed787deba81a76a2812d7e181801a4b5f86077a00fb433e584b4e7b04b5ec6130d2311026b25e836ea4261843c3590860f67b73739442b72f447320a0143f50a8d15f7a232346d8c1b130d0bc1)
(br 96
(k 7 11 0xa405030fb382704230bc098499c0c5132c26ea65862261246520780c01ba9796ad813230077a9e0e2643e44c918b4029ea7e581f03f54a7a5a5e439444f13d95643184d7cc13b704a4e050fd3109f9614f129eca66062217851051114852650369b4a02adc7cc8f03f6be64230ee7f6031b13c10b)
(br 99
(k 8 11 0x134260ce0eb6076f4229e339489707c3f40d88f29685ab7961d6ce5ee1104fbd2f713c463459130c9bd07058442d5b0fd652f03305f2e586d0396cc4091544437f29541d64bd088049794ad998425b8485b2a08330beb5d24201fa5fd3ca2f91861fa03f486cc1d28823c1810a582265f2205546fc112e5e87e83866229f1bc60056775c101fb6e2f43f4741cad052ce66315b00a21331100bca5b814842e6467044bcc1601c176e1d0b56c3f40b1937a2d5b16c4421029255b9f67336563)
(k 6 9 0x108a465908f81091ad89e21110142e6405b2853968205c482d1937a3e1484ad837b38016fbd990700f9515ea78612d1f112f))))
(k 5 7 0x29399f3c0701d8c631c5240c03ac98d9c02b187512acd388c3867c10b213031195))))))
(br 152
(br 169
(br 111
(br 163
(k 7 13 0x4d220c40c7ef2308ecabaa1e5fce60fe55493b608fe82379e249aa79508f27103124ef058a06c3463bedb830895f6dfbc66837a1f9636ed50055bc2a9cbcc07987c9154f52920bf5f41fccff8bf43b1fc83f612187f24b53cfde33413bc9a19eb90714249daa9682d4104513a1c551)
(k 8 12 0x55a151070350a912085562a8898525101e205d5d7d14536c0340dbf411b00d1b416fcf1de7f7a0c9bd8a186c504b46de28628fdd06fdbd44610f211b881e67391968b9ef41af03fa97a92ae46f119ff7b0a9948481fc9fc269204d24edbc06d447fcf9b0fe47fcf6f410a21fa3a8148c2641c501ac2431ae1f9897bd8401bbc0798ffce898d9721f9992624d9bc1e772265c819796f8d2133b1ffd705b12901))
(br 99
(br 155
(k 7 10 0x650dce069e8488fd8360f1a0c8327484d25bcec0fec62a39c89ee083d7310dbcbf1b41cf02a5d3492477ce068557f493d2d015419b1a63f6de0685704265be44c1248c8922a012be236c70d3dbd)
(k 8 13 0x2cd046c4636dbd4400839d6d745d108ba2036a27296a0812529204848c6922de0b721a17584a08de798a30942131b415107352441a219222a3f6218c87a4a3098c7621aaea80d525fcecc7008af8d457307f2aa4b880d452ac68fe8201e668d7bcc6e08de786383cd8359b413451aaa00d61db285541c8b8aa220b140f47eebcec9208776036357c58f5e8a03ec6c06e481b8e7a0d9ff9c63d7a28c66d9184b5e0cb446cff06f405154e71fdfae8aa926295514028c80a3d188427e45153b2d11))
(k 7 12 0xb41e078a8dc19082365107348681fcde7f6362aa8838632f5c704089c427b3be0a44ced5c0daf70452508a505a40c504016f1b288089bdfcec6fb95a6360041ee7eb7f412d1841b0129b1354908c37838230709244d706b1a2e8822969798e611147e36108a868496723c1b0fb0085ac2624689b8a1a5898ad33fd7051133)))
(br 163
(br 111
(k 8 14 0x51168fdd241fbbc8f242854d4248d862552d0315cf27ef52da0fdc7cc032d07ee3e64d09b68aabd0aab7032dd507f1b3baf4b903e37a1fbbff4b6955c49a1de07ef480fde96f700ab7e50156fd2e35e55032d493b17a3135c110a6a0297bde7ee778260a06197626a008b40cbd3f97316f620297bde7ee01f4c8675adec40f1c3f7574107f25b81e39963bef4a36e13570019d02858e3db81f281501bb8030a8fa9680403bdef09a5ad73327419a29089a2681c1f226b71500a1fa3bc0a86151308631a9b70351a1c5)
(br 105
(k 7 12 0x2a81ea3f2992fd10365e029b4832219434650a978059f03fd74fb18a9d96818060b437a25e3206517c8ec0c059902f9032d9f630840a9fa11500d960c12f923cb32dc6084fe6454304be72c17cb0b280b3206c61a028671d048652d9f0c47e3d01828a83e808e86c19c045f30f91d3f0013f4f990c2ca0613e659627c542d1d653d0d2fc5)
(br 99
(br 113
(k 8 13 0x18cf7044d15cb41ab88574f9e8fe76d79896b19d89f67228420e4f9140e729ecc4fc43ad3f687695d3f8c776530477cb0fe7f9775eb297c84f17c82cc9c64cb5c5f20a35c2621e304cbe42dc37f905b6fd276c78a32bac8a3d01dc843ec1c7a1a3081f65e2eb0c989f88622509add5d0402989963b0edc4f4551548c657f07eb9a9951114729ee6445654fbdc505f6454f30c6fcaa228cafecd04a79867129f34e5028aee5e9633b2d2f)
(k 8 13 0xfc5c44c2b8c58f0409b88b4ec2dec4627e2825e804d5248055d2a4b702f280b3a57492f16f52825b226080f8a0bd1b22c5593149d1ca9d63c53f113b8a5e18e345a016340563c5ed31182c649182e363249046c20b04f4413186c4960b0988ea3b43ed8e3660b0839f88ed311e82e98683a83ab80e860125f8aedb10bc0497e28140d9839242608c6760bda62323544d6e1e46c0713c514059f0ae0f6eda00362c6d5558d60807572c86d0100aaa092db12fd1))
(k 6 14 0x3e9d8c87a80c414fe4542c4b4bdda4f8a8c8a22d055b45e9542b8fdc2afea909b6b89625a765e81c6245c103d58878fdc2a7e21167c3f7b1c7413549))))
(br 165
(k 8 12 0x7e5e6603010c91b628c91977030f02a0d19e28e8509045714321045f8a3f90d0047f3a206c1d151fba49a8106848c2a6a14451150cc8e87147ee5601d0abfb6802de2ecbb7f079a083d1bb1d05bc6f3c0822f1d151b12e560218ed4c123015ef0558e84153d41350d4e73a8a996036df96652f027c620b2a658c3715dc0da087eeda6f1b6460990f915a16f0d42a0db5c5510309)
(k 7 12 0x603201b190424d41b4412448376366a1b4136f3c959fb84d880dd89a80cd88d92248b786391733d030060207641493503b63033c8827149193dbd0fcf05e8a969b9450a57a22807d88487b34a298d796ef854d5241fb808037a01194a84b6bc2a6a0aac4778a802510b7bc8e87142dcfbde1ce61b7ef7728a083987f7bd84730bf3de7923af293f7092b53))))
(br 107
(br 187
(br 111
(k 8 14 0x31030c7144290a826a0264b2e09904c40f3c9c1a87f2214bd40c94eba6628ede50f8198888033110b920fdd054250c29a89a268aa208d89f28b70a07a61fb83f77935166133f131edcc520ad81cb838893504c8a16826539685c553112659ae0d8b0a44b153435ec85e76e65bbc09b742e281fb80e7dc5ef6e07ee0f3efb2eb051b7a12f30caa30aba0059b17e96888de0fca824194203286247ee823b81f0401247078229c5130b)
(br 99
(br 169
(k 6 9 0x20c39140c75f8b0e452d18a5ee7282836c55f72346a2e91a0ba6fe1890e08609a8174c097299cf43c2bf1cc2461b144411bcf1a621c916f1c63e2b4c2409e388213d3356f07)
(k 8 11 0x48b48484191cf041650bde35cab61e1051a3516f14f4440ee28d4138512f71dc51a97e838351387f6b707f78a358d3b4ed3aadf1484bf41e5c14c8b14208c71b239e13d6d8eed09e5c1ab080448dd8da6f23c76f10705d9dc50848bda226213cc4124ba7a839e0f1d417aa2495142d8ea7e30a13ae83f10f93a8280bda7a304ed6d0f93a988898260b687eea27503a616f10d564bd435ed154360d9554455369be1f1c2ac6b0482c55b07d3))
(k 7 13 0x60859adb85e0b0fdf4c6ab29202edd2e4c875a6b30607efa61907ee6085839aa481308b185b859641f440211bc4c6c1c2d8f4c02d8c443e00b2163af2884c1f160d740626a1fbe98886ad90d5643f7d30729a48110741d6453ed698d331d641f160e7c1ae78161e0046a623ccb87ee6297ac88dcf18b06de160e448646a0ad21993584f160d4da40415f7d350b0f5)))
(br 177
(br 163
(k 8 13 0x2b0734117818062f31c180376857943f705f24a07a6599049a569260913062b0839ec103131b00a32104260656104ad3e20819abc81fbaea483f76d8302dc92102a24cc055b42f2d13d8392420b6ec146d16938182d032b751061509f332d2f890c8e832d8c26ba9f83026518302c7cac06d27b2b1cf9329a2a118b49f961e43e9fdb296802a7c7ccf53cbccc65a09e4c34d0da83af4c94432acc7f8d4c9f888d05ed4f630b4654f2f0f21e53c53d4423c11303c5)
(k 8 12 0x2646538a0b5040086d042f2d29196048991841092dc50302b124681391010ea1d14a09681804d046c09a094819ae79382c15008641245e525b12149a82a0f95e2a98de1bc6ef40db78086dc500c8b7a3a18e063637e28363a91af4fe49c324d5e44f609bdf4469040c740269e2839e4f054063f717b686a190740dbc6c11e083603e413bbbf04f6d45bc5e8da78831505f7a063f76dc50907))
(br 182
(br 163
(k 7 12 0x15368bc0540f30b1b02b8ada0f061060d87f63a5fa2d30ab185ed313265590bc74562420d32c64200f869963268a81e97a7f329e5f8a661e5078a560156d59b513c8d593c8824f131b07a1e9796887af21c55b5d42f21cf20aa0cf2da34c2bc60ab4c1521994f631e4072cb4ca9154f13c503)
(br 165
(k 8 12 0x18a06a0a87db79aa82f1857555b47c1fcc1b146f23053a71b9aa0a283f73f1e58a561fb856aa82191b41b6283706de460201854c51778a078e1f00c059c0db780f72a819611b155f57c7c0de798a62ad809bf89f8c3b6831b6f010b0466a155d48220da8ea41da919fc820f0c79136d2320dbf149c0dad6bc0fded4478a9e2bcfe457be8586d7c20c54478a10506a1b5872d4fddb4632d61c0336e840304d8e0c6c4cb18acdb026c7320600c2a0b1383c56f09)
(k 6 9 0x15c48d483468752d1ea08198a09fa67a06b602d6515089290b831f0d43d4269e40041252162712528150908a09290b13c52b53)))
(br 165
(k 7 11 0x4a6d7a1e57c9a9b154136a16a069201bcded49121a83ac49e86c75024761f4c0e3408824f41d048185f0935c103fb3301b181b0e818c81eb38257c9b46dec48fe4bc0902331c0d8c24318188c380a876641d330c90fd031920266ca5e7907f2e303a0332660bd9401990363bdc5)
(k 8 12 0x22448c681e7938590a9e9d41ea11a379e19dca2ad375030f10ec1179e98a5603d2f016301e69475653dd12f89294014f53396f232c99153f09f99153d630eabd3f005cb7507f6cb7a7a5f8a6634cd3199f821ed17a297a2f2f53382ff493cb04bd2f0cc13d38d3d1b046acc880297ef28a982232ae99eba8318bcb4250e1798ef412c49a615e722b382b156983379318bcfdd46982854057902427123281565bd2f3dc50311)))))
(br 102
(br 187
(br 111
(br 169
(k 7 12 0x41019de321573c4329154b1af2d3b0325b9dbc9deb7370ef41350a45a77be5fa2f83f721ceebcde552d0057780d894b085a5f10ae20fdedcc3ef4108271cf285be9d2d3baf16682749c45a76208ef7d5432acd04c3749d883bede389660619064d705fc296fc48a65104fd2fe8faa8aa0200d56cc37bf8768955531fbe797c3bc0a07de6e2406c41fbb7876890f3532913)
(k 7 11 0x6e94c29018510e2d112f8c81f304daae222b9ecba135301ca6089823e4b9612b057cd420ba80457250260200894b6c412e6b66ed1b1da0ed9aac38041c570af3a0500962830ab0e18ac4b4efb57435008988818098a2826aed072dcb7b11be0ba610cbd764441044d441a984ef2f3df2d113de388ec836e3bd04f7be1329533f7))
(br 119
(br 156
(k 6 10 0x38b48174aefee28aa6598aee2450702c9eb4922079e18f243615ca6e2aa0e1e15d1422ab8780c441ddc47711630ba571dc7fdc4dc37dbd8ce32207cfeba69190b)
(br 165
(k 7 11 0x33d3604dbea20160d81ac94ebf3d0438e781fd95dc73f7c1bfca0f10e9fd83a079e82aa1d276df7f007663b09f7c6ca20611f7410b876f00e9fd8e2af7a1e098e2765b96437eb0f896f426d8caab7a82063f76d)
(k 7 12 0x3e315f094413103082be2d0ae4b964ae7b3e2b8828a2ccb2827ad213f92913b0748a3d4103cf0f0521631016b494858fdc7c2d00fb495f7cb55415cb403ccb6bf3f7dbc1fcb5c5b41fb8b47b37c822bb89f8d78e32ad227dc624a5154c114b67c01e7838a2ab80cb409b88ae032d5504a5701e78065b36760b40fcf9f16eb206821fb83113036d11)))
(k 8 10 0x4c440c6e0377a0e371903c1a4dc3d64161ba7e541325438c38ed9813119d0441608caac81801d64fec7405a76ae220a02971138300288aceb9d81c4e985a02ac83a0507a8b107a8285b1857048fec7411059505a76169781653120e83d4645e8fac401070972c80e79387a072dd12224ed673c16aa9cade3be08587818ae965b4165c4ec839ec100aba38904893b592d110391)))
(br 177
(br 163
(k 7 13 0x173cf0328991224ac60858827ee6af21ec0b221621f3b0b2b3048a106dcae163f7350008195ce9a60add00a03c6a402f29d9581f680f9289e1f615b0818aae87320c356d4f1cf60898d80f51582f9b0310e062a9e0c81587031fbb680a0ec0cacb5d415cac649f06d5cd40b6856236ab9aa28325e0b47dc1915cd494356d151d)
(k 8 13 0x1c40db4377a3e055b424350e83b03b86822a8900a062b010dc411d0a83f8e80af8d2032e8fe598dc881d572e8ba07924a6a4f9e0549c378d89c3f701849a8bd6d0c8cf0e011d0706a1fb9bb7802520a2bade6d0fdca4240a9b8a59c0ac3a56f42b02a6e07c54a4d4b54c0b4ecacd730482ba6a7d0de020012d67aea0802dec1356e8d86f01002de6a0fe09b813ac276890104a0197584363e01406265d0135b1290b))
(br 163
(k 6 9 0x1b0b2060f474b22a5a04a360e968a97a0c0993c6c018acb5d42f00eb22a3aaa0ae0656019a8aa01d490f060b50e06ea0f4b4a9871d156d)
(k 8 13 0xde3b47c8901290018ff8089b250ff8f949a8148085201350b112560f8a9623e815c9251f3527cf34c2a013be7ee1507c2c1fb8482ab98f85949a837779ec2d058f97e837abc24fdc4c07ee2612531256a605aac9fc8a9381b4261c54741556a7ee018fdc06f40d8195eb53f7090aa3e010b2b17ada0aa27bede1fb9bc2f8d82c81b2b7c0ff9b874b2e2aa3f7bd026df3f72f848016f0b413507))))
(br 97
(k 8 12 0xc6e6da1203fada2573bd031f03b620ac0fb150301b13413c81264826821f6066a4f9e15860849aca8021583a2a30cec826a064eb6004ac09e6d0fb090c560919bdc819a8381ea008c52d0fb0b47cad4c350566a892706ab10549c0c0f2064e82c52b5b01eb060268216bc9a81f210ae288320dc9fb95a98830a938224f2478a099e5040cd41e409e28a882c57509030f8062a8827ee6b72214d41b21012b0751)
(k 7 11 0x1b298443686f04a60c116f2829da05c5031100a220240c1c7464168a42102d3be5050e8c8c1152ba5a233a07220e808f39fc32d27db46d05c5113309c36899d425288ed0670cecb43b6dc5110315))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 6) 279 (0x44002110000000000000000000000000000000, 0x410002001404010000000000000000000000000000) :=
  (br 114
(br 184
(br 162
(br 88
(br 107
(k 8 12 0x8c2013f0a309059f8662b112fd00bbf110c49c025f20599d1c0483e35849f8bf6d9fdac04cc290360231bf0fa029e06c243e014706cc22707404be576b41f008a6064243e017d5d0941f219be8881980866124a1642aba2d854cdf4309983ed9cfe9c088e96ca30c49c3119888bf5d53c90cc11e50fa315d27066b11d3f2f90664a1f05a3dd84e1391cfc239f8a83b2e91cfc74295b3d)
(k 8 13 0x6004cfbc01efac85411c9e661e2c40c2927998e86e218baa607de0cc5d036f93580108fd6861d33ad59142f21ad64cc545c330180617c99acc3c031983329b31d14a1fe08908acf823d0864212995bc83a530781f24305a39bdb80301dbf288023ea4657c636c9e27a38188e1d3bcacceb4bc112383e475901290ae8891c54090fa9828d42364212368f83b5f10ff0f3bdbe0b8acd9476b0197))
(br 90
(k 7 12 0x1591c370f01e7e5d4b80ff8d3f81e53236b170ac3a0d22b6b430e8b86e4b866c21f9f46c5c030b8ebfd8061ba58bd2f9215bbc33018d72e36153b652df87b80beb5521ee9ea1e60176b0f74f57f430b26e0301ee8614a761eed6663a8e0203f4109667e94542337174563d8467e7453274b236174c474df178a82f28df82a5947430327)
(br 92
(br 151
(k 7 11 0x1f527a91b8c4310c8f0c5dad03f4f66c8442b4fa18cdc88d03e4a61fd8d385b6b3d01fabb5a1a184f4153f0ad0c64e30ae5d23c313e6c958c99c239a2b8ec8d3daed6ce97b986e30444f43cd30c8dad5d03)
(k 8 13 0x4708a060d958223a1580c04474cc5603df00c5601bfddd85623f40c46775c238e85da70d044f656d602119fc234f76484ba9918a7222b48d221a12348ad623a0fc840680e44ce121e03443224bb385621338331d1592e427e6028e018ac4e8621ac2059f484feba2a82a97bd69d9988ad87680810adf367401a7532b0e87e4fd181fa74f9d878435b958034f13f9a766695d985603331119))
(br 96
(k 8 12 0x3c0f29c5dac090f83d03dcec7c3c1eae812fa4e958da4d8ac9ea21b3f05c12fe223214c311b0d04a623a52a745459599ac3b5f5ae7c154743270b1a70d4e80da512f4ed60fa8d73623bff48d9de7780f74f73fb5f596603dd3dc477f6ba74ea181f40343ebb31702275ae8fc8b1a76b0d1d010d2046dcac8f661dacfa429cac8f1e275a9cbfe4b8092b23d3c7891b5819089591c3bc25fe443b27d6e0089c23769d2b2391e18010f32881e75e6d8d85995888fa2b23808ce11097fcd5b)
(br 84
(k 7 12 0x2b40b1884e01b109ca75b3fd016b6153f0bdc45ec34010791c011645c1a0ccfcfc8008bac83d5b0d2f733034b2b70623a5307c3c029fe0cc74027e0a9ed742c8b8b6279f0aedd0cdc470780d112c47a1f0f1900d113114c1a069584ad856adb7d54df6b0197012b6048c84b95ad8b72b1911154d207e95862ba1edbd419cd04a435f7a59f279d)
(k 7 10 0x8e1707b8a92dc475b3f2a4b7eb110d7b15cf60790e7cdc138683a3214cdc32ba1382e3286d20c8ba115b09c1890fac7417e623f24e115b9f046de7411c7fcabae0b8163da1a3d484f988e93e864e5b8432ff91f185786278af3464335bec472fed4df81e6232901e67f01555b03))))))
(br 92
(br 158
(k 8 11 0x7f1748c9c01976ec5c21857b2852713e961e19c0c2b4bc281a15cbec8f6668eea1083c2b39d7433df170b062323f9443301a3b389e6290d21a2b8b14c3a0d869892e3f034f4068f22018a6561d0d75e1a1ea39448c2b36da43fb46884cc1f4fef6c1ee035d0cc07be00d1c5306d8dd8b848fe1fcf4ec2b0621a8fb612df47f31bf12c56035512c3fdf86b0d0ae776cc43b3d33005909f92df47a0fb83eec27f315d11)
(br 151
(k 7 10 0x345c0c8ba2c3c7c17073b16f610a916861fe119d40342b176f61056036f152187f8e63d8340d852ed787b85152198a981e078d8623a1587f4f03432741507e8ff1a074214572560aa3f68430ff06c0e91a7803437f315d11)
(k 8 11 0x2b4f8b00c1a162888e2b06c1651333f538c37d84ccfd76c330a82bed37ccdd53c444725c3c610bb2e26998781e1fe0547b10879985845971592e3ea62f2607f810d9d1c7c1fe1e03ff249d91142662f1632431232b142560317532e44b7d228331d09dd72b6131056335714462064b4f11013b4020ff0620f80eed4e2ea60fd3e9607f8ad3b1f170f00c2e538c4ac1d0f4964a2a8bec3d7fb928823bf3f98823bf0c496fe9f660c4fc4361945c56861e82e2b311d331119)))
(br 182
(br 163
(k 8 14 0xcd2e19a382390868ac2c63174272f70ac2bd2a867c3e419b77907a1a0871e3e4f9e82bb74f886851d34540df3f4f4d3305faff919524fcd4d97015272cc642fbf796537344b936848de426d084d5d97068b627a699b18b8b76bd99ae1e259a34e94d0f305487ea349e84219385fd3786efdb6555b066439f19b305c1a9b9a2a43c54214f1e37e27b9c69faab661677fd20f12fc778342b7e9fc69a46156cd0e7486602274f3b42a19ad89d1c555d6303)
(k 7 10 0x310919c043b6c62e23090061e67b338033d237547004031f02a03274b09c01d9ad873ad8187d34343c93401a12e52df40193804c4011f175309c270fd2a82c23ad81fa4e2a3483c54202a3e4ef21395d6ec60660d6127e6869017321c3e0ff3a5a4e94f634d178b))
(br 192
(k 7 9 0x17439272e1384e2a01a2bcbd6e4878c61ea68869387178b01507893a58021192c064e1a25803bb00984c40145175331c17e8a928b21509055d42cc0c345981a580f310c8efc3b59bf8b8c806055e4062e0186806154b270061a1701e243034b0111)
(br 202
(k 8 14 0x10ecc22df8bfe9294d170021a00f103c4ff537b63c5c2c008fd2c01470fdbe3d03fb13b8f17006ba0cb2810eed34fc43270082c4ff534ee3c5ca702c871e2180a38f833318ca9a0f8f5745c3b970ff0f0025607c644e1a064dc078808643c1507893a58622e8fa9c0301a03bb312707c9637cbd4c2450301002b900cbac2620a574b93b1f0f6972dca90f103ed42852ba8b1e2ea60a85c4ba7644a717013247917278b)
(br 212
(k 7 11 0xec0f4ec64bdc1965171da2e23833931e4645c3c2c13a5952792c4ed260681e2064e1621f973b3c8c87931c3a4c0d271e4647cc5d4c0f8b99217278b0341f91481e0780d1c2f91787c312e032f96d9544b91d48788c623091097f4388e4786f209cb12adc868160f8b1d40243e5c1a7a8e5882c5312f621a628712e2901f2f62120b1620f3e987c3173b5b)
(k 7 10 0x3a5b0b70e270881607fa1c3ee52c1589d6c1e56c354c08c2f97f790311310f663508fc8c20b00576a10bfe3ea10f34bee3c44064bec317fbb061312fb8f5379032c20b08d8f7915e5d422218833622e63c7d4cec5c635080f0bd9ed82e0b8089cec5b13a840b9d798b)))))))
(br 180
(br 151
(br 162
(k 8 12 0x421625b21aadca4da49e1e6184046e28c9e2c75c8385692c58406ed2600c259f068d84918358dbc8373a09e7af206ecc9f3b9d2f70f49f589a474a3348ad3a87720623a43b30301a1fe3d0345d1d0bd0c04ef0045c5e00c56692e97c868da6b981d691ac362e9a4742af20e8553a17056b1cd1625ef4a1a760a82b3e0f67c066915862ba1a9a4e93a361d083259f258ad0986135742dceb89185bc39113e1a51ce80c612bcd2f9b)
(k 7 13 0x2a3f67d17043177313c0d730f0ff0540f0775e51230d2cc2e86b18b8c61a4353a2b2ecd8935d232f12dd4288684ad8731706f0c48d6c34961701530353a035d415ad93a0d1b324547cbf40681a2b2f754f14da49d1582e3a15a8c63c9150ff8b))
(br 157
(k 7 11 0x330f0ac74bf41d0ba782a0a9b857389b8780f370bcac7403fc3ccc2cb49661fe6e0b2d20f82a1de70ff3701fe1e669a2f26123361a1a4bcac2b056690d39122d25e3a03b929e4a8310d1d6917012742b973bc910d0ac5e3e27e749f0d1b8798517958e8a70d2467cb3370f00d334d1798c5cbf404978127207eccb2598bc04010d17695b)
(br 169
(br 127
(k 8 13 0x3c81db9879b84553076e61ec6078509b81ec6c22b26073611f00db72b01839db9580d84254c1e10b6436b70ae54509b8cd7f4158cd84564c1a433069fa80f06afb8fed285bb7c97dcfd45f71fdcd0661e530c25fac90de9738f4d07c4e61b218572a0234859cab49d83739021b38f13282b60c78e68c137a5734d334cdc316e59a503cc47875e51034c201392ccb3cd328b215306de9407db90cbb86e6f235c435a3d2f19)
(k 6 9 0xcdb8699501390182e766326e1e960612309079f821309a424642303e31fe4f72edfc57ee61b010d))
(k 8 11 0x723a3984d731c90eb762588b606b922a98b812f3e3f63f26b92781345c7f52e1fe23c5c7dcc1b88b3f26721e0322e1e00459818bc2a321a12a564a9f805341f5880693c119175300c1d330576ea60cc6e1f2614a731186a983a0dd88154f3d51878c87d036c46c0e8c85dcc06d891809c96a2301a5e179198846a212e46632885d532fbb0ec6351c1170ad2248a681bcd489d8a30fb50346907ca984bd89d866faa30f23395b09))))
(br 156
(br 182
(k 7 12 0x235b4714c3e2e21c5c0f160b8461de560306a98b9f84a9bd8c5c36c3e51c1f95235b04d0d23070069517190901fb9c0d6c04d0f921030d07631424dcd14c4d0d6309a06a7ccd8c54036f2334a01a66b6c62f36038c38d167779a03b18189a4fa858c54791779a9a2db18b87981f20b934b60683b18b60f9092311)
(k 8 16 0x1731e5ca2c7c4189143e2e097933d17258781d178b730c76a045262e0bc58fe31a78ade182e1916c2d175f0e0125e604b39880b932d8b813f45c2e4c1f11c0a6bad90f137318b85c781f0d188380f863e22381d8f99ba4c5b631700e1a0f81e232078ad8b8086547c0d3d01ada384d7817090fd263f88f63c7c3d81a9a8e0de94c63d98e4c019f837a58f11e6e7fa9a135ac95a50788c8b85b991805d4c640e120ff4f))
(br 188
(br 162
(br 163
(k 7 9 0x79a58b070c23230809199a054cc3d0da50ac8d1d99862ba274ec2b35cfde694642882a3f3e0e958060d868663b1a07c6f5c1c4d4587d210661a176127c68337d2780317035da9d2b0c40e7d3361d7019b)
(k 7 11 0x9a7927c2e76320d8333b9105c071fd11c06838e9fd2c6cd89f470333b295e66c462f261e4764d5ad281f9328c8e02076799b0f134741c8cdc1f03e1e479303c3e32074841d23d3803b3268b80e9f9083a47a71a43e47178d03c3e1b2c2d68e6e02e6075d43e324ac1e4707c5e4cc901a2c8e8a54ca69e4547ed41c0345d849d05c34740ec88d9691773018b))
(br 170
(k 6 10 0xcb98bd881c4bb9878b1170342eb113c3c64240bc6827cc8b817514d632cc5e171449e278bc689e123200d15635107111923a1426eae27a68b80c63e3936a1118c74541d0f078b)
(br 174
(k 7 12 0x4f170061a018b8ca9823da8a8af4723070198e8bbf8b10d2585c4f288a579171902a2e4f28a6dd8474f1288268abfa7848c20e80e2afe188c31757268159f10838f8807b5510039d80d4d03d28abfa7b18882a268b80a8b89e7e9a08e1f4d13eb4549f1b8783da808874541c038e89a2e06e1e174301c54071d4f103ebe640e8784ca384534544d174f7f8b)
(k 6 12 0xd0b8150d0b8c84a98c631811de49f36c604919fa683d172288c0401f188f66de45e940f84918c888220758d9c0358ed51408b1aa82163338a10f9092307))))
(br 192
(br 162
(br 175
(br 88
(k 7 10 0x680d27038d81e1d07434f40e90cf456acacc6d7cc3981d337f190ae4415cb9196a018ac66fe22ea218f43fd68d821a5dfd9c432301472dd2e5286875288694f8c4b919294a3fdb301bc615b94966c1b0511553e32ffc9)
(k 7 11 0x8ba843234711c5303a90460214c0c53bc86d492e0cdfc3497075656f4257815cbba94c02fe5f5a0e0a88e0d1f8fe86ce1f80286461b25e1a031b28d6b97cec8938b70567e9406d285be682b4afedf2077ac0715c32dc070de93b11a1d070edde5607874ccbc0e87a86fe5b874c9bb2dc01068741c074e9dbfb319))
(k 8 14 0x7f374303a03ee3436ec6e3600d0e9fb3a381e60dcfc86464e01f21b760e9843cc45441102ac9452e66c019550dcc9c3fc0dcfd1c0ea6c59364f867363200c1a9f0f3057bea727c57420ce7e366c1c45d40e8fe82f16228887d1d2705622ea4a8663a01e5c0cd47d2070d4d25e843300d2c0ed386d981381eed268b0f307d5cc465f7e4b81da1590ec039dd38684e1392864331d2f9bc906efa930dd0c27094ac0d1d8b0372e268076627ac6b9a4c431f98861da137674701))
(br 170
(k 6 10 0xc34031701ac2154b270242597a966c01868068a821dadd8183b784e11a061a0f36c62203afa2e078385e0f0b8080d2f245922a17278b)
(br 174
(k 7 13 0xd00c5c2412cdc3c00a38b59911846b5030d090709f071501a9a010381812da9fd34022e01e7c0a79a1a1e67f31818063301a9a0163175f9025153f0089646acc0c64153b40c1518d66061a0f76298030d151660632010c70d030a8384888096d4c9074701a0e222a005fc19bf88ad43c10dfd346f01178b)
(k 8 16 0x4b07988dd49c170c819c9009184a980a8e87e86f0fd0c938240e8a823dab181b38374703701a38a6960d0f9034f49c12460e2680a81a683613934542f42004574d332f9b01c7913403a7881f23d7f779159ba500d1501b76060e6f01c9a057250adff4827e98d6f9340c06938045c5701d7407332f9b6309b3f139282e3181808430300514bb042c64f88434f4541c3cc0f918803760081d0acd93821030681b3e1d076312e33950c81c0701092311))))
(br 182
(br 158
(k 6 8 0x1e205e1c3e8b858798072381934072fcd0bd66556d918db093e8224712c5c738891c0e1c33a798460fd034211fa8188df82111550763)
(k 8 11 0x142d257bf170102f7e4e0c62f7edb4d01a22b6c5d344ea6114030ba06c64e00ecc5e337e00766a14deba3405d5e1c8ac71e03cd1c1597e897a101a3806229980663a13f5bf0c70e6698d1f6d34442a8458c08b188e0d13c1c784717e8a8210d0b4d03cc590340c9a08444cf4206809213381d982fd0f32fcd024670e89c3f41d27c542f108682fed021333f50d03116309c6e1d0684efa970378e13435840d874fc04845981a0c01a10923bf07))
(k 8 12 0x7d63170b08f325c8257f10976c9e28e5e0f4bc2fdb047c30f73b03d214799af0901a7608a2c0e11c2e76b60b9161125008c6b69e2038173b5bafc311611570b1018ba9801178b00ce90d114d11cc730868385882ee4340a8ec586703470014f14d00c3c43b59d3c58c5d6e661c076624e07630058683dc84e628b0c45f60058e1c5e640922c448b0235a320ae2c045c21c587f7d07bdc93a1531272f012048bd881e808bc58154b0c41ee5e188045c435527730ff)))))))
(br 118
(br 117
(br 151
(k 7 12 0x1a050114b36410142af2da724c8822a862b91f94c97b7871cd8ee016f2f14a5e03894f0ff0fc02ddc58118424ade65d0d136368b1501afa1e3e398e66f22664bc3fca61743425014072cf20064c018b413929)
(br 163
(br 184
(k 7 10 0x13e052780fc82c08cb054f6330c05c16a6044faa43edf955956c00d2b2c14e5040cdb85401808cdcb054f16c0a02809cbc85615ab806570347e4f200984530097995ad93e6c958c856278bbca570025e603fc034a9e57c62342ba5e30af35e4310acbdc2b0cdb9b257b91f9052f)
(k 7 11 0xa0680c01a787e414d90029e0e368029e0a565e0abbc6d05790069e00a724f0179d70160a4f8434f05190bd0082a79b5e5131a0565e1fe00a793e056d27c0a0f002562795414bc4117bd8b19603d98cc7283e48680c01c34bc071505b17c869981d38072f0a80cbd2d87cf8574104f655904a6557153317182262f03fe041501a7b2c03fcbdbc0ff5ec082e154f1f90563))
(br 155
(k 8 11 0x2240d0185b12421717b1a179683e224b42cfc60ba85a3f3e320f65aea1ec032f2d0b0735ee08fa5a178e07d3f2d750fcf82954872ca822eb62f58c59c701818e06ed9d7b3e0e2ecb42d0a57a4096d197a2d47102c918cfef705d4399e80fcc09e968fb72671762c3fc2911a7e5a148423f67d5d032020ff1088303461f8a422634fcb51c8d04de4c782160731a63670f2262fbd0705)
(br 147
(k 7 12 0x2359cdf1f4874e5a0a1990c330d0db162d151f006b625d6c033f2101e4bcfcb56e9c10cbcb42b97c5958afbd03f15d578cbcb42adee082b97aa8570f9158b0812f3bb1b40316720aea063a70d176720ace0014f3697828792b15bd0702115933b81c44f78561a021dc341df04fdd4860b584ea46a1c08392d0a45a3f67701050b)
(k 7 11 0xa77815e414e725aa60700571c2b78a443029685a2cbc0753a7c074ff02b3ec95d01cfc0685a2a820b71652086a6d6192d2f2b1f015f387c542b018b172033c95865195addc0a6e4b56c7701415317)))))
(br 105
(br 147
(br 162
(k 7 11 0xaab8095b2b4141d4159c050900905df014f0cd4682b3b68020342477d380ad843090673f21d38082969d87beb14e2d5bb329fbc0b008da01d705790953a8062c0d07fb1a0aceda014bb0d0b036252b348480a0d672900aea011fc440d0031a0ace2cc01a9d94346c0501094f09f04a1f78c309151976681050240582dd84b4e1a77814efdf3bc250da7012d4d)
(k 8 13 0xfcb401290aa22b3825df040d85402520a968890091e1b00a6948538041ff21c7b9a69687927823e09b865a0555c06b9a68020d0509a1d93434143ca426b9812b9a6948c657268164c0688665df040526c08580313c1d78c069e0a5a7e26c077a3c9680f95709f1a060a4d8f0425a5701983320552a7e7783442658281a7bb888c1090f80f9080c1f733b3fd0afc91f37982462d023093b0f894e18092307d410bc98ebc1f55bd378125332b6002766d4c8050318c033b154fbd07))
(br 127
(br 163
(k 7 12 0x13a0ed8c544eb086c863c932c62aee0fc07ae570d90c040b47e411e0ccb182d08e66bc339f9f4e4ed6c009e8e34f0f92340c003364687ca78f9bc8ed719e95c0f9ab87c82d0f9390ce7206760a3681579054ecb46d3bcc8020081f24300be83b671b00af20580a0dcb32df8d90d3b612d390610d9f96a658302003b24e9f8965dccb0e5018f3e3054f4d)
(k 7 11 0xf6d60fa68581680f1c2c12128b47d6404ad86802849758414ad8682d134544d8f2dae85b593f1f0b2053b274b2278fe815345913c14fc9d15a1a04062c218f83b2d0b47c1fed60a472ca4c8521f65630e41f1cb29dad807ccec3dc2c1fe390503d2d1ecc267290b0b53219ca4650c386765ac1731f183321fe004ceda339480d2cbe81feba33b283e673b2d394d0f))
(br 107
(br 163
(k 7 11 0x2d84fbbcc80281c6b2d3e249901e04030541ccb0182a7b182316ad8145b03c58060a838060a9e0282b073354a0a9e00c143d5b2d393b16d320367e5a9960c081dcdb687d050d9963bb2b0865beb0ed852b5cfc547d5b0be46cecb4e4005840bd246b0512060ee5b121c82e59967b1582d7765154f4d)
(k 7 11 0x1857e5769a720702d394d0b162393b02c25394d8b0b4724b81cb60a8e5362c7c1961fa05946d34e4076c25a72b61c87202076725ab7164088931e340c3b268ac540114a36014d394f070903e3d2d1745b21329482282455340b020b6522d969d867290760a5b2d4d390f))
(k 7 11 0xe50202bbc154b8f80597018b00c13454162c00b3e7736014ec02cb8cb059f4d4f01416c540a773e5a7205534197bd3a04a7c55340c0307e5a4f35f2d341604440500ece16c421252194529a0296cecb67c055340a0e56c0a0243ee6394d2d00a9a6503b9b2f47acab642533f1601c0ac6608150ff994d810f))))
(br 111
(br 92
(br 184
(br 163
(k 7 11 0x9e38cae6bd90d64abaee4e895972c7642486021f4625711c63c7b6109f8315d03031610d39c62092510c04e56c1c848864e98d2843189cec8c816310c45faae15c16420a95d3cfc66859be9d3103003be0589ab77d18dd94a2182c627de39d3905)
(br 157
(k 6 10 0x208020a0d34a852ead80d2ee5a680b0902c0414fcc2be180a2dc28025d02ebf18521f915b2e1fab8e14edaef46be182f31f8abe699aa5792149a73ad814572e9d40b0501e39d)
(k 7 12 0x7e024026210806128c4a4251d6c4310c242521858976c80ad9573f3010fcb3311b47c4be48bdc4ddf25e9c42b64bc49b7653974668fc87fc7af3a032a720b84ec28244ea7ba1809c81f00ca834099d0b0043fec41f8dc862b638e15dc66eb82ed61c8fc4065ef78c87d148b9de03313bce56c24771f2046242b645c365fd4edf3f315c9ee779d390153)))
(br 180
(k 7 14 0x10c1766d7a3e188fa3112b24023787ca384ad84a01498ea9323006c41cd926277849290c3e8c7bc5709813d75d9d24c144eb9a180939c8b624ebc176105d6c247305c395b09015300d01b105d4c2c15e7404b95b2dc01b927024aa04e017ffcb04e0109a54281f150e80574090081f201e305bb03e452f180cecd84e0149c1d0280dd8021f99d731c6050edae4c555bbd8b)
(br 192
(k 7 11 0x57064031167fc60a57110060219003b2aea60ae3f226024543b862a8aada53074a3056c80f183de8220062c3dc0610c440d219382403621fe26c9c0500fb2054588ba9b249ae814864e80175c1f66ec4442816ec5773cec580881012bcbf012300f4e12dd9d2360d807d90fb77a4c066c03ba89402533643ec4329f78a601937f0939)
(k 7 13 0x48aa4613622aa1fe14c190b0078f6ef403fe377095b1b68e0b081128078e6c3101881e3db09110fc0095c5c31e3db01a9886011883de90213ac4c43fdbcbd00ff8b119cdf845b7d88ce41f8c42485530c41c058bbddb2f516aa7180f8619aa59b11031d90127397922ca50024f4ead3901c1f8bbd3b6d))))
(br 96
(br 162
(k 7 11 0x2986c24b3029674e09ce808598d894a61227043ef4e875a392dba68142c053ffa9c0d96c4e7404a40634baf36188043121dd8024714c980286c4cc405017327015d613806762db4598c81114c26dd342dd9811048c94a9521a6816095bb71d36e0b76002b766b7a700a2dd9f1b342dcf8b76eca26801048faade183e0c81f9e905b7a59d2d)
(k 7 14 0x53b70076e0b56c570d660a43e003c3af231680ae1d79484ad82a0e018122d0187c54440b70d340a168e027d37a07c54e90b0053c4ea6816b7865a77adc01852dc0a8a1954a028f989b865fa4f0243e262a04d340089828594c582a02500b9948b5342c2d11275ae0556e529a275317))
(br 100
(br 152
(k 5 9 0xe16e580276c06f40122ab702859f80581ac4340f717012da9)
(k 8 11 0x3161652024a60b194d6cb8b290a60d2d3fdaf03fc01068d62dc025a7fa2ea65b015a5358ff4b4368940b6907fc9804a62dcc0ff3683b03e2e8b58d48081d8b8482c1d988181231b15b2d02ea60042c07fa6805cd5f16194233baf5b29c309ca553ab4ec32b0d340a659940a32ad84823c9a681465079ad56c0316005a41fe4e5229a74025bb0d664e82a1aca02a43a7c33b4d16ebb3b27e9401cb0501104db8133f4a0097fc35bd69d82a888582262034a62e12162c27f0d01655b2d39))
(br 84
(br 97
(k 7 10 0x507c522dcb0180e08823b208829880e0881c151c540037a0e8f0a59a55621f024445c8076430ca434070aa62e5e80529cb00ff551361c280fe1ae8120a2b1614d1652598154e59d68220ff008277d3cb32cc0b7633765674e1283ea602808ae050ffdf2d39)
(k 7 10 0x15d7072b70a1621fcb02c5c16d29c96239850d691cb6e1700b2f90fd0a86829ad81edc0397cb0c36140c0241c54620b05a0184ad813bd0702606220a45a850d0a44c2d1c0a8690b6e0acf8bd0f72b8125227165b80207fa79cada260696e5b5a09c221fe0101ff3eb72ddf3905))
(br 60
(k 7 11 0x1a16460ff01bd25a02a434bb9948179d14e5cb70c04918123a5ce2ca44c4e92ea63b80444b439c581a97532905a110d1922b16458440db1170ff4f07e120062cb50b0ff115165315c062200b1e658060504f4b98b10d1b00a8e170f7bf0b2d81)
(br 78
(k 6 10 0x13c52003769e732f6613c5214801bb4f39b30032eba278e94f39850d13d0214812012d003f4fc54bd2029e29bb3905)
(k 8 12 0x124782016de128b291309d8502c14b40491e0c080d2565c240122c5807fc584414542c65c019d0ff170340d8501fa1a0a069e117b6da0580b053f5002fe02b09a76cb445e48b43fc5ba9be42ce93bce0259802598fa9f88028e4ed284a796e1680674ba1de12b64e8097404da88c5b0096d99660a3ea0281e60082c8e7694a4e40290bb3690a85314c2416070a1a13cb4522789e298b13c53ae720989e39949cd28298b09e0d804e25212720b859d65)))))))
(br 99
(br 107
(br 100
(k 6 9 0x1c138a90e19d8531c94801212dcb0a45a09cb6520a476b65b8681134276d16c4e520553401fb524ff8fb3b5b2d3965)
(br 95
(k 6 8 0x750e41c33634ed643a81d3418cf444ec546318c3f407ea6aa7943197a1fa0e110470634c44d18d5226268ec3b63212a4130e4b4ec548dfc62681c18d0b)
(br 85
(k 6 9 0x5354809868919ac38d2c41653653b5b06a261da786a1631848380bd887f9627253058206a7a6345bc3076642db98a69e184a49e728165094d)
(k 8 12 0xc81c0c979b341f18af443ae0b56cbd06f9b7114f0ff49f392da98d3b0440ed3ef41cb6c60394c1b304ef36538858c5b8d112344216659523b8d081e9a90572c84b534c32dc3785ad8b787320b3871a210644e368397c9d80ec68381bb118938b109058ad09290ecb56cbc589c8723e03fc73622d98939622d988312d151119497e90098dddd89f8862b6038e8391f0e82da39e908a8481216a347c17e516c0915210b4d5d))))
(br 147
(k 7 13 0x7913050b70a2da7f9285a02004e0d1ba826160a4203813052d8b63e0158c1ef4770280ef9415d40531077751882ddeb8421dc87b42105631108418c844c142c0951e77111ca687297863ae220a30dd56cb426ae994026b6bb8603b6bc8129fa689c130507639a684cf441255b210915)
(br 127
(k 6 9 0x18cd713099eb32bba68c6eb32b055c05c691aaec10511004571f02d61574500401458553)
(k 8 13 0x1d3b4440a93cda29949380e03b680a9e2e8014f2e8ec14b444bc1880097d81de4050a9dcd888791d829049c078483b2eb9836124e520033621dd82a122202494024303fc020edcd0c149d3c03e7d3432cf98604412b6cb6ef207a22b60501464ec028643c4f38c46f1ceae8ec44bcb4e4048140e0b6a5822f190f01cba274afc60a02a31050917596650312fb228aa76a4054f2d4d01cba37c5e6f8bc578c158c07411181))))
(k 8 12 0x31ab8881c084f424e40aee616ee04a7a1212859183e0b15eb6053dbdc100f921af03e47aea012b68bc91f021093d3904a4210ab8142ca447c596c2f55c453c052d9789a07b3eea1e84ade18122d93e4a7a725a1da5d1f8b00b7a223267c0a0e257ac2d3d396d150420a458a872322da2c1ec29ef2f1905ed25d0a4133f3a724e0292db0485d4010b050af0294bc80aea39042f6050b1547a3)))))
(br 90
(br 117
(br 151
(br 162
(k 7 11 0x933529a8811515c87f80a19d260a6e025b8146707f2454b70280fd8fca09e45694513b815792dc2fb9b8aa0d2da81a8d9882a3e24c6c9305588091b681e0519c622a24c37b901828094861299656e822dd042abf20599f7d0f028057d128a8882de95e4ac6e02ada3e1877c043f8ac1f7d150ff41352d)
(br 170
(k 7 12 0x154b49e5e7e20f2c81b879f8884411b9ab082f14c5c29168522db90f4131c1e14ca49ebfa076e0780c146485e0992aa87985513b5055251115544b417d281f95a9a8985a2f0188a7c49ce738185a223105a1e168fc59ce8b0881d4401e48b41ec26a6648381b787d2d114f15)
(k 7 11 0x309182afe82220541e3e27d04058911c0c12d395889782308c3ecbd4079fba80a018be24250061f6637515114f09e1e03ec547d0f1f02389015329054157508c2a2e4c91681804add54c0c4b4ac17c48a60604a0fb312d154f1100196442de5ab687c8a8e70422a3f6616d230445c98484c75900d4dbc15528614f7236d550751)))
(br 165
(br 119
(k 6 10 0x541f391721fe20c387827ae61554084dee48c4f0fbd0477214404098dd5c3701908265772de810b00c168d0bd6b165e45473160a80d1a0580c9f157903d121470d127915576311)
(k 8 14 0x14150676d15371f08d35e7f1d642a0a959020ae2c2bbb2f08d4f578a7ccc56724090286010b0378e3c6998e56be3e98182b2bb1e2cc62a0a2218e39a75917a9345a14ac0fae95c0b2137151441b91809660185564029e19ce4631b91b68031bb38518d0b81054721405e4b1c84873380fadda7de844dc87f8279b55f261c0ab68de1f77b173e03fd7a138b699020899c681fe13294c20311a786fda9bd9c4702c60a2e43fc36e4c3992024388c2c10b66e5024f0ae054f369cb386f2f07ebcc94fbd370f))
(br 95
(br 163
(k 7 11 0x1d4be22b2f71e2c0aa38df528aa78acb415057040aba82d1c310595875331d43f22a0ae0816573f3362c87220634c617062bb707306004e416577207facc4f8902caf4c1534c4cc61f88b275872070467478d03)
(k 7 12 0x45c0b22aeb160da81376704f376700cb404e415f7a9304ddf05d47b04c398db32ca185116a4c3387b80d0e36046f16819e343de047ecee02168e3274cb5b90b4e42ecfef45a3253c6d0b57ecc94f3f00c5ba81328cbde2cc1670ff052da94af41ff32131ce6eb717b1a1ee03810b42d408fd808818704c13c123606f409eb97dca4812d3f0b0f))
(br 179
(k 8 13 0xf6663be4858e51d4e1080f1210425a573f15903f67e22135cd7df0812d1cc688eae7e2b2662e0ce33b090fbce51602c46ee6c8ba9867e70e51c0f18d084211f0b62c0ff811c80b230beb8fd879b8858b35cba44c282d773f110a2e1108c0f1218b96eca9886b10dc778505d925aa673881a96bc290c2c64d8c5886890188f795807eef54c22de4f044725a1693c3c4364de2c22c20411fb159cc58fa2b0b0ac062236168a6098e60c018995eb8291f102b4f72d396b432c5162d14c03114f8935)
(br 186
(k 7 12 0xafbd0fb5e160580dcadac1fb01c2de8b41f89583f1376bb953170afb52bef4af184e4b54c7c671c8b203edd4842d1c15018255901d3a7c590f25e63104c6ae2a2e02c05eba9db8546bc480fbcac2b4698c0b00e241440f1c1657ae18e0c6389573511)
(k 8 12 0x370b08e1b85c7c562c0b08c89158a26e163e06ad9b937175300b2b530acd42b1e4b409e5e3b26ac62a221a83f3e0848d3f11721e7ccc2e58cd60c09cfc484093d843fc3e0c36b8621f9e042cdc3c390fa16a64582c4300b5d7d03fdaee54c5c648ac36b08b8a839158d79d4c03fc5456350d45e2cbd11a9811a9969cb58f8758b056ea7203f16157151b82a56429ac0fb75210b4793))))))
(br 111
(br 157
(br 82
(br 162
(k 7 9 0x220ea22ec6c4d51011d402df9660297d68087981203e41d46d40509c2402fe324142887c8ea1fc94d05e051d0115413dc1eceb43c8a8146da887c86d36d5b4015da8f262707dc2ed7df5c9a36052c52a050f30129)
(br 178
(k 6 9 0xbeb9d44aa41f01feaa3a017cf3a898f0899d109282f551d01570022f55005141607c3fcda2a0e05e6a3bb2a9781222888a88e010b05)
(br 182
(k 7 12 0x32454c4443e0b08eea0b93063760eaa812162785ea52058f928081155058380583edb040587ec9525012901cbb05eb364a029e0387c1f1707c9407452e41f0087b83f68a171e1e62e42c03e4c444450b8f01d319d0755c05cea68160a020545e550ff27045767680514aa048583b78470b0f8239485c98550ff3a87c9c76a286f0913eec3e41f5caa88e1f0b07b5)
(k 7 11 0x1f70161092d28d8088f0b0fbda82547094049506c9c5887b808f89d8f028051f70d808587988f162360216de521bc9c2927808ef1bcbc9c4f3780928e70887c8e70fb68271f2903b36b5079a7e48a81d011723cb9b52e40f7016f0b01c0d4956a6f290de07c8fc6d79d0c9c05449fc218143a5ee070f31fc070f36f01550ff))))
(br 127
(k 7 11 0x7cb4722187f853a14b4536f2fbd0168e29bb47c0ff1d1cf3a4a874de3d5c8707dcfc8749b7854a88e4b53dc6d1483e935121c1f73f1463cb73404a78110fc7a88421d03f267e20bb5a51ce4721c3843874f1cbfa68430ff0f938ef4310c942f50901fa6205ef3bceae3a15c772429ccfb43485f781fa571d4701)
(br 92
(k 7 12 0x36cab7a7f6d03fdbc27005a59b0143cc04a4a53f852890019b292a9bc3fcfee215cb407370120107890cbd6e486d18bf81c02a780e0f121012c4ed0a83d388829250b47c3a1f891c3ad67788562108e80ff4f752af5ac04368a8741c299f881e6778a67e25b121680252550ff2741)
(br 162
(k 8 12 0x410a0df82210e4a681f1b08e82110f90080ffb703e420ff9fc9a50a2c907d553dc0fed836f255a5b5104414d02102cfadf2409cbc4275f7b741a504f4b6a1385cd6cb808799481fa00889920088d289759a88044540a1f23a8da6d2da8512de9459cbd6e480fd00f675b2e021e60882212017f4f1041109d06fcdb4d0b5517f30836e1d96b672e9ef5a0841ff3e2d49ede942d43fc9c56cb8087982507fda81fe01117f2d)
(br 62
(k 7 9 0x479303fc9c23a8808872fc2747879a8e6e586a1ad7802862bcb4021e20080282119504e824a88dba280215287de8e01d06dc2c5ea0822ae288a39a2889f6a27896d2864c3a385a3be1d3c45fd342787c3a1fe03f6b0ec96d0121fb50583cdaa38f2221f2a20e0f8c951472715)
(br 152
(k 5 6 0x43af45e88c796e04547348711416a21e60e02c3f4221280f351459701)
(k 8 12 0xb43968df22482d64bd48a8070fd2137c0a76b592e42e37a0e80f9154714a2a0efa5891542db81565e685d152cd52435b2f92438030a01c740747150fd00400c3e58050fd1fd3477a681fe0b4a03dba5c54453c8977802420b09b920a88a4c08da8243a0e128830a238a93db8012517b1e0703cc051408828b56d07f838acb84e13928214111e070f37108a2810d280f9a1fa5281c4489192bee0fa7f94a353247cfc5be1fe2683f1e072171159f51)))))))
(br 162
(br 184
(br 190
(k 7 10 0x44160a5849e0942461128590a69f84312a387e4c08928610925cc23ea6ee189da36055f462da1842494a63f88f7e4f91c7c62864e15c66c2431540b4980a1f207b8dbb6bf4347d70a612238e8d6ee2e11ecc476b02cb8434700a5ee3fe02cfb8bfe2ff814d65ee29d6cb8a52f7053972f73a47e20503add72f01)
(br 214
(k 6 10 0xa62e1dc94445314c5c3f72189444240ba980a5bae42ec2351f50c9c3b9281f2272740ac2fa221fe588445e21822ee2e4b8170f7434701)
(br 70
(k 6 8 0x440210c3dc4300879e181f931fc82a0503cd0c9c3f902884051fc87f88cf80ff052680fd03cc457dcd6f21fc81fe4e836e0866907f938fe50401112f)
(br 58
(k 8 11 0x26c2f4dbb81f610453c2530bbafe877610882f270bc04008b845347d401369843f93b88cd8d817add840108e021f5121c904d1f51b3b89e4d83e27bf61511704f5f9347d46c109283eac2ee0fefc015527a888bf985517154441f0084a7d112103e4e2a8431708eda88b72f117802aaeec2045f4ee1fe9ee10c4d611f04a4205e4c7f2c216044860881f286aa4e1fe086610ff550852f4be492e0a24cfa4361474f010f3)
(k 7 12 0x4a4e0014fb31f52ccd7ef3b1b05eb35783f6b7e59aa8bf014f510bc17f794ceddc5bb58d6b56da680bb5eb8120b07fdb9d87e2eb01fe4f6e07e4c0ff0197002420ffd7b325c2200994016b412f4f702c10d1c2c3f2610cb3b52a87f9382fcb5985f922183ad97390d851cd705010f3ad)))))
(br 175
(k 8 11 0x99b60389a881fc89a88831377b526c77af0a60e03b59df6c8e04008885c9f5b80222008bd2801051fc8a62500802369a2614c8e261340b92095346e96d407dd289753c90a6062194dfd41ad2da898a62e218940222fe025154d02e484d2c4a7aec21d2192e0a02469e003ae2e09c028217a5053b70aa68144cb709e940aa68144e276a1d51caf308c21f2a6129380a0fe6c171f561012329)
(br 163
(k 7 13 0x7513bc082f014f2dc7f22de95347d1882b680f311c094a36cc20246da3b43e41fe3642f431301cfa0a029e013011b04d61cd07e163113510048e041897ea2c23e87f80161230951f008c5841ff4a005f44a80d881d02809889b687d01c3e5d4129f5dc9d1303e4fa0a029f37ae0057513055a5b50ff6d0df05754fd3)
(k 8 13 0x4303cee43fc5890c8c02e3fa350f36104d0c0b26029e05ee40fae43ff241883fc023fe0f8045c0f90d806e40ffc9a509327b8987f82a3f6a0c90fdb0c98f8131b31014349784f644989d88091b681e61264a46361890f24052c43605a51637249828798b126e4d848c04a418447b50c20336a200a20f5d866c048e0414dae29a6c98b96e210ea42ee2542a1f63092c99260a8e17887ae49898c23749918690535c5c412f12bae05139b01290b))))
(br 152
(br 163
(br 184
(k 7 12 0xea0f31185e030c3ae160a12e76a9ad6680bb71552f9a0a005bf0b0f311a6c783e8c75d2e0a020a85c3b27954bc008b9553dc2f7485fa0bd04064bde008b9573447afe876a91f507d12afef4d7de800c7d6a4775e46ee3f9)
(k 8 12 0x43fc012abb8975b80c14971882d3402898bd3e0182edd2e0ea24b80605db82de80177144ee9ee062060283a8e68ee00cc40ea2260080236c3e4160ea21e63a8048c17a9f406f41549e021fe0c21662059f84e8144cc4040f92a8750f9230c20a160ea2639847385c78fa037b37ae3b8ee016f00ea23b84b81a682a0ea2df9a02edeee029dc0e015113002a257bb9187d01bd09))
(k 8 11 0x3cc0461008487f8450772f53ec28b8082e02ec2ee23012d0dc28a29ae2d17193de018b91bb8fe4170c25eae71f918084a98970ada8ee378a615b551132dd2ee503a1f2013307d40f9db5123070b70a8491815472d04dae0a0dc5cb517a86e288b534540a8f1e3f90a28e08d6aa2120e007d93709614cd9b04a880f74703882cd87bebde80f3611797a589ec3cc5523d70430f747172d010b))
(br 147
(k 8 13 0x12ba82408e4f0c1bc85dc3f5982898596e00c549cb701828ea096f654160cfb40b0182ddeb813a88aaf401854961c770bd30472a108a875211d5b5dc95018284810c7c629a02c4a9a7e1d4c49d4476895dcbc03178ea4a8ccc3152525414fc750cc95dc2500dd49d3cb4440bfb4ed431b65e037a10c0c2a234381109df8265e10812262a230f90580544045440c64de8a851ed0091a780487c86107ddee48a99201438120151236d07)
(br 127
(br 163
(k 7 11 0xee9e9a3f900c17aa19f401319d198772787f8957713c06f40f8054c16331843a0131519bd712aee3f913c04240549c9a5fa3f70ec7f35e54804313bcbf49c778873535440112f523b4856e9aee9e3595c6be500ff2f157cd0fe4bcc3f9970e717e929f401437f9a72f2d)
(k 7 13 0x12c104c134b7b6c42c01005dc28c78042f773715e523735809a6b5ca5e64c27808030a17804d600ab9b8ae7935e14af6b93bd09d00e175ddc0fb9484ab6cdad4136f51254069e9a2892e6b9f6153c042430817721f93152778136e9a9e0fc6e4971f0c2ba4b9f8b583e37b0eb97bb8a203c5dd3c04b4219682d030ff2753))
(k 8 13 0x26022d1bc3fc11b5c246b91808516f02452460048cb49d4cbd118469e074dd92230043a82074530951136f070ee04a889826da6b9453c012d11016918f8054c3694c241c2d14c025ea00a5b96ae2f11007ee15541891968080fe40dbc3f9b5450048c254c1f014bbd9012dc2a005bd0409e062b5a5c96e150313b50db030f90091848382f250048c05038bc014bd40f8e2fd7bb00f7e638bcfec0081d3de407750902a9a572cc3171050380e5775d30065ea054429a053f1d45ea31012d115197))))))
(br 108
(br 152
(br 147
(k 6 12 0x11809c8004875cdc084bdccd6e0a16004d6da9c82d449319cdcaf0911e770e03a8fd908758f6a6198fbea99b7f72147521db512307)
(k 8 12 0x1140ce3cc7f65d21070c68d07b718e7c0841ccf5c1143fd0e0543fe4c671183cf8078aba28460e6e0460f2eb74f828789d390794c0087f8030f1634845d70048a26ae163b811988268ac6ae0c76e8b3e220884c03edd04091335c39092327c4484130079aa87f82aa204cbc48d8c455c1cd40ab261fe1e39e1e2c3122845974fadc140ab1825dc4526ce404441307990e1e22c12262a0dd9c127227d8dae3723071d))
(br 162
(k 7 12 0x3cb83a6708421571a93e0a2228807519f2707c02111399d1f341aad55c1d1a8395a4e2611e4c11c3a6ece0e0765c26020570c31b730cd73e069d79dbb00f7f26d31327236d08b011322c7400918780bd71720b2607988c051c1283cc473eb702a46b5132729)
(br 147
(k 7 11 0x142c02859491e327b43ff6d07bd00962c1eaedf0e059497a2302c11c38177b1eae0843d0e6d07afc302c6d478040f7a05948996a750589c058799b4de0205c782a0a9382a21055b41444324ce231f08c78460b82008b213e4e1f2422a0b1f5b6010464213156d0751)
(k 7 10 0x27c0a2215c0700f76094505115101e65204414350e8426d87db43c1ef41501cd403879b97a4383fdbe7f0c1d01107350ae0e3b6e01c3e6a01c547422229da1507279f5102a4e182ae4f8daae0e2a3a162690ff27074422e4843fc5505a881e18e3a7f65d156d0735138b))))
(br 113
(br 99
(br 147
(k 8 14 0x4085a8992909c8487b72a3f0c06f6a25169f9dc3ec1d47f925133f09210b1a67b9f1d40257f90fb769fe19687f97592849088810888b43f4c60882f5e50913050da620bc0fbc3312d02612149b62f53f96a19c938215104f7521636982c2ecf43ec6dc93a9766d79bd010b79b43e5449c0fcc1f642a263992144844c3ed3c3a90c080f9639799929e20986993ff1e4ad99b50461f2a242328a24279136d0907)
(k 8 12 0x95143d773b4fc844407c83f0490ba859c731c85e4441c34c441c03fdbc1237044b49cbcc402a5c079f110a49c25c7c9e0e0b0caad264f73ece4e6e13811cd0a79226a5d9c4d117f05f4e10a6a5c8c05138531fc843ec1c4d3c2408cf8147f203f494621290e7c08f3824a343b7272d3906e3a046131d070902c093f0281c3c31318b44fb18245aee048b4fc2d18a7c147f218d947521071181))
(br 105
(k 8 12 0x440fc0e220b160241c0e839b814bc7b0e803b39ca2c8b0fd3d878390702801cfc4aea54f391d45b029a233e3d80e3d81e6484210f8bc0b1ce19160b5711615d02c217869a03b86be6592b882234c90839b80fd17bb94f63d8bdc86641411029163188ab8220fd0702058ddcfe22ca08ab9ed367d1c13424e402902aec202908580a05a683f9211361c7e2c0f83fc3dc6f6507c1607f87e4d5c0ff050f43e40858e4812787fa6878c61698d5c0b43f4bdc630f9050fc4be6471f863169f8bb9da81054d1117)
(k 8 14 0x11611e085a72088e5dc03f45917870c38717938b0218fc309858262d04d8c455c4f84cbdc1412a427e720942529169c848a25ac3861b6c3bfc58a21fe2c9f63084253c0498d45b451619688837c30572529169085a68a20fe5e18a8968896ac9184865a09149c9397a08c3e4113d2ca88092102846c93711e74a1316a6d91a8f18611111b24c9131f9f6d074701ba1bd9c80982c58780a09014210dd5c0b0f160426e1272085ec1b2c29b866e050b47a3)))
(k 7 12 0xff050f05907034704f2cc42a20a220460a1e0df4f03cf82889c84abb53ce410845320a1f16021b5cc88787de1627fbc4222027bce4ed074733029eb83f9530b90091a8872120f2e17370335)))))
(br 94
(br 117
(br 163
(br 95
(k 8 13 0x3a82f8215cbc2a178547e43bba8072d3c0bcb42f6d1f9448626091cba161a1fb8a2810b83b719600abc48cb591742c340b1fbc1dc9021f92049e4093c7e4bd43cc878fdc04c2d742786c3e5e9902408fc8575140c1932106aa1ff0269a2459ab96652c68fc93e7fb99334f0f1fb82e8fecce34058681e6a533e50027544f18823f2ae5e35e64990fcab8a90e0ab36ce1855416016f08d3d472c1c2f96fa34df1b5821330604be42dd3cbbca5e1d22f6fa799c6f18673310fca2ad39903)
(br 151
(k 6 9 0x3fc18ae81a15075100615516d13623178535d030d01c0dd915224de44cd87fa78e7239754403d05b2ca01feca1aba5e1741e1a154f2d)
(k 8 12 0x187f200bad0f6f1070d04f337b0d7960bd6e945bb301ccb17ad998682d869981e38b22f16c072f1fb83316f65946763838a8682d99868c3331503a70b65e3f736427fb654aca0e2a0321c0f706f50eb60f43fc4f871ae9f7a0e1f3e02f0b25e5acab60fc9741eae8210c5b9b0ceb6cab205ab6ca278f21f99b32ab8a998b8094c457643282bae02f19b251557d97710c17d91f50e4f0f0180815d9144652896a0ad96e2b8ae1e1cea2315715d90161a15a500c7289945bc6581410735)))
(br 151
(k 8 12 0x2af60305407ce06ec82e27bdc284106932075e5b5d001a3bc882ca19d6c1e7e5a119ccd9079fa0ca40f0fd4d3dd40a9482e5a5c85e28e59966c352e91ad87d29073657d2d0f1f06720b78a95407c87edb48c1c0f3d839be8eac94f0f1ec5ec24c87e40f03c4d741434550a25a29025bf2f6f0dea2aa3f2821945a06a79784f350f890099a9bd5c7e46d13c0e6a0281dbe6420b693c5a04a5e82deca2a3789429b91ec0a2a16f32f63783f2df551385830ff)
(br 155
(br 165
(k 7 11 0x30b7dc80ff6f8707d8781230de3096a9f726d0ff2d49e6f1933e1fa0dd3ede830f166480cd927a067c1b6ddb3722bc096e574f3703087fb79b6e420d331e550ff0991fdb587812782b380fd7b68134c8f88275ede35e7c5c898b9132cc1acebf671e4828c9ad370a65713354fbd)
(br 158
(k 6 10 0x1f8ce520ca6efa3f2d03dc1bd1f1f45ab98944cda8948f04578cae77e3d0ca5eaa0054173bb06e172f550d5e5f4b42c6f082068fc9e70ebcbd3780d6f679987)
(k 7 12 0x33a2e1c3706eceb99919c5db9830ff0f82e5760d126a1702efa6e160583fcb1c90163643214af126a3d95c6533170ca2e6719c9f1a0b99c7ecdc044f5cb4c13cff4c099f99f05d42f9c0a2438f06f4522611332b232cba3e61319e643416a1d84cf031e010b0b4266063c2c2d51f0e018e3618fc181671330ed38b13c873eb05fc838fb90ff05)))
(br 147
(k 7 12 0x340a062c8bb382f1601814ce02c5805150199cbd339490a10cbc033fa7054dc3d978296adba82ec105c03054dc2e52b63e0a85c0d770085ab91df04218059e04142c2f7243400d9c369c2b8a9b8bd410bf77a4615cbd9603670507)
(k 7 11 0x1c33ad81e9c0701834aea98580e2a6e01fb0180de80772a65c823556e54c0c2a0e01c03898fd8080e2b162b96c0e0ee5b537d608018371c0ff1babb783dc803b12c4ae5b690bb62fa104c73e89b78380859a81fe0b00aef7380a1ff8e1983e404151f8b01fd90611dc3fdaee574dc05f7a522d650013c954b595ac5d57415317)))))
(br 108
(br 152
(br 163
(k 8 12 0xcc5d198ba06ee0ba199091915ddac353040199a2c782a3508bda5d0377571fc8068d7a46385406fe2295c3cd543fc5506d14738abfbb80da280d210b3a45dad55b50cc2a1985554210b0d55e6d440a8e82a2bdb8840ce50aa1f535b397c81fd836ba275ad735908689fd92b9a91838315d2388e18aedb847aba291ee44ba7cbcc1091bb8468be72cbcc156711e16479190a880f31466d543fc1c0eeabca212655f340f16f8467628c6f18df46dbb5fa4d70681ad7012f90305)
(br 165
(k 7 12 0x1143a3242b97cdac3878b5b91a95410d1c0ff1087dac3805b50adb9b535510b104084343a0e8a85f213037730c1a836b44d46d424b500a0655155451c005e94f37f0147f405550ff13e69e65514e9f07f414be6d61c3c1501b6422869981e199be1fa060a3ace304d45ae091c9f34b649f3327c14759c15084d40ad68d613e50af3be93590868ad3fb739ac6597c884cbad0d1d0923)
(k 7 11 0x155413e2aae0ec0c159e3c3c3fc0787f80a8eab8161e2c11eaf7a00d5e1c3c15d16f5be15355301437018c14381828781b013a56e85007655c0a6a0085791ad61c6b8186bb09fdbde867015105470b)))
(br 157
(k 8 13 0xc30dc0e0382ccc385d0d4483e13a390a883e4709c3fc02d1daca41d2384703db93a881d238a8078721cb5076d1487e181d16abd278b6878382a5d03fe149c4283c1c16643f46d5e81febdc301fdc3db61d7a0e05990574f8a8381544440511edc1a1adb4cb291f30fe41ab7510075143b79b40d4f97982a1fe358fe4870d042e8685234ba4aa1fe0e8ba6a01bd6b02a3aae22954de2a87f85bc2b99493807b79543fc15c822a3a06d5e8a1a3b407f4d7b79ade85b86a285c9fd974d42c2ada95a576f15510713)
(br 147
(k 7 13 0x435e5a8435f320a165219d444e0a80c028a93b6888088a82111550048c0d0b16403108280a211500a15e33486d6a88460a8880542aa8c2052319c3cc915098232115461231f34d7de80d42de8260f9009180a4fb084607c8f444843d1315516d0704aea0b0277a236b0a2ea08d6eb999590a2220b0d05c1)
(k 8 15 0x7ee0a2215c0611423072105115114c4e2f46923af014c8ebc26f44c1c1fc816f42eeb81c0b822206922bbb589d4c6f1163d7a8711608d2698bb2e0b2117b5f865e821af232f5b4df32177040ff6f1307b902ea293a988a2ebb8ba4e2e8e98d030511006850a811bb2288b1e14e2a031d01509336c90d6b78fe5bcc11b68423f11d2263646828063ade020ad3f103059a60b21132340482d3fdae1182eb44fa57427d04d305ae8cc56aef4b08163f9b7066063a27d4ece3c899aead2115c307510d))))
(br 105
(br 107
(br 163
(br 95
(br 99
(k 6 10 0x17908be42105e422cd1aaacea22ac096617c6a7f1871c0909d8e57fb13fc4ff21ad0f462676f199)
(k 8 13 0x10be8420e5e15a42a28107cc1f317d6a785e3f20425a5e11954168900eaace07c83f55507215101cfa0b02c02ce0390c08d946b953417c6b94178083e41f9ddc3af4841c21d34fe33f0a22107cd3f2c69ec884ec816082fad0f9a785e3f27f60b4bc2d65a887f8d1d8d310a8e5a79fa86d0fcb4bca20ed4afa07f83c08219b39534294bf942fb87cd378e37e979083b4d3f8cf403a780e420214f073d0f04f8f0f9114f59c51145b49e396b5341d0bf941bf53fc4f2882c09239f9ad13dfec841c0bd33f99))
(br 158
(k 6 9 0x463c821033b2d0aa4aaf07b7a876f9900cbd3f1e812b2be80c7d3f1e969783cb6e1cfcdb3d01f904b6b330e7e13243b60abc699213f076f0aa25648f8c2109299c0c233dc151)
(br 165
(k 7 12 0x1b78c0b38063297a78d803f6b53cbc74234bc5691e5a7c49fd83f18d3049eca00d3ff94151f883a9ffc6288fcf800e059c034f1b3a40f9cb8fd206c2890cf024c80d3c569c6d06e2ce34c9969fe0fd541fedb072c0f89559c7f335aa2224bc1544cc87cc3f23cc9fe6f103d700f22acf1cf4150ec6c0cb3054ec44f1de815e3513fad4f0a3963b0566407c8f4743f15e38121)
(k 8 12 0x9594b4bd020f89ebf613e9c44d382d94fc5127825638b85cd8cb08454fc0bc4872c213b1b03d7037621449e3606196420601b082e2c63cc84743aa7c49f816b297a64228ec0b58089fe50e93fa60c53f24810f5d592020b4bc4cb7a88309eb3801f49d8dc082fb105ee91b034f771ca9d4f1ae5d17144e54fa76105a6c83f54ece4f6509f4fca2a2888f32f4f1d1444ff183f52f654f893f4d))))
(br 165
(k 8 12 0x10251132084fc0a90e4b6a383e53a241f213f22a887e4500a021fac94fbd31c6f31e9d040ff0da1e1f87c98b05b3f36a385b0e9b4fd446391487004feec746481fdbb053d5887a782ecf4143c27cf40fd03bb1d81671b50e43a78615118604014f07eda63988309fdf89921db511a43f21811d43f0fcfcc053eb48c37a887a0a81a787a1c6659f74d27f81c0b382f6f3687f2a207f2de3963b814109)
(k 8 12 0x2f29753247c29cfdd4b42f0a725873a81b38210a5042921f059c9429609184ad82e0902e9ace04add88674d03d810f53c3fc1407c528e736703e109492846fa0f8a59c3e99d945c256c3c0f47e0a1e268ce7b05470fe48f1b2d80a0ce3f82b61e2e1610eb6ca02e994e9703c5e8f5d09f970e9a0080129134f43c21f25347c3f4025bd6c7f2824386f5b6503fc0116df53b0e1f4d178b)))
(br 121
(k 6 9 0xf0031c6073e0a22023873f050f8100e03fc162c3c032641e28a072c14465c02999095b067b38713ef41c3c07ed47)
(br 127
(k 7 13 0x1497c8ed324212b60b0240deca408fcc99e87f87a6b9f858ca03fc5ae69a3e1e11c0f30c3ab8ae0fadb28160f15d1c3e9b1605a643e4cb5932b62643e4148127821539299c3f3e85986213d13cbc66c990c56c3b8f05f37fb670c32d87213f0f908127978a1ddd955c3bcc9ac576d8ec329fa7968a24f794d11)
(k 7 12 0x35cb474f6579f02888d70902c374fa68140e1e03fd7211d03fa70ea7e43ae062685aaf3e38cfc0b0ec0f5d3e03cc8288c082bcf878071eab814462c7b007c36b9d964f661ab9b8f63d95cbd320a0b6ea1f0387e82d1f2b889ee7c8b1dc2c990ca1e494817503d700e65dc440f8242d11c3046656c5eab80c3a9bb243f1199072147))))
(br 107
(br 99
(br 95
(br 54
(k 7 10 0x1899d6c4e03f4ce1fe4093dd43c60a891a9e471320bccec84f45430544b34f3dd303f45da8b07946107ce9988886709f2a8c27f9d8a932205bca31a288cf025f21fa2886391848460427f83f6643b5f759a7e98385203feb5821f16f394bc8f11c2d9ddbc6e5bc4c1088a887abd608c1118f810b)
(k 7 9 0xbc2f46f49662fcd0440760c084cbe43fb23469899fdf48d7131a622698541c1799085c097cb34ec698de2260fd070842c0af2b4c3b93f4dbc4442f9e68fec5190b4d3fc03a791c6f15b98f2d68c10b2b4261b59c1fe3788087e839a6306b4ff61fa2d4b9550c47a2f56f676f1112f999))
(br 100
(k 6 11 0xb1dbd725105f27702047b7c33b04d6e02a42a3960570cedbeb401faca5e5a2994803d6e5a89380be6e56f13cbad0bcf23bcd05a77860765a29c30ba525ecab63f9)
(br 80
(k 7 9 0x58888d85f23f17484f79b709921b734c1fa3b5a0e14452a6088d8749ce91f88740fd1f880e3bc69a4c8ad9904ccfc6a24c84c743b084a4bc3355a42a23b01653084120ea3c602f3a0232f9a431e621ee42151ad996f5b)
(br 75
(k 8 11 0x2dddc7f20594c0ba99ca23d20242e210b0bc6581111b0ea68b1188894c9c6584cbc4652f1347627f898274f2f01fa5e2690b0f483b9b2343169b2821e934eb4ec6cfc4d307e8e817887f7d226f211eb666dc1c652880fd790435e778611817b710b78422915b6e216f2f10870e64bd2c4c953090842c28f182eca3b2d02442525e0efa404a8978851e332851e38d1d97a2f1996f036510929135b)
(k 7 11 0x16c3c0bada9810d69d8d34ff1333838b7196422a0e5b29c328a90a688853058214f114d0152153add9c05534854e1adb8883aff8b7109d89acb01642764608eb64093c1c854ece00e9fef213fc84ec4c1afd69a1dada98b84f7709fe28e59082b4e0e5b02b4e40877154f214d11e901fe07271322d935954c5cc307e24ff5f7654c827f848d41c6f272f91385)))))
(br 129
(k 8 11 0x19c2a08ca419cff642f052d755b037d9085753400909ec142c448554c2ea9bb9621b0a624048b050516fcb0559c0a82dbc52261fac408494fc7a1f4ea25212947235b0a24614455b45c898dbcb4ca8b78673c8a8ea012c5848d3c1c2402c8c0b0fd4d2f41c0fcb5d41e9185226120c9750fd0994c5ad81185ac13fb0b05a4203a79ee58ea0b0f7b27a1197226527645ae49e2334c4c1fa7b99050f)
(k 6 10 0x8b3042c2113fa42a229a07a152d11270741e5e97a7a2a5e83cbd044127a2ada0e024541e230f4b404da81309109195e1e11824750490a24262a52b63f979)))
(br 113
(br 99
(k 7 11 0x1c3c2681c8462538a710a6a28672ffd383f752107811101c2d8b64a070279d935fe4fdd484451c0385a2927650fe604108387503824856c01c870c6d1327474104fb5cec9f6bf181267990f37c5f2304be5be0397f18df134fb5cec8f991181132ae09a6794110ef5c3a9d898161199214705)
(k 7 14 0x4e220f484b25ef683822288f83f762dde89f4d0ea09210467d6cf4b42689e2c15c7a42416cbb83e4e2203f3fd63d1933e37bd076d04f161ba7d120b57a2375049081226b6522893c0923011579f25016110fb08c24845b85c1471ed164fa043c1300a578b87010adcf8df648205750ae6e050b47a3))
(k 3 4 0x168e01e04571735))))))
(br 86
(br 108
(br 152
(br 163
(k 7 11 0x190900a03090eba60fa87b5e1246ee0160e1e601e3c0382c14190288e5d1541ea40e6f340c81c54468c8bbae004a7079ba9031306206074db4c1900c1c248d449f15a74d311c5645d77b35c5ee1fbdc8280a6980b1a189175c7fc5aabcfcaf5abbba80a3f9e703bd)
(k 7 12 0x10c580508c33ae4e89a8858263b87d8195307f79b569183a884804ed4240f3670dc2b029a406370923071d01bac8077a0246846b9a8af437239901247ae0a16067031311e161e6a206eaace57848376714eaddb09512307470090335c1407370b16a02a2c3767550f300a37e91ec073799238700c059908a6e478184b0b05e90370b4793bd0f))
(br 157
(k 7 11 0x1bc9ee0051bd6ccb7879c382083b7aa41f00ac21fa0288c7805c787e905cc39c044e208dc1dbeb4378150382cae3fa4075513510fe41bcc9441c07402560e3f901f3e99050fd056a7794e8a2990511007151ac85b47f2821581c00a3cafa41a90a5602075513bd)
(k 7 13 0x7ef720e0b3501c7c1183938c10dc1ef43c4fa0814016f40b519bd707ee0b1ad31104e1db9615109ae06a20a221da0fbafbd022339da591355030270489818a8d7050ce0a021603f7afda012351071277a0549c1511aa2060a2201f28f235100a07d48cde641fd3248cd734a6556bc2e53dd5546f41db40b08c0b1304c46d72619d277a2305c147)))
(br 117
(br 100
(br 184
(br 60
(k 7 11 0xf08e0f0b0f908018f9feac80b0f91e18ee1887c8c2bbd5308e154043c63ac805862e16078022ea61dd4c0f0d42e3d87b280c047dcc138062c66ac8044439edc55b92b05cb6011381a9a8817530ac2e1600c0bca01a897a23171181)
(k 8 13 0x53fd0f990229a8d6822031440573bbcd1b2a207dcc51ad022a22fb07dcf36ed4e7ea0062c35064022ea607c64213980878cd2f33544476c2de680142dcc0400b9a99fe821174512b53ad08447159fae697aa81707c3dcc5e17a04078fb99fa80ba9844730f190004bcc6e173f52fbd02ea6008fb9b5ed803dac040ba983c65cc3fd0021f7301e9fe0ba9886f4fd4bd559401e320511c1eb65e621c3c3e420fb98f980f908a62e031943c670c5c8875b03cd5179))
(k 7 9 0x66b0d0e37dbd59a08a4c078bad510e62d8b8a66bdb002532f09aadeb28db1ad56f435de80101a9844230751796d0cd510b0882265db04411058b9fa84708a884724c5c2ca61df6d16d311bda981))
(br 104
(k 7 10 0x460e1106e1f0e06a46161b87e0807afba7aa41503c84a72f792d05e0f012c807cb4dcbc370f5309c60ba81d1c23168f90e1cd6c0e4fbd1d4651f2d0f21d901375470796407056165a025385)
(br 96
(k 8 12 0x3500eda0a0467e942710ea62f0a02753851702fd9a71102b4a1fb85764ef00c287e823c10228b60d48420a01c3e423368082f5d44d73343f7d7d935c0105844bcc14530041e16f44cac006a61f732f30441e0181c220f6d006a607078453f340f05817b71a80b0705016a33623ae03e565c87cd42ea66585c061ad2b640a2213f944fb28f85c3cb464530384707eca9407056700353270a6423e305cc534f0f1901ea5304142c85531737)
(k 7 11 0x50190a04c1c1317988829581596b28110ca5aa657b2088cde33372c1c14640f0010f2d1f0fe4b68105a021e160655ade0f31b532460083678eb432029e0cb6de83805ddd96140fb49465e88c1e645e8cb2ec8776127827772309fe06f6175d5337))))
(br 111
(br 92
(br 184
(br 163
(k 8 12 0x2789fc6a2154ec279578c76fe6ee13f2cd7109d8d8320fe4032e15cff2652fd19d90c4210053e5c9a0a2baddb2210fe4bcd0734008fe4bec189fac47f2188f8d94694d93675c8e1fcc08aa76b675c85123e8775e0fa3944772a8fe604129f425bbbf14c86253b96c03b6625e61889c30babb8fc58aa80a7919b655009b6b60bf6bcaa5c8a76fb6638044b36ee13c7d5b627f38e32bb0a249f362a80a9e5fa7e3f9bd)
(k 7 10 0x5d9091a3847c917edb47230042f78f6e55622e120b83a41751db26769382e023f16008021fbbb45ec410a0c583200f30f7ad0155066fc7f3021608cc43f90fe72432818c8064612118fe56218818082bddc8cc5163e30962121cd84c439b08f83e0640c9b576100657772fd09b77574fbd1753))
(br 178
(k 8 13 0xb6071162207085e317535500222008394c298bad8512100ea209c58086208805454f8f6c00d4c5c768041d1c118b3b01dc7d4fde4aa00862efb6223b8f27f13276c2fd551f5303e760fbc83e51db1268e0ec5aa83b680078c447753085e3010bdb077531dc45bcee0412fc60a2b80855d77711006ee35f6406326ca14223b80aba98556d7694c55458085d86f5d8fab6c1e75a03c6a20e9e3f9)
(k 7 13 0xb82ee6235302e6d918488814c5c8c2415f645c4602b6044cd04f8c2f6caa36c8c35c4c0fafbe68881de5b41465e67ea01b7dd68413f5cd0370bdb2a807550440907db2310a439a00e0b3fd7044bb070440436486b4019d0420adf617b622d0a16075513e36f00309530079c58278c4c460e009cd80ed809cd88c24ff8c0903114f51)))
(br 96
(br 127
(k 7 12 0x5a9a3a26f68062c7c1cc0407ef6d896966edc10b05d2500a79b5da145ce43a50557537ae8b1b4ee528c8047f2125b88423c30439aa207c06a24fb30a216ba0a39a3261a6f6968880187c4d446b07c66f43b818a226918fe080f8f9d783ea20189dccb4bd09c027f6b117b3e227034f53)
(k 7 11 0x700d4c2d1f0881f04c0d4c04c4612061f008383798240e423e03115100e463241c134a888a82c08cb56cbd118384402e0859fd86090918c14d038a82c7c6ba88852f7089070cc113034702a0b02c7cb447af4450587dccb47cc058e71e9d5e96e180b1340e2a3ea203f6140108a28270fd088aa786de9138b))
(br 104
(k 5 7 0x22210454d3e1317b8211008a21301c229e49804b6112d2147)
(k 8 13 0x2a4b429d4a88c3bd289b40072caa3b21002e62aa88e787525b1628851072de182d8f9944845b0042881add4e1968aa07cc84edb51c2de194429deb683bc30323e032ba982de19d9798571f3328b12b8f99d90822289082258ade18045e8f987d570187d4418ad9dc3e017353a92d1fc8b8caa91301c161dc7f20153024770fe48cb42b80ea6f4443f90085f7801e68882c0b15c476c07089176a089682d113342efc118384516008242f6ea5443b82d77bd0661c02a61fc82402220249d2d191b2ae023f90b1781))))
(br 109
(k 6 10 0xa60fa30768cd072179115102d65768220a625e0b43c03ba8765a23022740bcbccc415da22184b487b1066def6bc8765d2d31531703)
(br 113
(k 8 13 0x534583c0b009219f8902d051c025de4f87d1c585c118133d64de8382bcd80b76a20295ef4440f8f50f1600bc6579b1100b16028883f6049e86f920f7ada1347c2ba4ef47a0fc7c58093fb2b8237508c24f56c051342f053d1347c5e8f43f49aae225a08822ee05b98e64f045d35e3bcdde8161f23c1477901c07088a64f01222da174ca3b112d2f3100e6bb3414090fe4b50446047b02c1df04daf2122608f6812996b9ae1b5e4244c14288390e2884ad85b13e196827111441db403ecb5dc160781414703)
(k 4 8 0x168e03008b0aa2a712170335))))))
(br 82
(br 108
(br 152
(br 165
(k 8 12 0x6a135e6d0ac4d85824d46c1fe0726a0d0907d85d35937715a1a2b10b6a390a88c166aa231c1509468413fb02574843404db854ae5c03544ac34d1b720951350d43a2881a2b2d4746c24e4158687e2df358569007fe4878774c03ce3c0f3550ff0d5442c3b9448410aa5bea22dd54a2e510ddeb89b518d0518f2cdbeaa1ffa6220150fbb51b153ca4610b94462edabb81b6f81087cdb8557dc0df2d4cd8a91bb5510903)
(k 7 11 0x3511f48b7a22158062b114d6f435510b0fa55228887a450f0ff0168e0457b57172d6d2166b262981207aba3ba60311770125d2390ad21a1eec4853dab81b0b69350d3ae4b8481716037a49bdf852b2144eb7e140905d9eb845110d45616289ca460d9466c26a40c0413a73621d09db139059580c241e4f92ed70e424ac10831b72bed0b7ed2bd7086343f109031119))
(br 156
(k 7 10 0x1da1d8b2b1cc058fade88d1c017b25d110d776b0441e4b0762c768d84aea0b0e60aa888c7c5d0b8f475708d04a88883c963206c1b63918360ff0b0d0343a620f22a0d0edec58c7ed3b41f2561d007861bd1409235d0d5107)
(br 180
(k 8 12 0x24b93980868581a67e42090b470f0696b802b98535089010b2b4b02402270d5301a6bce80d01470364301350b0a66a2b3b8042dec4d26a2dd4cac64241cd6b72c2164019d73430aadc9ce44a854168e00f9095c567d1c0b0547cac15dc83c151f359304ef4cda24344ea1a24d435cd93a8602676551256021a964019d0e4f234aadb8571229d053a16e1a5647c915278b)
(br 188
(br 162
(k 7 9 0x26c1c3c3a03ba60e8e1a91c35158743515875cc04510082a3e1d146d41e2cd34d8060c4fbaf36020a316074f74ed43d9b071db760afb4edd727e366c6444768083e32600c289d31d302a3e01d3dc03ab29ee0f5aa36a0e97e8600f683e311873a76ba0b29d4301857327)
(k 7 11 0x24d1c054d41f2b4b18a98351580cc48e221a8ac238a83d5c031603d840f1d1928e2ac58a8aa0d62c3ebc1cb909cc427078272b1541c562c3fc0103e2a4e2542a560188a03b70a93a98470309c8e0cae8a84e45aba28881dd34287f7b5450d30d6123cab6e34c34748c8f38c27e961af5e4b53d17ba68b55150751))
(k 8 13 0x1a4ac062c31530ac628b23888ed02c062c00fa4aa362a80a380f8baf07009009589d4c00efc4e6202c06620182ddcac8e2b89d1444618fc9965e2df3b97dc0e90d6835068581b0ad2004ac0ad686cb801237b4447687409153fb13a151c69843ae8d8f00fd2f159e6a341d0a84d6868183a881e2703c0f72059881e004ac2c2700aac581580c58aa4ee639c44313e8faaa4e0a86a165507510ff)))))
(br 96
(br 180
(br 157
(k 7 11 0xf23828429a8143e252c1f0bb461e1755c04ad89fbc399f0169fe0a8e2a08e5d050b0724eaefa66d12050113872b55ead86807c92da802a60551c12cb80ba82ea68a89b961ad74bc7c5d01aba9a048281ee5d8d46c9d47aa40a1e60290dcc042c4dce8141b2700401eb6b0be4014313a874a0509c02ba9a5b392b)
(br 175
(k 8 13 0x14ce41e1700c2e144771f51287df047207dc288953fc7d48c25b55b47150556e0514c9d39d714c0ca98b82dcea99cae89500ad8210300a9cb9582a23ec8a22696f968c14ea2a747ae27d1d620468e0f5ba34ff0e6a60333616360514c54b616ec41628c3bf4db87ca9eb827589c8021651adc2aa60254ff6f9235b2f35d0ee01392995e1eda88ea311e9c28abeec02239e97991adcb868b60b8343f91f00e754c9d0ee5b9d2b3935)
(k 8 12 0xade8bbbd5b4711d6a232703fbd13a58782e0aa3893138043dcc73138b605c54321f7b9a0789f5c7c005cc9c078322e1f37aa624c07ec946dcc0fadda4c9312646b6430f30063600cd4140d95a1b980939c80a0840a2a8e0865dd71935c545c1705d740506419733242ebb1502aee6851879f82ebbae1a007640a12a05cd4293bae720541bae2eba093477339432b162029342856258ee72ca9dd7350b)))
(br 156
(br 107
(k 7 12 0x1f0eeba1603c1c0b9f83eba160183e4233b8588eb80b85bb8019df4de82ebd26c4546341fc2d8fab98fe9e0396ebfa6f411c3ec545d0b0bbb87a129f80e3e014b68f6a4f0fc7a1f0140ebc8c1714c0c1108c1c3e5442405444160a078b)
(k 7 12 0x5c0fc3f7a018060a0183e75d162200a3ee25230570182a7f8255d1f90bb858a20180642ee0fc845b2516c394f4069fe0a3ee46128e2a02aea0b470430b2303fe91f5bd0f006b3050a88a580e0fc5d4c1dd745c8e160fd4c01a1a38a60f80c841f01d9cb848ed7709eafe9bd03e4b30281a88061725eb8510f9091101c578141b07e9bd8b2b))
(br 188
(br 162
(k 7 13 0x151f02b0142dd82b2646035746a1fc4b11f12b4301a351b0d4143a150025686620c4ac1a430a8fb989b172182a0e8565c86e60342b2e0a92dcf351ace0056b762681895f68c814198d0fa15750547c7d588093a63af36220fe4342a07d341f93038d6055889a3a02560560d273102a4e3f91f1621d0d03e2861d2b017308e2b7501c2b0f455ac154d1fb58b)
(k 8 13 0x68ae5c2b0a8f81295024554c1501a1509230700b76172285602818323b73432d72b179b03e419092317e120fc0e128bb50d7033109b923e071ecd8a888154707f21a1f95856151f8b034350ba581507c7e2ed610cba2e3256a60149e0647002989d93c0c644f0151c5423ec9040aa782a8e0a960bc6403050b717178c8620a3f909458e97187e48c7ee3642a7e3f92fd72b1101f8b0d0179f8685e57ae850061a12463f707cc94703f161e28a152609231507bd))
(br 192
(br 162
(k 7 10 0xd876958221a22cac8b0da70f90222a0d3d5111c2b8b22c45d41a814b302818c936734586886110059b4d0bfdfe2cac04b114d623209a8e7a2a14a9a771b03a059b01186760a94c7d41ba57f2b09)
(k 8 13 0x541367e560309530074f43cd6a2b16090248c1c0342a0f7645806136a230070f91d65ea026b9f9580a9606bb431050312ccd031e8acd8883f0f009190d02e32560c95cd54c01f67ac9471505e15d72e8032e5626454d7030122a0240d144b8feec978b0fe9004124625f8ca25e1a2283c0fe924c12466a0e0064bd79b0322580c17340325ebdd8009f9580c24029583d07158b11bd))
(k 0 0 0x0)))))
(br 104
(br 117
(k 7 11 0x27c3f650a1dc2c225e83fc3c1400a7fb7a1e1187c1fe532710a56350021e0a1609c2b3297dd8353a9381a2d908151c47158faa85635028589f27028043e2ca4050781f161a89d4c1a8780635270ff0031193a8802aaa3802cccb8780a0fcc29ade8393e15658bcd317d2806cb05114f)
(k 8 11 0x1fe9f1380b154703c144461383961a08fa6096505f207ef19c669cca7f8162cb4c1cff4469c7a69e221a0a1651c6a17c82f94ffe3182074ff990d850310c220254ca405b4c02e0849f8160338e14d402f180c5880f5c0501e9a7888685701af4440a8490ca4018889a055e9dc2f051c0683fc148505e7f6570bf8d960a9e0d6149f0505f4aca1c614450042c178c026dc1a9a41428010b05cb298b2b))
(br 100
(br 117
(k 8 13 0x5f2aa038441fe0066c0c8889efce4050cde8fc9b622ef4ad0ff5500381a350bdb2f16fa8e5822066fc1c45d6de8022789380a27550ff0012aa8838110442eaaa216bd5b1f96f01f5377014043523c981e470b61f7a0ba329317158142c2ec99bc9f340ba980a350b03fca6194e4d4de4f0a14c724fa60b8d4b121808b5152705c17004e6a42100e58284707ba89b1b17a3f20ad48ba3565551f17336b5395b8b29)
(br 111
(br 157
(k 8 13 0x36ea5457a1376c2f15702cdb3fb14c02ae3f215c7e42d9b6027f6298055d56f413805543fdbc5500a849fd8e414088747e2019d5eab8fc80ad2802e67276da0e45eb61bdcbd34055545e39379385d09050e53607d56f4deb63f20d48409152dd0a138d64a2a0296c8554b92740a021ac0a02e6568799c9d829da8ba4a09150862e1ac284a2aab520fc52a0210cfc4a7155b9394e2edd8c3a9090ba3e1e6b537ad801bb05cb29)
(br 175
(k 7 13 0x18889fd80e3eb11f91d996568df530bc5be0e3fbcbdb0a20e5f8058541d476cfed623f22385cedbc39028b11cbb8c8bd03588e4ec14c8c0705a88177bb65e8b753770381ac6a6047f211c47bb2545c6f2507eb1172541f262512391ad854a886811d4a8cb81f52354934322ea614cec00d88322d56c3e402a6ba01a3601b10b50f95b53353929)
(k 8 13 0x3e6f530d486068d48602002e7175b6f36d63023f90b08e0e05c8635290b15b176f0b931bd7a14604476f0b0ee51810ec1c8c8fcb683f98118945bc4405ac5bc7f22982ca46d89d365273260a4dea600a72298b802a3804e50ca4476f1b6023f9810b73cd0aea623ae41c069c96c14a9db83929430c429393503f21fede4e1c8029c949bcb181012051c2e142042d1c1fc838de1fe149c9382a0307e4e43128b797a01bbbbca3023f911d3)))
(k 8 14 0x22c4e471532c368c470b77a2385807149b51c0701c21771181bbcd0a440f29daa414a38270fb3940b28480e1384e5272044ec110483c08165b1b4a20e0881c9d1f4c1704205111380511298b82ee79a0bc72c81a92dc4276148e42eca1232000ea2de29cd210fe45b29d32f1cb1a7860cb350ad32f93b0a3090ba539a85e5003848d83fceebd8128c8e17cae94e9d485abbaf6a4095f8ec19556d0aa1fe2aadb780df6e79ad30b04a682e9bd4c24644e5e86239095b29650d03)))
(br 111
(br 157
(br 180
(k 6 10 0xb65689c5d808956d7404ad80f3e301970ecca2eab81747d541f2b6270515b9b1ceb61e603c73a17a7f61212ea2df69d3783cc09bde305)
(br 192
(k 7 10 0x7014af3603b780a4b2be580e0081c3cc2aaec040f37c61bc9c43010ff1441207b86c04091977e4d01731d40e90c0b7e014feb4043cc0509c243b07d78c05fce4074035a0e5715c764a83e4bb01e305bd)
(k 7 12 0x1540281f6d457a09600412161ee3f37e03aa8004160a7f6006755c7e42a82d745badd98020b05e3db0c4020444e07b80df8fc972013b04e8601550ff096571f915cec0799d954072d81ee03b7c77ade2f5545da89bcfe1fef76cbd55e317a0e2e939625893801852eabce8571d031bb3fb09051f903dcbbc93f954310f83a0213805cce41fbd3b6d)))
(br 175
(br 180
(k 6 10 0x2a959b11846ba38c8e5c4aa888e4adeb6184ea1fc49c944bd880919c84611b889d735e85c9d5691ae872bd39802472e0060fbf1ce8b89d1f91372a5be3516f53)
(br 192
(k 7 12 0x1004154a89b515ef19fac43ff19740c7f2a61d40253bd004322351071440c8176cfed6202818880200a98864e0041d6230a9802b1298c8a7920088cd89b087ae21f281efc048c530a63eaa56501175298faf1832533b7f39)
(k 7 12 0x144051f90ad1f9235e83207511afb20521407051f977db01894c0f36a3c6022a3c7b60c82a0e1476d4d623f214ef4edb4044a60751e35890200e0b05e351030a2df62db280e40de96c530082d478f6c0f75885d01cfed442ec16a2b61ee40d8df8a62982ef4110fec1d44428b87f6a2b7b63f20a77bc60f709d778105c36c4d701c160a0676de3f9)))
(br 85
(k 5 8 0x5b2b8054c47006e41c5d0019d394301dbc9c2194877588fc862b9e36f0160481470b)
(br 67
(k 7 12 0x521e613aba433923014f18798521f923390a3433905930626587e404e4e90fca98a61d9ca1b98bb0ff6f0de2ea78383e6d93caa02a77a0bd4ecda984a80f6815c44a80ae90ca40023f2a337024e8c4bd8109b53bd4e8b91dbc2cb738e74ca364050be52b80a3f21fbaf4ec17def7b59452bfdb344f669fef8c5d1f99d9b11)
(k 7 11 0xa610c3fc0107c05015d0524a77b66e462b74339270de810116c7f22e1611c55b907058721f0e4149e4c39086521e6188a20ede02e7e3b21c82c980ff1b4e4ff40ff2740a033943731dad95303de80166dc401815cd0ca4ef7681bb20523b78583b4e827db8cb2ec89e9d050da4f2ddbf8c6f65b311cd)))))
(br 117
(k 6 10 0x1e27fb351a4e078290229fb2cb9a8d1701e118d051905d1f9017350a71b2cc913aec5f28855f36585e6ba4200e3f2de4f1fc89ccb13f8ca31f9058d16c152d9fd86f5b210a40ff6f27650d)
(k 7 11 0x4ecd00a2227d71949d32eb814240c3bc65829c93d182e00e4213c84251bc63bc9c720e6a65229a78bb2d982b53e372c378a341d47c639735ae760a063200b1611642761e1fd81472a940a9f96087640ae93b145caba13460644eca328cb667282e6802f2a778c2dd982ebacbae1095a3f10e96d9472f182a4ff26b281565d75d3941424e31fe805e309c0a7fa9e3f98d030d)))))))
(br 78
(br 108
(br 162
(br 180
(k 7 11 0xb160e848024eba39a2873011ccb5b90043cc151c1b3b80509b51175a1e62bd36bf09230743d055a802c580b275a1e6238321227737fd2102c12c98563215828489cbf46b028190913e6ad402a3832120f414f64ee62fc0d02cd9387d0336f63762c4369c248d841d1384e8a0789cec054767)
(k 7 12 0x82190911d9c0c84976226701c6747a9510028391d9c0d8284d6da802a385825cc31008aa01bb0a20fa601802f60c828581d158c8160a1853d41cee2082b1f317c828217297dd4cd92615aa55a0e2981c7aef5e1201f4c0723849a6aa27c0a0e479b672381))
(br 182
(br 58
(k 8 12 0x1384f9a8741c598382a08648f25c97596f166de0a2200b16e602c590288c0cdd482084a981c23828580a1fcab65c9711c143f44a8767c0a83165fa3c478392e0381817066c166572e7e4709c8b054518e8b00434141597076f11210343f90887ee0f3e08819e408eb96f878b1da0d00b783856470b00b819b05416de220ac240802a38881a0b2a83b780a90b1e5c0a47c167)
(k 7 12 0x881d164b80c4b834141dbc02a38088582a584685828681f81c84465c02c5844089ae8e0a16068960d408280d099707b54f70140582eb8f6054b34c340708cb82b06cb8161140d0b6f07058b0f3ad04e4b8b2970fd208fc5856019ec9d4c81069025623c0423e3604151c2dcc0089d4c974db4c01091101297bf0121b82428440351c3ba6ce09810723))
(k 8 13 0x111cc3442838ed1115e0e1a620120a168e4611c8c0571125150e81e75edf8622d5c0a045d6acd78388e8b5722c15be661c0f3304c1472308eb511c8c240f0680a8e1600b5b6a1390e0a1e7175e00a8e160ad2c090089c354c054480a890fd11c3a05418b73290c707091ec850875c142c00c254c30ab42403b1ee1f2db0fa81d0687cd78491838121d74c1f557849188bb80a11d9c132e05ae412d498405ad094f734c930b1ddb63955a0e77af09238781)))
(br 104
(br 192
(k 7 11 0xe65287e89712c560a1e75a00b5a1e70f1609a19090d09d2c0d0310a960d0334a5e56a60ce095aa8d289614424348c1c0046cee665114401a9a660351ad0f30ad2e34c0c0bd7fd5bae35cadcad34d330d0b52c8c1320a4d0d330345e56014052f2d4ba511)
(br 182
(k 7 12 0x2b7508c24048185e56a6087010d330026a27193b205daa3a581e607e905ccae2c2704392979806fcaa8e1390e0b470f8aa03160026a960309a1a4b07e2825e56a612c9b0e23efcaa07a4a555b139799351c0341fa9fbf4d2b112d0444f95c58ce0a88a380e08c243247c7a6603114d0dc1)
(br 92
(k 7 10 0x23819092b11dae1e60566212460ad4dcc02a58ac4b158474b15d68798274b0028256e716105cd5aa503c0287858190f1f4b0a5275b0ad4cc428eb52e1a07c7309412b8b05679a50021ee0aca4ab165bad470054b0348e666d954ca575a1e4566246a5112d)
(k 7 13 0x1188b4f708e160152e2c3cc4b232922c9f2500f1f29c0a2296b200d2d4c1049c33621a5a2388c0323e960181b46459580fd397b9051cfd6fc8b053411f4bdb0974b0f2380f4b0691c2c00d3904323eaa5a01b16660321e3e0b06ad2a69652e64580b4777118478b116975a21c8e974a09d2c0285a395b161e602d0eaf4b230028f2f708e1fadea01453274ba5732999))))
(br 100
(br 184
(br 111
(br 211
(k 7 12 0x43502085c310a3ba82c02f62e7860634a525e1528e06a212b606cbc58bbc082fd73df955446cadc012f310978a9778107c960281a8e681b2f12d469406886bc27a9dc08aa0c4bf6fd448c4427028165b35096545b09d84342ff24ee05610fc4ee05690139)
(br 233
(br 162
(k 7 11 0x12a5eb70644e5bc34080cf78487d4c050456c1a84938681a6f8aed96fdef02808091dc44950216c243ea611fbc0a11fbc0ac2025e602a053f0fc0891bead848ee3e2d814351f4458404841a9391c3502848a63e2d9df2a0d6fcabbe050169)
(k 8 13 0x2a3e30d1c0110ba8a2a500d62e60685ca24612b601a5fa1228aa81f310243ea2812317261b13e98f0e00802c2620a8f8ba98a2076ef022f05fb7e5551025db2aa8812bbed8a2aa5e9ef5a3bd856e95254b12bdb928ae2a2a97877812883ba7bed8a2aa5f5b9a0964aa20fd554be940b6135e2e179882f32fd51409188842108421ab62a6e42f1110962136e005ce2e4711cbe5412c7cc1553be1bd16a21dc08009dd94bcc55379742fd11212fad0b))
(k 7 11 0x72b64ff14c02ae0082df8510845e65eae0083e23844941f5300ac2037e723f20027faa207d4c025e0f8c27701395500473c300606a40b88601393f109c1cb080ef8393f950529c8085123093acd812094ea1b5204909fad812458f85eaa14c7c5c145023f6111103621f53230a63e07c90c6153090d90d610139df5a7)))
(br 117
(k 8 11 0xd23e6a0d4790d1105d4ddc3505d4e7e20657b34d49aef8086a27c2e3514c1e43767e21a85edc640a83c7ca604755672f1754444308097e401111a42177c04bd4526a724e1a8111f5e50b8460bb9e180b85b78112e9391e94bc0049c69009ad29c843a98b815734bf61c4401215d61a5d3493803cd767e42ea8ea2b617984728c8eaa7202010adba8e7651c4e2e88a8823809c801571108e426681e427adf0b1705)
(br 105
(k 6 10 0x2e321e2381fa702c3e1fcb0ae95cf608908b8a83f93f105eea71107266a688bb8fe45411c8404109c803671097d686739a7046220f3d5b0d)
(k 7 12 0x210fc4425e618bfbc0a0289c2e0722fad11bb1fbdb8182d89f0c095d81ca69f9dcb67a428e0e51e8c270130239b70448f2e088cace2388eca5e65e062a04e2a28828513d004e56d1c054b787ca16dcd9407ee1987a60cb299a09e5612b42d8f70de447e50154d2db9b2b3986e50025bc365a9186760547d942d9eb7a83b39ad00b763f708eb67b9a42060c8043905a30d))))
(br 180
(br 162
(k 7 11 0x127a424580a67090d01e53090a8e509308510921059a6b29fe8365b3b670d0302d908488ace1e0a823095b47330022e0f0040105470d24608d6c3149828093a5853b92389301b63364e2bd6b6eeb04e1b4e006c6ec258400c582f1a500a5ba5b51843601732ecb13f32309213bd6e2102443bbb30254cb3012dfa5e0501692b)
(k 8 12 0x15e7302407a7646138649846125e0add4474dad40faa39184a8ad8b71715a121a0342e12564b530234b6b034ff419c312d441fb8b8062b0d056429ab58640a96e60640c660b8152c565e161cc340d3330c078d41ab6238297e87e2150bd6c8705214b30cb702a88b74a8740b2601176a22f5b210b61bd6cbccbcb3128124e5a83e1e6b6a20964dccbf4ac16c026a054b00121178accb302c7da8801405cc7cc432f10ca3f16fad2f2b698b))
(br 196
(k 7 15 0x56775e122f02e160cc34240340c561201f6063309070e50d158cc244605dc0096c3f9afc38707f611ccc8b6695ab805e67fa57be17d684801c86ec37342980ec20581c86ecfd40c1383805470b1779a22977e00c96220cab4ee1592d6c2c2356b341d5404a980d0922c5c2c4b0213f3086ef34ac4401dd83cc01269184bebcd24c0d8b0ac1bc42a42061a135a0fb63f951)
(k 7 12 0x480104d2cd8db1b6bf330f090042dcc4f70350bd304896338ba5870392b0f40c245791c2405c0c5612a6e6ee058128b00e1211db00e128b08ae6163b8360e237e3f9b5019056220b053341dbeefc0c81c0c23858452ccd2ba99b5101c097754869858d612720d61f23d09773b215a63b8886903d481d0733004537701a6651072b09db2381))))
(br 96
(br 109
(br 162
(k 8 14 0x5c2c1a405cc9c2b092912a05170e6024e0eeea019b01aed511dc6b838280dd888432b03ac466eb0be9c06b99e84a78009585e25ff0f982b5ff8fb137a40b87c7d5aeec0fa8b69fa2da7a8889e2fb0f3d0bc51f626f482b5ff6ba7230d435010d42ea62df940de910c022e4e0fccc2dd880878108bc1ac3d2151f730ed1100958330901ac23e4d83cc617317d8080d090345e2582809f9d3803b30ac846a2d8685e0d05bb01ee64f03cbecf734350441408828ffe565e0123ff88dd95db85b350da52d)
(br 92
(k 6 11 0x4b01dd88a78144248d6c0269c8c3f7735303c2ca40ae5c17435300a96170f0a7029580f341e8767eaf17014ce625127918962ba5112d)
(k 8 12 0x3a0e83b6e563514c0e0a89e4622a20b70c0b0fb99ca08ce607d29e09c3f909071824627e688a88682da502819ad96e181a83c2ca41f2d733a40e114f07c5b272dc0a74adc0a9e22a296023090b290692f974918052174e696808c842c53732908f2997d8532fbafcd0675e461741f8f53732dc32cc2d114f096310fa983d9b19b360184a782fb5f93c8c17da1e3c15029341f203bfcd2d115117)))
(br 107
(br 184
(br 158
(k 7 10 0xe5441fa2580c0f33907e3d5121110e4a2cf9a0f424091ce48ba00999443f47505bd88e23cbb3b988e1f31342b23aff80267a7391d8064d512301ee024d0b173e90f41eea23e619cfc095d36c7a225e07e99c2207edd83ea0f3579e80267a739a5)
(k 7 12 0xe5347f202f16b11f1342c58a788858938fe5cc4d23390004cce69dac7b07e3900ddccc475cd907e6608ec9ca6b0f487f204544184442eba729b6e14a224e0cf0c0128e7e7a729a2a21e2c6bb345c1fa02cce8e7e720079a199099cbc338d88a2fb3e809c89a0311e9c318f174f54401018674e3d4f1105))
(br 192
(k 7 10 0x21e6b5a58b08c248d01fa0e11054e53fc9c438888c4e011cc012377d71ccb7a516edea0673339d9cd2f10cd47d90223a6786119cc7311e18010f30248c017339e94d015093901c97bda88c241c3943c591a0a2bb0f9d72316b161be43e6671a09a500f760551f62f519bcd1105)
(k 7 11 0x770994f15784918127773012b6051cc0900c7a23369aa3821181667cd14a2eb51ac359cd3835b7c8d6dfa729a46120b8b76a21c3f54a1e7160c202720fb38015bf59c2e9a34eb8586fd4d3386fd4d07a9b6ac9047394d672f70a69a2e1203f49c0fd698b7329)))
(br 111
(br 156
(k 6 9 0x522545b512567dc8d162cd44465c00c4544051f3016e63b53407c84ad91e1a38166b02915c34d17)
(k 8 14 0x17849194c2f0b08f51b52dc0ac30fd1345e2c0b0c24602009ec0b0087edd812184049e9ce41cdb808cb91c5e07e844e63cd6cd60e6dd34239ed6ced00802f60287e9c81fa0b8bced1f404e584008b8b63e809c9088dd80bf78f980bebf79dad6723b7a52a048456cbe9c0be682159eb8147cc088bec2688879e68a2461342c3ee7871e5a05e1c275308c1c0bd280212806ed160048c2403dd84ae90e89a2a059bcd510257701406ec2fa72d1101c05010037617d3bb8a5b74d394f))
(k 8 13 0x16c851c1e07c22b22e03901a74700c0303a788828048095111084210b134248d1c049189aa205bb8be08122d51e2c531c88e1709021b54707e89a2f165fa00a8e170b04b082e3907dcd9ca40786a05114b03c1fa118b011ad9dc44f47ee720281fa028897980ac20f67a72144c31f8f1345bc33d11214723c3e0fc594c3b87e934444d1dcf47ee722e5a0e5cc08ab81439272141c8c14c5e1407138143f7343d9391e0b4a4b823070127a7230c0c0a228e07a223947174d4f15))))
(br 111
(br 184
(br 79
(k 6 9 0x11c8cd9c93b4645b09c475b29918a6321245ba84329ec9747c0dfa1ac24f56aeb6419a511)
(br 211
(k 7 11 0x10cb8b96232120b25c4a8065c8cf60f83f9502808c9c84b9347e278d8bad902dbbf9d68066cdb8c200a7eb9624f7b04200a78f9cb81f528df8863100a7a691802a7a69b2ed13c1467345f8fd4014f4d0013918979884014f19a511)
(k 7 14 0xa5ee51d683e26ce4049ef601a122547cbdd340053d3444f63b44222320149e3e67bdf0729e14c0d029c8087c27ae842e50d092307c162e0840bb60cddd3c44118486ca991808423e5988cb9ec009c80216049b202a62dcede56cb08ef95365db6e6c82a783909211119ad3f3)))
(k 8 12 0xc80a22a205b98009466c17ae0b7028c8a20f5bb6124609a2e0043dd1c240b8582e1194c1b1181097700b119feed9bea78f10431600efdb6135a02c6459aa8a79f59ed88e6a8b782309003230903a2c236680603e6dd897078b0044a94c8cfcb30309115108c047aecd9b117500a220c80a234a458798328b73177ae460204a3602808c802808cd285319731345319032c21d2183f30705012309394f03cc46752980146dcc6102cd809c839298c9622552e5e658b081f3256b65da56c9753a99184976168b29))
(br 109
(k 8 14 0xce09529ccee08a88220e80c248e0405803b5a13026622ee2982c223376caa0ea2de08801874240927070f5764b0135acd03115100a4f9980c3c00a66030111dd89f0299cd888017366c4b73012703a660368c674a0368c661981b98332100f948c24e53c1f05c2c6501872e64e03ccc4b8146642e532818494853170962d81a9946691f801a343392709e7a0153e720f8b9981710b293d2c177ca72127505d1878f66505f640bce7d96940a0f45c21053307a46cd2cdda05ad32821ad3b03112d)
(br 107
(br 184
(k 7 12 0x8811335d8085d03271fc8ee3484d3301dd8089c14f95461f99a689d87a40c26623761746776023f90ba08dda580c9cfc408998269988bb89c540059ce4670b03d673311077113351bd85d28d763f7010b858035d8f4cc4484143da5a8c189f4447a6611ca476ce239745d4b0ea1e09a302200e5c26b4113d332105c2309695b)
(k 8 13 0x69268220b050103cda89dc0923811ca120595a0551811808896ccc25dca3298034d2d858bb3f25842062219f3408c86ec2309ad07516f1cc3388c1c03a03767e26d34f48d4b3351a0622a20487700998889a03f634159c088099c134a1760222670c9ad018b0f3003270159c0400d359c25cc39466a3ad0923394f00c162d83cc2773671a75c05dcc464b88eb40c33b955a9a661203f46642698b29))
(k 6 11 0x1707b2d5b0f11c227b00e0b4707902231a0a0b4ee0705b2dad5d02818051105ee1227d3c4474292785d3d2d170670f0895e7c0b170e87e80f05e2ad77112d7b3315))))))))
(k 0 0 0x0))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x44002104000000000000000000000000000000, 0x2001000010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400044002100000000000000000000000000000000, 0x2001004010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x10044002100000000000000000000000000000000, 0x400002001004010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x44002500000000000000000000000000000000, 0x410002001004010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (133, true), (145, false), (132, false), (146, true), (112, false), (122, false), (166, false), (160, false), (130, false), (124, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x44002110000000000000000000000000000000, 0x410002001404010000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3.result
